/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Math.Foundations.StageCalculus
import Hagi.Energy.Quantizer
import Hagi.System.GrowthState
import Hagi.Model.CEJacobianMajorizer
import Hagi.Model.BatchCEDescent
import Hagi.Runtime.TernaryExact
import Mathlib
open InnerProductSpace
/-!
# LipEnergy — градиентная модель липшицевости

Вывод посылки h_emp_lip-семейства («энергия κ-Липшицева по
квантованию весов») из градиентной модели: если энергия
дифференцируема и ‖∇E(x)‖ ≤ κ всюду, то по MVT на сегменте
|E(w) − E(q)| ≤ κ·‖w − q‖. Это МОДЕЛЬ ВЫПУКЛОСТИ,
дающая посылку h_emp_lip: измеренный κ = sup‖∇E‖.
-/

open scoped BigOperators

namespace Hagi.Unified
/-- **Градиентная липшицевость**: дифференцируемая
энергия с ограниченной производной κ-Липшицева на всём
пространстве (MVT на сегменте). Это модель h_emp_lip:
измеренный κ есть sup‖∇E‖. -/
theorem lip_energy_from_gradient {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W]
    (E : W → ℝ) (kappa : ℝ)
    (hdiff : ∀ w : W, HasFDerivAt E (fderiv ℝ E w) w)
    (hnorm : ∀ w : W, ‖fderiv ℝ E w‖ ≤ kappa)
    (w q : W) :
    |E w - E q| ≤ kappa * ‖w - q‖ := by
  rw [← Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ => (hdiff x).hasFDerivWithinAt (s := segment (𝕜 := ℝ) q w))
    (fun x _ => hnorm x) (convex_segment q w)
    (left_mem_segment _ q w) (right_mem_segment _ _ _)

/-- Следствие для квантованных весов: h_emp_lip-форма
«dE ≤ κ·dist(w, q)» — искажения энергии от округления весов
ограничены κ-кратным расстоянием до квантованной точки. -/
theorem lip_energy_quantization {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W]
    (E : W → ℝ) (kappa : ℝ)
    (hdiff : ∀ w : W, HasFDerivAt E (fderiv ℝ E w) w)
    (hnorm : ∀ w : W, ‖fderiv ℝ E w‖ ≤ kappa)
    (w : W) (qTern : W → W) :
    |E w - E (qTern w)| ≤ kappa * ‖w - qTern w‖ :=
  lip_energy_from_gradient E kappa hdiff hnorm w (qTern w)

/-- **Разрядка h_emp_lip (евклидова форма)**: мост из
`lip_energy_from_gradient` в точную форму биндера
Runtime/TernaryExact (`dE ≤ κ·sqrt(∑ (w i − q i)²)`):
искажение энергии от квантования весов ограничено
κ-кратным евклидовым расстоянием до квантованной точки.
Вывод безпосылочный на уровне модели κ = sup‖∇E‖; сам
измеренный κ — внешняя константа. -/
theorem discharge_premise_h_emp_lip_euclidean
    {ι : Type*} [Fintype ι] (E : EuclideanSpace ℝ ι → ℝ)
    (kappa : ℝ)
    (hdiff : ∀ w, HasFDerivAt E (fderiv ℝ E w) w)
    (hnorm : ∀ w, ‖fderiv ℝ E w‖ ≤ kappa)
    (w q : EuclideanSpace ℝ ι) :
    |E w - E q| ≤ kappa * Real.sqrt (∑ i, (w i - q i) ^ 2) := by
  have h := lip_energy_from_gradient E kappa hdiff hnorm w q
  rw [EuclideanSpace.norm_eq] at h
  simpa [Real.norm_eq_abs] using h


/-- **`quant_energy_bridge_saturation` без предпосылки `h_emp_lip`**: липшицевость энергии
выведена из градиентной модели (`discharge_premise_h_emp_lip_euclidean`), а не принята как
условие. `dE` — искажение энергии квантованных весов. Внешние данные здесь только
дифференцируемость `E` и измеренная константа `κ = sup‖∇E‖`. -/
theorem h_emp_lip_quant_energy_bridge {n : ℕ}
    (E : EuclideanSpace ℝ (Fin n) → ℝ) (kappa s : ℝ)
    (hdiff : ∀ v, HasFDerivAt E (fderiv ℝ E v) v) (hnorm : ∀ v, ‖fderiv ℝ E v‖ ≤ kappa)
    (w : Fin n → ℝ) (hs : 0 < s) (hkappa : 0 ≤ kappa) :
    |E (WithLp.toLp 2 w) - E (WithLp.toLp 2 (fun i => Hagi.Runtime.qTern s (w i)))|
      ≤ kappa * (Real.sqrt (n : ℝ) * s / 2 + Real.sqrt (Hagi.Runtime.satTail s w)) := by
  have hlip : |E (WithLp.toLp 2 w) - E (WithLp.toLp 2 (fun i => Hagi.Runtime.qTern s (w i)))|
      ≤ kappa * Real.sqrt (∑ i, (w i - Hagi.Runtime.qTern s (w i)) ^ 2) := by
    have h := discharge_premise_h_emp_lip_euclidean E kappa hdiff hnorm
      (WithLp.toLp 2 w) (WithLp.toLp 2 (fun i => Hagi.Runtime.qTern s (w i)))
    simpa using h
  exact Hagi.Runtime.quant_energy_bridge_saturation w s kappa _ hs hkappa hlip

/-- **h_emp_grow из certified descent**: энергетический
учёт grow-стадии (growEnergy ≤ energy − growGain) — точная
форма joint_stage (StageCalculus): upper-quadratic модель
(h_emp_smooth) + certified descent (dnorm² ≤ inner) + SafeQP-
окно (0 < L, 0 ≤ η ≤ 1/L) ⟹ E2 ≤ E1 − η·dnorm²/2. Поле
 выигрыша growGain := η·dnorm²/2 — измеримая величина (шаг ×
квадрат нормы направления). -/
alias grow_gain_from_smooth_descent := _root_.Hagi.Foundations.joint_stage


open Real intervalIntegral

/-- Производная энергии вдоль сегмента (chain rule). -/
theorem hasDerivAt_along_segment {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (E : W → ℝ) (dir q : W)
    (hdiff : ∀ w : W, HasFDerivAt E (fderiv ℝ E w) w)
    (t : ℝ) :
    HasDerivAt (fun s => E (q + s • dir)) (fderiv ℝ E (q + t • dir) dir) t := by
  have h1 := hdiff (q + t • dir)
  have h2 : HasDerivAt (fun s : ℝ => q + s • dir) dir t := by
    simpa using HasDerivAt.fun_add (hasDerivAt_const t q)
      ((hasDerivAt_id t).smul_const dir)
  exact HasFDerivAt.comp_hasDerivAt (l := E) t h1 h2

/-- Интеграл производной вдоль сегмента = приращение (Newton-
Leibniz). -/
theorem integral_deriv_segment {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (E : W → ℝ) (dir q : W)
    (hdiff : ∀ w : W, HasFDerivAt E (fderiv ℝ E w) w)
    (hgcont : Continuous fun t : ℝ => fderiv ℝ E (q + t • dir) dir) :
    ∫ (t : ℝ) in (0:ℝ)..1, fderiv ℝ E (q + t • dir) dir
      = E (q + dir) - E q := by
  have hint := intervalIntegral.integral_deriv_eq_sub'
    (a := 0) (b := 1) (fun s => E (q + s • dir))
    (funext (fun t => (hasDerivAt_along_segment E dir q hdiff t).deriv))
    (fun t _ => (hasDerivAt_along_segment E dir q hdiff t).differentiableAt)
    (Continuous.continuousOn hgcont)
  simpa [one_smul] using hint

end Hagi.Unified

/-!
# DerivAlong — точечная оценка производной вдоль сегмента

Финальное звено h_emp_smooth-модели: g'(t) ≤ g'(0) + L·t·‖dir‖²
из L-гладкости (‖∇E(y) − ∇E(x)‖ ≤ L‖y − x‖) + Cauchy–Schwarz
для CLM.
-/

open Real

namespace Hagi.Unified

/-- **Точечная оценка**: производная вдоль сегмента
ограничена начальным направленным градиентом + L·t·‖dir‖². -/
theorem deriv_along_segment_le {W : Type} [NormedAddCommGroup W]
    [NormedSpace ℝ W]
    (E : W → ℝ) (dir q : W) (L : ℝ)
    (hsmooth : ∀ x y : W, ‖fderiv ℝ E y - fderiv ℝ E x‖ ≤ L * ‖y - x‖)
    (t : ℝ) (ht0 : 0 ≤ t) :
    fderiv ℝ E (q + t • dir) dir
      ≤ fderiv ℝ E q dir + L * t * ‖dir‖^2 := by
  have hsplit : fderiv ℝ E (q + t • dir) dir
      = fderiv ℝ E q dir
        + (fderiv ℝ E (q + t • dir) - fderiv ℝ E q) dir := by
    have hlin := sub_apply (fderiv ℝ E (q + t • dir))
      (fderiv ℝ E q) dir
    rw [hlin]; ring
  have hcs : ‖(fderiv ℝ E (q + t • dir) - fderiv ℝ E q) dir‖
      ≤ ‖fderiv ℝ E (q + t • dir) - fderiv ℝ E q‖ * ‖dir‖ :=
    ContinuousLinearMap.le_opNorm _ dir
  have hseg : ‖q + t • dir - q‖ = t * ‖dir‖ := by
    have hs : q + t • dir - q = t • dir := by simp
    rw [hs, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
  have hdelta : ‖fderiv ℝ E (q + t • dir) - fderiv ℝ E q‖
      ≤ L * (t * ‖dir‖) := by
    have h := hsmooth q (q + t • dir)
    rw [hseg] at h
    exact h
  -- ключевой скалярный факт: значение ≤ его норме
  have hval : (fderiv ℝ E (q + t • dir) - fderiv ℝ E q) dir
      ≤ ‖(fderiv ℝ E (q + t • dir) - fderiv ℝ E q) dir‖ := by
    rw [Real.norm_eq_abs]
    exact le_abs_self _
  calc fderiv ℝ E (q + t • dir) dir
      = fderiv ℝ E q dir
        + (fderiv ℝ E (q + t • dir) - fderiv ℝ E q) dir := by rw [hsplit]
    _ ≤ fderiv ℝ E q dir
        + ‖(fderiv ℝ E (q + t • dir) - fderiv ℝ E q) dir‖ :=
          add_le_add_right hval _
    _ ≤ fderiv ℝ E q dir
        + ‖fderiv ℝ E (q + t • dir) - fderiv ℝ E q‖ * ‖dir‖ :=
          add_le_add_right hcs _
    _ ≤ fderiv ℝ E q dir + L * (t * ‖dir‖) * ‖dir‖ :=
          add_le_add_right
            (mul_le_mul_of_nonneg_right hdelta (norm_nonneg dir)) _
    _ = fderiv ℝ E q dir + L * t * ‖dir‖^2 := by ring


open intervalIntegral in
/-- **Гладкость ⟹ верхняя квадратичная модель (h_emp_smooth)**:
L-гладкость градиента даёт верхнюю квадратичную модель энергии:
E(q+dir) ≤ E(q) + ⟨∇E(q), dir⟩ + L·‖dir‖²/2.
Это точная форма h_emp_smooth (StageCalculus) при eta = 1,
dnorm² = ‖dir‖², inner = ⟨∇E(q), dir⟩. -/
theorem smooth_from_lipschitz_gradient {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (E : W → ℝ) (dir q : W) (L : ℝ)
    (hdiff : ∀ w : W, HasFDerivAt E (fderiv ℝ E w) w)
    (hsmooth : ∀ x y : W, ‖fderiv ℝ E y - fderiv ℝ E x‖ ≤ L * ‖y - x‖)
    (hgcont : Continuous fun t : ℝ => fderiv ℝ E (q + t • dir) dir) :
    E (q + dir) ≤ E q + fderiv ℝ E q dir
      + L * ‖dir‖ ^ 2 / 2 := by
  -- (1) Newton–Leibniz вдоль сегмента
  have hint := integral_deriv_segment E dir q hdiff hgcont
  -- (2) точечная оценка подынтегральной производной
  have hLx : ∀ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 →
      fderiv ℝ E (q + t • dir) dir
        ≤ fderiv ℝ E q dir + L * t * ‖dir‖^2 := fun t ht =>
    deriv_along_segment_le E dir q L hsmooth t ht.1
  -- (3) монотонность интеграла
  have hc2 : Continuous fun t : ℝ => L * t * ‖dir‖^2 := by fun_prop
  have hmono : ∫ (t : ℝ) in (0:ℝ)..1, fderiv ℝ E (q + t • dir) dir
      ≤ ∫ (t : ℝ) in (0:ℝ)..1,
        (fderiv ℝ E q dir + L * t * ‖dir‖^2) :=
    intervalIntegral.integral_mono_on (by norm_num)
      (hgcont.intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun t : ℝ =>
        fderiv ℝ E q dir + L * t * ‖dir‖^2).intervalIntegrable 0 1)
      (fun t ht => hLx t ht)
  -- (4) интеграл полинома
  have hinteg : ∫ (t : ℝ) in (0:ℝ)..1,
      (fderiv ℝ E q dir + L * t * ‖dir‖^2)
      = fderiv ℝ E q dir + L * ‖dir‖^2 / 2 := by
    have hLx' : ∫ (x : ℝ) in (0:ℝ)..1, L * x
        = L * ∫ (x : ℝ) in (0:ℝ)..1, x := by
      rw [show (fun x : ℝ => L * x) = fun x : ℝ => (L:ℝ) • x from
        by funext x; simp [smul_eq_mul]]
      rw [intervalIntegral.integral_smul]
      rfl
    have hc : Continuous fun x : ℝ => L * x := by fun_prop
    rw [intervalIntegral.integral_add
      (intervalIntegrable_const
        (c := fderiv ℝ E q dir))
      ((by fun_prop : Continuous fun x : ℝ =>
        L * x * ‖dir‖^2).intervalIntegrable 0 1)]
    simp only [intervalIntegral.integral_const, smul_eq_mul, one_mul,
      sub_zero]
    rw [intervalIntegral.integral_mul_const (‖dir‖^2)
      (fun x => L * x), hLx']
    have hxI : ∫ (x : ℝ) in (0:ℝ)..1, x = 1 / 2 := by
      have h1 : ∫ (x : ℝ) in (0:ℝ)..1, x
          = ∫ (x : ℝ) in (0:ℝ)..1, (1:ℝ) * x := by
        congr 1; funext x; ring
      rw [h1]
      norm_num [intervalIntegral.integral_const_mul]
    rw [hxI]
    ring
  -- (5) сборка
  have hsplit2 : E (q + dir) = E q
    + ∫ (t : ℝ) in (0:ℝ)..1, fderiv ℝ E (q + t • dir) dir := by
    linarith
  rw [hsplit2]
  linarith



/-- МОСТ: эмпирическое условие гладкости h_emp_smooth этапа
Joint ВЫВОДИТСЯ из реального свойства функции потерь
(L-липшицев градиент), а не постулируется:
E(w - η•d) ≤ E(w) - η·DE(w)d + L·η²·‖d‖²/2. -/
theorem joint_emp_smooth_derived {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (E : W → ℝ) (w d : W) (L eta : ℝ) (heta : 0 ≤ eta)
    (hdiff : ∀ x : W, HasFDerivAt E (fderiv ℝ E x) x)
    (hsmooth : ∀ x y : W, ‖fderiv ℝ E y - fderiv ℝ E x‖ ≤ L * ‖y - x‖)
    (hgcont : Continuous fun t : ℝ => fderiv ℝ E (w + t • (-(eta)•d)) (-(eta)•d)) :
    E (w - eta•d)
      ≤ E w - eta * (fderiv ℝ E w d) + L * eta ^ 2 * ‖d‖ ^ 2 / 2 := by
  have h := smooth_from_lipschitz_gradient E (-(eta)•d) w L hdiff hsmooth hgcont
  rw [sub_eq_add_neg]
  -- производная по направлению
  have hder : (fderiv ℝ E w) (-(eta)•d) = -(eta * (fderiv ℝ E w d)) := by
    rw [map_smul, neg_smul, smul_eq_mul]
  rw [hder] at h
  -- норма
  have hnorm : ‖-(eta)•d‖ ^ 2 = eta ^ 2 * ‖d‖ ^ 2 := by
    have h1 : (-(eta:ℝ))•d = -(eta•d) := neg_smul eta d
    rw [h1, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg heta]
    ring
  rw [hnorm] at h
  have hL : w + -eta • d = w + -(eta • d) := by rw [neg_smul]
  rw [hL] at h
  exact le_trans h (le_of_eq (by ring))



/-- МОСТ (compress): изменение энергии при РЕАЛЬНОМ
квантовании gridQ выводится из липшицевости функции
потерь: |E x − E(gridQ Δ x)| ≤ κ·Δ/2. В сочетании с
compress_stage (StageCalculus) это замыкает
h_emp_lip/h_emp_dist этапа сжатия операцией, а не
предпосылкой. -/
theorem compress_energy_bridge (E : ℝ → ℝ) (kappa : ℝ)
    (hkappa : 0 ≤ kappa)
    (hdiff : ∀ x : ℝ, HasFDerivAt E (fderiv ℝ E x) x)
    (hnorm : ∀ x : ℝ, ‖fderiv ℝ E x‖ ≤ kappa)
    (Δ : ℝ) (hΔ : 0 < Δ) (x : ℝ) :
    |E x - E (Hagi.Energy.gridQ Δ hΔ x)| ≤ kappa * Δ / 2 := by
  have hlip := lip_energy_quantization E kappa hdiff hnorm x
    (Hagi.Energy.gridQ Δ hΔ)
  have hq := Hagi.Energy.gridQ_error Δ hΔ x
  rw [show ((Hagi.Energy.gridQ Δ hΔ x) - x) = -(x - (Hagi.Energy.gridQ Δ hΔ x)) from by ring] at hq
  rw [abs_neg] at hq
  have h1 : kappa * ‖x - Hagi.Energy.gridQ Δ hΔ x‖ ≤ kappa * (Δ / 2) :=
    mul_le_mul_of_nonneg_left hq hkappa
  rw [Real.norm_eq_abs] at h1
  rw [Real.norm_eq_abs] at hlip
  exact le_trans hlip (by linarith)




/-- МОСТ (CorePremises, компонент 8): если энергия после
шага joint определяется РЕАЛЬНОЙ функцией потерь
E(params − η•stepDir) с L-липшицевым градиентом, а
производная по направлению представлена градиентом
состояния, то эмпирическая предпосылка гладкости
CorePremises ВЫВОДИТСЯ из операции + монотонности энергий
стадий (E(params) ≤ mergeEnergy). -/
theorem core_premises_joint_operational
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (E : X → ℝ) (S : Hagi.System.GrowthState X)
    (hdiff : ∀ w : X, HasFDerivAt E (fderiv ℝ E w) w)
    (hsmooth : ∀ x y : X, ‖fderiv ℝ E y - fderiv ℝ E x‖
      ≤ S.sp.L * ‖y - x‖)
    (hgcont : Continuous fun t : ℝ => fderiv ℝ E
      (S.params + t • (-(S.sp.eta)•S.stepDir))
      (-(S.sp.eta)•S.stepDir))
    (hgrad : fderiv ℝ E S.params S.stepDir
      = ⟪S.grad, S.stepDir⟫_ℝ)
    (heta : 0 ≤ S.sp.eta)
    (hE : E S.params ≤ S.effects.mergeEnergy) :
    E (S.params - S.sp.eta • S.stepDir)
      ≤ S.effects.mergeEnergy
        - S.sp.eta * ⟪S.grad, S.stepDir⟫_ℝ
        + S.sp.L * S.sp.eta ^ 2 * ‖S.stepDir‖ ^ 2 / 2 := by
  have h := joint_emp_smooth_derived E S.params S.stepDir
    S.sp.L S.sp.eta heta hdiff hsmooth hgcont
  rw [hgrad] at h
  linarith [h, hE]




/-- МОСТ (CorePremises, компонент 13): граница энергии
сжатия ВЫВОДИТСЯ из реального квантования gridQ:
при compressEnergy = E(gridQ Δ x), jointEnergy ≥ E x,
quantErr = |x − gridQ Δ x| (фактическая ошибка сетки),
s = 1 выполнено compressEnergy − jointEnergy ≤ κ·s·quantErr. -/
theorem core_premises_compress_operational
    (E : ℝ → ℝ) (kappa : ℝ)
    (hdiff : ∀ x : ℝ, HasFDerivAt E (fderiv ℝ E x) x)
    (hnorm : ∀ x : ℝ, ‖fderiv ℝ E x‖ ≤ kappa)
    (Δ : ℝ) (hΔ : 0 < Δ) (x jointEnergy : ℝ)
    (hjoint : E x ≤ jointEnergy) :
    E (Hagi.Energy.gridQ Δ hΔ x) - jointEnergy
      ≤ kappa * 1 * |x - Hagi.Energy.gridQ Δ hΔ x| := by
  have hlip := lip_energy_quantization E kappa hdiff hnorm x
    (Hagi.Energy.gridQ Δ hΔ)
  rw [Real.norm_eq_abs] at hlip
  have hupper : E (Hagi.Energy.gridQ Δ hΔ x) - E x
      ≤ kappa * |x - Hagi.Energy.gridQ Δ hΔ x| := by
    have := abs_sub_le_iff.mp hlip
    linarith [this.2]
  have h' : kappa * 1 * |x - Hagi.Energy.gridQ Δ hΔ x|
      = kappa * |x - Hagi.Energy.gridQ Δ hΔ x| := by ring
  rw [h']
  linarith [hupper, hjoint]

/-- Локальный остаток CE/якобиана даёт в точности скалярное обязательство
гладкости существующего закона потенциала joint из `GrowthState`. -/
theorem potential_joint_of_ceOneHot_jacobian_remainder
    {X V : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype V] [Nonempty V]
    (S : Hagi.System.GrowthState X) (f : X → V → ℝ)
    (J : X →L[ℝ] (V → ℝ)) (y : V) (r R ρ : ℝ)
    (hf : HasFDerivAt f J S.params)
    (hgrad : ∀ z, fderiv ℝ (fun w => Hagi.ceOneHot y (f w)) S.params z =
      ⟪S.grad, z⟫_ℝ)
    (hRminus : ∀ u v, -(J S.stepDir u - J S.stepDir v) ≤ R)
    (hrem : ∀ w ∈ Metric.closedBall S.params r,
      ‖f w - f S.params - J (w - S.params)‖ ≤ ρ * ‖w - S.params‖ ^ 2)
    (hD : S.stepDir ≠ 0)
    (hdescent : ‖S.stepDir‖ ^ 2 ≤ ⟪S.grad, S.stepDir⟫_ℝ)
    (hL : 0 < S.sp.L)
    (hLdef : S.sp.L = 2 * (R ^ 2 / 8 + 2 * ρ * ‖S.stepDir‖ ^ 2) /
      ‖S.stepDir‖ ^ 2)
    (heta0 : 0 ≤ S.sp.eta) (hetaL : S.sp.eta ≤ 1 / S.sp.L)
    (hcap : S.sp.eta * ‖S.stepDir‖ ≤ r)
    (hCEold : S.energy = Hagi.ceOneHot y (f S.params))
    (hCEnew : S.effects.jointEnergy =
      Hagi.ceOneHot y (f (S.params - S.sp.eta • S.stepDir))) :
    Hagi.System.potential (Hagi.System.joint S) - Hagi.System.potential S ≤
      -Hagi.System.gainJoint S + Hagi.System.riskJoint S := by
  have hA : ⟪S.grad, S.stepDir⟫_ℝ =
      -(fderiv ℝ (fun w => Hagi.ceOneHot y (f w)) S.params (-S.stepDir)) := by
    rw [hgrad (-S.stepDir), inner_neg_right, neg_neg]
  have hR : ∀ u v, J (-S.stepDir) u - J (-S.stepDir) v ≤ R := by
    intro u v
    calc
      J (-S.stepDir) u - J (-S.stepDir) v =
          -(J S.stepDir u - J S.stepDir v) := by
        simp only [map_neg, Pi.neg_apply]
        ring
      _ ≤ R := hRminus u v
  have hcapNeg : S.sp.eta * ‖-S.stepDir‖ ≤ r := by
    rw [norm_neg]
    exact hcap
  have hmajor :=
    Hagi.Model.CEJacobianMajorizer.ceOneHot_local_line_majorize_of_jacobian_remainder
      (f := f) (J := J) (θ := S.params) (d := -S.stepDir) (y := y)
      (r := r) (R := R) (ρ := ρ) (A := ⟪S.grad, S.stepDir⟫_ℝ)
      (η := S.sp.eta) (hf := hf) (hA := hA) (hR := hR) (hrem := hrem)
      (hη := heta0) (hcap := hcapNeg)
  have hendpoint : S.params + S.sp.eta • (-S.stepDir) =
      S.params - S.sp.eta • S.stepDir := by
    rw [smul_neg, sub_eq_add_neg]
  rw [hendpoint] at hmajor
  rw [norm_neg] at hmajor
  have hN : ‖S.stepDir‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hD)
  have hquadratic :
      S.sp.L * S.sp.eta ^ 2 * ‖S.stepDir‖ ^ 2 / 2 =
        S.sp.eta ^ 2 * (R ^ 2 / 8 + 2 * ρ * ‖S.stepDir‖ ^ 2) := by
    rw [hLdef]
    calc
      2 * (R ^ 2 / 8 + 2 * ρ * ‖S.stepDir‖ ^ 2) / ‖S.stepDir‖ ^ 2 *
          S.sp.eta ^ 2 * ‖S.stepDir‖ ^ 2 / 2 =
        (‖S.stepDir‖ ^ 2 / ‖S.stepDir‖ ^ 2) * S.sp.eta ^ 2 *
          (R ^ 2 / 8 + 2 * ρ * ‖S.stepDir‖ ^ 2) := by ring
      _ = _ := by rw [div_self hN, one_mul]
  refine Hagi.System.potential_joint S hL hetaL heta0 hdescent ?_
  calc
    S.effects.jointEnergy =
        Hagi.ceOneHot y (f (S.params - S.sp.eta • S.stepDir)) := hCEnew
    _ ≤ Hagi.ceOneHot y (f S.params) - S.sp.eta * ⟪S.grad, S.stepDir⟫_ℝ +
        S.sp.eta ^ 2 * (R ^ 2 / 8 + 2 * ρ * ‖S.stepDir‖ ^ 2) := hmajor
    _ = S.energy - S.sp.eta * ⟪S.grad, S.stepDir⟫_ℝ +
        S.sp.L * S.sp.eta ^ 2 * ‖S.stepDir‖ ^ 2 / 2 := by
      rw [← hCEold, hquadratic]

/-- Точечный конечный лог-линейный мажорант CE в реальном состоянии `joint`
даёт существующую оценку потенциала joint. Отождествления направления невязки,
градиента, кривизны и старого/нового CE — явные посылки; это не
глобальное утверждение Липшица или PL, не теорема сходимости и не строгий спуск. -/
theorem potential_joint_of_ceLinear_residualDirection
    {V : Type} [Fintype V] [Nonempty V] {d : ℕ}
    (S : Hagi.System.GrowthState (EuclideanSpace ℝ (Fin d)))
    (X : Matrix V (Fin d) ℝ) (t : V)
    (hstep : S.stepDir = -Hagi.Model.ceDirection X S.params t)
    (hgrad : S.grad = S.stepDir)
    (hL : 0 < S.sp.L)
    (hLdef : S.sp.L = (Hagi.Model.CEGroupedScale.featureAbsSum X) ^ 2)
    (heta : S.sp.eta ≤ 1 / S.sp.L) (heta0 : 0 ≤ S.sp.eta)
    (hCEold : S.energy = Hagi.ceOneHot t (Hagi.Model.ceLogits X S.params))
    (hCEnew : S.effects.jointEnergy =
      Hagi.ceOneHot t (Hagi.Model.ceLogits X (Hagi.System.joint S).params)) :
    Hagi.System.potential (Hagi.System.joint S) - Hagi.System.potential S ≤
      -Hagi.System.gainJoint S + Hagi.System.riskJoint S := by
  have hjoint : (Hagi.System.joint S).params =
      Hagi.Model.ceNextParameters X S.params t S.sp.eta := by
    change S.params - S.sp.eta • S.stepDir = _
    rw [hstep]
    simp [Hagi.Model.ceNextParameters]
  have hnorm : ‖S.stepDir‖ ^ 2 =
      Hagi.Model.ceAlignment X S.params t := by
    rw [hstep, norm_neg, EuclideanSpace.real_norm_sq_eq]
    unfold Hagi.Model.ceAlignment
    apply Finset.sum_congr rfl
    intro j _hj
    rw [show (Hagi.Model.ceDirection X S.params t) j =
      -Hagi.Model.residualTranspose X S.params t j from
        Hagi.Model.ceDirection_ofLp X S.params t j]
    ring
  have hnormStep : ‖S.stepDir‖ ^ 2 =
      ‖Hagi.Model.ceDirection X S.params t‖ ^ 2 := by
    rw [hstep, norm_neg]
  have hdescent : ‖S.stepDir‖ ^ 2 ≤ ⟪S.grad, S.stepDir⟫_ℝ := by
    rw [hgrad, real_inner_self_eq_norm_sq]
  have hinner : ⟪S.grad, S.stepDir⟫_ℝ =
      Hagi.Model.ceAlignment X S.params t := by
    rw [hgrad, real_inner_self_eq_norm_sq]
    exact hnorm
  have hrange0 :=
    Hagi.Model.BatchCEDescent.dirRange_sq_le_batchFeatureRangeCoefficient_mul_norm_sq
      (X := fun _ : Fin 1 => X)
      (D := Hagi.Model.ceDirection X S.params t) (0 : Fin 1)
  have hrange : (Hagi.Model.ceStepRange X S.params t) ^ 2 ≤
      4 * (Hagi.Model.CEGroupedScale.featureAbsSum X) ^ 2 *
        ‖Hagi.Model.ceDirection X S.params t‖ ^ 2 := by
    simpa [Hagi.Model.ceStepRange,
      Hagi.Model.BatchCEDescent.dirRange,
      Hagi.Model.BatchCEDescent.batchFeatureRangeCoefficient] using hrange0
  have hquad : (S.sp.eta * Hagi.Model.ceStepRange X S.params t) ^ 2 / 8 ≤
      (Hagi.Model.CEGroupedScale.featureAbsSum X) ^ 2 * S.sp.eta ^ 2 *
        ‖Hagi.Model.ceDirection X S.params t‖ ^ 2 / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hrange (sq_nonneg S.sp.eta)
    calc
      (S.sp.eta * Hagi.Model.ceStepRange X S.params t) ^ 2 / 8 =
          S.sp.eta ^ 2 * (Hagi.Model.ceStepRange X S.params t) ^ 2 / 8 := by ring
      _ ≤ S.sp.eta ^ 2 *
          (4 * (Hagi.Model.CEGroupedScale.featureAbsSum X) ^ 2 *
            ‖Hagi.Model.ceDirection X S.params t‖ ^ 2) / 8 :=
        div_le_div_of_nonneg_right hmul (by norm_num)
      _ = (Hagi.Model.CEGroupedScale.featureAbsSum X) ^ 2 * S.sp.eta ^ 2 *
          ‖Hagi.Model.ceDirection X S.params t‖ ^ 2 / 2 := by ring
  have hCEnew' : S.effects.jointEnergy =
      Hagi.ceOneHot t (Hagi.Model.ceNextLogits X S.params t S.sp.eta) := by
    rw [hjoint] at hCEnew
    exact hCEnew
  refine Hagi.System.potential_joint S hL heta heta0 hdescent ?_
  calc
    S.effects.jointEnergy =
        Hagi.ceOneHot t (Hagi.Model.ceNextLogits X S.params t S.sp.eta) := hCEnew'
    _ ≤ Hagi.ceOneHot t (Hagi.Model.ceLogits X S.params) -
        S.sp.eta * Hagi.Model.ceAlignment X S.params t +
          (S.sp.eta * Hagi.Model.ceStepRange X S.params t) ^ 2 / 8 :=
      Hagi.Model.ceOneHot_next_le X S.params t heta0
    _ ≤ Hagi.ceOneHot t (Hagi.Model.ceLogits X S.params) -
        S.sp.eta * ⟪S.grad, S.stepDir⟫_ℝ +
          (Hagi.Model.CEGroupedScale.featureAbsSum X) ^ 2 * S.sp.eta ^ 2 *
            ‖Hagi.Model.ceDirection X S.params t‖ ^ 2 / 2 := by
      rw [← hinner]
      linarith only [hquad]
    _ = S.energy - S.sp.eta * ⟪S.grad, S.stepDir⟫_ℝ +
        S.sp.L * S.sp.eta ^ 2 * ‖S.stepDir‖ ^ 2 / 2 := by
      rw [← hCEold, hLdef, hnormStep]

/-! ## Связка точного диапазона -/

/-- Квадрат точного диапазона логитов одного примера оценивается той же
константой массы признаков, что и `ceStepRange`: транзитивность
`ceStepLogitRange_le_ceStepRange` через батчевую оценку коэффициента
признаков. -/
theorem ceStepLogitRange_sq_le_featureMass_sq_norm_sq
    {V : Type} [Fintype V] [Nonempty V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d)) (t : V) :
    (Hagi.Model.ceStepLogitRange X θ t) ^ 2 ≤
      4 * (Hagi.Model.CEGroupedScale.featureAbsSum X) ^ 2 *
        ‖Hagi.Model.ceDirection X θ t‖ ^ 2 := by
  have hrange0 :=
    Hagi.Model.BatchCEDescent.dirRange_sq_le_batchFeatureRangeCoefficient_mul_norm_sq
      (X := fun _ : Fin 1 => X) (D := Hagi.Model.ceDirection X θ t) (0 : Fin 1)
  have hrange : (Hagi.Model.ceStepRange X θ t) ^ 2 ≤
      4 * (Hagi.Model.CEGroupedScale.featureAbsSum X) ^ 2 *
        ‖Hagi.Model.ceDirection X θ t‖ ^ 2 := by
    simpa [Hagi.Model.ceStepRange,
      Hagi.Model.BatchCEDescent.dirRange,
      Hagi.Model.BatchCEDescent.batchFeatureRangeCoefficient] using hrange0
  have hle := Hagi.Model.ceStepLogitRange_le_ceStepRange X θ t
  have hs : (Hagi.Model.ceStepLogitRange X θ t) ^ 2 ≤
      (Hagi.Model.ceStepRange X θ t) ^ 2 := by
    nlinarith [hle, sq_nonneg (Hagi.Model.ceStepLogitRange X θ t),
      Hagi.Model.ceStepLogitRange_nonneg X θ t]
  exact hs.trans hrange

/-- Квадратичный член точного мажоранта по диапазону никогда не больше
квадратичного члена движка по массе признаков: `ceStepLogitRange` ≤ `ceStepRange`
переносится через `ceStepLogitRange_sq_le_featureMass_sq_norm_sq`. -/
theorem ceStepLogitQuad_le_engine
    {V : Type} [Fintype V] [Nonempty V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d)) (t : V)
    {eta : ℝ} (heta : 0 ≤ eta) :
    (eta * Hagi.Model.ceStepLogitRange X θ t) ^ 2 / 8 ≤
      (Hagi.Model.CEGroupedScale.featureAbsSum X) ^ 2 * eta ^ 2 *
        ‖Hagi.Model.ceDirection X θ t‖ ^ 2 / 2 := by
  have hmul := mul_le_mul_of_nonneg_left
    (ceStepLogitRange_sq_le_featureMass_sq_norm_sq X θ t) (sq_nonneg eta)
  calc
    (eta * Hagi.Model.ceStepLogitRange X θ t) ^ 2 / 8 =
        eta ^ 2 * (Hagi.Model.ceStepLogitRange X θ t) ^ 2 / 8 := by ring
    _ ≤ eta ^ 2 *
        (4 * (Hagi.Model.CEGroupedScale.featureAbsSum X) ^ 2 *
          ‖Hagi.Model.ceDirection X θ t‖ ^ 2) / 8 :=
      div_le_div_of_nonneg_right hmul (by norm_num)
    _ = (Hagi.Model.CEGroupedScale.featureAbsSum X) ^ 2 * eta ^ 2 *
        ‖Hagi.Model.ceDirection X θ t‖ ^ 2 / 2 := by ring

/-- Уточнённая точечная оценка энергии joint: при тех же посылках, что
в `potential_joint_of_ceLinear_residualDirection`, реальный joint CE
ограничен ТОЧНЫМ квадратичным мажорантом по диапазону логитов (
`ceOneHot_next_le_rangeMajorizer`), квадратичный член которого никогда
не больше члена движка по `ceStepLogitQuad_le_engine`. -/
theorem jointEnergy_le_ceLinear_logitRange
    {V : Type} [Fintype V] [Nonempty V] {d : ℕ}
    (S : Hagi.System.GrowthState (EuclideanSpace ℝ (Fin d)))
    (X : Matrix V (Fin d) ℝ) (t : V)
    (hstep : S.stepDir = -Hagi.Model.ceDirection X S.params t)
    (hgrad : S.grad = S.stepDir)
    (hCEold : S.energy = Hagi.ceOneHot t (Hagi.Model.ceLogits X S.params))
    (hCEnew : S.effects.jointEnergy =
      Hagi.ceOneHot t (Hagi.Model.ceLogits X (Hagi.System.joint S).params))
    (heta0 : 0 ≤ S.sp.eta) :
    S.effects.jointEnergy ≤ S.energy -
      S.sp.eta * ⟪S.grad, S.stepDir⟫_ℝ +
      (S.sp.eta * Hagi.Model.ceStepLogitRange X S.params t) ^ 2 / 8 := by
  have hjoint : (Hagi.System.joint S).params =
      Hagi.Model.ceNextParameters X S.params t S.sp.eta := by
    change S.params - S.sp.eta • S.stepDir = _
    rw [hstep]
    simp [Hagi.Model.ceNextParameters]
  have hinner : ⟪S.grad, S.stepDir⟫_ℝ =
      Hagi.Model.ceAlignment X S.params t := by
    rw [hgrad, real_inner_self_eq_norm_sq, hstep, norm_neg,
      EuclideanSpace.real_norm_sq_eq]
    unfold Hagi.Model.ceAlignment
    apply Finset.sum_congr rfl
    intro j _hj
    rw [show (Hagi.Model.ceDirection X S.params t) j =
      -Hagi.Model.residualTranspose X S.params t j from
        Hagi.Model.ceDirection_ofLp X S.params t j]
    ring
  have hCEnew' : S.effects.jointEnergy =
      Hagi.ceOneHot t (Hagi.Model.ceNextLogits X S.params t S.sp.eta) := by
    rw [hjoint] at hCEnew
    exact hCEnew
  calc
    S.effects.jointEnergy =
        Hagi.ceOneHot t (Hagi.Model.ceNextLogits X S.params t S.sp.eta) := hCEnew'
    _ ≤ Hagi.ceOneHot t (Hagi.Model.ceLogits X S.params) -
        S.sp.eta * Hagi.Model.ceAlignment X S.params t +
          (S.sp.eta * Hagi.Model.ceStepLogitRange X S.params t) ^ 2 / 8 :=
      Hagi.Model.ceOneHot_next_le_rangeMajorizer X S.params t heta0
    _ ≤ Hagi.ceOneHot t (Hagi.Model.ceLogits X S.params) -
        S.sp.eta * ⟪S.grad, S.stepDir⟫_ℝ +
          (S.sp.eta * Hagi.Model.ceStepLogitRange X S.params t) ^ 2 / 8 := by
      rw [hinner]
    _ = S.energy -
        S.sp.eta * ⟪S.grad, S.stepDir⟫_ℝ +
          (S.sp.eta * Hagi.Model.ceStepLogitRange X S.params t) ^ 2 / 8 := by
      rw [hCEold]

end Hagi.Unified
