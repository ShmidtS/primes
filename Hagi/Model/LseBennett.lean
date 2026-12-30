/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Model.LseLine
import Hagi.Model.BennettLine
import Hagi.Model.RangeThirdMoment
import Hagi.Model.SoftmaxPerturb
import Hagi.Math.Info.InfoCore

/-!
# LseBennett — нелинейная мажоранта Беннетта для перекрёстной энтропии

Внешний аудит (пункт B): нелинейная мажоранта выигрывает у классической квадратичной
(`V·η²/2`) при `V ≪ M²` — измерено: медиана ×3.68 на softmax-логитах (256 классов).
Здесь цепочка замкнута: производные log-sum-exp — моменты направления под softmax-весами
(`LseLine`), посылка самосогласования — точная оценка `|μ₃| ≤ M·Var` (`RangeThirdMoment`),
ядро — `BennettLine.bennett_majorant_line`.

Формализовано (без новых аксиом):
* `lse_self_concordant` — `|φ'''(t)| ≤ M·φ''(t)` вдоль прямой, `M` — размах направления;
* `lse_bennett_step` — **теорема о шаге**: `φ(η) − φ(0) − η·φ'(0) ≤ (V/M²)(e^{ηM} − 1 − ηM)`,
  `V = φ''(0)` (дисперсия), `M = max b − min b`.
* `log_lseM_eq_lse` — связь с `Hagi.lse`;
* `batch_lse_bennett_step` — сумма по батчу с поточечными `V_x`, `M_x` (без остатка ствола).
* `ce_bennett_step_of_remainder` — **полный сертификат шага**: нелинейная мажоранта плюс
  остаток ствола `2b` (`b` — поточечная граница невязки логитов в конце шага).
-/


open Set

namespace Hagi.Model.LseBennett

open Hagi.Model.LseLine

/-- **Самосогласование log-sum-exp вдоль прямой:** `|φ'''| ≤ M·φ''`, где `M` — размах
направления `b`. Следует из того, что `φ''` и `φ'''` — дисперсия и третий центральный момент
`b` под softmax-весами, и `third_central_moment_le_range`. -/
theorem lse_self_concordant {V : Type*} [Fintype V] [Nonempty V] (a b : V → ℝ) (t : ℝ)
    (c d : ℝ) (hM : ∀ v, c ≤ b v ∧ b v ≤ d) :
    |(lseN' a b t * lseM a b 0 t ^ 2 - lseN a b t * (2 * lseM a b 0 t * lseM a b 1 t))
        / lseM a b 0 t ^ 4|
      ≤ (d - c) * (lseN a b t / lseM a b 0 t ^ 2) := by
  have hpos : 0 < lseM a b 0 t := by
    unfold lseM
    simpa using Hagi.Core.exp_sum_pos (fun v => a v + t * b v)
  have hp0 : ∀ v, 0 ≤ lseP a b t v := fun v =>
    div_nonneg (Real.exp_pos _).le hpos.le
  have hp1 : ∑ v, lseP a b t v = 1 := sum_lseP_one hpos
  have hμ : lseMu a b t = ∑ v, lseP a b t v * b v := by
    rw [lseMu, ← sum_lseP_pow 1]
    apply Finset.sum_congr rfl
    intro v _
    rw [pow_one]
  have h := Hagi.Model.RangeThirdMoment.third_central_moment_le_range
    (lseP a b t) b c d (lseMu a b t) hp0 hp1 hM hμ
  rw [lseG3_eq_central_third hpos, lseG2_eq_central_second hpos]
  exact h

/-- **Нелинейная мажоранта Беннетта для перекрёстной энтропии (log-sum-exp) вдоль прямой.**
Для `φ(η) = ln Σ_v e^{a v + η·b v}` при `η ≥ 0` и размахе `M = max b − min b`:
`φ(η) − φ(0) − η·φ'(0) ≤ (V/M²)(e^{ηM} − 1 − ηM)`, где `V = φ''(0)` — дисперсия `b` под
softmax-весами в точке 0, `φ'(0) = Σ p b`. Это экземпляр `bennett_majorant_line`:
классическая мажоранта `V·η²/2` — касательная к правой части в нуле. -/
theorem lse_bennett_step {V : Type*} [Fintype V] [Nonempty V] (a b : V → ℝ) (η c d : ℝ)
    (hη : 0 ≤ η) (hM : 0 < d - c) (hMbd : ∀ v, c ≤ b v ∧ b v ≤ d) :
    Real.log (lseM a b 0 η) - Real.log (lseM a b 0 0) - η * (lseM a b 1 0 / lseM a b 0 0)
      ≤ Hagi.Model.BennettLine.bennettU (lseN a b 0 / lseM a b 0 0 ^ 2) (d - c) η := by
  have hpos : ∀ t, 0 < lseM a b 0 t := by
    intro t
    unfold lseM
    simpa using Hagi.Core.exp_sum_pos (fun v => a v + t * b v)
  -- φ' = S₁/S₀
  have hf : ∀ t ∈ Icc 0 η, HasDerivAt (fun t => Real.log (lseM a b 0 t))
      (lseM a b 1 t / lseM a b 0 t) t := by
    intro t _
    have h := (hasDerivAt_lseM (a := a) (b := b) 0 t).log (ne_of_gt (hpos t))
    convert h using 1
  -- φ'' = N/S₀²
  have hF : ∀ t ∈ Icc 0 η,
      HasDerivAt (fun t => lseM a b 1 t / lseM a b 0 t) (lseN a b t / lseM a b 0 t ^ 2) t := by
    intro t _
    have h1 := hasDerivAt_lseM (a := a) (b := b) 1 t
    have h2 := hasDerivAt_lseM (a := a) (b := b) 0 t
    have h := h1.div h2 (ne_of_gt (hpos t))
    unfold lseN
    convert h using 1
  -- φ''' = (N'S₀² − 2NS₀S₁)/S₀⁴
  have hG : ∀ t ∈ Ioo 0 η,
      HasDerivAt (fun t => lseN a b t / lseM a b 0 t ^ 2)
        ((lseN' a b t * lseM a b 0 t ^ 2 - lseN a b t * (2 * lseM a b 0 t * lseM a b 1 t))
          / lseM a b 0 t ^ 4) t := by
    intro t _
    exact hasDerivAt_lse_line_third t (hpos t)
  have hGC : ContinuousOn (fun t => lseN a b t / lseM a b 0 t ^ 2) (Icc 0 η) := by
    intro t ht
    exact (hasDerivAt_lse_line_third t (hpos t)).continuousAt.continuousWithinAt
  have h3 : ∀ t ∈ Ioo 0 η,
      |(lseN' a b t * lseM a b 0 t ^ 2 - lseN a b t * (2 * lseM a b 0 t * lseM a b 1 t))
          / lseM a b 0 t ^ 4|
        ≤ (d - c) * (lseN a b t / lseM a b 0 t ^ 2) := fun t _ =>
    lse_self_concordant a b t c d hMbd
  exact Hagi.Model.BennettLine.bennett_majorant_line hM hη hf hF hG hGC h3 rfl

/-- Связь линейной формы с `Hagi.lse`: `ln S₀(t) = lse (a + t • b)`. -/
theorem log_lseM_eq_lse {V : Type*} [Fintype V] (a b : V → ℝ) (t : ℝ) :
    Real.log (Hagi.Model.LseLine.lseM a b 0 t) = Hagi.lse (fun v => a v + t * b v) := by
  unfold Hagi.lse Hagi.Model.LseLine.lseM
  apply congrArg Real.log
  apply Finset.sum_congr rfl
  intro v _
  simp only [pow_zero, one_mul]

/-- **Батчевый шаг с нелинейной мажорантой (без остатка ствола).** Для примеров
`(a x, d x)`, `x ∈ Ι`: `Σ_x [lse(a_x + η d_x) − lse a_x] − η·Σ_x μ_x ≤ Σ_x U(V_x, M_x, η)`,
где `V_x` — дисперсия `d_x` под softmax-весами примера, `M_x` — его размах. -/
theorem batch_lse_bennett_step {ι V : Type*} [Fintype ι] [Fintype V] [Nonempty V]
    (a d : ι → V → ℝ) (η : ℝ) (c : ι → ℝ) (e : ι → ℝ)
    (hη : 0 ≤ η) (hM : ∀ x, 0 < e x - c x) (hMbd : ∀ x v, c x ≤ d x v ∧ d x v ≤ e x) :
    (∑ x, Hagi.lse (fun v => a x v + η * d x v))
        - (∑ x, Hagi.lse (a x))
        - η * ∑ x, (Hagi.Model.LseLine.lseM (a x) (d x) 1 0 / Hagi.Model.LseLine.lseM (a x) (d x) 0 0)
      ≤ ∑ x, Hagi.Model.BennettLine.bennettU
          (Hagi.Model.LseLine.lseN (a x) (d x) 0 / Hagi.Model.LseLine.lseM (a x) (d x) 0 0 ^ 2)
          (e x - c x) η := by
  have hterm : ∀ x : ι, Hagi.lse (fun v => a x v + η * d x v) - Hagi.lse (a x)
      - η * (Hagi.Model.LseLine.lseM (a x) (d x) 1 0 / Hagi.Model.LseLine.lseM (a x) (d x) 0 0)
      ≤ Hagi.Model.BennettLine.bennettU
          (Hagi.Model.LseLine.lseN (a x) (d x) 0 / Hagi.Model.LseLine.lseM (a x) (d x) 0 0 ^ 2)
          (e x - c x) η := by
    intro x
    rw [← log_lseM_eq_lse (a x) (d x) η]
    have h0 : Hagi.lse (a x) = Real.log (Hagi.Model.LseLine.lseM (a x) (d x) 0 0) := by
      rw [log_lseM_eq_lse]
      congr 1
      funext v
      simp
    rw [h0]
    exact lse_bennett_step (a x) (d x) η (c x) (e x) hη (hM x) (hMbd x)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (f := fun x => Hagi.lse (fun v => a x v + η * d x v)
      - Hagi.lse (a x)
      - η * (Hagi.Model.LseLine.lseM (a x) (d x) 1 0 / Hagi.Model.LseLine.lseM (a x) (d x) 0 0))
    (g := fun x => Hagi.Model.BennettLine.bennettU
      (Hagi.Model.LseLine.lseN (a x) (d x) 0 / Hagi.Model.LseLine.lseM (a x) (d x) 0 0 ^ 2) (e x - c x) η)
    (fun x _ => hterm x)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  exact hsum

/-- **Сертифицированный шаг по перекрёстной энтропии: нелинейная мажоранта + остаток ствола.**
Логиты `z = f θ`, направление сдвига логитов `w = J d`. Если остаток в конце шага
`‖f(θ+ηd) − z − η•w‖ ≤ b`, то
`CE(y, f(θ+ηd)) ≤ CE(y, z) − η·A + U(V, M, η) + 2b`,
где `A = w y − Σ p·w` (`p = softmax z`), `V` — дисперсия `w` под `p`, `M = e − c` — размах `w`. -/
theorem ce_bennett_step_of_remainder {V : Type} [Fintype V] [Nonempty V]
    (z w r : V → ℝ) (y : V) (b η c e : ℝ)
    (hbb : ∀ v, |r v| ≤ b) (hη : 0 ≤ η) (hM : 0 < e - c)
    (hMbd : ∀ v, c ≤ w v ∧ w v ≤ e) :
    Hagi.ceOneHot y (fun v => z v + η * w v + r v) ≤ Hagi.ceOneHot y z
        - η * (w y - ∑ v, Hagi.Model.LseLine.lseP z w 0 v * w v)
        + Hagi.Model.BennettLine.bennettU
            (Hagi.Model.LseLine.lseN z w 0 / Hagi.Model.LseLine.lseM z w 0 0 ^ 2) (e - c) η
        + 2 * b := by
  classical
  have hl : Hagi.lse (fun v => z v + η * w v + r v) ≤ Hagi.lse (fun v => z v + η * w v) + b := by
    have h := Hagi.Model.SoftmaxPerturb.lse_lipschitz_inf (fun v => z v + η * w v)
      (fun v => z v + η * w v + r v) b (by
        intro i
        have hE : (z i + η * w i + r i) - (z i + η * w i) = r i := by ring
        rw [hE]
        exact hbb i)
    -- мост `SoftmaxPerturb.lse = Hagi.lse` больше не нужен: определение `lse` теперь
    -- ОДНО (канон `Hagi.Core.lse` в `Math/Info/InfoCore`), поэтому обе стороны совпадают
    -- по определению и `simp`-переписывание стало пустым (было `rfl` + `simp only [hE]`).
    have h' := (abs_le.mp h).2
    linarith [h']
  have hy : -(z y + η * w y + r y) ≤ -(z y + η * w y) + b := by
    have h := (abs_le.mp (hbb y)).1
    linarith
  have hben := lse_bennett_step z w η c e hη hM hMbd
  have hmu : Hagi.Model.LseLine.lseM z w 1 0 / Hagi.Model.LseLine.lseM z w 0 0
      = ∑ v, Hagi.Model.LseLine.lseP z w 0 v * w v := by
    rw [← Hagi.Model.LseLine.sum_lseP_pow 1]
    apply Finset.sum_congr rfl
    intro v _
    rw [pow_one]
  rw [hmu, log_lseM_eq_lse z w η, log_lseM_eq_lse z w 0] at hben
  have h0 : (fun v => z v + 0 * w v) = z := by
    funext v
    simp
  rw [h0] at hben
  unfold Hagi.ceOneHot
  have hlin : Hagi.lse (fun v => z v + η * w v) + b + (-(z y + η * w y) + b)
      = (Hagi.lse z - z y) + (Hagi.lse (fun v => z v + η * w v) - Hagi.lse z
          - η * (∑ v, Hagi.Model.LseLine.lseP z w 0 v * w v))
        - η * (w y - ∑ v, Hagi.Model.LseLine.lseP z w 0 v * w v) + 2 * b := by
    ring
  calc Hagi.lse (fun v => z v + η * w v + r v) - (z y + η * w y + r y)
      ≤ Hagi.lse (fun v => z v + η * w v) + b + (-(z y + η * w y) + b) :=
        add_le_add hl hy
    _ = _ := hlin
    _ ≤ _ := by linarith [hben]

end Hagi.Model.LseBennett
