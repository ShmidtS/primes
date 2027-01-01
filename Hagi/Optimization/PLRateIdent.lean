/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib
import Hagi.Math.Info.InfoCore
import Hagi.Optimization.PLRate

/-!
# PLRateIdent — гладкость линейной head и сублинейные скорости O(1/T), SGD (P2-400)

Вторая половина `Hagi.Optimization.PLRate` (P2-386): «Часть 3» (гладкость
линейной head: `ceSmoothL`, `ceGrad`, `ce_smooth_ident`), «Часть 4»
(сублинейная скорость O(1/T) без PL, шумовой пол SGD, оптимальный шаг, мини-батч).
-/

open scoped Matrix InnerProductSpace

namespace Hagi.Optimization.PLRate



/-! ## Часть 3: посылка гладкости закрыта для линейной head

Лемма спуска для `θ ↦ Hagi.ceOneHot t (X *ᵥ θ)` на
`EuclideanSpace ℝ (Fin d)` с константой энергии строк
`ceSmoothL X = ∑ v ∑ j X v j ^ 2` (типа Фробениуса: однообразцовый
аналог гладкости по геометрии данных
`(1/n) ∑ ‖φ(xᵢ)‖²`, здесь ненормированной).  Градиентный функционал
совпадает с направлением производной
`CEGradient.fderiv_ceOneHot_mulVec` (`Xᵀ (softmax (Xθ) − oneHot t)`).
-/

section IdentSmoothness

variable {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] {d : ℕ}

/-- Константа гладкости по энергии строк для линейной head: сумма
квадратов норм строк матрицы признаков `X`. -/
def ceSmoothL (X : Matrix V (Fin d) ℝ) : ℝ := ∑ v, ∑ j, X v j * X v j

/-- Градиент `θ ↦ ceOneHot t (X *ᵥ θ)` в пространстве параметров:
`Xᵀ (softmax (Xθ) − oneHot t)`. -/
noncomputable def ceGrad (X : Matrix V (Fin d) ℝ) (t : V)
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j => ∑ v, (Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v
    - if v = t then 1 else 0) * X v j)

/-- Мост внутреннего произведения: внутреннее произведение с `ceGrad` — это
спаривание softmax-минус-onehot с `X *ᵥ Δ` (направление
`CEGradient.fderiv_ceOneHot_mulVec`). -/
theorem ceGrad_inner (X : Matrix V (Fin d) ℝ) (t : V)
    (θ Δ : EuclideanSpace ℝ (Fin d)) :
    ⟪ceGrad X t θ, Δ⟫_ℝ = ∑ v, (Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v
      - if v = t then 1 else 0) * (X *ᵥ Δ.ofLp) v := by
  simp only [ceGrad, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun v _ =>
    Finset.sum_congr rfl (fun j _ => by ring))

/-- Оценка энергии строк на отображение признаков: `‖X *ᵥ h‖² ≤ ceSmoothL X * ‖h‖²`
(форма явной суммы), по Коши–Буняковскому для каждой строки. -/
theorem feature_map_sq_le (X : Matrix V (Fin d) ℝ)
    (h : EuclideanSpace ℝ (Fin d)) :
    ∑ v, (X *ᵥ h.ofLp) v * (X *ᵥ h.ofLp) v
      ≤ ceSmoothL X * ∑ j, h.ofLp j * h.ofLp j := by
  have hrow : ∀ v : V, (X *ᵥ h.ofLp) v * (X *ᵥ h.ofLp) v
      ≤ (∑ j, X v j * X v j) * ∑ j, h.ofLp j * h.ofLp j := by
    intro v
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ)
      (fun j => X v j) (fun j => h.ofLp j)
    have hexp : (X *ᵥ h.ofLp) v = ∑ j, X v j * h.ofLp j := by
      simp [Matrix.mulVec, dotProduct]
    rw [hexp, show (∑ j, X v j * h.ofLp j) * (∑ j, X v j * h.ofLp j)
        = (∑ j, X v j * h.ofLp j) ^ 2 from by ring]
    have h2 : (∑ j, X v j * X v j) = ∑ j, X v j ^ 2 :=
      Finset.sum_congr rfl (fun j _ => by ring)
    have h3 : ∑ j, h.ofLp j * h.ofLp j = ∑ j, h.ofLp j ^ 2 :=
      Finset.sum_congr rfl (fun j _ => by ring)
    rw [h2, h3]
    exact hcs
  calc ∑ v, (X *ᵥ h.ofLp) v * (X *ᵥ h.ofLp) v
      ≤ ∑ v, (∑ j, X v j * X v j) * ∑ j, h.ofLp j * h.ofLp j :=
        Finset.sum_le_sum (fun v _ => hrow v)
    _ = ceSmoothL X * ∑ j, h.ofLp j * h.ofLp j := by
        rw [ceSmoothL, ← Finset.sum_mul]

/-- **Лемма спуска для CE линейной head**: посылка
гладкости `ce_global_convergence` выведена, а не предположена — с
константой энергии строк `ceSmoothL X` из геометрии данных `X`. -/
theorem ce_smooth_ident (X : Matrix V (Fin d) ℝ) (t : V)
    (θ θ' : EuclideanSpace ℝ (Fin d)) :
    Hagi.ceOneHot t (X *ᵥ θ'.ofLp)
      ≤ Hagi.ceOneHot t (X *ᵥ θ.ofLp) + ⟪ceGrad X t θ, θ' - θ⟫_ℝ
        + ceSmoothL X / 2 * ‖θ' - θ‖ ^ 2 := by
  have hsplit : ∀ w : EuclideanSpace ℝ (Fin d),
      Hagi.ceOneHot t (X *ᵥ w.ofLp)
        = Hagi.lse (X *ᵥ w.ofLp) - (X *ᵥ w.ofLp) t := fun _ => rfl
  have hadd : X *ᵥ θ'.ofLp = X *ᵥ θ.ofLp + X *ᵥ (θ' - θ).ofLp := by
    have h1 : (θ' - θ).ofLp = θ'.ofLp - θ.ofLp := by
      simp [WithLp.ofLp_sub]
    rw [h1, Matrix.mulVec_sub]
    try ring
  have hlsed := lse_descent (X *ᵥ θ.ofLp) (X *ᵥ (θ' - θ).ofLp)
  rw [← hadd] at hlsed
  -- линейная часть точна
  have hlin : (X *ᵥ θ'.ofLp) t = (X *ᵥ θ.ofLp) t + (X *ᵥ (θ' - θ).ofLp) t := by
    rw [hadd, Pi.add_apply]
  -- мост норм
  have hnorm : ‖θ' - θ‖ ^ 2 = ∑ j, (θ' - θ).ofLp j * (θ' - θ).ofLp j := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  -- оценка отображения признаков
  have hfeat := feature_map_sq_le X (θ' - θ)
  -- спаривание softmax минус one-hot часть равно градиентному спариванию
  have hsoftpair : ∑ v, Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v
        * (X *ᵥ (θ' - θ).ofLp) v - (X *ᵥ (θ' - θ).ofLp) t
      = ∑ v, (Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v
          - if v = t then 1 else 0) * (X *ᵥ (θ' - θ).ofLp) v := by
    have hte : (X *ᵥ (θ' - θ).ofLp) t
        = ∑ v, (if v = t then 1 else 0) * (X *ᵥ (θ' - θ).ofLp) v := by
      simp
    rw [hte, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun v _ => by ring)
  -- константа гладкости поглощает норму отображения признаков
  have hsum : (∑ v, (X *ᵥ (θ' - θ).ofLp) v * (X *ᵥ (θ' - θ).ofLp) v) / 2
      ≤ ceSmoothL X / 2 * ∑ j, (θ' - θ).ofLp j * (θ' - θ).ofLp j :=
    by nlinarith [hfeat]
  -- сборка
  rw [hsplit θ', hsplit θ, hlin, ceGrad_inner X t θ (θ' - θ), hnorm]
  linarith [hlsed, hsoftpair, hsum]

/-- Энергия строк положительна тогда и только тогда, когда матрица признаков
ненулевая. -/
theorem ceSmoothL_pos (X : Matrix V (Fin d) ℝ) (hne : X ≠ 0) :
    0 < ceSmoothL X := by
  by_contra hcon
  push Not at hcon
  have hnn : 0 ≤ ceSmoothL X := Finset.sum_nonneg (fun v _ =>
    Finset.sum_nonneg (fun j _ => mul_self_nonneg _))
  have hzero : (∑ v, ∑ j, X v j * X v j : ℝ) = 0 := by
    have := le_antisymm hcon hnn
    exact this
  have hz2 : ∀ v ∈ (Finset.univ : Finset V), ∑ j, X v j * X v j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun v _ =>
      Finset.sum_nonneg (fun j _ => mul_self_nonneg _))).1 hzero
  have hall : ∀ v j, X v j = 0 := by
    intro v j
    have hv := hz2 v (Finset.mem_univ v)
    have hj2 : X v j * X v j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_self_nonneg _)).1 hv j (Finset.mem_univ j)
    nlinarith [mul_self_nonneg (X v j)]
  apply hne
  ext v j
  simp [hall v j]

set_option maxHeartbeats 400000 in
/-- **Глобальная сходимость вещественной лог-линейной head CE с закрытой
посылкой гладкости.**  Конкретизирует `ce_global_convergence`
на `E = EuclideanSpace ℝ (Fin d)` с `f θ = ceOneHot t (X *ᵥ θ)`
и градиентом `ceGrad X t` (`Xᵀ (softmax (Xθ) − oneHot t)`): посылка
леммы спуска `h_smooth` поставляется `ce_smooth_ident`
с константой геометрии данных `ceSmoothL X`.

Честный ledger посылок: PL (`h_pl`), пол loss (`h_floor`),
оптимальное значение `fstar` и условие скорости `h_rate : μ ≤ L`
остаются явными.  PL для one-hot CE не автоматична: она выполняется
при условиях реализуемости/разделимости маржинального типа (softmax
должен уметь выражать цель `t`), что — отдельная
задача формализации.  Вырожденный случай `X = 0` (постоянный loss,
`L = 0`, размер шага `1/L` не определён) исключён `hne`. -/
theorem ce_global_convergence_ident (X : Matrix V (Fin d) ℝ) (t : V)
    (μ fstar : ℝ) (hne : X ≠ 0) (h_rate : μ ≤ ceSmoothL X)
    (h_pl : ∀ θ : EuclideanSpace ℝ (Fin d),
      2 * μ * (Hagi.ceOneHot t (X *ᵥ θ.ofLp) - fstar)
        ≤ ‖ceGrad X t θ‖ ^ 2)
    (h_floor : ∀ θ : EuclideanSpace ℝ (Fin d),
      fstar ≤ Hagi.ceOneHot t (X *ᵥ θ.ofLp))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    Hagi.ceOneHot t (X *ᵥ ((plStep (ceGrad X t) (ceSmoothL X))^[T]
        θ₀).ofLp) - fstar
      ≤ (1 - μ / ceSmoothL X) ^ T
        * (Hagi.ceOneHot t (X *ᵥ θ₀.ofLp) - fstar) := by
  refine ce_global_convergence
    (E := EuclideanSpace ℝ (Fin d))
    (fun θ => Hagi.ceOneHot t (X *ᵥ θ.ofLp)) (ceGrad X t)
    (ceSmoothL X) μ fstar ?_ ?_ ?_ ?_ ?_ θ₀ T <;>
    [exact ceSmoothL_pos X hne; exact h_rate;
     exact fun x y => ce_smooth_ident X t x y; exact h_pl; exact h_floor]


/-- **Сэндвич гладкости линейного CE-головы.** Гессиан `θ ↦ CE(Xθ)` в любой точке —
`Xᵀ diag(w) X`, где `w` — веса softmax с `w v ∈ [0, 1]` (`ce_hessian_rayleigh_le_one`).
Число Рэлея любого направления `d` (то, что измеряет код — JVP вдоль `d = −g`,
`directional_rho_ratio`) не превосходит `ceSmoothL X = ∑‖X_v‖²`: 
`∑ w v (X_v·d)² ≤ ∑ (X_v·d)² ≤ (∑‖X_v‖²)·‖d‖²` (CS по строкам). Значит `ρ ≤ L_true ≤ ceSmoothL X`:
измеренная вдоль одного направления `ρ` — нижняя граница, `ceSmoothL` — верхняя. -/
theorem rayleigh_softmax_hessian_le_frobenius {V : Type} [Fintype V]
    (X : Matrix V (Fin d) ℝ) (w : V → ℝ) (hw0 : ∀ v, 0 ≤ w v) (hw1 : ∀ v, w v ≤ 1)
    (dir : Fin d → ℝ) :
    ∑ v, w v * (∑ j, X v j * dir j) ^ 2
      ≤ (∑ v, ∑ j, X v j * X v j) * (∑ j, dir j * dir j) := by
  have hstep1 : ∑ v, w v * (∑ j, X v j * dir j) ^ 2 ≤ ∑ v, (∑ j, X v j * dir j) ^ 2 := by
    refine Finset.sum_le_sum fun v _ => ?_
    calc w v * (∑ j, X v j * dir j) ^ 2 ≤ 1 * (∑ j, X v j * dir j) ^ 2 :=
          mul_le_mul_of_nonneg_right (hw1 v) (sq_nonneg _)
      _ = (∑ j, X v j * dir j) ^ 2 := one_mul _
  have hstep2 : ∑ v, (∑ j, X v j * dir j) ^ 2
      ≤ (∑ v, ∑ j, X v j * X v j) * (∑ j, dir j * dir j) := by
    have hcs : ∀ v : V, (∑ j, X v j * dir j) ^ 2
        ≤ (∑ j, X v j * X v j) * (∑ j, dir j * dir j) := fun v =>
      by simpa [pow_two] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => X v j) (fun j => dir j)
    calc ∑ v, (∑ j, X v j * dir j) ^ 2
        ≤ ∑ v, (∑ j, X v j * X v j) * (∑ j, dir j * dir j) :=
          Finset.sum_le_sum fun v _ => hcs v
      _ = (∑ v, ∑ j, X v j * X v j) * (∑ j, dir j * dir j) := by rw [Finset.sum_mul]
  exact hstep1.trans hstep2

/-- **Сэндвич:** `ρ(d) ≤ ceSmoothL X` для ненулевого `d` — измеренная однонаправленная
гладкость (нижняя граница истинной `λ_max`) и `ceSmoothL` (верхняя граница, `ce_smooth_ident`)
стягивают `L` с двух сторон. -/
theorem smoothness_sandwich {V : Type} [Fintype V]
    (X : Matrix V (Fin d) ℝ) (w : V → ℝ) (hw0 : ∀ v, 0 ≤ w v) (hw1 : ∀ v, w v ≤ 1)
    (dir : Fin d → ℝ) (hd : ∑ j, dir j * dir j ≠ 0) :
    (∑ v, w v * (∑ j, X v j * dir j) ^ 2) / (∑ j, dir j * dir j)
      ≤ ceSmoothL X := by
  have h := rayleigh_softmax_hessian_le_frobenius X w hw0 hw1 dir
  rw [ceSmoothL]
  have hpos : 0 < ∑ j, dir j * dir j := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Ne.symm hd)
  exact (div_le_iff₀ hpos).2 (by simpa [mul_comm] using h)

end IdentSmoothness

/-! ## Часть 4: сублинейная скорость O(1/T) без PL

Классический градиентный спуск для выпуклой + L-гладкой функции (шаг `1/L`), БЕЗ
посылки Полака–Лоясиевича.  Маршрут (ср. Bubeck, *Convex Optimization:
Algorithms and Complexity*, Thm 3.3; Nesterov, *Introductory Lectures*,
§1.2.3): лемма спуска даёт `f(x⁺) ≤ f(x) − ‖∇f(x)‖²/(2L)`; выпуклость
первого порядка плюс Коши–Буняковский дают зазор субоптимальности
`δ ≤ ⟨∇f(x), x − θstar⟩ ≤ ‖∇f(x)‖·R`; отсюда нелинейная рекурсия
`δ_{t+1} ≤ δ_t − δ_t²/(2LR²)`, замыкаемая нелинейным телескопом без деления
(`nonlin_rec_bound`) в `δ_T ≤ 2LR²/(T+1)` для каждого `T ≥ 1`.

Ledger честности: оценка выполняется для КАЖДОГО индекса итераты `t ≥ 1`, так что
одновременно это форма минимума по итератам и последней итераты; классическая
скорость по СРЕДНЕЙ итерате `f(θ̄_T) − f* ≤ LR²/T` (Йенсен по
среднему итерат) здесь НЕ формализована.  Требуется `h_attains : f θstar ≤ fstar`:
иначе `fstar` — лишь пол, и при всех итератах, закреплённых в
`θstar`, зазор был бы произвольной константой (утверждение
ложно).  Оценка R на все итераты (следствие ограниченности множеств
уровня для CE) остаётся посылкой.
-/

section TangentLower

variable {V : Type} [Fintype V] [Nonempty V]

/-- Нижняя оценка первого порядка (касательная) для log-sum-exp: линейный
андерестиматор в `a`, вычисленный в направлении `b`.  Теорема о среднем
значении на прямой `s ↦ lse (a + s • b)`: `G 1 − G 0 = G'(η)` для
некоторого `η ∈ (0,1)`, и монотонность градиента прямой
(`grad_line_bounds`) даёт `G'(0) ≤ G'(η)`.  Форма первого порядка
выпуклости `ce_loglinear_convex`. -/
theorem lse_tangent_lower (a b : V → ℝ) :
    Hagi.lse a + ∑ v, Hagi.Prelude.softDef a v * b v
      ≤ Hagi.lse (a + b) := by
  set G : ℝ → ℝ := fun s => Real.log (∑ v, Real.exp (a v + s * b v)) with hG
  have hGd : ∀ x : ℝ, HasDerivAt G
      ((∑ v, b v * Real.exp (a v + x * b v))
        / ∑ v, Real.exp (a v + x * b v)) x :=
    fun x => (hasDerivAt_exp_sum_line a b x).log
      (ne_of_gt (exp_sum_line_pos a b x))
  have hcont : ContinuousOn G (Set.Icc 0 1) := fun x _ =>
    (hGd x).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ G (Set.Ioo 0 1) := fun x hx =>
    (hGd x).differentiableAt.differentiableWithinAt
  obtain ⟨η, hη, hηd⟩ := exists_deriv_eq_slope G (by norm_num) hcont hdiff
  rw [(hGd η).deriv] at hηd
  have hmono := grad_line_bounds a b (le_of_lt hη.1)
  have hG1 : G 1 = Hagi.lse (a + b) := by
    simp only [hG]
    congr 1
    exact Finset.sum_congr rfl (fun v _ => by simp [Pi.add_apply])
  have hG0 : G 0 = Hagi.lse a := by
    simp only [hG]
    congr 1
    exact Finset.sum_congr rfl (fun v _ => by simp [Pi.add_apply])
  have hsoft : (∑ v, b v * Real.exp (a v)) / ∑ v, Real.exp (a v)
      = ∑ v, Hagi.Prelude.softDef a v * b v := by
    have hdef : ∀ v : V, Real.exp (a v) / ∑ c, Real.exp (a c)
        = Hagi.Prelude.softDef a v := fun _ => rfl
    have hrw : ∑ v, Hagi.Prelude.softDef a v * b v
        = ∑ v, Real.exp (a v) * b v / ∑ c, Real.exp (a c) :=
      Finset.sum_congr rfl (fun v _ => by rw [← hdef v]; ring)
    rw [hrw, Finset.sum_div]
    exact Finset.sum_congr rfl (fun v _ => by ring)
  have hslope : G 1 - G 0
      = (∑ v, b v * Real.exp (a v + η * b v))
        / ∑ v, Real.exp (a v + η * b v) := by
    rw [hηd]
    field_simp
    ring
  linarith [hG1, hG0, hslope, hmono, hsoft]

end TangentLower

section NoPL

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Одношаговый прогресс при выпуклости + гладкости (БЕЗ PL): один
`plStep` (размер шага `1/L`) уменьшает зазор loss по крайней мере на
квадрат зазора над `2LR²`.  Половина спуска — вычисление
`pl_descent_step`; половина выпуклости — неравенство первого порядка
в минимизаторе `θstar` плюс Коши–Буняковский.  Посылка
`h_attains : f θstar ≤ fstar` ОБЯЗАТЕЛЬНА (вместе с `h_floor` она закрепляет
`fstar = f θstar`); чтение `R = 0` для деления — тривиальное
`δ' ≤ δ` (`x / 0 = 0` в Lean). -/
theorem gd_progress_convex (f : E → ℝ) (grad : E → E) (L fstar R : ℝ)
    (θstar θ : E) (hL : 0 < L) (hR : 0 ≤ R)
    (h_smooth : ∀ x y : E, f y ≤ f x + ⟪grad x, y - x⟫_ℝ
      + L / 2 * ‖y - x‖ ^ 2)
    (h_convex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ ≤ f y)
    (h_floor : ∀ x : E, fstar ≤ f x)
    (h_attains : f θstar ≤ fstar)
    (h_dist : ‖θ - θstar‖ ≤ R) :
    f (plStep grad L θ) - fstar
      ≤ (f θ - fstar)
        - (f θ - fstar) ^ 2 / (2 * L * R ^ 2) := by
  have hstep := plStep_descent f grad L θ hL h_smooth
  rw [plStep] at hstep
  -- половина выпуклости
  have hcvx := h_convex θ θstar
  have hinner : ⟪grad θ, θstar - θ⟫_ℝ = -⟪grad θ, θ - θstar⟫_ℝ := by
    rw [show θstar - θ = -(θ - θstar) from (neg_sub θ θstar).symm,
      inner_neg_right]
  rw [hinner] at hcvx
  have hcs : ⟪grad θ, θ - θstar⟫_ℝ ≤ ‖grad θ‖ * ‖θ - θstar‖ :=
    real_inner_le_norm _ _
  have hdelta : f θ - fstar ≤ ‖grad θ‖ * R := by
    have h1 : f θ - fstar ≤ ⟪grad θ, θ - θstar⟫_ℝ := by
      have h2 := sub_le_sub_right hcvx (f θ)
      linarith [h2, h_attains]
    have h2 : ‖grad θ‖ * ‖θ - θstar‖ ≤ ‖grad θ‖ * R :=
      mul_le_mul_of_nonneg_left h_dist (norm_nonneg _)
    exact le_trans h1 (le_trans hcs h2)
  set δ : ℝ := f θ - fstar with hδ
  have hδnn : 0 ≤ δ := sub_nonneg.2 (h_floor θ)
  have hgnn : (0:ℝ) ≤ ‖grad θ‖ := norm_nonneg _
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · -- R = 0: δ ≤ 0, деление вырождается в 0
    have h0 : δ ≤ 0 := by
      have hm0 : ‖grad θ‖ * 0 = 0 := mul_zero _
      linarith [hdelta, hm0]
    have hzero2 : (2 * L * (0:ℝ) ^ 2) = 0 := by ring
    have hgnn2 : (0:ℝ) ≤ ‖grad θ‖ ^ 2 / (2 * L) :=
      div_nonneg (sq_nonneg _) (by positivity)
    rw [hzero2, div_zero]
    rw [plStep]
    linarith [hstep, h0, hgnn2]
  · have hkey : δ ^ 2 ≤ ‖grad θ‖ ^ 2 * R ^ 2 := by
      nlinarith [hdelta, sq_nonneg δ, sq_nonneg ‖grad θ‖,
        mul_nonneg hgnn hR]
    have h2 : δ ^ 2 / (2 * L * R ^ 2) ≤ ‖grad θ‖ ^ 2 / (2 * L) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hkey]
    rw [plStep]
    linarith [hstep, h2, hδ]

/-- Нелинейный телескоп (форма без деления): из рекурсии
`a (n+1) ≤ a n − c·(a n)²` с `a ≥ 0` и `c > 0` заключаем
`c·(m+2)·a (m+1) ≤ 1`, т.е. `a (m+1) ≤ 1/(c·(m+2))`.  База через AM-GM
(`x − c·x² ≤ 1/(4c)`); шаг через монотонность `x ↦ x·(1−c·x)` на
`[0, 1/(2c)]` (разбор случаев `(m+3)·c·a (m+1) ≥ 1`). -/
theorem nonlin_rec_bound {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hnn : ∀ n, 0 ≤ a n)
    (hrec : ∀ n, a (n + 1) ≤ a n - c * (a n) ^ 2) (m : ℕ) :
    c * ((m:ℝ) + 2) * a (m + 1) ≤ 1 := by
  induction m with
  | zero =>
    have h2 := hrec 0
    have hsq : (1 - 2 * c * (a 0)) ^ 2 ≥ 0 := sq_nonneg _
    have hA : (0:ℝ) ≤ a 0 - c * (a 0) ^ 2 := by nlinarith [h2, hnn 1]
    have hA1 : c * a 1 ≤ c * (a 0 - c * (a 0) ^ 2) :=
      mul_le_mul_of_nonneg_left h2 hc.le
    have hA2 : 2 * c * (a 0 - c * (a 0) ^ 2) ≤ 1 := by nlinarith [hsq]
    have hA3 : 2 * (c * (a 0 - c * (a 0) ^ 2))
        ≤ 2 * c * (a 0 - c * (a 0) ^ 2) := by nlinarith [hA]
    have hA4 : 2 * c * a 1 ≤ 2 * c * (a 0 - c * (a 0) ^ 2) := by
      nlinarith [hA1]
    have hfin : 2 * c * a 1 ≤ 1 := by nlinarith [hA2, hA3, hA4]
    have hgoal : c * 2 * a (0 + 1) ≤ 1 := by
      have e : c * 2 * a (0 + 1) = 2 * c * a 1 := by ring
      rw [e]
      exact hfin
    simpa using hgoal
  | succ m ih =>
    have hcz : (0:ℝ) ≤ c * a (m + 1) := mul_nonneg hc.le (hnn (m + 1))
    have hrecn := hrec (m + 1)
    have hw : c * a (m + 1 + 1) ≤ c * (a (m + 1) - c * (a (m + 1) ^ 2)) :=
      mul_le_mul_of_nonneg_left hrecn hc.le
    have key : c * (((m:ℝ) + 1) + 2) * a (m + 1 + 1)
        ≤ (((m:ℝ) + 1) + 2) * (c * a (m + 1))
          - (((m:ℝ) + 1) + 2) * (c * a (m + 1)) * (c * a (m + 1)) := by
      have m1 : (((m:ℝ) + 1 + 2)) * (c * a (m + 1 + 1))
          ≤ (((m:ℝ) + 1 + 2)) * (c * (a (m + 1) - c * a (m + 1) ^ 2)) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
      have e : (((m:ℝ) + 1 + 2)) * (c * (a (m + 1) - c * a (m + 1) ^ 2))
          = (((m:ℝ) + 1 + 2)) * (c * a (m + 1))
            - (((m:ℝ) + 1 + 2)) * (c * a (m + 1)) * (c * a (m + 1)) := by
        ring
      have e2 : c * (((m:ℝ) + 1 + 2) * a (m + 1 + 1))
          = (((m:ℝ) + 1 + 2)) * (c * a (m + 1 + 1)) := by ring
      nlinarith [m1, e, e2]
    have hIH : (((m:ℝ) + 1) + 1) * (c * a (m + 1)) ≤ 1 := by
      have e : (((m:ℝ) + 1) + 1) * (c * a (m + 1))
          = c * ((m:ℝ) + 2) * a (m + 1) := by ring
      rw [e]
      exact ih
    rcases lt_or_ge 1 ((((m:ℝ) + 1) + 2) * (c * a (m + 1))) with hA' | hB
    · -- 1 < u: произведение u·(c·a) доминирует над членом c·a
      have hA : (1:ℝ) ≤ (((m:ℝ) + 1 + 2)) * (c * a (m + 1)) :=
        le_of_lt hA'
      have step : (((m:ℝ) + 1 + 2)) * (c * a (m + 1))
          - (((m:ℝ) + 1 + 2)) * (c * a (m + 1)) * (c * a (m + 1)) ≤ 1 := by
        have e3 : (((m:ℝ) + 1 + 2)) * (c * a (m + 1)) - (c * a (m + 1))
            = (((m:ℝ) + 1) + 1) * (c * a (m + 1)) := by ring
        nlinarith [hA, hIH, hcz, e3]
      show c * (((m + 1 : ℕ) : ℝ) + 2) * a (m + 1 + 1) ≤ 1
      rw [show ((m + 1 : ℕ) : ℝ) = (m:ℝ) + 1 from by norm_num]
      linarith [key, step]
    · -- u ≤ 1: член с произведением неотрицателен
      have step : (((m:ℝ) + 1 + 2)) * (c * a (m + 1))
          - (((m:ℝ) + 1 + 2)) * (c * a (m + 1)) * (c * a (m + 1)) ≤ 1 := by
        nlinarith [hB, hcz]
      show c * (((m + 1 : ℕ) : ℝ) + 2) * a (m + 1 + 1) ≤ 1
      rw [show ((m + 1 : ℕ) : ℝ) = (m:ℝ) + 1 from by norm_num]
      linarith [key, step]

/-- **Сублинейная скорость O(1/T) БЕЗ PL**: для выпуклой + L-гладкой `f`
градиентный спуск с шагом `1/L` удовлетворяет
`f (θ_T) − fstar ≤ 2·L·R²/(T+1)` для каждого `T ≥ 1`, где `R` ограничивает
расстояние КАЖДОЙ итераты (включая `θ₀`) до минимизатора
`θstar`, достигающего `fstar` (`h_attains`).  Ни PL, ни сильной
выпуклости.  Оценка выполняется для каждого индекса итераты, так что это и форма
минимума по итератам, и форма последней итераты; форма средней итераты
доказана — `ce_rate_averaged`: `f(x̄_T) − f* ≤ L·‖θ₀ − θ*‖²/(2T)`. -/
theorem ce_rate_no_pl (f : E → ℝ) (grad : E → E) (L fstar R : ℝ)
    (hL : 0 < L) (hR : 0 ≤ R)
    (h_smooth : ∀ x y : E, f y ≤ f x + ⟪grad x, y - x⟫_ℝ
      + L / 2 * ‖y - x‖ ^ 2)
    (h_convex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ ≤ f y)
    (h_floor : ∀ x : E, fstar ≤ f x)
    (θstar θ₀ : E) (h_attains : f θstar ≤ fstar)
    (h_dist : ∀ t : ℕ,
      ‖(plStep grad L)^[t] θ₀ - θstar‖ ≤ R)
    (T : ℕ) (hT : 0 < T) :
    f ((plStep grad L)^[T] θ₀) - fstar
      ≤ 2 * L * R ^ 2 / (T + 1) := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · -- R = 0: выпуклость + достижимость дают нулевой зазор на каждой итерате
    have hzero : ∀ t : ℕ,
        f ((plStep grad L)^[t] θ₀) - fstar ≤ 0 := by
      intro t
      have hcvx := h_convex ((plStep grad L)^[t] θ₀) θstar
      have hd0 : ‖(plStep grad L)^[t] θ₀ - θstar‖ ≤ 0 := h_dist t
      have hinner : ⟪grad ((plStep grad L)^[t] θ₀),
          θstar - (plStep grad L)^[t] θ₀⟫_ℝ = 0 := by
        have hnorm0 : (plStep grad L)^[t] θ₀ - θstar = 0 :=
          norm_le_zero_iff.mp hd0
        have hsub : θstar - (plStep grad L)^[t] θ₀
            = -((plStep grad L)^[t] θ₀ - θstar) := (neg_sub _ _).symm
        rw [hsub, inner_neg_right, hnorm0, inner_zero_right, neg_zero]
      rw [hinner] at hcvx
      linarith
    have hrw : 2 * L * (0:ℝ) ^ 2 / (T + 1) = 0 := by
      rw [div_eq_zero_iff]
      exact Or.inl (by ring)
    rw [hrw]
    exact hzero T
  · -- R > 0: нелинейная рекурсия с c = 1/(2LR²)
    set c : ℝ := 1 / (2 * L * R ^ 2) with hc
    have hcpos : 0 < c := by
      rw [hc]
      exact div_pos (by positivity) (by positivity)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hT)
    have hprog : ∀ n : ℕ,
        f ((plStep grad L)^[n + 1] θ₀) - fstar
        ≤ (f ((plStep grad L)^[n] θ₀) - fstar)
          - (f ((plStep grad L)^[n] θ₀) - fstar) ^ 2 / (2 * L * R ^ 2) := by
      intro n
      have h := gd_progress_convex f grad L fstar R θstar
        ((plStep grad L)^[n] θ₀) hL hR
        h_smooth h_convex h_floor h_attains (h_dist n)
      rwa [Function.iterate_succ_apply']
    have hnn : ∀ n, 0 ≤ f ((plStep grad L)^[n] θ₀) - fstar :=
      fun n => sub_nonneg.2 (h_floor _)
    have hrec : ∀ n, (fun t => f ((plStep grad L)^[t] θ₀) - fstar) (n + 1)
        ≤ (fun t => f ((plStep grad L)^[t] θ₀) - fstar) n
        - c * (fun t => f ((plStep grad L)^[t] θ₀) - fstar) n ^ 2 := by
      intro n
      have hconv : ∀ z : ℝ, c * z = z / (2 * L * R ^ 2) := by
        intro z; rw [hc]; field_simp
      have hp := hprog n
      show f ((plStep grad L)^[n + 1] θ₀) - fstar ≤ _ - c * _
      rw [hconv _]
      exact hp
    have hbound := nonlin_rec_bound hcpos hnn hrec m
    have hpos : (0:ℝ) < c * ((m:ℝ) + 2) :=
      mul_pos hcpos (by positivity)
    have hfinal : f ((plStep grad L)^[m + 1] θ₀) - fstar
        ≤ 1 / (c * ((m:ℝ) + 2)) := by
      rw [le_div_iff₀ hpos]
      have he : (f ((plStep grad L)^[m + 1] θ₀) - fstar) * (c * ((m:ℝ) + 2))
          = c * ((m:ℝ) + 2)
            * (f ((plStep grad L)^[m + 1] θ₀) - fstar) := by ring
      rw [he]
      exact hbound
    have hrw : 1 / (c * ((m:ℝ) + 2)) = 2 * L * R ^ 2 / ((m:ℝ) + 1 + 1) := by
      have h1 : c * ((m:ℝ) + 2) = ((m:ℝ) + 2) / (2 * L * R ^ 2) := by
        rw [hc]; field_simp
      rw [h1, one_div_div]
      congr 1
      ring
    rw [hrw] at hfinal
    rw [show ((m + 1 : ℕ) : ℝ) + 1 = (m:ℝ) + 1 + 1 from by norm_num]
    exact hfinal

/-- Разложение нормы после градиентного шага `x⁺ = x − (1/L)•g`. -/
theorem step_norm_sq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a g : E) (L : ℝ)
    (hL : 0 < L) :
    ‖a - (1/L : ℝ) • g‖^2 = ‖a‖^2 - (2/L) * ⟪g, a⟫_ℝ + ‖g‖^2 / L^2 := by
  have h2 : (1 / L * ‖g‖) ^ 2 = ‖g‖ ^ 2 / L ^ 2 := by field_simp
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity), h2]
  ring

/-- **Сильная форма кокоэрцитивного шага (Ryu)**: для выпуклой `L`-гладкой `f`
`f y ≥ f x + ⟪g x, y − x⟫ + (1/(2L))·‖g y − g x‖²`. -/
theorem smooth_convex_tangent_gap {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (L : ℝ) (hL : 0 < L)
    (h_smooth : ∀ x y : E, f y ≤ f x + ⟪grad x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)
    (h_convex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ ≤ f y) (x y : E) :
    f x + ⟪grad x, y - x⟫_ℝ + (1 / (2 * L)) * ‖grad y - grad x‖ ^ 2 ≤ f y := by
  set e := grad y - grad x with he
  set w := y - (1 / L : ℝ) • e with hw
  have hw1 : w - y = (-(1 / L : ℝ)) • e := by simp [hw]
  have hw2 : w - x = (y - x) - (1 / L : ℝ) • e := by simp [hw]; abel
  have h1 := h_smooth y w
  have h2 := h_convex x w
  rw [hw1] at h1
  rw [hw2] at h2
  have hinn1 : ⟪grad y, (-(1 / L : ℝ)) • e⟫_ℝ = -(1 / L) * ⟪grad y, e⟫_ℝ := by
    rw [real_inner_smul_right]
  have hinn2 : ⟪grad x, (y - x) - (1 / L : ℝ) • e⟫_ℝ
      = ⟪grad x, y - x⟫_ℝ - (1 / L) * ⟪grad x, e⟫_ℝ := by
    rw [inner_sub_right, real_inner_smul_right]
  have hnorm : ‖-(1 / L : ℝ) • e‖ ^ 2 = (1 / L) ^ 2 * ‖e‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), mul_pow]
  rw [hinn1, hnorm] at h1
  rw [hinn2] at h2
  have key : f x + ⟪grad x, y - x⟫_ℝ - (1 / L) * ⟪grad x, e⟫_ℝ
      ≤ f y - (1 / L) * ⟪grad y, e⟫_ℝ + L / 2 * ((1 / L) ^ 2 * ‖e‖ ^ 2) := by
    linarith [h1, h2]
  have hee : ⟪grad y - grad x, e⟫_ℝ = ‖e‖ ^ 2 := by
    rw [he]; exact real_inner_self_eq_norm_sq _
  have hee' : ⟪grad y, e⟫_ℝ - ⟪grad x, e⟫_ℝ = ‖e‖ ^ 2 := by
    rw [← inner_sub_left, hee]
  have hcoef : L / 2 * ((1 / L) ^ 2 * ‖e‖ ^ 2) = (1 / (2 * L)) * ‖e‖ ^ 2 := by field_simp
  rw [hcoef] at key
  have hsplit : (1 / L) * ‖e‖ ^ 2 = (1 / (2 * L)) * ‖e‖ ^ 2 + (1 / (2 * L)) * ‖e‖ ^ 2 := by
    field_simp
    ring
  have hd : (1 / L) * (⟪grad y, e⟫_ℝ - ⟪grad x, e⟫_ℝ)
      = (1 / L) * ⟪grad y, e⟫_ℝ - (1 / L) * ⟪grad x, e⟫_ℝ := by ring
  rw [hee'] at hd
  linarith [key, hd, hsplit]

/-- **Кокоэрцитивность (Байон–Хаддад)**: `⟪g y − g x, y − x⟫ ≥ (1/L)·‖g y − g x‖²` —
сумма сильной формы для `(x, y)` и `(y, x)`. -/
theorem grad_cocoercive {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (L : ℝ) (hL : 0 < L)
    (h_smooth : ∀ x y : E, f y ≤ f x + ⟪grad x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)
    (h_convex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ ≤ f y) (x y : E) :
    (1 / L) * ‖grad y - grad x‖ ^ 2 ≤ ⟪grad y - grad x, y - x⟫_ℝ := by
  have h1 := smooth_convex_tangent_gap f grad L hL h_smooth h_convex x y
  have h2 := smooth_convex_tangent_gap f grad L hL h_smooth h_convex y x
  have hn : ‖grad x - grad y‖ ^ 2 = ‖grad y - grad x‖ ^ 2 := by
    rw [norm_sub_rev]
  have hn2 : (1 / (2 * L)) * ‖grad y - grad x‖ ^ 2 + (1 / (2 * L)) * ‖grad y - grad x‖ ^ 2
      = (1 / L) * ‖grad y - grad x‖ ^ 2 := by field_simp; ring
  -- атомы: a = ⟨g x, y − x⟩, b = ⟨g y, x − y⟩, c = ⟨g y − g x, y − x⟩;  c = − (a + b)
  have hc : ⟪grad y - grad x, y - x⟫_ℝ = -(⟪grad x, y - x⟫_ℝ + ⟪grad y, x - y⟫_ℝ) := by
    rw [inner_sub_left]
    have h1 : ⟪grad x, y - x⟫_ℝ = -⟪grad x, x - y⟫_ℝ := by
      rw [show y - x = -(x - y) by abel, inner_neg_right]
    have h2 : ⟪grad y, y - x⟫_ℝ = -⟪grad y, x - y⟫_ℝ := by
      rw [show y - x = -(x - y) by abel, inner_neg_right]
    rw [h1, h2]; ring
  rw [hn] at h2
  rw [hc]
  linarith

/-- **Убывание расстояния до минимизатора**: один шаг `1/L` даёт
`‖x⁺ − x*‖² ≤ ‖x − x*‖² − (2/L)·(f x⁺ − f*)` — ядро телескопа для средней итераты. -/
theorem gd_dist_drop {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (L fstar : ℝ) (θstar θ : E) (hL : 0 < L)
    (h_smooth : ∀ x y : E, f y ≤ f x + ⟪grad x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)
    (h_convex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ ≤ f y)
    (h_attains : f θstar ≤ fstar) :
    ‖(θ - (1 / L : ℝ) • grad θ) - θstar‖ ^ 2
      ≤ ‖θ - θstar‖ ^ 2 - (2 / L) * (f (θ - (1 / L : ℝ) • grad θ) - fstar) := by
  have hstep := plStep_descent f grad L θ hL h_smooth
  rw [plStep] at hstep
  have hcvx := h_convex θ θstar
  have hinner : ⟪grad θ, θstar - θ⟫_ℝ = -⟪grad θ, θ - θstar⟫_ℝ := by
    rw [show θstar - θ = -(θ - θstar) from (neg_sub θ θstar).symm, inner_neg_right]
  rw [hinner] at hcvx
  have hgap : f θ - fstar ≤ ⟪grad θ, θ - θstar⟫_ℝ := by
    have h2 := sub_le_sub_right hcvx (f θ)
    linarith [h2, h_attains]
  have hexp := step_norm_sq (θ - θstar) (grad θ) L hL
  have hsub : (θ - θstar) - (1 / L : ℝ) • grad θ
      = (θ - (1 / L : ℝ) • grad θ) - θstar := by abel
  rw [hsub] at hexp
  have hpos : (0 : ℝ) ≤ 2 / L := by positivity
  have h1 : (2 / L) * (f θ - fstar) ≤ (2 / L) * ⟪grad θ, θ - θstar⟫_ℝ :=
    mul_le_mul_of_nonneg_left hgap hpos
  have h2 : ‖grad θ‖ ^ 2 / L ^ 2 = (2 / L) * (‖grad θ‖ ^ 2 / (2 * L)) := by field_simp
  have h3 : (2 / L) * (‖grad θ‖ ^ 2 / (2 * L)) ≤ (2 / L) * (f θ - f (θ - (1 / L : ℝ) • grad θ)) :=
    mul_le_mul_of_nonneg_left (show ‖grad θ‖ ^ 2 / (2 * L) ≤ f θ - f (θ - (1 / L : ℝ) • grad θ) by linarith [hstep]) hpos
  have h4 : (2 / L) * (f θ - f (θ - (1 / L : ℝ) • grad θ))
      = (2 / L) * (f θ - fstar) - (2 / L) * (f (θ - (1 / L : ℝ) • grad θ) - fstar) := by ring
  rw [hexp, h2]
  linarith

/-- **Телескоп расстояний (усиленная форма)**: для GD с шагом `1/L`
`‖x_T − θ*‖² + (2/L)·Σ_{t=1}^{T} (f x_t − f*) ≤ ‖θ₀ − θ*‖²`, где `x_t = (plStep)^[t] θ₀`. -/
theorem gd_dist_telescope {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : E → ℝ) (grad : E → E) (L fstar : ℝ)
    (θstar θ₀ : E) (hL : 0 < L)
    (h_smooth : ∀ x y : E, f y ≤ f x + ⟪grad x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)
    (h_convex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ ≤ f y)
    (h_attains : f θstar ≤ fstar) (T : ℕ) :
    ‖(plStep grad L)^[T] θ₀ - θstar‖ ^ 2
        + (2 / L) * ∑ t ∈ Finset.range T, (f ((plStep grad L)^[t + 1] θ₀) - fstar)
      ≤ ‖θ₀ - θstar‖ ^ 2 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ]
    have hstep := gd_dist_drop f grad L fstar θstar ((plStep grad L)^[T] θ₀) hL h_smooth
      h_convex h_attains
    have hit : (plStep grad L)^[T + 1] θ₀
        = (plStep grad L)^[T] θ₀ - (1 / L : ℝ) • grad ((plStep grad L)^[T] θ₀) := by
      rw [Function.iterate_succ_apply']
      rfl
    rw [← hit] at hstep
    have hmul : (2 / L) * (∑ t ∈ Finset.range T, (f ((plStep grad L)^[t + 1] θ₀) - fstar)
        + (f ((plStep grad L)^[T + 1] θ₀) - fstar))
        = (2 / L) * ∑ t ∈ Finset.range T, (f ((plStep grad L)^[t + 1] θ₀) - fstar)
          + (2 / L) * (f ((plStep grad L)^[T + 1] θ₀) - fstar) := by ring
    rw [hmul]
    linarith
/-- **Сумма зазоров ограничена**: `Σ_{t=1}^{T} (f x_t − f*) ≤ (L/2)·‖θ₀ − θ*‖²`. -/
theorem gd_gap_sum_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (L fstar : ℝ)
    (θstar θ₀ : E) (hL : 0 < L)
    (h_smooth : ∀ x y : E, f y ≤ f x + ⟪grad x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)
    (h_convex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ ≤ f y)
    (h_attains : f θstar ≤ fstar) (T : ℕ) :
    ∑ t ∈ Finset.range T, (f ((plStep grad L)^[t + 1] θ₀) - fstar)
      ≤ (L / 2) * ‖θ₀ - θstar‖ ^ 2 := by
  have h := gd_dist_telescope f grad L fstar θstar θ₀ hL h_smooth h_convex h_attains T
  have hn : 0 ≤ ‖(plStep grad L)^[T] θ₀ - θstar‖ ^ 2 := sq_nonneg _
  have hpos : 0 < 2 / L := by positivity
  have : (2 / L)⁻¹ * ((2 / L) * ∑ t ∈ Finset.range T, (f ((plStep grad L)^[t + 1] θ₀) - fstar))
      = ∑ t ∈ Finset.range T, (f ((plStep grad L)^[t + 1] θ₀) - fstar) := by field_simp
  have hinv : (2 / L)⁻¹ = L / 2 := by field_simp
  calc ∑ t ∈ Finset.range T, (f ((plStep grad L)^[t + 1] θ₀) - fstar)
      = (2 / L)⁻¹ * ((2 / L) * ∑ t ∈ Finset.range T, (f ((plStep grad L)^[t + 1] θ₀) - fstar)) := this.symm
    _ ≤ (2 / L)⁻¹ * ‖θ₀ - θstar‖ ^ 2 := (mul_le_mul_of_nonneg_left (by linarith [h, hn]) (by positivity))
    _ = (L / 2) * ‖θ₀ - θstar‖ ^ 2 := by rw [hinv]

/-- Субградиентная выпуклость ⇒ `ConvexOn` на всём пространстве. -/
theorem convexOn_of_subgrad {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (h_convex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ ≤ f y) :
    ConvexOn ℝ (Set.univ : Set E) f := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have h1 := h_convex (a • x + b • y) x
  have h2 := h_convex (a • x + b • y) y
  have hz : a • (x - (a • x + b • y)) + b • (y - (a • x + b • y)) = (0 : E) := by
    calc a • (x - (a • x + b • y)) + b • (y - (a • x + b • y))
        = (a • x + b • y) - (a + b) • (a • x + b • y) := by module
      _ = (0 : E) := by rw [hab]; simp
  have hcomb : a * ⟪grad (a • x + b • y), x - (a • x + b • y)⟫_ℝ
      + b * ⟪grad (a • x + b • y), y - (a • x + b • y)⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hz,
      inner_zero_right]
  have hsm : a • f x + b • f y = a * f x + b * f y := by simp [smul_eq_mul]
  rw [hsm]
  have k1 : a * f (a • x + b • y) + a * ⟪grad (a • x + b • y), x - (a • x + b • y)⟫_ℝ
      ≤ a * f x := by nlinarith [mul_le_mul_of_nonneg_left h1 ha]
  have k2 : b * f (a • x + b • y) + b * ⟪grad (a • x + b • y), y - (a • x + b • y)⟫_ℝ
      ≤ b * f y := by nlinarith [mul_le_mul_of_nonneg_left h2 hb]
  have hab2 : a + b = 1 := hab
  have hfm : (a + b) * f (a • x + b • y) = f (a • x + b • y) := by rw [hab2, one_mul]
  nlinarith [k1, k2, hcomb, hfm]

/-- **Дженсен для конечного среднего**: для выпуклой `f` и `T ≥ 1`
`f((1/T)·Σ_{t<T} g t) ≤ (1/T)·Σ_{t<T} f (g t)`. -/
theorem convexOn_mean_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (hf : ConvexOn ℝ (Set.univ : Set E) f) (g : ℕ → E) {T : ℕ} (hT : 0 < T) :
    f ((1 / T : ℝ) • ∑ t ∈ Finset.range T, g t)
      ≤ (1 / T : ℝ) * ∑ t ∈ Finset.range T, f (g t) := by
  induction T with
  | zero => exact absurd hT (by omega)
  | succ T ih =>
    by_cases hT0 : T = 0
    · simp [hT0]
    · have hTpos : 0 < T := Nat.pos_of_ne_zero hT0
      have ih' := ih hTpos
      rw [Finset.sum_range_succ]
      have hcast : ((T + 1 : ℕ) : ℝ) = (T : ℝ) + 1 := by norm_num
      rw [Finset.sum_range_succ, hcast]
      have e : (1 : ℝ) / ((T : ℝ) + 1) = (T : ℝ) / ((T : ℝ) + 1) * (1 / (T : ℝ)) := by
        field_simp
      have hsplit : (1 / ((T : ℝ) + 1)) • (∑ t ∈ Finset.range T, g t + g T)
          = ((T : ℝ) / ((T : ℝ) + 1)) • ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, g t)
            + (1 / ((T : ℝ) + 1)) • g T := by
        rw [smul_add, e, smul_smul]
      rw [hsplit]
      have hw : (T : ℝ) / ((T : ℝ) + 1) + 1 / ((T : ℝ) + 1) = 1 := by field_simp
      have hc : f (((T : ℝ) / ((T : ℝ) + 1)) • ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, g t)
            + (1 / ((T : ℝ) + 1)) • g T)
          ≤ ((T : ℝ) / ((T : ℝ) + 1)) * f ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, g t)
            + (1 / ((T : ℝ) + 1)) * f (g T) :=
        hf.2 (Set.mem_univ _) (Set.mem_univ _) (by positivity) (by positivity) hw
      calc f (((T : ℝ) / ((T : ℝ) + 1)) • ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, g t)
            + (1 / ((T : ℝ) + 1)) • g T)
          ≤ ((T : ℝ) / ((T : ℝ) + 1)) * f ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, g t)
            + (1 / ((T : ℝ) + 1)) * f (g T) := hc
        _ ≤ ((T : ℝ) / ((T : ℝ) + 1)) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, f (g t))
            + (1 / ((T : ℝ) + 1)) * f (g T) :=
          add_le_add (mul_le_mul_of_nonneg_left ih' (div_nonneg (Nat.cast_nonneg T) (by positivity))) (le_refl _)
        _ = (1 / ((T : ℝ) + 1)) * (∑ t ∈ Finset.range T, f (g t) + f (g T)) := by
          rw [mul_add]; field_simp
/-- **Оценка средней итераты O(1/T) без PL**: для выпуклой `L`-гладкой `f` и GD с
шагом `1/L` средняя итерата `x̄_T = (1/T)·Σ_{t=1}^{T} x_t` удовлетворяет
`f(x̄_T) − f* ≤ L·‖θ₀ − θ*‖² / (2T)` (Дженсен + сумма зазоров). -/
theorem ce_rate_averaged {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (L fstar : ℝ) (θstar θ₀ : E) (hL : 0 < L)
    (h_smooth : ∀ x y : E, f y ≤ f x + ⟪grad x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)
    (h_convex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ ≤ f y)
    (h_attains : f θstar ≤ fstar) (T : ℕ) (hT : 0 < T) :
    f ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, (plStep grad L)^[t + 1] θ₀) - fstar
      ≤ L * ‖θ₀ - θstar‖ ^ 2 / (2 * (T : ℝ)) := by
  have hconv := convexOn_of_subgrad f grad h_convex
  have hj := convexOn_mean_le f hconv (fun t => (plStep grad L)^[t + 1] θ₀) hT
  have hs := gd_gap_sum_le f grad L fstar θstar θ₀ hL h_smooth h_convex h_attains T
  have hsum : ∑ t ∈ Finset.range T, (f ((plStep grad L)^[t + 1] θ₀) - fstar)
      = (∑ t ∈ Finset.range T, f ((plStep grad L)^[t + 1] θ₀)) - (T : ℝ) * fstar := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hT)
  have h1 : f ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, (plStep grad L)^[t + 1] θ₀)
      ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (f ((plStep grad L)^[t + 1] θ₀) - fstar)
        + fstar := by
    rw [hsum]
    have hf0 : (1 / (T : ℝ)) * ((T : ℝ) * fstar) = fstar := by field_simp
    linarith [hj, hf0]
  have h2 : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (f ((plStep grad L)^[t + 1] θ₀) - fstar)
      ≤ (1 / (T : ℝ)) * ((L / 2) * ‖θ₀ - θstar‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  have hlast : (1 / (T : ℝ)) * ((L / 2) * ‖θ₀ - θstar‖ ^ 2)
      = L * ‖θ₀ - θstar‖ ^ 2 / (2 * (T : ℝ)) := by field_simp
  linarith

/-- **Число шагов до точности `ε` (средняя итерата)**: при `ε > 0` и
`T ≥ L·D²/(2ε)` средняя итерата достигает `f(x̄_T) − f* ≤ ε`. -/
theorem ce_rate_averaged_steps {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (L fstar : ℝ) (θstar θ₀ : E) (hL : 0 < L)
    (h_smooth : ∀ x y : E, f y ≤ f x + ⟪grad x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)
    (h_convex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ ≤ f y)
    (h_attains : f θstar ≤ fstar) (ε : ℝ) (hε : 0 < ε)
    (T : ℕ) (hT : 0 < T) (hsteps : L * ‖θ₀ - θstar‖ ^ 2 / (2 * ε) ≤ (T : ℝ)) :
    f ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, (plStep grad L)^[t + 1] θ₀) - fstar
      ≤ ε := by
  have h := ce_rate_averaged f grad L fstar θstar θ₀ hL h_smooth h_convex h_attains T hT
  have hD : 0 ≤ ‖θ₀ - θstar‖ ^ 2 := sq_nonneg _
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hcmp : L * ‖θ₀ - θstar‖ ^ 2 / (2 * (T : ℝ)) ≤ ε := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (T : ℝ))]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ε)] at hsteps
    nlinarith [hsteps, hL, hD]
  linarith [h, hcmp]

/-- **Один шумный шаг SGD (точная алгебра)**: для unbiased-оценки `gt = g + ξ`,
шага `γ` и выпуклой `f`: `‖x⁺ − x*‖² ≤ ‖x − x*‖² − 2γ(f x − f*) + γ²‖gt‖²`
(перекрёстный член `⟨g, d⟩ ≥ f x − f*`; шум входит только через `‖gt‖²`). -/
theorem sgd_step_dist_drop {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (fstar γ : ℝ) (θstar θ gt : E)
    (h_convex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ ≤ f y)
    (h_attains : f θstar ≤ fstar) (hγ : 0 ≤ γ) (h_unbiased : gt = grad θ) :
    ‖(θ - γ • gt) - θstar‖ ^ 2
      ≤ ‖θ - θstar‖ ^ 2 - 2 * γ * (f θ - fstar) + γ ^ 2 * ‖gt‖ ^ 2 := by
  rw [h_unbiased]
  have hcvx := h_convex θ θstar
  have hinner : ⟪grad θ, θstar - θ⟫_ℝ = -⟪grad θ, θ - θstar⟫_ℝ := by
    rw [show θstar - θ = -(θ - θstar) from (neg_sub θ θstar).symm, inner_neg_right]
  rw [hinner] at hcvx
  have hgap : f θ - fstar ≤ ⟪grad θ, θ - θstar⟫_ℝ := by
    have h2 := sub_le_sub_right hcvx (f θ)
    linarith [h2, h_attains]
  have hexp : ‖(θ - θstar) - γ • grad θ‖ ^ 2
      = ‖θ - θstar‖ ^ 2 - 2 * γ * ⟪grad θ, θ - θstar⟫_ℝ + γ ^ 2 * ‖grad θ‖ ^ 2 := by
    have hn : (‖γ‖ * ‖grad θ‖) ^ 2 = γ ^ 2 * ‖grad θ‖ ^ 2 := by
      rw [mul_pow, ← sq_abs γ, Real.norm_eq_abs]
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul, hn]
    ring
  have hsub : (θ - θstar) - γ • grad θ = (θ - γ • grad θ) - θstar := by abel
  rw [hsub] at hexp
  rw [hexp]
  have h5 : 2 * (γ * ⟪grad θ, θ - θstar⟫_ℝ) ≥ 2 * (γ * (f θ - fstar)) := by
    have := mul_le_mul_of_nonneg_left hgap hγ
    nlinarith [this]
  linarith [h5]


/-- **Телескоп SGD (детерминированная форма)**: для траектории
`x_{t+1} = x_t − γ•gt_t`, шага `γ ≥ 0`, выпуклой `f` с минимумом `f*` в `x*`:
`‖x_T − x*‖² + 2γ·Σ_{t<T}(f x_t − f*) ≤ ‖x₀ − x*‖² + γ²·Σ_{t<T}‖gt_t‖²`. -/
theorem sgd_dist_telescope {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (fstar γ : ℝ) (θstar : E) (x : ℕ → E) (gt : ℕ → E)
    (hγ : 0 ≤ γ)
    (h_convex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ ≤ f y)
    (h_attains : f θstar ≤ fstar)
    (hstep : ∀ t, x (t + 1) = x t - γ • gt t) (hunb : ∀ t, gt t = grad (x t))
    (T : ℕ) :
    ‖x T - θstar‖ ^ 2 + 2 * γ * ∑ t ∈ Finset.range T, (f (x t) - fstar)
      ≤ ‖x 0 - θstar‖ ^ 2 + γ ^ 2 * ∑ t ∈ Finset.range T, ‖gt t‖ ^ 2 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h := sgd_step_dist_drop f grad fstar γ θstar (x T) (gt T) h_convex h_attains hγ
      (hunb T)
    rw [← hstep T] at h
    have hm1 : 2 * γ * (∑ t ∈ Finset.range T, (f (x t) - fstar) + (f (x T) - fstar))
        = 2 * γ * ∑ t ∈ Finset.range T, (f (x t) - fstar) + 2 * γ * (f (x T) - fstar) := by
      rw [mul_add]
    have hm2 : γ ^ 2 * (∑ t ∈ Finset.range T, ‖gt t‖ ^ 2 + ‖gt T‖ ^ 2)
        = γ ^ 2 * ∑ t ∈ Finset.range T, ‖gt t‖ ^ 2 + γ ^ 2 * ‖gt T‖ ^ 2 := by
      rw [mul_add]
    rw [hm1, hm2]
    linarith
/-- **Усреднённый SGD (детерминированная форма)**: `f(x̄_T) − f* ≤ (‖x₀ − x*‖² +
γ²·Σ_{t<T}‖gt_t‖²)/(2γT)` при `γ > 0`, `T ≥ 1`; с `‖gt_t‖² ≤ σ²` даёт
`D²/(2γT) + γσ²/2`. -/
theorem sgd_rate_averaged {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (fstar γ : ℝ) (θstar : E) (x : ℕ → E) (gt : ℕ → E)
    (hγ : 0 < γ)
    (h_convex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ ≤ f y)
    (h_attains : f θstar ≤ fstar)
    (hstep : ∀ t, x (t + 1) = x t - γ • gt t) (hunb : ∀ t, gt t = grad (x t))
    (T : ℕ) (hT : 0 < T) :
    f ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, x t) - fstar
      ≤ (‖x 0 - θstar‖ ^ 2 + γ ^ 2 * ∑ t ∈ Finset.range T, ‖gt t‖ ^ 2) / (2 * γ * (T : ℝ)) := by
  have htel := sgd_dist_telescope f grad fstar γ θstar x gt hγ.le h_convex h_attains hstep
    hunb T
  have hconv := convexOn_of_subgrad f grad h_convex
  have hj := convexOn_mean_le f hconv x hT
  have hnn : 0 ≤ ‖x T - θstar‖ ^ 2 := sq_nonneg _
  have hsum : ∑ t ∈ Finset.range T, (f (x t) - fstar)
      = (∑ t ∈ Finset.range T, f (x t)) - (T : ℝ) * fstar := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hT)
  have h1 : f ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, x t)
      ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (f (x t) - fstar) + fstar := by
    rw [hsum]
    have hf0 : (1 / (T : ℝ)) * ((T : ℝ) * fstar) = fstar := by field_simp
    linarith [hj, hf0]
  have hbound : 2 * γ * ∑ t ∈ Finset.range T, (f (x t) - fstar)
      ≤ ‖x 0 - θstar‖ ^ 2 + γ ^ 2 * ∑ t ∈ Finset.range T, ‖gt t‖ ^ 2 := by
    linarith [htel, hnn]
  have hdiv : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (f (x t) - fstar)
      ≤ (‖x 0 - θstar‖ ^ 2 + γ ^ 2 * ∑ t ∈ Finset.range T, ‖gt t‖ ^ 2) / (2 * γ * (T : ℝ)) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * γ * (T : ℝ))]
    have hinv : (1 / (T : ℝ)) * (2 * γ * (T : ℝ)) = 2 * γ := by field_simp
    calc ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (f (x t) - fstar)) * (2 * γ * (T : ℝ))
        = 2 * γ * ∑ t ∈ Finset.range T, (f (x t) - fstar) := by
          field_simp
      _ ≤ ‖x 0 - θstar‖ ^ 2 + γ ^ 2 * ∑ t ∈ Finset.range T, ‖gt t‖ ^ 2 := hbound
  linarith [h1, hdiv]
/-- **Усреднённый SGD с ограниченной второй моментой градиента**: если
`‖gt_t‖² ≤ σ²` и `‖x₀ − x*‖² ≤ D²`, то `f(x̄_T) − f* ≤ D²/(2γT) + γσ²/2`. -/
theorem sgd_rate_averaged_bounded {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (fstar γ σ D : ℝ) (θstar : E) (x : ℕ → E) (gt : ℕ → E)
    (hγ : 0 < γ) (hσ : 0 ≤ σ) (hD : 0 ≤ D)
    (h_convex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ ≤ f y)
    (h_attains : f θstar ≤ fstar)
    (hstep : ∀ t, x (t + 1) = x t - γ • gt t) (hunb : ∀ t, gt t = grad (x t))
    (hσb : ∀ t, ‖gt t‖ ^ 2 ≤ σ ^ 2) (hDb : ‖x 0 - θstar‖ ^ 2 ≤ D ^ 2)
    (T : ℕ) (hT : 0 < T) :
    f ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, x t) - fstar
      ≤ D ^ 2 / (2 * γ * (T : ℝ)) + γ * σ ^ 2 / 2 := by
  have h := sgd_rate_averaged f grad fstar γ θstar x gt hγ h_convex h_attains hstep hunb T hT
  have hsumσ : γ ^ 2 * ∑ t ∈ Finset.range T, ‖gt t‖ ^ 2 ≤ γ ^ 2 * ((T : ℝ) * σ ^ 2) := by
    calc γ ^ 2 * ∑ t ∈ Finset.range T, ‖gt t‖ ^ 2
        ≤ γ ^ 2 * ∑ t ∈ Finset.range T, σ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hσb t) (sq_nonneg γ)
      _ = γ ^ 2 * ((T : ℝ) * σ ^ 2) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hT)
  have heq : (D ^ 2 + γ ^ 2 * ((T : ℝ) * σ ^ 2)) / (2 * γ * (T : ℝ))
      = D ^ 2 / (2 * γ * (T : ℝ)) + γ * σ ^ 2 / 2 := by
    field_simp
  have hle : (‖x 0 - θstar‖ ^ 2 + γ ^ 2 * ∑ t ∈ Finset.range T, ‖gt t‖ ^ 2) / (2 * γ * (T : ℝ))
      ≤ (D ^ 2 + γ ^ 2 * ((T : ℝ) * σ ^ 2)) / (2 * γ * (T : ℝ)) :=
    div_le_div_of_nonneg_right (add_le_add hDb hsumσ) (by positivity)
  rw [heq] at hle
  linarith [h, hle]
/-- **Оптимальный шаг SGD**: для `D ≥ 0`, `σ > 0` минимум по `γ > 0` выражения
`D²/(2γT) + γσ²/2` равен `Dσ/√T` и достигается при `γ = D/(σ√T)`; в частности при
`γ = D/(σ√T)` оценка не превосходит `Dσ/√T`. -/
theorem sgd_optimal_step (D σ T γ : ℝ) (hD : 0 ≤ D) (hσ : 0 < σ) (hT : 0 < T)
    (hγ : γ = D / (σ * Real.sqrt T)) :
    D ^ 2 / (2 * γ * T) + γ * σ ^ 2 / 2 ≤ D * σ / Real.sqrt T := by
  rw [hγ]
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hsq : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT.le
  have hsD : Real.sqrt T ≠ 0 := ne_of_gt hs
  by_cases hD0 : D = 0
  · simp [hD0]
  · have hDpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hD0)
    field_simp
    rw [hsq]
    nlinarith [sq_nonneg (D - σ * 0), mul_pos hDpos hσ, sq_nonneg (Real.sqrt T - 1),
      Real.sqrt_nonneg T]


/-- **Шумовой пол SGD**: при шаге `γ = 1/L` усреднённый SGD с `‖gt‖² ≤ σ²` достигает
`f(x̄_T) − f* ≤ ε` за `T ≥ L·D²/(2·(ε − σ²/(2L)))` шагов, если `σ²/(2L) < ε`; иначе
(при `σ²/(2L) ≥ ε`) цель недостижима этой оценкой — пол `σ²/(2L)`. -/
theorem sgd_noise_floor {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (fstar L σ D ε : ℝ) (θstar : E) (x gt : ℕ → E) (T : ℕ)
    (hL : 0 < L) (hσ : 0 ≤ σ) (hD : 0 < D) (hε : 0 < ε)
    (hgap : σ ^ 2 / (2 * L) < ε)
    (h_convex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ ≤ f y)
    (h_attains : f θstar ≤ fstar)
    (hstep : ∀ t, x (t + 1) = x t - (1 / L) • gt t)
    (hunb : ∀ t, gt t = grad (x t))
    (hσb : ∀ t, ‖gt t‖ ^ 2 ≤ σ ^ 2) (hDb : ‖x 0 - θstar‖ ^ 2 ≤ D ^ 2)
    (hT : 0 < T)
    (hsteps : L * D ^ 2 / (2 * (ε - σ ^ 2 / (2 * L))) ≤ (T : ℝ)) :
    f ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, x t) - fstar ≤ ε := by
  have hγ : 0 < 1 / L := by positivity
  have h := sgd_rate_averaged_bounded f grad fstar (1 / L) σ D θstar x gt hγ hσ hD.le
    h_convex h_attains hstep hunb hσb hDb T hT
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsplit : D ^ 2 / (2 * (1 / L) * (T : ℝ)) + (1 / L) * σ ^ 2 / 2
      = L * D ^ 2 / (2 * (T : ℝ)) + σ ^ 2 / (2 * L) := by field_simp
  rw [hsplit] at h
  have hpos : 0 < ε - σ ^ 2 / (2 * L) := by linarith [hgap]
  have hden : 0 < 2 * (ε - σ ^ 2 / (2 * L)) := by positivity
  rw [div_le_iff₀ hden] at hsteps
  have hmain : L * D ^ 2 / (2 * (T : ℝ)) ≤ ε - σ ^ 2 / (2 * L) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (T : ℝ))]
    nlinarith [hsteps, sq_nonneg (L * D ^ 2 - 2), mul_pos hL (sq_pos_of_pos hD)]
  linarith [h, hmain]


/-- Поэлементная оценка минибатча для CE: `|V|·g_v` несмещена как оценка `ceGrad`
(среднее по равномерному `v ∈ V`): `(1/|V|) Σ_v |V|·g_v = ceGrad`. -/
theorem ce_minibatch_unbiased {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (t : V) (θ : EuclideanSpace ℝ (Fin d)) :
    (1 / (Fintype.card V : ℝ)) • ∑ v, (Fintype.card V : ℝ) •
        (WithLp.toLp 2 (fun j => (Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v
          - if v = t then 1 else 0) * X v j))
      = ceGrad X t θ := by
  classical
  have hN : (Fintype.card V : ℝ) ≠ 0 := by
    have := Fintype.card_pos (α := V)
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt this)
  rw [ceGrad]
  ext j
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_congr rfl (fun v _ => by rw [one_div, inv_mul_cancel₀ hN, one_smul])]
  simp [Finset.sum_apply]


end NoPL

end Hagi.Optimization.PLRate
