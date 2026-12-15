/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

set_option linter.style.header false

/-!
# Сглаженная ценность над неделимыми допустимыми планами

`Φ_τ(v) = τ · log ∑_{x ∈ s} exp(⟪v, x⟫ / τ)` на конечном множестве `s` планов.
Планы остаются целыми; сглаживается только выбор. `s` — любое конечное
множество целых планов, удовлетворяющих сразу нескольким ограничениям.
-/

open scoped Topology
open Filter

namespace Hagi.Optimization

variable {n : ℕ} (s : Finset (Fin n → ℝ))

/-- Скалярное произведение ценности `v` и плана `x`. -/
def planDot (v x : Fin n → ℝ) : ℝ := ∑ i, v i * x i

/-- **Сглаженная ценность над конечным множеством допустимых целых планов.**
`Φ_τ(v) = τ · log ∑_{x ∈ s} exp(⟪v, x⟫ / τ)`. При `τ > 0` гладкая и выпуклая по `v` выпуклость вдоль направлений и гессиан как ковариация планов доказаны в `Hagi.Model.SmoothValConvex` (`smoothVal_convex_dir`);
порождает распределение Гиббса на допустимых планах. -/
noncomputable def smoothVal (τ : ℝ) (v : Fin n → ℝ) : ℝ :=
  τ * Real.log (∑ x ∈ s, Real.exp (planDot v x / τ))

/-- Веса Гиббса на планах. -/
noncomputable def gibbs (τ : ℝ) (v : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.exp (planDot v x / τ) / ∑ y ∈ s, Real.exp (planDot v y / τ)

section Bounds

variable {n : ℕ} {s : Finset (Fin n → ℝ)} {τ : ℝ} {v : Fin n → ℝ}

/-- Ценность лучшего допустимого плана. -/
noncomputable def bestVal (hs : s.Nonempty) (v : Fin n → ℝ) : ℝ := s.sup' hs (planDot v)

theorem sum_exp_pos (τ : ℝ) (v : Fin n → ℝ) (hs : s.Nonempty) : 0 < ∑ x ∈ s, Real.exp (planDot v x / τ) :=
  Finset.sum_pos (fun _x _ => Real.exp_pos _) hs

theorem le_smoothVal (hτ : 0 < τ) {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ s) :
    planDot v x₀ ≤ smoothVal s τ v := by
  have hpos : ∀ y ∈ s, (0 : ℝ) < Real.exp (planDot v y / τ) := fun y _ => Real.exp_pos _
  have h1 : Real.exp (planDot v x₀ / τ) ≤ ∑ y ∈ s, Real.exp (planDot v y / τ) :=
    Finset.single_le_sum (fun y hy => (hpos y hy).le) hx₀
  have h2 := Real.log_le_log (hpos x₀ hx₀) h1
  rw [Real.log_exp] at h2
  unfold smoothVal
  calc planDot v x₀ = τ * (planDot v x₀ / τ) := by field_simp
    _ ≤ τ * Real.log (∑ y ∈ s, Real.exp (planDot v y / τ)) := mul_le_mul_of_nonneg_left h2 hτ.le

/-- **Верхняя граница: зазор сглаживания не больше `τ · log |s|`.** -/
theorem smoothVal_le (hτ : 0 < τ) (hs : s.Nonempty) :
    smoothVal s τ v ≤ bestVal hs v + τ * Real.log s.card := by
  obtain ⟨x₀, hx₀, hmax⟩ := s.exists_max_image (planDot v) hs
  have hsum : ∑ y ∈ s, Real.exp (planDot v y / τ) ≤ Real.exp (Real.log s.card + planDot v x₀ / τ) := by
    have h1 : ∀ y ∈ s, Real.exp (planDot v y / τ) ≤ Real.exp (planDot v x₀ / τ) := fun y hy => by
      rw [Real.exp_le_exp]; exact div_le_div_of_nonneg_right (hmax y hy) hτ.le
    have h2 := Finset.sum_le_card_nsmul s (fun y => Real.exp (planDot v y / τ)) _ h1
    rw [Real.exp_add, Real.exp_log (by exact_mod_cast Finset.card_pos.mpr hs)]
    simpa using h2
  have hlt : (0:ℝ) < ∑ y ∈ s, Real.exp (planDot v y / τ) :=
    Finset.sum_pos (fun y _ => Real.exp_pos _) hs
  have h2 : Real.log (∑ y ∈ s, Real.exp (planDot v y / τ)) ≤ Real.log s.card + planDot v x₀ / τ :=
    (Real.log_le_iff_le_exp hlt).mpr hsum
  have hbest : bestVal hs v = planDot v x₀ :=
    le_antisymm (Finset.sup'_le _ _ hmax) (Finset.le_sup' (planDot v) hx₀)
  unfold smoothVal
  rw [hbest]
  have : τ * (Real.log s.card + planDot v x₀ / τ) = planDot v x₀ + τ * Real.log s.card := by
    field_simp; ring
  calc τ * Real.log (∑ y ∈ s, Real.exp (planDot v y / τ))
      ≤ τ * (Real.log s.card + planDot v x₀ / τ) := mul_le_mul_of_nonneg_left h2 hτ.le
    _ = planDot v x₀ + τ * Real.log s.card := this

end Bounds

section Cooling

variable {n : ℕ} {s : Finset (Fin n → ℝ)}

/-- **Предел при охлаждении: `Φ_τ → best` при `τ → 0+`.** Зазор сглаживания
`τ · log |s|` стремится к нулю, поэтому сглаживание асимптотически точно. -/
theorem smoothVal_tendsto_best (hs : s.Nonempty) (v : Fin n → ℝ) :
    Tendsto (fun τ : ℝ => smoothVal s τ v) (𝓝[>] (0:ℝ)) (𝓝 (bestVal hs v)) := by
  have hlo : ∀ᶠ τ in 𝓝[>] (0:ℝ), bestVal hs v ≤ smoothVal s τ v := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    refine Finset.sup'_le _ _ fun y hy => ?_
    exact le_smoothVal hτ hy
  have hhi : ∀ᶠ τ in 𝓝[>] (0:ℝ), smoothVal s τ v ≤ bestVal hs v + τ * Real.log s.card := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact smoothVal_le hτ hs
  have hz : Tendsto (fun τ : ℝ => τ) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have htop : Tendsto (fun τ : ℝ => bestVal hs v + τ * Real.log s.card) (𝓝[>] (0:ℝ))
      (𝓝 (bestVal hs v)) := by
    have h1 : Tendsto (fun τ : ℝ => τ * Real.log s.card) (𝓝[>] (0:ℝ)) (𝓝 (0 * Real.log s.card)) :=
      hz.mul_const _
    have h2 : Tendsto (fun τ : ℝ => (bestVal hs v : ℝ)) (𝓝[>] (0:ℝ)) (𝓝 (bestVal hs v)) := tendsto_const_nhds
    convert h2.add h1 using 1 <;> simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop hlo hhi

/-- Вероятности Гиббса суммируются в единицу: это распределение на допустимых
планах, поэтому любой выбранный план допустим. -/
theorem sum_gibbs (_hτ : 0 < τ) (hs : s.Nonempty) (v : Fin n → ℝ) :
    ∑ x ∈ s, gibbs s τ v x = 1 := by
  unfold gibbs
  rw [← Finset.sum_div]
  exact div_self (sum_exp_pos τ v hs).ne'

/-- **Производная по ценности — вероятность выбора.** Смещение ценности `v i` на
малую величину меняет `Φ` со скоростью `∑ x, P(x) · x i`, и это число лежит
в `[0, 1]`, если все планы имеют координаты в `[0, 1]`. -/
theorem marginal_mem (hτ : 0 < τ) (hs : s.Nonempty) (v : Fin n → ℝ) (i : Fin n)
    (hb : ∀ x ∈ s, ∀ j, 0 ≤ x j ∧ x j ≤ 1) :
    0 ≤ ∑ x ∈ s, gibbs s τ v x * x i ∧ ∑ x ∈ s, gibbs s τ v x * x i ≤ 1 := by
  have hn : ∀ x ∈ s, 0 ≤ gibbs s τ v x := fun x _ => by
    unfold gibbs; exact div_pos (Real.exp_pos _) (sum_exp_pos τ v hs) |>.le
  constructor
  · exact Finset.sum_nonneg fun x hx => mul_nonneg (hn x hx) (hb x hx i).1
  · calc ∑ x ∈ s, gibbs s τ v x * x i ≤ ∑ x ∈ s, gibbs s τ v x * 1 :=
        Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hb x hx i).2 (hn x hx)
      _ = 1 := by simp [sum_gibbs hτ hs v]

end Cooling

section Derivative

variable {n : ℕ} {τ : ℝ} (i : Fin n) (t : ℝ) (x v : Fin n → ℝ)

theorem planDot_update (u : ℝ) :
    planDot (Function.update v i u) x = planDot v x + (u - v i) * x i := by
  unfold planDot
  have h : ∀ j : Fin n, Function.update v i u j * x j = (v j * x j + (if j = i then 1 else 0) * ((u - v i) * x i)) := by
    intro j; by_cases hj : j = i
    · subst hj; simp [Function.update_self]; ring
    · simp only [Function.update_of_ne hj]
      by_cases hji : j = i
      · exact absurd hji hj
      · simp only [ite_eq_right hji, zero_mul, add_zero]
  rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_add_distrib]
  simp

theorem dot_update_deriv : HasDerivAt (fun u : ℝ => planDot (Function.update v i u) x) (x i) t := by
  have h : (fun u : ℝ => planDot (Function.update v i u) x) =
      fun u : ℝ => planDot v x + (u - v i) * x i := by funext u; exact planDot_update i x v u
  rw [h]
  simpa [mul_one, mul_comm] using
    (((hasDerivAt_id t).sub_const (v i)).const_mul (x i)).const_add (planDot v x)

theorem exp_update_deriv : HasDerivAt
    (fun u : ℝ => Real.exp (planDot (Function.update v i u) x / τ))
    (Real.exp (planDot v x / τ) * (x i / τ)) (v i) := by
  have h := (dot_update_deriv i (v i) x v).div_const τ |>.exp
  convert h using 1 <;> simp




set_option maxHeartbeats 800000 in
theorem hasDerivAt_smoothVal {n : ℕ} (s : Finset (Fin n → ℝ)) (hτ : τ ≠ 0) (hs : s.Nonempty)
    (i : Fin n) (v : Fin n → ℝ) :
    HasDerivAt (fun u : ℝ => smoothVal s τ (Function.update v i u))
      (∑ x ∈ s, gibbs s τ v x * x i) (v i) := by
  have hS : HasDerivAt (fun u : ℝ => ∑ x ∈ s, Real.exp (planDot (Function.update v i u) x / τ))
      (∑ x ∈ s, Real.exp (planDot v x / τ) * (x i / τ)) (v i) :=
    HasDerivAt.fun_sum fun x _ => exp_update_deriv i x v (τ := τ)
  have hpos : (0:ℝ) < ∑ x ∈ s, Real.exp (planDot v x / τ) := sum_exp_pos τ v hs
  have hne : (∑ x ∈ s, Real.exp (planDot (Function.update v i (v i)) x / τ)) ≠ 0 := by
    simp only [planDot_update, sub_self, zero_mul, add_zero]
    exact hpos.ne'
  have h := (HasDerivAt.log hS hne).const_mul τ
  refine h.congr_deriv ?_
  unfold gibbs
  simp only [planDot_update, sub_self, zero_mul, add_zero]
  rw [mul_div_assoc', div_eq_iff hpos.ne']
  have hterm : ∀ y ∈ s, τ * (Real.exp (planDot v y / τ) * (y i / τ)) = Real.exp (planDot v y / τ) * y i := by
    intro y _; field_simp
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm]
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, div_mul_cancel₀ _ hpos.ne']

end Derivative
section SecondDerivative
variable {n : ℕ} {s : Finset (Fin n → ℝ)} {τ : ℝ}

/-- Сумма экспонент вдоль координаты `i`. -/
noncomputable def sumExp (s : Finset (Fin n → ℝ)) (τ : ℝ) (i : Fin n) (v : Fin n → ℝ) (u : ℝ) : ℝ :=
  ∑ x ∈ s, Real.exp (planDot (Function.update v i u) x / τ)

/-- Первый момент координаты `x i` по Гиббсу в точке `u` (он же `Φ'(u)`). -/
noncomputable def gibbsMean (s : Finset (Fin n → ℝ)) (τ : ℝ) (i : Fin n) (v : Fin n → ℝ) (u : ℝ) : ℝ :=
  ∑ x ∈ s, gibbs s τ (Function.update v i u) x * x i

/-- Второй момент координаты `x i` по Гиббсу в точке `u`. -/
noncomputable def gibbsSqMean (s : Finset (Fin n → ℝ)) (τ : ℝ) (i : Fin n) (v : Fin n → ℝ) (u : ℝ) : ℝ :=
  ∑ x ∈ s, gibbs s τ (Function.update v i u) x * x i * x i

/-- `gibbs = exp / sumExp`. -/
theorem gibbs_eq (i : Fin n) (v : Fin n → ℝ) (u : ℝ) (x : Fin n → ℝ) :
    gibbs s τ (Function.update v i u) x = Real.exp (planDot (Function.update v i u) x / τ) / sumExp s τ i v u := rfl

/-- Положительность `sumExp`. -/
theorem sumExp_pos (τ : ℝ) (i : Fin n) (v : Fin n → ℝ) (u : ℝ) (hs : s.Nonempty) : 0 < sumExp s τ i v u :=
  sum_exp_pos τ (Function.update v i u) hs

/-- Производная `sumExp` в точке `v i`. -/
theorem hasDerivAt_sumExp (τ : ℝ) (i : Fin n) (v : Fin n → ℝ) :
    HasDerivAt (sumExp s τ i v)
      (∑ x ∈ s, Real.exp (planDot v x / τ) * (x i / τ)) (v i) := by
  unfold sumExp
  exact HasDerivAt.fun_sum fun x _ => exp_update_deriv i x v (τ := τ)

/-- **Производная гиббсовского веса:** `P_x' = P_x·(x i − m)/τ`, `m = ∑ P_y·y i`. -/
theorem hasDerivAt_gibbs (τ : ℝ) (i : Fin n) (v : Fin n → ℝ) (x : Fin n → ℝ) (hs : s.Nonempty) (hτ : τ ≠ 0) :
    HasDerivAt (fun u => gibbs s τ (Function.update v i u) x)
      (gibbs s τ v x * (x i - gibbsMean s τ i v (v i)) / τ) (v i) := by
  have hS := hasDerivAt_sumExp (s := s) τ i v
  have hx := exp_update_deriv i x v (τ := τ)
  have hpos := sumExp_pos (s := s) τ i v (v i) hs
  have hd := hx.div hS (ne_of_gt hpos)
  refine hd.congr_deriv ?_
  unfold gibbs sumExp gibbsMean
  rw [Function.update_eq_self i v]
  have hm : gibbsMean s τ i v (v i)
      = (∑ y ∈ s, Real.exp (planDot v y / τ) * y i) / ∑ y ∈ s, Real.exp (planDot v y / τ) := by
    unfold gibbsMean
    simp only [gibbs, Function.update_eq_self]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
  have heq : (fun x => gibbs s τ v x * x i)
      = fun x => gibbs s τ (Function.update v i (v i)) x * x i := funext fun x => by
    rw [Function.update_eq_self]
  rw [heq]
  rw [show ∑ x ∈ s, gibbs s τ (Function.update v i (v i)) x * x i = gibbsMean s τ i v (v i) from rfl, hm]
  have hS : (∑ y ∈ s, Real.exp (planDot v y / τ)) ≠ 0 := (sum_exp_pos τ v hs).ne'
  field_simp
  simp_rw [div_eq_mul_inv]
  have e : τ * (∑ x ∈ s, Real.exp (planDot v x * τ⁻¹) * x i * τ⁻¹)
      = ∑ x ∈ s, Real.exp (planDot v x * τ⁻¹) * x i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by field_simp
  congr 1

/-- **Разложение взвешенной дисперсии (алгебра).** Для весов `p` с суммой `1`
и величин `a`: `∑ p·(a − m)² = ∑ p·a² − m²`, где `m = ∑ p·a`. -/
theorem weighted_var_eq {ι : Type*} (s : Finset ι) (p a : ι → ℝ) (hp : ∑ x ∈ s, p x = 1) :
    ∑ x ∈ s, p x * (a x - (∑ y ∈ s, p y * a y)) ^ 2
      = (∑ x ∈ s, p x * a x * a x) - (∑ y ∈ s, p y * a y) ^ 2 := by
  have e : ∀ x ∈ s, p x * (a x - (∑ y ∈ s, p y * a y)) ^ 2
      = p x * a x * a x - 2 * (∑ y ∈ s, p y * a y) * (p x * a x)
        + (∑ y ∈ s, p y * a y) ^ 2 * p x := by
    intro x _
    ring
  rw [Finset.sum_congr rfl e]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp]
  ring

/-- **Взвешенная ковариация — второй момент минус произведение средних:**
`∑ p·(a − m_a)·a = ∑ p·a² − m_a²`. -/
theorem weighted_var_mul_eq {ι : Type*} (s : Finset ι) (p a : ι → ℝ) (hp : ∑ x ∈ s, p x = 1) :
    ∑ x ∈ s, p x * (a x - (∑ y ∈ s, p y * a y)) * a x
      = (∑ x ∈ s, p x * a x * a x) - (∑ y ∈ s, p y * a y) ^ 2 := by
  have h := weighted_var_eq s p a hp
  have hz : ∑ x ∈ s, p x * (a x - (∑ y ∈ s, p y * a y)) = 0 := by
    have e2 : ∀ x ∈ s, p x * (a x - (∑ y ∈ s, p y * a y)) = p x * a x - (∑ y ∈ s, p y * a y) * p x := by
      intro x _
      ring
    rw [Finset.sum_congr rfl e2]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hp]
    ring
  have hexp : ∀ x ∈ s, p x * (a x - (∑ y ∈ s, p y * a y)) * a x
      = p x * (a x - (∑ y ∈ s, p y * a y)) ^ 2
        + (∑ y ∈ s, p y * a y) * (p x * (a x - (∑ y ∈ s, p y * a y))) := by
    intro x _
    ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, h, ← Finset.mul_sum, hz]
  ring

/-- **Производная первого момента по Гиббсу — дисперсия, делённая на `τ`:**
`(∑ P(u)·x i)' = (∑ P·(x i)² − (∑ P·x i)²)/τ`. Вместе с `hasDerivAt_smoothVal`
(`Φ' = ∑ P·x i`) это даёт `Φ'' = Var_P(x i)/τ`: гессиан сглаженной ценности в базисе
координат — ковариация планов по Гиббсу, делённая на `τ`. -/
theorem hasDerivAt_gibbsMean {n : ℕ} (s : Finset (Fin n → ℝ)) (τ : ℝ) (hτ : τ ≠ 0)
    (hs : s.Nonempty) (i : Fin n) (v : Fin n → ℝ) :
    HasDerivAt (fun u => gibbsMean s τ i v u)
      ((gibbsSqMean s τ i v (v i) - (gibbsMean s τ i v (v i)) ^ 2) / τ) (v i) := by
  have hsum : HasDerivAt (fun u => ∑ x ∈ s, gibbs s τ (Function.update v i u) x * x i)
      (∑ x ∈ s, gibbs s τ v x * (x i - gibbsMean s τ i v (v i)) / τ * x i) (v i) :=
    HasDerivAt.fun_sum (u := s) (fun x _ => (hasDerivAt_gibbs τ i v x hs hτ).mul_const (x i))
  refine hsum.congr_deriv ?_
  simp only [gibbsMean, Function.update_eq_self]
  have hP : (∑ x ∈ s, gibbs s τ v x) = 1 := by
    unfold gibbs
    rw [← Finset.sum_div]
    exact div_self (sum_exp_pos τ v hs).ne'
  have key := weighted_var_mul_eq s (fun x => gibbs s τ v x) (fun x => x i) hP
  have e : (∑ x ∈ s, gibbs s τ v x * (x i - ∑ y ∈ s, gibbs s τ v y * y i) / τ * x i)
      = (∑ x ∈ s, gibbs s τ v x * (x i - ∑ y ∈ s, gibbs s τ v y * y i) * x i) / τ := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e, key]
  unfold gibbsSqMean
  simp only [Function.update_eq_self]

/-- **Вторая производная сглаженной ценности неотрицательна:** `Var_P(x i)/τ ≥ 0` при
`τ > 0` — сглаженная ценность выпукла по каждой координате ценностей действий. -/
theorem gibbs_var_nonneg {n : ℕ} (s : Finset (Fin n → ℝ)) (τ : ℝ) (_hτ : 0 < τ)
    (hs : s.Nonempty) (i : Fin n) (v : Fin n → ℝ) :
    0 ≤ gibbsSqMean s τ i v (v i) - (gibbsMean s τ i v (v i)) ^ 2 := by
  have hP : (∑ x ∈ s, gibbs s τ v x) = 1 := by
    unfold gibbs
    rw [← Finset.sum_div]
    exact div_self (sum_exp_pos τ v hs).ne'
  have key := weighted_var_eq s (fun x => gibbs s τ v x) (fun x => x i) hP
  have hnn : 0 ≤ ∑ x ∈ s, gibbs s τ v x * (x i - ∑ y ∈ s, gibbs s τ v y * y i) ^ 2 := by
    refine Finset.sum_nonneg fun x _ => ?_
    exact mul_nonneg (by unfold gibbs; positivity) (sq_nonneg _)
  unfold gibbsSqMean gibbsMean
  simp only [Function.update_eq_self]
  rw [← key]
  exact hnn



end SecondDerivative
end Hagi.Optimization
