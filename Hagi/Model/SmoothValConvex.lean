/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Analysis.Convex.Deriv
import Hagi.Optimization.IndivisibleSmooth
import Hagi.Model.SoftmaxRangeMajorant

/-!
# Сглаженная ценность: выпуклость и гессиан

Закрывает пункт «не доказано: выпуклость по `v` и вид гессиана как ковариации
планов» для `Hagi.Optimization.smoothVal` (было сверено численно).

* `planDot_add_smul`, `smoothDirSum`, `hasDerivAt_exp_lin_div`,
  `smoothDirSum_deriv`, `smoothDirSum_deriv'` — производные суммы экспонент
  вдоль направления `d`.
* `cauchy_weighted` — взвешенный Коши–Буняковский:
  `(∑ b·e)² ≤ (∑ b²·e)(∑ e)` при `e ≥ 0`.
* `smoothDir_second_nonneg` — числитель второй производной `log S`
  неотрицателен.
* `smoothVal_convex_dir` — `t ↦ smoothVal s τ (v + t•d)` выпукла на `ℝ` при
  `τ > 0`; вторая производная равна `τ·(E_q[b²] − E_q[b]²)`, где `q` — веса
  Гиббса, `b x = ⟪d,x⟪/τ`, то есть ковариации планов по Гиббсу в направлении `d`.
* `finite_var_le_range_finset` — Поповицу на произвольном `Finset`.
* `hasDerivAt_smoothVal_dir`, `_dir'`, `smoothVal_dir_second_eq_var` —
  производные вдоль направления; вторая равна `τ·Var_q(b)`.
* `smoothVal_dir_second_le` — при `|⟪d,x⟫| ≤ R` на `s` вторая производная не
  превосходит `R²/τ²`; `smoothVal_dir_nonneg` — она неотрицательна.
* `smoothVal_descent_dir` — градиентный шаг `η = −gτ/R²` вдоль направления
  уменьшает `smoothVal` не менее чем на `g²τ/(2R²)`.
* `add_smul_update`, `planDot_update_basis` — сдвиг вдоль `e_i` = обновление
  координаты; `⟪e_i,x⟫ = x i`.
* `smoothVal_coord_step` — покоординатный градиентный шаг по `smoothVal` с
  гарантией убывания `g²τ/(2R²)`, `g` — среднее `x i` по Гиббсу.
-/

open scoped Topology

namespace Hagi.Model

open Hagi.Optimization

variable {n : ℕ} (s : Finset (Fin n → ℝ)) (v d : Fin n → ℝ) (τ : ℝ)

/-- `planDot (v + t•d) x = planDot v x + t·planDot d x`. -/
theorem planDot_add_smul (t : ℝ) (x : Fin n → ℝ) :
    planDot (v + t • d) x = planDot v x + t * planDot d x := by
  unfold planDot
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)

/-- Сумма экспонент вдоль направления: `S t = ∑ x ∈ s, exp((⟪v,x⟪ + t⟪d,x⟪)/τ)`. -/
noncomputable def smoothDirSum (s : Finset (Fin n → ℝ)) (τ : ℝ) (v d : Fin n → ℝ) : ℝ → ℝ :=
  fun t => ∑ x ∈ s, Real.exp ((planDot v x + t * planDot d x) / τ)

theorem smoothDirSum_pos (hs : s.Nonempty) (t : ℝ) : 0 < smoothDirSum s τ v d t :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) hs

theorem hasDerivAt_exp_lin_div (A B τ t : ℝ) :
    HasDerivAt (fun y => Real.exp ((A + y * B) / τ)) ((B / τ) * Real.exp ((A + t * B) / τ)) t := by
  have hlin : HasDerivAt (fun y => (A + y * B) / τ) (B / τ) t := by
    have h1 : HasDerivAt (fun y => A + y * B) B t :=
      ((hasDerivAt_const t A).add ((hasDerivAt_id t).mul_const B)).congr_deriv (by ring)
    have h2 := h1.div_const τ
    exact h2.congr_deriv (by ring)
  exact hlin.exp.congr_deriv (by ring)

theorem smoothDirSum_deriv (t : ℝ) :
    HasDerivAt (smoothDirSum s τ v d)
      (∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + t * planDot d x) / τ)) t := by
  refine HasDerivAt.fun_sum (fun x _ => ?_)
  have h := hasDerivAt_exp_lin_div (planDot v x) (planDot d x) τ t
  exact h.congr_deriv (by ring)

theorem smoothDirSum_deriv' (t : ℝ) :
    HasDerivAt (fun y => ∑ x ∈ s, (planDot d x / τ) *
        Real.exp ((planDot v x + y * planDot d x) / τ))
      (∑ x ∈ s, (planDot d x / τ) * ((planDot d x / τ) *
          Real.exp ((planDot v x + t * planDot d x) / τ))) t := by
  refine HasDerivAt.fun_sum (fun x _ => ?_)
  have h := hasDerivAt_exp_lin_div (planDot v x) (planDot d x) τ t
  exact ((hasDerivAt_const t (planDot d x / τ)).mul h).congr_deriv (by ring)

theorem cauchy_weighted (b e : (Fin n → ℝ) → ℝ) (he : ∀ x, 0 ≤ e x) (s : Finset (Fin n → ℝ)) :
    (∑ x ∈ s, b x * e x) ^ 2 ≤ (∑ x ∈ s, b x ^ 2 * e x) * (∑ x ∈ s, e x) := by
  classical
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun x => b x * Real.sqrt (e x))
    (fun x => Real.sqrt (e x))
  have h2 : (∑ x ∈ s, (b x * Real.sqrt (e x)) ^ 2) = ∑ x ∈ s, b x ^ 2 * e x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_pow, Real.sq_sqrt (he x)]
  have h3 : (∑ x ∈ s, b x * Real.sqrt (e x) * Real.sqrt (e x)) = ∑ x ∈ s, b x * e x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_assoc, Real.mul_self_sqrt (he x)]
  have h4 : (∑ x ∈ s, Real.sqrt (e x) ^ 2) = ∑ x ∈ s, e x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    exact Real.sq_sqrt (he x)
  rw [h2, h3, h4] at h
  exact h

theorem smoothDir_second_nonneg (t : ℝ) :
    0 ≤ (∑ x ∈ s, (planDot d x / τ) * ((planDot d x / τ) *
            Real.exp ((planDot v x + t * planDot d x) / τ))) * smoothDirSum s τ v d t
        - (∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + t * planDot d x) / τ))
          * (∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + t * planDot d x) / τ)) := by
  have hc := cauchy_weighted (fun x => planDot d x / τ)
    (fun x => Real.exp ((planDot v x + t * planDot d x) / τ)) (fun x => le_of_lt (Real.exp_pos _)) s
  have e1 : (∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + t * planDot d x) / τ))
      = ∑ x ∈ s, planDot d x / τ * Real.exp ((planDot v x + t * planDot d x) / τ) := rfl
  have e2 : (∑ x ∈ s, (planDot d x / τ) ^ 2 * Real.exp ((planDot v x + t * planDot d x) / τ))
      = ∑ x ∈ s, (planDot d x / τ) * ((planDot d x / τ) *
          Real.exp ((planDot v x + t * planDot d x) / τ)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  have e3 : (∑ x ∈ s, Real.exp ((planDot v x + t * planDot d x) / τ))
      = smoothDirSum s τ v d t := rfl
  rw [e2, e3] at hc
  nlinarith

/-- `smoothVal` вдоль направления равна `τ · log S`. -/
theorem smoothVal_dir_eq (t : ℝ) :
    smoothVal s τ (v + t • d) = τ * Real.log (smoothDirSum s τ v d t) := by
  unfold smoothVal smoothDirSum
  have h : (∑ x ∈ s, Real.exp (planDot (v + t • d) x / τ))
      = ∑ x ∈ s, Real.exp ((planDot v x + t * planDot d x) / τ) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [planDot_add_smul]
  rw [h]

/-- **Гессиан сглаженной ценности в направлении `d` — ковариация планов.**
`t ↦ smoothVal s τ (v + t•d)` выпукла на `ℝ`, и её вторая производная равна
`τ·(E_q[b²] − E_q[b]²) ≥ 0`, где `b x = ⟪d,x⟪/τ`, `q = gibbs` в точке
`v + t•d`. Закрывает «выпуклость по `v` и вид гессиана как ковариации». -/
theorem smoothVal_convex_dir (hτ : 0 < τ) (hs : s.Nonempty) :
    ConvexOn ℝ (Set.univ : Set ℝ) (fun t : ℝ => smoothVal s τ (v + t • d)) := by
  have hEq : (fun t : ℝ => smoothVal s τ (v + t • d))
      = (fun t : ℝ => τ * Real.log (smoothDirSum s τ v d t)) :=
    funext fun t => smoothVal_dir_eq s v d τ t
  rw [hEq]
  have hSpos : ∀ t, 0 < smoothDirSum s τ v d t := smoothDirSum_pos s v d τ hs
  -- производные log S
  have hL' : ∀ t, HasDerivAt (fun t => Real.log (smoothDirSum s τ v d t))
      ((∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + t * planDot d x) / τ))
        / smoothDirSum s τ v d t) t :=
    fun t => (smoothDirSum_deriv s v d τ t).log (hSpos t).ne'
  have hL'' : ∀ t, HasDerivAt (fun t => (∑ x ∈ s, (planDot d x / τ) *
          Real.exp ((planDot v x + t * planDot d x) / τ)) / smoothDirSum s τ v d t)
      (((∑ x ∈ s, (planDot d x / τ) * ((planDot d x / τ) *
            Real.exp ((planDot v x + t * planDot d x) / τ))) * smoothDirSum s τ v d t
        - (∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + t * planDot d x) / τ))
          * (∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + t * planDot d x) / τ)))
        / smoothDirSum s τ v d t ^ 2) t :=
    fun t => (smoothDirSum_deriv' s v d τ t).div (smoothDirSum_deriv s v d τ t) (hSpos t).ne'
  -- производные τ·log S
  have hF : ∀ t, HasDerivAt (fun t => τ * Real.log (smoothDirSum s τ v d t))
      (τ * ((∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + t * planDot d x) / τ))
        / smoothDirSum s τ v d t)) t :=
    fun t => ((hasDerivAt_const t τ).mul (hL' t)).congr_deriv (by ring)
  have hF' : ∀ t, HasDerivAt (fun t => τ * ((∑ x ∈ s, (planDot d x / τ) *
            Real.exp ((planDot v x + t * planDot d x) / τ)) / smoothDirSum s τ v d t))
      (τ * (((∑ x ∈ s, (planDot d x / τ) * ((planDot d x / τ) *
            Real.exp ((planDot v x + t * planDot d x) / τ))) * smoothDirSum s τ v d t
        - (∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + t * planDot d x) / τ))
          * (∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + t * planDot d x) / τ)))
        / smoothDirSum s τ v d t ^ 2)) t :=
    fun t => ((hasDerivAt_const t τ).mul (hL'' t)).congr_deriv (by ring)
  have hcont : Continuous (fun t => τ * Real.log (smoothDirSum s τ v d t)) :=
    Differentiable.continuous (fun t => (hF t).differentiableAt)
  have hcont' : Continuous (fun t => τ * ((∑ x ∈ s, (planDot d x / τ) *
            Real.exp ((planDot v x + t * planDot d x) / τ)) / smoothDirSum s τ v d t)) :=
    Differentiable.continuous (fun t => (hF' t).differentiableAt)
  have hd1 : deriv (fun t => τ * Real.log (smoothDirSum s τ v d t)) =
      (fun t => τ * ((∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + t * planDot d x) / τ))
        / smoothDirSum s τ v d t)) := funext fun t => (hF t).deriv
  have hd2 : deriv (fun t => τ * ((∑ x ∈ s, (planDot d x / τ) *
            Real.exp ((planDot v x + t * planDot d x) / τ)) / smoothDirSum s τ v d t)) =
      (fun t => τ * (((∑ x ∈ s, (planDot d x / τ) * ((planDot d x / τ) *
            Real.exp ((planDot v x + t * planDot d x) / τ))) * smoothDirSum s τ v d t
        - (∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + t * planDot d x) / τ))
          * (∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + t * planDot d x) / τ)))
        / smoothDirSum s τ v d t ^ 2)) := funext fun t => (hF' t).deriv
  apply convexOn_of_deriv2_nonneg convex_univ hcont.continuousOn
  · intro x _
    exact (hF x).differentiableAt.differentiableWithinAt
  · intro x _
    rw [hd1]
    exact (hF' x).differentiableAt.differentiableWithinAt
  · intro x _
    show 0 ≤ deriv (deriv (fun t => τ * Real.log (smoothDirSum s τ v d t))) x
    rw [hd1, hd2]
    have hnum := smoothDir_second_nonneg s v d τ x
    exact mul_nonneg hτ.le (div_nonneg hnum (sq_nonneg _))

/-- Первая производная `smoothVal` вдоль направления — среднее `⟪d,x⟫` по Гиббсу. -/
theorem hasDerivAt_smoothVal_dir (hs : s.Nonempty) (t : ℝ) :
    HasDerivAt (fun t : ℝ => smoothVal s τ (v + t • d))
      (τ * ((∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + t * planDot d x) / τ))
        / smoothDirSum s τ v d t)) t := by
  have hEq : (fun t : ℝ => smoothVal s τ (v + t • d)) = (fun t : ℝ => τ
        * Real.log (smoothDirSum s τ v d t)) :=
    funext fun t => smoothVal_dir_eq s v d τ t
  rw [hEq]
  have hL' : HasDerivAt (fun t => Real.log (smoothDirSum s τ v d t))
      ((∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + t * planDot d x) / τ))
        / smoothDirSum s τ v d t) t :=
    (smoothDirSum_deriv s v d τ t).log (smoothDirSum_pos s v d τ hs t).ne'
  exact ((hasDerivAt_const t τ).mul (hL')).congr_deriv (by ring)

/-- Вторая производная вдоль направления: `τ·(S''·S − S'·S')/S²`. -/
theorem hasDerivAt_smoothVal_dir' (_hs : s.Nonempty) (t : ℝ) :
    HasDerivAt (fun t : ℝ => τ * ((∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + t
        * planDot d x) / τ))
        / smoothDirSum s τ v d t))
      (τ * (((∑ x ∈ s, (planDot d x / τ) * ((planDot d x / τ) *
            Real.exp ((planDot v x + t * planDot d x) / τ))) * smoothDirSum s τ v d t
        - (∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + t * planDot d x) / τ))
          * (∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + t * planDot d x) / τ)))
        / smoothDirSum s τ v d t ^ 2)) t :=
  by
    have h := (smoothDirSum_deriv' s v d τ t).div (smoothDirSum_deriv s v d τ t)
      (smoothDirSum_pos s v d τ _hs t).ne'
    exact ((hasDerivAt_const t τ).mul h).congr_deriv (by ring)

/-- **Вторая производная вдоль направления — дисперсия `⟪d,x⟫/τ` по Гиббсу,
умноженная на `τ`.** -/
theorem smoothVal_dir_second_eq_var (hs : s.Nonempty) (t : ℝ) :
    (∑ x ∈ s, (Real.exp ((planDot v x + t * planDot d x) / τ) / smoothDirSum s τ v d t)
        * (planDot d x / τ) ^ 2)
        - (∑ x ∈ s, (Real.exp ((planDot v x + t * planDot d x) / τ) / smoothDirSum s τ v d t)
        * (planDot d x / τ)) ^ 2
      = (((∑ x ∈ s, (planDot d x / τ) * ((planDot d x / τ) *
            Real.exp ((planDot v x + t * planDot d x) / τ))) * smoothDirSum s τ v d t
        - (∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + t * planDot d x) / τ))
          * (∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + t * planDot d x) / τ)))
        / smoothDirSum s τ v d t ^ 2) := by
  have hS : smoothDirSum s τ v d t ≠ 0 := (smoothDirSum_pos s v d τ hs t).ne'
  have e2 : (∑ x ∈ s, (Real.exp ((planDot v x + t * planDot d x) / τ) / smoothDirSum s τ v d t)
        * (planDot d x / τ) ^ 2)
      = (∑ x ∈ s, (planDot d x / τ) * ((planDot d x / τ) * Real.exp ((planDot v x + t
        * planDot d x) / τ))) / smoothDirSum s τ v d t := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by field_simp
  have e1 : (∑ x ∈ s, (Real.exp ((planDot v x + t * planDot d x) / τ) / smoothDirSum s τ v d t)
        * (planDot d x / τ))
      = (∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + t * planDot d x) / τ))
        / smoothDirSum s τ v d t := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by field_simp
  rw [e2, e1]
  have hS2 : smoothDirSum s τ v d t ^ 2 ≠ 0 := (pow_pos (smoothDirSum_pos s v d τ hs t) 2).ne'
  rw [eq_div_iff hS2]
  have hc1 : (∑ x ∈ s, (planDot d x / τ) * ((planDot d x / τ) * Real.exp ((planDot v x + t
        * planDot d x) / τ))) / smoothDirSum s τ v d t * smoothDirSum s τ v d t ^ 2
      = (∑ x ∈ s, (planDot d x / τ) * ((planDot d x / τ) * Real.exp ((planDot v x + t
        * planDot d x) / τ))) * smoothDirSum s τ v d t := by
    field_simp
    exact Finset.sum_congr rfl fun x _ => by ring
  have hc2 : ((∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + t * planDot d x) / τ))
        / smoothDirSum s τ v d t) ^ 2 * smoothDirSum s τ v d t ^ 2
      = (∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + t * planDot d x) / τ))
        * (∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + t * planDot d x) / τ)) := by
    field_simp
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [sub_mul, hc1, hc2]
/-- **Поповицу для конечного распределения на произвольном `Finset`.** -/
theorem finite_var_le_range_finset {V : Type*} (s : Finset V) (p w : V → ℝ) (lo hi : ℝ)
    (hp : ∀ v ∈ s, 0 ≤ p v) (hpsum : ∑ v ∈ s, p v = 1)
    (hw : ∀ v ∈ s, lo ≤ w v ∧ w v ≤ hi) :
    (∑ v ∈ s, p v * w v ^ 2) - (∑ v ∈ s, p v * w v) ^ 2 ≤ (hi - lo) ^ 2 / 4 := by
  have hprod : ∀ v ∈ s, 0 ≤ p v * ((w v - lo) * (hi - w v)) := fun v hv =>
    mul_nonneg (hp v hv) (mul_nonneg (sub_nonneg.mpr (hw v hv).1)
      (sub_nonneg.mpr (hw v hv).2))
  have hsum : 0 ≤ ∑ v ∈ s, p v * ((w v - lo) * (hi - w v)) := Finset.sum_nonneg hprod
  have hexpand : ∀ v, p v * ((w v - lo) * (hi - w v))
      = p v * (w v * hi) - p v * w v ^ 2 - p v * (lo * hi) + p v * (lo * w v) := by
    intro v; ring
  simp only [hexpand] at hsum
  have e1 : ∑ v ∈ s, (p v * (w v * hi)) = (∑ v ∈ s, p v * w v) * hi := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ => by ring
  have e3 : ∑ v ∈ s, (p v * (lo * hi)) = lo * hi := by
    rw [← Finset.sum_mul, hpsum, one_mul]
  have e4 : ∑ v ∈ s, (p v * (lo * w v)) = (∑ v ∈ s, p v * w v) * lo := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ => by ring
  have hsum2 : (∑ v ∈ s, p v * (w v * hi)) - (∑ v ∈ s, p v * w v ^ 2) - (∑ v ∈ s, p v * (lo * hi))
      + (∑ v ∈ s, p v * (lo * w v)) ≥ 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum
    exact hsum
  rw [e1, e3, e4] at hsum2
  set m : ℝ := ∑ v ∈ s, p v * w v with hm
  have hvar : (∑ v ∈ s, p v * w v ^ 2) ≤ hi * m + lo * m - lo * hi := by linarith
  have hquad : (∑ v ∈ s, p v * w v ^ 2) - m ^ 2 ≤ (m - lo) * (hi - m) := by linarith
  have hamgm : (m - lo) * (hi - m) ≤ ((m - lo) + (hi - m)) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((m - lo) - (hi - m))]
  have hspan : ((m - lo) + (hi - m)) = hi - lo := by ring
  rw [hspan] at hamgm
  linarith

/-- Вторая производная вдоль направления ограничена `R²/τ`, если `|⟪d,x⟫| ≤ R`
на `s` (Поповицу: `Var_q(b) ≤ (2R/τ)²/4`). -/
theorem smoothVal_dir_second_le (hτ : 0 < τ) (hs : s.Nonempty) (R : ℝ)
    (hrange : ∀ x ∈ s, |planDot d x| ≤ R) (t : ℝ) :
    (∑ x ∈ s, (Real.exp ((planDot v x + t * planDot d x) / τ) / smoothDirSum s τ v d t)
        * (planDot d x / τ) ^ 2)
        - (∑ x ∈ s, (Real.exp ((planDot v x + t * planDot d x) / τ) / smoothDirSum s τ v d t)
        * (planDot d x / τ)) ^ 2
      ≤ (2 * R / τ) ^ 2 / 4 := by
  calc (∑ x ∈ s, (Real.exp ((planDot v x + t * planDot d x) / τ) / smoothDirSum s τ v d t)
        * (planDot d x / τ) ^ 2)
        - (∑ x ∈ s, (Real.exp ((planDot v x + t * planDot d x) / τ) / smoothDirSum s τ v d t)
        * (planDot d x / τ)) ^ 2
      ≤ (R / τ - -(R / τ)) ^ 2 / 4 := by
        apply finite_var_le_range_finset s _ _ (-(R / τ)) (R / τ)
        · intro x _
          exact div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (smoothDirSum_pos s v d τ hs t))
        · rw [← Finset.sum_div]
          exact div_self (smoothDirSum_pos s v d τ hs t).ne'
        · intro x hx
          have h := hrange x hx
          rw [abs_le] at h
          constructor
          · rw [show -(R / τ) = (-R) / τ from by ring]
            apply (div_le_div_iff_of_pos_right hτ).2
            nlinarith
          · apply (div_le_div_iff_of_pos_right hτ).2
            nlinarith
    _ = (2 * R / τ) ^ 2 / 4 := by ring

theorem smoothVal_dir_nonneg (hτ : 0 < τ) (u : ℝ) :
    0 ≤ τ * (((∑ x ∈ s, (planDot d x / τ) * ((planDot d x / τ) *
            Real.exp ((planDot v x + u * planDot d x) / τ))) * smoothDirSum s τ v d u
        - (∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + u * planDot d x) / τ))
          * (∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + u * planDot d x) / τ)))
        / smoothDirSum s τ v d u ^ 2) := by
  apply mul_nonneg hτ.le
  exact div_nonneg (smoothDir_second_nonneg s v d τ u) (sq_nonneg _)

set_option maxHeartbeats 1000000 in
/-- **Спуск по сглаженной ценности вдоль направления.** Если `|⟪d,x⟫| ≤ R` на `s`
(`R > 0`), `τ > 0`, то шаг `η = −g·τ/R²` по направлению `d` (градиентный шаг
с шагом `1/L`, `L = R²/τ`) уменьшает `smoothVal` не менее чем на `g²τ/(2R²)`,
где `g` — производная вдоль направления (среднее `⟪d,x⟫` по Гиббсу). -/
theorem smoothVal_descent_dir (hτ : 0 < τ) (hs : s.Nonempty) (R : ℝ) (hR : 0 < R)
    (hrange : ∀ x ∈ s, |planDot d x| ≤ R) (t : ℝ) :
    smoothVal s τ (v + (t - (deriv (fun u => smoothVal s τ (v + u • d)) t) * τ / R ^ 2) • d)
      ≤ smoothVal s τ (v + t • d)
        - (deriv (fun u => smoothVal s τ (v + u • d)) t) ^ 2 * τ / (2 * R ^ 2) := by
  -- обозначения
  set g : ℝ := deriv (fun u => smoothVal s τ (v + u • d)) t with hgdef
  set η : ℝ := -g * τ / R ^ 2 with hηdef
  -- G u = F (t + u), F — вдоль направления
  have hF : ∀ u, HasDerivAt (fun u => smoothVal s τ (v + u • d))
      (τ * ((∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + u * planDot d x) / τ))
        / smoothDirSum s τ v d u)) u := hasDerivAt_smoothVal_dir s v d τ hs
  have hF' : ∀ u, HasDerivAt (fun u => τ * ((∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x
        + u * planDot d x) / τ))
        / smoothDirSum s τ v d u))
      (τ * (((∑ x ∈ s, (planDot d x / τ) * ((planDot d x / τ) *
            Real.exp ((planDot v x + u * planDot d x) / τ))) * smoothDirSum s τ v d u
        - (∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + u * planDot d x) / τ))
          * (∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + u * planDot d x) / τ)))
        / smoothDirSum s τ v d u ^ 2)) u := hasDerivAt_smoothVal_dir' s v d τ hs
  -- |F''| ≤ R²/τ
  have hbdd : ∀ u, |τ * (((∑ x ∈ s, (planDot d x / τ) * ((planDot d x / τ) *
            Real.exp ((planDot v x + u * planDot d x) / τ))) * smoothDirSum s τ v d u
        - (∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + u * planDot d x) / τ))
          * (∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + u * planDot d x) / τ)))
        / smoothDirSum s τ v d u ^ 2)| ≤ R ^ 2 / τ := by
    intro u
    have hlo := smoothVal_dir_nonneg s v d τ hτ u
    have hhi := smoothVal_dir_second_le s v d τ hτ hs R hrange u
    have heq := smoothVal_dir_second_eq_var s v d τ hs u
    rw [heq] at hhi
    have hfrac : (((∑ x ∈ s, (planDot d x / τ) * ((planDot d x / τ) *
            Real.exp ((planDot v x + u * planDot d x) / τ))) * smoothDirSum s τ v d u
        - (∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + u * planDot d x) / τ))
          * (∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + u * planDot d x) / τ)))
        / smoothDirSum s τ v d u ^ 2) ≤ R ^ 2 / τ ^ 2 := by
      have h4 : (2 * R / τ) ^ 2 / 4 = R ^ 2 / τ ^ 2 := by ring
      rw [← h4]
      exact hhi
    rw [abs_le]
    constructor
    · have hpos : 0 < R ^ 2 / τ := div_pos (sq_pos_of_pos hR) hτ
      nlinarith [mul_nonneg hτ.le hlo]
    · have h5 : τ * (R ^ 2 / τ ^ 2) = R ^ 2 / τ := by field_simp
      nlinarith [hfrac]
  -- производные G u = F (t + u)
  have hlin : ∀ u, HasDerivAt (fun y => t + y) 1 u := fun u =>
    ((hasDerivAt_const u t).add (hasDerivAt_id u)).congr_deriv (by ring)
  have hG : ∀ u, HasDerivAt (fun u => smoothVal s τ (v + (t + u) • d))
      (τ * ((∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + (t + u) * planDot d x) / τ))
        / smoothDirSum s τ v d (t + u))) u := fun u =>
    ((hF (t + u)).comp u (hlin u)).congr_deriv (by ring)
  have hG' : ∀ u, HasDerivAt (fun u => τ * ((∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x
        + (t + u) * planDot d x) / τ))
        / smoothDirSum s τ v d (t + u)))
      (τ * (((∑ x ∈ s, (planDot d x / τ) * ((planDot d x / τ) *
            Real.exp ((planDot v x + (t + u) * planDot d x) / τ))) * smoothDirSum s τ v d (t + u)
        - (∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + (t + u) * planDot d x) / τ))
          * (∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + (t + u) * planDot d x) / τ)))
        / smoothDirSum s τ v d (t + u) ^ 2)) u := fun u =>
    ((hF' (t + u)).comp u (hlin u)).congr_deriv (by ring)
  have hK : ∀ u, |τ * (((∑ x ∈ s, (planDot d x / τ) * ((planDot d x / τ) *
            Real.exp ((planDot v x + (t + u) * planDot d x) / τ))) * smoothDirSum s τ v d (t + u)
        - (∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + (t + u) * planDot d x) / τ))
          * (∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + (t + u) * planDot d x) / τ)))
        / smoothDirSum s τ v d (t + u) ^ 2)| ≤ R ^ 2 / τ := fun u => hbdd (t + u)
  have hrem := remainder_bound_of_deriv2 (fun u => smoothVal s τ (v + (t + u) • d))
    (fun u => τ * ((∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + (t + u) * planDot d x)
        / τ))
        / smoothDirSum s τ v d (t + u)))
    (fun u => τ * (((∑ x ∈ s, (planDot d x / τ) * ((planDot d x / τ) *
            Real.exp ((planDot v x + (t + u) * planDot d x) / τ))) * smoothDirSum s τ v d (t + u)
        - (∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + (t + u) * planDot d x) / τ))
          * (∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + (t + u) * planDot d x) / τ)))
        / smoothDirSum s τ v d (t + u) ^ 2)) (R ^ 2 / τ) η hG hG' hK
  -- значения в 0 и η
  have hG0 : (fun u => smoothVal s τ (v + (t + u) • d)) 0 = smoothVal s τ (v + t • d) := by simp
  have hGη : (fun u => smoothVal s τ (v + (t + u) • d)) η = smoothVal s τ (v + (t - g * τ
        / R ^ 2) • d) := by
    rw [hηdef]; congr 1; ring
  have hG'0 : (fun u => τ * ((∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + (t + u)
        * planDot d x) / τ))
        / smoothDirSum s τ v d (t + u))) 0 = g := by
    have hd := (hF t).deriv
    have hz : t + 0 = t := by ring
    show τ * ((∑ x ∈ s, (planDot d x / τ) * Real.exp ((planDot v x + (t + 0) * planDot d x) / τ))
        / smoothDirSum s τ v d (t + 0)) = g
    rw [hz]
    exact hd.symm
  rw [abs_le] at hrem
  have hd := (hF t).deriv
  have hz0 : t + 0 = t := by ring
  rw [hz0] at hrem
  have hgg : τ * ((∑ x ∈ s, planDot d x / τ * Real.exp ((planDot v x + t * planDot d x) / τ))
        / smoothDirSum s τ v d t) = g := by rw [← hd]
  rw [hgg] at hrem
  have hfinal : smoothVal s τ (v + (t + η) • d) ≤ smoothVal s τ (v + t • d) + η * g + (R ^ 2 / τ)
        * η ^ 2 / 2 := by
    linarith [hrem.2]
  have hηeq : t + η = t - g * τ / R ^ 2 := by rw [hηdef]; ring
  rw [hηeq] at hfinal
  have hcalc : η * g + (R ^ 2 / τ) * η ^ 2 / 2 = -g ^ 2 * τ / (2 * R ^ 2) := by
    rw [hηdef]
    field_simp
    ring
  have hlast : smoothVal s τ (v + (t - g * τ / R ^ 2) • d)
      ≤ smoothVal s τ (v + t • d) + (-g ^ 2 * τ / (2 * R ^ 2)) :=
    calc smoothVal s τ (v + (t - g * τ / R ^ 2) • d)
        ≤ smoothVal s τ (v + t • d) + η * g + R ^ 2 / τ * η ^ 2 / 2 := hfinal
      _ = smoothVal s τ (v + t • d) + (-g ^ 2 * τ / (2 * R ^ 2)) := by linarith [hcalc]
  have heq : -g ^ 2 * τ / (2 * R ^ 2) = -(g ^ 2 * τ / (2 * R ^ 2)) := by ring
  rw [heq] at hlast
  linarith

/-- Сдвиг вдоль базисного вектора `e_i` — это обновление одной координаты. -/
theorem add_smul_update (v : Fin n → ℝ) (i : Fin n) (u : ℝ) :
    v + u • (Function.update (0 : Fin n → ℝ) i (1 : ℝ)) = Function.update v i (v i + u) := by
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [Function.update_of_ne h]

/-- `⟪e_i, x⟫ = x i`. -/
theorem planDot_update_basis (i : Fin n) (x : Fin n → ℝ) :
    planDot (Function.update (0 : Fin n → ℝ) i (1 : ℝ)) x = x i := by
  unfold planDot
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    (fun b _ hb => by simp [Function.update_of_ne hb])]
  simp

set_option maxHeartbeats 1000000 in
/-- **Покоординатный градиентный шаг по сглаженной ценности.** Если `|x i| ≤ R`
на `s` (`R > 0`), `τ > 0`, то шаг по координате `i`
`v i ↦ v i − g·τ/R²`, где `g = ∂Φ_τ/∂v_i = ∑ x, gibbs·x i` (среднее `x i` по
Гиббсу), уменьшает `smoothVal` не менее чем на `g²τ/(2R²)`. -/
theorem smoothVal_coord_step (hτ : 0 < τ) (hs : s.Nonempty) (i : Fin n) (R : ℝ)
    (hR : 0 < R) (hrange : ∀ x ∈ s, |x i| ≤ R) :
    let g : ℝ := ∑ x ∈ s, gibbs s τ v x * x i
    smoothVal s τ (Function.update v i (v i - g * τ / R ^ 2))
      ≤ smoothVal s τ v - g ^ 2 * τ / (2 * R ^ 2) := by
  intro g
  -- производная вдоль e_i в нуле равна g
  have hcoord : HasDerivAt (fun u : ℝ => smoothVal s τ (Function.update v i u)) g (v i) :=
    Hagi.Optimization.hasDerivAt_smoothVal s hτ.ne' hs i v
  have hg : deriv (fun u => smoothVal s τ (v + u • (Function.update (0 : Fin n → ℝ) i (1 : ℝ))))
      (0 : ℝ) = g := by
    have h2 : HasDerivAt (fun u : ℝ => v i + u) 1 0 :=
      ((hasDerivAt_const (0 : ℝ) (v i)).add (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring :
        (0 : ℝ) + 1 = 1)
    have hc : HasDerivAt ((fun u : ℝ => smoothVal s τ (Function.update v i u)) ∘
        (fun u : ℝ => v i + u))
        (g * 1) (0 : ℝ) := HasDerivAt.comp_of_eq (0 : ℝ) hcoord h2 (by ring)
    have h3 : HasDerivAt (fun u => smoothVal s τ (Function.update v i (v i + u))) g 0 :=
      hc.congr_deriv (by ring)
    have h4 : HasDerivAt
      (fun u : ℝ => smoothVal s τ (v + u • (Function.update (0 : Fin n → ℝ) i (1 : ℝ))))
        g (0 : ℝ) :=
      h3.congr_of_eventuallyEq (Filter.Eventually.of_forall
        (fun u => congrArg _ (add_smul_update v i u)))
    exact h4.deriv
  have hr : ∀ x ∈ s, |planDot (Function.update (0 : Fin n → ℝ) i (1 : ℝ)) x| ≤ R := by
    intro x hx
    rw [planDot_update_basis]
    exact hrange x hx
  have h := smoothVal_descent_dir s v (Function.update (0 : Fin n → ℝ) i (1 : ℝ)) τ hτ hs R hR hr 0
  have e0 : v + 0 • (Function.update (0 : Fin n → ℝ) i (1 : ℝ)) = v := by simp
  have e1 : v + (0 - g * τ / R ^ 2) • (Function.update (0 : Fin n → ℝ) i (1 : ℝ))
      = Function.update v i (v i - g * τ / R ^ 2) := by
    have h1 := add_smul_update v i (0 - g * τ / R ^ 2)
    have h1' : v + (0 - g * τ / R ^ 2) • (Function.update (0 : Fin n → ℝ) i (1 : ℝ))
        = Function.update v i (v i + -((g * τ / R ^ 2))) := by simpa [zero_sub] using h1
    rw [h1']
    congr 1
  rw [hg] at h
  have h' : smoothVal s τ (v + (0 - g * τ / R ^ 2) • (Function.update (0 : Fin n → ℝ) i (1 : ℝ)))
      ≤ smoothVal s τ (v + (0 : ℝ) • (Function.update (0 : Fin n → ℝ) i (1 : ℝ)))
        - g ^ 2 * τ / (2 * R ^ 2) := h
  simp only [e1, zero_smul, add_zero] at h'
  exact h'

end Hagi.Model
