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

end Hagi.Model
