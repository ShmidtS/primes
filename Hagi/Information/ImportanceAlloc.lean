/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic
/-!
# Важностная коррекция и распределение с «водонаполнением»

- `nce_estimator_unbiased`: Σ_v q(v)·(f(v)/q(v)) = Σ_v f(v) при q > 0.
- `log_jensen_uniform`: (1/K)Σ log Z_j ≤ log((1/K)Σ Z_j); обратная оценка
  требует χ²(p‖q) ≤ cK и не утверждается.
- `exp_tangent`, `waterfilling_optimal`: при выровненных маргиналах и равном
  бюджете любая допустимая аллокация стоит не меньше водонаполнительной.
-/
open Finset Real

namespace Hagi.Information

section NCEUnbiased

/-- **The importance-weighted NCE estimator is unbiased**:
Σ_v q(v)·(f(v)/q(v)) = Σ_v f(v) for q > 0 — the expectation of the
per-sample estimator f(v)/q(v) under v ~ q is exactly Σ f. -/
theorem nce_estimator_unbiased {V : Type} [Fintype V]
    (q f : V → ℝ) (hq : ∀ v, q v ≠ 0) :
    ∑ v, q v * (f v / q v) = ∑ v, f v := by
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [mul_div_assoc', mul_div_cancel_left₀ _ (hq v)]

end NCEUnbiased

section LogJensen

/-- **The ceGap Jensen direction**: the mean of the logs never exceeds
the log of the mean — (1/K)Σ log Z_j ≤ log((1/K)Σ Z_j) — via weighted
AM-GM and log monotonicity. The reverse delta estimate requires an
explicit small-χ² condition (not claimed). -/
theorem log_jensen_uniform {K : Type} [Fintype K] [Nonempty K] (Z : K → ℝ)
    (hpos : ∀ j, 0 < Z j) :
    (∑ j, Real.log (Z j)) / (Fintype.card K)
      ≤ Real.log ((∑ j, Z j) / (Fintype.card K)) := by
  have hcard : (0:ℝ) < (Fintype.card K : ℝ) := by positivity
  have hnonneg : ∀ j, 0 ≤ Z j := fun j => le_of_lt (hpos j)
  have hsumw : ∑ j : K, (1 / (Fintype.card K : ℝ)) = 1 := by
    rw [Finset.sum_const, card_univ, nsmul_eq_mul]
    field_simp
  have hgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset K)
    (fun _ => 1 / (Fintype.card K : ℝ)) Z
    (fun j _ => by positivity) hsumw (fun j _ => hnonneg j)
  have hgm' : ∏ j ∈ (Finset.univ : Finset K), (Z j)^(1 / (Fintype.card K : ℝ))
      ≤ (∑ j, Z j) / (Fintype.card K) := by
    have hstep : ∑ j : K, (1 / (Fintype.card K : ℝ)) * Z j
        = (∑ j, Z j) / (Fintype.card K) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    rw [hstep] at hgm
    exact hgm
  have hexp : Real.exp ((∑ j, Real.log (Z j)) / (Fintype.card K))
      = ∏ j, (Z j)^(1 / (Fintype.card K : ℝ)) := by
    have h2 : (∑ j, Real.log (Z j)) / (Fintype.card K)
        = ∑ j, Real.log (Z j) / (Fintype.card K) := Finset.sum_div _ _ _
    rw [h2, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h1 : Real.exp (Real.log (Z j) / (Fintype.card K : ℝ))
        = (Z j)^(1 / (Fintype.card K : ℝ)) := by
      rw [div_eq_inv_mul, mul_comm, ← Real.rpow_def_of_pos (hpos j), ← one_div]
    rw [h1]
  have hsumpos : 0 < (∑ j, Z j) / (Fintype.card K) := by
    apply div_pos _ hcard
    exact Finset.sum_pos' (fun j _ => hnonneg j)
      (by obtain ⟨j⟩ := ‹Nonempty K›; exact ⟨j, Finset.mem_univ j, hpos j⟩)
  have hpre : Real.exp ((∑ j, Real.log (Z j)) / (Fintype.card K))
      ≤ (∑ j, Z j) / (Fintype.card K) := by
    rw [hexp]
    exact hgm'
  have hgoal := Real.log_le_log (Real.exp_pos _) hpre
  rw [Real.log_exp] at hgoal
  exact hgoal

end LogJensen

section Waterfilling

/-- The tangent line of exp: e^a + e^a·(y−a) ≤ e^y. -/
theorem exp_tangent (a y : ℝ) : Real.exp a + Real.exp a * (y - a) ≤ Real.exp y := by
  have hd : y - a + 1 ≤ Real.exp (y - a) := Real.add_one_le_exp (y - a)
  have hmul : Real.exp a * (y - a + 1) ≤ Real.exp a * Real.exp (y - a) :=
    mul_le_mul_of_nonneg_left hd (le_of_lt (Real.exp_pos a))
  have hexp : Real.exp a * Real.exp (y - a) = Real.exp y := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hsplit : Real.exp a + Real.exp a * (y - a) = Real.exp a * (y - a + 1) := by ring
  rw [hsplit]
  rw [hexp] at hmul
  exact hmul

/-- **Water-filling optimality** (KKT): for min Σ_i c_i·e^{−κ_i·b_i}
subject to Σ b_i = B, if the marginals equalize at a feasible b*
(c_i·κ_i·e^{−κ_i·b_i*} = λ), then every feasible b' satisfies
Σ c_i e^{−κ_i b'_i} ≥ Σ c_i e^{−κ_i·b_i*}. `hmarg` and `hfeas` are
hypotheses; such a `b*` is not constructed. -/
theorem waterfilling_optimal {I : Type} [Fintype I]
    (c k : I → ℝ) (bstar b' : I → ℝ) (lam : ℝ)
    (hc : ∀ i, 0 ≤ c i)
    (hmarg : ∀ i, c i * k i * Real.exp (-(k i) * bstar i) = lam)
    (hfeas : ∑ i, bstar i = ∑ i, b' i) :
    ∑ i, c i * Real.exp (-(k i) * bstar i)
      ≤ ∑ i, c i * Real.exp (-(k i) * b' i) := by
  have htan : ∀ i : I,
      c i * Real.exp (-(k i) * bstar i)
        - c i * Real.exp (-(k i) * bstar i) * (k i) * (b' i - bstar i)
        ≤ c i * Real.exp (-(k i) * b' i) := by
    intro i
    have h := exp_tangent (-(k i) * bstar i) (-(k i) * b' i)
    have hconv : (-(k i) * b' i) - (-(k i) * bstar i) = -((k i) * (b' i - bstar i)) := by ring
    rw [hconv] at h
    have h2 : Real.exp (-(k i) * bstar i)
        - Real.exp (-(k i) * bstar i) * (k i) * (b' i - bstar i)
        ≤ Real.exp (-(k i) * b' i) := by
      have hsplit2 : Real.exp (-(k i) * bstar i)
          - Real.exp (-(k i) * bstar i) * (k i) * (b' i - bstar i)
          = Real.exp (-(k i) * bstar i)
            + Real.exp (-(k i) * bstar i) * (-(k i) * (b' i - bstar i)) := by ring
      rw [hsplit2]
      ring_nf at h ⊢
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (hc i)
    linarith [h3]
  have hsum : ∑ i, (c i * Real.exp (-(k i) * bstar i)
      - c i * Real.exp (-(k i) * bstar i) * (k i) * (b' i - bstar i))
      ≤ ∑ i, c i * Real.exp (-(k i) * b' i) :=
    Finset.sum_le_sum (fun i _ => htan i)
  have hlamterm : ∑ i, c i * Real.exp (-(k i) * bstar i) * (k i) * (b' i - bstar i)
      = lam * (∑ i, b' i - ∑ i, bstar i) := by
    have hconv : ∀ i ∈ (Finset.univ : Finset I),
        c i * Real.exp (-(k i) * bstar i) * (k i) * (b' i - bstar i)
          = lam * (b' i - bstar i) := by
      intro i _
      rw [← hmarg i]
      ring
    rw [Finset.sum_congr rfl hconv, ← Finset.sum_sub_distrib, Finset.mul_sum]
  have hsplit : ∑ i, (c i * Real.exp (-(k i) * bstar i)
      - c i * Real.exp (-(k i) * bstar i) * (k i) * (b' i - bstar i))
      = ∑ i, c i * Real.exp (-(k i) * bstar i)
        - ∑ i, c i * Real.exp (-(k i) * bstar i) * (k i) * (b' i - bstar i) := by
    rw [← Finset.sum_sub_distrib]
  rw [hsplit, hlamterm] at hsum
  rw [hfeas, sub_self, mul_zero, sub_zero] at hsum
  exact hsum

end Waterfilling
end Hagi.Information
