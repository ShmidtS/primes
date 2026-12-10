/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Tactic
import Hagi.Probability.RademacherSecond

set_option linter.style.header false

/-!
# Rademacher fourth moment

The product of four coordinate signs is the sign character of the sum of the
four coordinates, so its sign sum is the number of sign vectors when that sum
vanishes and zero otherwise. With the second moment this is what bounds the
variance of the Rademacher quadratic form.
-/

open scoped BigOperators
open Hagi.Core

namespace Hagi.Probability

/-- Indicator vector of a coordinate. -/
def evec (a : Fin k) : Fin k → ZMod 2 := fun m => if m = a then 1 else 0

theorem sum_evec_apply (a b c₁ d : Fin k) (m : Fin k) :
    (evec a + evec b + evec c₁ + evec d) m =
      (if m = a then (1 : ZMod 2) else 0) + (if m = b then (1 : ZMod 2) else 0) +
        (if m = c₁ then (1 : ZMod 2) else 0) + (if m = d then (1 : ZMod 2) else 0) := rfl

/-- Product of four coordinate signs is the sign character of the sum. -/
theorem sgnc_four (c : Fin k → ZMod 2) (a b c₁ d : Fin k) :
    sgnc c a * sgnc c b * sgnc c c₁ * sgnc c d = (chi2 (c a + c b + c c₁ + c d) : ℝ) := by
  simp only [sgnc]
  simp only [← Int.cast_mul, chi2_mul]

theorem dot_evec_sum (c : Fin k → ZMod 2) (a b c₁ d : Fin k) :
    ∑ m, (evec a + evec b + evec c₁ + evec d) m * c m = c a + c b + c c₁ + c d := by
  simp only [sum_evec_apply]
  simp only [add_mul, Finset.sum_add_distrib]
  simp

/-- **Rademacher fourth moment.** The sign sum of a product of four coordinate
signs is `2^k` when the four coordinates sum to zero in `ZMod 2`, else `0`. -/
theorem sum_sgnc_four (a b c₁ d : Fin k) :
    ∑ c : Fin k → ZMod 2, sgnc c a * sgnc c b * sgnc c c₁ * sgnc c d =
      if evec a + evec b + evec c₁ + evec d = 0 then (2 : ℝ) ^ k else 0 := by
  by_cases hw : evec a + evec b + evec c₁ + evec d = 0
  · simp only [hw, ite_eq_left]
    have h1 : ∀ c : Fin k → ZMod 2, c a + c b + c c₁ + c d = 0 := by
      intro c
      have := dot_evec_sum c a b c₁ d
      rw [← this, hw]; simp
    simp_rw [sgnc_four, h1]
    simp [chi2_zero, Fintype.card_fun]
  · simp only [ite_eq_right hw]
    simp only [sgnc_four]
    have h0 := sum_chi2_eq_zero (k := k) hw
    simp_rw [← dot_evec_sum (k := k)]
    rw [← Int.cast_zero, ← Int.cast_sum]
    exact_mod_cast h0

end Hagi.Probability
