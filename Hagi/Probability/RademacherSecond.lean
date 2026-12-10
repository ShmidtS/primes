/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Tactic
import Hagi.Core.Hadamard

set_option linter.style.header false

/-!
# Rademacher second moment

Sign vectors `Fin k → ZMod 2` read as `±1` via `chi2`. The second moment is
orthogonal: the sum of the product of two coordinate signs is the Kronecker
delta times the number of sign vectors. This is the identity behind the
Rademacher estimator of `tr(D²)` used by the spectral guard.
-/

open scoped BigOperators
open Hagi.Core

namespace Hagi.Probability

/-- Coordinate sign, read as a real number. -/
def sgnc (c : Fin k → ZMod 2) (i : Fin k) : ℝ := (chi2 (c i) : ℝ)

theorem sgnc_sq (c : Fin k → ZMod 2) (i : Fin k) : sgnc c i * sgnc c i = 1 := by
  simp only [sgnc]
  exact_mod_cast chi2_sq (c i)

/-- Product of two coordinate signs is the sign character of the sum. -/
theorem sgnc_mul_sgnc (c : Fin k → ZMod 2) (i j : Fin k) :
    sgnc c i * sgnc c j = (chi2 (c i + c j) : ℝ) := by
  simp only [sgnc]
  exact_mod_cast chi2_mul (c i) (c j)

/-- **Rademacher second moment.** The sign sum is the Kronecker delta
times the number of sign vectors. -/
theorem sum_sgnc_mul_sgnc (i j : Fin k) :
    ∑ c : Fin k → ZMod 2, sgnc c i * sgnc c j = if i = j then (2 : ℝ) ^ k else 0 := by
  by_cases h : i = j
  · subst h
    simp [sgnc_sq]
  · simp only [ite_eq_right h]
    have hne : (fun l => if l = i then (1 : ZMod 2) else 0) +
        (fun l => if l = j then (1 : ZMod 2) else 0) ≠ 0 := by
      intro hzero
      have hc := congrFun hzero i
      simp only [Pi.add_apply, ite_eq_left, ite_eq_right h, add_zero] at hc
      exact (one_ne_zero (α := ZMod 2)) hc
    simp only [sgnc_mul_sgnc]
    have hdot : ∀ c : Fin k → ZMod 2, c i + c j = ∑ l, ((if l = i then (1 : ZMod 2) else 0) +
        (if l = j then (1 : ZMod 2) else 0)) * c l := by
      intro c
      simp only [add_mul]
      simp only [Finset.sum_add_distrib]
      simp [Finset.sum_ite_eq, h]
    simp_rw [hdot]
    have h0 := sum_chi2_eq_zero (k := k) hne
    rw [← Int.cast_zero, ← Int.cast_sum]
    simp only [Pi.add_apply, Nat.cast_add, Nat.cast_one, Nat.cast_zero] at h0 ⊢
    exact_mod_cast h0
