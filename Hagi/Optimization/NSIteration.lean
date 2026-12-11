/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic
/-!
# Итерация Ньютона–Шульца: полиномиальная и итеративная оценки фактора

- `ns_poly_bound`: p(σ) = aσ + bσ³ + cσ⁵ ≤ aσ на [0,1], если b ≤ 0 и b + c ≤ 0.
  Так как a = 3.4445 > 1, это оценка фактора роста, а не сжатия; сходимость NS
  не утверждается.
- `ns_iter_bound`: σ_{k+1} ≤ a·σ_k ⇒ σ_k ≤ a^k·σ₀.
-/

open Finset Real InnerProductSpace

namespace Hagi.Optimization

section NSSteps

/-- **Оценка NS-полинома**: p(σ) = aσ + bσ³ + cσ⁵ при таких знаках
коэффициентов (b ≤ 0, b + c ≤ 0) удовлетворяет p(σ) ≤ aσ на [0,1].
При a = 3.4445 > 1 это оценка фактора роста, а не сжатия;
сжатие Ньютона–Шульца на инвариантном интервале здесь не доказывается. -/

theorem ns_poly_bound (a b c x : ℝ) (hb : b ≤ 0) (hbc : b + c ≤ 0)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    a * x + b * x^3 + c * x^5 ≤ a * x := by
  have hx3 : 0 ≤ x^3 := by positivity
  have hx2 : x^2 ≤ 1 := by nlinarith
  have hx53 : x^5 ≤ x^3 := by
    have h := mul_le_mul_of_nonneg_left (a := x^3) hx2 hx3
    have hexp : x^3 * x^2 = x^5 := by ring
    linarith
  by_cases hc : 0 ≤ c
  · have h1 : c * x^5 ≤ c * x^3 :=
      mul_le_mul_of_nonneg_left (a := c) hx53 hc
    have h2 : (b + c) * x^3 ≤ 0 := by nlinarith
    have h3 : (b + c) * x^3 = b * x^3 + c * x^3 := by ring
    rw [h3] at h2
    nlinarith [h1]
  · have hcn : c ≤ 0 := by linarith
    have h1 : b * x^3 ≤ 0 := by nlinarith
    have hx5 : 0 ≤ x^5 := by positivity
    have h2 : c * x^5 ≤ 0 := by nlinarith
    linarith

end NSSteps

section NSIter

/-- **Оценка NS-итерации**: σ_{k+1} ≤ a·σ_k влечёт
σ_k ≤ a^k·σ₀ для каждого k — пошаговый фактор a (3.4445 для NS-
полинома) накапливается по траектории; a > 1 означает рост, поэтому
оценка полезна лишь на инвариантном интервале, где `ns_poly_bound`
даёт эффективный фактор. -/
theorem ns_iter_bound (a : ℝ) (sigma : ℕ → ℝ) (ha : 0 < a)
    (hstep : ∀ k, sigma (k+1) ≤ a * sigma k) :
    ∀ k, sigma k ≤ a^k * sigma 0 := by
  intro k
  induction k with
  | zero => rw [pow_zero, one_mul]
  | succ k ih =>
      have h1 := hstep k
      have hmul := mul_le_mul_of_nonneg_right ih ha.le
      have hmul' : a * sigma k ≤ a * (a^k * sigma 0) := by
        rw [mul_comm a (sigma k), mul_comm a (a^k * sigma 0)]
        exact hmul
      have hp : a^(k+1) = a * a^k := pow_succ' a k
      have heq : a * (a^k * sigma 0) = a^(k+1) * sigma 0 := by
        rw [hp]
        ring
      calc sigma (k+1) ≤ a * sigma k := h1
        _ ≤ a * (a^k * sigma 0) := hmul'
        _ = a^(k+1) * sigma 0 := heq

end NSIter

end Hagi.Optimization
