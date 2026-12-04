/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Hagi.Theory.CoverageReading

/-!
# WindowQuadratic — квадратичное окно и двухмерное AM-GM

`CoverageReading.WindowTradeoff` имел режимы фиксированной (`c(w) = c`) и линейной
(`c(w) = c·w`) стоимости окна. Здесь режим (c): `c(w) = a + c·w²`, вещественная релаксация
`totalCost(w) = (n/w)·(a + c·w²) = a·n/w + c·n·w`. По AM-GM минимум равен `2·n·√(a·c)` и
достигается ровно при `w* = √(a/c)`. Для целого `w` берётся ближайшее к `w*`.
-/

namespace Hagi.Theory.WindowQuadratic

theorem amgm_two (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * Real.sqrt (x * y) ≤ x + y ∧ (x + y = 2 * Real.sqrt (x * y) ↔ x = y) := by
  have hkey : x + y - 2 * Real.sqrt (x * y) = (Real.sqrt x - Real.sqrt y) ^ 2 := by
    rw [Real.sqrt_mul hx]
    have hs : (Real.sqrt x - Real.sqrt y) ^ 2 = Real.sqrt x ^ 2 + Real.sqrt y ^ 2 - 2 * Real.sqrt x * Real.sqrt y := by
      ring
    rw [hs, Real.sq_sqrt hx, Real.sq_sqrt hy]
    ring
  constructor
  · nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y)]
  · constructor
    · intro h
      have : (Real.sqrt x - Real.sqrt y) ^ 2 = 0 := by nlinarith
      have : Real.sqrt x = Real.sqrt y := by nlinarith [sq_eq_zero_iff.mp this]
      exact (Real.sqrt_inj hx hy).mp this
    · intro h; subst h
      rw [Real.sqrt_mul hx, ← sq, Real.sq_sqrt hx]
      ring

theorem windowCost_quadratic_opt (n a c w : ℝ) (hn : 0 < n) (ha : 0 < a) (hc : 0 < c)
    (hw : 0 < w) :
    2 * n * Real.sqrt (a * c) ≤ a * n / w + c * n * w ∧
      (a * n / w + c * n * w = 2 * n * Real.sqrt (a * c) ↔ w = Real.sqrt (a / c)) := by
  have hsplit : a * n / w + c * n * w = n * (a / w + c * w) := by ring
  have hprod : a / w * (c * w) = a * c := by field_simp
  have ham := amgm_two (a / w) (c * w) (div_nonneg ha.le hw.le) (mul_nonneg hc.le hw.le)
  rw [hprod] at ham
  have hamgm : 2 * n * Real.sqrt (a * c) ≤ a * n / w + c * n * w := by
    calc 2 * n * Real.sqrt (a * c) = n * (2 * Real.sqrt (a * c)) := by ring
      _ ≤ n * (a / w + c * w) := mul_le_mul_of_nonneg_left ham.1 hn.le
      _ = a * n / w + c * n * w := hsplit.symm
  refine ⟨hamgm, ?_⟩
  rw [hsplit, show 2 * n * Real.sqrt (a * c) = n * (2 * Real.sqrt (a * c)) from by ring,
    mul_right_inj' hn.ne']
  rw [ham.2]
  have hstarp : 0 < Real.sqrt (a / c) := Real.sqrt_pos.2 (div_pos ha hc)
  have hstarr : Real.sqrt (a / c) ^ 2 = a / c := Real.sq_sqrt (div_nonneg ha.le hc.le)
  constructor
  · intro h
    have hw2 : w ^ 2 = a / c := by
      rw [eq_div_iff hc.ne']
      have h' := congrArg (fun t : ℝ => t * w) h
      rw [div_mul_cancel₀ _ hw.ne'] at h'
      nlinarith
    rw [← Real.sqrt_sq hw.le, ← hw2]
  · intro h; subst h
    rw [div_eq_iff hstarp.ne', mul_assoc, ← sq, hstarr]
    field_simp


end Hagi.Theory.WindowQuadratic
