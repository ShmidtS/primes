import Mathlib
/-! Exact-dictionary bonus and cross-entropy. Measured on the HAGI_v2 ledger (12-24): the book's
mean CE fell in STEPS at code revisions - 1.56 → 0.95 (10:23) → 0.70 (11:10) → 0.67, then a steady
decline to 0.58 over 19 consecutive ingests - right after the code agent made the far dictionary
visible to the output (`dc18684`: logits now get `BYPASS_L = 24` bytes; `b6793b6` for the fiber
gate). The book did not shrink (161 → 168 domains) and `params` stayed 22250: `bypass_l` is a
`CompactDict`, not in `params()`. `exact_bonus_lowers_ce`: a nonnegative bonus to the true-class
logit never raises the cross-entropy. Reduced form with `A = e^{z_j}`, `B = Σ_{k≠j} e^{z_k}`:
`log (A + B·e^{−d}) ≤ log (A + B)`. -/
namespace Hagi.Model
/-- The exact-dictionary correction: a nonnegative bonus `d` to the true-class logit cannot
raise the cross-entropy. Written in reduced form with `A = e^{z_j}`, `B = Σ_{k≠j} e^{z_k}`. -/
theorem exact_bonus_lowers_ce (A B d : ℝ) (hA : 0 < A) (hB : 0 < B) (hd : 0 ≤ d) :
    Real.log (A + B * Real.exp (-d)) ≤ Real.log (A + B) := by
  have he0 : 0 < Real.exp (-d) := Real.exp_pos (-d)
  have hprod : 0 < B * Real.exp (-d) := mul_pos hB he0
  apply Real.log_le_log (by linarith)
  have he : Real.exp (-d) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  have : B * Real.exp (-d) ≤ B * 1 := mul_le_mul_of_nonneg_left he hB.le
  nlinarith

end Hagi.Model
