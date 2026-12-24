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

/-! Price of the exact dictionary (`CompactDict`, `optimal_lm.bypass_save`). Format, read from the
code: a 7-byte header, then one record per entry: key (`L` bytes) + prediction (1) + count (2) +
failure flag (1). Measured on disk 12-24 14:28, format checked to the byte: bypass_l.bin
18 696 839 B = 7 + 667 744 · 28; t5 2 236 894 B = 7 + 248 543 · 9; t3 275 429 B = 7 + 39 346 · 7;
fail ledger 2 139 169 B. Total 22.27 MB against 22 250 parameters · 4 B = 87 KB: the dictionaries
weigh 262× the weights. The halving of the book's CE (1.56 → 0.58 nat) was bought with memory.
`dictBytes_ge_entries`: every entry costs at least key + 4 bytes. `dictBytes_strict_mono`: more
entries always cost more. -/

/-- Bytes of a dictionary file: the header plus `n` records of `L + 4` bytes. -/
def dictBytes (L n : ℕ) : ℕ := 7 + n * (L + 4)
/-- The header is a fixed cost; every entry costs at least its key plus the 4 bookkeeping bytes. -/
theorem dictBytes_ge_entries (L n : ℕ) : n * (L + 4) ≤ dictBytes L n := by
  unfold dictBytes; omega
/-- More entries cost strictly more bytes (for a nonempty key). -/
theorem dictBytes_strict_mono (L : ℕ) (hL : 0 < L) : StrictMono (dictBytes L) := by
  unfold dictBytes
  intro a b hab
  have h1 : a * (L + 4) < b * (L + 4) := Nat.mul_lt_mul_of_pos_right hab (by omega)
  linarith

end Hagi.Model
