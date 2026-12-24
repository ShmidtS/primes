import Mathlib
/-! Paid-growth ledger - the shape of the HAGI_v2 widen gate (`hagi/selfdev/unified.py`, the
`widen_paid` block): a proposed gain `g t` is kept only if its evidence `dE t` clears a threshold,
otherwise it is dropped to 0 (unpaid growth is rolled back). Three facts: kept gains are bounded by
the proposals; every positive kept gain cleared its threshold; and when the threshold is
proportional to the gain (`thr t = κ · g t`), total growth is bounded by total evidence over `κ` -
volume grows by at most what was paid for. -/
namespace Hagi.System
open Classical

/-- The kept part of a proposed gain: `g` if the evidence `dE` clears `thr`, else `0`. -/
noncomputable def keptGain (g dE thr : ℝ) : ℝ := if dE ≥ thr then g else 0

/-- Total growth after `n` steps: the sum of kept gains. -/
noncomputable def totalGrowth (g dE thr : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((List.range n).map (fun t => keptGain (g t) (dE t) (thr t))).sum

theorem keptGain_le (g dE thr : ℝ) (hg : 0 ≤ g) : keptGain g dE thr ≤ g := by
  unfold keptGain
  split
  · exact le_rfl
  · linarith

/-- Growth is never more than what was proposed. -/
theorem totalGrowth_le_sum (g dE thr : ℕ → ℝ) (n : ℕ) (hg : ∀ t, 0 ≤ g t) :
    totalGrowth g dE thr n ≤ ((List.range n).map g).sum :=
  List.sum_le_sum (fun t _ => keptGain_le _ _ _ (hg t))

/-- Every unit of growth was paid: a kept step cleared its threshold. -/
theorem kept_implies_paid (g dE thr : ℕ → ℝ) (t : ℕ) (h : 0 < keptGain (g t) (dE t) (thr t)) :
    dE t ≥ thr t := by
  unfold keptGain at h
  split at h
  · assumption
  · linarith

theorem list_sum_range (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ k ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-- Threshold proportional to the gain: volume grows by at most what was paid for.
Needs nonnegative evidence: a negative `dE` (growth that hurt) is not counted as a credit. -/
theorem totalGrowth_le_totalEvidence (g dE : ℕ → ℝ) (κ : ℝ) (n : ℕ) (hκ : 0 < κ)
    (hg : ∀ t, 0 ≤ g t) (hdE : ∀ t, 0 ≤ dE t) :
    totalGrowth g dE (fun t => κ * g t) n ≤ (∑ t ∈ Finset.range n, dE t) / κ := by
  unfold totalGrowth
  rw [list_sum_range, Finset.sum_div]
  refine Finset.sum_le_sum (fun t _ => ?_)
  unfold keptGain
  split
  · exact (le_div_iff₀' hκ).2 (by simpa using ‹dE t ≥ (fun t => κ * g t) t ›)
  · exact (le_div_iff₀' hκ).2 (by linarith [hdE t])
end Hagi.System
