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
/-! Underpriced growth. The price of volume in HAGI_v2 is `numel` of the weights, and the weights
are 87 KB of a 26.1 MB model (P2-21): the true price of stored model is ~300× the priced one.
`underpriced_admits_r_times_more`: with the same evidence the underpriced test admits a gain `r`
times as large as the true-price test does. `true_price_bound_smaller`: the bound a given
evidence puts on the kept gain is `r` times smaller at the true price. -/

theorem underpriced_admits_r_times_more (dE κ r g : ℝ) (hκ : 0 < κ) (hr : 1 ≤ r)
    (hg : 0 ≤ g) (htrue : r * κ * g ≤ dE) :
    keptGain (r * g) dE (κ * (r * g)) = r * g := by
  unfold keptGain
  split
  · rfl
  · have : κ * (r * g) = r * κ * g := by ring
    linarith
/-- Evidence `dE ≥ 0` bounds the kept gain by `dE / κ` at the priced cost and by `dE / (r·κ)` at
the true one; the second bound is the smaller. -/
theorem true_price_bound_smaller (dE κ r : ℝ) (hκ : 0 < κ) (hr : 1 ≤ r) (hdE : 0 ≤ dE) :
    dE / (r * κ) ≤ dE / κ := by
  have hpos : 0 < r * κ := by nlinarith
  rw [div_le_div_iff₀ hpos hκ]
  nlinarith [mul_nonneg hdE (sub_nonneg.mpr hr)]

/-!
## What fills the model file (P2-21.2, closed by the code agent otherwise than proposed)

My P2-21.2 blamed the pickle TEXT protocol (~3.3 KB per object) and proposed a binary protocol
or one fused tensor, "up to 3.5 MB". HAGI_v2 ec2d048 found the real source: `law_registry` -
84 entries, all REFUTED, each carrying 256 witnesses of ~160 bytes (41 KB an entry; 3.5 MB =
72 % of unified.pt). Witnesses of refuted laws are now stored truncated to
`LAW_EVIDENCE_REFUTED = 16` (unified.py:149, 3237): unified.pt 6.21 -> 2.51 MB (-60 %), pickle
4.16 -> 0.46 MB; records and weights equal after load. The lever was CONTENT, not encoding.
`evidence_trim_keeps_head`: trimming an evidence list to `k >= 1` keeps its head witness.
`evidence_trim_length`: the stored evidence is bounded by `k`. What trimming preserves for the
refutation itself depends on which witness carries the counterexample - not stated here. -/

/-- A refuted law needs ONE counterexample to stay refuted. Trimming its evidence list to the
first `k` witnesses keeps the head witness for any `k ≥ 1` and bounds the stored evidence by
`k` entries - the cost lever used in HAGI_v2 (LAW_EVIDENCE_REFUTED = 16 instead of 256; the
witnesses of refuted laws were 72 % of unified.pt). The theorem says what trimming preserves
and what it bounds; it does not say the head witness IS the counterexample. -/
theorem evidence_trim_keeps_head {α : Type*} (e : List α) (k : ℕ) (hk : 1 ≤ k) :
    (e.take k).head? = e.head? := by
  cases e with
  | nil => simp
  | cons a t => cases k with
    | zero => simp at hk
    | succ k => simp
theorem evidence_trim_length {α : Type*} (e : List α) (k : ℕ) :
    (e.take k).length ≤ k := List.length_take_le k e

end Hagi.System
