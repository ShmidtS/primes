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

/-! Equal-cost budget rule for dictionary entries (every record costs `key + 4` bytes, by
`dictBytes`). A set `S` of kept entries that is optimal among sets of its own size cannot
contain a kept entry `a` gaining less than a dropped entry `b`: the swap keeps the size
(`swap_card`, hence the cost: `swap_keeps_cost`) and raises the total gain by `g b − g a`
(`swap_gain`). So the optimal set of size `N` is a top-`N` set by gain. On the HAGI_v2 ledger
the per-entry gain is NOT recorded (`bypass_stat` in 1 of 188 entries): the rule cannot be
applied yet - it states what has to be measured. -/

theorem swap_card (S : Finset ℕ) (a b : ℕ) (ha : a ∈ S) (hb : b ∉ S) :
    (S.erase a ∪ {b}).card = S.card := by
  have hnb : b ∉ S.erase a := fun h => hb (Finset.erase_subset a S h)
  have hdj : Disjoint (S.erase a) {b} := Finset.disjoint_singleton_right.2 hnb
  rw [Finset.card_union_of_disjoint hdj, Finset.card_singleton, Finset.card_erase_of_mem ha]
  exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨a, ha⟩)
theorem swap_gain (g : ℕ → ℝ) (S : Finset ℕ) (a b : ℕ) (ha : a ∈ S) (hb : b ∉ S) :
    (∑ i ∈ S.erase a ∪ {b}, g i) = (∑ i ∈ S, g i) - g a + g b := by
  have hnb : b ∉ S.erase a := fun h => hb (Finset.erase_subset a S h)
  have hdj : Disjoint (S.erase a) {b} := Finset.disjoint_singleton_right.2 hnb
  rw [Finset.sum_union hdj, Finset.sum_singleton, ← Finset.insert_erase ha]
  have hna : a ∉ S.erase a := by simp
  rw [Finset.sum_insert hna, Finset.erase_insert hna]
  ring
/-- Equal cost `c` per entry: the swap keeps the cost exactly. -/
theorem swap_keeps_cost (c : ℝ) (S : Finset ℕ) (a b : ℕ) (ha : a ∈ S) (hb : b ∉ S) :
    (∑ _i ∈ S.erase a ∪ {b}, c) = (∑ _i ∈ S, c) := by
  rw [Finset.sum_const, Finset.sum_const, swap_card S a b ha hb]
/-- Budget rule: a set of kept entries with a strictly improvable pair is not optimal among
sets of the same size. -/
theorem no_improvable_pair_of_optimal (g : ℕ → ℝ) (S : Finset ℕ)
    (hopt : ∀ T, T.card = S.card → (∑ i ∈ S, g i) ≥ ∑ i ∈ T, g i) (a b : ℕ)
    (ha : a ∈ S) (hb : b ∉ S) : g b ≤ g a := by
  by_contra h
  have hlt : g a < g b := lt_of_not_ge h
  have h1 := hopt (S.erase a ∪ {b}) (swap_card S a b ha hb)
  rw [swap_gain g S a b ha hb] at h1
  linarith

/-! Truncating a dictionary by vote count. Measured on HAGI_v2 `bypass_l.bin` (667 744 entries,
21 451 576 votes, 122 distinct predicted bytes): 38.2 % of the entries carry a single vote.
Keeping entries with `count ≥ 4` leaves 46.1 % of the entries (8.2 MB of 18.7) carrying
97.68 % of the votes; `count ≥ 8`: 36.8 % / 6.6 MB / 96.12 %. Votes are an UPPER bound on an
entry's contribution to the cross-entropy, not the contribution itself: a frequent context may
also be predicted by the trunk. -/

/-- Keeping the entries with at least `t` votes keeps at most their share of the votes. -/
theorem truncation_votes (S : Finset ℕ) (c : ℕ → ℕ) (t : ℕ) :
    (∑ i ∈ S.filter (fun i => t ≤ c i), c i) ≤ ∑ i ∈ S, c i :=
  Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)
/-- What is thrown away carries at most the votes of the thrown-away entries. -/
theorem truncation_loss (S : Finset ℕ) (c : ℕ → ℕ) (t : ℕ) :
    (∑ i ∈ S, c i) = (∑ i ∈ S.filter (fun i => t ≤ c i), c i)
      + (∑ i ∈ S.filter (fun i => ¬ t ≤ c i), c i) := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun i => t ≤ c i)]

/-! Linear growth of the far dictionary, measured on HAGI_v2 (P2-22): 667 744 entries at ~46 MB
of book, 782 821 entries at 55.9 MB (232 domain files on disk) - about 14 K entries per MB, so
about 0.39 MB of dictionary per MB of data. The book size is the size of
`checkpoints/domains`; `sum(bytes)` of the ledger undercounts it (non-ingest domains are not
in it). `dictBytes_linear_bound`: a constant density of entries per byte bounds the dictionary
by a linear function of the book - it never saturates, so the entry budget must be explicit. -/

/-- Linear growth law of a dictionary: if the book of `B` bytes yields at most `c·B` entries,
the dictionary is at most `7 + 28·c·B` bytes - it never saturates. -/
theorem dictBytes_linear_bound (c B : ℝ) (n : ℕ) (hdens : (n : ℝ) ≤ c * B) :
    (dictBytes 24 n : ℝ) ≤ 7 + c * B * 28 := by
  have h1 : (dictBytes 24 n : ℝ) = 7 + (n : ℝ) * 28 := by
    unfold dictBytes; push_cast; ring
  have h2 : ((n : ℝ)) * 28 ≤ (c * B) * 28 := by
    exact mul_le_mul_of_nonneg_right hdens (by norm_num)
  linarith

/-! CORRECTION of the constant-density reading (P2-22). Third point, 18:43: 1 170 196 entries
for a 61.0 MB book - cumulative 19.2 K per MB, and the INCREMENTAL density jumped from 10.8
K/MB (14:31-16:02) to 75.7 K/MB (16:02-18:43), one new entry per 13.9 new bytes. No code change
in the dictionary since 16:00 and ordinary trunk ingests only. What changed is the DATA: the
per-byte entropy `h1` of the ingested chunks rose from ~2.13 to ~2.58 nat/B over the last two
20-ingest windows. High-entropy data repeats 24-byte keys less within a chunk but makes almost
every position a NEW key. So the density is a property of the data, not a constant:
`dictBytes_var_density` bounds the dictionary by a weighted sum `Σ c i · B i` over domains, and
`dictBytes_linear_bound` is the special case `c i = c`. A per-ingest entry count is not on the
ledger, so the density-vs-entropy link is a hypothesis with two time points, not a measurement. -/

/-- Variable-density growth: if the book is a list of domains, the `i`-th of `B i` bytes yielding
at most `c i · B i` entries, the dictionary is bounded by `7 + 28·Σ c i·B i` - a weighted sum
in which high-entropy domains (large `c`) dominate. -/
theorem dictBytes_var_density (doms : Finset ℕ) (B : ℕ → ℕ) (c : ℕ → ℝ) (n : ℕ)
    (hdens : (n : ℝ) ≤ ∑ i ∈ doms, c i * (B i : ℝ)) :
    (dictBytes 24 n : ℝ) ≤ 7 + 28 * ∑ i ∈ doms, c i * (B i : ℝ) := by
  have h1 : (dictBytes 24 n : ℝ) = 7 + (n : ℝ) * 28 := by
    unfold dictBytes; push_cast; ring
  rw [h1]
  have h2 : ((n : ℝ)) * 28 ≤ (∑ i ∈ doms, c i * (B i : ℝ)) * 28 := by
    exact mul_le_mul_of_nonneg_right hdens (by norm_num)
  linarith

end Hagi.Model
