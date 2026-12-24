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

/-! Accuracy of the far dictionary, measured from the files (18:51; `bypass_l.bin` gives the
successes per key, `bypass_fail.bin` the failures: 4-byte count, then key length + key + 2-byte
failure count). 1 187 529 entries, 40 816 182 successes, 3 726 135 failures: vote accuracy
0.9878; entries with at least one failure 2.2 %. Accuracy barely depends on the vote count
(0.9941 for single-vote entries, 0.9864 for 64+), while 88.3 % of all failures sit in the 9.6 %
most frequent entries - because they cast 79.1 % of the votes. So truncating by vote count
loses no accuracy (the dropped entries are, if anything, more accurate) but removes no failures
either. `kept_accuracy_num`: the successes of a set are the vote-weighted sum of its per-entry
accuracies. `dropped_le_kept_acc`: a dropped entry is at most the kept accuracy when it is at
most every kept entry's accuracy. `truncation_keeps_accuracy`: dropping such entries cannot
lower the accuracy. -/

/-- The numerator of the accuracy is the vote-weighted sum of per-entry accuracies. -/
theorem kept_accuracy_num {ι : Type*} (S : Finset ι) (s f : ι → ℝ)
    (hpos : ∀ i ∈ S, 0 < s i + f i) :
    (∑ i ∈ S, s i) = ∑ i ∈ S, (s i + f i) * (s i / (s i + f i)) := by
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hp : s i + f i ≠ 0 := ne_of_gt (hpos i hi)
  field_simp
/-- Atom: every dropped entry is at most the kept accuracy - because it is at most every KEPT
entry's accuracy and the kept accuracy is a weighted mean of those. -/
theorem dropped_le_kept_acc {ι : Type*} (K : Finset ι) (s f : ι → ℝ) (hne : K.Nonempty)
    (hnn : ∀ i, 0 ≤ s i) (hfn : ∀ i, 0 ≤ f i)
    (hK : ∀ i ∈ K, 0 < s i + f i) (b : ι)
    (hord : ∀ a ∈ K, s b / (s b + f b) ≤ s a / (s a + f a)) :
    s b / (s b + f b) ≤ (∑ i ∈ K, s i) / (∑ i ∈ K, (s i + f i)) := by
  classical
  have hW : 0 < ∑ i ∈ K, (s i + f i) := Finset.sum_pos (fun i hi => hK i hi) hne
  rw [le_div_iff₀ hW]
  have hnum : (∑ i ∈ K, s i) = ∑ i ∈ K, (s i + f i) * (s i / (s i + f i)) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hp : s i + f i ≠ 0 := ne_of_gt (hK i hi); field_simp
  rw [hnum]
  calc s b / (s b + f b) * ∑ i ∈ K, (s i + f i)
      = ∑ i ∈ K, (s i + f i) * (s b / (s b + f b)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
    _ ≤ ∑ i ∈ K, (s i + f i) * (s i / (s i + f i)) := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        exact mul_le_mul_of_nonneg_left (hord i hi) (add_nonneg (hnn i) (hfn i))
/-- Dropping the entries of `D` cannot lower the vote accuracy when every dropped entry is at
most as accurate as every kept one: the full accuracy is the weighted mean of `acc K` and the
dropped accuracies, and each dropped accuracy is at most `acc K`. -/
theorem truncation_keeps_accuracy {ι : Type*} [DecidableEq ι] (K D : Finset ι) (s f : ι → ℝ)
    (hdj : Disjoint K D) (hne : K.Nonempty)
    (hnn : ∀ i, 0 ≤ s i) (hfn : ∀ i, 0 ≤ f i)
    (hK : ∀ i ∈ K, 0 < s i + f i) (hD : ∀ i ∈ D, 0 < s i + f i)
    (hord : ∀ a ∈ K, ∀ b ∈ D, s b / (s b + f b) ≤ s a / (s a + f a)) :
    (∑ i ∈ K ∪ D, s i) / (∑ i ∈ K ∪ D, (s i + f i))
      ≤ (∑ i ∈ K, s i) / (∑ i ∈ K, (s i + f i)) := by
  have hWK : 0 < ∑ i ∈ K, (s i + f i) := Finset.sum_pos hK hne
  have hWD : 0 ≤ ∑ i ∈ D, (s i + f i) := Finset.sum_nonneg (fun i _ => le_of_lt (hD i ‹i ∈ D›))
  have hsplitS : (∑ i ∈ K ∪ D, s i) = (∑ i ∈ K, s i) + (∑ i ∈ D, s i) := Finset.sum_union hdj
  have hsplitW : (∑ i ∈ K ∪ D, (s i + f i))
      = (∑ i ∈ K, (s i + f i)) + (∑ i ∈ D, (s i + f i)) := Finset.sum_union hdj
  have hDnum : (∑ i ∈ D, s i) = ∑ i ∈ D, (s i + f i) * (s i / (s i + f i)) :=
    kept_accuracy_num D s f hD
  have hDle : (∑ i ∈ D, s i)
      ≤ (∑ i ∈ K, s i) / (∑ i ∈ K, (s i + f i)) * (∑ i ∈ D, (s i + f i)) := by
    rw [hDnum]
    have hmul : (∑ i ∈ K, s i) / (∑ i ∈ K, (s i + f i)) * (∑ i ∈ D, (s i + f i))
        = ∑ i ∈ D, (∑ i ∈ K, s i) / (∑ i ∈ K, (s i + f i)) * (s i + f i) := by rw [Finset.mul_sum]
    rw [hmul]
    refine Finset.sum_le_sum (fun b hb => ?_)
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (hnn b) (hfn b))
    exact dropped_le_kept_acc K s f hne hnn hfn hK b (fun a ha => hord a ha b hb)
  rw [hsplitS, hsplitW, le_div_iff₀ (by linarith), div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  have hDle' : (∑ i ∈ D, s i) * (∑ i ∈ K, (s i + f i))
      ≤ (∑ i ∈ K, s i) * (∑ i ∈ D, (s i + f i)) := by
    have hacc := hDle
    have hmul : (∑ i ∈ K, s i) = (∑ i ∈ K, s i) / (∑ i ∈ K, (s i + f i))
        * (∑ i ∈ K, (s i + f i)) := by field_simp
    rw [hmul]
    calc (∑ i ∈ D, s i) * (∑ i ∈ K, (s i + f i))
      ≤ ((∑ i ∈ K, s i) / (∑ i ∈ K, (s i + f i)) * (∑ i ∈ D, (s i + f i)))
            * (∑ i ∈ K, (s i + f i)) := mul_le_mul_of_nonneg_right hacc hWK.le
      _ = ((∑ i ∈ K, s i) / (∑ i ∈ K, (s i + f i)) * (∑ i ∈ K, (s i + f i)))
            * (∑ i ∈ D, (s i + f i)) := by ring
  nlinarith

/-! What the failures ARE (19:00; 1 226 450 entries, 526 743 failures). The code already weights a
vote by the Clopper-Pearson lower bound (`bypass_rel`) and marks an entry dead at `f >= n`, so
a "demote failing entries" rule would duplicate it. The failures are not noise: 97.7 % of the
entries have none (78.7 % of the votes); 58.4 % of all failures come from 6 048 contexts whose
failure share is 25-50 % - a key followed by TWO roughly equiprobable bytes (the top one:
19 359 successes vs 13 732 failures). An entry stores one byte, so the fork keeps one branch
and pays `-log p` on the other. `branch_gain`: for a stored byte of probability `p` the gain of
storing both branches is `h p + log p = (1 - p) log (p / (1 - p))`; `branch_gain_pos`: strictly
positive exactly when the stored byte is the mode (`p > 1/2`) - a correction of my first
arithmetic, which claimed positivity for every `p`. Measured over the files: 0.0139 nat per
vote (2.5 % of the book's 0.556), 0.186 nat per vote on the strictly ambiguous contexts. -/

/-- Gain of storing both branches of a fork whose stored byte has probability `p`: the
one-guess entry pays `-log p` per symbol, a two-branch entry pays the entropy `h p`. -/
theorem branch_gain {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    -p * Real.log p - (1 - p) * Real.log (1 - p) + Real.log p
      = (1 - p) * Real.log (p / (1 - p)) := by
  have hp : p ≠ 0 := ne_of_gt h0
  have hq : 1 - p ≠ 0 := sub_ne_zero.mpr h1.ne.symm
  rw [Real.log_div hp hq]
  ring
theorem branch_gain_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (hm : 1 / 2 < p) :
    0 < -p * Real.log p - (1 - p) * Real.log (1 - p) + Real.log p := by
  rw [branch_gain h0 h1]
  have hq : 0 < 1 - p := by linarith
  have hr : 1 < p / (1 - p) := (one_lt_div hq).mpr (by linarith)
  have hlog : 0 < Real.log (p / (1 - p)) := (Real.log_pos_iff (by positivity)).mpr hr
  exact mul_pos (by linarith) hlog

/-! CORRECTION of the paragraph above (P2-23). `h p + log p = (1 - p) log (p / (1 - p))` is a
true identity, but it is NOT the gain of a second branch: its premise "a one-guess entry pays
`-log p` per symbol" is undefined (a guess with weight 1 pays 0 or infinity). The numbers
0.0139 and 0.186 nat per vote derived from it are withdrawn. Book scan of the 39 largest
ambiguous contexts confirms the forks (third candidate: 4 % of the mass on average, but
several have 5-20 continuations). The correct statement: a vote for ONE byte cannot tell the
alternatives apart, so on a trunk that knows nothing it costs at least `h p + (1 - p) log (m - 1)`
(`oneByteVote_cost_floor`, 3.0 nat at p = 0.585, m = 256) where a two-branch entry pays `h p`.
On a trunk that already knows the second byte the gain is 0. So the gain of a second branch
lies in `[0, (1 - p) log 255]` and the files cannot locate it: that needs the trunk's cost on
the fork positions, i.e. an ablation run. -/

/-! OUTCOME of that ablation (HAGI_v2 29dddbf and 7c1d04b, 20:34-20:42). Step 1: the trunk does
NOT know the second branch - its CE on fork positions is higher by +0.555 nat on fresh domains
(1.70 vs 1.14), +0.789 on old (2.45 vs 1.66), +1.010 on middle (2.32 vs 1.31): the "< 0.3 =>
closed" threshold is exceeded everywhere, so step 2 was justified. Step 2, measured on 6
held-out domains before any model change: forks are strictly binary (93 % of failures go to
one alternative) but occupy 1.12 % of positions (1 075 of 96 000); the dictionary already helps
on them (-0.216 nat per position against -0.307 elsewhere); their share of the dictionary's
total gain is 0.8 % (-0.0024 nat). Upper bound of a second branch: about 0.01 nat, against a
new two-target boost formula with no formalisation. NOT adopted (YAGNI); the alternative byte
is accumulated for the future. So the interval [0, (1 - p) log 255] above is resolved at its
lower end - not because the trunk knows the branch, but because forks are rare. -/

/-- Bernoulli cross-entropy is minimised by the true probability: `CE p r - h p` is
`p·D(r/p) + (1-p)·D((1-r)/(1-p))` with `D x = x - 1 - Real.log x ≥ 0`. -/
theorem crossEntropy_ge_entropy {p r : ℝ} (hp : p ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 1) :
    -p * Real.log p - (1 - p) * Real.log (1 - p)
      ≤ -p * Real.log r - (1 - p) * Real.log (1 - r) := by
  have key : ∀ x > 0, (0:ℝ) ≤ x - 1 - Real.log x := fun x hx => by
    linarith [Real.log_le_sub_one_of_pos hx]
  have hrp : 0 < r / p := div_pos hr.1 hp.1
  have hq : 0 < (1 - r) / (1 - p) := div_pos (sub_pos.mpr hr.2) (sub_pos.mpr hp.2)
  have d1 := key _ hrp
  have d2 := key _ hq
  rw [Real.log_div (ne_of_gt hr.1) (ne_of_gt hp.1)] at d1
  rw [Real.log_div (sub_ne_zero.mpr hr.2.ne.symm)
      (sub_ne_zero.mpr hp.2.ne.symm)] at d2
  have hpnn : (0:ℝ) ≤ p := hp.1.le
  have hqnn : (0:ℝ) ≤ 1 - p := (sub_pos.mpr hp.2).le
  have s1 := mul_nonneg hpnn d1
  have s2 := mul_nonneg hqnn d2
  have e : (-p * Real.log r - (1 - p) * Real.log (1 - r))
      - (-p * Real.log p - (1 - p) * Real.log (1 - p))
      = p * (r / p - 1 - (Real.log r - Real.log p)) + (1 - p) * ((1 - r) / (1 - p) - 1
          - (Real.log (1 - r) - Real.log (1 - p))) := by
    have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.2.ne.symm
    field_simp [ne_of_gt hp.1, h1p]
    ring
  have hsub : (-p * Real.log r - (1 - p) * Real.log (1 - r))
      - (-p * Real.log p - (1 - p) * Real.log (1 - p)) ≥ 0 := by
    rw [e]
    exact add_nonneg s1 s2
  have := sub_nonneg.mp hsub
  linarith
/-- A vote for ONE byte cannot tell the alternatives apart: whatever probability `r` it puts
on its byte, the rest is spread uniformly over the other `m - 1` bytes, so its expected cost is
`CE p r + (1 - p) Real.log (m - 1)`, at least `h p + (1 - p) Real.log (m - 1)`. -/
theorem oneByteVote_cost_floor {p r m : ℝ} (hp : p ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 1)
    (hm : 1 < m) :
    -p * Real.log r - (1 - p) * Real.log ((1 - r) / (m - 1))
      ≥ -p * Real.log p - (1 - p) * Real.log (1 - p) + (1 - p) * Real.log (m - 1) := by
  have hrp : 0 < 1 - r := sub_pos.mpr hr.2
  have hm1 : m - 1 ≠ 0 := sub_ne_zero.mpr hm.ne.symm
  rw [Real.log_div hrp.ne' hm1]
  have h := crossEntropy_ge_entropy hp hr
  linarith

/-! The code agent's answer to P2-20/21/22 (b18ee9f, 19:08) and what it changes here. (a) Truncation
by vote count is REJECTED by measurement: held-out accuracy does not depend on the counter
(0.968 at n~10, 0.972 at n~20, 0.976 at n~30); 88 % of single-vote entries are met again
across domains and 50 315 of 438 796 (11.5 %) came alive in four ingests.
`truncation_keeps_accuracy`
was true but answered the wrong question: dropping entries costs COVERAGE, not accuracy.
At 19:38, dropping n = 1 would free 14.22 MB (40 % of the file) and with it every future hit
of those keys. (b) `bypass_stat` is now written (an is_new defect suppressed it in 208 of 208
ingests): on fresh domains the far dictionary answers 27-39 % of positions at 0.96-0.98. -/

/-- Coverage of the answering set: the share of all votes it casts. Dropping entries that
carry votes lowers coverage, whatever their accuracy - the lever `truncation_keeps_accuracy`
says nothing about. (HAGI_v2: 88 % of single-vote entries are met again; 11.5 % came alive.) -/
theorem truncation_loses_coverage {ι : Type*} [DecidableEq ι] (K D : Finset ι) (s f : ι → ℝ)
    (hdj : Disjoint K D) (hnn : ∀ i, 0 ≤ s i) (hfn : ∀ i, 0 ≤ f i)
    (hD : 0 < ∑ i ∈ D, (s i + f i)) :
    (∑ i ∈ K, (s i + f i)) / (∑ i ∈ K ∪ D, (s i + f i)) < 1 := by
  have e : (∑ i ∈ K ∪ D, (s i + f i)) = (∑ i ∈ K, (s i + f i)) + ∑ i ∈ D, (s i + f i) :=
    Finset.sum_union hdj
  have hk : 0 ≤ ∑ i ∈ K, (s i + f i) := Finset.sum_nonneg (fun i _ => add_nonneg (hnn i) (hfn i))
  rw [e, div_lt_one (by linarith)]
  linarith

/-! P2-24 follow-up, with the prediction written down BEFORE measuring. Hypothesis (b) "replay
does not count successes, so old domains keep n = 1 entries": PREDICTED n = 1 share at least
5 points higher on the oldest quartile; MEASURED 11.5 / 5.1 / 3.8 / 11.7 % by age quartile -
REJECTED, replay does count successes (optimal_lm.py:780). The keys of the middle quartiles are
simply absent from the dictionary (0.27-0.33 of distinct keys vs 0.52 on the newest), not dead.
Then the mechanism that matters: BYPASS_L_MIN = 3 - an entry votes only at n >= 3, so my earlier
answering shares counted entries that do not answer. FROZEN prediction: shares fall by about a
fifth with the quartile order kept; MEASURED 0.38 / 0.31 / 0.41 / 0.49 (were 0.45 / 0.34 /
0.43 / 0.58): order kept, the oldest barely moved, the newest lost a sixth. The old/new gap
narrows to 0.49 vs 0.38. `threshold_shrinks_coverage`: raising the threshold never answers on
more positions. `threshold_drops_the_marginal`: it answers on strictly fewer as soon as one
entry sits exactly at the old threshold. Neither says accuracy rises. -/

/-- A vote-count threshold trades coverage for confidence. Raising the threshold from `k` to
`k + 1` never answers on more positions, and answers on strictly fewer as soon as some entry sits
exactly at `k`. Nothing here says accuracy rises - that is a separate claim. (HAGI_v2:
BYPASS_L_MIN = 3; by domain-age quartile the answering share at n >= 1 is 0.45/0.34/0.43/0.58,
at n >= 3 it is 0.38/0.31/0.41/0.49 - oldest barely moved, newest lost a sixth.) -/
theorem threshold_shrinks_coverage {ι : Type*} (E : Finset ι) (s : ι → ℕ) (k : ℕ) :
    (E.filter (fun i => k + 1 ≤ s i) : Finset ι) ⊆ E.filter (fun i => k ≤ s i) := by
  intro i hi
  rw [Finset.mem_filter] at hi
  obtain ⟨_, hi⟩ := hi
  exact Finset.mem_filter.mpr ⟨by assumption, le_trans (Nat.le_succ k) hi⟩
theorem threshold_drops_the_marginal {ι : Type*} [DecidableEq ι] (E : Finset ι) (s : ι → ℕ) (k : ℕ)
    (h : ∃ i ∈ E, s i = k) :
    (E.filter (fun i => k + 1 ≤ s i) : Finset ι) ≠ E.filter (fun i => k ≤ s i) := by
  obtain ⟨i, hiE, hi⟩ := h
  intro heq
  have hm : i ∈ E.filter (fun j => k ≤ s j) := by simp [hiE, hi]
  have : i ∈ E.filter (fun j => k + 1 ≤ s j) := by rw [heq]; exact hm
  rw [Finset.mem_filter] at this
  obtain ⟨_, h2⟩ := this
  rw [hi] at h2
  exact Nat.not_succ_le_self k h2

end Hagi.Model
