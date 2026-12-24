import Mathlib
open scoped BigOperators
/-! Relaxation law measured on the HAGI_v2 ledger (`checkpoints/unified_ledger.json`, 174 trunk
ingests): the trained CE after an ingest is almost independent of the starting CE
(`ce_trained ≈ 0.39 + 0.035·ce_before`, R² 0.008; no ingest made a domain worse). Formalised:
a recurrence `x_{n+1} ≤ a + lam·x_n` with `0 ≤ lam < 1` relaxes geometrically to the domain level
`a/(1−lam)` whatever the start, and the total gain over N fresh ingests is at least
`(1−lam)·Σ y − N·a`. -/
namespace Hagi.Research
/-- Geometric relaxation: `x_{n+1} ≤ a + lam·x_n`, `0 ≤ lam < 1` gives
`x_n ≤ a/(1−lam) + lamⁿ·x_0`. -/
theorem relax_bound (a lam x0 : ℝ) (ha : 0 ≤ a) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (x : ℕ → ℝ)
    (hx0 : x 0 = x0)
    (hrec : ∀ n, x (n + 1) ≤ a + lam * x n) (n : ℕ) :
    x n ≤ a / (1 - lam) + lam ^ n * x0 := by
  induction n with
  | zero =>
    rw [hx0]
    have hd : 0 ≤ a / (1 - lam) := div_nonneg ha (by linarith)
    linarith
  | succ k ih =>
    have hfp : a + lam * (a / (1 - lam)) = a / (1 - lam) := by
      have hs : (1:ℝ) - lam ≠ 0 := by linarith
      field_simp
      <;> ring
    calc x (k + 1) ≤ a + lam * x k := hrec k
      _ ≤ a + lam * (a / (1 - lam) + lam ^ k * x0) :=
        add_le_add (le_refl a) (mul_le_mul_of_nonneg_left ih hl0)
      _ = a / (1 - lam) + lam ^ (k + 1) * x0 := by
        rw [mul_add, ← add_assoc, hfp, pow_succ, mul_assoc]; ring
/-- Why the per-ingest gain tracks the starting error (ledger correlation 0.896): if after each
fresh ingest the error is at most `a + lam·y_n`, the total gain over `N` ingests is at least
`(1−lam)·Σ y − N·a`, i.e. essentially the sum of the starting errors. -/
theorem total_gain_tracks_start (a lam : ℝ) (y x : ℕ → ℝ) (N : ℕ)
    (hrec : ∀ n, x (n + 1) ≤ a + lam * y n) :
    (∑ n ∈ Finset.range N, (y n - x (n + 1)))
      ≥ (1 - lam) * (∑ n ∈ Finset.range N, y n) - N * a := by
  have h1 : (∑ n ∈ Finset.range N, (y n - x (n + 1)))
      ≥ ∑ n ∈ Finset.range N, ((1 - lam) * y n - a) := by
    refine Finset.sum_le_sum (fun n _ => ?_)
    have := hrec n
    linarith
  calc (∑ n ∈ Finset.range N, (y n - x (n + 1)))
      ≥ ∑ n ∈ Finset.range N, ((1 - lam) * y n - a) := by
        refine Finset.sum_le_sum (fun n _ => ?_)
        have := hrec n
        linarith
    _ = (1 - lam) * (∑ n ∈ Finset.range N, y n) - N * a := by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
/-! Stratified descent of the level. Measured on the HAGI_v2 ledger (175 trunk ingests): the
trained CE level falls with ingest order (thirds 0.511 → 0.467 → 0.355 nat), but so does the
starting CE (1.566 → 1.481 → 1.258) - the data get easier. The descent is NOT a composition
effect: within both difficulty strata the level still falls (easy 0.526 → 0.353, hard 0.500 →
0.397). `stratified_descent`: a drop of `d` in every stratum is a drop of `d` in the weighted
mean, for FIXED weights. `composition_can_falsify`: with weights that change between the two
moments the conclusion fails - two strata each falling by 1, mean taken on the easy one early
and on the hard one late: 5 → 9. -/
/-- Mean level under weights `w`. -/
noncomputable def wmean {α : Type*} [Fintype α] (w a : α → ℝ) : ℝ := ∑ s, w s * a s

/-- A drop of `d` in every stratum is a drop of `d` in the weighted mean. -/
theorem stratified_descent (d : ℝ) {α : Type*} [Fintype α] (w a b : α → ℝ)
    (hw : ∀ s, 0 ≤ w s) (hw1 : ∑ s, w s = 1) (hd : ∀ s, b s ≤ a s - d) :
    wmean w b ≤ wmean w a - d := by
  unfold wmean
  calc (∑ s, w s * b s) ≤ ∑ s, w s * (a s - d) :=
        Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (hd s) (hw s))
    _ = (∑ s, w s * a s) - d := by simp [mul_sub, ← Finset.sum_mul, hw1]
/-- The boundary: with weights that CHANGE between the two moments the conclusion fails.
Two strata, levels `10` and `5` dropping by `1` each; the early mean is taken on the easy
stratum (level 5), the late mean on the hard one (falls 10 to 9): the mean rises although
every stratum fell by 1. -/
theorem composition_can_falsify : ¬ ∀ (w w' a b : Bool → ℝ), (∀ s, 0 ≤ w s) →
    (∑ s, w s = 1) → (∀ s, 0 ≤ w' s) →
    (∑ s, w' s = 1) → (∀ s, b s ≤ a s - 1) → wmean w' b ≤ wmean w a - 1 := by
  intro h
  have hw : ∀ s : Bool, (0 ≤ (if s then (0:ℝ) else 1)) := by intro s; cases s <;> simp
  have hw1 : (∑ s : Bool, (if s then (0:ℝ) else 1)) = 1 := by simp
  have hw' : ∀ s : Bool, (0 ≤ (if s then (1:ℝ) else 0)) := by intro s; cases s <;> simp
  have hw1' : (∑ s : Bool, (if s then (1:ℝ) else 0)) = 1 := by simp
  have hd : ∀ s : Bool, (if s then (9:ℝ) else 4) ≤ (if s then (10:ℝ) else 5) - 1 := by
    intro s; cases s <;> norm_num
  have := h (fun s => if s then (0:ℝ) else 1) (fun s => if s then (1:ℝ) else 0)
    (fun s => if s then (10:ℝ) else 5) (fun s => if s then (9:ℝ) else 4) hw hw1 hw' hw1' hd
  unfold wmean at this
  simp at this
  norm_num at this

/-! Fixed-volume improvement. Measured on the HAGI_v2 ledger: `params` = 22250 in ALL 175 trunk
ingests (one distinct value) while the trained-CE level fell by thirds 0.511 → 0.467 → 0.355 nat.
The gain is pure optimisation of the weights, not capacity. Formalised against the potential the
code minimises (`Psi5Tracker`: Ψ = E + λ·B, energy plus priced volume): with the volume `B` held
constant, a fall of the potential IS a fall of the error, step by step and in total. -/

/-- One ingest at constant volume: a drop of the potential by `d` is a drop of the error by `d`. -/
theorem fixed_volume_step (lam B E0 E1 d : ℝ) (hpsi : E1 + lam * B ≤ E0 + lam * B - d) :
    E1 ≤ E0 - d := by
  linarith

/-- Over `N` ingests at constant volume the total fall of the error equals the total fall of the
potential, so it is bounded by it. -/
theorem fixed_volume_total (lam B d : ℝ) (E : ℕ → ℝ) (N : ℕ)
    (hpsi : ∀ n, n < N → E (n + 1) + lam * B ≤ E n + lam * B - d) :
    E N ≤ E 0 - N * d := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hk : E k ≤ E 0 - k * d := ih (fun n hn => hpsi n (Nat.lt_succ_of_lt hn))
    have hs : E (k + 1) ≤ E k - d := fixed_volume_step lam B _ _ d (hpsi k (Nat.lt_succ_self k))
    have hc : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by norm_num
    rw [hc]
    have : ((k : ℝ) + 1) * d = (k : ℝ) * d + d := by ring
    rw [this]
    linarith

/-! Fresh-fit speed-up does not raise the book. Measured on the HAGI_v2 ledger (175 trunk
ingests): the CE on the FRESH domain falls with ingest order (0.511 → 0.467 → 0.355 by thirds)
while the CE on the OLD domains does not (1.218 → 1.252 → 1.243, corr with order −0.004; on
20-ingest windows 1.05–1.69, no downward trend). The model fits each new chunk faster, its
accumulated knowledge does not improve. `book_mean_floor`: a book of `N + 1` domains with all
but the fresh one at error ≥ `b` has mean error ≥ `b·N/(N + 1)`, whatever the fresh error is. -/

theorem sum_if_zero_else (b : ℝ) : ∀ N : ℕ,
    (∑ n ∈ Finset.range (N + 1), if n = 0 then (0:ℝ) else b) = b * N := by
  intro N
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hk : k = 0
    · simp [hk]
    · have : (if (k + 1 : ℕ) = 0 then (0:ℝ) else b) = b := by
        split
        · exact absurd (by omega) (by omega)
        · rfl
      rw [this]
      push_cast
      ring

/-- All but the fresh domain at error ≥ `b`: the book mean is ≥ `b·N/(N+1)`, whatever the
fresh error is (it only needs to be a nonnegative error). -/
theorem book_mean_floor (N : ℕ) (e : ℕ → ℝ) (b : ℝ) (he0 : 0 ≤ e 0) (hb : ∀ n ≠ 0, b ≤ e n) :
    b * N / (N + 1) ≤ (∑ n ∈ Finset.range (N + 1), e n) / (N + 1) := by
  have h : b * N ≤ ∑ n ∈ Finset.range (N + 1), e n := by
    rw [← sum_if_zero_else b N]
    refine Finset.sum_le_sum (fun n _ => ?_)
    by_cases hn : n = 0
    · simp [hn, he0]
    · simp only [hn, ite_false]; exact hb n hn
  exact div_le_div_of_nonneg_right h (by positivity)

/-! The book DOES improve, slowly: gain per ingest minus inflow. Measured on the HAGI_v2 ledger
(185 ingests with `tail_mean_pre/post`, the mean CE on the tails of ALL domains of the book):
each ingest lowers the book on average (median −0.014 nat; 110 helpful, 27 neutral, 39 harmful;
paired gains sum to 5.18 nat), but in 85 % of the gaps between ingests the book rises (new data
enters with high error; gaps sum to 3.29 nat). Net over the run: −1.89 nat (pre 1.091 → post
1.005 by thirds). This softens the turn-166 claim: `old_ce` (old domains only, fixed windows) is
flat, the whole-book tail mean falls. `book_telescope` is the identity behind the numbers. -/

/-- Telescoping bookkeeping of a growing book. Ingest `n` starts at `p n` and ends at `q n`
(gain `p n − q n`); between ingests new data enters: `p (n + 1) = q n + g n` (inflow `g n`).
Over `N` ingests the book moves by the total inflow minus the total gain. -/
theorem book_telescope (N : ℕ) (p q : ℕ → ℝ) (g : ℕ → ℝ)
    (h : ∀ n, n < N → p (n + 1) = q n + g n) :
    p N - p 0 = -(∑ n ∈ Finset.range N, (p n - q n)) + (∑ n ∈ Finset.range N, g n) := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hlt : ∀ n, n < k → p (n + 1) = q n + g n := fun n hn => h n (Nat.lt_succ_of_lt hn)
    have hk := ih hlt
    have hlast := h k (Nat.lt_succ_self k)
    have : p (k + 1) - p 0 = (p k - p 0) + ((q k - p k) + g k) := by rw [hlast]; ring
    rw [this, hk, Finset.sum_range_succ, Finset.sum_range_succ]
    ring


/-! Mean reversion of the book. Measured on the HAGI_v2 ledger (185 ingests): the level of the
book BEFORE an ingest correlates −0.496 with the change over it - the higher the book, the
harder the next ingest pulls it down. Fit `post = 0.30 + 0.69·pre` (R² 0.61), fixed point 0.976
nat; with the inflow between ingests `next = 0.27 + 0.73·pre`, fixed point 1.030 nat. The
strength CHANGED: within the first half corr(pre, change) = −0.91, within the second −0.14
(λ ≈ 0.97, the level became inertial). Harmful and helpful ingests differ on no ledger field
(medians equal within a few percent) and alternate more than randomly (runs 115 vs 63, z 10.5). -/

/-- Two books under the same mean-reverting law `x_{n+1} = c + lam·x_n`, `0 ≤ lam < 1`: the gap
between them shrinks geometrically, whatever the starting gap. -/
theorem mean_reversion_gap (c lam : ℝ) (x y : ℕ → ℝ)
    (hx : ∀ n, x (n + 1) = c + lam * x n) (hy : ∀ n, y (n + 1) = c + lam * y n) (n : ℕ) :
    x n - y n = lam ^ n * (x 0 - y 0) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [hx k, hy k]
    calc c + lam * x k - (c + lam * y k) = lam * (x k - y k) := by ring
      _ = lam * (lam ^ k * (x 0 - y 0)) := by rw [ih]
      _ = lam ^ (k + 1) * (x 0 - y 0) := by rw [pow_succ]; ring

/-! Forgetting, read off the ledger (19:50; 211 ingests, 14 code revs; 44 clean anchor pairs on one
rev). `gate_anchor` is a domain's CE on the stable window grid right after its ingest, `gate_ce`
the same grid later. 79-100 % of domains are HIGHER later (median +0.06 nat, mean +0.07), at every
age up to 60 ingests. Three readings were tested, not assumed: (1) an overfit anchor - rejected,
the rise does NOT track the step's own CE drop (corr -0.31; larger drop, smaller rise);
(2) different grids - rejected, `_domain_gate_ce_vec` uses the same stable grid; (3) drift of the
trunk - stands, and is a lower bound since the dictionary only grew in between.
`overfit_anchor_fakes_harm` records why (1) had to be checked: a post-step anchor makes a model
with NO forgetting look harmful by exactly its overfit term.
But the drift does NOT accumulate: `old_ce` is flat at ~1.2 nat over 250 ingests (1.25, 1.19,
1.26, 1.30, 1.28), dropping to ~1.0 on the last revs, while fresh domains sit at 0.40. The
replay quotas hold it. So `forgetting_quadratic` (total rise `d (n+1)(n+2)/2` at a fixed rate)
is the counterfactual - what unrestrained drift would cost - not the observed law. What IS
observed: a stationary 2.5-3x gap between old and fresh domains at 22 250 parameters. -/

/-- A post-step anchor makes a healthy model look forgetful. `c1` is the anchor taken right
after the step on the domain, `c2` the same domain later, `c0` the domain's level before the
step. If there is NO forgetting (`c2 = c0`) but the anchor was overfit (`c1 < c0`), the ledger
still reports a positive "harm" `c2 - c1`, equal to the overfit term `c0 - c1`. -/
theorem overfit_anchor_fakes_harm {c0 c1 c2 : ℝ} (hno : c2 = c0) (hof : c1 < c0) :
    0 < c2 - c1 ∧ c2 - c1 = c0 - c1 ∧ c2 - c0 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Forgetting at a fixed rate: if every ingest moves each old domain up by `d` nats, after `n`
ingests the total rise of the book is `d · (n + 1) (n + 2) / 2` - quadratic, hence unbounded,
unless something anchors the old domains. (HAGI_v2, 44 clean pairs, one code rev: 79-100 % of
domains rise, median +0.06 nat, at 22 250 parameters.) -/
theorem forgetting_quadratic {d : ℝ} (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (i + 1) * d = d * (n + 1) * (n + 2) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp
    ring

/-! WHO answers on an old domain (20:10; 200 domains joined ledger-to-file by unique byte size; hit
rate = share of sampled 24-byte contexts present in bypass_l.bin, 1 336 125 entries). Answering
share by domain age quartile: 0.39 / 0.32 / 0.38 / 0.64 - the dictionary answers on OLD domains
too, less than on the newest. The domain's current CE tracks the answering share: corr -0.69
(CE 0.67 at 54 % answered, 0.95 at 35 %, 1.23 at 27 %). Partial correlations: on the share given
age -0.71, given the data's entropy -0.72; age given the share only -0.25. So "old domains are
worse" is mostly "the dictionary answers less on them", not "the trunk forgot". This is a
correlation on observational data: it does not say that raising the share lowers the CE.
`cost_split_linear` is the bookkeeping behind the slope: a domain's cost is
`t + r (d - t)`, linear in the answering share. `cost_split_mono`: if the trunk is the dearer
part, more coverage never costs more. -/

/-! REFUTED (HAGI_v2 3dc8754, 20:49; P2-24 closed by the theory's own criterion). On the LIVE
dictionary (entries with n >= 3, the only ones that vote) the answering share is 0.411 / 0.396
on OLD domains against 0.273 on fresh ones: the dictionary answers on old domains MORE, not
less. The gain from the dictionary: old -0.583, middle -0.416, fresh -0.305 nat. The intervention
written into P2-24 (one pass of the dictionary over three old domains, successes counted) moved
their CE 0.844 / 1.187 / 0.811 -> 0.803 / 1.157 / 0.781, i.e. -0.034 nat, not "~1 nat per unit
share". The corr -0.69 above was an artefact of counting inactive entries (n = 1, 2) in
bypass_l.bin. "Old domains are worse" is the trunk (old 1.73 vs middle 1.33 at HIGHER coverage)
and the under-training of fresh domains - not the dictionary. The two theorems below are true
bookkeeping and stay; their application to HAGI_v2 is withdrawn. Lesson, now paid for: a
correlation computed over a store is not a correlation over the active part of the store, and
the frozen prediction (> 0.25 nat fails) is what caught it. -/

/-- A domain's cost splits by who answers: the dictionary on a share `r` of positions (at cost
`d` each), the trunk on the rest (at cost `t` each). So the cost is linear in the answering share
with slope `d - t`, and when the trunk is the dearer part (`d ≤ t`) every point of coverage
removed is paid in full. (HAGI_v2, 200 domains: corr(answering share, domain CE) = -0.69;
partial on age -0.71, on the data's entropy -0.72; age itself partial on the share -0.25.) -/
theorem cost_split_linear {r d t : ℝ} (hr : r ∈ Set.Icc 0 1) :
    r * d + (1 - r) * t = t + r * (d - t) := by ring
theorem cost_split_mono {r₁ r₂ d t : ℝ} (hr₁ : r₁ ∈ Set.Icc 0 1) (hr₂ : r₂ ∈ Set.Icc 0 1)
    (hdt : d ≤ t) (h : r₁ ≤ r₂) :
    r₂ * d + (1 - r₂) * t ≤ r₁ * d + (1 - r₁) * t := by
  rw [cost_split_linear hr₁, cost_split_linear hr₂]
  have h1 : 0 ≤ r₂ - r₁ := sub_nonneg.mpr h
  have h2 : 0 ≤ t - d := sub_nonneg.mpr hdt
  nlinarith [mul_nonneg h1 h2]

/-!
## A relaxation model that the data REJECT

The simplest story about a post-step anchor: the step lowers the energy, the system then keeps a
fraction `theta` of the gain, and the ledger's apparent harm is the unkept part.
`relaxation_apparent_harm` is that story as arithmetic (true). As a model of HAGI_v2 it is
FALSE: on the 44 clean anchor pairs of turn 199 the apparent harm did not grow with the step's
gain, it SHRANK (corr -0.31; larger gain, smaller harm). Keep-the-fraction relaxation predicts
the opposite sign. So the drift read off the ledger is not unkept gain. What it is remained
open (trunk drift was the standing hypothesis). The pairs are no longer on the ledger (anchor
resets), so this cannot be re-measured today. Recorded as a rejected model, not a law. -/

/-- A step lowers the energy from `E₀` to `E₁`; the system then relaxes and KEEPS a fraction
`θ ∈ [0, 1]` of the gain, ending at `E₂`. The post-step anchor `E₁` is then optimistic by the
unkept part `(1 - θ)(E₀ - E₁)`: that is exactly the "harm" a ledger reads between the anchor
and the later measurement, with no forgetting at all. `θ = 1` keeps everything (no apparent
harm); `θ = 0` keeps nothing (the whole gain was overfit). -/
theorem relaxation_apparent_harm {E₀ E₁ θ : ℝ} (h1 : E₁ ≤ E₀) (hθ : θ ∈ Set.Icc 0 1) :
    let E₂ := E₀ - θ * (E₀ - E₁)
    0 ≤ E₂ - E₁ ∧ E₂ - E₁ = (1 - θ) * (E₀ - E₁) ∧ E₁ ≤ E₂ ∧ E₂ ≤ E₀ := by
  intro E₂
  have hg : 0 ≤ E₀ - E₁ := sub_nonneg.mpr h1
  have hle : θ * (E₀ - E₁) ≤ 1 * (E₀ - E₁) := mul_le_mul_of_nonneg_right hθ.2 hg
  rw [one_mul] at hle
  have h0 : 0 ≤ E₀ - θ * (E₀ - E₁) - E₁ := by linarith
  have hn : 0 ≤ θ * (E₀ - E₁) := mul_nonneg hθ.1 hg
  refine ⟨h0, by ring, by linarith, by linarith⟩

end Hagi.Research
