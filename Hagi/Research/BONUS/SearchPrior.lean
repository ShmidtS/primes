import Mathlib

/-!
# Search priors and budgets (BONUS-style search over a finite candidate list)

Bias-optimal search (Levin search; OOPS; BONUS, arXiv 2612.37003) time-shares the tests of all
solution candidates: a candidate of probability `p` receives essentially the fraction `p` of the
total search time. This file fixes the two pieces of that scheme that are pure arithmetic, on a
FINITE candidate list `Finset.Icc 1 N` - the only case a search actually runs.

* `arithmeticPrior`: `R_β n = n ^ (-β) / Z`, the zeta law of `Hagi.Research.NumberTheory.PrimeGibbs`
  restricted to `1..N` and renormalised: nonnegative, sums to one. It depends on the numbering
  of the candidates (a Goedel numbering), so it is a search bias to be tested, not a measure of
  mathematical complexity.
* `budget`: the budget law `T n = T * P n` hands out exactly `T` in total, and a candidate gets
  exactly its probability times `T`.
* `budget_mix`, `mix_isProb`: mixing two priors with weight `ε ∈ [0, 1` gives a prior, and its
  budget is the convex combination of the two budgets. The arithmetic prior can only add
  `(1 - ε)`-weighted mass: `budget_mix_le` bounds what the mixture can spend on a candidate.

NOT claimed: that this prior helps search. BONUS is near-bias-optimal and asymptotically
optimal with respect to whatever bias it is given (paper, Def. 1.1); whether a zeta bias is a
better bias than an LLM's is an empirical question this file does not touch.
-/

namespace Hagi.Research.BONUS

open scoped BigOperators

/-- The zeta law on the finite candidate list `1..N`: `R_β n = n ^ (-β) / Z_N(β)`. -/
noncomputable def arithmeticPrior (β : ℝ) (N : ℕ) (n : ℕ) : ℝ :=
  if n ∈ Finset.Icc 1 N then (n : ℝ) ^ (-β) / (∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-β)) else 0

theorem arithmeticPrior_nonneg (β : ℝ) (N : ℕ) (n : ℕ) : 0 ≤ arithmeticPrior β N n := by
  unfold arithmeticPrior
  split
  · exact div_nonneg (by positivity) (Finset.sum_nonneg (fun k _ => by positivity))
  · exact le_refl 0

theorem arithmeticPrior_sum (β : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, arithmeticPrior β N n = 1 := by
  have hz : 0 < ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-β) :=
    Finset.sum_pos (fun k hk => Real.rpow_pos_of_pos (Nat.cast_pos.2 (Finset.mem_Icc.1 hk).1) (-β))
      ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hN⟩⟩
  unfold arithmeticPrior
  rw [Finset.sum_congr rfl (fun x hx => if_pos hx), ← Finset.sum_div]
  exact div_self hz.ne'

/-- The budget law of bias-optimal search on a finite list: `T n = T * P n`. -/
noncomputable def budget (T : ℝ) (P : ℕ → ℝ) (n : ℕ) : ℝ := T * P n

theorem budget_total (T : ℝ) {N : ℕ} (P : ℕ → ℝ) (hN : 1 ≤ N)
    (hP : ∑ n ∈ Finset.Icc 1 N, P n = 1) :
    ∑ n ∈ Finset.Icc 1 N, budget T P n = T := by
  simp only [budget]
  rw [← Finset.mul_sum, hP, mul_one]

theorem budget_share (T p : ℝ) (P : ℕ → ℝ) (n : ℕ) (hP : P n = p) :
    budget T P n = p * T := by simp [budget, hP, mul_comm]

/-- Two priors mixed with a weight `ε ∈ [0, 1]`: the LLM bias and an arithmetic bias. -/
noncomputable def mix (ε : ℝ) (P Q : ℕ → ℝ) (n : ℕ) : ℝ := (1 - ε) * P n + ε * Q n

theorem mix_isProb {N : ℕ} (ε : ℝ) (P Q : ℕ → ℝ) (hε : ε ∈ Set.Icc 0 1)
    (hP : ∑ n ∈ Finset.Icc 1 N, P n = 1) (hQ : ∑ n ∈ Finset.Icc 1 N, Q n = 1) :
    ∑ n ∈ Finset.Icc 1 N, mix ε P Q n = 1 := by
  simp only [mix, Finset.sum_add_distrib, ← Finset.mul_sum, hP, hQ, mul_one]
  ring

/-- The budget of the mixture is the convex combination of the two budgets. -/
theorem budget_mix (T ε : ℝ) (P Q : ℕ → ℝ) (n : ℕ) :
    budget T (mix ε P Q) n = (1 - ε) * budget T P n + ε * budget T Q n := by
  simp only [budget, mix]
  ring

/-- Adding an arithmetic bias of weight `ε` cannot make the search spend more than
`(1 - ε) T P n + ε T` on a candidate: the arithmetic share is capped by the whole budget.
(Needs `0 ≤ T`: with a negative total the inequality flips.) -/
theorem budget_mix_le (T ε : ℝ) (P Q : ℕ → ℝ) (n : ℕ) (hT : 0 ≤ T) (hε : ε ∈ Set.Icc 0 1)
    (hQ : Q n ≤ 1) :
    budget T (mix ε P Q) n ≤ (1 - ε) * budget T P n + ε * T := by
  rw [budget_mix, budget, budget]
  have h0 : T * Q n ≤ T := by
    have : T * Q n ≤ T * 1 := mul_le_mul_of_nonneg_left hQ hT
    simpa using this
  have h1 : ε * (T * Q n) ≤ ε * T := mul_le_mul_of_nonneg_left h0 hε.1
  simpa [add_comm] using add_le_add_left h1 ((1 - ε) * (T * P n))
