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
end Hagi.Research
