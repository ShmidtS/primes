import Mathlib

/-!
# Gibbs weights on the natural numbers: the geometric bricks

A statistical system on `ℕ` with `Z β = ζ β` and energies `E n = log n` puts
`p_β n = n ^ (-β) / ζ β` on `n`. By the Euler product this is the law of the random integer
`∏ p ^ K p` whose exponents `K p` are independent geometric variables with
`P (K p = k) = (1 - q) q ^ k`, `q = p ^ (-β)`. So `log n = ∑ K p log p` and the information
geometry splits into one term per prime. This file builds the geometric bricks only:
moments of `K` as identities of series. No probability measure is involved yet.

* `sum_mul_pow_lt`: closed form of `∑ k < N, k * q ^ k` (`q ≠ 1`).
* `tendsto_mul_pow_sub_one_atTop_zero`: the tail `N * q ^ (N - 1)` vanishes for `|q| < 1`.
* `tendsto_sum_mul_pow_atTop`: the first moment `∑' k * q ^ k = q / (1 - q) ^ 2`.

Caution learned here: in `N * q ^ (N - 1)` the subtraction is in `ℝ` (elaborated from the
`ℝ` factor); `((N - 1 : ℕ) : ℝ)` is the truncated one and differs at `N = 0`.
-/

open scoped BigOperators
open Filter Topology

namespace Hagi.Research.NumberTheory

/-- Partial sum of a geometric first moment, `q ≠ 1`. -/
theorem sum_mul_pow_lt {q : ℝ} (N : ℕ) (hq : q ≠ 1) :
    ∑ k ∈ Finset.range N, (k : ℝ) * q ^ k
      = q * (1 - N * q ^ (N - 1) + (N - 1) * q ^ N) / (1 - q) ^ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hq2 : (1 - q) ^ 2 ≠ 0 := by positivity
    cases n with
    | zero => simp
    | succ m =>
      have hp2 : q ^ (m + 1) = q * q ^ m := pow_succ' q m
      have hp3 : q ^ (m + 1 + 1) = q * q ^ (m + 1) := pow_succ' q (m + 1)
      field_simp
      push_cast
      rw [hp2, hp3]
      ring
/-- The tail of the geometric first moment vanishes: `N * q ^ (N - 1) → 0` for `|q| < 1`. -/
theorem tendsto_mul_pow_sub_one_atTop_zero {q : ℝ} (hq : |q| < 1) :
    Tendsto (fun N : ℕ => (N : ℝ) * q ^ (N - 1)) atTop (𝓝 0) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · have hev : (fun N : ℕ => (N : ℝ) * (0 : ℝ) ^ (N - 1)) =ᶠ[atTop] (fun _ : ℕ => (0 : ℝ)) := by
      filter_upwards [eventually_ge_atTop 2] with N hN
      have h2 : N - 1 ≠ 0 := by omega
      rw [zero_pow h2, mul_zero]
    exact tendsto_const_nhds.congr' hev.symm
  · have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one (1 : ℕ) hq
    have heq : (fun N : ℕ => (N : ℝ) * q ^ (N - 1))
        = fun N : ℕ => ((N : ℝ) ^ 1 * q ^ N) / q := by
      funext N
      cases N with
      | zero => simp
      | succ m =>
        simp only [Nat.cast_add, Nat.cast_one, pow_succ', Nat.succ_sub_one]
        field_simp
    rw [heq]
    simpa using h.div_const q
/-- The geometric first moment: the partial sums tend to `q / (1 - q) ^ 2` for `|q| < 1`. -/
theorem tendsto_sum_mul_pow_atTop {q : ℝ} (hq : |q| < 1) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (k : ℝ) * q ^ k) atTop
      (𝓝 (q / (1 - q) ^ 2)) := by
  have hq1 : q ≠ 1 := by
    intro h; rw [h] at hq; norm_num at hq
  have hq2 : (1 - q) ^ 2 ≠ 0 := by positivity
  have htail := tendsto_mul_pow_sub_one_atTop_zero hq
  have htail2 : Tendsto (fun N : ℕ => ((N : ℝ) - 1) * q ^ N) atTop (𝓝 0) := by
    have hqN : Tendsto (fun N : ℕ => q ^ N) atTop (𝓝 0) := by
      simpa using tendsto_pow_const_mul_const_pow_of_abs_lt_one (0 : ℕ) hq
    have hN2 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (1 : ℕ) hq).sub hqN
    have hev : (fun N : ℕ => ((N : ℝ) - 1) * q ^ N)
        =ᶠ[atTop] fun N : ℕ => (N : ℝ) * q ^ N - q ^ N :=
      Filter.Eventually.of_forall (fun N => by push_cast; ring)
    exact (tendsto_congr' hev).mpr (by simpa using hN2)
  have htail' := (htail.sub htail2).const_mul q
  have heq : (fun N : ℕ => ∑ k ∈ Finset.range N, (k : ℝ) * q ^ k)
      = fun N : ℕ => q / (1 - q) ^ 2 - (q * (N * q ^ (N - 1) - ((N : ℝ) - 1) * q ^ N))
          / (1 - q) ^ 2 := by
    funext N
    rw [sum_mul_pow_lt N hq1]
    cases N with
    | zero => simp
    | succ m =>
      rw [Nat.succ_sub_one, pow_succ']
      field_simp
      ring
  rw [heq]
  have : Tendsto (fun N : ℕ => (q * (N * q ^ (N - 1) - ((N : ℝ) - 1) * q ^ N))
      / (1 - q) ^ 2) atTop (𝓝 0) := by
    simpa using htail'.div_const ((1 - q) ^ 2)
  convert tendsto_const_nhds.sub this using 1 <;> ring

end Hagi.Research.NumberTheory
