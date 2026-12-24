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
open Filter Topology intervalIntegral MeasureTheory
open MeasureTheory ProbabilityTheory
open Set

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

/-!
## The error bound of the Prime Information Engine

`scripts/prime_information_engine.py` computes, for a `beta`, the quantities of the zeta Gibbs
law twice - by the Euler product over primes `<= P` and by `mpmath.zeta` - and compares them.
Reproduced the figures of the proposal exactly: the first ten primes carry 5.05 / 51.18 / 84.59 /
98.85 % of the Fisher information at `beta` = 1.1 / 1.5 / 2 / 3. What the table also shows is
where cutting the primes stops working (`P = 10^6`): the two routes agree to 6-10 digits at
`beta >= 2`, to 4 at 1.5, and at 1.1 the product gives only 40.0 of `I = 99.82`; at 1.05,
60.9 of 399.8. The bound below covers those gaps (59 I at 1.1, 145 I at 1.05) but is uselessly
loose near 1: it diverges like `(beta - 1)^-3` itself. Near the critical point the prime cut
is the wrong tool; the von Mangoldt sum or analytic continuation is needed.

`step_le_integral`: one cell - the right-end value of `f` is at most the integral over the
cell. `sum_le_integral_cells`: summing the cells, the integers beyond `P` contribute at most
`integral_P^(P+k) f`. Applied to `f x = (log x)^2 x^(-beta)` this bounds the Fisher
information of all primes above
`P`, after dividing by `(1 - 2^(-beta))^2` - PROVIDED `f` is decreasing on `[P, ∞)`. CORRECTION
(an earlier header said `x >= 3`): `f'(x) = x^(-beta-1) log x (2 - beta log x)`, so `f`
decreases only from `x >= exp(2 / beta)` on: `P >= 7` at `beta = 1.05`, `P >= 4` at 1.5, `P >= 3`
for `beta >= 2`. The engine now refuses the bound below that range. Proving the decrease in
Lean is not done; the engine's `tail_I` is the only place the condition is enforced.
`(1 - 2^(-beta))^2`.
-/


/-- One step of the sum-integral comparison: if `f` is above its right-end value on `[n, n+1]`,
that value is at most the integral over the cell. -/
theorem step_le_integral {f : ℝ → ℝ} {n : ℕ} (hc : ContinuousOn f (Set.uIcc (n : ℝ) (n + 1)))
    (h : ∀ x ∈ Set.Icc (n : ℝ) (n + 1), f (n + 1) ≤ f x) :
    (f (n + 1) : ℝ) ≤ ∫ x in n..(n + 1 : ℕ), f x := by
  have hi : ∫ x in (n : ℝ)..(n + 1 : ℝ), f (n + 1) ≤ ∫ x in (n : ℝ)..(n + 1 : ℝ), f x :=
    integral_mono_on (by simp) intervalIntegrable_const (ContinuousOn.intervalIntegrable hc) h
  rw [intervalIntegral.integral_const] at hi
  simpa using hi

/-- Sum-integral comparison, finite form. For every `k`, the sum over `P < n ≤ P + k` is at most
the integral from `P` to `P + k`, provided `f` is continuous on each cell and not below its
right-end value there. This is the error bound of the Prime Information Engine. -/
theorem sum_le_integral_cells {f : ℝ → ℝ} {P : ℕ} (k : ℕ)
    (hc : ContinuousOn f (Set.Ici (P : ℝ)))
    (hcell : ∀ n, P ≤ n → ∀ x ∈ Set.Icc (n : ℝ) (n + 1), f (n + 1) ≤ f x) :
    ∑ n ∈ Finset.Ico (P + 1) (P + k + 1), f n
      ≤ ∫ x in (P : ℝ)..((P + k : ℕ) : ℝ), f x := by
  have hsub : ∀ n : ℕ, P ≤ n → (Set.uIcc (n : ℝ) (n + 1)) ⊆ Set.Ici (P : ℝ) := by
    intro n hn x hx
    have h1 : x ∈ Set.Icc (n : ℝ) (n + 1) := by rwa [Set.uIcc_of_le (by simp)] at hx
    exact le_trans (by exact_mod_cast hn : (P : ℝ) ≤ (n : ℝ)) h1.1
  have hcellC : ∀ n, P ≤ n → ContinuousOn f (Set.uIcc (n : ℝ) (n + 1)) :=
    fun n hn => hc.mono (hsub n hn)
  have hseg : ∀ m : ℕ, P ≤ m → IntervalIntegrable f MeasureTheory.volume (P : ℝ) (m : ℝ) := by
    intro m hm
    refine (hc.mono ?_).intervalIntegrable
    intro x hx
    rw [Set.uIcc_of_le (by exact_mod_cast hm)] at hx
    exact hx.1
  induction k with
  | zero => simp
  | succ k ih =>
    have hc' := hcellC (P + k) (Nat.le_add_right P k)
    have hstep := step_le_integral hc' (hcell (P + k) (Nat.le_add_right P k))
    have hsplit : (∫ x in (P : ℝ)..(((P + k : ℕ) : ℝ) + 1), f x)
        = (∫ x in (P : ℝ)..((P + k : ℕ) : ℝ), f x)
          + ∫ x in ((P + k : ℕ) : ℝ)..(((P + k : ℕ) : ℝ) + 1), f x :=
      (intervalIntegral.integral_add_adjacent_intervals (hseg (P + k) (Nat.le_add_right P k))
        hc'.intervalIntegrable).symm
    have hcast : (((P + k + 1 : ℕ) : ℝ)) = ((P + k : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [show (P + (k + 1) : ℕ) = P + k + 1 by omega, hcast, hsplit]
    rw [Finset.sum_Ico_succ_top (by omega)]
    have hstep' : f ((P + k + 1 : ℕ) : ℝ)
        ≤ ∫ x in ((P + k : ℕ) : ℝ)..(((P + k : ℕ) : ℝ) + 1), f x := by
      simpa using hstep
    linarith

/-!
## The independence step

`log n = ∑ K_p log p` with independent geometric exponents. The per-prime split of the Fisher
information `I = Var(log n) = ∑ (log p)^2 Var(K_p)` needs exactly one probability fact:
the variance of a sum of INDEPENDENT weighted terms adds with squared weights.
`variance_add_const` is that fact (from `IndepFun.variance_add` and `variance_const_mul`).

Still open, and not faked here: `Var(K) = q / (1 - q)^2` for the geometric law. The closed form
of the second factorial moment `∑ k (k - 1) q^k` was GUESSED three times and was wrong each
time (caught numerically before any tactic ran); the elementary finite induction needs the
right closed form, the derivative route needs term-by-term differentiation of series. Neither
is done. Without it the split above is a statement about variances, not yet about primes.
-/


/-- Two independent terms with constant weights: the variance adds with squared weights. This is
the step behind "Fisher information = sum of per-prime terms" for `log n = ∑ K_p log p`. -/
theorem variance_add_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}
    (a b : ℝ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (h : X ⟂ᵢ[μ] Y) :
    variance (fun ω => a * X ω + b * Y ω) μ = a ^ 2 * variance X μ + b ^ 2 * variance Y μ := by
  have hX' : MemLp (fun ω => a * X ω) 2 μ := hX.const_mul a
  have hY' : MemLp (fun ω => b * Y ω) 2 μ := hY.const_mul b
  have h' : (fun ω => a * X ω) ⟂ᵢ[μ] (fun ω => b * Y ω) :=
    h.comp (measurable_const_mul a) (measurable_const_mul b)
  have heq : (fun ω => a * X ω + b * Y ω) = (fun ω => a * X ω) + (fun ω => b * Y ω) := by
    funext ω; simp only [Pi.add_apply]
  rw [heq, IndepFun.variance_add hX' hY' h', variance_const_mul, variance_const_mul]

/-!
## The decrease condition, now proved

The engine's tail bound needs `f x = (log x)^2 x^(-beta)` nonincreasing on `[P, ∞)`. Write
`f = exp ∘ g` with `g x = 2 log (log x) - beta log x` on `x > 1`. `hasDerivAt_logF`: `g` has
derivative `2 (log x)⁻¹ x⁻¹ - beta x⁻¹`, whose sign is the sign of `2 - beta log x`.
`antitoneOn_logF`: for `beta > 0`, `g` is nonincreasing on `[exp(2 / beta), ∞)`. So the bound is
valid for `P >= exp(2 / beta)` - `P >= 7` at `beta = 1.05`, `P >= 4` at 1.5, `P >= 3` for
`beta >= 2` - which is what `tail_I` enforces. (`f` decreases with `g`; lifting the statement
from `g` to `f = exp ∘ g` is not written out here.) -/

/-- Derivative of `g x = 2 log (log x) - beta log x`, the logarithm of `f x = (log x)^2 x^(-beta)`:
`g' x = (log x)⁻¹ * x⁻¹ * 2 - beta * x⁻¹`, which is `<= 0` exactly from `x >= exp(2 / beta)` on. -/
theorem hasDerivAt_logF {β : ℝ} {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun y : ℝ => 2 * Real.log (Real.log y) - β * Real.log y)
      (2 * ((Real.log x)⁻¹ * x⁻¹) - β * x⁻¹) x := by
  have hl : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log (ne_of_gt (lt_trans zero_lt_one hx))
  have hll : HasDerivAt (fun y => Real.log (Real.log y)) ((Real.log x)⁻¹ * x⁻¹) x := by
    have := (Real.hasDerivAt_log (ne_of_gt (Real.log_pos hx))).comp x hl
    exact this
  exact (hll.const_mul 2).sub (hl.const_mul β)
/-- `g x = 2 log (log x) - beta log x` is nonincreasing on `[exp(2/beta), ∞)` for `beta > 0`. -/
theorem antitoneOn_logF {β : ℝ} (hβ : 0 < β) :
    AntitoneOn (fun y : ℝ => 2 * Real.log (Real.log y) - β * Real.log y)
      (Set.Ici (Real.exp (2 / β))) := by
  have h1 : 1 < Real.exp (2 / β) := Real.one_lt_exp_iff.mpr (by positivity)
  have hdiff : ∀ y, 1 < y → DifferentiableAt ℝ
      (fun y : ℝ => 2 * Real.log (Real.log y) - β * Real.log y) y :=
    fun y hy => (hasDerivAt_logF hy).differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun y hy => (hdiff y (lt_of_lt_of_le h1 hy)).continuousAt.continuousWithinAt) ?_ ?_
  · intro y hy
    rw [interior_Ici] at hy
    exact (hdiff y (lt_trans h1 hy)).differentiableWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    have hy1 : 1 < y := lt_trans h1 hy
    have hlogy : 2 / β ≤ Real.log y := by
      have hpos : 0 < Real.exp (2 / β) := Real.exp_pos _
      have h := Real.log_le_log hpos hy.le
      rw [Real.log_exp] at h
      exact h
    have hL : 0 < Real.log y := Real.log_pos hy1
    rw [(hasDerivAt_logF hy1).deriv]
    have h2 : 2 / Real.log y ≤ β := (div_le_iff₀ hL).mpr (by
      have hb : β * (2 / β) = 2 := by field_simp
      calc 2 = β * (2 / β) := hb.symm
        _ ≤ β * Real.log y := mul_le_mul_of_nonneg_left hlogy hβ.le)
    have : 2 * ((Real.log y)⁻¹ * y⁻¹) - β * y⁻¹ = y⁻¹ * (2 / Real.log y - β) := by
      field_simp
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h2)

end Hagi.Research.NumberTheory
