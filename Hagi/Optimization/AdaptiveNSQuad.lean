/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Optimization.AdaptiveNS
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# AdaptiveNSQuad — сверхквадратичный бюджет Ньютона–Шульца (без `e 100 = 0`)

Синтез V13 (B.4): `Foundations.adaptive_ns_exists` опирается на заглушку
`e 100 = 0`; `AdaptiveNS` заменяет её линейным сжатием (`O(log(1/ε))`).
Здесь — квадратичная фаза `e(s+1) ≤ c·e(s)²` (Nakatsukasa–Higham;
`PolarExpressCert`, `Table3Cert`: `g(s) − 1 = −(s−1)²(s+2)/2`), дающая
глубину `O(log log(1/ε))`.

* `ns_quad_decay` — `c·e(s) ≤ (c·e₀)^(2^s)` при `c·e₀ ≤ 1`;
* `ns_quad_zero` — вырожденный старт `e₀ = 0`;
* `ns_quad_exists` — бюджет существует для любого `ε > 0` без искусственных посылок;
* `ns_quad_budget` — явный бюджет: если `2^s ≥ ln(cε)/ln(c e₀)` (оба логарифма
  отрицательны), то `e s ≤ ε`; тем самым `s* = ⌈log₂(ln(cε)/ln(c e₀))⌉`.

Для кода (`POLAR_STEPS`): после входа в квадратичную фазу (`c·e₀ < 1`)
число итераций двойного логарифма, а не фикс 3/5/10.
-/

set_option relaxedAutoImplicit false

open scoped Topology
open Filter

namespace Hagi.Optimization.AdaptiveNSQuad

/-- **Квадратичная фаза:** если `e(s+1) ≤ c·e(s)²`, `e ≥ 0`, `c·e₀ ≤ 1`, то
`c·e(s) ≤ (c·e₀)^(2^s)`. -/
theorem ns_quad_decay (e : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (_h0 : c * e 0 ≤ 1)
    (hnn : ∀ s, 0 ≤ e s) (hquad : ∀ s, e (s + 1) ≤ c * e s ^ 2) (s : ℕ) :
    c * e s ≤ (c * e 0) ^ (2 ^ s) := by
  induction s with
  | zero => simp
  | succ n ih =>
    have hcn : 0 ≤ c * e n := mul_nonneg hc (hnn n)
    calc c * e (n + 1) ≤ c * (c * e n ^ 2) := mul_le_mul_of_nonneg_left (hquad n) hc
      _ = (c * e n) ^ 2 := by ring
      _ ≤ ((c * e 0) ^ (2 ^ n)) ^ 2 := sq_le_sq₀ hcn (pow_nonneg (mul_nonneg hc (hnn 0)) _) |>.2 ih
      _ = (c * e 0) ^ (2 ^ (n + 1)) := by rw [← pow_mul, pow_succ]
/-- **Бюджет существует без `e 100 = 0`:** при квадратичной фазе и `c·e₀ < 1`
для любого `ε > 0` найдётся `s` с `e s ≤ ε`. -/
theorem ns_quad_exists (e : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (h0 : c * e 0 < 1)
    (hnn : ∀ s, 0 ≤ e s) (hquad : ∀ s, e (s + 1) ≤ c * e s ^ 2) (eps : ℝ) (heps : 0 < eps) :
    ∃ s : ℕ, e s ≤ eps := by
  have h0' : 0 ≤ c * e 0 := mul_nonneg hc.le (hnn 0)
  have hdec := ns_quad_decay e c hc.le h0.le hnn hquad
  have hpow : Filter.Tendsto (fun s : ℕ => (2 : ℕ) ^ s) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ) < 2)
  have hten : Filter.Tendsto (fun s : ℕ => (c * e 0) ^ (2 ^ s)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one h0' h0).comp hpow
  have hev : ∀ᶠ s in Filter.atTop, (c * e 0) ^ (2 ^ s) < c * eps :=
    hten.eventually_lt_const (mul_pos hc heps)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  refine ⟨N, ?_⟩
  have h1 : c * e N ≤ (c * e 0) ^ (2 ^ N) := hdec N
  have h2 := hN N (le_refl N)
  exact le_of_mul_le_mul_left (h1.trans h2.le) hc
/-- **Явный сверхквадратичный бюджет:** если `0 < c·e₀ < 1`, `0 < c·ε < 1` и
`2^s ≥ ln(cε)/ln(c e₀)` (отношение положительно: оба логарифма отрицательны),
то `e s ≤ ε`. Глубина `s = O(log₂ log(1/ε))`. -/
theorem ns_quad_zero (e : ℕ → ℝ) (c : ℝ) (_hc : 0 ≤ c) (hnn : ∀ s, 0 ≤ e s)
    (hquad : ∀ s, e (s + 1) ≤ c * e s ^ 2) (h0z : e 0 = 0) (s : ℕ) : e s = 0 := by
  induction s with
  | zero => exact h0z
  | succ n ih =>
    have h1 : e (n + 1) ≤ c * e n ^ 2 := hquad n
    rw [ih] at h1
    simp at h1
    exact le_antisymm h1 (hnn (n + 1))

/-- **Явный сверхквадратичный бюджет:** если `0 < c·e₀ < 1`, `0 < c·ε < 1` и
`2^s ≥ ln(cε)/ln(c e₀)` (отношение положительно: оба логарифма отрицательны),
то `e s ≤ ε`. Глубина `s = O(log₂ log(1/ε))`. -/
theorem ns_quad_budget (e : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (h0 : c * e 0 < 1)
    (hnn : ∀ s, 0 ≤ e s) (hquad : ∀ s, e (s + 1) ≤ c * e s ^ 2) (eps : ℝ)
    (heps : 0 < c * eps) (heps1 : c * eps < 1) (s : ℕ)
    (hs : Real.log (c * eps) / Real.log (c * e 0) ≤ (2 ^ s : ℝ)) :
    e s ≤ eps := by
  rcases eq_or_lt_of_le (hnn 0) with h0z | h0pos
  · have hz := ns_quad_zero e c hc.le hnn hquad h0z.symm s
    have hep : 0 < eps := (mul_pos_iff_of_pos_left hc).mp heps
    rw [hz]
    exact hep.le
  have h0' : 0 < c * e 0 := mul_pos hc h0pos
  have hdec := ns_quad_decay e c hc.le h0.le hnn hquad s
  have hln0 : Real.log (c * e 0) < 0 := (Real.log_neg_iff h0').2 h0
  have hlnE : Real.log (c * eps) < 0 := (Real.log_neg_iff heps).2 heps1
  have hmul : (2 ^ s : ℝ) * Real.log (c * e 0) ≤ Real.log (c * eps) := by
    calc (2 ^ s : ℝ) * Real.log (c * e 0)
        ≤ (Real.log (c * eps) / Real.log (c * e 0)) * Real.log (c * e 0) :=
          mul_le_mul_of_nonpos_right hs hln0.le
      _ = Real.log (c * eps) := by rw [div_mul_cancel₀ _ (ne_of_lt hln0)]
  have hlog : Real.log ((c * e 0) ^ (2 ^ s)) ≤ Real.log (c * eps) := by
    rw [Real.log_pow (c * e 0) (2 ^ s)]
    exact_mod_cast hmul
  have hexp : (c * e 0) ^ (2 ^ s) ≤ c * eps :=
    (Real.log_le_log_iff (pow_pos h0' (2 ^ s)) heps).1 hlog
  exact le_of_mul_le_mul_left (hdec.trans hexp) hc

end Hagi.Optimization.AdaptiveNSQuad
