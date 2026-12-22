/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib
open scoped BigOperators
namespace Hagi.Probability.BlockDependence
/-!
# Блочная поправка на автокорреляцию (AR(1))
Дисперсия среднего по `N` точкам стационарной AR(1) (`ρ_k = ρ^k`) равна `(σ²/N)·f_N(ρ)`,
`f_N = 1 + 2Σ_{k=1}^{N−1}(1−k/N)ρ^k`; `f_N ≤ (1+ρ)/(1−ρ)` при `0 ≤ ρ < 1` — эффективный
размер выборки `N_eff ≥ N(1−ρ)/(1+ρ)`.
-/

/-- **Точная фактор-граница AR(1).** Для `0 ≤ ρ < 1`:
`1 + 2·Σ_{k=1}^{N−1}(1−k/N)ρ^k ≤ (1+ρ)/(1−ρ)`. -/
theorem ar1_variance_factor_bound (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) (hN : 0 < N) :
    1 + 2 * (∑ k ∈ Finset.Ico 1 N, (1 - (k : ℝ) / N) * ρ ^ k) ≤ (1 + ρ) / (1 - ρ) := by
  have h1 : (∑ k ∈ Finset.Ico 1 N, (1 - (k : ℝ) / N) * ρ ^ k)
      ≤ (∑ k ∈ Finset.Ico 1 N, ρ ^ k) := by
    refine Finset.sum_le_sum fun k hk => ?_
    calc (1 - (k : ℝ) / N) * ρ ^ k ≤ 1 * ρ ^ k :=
          mul_le_mul_of_nonneg_right
            (show 1 - (k : ℝ) / (N : ℝ) ≤ 1 by
              have hk0 : (0 : ℝ) ≤ k := by exact_mod_cast Nat.zero_le k
              have hN0 : (0 : ℝ) ≤ N := by exact_mod_cast hN.le
              linarith [div_nonneg hk0 hN0]) (pow_nonneg hρ0 k)
      _ = ρ ^ k := one_mul _
  have hIco : (∑ k ∈ Finset.Ico 1 N, ρ ^ k) = ρ * (∑ j ∈ Finset.range (N - 1), ρ ^ j) := by
    rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [show (1 + j : ℕ) = j + 1 by omega, pow_succ]; ring
  have hρ1' : (0 : ℝ) < 1 - ρ := by linarith
  have hgeo : (∑ k ∈ Finset.Ico 1 N, ρ ^ k) ≤ ρ / (1 - ρ) := by
    rw [hIco, geom_sum_eq (show ρ ≠ 1 by linarith)]
    have e : ρ * ((ρ ^ (N - 1) - 1) / (ρ - 1)) = ρ * (1 - ρ ^ (N - 1)) / (1 - ρ) := by
      have : ρ - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [e]
    have hpow : (0 : ℝ) ≤ 1 - ρ ^ (N - 1) := sub_nonneg.mpr (by
      calc ρ ^ (N - 1) ≤ (1 : ℝ) ^ (N - 1) := by gcongr
        _ = 1 := one_pow _)
    have hle : ρ * (1 - ρ ^ (N - 1)) ≤ ρ * 1 := by
      have h1le : (1 : ℝ) - ρ ^ (N - 1) ≤ 1 := by
        simpa using sub_le_sub_left (pow_nonneg hρ0 (N - 1)) 1
      exact mul_le_mul_of_nonneg_left h1le hρ0
    calc ρ * (1 - ρ ^ (N - 1)) / (1 - ρ) ≤ ρ * 1 / (1 - ρ) :=
          (div_le_div_iff₀ hρ1' hρ1').2 (mul_le_mul_of_nonneg_right hle hρ1'.le)
      _ = ρ / (1 - ρ) := by ring
  have hfinal : 1 + 2 * (ρ / (1 - ρ)) = (1 + ρ) / (1 - ρ) := by
    have : (1 - ρ : ℝ) ≠ 0 := ne_of_gt hρ1'
    field_simp
    ring
  calc 1 + 2 * (∑ k ∈ Finset.Ico 1 N, (1 - (k : ℝ) / N) * ρ ^ k)
      ≤ 1 + 2 * (∑ k ∈ Finset.Ico 1 N, ρ ^ k) := by linarith [h1]
    _ ≤ 1 + 2 * (ρ / (1 - ρ)) := by linarith [hgeo]
    _ = (1 + ρ) / (1 - ρ) := hfinal

end Hagi.Probability.BlockDependence
