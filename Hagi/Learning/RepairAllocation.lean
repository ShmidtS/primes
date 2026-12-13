/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE file.
Authors: HAGI_v2 formalization team
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Распределение бюджета ремонта забывания

При экспоненциальном убывании забывания (`c_i·e^{−n_i/τ}` после `n_i` байтов
ремонта домена `i`) минимум по минимаксу остаточного вреда даёт
водоналивание в логарифмах, а не правило `n_i ∝ √c_i`.
Доказана нижняя граница минимакса (`repair_minimax_lower`); замкнутая форма
оптимального распределения и существование `r*` — внешние следствия.
-/

open Finset

namespace Hagi.Learning.RepairAllocation

/-- **Один домен:** если остаточный вред `c·e^{−n/τ}` не выше `r`, то
`n ≥ τ·max(0, ln c − ln r)`. -/
theorem repair_one_domain (n c τ r : ℝ) (hτ : 0 < τ) (hr : 0 < r) (hc : 0 < c) (hn : 0 ≤ n)
    (h : c * Real.exp (-(n / τ)) ≤ r) : τ * max 0 (Real.log c - Real.log r) ≤ n := by
  rcases le_or_gt (Real.log r) (Real.log c) with hle | hlt
  · have hm : max 0 (Real.log c - Real.log r) = Real.log c - Real.log r :=
      max_eq_right (sub_nonneg.2 hle)
    rw [hm]
    have hpos : 0 < r / c := div_pos hr hc
    have h1 : Real.exp (-(n / τ)) ≤ r / c := (le_div_iff₀' hc).2 h
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    rw [Real.log_div (ne_of_gt hr) (ne_of_gt hc)] at h2
    have h3 : τ * -(n / τ) ≤ τ * (Real.log r - Real.log c) := mul_le_mul_of_nonneg_left h2 hτ.le
    have h4 : τ * -(n / τ) = -n := by field_simp
    rw [h4] at h3
    linarith
  · have hm : max 0 (Real.log c - Real.log r) = 0 := max_eq_left (sub_nonpos.2 hlt.le)
    rw [hm, mul_zero]; exact hn

/-- **Нижняя граница минимакса при экспоненциальном убывании забывания.** Если после
`n_i` байтов ремонта остаточный вред домена `i` равен `c_i·e^{−n_i/τ}` и все остаточные
вреды не выше `r`, то `τ·Σ max(0, ln c_i − ln r) ≤ Σ n_i`. Контрапозиция: при бюджете
`Σ n_i ≤ N` и `N < τ·Σ max(0, ln c_i − ln r)` хотя бы один домен остаётся с вредом больше `r`.
Следствие (внешнее): минимаксное распределение — водоналивание в логарифмах,
`n_i = τ·(ln c_i − ln r*)₊`; правило `n_i ∝ √c_i` из этой модели не следует. -/
theorem repair_minimax_lower {ι : Type*} [Fintype ι] (n c : ι → ℝ) (τ r : ℝ)
    (hτ : 0 < τ) (hr : 0 < r) (hc : ∀ i, 0 < c i) (hn : ∀ i, 0 ≤ n i)
    (h : ∀ i, c i * Real.exp (-(n i / τ)) ≤ r) :
    τ * ∑ i, max 0 (Real.log (c i) - Real.log r) ≤ ∑ i, n i := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) (f := fun i => τ * max 0 (Real.log (c i) - Real.log r))
    (g := fun i => n i) (fun i _ => repair_one_domain (n i) (c i) τ r hτ hr (hc i) (hn i) (h i))
  rw [← Finset.mul_sum] at hsum
  exact hsum

end Hagi.Learning.RepairAllocation
