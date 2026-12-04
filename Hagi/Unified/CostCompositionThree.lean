/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Hagi.Unified.CostComposition
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# CostCompositionThree — три механизма экономии: произведение и лог-аддитивность

`CostComposition`: MoD (k/n) × SWA ((2w+1)/n). Третий фактор — GQA/MLA: общие KV-головы
дают стоимость кэша `n_kv/n_h`. Итоговая относительная стоимость `R = (k/n)·((2w+1)/n)·(n_kv/n_h)`,
а в логарифмической шкале экономии **складываются**:
`ln(1/R) = ln(n/k) + ln(n/(2w+1)) + ln(n_h/n_kv)`.
Порядок применения механизмов не влияет на итог (коммутативность произведения).
-/

namespace Hagi.Unified.CostCompositionThree

/-- Полная относительная стоимость: MoD × SWA × GQA. -/
noncomputable def ratio (n k w nh nkv : ℕ) : ℝ :=
  (k:ℝ) / n * ((2 * w + 1:ℝ) / n) * ((nkv:ℝ) / nh)

theorem ratio_comm (n k w nh nkv : ℕ) :
    (k:ℝ) / n * ((2 * w + 1:ℝ) / n) * ((nkv:ℝ) / nh)
      = (nkv:ℝ) / nh * ((k:ℝ) / n) * ((2 * w + 1:ℝ) / n) := by ring

/-- **Лог-аддитивность экономии**: `ln(1/R) = Σ ln(факторов экономии)`. -/
theorem log_savings_add (n k w nh nkv : ℕ) (hn : 0 < n) (hk : 0 < k) (hw : 0 < 2 * w + 1)
    (hnh : 0 < nh) (hnkv : 0 < nkv) :
    Real.log (1 / ratio n k w nh nkv)
      = Real.log (n / k) + Real.log (n / (2 * w + 1)) + Real.log (nh / nkv) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hw' : (0:ℝ) < 2 * w + 1 := by exact_mod_cast hw
  have hnh' : (0:ℝ) < nh := by exact_mod_cast hnh
  have hnkv' : (0:ℝ) < nkv := by exact_mod_cast hnkv
  have hp1 : 0 < (k:ℝ) / n := div_pos hk' hn'
  have hp2 : 0 < (2 * w + 1:ℝ) / n := div_pos hw' hn'
  have hp3 : 0 < (nkv:ℝ) / nh := div_pos hnkv' hnh'
  have hpos : 0 < ratio n k w nh nkv := by unfold ratio; positivity
  unfold ratio at hpos ⊢
  rw [Real.log_div (by norm_num) hpos.ne', Real.log_one, zero_sub,
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_div hk'.ne' hn'.ne', Real.log_div hw'.ne' hn'.ne', Real.log_div hnkv'.ne' hnh'.ne',
    Real.log_div hn'.ne' hk'.ne', Real.log_div hn'.ne' hw'.ne', Real.log_div hnh'.ne' hnkv'.ne']
  ring

/-- Три механизма строго дешевле dense, если каждый фактор < 1. -/
theorem ratio_lt_one (n k w nh nkv : ℕ) (hn : 0 < n) (hk : k < n) (hw : 2 * w + 1 < n)
    (hnh : 0 < nh) (hnkv : nkv < nh) : ratio n k w nh nkv < 1 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hk0 : (0:ℝ) ≤ k := by exact_mod_cast (Nat.zero_le k)
  have hk' : (k:ℝ) < n := by exact_mod_cast hk
  have hw' : (2 * w + 1:ℝ) < n := by exact_mod_cast hw
  have hw0 : (0:ℝ) < 2 * w + 1 := by positivity
  have hnh' : (0:ℝ) < nh := by exact_mod_cast hnh
  have hnkv0 : (0:ℝ) ≤ nkv := by exact_mod_cast (Nat.zero_le nkv)
  have hnkv' : (nkv:ℝ) < nh := by exact_mod_cast hnkv
  unfold ratio
  have h1 : (k:ℝ) / n < 1 := (div_lt_one hn').mpr hk'
  have h2 : (2 * w + 1:ℝ) / n < 1 := (div_lt_one hn').mpr hw'
  have h3 : (nkv:ℝ) / nh < 1 := (div_lt_one hnh').mpr hnkv'
  have hp1 : 0 ≤ (k:ℝ) / n := div_nonneg hk0 hn'.le
  have hp2 : 0 < (2 * w + 1:ℝ) / n := div_pos hw0 hn'
  have hp3 : 0 ≤ (nkv:ℝ) / nh := div_nonneg hnkv0 hnh'.le
  have h12 : (k:ℝ) / n * ((2 * w + 1:ℝ) / n) < 1 := by
    have : (k:ℝ) / n * ((2 * w + 1:ℝ) / n) < 1 * ((2 * w + 1:ℝ) / n) := mul_lt_mul_of_pos_right h1 hp2
    nlinarith [this]

  by_cases hz : (nkv:ℝ) / nh = 0
  · simp [hz]
  · have hp3' : 0 < (nkv:ℝ) / nh := lt_of_le_of_ne hp3 (Ne.symm hz)
    have : (k:ℝ) / n * ((2 * w + 1:ℝ) / n) * ((nkv:ℝ) / nh) < 1 * ((nkv:ℝ) / nh) :=
      mul_lt_mul_of_pos_right h12 hp3'
    nlinarith

end Hagi.Unified.CostCompositionThree
