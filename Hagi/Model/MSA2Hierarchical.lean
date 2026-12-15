/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic

/-!
# MSA2Hierarchical — стоимость индексатора MSA2: плоский скан против иерархии

В MSA2 (MiniMax-M4) attention читает `k` блоков ширины `w` из `N` токенов, но
**индексатор** сканирует все `N / w` сжатых ключа, чтобы эти `k` блоков выбрать.
Стоимость индексатора на слой пропорциональна числу ключей `H_I · d_I · (N / w)`,
а Main Branch — `H_q · d_h · k`. При фиксированном `k` отношение растёт **линейно по N**
(`indexer_to_main_flat`): «скрытая квадратичная бомба» — не в attention, а в индексаторе.
Двухуровневая иерархия (`HNet2`): `N / (w · r₂)` суперключей + `s · r₂` листовых ключей;
при `r₂² · s ≤ N / w` не дороже плоского скана, а отношение к Main падает как `1 / r₂`.
-/

namespace Hagi.Model.MSA2Hierarchical

/-- Плоский индексатор: число сканируемых ключей (ℝ, чтобы избежать делений в ℕ). -/
noncomputable def flatKeys (N w : ℝ) : ℝ := N / w

/-- Иерархический индексатор: суперключи + листовые ключи отобранных суперблоков. -/
noncomputable def hierKeys (N w r₂ s : ℝ) : ℝ := N / (w * r₂) + s * r₂

/-- Main Branch: `k` отобранных блоков. -/
noncomputable def mainKeys (k : ℝ) : ℝ := k

/-- Стоимость (FLOP-подобная): `heads · dim · keys`. -/
noncomputable def idxCost (h d keys : ℝ) : ℝ := h * d * keys

/-- **Плоский индексатор против Main Branch**: отношение = `(H_I d_I / H_q d_h) · (N/w)/k`
— линейный рост по `N` при фиксированном `k`. -/
theorem indexer_to_main_flat (N w k dI dH hI hq : ℝ)
    (hw : 0 < w) (hk : 0 < k) (hdI : 0 < dI) (hdH : 0 < dH) (hhI : 0 < hI) (hhq : 0 < hq)
    (hN : 0 < N) :
    idxCost hI dI (flatKeys N w) / idxCost hq dH (mainKeys k) =
      (hI * dI / (hq * dH)) * ((N / w) / k) := by
  unfold idxCost flatKeys mainKeys
  field_simp

/-- Плоский индексатор ≥ Main Branch при `H_q d_h k ≤ H_I d_I N / w`. -/
theorem indexer_ge_main_flat (N w k dI dH hI hq : ℝ)
    (h : hq * dH * k ≤ hI * dI * (N / w)) :
    idxCost hq dH (mainKeys k) ≤ idxCost hI dI (flatKeys N w) := by
  unfold idxCost flatKeys mainKeys; exact h

/-- **Иерархия не дороже плоского скана** при `r₂ ≥ 2` и `r₂² · s ≤ N / w`. -/
theorem hier_indexer_le_flat (N w r₂ s : ℝ) (hN : 0 < N) (hw : 0 < w) (hr₂ : 2 ≤ r₂)
    (h : r₂ ^ 2 * s ≤ N / w) : hierKeys N w r₂ s ≤ flatKeys N w := by
  unfold hierKeys flatKeys
  have hdiv : N / (w * r₂) = (N / w) / r₂ := by field_simp
  rw [hdiv]
  have hmul : s * r₂ * r₂ = r₂ ^ 2 * s := by ring
  have hs : s * r₂ ≤ (N / w) / r₂ := (le_div_iff₀ (by linarith)).2 (by rw [hmul]; exact h)
  have hh : (N / w) / r₂ ≤ (N / w) / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have : 0 ≤ N / w := by positivity
    nlinarith
  linarith

/-- **Иерархия строго дешевле**, если `r₂ ≥ 2`, `s > 0` и `r₂² · s < N / w`. -/
theorem hier_indexer_lt_flat (N w r₂ s : ℝ) (hN : 0 < N) (hw : 0 < w) (hr₂ : 2 ≤ r₂) (_hs : 0 < s)
    (h : r₂ ^ 2 * s < N / w) : hierKeys N w r₂ s < flatKeys N w := by
  unfold hierKeys flatKeys
  have hdiv : N / (w * r₂) = (N / w) / r₂ := by field_simp
  rw [hdiv]
  have hN : 0 < N / w := by positivity
  have hmul : s * r₂ * r₂ = r₂ ^ 2 * s := by ring
  have hs' : s * r₂ < (N / w) / r₂ := (lt_div_iff₀ (by linarith)).2 (by rw [hmul]; exact h)
  have hh : (N / w) / r₂ ≤ (N / w) / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have : 0 ≤ N / w := by positivity
    nlinarith
  linarith

end Hagi.Model.MSA2Hierarchical
