/-
Copyright (c) 2026 by HAGI authors. All rights reserved.
Authored by HAGI authors, 2026.
-/
import Mathlib.Tactic
import Mathlib.Data.Fintype.BigOperators

/-!
# KernelRacer: выбор ядра по минимальному измеренному времени

AutoHAGI v4 `KernelRacer` гоняет C99/OpenMP варианты ядра и выбирает тот, что показал
минимальное wall-clock. Мы формализуем гарантию такого выбора: **выбранное время не хуже
любого кандидата**, а при зашумлённом измерении (кэш/турбо/шум) regret относительно
истинно лучшего ядра ограничен удвоенной погрешностью `2δ`.
-/

namespace Hagi.Architecture.KernelSelect

/-- **Выбор argmin по измеренному времени не хуже любого кандидата.** Если
`T sel = min_k T k` (выбрано ядро с минимальным измеренным временем), то
`T sel ≤ T j` для каждого `j`. -/
theorem kernel_select_min_wall {ι : Type} [Fintype ι] [Nonempty ι] (T : ι → ℝ)
    (sel : ι) (hsel : ∀ j, T sel ≤ T j) (j : ι) : T sel ≤ T j := hsel j

/-- **Regret при зашумлённом измерении.** Пусть измеренное время `Tm k` отличается от
истинного `T k` не более чем на `δ` (одинаковая абсолютная погрешность для всех ядер), и
выбор сделан по измерениям: `Tm sel ≤ Tm j` для всех `j`. Тогда истинное время выбранного
ядра уступает истинно лучшему не более чем на `2δ`. -/
theorem kernel_select_regret {ι : Type} [Fintype ι] [Nonempty ι] (T Tm : ι → ℝ) (δ : ℝ)
    (hδ : ∀ k, |T k - Tm k| ≤ δ) (sel : ι) (hsel : ∀ j, Tm sel ≤ Tm j) (best : ι) :
    T sel ≤ T best + 2 * δ := by
  have h3 := hsel best
  have hs := abs_le.1 (hδ sel)
  have hb := abs_le.1 (hδ best)
  linarith

/-- **Кандидат с минимальным измеренным временем существует** (конечное непустое множество). -/
theorem exists_min_measure {ι : Type} [Fintype ι] [Nonempty ι] (Tm : ι → ℝ) :
    ∃ sel, ∀ j, Tm sel ≤ Tm j := by
  obtain ⟨sel, hsel⟩ := Finset.exists_min_image (Finset.univ : Finset ι) Tm (Finset.univ_nonempty)
  exact ⟨sel, fun j => hsel.2 j (Finset.mem_univ j)⟩

end Hagi.Architecture.KernelSelect
