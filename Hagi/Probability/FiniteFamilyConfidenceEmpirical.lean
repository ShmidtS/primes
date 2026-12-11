/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic

/-!
# Листок эмпирического среднего

Единственное определение только на Mathlib — `empiricalMean`, которое
используют части, связанные с батчевым спуском. Вынесено из
`Hagi.Probability.FiniteFamilyConfidence`, чтобы путь импорта спуска
не платил за весь стек доверительных оценок; пространство имён
здесь продолжается, поэтому полное имя не меняется.
-/

set_option relaxedAutoImplicit false

open Finset Real

namespace Hagi.Probability.FiniteFamilyConfidence

variable {V : Type} [Fintype V]

/-- Эмпирический loss — среднее по координатам — на одном произведении выборок. -/
noncomputable def empiricalMean {n : ℕ} (X : Fin n → V → ℝ)
    (ω : Fin n → V) : ℝ :=
  (∑ i, X i (ω i)) / (n : ℝ)

end Hagi.Probability.FiniteFamilyConfidence
