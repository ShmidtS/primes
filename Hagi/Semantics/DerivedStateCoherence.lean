/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Hagi.Semantics.StateUnification
import Hagi.System.DerivedState
set_option linter.style.header false

/-!
Согласованность производного состояния роста из `Hagi.System.DerivedState`.
Абстрактный `GrowthState` не имеет инварианта weights/params (теорема
разрыва `growth_coherent_advance_iff`); производное состояние несёт
инвариант ПО ПОСТРОЕНИЮ: `weights := θ`, `params := θ`, поэтому с
координатной проекцией `f p := (p : Fin d → ℝ)` согласованность —
инвариант построения, а не заплатка из теоремы о починке.

Этот мост живёт в `Hagi/Semantics/`, потому что символ
`coherentGrowth` определён там; модуль уровня System не может его
импортировать.
-/

open InnerProductSpace

namespace Hagi.Semantics

open Hagi.System Hagi.System.DerivedState

variable {d : ℕ} {I : Type} [Fintype I]

/-- Каноническая проекция для производных состояний: координатный вид
вектора параметров. -/
noncomputable def derivedProj {d : ℕ} :
    (EuclideanSpace ℝ (Fin d)) → (Fin d → ℝ) :=
  fun p => (p : Fin d → ℝ)

/-- **Инвариант ПО ПОСТРОЕНИЮ**: производное состояние роста согласовано
с канонической координатной проекцией — `f params = weights`
выполняется, потому что оба — один и тот же вектор весов `θ`. Теорема
о починке не нужна; ср. `growth_coherent_advance_iff` (абстрактный разрыв). -/
theorem derived_coherent (ds : FixedDataset I d) (η : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    coherentGrowth (derivedGrowthState ds η θ) derivedProj := by
  simp [coherentGrowth, derivedProj, derivedGrowthState]

/-- Вычисленный канал переживает переход: после совместного шага
энергетическое поле производного состояния — это loss в сдвинутых весах
`θ − η • ∇` (ничего не измерено, ничего не устарело). -/
theorem derived_joint_energy_channel (ds : FixedDataset I d) (η : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    (Hagi.System.joint (derivedGrowthState ds η θ)).energy
      = energyOf ds (θ - η • gradOf ds θ) := by
  simp [Hagi.System.joint, derivedGrowthState, derivedEffects]

/-- Починка на производных состояниях ничего не делает: `repairGrowth`
чинит состояние (`growth_repair_fixes_coherent`). -/
theorem derived_repair_fixes (ds : FixedDataset I d) (η : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    repairGrowth (derivedGrowthState ds η θ) derivedProj
      = derivedGrowthState ds η θ :=
  growth_repair_fixes_coherent (derivedGrowthState ds η θ) derivedProj
    (derived_coherent ds η θ)

end Hagi.Semantics
