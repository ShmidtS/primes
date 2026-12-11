/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Architecture.IsoFrobCascade
import Hagi.Budget.WeightedExpAlloc

set_option linter.style.header false

open scoped BigOperators

/-!
# Адаптер RankBudget: взвешенные каскадом чувствительности

With cascade-weighted sensitivities `c_j := isoFrobEnergy (J_{>j})
* hScale_j` (the isotropic-Frobenius calibration; `hScale` is
измеренная послойная шкала `‖h_j‖²`, вход уровня посылки)
аддитивная модель экспоненциального остатка из
`Hagi.Budget.RankBudget`/`WeightedExpAlloc` становится честной
специализацией для глубоких сетей: `weightedExpAllocation_isoFrob_optimal`
переносит оптимальность в замкнутой форме на взвешенные каскадом
коэффициенты стоимости. Гипотеза экспоненциального хвоста `(c_j, κ_j)`
из RankBudget остаётся входным предположением; выводятся только ВЕСА
ЧУВСТВИТЕЛЬНОСТИ (из `Hagi.Architecture.IsoFrobCascade`).
-/

namespace Hagi.Budget

variable {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]

open Hagi.Architecture (isoFrobEnergy isoCascadeEnergy)

/-- Взвешенная каскадом чувствительность:
`c_j := isoFrobEnergy (J_tail j) * hScale j`. -/
noncomputable def isoFrobSensitivity (Jtail : ι → Matrix (Fin d) (Fin d) ℝ)
    (hScale : ι → ℝ) (j : ι) : ℝ :=
  isoFrobEnergy (Jtail j) * hScale j

theorem isoFrobSensitivity_pos (Jtail : ι → Matrix (Fin d) (Fin d) ℝ)
    (hScale : ι → ℝ) (hd : 0 < d)
    (hJ : ∀ j, 0 < Hagi.Core.frobSq (Jtail j))
    (hs : ∀ j, 0 < hScale j) (j : ι) :
    0 < isoFrobSensitivity Jtail hScale j := by
  unfold isoFrobSensitivity isoFrobEnergy
  exact mul_pos (div_pos (hJ j) (Nat.cast_pos.mpr hd)) (hs j)

/-- Следствие адаптера: подстановка в механизмы RankBudget/
WeightedExpAlloc взвешенных каскадом чувствительностей
`c = isoFrobSensitivity` переносит оптимальность в замкнутой форме:
аддитивная модель СТАНОВИТСЯ честной специализацией для глубоких сетей. -/
theorem weightedExpAllocation_isoFrob_optimal
    (Jtail : ι → Matrix (Fin d) (Fin d) ℝ) (hScale : ι → ℝ)
    (κ w : ι → ℝ) (B : ℝ) (r : ι → ℝ)
    (hd : 0 < d) (hJ : ∀ j, 0 < Hagi.Core.frobSq (Jtail j))
    (hs : ∀ j, 0 < hScale j)
    (hκ : ∀ j, 0 < κ j) (hw : ∀ j, 0 < w j)
    (hbudget : ∑ j, w j * r j = B) :
    ∑ j, isoFrobSensitivity Jtail hScale j
        * Real.exp (-κ j * Hagi.Budget.weightedExpAllocation
            (isoFrobSensitivity Jtail hScale) κ w B j)
      ≤ ∑ j, isoFrobSensitivity Jtail hScale j
          * Real.exp (-κ j * r j) := by
  exact Hagi.Budget.weightedExpAllocation_optimal
    (isoFrobSensitivity Jtail hScale) κ w B r
    (fun j => isoFrobSensitivity_pos Jtail hScale hd hJ hs j)
    hκ hw hbudget


end Hagi.Budget
