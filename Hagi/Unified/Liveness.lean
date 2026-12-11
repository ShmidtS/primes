/-
Copyright (c) 2025 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/
import Hagi.Ensemble.GapLaw
import Hagi.Step.JointPreserve
set_option linter.style.header false

/-!
# Liveness — существование полезного действия

* `liveness_merge`: отсутствие консенсуса влечёт `0 < twoGap p d`
  (контрапозиция `twoGap_zero_iff`).
* `liveness_data_axis`: при доминировании инъекции
  `xi < inj` и `D (t+1) ≥ rho * D t + inj − xi` имеем
  `0 < D T` для каждого `T ≠ 0`.
* `liveness_two_axis`: оба вывода вместе; заморозка
  требует консенсуса и `inj ≤ xi`.
-/

open Real Finset

namespace Hagi.Unified

/-- Если отклонения `d` не все равны общей
константе (нет консенсуса), то `0 < twoGap p d` по
контрапозиции `twoGap_zero_iff`. -/
theorem liveness_merge {k : Type} [Fintype k] [Nonempty k]
    (p d : k → ℝ) (hp : ∀ u, 0 < p u) (hsum : ∑ u, p u = 1)
    (hdis : ¬ ∃ c : ℝ, ∀ u, d u = c) :
    0 < twoGap p d := by
  by_contra h
  push Not at h
  have hz : twoGap p d = 0 := le_antisymm h (twoGap_nonneg hp hsum)
  obtain ⟨c, hc⟩ := (twoGap_zero_iff hp hsum).mp hz
  exact hdis ⟨c, hc⟩

/-- Если `0 < rho`, `0 ≤ inj`, `0 ≤ xi`, `xi < inj`, `0 ≤ D 0`,
и `D (t+1) ≥ rho * D t + inj − xi` для всех `t`, то
`0 < D T` для каждого `T ≠ 0`. -/
theorem liveness_data_axis (D : ℕ → ℝ) (rho inj xi : ℝ)
    (hrho : 0 < rho) (hinj : 0 ≤ inj) (hxi : 0 ≤ xi)
    (hinjgt : xi < inj) (hD0 : 0 ≤ D 0)
    (hstep : ∀ t, D (t+1) ≥ rho * D t + inj - xi) (T : ℕ) (hT : T ≠ 0) :
    0 < D T := by
  have hf := diversity_floor_fresh D rho inj xi hrho hinj hxi hinjgt hD0 hstep T
  have hfloorpos := diversity_floor_strict_pos D rho inj xi hrho.le hinj hxi hinjgt
    hstep T hT
  linarith

/-- Объединяет `liveness_merge` и `liveness_data_axis`: при
отсутствии консенсуса и доминировании инъекции верны `0 < twoGap p d`
и `0 < D T` (для `T ≠ 0`). -/
theorem liveness_two_axis {k : Type} [Fintype k] [Nonempty k]
    (p d : k → ℝ) (hp : ∀ u, 0 < p u) (hsum : ∑ u, p u = 1)
    (hcons : ¬ ∃ c : ℝ, ∀ u, d u = c)
    (D : ℕ → ℝ) (rho inj xi : ℝ)
    (hrho : 0 < rho) (hinj : 0 ≤ inj) (hxi : 0 ≤ xi)
    (hinjgt : xi < inj) (hD0 : 0 ≤ D 0)
    (hstep : ∀ t, D (t+1) ≥ rho * D t + inj - xi) (T : ℕ) (hT : T ≠ 0) :
    0 < twoGap p d ∧ 0 < D T :=
  ⟨liveness_merge p d hp hsum hcons,
    liveness_data_axis D rho inj xi hrho hinj hxi hinjgt hD0 hstep T hT⟩

end Hagi.Unified

