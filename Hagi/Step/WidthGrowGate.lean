/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib

/-!
# WidthGrowGate — правило приёма расширения ширины

Код `hagi/selfdev/unified.py::_maybe_widen`: расширение ширины (`grow_width_optimal`)
сохраняется, только если после него доля градиента вне защиты GPM (`rhoFree` из
`Hagi.Step.GPMFreeRatio`) строго выросла и достигла минимума; иначе полная реставрация
модели (`ROLLBACK`). Ниже правило разобрано точно и показано, что «пустых» принятий нет,
кроме одного пограничного случая.
-/

namespace Hagi.Step.WidthGrowGate

/-- **Правило приёма расширения ширины — точно как в коде.** `_maybe_widen`
(`unified.py`): расширение сохраняется, если `¬(ρ₁ < max(ρ₀ + ε, ρ_min))`, иначе откат.
Это равносильно конъюнкции `ρ₀ + ε ≤ ρ₁ ∧ ρ_min ≤ ρ₁`. -/
theorem widen_keep_iff (rho0 rho1 rmin eps : ℝ) :
    ¬ (rho1 < max (rho0 + eps) rmin) ↔ (rho0 + eps ≤ rho1 ∧ rmin ≤ rho1) := by
  rw [not_lt, max_le_iff]

/-- **Правило отката — дизъюнкция.** Расширение откатывается, если свободная доля не выросла
на `ε` **или** не достигла минимума. -/
theorem widen_rollback_iff (rho0 rho1 rmin eps : ℝ) :
    (rho1 < max (rho0 + eps) rmin) ↔ (rho1 < rho0 + eps ∨ rho1 < rmin) := by
  exact lt_max_iff

/-- **Принятое расширение строго увеличивает свободную долю** (при `ε > 0`): нет «пустых»
принятий, при которых насыщение защиты не снято. -/
theorem widen_keep_strict_increase (rho0 rho1 rmin eps : ℝ) (heps : 0 < eps)
    (hkeep : ¬ (rho1 < max (rho0 + eps) rmin)) : rho0 < rho1 := by
  have h := (widen_keep_iff rho0 rho1 rmin eps).1 hkeep
  linarith

/-- **Принятое расширение доводит свободную долю до минимума.** -/
theorem widen_keep_reaches_min (rho0 rho1 rmin eps : ℝ)
    (hkeep : ¬ (rho1 < max (rho0 + eps) rmin)) : rmin ≤ rho1 := by
  exact ((widen_keep_iff rho0 rho1 rmin eps).1 hkeep).2

/-- **Откат при отсутствии роста.** При `ε > 0` и `ρ₁ ≤ ρ₀` расширение откатывается,
каким бы ни был `ρ_min`: насыщение не снято — расширение бесполезно. При `ε = 0` в точке
`ρ₁ = ρ₀ ≥ ρ_min` откат НЕ происходит (расширение сохраняется без роста) — единственный
пограничный случай, где правило терпит «пустое» принятие. -/
theorem widen_rollback_of_no_increase (rho0 rho1 rmin eps : ℝ) (heps : 0 < eps)
    (hno : rho1 ≤ rho0) : rho1 < max (rho0 + eps) rmin := by
  rw [lt_max_iff]
  left
  linarith

theorem widen_keep_at_eq_eps_zero (rho rmin : ℝ) (hrmin : rmin ≤ rho) :
    ¬ (rho < max (rho + 0) rmin) := by
  rw [add_zero, not_lt, max_eq_left hrmin]

end Hagi.Step.WidthGrowGate
