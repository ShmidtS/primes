import Mathlib.Tactic

/-!
# Проективное чтение спинора: инвариантность к антиподу

HAGI v11.0: на `mod-2` линейное чтение `W·q` спинорной `SU(2)`-головы даёт `0.0%`
на длинных `L` (антипод `-q` даёт противоположный знак), а `SO(3)`-проективное
чтение `β·(W·q)²` даёт `100%`. Алгебраическая причина — квадратичная форма
не различает `q` и `−q` (двойное накрытие `SU(2) → SO(3)`).

Явная матрица вращения `R(q)` с тем же свойством `R(−q) = R(q)` —
`Hagi/Model/DoubleCoverSO3Readout.lean`.
-/

namespace Hagi.Model.SpinorAntipodeReadout

open scoped BigOperators

variable {n : Type} [Fintype n]

/-- Линейное чтение `⟪W_i, q⟫` анти-инвариантно к антиподу. -/
theorem linear_readout_anti (w q : n → ℝ) :
    w ⬝ᵥ (-(q : n → ℝ)) = -(w ⬝ᵥ q) := by
  simp [dotProduct, Finset.sum_neg_distrib]

/-- **Проективное чтение инвариантно к антиподу.** Квадратичная форма чтения
`(⟪w, q⟫)²` не различает `q` и `−q` — это алгебраическая причина, по которой
`SO(3)`-проективное чтение `β·(W·q)²` решает `mod-2` (где линейное чтение даёт `0%`
из-за антипода `-q`), HAGI v11.0. -/
theorem quadratic_readout_antipode_invariant (w q : n → ℝ) (β : ℝ) :
    β * (w ⬝ᵥ (-(q : n → ℝ))) ^ 2 = β * (w ⬝ᵥ q) ^ 2 := by
  rw [linear_readout_anti, neg_sq]

end Hagi.Model.SpinorAntipodeReadout
