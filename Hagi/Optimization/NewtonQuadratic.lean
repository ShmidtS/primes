/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic

/-!
# NewtonQuadratic — точность одного шага Ньютона на квадратичной цели

Для выпуклой квадратичной цели `f x = ½ xᵀAx − bᵀx` с обратимой `A` ньютоновский шаг
`x − A⁻¹ (A x − b)` из любого старта даёт стационарную точку `A⁻¹ b` за **один** шаг.
Это формальная опора измеренного факта для `_fiber_joint_newton` (HAGI_v2,
`optimal_lm.py:1848`): при корректном гессиане (см. `Hagi.Model.SoftmaxPerturb.
cov_split_two_positions`) одна-две итерации Ньютона дают разрыв ≤ 10⁻¹⁰ nat с эталонным
минимумом, тогда как L-BFGS тратит ~10× больше проходов по данным. Градиентный спуск
на той же цели аннулирует ошибку лишь геометрически, со скоростью `κ`-зависящей.
-/

open Matrix

namespace Hagi.Optimization.NewtonQuadratic

/-- **Один шаг Ньютона точен на квадратичной цели.** Для `f x = ½ xᵀAx − bᵀx` с обратимой `A`
градиент в точке `x` равен `A x − b`; ньютоновский шаг `x − A⁻¹ (A x − b)` из любого
старта `x` даёт `A⁻¹ b` — стационарную точку (при симметричной положительно
определённой `A` — единственный минимум). Градиентный спуск на той же цели
аннулирует ошибку лишь геометрически, со скоростью, зависящей от числа
обусловленности: при `κ = 100` — сотни шагов (числа: Ньютон — ошибка 0.0 за 1 шаг;
GD с `η = 2/(1+κ)` — 500 шагов до 10⁻¹²). -/
theorem newton_quadratic_one_step {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : IsUnit A.det) (b x : n → ℝ) :
    (fun i => x i - A⁻¹.mulVec (A.mulVec x - b) i) = A⁻¹.mulVec b := by
  have h1 : A⁻¹.mulVec (A.mulVec x - b) = A⁻¹.mulVec (A.mulVec x) - A⁻¹.mulVec b := by
    rw [Matrix.mulVec_sub]
  rw [h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h, Matrix.one_mulVec]
  funext i
  simp

end Hagi.Optimization.NewtonQuadratic
