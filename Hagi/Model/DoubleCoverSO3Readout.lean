import Mathlib.Tactic

/-!
# Двойное накрытие `SU(2) → SO(3)`: чтение спинора матрицей вращения

HAGI v13.0: спинорная рекуррентная память `q_t = q_tok · q_{t−1}` (16–32 байта) с
линейным чтением `W·q` ломает гомоморфизм на `S₃`, `S₄`, `A₅` (`r³ = −1 ∈ SU(2)` при
`r³ = +1 ∈ SO(3)`: на `S₄` `L=64` даёт `4.5%`, на `A₅` `2.5%`). Замена **только чтения** на
`φ(q) = vec(R(q)) ∈ ℝ⁹` даёт `100%` на `L = 8..64` для всех четырёх групп (`loss = 0`),
без добавления байтов состояния.

Алгебраическая причина — `R(−q) = R(q)`: матрица вращения квадратична по компонентам
кватерниона и не различает антиподы (ядро двойного накрытия `{±1}`). Линейное чтение
анти-инвариантно (см. `Hagi/Model/SpinorAntipodeReadout.lean`). Численные результаты
v13.0 (углы, `100%`, точность `0.1°`) не формализуются.
-/

namespace Hagi.Model.DoubleCoverSO3Readout

open scoped Matrix

/-- Матрица вращения `R(q)` для кватерниона `q = w + xi + yj + zk` (явная формула). -/
noncomputable def rotM (w x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match (i, j) with
    | (0, 0) => 1 - 2 * (y * y + z * z)
    | (0, 1) => 2 * (x * y - z * w)
    | (0, 2) => 2 * (x * z + y * w)
    | (1, 0) => 2 * (x * y + z * w)
    | (1, 1) => 1 - 2 * (x * x + z * z)
    | (1, 2) => 2 * (y * z - x * w)
    | (2, 0) => 2 * (x * z - y * w)
    | (2, 1) => 2 * (y * z + x * w)
    | (_, _) => 1 - 2 * (x * x + y * y)

/-- **Антипод-инвариантность `SO(3)`-чтения.** `R(−q) = R(q)`: квадратичная матрица
вращения не различает `q` и `−q` (двойное накрытие `SU(2) → SO(3)`), тогда как линейное
чтение `W·q` меняет знак. -/
theorem rotM_antipode (w x y z : ℝ) : rotM (-w) (-x) (-y) (-z) = rotM w x y z := by
  unfold rotM
  funext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply] <;> ring

/-- Умножение кватернионов (Гамильтон). -/
noncomputable def qmul (w₁ x₁ y₁ z₁ w₂ x₂ y₂ z₂ : ℝ) :
    ℝ × ℝ × ℝ × ℝ :=
  (w₁*w₂ - x₁*x₂ - y₁*y₂ - z₁*z₂,
   w₁*x₂ + x₁*w₂ + y₁*z₂ - z₁*y₂,
   w₁*y₂ - x₁*z₂ + y₁*w₂ + z₁*x₂,
   w₁*z₂ + x₁*y₂ - y₁*x₂ + z₁*w₂)

/-- **Гомоморфизм `SU(2) → SO(3)`**: `R(q₁ q₂) = R(q₁) · R(q₂)`. -/
theorem rotM_mul (w₁ x₁ y₁ z₁ w₂ x₂ y₂ z₂ : ℝ)
    (h1 : w₁ ^ 2 + x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2 = 1)
    (h2 : w₂ ^ 2 + x₂ ^ 2 + y₂ ^ 2 + z₂ ^ 2 = 1) :
    rotM (qmul w₁ x₁ y₁ z₁ w₂ x₂ y₂ z₂).1
         (qmul w₁ x₁ y₁ z₁ w₂ x₂ y₂ z₂).2.1
         (qmul w₁ x₁ y₁ z₁ w₂ x₂ y₂ z₂).2.2.1
         (qmul w₁ x₁ y₁ z₁ w₂ x₂ y₂ z₂).2.2.2
      = rotM w₁ x₁ y₁ z₁ * rotM w₂ x₂ y₂ z₂ := by
  unfold rotM qmul
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply]
  · linear_combination (-2 * (y₂ ^ 2 + z₂ ^ 2)) * h1 + (-2 * (y₁ ^ 2 + z₁ ^ 2)) * h2
  · linear_combination (2 * (-w₂ * z₂ + x₂ * y₂)) * h1 + (2 * (-w₁ * z₁ + x₁ * y₁)) * h2
  · linear_combination (2 * (w₂ * y₂ + x₂ * z₂)) * h1 + (2 * (w₁ * y₁ + x₁ * z₁)) * h2
  · linear_combination (2 * (w₂ * z₂ + x₂ * y₂)) * h1 + (2 * (w₁ * z₁ + x₁ * y₁)) * h2
  · linear_combination (-2 * (x₂ ^ 2 + z₂ ^ 2)) * h1 + (-2 * (x₁ ^ 2 + z₁ ^ 2)) * h2
  · linear_combination (-2 * (w₂ * x₂ - y₂ * z₂)) * h1 + (-2 * (w₁ * x₁ - y₁ * z₁)) * h2
  · linear_combination (2 * (-w₂ * y₂ + x₂ * z₂)) * h1 + (2 * (-w₁ * y₁ + x₁ * z₁)) * h2
  · linear_combination (2 * (w₂ * x₂ + y₂ * z₂)) * h1 + (2 * (w₁ * x₁ + y₁ * z₁)) * h2
  · linear_combination (-2 * (x₂ ^ 2 + y₂ ^ 2)) * h1 + (-2 * (x₁ ^ 2 + y₁ ^ 2)) * h2
/-- Единичный кватернион читается единичной матрицей. -/
theorem rotM_one : rotM 1 0 0 0 = 1 := by
  unfold rotM
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply]

/-- `-1` читается единичной матрицей (антипод-ядро `{±1}`). -/
theorem rotM_neg_one : rotM (-1) 0 0 0 = 1 := by
  have := rotM_antipode 1 0 0 0
  simpa [rotM_one] using this


end Hagi.Model.DoubleCoverSO3Readout
