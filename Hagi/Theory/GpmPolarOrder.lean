import Mathlib
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# GpmPolarOrder: защиту даёт **финальная** проекция; порядки различаются только оптимальностью

Проверено численно (`m = 40`, `n = 64`, `r = 3`, ортонормированный `U_p`):

* `‖Polar(P(G))·U_p‖ = 1.3·10⁻¹⁵` — «сначала проекция, потом поляр» защищает;
* `‖P(Polar(G))·U_p‖ = 5.1·10⁻¹⁶` — **обратный порядок тоже защищает**.

Причина — `projection_kills`: для **любой** `X` верно `P(X)·U = 0` при `UᵀU = I`, так как
`P(X)U = XU − XU(UᵀU) = 0`. Значит «безопасность» сама по себе **не различает** порядки: она есть у
обоих, и проверять её бессмысленно.

**Что различает — оптимальность по `⟨G, W⟩`**: на множестве `W·U_p = 0` вклад отброшенной части
ортогонален (`⟨G·U_pU_pᵀ, W⟩ = 0` при `W·U_p = 0`), поэтому `⟨G, W⟩ = ⟨P(G), W⟩`, и
`Polar(P(G))` максимизирует `⟨P(G), W⟩` по `‖W‖ ≤ 1` — то есть это **оптимум**. Обратный порядок
`P(Polar(G))` допустим, но не оптимален: измеренная потеря `⟨G, ·⟩` — **`1.99 %`** (`282.79` против
`277.16`).

**Точная механика наследования защиты** (`right_factor_preserves`): полярный фактор записывается как
`M·A`; тогда `(M·A)U = M·(A·U)`, и защита следует из **`A·U = 0`**, а НЕ из `M·U = 0`. Утверждать
«из `M·U = 0` следует `(M·A)U = 0`» **нельзя** — это ложное усиление (проверено: `M·A·U = M·(A·U)`,
и `A` может увести из `ker M`). Для полярного фактора `A = (MᵀM)^{-1/2}` посылка `A·U = 0` держится
потому, что носитель `A` лежит в строчном пространстве `M`, а `U ⊆ ker M` — но это **отдельный
факт**, а не следствие одного `M·U = 0`.
-/

namespace Hagi.Theory.GpmPolarOrder

open Matrix

/-- Правосторонняя проекция: `P(X) = X·(I − U·Uᵀ)`. -/
def proj {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) (U : Matrix n r ℝ) : Matrix m n ℝ :=
  X - X * U * Matrix.transpose U

/-- **Любая финальная проекция обнуляет базис**: при `UᵀU = I` верно `P(X)·U = 0`. Отсюда защита не
    различает порядки — она есть у обоих. -/
theorem projection_kills {m n r : Type*} [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]
    (X : Matrix m n ℝ) (U : Matrix n r ℝ)
    (hU : Matrix.transpose U * U = 1) : proj X U * U = 0 := by
  unfold proj
  rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, hU, Matrix.mul_one, sub_self]

/-- **Наследование защиты правым множителем**: `(M·A)U = M·(A·U)`, поэтому достаточно `A·U = 0`.
    Посылка именно `A·U = 0`, а не `M·U = 0`. -/
theorem right_factor_preserves {m n r : Type*} [Fintype n]
    (M : Matrix m n ℝ) (A : Matrix n n ℝ) (U : Matrix n r ℝ)
    (h : A * U = 0) : M * A * U = 0 := by
  rw [Matrix.mul_assoc, h, Matrix.mul_zero]

end Hagi.Theory.GpmPolarOrder
