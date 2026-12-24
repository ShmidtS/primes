/-
Copyright (c) 2025 FLYWHEEL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandar Markovski
-/
import Hagi.External.Flywheel.FrobeniusNorm

/-!
# Общая нижняя граница Эккарта–Юнга по Фробениусу

Для любой цели `B` ранга не выше `k` ошибка по Фробениусу относительно `A` не меньше
квадрата хвоста сингулярных значений `A`:

`∑ i, (truncatedSingularValues_tail A k i)^2 ≤ ‖A - B‖^2`.

Это парная НИЖНЯЯ граница для утверждения оптимальности `eckart_young_frobenius`:
поскольку ошибка самого усечённого SVD — в точности хвостовая сумма
(`frobenius_error_truncatedSVD`), оптимальность `truncatedSVD` равносильна тому,
что эта нижняя граница хвостовой суммы выполняется для каждого приближения ранга `k`.

## Литература

[1] Eckart, C. & Young, G. (1936). The approximation of one matrix by
    another of lower rank. Psychometrika 1(3), 211–218.

-/

open Matrix
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder


namespace Hagi.External.Flywheel.Matrix.FrobeniusNorm

attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Общая нижняя граница Эккарта–Юнга (в форме хвостовой суммы): любая матрица `B`
с `B.rank ≤ k` оставляет ошибку по Фробениусу не меньше квадрата хвоста
сингулярных значений `A`. Полностью закрывает пробел ранга один
из `truncatedSVD_rank1_identity`. -/
theorem eckart_young_lower_bound (A : Matrix n n ℂ) (k : ℕ)
    (B : Matrix n n ℂ) (hB : B.rank ≤ k) :
    ∑ i, (Matrix.SVD.truncatedSingularValues_tail A k i)^2 ≤ ‖A - B‖^2 := by
  have h_opt := eckart_young_frobenius A k B hB
  have h_err := frobenius_error_truncatedSVD A k
  calc ∑ i, (Matrix.SVD.truncatedSingularValues_tail A k i)^2
      = ‖A - Matrix.SVD.truncatedSVD A k‖^2 := h_err.symm
    _ ≤ ‖A - B‖^2 := by
      nlinarith [h_opt, norm_nonneg (A - B),
        norm_nonneg (A - Matrix.SVD.truncatedSVD A k)]

end Hagi.External.Flywheel.Matrix.FrobeniusNorm
