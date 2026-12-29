import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# MatrixRankMul: одна общая оценка ранга произведения вместо четырёх повторов

Факт `rank(A·B) ≤ card r` встречался в проекте **четыре раза** независимо:
`Core/Element.delta_rank_le`, `Architecture/LiveDelta.block_rank_le`,
`Contracts/GradientBottleneck.factor_update_rank_le`,
`Contracts/GradientBottleneckIdentification.lowRank_step_rank` — с разными типами (`ℝ`/`ℂ`),
формами (транспонирование, сопряжение) и порядком аргументов, поэтому `DUPLINT`/`STMDUP` их не
ловили, хотя доказательство одно и то же: `le_trans rank_mul_le_left/right rank_le_card_width`.

Здесь общая форма над любым `CommSemiring` с `StrongRankCondition` (покрывает `ℝ` и `ℂ`);
все четыре прежних доказательства сводятся к ней одним `le_trans`.
Правило [Rule of Three](omc-software-laws#rule-of-three): четвёртый повтор — сигнал к выносу.

`rank_mul_le_card_left` — единственная форма: оценка через левый множитель. Второй вариант (через
`min` и правый множитель) имел бы **тот же тип**, поэтому не добавлялся (`StatementDupCheck`).
-/

namespace Hagi.Math.Foundations.MatrixRankMul

open Matrix

variable {m n o R : Type*} [Fintype n] [Finite o]
variable [CommSemiring R] [StrongRankCondition R]

/-- **`rank(A·B) ≤ card` по среднему индексу** (через левый множитель): фактор-произведение не
    поднимает ранг выше числа столбцов `A`. -/
theorem rank_mul_le_card_left {m : Type*} (A : Matrix m n R) (B : Matrix n o R) :
    (A * B).rank ≤ Fintype.card n :=
  le_trans (rank_mul_le_left A B) (rank_le_card_width A)

end Hagi.Math.Foundations.MatrixRankMul
