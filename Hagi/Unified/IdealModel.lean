/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic

/-!
# IdealModel — оси бюджета и доминирование

«Идеальная модель при бюджете» формулируется как недоминируемость по осям
(качество, риск, байты; в `IdealModel4` — ещё FLOPs). Здесь только определения:
`Axes`, `Dominates`, `Pareto`. Раньше здесь стояли три леммы и `GuaranteeClass`,
которые лишь повторяли определение `Pareto` в посылке; они удалены — содержательное
утверждение о существовании Парето-точки доказано один раз, в
`IdealModel4.designopt_rank_is_pareto4`.
-/

namespace Hagi.Unified.IdealModel

variable {S : Type*}

/-- Три оси бюджета: целевая функция, затраченный риск, байты экспорта. -/
structure Axes (S : Type*) where
  obj : S → ℝ
  risk : S → ℝ
  bytes : S → ℝ

/-- `Q` доминирует `P`: не хуже по всем осям и строго лучше хотя бы по одной. -/
def Dominates (ax : Axes S) (P Q : S) : Prop :=
  ax.obj Q ≤ ax.obj P ∧ ax.risk Q ≤ ax.risk P ∧ ax.bytes Q ≤ ax.bytes P
    ∧ (ax.obj Q < ax.obj P ∨ ax.risk Q < ax.risk P ∨ ax.bytes Q < ax.bytes P)

/-- Парето-точка относительно осей: никто не доминирует. -/
def Pareto (ax : Axes S) (P : S) : Prop := ∀ Q : S, ¬ Dominates ax P Q

end Hagi.Unified.IdealModel
