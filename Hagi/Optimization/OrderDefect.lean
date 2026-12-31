/-
  `Hagi/Optimization/OrderDefect.lean` — единый тип дефекта «порядок проекции и сдвига».

  Все квадраты `GPM × X` (Polar, Quant, Weight Decay) имеют одну форму: есть проектор
  `P` (`P² = P`) и сдвиг `t`, и вопрос — совпадают ли два порядка: «сначала проекция,
  потом сдвиг» (`P x + t`) и «сначала сдвиг, потом проекция» (`P(x + t)`).

  Здесь общий интерфейс: `shiftDefect P t = P t − t`; разность двух порядков в точности
  равна дефекту `shift_order_diff`; порядки совпадают ⟺ `P t = t` (сдвиг лежит в образе
  проекции) `shift_order_no_defect_iff`; при идемпотентном `P` дефект лежит в `ker P`
  (`shiftDefect_ker`) — то есть утечка уходит ровно в незащищённое дополнение.
  Правильный порядок — «проекция последней» (`P(x + t)`): там дефект не появляется.
-/
import Mathlib.Tactic

open scoped BigOperators Matrix

namespace Hagi.Optimization.OrderDefect

variable {n : ℕ}

/-- Дефект перестановки «проекция и сдвиг»: `P(x + t)` против `P x + t`. -/
noncomputable def shiftDefect (P : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) : Fin n → ℝ :=
  P *ᵥ t - t

/-- **Разность двух порядков равна дефекту**: `P(x + t) − (P x + t) = P t − t`. -/
theorem shift_order_diff (P : Matrix (Fin n) (Fin n) ℝ) (x t : Fin n → ℝ) :
    P *ᵥ (x + t) - (P *ᵥ x + t) = shiftDefect P t := by
  rw [Matrix.mulVec_add]
  simp only [shiftDefect]
  abel

/-- **Порядки совпадают тогда и только тогда, когда сдвиг лежит в образе проекции.** -/
theorem shift_order_no_defect_iff (P : Matrix (Fin n) (Fin n) ℝ) (x t : Fin n → ℝ) :
    P *ᵥ (x + t) = P *ᵥ x + t ↔ P *ᵥ t = t := by
  constructor
  · intro h
    have := congrArg (fun z => z - (P *ᵥ x + t)) h
    rw [shift_order_diff] at this
    simpa only [shiftDefect, sub_self, sub_eq_zero] using this
  · intro h
    rw [Matrix.mulVec_add, h]

/-- **Дефект всегда лежит в `ker P`** (при идемпотентном проекторе `P² = P`): проекция его
    уничтожает, то есть «утечка» уходит ровно в незащищённое дополнение. -/
theorem shiftDefect_ker (P : Matrix (Fin n) (Fin n) ℝ) (hP : P * P = P) (t : Fin n → ℝ) :
    P *ᵥ shiftDefect P t = 0 := by
  simp only [shiftDefect, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hP, sub_self]

end Hagi.Optimization.OrderDefect
