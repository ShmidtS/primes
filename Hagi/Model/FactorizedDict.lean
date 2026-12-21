/-
FactorizedDict: параметрическая оптимальность факторизованного словаря.

Словарь `V` токенов с эмбеддингом размерности `d` как таблица стоит `V·d` параметров.
Факторизация `V = V₁·…·V_m` с аддитивным `e_v = Σ_j E_j[c_j]` стоит `d·Σ V_j`.
При фиксированном `V` сумма множителей минимальна, когда они равны (AM-GM);
для `m = 2` это сбалансированная точка `(√V, √V)` — та же арифметика, что у
сбалансированной дуги `(√2, √2)` в ATG-анализе. Условия применимости (иерархия
должна быть реальной — контр-тест на перемешанных ID даёт `+0.7 bpb`) — вне этой
теории; здесь только счёт параметров.
-/
import Mathlib

open scoped BigOperators

namespace Hagi.Model.FactorizedDict

/-- Факторизованный словарь: при фиксированном произведении множителей `Π V_j = V`
сумма `Σ V_j` (а значит и число параметров `d·Σ V_j`) минимальна, когда все
`V_j` равны — это AM-GM. Для двух множителей (`V₁·V₂ = V`) минимум в `V₁ = V₂ = √V`. -/
theorem factorized_dict_two_balanced (V a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a * b = V) :
    2 * Real.sqrt V ≤ a + b := by
  have hV : 0 < V := by rw [← h]; exact mul_pos ha hb
  have hs : Real.sqrt V = Real.sqrt (a * b) := by rw [h]
  rw [hs, Real.sqrt_mul (le_of_lt ha)]
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b), Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]

end Hagi.Model.FactorizedDict
