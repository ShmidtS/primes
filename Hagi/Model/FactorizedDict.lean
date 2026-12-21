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

/-- Суммарное отклонение аддитивной модели `a c + b m` от `c XOR m` на `{0,1}²`
не меньше `2`: знакочередующаяся сумма равна `2`, а по треугольнику она не превосходит
суммы модулей. -/
theorem xor_deviation_sum {A : Type} (a b : A → ℝ) (z o : A) :
    2 ≤ |a z + b z| + |a z + b o - 1| + |a o + b z - 1| + |a o + b o| := by
  have hkey : (a z + b z) - (a z + b o) - (a o + b z) + (a o + b o) = 0 := by ring
  have hsum : (a z + b z) - (a z + b o - 1) - (a o + b z - 1) + (a o + b o) = 2 := by
    have : (a z + b z) - (a z + b o - 1) - (a o + b z - 1) + (a o + b o)
        = ((a z + b z) - (a z + b o) - (a o + b z) + (a o + b o)) + 2 := by ring
    rw [this, hkey]; ring
  have e1 : a z + b z - (a z + b o - 1) = (a z + b z) - (a z + b o - 1) := rfl
  have hA : |a z + b z - (a z + b o - 1)| ≤ |a z + b z| + |a z + b o - 1| := abs_sub _ _
  have hB : |a o + b o - (a o + b z - 1)| ≤ |a o + b o| + |a o + b z - 1| := abs_sub _ _
  have hC : |(a z + b z - (a z + b o - 1)) + (a o + b o - (a o + b z - 1))|
      ≤ |a z + b z - (a z + b o - 1)| + |a o + b o - (a o + b z - 1)| := abs_add_le _ _
  have hD : (a z + b z - (a z + b o - 1)) + (a o + b o - (a o + b z - 1))
      = (a z + b z) - (a z + b o - 1) - (a o + b z - 1) + (a o + b o) := by ring
  rw [hD, hsum] at hC
  simp only [abs_of_pos (by norm_num : (0:ℝ) < 2)] at hC
  linarith

/-- **Неразделимость XOR.** Любая аддитивная модель `a c + b m` ошибается на `c XOR m`
хотя бы в одной из четырёх точек не меньше, чем на `1/2`. -/
theorem xor_not_additive {A : Type} (a b : A → ℝ) (z o : A) :
    1 / 2 ≤ max (max (|a z + b z|) (|a z + b o - 1|))
          (max (|a o + b z - 1|) (|a o + b o|)) := by
  by_contra hcon
  rw [not_le] at hcon
  simp only [max_lt_iff] at hcon
  obtain ⟨h1, h2⟩ := hcon
  obtain ⟨h1, h3⟩ := h1
  obtain ⟨h2, h4⟩ := h2
  have h := xor_deviation_sum a b z o
  linarith

end Hagi.Model.FactorizedDict
