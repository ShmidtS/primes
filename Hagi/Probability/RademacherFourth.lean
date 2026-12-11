/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Tactic
import Hagi.Probability.RademacherSecond

set_option linter.style.header false

/-!
# Четвёртый момент Радемахера

Произведение четырёх знаков координат — характер знака суммы этих четырёх
координат, поэтому его сумма знаков равна числу векторов знаков, когда эта
сумма обращается в нуль, и нулю иначе. Вместе со вторым моментом это
ограничивает дисперсию квадратичной формы Радемахера.
-/

open scoped BigOperators
open Hagi.Core

namespace Hagi.Probability

/-- Вектор-индикатор координаты. -/
def evec (a : Fin k) : Fin k → ZMod 2 := fun m => if m = a then 1 else 0

theorem sum_evec_apply (a b c₁ d : Fin k) (m : Fin k) :
    (evec a + evec b + evec c₁ + evec d) m =
      (if m = a then (1 : ZMod 2) else 0) + (if m = b then (1 : ZMod 2) else 0) +
        (if m = c₁ then (1 : ZMod 2) else 0) + (if m = d then (1 : ZMod 2) else 0) := rfl

/-- Произведение четырёх знаков координат — характер знака суммы. -/
theorem sgnc_four (c : Fin k → ZMod 2) (a b c₁ d : Fin k) :
    sgnc c a * sgnc c b * sgnc c c₁ * sgnc c d = (chi2 (c a + c b + c c₁ + c d) : ℝ) := by
  simp only [sgnc]
  simp only [← Int.cast_mul, chi2_mul]

theorem dot_evec_sum (c : Fin k → ZMod 2) (a b c₁ d : Fin k) :
    ∑ m, (evec a + evec b + evec c₁ + evec d) m * c m = c a + c b + c c₁ + c d := by
  simp only [sum_evec_apply]
  simp only [add_mul, Finset.sum_add_distrib]
  simp

/-- **Четвёртый момент Радемахера.** Сумма знаков произведения четырёх знаков
координат равна `2^k`, когда четыре координаты дают в сумме нуль в `ZMod 2`, иначе `0`. -/
theorem sum_sgnc_four (a b c₁ d : Fin k) :
    ∑ c : Fin k → ZMod 2, sgnc c a * sgnc c b * sgnc c c₁ * sgnc c d =
      if evec a + evec b + evec c₁ + evec d = 0 then (2 : ℝ) ^ k else 0 := by
  by_cases hw : evec a + evec b + evec c₁ + evec d = 0
  · simp only [hw, ite_eq_left]
    have h1 : ∀ c : Fin k → ZMod 2, c a + c b + c c₁ + c d = 0 := by
      intro c
      have := dot_evec_sum c a b c₁ d
      rw [← this, hw]; simp
    simp_rw [sgnc_four, h1]
    simp [chi2_zero, Fintype.card_fun]
  · simp only [ite_eq_right hw]
    simp only [sgnc_four]
    have h0 := sum_chi2_eq_zero (k := k) hw
    simp_rw [← dot_evec_sum (k := k)]
    rw [← Int.cast_zero, ← Int.cast_sum]
    exact_mod_cast h0


/-- Локальная форма: поточечная сумма значений двух одинаковых индикаторов нулевая. -/
theorem evec_add_self (a : Fin k) : evec a + evec a = 0 := by
  apply funext
  intro m
  have h0 : (2 : ZMod 2) = 0 := by decide
  simp only [Pi.add_apply, evec, ← two_mul]
  split <;> simp [h0]

/-- Сумма двух индикаторов в `ZMod 2` нулевая тогда и только тогда, когда индексы
совпадают. -/
theorem evec_two_eq_zero_iff (a b : Fin k) : evec a + evec b = 0 ↔ a = b := by
  constructor
  · intro h
    by_contra hab
    have hm := congrFun h a
    simp only [Pi.zero_apply, Pi.add_apply, evec, ite_eq_left, ite_eq_right hab] at hm
    exact absurd hm (by simpa)
  · rintro rfl
    exact evec_add_self a

/-- Четыре индикатора в сумме дают нуль тогда и только тогда, когда индексы
образуют две пары. -/
theorem evec_four_eq_zero_iff (a b c₁ d : Fin k) :
    evec a + evec b + evec c₁ + evec d = 0 ↔ (a = b ∧ c₁ = d) ∨ (a = c₁ ∧ b = d) ∨ (a = d ∧ b = c₁) := by
  have step : ∀ x y z w : Fin k, x = y → evec x + evec y + evec z + evec w = evec z + evec w := by
    intro x y z w hxy
    subst hxy
    rw [add_assoc, evec_add_self, zero_add]
  constructor
  · intro h
    by_cases hab : a = b
    · rw [step a b c₁ d hab] at h
      exact Or.inl ⟨hab, (evec_two_eq_zero_iff c₁ d).mp h⟩
    · by_cases hac : a = c₁
      · have hp : evec a + evec b + evec c₁ + evec d = evec a + evec c₁ + evec b + evec d := by ring
        rw [hp, step a c₁ b d hac] at h
        exact Or.inr (Or.inl ⟨hac, (evec_two_eq_zero_iff b d).mp h⟩)
      · by_cases had : a = d
        · have hp : evec a + evec b + evec c₁ + evec d = evec a + evec d + evec b + evec c₁ := by ring
          rw [hp, step a d b c₁ had] at h
          exact Or.inr (Or.inr ⟨had, (evec_two_eq_zero_iff b c₁).mp h⟩)
        · exfalso
          have hm : (1 : ZMod 2) = 0 := by
            have hc := congrFun h a
            simpa only [Pi.zero_apply, Pi.add_apply, evec, ite_eq_left, ite_eq_right hab, ite_eq_right hac,
              ite_eq_right had, add_zero, add_zero] using hc
          exact absurd hm (by simp)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [step a a c₁ c₁ rfl]; exact evec_add_self c₁
    · have hp : evec a + evec b + evec a + evec b = evec a + evec a + evec b + evec b := by ring
      rw [hp, step a a b b rfl]; exact evec_add_self b
    · have hp : evec a + evec b + evec b + evec a = evec a + evec a + evec b + evec b := by ring
      rw [hp, step a a b b rfl]; exact evec_add_self b


/-- **Четвёртый момент в форме пар.** Усреднённое по знакам произведение четырёх
координатных знаков равно единице ровно когда индексы разбиваются на две пары
равных, и нулю иначе. -/
theorem avg_sgnc_four (a b c₁ d : Fin k) (hk : k ≠ 0) :
    (∑ c : Fin k → ZMod 2, sgnc c a * sgnc c b * sgnc c c₁ * sgnc c d) / (2 : ℝ) ^ k =
      if (a = b ∧ c₁ = d) ∨ (a = c₁ ∧ b = d) ∨ (a = d ∧ b = c₁) then 1 else 0 := by
  rw [sum_sgnc_four]
  by_cases h : evec a + evec b + evec c₁ + evec d = 0
  · have hp : (a = b ∧ c₁ = d) ∨ (a = c₁ ∧ b = d) ∨ (a = d ∧ b = c₁) :=
      (evec_four_eq_zero_iff a b c₁ d).mp h
    rw [if_pos h, if_pos hp, div_self (show (2 : ℝ) ^ k ≠ 0 by positivity)]
  · have hp : ¬ ((a = b ∧ c₁ = d) ∨ (a = c₁ ∧ b = d) ∨ (a = d ∧ b = c₁)) := fun hp => h ((evec_four_eq_zero_iff a b c₁ d).mpr hp)
    rw [if_neg h, if_neg hp, zero_div]

end Hagi.Probability
