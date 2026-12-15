/-
Copyright (c) 2026 HAGI project. All rights reserved.
-/
import Mathlib.Tactic

/-!
# Знак-тест для A/B флагов: сколько пар «флаг лучше» достаточно

При нулевом эффекте каждое парное сравнение «A лучше B» независимо с вероятностью `1/2`.
«Все n в одну сторону» случайно происходит с вероятностью `2·(1/2)^n` (`sign_test_levels`):
1/4 при n = 3, 1/16 при n = 5, 1/32 при n = 6. Уровень 0.05 достигается только при n ≥ 6.
-/

namespace Hagi.Probability.SignTest

/-- «Все сравнения в пользу A» — единственный исход. -/
theorem all_true_singleton (n : ℕ) :
    (Finset.univ.filter fun f : Fin n → Bool => ∀ i, f i = true) = {fun _ => true} := by
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h; funext i; exact h i
  · intro h i; rw [h]

/-- Вероятность «все `n` в пользу A» равна `2^(−n) = (1/2)^n`. -/
theorem all_better_prob (n : ℕ) :
    ((Finset.univ.filter fun f : Fin n → Bool => ∀ i, f i = true).card : ℝ) / 2 ^ n
      = (1 / 2) ^ n := by
  rw [all_true_singleton, Finset.card_singleton]
  induction n with
  | zero => norm_num
  | succ m ih =>
      rw [pow_succ, pow_succ, ← ih]
      field_simp

/-- **Знак-тест, уровни для конкретных `n`:** «все в одну сторону» случается при
нулевом эффекте с вероятностью `1/4` при `n = 3`, `1/16` при `n = 5`, `1/32` при
`n = 6`. -/
theorem sign_test_levels :
    (2:ℝ) * (1 / 2) ^ 3 = 1 / 4 ∧ (2:ℝ) * (1 / 2) ^ 5 = 1 / 16
      ∧ (2:ℝ) * (1 / 2) ^ 6 = 1 / 32 := by
  constructor <;> norm_num

end Hagi.Probability.SignTest
