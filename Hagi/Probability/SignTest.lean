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

/-! ## Двусторонний знаковый тест: ничья и порог для 48 пар

Турнир оптимизаторов HAGI v8.0 (48 парных блоков): `NorMuon` vs `MUON2` — `24/48`
побед; `NorMuon` vs `AdamW` — `47/48`, vs `MuonPE3` — `38/48`. При справедливой монете
двусторонний p-value при `k ≤ n/2` победах равен `min 1 (2·Σ_{j≤k} C(n,j)/2^n)`.

* `tie_48_24`: `k = 24` из `48` даёт `p = 1` — свидетельство в пользу различия
  отсутствует полностью (статистическая ничья).
* `need_32_of_48`: уровень `0.05` достигается при `k ≤ 16`, то есть нужно не менее
  `32` побед из `48`; `38/48` и `47/48` значимы, `24/48` — нет.
-/

/-- Двусторонний p-value знакового теста при `k ≤ n/2` победах из `n` (справедливая монета). -/
noncomputable def signTestP (n k : ℕ) : ℝ :=
  min 1 (2 * (∑ j ∈ Finset.range (k + 1), (Nat.choose n j : ℝ)) / 2 ^ n)

theorem tie_48_24 : signTestP 48 24 = 1 := by
  unfold signTestP
  norm_num [Finset.sum_range_succ, Nat.choose]

theorem need_32_of_48 : signTestP 48 16 ≤ 0.05 ∧ 0.05 < signTestP 48 17 := by
  constructor
  · unfold signTestP
    have h : (2 * (∑ j ∈ Finset.range 17, (Nat.choose 48 j : ℝ)) / 2 ^ 48 : ℝ) ≤ 1 := by
      norm_num [Finset.sum_range_succ, Nat.choose]
    rw [min_eq_right h]
    norm_num [Finset.sum_range_succ, Nat.choose]
  · unfold signTestP
    have h : (2 * (∑ j ∈ Finset.range 18, (Nat.choose 48 j : ℝ)) / 2 ^ 48 : ℝ) ≤ 1 := by
      norm_num [Finset.sum_range_succ, Nat.choose]
    rw [min_eq_right h]
    norm_num [Finset.sum_range_succ, Nat.choose]

end Hagi.Probability.SignTest
