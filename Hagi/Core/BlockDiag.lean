/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Tactic



/-!
# Блочно-диагональное слияние экспертов (эквивалентность шага 0)

Объединённый линейный слой `N` экспертов — это `Matrix.blockDiagonal' W`,
действующий на составленные в стопку состояния `stackStates x`.

* `blockDiagonal'_mulVec_apply` — поблочное действие
    `blockDiagonal' M` на составленный вектор (mulVec-парный результат к
    `Matrix.blockDiagonal'_mul` из Mathlib).
* `step0_equivalence` — в блоке `k` объединённый слой возвращает
    ровно выход эксперта `k` `(W k *ᵥ x k)`: на шаге 0 объединённая
    модель вычисляет ровно `N` независимых экспертов.
-/

namespace Hagi.Core

open Matrix

variable {o : Type*} [Fintype o] [DecidableEq o]

/-- В блоке `k` `blockDiagonal' M *ᵥ v` равно `M k`, применённой
к k-му срезу `v`; вне-диагональные блоки ничего не добавляют. -/
theorem blockDiagonal'_mulVec_apply {m' n' : o → Type*} [∀ i, Fintype (n' i)]
    {α : Type*} [CommSemiring α]
    (M : ∀ i, Matrix (m' i) (n' i) α) (v : (Σ i, n' i) → α) (k : o) (i : m' k) :
    (blockDiagonal' M *ᵥ v) ⟨k, i⟩ = (M k *ᵥ (fun j => v ⟨k, j⟩)) i := by
  simp only [Matrix.mulVec_apply_eq_sum, ← Finset.univ_sigma_univ, Finset.sum_sigma,
    Matrix.blockDiagonal'_apply]
  rw [Fintype.sum_eq_single k]
  · simp
  · intro j' hj'
    exact Finset.sum_eq_zero fun _ _ => by rw [dite_eq_right hj'.symm, zero_mul]

/-- Составить состояния экспертов `x : ∀ i, m' i → ℝ` в один вектор на
разъединённом объединении `Σ i, m' i` (широкая раскладка состояний объединённой модели). -/
def stackStates {m' : o → Type*} (x : ∀ i, m' i → ℝ) : (Σ i, m' i) → ℝ :=
  fun p => x p.1 p.2

/-- В блоке `k` объединённый линейный слой `blockDiagonal' W`,
применённый к составленным состояниям экспертов, возвращает ровно выход
эксперта `k` `(W k *ᵥ x k) i`. -/
theorem step0_equivalence {m' n' : o → Type*} [∀ i, Fintype (n' i)]
    (W : ∀ i, Matrix (m' i) (n' i) ℝ)
    (x : ∀ i, n' i → ℝ) (k : o) (i : m' k) :
    (blockDiagonal' W *ᵥ stackStates x) ⟨k, i⟩ = (W k *ᵥ x k) i :=
  blockDiagonal'_mulVec_apply W (stackStates x) k i


/-! ## Стоимость блочно-диагональной факторизации: `B` вперёд, `B²` в полярном шаге

Блок `(m/B)×(n/B)` на `B` блоков: прямой проход даёт `B·((m/B)(n/B)) = mn/B` (`forward_block`),
полярный фактор — `B·((m/B)²(n/B)) = m²n/B²` (`polar_block`), то есть отношение к полной стоимости
есть `1/B²` (`polar_ratio`). При `B = 2` это `2×` вперёд и `4×` на полярном шаге.

Понижение ранга `r = d/2` на матрице `d×d` **не даёт ничего** (`rank_half_no_saving`:
`2d·(d/2) = d²`), поэтому рычаг вычислений — разбиение, а не ранг (`docs/PRIORITY-FIXES.md` P2-178).
Спектр `W` есть объединение спектров блоков, поэтому `κ(W) = max_b κ(W⁽ᵇ⁾)`: обусловленность не
ухудшается, но и не улучшается — экономия идёт только по вычислениям.
-/

/-- **Прямой проход блочной матрицы**: `B` блоков по `(m/B)(n/B)` дают `mn/B`. -/
theorem forward_block {m n B : ℝ} (hB : B ≠ 0) :
    B * ((m / B) * (n / B)) = m * n / B := by
  field_simp

/-- **Полярный шаг блочной матрицы**: `B` блоков по `(m/B)²(n/B)` дают `m²n/B²`. -/
theorem polar_block {m n B : ℝ} (hB : B ≠ 0) :
    B * ((m / B) ^ 2 * (n / B)) = m ^ 2 * n / B ^ 2 := by
  field_simp

/-- **Отношение стоимости полярного шага к полной есть `1/B²`** — экономия `B²`. -/
theorem polar_ratio {m n B : ℝ} (hm : m ≠ 0) (hn : n ≠ 0) (hB : B ≠ 0) :
    (m ^ 2 * n / B ^ 2) / (m ^ 2 * n) = 1 / B ^ 2 := by
  have h : m ^ 2 * n ≠ 0 := mul_ne_zero (pow_ne_zero 2 hm) hn
  field_simp

/-- **Понижение ранга `r = d/2` на `d×d` не экономит ничего**: `2d·(d/2) = d²`. -/
theorem rank_half_no_saving {d : ℝ} (hd : d ≠ 0) : 2 * d * (d / 2) = d ^ 2 := by
  field_simp

end Hagi.Core

