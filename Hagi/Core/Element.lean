/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Tactic



/-!
# Теория элементов: общая база + низкоранговые дельты экспертов

Переработанный лист — это форма синтеза `E₀ + A * B` (общая
база + низкоранговая невязка; `residualLeaf`).

* `residualLeaf_zero`, `residualLeaf_zero_apply` — при нулевых
    факторах невязки переработанный лист совпадает с базой.
* `delta_rank_le` — точная невязка `A * B` имеет ранг не выше
    `Fintype.card r`; `delta_exact_rank_bound` — если `A * B = ΔE`,
    то `ΔE.rank ≤ Fintype.card r`.
* `params_count` — арифметическое тождество, стоящее за бюджетом
    параметров `N + 1` листов с общей базой.

Теория L2-аппроксимации (Эккарт–Янг) формализована в слое External
(`External/Flywheel/MatrixNormRelations.lean`: `eckart_young_frobenius`,
`frobenius_error_truncatedSVD`); Core (слой 1) не может его импортировать
(LayerLint), поэтому здесь сертифицирована только точная представимость. -/

open scoped Matrix

namespace Hagi.Core

section Element

variable {V d r : Type*} [Fintype V] [Fintype d] [Fintype r]
  [DecidableEq V] [DecidableEq d] [DecidableEq r]

/-- Переработанный лист: общая база + низкоранговые дельты-невязки. -/
def residualLeaf (E₀ : Matrix V d ℝ) (A : Matrix V r ℝ)
    (B : Matrix r d ℝ) : Matrix V d ℝ := E₀ + A * B

omit [Fintype V] [Fintype d] [DecidableEq V] [DecidableEq d] [DecidableEq r] in
/-- При нулевых факторах невязки переработанный лист совпадает с базой:
`residualLeaf E₀ 0 0 = E₀`. -/
theorem residualLeaf_zero (E₀ : Matrix V d ℝ) :
    residualLeaf E₀ (0 : Matrix V r ℝ) (0 : Matrix r d ℝ) = E₀ := by
  rw [residualLeaf, Matrix.zero_mul, add_zero]

omit [Fintype V] [DecidableEq V] [DecidableEq d] [DecidableEq r] in
/-- Форма `residualLeaf_zero` на уровне действия: при нулевых факторах
невязки `residualLeaf E₀ 0 0 *ᵥ x = E₀ *ᵥ x`. -/
theorem residualLeaf_zero_apply (E₀ : Matrix V d ℝ) (x : d → ℝ) :
    residualLeaf E₀ (0 : Matrix V r ℝ) (0 : Matrix r d ℝ) *ᵥ x
      = E₀ *ᵥ x := by
  rw [residualLeaf_zero]

omit [Fintype V] [DecidableEq V] [DecidableEq d] [DecidableEq r] in
/-- Точная невязка `A * B` с внутренней размерностью `r` имеет ранг
не выше `Fintype.card r` (через `Matrix.rank_mul_le`). -/
theorem delta_rank_le (A : Matrix V r ℝ) (B : Matrix r d ℝ) :
    (A * B).rank ≤ Fintype.card r :=
  le_trans (Matrix.rank_mul_le A B)
    (le_trans (min_le_right A.rank B.rank)
      (Matrix.rank_le_card_height B))

omit [Fintype V] [DecidableEq V] [DecidableEq d] [DecidableEq r] in
/-- Если `A * B = ΔE`, то `ΔE.rank ≤ Fintype.card r` (контрапозиция:
дельта ранга `> card r` не имеет точной ранговой-r факторизации). -/
theorem delta_exact_rank_bound (ΔE : Matrix V d ℝ)
    (A : Matrix V r ℝ) (B : Matrix r d ℝ)
    (hrep : A * B = ΔE) :
    ΔE.rank ≤ Fintype.card r := by
  rw [← hrep]
  exact delta_rank_le A B

/-- Тождество бюджета параметров: полная стоимость `N + 1` листов,
каждый из которых несёт общую базу `V • d` и ранга-`r` невязку
`r • (V + d)`, раскладывается на стоимость одного листа плюс `N` копий. -/
theorem params_count (N V d r : ℕ) :
    (N + 1) * (V * d) + (N + 1) * (r * (V + d))
      = (V * d + r * (V + d)) + N * ((V * d) + (r * (V + d))) := by
  induction N with
  | zero => ring
  | succ n ih => nlinarith [ih]

end Element

end Hagi.Core

