/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Tactic

set_option linter.style.header false


/-!
# Эквивалентность шага 0: слияние микшером и голова конкатенации

* `head_prerotation` — если `Q * Qᵀ = 1`, заранее повёрнутая голова
    `W * Qᵀ` воспроизводит логиты исходной головы на смешанном
    потоке: `(W * Qᵀ) *ᵥ (Q *ᵥ x) = W *ᵥ x`.
* `blockCols_mulVec_sum` — голова с конкатенацией столбцов, применённая
    к составленным в стопку состояниям экспертов, даёт сумму
    индивидуальных вкладов экспертов.
* `mulVec_dotProduct_mulVec` — ортонормированный микшер сохраняет
    скалярное произведение: `(Q *ᵥ x) ⬝ᵥ (Q *ᵥ y) = x ⬝ᵥ y`.
-/

open scoped Matrix

namespace Hagi.Core

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Предварительный поворот головы.** Для ортонормированного микшера `Q`
(строки ортонормированы: `Q * Qᵀ = 1`, что для квадратной `Q` даёт и
`Qᵀ * Q = 1`) заранее повёрнутая голова `W' = W * Qᵀ` точно
воспроизводит логиты исходной головы на смешанном потоке:
`(W * Qᵀ) *ᵥ (Q *ᵥ x) = W *ᵥ x`. -/
theorem head_prerotation (Q : Matrix n n ℝ) (hQ : Q * Qᵀ = 1)
    {o : Type*} (W : Matrix o n ℝ) (x : n → ℝ) :
    (W * Qᵀ) *ᵥ (Q *ᵥ x) = W *ᵥ x := by
  have hQ' : Qᵀ * Q = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq n n ℝ rfl).mp hQ
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hQ', Matrix.mul_one]

/-- Конкатенация столбцов двух проекций головы: читает блок `inl`
матрицей `W₁`, а блок `inr` — матрицей `W₂`. -/
def blockCols {o : Type*} [Fintype o] {m₁ m₂ : Type*} [Fintype m₁]
    [Fintype m₂] (W₁ : Matrix o m₁ ℝ) (W₂ : Matrix o m₂ ℝ) :
    Matrix o (m₁ ⊕ m₂) ℝ :=
  fun j p => p.elim (W₁ j) (W₂ j)

/-- Голова с конкатенацией столбцов, применённая к составленному вектору,
даёт сумму индивидуальных вкладов двух блоков. -/
theorem blockCols_mulVec_sum {o : Type*} [Fintype o] {m₁ m₂ : Type*}
    [Fintype m₁] [Fintype m₂] (W₁ : Matrix o m₁ ℝ) (W₂ : Matrix o m₂ ℝ)
    (v : m₁ ⊕ m₂ → ℝ) :
    blockCols W₁ W₂ *ᵥ v
      = W₁ *ᵥ (fun a => v (Sum.inl a)) + W₂ *ᵥ (fun b => v (Sum.inr b)) := by
  ext j
  simp [Matrix.mulVec, dotProduct, blockCols, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]

/-- Ортонормированный микшер сохраняет скалярное произведение:
`(Q *ᵥ x) ⬝ᵥ (Q *ᵥ y) = x ⬝ᵥ y`. -/
theorem mulVec_dotProduct_mulVec (Q : Matrix n n ℝ) (hQ : Q * Qᵀ = 1)
    (x y : n → ℝ) :
    (Q *ᵥ x) ⬝ᵥ (Q *ᵥ y) = x ⬝ᵥ y := by
  have hQ' : Qᵀ * Q = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq n n ℝ rfl).mp hQ
  rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hQ',
    Matrix.one_mulVec, dotProduct_comm]

end Hagi.Core

