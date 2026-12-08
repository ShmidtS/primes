/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Tactic

set_option linter.style.header false


/-!
# Произведения Кронекера сохраняют ортонормальность

Произведение Кронекера двух матриц, удовлетворяющих `A * Aᴴ = 1` и
`B * Bᴴ = 1`, снова удовлетворяет `(A ⊗ₖ B) * (A ⊗ₖ B)ᴴ = 1`
(`kronecker_mul_conjTranspose`), с аналогичными утверждениями для
столбцов (`conjTranspose_kronecker_mul`) и над `ℝ` с транспонированием
вместо эрмитова сопряжения
(`kronecker_mul_transpose`, `transpose_kronecker_mul`). k-кратные
произведения следуют по индукции.
-/

open scoped Matrix
open scoped Kronecker

namespace Hagi.Core

section Complex

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Кронекер унитарных унитарен** (комплексная версия):
если `A * Aᴴ = 1` and `B * Bᴴ = 1` then `(A ⊗ₖ B) * (A ⊗ₖ B)ᴴ = 1`. -/
theorem kronecker_mul_conjTranspose {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A * Aᴴ = 1) (hB : B * Bᴴ = 1) :
    (A ⊗ₖ B) * (A ⊗ₖ B)ᴴ = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA, hB,
    Matrix.one_kronecker_one]

/-- **Кронекер ортонормированных строк ортонормирован** (версия для
комплексных столбцов): если `Aᴴ * A = 1` and `Bᴴ * B = 1` then
`(A ⊗ₖ B)ᴴ * (A ⊗ₖ B) = 1`. -/
theorem conjTranspose_kronecker_mul {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA, hB,
    Matrix.one_kronecker_one]

end Complex

section Real

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Если `A * Aᵀ = 1` и `B * Bᵀ = 1` then
`(A ⊗ₖ B) * (A ⊗ₖ B)ᵀ = 1`. -/
theorem kronecker_mul_transpose {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A * Aᵀ = 1) (hB : B * Bᵀ = 1) :
    (A ⊗ₖ B) * (A ⊗ₖ B)ᵀ = 1 := by
  rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, hA, hB,
    Matrix.one_kronecker_one]

/-- **Кронекер ортонормированных столбцов ортонормирован** (вещественная
версия): если `Aᵀ * A = 1` and `Bᵀ * B = 1` then `(A ⊗ₖ B)ᵀ * (A ⊗ₖ B) = 1`. -/
theorem transpose_kronecker_mul {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) :
    (A ⊗ₖ B)ᵀ * (A ⊗ₖ B) = 1 := by
  rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, hA, hB,
    Matrix.one_kronecker_one]

end Real

end Hagi.Core

