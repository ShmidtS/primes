/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib
import Hagi.Core.Hadamard

/-!
# HadamardRotateInvariant — поворот Адамара без обратного поворота весов

Отчёт hagi_opt (fwht_rows_c, deploy_compressed_in_ram): при квантовании линейного слоя
`Y = X·W` строки `Wᵀ` поворачиваются вдоль входной оси ортогональной матрицей `H`
(Сильвестр), а вход поворачивается тем же `H`: `(X·H)·(Wᵀ·H)ᵀ = X·W`, поэтому обратный
поворот квантованных весов не нужен — ошибка квантования видна только через максимум
(когерентность `‖·‖∞²/‖·‖F²`), норма Фробениуса инвариантна (`frob_sq_inv`).
Замер отчёта: 5.36× сжатие RAM при +0.0317 нат/байт OOS CE; здесь формализовано ядро
(орбитальная инвариантность), числа не воспроизводимы (нет /var/hagi_opt).
-/

open Matrix
namespace Hagi.Contracts.HadamardRotateInvariant

/-- Поворот строк `Wᵀ` вдоль входной оси ортогональной `H`: `(X·H)·(Wᵀ·H)ᵀ = X·W`,
   обратный поворот весов не нужен (отчёт hagi_opt, fwht_rows_c). -/
theorem rotate_mul_transpose (m n k : ℕ) (X : Matrix (Fin m) (Fin k) ℝ) (W : Matrix (Fin k) (Fin n) ℝ)
    (H : Matrix (Fin k) (Fin k) ℝ) (hH : H * Hᵀ = 1) :
    (X * H) * (Wᵀ * H)ᵀ = X * W := by
  have h1 : (Wᵀ * H)ᵀ = Hᵀ * W := by rw [transpose_mul, transpose_transpose]
  rw [h1]
  calc X * H * (Hᵀ * W) = X * (H * (Hᵀ * W)) := Matrix.mul_assoc _ _ _
    _ = X * ((H * Hᵀ) * W) := by simp only [Matrix.mul_assoc, ← Matrix.mul_assoc H Hᵀ W, hH, Matrix.one_mul]
    _ = X * W := by rw [hH, Matrix.one_mul]

/-- Сумма квадратов весов инвариантна при повороте вдоль входной оси. -/
theorem frob_sq_inv (n k : ℕ) (W : Matrix (Fin k) (Fin n) ℝ) (H : Matrix (Fin k) (Fin k) ℝ)
    (hH : H * Hᵀ = 1) : ∑ i, ∑ j, (Wᵀ * H) i j ^ 2 = ∑ i, ∑ j, W i j ^ 2 := by
  classical
  have key : (Wᵀ * H) * (Wᵀ * H)ᵀ = Wᵀ * W := by
    have h1 : (Wᵀ * H)ᵀ = Hᵀ * W := by rw [transpose_mul, transpose_transpose]
    rw [h1]
    calc Wᵀ * H * (Hᵀ * W) = Wᵀ * (H * (Hᵀ * W)) := Matrix.mul_assoc _ _ _
      _ = Wᵀ * ((H * Hᵀ) * W) := by simp only [Matrix.mul_assoc, ← Matrix.mul_assoc H Hᵀ W, hH, Matrix.one_mul]
      _ = Wᵀ * W := by rw [hH, Matrix.one_mul]
  have hdiag : ∀ i, ((Wᵀ * H) * (Wᵀ * H)ᵀ) i i = ∑ j, (Wᵀ * H) i j ^ 2 := by
    intro i; simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]
  have hdiag' : ∀ i, (Wᵀ * W) i i = ∑ j, W j i ^ 2 := by
    intro i; simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]
  calc ∑ i, ∑ j, (Wᵀ * H) i j ^ 2
      = ∑ i, ((Wᵀ * H) * (Wᵀ * H)ᵀ) i i := by simp only [hdiag]
    _ = ∑ i, (Wᵀ * W) i i := by rw [key]
    _ = ∑ i, ∑ j, W j i ^ 2 := by simp only [hdiag']
    _ = ∑ j, ∑ i, W j i ^ 2 := Finset.sum_comm

variable {m n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Общий случай: индекс входной оси — любой конечный тип (Сильвестер индексирован `Fin k → ZMod 2`). -/
theorem rotate_mul_transpose_gen (X : Matrix (Fin m) κ ℝ) (W : Matrix κ (Fin n) ℝ)
    (H : Matrix κ κ ℝ) (hH : H * Hᵀ = 1) : (X * H) * (Wᵀ * H)ᵀ = X * W := by
  have h1 : (Wᵀ * H)ᵀ = Hᵀ * W := by rw [transpose_mul, transpose_transpose]
  rw [h1, Matrix.mul_assoc X H (Hᵀ * W), ← Matrix.mul_assoc H Hᵀ W, hH, Matrix.one_mul]

/-- Сильвестер (`hadamardOrthonormal`) ортогонален — поворот вдоль входной оси `2^k`
сохраняет слой точно, обратный поворот квантованных весов не нужен. -/
theorem hadamard_rotate_mul_transpose (X : Matrix (Fin m) (Fin k → ZMod 2) ℝ)
    (W : Matrix (Fin k → ZMod 2) (Fin n) ℝ) :
    (X * Hagi.Core.hadamardOrthonormal k) * (Wᵀ * Hagi.Core.hadamardOrthonormal k)ᵀ = X * W :=
  rotate_mul_transpose_gen X W _ (Hagi.Core.hadamardOrthonormal_mul_transpose (k := k))
end Hagi.Contracts.HadamardRotateInvariant
