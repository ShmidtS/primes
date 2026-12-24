/-
Copyright (c) 2025 FLYWHEEL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandar Markovski
-/
import Hagi.External.Flywheel.FrobeniusNorm

/-!
# Строгая лемма о ранге для матриц со знаковым шаблоном и диагональным преобладанием

Вещественная квадратная матрица с отрицательной диагональю, неотрицательными
внедиагональными элементами и СТРОГО отрицательными строчными суммами действует
инъективно: ядро `Matrix.mulVecLin` тривиально. Доказательство — аргумент максимума |x|,
самодостаточный; леммы Гершгорина в Mathlib (`Matrix.det_ne_zero_of_sum_row_lt_diag`)
требуют строгого преобладания по норме и не покрывают эту форму со знаками
и нестрогой внедиагональю.

ПОЧЕМУ СТРОГИЕ СТРОЧНЫЕ СУММЫ: при слабых суммах (`≤ 0`) утверждение ЛОЖНО.
Лапласиан графа (`example` в конце файла) имеет отрицательную диагональ,
неотрицательную внедиагональ и нулевые строчные суммы, но убивает
постоянный вектор; слабая/неприводимая версия не утверждается.

-/

open Matrix
open scoped BigOperators


namespace Hagi.External.Flywheel.NegDiagRank

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- Аргумент максимума |x|: строгие строчные суммы делают ядро `M` тривиальным. -/
theorem neg_diag_pos_off_diag_kernel_trivial (M : Matrix n n ℝ)
    (hd : ∀ i, M i i < 0) (ho : ∀ i j, i ≠ j → 0 ≤ M i j)
    (hr : ∀ i, ∑ j, M i j < 0) :
    ∀ x : n → ℝ, M *ᵥ x = 0 → x = 0 := by
  intro x hx
  classical
  -- argmax of |x|
  obtain ⟨i, _, himax⟩ := Finset.exists_max_image (Finset.univ) (fun j => |x j|)
    Finset.univ_nonempty
  -- внедиагональные элементы строки i неотрицательны
  have hoe : ∀ j ∈ Finset.univ.erase i, 0 ≤ M i j := by
    intro j hj
    exact ho i j (Ne.symm (fun h => (Finset.mem_erase.mp hj).1 h))
  -- row equation
  have hrow : ∑ j, M i j * x j = 0 := by
    have := congrFun hx i
    simpa [Matrix.mulVec, dotProduct] using this
  have hsum_erase : ∑ j ∈ Finset.univ.erase i, M i j = ∑ j, M i j - M i i := by
    have := Finset.add_sum_erase Finset.univ (fun j => M i j) (Finset.mem_univ i)
    linarith [this]
  have hsum_erase' : ∑ j ∈ Finset.univ.erase i, M i j * x j = -M i i * x i := by
    have := Finset.add_sum_erase Finset.univ (fun j => M i j * x j) (Finset.mem_univ i)
    linarith [this, hrow]
  -- внедиагональная строчная сумма строго меньше |M i i|
  have hS : ∑ j ∈ Finset.univ.erase i, M i j < -M i i := by
    rw [hsum_erase]; linarith [hr i]
  -- triangle chain: |M i i| * |x i| ≤ |x i| * S
  have hchain : (-M i i) * |x i| ≤ |x i| * ∑ j ∈ Finset.univ.erase i, M i j := by
    have h_abs_diag : |M i i * x i| = (-M i i) * |x i| := by
      rw [abs_mul, abs_of_neg (hd i)]
    have h_tri : |∑ j ∈ Finset.univ.erase i, M i j * x j| ≤
        ∑ j ∈ Finset.univ.erase i, M i j * |x j| := by
      calc |∑ j ∈ Finset.univ.erase i, M i j * x j| ≤
          ∑ j ∈ Finset.univ.erase i, |M i j * x j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.univ.erase i, M i j * |x j| :=
            Finset.sum_congr rfl fun j hj => by
              rw [abs_mul, abs_of_nonneg (hoe j hj)]
    have h_max : ∑ j ∈ Finset.univ.erase i, M i j * |x j| ≤
        |x i| * ∑ j ∈ Finset.univ.erase i, M i j := by
      have hle : ∀ j ∈ Finset.univ.erase i, M i j * |x j| ≤ |x i| * M i j := by
        intro j hj
        rw [mul_comm (|x i|) (M i j)]
        exact mul_le_mul_of_nonneg_left (himax j (Finset.mem_univ j)) (hoe j hj)
      calc ∑ j ∈ Finset.univ.erase i, M i j * |x j| ≤
          ∑ j ∈ Finset.univ.erase i, |x i| * M i j :=
            Finset.sum_le_sum hle
        _ = |x i| * ∑ j ∈ Finset.univ.erase i, M i j := by rw [Finset.mul_sum]
    calc (-M i i) * |x i| = |M i i * x i| := h_abs_diag.symm
      _ = |∑ j ∈ Finset.univ.erase i, M i j * x j| := by
            rw [hsum_erase', neg_mul, abs_neg]
      _ ≤ ∑ j ∈ Finset.univ.erase i, M i j * |x j| := h_tri
      _ ≤ |x i| * ∑ j ∈ Finset.univ.erase i, M i j := h_max
  -- conclude |x i| = 0, hence x = 0
  rcases eq_or_lt_of_le (abs_nonneg (x i)) with h0 | hpos
  · funext j
    have hj := himax j (Finset.mem_univ j)
    have hle : |x j| ≤ 0 := by linarith [hj, h0, abs_nonneg (x j)]
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  · exfalso
    have hstrict : |x i| * ∑ j ∈ Finset.univ.erase i, M i j < |x i| * (-M i i) :=
      mul_lt_mul_of_pos_left hS hpos
    have hlt := lt_of_le_of_lt hchain hstrict
    have hcomm : |x i| * (-M i i) = (-M i i) * |x i| := mul_comm _ _
    linarith

/-- Инъективность умножения на `M` при строгих гипотезах знакового шаблона
из `neg_diag_pos_off_diag_kernel_trivial`. -/
theorem neg_diag_pos_off_diag_injective (M : Matrix n n ℝ)
    (hd : ∀ i, M i i < 0) (ho : ∀ i j, i ≠ j → 0 ≤ M i j)
    (hr : ∀ i, ∑ j, M i j < 0) :
    Function.Injective (Matrix.mulVecLin M) := by
  intro x y hxy
  have h : M *ᵥ (x - y) = 0 := by
    rw [← Matrix.mulVecLin_apply, map_sub, hxy, sub_self]
  have hker := neg_diag_pos_off_diag_kernel_trivial M hd ho hr _ h
  exact sub_eq_zero.mp hker

end Hagi.External.Flywheel.NegDiagRank

/-- Лапласиан (здесь на `Fin 2`) убивает постоянный вектор, удовлетворяя при этом
каждой слабой (нестрогой) гипотезе о строчных суммах — отрицательная диагональ,
неотрицательная внедиагональ, нулевые строчные суммы.
Значит, ни одна лемма об инъективности не может выполняться при слабых суммах. -/
example :
    (Matrix.of fun i j : Fin 2 => if i = j then (-1 : ℝ) else 1) *ᵥ
      (fun _ => (1 : ℝ)) = fun _ => (0 : ℝ) := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Matrix.of_apply]
