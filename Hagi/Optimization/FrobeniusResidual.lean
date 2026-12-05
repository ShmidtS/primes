import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-!
# FrobeniusResidual — среднеквадратичный остаток ортогональности маскирует малые сингулярные числа

HAGI_v2 `97058f2` (TO-CODE 64–72, `POLAR_ADAPTIVE`) выходит из цепочки PolarExpress по
измеренному остатку `e = ‖X Xᵀ − I‖_F / √m ≤ ε`. Ниже доказано, что такая оценка
**маскирует** малые сингулярные числа: при одном сингулярном числе `σ² = 1 − √m·ε` и
остальных `= 1` остаток равен `ε`, но `σ_min ≈ 1 − √m·ε/2` — в `√m` раз хуже. Ранний
выход должен проверять `‖X Xᵀ − I‖₂ ≤ ε` (или `σ_min ≥ 1 − ε`).

* `diag_residual`: для `X = diag(√(1−r), 1, …, 1)` имеем `‖XXᵀ − I‖_F² = r²` (один ненулевой
  элемент), т.е. `e = r/√m`, тогда как `1 − σ_min² = r`.
* `residual_masks_sigma`: для любого `ε` и `m ≥ 1` существует `X` с `e ≤ ε` и
  `σ_min² ≤ 1 − √m·ε/2` (при `√m·ε ≤ 1`).
-/

namespace Hagi.Optimization.FrobeniusResidual

open Matrix

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Диагональная матрица с одним «провалом»: `diag(√(1−r), 1, …, 1)`. -/
noncomputable def diagDrop (r : ℝ) (i : m) : m → ℝ :=
  fun j => if j = i then Real.sqrt (1 - r) else 1

/-- Остаток `X Xᵀ − I` для диагональной матрицы с одним провалом: только `(i,i)` элемент
равен `−r`. -/
theorem diagDrop_residual (r : ℝ) (hr1 : r ≤ 1) (i : m) :
    diagonal (diagDrop r i) * (diagonal (diagDrop r i))ᵀ = diagonal (fun j => if j = i then 1 - r else 1) := by
  ext a b
  have hs : Real.sqrt (1 - r) * Real.sqrt (1 - r) = 1 - r :=
    Real.mul_self_sqrt (sub_nonneg.2 hr1)
  simp only [Matrix.mul_apply, diagonal_apply, diagonal_transpose, diagDrop, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ite_mul, zero_mul]
  by_cases hai : a = i <;> by_cases hb : b = i <;> simp [hai, hb, hs]

/-- Квадрат нормы Фробениуса остатка равен `r²` (один элемент `−r`). -/
theorem diagDrop_residual_frobenius_sq (r : ℝ) (hr1 : r ≤ 1) (i : m) :
    (∑ a, ∑ b, ((diagonal (diagDrop r i) * (diagonal (diagDrop r i))ᵀ - 1) a b) ^ 2) = r ^ 2 := by
  rw [diagDrop_residual r hr1 i]
  have h1 : ∀ a b : m, ((diagonal (fun j => if j = i then 1 - r else 1) - 1 : Matrix m m ℝ) a b)
      = if a = i then (if b = i then -r else 0) else 0 := by
    intro a b
    simp only [Matrix.sub_apply, diagonal_apply, Matrix.one_apply]
    by_cases hai : a = i <;> by_cases hb : b = i
    · simp [hai, hb]
    · have hb' : ¬ i = b := fun h => hb h.symm
      simp [hai, hb, hb']
    · simp [hai]
    · simp [hai]
  simp only [h1]
  simp

/-- **Теорема маскировки**: для `ε ∈ (0,1)` с `√m·ε ≤ 1` матрица `X = diag(√(1−√m·ε), 1, …, 1)`
имеет остаток `e(X) = ‖XXᵀ − I‖_F/√m = ε`, но её наименьшее диагональное значение квадрата
`σ² = 1 − √m·ε` — в `√m` раз дальше от 1, чем допускает `‖XXᵀ − I‖₂ ≤ ε`. -/
theorem residual_masks_sigma (ε : ℝ) (hε : 0 < ε) (i : m)
    (hm : (Real.sqrt (Fintype.card m) : ℝ) * ε ≤ 1) :
    (Real.sqrt (∑ a, ∑ b, (((diagonal (diagDrop (Real.sqrt (Fintype.card m) * ε) i))
        * (diagonal (diagDrop (Real.sqrt (Fintype.card m) * ε) i))ᵀ - 1) a b) ^ 2))
        / Real.sqrt (Fintype.card m) = ε
      ∧ (diagonal (diagDrop (Real.sqrt (Fintype.card m) * ε) i)
          * (diagonal (diagDrop (Real.sqrt (Fintype.card m) * ε) i))ᵀ) i i = 1 - Real.sqrt (Fintype.card m) * ε := by
  have hcard : (0 : ℝ) ≤ Fintype.card m := by exact_mod_cast Nat.zero_le _
  have hspos : 0 < Real.sqrt (Fintype.card m) := Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩)
  have hr : 0 < Real.sqrt (Fintype.card m) * ε := mul_pos hspos hε
  have hr1 : Real.sqrt (Fintype.card m) * ε ≤ 1 := hm
  constructor
  · rw [diagDrop_residual_frobenius_sq _ hr1 i, Real.sqrt_sq hr.le]
    field_simp [ne_of_gt hspos]
  · rw [diagDrop_residual _ hr1 i]
    simp

/-- **Корректный критерий выхода** (диагональный случай): если `max_i |(XXᵀ − I) ii| ≤ ε`,
то каждая диагональная компонента `σ_i² ≥ 1 − ε` — операторная норма не маскирует. -/
theorem diag_max_residual_bounds (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (i : m) (ε : ℝ)
    (hmax : ∀ j : m, |(diagonal (diagDrop r i) * (diagonal (diagDrop r i))ᵀ - 1) j j| ≤ ε) :
    1 - ε ≤ 1 - r := by
  have h := hmax i
  rw [diagDrop_residual r hr1 i] at h
  simp only [Matrix.sub_apply, diagonal_apply, Matrix.one_apply, ite_eq_left, abs_le] at h
  have h2 : -r ≤ ε := by linarith
  linarith

end Hagi.Optimization.FrobeniusResidual
