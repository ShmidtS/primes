import Hagi.External.MemT.GDN2Spectral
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

open scoped RealInnerProductSpace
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

/-- **Корректный критерий в общем случае**: если `‖X Xᵀ − I‖₂ ≤ ε` (спектральная норма),
то `X Xᵀ ⪰ (1 − ε)·I`: для любого `v`, `(1 − ε)·‖v‖² ≤ ‖Xᵀ v‖²`. Операторная метрика
не маскирует малые сингулярные числа (в отличие от `residual_masks_sigma`). -/
theorem opnorm_residual_lower (X : Matrix m m ℝ) (ε : ℝ)
    (hε : Hagi.External.MemT.specNorm (X * Xᵀ - 1) ≤ ε) (v : m → ℝ) :
    (1 - ε) * (∑ j, v j * v j) ≤ ∑ j, ((Xᵀ *ᵥ v) j) * ((Xᵀ *ᵥ v) j) := by
  set E : Matrix m m ℝ := X * Xᵀ - 1 with hE
  have hnn : 0 ≤ ∑ j, v j * v j := Finset.sum_nonneg fun j _ => mul_self_nonneg (v j)
  -- ‖Xᵀv‖² = v ⬝ᵥ (XXᵀ v)
  have hquad : (∑ j, (Xᵀ *ᵥ v) j * (Xᵀ *ᵥ v) j) = v ⬝ᵥ ((X * Xᵀ) *ᵥ v) := by
    have h1 : v ⬝ᵥ (X *ᵥ (Xᵀ *ᵥ v)) = (v ᵥ* X) ⬝ᵥ (Xᵀ *ᵥ v) :=
      Matrix.dotProduct_mulVec v X (Xᵀ *ᵥ v)
    have hsum : (∑ j, (Xᵀ *ᵥ v) j * (Xᵀ *ᵥ v) j) = (v ᵥ* X) ⬝ᵥ (Xᵀ *ᵥ v) := by
      simp only [Matrix.mulVec_transpose]
      rfl
    rw [hsum, ← h1, ← Matrix.mulVec_mulVec]
  have hsplit : v ⬝ᵥ ((X * Xᵀ) *ᵥ v) = v ⬝ᵥ v + v ⬝ᵥ (E *ᵥ v) := by
    have hE' : (X * Xᵀ) *ᵥ v = v + E *ᵥ v := by
      have : X * Xᵀ = E + 1 := by rw [hE]; simp
      rw [this, Matrix.add_mulVec, Matrix.one_mulVec]
      exact add_comm _ _
    rw [hE', dotProduct_add]
  -- |v ⬝ᵥ (E v)| ≤ ε ‖v‖² (в ℓ²)
  set w : EuclideanSpace ℝ m := WithLp.toLp 2 v with hw
  have hnorm : ‖w‖ ^ 2 = ∑ j, v j * v j := by
    rw [hw]
    simp only [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _),
      Real.norm_eq_abs, sq_abs]
    exact (Finset.sum_congr rfl fun j _ => (sq (v j)).symm).symm
  set f : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m :=
    Matrix.toEuclideanCLM (n := m) (𝕜 := ℝ) E with hf
  have hf' : Hagi.External.MemT.specNorm E = ‖f‖ := rfl
  have hinner : (inner ℝ w (f (WithLp.toLp 2 v))) = v ⬝ᵥ (E *ᵥ v) := by
    have h := Matrix.inner_toEuclideanCLM (n := m) E (WithLp.toLp 2 v) (WithLp.toLp 2 v)
    rw [← hw, h]
  have hbound : |v ⬝ᵥ (E *ᵥ v)|
      ≤ Hagi.External.MemT.specNorm E * ‖w‖ ^ 2 := by
    rw [← hinner]
    have h2 : |(inner ℝ w (f (WithLp.toLp 2 v)))|
        ≤ ‖w‖ * ‖f (WithLp.toLp 2 v)‖ :=
      abs_real_inner_le_norm _ _
    have h3 : ‖f (WithLp.toLp 2 v)‖
        ≤ Hagi.External.MemT.specNorm E * ‖w‖ := by
      rw [hf]
      exact Hagi.External.MemT.specNorm_mulVec_le E _
    calc |(inner ℝ w (f (WithLp.toLp 2 v)))|
        ≤ ‖w‖
          * (Hagi.External.MemT.specNorm E * ‖w‖) :=
          le_trans h2 (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
      _ = Hagi.External.MemT.specNorm E * ‖w‖ ^ 2 := by ring
  rw [hquad, hsplit]
  have : v ⬝ᵥ (E *ᵥ v) ≥ -ε * ∑ j, v j * v j := by
    have h := (abs_le.1 (le_trans hbound (mul_le_mul_of_nonneg_right hε (sq_nonneg _)))).1
    rw [hnorm] at h
    linarith
  have hvv2 : v ⬝ᵥ v = ∑ j, v j * v j := rfl
  nlinarith

end Hagi.Optimization.FrobeniusResidual
