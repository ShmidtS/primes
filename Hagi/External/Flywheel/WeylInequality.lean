/-
Copyright (c) 2025 FLYWHEEL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandar Markovski
-/
import Hagi.External.Flywheel.SVD
import Hagi.External.Flywheel.CourantFischer

/-!
# Неравенства Вейля для собственных значений

For Hermitian A, B: λₖ(A) + λₙ(B) ≤ λₖ(A+B) ≤ λₖ(A) + λ₁(B).

## Литература

[1] Weyl, H. (1912). Math. Ann. 71, 441–479.
[2] Horn & Johnson (2012), теорема 4.3.1 (перемежение собственных значений).
[3] Isabelle AFP (2024). Two Theorems on Hermitian Matrices.

-/


open scoped Matrix ComplexOrder
open Finset Matrix BigOperators

namespace Hagi.External.Flywheel

namespace Matrix.WeylInequality

variable {n : Type*} [DecidableEq n] [Fintype n] [Nonempty n]

section RayleighAdditivity

omit [Nonempty n] in
theorem toEuclideanLin_add (A B : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    Matrix.toEuclideanLin (A + B) x = Matrix.toEuclideanLin A x + Matrix.toEuclideanLin B x := by
  simp

omit [Nonempty n] in
/-- Отношение Рэлея аддитивно для эрмитовых матриц.

Для эрмитовых A, B и любого вектора x:
  Re⟨(A+B)x, x⟩ = Re⟨Ax, x⟩ + Re⟨Bx, x⟩

Это фундаментальная лемма, позволяющая доказать неравенство Вейля. -/
theorem rayleigh_add (A B : Matrix n n ℂ) (_hA : A.IsHermitian) (_hB : B.IsHermitian)
    (x : EuclideanSpace ℂ n) :
    (@inner ℂ _ _ (Matrix.toEuclideanLin (A + B) x) x).re =
    (@inner ℂ _ _ (Matrix.toEuclideanLin A x) x).re +
    (@inner ℂ _ _ (Matrix.toEuclideanLin B x) x).re := by
  -- Используем линейность: (A+B)x = Ax + Bx
  rw [toEuclideanLin_add]
  -- Используем линейность скалярного произведения: ⟨u + v, x⟩ = ⟨u, x⟩ + ⟨v, x⟩
  rw [inner_add_left]
  -- Re(z₁ + z₂) = Re(z₁) + Re(z₂)
  rw [Complex.add_re]

end RayleighAdditivity

/-! ## Границы Вейля для собственных значений -/

section WeylEigenvalue

/-!
### Неравенство Вейля для эрмитовых матриц

Для эрмитовых матриц A, B с упорядоченными (по убыванию) собственными значениями:
  λₖ(A) + λₙ(B) ≤ λₖ(A+B) ≤ λₖ(A) + λ₁(B)

Доказательство использует минимаксную характеризацию Куранта–Фишера:
  λₖ = max_{dim W = k+1} min_{x ∈ W, ‖x‖=1} R(x)

Ключевая идея: собственное подпространство матрицы A, дающее λₖ, даёт также
нижнюю границу для A+B через аддитивность отношения Рэлея и глобальные границы на R_B(x).
-/

/-- Индекс минимального собственного значения (последний в порядке сортировки). -/
def minEigenvalueIdx : Fin (Fintype.card n) :=
  ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- **Нижняя граница Вейля**: для эрмитовых A, B:
    λₖ(A+B) ≥ λₖ(A) + λₙ₋₁(B)

где собственные значения упорядочены по убыванию (λ₀ — наибольшее). -/
theorem weyl_eigenvalue_lower_bound (A B : Matrix n n ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (k : Fin (Fintype.card n)) :
    (hA.add hB).eigenvalues₀ k ≥ hA.eigenvalues₀ k + hB.eigenvalues₀ minEigenvalueIdx := by
  -- План доказательства:
  -- 1. Берём W = оболочку первых k+1 собственных векторов A (размерность k+1)
  -- 2. Для единичного x ∈ W: R_A(x) ≥ λₖ(A) и R_B(x) ≥ λₙ₋₁(B)
  -- 3. Значит R_{A+B}(x) = R_A(x) + R_B(x) ≥ λₖ(A) + λₙ₋₁(B)
  -- 4. По Куранту–Фишеру: λₖ(A+B) = sup_{dim V = k+1} inf_{x ∈ V} R(x)
  -- 5. Поэтому λₖ(A+B) ≥ inf_{x ∈ W} R_{A+B}(x) ≥ λₖ(A) + λₙ₋₁(B)

  -- Берём (k+1)-мерное собственное подпространство A
  let k_succ : Fin (Fintype.card n + 1) := ⟨k.val + 1, by omega⟩
  let W := CourantFischer.eigenvectorSpanHead hA k_succ

  -- Берём k-й собственный вектор, дающий λₖ(A)
  let idx := (Fintype.equivOfCardEq (Fintype.card_fin _)) k
  let v := hA.eigenvectorBasis idx
  have hv_unit : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 idx

  -- v лежит в W (оболочка первых k+1 собственных векторов)
  have hv_mem : v ∈ W := by
    unfold W CourantFischer.eigenvectorSpanHead
    apply Submodule.subset_span
    simp only [Set.mem_range]
    have hk_lt : k.val < k.val + 1 := Nat.lt_succ_self k.val
    use ⟨k.val, hk_lt⟩
    simp only [Fin.castLE_mk]
    rfl

  -- R_A(v) = λₖ(A)
  have hRv_A : (@inner ℂ (EuclideanSpace ℂ n) _ (Matrix.toEuclideanLin A v) v).re =
      hA.eigenvalues₀ k := by
    have h := CourantFischer.rayleigh_eq_eigenvalue_on_eigenvector A hA idx
    rw [h]
    rw [CourantFischer.eigenvalues_eq_eigenvalues₀_comp A hA idx]
    congr 1
    exact Equiv.symm_apply_apply _ k

  -- R_B(v) ≥ λₙ₋₁(B) (так как v единичный)
  have hRv_B : (@inner ℂ (EuclideanSpace ℂ n) _ (Matrix.toEuclideanLin B v) v).re ≥
      hB.eigenvalues₀ minEigenvalueIdx := by
    exact CourantFischer.rayleigh_ge_eigenvalue_min B hB v hv_unit

  -- R_{A+B}(v) = R_A(v) + R_B(v) ≥ λₖ(A) + λₙ₋₁(B)
  have hRv_sum : (@inner ℂ (EuclideanSpace ℂ n) _ (Matrix.toEuclideanLin (A + B) v) v).re ≥
      hA.eigenvalues₀ k + hB.eigenvalues₀ minEigenvalueIdx := by
    rw [rayleigh_add A B hA hB v]
    have h1 : (@inner ℂ (EuclideanSpace ℂ n) _ (Matrix.toEuclideanLin A v) v).re +
          (@inner ℂ (EuclideanSpace ℂ n) _ (Matrix.toEuclideanLin B v) v).re
        = hA.eigenvalues₀ k + (@inner ℂ (EuclideanSpace ℂ n) _ (Matrix.toEuclideanLin B v) v).re := by
      rw [hRv_A]
    rw [h1]
    linarith

  -- R_{A+B}(v) ≤ λ₀(A+B) (для единичных векторов)
  have hRv_le_max : (@inner ℂ (EuclideanSpace ℂ n) _ (Matrix.toEuclideanLin (A + B) v) v).re ≤
      (hA.add hB).eigenvalues₀ 0 := by
    exact CourantFischer.rayleigh_le_eigenvalue_max (A + B) (hA.add hB) v hv_unit

  have h_dim_W : Module.finrank ℂ W = k.val + 1 :=
    CourantFischer.finrank_eigenvectorSpanHead A hA k_succ

  -- Для любого единичного x ∈ W: R_A(x) ≥ λₖ(A)
  have h_RA_lower : ∀ x : EuclideanSpace ℂ n, x ∈ W → ‖x‖ = 1 →
      (@inner ℂ (EuclideanSpace ℂ n) _ (Matrix.toEuclideanLin A x) x).re ≥ hA.eigenvalues₀ k := by
    intro x hx hx_unit
    have hk_pos : (0 : Fin (Fintype.card n + 1)) < k_succ := by
      simp only [Fin.lt_def, Fin.val_zero]
      exact Nat.zero_lt_succ k.val
    exact CourantFischer.rayleigh_ge_on_eigenvectorSpanHead A hA k_succ hk_pos x hx_unit hx

  -- Для любого единичного x: R_B(x) ≥ λₙ₋₁(B)
  have h_RB_lower : ∀ x : EuclideanSpace ℂ n, ‖x‖ = 1 →
      (@inner ℂ (EuclideanSpace ℂ n) _ (Matrix.toEuclideanLin B x) x).re ≥
        hB.eigenvalues₀ minEigenvalueIdx := by
    intro x hx_unit
    exact CourantFischer.rayleigh_ge_eigenvalue_min B hB x hx_unit

  -- Вместе: для любого единичного x ∈ W: R_{A+B}(x) ≥ λₖ(A) + λₙ₋₁(B)
  have h_RAB_lower : ∀ x : EuclideanSpace ℂ n, x ∈ W → ‖x‖ = 1 →
      (@inner ℂ (EuclideanSpace ℂ n) _ (Matrix.toEuclideanLin (A + B) x) x).re ≥
        hA.eigenvalues₀ k + hB.eigenvalues₀ minEigenvalueIdx := by
    intro x hx hx_unit
    rw [rayleigh_add A B hA hB x]
    exact add_le_add (h_RA_lower x hx hx_unit) (h_RB_lower x hx_unit)

  -- W непусто (есть ненулевые векторы)
  have hW_nonempty : ∃ x : W, x.val ≠ 0 := by
    have h_pos : 0 < Module.finrank ℂ W := by rw [h_dim_W]; omega
    exact CourantFischer.exists_nonzero_of_finrank_pos W h_pos
  -- Нужно: собственное значение ≥ rayleighInf, а это то же самое!

  -- Значит, по rayleighInf_le_eigenvalue для A+B:
  -- rayleighInf(A+B, W) ≤ λₖ(A+B)
  -- то есть λₖ(A+B) ≥ rayleighInf(A+B, W)

  -- И мы показали: rayleighInf(A+B, W) ≥ λₖ(A) + λₙ₋₁(B)
  -- Следовательно: λₖ(A+B) ≥ λₖ(A) + λₙ₋₁(B). Что и требовалось!

  -- Шаг 1: λₖ(A+B) ≥ rayleighInf(A+B, W)
  have h_step1 : (hA.add hB).eigenvalues₀ k ≥ CourantFischer.rayleighInf (A + B) (hA.add hB) W := by
    -- rayleighInf_le_eigenvalue говорит rayleighInf ≤ eigenvalue
    -- Нужно перевернуть: eigenvalue ≥ rayleighInf
    have hk_pos : (0 : Fin (Fintype.card n + 1)) < k_succ := by
      simp only [Fin.lt_def, Fin.val_zero]
      exact Nat.zero_lt_succ k.val
    have h := CourantFischer.rayleighInf_le_eigenvalue (A + B) (hA.add hB) k_succ hk_pos W h_dim_W
    -- h : rayleighInf ≤ eigenvalues₀ ⟨k_succ - 1, _⟩
    -- Заметим: k_succ = k + 1, поэтому k_succ - 1 = k
    convert h.ge using 1
    · congr 1

  -- Шаг 2: rayleighInf(A+B, W) ≥ λₖ(A) + λₙ₋₁(B)
  have h_step2 : CourantFischer.rayleighInf (A + B) (hA.add hB) W ≥
      hA.eigenvalues₀ k + hB.eigenvalues₀ minEigenvalueIdx := by
    unfold CourantFischer.rayleighInf CourantFischer.rayleighQuotient
    haveI : Nonempty { x : W // x.val ≠ 0 } := by
      obtain ⟨x, hx⟩ := hW_nonempty
      exact ⟨⟨x, hx⟩⟩
    apply le_ciInf
    intro ⟨⟨x, hx_mem⟩, hx_ne⟩
    -- x ∈ W, x ≠ 0, нужно: (λₖ(A) + λₙ₋₁(B)) ≤ R(x)
    by_cases hx_norm : ‖x‖ = 0
    · -- x = 0, противоречие
      exfalso; exact hx_ne (norm_eq_zero.mp hx_norm)
    · -- Нормируем x
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr (fun h => hx_ne h)
      let y := (1 / ‖x‖ : ℂ) • x
      have hy_unit : ‖y‖ = 1 := by
        simp only [y, norm_smul, one_div]
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos,
            inv_mul_cancel₀ (ne_of_gt hx_pos)]
      have hy_mem : y ∈ W := Submodule.smul_mem W _ hx_mem

      -- R(x) = R(y) по инвариантности относительно масштабирования
      have h_scale : (@inner ℂ (EuclideanSpace ℂ n) _ (Matrix.toEuclideanLin (A + B) x) x).re / ‖x‖^2 =
          (@inner ℂ (EuclideanSpace ℂ n) _ (Matrix.toEuclideanLin (A + B) y) y).re := by
        have hc_ne : (1 / ‖x‖ : ℂ) ≠ 0 := by
          simp only [one_div, ne_eq, inv_eq_zero, Complex.ofReal_eq_zero]
          exact ne_of_gt hx_pos
        have h := CourantFischer.rayleigh_scale_complex (A := A + B) hx_ne (1 / ‖x‖ : ℂ) hc_ne
        simp only [y] at hy_unit ⊢
        rw [hy_unit, one_pow, div_one] at h
        exact h.symm

      calc hA.eigenvalues₀ k + hB.eigenvalues₀ minEigenvalueIdx
          ≤ (@inner ℂ (EuclideanSpace ℂ n) _ (Matrix.toEuclideanLin (A + B) y) y).re := h_RAB_lower y hy_mem hy_unit
        _ = (@inner ℂ (EuclideanSpace ℂ n) _ (Matrix.toEuclideanLin (A + B) x) x).re / ‖x‖^2 := h_scale.symm

  -- Объединяем шаги
  exact le_trans h_step2 h_step1

/-- **Верхняя граница Вейля**: для эрмитовых A, B:
    λₖ(A+B) ≤ λₖ(A) + λ₀(B)

где собственные значения упорядочены по убыванию (λ₀ — наибольшее). -/
theorem weyl_eigenvalue_upper_bound (A B : Matrix n n ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (k : Fin (Fintype.card n)) :
    (hA.add hB).eigenvalues₀ k ≤ hA.eigenvalues₀ k + hB.eigenvalues₀ 0 := by
  -- План: применяем нижнюю границу к -B
  -- λₖ(A+B) = λₖ(A + B)
  -- λₖ(A) = λₖ((A+B) + (-B))
  -- ≥ λₖ(A+B) + λₙ₋₁(-B)   по weyl_eigenvalue_lower_bound
  -- = λₖ(A+B) - λ₀(B)       так как собственные значения -B — это значения B с обратным знаком

  -- Значит λₖ(A+B) ≤ λₖ(A) + λ₀(B). Что и требовалось!

  -- Сначала показываем, что (A + B) + (-B) = A
  have h_sum : A + B + (-B) = A := by simp only [add_neg_cancel_right]

  -- Показываем, что -B эрмитова
  have hNegB : (-B).IsHermitian := by
    unfold IsHermitian
    simp only [conjTranspose_neg]
    rw [hB.eq]

  let k_succ : Fin (Fintype.card n + 1) := ⟨k.val + 1, by omega⟩

  -- Для любого единичного x: R_B(x) ≤ λ₀(B)
  have h_RB_upper : ∀ x : EuclideanSpace ℂ n, ‖x‖ = 1 →
      (@inner ℂ (EuclideanSpace ℂ n) _ (Matrix.toEuclideanLin B x) x).re ≤
        hB.eigenvalues₀ 0 := by
    intro x hx_unit
    exact CourantFischer.rayleigh_le_eigenvalue_max B hB x hx_unit

  -- Берём хвостовое собственное подпространство A: оболочку собственных векторов k, k+1, ..., n-1
  -- Его размерность n - k
  let W := CourantFischer.eigenvectorSpanTail hA k

  have h_dim_W : Module.finrank ℂ W = Fintype.card n - k.val :=
    CourantFischer.finrank_eigenvectorSpanTail A hA k

  -- Для единичного x ∈ W: R_A(x) ≤ λₖ(A)
  have h_RA_upper : ∀ x : EuclideanSpace ℂ n, x ∈ W → ‖x‖ = 1 →
      (@inner ℂ (EuclideanSpace ℂ n) _ (Matrix.toEuclideanLin A x) x).re ≤ hA.eigenvalues₀ k := by
    intro x hx hx_unit
    exact CourantFischer.rayleigh_le_on_eigenvectorSpanTail A hA k x hx_unit hx

  -- Вместе: для единичного x ∈ W: R_{A+B}(x) ≤ λₖ(A) + λ₀(B)
  have h_RAB_upper : ∀ x : EuclideanSpace ℂ n, x ∈ W → ‖x‖ = 1 →
      (@inner ℂ (EuclideanSpace ℂ n) _ (Matrix.toEuclideanLin (A + B) x) x).re ≤
        hA.eigenvalues₀ k + hB.eigenvalues₀ 0 := by
    intro x hx hx_unit
    rw [rayleigh_add A B hA hB x]
    exact add_le_add (h_RA_upper x hx hx_unit) (h_RB_upper x hx_unit)

  -- По минимаксу Куранта–Фишера:
  -- λₖ(A+B) = inf_{dim V = n-k} sup_{x ∈ V} R(x) ≤ sup_{x ∈ W} R_{A+B}(x)

  have h_rayleighSup_bound : CourantFischer.rayleighSup (A + B) (hA.add hB) W ≤
      hA.eigenvalues₀ k + hB.eigenvalues₀ 0 := by
    unfold CourantFischer.rayleighSup CourantFischer.rayleighQuotient
    have hW_nonempty_local : ∃ x : W, x.val ≠ 0 := by
      have h_pos : 0 < Module.finrank ℂ W := by
        rw [h_dim_W]
        exact Nat.sub_pos_of_lt k.isLt
      exact CourantFischer.exists_nonzero_of_finrank_pos W h_pos
    haveI : Nonempty { x : W // x.val ≠ 0 } := by
      obtain ⟨x, hx⟩ := hW_nonempty_local
      exact ⟨⟨x, hx⟩⟩
    apply ciSup_le
    intro ⟨⟨x, hx_mem⟩, hx_ne⟩
    by_cases hx_norm : ‖x‖ = 0
    · exfalso; exact hx_ne (norm_eq_zero.mp hx_norm)
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr (fun h => hx_ne h)
      let y := (1 / ‖x‖ : ℂ) • x
      have hy_unit : ‖y‖ = 1 := by
        simp only [y, norm_smul, one_div]
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos,
            inv_mul_cancel₀ (ne_of_gt hx_pos)]
      have hy_mem : y ∈ W := Submodule.smul_mem W _ hx_mem

      have h_scale : (@inner ℂ (EuclideanSpace ℂ n) _ (Matrix.toEuclideanLin (A + B) x) x).re / ‖x‖^2 =
          (@inner ℂ (EuclideanSpace ℂ n) _ (Matrix.toEuclideanLin (A + B) y) y).re := by
        have hc_ne : (1 / ‖x‖ : ℂ) ≠ 0 := by
          simp only [one_div, ne_eq, inv_eq_zero, Complex.ofReal_eq_zero]
          exact ne_of_gt hx_pos
        have h := CourantFischer.rayleigh_scale_complex (A := A + B) hx_ne (1 / ‖x‖ : ℂ) hc_ne
        simp only [y] at hy_unit ⊢
        rw [hy_unit, one_pow, div_one] at h
        exact h.symm

      rw [h_scale]
      exact h_RAB_upper y hy_mem hy_unit

  -- Теперь нужно: λₖ(A+B) ≤ rayleighSup(A+B, W)
  -- Это направление мин-макса Куранта–Фишера

  -- Хвостовое собственное подпространство W матрицы A имеет размерность n - k
  -- По мин-максу Куранта–Фишера для A+B: λₖ(A+B) = inf_{dim V = n-k} sup R
  -- Значит λₖ(A+B) ≤ sup R на W (так как W имеет размерность n-k)

    -- По мин-максу Куранта–Фишера: λₖ(A+B) ≤ rayleighSup(A+B, W) при dim W = n - k

  have h_step1 : (hA.add hB).eigenvalues₀ k ≤ CourantFischer.rayleighSup (A + B) (hA.add hB) W := by
    have hW_nonempty : ∃ x : W, x.val ≠ 0 := by
      have h_pos : 0 < Module.finrank ℂ W := by
        rw [h_dim_W]
        exact Nat.sub_pos_of_lt k.isLt
      exact CourantFischer.exists_nonzero_of_finrank_pos W h_pos

    have h_dim_adjusted : Module.finrank ℂ W = Fintype.card n - k_succ.val + 1 := by
      rw [h_dim_W]
      have h_eq : k_succ.val = k.val + 1 := rfl
      rw [h_eq]
      have hk : k.val + 1 ≤ Fintype.card n := k.isLt
      have hn_pos : k.val < Fintype.card n := k.isLt
      omega

    have hk_pos : (0 : Fin (Fintype.card n + 1)) < k_succ := by
      simp only [Fin.lt_def, Fin.val_zero]
      exact Nat.zero_lt_succ k.val

    have h := CourantFischer.eigenvalue_le_rayleighSup (A + B) (hA.add hB) k_succ hk_pos W h_dim_adjusted
    convert h using 1
    · congr 1

  exact le_trans h_step1 h_rayleighSup_bound

/-- **Объединённые границы Вейля**: для эрмитовых A, B:
    λₖ(A) + λₙ₋₁(B) ≤ λₖ(A+B) ≤ λₖ(A) + λ₀(B) -/
theorem weyl_eigenvalue_bounds (A B : Matrix n n ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (k : Fin (Fintype.card n)) :
    hA.eigenvalues₀ k + hB.eigenvalues₀ minEigenvalueIdx ≤ (hA.add hB).eigenvalues₀ k ∧
    (hA.add hB).eigenvalues₀ k ≤ hA.eigenvalues₀ k + hB.eigenvalues₀ 0 :=
  ⟨weyl_eigenvalue_lower_bound A B hA hB k, weyl_eigenvalue_upper_bound A B hA hB k⟩

end WeylEigenvalue

/-! ## Rank Equality for Aᴴ A

Ключевая лемма `rank(Aᴴ A) = rank(A)` есть в Mathlib как `Matrix.rank_conjTranspose_mul_self`.
Здесь мы даём удобные псевдонимы и дополнительные леммы,
нужные для аргументов о сингулярных значениях.

### Ключевые результаты из Mathlib:
- `Matrix.rank_conjTranspose_mul_self : (Aᴴ * A).rank = A.rank`
- `Matrix.rank_conjTranspose : Aᴴ.rank = A.rank`

### Математическое замечание:
Равенство `rank(Aᴴ A) = rank(A)` следует из `ker(Aᴴ A) = ker(A)`:
- Если Aᴴ Ax = 0, то ⟨Ax, Ax⟩ = xᴴ Aᴴ Ax = 0, значит Ax = 0
- По теореме о ранге: rank(A) = n - nullity(A) = n - nullity(Aᴴ A) = rank(Aᴴ A)
-/

section RankEquality

variable {m' n' : Type*} [Fintype m'] [Fintype n']

/-- `rank(Aᴴ A) = rank(A)` — псевдоним для `rank_conjTranspose_mul_self` из Mathlib.

Это фундаментально для связи сингулярных значений с собственными:
- Сингулярные значения A — корни из собственных значений Aᴴ A
- rank(A) = #{i | σᵢ(A) ≠ 0} = #{i | λᵢ(Aᴴ A) ≠ 0} = rank(Aᴴ A) -/
theorem rank_conjTranspose_mul_self_eq (A : Matrix m' n' ℂ) :
    (Aᴴ * A).rank = A.rank :=
  Matrix.rank_conjTranspose_mul_self A

/-- `rank(A Aᴴ) = rank(A)` — транспонированная версия.

Следует из `rank_conjTranspose_mul_self`, применённой к Aᴴ. -/
theorem rank_mul_conjTranspose_eq (A : Matrix m' n' ℂ) :
    (A * Aᴴ).rank = A.rank := by
  have h1 : (A * Aᴴ).rank = Aᴴ.rank := by
    rw [← Matrix.rank_conjTranspose_mul_self Aᴴ]
    simp only [conjTranspose_conjTranspose]
  rw [h1, Matrix.rank_conjTranspose]

end RankEquality

/-! ## Singular Values Zero Beyond Rank

Для матрицы ранга ≤ k все сингулярные значения с индексами ≥ k равны нулю.
Это следует из таких фактов:
1. `singularValues₀ A k = √(eigenvalues₀ (Aᴴ*A) k)`
2. `rank(Aᴴ*A) = rank(A)` (Rank Equality)
3. eigenvalues₀ упорядочены (по убыванию) и неотрицательны для PSD-матриц
4. Если ранг ≤ k, то ненулевых собственных значений не более k
5. Так как eigenvalues₀ антитонно, eigenvalues₀ j = 0 для j ≥ k
6. Поэтому singularValues₀ j = √0 = 0

Эта лемма необходима для Эккарта–Юнга: если C имеет ранг ≤ k, то σⱼ(C) = 0 для j ≥ k.
-/

section SingularValuesBeyondRank

open Matrix.SVD in
/-- Для антитонной неотрицательной функции: если ненулевых значений не более k,
то f(i) = 0 для i ≥ k.

Это небольшое обобщение `antitone_nonneg_zeros_after_rank` из SVD.lean,
приспособленное для квадратных матриц, где у нас есть прямая граница ранга. -/
lemma antitone_nonneg_zeros_from_rank {m : ℕ} (f : Fin m → ℝ)
    (h_anti : Antitone f) (h_nonneg : ∀ i, 0 ≤ f i)
    (k : ℕ) (h_card : Fintype.card {i : Fin m // f i ≠ 0} ≤ k)
    (i : Fin m) (hi : k ≤ i.val) : f i = 0 := by
  by_contra h_ne
  -- Если f i ≠ 0, то все f j при j ≤ i тоже ≠ 0 (антитонность + неотрицательность)
  have h_all_nonzero : ∀ j : Fin m, j ≤ i → f j ≠ 0 := by
    intro j hji h_fj_zero
    have h_fi_pos : 0 < f i := (h_nonneg i).lt_of_ne' h_ne
    have h_fj_ge : f j ≥ f i := h_anti hji
    linarith [h_fj_zero.symm ▸ h_fj_ge]
  -- Значит {j | f j ≠ 0} ⊇ {j | j ≤ i}, а там не менее i.val + 1 элементов
  have h_count : i.val + 1 ≤ Fintype.card {j : Fin m // f j ≠ 0} := by
    have h_iic : (Finset.Iic i).card = i.val + 1 := by simp [Fin.card_Iic]
    calc i.val + 1 = (Finset.Iic i).card := h_iic.symm
      _ ≤ (Finset.univ.filter (fun j : Fin m => f j ≠ 0)).card := by
          apply Finset.card_le_card
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact h_all_nonzero j (Finset.mem_Iic.mp hj)
      _ = Fintype.card {j : Fin m // f j ≠ 0} := by rw [Fintype.card_subtype]
  -- Но i.val + 1 > k ≥ card {j | f j ≠ 0}, противоречие
  omega

omit [Nonempty n] in
/-- eigenvalues₀ с индексом ≥ ранга равны нулю для квадратных эрмитовых PSD-матриц.

Для квадратной n × n положительно полуопределённой матрицы A ранга r:
- eigenvalues₀ антитонно (отсортировано по убыванию)
- eigenvalues₀ неотрицательно
- #{i | eigenvalues₀ i ≠ 0} = r

Поэтому eigenvalues₀ j = 0 для j.val ≥ r. -/
lemma eigenvalues₀_zero_from_rank_bound {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (j : Fin (Fintype.card n)) (hj : A.rank ≤ j.val) :
    hA.isHermitian.eigenvalues₀ j = 0 := by
  -- eigenvalues₀ неотрицательно для PSD
  have h_nonneg : ∀ i, 0 ≤ hA.isHermitian.eigenvalues₀ i :=
    PosSemidef_eigenvalues₀_nonneg hA
  -- eigenvalues₀ антитонно
  have h_anti : Antitone hA.isHermitian.eigenvalues₀ := hA.isHermitian.eigenvalues₀_antitone
  -- rank = число ненулевых собственных значений
  have h_rank_eq : A.rank = Fintype.card {i : n // hA.isHermitian.eigenvalues i ≠ 0} :=
    hA.isHermitian.rank_eq_card_non_zero_eigs
  -- Переносим на eigenvalues₀
  have h_card_eq : Fintype.card {i : Fin (Fintype.card n) // hA.isHermitian.eigenvalues₀ i ≠ 0} =
      Fintype.card {i : n // hA.isHermitian.eigenvalues i ≠ 0} :=
    Matrix.SVD.Rectangular.card_nonzero_eigenvalues₀_eq_card_nonzero_eigenvalues hA.isHermitian
  have h_card_bound : Fintype.card {i : Fin (Fintype.card n) // hA.isHermitian.eigenvalues₀ i ≠ 0} ≤ j.val := by
    calc Fintype.card {i : Fin (Fintype.card n) // hA.isHermitian.eigenvalues₀ i ≠ 0}
      = Fintype.card {i : n // hA.isHermitian.eigenvalues i ≠ 0} := h_card_eq
      _ = A.rank := h_rank_eq.symm
      _ ≤ j.val := hj
  exact antitone_nonneg_zeros_from_rank hA.isHermitian.eigenvalues₀ h_anti h_nonneg
    j.val h_card_bound j (Nat.le_refl _)

omit [Nonempty n] in
/-- **Сингулярные значения за пределами ранга матрицы равны нулю** (квадратный случай):
Для rank(A) = r сингулярные значения σⱼ(A) = 0 при j ≥ r. -/
theorem singularValues₀_zero_beyond_rank (A : Matrix n n ℂ)
    (j : Fin (Fintype.card n)) (hj : A.rank ≤ j.val) :
    Matrix.SVD.singularValues₀ A j = 0 := by
  unfold Matrix.SVD.singularValues₀
  -- Нужно показать √(eigenvalues₀ j) = 0, то есть eigenvalues₀ j = 0
  let hAHA := posSemidef_conjTranspose_mul_self A
  -- rank(Aᴴ*A) = rank(A)
  have h_rank_eq : (Aᴴ * A).rank = A.rank := Matrix.rank_conjTranspose_mul_self A
  -- eigenvalues₀ j = 0, так как j ≥ rank(Aᴴ*A)
  have h_eig_zero : hAHA.isHermitian.eigenvalues₀ j = 0 := by
    apply eigenvalues₀_zero_from_rank_bound hAHA j
    rw [h_rank_eq]
    exact hj
  simp only [h_eig_zero, Real.sqrt_zero]

omit [Nonempty n] in
/-- Удобная форма: сингулярные значения с индексами ≥ k равны нулю, если ранг ≤ k. -/
theorem singularValues₀_zero_of_rank_le (A : Matrix n n ℂ) (k : ℕ)
    (hA : A.rank ≤ k) (j : Fin (Fintype.card n)) (hj : k ≤ j.val) :
    Matrix.SVD.singularValues₀ A j = 0 :=
  singularValues₀_zero_beyond_rank A j (Nat.le_trans hA hj)

end SingularValuesBeyondRank

/-! ## Возмущение сингулярных значений по Вейлю

|σₖ(A) - σₖ(B)| ≤ σ₁(A - B). Uses σₖ(A)² = λₖ(Aᴴ A).
-/

section WeylSingularValue

/-- Для единичного вектора x: ‖Mx‖² ≤ σ₁(M)² = λ₁(MᴴM).

Это граница операторной нормы: ‖Mx‖ ≤ ‖M‖·‖x‖ = σ₁(M) для единичного x. -/
lemma norm_toEuclideanLin_sq_le_singularValue₀_sq (M : Matrix n n ℂ)
    (x : EuclideanSpace ℂ n) (hx : ‖x‖ = 1) :
    ‖Matrix.toEuclideanLin M x‖^2 ≤ (Matrix.SVD.singularValues₀ M 0)^2 := by
  -- ‖Mx‖² = Re⟨MᴴMx, x⟩ (отношение Рэлея MᴴM в точке x)
  have h_sq := CourantFischer.norm_sq_mul_eq_inner_AHA M x
  rw [h_sq]
  -- Для единичного x отношение Рэлея равно Re⟨MᴴMx, x⟩
  have hMHM := posSemidef_conjTranspose_mul_self M
  -- Отношение Рэлея ≤ λ₀(MᴴM) для любого единичного вектора
  have h_rayleigh := CourantFischer.rayleigh_le_eigenvalue_max (Mᴴ * M) hMHM.isHermitian x hx
  -- σ₁(M)² = λ₁(MᴴM) = eigenvalues₀ 0
  have h_sigma_sq : (Matrix.SVD.singularValues₀ M 0)^2 = hMHM.isHermitian.eigenvalues₀ 0 :=
    Matrix.SVD.singularValues₀_sq M 0
  rw [h_sigma_sq]
  exact h_rayleigh

/-- Для единичного вектора x: ‖Mx‖ ≤ σ₁(M). -/
lemma norm_toEuclideanLin_le_singularValue₀ (M : Matrix n n ℂ)
    (x : EuclideanSpace ℂ n) (hx : ‖x‖ = 1) :
    ‖Matrix.toEuclideanLin M x‖ ≤ Matrix.SVD.singularValues₀ M 0 := by
  have h_sq := norm_toEuclideanLin_sq_le_singularValue₀_sq M x hx
  have h_nonneg_l : 0 ≤ ‖Matrix.toEuclideanLin M x‖ := norm_nonneg _
  have h_nonneg_r : 0 ≤ Matrix.SVD.singularValues₀ M 0 := Matrix.SVD.singularValues₀_nonneg M 0
  -- Из a² ≤ b² и a, b ≥ 0 получаем a ≤ b
  nlinarith [sq_nonneg (‖Matrix.toEuclideanLin M x‖), sq_nonneg (Matrix.SVD.singularValues₀ M 0)]

omit [Nonempty n] in
/-- Линейность toEuclideanLin по разности: ‖(A-B)x‖ = ‖Ax - Bx‖. -/
lemma toEuclideanLin_sub (A B : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    Matrix.toEuclideanLin (A - B) x = Matrix.toEuclideanLin A x - Matrix.toEuclideanLin B x := by
  simp

/-- Для единичного x: ‖Ax‖ ≤ ‖Bx‖ + ‖(A-B)x‖ ≤ ‖Bx‖ + σ₁(A-B). -/
lemma norm_toEuclideanLin_le_add_singularValue₀ (A B : Matrix n n ℂ)
    (x : EuclideanSpace ℂ n) (hx : ‖x‖ = 1) :
    ‖Matrix.toEuclideanLin A x‖ ≤ ‖Matrix.toEuclideanLin B x‖ + Matrix.SVD.singularValues₀ (A - B) 0 := by
  -- ‖Ax‖ = ‖Bx + (A-B)x‖ ≤ ‖Bx‖ + ‖(A-B)x‖ ≤ ‖Bx‖ + σ₁(A-B)
  have h_add : Matrix.toEuclideanLin A x =
      Matrix.toEuclideanLin B x + Matrix.toEuclideanLin (A - B) x := by
    calc Matrix.toEuclideanLin A x
        = Matrix.toEuclideanLin (B + (A - B)) x := by simp only [add_sub_cancel]
      _ = Matrix.toEuclideanLin B x + Matrix.toEuclideanLin (A - B) x := toEuclideanLin_add B (A - B) x
  rw [h_add]
  have h_tri : ‖Matrix.toEuclideanLin B x + Matrix.toEuclideanLin (A - B) x‖
      ≤ ‖Matrix.toEuclideanLin B x‖ + ‖Matrix.toEuclideanLin (A - B) x‖ := norm_add_le _ _
  have h_op : ‖Matrix.toEuclideanLin (A - B) x‖ ≤ Matrix.SVD.singularValues₀ (A - B) 0 :=
    norm_toEuclideanLin_le_singularValue₀ (A - B) x hx
  linarith

set_option maxRecDepth 10000 in
/-- **Возмущение сингулярных значений по Вейлю** (одно направление):
    σₖ(A) ≤ σₖ(B) + σ₁(A - B) -/
theorem weyl_singularValue_upper_aux (A B : Matrix n n ℂ) (k : Fin (Fintype.card n)) :
    Matrix.SVD.singularValues₀ A k ≤ Matrix.SVD.singularValues₀ B k + Matrix.SVD.singularValues₀ (A - B) 0 := by
  -- Ключевая поточечная граница: для любого единичного x ‖Ax‖ ≤ ‖Bx‖ + σ₁(A-B)
  have h_pointwise : ∀ x : EuclideanSpace ℂ n, ‖x‖ = 1 →
      ‖Matrix.toEuclideanLin A x‖ ≤ ‖Matrix.toEuclideanLin B x‖ + Matrix.SVD.singularValues₀ (A - B) 0 :=
    fun x hx => norm_toEuclideanLin_le_add_singularValue₀ A B x hx

  -- План: используем Куранта–Фишера для BᴴB. Хвостовое собственное подпространство W матрицы BᴴB
  -- имеет размерность n-k. Для единичного x ∈ W: ‖Bx‖² ≤ λₖ(BᴴB) = σₖ(B)², то есть ‖Bx‖ ≤ σₖ(B).
  -- Вместе с h_pointwise: ‖Ax‖ ≤ σₖ(B) + σ₁(A-B) для всех единичных x ∈ W.
  -- По мин-максу Куранта–Фишера: λₖ(AᴴA) ≤ sup_{x∈W} ‖Ax‖² ≤ (σₖ(B) + σ₁(A-B))².
  -- Извлекаем корень: σₖ(A) ≤ σₖ(B) + σ₁(A-B).

  -- Шаг 1: строим хвостовое собственное подпространство BᴴB
  let hBHB := (posSemidef_conjTranspose_mul_self B).isHermitian
  let W := CourantFischer.eigenvectorSpanTail hBHB k

  have h_dim_W : Module.finrank ℂ W = Fintype.card n - k.val :=
    CourantFischer.finrank_eigenvectorSpanTail (Bᴴ * B) hBHB k

  -- Шаг 2: для единичного x ∈ W имеем ‖Bx‖² ≤ σₖ(B)²
  have h_Bx_bound : ∀ x : EuclideanSpace ℂ n, x ∈ W → ‖x‖ = 1 →
      ‖Matrix.toEuclideanLin B x‖^2 ≤ (Matrix.SVD.singularValues₀ B k)^2 := by
    intro x hx hx_unit
    -- ‖Bx‖² = Re⟨BᴴBx, x⟩ (отношение Рэлея)
    have h_sq := CourantFischer.norm_sq_mul_eq_inner_AHA B x
    rw [h_sq]
    -- Для x ∈ W (хвостовое подпространство BᴴB): Re⟨BᴴBx, x⟩ ≤ λₖ(BᴴB)
    have h_rayleigh := CourantFischer.rayleigh_le_on_eigenvectorSpanTail (Bᴴ * B) hBHB k x hx_unit hx
    -- σₖ(B)² = λₖ(BᴴB)
    have h_sigma_sq : (Matrix.SVD.singularValues₀ B k)^2 = hBHB.eigenvalues₀ k :=
      Matrix.SVD.singularValues₀_sq B k
    rw [h_sigma_sq]
    exact h_rayleigh

  -- Шаг 3: извлечение корня даёт ‖Bx‖ ≤ σₖ(B) для единичного x ∈ W
  have h_Bx_norm_bound : ∀ x : EuclideanSpace ℂ n, x ∈ W → ‖x‖ = 1 →
      ‖Matrix.toEuclideanLin B x‖ ≤ Matrix.SVD.singularValues₀ B k := by
    intro x hx hx_unit
    have h_sq_ineq := h_Bx_bound x hx hx_unit
    have h_nonneg_l : 0 ≤ ‖Matrix.toEuclideanLin B x‖ := norm_nonneg _
    have h_nonneg_r : 0 ≤ Matrix.SVD.singularValues₀ B k := Matrix.SVD.singularValues₀_nonneg B k
    nlinarith [sq_nonneg (‖Matrix.toEuclideanLin B x‖), sq_nonneg (Matrix.SVD.singularValues₀ B k)]

  -- Шаг 4: объединённая граница: для единичного x ∈ W ‖Ax‖ ≤ σₖ(B) + σ₁(A-B)
  have h_combined : ∀ x : EuclideanSpace ℂ n, x ∈ W → ‖x‖ = 1 →
      ‖Matrix.toEuclideanLin A x‖ ≤
        Matrix.SVD.singularValues₀ B k + Matrix.SVD.singularValues₀ (A - B) 0 := by
    intro x hx hx_unit
    calc ‖Matrix.toEuclideanLin A x‖
        ≤ ‖Matrix.toEuclideanLin B x‖ + Matrix.SVD.singularValues₀ (A - B) 0 := h_pointwise x hx_unit
      _ ≤ Matrix.SVD.singularValues₀ B k + Matrix.SVD.singularValues₀ (A - B) 0 := by
          have hb := h_Bx_norm_bound x hx hx_unit
          linarith

  -- Шаг 5: возведение границы в квадрат даёт оценку ‖Ax‖² для единичного x ∈ W
  have h_combined_sq : ∀ x : EuclideanSpace ℂ n, x ∈ W → ‖x‖ = 1 →
      ‖Matrix.toEuclideanLin A x‖^2 ≤
        (Matrix.SVD.singularValues₀ B k + Matrix.SVD.singularValues₀ (A - B) 0)^2 := by
    intro x hx hx_unit
    have h := h_combined x hx hx_unit
    have h_nonneg_l : 0 ≤ ‖Matrix.toEuclideanLin A x‖ := norm_nonneg _
    have h_nonneg_r : 0 ≤ Matrix.SVD.singularValues₀ B k + Matrix.SVD.singularValues₀ (A - B) 0 := by
      apply add_nonneg
      exact Matrix.SVD.singularValues₀_nonneg B k
      exact Matrix.SVD.singularValues₀_nonneg (A - B) 0
    exact sq_le_sq' (by linarith) h

  -- Шаг 6: для единичного x ∈ W ‖Ax‖² = Re⟨AᴴAx, x⟩ (отношение Рэлея AᴴA)
  have h_rayleigh_AHA : ∀ x : EuclideanSpace ℂ n, ‖x‖ = 1 →
      ‖Matrix.toEuclideanLin A x‖^2 =
        (@inner ℂ (EuclideanSpace ℂ n) _ (Matrix.toEuclideanLin (Aᴴ * A) x) x).re := by
    intro x _hx_unit
    exact CourantFischer.norm_sq_mul_eq_inner_AHA A x

  -- Шаг 7: по Куранту–Фишеру λₖ(AᴴA) ≤ rayleighSup от AᴴA на W
  let hAHA := (posSemidef_conjTranspose_mul_self A).isHermitian
  let k_succ : Fin (Fintype.card n + 1) := ⟨k.val + 1, Nat.add_lt_add_right k.isLt 1⟩

  have h_dim_adjusted : Module.finrank ℂ W = Fintype.card n - k_succ.val + 1 := by
    rw [h_dim_W]
    have h_eq : k_succ.val = k.val + 1 := rfl
    rw [h_eq]
    omega

  have hk_pos : (0 : Fin (Fintype.card n + 1)) < k_succ := by
    simp only [Fin.lt_def, Fin.val_zero]
    exact Nat.zero_lt_succ k.val

  -- Нужно показать, что W имеет ненулевой вектор, чтобы rayleighSup было корректно
  have hW_nonempty : ∃ x : W, x.val ≠ 0 := by
    have h_pos : 0 < Module.finrank ℂ W := by
      rw [h_dim_W]
      exact Nat.sub_pos_of_lt k.isLt
    exact CourantFischer.exists_nonzero_of_finrank_pos W h_pos

  -- Применяем Куранта–Фишера: λₖ(AᴴA) ≤ rayleighSup(AᴴA, W)
  have h_CF := CourantFischer.eigenvalue_le_rayleighSup (Aᴴ * A) hAHA k_succ hk_pos W h_dim_adjusted

  -- Шаг 8: оцениваем rayleighSup(AᴴA, W) величиной (σₖ(B) + σ₁(A-B))²
  have h_rayleighSup_bound : CourantFischer.rayleighSup (Aᴴ * A) hAHA W ≤
      (Matrix.SVD.singularValues₀ B k + Matrix.SVD.singularValues₀ (A - B) 0)^2 := by
    unfold CourantFischer.rayleighSup CourantFischer.rayleighQuotient
    haveI : Nonempty { x : W // x.val ≠ 0 } := by
      obtain ⟨x, hx⟩ := hW_nonempty
      exact ⟨⟨x, hx⟩⟩
    apply ciSup_le
    intro ⟨⟨x, hx_mem⟩, hx_ne⟩
    by_cases hx_norm : ‖x‖ = 0
    · exfalso; exact hx_ne (norm_eq_zero.mp hx_norm)
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr (fun h => hx_ne h)
      let y := (1 / ‖x‖ : ℂ) • x
      have hy_unit : ‖y‖ = 1 := by
        simp only [y, norm_smul, one_div]
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos,
            inv_mul_cancel₀ (ne_of_gt hx_pos)]
      have hy_mem : y ∈ W := Submodule.smul_mem W _ hx_mem

      -- Отношение Рэлея R(x)/‖x‖² = R(y) для единичного y
      have h_scale : (@inner ℂ (EuclideanSpace ℂ n) _ (Matrix.toEuclideanLin (Aᴴ * A) x) x).re / ‖x‖^2 =
          (@inner ℂ (EuclideanSpace ℂ n) _ (Matrix.toEuclideanLin (Aᴴ * A) y) y).re := by
        have hc_ne : (1 / ‖x‖ : ℂ) ≠ 0 := by
          simp only [one_div, ne_eq, inv_eq_zero, Complex.ofReal_eq_zero]
          exact ne_of_gt hx_pos
        have h := CourantFischer.rayleigh_scale_complex (A := Aᴴ * A) hx_ne (1 / ‖x‖ : ℂ) hc_ne
        simp only [y] at hy_unit ⊢
        rw [hy_unit, one_pow, div_one] at h
        exact h.symm

      rw [h_scale]
      -- Re⟨AᴴAy, y⟩ = ‖Ay‖² для единичного y
      rw [← h_rayleigh_AHA y hy_unit]
      -- ‖Ay‖² ≤ (σₖ(B) + σ₁(A-B))²
      exact h_combined_sq y hy_mem hy_unit

  -- Шаг 9: собираем: σₖ(A)² = λₖ(AᴴA) ≤ rayleighSup ≤ (σₖ(B) + σ₁(A-B))²
  have h_sigma_sq : (Matrix.SVD.singularValues₀ A k)^2 = hAHA.eigenvalues₀ k :=
    Matrix.SVD.singularValues₀_sq A k

  -- Граница h_CF по Куранту–Фишеру даёт eigenvalues₀ ⟨k_succ - 1, _⟩ ≤ rayleighSup
  -- Нужно показать eigenvalues₀ ⟨k_succ - 1, _⟩ = eigenvalues₀ k
  have h_index : (⟨k_succ.val - 1, by omega⟩ : Fin (Fintype.card n)) = k := by
    ext; simp only [k_succ]; omega

  have h_eigenvalue_bound : hAHA.eigenvalues₀ k ≤
      (Matrix.SVD.singularValues₀ B k + Matrix.SVD.singularValues₀ (A - B) 0)^2 := by
    rw [← h_index]
    exact le_trans h_CF h_rayleighSup_bound

  -- Шаг 10: извлекаем корень и получаем σₖ(A) ≤ σₖ(B) + σ₁(A-B)
  have h_sq_ineq : (Matrix.SVD.singularValues₀ A k)^2 ≤
      (Matrix.SVD.singularValues₀ B k + Matrix.SVD.singularValues₀ (A - B) 0)^2 := by
    rw [h_sigma_sq]
    exact h_eigenvalue_bound

  have h_nonneg_l : 0 ≤ Matrix.SVD.singularValues₀ A k := Matrix.SVD.singularValues₀_nonneg A k
  have h_nonneg_r : 0 ≤ Matrix.SVD.singularValues₀ B k + Matrix.SVD.singularValues₀ (A - B) 0 := by
    apply add_nonneg
    exact Matrix.SVD.singularValues₀_nonneg B k
    exact Matrix.SVD.singularValues₀_nonneg (A - B) 0

  nlinarith [sq_nonneg (Matrix.SVD.singularValues₀ A k),
             sq_nonneg (Matrix.SVD.singularValues₀ B k + Matrix.SVD.singularValues₀ (A - B) 0)]

omit [Nonempty n] in
/-- Сингулярные значения -M равны сингулярным значениям M: σₖ(-M) = σₖ(M).

Это следует из (-M)ᴴ(-M) = MᴴM. -/
theorem singularValues₀_neg (M : Matrix n n ℂ) (k : Fin (Fintype.card n)) :
    Matrix.SVD.singularValues₀ (-M) k = Matrix.SVD.singularValues₀ M k := by
  unfold Matrix.SVD.singularValues₀
  simp only [conjTranspose_neg, neg_mul, mul_neg, neg_neg]

/-- **Граница возмущения сингулярных значений по Вейлю**:
    |σₖ(A) - σₖ(B)| ≤ σ₁(A - B)

Это ключевое неравенство для Эккарта–Юнга:
- Для матрицы C ранга k: σⱼ(C) = 0 при j ≥ k (сингулярные значения за пределами ранга)
- По этой теореме: σⱼ(Σ) = |σⱼ(Σ) - σⱼ(C)| ≤ σ₁(Σ - C)

Доказательство: применяем `weyl_singularValue_upper_aux` в обе стороны:
- σₖ(A) ≤ σₖ(B) + σ₁(A - B)  ⟹  σₖ(A) - σₖ(B) ≤ σ₁(A - B)
- σₖ(B) ≤ σₖ(A) + σ₁(B - A)  ⟹  σₖ(B) - σₖ(A) ≤ σ₁(A - B)

Вместе: |σₖ(A) - σₖ(B)| ≤ σ₁(A - B) -/
theorem weyl_singularValue_perturbation (A B : Matrix n n ℂ) (k : Fin (Fintype.card n)) :
    |Matrix.SVD.singularValues₀ A k - Matrix.SVD.singularValues₀ B k| ≤
    Matrix.SVD.singularValues₀ (A - B) 0 := by
  rw [abs_le]
  constructor
  · -- -(σ₁(A-B)) ≤ σₖ(A) - σₖ(B)  ⟺  σₖ(B) - σₖ(A) ≤ σ₁(A-B)
    have h := weyl_singularValue_upper_aux B A k
    -- h : σₖ(B) ≤ σₖ(A) + σ₁(B - A)
    -- Нужно: σ₁(B - A) = σ₁(A - B)
    have h_symm : Matrix.SVD.singularValues₀ (B - A) 0 = Matrix.SVD.singularValues₀ (A - B) 0 := by
      -- σ(X) = σ(-X), так как (−X)ᴴ(−X) = XᴴX
      have h_neg : B - A = -(A - B) := (neg_sub A B).symm
      rw [h_neg]
      exact singularValues₀_neg (A - B) 0
    rw [h_symm] at h
    linarith
  · -- σₖ(A) - σₖ(B) ≤ σ₁(A-B)
    have h := weyl_singularValue_upper_aux A B k
    linarith

/-- Возмущение Вейля, применённое к нулевой матрице: σₖ(A) ≤ σ₁(A).

Когда B = 0, все сингулярные значения B равны 0, поэтому σₖ(A) ≤ σₖ(0) + σ₁(A - 0) = σ₁(A). -/
theorem singularValues₀_le_singularValues₀_zero (A : Matrix n n ℂ) (k : Fin (Fintype.card n)) :
    Matrix.SVD.singularValues₀ A k ≤ Matrix.SVD.singularValues₀ A 0 := by
  exact Matrix.SVD.singularValues₀_antitone A (Fin.zero_le k)

/-- Для матрицы нулевого ранга (σⱼ = 0 для всех j) возмущение даёт: σⱼ(A) ≤ σ₁(A - C).

Это конкретная форма, нужная для Эккарта–Юнга, когда C имеет ранг ≤ k и j ≥ k. -/
theorem singularValue_perturbation_zero_at_j (A C : Matrix n n ℂ)
    (j : Fin (Fintype.card n)) (hC : Matrix.SVD.singularValues₀ C j = 0) :
    Matrix.SVD.singularValues₀ A j ≤ Matrix.SVD.singularValues₀ (A - C) 0 := by
  have h := weyl_singularValue_perturbation A C j
  rw [hC, sub_zero, abs_of_nonneg (Matrix.SVD.singularValues₀_nonneg A j)] at h
  exact h

end WeylSingularValue

/-! ## Перемежение сингулярных значений по Томпсону

Теорема Томпсона даёт более сильные границы, чем возмущение Вейля, когда одна матрица
имеет низкий ранг: для rank(B) ≤ r: σ_{i+r}(A) ≤ σ_i(A + B).
-/

section ThompsonInterlacing

omit [Nonempty n] in
/-- Вспомогательная лемма: на ядре B линейные отображения A и A + B совпадают. -/
theorem toEuclideanLin_eq_on_ker (A B : Matrix n n ℂ) (x : EuclideanSpace ℂ n)
    (hx : B.mulVec (WithLp.equiv 2 (n → ℂ) x) = 0) :
    Matrix.toEuclideanLin (A + B) x = Matrix.toEuclideanLin A x := by
  simp
  have h : B *ᵥ x.ofLp = 0 := hx
  have h0 : Matrix.toEuclideanLin B x = 0 := by
    have hdef : Matrix.toEuclideanLin B x
        = WithLp.toLp (p := 2) (B *ᵥ x.ofLp) := rfl
    rw [hdef, h]
    rfl
  rw [h0]

omit [Nonempty n] in
/-- Вспомогательная лемма: норма (A + B)x равна ‖Ax‖, когда Bx = 0. -/
theorem norm_add_eq_on_ker (A B : Matrix n n ℂ) (x : EuclideanSpace ℂ n)
    (hx : B.mulVec (WithLp.equiv 2 (n → ℂ) x) = 0) :
    ‖Matrix.toEuclideanLin (A + B) x‖ = ‖Matrix.toEuclideanLin A x‖ := by
  rw [toEuclideanLin_eq_on_ker A B x hx]

omit [Nonempty n] in
/-- Ядро toEuclideanLin C имеет размерность не меньше n - rank(C).
    Это ключевая размерностная граница для перемежения Томпсона. -/
lemma finrank_ker_toEuclideanLin_ge' (C : Matrix n n ℂ) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin C)) ≥ Fintype.card n - C.rank := by
  have h_rn := LinearMap.finrank_range_add_finrank_ker
    (Matrix.toEuclideanLin C : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n)
  have h_domain : Module.finrank ℂ (EuclideanSpace ℂ n) = Fintype.card n := finrank_euclideanSpace
  rw [h_domain] at h_rn
  have h_rank_eq : C.rank = Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin C)) := by
    rw [C.rank_eq_finrank_range_toLin (Pi.basisFun ℂ n) (Pi.basisFun ℂ n),
      Matrix.toLin_eq_toLin', Matrix.toLin'_apply']
    let e : (n → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ n := (WithLp.linearEquiv 2 ℂ (n → ℂ)).symm
    have h_range : LinearMap.range (Matrix.toEuclideanLin C) =
        Submodule.map e.toLinearMap (LinearMap.range C.mulVecLin) := by
      ext x
      simp only [LinearMap.mem_range, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
      constructor
      · rintro ⟨v, hv⟩
        use C.mulVecLin (e.symm v)
        refine ⟨⟨e.symm v, rfl⟩, ?_⟩
        rw [← hv]
        rfl
      · rintro ⟨y, ⟨w, hw⟩, hy⟩
        use e w
        simp only [Matrix.mulVecLin_apply] at hw ⊢
        rw [← hy, ← hw]
        rfl
    rw [h_range]
    exact (Submodule.equivMapOfInjective e.toLinearMap e.injective
      (LinearMap.range C.mulVecLin)).finrank_eq
  set a := Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin C)) with ha
  set b := Module.finrank ℂ
      (LinearMap.ker (Matrix.toEuclideanLin C : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n))
    with hb
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- **Неравенство перемежения сингулярных значений Томпсона**

Для матриц A, B с rank(B) ≤ r:
  σ_{i+r}(A) ≤ σ_i(A + B)

Доказательство использует характеризацию макс-мин по Куранту–Фишеру:
  σ_k(M)² = max_{dim V = k+1} min_{x ∈ V, ‖x‖=1} ‖Mx‖²

Для оптимального V*, дающего σ_{i+r}(A), и любого (n-i)-мерного W из σ_i(A+B):
- dim(V*) = i + r + 1
- dim(W) = n - i
- dim(ker B) ≥ n - r
- По Грассману: dim(V* ∩ W ∩ ker B) ≥ (i+r+1) + (n-i) + (n-r) - 2n = 1

Значит, существует x ∈ V* ∩ W ∩ ker B с ‖x‖ = 1:
- ‖(A+B)x‖ = ‖Ax‖ (так как x ∈ ker B)
- ‖Ax‖ ≥ σ_{i+r}(A) (так как x ∈ V* и V* даёт макс-мин)
- max_{x ∈ W} ‖(A+B)x‖ ≥ ‖(A+B)x‖ ≥ σ_{i+r}(A)

Беря минимум по W: σ_i(A+B) ≥ σ_{i+r}(A)
-/
theorem thompson_interlacing (A B : Matrix n n ℂ) (r : ℕ) (hr : B.rank ≤ r)
    (i : Fin (Fintype.card n)) (hi : i.val + r < Fintype.card n) :
    Matrix.SVD.singularValues₀ A ⟨i.val + r, hi⟩ ≤ Matrix.SVD.singularValues₀ (A + B) i := by
  -- Ключевой индекс: j = i + r
  let j : Fin (Fintype.card n) := ⟨i.val + r, hi⟩

  -- Подготовка: работаем с квадратами сингулярных значений
  -- через собственные значения A^H A и (A+B)^H(A+B)
  let hAHA := (posSemidef_conjTranspose_mul_self A).isHermitian
  let hApBHA := (posSemidef_conjTranspose_mul_self (A + B)).isHermitian

  -- (j+1)-мерное "головное" собственное подпространство V* матрицы A^H A
  -- Это оболочка собственных векторов u₀, ..., u_j для j+1 наибольших собственных значений
  let V_star := CourantFischer.eigenvectorSpanHead hAHA ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩

  have hV_dim : Module.finrank ℂ V_star = j.val + 1 :=
    CourantFischer.finrank_eigenvectorSpanHead (Aᴴ * A) hAHA ⟨j.val + 1, _⟩

  -- Ядро B имеет размерность ≥ n - r
  let KerB := LinearMap.ker (Matrix.toEuclideanLin B)

  have hKer_dim : Module.finrank ℂ KerB ≥ Fintype.card n - r := by
    have h := finrank_ker_toEuclideanLin_ge' B
    calc Module.finrank ℂ KerB
      ≥ Fintype.card n - B.rank := h
      _ ≥ Fintype.card n - r := by omega

  -- План: для мин-макс формы σ_i(A+B)² нужно показать:
  -- для ЛЮБОГО (n-i)-мерного подпространства W sup по W от ‖(A+B)x‖² ≥ σ_j(A)²
  --
  -- Доказываем, показав, что V* ∩ W ∩ ker(B) непусто (подсчёт размерностей),
  -- и для любого единичного x из этого пересечения: ‖(A+B)x‖ = ‖Ax‖ ≥ σ_j(A)

  -- Доказываем неравенство возведением в квадрат (обе части неотрицательны)
  have h_nonneg_l : 0 ≤ Matrix.SVD.singularValues₀ A j := Matrix.SVD.singularValues₀_nonneg A j
  have h_nonneg_r : 0 ≤ Matrix.SVD.singularValues₀ (A + B) i := Matrix.SVD.singularValues₀_nonneg (A + B) i

  -- Достаточно показать неравенство для квадратов
  -- σ_j(A) ≤ σ_i(A+B) ⟺ σ_j(A)² ≤ σ_i(A+B)² (обе величины неотрицательны)
  have h_sq_iff : Matrix.SVD.singularValues₀ A j ≤ Matrix.SVD.singularValues₀ (A + B) i ↔
      (Matrix.SVD.singularValues₀ A j)^2 ≤ (Matrix.SVD.singularValues₀ (A + B) i)^2 := by
    constructor
    · intro h
      exact sq_le_sq' (by linarith) h
    · intro h
      nlinarith [sq_nonneg (Matrix.SVD.singularValues₀ A j),
                 sq_nonneg (Matrix.SVD.singularValues₀ (A + B) i)]

  rw [h_sq_iff]

  -- Переходим к неравенству для собственных значений через singularValues₀_sq
  have h_sq_A : (Matrix.SVD.singularValues₀ A j)^2 = hAHA.eigenvalues₀ j :=
    Matrix.SVD.singularValues₀_sq A j
  have h_sq_AB : (Matrix.SVD.singularValues₀ (A + B) i)^2 = hApBHA.eigenvalues₀ i :=
    Matrix.SVD.singularValues₀_sq (A + B) i

  rw [h_sq_A, h_sq_AB]

  -- Используем мин-макс для (A+B)^H(A+B): λ_i = inf_{dim W = n-i} sup R_{(A+B)^H(A+B)}(W)
  -- По eigenvalue_le_rayleighSup λ_i ≤ rayleighSup на любом (n-i)-мерном подпространстве

  -- Построим конкретное подпространство, где rayleighSup можно оценить снизу

  -- Хвостовое собственное подпространство (A+B)^H(A+B) размерности n - i
  let TailAB := CourantFischer.eigenvectorSpanTail hApBHA i

  have hTail_dim : Module.finrank ℂ TailAB = Fintype.card n - i.val :=
    CourantFischer.finrank_eigenvectorSpanTail ((A + B)ᴴ * (A + B)) hApBHA i

  -- Ключевая проверка размерностей для тройного пересечения
  -- dim(V*) + dim(TailAB) + dim(KerB) = (j+1) + (n-i) + (≥ n-r)
  --                                   = (i+r+1) + (n-i) + (≥ n-r)
  --                                   ≥ 2n + 1

  -- Сначала пересекаем V* с KerB
  -- dim(V* ∩ KerB) ≥ dim(V*) + dim(KerB) - n = (j+1) + (n-r) - n = i + 1

  have h_sum_VK : Module.finrank ℂ V_star + Module.finrank ℂ KerB > Module.finrank ℂ (EuclideanSpace ℂ n) := by
    rw [hV_dim, finrank_euclideanSpace]
    have hKer_ge := hKer_dim
    calc (j.val + 1) + Module.finrank ℂ KerB
      ≥ (j.val + 1) + (Fintype.card n - r) := Nat.add_le_add_left hKer_ge (j.val + 1)
      _ = (i.val + r + 1) + (Fintype.card n - r) := rfl
      _ > Fintype.card n := by omega

  -- Получаем пересечение V* ∩ KerB
  let V_K := V_star ⊓ KerB

  have hVK_pos : 0 < Module.finrank ℂ V_K := by
    have h := CourantFischer.finrank_inf_ge_of_sum_gt V_star KerB h_sum_VK
    rw [hV_dim, finrank_euclideanSpace] at h
    have hKer_ge := hKer_dim
    -- h : dim V_K ≥ (j.val + 1) + dim KerB - n
    -- hKer_ge : dim KerB ≥ n - r
    -- Цель: 0 < dim V_K
    -- Имеем: dim V_K ≥ (j+1) + (n-r) - n = j+1-r = i+r+1-r = i+1 > 0
    have h_lb : (j.val + 1) + (Fintype.card n - r) - Fintype.card n ≤
        (j.val + 1) + Module.finrank ℂ KerB - Fintype.card n := by
      apply Nat.sub_le_sub_right
      exact Nat.add_le_add_left hKer_ge (j.val + 1)
    have h_pos : 0 < (j.val + 1) + (Fintype.card n - r) - Fintype.card n := by
      have hj_eq : j.val = i.val + r := rfl
      have hr_le : r ≤ Fintype.card n := by
        have : i.val + r < Fintype.card n := hi
        omega
      -- (j+1) + (n-r) - n = (i+r+1) + (n-r) - n = i + 1 > 0
      have h_simplify : (j.val + 1) + (Fintype.card n - r) - Fintype.card n = i.val + 1 := by
        rw [hj_eq]; omega
      rw [h_simplify]
      omega
    calc 0 < (j.val + 1) + (Fintype.card n - r) - Fintype.card n := h_pos
      _ ≤ (j.val + 1) + Module.finrank ℂ KerB - Fintype.card n := h_lb
      _ ≤ Module.finrank ℂ ↥V_K := h

  -- Теперь пересекаем (V* ∩ KerB) с TailAB
  -- Нужно: dim(V_K) + dim(TailAB) > n

  have h_sum_final : Module.finrank ℂ V_K + Module.finrank ℂ TailAB > Module.finrank ℂ (EuclideanSpace ℂ n) := by
    rw [hTail_dim, finrank_euclideanSpace]
    have h := CourantFischer.finrank_inf_ge_of_sum_gt V_star KerB h_sum_VK
    rw [hV_dim, finrank_euclideanSpace] at h
    have hKer_ge := hKer_dim
    -- h : dim V_K ≥ (j+1) + dim KerB - n
    -- Цель: dim V_K + (n - i) > n
    have h_vk_lb : Module.finrank ℂ V_K ≥ (j.val + 1) + (Fintype.card n - r) - Fintype.card n := by
      have h_lb : (j.val + 1) + (Fintype.card n - r) ≤ (j.val + 1) + Module.finrank ℂ KerB := by
        exact Nat.add_le_add_left hKer_ge (j.val + 1)
      have h_sub_le : (j.val + 1) + (Fintype.card n - r) - Fintype.card n ≤
          (j.val + 1) + Module.finrank ℂ KerB - Fintype.card n := by
        apply Nat.sub_le_sub_right h_lb
      exact le_trans h_sub_le h
    have : j.val = i.val + r := rfl
    -- Вычисляем нижнюю границу: (i+r+1) + (n-r) - n = i + 1
    have h_simplify : (j.val + 1) + (Fintype.card n - r) - Fintype.card n = i.val + 1 := by
      rw [this]
      have hr_le : r ≤ Fintype.card n := by
        have : i.val + r < Fintype.card n := hi
        omega
      omega
    rw [h_simplify] at h_vk_lb
    -- h_vk_lb : dim V_K ≥ i + 1
    -- Цель: dim V_K + (n - i) > n
    -- (i+1) + (n-i) = n + 1 > n ✓
    have hi_lt : i.val < Fintype.card n := i.isLt
    omega

  -- Берём ненулевой вектор из тройного пересечения
  obtain ⟨x, hx_ne, hx_VK, hx_Tail⟩ := CourantFischer.exists_nonzero_in_intersection V_K TailAB h_sum_final

  -- x лежит в V*, KerB и TailAB
  have hx_Vstar : x ∈ V_star := (Submodule.mem_inf.mp hx_VK).1
  have hx_KerB : x ∈ KerB := (Submodule.mem_inf.mp hx_VK).2

  -- Нормируем x до единичного вектора
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  let y := (1 / ‖x‖ : ℂ) • x

  have hy_unit : ‖y‖ = 1 := by
    simp only [y, norm_smul, one_div]
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos,
        inv_mul_cancel₀ (ne_of_gt hx_pos)]

  have hy_Vstar : y ∈ V_star := Submodule.smul_mem V_star _ hx_Vstar
  have hy_KerB : y ∈ KerB := Submodule.smul_mem KerB _ hx_KerB
  have hy_Tail : y ∈ TailAB := Submodule.smul_mem TailAB _ hx_Tail

  -- Ключевое свойство: на ker(B) ‖(A+B)y‖ = ‖Ay‖
  have h_eq_norm : ‖Matrix.toEuclideanLin (A + B) y‖ = ‖Matrix.toEuclideanLin A y‖ := by
    apply norm_add_eq_on_ker A B y
    -- Нужно: B · y = 0 в виде B.mulVec (WithLp.equiv 2 (n → ℂ)) y = 0
    have h_mem : y ∈ LinearMap.ker (Matrix.toEuclideanLin B) := hy_KerB
    simp only [LinearMap.mem_ker, toEuclideanLin_apply] at h_mem
    -- h_mem : WithLp.toLp 2 (B.mulVec y.ofLp) = 0 (в EuclideanSpace)
    -- Цель: B.mulVec ((WithLp.equiv 2 (n → ℂ)) y) = 0 (в n → ℂ)
    show B.mulVec ((WithLp.equiv 2 (n → ℂ)) y) = 0
    have h_ofLp : (WithLp.equiv 2 (n → ℂ)) y = y.ofLp := rfl
    rw [h_ofLp]
    -- Из h_mem : WithLp.toLp 2 (B.mulVec y.ofLp) = 0
    -- Так как WithLp.toLp 2 = (WithLp.equiv 2 _).symm, это значит
    -- (WithLp.equiv 2 _).symm (B.mulVec y.ofLp) = 0
    -- Применяя (WithLp.equiv 2 _) к обеим частям:
    -- B.mulVec y.ofLp = (WithLp.equiv 2 _) 0 = 0
    have h_mem' : WithLp.toLp 2 (B *ᵥ y.ofLp) = 0 := by
      have hdef : Matrix.toEuclideanLin B y = WithLp.toLp 2 (B *ᵥ y.ofLp) := rfl
      rw [← hdef]; exact h_mem
    have h_eq : WithLp.toLp 2 (B.mulVec y.ofLp) = WithLp.toLp 2 (0 : n → ℂ) := by
      rw [h_mem']; rfl
    have h_inj : Function.Injective (WithLp.toLp 2 : (n → ℂ) → WithLp 2 (n → ℂ)) :=
      (WithLp.equiv 2 (n → ℂ)).symm.injective
    exact h_inj h_eq

  -- Для y ∈ V* (головное подпространство A^H A) с ‖y‖ = 1:
  -- Отношение Рэлея R_{A^H A}(y) ≥ λ_j(A^H A) = σ_j(A)²
  -- И R_{A^H A}(y) = ‖Ay‖²

  have h_rayleigh_lower : ‖Matrix.toEuclideanLin A y‖^2 ≥ hAHA.eigenvalues₀ j := by
    -- ‖Ay‖² = Re⟨A^H A y, y⟩
    have h_eq := CourantFischer.norm_sq_mul_eq_inner_AHA A y
    rw [h_eq]
    -- y ∈ eigenvectorSpanHead означает R(y) ≥ λ_j
    have hj_bound : j.val + 1 < Fintype.card n + 1 := Nat.add_lt_add_right j.isLt 1
    have hk : (0 : Fin (Fintype.card n + 1)) < ⟨j.val + 1, hj_bound⟩ := by
      simp only [Fin.lt_def, Fin.val_zero]
      omega
    have h_ge := CourantFischer.rayleigh_ge_on_eigenvectorSpanHead (Aᴴ * A) hAHA
      ⟨j.val + 1, hj_bound⟩ hk y hy_unit hy_Vstar
    -- Индекс в rayleigh_ge_on_eigenvectorSpanHead равен k-1 = (j+1)-1 = j
    -- h_ge : R(y) ≥ eigenvalues₀ ⟨(j+1) - 1, _⟩ = eigenvalues₀ j
    convert h_ge using 2
    · congr 1

  -- Для y ∈ TailAB (хвостовое подпространство (A+B)^H(A+B)) с ‖y‖ = 1:
  -- Отношение Рэлея R_{(A+B)^H(A+B)}(y) ≤ λ_i((A+B)^H(A+B)) = σ_i(A+B)²
  -- И R_{(A+B)^H(A+B)}(y) = ‖(A+B)y‖²

  have h_rayleigh_upper : ‖Matrix.toEuclideanLin (A + B) y‖^2 ≤ hApBHA.eigenvalues₀ i := by
    -- ‖(A+B)y‖² = Re⟨(A+B)^H(A+B) y, y⟩
    have h_eq := CourantFischer.norm_sq_mul_eq_inner_AHA (A + B) y
    rw [h_eq]
    -- y ∈ eigenvectorSpanTail означает R(y) ≤ λ_i
    exact CourantFischer.rayleigh_le_on_eigenvectorSpanTail ((A + B)ᴴ * (A + B)) hApBHA i y hy_unit hy_Tail

  -- Цепочка: σ_j(A)² = hAHA.eigenvalues₀ j ≤ ‖Ay‖² = ‖(A+B)y‖²
  -- ≤ hApBHA.eigenvalues₀ i = σ_i(A+B)²
  calc hAHA.eigenvalues₀ j
      ≤ ‖Matrix.toEuclideanLin A y‖^2 := h_rayleigh_lower
    _ = ‖Matrix.toEuclideanLin (A + B) y‖^2 := by rw [h_eq_norm]
    _ ≤ hApBHA.eigenvalues₀ i := h_rayleigh_upper

/-- **Перемежение Томпсона для вычитания низкого ранга**

Для матриц A, C с rank(C) ≤ k:
  σⱼ(A) ≤ σⱼ₋ₖ(A - C)  при j ≥ k

Это форма, нужная для Эккарта–Юнга: хвостовые сингулярные значения A
ограничены ведущими сингулярными значениями A - C.

Доказательство: применяем thompson_interlacing с M = A, N = -C:
  σ_{i+k}(A) ≤ σᵢ(A + (-C)) = σᵢ(A - C), когда rank(-C) = rank(C) ≤ k
  При j = i + k (то есть i = j - k): σⱼ(A) ≤ σⱼ₋ₖ(A - C) ✓
-/
theorem interlacing_low_rank_subtraction (A C : Matrix n n ℂ) (k : ℕ)
    (hC : C.rank ≤ k) (j : Fin (Fintype.card n)) (hj : k ≤ j.val) :
    Matrix.SVD.singularValues₀ A j ≤
    Matrix.SVD.singularValues₀ (A - C) ⟨j.val - k, by omega⟩ := by
  -- (-C).rank = C.rank, так как взятие противоположного знака — биекция
  have h_neg_rank : (-C).rank ≤ k := by
    have h : (-C).rank = C.rank := by
      have h1 : (-1 : ℂ) ∈ nonZeroDivisors ℂ := by
        simp
      rw [show (-C : Matrix n n ℂ) = (-1 : ℂ) • C by ext i j; simp [Matrix.smul_apply]]
      exact rank_smul_of_mem_nonZeroDivisors C h1
    exact h ▸ hC
  let i : Fin (Fintype.card n) := ⟨j.val - k, by omega⟩
  have h_i_plus_k : i.val + k = j.val := Nat.sub_add_cancel hj
  have hi : i.val + k < Fintype.card n := h_i_plus_k ▸ j.isLt
  have h_idx_eq : (⟨i.val + k, hi⟩ : Fin (Fintype.card n)) = j := Fin.ext h_i_plus_k
  calc Matrix.SVD.singularValues₀ A j
      = Matrix.SVD.singularValues₀ A ⟨i.val + k, hi⟩ := by rw [h_idx_eq]
    _ ≤ Matrix.SVD.singularValues₀ (A + (-C)) i := thompson_interlacing A (-C) k h_neg_rank i hi
    _ = Matrix.SVD.singularValues₀ (A - C) i := by rw [sub_eq_add_neg]

/-- Вариант перемежения с явными границами индексов для применений к Эккарту–Юнгу. -/
theorem interlacing_for_eckart_young (A C : Matrix n n ℂ) (k : ℕ)
    (hC : C.rank ≤ k) (j : ℕ) (hj_ge : k ≤ j) (hj_lt : j < Fintype.card n) :
    Matrix.SVD.singularValues₀ A ⟨j, hj_lt⟩ ≤
    Matrix.SVD.singularValues₀ (A - C) ⟨j - k, by omega⟩ :=
  interlacing_low_rank_subtraction A C k hC ⟨j, hj_lt⟩ hj_ge

end ThompsonInterlacing

end Matrix.WeylInequality

end Hagi.External.Flywheel
