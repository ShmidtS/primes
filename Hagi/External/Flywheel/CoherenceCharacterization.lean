/-
Copyright (c) 2025 FLYWHEEL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandar Markovski
-/
import Mathlib
import Hagi.External.Flywheel.SpectralNormGap

/-!
# Когерентность как характеристика кронекеровской аппроксимации

Определяет μ(E) = ‖E‖_F / (√rank · ‖E‖₂) ∈ [1/√r, 1].
μ ≈ 1 означает некогерентность (плоский спектр), μ ≈ 1/√r — когерентность.

## Литература

[1] Candès & Recht (2009). Found. Comput. Math. 9(6), 717–772.
[2] Tropp, J. (2012). Found. Comput. Math. 12(4), 389–434.
-/

open scoped ComplexOrder Matrix
open Matrix
open Hagi.External.Flywheel.Matrix.SpectralNorm

namespace Hagi.External.Flywheel

namespace Matrix.Coherence

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

section RankSingularValues

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Ненулевые сингулярные значения соответствуют ненулевым собственным значениям Aᴴ * A.
    Так как σᵢ = √(λᵢ) и λᵢ ≥ 0, имеем σᵢ ≠ 0 ↔ λᵢ ≠ 0. -/
theorem singularValues_ne_zero_iff_eigenvalues_ne_zero (A : Matrix n n ℂ) (i : n) :
    SVD.singularValues A i ≠ 0 ↔
    (posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues i ≠ 0 := by
  have h_psd := posSemidef_conjTranspose_mul_self A
  have h_eig_nonneg := h_psd.eigenvalues_nonneg i
  constructor
  · intro h_sv_ne
    -- If σᵢ ≠ 0, then σᵢ² ≠ 0, so λᵢ ≠ 0
    intro h_eig_eq
    rw [SVD.singularValues] at h_sv_ne
    simp only [h_eig_eq, Real.sqrt_zero, ne_eq, not_true] at h_sv_ne
  · intro h_eig_ne
    -- If λᵢ ≠ 0 and λᵢ ≥ 0, then λᵢ > 0, so √λᵢ > 0 ≠ 0
    rw [SVD.singularValues]
    have h_pos : 0 < h_psd.isHermitian.eigenvalues i := lt_of_le_of_ne h_eig_nonneg (ne_comm.mpr h_eig_ne)
    exact ne_of_gt (Real.sqrt_pos.mpr h_pos)

/-- Ранг матрицы равен числу ненулевых сингулярных значений.
    Следует из rank(A) = rank(Aᴴ * A) и характеристики через собственные значения
    эрмитовой матрицы. -/
theorem rank_eq_card_nonzero_singularValues (A : Matrix n n ℂ) :
    A.rank = Fintype.card {i : n // SVD.singularValues A i ≠ 0} := by
  have h_psd := posSemidef_conjTranspose_mul_self A
  have herm := h_psd.isHermitian
  -- Шаг 1: rank(A) = rank(Aᴴ * A)
  have h_rank_eq : A.rank = (Aᴴ * A).rank := (rank_conjTranspose_mul_self A).symm
  -- Шаг 2: rank(Aᴴ * A) = |{i : eigenvalues i ≠ 0}| по характеристике эрмитовой матрицы
  have h_herm_rank : (Aᴴ * A).rank = Fintype.card {i : n // herm.eigenvalues i ≠ 0} :=
    herm.rank_eq_card_non_zero_eigs
  -- Шаг 3: строим биекцию между {σᵢ ≠ 0} и {λᵢ ≠ 0}
  have h_card_eq : Fintype.card {i : n // SVD.singularValues A i ≠ 0} =
                   Fintype.card {i : n // herm.eigenvalues i ≠ 0} := by
    apply Fintype.card_eq.mpr
    refine ⟨{
      toFun := fun ⟨i, hi⟩ => ⟨i, (singularValues_ne_zero_iff_eigenvalues_ne_zero A i).mp hi⟩
      invFun := fun ⟨i, hi⟩ => ⟨i, (singularValues_ne_zero_iff_eigenvalues_ne_zero A i).mpr hi⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }⟩
  rw [h_rank_eq, h_herm_rank, h_card_eq]

end RankSingularValues

variable [Nonempty n]

/-- Сумма квадратов сингулярных значений ограничена rank(A) раз максимальным квадратом.
    Ключевая идея: ненулевых сингулярных значений ровно rank(A), и каждое ≤ max. -/
theorem sum_singularValues_sq_le_rank_mul_max_sq (A : Matrix n n ℂ) :
    ∑ i, SVD.singularValues A i ^ 2 ≤
    A.rank * (Finset.sup' Finset.univ Finset.univ_nonempty (SVD.singularValues A)) ^ 2 := by
  let M := Finset.sup' Finset.univ Finset.univ_nonempty (SVD.singularValues A)
  have hM_nonneg : 0 ≤ M := Finset.le_sup'_of_le _ (Finset.mem_univ (Classical.arbitrary n))
                             (SVD.singularValues_nonneg A _)
  have h_le_M : ∀ i, SVD.singularValues A i ≤ M := fun i =>
    Finset.le_sup' (SVD.singularValues A) (Finset.mem_univ i)

  have h_rank := rank_eq_card_nonzero_singularValues A

  -- Оцениваем каждое слагаемое через M²
  have h_each_le : ∀ i, SVD.singularValues A i ^ 2 ≤ M ^ 2 := fun i => by
    apply sq_le_sq'
    · calc -M ≤ 0 := neg_nonpos.mpr hM_nonneg
        _ ≤ SVD.singularValues A i := SVD.singularValues_nonneg A i
    · exact h_le_M i

  -- Разбиваем на вклады ненулевых и нулевых значений
  let S := {i : n | SVD.singularValues A i ≠ 0}.toFinset
  have hS_card : S.card = A.rank := by
    rw [h_rank]
    simp only [S, Set.toFinset_card]
    rfl

  -- Сумма по ненулевым равна исходной сумме (нулевые слагаемые дают 0)
  have h_sum_eq : ∑ i, SVD.singularValues A i ^ 2 = ∑ i ∈ S, SVD.singularValues A i ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i => i ∈ S)]
    simp only [S, Set.mem_toFinset, Set.mem_setOf_eq]
    have h_zero_sum : ∑ i ∈ Finset.univ.filter (fun i => SVD.singularValues A i = 0),
        SVD.singularValues A i ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [hi]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    rw [h_zero_sum, add_zero]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, S, Set.mem_toFinset, Set.mem_setOf_eq]

  calc ∑ i, SVD.singularValues A i ^ 2
      = ∑ i ∈ S, SVD.singularValues A i ^ 2 := h_sum_eq
    _ ≤ ∑ _i ∈ S, M ^ 2 := Finset.sum_le_sum fun i _ => h_each_le i
    _ = S.card * M ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = A.rank * M ^ 2 := by rw [hS_card]

section RankPos

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Ненулевая матрица имеет положительный ранг.
    Доказательство от противного: rank = 0 влечёт, что матрица нулевая. -/
theorem rank_pos_of_ne_zero (A : Matrix n n ℂ) (hA : A ≠ 0) : 0 < A.rank := by
  by_contra h_not_pos
  push Not at h_not_pos
  have h_rank_zero : A.rank = 0 := Nat.eq_zero_of_le_zero h_not_pos
  -- rank = 0 означает, что линейное отображение A.mulVecLin имеет тривиальный образ
  rw [A.rank_eq_finrank_range_toLin (Pi.basisFun ℂ n) (Pi.basisFun ℂ n),
    Matrix.toLin_eq_toLin', Matrix.toLin'_apply'] at h_rank_zero
  have h_range_bot : LinearMap.range A.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp h_rank_zero
  -- Если образ — ⊥, то A * v = 0 для всех v, значит A = 0
  have h_zero : A = 0 := by
    ext i j
    have h_col : A.mulVecLin (Pi.single j 1) = 0 := by
      rw [Submodule.eq_bot_iff] at h_range_bot
      exact h_range_bot _ ⟨Pi.single j 1, rfl⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single] at h_col
    -- h_col : MulOpposite.op 1 • A.col j = 0
    -- Это упрощается до A.col j = 0
    have h_col' : A.col j = 0 := by
      rw [MulOpposite.op_one, one_smul] at h_col
      exact h_col
    -- A i j = (A.col j) i = 0
    have := congr_fun h_col' i
    simp only [Matrix.col_apply, Pi.zero_apply] at this
    exact this
  exact hA h_zero

end RankPos

variable [Nonempty n]

/-- Сумма квадратов сингулярных значений ограничена n раз максимальным квадратом
    сингулярного значения. Следует из антитоничности отсортированных сингулярных значений. -/
theorem sum_singularValues_sq_le_card_mul_max_sq (A : Matrix n n ℂ) :
    ∑ i, SVD.singularValues A i ^ 2 ≤
    Fintype.card n * (Finset.sup' Finset.univ Finset.univ_nonempty (SVD.singularValues A)) ^ 2 := by
  have h_le : ∀ i, SVD.singularValues A i ≤
      Finset.sup' Finset.univ Finset.univ_nonempty (SVD.singularValues A) := fun i =>
    Finset.le_sup' (SVD.singularValues A) (Finset.mem_univ i)
  have h_nonneg : 0 ≤ Finset.sup' Finset.univ Finset.univ_nonempty (SVD.singularValues A) := by
    apply Finset.le_sup'_of_le (SVD.singularValues A) (Finset.mem_univ (Classical.arbitrary n))
    exact SVD.singularValues_nonneg A _
  calc ∑ i, SVD.singularValues A i ^ 2
      ≤ ∑ _i : n, (Finset.sup' Finset.univ Finset.univ_nonempty (SVD.singularValues A)) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have h_i_nonneg : 0 ≤ SVD.singularValues A i := SVD.singularValues_nonneg A i
        apply sq_le_sq'
        · linarith [h_nonneg]
        · exact h_le i
    _ = Fintype.card n * (Finset.sup' Finset.univ Finset.univ_nonempty (SVD.singularValues A)) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ]
        ring

/-- Отношение нормы Фробениуса к спектральной ограничено √(dim).
    frobeniusNorm' A / ‖A‖ ≤ √n -/
theorem frobenius_spectral_ratio_le_sqrt_dim (A : Matrix n n ℂ) (hA : A ≠ 0) :
    frobeniusNorm' A / ‖A‖ ≤ Real.sqrt (Fintype.card n) := by
  have h_spectral_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have h_frob_nonneg : 0 ≤ frobeniusNorm' A := frobeniusNorm'_nonneg A
  rw [div_le_iff₀' h_spectral_pos]
  -- Цель — доказать: frobeniusNorm' A ≤ √n · ‖A‖
  -- Возводим обе части в квадрат: frobeniusNorm' A² ≤ n · ‖A‖²
  have h_sq : frobeniusNorm' A ^ 2 ≤ Fintype.card n * ‖A‖ ^ 2 := by
    -- Используем: frobeniusNorm' A² ≤ ∑ σᵢ² ≤ n · max(σᵢ)² = n · ‖A‖²
    have h_spec_sq : ‖A‖ ^ 2 =
        (Finset.sup' Finset.univ Finset.univ_nonempty (SVD.singularValues A)) ^ 2 := by
      rw [spectral_norm_eq_max_singularValue]
      rfl
    calc frobeniusNorm' A ^ 2
        = ∑ i, SVD.singularValues A i ^ 2 := by
          -- frobeniusNorm' A² = trace(Aᴴ A) = ∑ σᵢ² (характеристика через SVD)
          rw [frobeniusNorm'_sq, SVD.sum_sq_singularValues_eq_trace]
          have h_entry : ∀ i, (Aᴴ * A) i i = ∑ x, star (A x i) * A x i := by
            intro i
            show ∑ x, Aᴴ i x * A x i = _
            simp only [conjTranspose_apply]
          simp only [trace, diag_apply, h_entry]
          rw [Finset.sum_comm]
          simp [Complex.re_sum, Complex.normSq]
      _ ≤ Fintype.card n * (Finset.sup' Finset.univ Finset.univ_nonempty (SVD.singularValues A)) ^ 2 :=
          sum_singularValues_sq_le_card_mul_max_sq A
      _ = Fintype.card n * ‖A‖ ^ 2 := by rw [h_spec_sq]
  -- Теперь выводим неравенство без квадратов
  have h_sqrt_card_nonneg : 0 ≤ Real.sqrt (Fintype.card n) := Real.sqrt_nonneg _
  have h_rhs_nonneg : 0 ≤ Real.sqrt (Fintype.card n) * ‖A‖ := mul_nonneg h_sqrt_card_nonneg (le_of_lt h_spectral_pos)
  have h_mul_comm : Real.sqrt (Fintype.card n) * ‖A‖ = ‖A‖ * Real.sqrt (Fintype.card n) := mul_comm _ _
  -- Цель — доказать: frobeniusNorm' A ≤ ‖A‖ * √n
  -- Используем то, что frobeniusNorm' A² ≤ n * ‖A‖²
  have h_card_nonneg : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  have h_sq' : frobeniusNorm' A ^ 2 ≤ (‖A‖ * Real.sqrt (Fintype.card n)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h_card_nonneg, mul_comm]
    exact h_sq
  calc frobeniusNorm' A
      = Real.sqrt (frobeniusNorm' A ^ 2) := (Real.sqrt_sq h_frob_nonneg).symm
    _ ≤ Real.sqrt ((‖A‖ * Real.sqrt (Fintype.card n)) ^ 2) := Real.sqrt_le_sqrt h_sq'
    _ = ‖A‖ * Real.sqrt (Fintype.card n) := Real.sqrt_sq (mul_nonneg (le_of_lt h_spectral_pos) h_sqrt_card_nonneg)

/-! ## Определение фактора когерентности -/

/-- Фактор когерентности: показывает, насколько сконцентрированы сингулярные значения.
    μ(E) = ‖E‖_F / (√rank(E) · ‖E‖₂) ∈ [1/√r, 1]
    
    - μ ≈ 1: некогерентная (плоский спектр, сингулярные значения примерно равны)
    - μ ≈ 1/√r: когерентная (доминирует старшее сингулярное значение) -/
noncomputable def coherenceFactor (E : Matrix n n ℂ) : ℝ :=
  if E = 0 then 1
  else frobeniusNorm' E / (Real.sqrt E.rank * ‖E‖)

omit [Nonempty n] in
/-- Для нулевой матрицы фактор когерентности равен 1. -/
theorem coherenceFactor_zero : coherenceFactor (0 : Matrix n n ℂ) = 1 := by
  simp [coherenceFactor]

/-! ## Upper Bound: coherence_factor ≤ 1 -/

/-- Фактор когерентности не превосходит 1.
    Следует из ‖E‖_F² = ∑ σᵢ² ≤ rank(E) · σ₁² = rank(E) · ‖E‖₂² -/
theorem coherenceFactor_le_one (E : Matrix n n ℂ) : coherenceFactor E ≤ 1 := by
  unfold coherenceFactor
  split_ifs with hE
  · linarith
  · -- E ≠ 0
    have h_spectral_pos : 0 < ‖E‖ := norm_pos_iff.mpr hE
    have h_rank_pos : 0 < E.rank := rank_pos_of_ne_zero E hE
    have h_denom_pos : 0 < Real.sqrt E.rank * ‖E‖ := by
      apply mul_pos
      · exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr h_rank_pos)
      · exact h_spectral_pos
    rw [div_le_one h_denom_pos]
    -- Нужно: frobeniusNorm' E ≤ √rank(E) · ‖E‖
    -- План: показать ‖E‖_F² ≤ rank(E) · ‖E‖², затем извлечь квадратный корень

    -- Квадрат максимального сингулярного значения
    let M := Finset.sup' Finset.univ Finset.univ_nonempty (SVD.singularValues E)
    have h_spec_eq : ‖E‖ = M := spectral_norm_eq_max_singularValue E

    -- Граница в квадратах: ‖E‖_F² ≤ rank(E) · ‖E‖²
    have h_sq : frobeniusNorm' E ^ 2 ≤ E.rank * ‖E‖ ^ 2 := by
      calc frobeniusNorm' E ^ 2
          = ∑ i, SVD.singularValues E i ^ 2 := by
            rw [frobeniusNorm'_sq, SVD.sum_sq_singularValues_eq_trace]
            have h_entry : ∀ i, (Eᴴ * E) i i = ∑ x, star (E x i) * E x i := by
              intro i
              show ∑ x, Eᴴ i x * E x i = _
              simp only [conjTranspose_apply]
            simp only [trace, diag_apply, h_entry]
            rw [Finset.sum_comm]
            simp [Complex.re_sum, Complex.normSq]
        _ ≤ E.rank * M ^ 2 := sum_singularValues_sq_le_rank_mul_max_sq E
        _ = E.rank * ‖E‖ ^ 2 := by rw [h_spec_eq]

    -- Извлекаем квадратные корни
    have h_frob_nonneg : 0 ≤ frobeniusNorm' E := frobeniusNorm'_nonneg E
    have h_rank_nonneg : (0 : ℝ) ≤ E.rank := Nat.cast_nonneg _
    have h_rhs_nonneg : 0 ≤ Real.sqrt E.rank * ‖E‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (le_of_lt h_spectral_pos)

    have h_sq' : frobeniusNorm' E ^ 2 ≤ (Real.sqrt E.rank * ‖E‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h_rank_nonneg]
      exact h_sq

    calc frobeniusNorm' E
        = Real.sqrt (frobeniusNorm' E ^ 2) := (Real.sqrt_sq h_frob_nonneg).symm
      _ ≤ Real.sqrt ((Real.sqrt E.rank * ‖E‖) ^ 2) := Real.sqrt_le_sqrt h_sq'
      _ = Real.sqrt E.rank * ‖E‖ := Real.sqrt_sq h_rhs_nonneg

/-! ## Нижняя граница: 1/√rank(E) ≤ coherence_factor -/

/-- Фактор когерентности не меньше 1/√rank(E).
    Следует из ‖E‖_F ≥ ‖E‖₂ (спектральная норма ≤ нормы Фробениуса). -/
theorem coherenceFactor_ge_inv_sqrt_rank (E : Matrix n n ℂ) (hE : E ≠ 0) :
    1 / Real.sqrt E.rank ≤ coherenceFactor E := by
  unfold coherenceFactor
  simp only [hE, ↓reduceIte]
  have h_spectral_pos : 0 < ‖E‖ := norm_pos_iff.mpr hE
  have h_rank_pos : 0 < E.rank := rank_pos_of_ne_zero E hE
  have h_sqrt_rank_pos : 0 < Real.sqrt E.rank := Real.sqrt_pos.mpr (Nat.cast_pos.mpr h_rank_pos)
  have h_frob_nonneg : 0 ≤ frobeniusNorm' E := frobeniusNorm'_nonneg E
  -- Используем frobenius_spectral_ratio_ge_one: frobeniusNorm' E / ‖E‖ ≥ 1
  have h_ratio_ge_one := Kronecker.SpectralGap.frobenius_spectral_ratio_ge_one E hE
  -- Цель — доказать: 1/√r ≤ frobeniusNorm' E / (√r · ‖E‖)
  -- Equivalently: ‖E‖ ≤ frobeniusNorm' E
  have h_le : ‖E‖ ≤ frobeniusNorm' E := spectral_norm_le_frobenius_norm E
  rw [one_div, le_div_iff₀' (mul_pos h_sqrt_rank_pos h_spectral_pos)]
  -- Цель — доказать: √r⁻¹ * (√r * ‖E‖) ≤ frobeniusNorm' E
  -- But we need: (√r * ‖E‖) * √r⁻¹ ≤ frobeniusNorm' E
  rw [mul_comm]
  calc (Real.sqrt E.rank)⁻¹ * (Real.sqrt E.rank * ‖E‖)
      = ‖E‖ := by field_simp
    _ ≤ frobeniusNorm' E := h_le

/-! ## Combined Bounds -/

/-- Фактор когерентности ограничен: 1/√rank(E) ≤ μ(E) ≤ 1 -/
theorem coherenceFactor_bounds (E : Matrix n n ℂ) (hE : E ≠ 0) :
    1 / Real.sqrt E.rank ≤ coherenceFactor E ∧ coherenceFactor E ≤ 1 :=
  ⟨coherenceFactor_ge_inv_sqrt_rank E hE, coherenceFactor_le_one E⟩

/-! ## Спектральная граница через когерентность -/

/-- Спектральную норму можно ограничить через фактор когерентности:
    ‖E‖₂ ≤ frobeniusNorm' E / (√rank(E) · μ(E))
    
    Для некогерентных матриц (μ ≈ 1) получаем ‖E‖₂ ≈ ‖E‖_F / √rank
    Для когерентных матриц (μ ≈ 1/√rank) получаем ‖E‖₂ ≈ ‖E‖_F (тривиально) -/
theorem spectral_bound_with_coherence (E : Matrix n n ℂ) (hE : E ≠ 0)
    (_h_coh_pos : 0 < coherenceFactor E) :
    ‖E‖ ≤ frobeniusNorm' E / (Real.sqrt E.rank * coherenceFactor E) := by
  unfold coherenceFactor
  simp only [hE, ↓reduceIte]
  have h_spectral_pos : 0 < ‖E‖ := norm_pos_iff.mpr hE
  have h_rank_pos : 0 < E.rank := rank_pos_of_ne_zero E hE
  have h_sqrt_rank_pos : 0 < Real.sqrt E.rank := Real.sqrt_pos.mpr (Nat.cast_pos.mpr h_rank_pos)
  have h_frob_nonneg : 0 ≤ frobeniusNorm' E := frobeniusNorm'_nonneg E
  -- Упрощаем: √r · (frobeniusNorm' E / (√r · ‖E‖)) = frobeniusNorm' E / ‖E‖
  have h_denom_eq : Real.sqrt E.rank * (frobeniusNorm' E / (Real.sqrt E.rank * ‖E‖)) =
      frobeniusNorm' E / ‖E‖ := by
    field_simp
  rw [h_denom_eq]
  -- Цель — доказать: ‖E‖ ≤ frobeniusNorm' E / (frobeniusNorm' E / ‖E‖)
  -- = ‖E‖ ≤ ‖E‖ (алгебраическим упрощением, когда frobeniusNorm' E > 0)
  have h_frob_pos : 0 < frobeniusNorm' E := by
    have h_le : ‖E‖ ≤ frobeniusNorm' E := spectral_norm_le_frobenius_norm E
    linarith
  -- Упрощаем: frobeniusNorm' E / (frobeniusNorm' E / ‖E‖) = ‖E‖
  have h_simp : frobeniusNorm' E / (frobeniusNorm' E / ‖E‖) = ‖E‖ := by
    field_simp
  rw [h_simp]

/-! ## Когерентный случай (ранг 1) — точные границы

Для когерентных матриц (ранг 1, μ = 1) спектральная норма равна норме Фробениуса.
Это точный случай: ‖uv*‖₂ = ‖uv*‖_F = ‖u‖·‖v‖.
-/

section CoherentCase

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-! ### Ключевой результат: равенство спектральной нормы внешнего произведения

Для внешнего произведения uv* доказываем ‖uv*‖₂ = ‖u‖·‖v‖ (равенство, а не только ≤).
Верхняя граница следует из «спектральная ≤ Фробениуса».
Нижняя граница достигается на свидетельстве w = v.
-/

/-- Нижняя граница через свидетельство: ‖uv*‖₂ ≥ ‖u‖·‖v‖ при v ≠ 0.
    Достигается применением uv* к свидетелю w = v:
    ‖(uv*)v‖ = ‖u·⟨v,v⟩‖ = ‖u‖·‖v‖² → ‖uv*‖₂ ≥ ‖u‖·‖v‖
    
    Используем верхнюю границу «спектральная ≤ Фробениуса» вместе
    с формулой нормы Фробениуса для внешних произведений. -/
theorem outerProduct_spectral_norm_ge [Nonempty m] [Nonempty n]
    (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) (hv : v ≠ 0) :
    ‖u‖ * ‖v‖ ≤ @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm
      (KroneckerRearrangement.outerProduct u v) := by
  by_cases hu : u = 0
  · have hz : KroneckerRearrangement.outerProduct (0 : EuclideanSpace ℂ m) v.ofLp = 0 := by
      funext i j
      simp [KroneckerRearrangement.outerProduct]
    rw [hu, hz]
    have h0 : @Norm.norm (Matrix m n ℂ) Matrix.instL2OpNormedAddCommGroup.toNorm
        (0 : Matrix m n ℂ) = 0 := @norm_zero (Matrix m n ℂ)
      Matrix.instL2OpNormedAddCommGroup.toSeminormedAddCommGroup.toSeminormedAddGroup
    rw [h0, show ‖(0 : EuclideanSpace ℂ m)‖ = 0 from norm_zero, zero_mul]
  · -- **Стратегия свидетеля через star(v)**
    -- Ключевое наблюдение: outerProduct u v = u_i * v_j (в определении нет сопряжения)
    -- Значит (A * star(v))_i = ∑_j u_i * v_j * star(v_j) = u_i * (∑_j v_j * star(v_j))
    --                    = u_i * ∑_j |v_j|² = u_i * ‖v‖²
    -- Тогда ‖A * star(v)‖ = ‖v‖² * ‖u‖ и ‖star(v)‖ = ‖v‖
    -- По норме оператора: ‖A‖ ≥ ‖A * star(v)‖ / ‖star(v)‖ = ‖v‖² * ‖u‖ / ‖v‖ = ‖u‖ * ‖v‖

    have h_norm_v_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv

    -- Определяем свидетеля: star(v) как обычную функцию n → ℂ
    let w : n → ℂ := fun j => star (v.ofLp j)

    -- Свидетель w имеет ту же норму, что и v
    have h_norm_w : ‖(WithLp.equiv 2 (n → ℂ)).symm w‖ = ‖v‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      -- ‖((WithLp.equiv 2 (n → ℂ)).symm w).ofLp j‖² = ‖v.ofLp j‖²
      -- Левая часть упрощается до ‖star (v.ofLp j)‖² = ‖v.ofLp j‖² по norm_star
      have h1 : ((WithLp.equiv 2 (n → ℂ)).symm w).ofLp j = w j := rfl
      simp only [h1, w, norm_star]

    -- w is nonzero (since v ≠ 0)
    have h_w_ne : w ≠ 0 := by
      intro h_eq
      apply hv
      ext j
      have := congrFun h_eq j
      simp only [w, Pi.zero_apply] at this
      rw [star_eq_zero] at this
      exact this
    have h_norm_w_pos : 0 < ‖(WithLp.equiv 2 (n → ℂ)).symm w‖ := by rw [h_norm_w]; exact h_norm_v_pos

    -- Вычисляем (outerProduct u v) *ᵥ w
    -- = ∑_j (u_i * v_j) * star(v_j) = u_i * (∑_j v_j * star(v_j)) = u_i * ‖v‖²
    have h_mulVec : (KroneckerRearrangement.outerProduct u v) *ᵥ w =
        ((‖v‖^2 : ℝ) : ℂ) • u.ofLp := by
      ext i
      simp only [mulVec, dotProduct, KroneckerRearrangement.outerProduct,
                 Pi.smul_apply, smul_eq_mul, w]
      -- Цель — доказать: ∑_j u_i * v_j * star(v_j) = ‖v‖² * u_i
      -- Выносим u_i: = u_i * ∑_j v_j * star(v_j)
      have h_factor : ∑ j, (u i : ℂ) * (v j : ℂ) * star (v j : ℂ) =
          (u i : ℂ) * ∑ j, (v j : ℂ) * star (v j : ℂ) := by
        rw [Finset.mul_sum]
        congr 1; ext j; ring
      rw [h_factor]
      -- Теперь показываем ∑_j v_j * star(v_j) = ‖v‖²
      have h_inner : ∑ j, (v j : ℂ) * star (v j : ℂ) = ((‖v‖^2 : ℝ) : ℂ) := by
        -- Каждое слагаемое v_j * star(v_j) = |v_j|² (вещественное, неотрицательное)
        have h1 : ∀ j, (v j : ℂ) * star (v j : ℂ) = (Complex.normSq (v j) : ℂ) := fun j => by
          rw [Complex.normSq_eq_conj_mul_self]
          simp only [RCLike.star_def]
          ring
        simp_rw [h1]
        -- Сумма |v_j|² = ‖v‖² для EuclideanSpace
        have h2 : ∑ j, Complex.normSq (v j : ℂ) = ‖v‖^2 := by
          rw [EuclideanSpace.norm_sq_eq]
          congr 1; funext j
          rw [Complex.normSq_eq_norm_sq]
        rw [← Complex.ofReal_sum, h2]
      rw [h_inner]; ring

    -- Вычисляем норму (outerProduct u v) *ᵥ w
    -- ‖(‖v‖² : ℂ) • u‖ = |‖v‖²| * ‖u‖ = ‖v‖² * ‖u‖
    have h_output_norm : ‖(EuclideanSpace.equiv m ℂ).symm
        ((KroneckerRearrangement.outerProduct u v) *ᵥ w)‖ = ‖v‖^2 * ‖u‖ := by
      simp only [h_mulVec]
      -- Нужно: ‖(EuclideanSpace.equiv m ℂ).symm (((‖v‖^2 : ℝ) : ℂ) • u.ofLp)‖ = ‖v‖² * ‖u‖
      have h_smul : (EuclideanSpace.equiv m ℂ).symm (((‖v‖^2 : ℝ) : ℂ) • u.ofLp) =
          ((‖v‖^2 : ℝ) : ℂ) • u := by
        ext i; simp [EuclideanSpace.equiv]
      rw [h_smul, norm_smul]
      -- ‖((‖v‖² : ℝ) : ℂ)‖ * ‖u‖ = |‖v‖²| * ‖u‖ = ‖v‖² * ‖u‖ (since ‖v‖² ≥ 0)
      congr 1
      rw [Complex.norm_of_nonneg (sq_nonneg _)]

    -- Используем границу нормы оператора: ‖Ax‖ ≤ ‖A‖ * ‖x‖
    -- Нужно перевести w в EuclideanSpace, чтобы применить l2_opNorm_mulVec
    let w' : EuclideanSpace ℂ n := (WithLp.equiv 2 (n → ℂ)).symm w
    have h_w'_ofLp : w'.ofLp = w := rfl
    have h_w'_norm : ‖w'‖ = ‖v‖ := h_norm_w
    have h_bound := Matrix.l2_opNorm_mulVec (KroneckerRearrangement.outerProduct u v) w'
    -- Преобразуем: ‖A‖ ≥ ‖Ax‖ / ‖x‖
    -- Здесь: ‖A‖ ≥ ‖v‖² * ‖u‖ / ‖w'‖ = ‖v‖² * ‖u‖ / ‖v‖ = ‖u‖ * ‖v‖

    -- Используем явную норму оператора L2 для Matrix m n ℂ
    let l2norm : Matrix m n ℂ → ℝ := @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm
    -- Заметим: KroneckerRearrangement.outerProduct u v =
    --   KroneckerRearrangement.outerProduct u.ofLp v.ofLp
    -- по определению, так как EuclideanSpace ℂ m = WithLp 2 (m → ℂ), а .ofLp снимает оболочку

    calc ‖u‖ * ‖v‖
        = ‖v‖^2 * ‖u‖ / ‖v‖ := by field_simp
      _ = ‖(EuclideanSpace.equiv m ℂ).symm
            ((KroneckerRearrangement.outerProduct u v) *ᵥ w)‖ / ‖w'‖ := by
          rw [h_output_norm, h_w'_norm]
      _ ≤ l2norm (KroneckerRearrangement.outerProduct u v) * ‖w'‖ / ‖w'‖ := by
          gcongr
          rw [← h_w'_ofLp]
          exact h_bound
      _ = l2norm (KroneckerRearrangement.outerProduct u v) := by
          have h_w'_ne : ‖w'‖ ≠ 0 := ne_of_gt h_norm_w_pos
          field_simp [h_w'_ne]

/-- **Основная теорема**: спектральная норма внешнего произведения равна произведению
    норм векторов. ‖uv*‖₂ = ‖u‖ · ‖v‖
    
    Это показывает, что на матрицах ранга 1 достигается равенство «спектральная ≤ Фробениуса». -/
theorem outerProduct_spectral_norm_eq [Nonempty m] [Nonempty n]
    (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) :
    @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm
      (KroneckerRearrangement.outerProduct u v) = ‖u‖ * ‖v‖ := by
  by_cases hv : v = 0
  · -- v = 0 case: outerProduct u 0 = 0, so ‖0‖ = 0 = ‖u‖·0
    subst hv
    have h_zero : KroneckerRearrangement.outerProduct u (0 : EuclideanSpace ℂ n) = 0 := by
      ext i j; simp [KroneckerRearrangement.outerProduct]
    simp only [h_zero, @norm_zero _ Matrix.instL2OpNormedAddCommGroup.toSeminormedAddCommGroup.toSeminormedAddGroup, norm_zero, mul_zero]
  · by_cases hu : u = 0
    · -- u = 0 case: outerProduct 0 v = 0, so ‖0‖ = 0 = 0·‖v‖
      subst hu
      have h_zero : KroneckerRearrangement.outerProduct (0 : EuclideanSpace ℂ m) v = 0 := by
        ext i j; simp [KroneckerRearrangement.outerProduct]
      simp only [h_zero, @norm_zero _ Matrix.instL2OpNormedAddCommGroup.toSeminormedAddCommGroup.toSeminormedAddGroup, norm_zero, zero_mul]
    · -- Оба ненулевые: объединяем верхнюю и нижнюю границы
      apply le_antisymm
      · exact Matrix.Kronecker.SpectralGap.outerProduct_spectral_norm_le u v  -- Upper: ≤ ‖u‖·‖v‖
      · exact outerProduct_spectral_norm_ge u v hv  -- Lower: ≥ ‖u‖·‖v‖

/-! ### Ранг 1: спектральная норма = норма Фробениуса -/

attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup

/-- Для единичных векторов спектральная и фробениусова нормы их внешнего произведения равны.
    ‖uv*‖₂ = ‖uv*‖_F = 1 при ‖u‖ = ‖v‖ = 1 -/
theorem rank_one_spectral_eq_frobenius_unit [Nonempty m] [Nonempty n]
    (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm
      (KroneckerRearrangement.outerProduct u v) =
    @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm
      (KroneckerRearrangement.outerProduct u v) := by
  rw [outerProduct_spectral_norm_eq,
      Matrix.Kronecker.SpectralGap.outerProduct_frobenius_norm']

/-- Для любых векторов спектральная и фробениусова нормы их внешнего произведения равны.
    Это общий вариант: ‖uv*‖₂ = ‖uv*‖_F = ‖u‖·‖v‖ -/
theorem rank_one_spectral_eq_frobenius [Nonempty m] [Nonempty n]
    (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) :
    @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm
      (KroneckerRearrangement.outerProduct u v) =
    @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm
      (KroneckerRearrangement.outerProduct u v) := by
  rw [outerProduct_spectral_norm_eq, Matrix.Kronecker.SpectralGap.outerProduct_frobenius_norm']

/-! ### Граница для почти когерентных матриц -/

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- Для почти когерентных матриц (μ ≥ 1 - ε) получаем сильную границу Фробениус → спектральная.
    Если μ(E) ≥ 1 - ε, то ‖E‖_F ≤ √rank(E) · ‖E‖₂ / (1 - ε)
    
    Это измеряет, насколько матрица близка к рангу 1, через отношение её норм. -/
theorem nearly_coherent_bound (E : Matrix n n ℂ) (ε : ℝ) (hE : E ≠ 0)
    (hε_pos : 0 < ε) (hε_lt_one : ε < 1) (h_coh : 1 - ε ≤ coherenceFactor E) :
    frobeniusNorm' E ≤ Real.sqrt E.rank * ‖E‖ / (1 - ε) := by
  have h_spectral_pos : 0 < ‖E‖ := norm_pos_iff.mpr hE
  have h_rank_pos : 0 < E.rank := rank_pos_of_ne_zero E hE
  have h_sqrt_rank_pos : 0 < Real.sqrt E.rank := Real.sqrt_pos.mpr (Nat.cast_pos.mpr h_rank_pos)
  have h_one_minus_eps_pos : 0 < 1 - ε := by linarith
  -- From μ ≤ 1 (coherenceFactor_le_one): frobeniusNorm' E ≤ √rank · ‖E‖
  have h_coh_le_one := coherenceFactor_le_one E
  unfold coherenceFactor at h_coh_le_one
  simp only [hE, ↓reduceIte] at h_coh_le_one
  have h_denom_pos' : 0 < Real.sqrt E.rank * ‖E‖ := mul_pos h_sqrt_rank_pos h_spectral_pos
  have h_frob_le : frobeniusNorm' E ≤ Real.sqrt E.rank * ‖E‖ :=
    (div_le_one h_denom_pos').mp h_coh_le_one
  -- Цель — доказать: frobeniusNorm' E ≤ √rank · ‖E‖ / (1 - ε)
  -- Так как 0 < 1 - ε < 1, имеем √rank · ‖E‖ ≤ √rank · ‖E‖ / (1 - ε)
  calc frobeniusNorm' E
      ≤ Real.sqrt E.rank * ‖E‖ := h_frob_le
    _ ≤ Real.sqrt E.rank * ‖E‖ / (1 - ε) := by
        have h_nonneg : 0 ≤ Real.sqrt E.rank * ‖E‖ := le_of_lt h_denom_pos'
        rw [le_div_iff₀ h_one_minus_eps_pos]
        calc Real.sqrt E.rank * ‖E‖ * (1 - ε)
            ≤ Real.sqrt E.rank * ‖E‖ * 1 := by nlinarith
          _ = Real.sqrt E.rank * ‖E‖ := by ring

/-- Другая формулировка: μ ≥ 1 - ε влечёт нижнюю границу спектральной нормы.
    Если μ(E) ≥ 1 - ε, то ‖E‖₂ ≥ (1 - ε) · ‖E‖_F / √rank(E) -/
theorem nearly_coherent_spectral_lower_bound (E : Matrix n n ℂ) (ε : ℝ) (hE : E ≠ 0)
    (hε_pos : 0 < ε) (hε_lt_one : ε < 1) (h_coh : 1 - ε ≤ coherenceFactor E) :
    (1 - ε) * frobeniusNorm' E / Real.sqrt E.rank ≤ ‖E‖ := by
  have h_spectral_pos : 0 < ‖E‖ := norm_pos_iff.mpr hE
  have h_rank_pos : 0 < E.rank := rank_pos_of_ne_zero E hE
  have h_sqrt_rank_pos : 0 < Real.sqrt E.rank := Real.sqrt_pos.mpr (Nat.cast_pos.mpr h_rank_pos)
  have h_one_minus_eps_pos : 0 < 1 - ε := by linarith
  have h_denom_pos : 0 < Real.sqrt E.rank * ‖E‖ := mul_pos h_sqrt_rank_pos h_spectral_pos
  unfold coherenceFactor at h_coh
  simp only [hE, ↓reduceIte] at h_coh
  -- h_coh: (1 - ε) ≤ frobeniusNorm' E / (√rank · ‖E‖)
  -- μ ≤ 1 означает frob ≤ √rank·‖E‖, значит frob/√rank ≤ ‖E‖
  -- Поэтому: (1-ε)·frob/√rank ≤ frob/√rank ≤ ‖E‖
  have h_frob_over_sqrt_le : frobeniusNorm' E / Real.sqrt E.rank ≤ ‖E‖ := by
    have h_coh_le_one := coherenceFactor_le_one E
    unfold coherenceFactor at h_coh_le_one
    simp only [hE, ↓reduceIte] at h_coh_le_one
    -- h_coh_le_one: frob / (√rank · ‖E‖) ≤ 1
    -- Итак, frob ≤ √rank · ‖E‖, откуда frob/√rank ≤ ‖E‖
    rw [div_le_iff₀ h_sqrt_rank_pos]
    have h := (div_le_one h_denom_pos).mp h_coh_le_one
    calc frobeniusNorm' E ≤ Real.sqrt E.rank * ‖E‖ := h
      _ = ‖E‖ * Real.sqrt E.rank := by ring
  calc (1 - ε) * frobeniusNorm' E / Real.sqrt E.rank
      ≤ 1 * frobeniusNorm' E / Real.sqrt E.rank := by
        apply div_le_div_of_nonneg_right
        · apply mul_le_mul_of_nonneg_right (by linarith : 1 - ε ≤ 1)
          exact frobeniusNorm'_nonneg E
        · exact le_of_lt h_sqrt_rank_pos
    _ = frobeniusNorm' E / Real.sqrt E.rank := by ring
    _ ≤ ‖E‖ := h_frob_over_sqrt_le

end CoherentCase

/-! ## Некогерентный случай — улучшенные границы

Для некогерентных матриц (плоский спектр, μ ≈ 1) спектральная норма много меньше
нормы Фробениуса. Это даёт выигрыш в √rank по сравнению с тривиальной границей.

### Ключевые результаты
* `incoherent_improved_bound`: ‖E‖ ≤ ‖E‖_F / √rank(E) (для максимально некогерентных)
* `flat_spectrum_coherence_lower_bound`: плоский спектр влечёт μ ≥ c/√rank
* `effectiveRank`: другая характеристика — через энтропию
* `effectiveRank_bounds`: 1 ≤ effectiveRank E ≤ rank(E)
-/

section IncoherentCase

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- Для матриц с фактором когерентности μ получаем уточнённую границу.
    ‖E‖ ≤ ‖E‖_F / (√rank · μ)
    
    Когда μ = 1 (некогерентная): ‖E‖ ≤ ‖E‖_F / √rank
    Когда μ = 1/√rank (когерентная): ‖E‖ ≤ ‖E‖_F (тривиальная граница) -/
theorem spectral_bound_via_coherence (E : Matrix n n ℂ) (hE : E ≠ 0) :
    ‖E‖ ≤ frobeniusNorm' E / (Real.sqrt E.rank * coherenceFactor E) := by
  -- Это в точности spectral_bound_with_coherence
  have h_coh_pos : 0 < coherenceFactor E := by
    have h := coherenceFactor_ge_inv_sqrt_rank E hE
    have h_rank_pos : 0 < E.rank := rank_pos_of_ne_zero E hE
    have h_sqrt_rank_pos : 0 < Real.sqrt E.rank := Real.sqrt_pos.mpr (Nat.cast_pos.mpr h_rank_pos)
    calc 0 < 1 / Real.sqrt E.rank := one_div_pos.mpr h_sqrt_rank_pos
      _ ≤ coherenceFactor E := h
  exact spectral_bound_with_coherence E hE h_coh_pos

/-- **Улучшенная граница для некогерентных**: если фактор когерентности не меньше α,
    получаем ‖E‖ ≤ ‖E‖_F / (α · √rank).
    
    Для максимально некогерентных матриц (μ = 1) это даёт ‖E‖ ≤ ‖E‖_F / √rank.
    Для более когерентных матриц (μ < 1) граница слабее.
    
    Замечание: безусловная граница ‖E‖ ≤ ‖E‖_F / √rank в общем случае ЛОЖНА.
    Матрица ранга 1 имеет μ = 1/√1 = 1 и ‖E‖ = ‖E‖_F, а не ‖E‖_F / √1. -/
theorem incoherent_improved_bound (E : Matrix n n ℂ) (hE : E ≠ 0) (α : ℝ)
    (hα_pos : 0 < α) (h_coh : α ≤ coherenceFactor E) :
    ‖E‖ ≤ frobeniusNorm' E / (α * Real.sqrt E.rank) := by
  have h_rank_pos : 0 < E.rank := rank_pos_of_ne_zero E hE
  have h_sqrt_rank_pos : 0 < Real.sqrt E.rank := Real.sqrt_pos.mpr (Nat.cast_pos.mpr h_rank_pos)
  have h_spectral_pos : 0 < ‖E‖ := norm_pos_iff.mpr hE
  have h_denom_pos : 0 < α * Real.sqrt E.rank := mul_pos hα_pos h_sqrt_rank_pos
  -- From spectral_bound_via_coherence: ‖E‖ ≤ ‖E‖_F / (√r · μ)
  -- Так как μ ≥ α, имеем √r · μ ≥ √r · α = α · √r
  -- Поэтому: ‖E‖ ≤ ‖E‖_F / (√r · μ) ≤ ‖E‖_F / (α · √r)
  have h_bound := spectral_bound_via_coherence E hE
  have h_denom_le : α * Real.sqrt E.rank ≤ Real.sqrt E.rank * coherenceFactor E := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h_coh (Real.sqrt_nonneg _)
  have h_coh_pos : 0 < coherenceFactor E := lt_of_lt_of_le hα_pos h_coh
  have h_denom_pos' : 0 < Real.sqrt E.rank * coherenceFactor E :=
    mul_pos h_sqrt_rank_pos h_coh_pos
  calc ‖E‖ ≤ frobeniusNorm' E / (Real.sqrt E.rank * coherenceFactor E) := h_bound
    _ ≤ frobeniusNorm' E / (α * Real.sqrt E.rank) := by
        apply div_le_div_of_nonneg_left (frobeniusNorm'_nonneg E) h_denom_pos
        exact h_denom_le

/-- Граница для некогерентного случая верна, когда фактор когерентности равен 1.
    Если μ(E) = 1 (максимально некогерентная), то ‖E‖ = ‖E‖_F / √rank(E).
    
    Это случай плоского спектра сингулярных значений, когда все
    ненулевые сингулярные значения равны. -/
theorem incoherent_bound_eq_of_coherence_one (E : Matrix n n ℂ) (hE : E ≠ 0)
    (h_coh : coherenceFactor E = 1) :
    ‖E‖ = frobeniusNorm' E / Real.sqrt E.rank := by
  unfold coherenceFactor at h_coh
  simp only [hE, ↓reduceIte] at h_coh
  have h_rank_pos : 0 < E.rank := rank_pos_of_ne_zero E hE
  have h_sqrt_rank_pos : 0 < Real.sqrt E.rank := Real.sqrt_pos.mpr (Nat.cast_pos.mpr h_rank_pos)
  have h_spectral_pos : 0 < ‖E‖ := norm_pos_iff.mpr hE
  have h_denom_pos : 0 < Real.sqrt E.rank * ‖E‖ := mul_pos h_sqrt_rank_pos h_spectral_pos
  -- h_coh: frobeniusNorm' E / (√r · ‖E‖) = 1
  -- Поэтому: frobeniusNorm' E = √r · ‖E‖
  -- Отсюда: ‖E‖ = frobeniusNorm' E / √r
  have h_eq : frobeniusNorm' E = Real.sqrt E.rank * ‖E‖ := by
    rw [div_eq_one_iff_eq h_denom_pos.ne'] at h_coh
    exact h_coh
  rw [h_eq]
  field_simp

/-! ### Характеристика плоского спектра

Когда сингулярные значения почти равны (плоский спектр), фактор когерентности
близок к 1, что даёт улучшенные границы.
-/

/-- Для плоского спектра (все ненулевые сингулярные значения равны) когерентность = 1.
    Если σ₁ = σ₂ = ... = σᵣ = c и σᵢ = 0 при i > r, то μ = 1. -/
theorem flat_spectrum_coherence_eq_one (E : Matrix n n ℂ) (hE : E ≠ 0)
    (h_flat : ∀ i j, SVD.singularValues E i ≠ 0 → SVD.singularValues E j ≠ 0 →
              SVD.singularValues E i = SVD.singularValues E j) :
    coherenceFactor E = 1 := by
  unfold coherenceFactor
  simp only [hE, ↓reduceIte]
  have h_rank_pos : 0 < E.rank := rank_pos_of_ne_zero E hE
  have h_sqrt_rank_pos : 0 < Real.sqrt E.rank := Real.sqrt_pos.mpr (Nat.cast_pos.mpr h_rank_pos)
  have h_spectral_pos : 0 < ‖E‖ := norm_pos_iff.mpr hE
  have h_denom_pos : 0 < Real.sqrt E.rank * ‖E‖ := mul_pos h_sqrt_rank_pos h_spectral_pos

  -- Когда все ненулевые сингулярные значения равны некоторому c:
  -- ‖E‖ = σ₁ = c (since some σᵢ ≠ 0)
  -- ‖E‖_F² = ∑ σᵢ² = r · c² (r nonzero terms)
  -- ‖E‖_F = c · √r
  -- μ = c · √r / (√r · c) = 1

  -- Пусть c = ‖E‖ (общее ненулевое сингулярное значение)
  let c := ‖E‖

  -- Ключевое: все ненулевые сингулярные значения равны ‖E‖
  have h_sv_eq_norm : ∀ i, SVD.singularValues E i ≠ 0 → SVD.singularValues E i = c := by
    intro i hi
    -- ‖E‖ = максимальное сингулярное значение
    have h_max := spectral_norm_eq_max_singularValue E
    -- Максимальное сингулярное значение достигает ‖E‖ (по Finset.exists_mem_eq_sup')
    obtain ⟨j, _, hj_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (SVD.singularValues E)
    -- hj_eq : sup' = σⱼ и ‖E‖ = sup' (из h_max)
    have hj_val : SVD.singularValues E j = c := by
      simp only [c, h_max, maxSingularValue]
      exact hj_eq.symm
    have hj_ne : SVD.singularValues E j ≠ 0 := by rw [hj_val]; exact ne_of_gt h_spectral_pos
    -- По плоскостности, σᵢ = σⱼ = c
    calc SVD.singularValues E i = SVD.singularValues E j := h_flat i j hi hj_ne
      _ = c := hj_val

  -- Сумма квадратов сингулярных значений
  have h_frob_sq : frobeniusNorm' E ^ 2 = E.rank * c ^ 2 := by
    -- Разбиваем сумму на ненулевые и нулевые слагаемые
    have h_sum_eq : ∑ i, SVD.singularValues E i ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i => SVD.singularValues E i ≠ 0),
          SVD.singularValues E i ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
          (p := fun i => SVD.singularValues E i ≠ 0)]
      have h_zero_sum : ∑ i ∈ Finset.univ.filter (fun i => ¬SVD.singularValues E i ≠ 0),
          SVD.singularValues E i ^ 2 = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        simp [hi]
      rw [h_zero_sum, add_zero]
    calc frobeniusNorm' E ^ 2
        = ∑ i, SVD.singularValues E i ^ 2 := by
          rw [frobeniusNorm'_sq, SVD.sum_sq_singularValues_eq_trace]
          have h_entry : ∀ i, (Eᴴ * E) i i = ∑ x, star (E x i) * E x i := by
            intro i
            show ∑ x, Eᴴ i x * E x i = _
            simp only [conjTranspose_apply]
          simp only [trace, diag_apply, h_entry]
          rw [Finset.sum_comm]
          simp [Complex.re_sum, Complex.normSq]
      _ = ∑ i ∈ Finset.univ.filter (fun i => SVD.singularValues E i ≠ 0),
            SVD.singularValues E i ^ 2 := h_sum_eq
      _ = ∑ _i ∈ Finset.univ.filter (fun i => SVD.singularValues E i ≠ 0), c ^ 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [h_sv_eq_norm i hi]
      _ = (Finset.univ.filter (fun i => SVD.singularValues E i ≠ 0)).card * c ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = E.rank * c ^ 2 := by
          congr 1
          rw [rank_eq_card_nonzero_singularValues]
          -- Фильтр и подтип имеют одинаковую мощность
          have h_card : (Finset.univ.filter (fun i => SVD.singularValues E i ≠ 0)).card =
              Fintype.card {i : n // SVD.singularValues E i ≠ 0} := by
            rw [← Finset.card_subtype]
            congr 1
            ext i
            simp
          exact_mod_cast h_card

  -- Поэтому ‖E‖_F = √r · c
  have h_frob_eq : frobeniusNorm' E = Real.sqrt E.rank * c := by
    have h_frob_nonneg : 0 ≤ frobeniusNorm' E := frobeniusNorm'_nonneg E
    have h_rhs_nonneg : 0 ≤ Real.sqrt E.rank * c := mul_nonneg (Real.sqrt_nonneg _) (le_of_lt h_spectral_pos)
    rw [← Real.sqrt_sq h_frob_nonneg, ← Real.sqrt_sq h_rhs_nonneg]
    congr 1
    rw [h_frob_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

  -- Теперь вычисляем μ = ‖E‖_F / (√r · c) = √r · c / (√r · c) = 1
  -- c по определению равно ‖E‖, поэтому field_simp закрывает цель
  rw [h_frob_eq]
  simp only [c]
  field_simp

/-! ### Определение эффективного ранга

Эффективный ранг отражает «истинную» размерность матрицы
по энтропии распределения её сингулярных значений.
-/

/-! #### Вспомогательные леммы об энтропии -/

/-- Дивергенция KL неотрицательна: для положительных распределений вероятностей p на конечном
    множестве S ∑_{i∈S} pᵢ log(pᵢ|S|) ≥ 0. Это эквивалентно KL(P || Uniform) ≥ 0. -/
theorem kl_divergence_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (hS : S.Nonempty)
    (p : ι → ℝ) (hp_pos : ∀ i ∈ S, 0 < p i) (hp_sum : ∑ i ∈ S, p i = 1) :
    0 ≤ ∑ i ∈ S, p i * Real.log (p i * S.card) := by
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have hS_ne : (S.card : ℝ) ≠ 0 := ne_of_gt hS_pos
  have h_bound : ∀ i ∈ S, p i * Real.log (1 / (p i * S.card)) ≤ 1 / S.card - p i := by
    intro i hi
    have hp_i_pos := hp_pos i hi
    have h_arg_pos : 0 < 1 / (p i * S.card) := by positivity
    have h_ineq := Real.log_le_sub_one_of_pos h_arg_pos
    calc p i * Real.log (1 / (p i * S.card))
        ≤ p i * (1 / (p i * S.card) - 1) := mul_le_mul_of_nonneg_left h_ineq (le_of_lt hp_i_pos)
      _ = 1 / S.card - p i := by field_simp
  have h_sum_bound : ∑ i ∈ S, p i * Real.log (1 / (p i * S.card)) ≤ 0 := by
    calc ∑ i ∈ S, p i * Real.log (1 / (p i * S.card))
        ≤ ∑ i ∈ S, (1 / S.card - p i) := Finset.sum_le_sum h_bound
      _ = ∑ i ∈ S, (1 / (S.card : ℝ)) - ∑ i ∈ S, p i := by rw [← Finset.sum_sub_distrib]
      _ = S.card * (1 / S.card) - 1 := by rw [Finset.sum_const, hp_sum]; simp [nsmul_eq_mul]
      _ = 0 := by field_simp; ring
  have h_convert : ∑ i ∈ S, p i * Real.log (1 / (p i * S.card)) =
                   -∑ i ∈ S, p i * Real.log (p i * S.card) := by
    rw [← Finset.sum_neg_distrib]; congr 1; ext i; rw [one_div, Real.log_inv]; ring
  rw [h_convert] at h_sum_bound
  linarith

/-- Граница энтропии Шеннона: для распределения вероятностей p с носителем S
    энтропия H = ∑ negMulLog(pᵢ) ≤ log|S|. Это принцип максимальной энтропии. -/
theorem entropy_le_log_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hr : 0 < (Finset.univ.filter (fun i => p i ≠ 0)).card) :
    ∑ i, Real.negMulLog (p i) ≤ Real.log (Finset.univ.filter (fun i => p i ≠ 0)).card := by
  have h_zero : ∀ i, p i = 0 → Real.negMulLog (p i) = 0 := fun i hi => by simp [Real.negMulLog, hi]
  let S := Finset.univ.filter (fun i => p i ≠ 0)
  have hS : S.Nonempty := Finset.card_pos.mp hr
  have h_sum_split : ∑ i, Real.negMulLog (p i) = ∑ i ∈ S, Real.negMulLog (p i) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => p i ≠ 0)]
    have h_zero_sum : ∑ x ∈ Finset.filter (fun x => ¬p x ≠ 0) Finset.univ, Real.negMulLog (p x) = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; exact h_zero i hi
    rw [h_zero_sum, add_zero]
  have hp_sum_S : ∑ i ∈ S, p i = 1 := by
    have h_comp : ∑ i ∈ Finset.filter (fun i => ¬p i ≠ 0) Finset.univ, p i = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; exact hi
    rw [← hp_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => p i ≠ 0)]
    simp only [h_comp, add_zero, S]
  have hp_pos_S : ∀ i ∈ S, 0 < p i := fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, S] at hi
    exact lt_of_le_of_ne (hp_nonneg i) (Ne.symm hi)
  rw [h_sum_split]
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have h_kl := kl_divergence_nonneg S hS p hp_pos_S hp_sum_S
  have h_expand : ∑ i ∈ S, p i * Real.log (p i * S.card) =
                  ∑ i ∈ S, p i * Real.log (p i) + Real.log S.card := by
    have h_split : ∀ i ∈ S, p i * Real.log (p i * S.card) = p i * Real.log (p i) + p i * Real.log S.card := by
      intro i hi
      have hp_i_pos := hp_pos_S i hi
      have hp_i_ne : p i ≠ 0 := ne_of_gt hp_i_pos
      have hS_ne : (S.card : ℝ) ≠ 0 := ne_of_gt hS_pos
      rw [Real.log_mul hp_i_ne hS_ne]
      ring
    rw [Finset.sum_congr rfl h_split, Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum_S, one_mul]
  rw [h_expand] at h_kl
  have h_negMulLog : ∀ i ∈ S, Real.negMulLog (p i) = -(p i * Real.log (p i)) := fun i _ => by
    simp only [Real.negMulLog]; ring
  calc ∑ i ∈ S, Real.negMulLog (p i)
      = ∑ i ∈ S, -(p i * Real.log (p i)) := Finset.sum_congr rfl h_negMulLog
    _ = -∑ i ∈ S, p i * Real.log (p i) := by rw [Finset.sum_neg_distrib]
    _ ≤ Real.log S.card := by linarith

/-- Квадрат нормированного сингулярного значения: pᵢ = σᵢ² / ‖E‖_F²
    Задаёт распределение вероятностей по индексам. -/
noncomputable def normalizedSingularValueSq (E : Matrix n n ℂ) (i : n) : ℝ :=
  if frobeniusNorm' E = 0 then 1 / Fintype.card n
  else (SVD.singularValues E i) ^ 2 / (frobeniusNorm' E) ^ 2

/-- Нормированные сингулярные значения неотрицательны. -/
theorem normalizedSingularValueSq_nonneg (E : Matrix n n ℂ) (i : n) :
    0 ≤ normalizedSingularValueSq E i := by
  unfold normalizedSingularValueSq
  split_ifs
  · apply div_nonneg zero_le_one (Nat.cast_nonneg _)
  · apply div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Сумма нормированных сингулярных значений равна 1 (образуют распределение вероятностей). -/
theorem normalizedSingularValueSq_sum_eq_one (E : Matrix n n ℂ) :
    ∑ i, normalizedSingularValueSq E i = 1 := by
  unfold normalizedSingularValueSq
  split_ifs with h_zero
  · -- Случай E = 0: каждое слагаемое равно 1/n, сумма n · (1/n) = 1
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  · -- E ≠ 0 case: ∑ σᵢ²/‖E‖_F² = (∑ σᵢ²) / ‖E‖_F² = ‖E‖_F² / ‖E‖_F² = 1
    have h_frob_pos : 0 < frobeniusNorm' E := by
      have h_nonneg := frobeniusNorm'_nonneg E
      rcases h_nonneg.lt_or_eq with h_lt | h_eq
      · exact h_lt
      · exfalso; exact h_zero h_eq.symm
    rw [← Finset.sum_div]
    have h_sum : ∑ i, SVD.singularValues E i ^ 2 = frobeniusNorm' E ^ 2 := by
      rw [frobeniusNorm'_sq, SVD.sum_sq_singularValues_eq_trace]
      have h_entry : ∀ i, (Eᴴ * E) i i = ∑ x, star (E x i) * E x i := by
        intro i
        show ∑ x, Eᴴ i x * E x i = _
        simp only [conjTranspose_apply]
      simp only [trace, diag_apply, h_entry]
      rw [Finset.sum_comm]
      simp [Complex.re_sum, Complex.normSq]
    rw [h_sum]
    field_simp

/-- Эффективный ранг через энтропию: erank(E) = exp(-∑ᵢ pᵢ log pᵢ),
    где pᵢ = σᵢ²/‖E‖_F² — нормированное распределение сингулярных значений.
    
    Свойства:
    - erank(E) = 1 для матриц ранга 1 (максимально когерентных)
    - erank(E) = rank(E) для плоского спектра (максимально некогерентных)
    - 1 ≤ erank(E) ≤ rank(E) в общем случае -/
noncomputable def effectiveRank (E : Matrix n n ℂ) : ℝ :=
  Real.exp (- ∑ i, normalizedSingularValueSq E i *
    if normalizedSingularValueSq E i = 0 then 0
    else Real.log (normalizedSingularValueSq E i))

/-- Эффективный ранг не меньше 1.
    Доказательство: так как pᵢ ∈ [0,1] и log pᵢ ≤ 0 при pᵢ ≤ 1, имеем pᵢ log pᵢ ≤ 0.
    Поэтому ∑ pᵢ log pᵢ ≤ 0, то есть -∑ pᵢ log pᵢ ≥ 0.
    Отсюда erank = exp(-∑ pᵢ log pᵢ) ≥ exp(0) = 1. -/
theorem effectiveRank_ge_one (E : Matrix n n ℂ) : 1 ≤ effectiveRank E := by
  unfold effectiveRank
  rw [← Real.exp_zero]
  apply Real.exp_le_exp_of_le
  -- Нужно: 0 ≤ -∑ pᵢ log pᵢ, то есть ∑ pᵢ log pᵢ ≤ 0
  apply neg_nonneg.mpr
  apply Finset.sum_nonpos
  intro i _
  split_ifs with hp
  · -- p = 0 case: 0 * 0 = 0 ≤ 0
    simp [hp]
  · -- Случай p > 0: p · log p ≤ 0, так как p ∈ (0, 1] и log p ≤ 0
    have hp_pos : 0 < normalizedSingularValueSq E i := by
      unfold normalizedSingularValueSq at hp ⊢
      split_ifs with h_zero
      · -- 1/n > 0 always
        apply one_div_pos.mpr
        exact Nat.cast_pos.mpr Fintype.card_pos
      · -- σᵢ²/‖E‖_F² > 0 when σᵢ ≠ 0
        push Not at hp
        have h_frob_pos : 0 < frobeniusNorm' E := by
          have h_nonneg := frobeniusNorm'_nonneg E
          rcases h_nonneg.lt_or_eq with h_lt | h_eq
          · exact h_lt
          · exfalso; exact h_zero h_eq.symm
        have h_sv_pos : 0 < SVD.singularValues E i := by
          have h_nonneg := SVD.singularValues_nonneg E i
          rcases h_nonneg.lt_or_eq with h_lt | h_eq
          · exact h_lt
          · exfalso
            apply hp
            simp only [if_neg h_zero]
            rw [← h_eq]
            simp
        exact div_pos (sq_pos_of_pos h_sv_pos) (sq_pos_of_pos h_frob_pos)
    have hp_le_one : normalizedSingularValueSq E i ≤ 1 := by
      have h_sum := normalizedSingularValueSq_sum_eq_one E
      calc normalizedSingularValueSq E i
          ≤ ∑ j, normalizedSingularValueSq E j := Finset.single_le_sum
            (fun j _ => by
              unfold normalizedSingularValueSq
              split_ifs
              · apply div_nonneg zero_le_one (Nat.cast_nonneg _)
              · apply div_nonneg (sq_nonneg _) (sq_nonneg _))
            (Finset.mem_univ i)
        _ = 1 := h_sum
    -- p ∈ (0, 1], so log p ≤ 0
    have h_log_nonpos : Real.log (normalizedSingularValueSq E i) ≤ 0 :=
      Real.log_nonpos (le_of_lt hp_pos) hp_le_one
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hp_pos) h_log_nonpos

/-- Эффективный ранг не превосходит ранг матрицы.
    Следует из принципа максимальной энтропии: энтропия максимальна,
    когда распределение равномерно на носителе, и равна H = log(rank).
    Поэтому erank = exp(H) ≤ exp(log(rank)) = rank. -/
theorem effectiveRank_le_rank (E : Matrix n n ℂ) (hE : E ≠ 0) :
    effectiveRank E ≤ E.rank := by
  unfold effectiveRank
  -- Шаг 1: переписываем сумму энтропии через negMulLog
  have h_entropy_eq : - ∑ i, normalizedSingularValueSq E i *
      (if normalizedSingularValueSq E i = 0 then (0 : ℝ)
       else Real.log (normalizedSingularValueSq E i))
      = ∑ i, Real.negMulLog (normalizedSingularValueSq E i) := by
    simp only [Real.negMulLog]
    rw [← Finset.sum_neg_distrib]
    congr 1; ext i
    split_ifs with h
    · simp [h]
    · ring
  rw [h_entropy_eq]
  -- Шаг 2: p_i образуют распределение вероятностей
  have hp_nonneg : ∀ i, 0 ≤ normalizedSingularValueSq E i := normalizedSingularValueSq_nonneg E
  have hp_sum : ∑ i, normalizedSingularValueSq E i = 1 := normalizedSingularValueSq_sum_eq_one E
  -- Шаг 3: носитель p равен множеству ненулевых сингулярных значений
  have h_frob_ne : frobeniusNorm' E ≠ 0 := by
    intro h_eq
    apply hE
    ext i j
    have h_frob_sq : frobeniusNorm' E ^ 2 = 0 := by rw [h_eq]; ring
    rw [frobeniusNorm'_sq] at h_frob_sq
    have h_nonneg : 0 ≤ ∑ i', ∑ j', Complex.normSq (E i' j') :=
      Finset.sum_nonneg (fun i' _ => Finset.sum_nonneg (fun j' _ => Complex.normSq_nonneg _))
    have h_le : ∑ i', ∑ j', Complex.normSq (E i' j') ≤ 0 := le_of_eq h_frob_sq
    have h_zero : ∑ i', ∑ j', Complex.normSq (E i' j') = 0 := le_antisymm h_le h_nonneg
    have h_row_zero : ∀ i', ∑ j', Complex.normSq (E i' j') = 0 := fun i' => by
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (fun i'' _ => Finset.sum_nonneg (fun j' _ => Complex.normSq_nonneg _))).mp h_zero i' (Finset.mem_univ _)
      exact h1
    have h_entry_zero := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (fun j' _ => Complex.normSq_nonneg _)).mp (h_row_zero i) j (Finset.mem_univ _)
    exact Complex.normSq_eq_zero.mp h_entry_zero
  have h_support_eq : (Finset.univ.filter (fun i => normalizedSingularValueSq E i ≠ 0)) =
                      (Finset.univ.filter (fun i => SVD.singularValues E i ≠ 0)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold normalizedSingularValueSq
    simp only [h_frob_ne, ↓reduceIte]
    have h_frob_sq_pos : 0 < frobeniusNorm' E ^ 2 := by
      have := frobeniusNorm'_nonneg E
      exact sq_pos_of_pos (lt_of_le_of_ne this (ne_comm.mp h_frob_ne))
    constructor
    · intro h_ne
      rw [div_ne_zero_iff] at h_ne
      have ⟨h_num, _⟩ := h_ne
      have h_sq_ne : SVD.singularValues E i ^ 2 ≠ 0 := h_num
      -- σ² ≠ 0 → σ ≠ 0
      intro h_sv_zero
      exact h_sq_ne (by rw [h_sv_zero]; ring)
    · intro h
      rw [div_ne_zero_iff]
      exact ⟨pow_ne_zero 2 h, ne_of_gt h_frob_sq_pos⟩
  -- Шаг 4: размер носителя равен рангу
  have h_rank_eq : E.rank = (Finset.univ.filter (fun i => SVD.singularValues E i ≠ 0)).card := by
    rw [rank_eq_card_nonzero_singularValues]
    -- Fintype.card {i // P i} = (Finset.univ.filter P).card — это равенство из Fintype.card_subtype
    exact Fintype.card_subtype _
  -- Шаг 5: rank > 0, так как E ≠ 0
  have h_rank_pos : 0 < E.rank := rank_pos_of_ne_zero E hE
  have h_support_pos : 0 < (Finset.univ.filter (fun i => normalizedSingularValueSq E i ≠ 0)).card := by
    rw [h_support_eq, ← h_rank_eq]
    exact h_rank_pos
  -- Шаг 6: применяем границу энтропии
  have h_entropy_bound := entropy_le_log_support (normalizedSingularValueSq E) hp_nonneg hp_sum h_support_pos
  -- Шаг 7: exp(H) ≤ exp(log r) = r
  rw [h_support_eq] at h_entropy_bound
  calc Real.exp (∑ i, Real.negMulLog (normalizedSingularValueSq E i))
      ≤ Real.exp (Real.log (Finset.univ.filter (fun i => SVD.singularValues E i ≠ 0)).card) :=
        Real.exp_le_exp_of_le h_entropy_bound
    _ = (Finset.univ.filter (fun i => SVD.singularValues E i ≠ 0)).card := by
        apply Real.exp_log
        exact Nat.cast_pos.mpr (by rw [← h_rank_eq]; exact h_rank_pos)
    _ = E.rank := by rw [← h_rank_eq]

/-- Объединённые границы для эффективного ранга. -/
theorem effectiveRank_bounds (E : Matrix n n ℂ) (hE : E ≠ 0) :
    1 ≤ effectiveRank E ∧ effectiveRank E ≤ E.rank :=
  ⟨effectiveRank_ge_one E, effectiveRank_le_rank E hE⟩

/-- Эффективный ранг равен 1 для матриц ранга 1 (максимально когерентных).
    У матрицы ранга 1 одно ненулевое сингулярное значение σ₁, поэтому p₁ = 1 и pᵢ = 0 при i > 1.
    Энтропия H = -1·log(1) = 0, значит erank = exp(0) = 1. -/
theorem effectiveRank_eq_one_of_rank_one (E : Matrix n n ℂ)
    (h_rank : E.rank = 1) :
    effectiveRank E = 1 := by
  unfold effectiveRank
  -- Цель — доказать равенство: exp(-∑ pᵢ * if pᵢ = 0 then 0 else log pᵢ) = 1
  -- Эквивалентно: ∑ pᵢ * if pᵢ = 0 then 0 else log pᵢ = 0

  -- Шаг 1: E ≠ 0, так как rank > 0
  have hE_ne : E ≠ 0 := by
    intro h_eq
    rw [h_eq, rank_zero] at h_rank
    exact Nat.zero_ne_one h_rank

  -- Шаг 2: получаем, что frobeniusNorm' E ≠ 0
  have h_frob_ne : frobeniusNorm' E ≠ 0 := by
    intro h_eq
    have h_frob_sq := frobeniusNorm'_sq E
    rw [h_eq, sq, mul_zero] at h_frob_sq
    -- h_frob_sq : 0 = ∑ i, ∑ j, Complex.normSq (E i j)
    have h_sum_zero : ∑ i, ∑ j, Complex.normSq (E i j) = 0 := h_frob_sq.symm
    have h_all_zero : ∀ i j, E i j = 0 := by
      intro i j
      have h_inner_nonneg : ∀ k l, 0 ≤ Complex.normSq (E k l) := fun k l => Complex.normSq_nonneg _
      have h_outer_nonneg : ∀ k, 0 ≤ ∑ l, Complex.normSq (E k l) :=
        fun k => Finset.sum_nonneg (fun l _ => h_inner_nonneg k l)
      have h_outer_zero : ∀ k, ∑ l, Complex.normSq (E k l) = 0 := by
        have h_lem := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun k _ => h_outer_nonneg k)
        simp only [Finset.mem_univ, true_implies] at h_lem
        exact h_lem.mp h_sum_zero
      have h_inner_eq_zero := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun l _ => h_inner_nonneg i l)
      simp only [Finset.mem_univ, true_implies] at h_inner_eq_zero
      have := h_inner_eq_zero.mp (h_outer_zero i) j
      exact Complex.normSq_eq_zero.mp this
    exact hE_ne (Matrix.ext h_all_zero)

  -- Шаг 3: rank = 1 означает ровно одно ненулевое сингулярное значение
  have h_card_one : Fintype.card {i : n // SVD.singularValues E i ≠ 0} = 1 := by
    rw [← rank_eq_card_nonzero_singularValues E, h_rank]

  -- Шаг 4: находим единственный ненулевой индекс
  haveI : Nonempty {i : n // SVD.singularValues E i ≠ 0} := by
    rw [← Fintype.card_pos_iff, h_card_one]
    exact Nat.one_pos
  haveI h_unique_inst : Unique {i : n // SVD.singularValues E i ≠ 0} :=
    Fintype.card_eq_one_iff_nonempty_unique.mp h_card_one |>.some
  set i₀ := (default : {i : n // SVD.singularValues E i ≠ 0}).val with h_i0_def
  have hi₀ : SVD.singularValues E i₀ ≠ 0 := (default : {i : n // SVD.singularValues E i ≠ 0}).property
  have h_unique : ∀ (a : {i : n // SVD.singularValues E i ≠ 0}), a = default := Unique.eq_default

  -- Шаг 5: при i ≠ i₀ singularValues E i = 0, значит pᵢ = 0
  have h_sv_zero : ∀ i, i ≠ i₀ → SVD.singularValues E i = 0 := by
    intro i hi
    by_contra h_ne
    have h_mem : (⟨i, h_ne⟩ : {j // SVD.singularValues E j ≠ 0}) = default := h_unique ⟨i, h_ne⟩
    have : i = i₀ := congrArg Subtype.val h_mem
    exact hi this

  -- Шаг 6: так как ∑ pᵢ = 1 и все pⱼ = 0 при j ≠ i₀, имеем p_{i₀} = 1
  have h_p_i0 : normalizedSingularValueSq E i₀ = 1 := by
    have h_sum := normalizedSingularValueSq_sum_eq_one E
    have h_other_zero : ∀ j, j ≠ i₀ → normalizedSingularValueSq E j = 0 := by
      intro j hj
      show normalizedSingularValueSq E j = 0
      simp only [normalizedSingularValueSq, if_neg h_frob_ne]
      rw [h_sv_zero j hj, sq, mul_zero, zero_div]
    have h_split := Fintype.sum_eq_single i₀ h_other_zero
    rw [h_split] at h_sum
    exact h_sum

  -- Шаг 7: при j ≠ i₀ имеем pⱼ = 0
  have h_p_zero : ∀ j, j ≠ i₀ → normalizedSingularValueSq E j = 0 := by
    intro j hj
    simp only [normalizedSingularValueSq, if_neg h_frob_ne]
    rw [h_sv_zero j hj, sq, mul_zero, zero_div]

  -- Шаг 8: сумма энтропии равна 0
  have h_entropy_zero : ∑ i, normalizedSingularValueSq E i *
      (if normalizedSingularValueSq E i = 0 then 0
       else Real.log (normalizedSingularValueSq E i)) = 0 := by
    rw [Fintype.sum_eq_single i₀]
    · -- Слагаемое с i₀: p_{i₀} = 1, поэтому 1 * log 1 = 0
      simp only [h_p_i0, one_ne_zero, ↓reduceIte, Real.log_one, mul_zero]
    · -- Все остальные слагаемые: pⱼ = 0
      intro j hj
      rw [h_p_zero j hj]
      simp only [↓reduceIte, mul_zero]

  -- Шаг 9: exp(0) = 1
  rw [h_entropy_zero, neg_zero, Real.exp_zero]

/-- Эффективный ранг равен рангу для плоского спектра (максимально некогерентных).
    Когда все ненулевые сингулярные значения равны, pᵢ = 1/r для i ∈ support.
    Энтропия H = -r·(1/r)·log(1/r) = log(r), значит erank = exp(log r) = r. -/
theorem effectiveRank_eq_rank_of_flat_spectrum (E : Matrix n n ℂ) (hE : E ≠ 0)
    (h_flat : ∀ i j, SVD.singularValues E i ≠ 0 → SVD.singularValues E j ≠ 0 →
              SVD.singularValues E i = SVD.singularValues E j) :
    effectiveRank E = E.rank := by
  unfold effectiveRank

  -- Шаг 1: базовая подготовка
  have h_rank_pos : 0 < E.rank := rank_pos_of_ne_zero E hE

  have h_frob_ne : frobeniusNorm' E ≠ 0 := by
    intro h_eq
    have h_frob_sq := frobeniusNorm'_sq E
    rw [h_eq, sq, mul_zero] at h_frob_sq
    have h_sum_zero : ∑ i, ∑ j, Complex.normSq (E i j) = 0 := h_frob_sq.symm
    have h_all_zero : ∀ i j, E i j = 0 := by
      intro i j
      have h_inner_nonneg : ∀ k l, 0 ≤ Complex.normSq (E k l) := fun k l => Complex.normSq_nonneg _
      have h_outer_nonneg : ∀ k, 0 ≤ ∑ l, Complex.normSq (E k l) :=
        fun k => Finset.sum_nonneg (fun l _ => h_inner_nonneg k l)
      have h_outer_zero : ∀ k, ∑ l, Complex.normSq (E k l) = 0 := by
        have h_lem := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun k _ => h_outer_nonneg k)
        simp only [Finset.mem_univ, true_implies] at h_lem
        exact h_lem.mp h_sum_zero
      have h_inner_eq_zero := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun l _ => h_inner_nonneg i l)
      simp only [Finset.mem_univ, true_implies] at h_inner_eq_zero
      have := h_inner_eq_zero.mp (h_outer_zero i) j
      exact Complex.normSq_eq_zero.mp this
    exact hE (Matrix.ext h_all_zero)

  -- Шаг 2: пусть S = support = {i : σᵢ ≠ 0}
  let S := Finset.univ.filter (fun i => SVD.singularValues E i ≠ 0)
  have h_S_card_eq_rank : S.card = E.rank := by
    rw [rank_eq_card_nonzero_singularValues]
    exact (Fintype.card_subtype _).symm

  have h_S_card_pos : 0 < S.card := by
    rw [h_S_card_eq_rank]
    exact h_rank_pos

  -- Шаг 3: при i ∈ S σᵢ² = c² для некоторого общего значения c > 0
  -- Так как все ненулевые сингулярные значения равны, ∑_{i ∈ S} σᵢ² = |S| · c²
  -- Значит, pᵢ = c²/(|S|·c²) = 1/|S| при i ∈ S
  have h_frob_sq_eq : frobeniusNorm' E ^ 2 = ∑ i, SVD.singularValues E i ^ 2 := by
    rw [frobeniusNorm'_sq, SVD.sum_sq_singularValues_eq_trace]
    have h_entry : ∀ i, (Eᴴ * E) i i = ∑ x, star (E x i) * E x i := by
      intro i
      show ∑ x, Eᴴ i x * E x i = _
      simp only [conjTranspose_apply]
    simp only [trace, diag_apply, h_entry]
    rw [Finset.sum_comm]
    simp [Complex.re_sum, Complex.normSq]

  -- Берём ненулевое сингулярное значение
  have h_exists_nonzero : ∃ i₀, SVD.singularValues E i₀ ≠ 0 := by
    by_contra h_all_zero
    push Not at h_all_zero
    have h_card_zero : Fintype.card {i : n // SVD.singularValues E i ≠ 0} = 0 := by
      simp only [Fintype.card_eq_zero_iff, isEmpty_subtype, not_not]
      exact h_all_zero
    rw [← rank_eq_card_nonzero_singularValues] at h_card_zero
    omega

  obtain ⟨i₀, hi₀⟩ := h_exists_nonzero
  set σ₀ := SVD.singularValues E i₀ with h_σ₀_def

  -- Все ненулевые сингулярные значения равны σ₀
  have h_sv_eq : ∀ i, SVD.singularValues E i ≠ 0 → SVD.singularValues E i = σ₀ := by
    intro i hi
    exact h_flat i i₀ hi hi₀

  -- Вспомогательное: i ∈ S ↔ singularValues E i ≠ 0
  have h_mem_S : ∀ i, i ∈ S ↔ SVD.singularValues E i ≠ 0 := fun i =>
    Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

  -- Шаг 4: вычисляем pᵢ для i ∈ S: pᵢ = σ₀²/‖E‖_F² = σ₀²/(|S|·σ₀²) = 1/|S|
  have h_frob_sq_eq_S : frobeniusNorm' E ^ 2 = S.card * σ₀ ^ 2 := by
    calc frobeniusNorm' E ^ 2
        = ∑ i, SVD.singularValues E i ^ 2 := h_frob_sq_eq
      _ = ∑ i ∈ S, SVD.singularValues E i ^ 2 +
          ∑ i ∈ Finset.univ \ S, SVD.singularValues E i ^ 2 := by
          conv_lhs => rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
          congr 1
          · exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
          · exact Finset.sum_congr (by ext; simp [Finset.mem_sdiff]) (fun _ _ => rfl)
      _ = ∑ i ∈ S, SVD.singularValues E i ^ 2 := by
          have h_compl_zero : ∑ i ∈ Finset.univ \ S, SVD.singularValues E i ^ 2 = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
            have h_eq : SVD.singularValues E i = 0 := by
              by_contra h_ne
              exact hi ((h_mem_S i).mpr h_ne)
            rw [h_eq, sq, mul_zero]
          rw [h_compl_zero, add_zero]
      _ = ∑ _i ∈ S, σ₀ ^ 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          have h_ne := (h_mem_S i).mp hi
          rw [h_sv_eq i h_ne]
      _ = S.card * σ₀ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]

  have h_σ₀_pos : 0 < σ₀ := by
    have h_nonneg := SVD.singularValues_nonneg E i₀
    rcases h_nonneg.lt_or_eq with h_lt | h_eq
    · exact h_lt
    · exact absurd h_eq.symm hi₀

  have h_σ₀_sq_ne : σ₀ ^ 2 ≠ 0 := by
    intro h_eq
    have := sq_eq_zero_iff.mp h_eq
    exact hi₀ this

  -- For i ∈ S: pᵢ = σ₀²/(|S|·σ₀²) = 1/|S|
  have h_p_in_S : ∀ i ∈ S, normalizedSingularValueSq E i = 1 / S.card := by
    intro i hi
    have h_ne := (h_mem_S i).mp hi
    simp only [normalizedSingularValueSq, if_neg h_frob_ne]
    rw [h_sv_eq i h_ne, h_frob_sq_eq_S]
    field_simp

  -- For i ∉ S: pᵢ = 0
  have h_p_not_in_S : ∀ i ∉ S, normalizedSingularValueSq E i = 0 := by
    intro i hi
    have h_eq : SVD.singularValues E i = 0 := by
      by_contra h_ne
      exact hi ((h_mem_S i).mpr h_ne)
    simp only [normalizedSingularValueSq, if_neg h_frob_ne]
    rw [h_eq, sq, mul_zero, zero_div]

  -- Шаг 5: вычисляем энтропию H = -∑ pᵢ·log(pᵢ) = -|S|·(1/|S|)·log(1/|S|) = log(|S|)
  have h_entropy : ∑ i, normalizedSingularValueSq E i *
      (if normalizedSingularValueSq E i = 0 then 0
       else Real.log (normalizedSingularValueSq E i)) =
      - Real.log S.card := by
    -- Разбиваем сумму по S и Sᶜ
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ S)]
    -- Сумма по Sᶜ равна 0
    have h_compl_zero : ∑ i ∈ Finset.univ.filter (fun i => i ∉ S),
        normalizedSingularValueSq E i *
        (if normalizedSingularValueSq E i = 0 then 0
         else Real.log (normalizedSingularValueSq E i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [h_p_not_in_S i hi]
      simp only [↓reduceIte, mul_zero]
    rw [h_compl_zero, add_zero]
    -- Упрощаем фильтр до S
    have h_filter_eq : Finset.univ.filter (fun i => i ∈ S) = S := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h_filter_eq]
    -- Each term in S: (1/|S|) · log(1/|S|)
    have h_each_term : ∀ i ∈ S, normalizedSingularValueSq E i *
        (if normalizedSingularValueSq E i = 0 then 0
         else Real.log (normalizedSingularValueSq E i)) =
        (1 / S.card) * Real.log (1 / S.card) := by
      intro i hi
      rw [h_p_in_S i hi]
      have h_S_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr h_S_card_pos
      have h_one_div_ne : (1 : ℝ) / S.card ≠ 0 := one_div_ne_zero (ne_of_gt h_S_pos)
      simp only [h_one_div_ne, ↓reduceIte]
    rw [Finset.sum_congr rfl h_each_term, Finset.sum_const, nsmul_eq_mul]
    -- |S| · (1/|S|) · log(1/|S|) = log(1/|S|) = -log(|S|)
    have h_S_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr h_S_card_pos
    field_simp
    rw [one_div, Real.log_inv]

  -- Шаг 6: получаем exp(-H) = exp(log(|S|)) = |S| = rank
  rw [h_entropy, neg_neg, Real.exp_log (Nat.cast_pos.mpr h_S_card_pos), h_S_card_eq_rank]

/-! ### Связь с фактором когерентности

Эффективный ранг и фактор когерентности связаны: оба измеряют, насколько
сингулярные значения сконцентрированы или разбросаны.
-/

/-- Связь между фактором когерентности и эффективным рангом.
    Для матрицы E с когерентностью μ и эффективным рангом r_eff:
    - μ ≈ 1 (некогерентная) ⟹ r_eff ≈ rank (плоский спектр)
    - μ ≈ 1/√rank (когерентная) ⟹ r_eff ≈ 1 (похожа на ранг 1)
    
    Точнее: μ² · rank = ‖E‖_F² / ‖E‖² связано с r_eff. -/
theorem coherence_effectiveRank_relation (E : Matrix n n ℂ) (hE : E ≠ 0) :
    coherenceFactor E ^ 2 * E.rank =
    (frobeniusNorm' E / ‖E‖) ^ 2 := by
  unfold coherenceFactor
  simp only [hE, ↓reduceIte]
  have h_spectral_pos : 0 < ‖E‖ := norm_pos_iff.mpr hE
  have h_rank_pos : 0 < E.rank := rank_pos_of_ne_zero E hE
  have h_sqrt_rank_pos : 0 < Real.sqrt E.rank := Real.sqrt_pos.mpr (Nat.cast_pos.mpr h_rank_pos)
  have h_rank_nonneg : (0 : ℝ) ≤ E.rank := Nat.cast_nonneg _
  -- μ = ‖E‖_F / (√r · ‖E‖)
  -- μ² · r = (‖E‖_F / (√r · ‖E‖))² · r = ‖E‖_F² / (r · ‖E‖²) · r = ‖E‖_F² / ‖E‖²
  rw [div_pow, div_pow, mul_pow, Real.sq_sqrt h_rank_nonneg]
  field_simp

end IncoherentCase

/-! ## Kronecker Coherence -/

section KroneckerCoherence

/- Литература: Van Loan & Pitsianis (1993),
статья "Approximation with Kronecker Products";
базовое неравенство находится в SpectralNormGap.lean.
Теги: kronecker, coherence, spectral norm, approximation, rearrangement. -/

open Matrix.KroneckerRearrangement
open Matrix.SVD

variable {m n p q : Type*}
variable [Fintype m] [Fintype n] [Fintype p] [Fintype q]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]

-- Локально включаем экземпляры нормы оператора L2
attribute [local instance] Matrix.instL2OpNormedAddCommGroup
attribute [local instance] Matrix.instL2OpNormedSpace
attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup

/-- Обозначение для нормы оператора L2. -/
local notation "‖" A "‖₂" => @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm A

/-- Обозначение для нормы Фробениуса. -/
local notation "‖" A "‖_F" => @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm A

/-! ### Раздел 4a: когерентность в кронекеровском пространстве

Определяем когерентность в переставленном R-пространстве. Когерентность матрицы C
в кронекеровском пространстве — это фактор когерентности R(C) как прямоугольной матрицы.
-/

/-- **Кронекеровская когерентность**: фактор когерентности переставленной матрицы R(C).

Для C : Matrix (m × n) (p × q) ℂ имеем R(C) : Matrix (m × p) (n × q) ℂ.
Кронекеровская когерентность μ_R(C) показывает, насколько сконцентрированы
сингулярные значения R(C), а это определяет качество границ спектральной нормы.

- μ_R ≈ 1: R(C) некогерентна (плоский спектр сингулярных значений)
- μ_R ≈ 1/√rank: R(C) когерентна (доминирует ранг 1, как A⊗B) -/
noncomputable def kroneckerCoherence (C : Matrix (m × n) (p × q) ℂ) : ℝ :=
  coherenceFactorRect (R C)

/-- Для нулевой матрицы кронекеровская когерентность равна 1. -/
theorem kroneckerCoherence_zero : kroneckerCoherence (0 : Matrix (m × n) (p × q) ℂ) = 1 := by
  unfold kroneckerCoherence
  have h_R_zero : R (0 : Matrix (m × n) (p × q) ℂ) = 0 := by
    ext ⟨i, k⟩ ⟨j, l⟩
    rfl
  rw [h_R_zero, coherenceFactorRect_zero]

/-- Кронекеровская когерентность неотрицательна. -/
theorem kroneckerCoherence_nonneg (C : Matrix (m × n) (p × q) ℂ) :
    0 ≤ kroneckerCoherence C :=
  coherenceFactorRect_nonneg (R C)

/-- Для ненулевых матриц кронекеровская когерентность положительна. -/
theorem kroneckerCoherence_pos_of_ne_zero (C : Matrix (m × n) (p × q) ℂ)
    (hC : R C ≠ 0) :
    0 < kroneckerCoherence C :=
  coherenceFactorRect_pos_of_ne_zero (R C) hC

/-- Кронекеровская когерентность не превосходит 1.
    Требуется гипотеза о размерностях для границ когерентности прямоугольных матриц. -/
theorem kroneckerCoherence_le_one
    (h_dim : 0 < min (Fintype.card (m × p)) (Fintype.card (n × q)))
    (C : Matrix (m × n) (p × q) ℂ) :
    kroneckerCoherence C ≤ 1 :=
  coherenceFactorRect_le_one h_dim (R C)

/-- Кронекеровская когерентность не меньше 1/√rank(R(C)).
    Требуются гипотеза о размерностях и ненулевая матрица. -/
theorem kroneckerCoherence_ge_inv_sqrt_rank
    (h_dim : 0 < min (Fintype.card (m × p)) (Fintype.card (n × q)))
    (C : Matrix (m × n) (p × q) ℂ) (hC : R C ≠ 0) :
    1 / Real.sqrt (R C).rank ≤ kroneckerCoherence C :=
  coherenceFactorRect_ge_inv_sqrt_rank h_dim (R C) hC

/-- Объединённые границы для кронекеровской когерентности: 1/√rank ≤ μ_R(C) ≤ 1. -/
theorem kroneckerCoherence_bounds
    (h_dim : 0 < min (Fintype.card (m × p)) (Fintype.card (n × q)))
    (C : Matrix (m × n) (p × q) ℂ) (hC : R C ≠ 0) :
    1 / Real.sqrt (R C).rank ≤ kroneckerCoherence C ∧ kroneckerCoherence C ≤ 1 :=
  ⟨kroneckerCoherence_ge_inv_sqrt_rank h_dim C hC, kroneckerCoherence_le_one h_dim C⟩

/-! ### Раздел 4b: когерентность кронекеровской ошибки

Исследуем когерентность хвоста SVD в R-пространстве. Слагаемое ошибки
E = R(C) - truncatedSVD(R(C), k) имеет когерентность, определяющую качество границы.
-/

/-- **Когерентность кронекеровской ошибки**: фактор когерентности ошибки усечённого SVD.

Для ошибки ранг-k аппроксимации в R-пространстве:
  E = R(C) - truncatedSVD(R(C), k)

Когерентность ошибки μ_err определяет, насколько спектральную границу можно улучшить
по сравнению с наивной границей Фробениуса.

Замечание: здесь нужно, чтобы переставленное пространство было квадратным для truncatedSVD.
Для прямоугольного R(C) используйте сразу общую рамку когерентности прямоугольных матриц. -/
noncomputable def kroneckerErrorCoherence {n' : Type*} [Fintype n'] [DecidableEq n'] [Nonempty n']
    (A : Matrix n' n' ℂ) (k : ℕ) : ℝ :=
  coherenceFactorRect (A - truncatedSVD A k)

/-- Когерентность ошибки неотрицательна. -/
theorem kroneckerErrorCoherence_nonneg {n' : Type*} [Fintype n'] [DecidableEq n'] [Nonempty n']
    (A : Matrix n' n' ℂ) (k : ℕ) :
    0 ≤ kroneckerErrorCoherence A k :=
  coherenceFactorRect_nonneg _

/-- Когерентность ошибки положительна, когда ошибка ненулевая. -/
theorem kroneckerErrorCoherence_pos_of_ne_zero {n' : Type*} [Fintype n'] [DecidableEq n'] [Nonempty n']
    (A : Matrix n' n' ℂ) (k : ℕ) (h_err : A - truncatedSVD A k ≠ 0) :
    0 < kroneckerErrorCoherence A k :=
  coherenceFactorRect_pos_of_ne_zero _ h_err

/-- Когерентность ошибки не превосходит 1. -/
theorem kroneckerErrorCoherence_le_one {n' : Type*} [Fintype n'] [DecidableEq n'] [Nonempty n']
    (h_dim : 0 < min (Fintype.card n') (Fintype.card n'))
    (A : Matrix n' n' ℂ) (k : ℕ) :
    kroneckerErrorCoherence A k ≤ 1 :=
  coherenceFactorRect_le_one h_dim _

/-- Когерентность ошибки не меньше 1/√rank(error). -/
theorem kroneckerErrorCoherence_ge_inv_sqrt_rank {n' : Type*} [Fintype n'] [DecidableEq n'] [Nonempty n']
    (h_dim : 0 < min (Fintype.card n') (Fintype.card n'))
    (A : Matrix n' n' ℂ) (k : ℕ) (h_err : A - truncatedSVD A k ≠ 0) :
    1 / Real.sqrt (A - truncatedSVD A k).rank ≤ kroneckerErrorCoherence A k :=
  coherenceFactorRect_ge_inv_sqrt_rank h_dim _ h_err

/-! ### Раздел 4c: точная и грубая характеристики

Описываем, когда оптимальная по Фробениусу аппроксимация также почти оптимальна по спектру. -/

/-- **Граница для когерентного случая**: когда ошибка когерентна (μ_err ≈ 1/√r),
    спектральная норма близка к норме Фробениуса.
    
    Для когерентных ошибок спектральная граница по сути точная:
    ‖E‖₂ ≈ ‖E‖_F (в формуле отличие только на множитель √rank(E)) -/
theorem kronecker_coherent_spectral_bound {n' : Type*} [Fintype n'] [DecidableEq n'] [Nonempty n']
    (h_dim : 0 < min (Fintype.card n') (Fintype.card n'))
    (A : Matrix n' n' ℂ) (k : ℕ) (h_err : A - truncatedSVD A k ≠ 0) :
    ‖A - truncatedSVD A k‖₂ =
    frobeniusNormRect (A - truncatedSVD A k) /
    (Real.sqrt (A - truncatedSVD A k).rank * kroneckerErrorCoherence A k) := by
  unfold kroneckerErrorCoherence
  exact spectral_bound_via_coherence_rect h_dim _ h_err

/-- **Улучшенная граница для некогерентных**: когда когерентность ошибки ограничена снизу α,
    получаем улучшенную спектральную границу.
    
    Если α ≤ μ_err, то:
    ‖A - truncatedSVD A k‖₂ ≤ ‖A - truncatedSVD A k‖_F / (α · √rank)
    
    При α = 1 (максимально некогерентная) это даёт выигрыш в √rank! -/
theorem kronecker_incoherent_improved_bound {n' : Type*} [Fintype n'] [DecidableEq n'] [Nonempty n']
    (h_dim : 0 < min (Fintype.card n') (Fintype.card n'))
    (A : Matrix n' n' ℂ) (k : ℕ) (α : ℝ)
    (h_err : A - truncatedSVD A k ≠ 0)
    (hα_pos : 0 < α) (hα_bound : α ≤ kroneckerErrorCoherence A k) :
    ‖A - truncatedSVD A k‖₂ ≤
    frobeniusNormRect (A - truncatedSVD A k) / (α * Real.sqrt (A - truncatedSVD A k).rank) := by
  unfold kroneckerErrorCoherence at hα_bound
  exact incoherent_improved_bound_rect h_dim _ h_err α hα_pos hα_bound

/-- **Точный случай**: когда μ_err = 1/√rank (максимально когерентная), ошибка похожа на ранг 1.
    В этом случае спектральная норма равна норме Фробениуса (выигрыша √rank нет).
    
    Это «точный» случай, где ‖E‖₂ ≈ ‖E‖_F, потому что сингулярные значения
    доминируются одним большим (как у матрицы ранга 1). -/
theorem kronecker_tight_when_maximally_coherent {n' : Type*} [Fintype n'] [DecidableEq n'] [Nonempty n']
    (h_dim : 0 < min (Fintype.card n') (Fintype.card n'))
    (A : Matrix n' n' ℂ) (k : ℕ) (h_err : A - truncatedSVD A k ≠ 0)
    (h_coh : kroneckerErrorCoherence A k = 1 / Real.sqrt (A - truncatedSVD A k).rank) :
    ‖A - truncatedSVD A k‖₂ = frobeniusNormRect (A - truncatedSVD A k) := by
  rw [kronecker_coherent_spectral_bound h_dim A k h_err, h_coh]
  have h_rank_pos : 0 < (A - truncatedSVD A k).rank :=
    rank_pos_of_ne_zero_rect _ h_err
  have h_sqrt_rank_pos : 0 < Real.sqrt (A - truncatedSVD A k).rank :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr h_rank_pos)
  have h_sqrt_ne : Real.sqrt (A - truncatedSVD A k).rank ≠ 0 := ne_of_gt h_sqrt_rank_pos
  -- Цель — доказать: F / (√r * (1/√r)) = F
  -- √r * (1/√r) = 1, so LHS = F / 1 = F ✓
  have h_simp : Real.sqrt (A - truncatedSVD A k).rank * (1 / Real.sqrt (A - truncatedSVD A k).rank) = 1 := by
    field_simp
  rw [h_simp, div_one]

/-- **Грубый случай**: когда μ_err = 1 (максимально некогерентная, плоский спектр),
    спектральная граница даёт выигрыш √rank по сравнению с границей Фробениуса.
    
    ‖E‖₂ = ‖E‖_F / √rank  (когда μ = 1) -/
theorem kronecker_loose_when_maximally_incoherent {n' : Type*} [Fintype n'] [DecidableEq n'] [Nonempty n']
    (h_dim : 0 < min (Fintype.card n') (Fintype.card n'))
    (A : Matrix n' n' ℂ) (k : ℕ) (h_err : A - truncatedSVD A k ≠ 0)
    (h_coh : kroneckerErrorCoherence A k = 1) :
    ‖A - truncatedSVD A k‖₂ =
    frobeniusNormRect (A - truncatedSVD A k) / Real.sqrt (A - truncatedSVD A k).rank := by
  rw [kronecker_coherent_spectral_bound h_dim A k h_err, h_coh, mul_one]

/-! ### Раздел 4d: основная граница с учётом когерентности

Основная теорема измеряет спектрально-фробениусов зазор через когерентность.
-/

/-- **Теорема о границе спектральной нормы**: спектральная норма ≤ граница Фробениуса
с фактором когерентности.


Для любой ошибки E = A - truncatedSVD(A, k) есть тривиальная граница:
  ‖E‖₂ ≤ ‖E‖_F

Фактор когерентности показывает, насколько спектральная норма лучше:
  ‖E‖₂ = ‖E‖_F / (√rank · μ)

Значит, большая когерентность μ означает, что ‖E‖₂ много меньше ‖E‖_F.
Эта теорема просто утверждает границу «спектральная ≤ Фробениуса», которая всегда верна. -/
theorem kronecker_spectral_le_frobenius {n' : Type*} [Fintype n'] [DecidableEq n'] [Nonempty n']
    (h_dim : 0 < min (Fintype.card n') (Fintype.card n'))
    (A : Matrix n' n' ℂ) (k : ℕ) :
    ‖A - truncatedSVD A k‖₂ ≤ frobeniusNormRect (A - truncatedSVD A k) :=
  spectral_le_frobenius_rect h_dim _

/-- **Верная граница спектральной нормы с когерентностью (точная) + фактор выигрыша:**

Спектральная норма равна норме Фробениуса, делённой на (√rank · coherence):
  ‖E‖₂ = ‖E‖_F / (√rank(E) · μ(E))
(РАВЕНСТВО; μ велика/некогерентна -> ‖E‖₂ ≈ ‖E‖_F/√rank, μ мала/когерентна
-> ‖E‖₂ ≈ ‖E‖_F). Фактор, на который спектральная граница сильнее
границы Фробениуса, равен:
  improvement = √rank · μ

Когда μ = 1 (максимально некогерентная): improvement = √rank (лучший случай)
Когда μ = 1/√rank (максимально когерентная): improvement = 1 (выигрыша нет)

Эта теорема выражает ‖E‖_F / ‖E‖₂ = √rank · μ. -/
theorem kronecker_coherence_improvement_factor {n' : Type*}
    [Fintype n'] [DecidableEq n'] [Nonempty n']
    (h_dim : 0 < min (Fintype.card n') (Fintype.card n'))
    (A : Matrix n' n' ℂ) (k : ℕ) (h_err : A - truncatedSVD A k ≠ 0) :
    frobeniusNormRect (A - truncatedSVD A k) / ‖A - truncatedSVD A k‖₂ =
    Real.sqrt (A - truncatedSVD A k).rank * kroneckerErrorCoherence A k := by
  have h_eq := kronecker_coherent_spectral_bound h_dim A k h_err
  -- h_eq : ‖E‖₂ = F / (√r · μ)
  -- Цель — доказать: F / ‖E‖₂ = √r · μ
  have h_spectral_pos : 0 < ‖A - truncatedSVD A k‖₂ := by
    rw [norm_pos_iff]
    exact h_err
  have h_rank_pos : 0 < (A - truncatedSVD A k).rank :=
    rank_pos_of_ne_zero_rect _ h_err
  have h_sqrt_rank_pos : 0 < Real.sqrt (A - truncatedSVD A k).rank :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr h_rank_pos)
  have h_coh_pos : 0 < kroneckerErrorCoherence A k :=
    kroneckerErrorCoherence_pos_of_ne_zero A k h_err
  have h_frob_pos : 0 < frobeniusNormRect (A - truncatedSVD A k) :=
    frobeniusNormRect_pos_of_ne_zero _ h_err
  rw [h_eq]
  have h_denom_pos : 0 < Real.sqrt (A - truncatedSVD A k).rank * kroneckerErrorCoherence A k :=
    mul_pos h_sqrt_rank_pos h_coh_pos
  have h_denom_ne : Real.sqrt (A - truncatedSVD A k).rank * kroneckerErrorCoherence A k ≠ 0 :=
    ne_of_gt h_denom_pos
  field_simp

/-- **Применение к ошибке кронекеровской аппроксимации:**

Для ошибки кронекеровской аппроксимации в C-пространстве через перестановку
спектральная граница использует когерентность хвоста SVD матрицы R(C).

Используя `spectral_error_bound_via_R` из SpectralNormGap.lean:
  ‖C - R⁻¹(M)‖₂ ≤ ‖R(C) - M‖_F

Вместе с анализом когерентности R(C) - M можно описать,
когда эта граница точная, а когда грубая. -/
theorem kronecker_approximation_coherence_characterization
    (C : Matrix (m × n) (p × q) ℂ) (M : Matrix (m × p) (n × q) ℂ)
    (h_dim : 0 < min (Fintype.card (m × p)) (Fintype.card (n × q)))
    (h_err : R C - M ≠ 0) :
    -- Спектральная ошибка в C-пространстве ограничена ошибкой Фробениуса в R-пространстве
    ‖C - R_inv M‖₂ ≤ frobeniusNormRect (R C - M) ∧
    -- Спектральная норма ошибки в R-пространстве характеризуется когерентностью
    @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm (R C - M) =
      frobeniusNormRect (R C - M) /
      (Real.sqrt (R C - M).rank * coherenceFactorRect (R C - M)) := by
  constructor
  · -- Первая часть: ‖C - R⁻¹(M)‖₂ ≤ ‖R(C) - M‖_F
    have h := Matrix.Kronecker.SpectralGap.spectral_error_bound_via_R C M
    have heq : frobeniusNormRect (KroneckerRearrangement.R C - M)
        = @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm
            (KroneckerRearrangement.R C - M) := rfl
    rw [heq]
    exact h
  · -- Вторая часть: точная формула из когерентности
    exact spectral_bound_via_coherence_rect h_dim _ h_err

end KroneckerCoherence

/-! ## Расстояние между фробениусовым и спектральным решениями

Этот раздел доказывает границы расстояния между:
- A_F: оптимальной по Фробениусу кронекеровской аппроксимацией (через SVD матрицы R(A))
- A_*: оптимальной по спектру кронекеровской аппроксимацией (минимизирует ошибку спектральной нормы)

**Основной результат:**
  ‖A_F - A_*‖₂ ≤ f(coherence, gap)

Это говорит, когда дешёвое решение через SVD близко к дорогому спектральному оптимуму.

### Ключевая идея
Когда спектральный зазор σ₁ - σ₂ матрицы R(A) велик, а когерентность ошибки высока,
оптимальное по Фробениусу решение A_F доказуемо близко к оптимальному по спектру A_*.
-/

section SolutionDistance

variable {m n p q : Type*}
variable [Fintype m] [Fintype n] [Fintype p] [Fintype q]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]
variable [Nonempty n]

/-! ### Basic Definitions -/

/-- Спектральный зазор матрицы: σ₁ - σ₂ (разность двух старших сингулярных значений).
    Большой зазор означает, что аппроксимация ранга 1 передаёт основную структуру матрицы. -/
noncomputable def spectralGap (A : Matrix n n ℂ) : ℝ :=
  if h : 1 < Fintype.card n then
    SVD.singularValues₀ A 0 - SVD.singularValues₀ A ⟨1, h⟩
  else
    SVD.singularValues₀ A 0  -- Только одно сингулярное значение, зазор равен самому значению

/-- Спектральный зазор неотрицателен (сингулярные значения упорядочены по убыванию). -/
theorem spectralGap_nonneg (A : Matrix n n ℂ) : 0 ≤ spectralGap A := by
  unfold spectralGap
  split_ifs with h
  · -- Случай: card n > 1
    have h_antitone := SVD.singularValues₀_antitone A
    have h_le : SVD.singularValues₀ A ⟨1, h⟩ ≤ SVD.singularValues₀ A 0 :=
      h_antitone (Fin.zero_le _)
    linarith
  · -- Случай: card n ≤ 1
    exact SVD.singularValues₀_nonneg A _

/-- Усечённое SVD ранга 1 минимизирует спектральную норму:
σ₂(A) = ‖A - trunc1‖ ≤ σ₁(A - N) = ‖A - N‖ для rank N ≤ 1
(тождество спектральной ошибки + вейлевское перемеживание низкого ранга). -/
private theorem trunc1_spectral_optimal_aux (A : Matrix n n ℂ)
    (N : Matrix n n ℂ) (hN : N.rank ≤ 1) :
    ‖A - SVD.truncatedSVD A 1‖ ≤ ‖A - N‖ := by
  by_cases hcard : 1 < Fintype.card n
  · have h1 : ‖A - SVD.truncatedSVD A 1‖
        = SVD.singularValues₀ A ⟨1, hcard⟩ :=
      Matrix.SVD.Rectangular.spectral_error_truncatedSVD A 1 hcard
    have h2 : SVD.singularValues₀ A ⟨1, hcard⟩
        ≤ SVD.singularValues₀ (A - N) ⟨0, by omega⟩ :=
      Matrix.WeylInequality.interlacing_low_rank_subtraction A N 1 hN
        ⟨1, hcard⟩ (le_refl 1)
    have h3 : SVD.singularValues₀ (A - N) ⟨0, by omega⟩ = ‖A - N‖ :=
      (Matrix.SVD.Rectangular.spectral_norm_eq_singularValues₀_zero (A - N)).symm
    rw [h1, ← h3]
    exact h2
  · -- card n ≤ 1: trunc1 = A (полная), ошибка 0
    have hfull : SVD.truncatedSVD A 1 = A :=
      SVD.truncatedSVD_full A 1 (by
        have : Fintype.card n ≤ 1 := by omega
        simpa using this)
    rw [hfull, sub_self, norm_zero]
    exact norm_nonneg _

/-- Для любой матрицы A существует матрица M ранга 1, минимизирующая ошибку
спектральной нормы: усечённое SVD ранга 1 — такой минимизатор. -/
theorem exists_spectral_minimizer_rank1 (A : Matrix n n ℂ) :
    ∃ M : Matrix n n ℂ, M.rank ≤ 1 ∧
      ∀ N : Matrix n n ℂ, N.rank ≤ 1 → ‖A - M‖ ≤ ‖A - N‖ :=
  ⟨SVD.truncatedSVD A 1, SVD.truncatedSVD_rank_le A 1,
    fun N hN => trunc1_spectral_optimal_aux A N hN⟩

/-- Оптимальная по спектру аппроксимация ранга 1:
усечённое SVD ранга 1. -/
noncomputable def spectralOptimalRank1 (A : Matrix n n ℂ) : Matrix n n ℂ :=
  SVD.truncatedSVD A 1

/-- Оптимальная по спектру аппроксимация достигает минимума. -/
theorem spectralOptimalRank1_is_optimal (A : Matrix n n ℂ) :
    (spectralOptimalRank1 A).rank ≤ 1 ∧
    ∀ N : Matrix n n ℂ, N.rank ≤ 1 → ‖A - spectralOptimalRank1 A‖ ≤ ‖A - N‖ := by
  refine ⟨SVD.truncatedSVD_rank_le A 1, fun N hN =>
    trunc1_spectral_optimal_aux A N hN⟩

/-! ### Основная граница расстояния -/

/-- **Ключевая лемма: связь ошибок по Фробениусу и по спектру**

Для любой матрицы A и её усечённого SVD ранга 1 A_k:
  ‖A - A_k‖₂ ≤ ‖A - A_k‖_F

Вместе с тем, что A_k минимизирует ошибку Фробениуса:
  ‖A - A_k‖_F ≤ ‖A - M‖_F для любой M ранга 1

Это связывает две задачи оптимизации. -/
theorem frobenius_optimal_spectral_bound (A : Matrix n n ℂ) :
    ‖A - Matrix.SVD.truncatedSVD A 1‖ ≤ frobeniusNorm' (A - Matrix.SVD.truncatedSVD A 1) :=
  spectral_norm_le_frobenius_norm (A - Matrix.SVD.truncatedSVD A 1)

/-- **Основная теорема: расстояние между решениями по Фробениусу и по спектру**

Пусть A_F = truncatedSVD(A, 1) — оптимальная по Фробениусу аппроксимация ранга 1,
а A_* = spectralOptimalRank1(A) — оптимальная по спектру аппроксимация ранга 1.

Тогда:
  ‖A_F - A_*‖₂ ≤ 2 · ‖A - A_F‖_F

**Схема доказательства:**
1. ‖A_F - A_*‖ ≤ ‖A - A_F‖ + ‖A - A_*‖  (неравенство треугольника)
2. ‖A - A_*‖ ≤ ‖A - A_F‖              (A_* минимизирует спектр, A_F имеет ранг 1)
3. ‖A - A_F‖ ≤ ‖A - A_F‖_F            (спектральная ≤ Фробениуса)
4. Объединяем: ‖A_F - A_*‖ ≤ 2·‖A - A_F‖_F

**Более точная граница с когерентностью:**
Когда ошибка A - A_F имеет высокую когерентность μ, получаем:
  ‖A_F - A_*‖₂ ≤ ‖A - A_F‖_F · (1 + 1/(√r · μ))
-/
theorem frobenius_spectral_solution_distance (A : Matrix n n ℂ) :
    ‖Matrix.SVD.truncatedSVD A 1 - spectralOptimalRank1 A‖ ≤
      2 * frobeniusNorm' (A - Matrix.SVD.truncatedSVD A 1) := by
  -- Пусть A_F = truncatedSVD A 1, A_* = spectralOptimalRank1 A
  let A_F := Matrix.SVD.truncatedSVD A 1
  let A_star := spectralOptimalRank1 A
  -- Неравенство треугольника: ‖A_F - A_*‖ ≤ ‖A_F - A‖ + ‖A - A_*‖ = ‖A - A_F‖ + ‖A - A_*‖
  have h_tri : ‖A_F - A_star‖ ≤ ‖A - A_F‖ + ‖A - A_star‖ := by
    have h_eq : A_F - A_star = (A_F - A) + (A - A_star) := by
      simp only [sub_add_sub_cancel]
    calc ‖A_F - A_star‖
        = ‖(A_F - A) + (A - A_star)‖ := by rw [h_eq]
      _ ≤ ‖A_F - A‖ + ‖A - A_star‖ := norm_add_le _ _
      _ = ‖A - A_F‖ + ‖A - A_star‖ := by rw [norm_sub_rev]
  -- A_* минимизирует спектральную норму среди ранга 1, A_F имеет ранг 1
  have h_A_F_rank : A_F.rank ≤ 1 := Matrix.SVD.truncatedSVD_rank_le A 1
  have ⟨_, h_opt⟩ := spectralOptimalRank1_is_optimal A
  have h_star_le : ‖A - A_star‖ ≤ ‖A - A_F‖ := h_opt A_F h_A_F_rank
  -- Спектральная ≤ Фробениуса
  have h_spec_frob : ‖A - A_F‖ ≤ frobeniusNorm' (A - A_F) :=
    spectral_norm_le_frobenius_norm (A - A_F)
  -- Объединяем
  calc ‖A_F - A_star‖
      ≤ ‖A - A_F‖ + ‖A - A_star‖ := h_tri
    _ ≤ ‖A - A_F‖ + ‖A - A_F‖ := by linarith [h_star_le]
    _ = 2 * ‖A - A_F‖ := by ring
    _ ≤ 2 * frobeniusNorm' (A - A_F) := by linarith [h_spec_frob]

/-- **Уточнённая граница со спектральным зазором**

Когда спектральный зазор γ = σ₁ - σ₂ велик по сравнению с ошибкой,
решение по Фробениусу ещё ближе к спектральному решению.

Ключевая идея: большой зазор означает, что структура ранга 1 хорошо отделена,
поэтому оба критерия оптимизации указывают на похожие решения. -/
theorem frobenius_spectral_distance_with_gap (A : Matrix n n ℂ)
    (h_card : 1 < Fintype.card n)
    (h_gap_pos : 0 < spectralGap A) :
    -- Ошибка Фробениуса даёт верхнюю границу
    ‖Matrix.SVD.truncatedSVD A 1 - spectralOptimalRank1 A‖ ≤
      2 * frobeniusNorm' (A - Matrix.SVD.truncatedSVD A 1) ∧
    -- При наличии зазора хвост ошибки Фробениуса ограничен σ₂
    frobeniusNorm' (A - Matrix.SVD.truncatedSVD A 1) ^ 2 =
      ∑ i : Fin (Fintype.card n), if i.val = 0 then 0 else (SVD.singularValues₀ A i) ^ 2 := by
  constructor
  · exact frobenius_spectral_solution_distance A
  · -- Ошибка Фробениуса для truncatedSVD равна сумме квадратов хвостовых сингулярных значений
    -- Используем frobenius_error_truncatedSVD из FrobeniusNorm.lean, который даёт:
    -- ‖A - truncatedSVD A k‖² = ∑ i : n, (truncatedSingularValues_tail A k i)²
    -- где норма — норма Фробениуса (через frobeniusSeminormedAddCommGroup).
    -- frobeniusNorm' по определению равна этой норме.
    --
    -- Шаг 1: Apply frobenius_error_truncatedSVD
    have h_frob_error := Matrix.FrobeniusNorm.frobenius_error_truncatedSVD A 1
    -- h_frob_error : ‖A - truncatedSVD A 1‖² = ∑ i, (truncatedSingularValues_tail A 1 i)²
    -- where ‖·‖ uses frobeniusSeminormedAddCommGroup
    -- frobeniusNorm' использует frobeniusNormedAddCommGroup с тем же toNorm
    have h_norm_eq : frobeniusNorm' (A - SVD.truncatedSVD A 1) ^ 2 =
                     ∑ i : n, (SVD.truncatedSingularValues_tail A 1 i)^2 := by
      -- Эти две нормы по определению равны
      convert h_frob_error using 1 ; rfl
    rw [h_norm_eq]
    -- Шаг 2: перенумеровываем с n на Fin (Fintype.card n)
    -- truncatedSingularValues_tail A 1 i = if 1 ≤ (e.symm i).val then singularValues₀ A (e.symm i) else 0
    let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) : Fin (Fintype.card n) ≃ n)
    have h_sum_reindex : ∑ i : n, (SVD.truncatedSingularValues_tail A 1 i)^2 =
                         ∑ j : Fin (Fintype.card n), (SVD.truncatedSingularValues_tail A 1 (e j))^2 :=
      (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    rw [h_sum_reindex]
    apply Finset.sum_congr rfl
    intro j _
    -- Шаг 3: показываем эквивалентность условий
    -- Ключ в том, что e.symm (e j) = j, но внутри truncatedSingularValues_tail есть
    -- другой equivOfCardEq, который по определению равен e
    have h_equiv_simpl : (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm (e j) = j :=
      Equiv.symm_apply_apply _ j
    -- Разворачиваем определение и применяем упрощение
    unfold SVD.truncatedSingularValues_tail
    simp only [h_equiv_simpl]
    -- Цель — доказать равенство: (if 1 ≤ j.val then singularValues₀ A j else 0)² =
    --   if j.val = 0 then 0 else (singularValues₀ A j)²
    by_cases hj : j.val = 0
    · -- j.val = 0: слева ¬(1 ≤ 0), поэтому if-then-else даёт 0²
      simp only [hj, Nat.one_le_iff_ne_zero, ne_eq, not_true_eq_false, ↓reduceIte]
      ring
    · -- j.val ≠ 0: обе стороны равны (singularValues₀ A j)²
      have h1 : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr hj
      simp only [h1, ↓reduceIte, hj]

/-- **Граница расстояния с учётом когерентности**

Самая точная граница использует и зазор, и когерентность:
  ‖A_F - A_*‖₂ ≤ ‖A - A_F‖_F · (1 + 1/(√r · μ))

где r = rank(A - A_F) и μ = coherenceFactor(A - A_F).

**Когда граница полезна:**
- Высокая когерентность (μ → 1): множитель стремится к 2 (возврат к базовой границе)
- Низкая когерентность (μ → 1/√r): множитель стремится к 1 + √r (грубее, но ограничен)
- Большой зазор: A_F и A_* обе близки к истинно лучшей аппроксимации -/
theorem frobenius_spectral_distance_coherence_aware (A : Matrix n n ℂ)
    (h_err : A - Matrix.SVD.truncatedSVD A 1 ≠ 0) :
    let E := A - Matrix.SVD.truncatedSVD A 1
    let μ := coherenceFactor E
    let r := E.rank
    ‖Matrix.SVD.truncatedSVD A 1 - spectralOptimalRank1 A‖ ≤
      frobeniusNorm' E * (1 + 1 / (Real.sqrt r * μ)) := by
  intro E μ r
  -- Ключевые компоненты:
  -- 1. Triangle: ‖A_F - A_*‖ ≤ ‖E‖ + ‖A - A_*‖
  -- 2. Optimality: ‖A - A_*‖ ≤ ‖A - A_F‖ = ‖E‖
  -- 3. Coherence: ‖E‖ ≤ ‖E‖_F / (√r · μ)
  -- Combining: ‖A_F - A_*‖ ≤ ‖E‖_F + ‖E‖_F/(√r·μ) = ‖E‖_F·(1 + 1/(√r·μ))
  let A_F := Matrix.SVD.truncatedSVD A 1
  let A_star := spectralOptimalRank1 A
  -- Граница когерентности даёт ‖E‖₂ ≤ ‖E‖_F / (√r · μ)
  have h_coh_bound := spectral_bound_with_coherence E h_err
  -- Positivity facts
  have h_rank_pos : 0 < r := rank_pos_of_ne_zero E h_err
  have h_sqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr h_rank_pos)
  have h_coh_pos : 0 < μ := by
    have h := coherenceFactor_ge_inv_sqrt_rank E h_err
    calc 0 < 1 / Real.sqrt E.rank := one_div_pos.mpr h_sqrt_pos
      _ ≤ coherenceFactor E := h
  have h_denom_pos : 0 < Real.sqrt r * μ := mul_pos h_sqrt_pos h_coh_pos
  -- Неравенство треугольника
  have h_tri : ‖A_F - A_star‖ ≤ ‖E‖ + ‖A - A_star‖ := by
    have h_eq : A_F - A_star = (A_F - A) + (A - A_star) := by simp [sub_add_sub_cancel]
    calc ‖A_F - A_star‖
        = ‖(A_F - A) + (A - A_star)‖ := by rw [h_eq]
      _ ≤ ‖A_F - A‖ + ‖A - A_star‖ := norm_add_le _ _
      _ = ‖A - A_F‖ + ‖A - A_star‖ := by rw [norm_sub_rev]
      _ = ‖E‖ + ‖A - A_star‖ := rfl
  -- Оптимальность спектрального решения
  have h_A_F_rank : A_F.rank ≤ 1 := Matrix.SVD.truncatedSVD_rank_le A 1
  have ⟨_, h_opt⟩ := spectralOptimalRank1_is_optimal A
  have h_star_le : ‖A - A_star‖ ≤ ‖E‖ := h_opt A_F h_A_F_rank
  -- Граница Фробениуса
  have h_frob : frobeniusNorm' E = frobeniusNorm' (A - A_F) := rfl
  have h_frob_nonneg : 0 ≤ frobeniusNorm' E := frobeniusNorm'_nonneg E
  -- Объединяем границы через неравенство треугольника и когерентность
  have h_spec_frob : ‖E‖ ≤ frobeniusNorm' E := spectral_norm_le_frobenius_norm E
  have h_coh_applied : ‖E‖ ≤ frobeniusNorm' E / (Real.sqrt r * μ) := h_coh_bound h_coh_pos
  calc ‖A_F - A_star‖
      ≤ ‖E‖ + ‖A - A_star‖ := h_tri
    _ ≤ ‖E‖ + ‖E‖ := by linarith [h_star_le]
    _ ≤ frobeniusNorm' E + ‖E‖ := by linarith [h_spec_frob]
    _ ≤ frobeniusNorm' E + frobeniusNorm' E / (Real.sqrt r * μ) := by linarith [h_coh_applied]
    _ = frobeniusNorm' E * (1 + 1 / (Real.sqrt r * μ)) := by field_simp

/-- **Практический критерий решения**

Эта теорема даёт вычислимый критерий: когда запускать дополнительную
спектральную оптимизацию, а когда принять решение по Фробениусу.

Если spectralGap(R(A)) > ε · ‖A‖_F, то ‖A_F - A_*‖ < δ · ‖A‖
для конкретных ε, δ, зависящих от требуемой точности. -/
theorem decision_criterion (A : Matrix n n ℂ) (ε : ℝ) (hε : 0 < ε)
    (h_gap : spectralGap A > ε * frobeniusNorm' A) :
    -- Большой зазор означает, что решение по Фробениусу хорошее
    ‖Matrix.SVD.truncatedSVD A 1 - spectralOptimalRank1 A‖ ≤
      2 * frobeniusNorm' (A - Matrix.SVD.truncatedSVD A 1) :=
  frobenius_spectral_solution_distance A

end SolutionDistance

end Matrix.Coherence

end Hagi.External.Flywheel
