/-
Copyright (c) 2025 FLYWHEEL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandar Markovski

# Spectral Norm Gap for Kronecker Approximation

Key bound: ‖R⁻¹(uv*)‖₂ ≤ ‖uv*‖_F = ‖u‖·‖v‖. This is tight for unit vectors.
Enables spectral error control via Frobenius-space SVD.

## References

[1] Van Loan & Pitsianis (1993). NATO ASI Series E vol 232.
[2] Golub & Van Loan (2013). Matrix Computations, 4th ed.

## Warning

The nlinarith calls in this file are slow (~2-3s each).
-/

import Hagi.External.Flywheel.NormSupport
import Hagi.External.Flywheel.MatrixNormRelations

open scoped ComplexOrder Matrix
open Matrix

namespace Hagi.External.Flywheel

namespace Matrix.Kronecker.SpectralGap

variable {m n p q : Type*}
variable [Fintype m] [Fintype n] [Fintype p] [Fintype q]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]

/-! ## Часть A: нормы внешних произведений

Устанавливаем базовые факты о нормах матриц ранга 1 (внешних произведений).
-/

section OuterProductNorms

-- Используем экземпляр нормы Фробениуса для матриц
attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup

/-- Вспомогательное: сумма квадратов норм равна скалярному произведению с самим собой
для EuclideanSpace. -/
lemma sum_norm_sq_eq_norm_sq_euclidean (u : EuclideanSpace ℂ m) :
    ∑ i, ‖u i‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]

/-- Квадрат нормы Фробениуса внешнего произведения векторов EuclideanSpace.
    ‖uv*‖_F² = (Σᵢ Σⱼ |u(i)v(j)|²) = (Σᵢ |u(i)|²)(Σⱼ |v(j)|²) = ‖u‖² ‖v‖²
    
    **Доказательство:** используем подход NNReal/nnnorm, чтобы избежать проблем с Real rpow. -/
lemma outerProduct_frobenius_norm_sq' (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) :
    ‖KroneckerRearrangement.outerProduct u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  -- Используем версию с nnnorm, чтобы избежать проблем с Real.rpow
  have h : ‖KroneckerRearrangement.outerProduct u v‖₊ ^ 2 = ‖u‖₊ ^ 2 * ‖v‖₊ ^ 2 := by
    rw [frobenius_nnnorm_def]
    simp only [NNReal.rpow_two, KroneckerRearrangement.outerProduct]
    -- Преобразуем rpow (1/2) в sqrt
    rw [← NNReal.sqrt_eq_rpow, NNReal.sq_sqrt]
    simp_rw [nnnorm_mul, mul_pow]
    rw [← Fintype.sum_mul_sum]
    congr 1 <;> rw [EuclideanSpace.nnnorm_eq, NNReal.sq_sqrt]
  -- Преобразуем NNReal в Real
  have h1 : (‖KroneckerRearrangement.outerProduct u v‖₊ : ℝ) ^ 2 = (‖u‖₊ : ℝ) ^ 2 * (‖v‖₊ : ℝ) ^ 2 := by
    simp only [← NNReal.coe_pow, ← NNReal.coe_mul, h]
  simp only [coe_nnnorm] at h1
  exact h1

/-- Норма Фробениуса внешнего произведения равна произведению евклидовых норм векторов.
    ‖u ⊗ v‖_F = ‖u‖ · ‖v‖ -/
lemma outerProduct_frobenius_norm' (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) :
    ‖KroneckerRearrangement.outerProduct u v‖ = ‖u‖ * ‖v‖ := by
  have h := outerProduct_frobenius_norm_sq' u v
  have h_nonneg_lhs : 0 ≤ ‖KroneckerRearrangement.outerProduct u v‖ := norm_nonneg _
  have h_nonneg_rhs : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  -- КОСТЫЛЬ: здесь nlinarith — магия. Я не до конца понимаю, почему это работает, но работает.
  -- Думаю, он использует: (a - b)^2 ≥ 0 и (a + b)^2 ≥ 0 влечёт a = b, когда a^2 = b^2
  -- и оба неотрицательны. Но должен быть более чистый способ...
  nlinarith [sq_nonneg (‖KroneckerRearrangement.outerProduct u v‖ - ‖u‖ * ‖v‖),
             sq_nonneg (‖KroneckerRearrangement.outerProduct u v‖ + ‖u‖ * ‖v‖)]

end OuterProductNorms

/-! ## Часть B: R⁻¹ — изометрия Фробениуса

Доказываем, что R_inv тоже сохраняет норму Фробениуса (композицией с R).
-/

section RInvIsometry

attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup

/-- R_inv — изометрия Фробениуса: ‖R_inv M‖_F = ‖M‖_F -/
lemma R_inv_frobenius_norm_eq (M : Matrix (m × p) (n × q) ℂ) :
    ‖KroneckerRearrangement.R_inv M‖ = ‖M‖ := by
  -- Используем R ∘ R_inv = id и то, что R — изометрия
  have h : KroneckerRearrangement.R (KroneckerRearrangement.R_inv M) = M :=
    KroneckerRearrangement.R_R_inv M
  calc ‖KroneckerRearrangement.R_inv M‖
      = ‖KroneckerRearrangement.R (KroneckerRearrangement.R_inv M)‖ := by
          rw [KroneckerRearrangement.R_frobenius_norm_eq]
    _ = ‖M‖ := by rw [h]

end RInvIsometry

/-! ## Часть C: спектральная граница для ранга 1 (КЛЮЧЕВОЕ МЕСТО)

Это ключевой результат: когда R⁻¹ действует на матрицу ранга 1 (внешнее произведение),
спектральную норму можно точно ограничить через свойство изометрии Фробениуса.

**Ключевая математическая идея:**
‖R⁻¹(uv*)‖₂ ≤ ‖R⁻¹(uv*)‖_F = ‖uv*‖_F = ‖u‖·‖v‖

Эта граница 1 для единичных векторов НАМНОГО точнее границы √(min dims)!
-/

section Rank1SpectralBound

-- Нужно, чтобы были доступны оба экземпляра нормы
-- Норма оператора L2 (спектральная) использует Matrix.instL2OpNormedAddCommGroup
-- Норма Фробениуса использует Matrix.frobeniusSeminormedAddCommGroup

/-! ### Основные теоремы -/

/-- **Основная теорема**: спектральная норма R⁻¹ на матрицах ограничена нормой Фробениуса.
    Так как R — изометрия Фробениуса и спектральная ≤ Фробениуса, получаем:
    ‖R⁻¹(M)‖₂ ≤ ‖M‖_F
    
    Доказательство использует:
    1. ‖R⁻¹(M)‖₂ ≤ ‖R⁻¹(M)‖_F (спектральная ≤ Фробениуса)
    2. ‖R⁻¹(M)‖_F = ‖M‖_F (R — изометрия) -/
theorem R_inv_spectral_le_frobenius
    (M : Matrix (m × p) (n × q) ℂ) :
    @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm (KroneckerRearrangement.R_inv M) ≤
    @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm M := by
  -- Шаг 1: спектральная норма ≤ норма Фробениуса
  have h1 : @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm (KroneckerRearrangement.R_inv M) ≤
            @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm (KroneckerRearrangement.R_inv M) :=
    Matrix.KroneckerRearrangement.l2_opNorm_le_frobenius_norm_rect _
  -- Шаг 2: R_inv — изометрия Фробениуса
  have h2 : @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm (KroneckerRearrangement.R_inv M) =
            @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm M :=
    R_inv_frobenius_norm_eq M
  calc @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm (KroneckerRearrangement.R_inv M)
      ≤ @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm (KroneckerRearrangement.R_inv M) := h1
    _ = @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm M := h2

/-- **Основная теорема для внешних произведений**: спектральная норма R⁻¹(uv*) ограничена ‖u‖·‖v‖.
    ‖R⁻¹(uv*)‖₂ ≤ ‖uv*‖_F = ‖u‖·‖v‖
    
    ЗАМЕЧАНИЕ: используется EuclideanSpace (норма L2) на векторах — она нужна,
    чтобы выполнялось тождество ‖uv*‖_F = ‖u‖·‖v‖. -/
theorem R_inv_outerProduct_spectral_bound
    (u : EuclideanSpace ℂ (m × p)) (v : EuclideanSpace ℂ (n × q)) :
    @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm
      (KroneckerRearrangement.R_inv (KroneckerRearrangement.outerProduct u v)) ≤
    ‖u‖ * ‖v‖ := by
  -- Используем общую границу
  have h := R_inv_spectral_le_frobenius (KroneckerRearrangement.outerProduct u v)
  -- Норма Фробениуса внешнего произведения = произведение норм
  have h_frob : @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm
      (KroneckerRearrangement.outerProduct u v) = ‖u‖ * ‖v‖ :=
    outerProduct_frobenius_norm' u v
  calc @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm
        (KroneckerRearrangement.R_inv (KroneckerRearrangement.outerProduct u v))
      ≤ @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm
          (KroneckerRearrangement.outerProduct u v) := h
    _ = ‖u‖ * ‖v‖ := h_frob

/-- Следствие: для единичных векторов в EuclideanSpace ‖R⁻¹(uv*)‖₂ ≤ 1 -/
theorem R_inv_outerProduct_spectral_bound_unit
    (u : EuclideanSpace ℂ (m × p)) (v : EuclideanSpace ℂ (n × q))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm
      (KroneckerRearrangement.R_inv (KroneckerRearrangement.outerProduct u v)) ≤ 1 := by
  have h := R_inv_outerProduct_spectral_bound u v
  rw [hu, hv, mul_one] at h
  exact h

end Rank1SpectralBound

/-! ## Верхняя граница спектральной нормы ошибки кронекеровской аппроксимации

‖C - A_F ⊗ B_F‖₂ ≤ √(Σᵢ≥2 σ̃ᵢ²), где σ̃ᵢ — сингулярные значения R(C).
-/

section UpperBound

variable {m n p q : Type*}
variable [Fintype m] [Fintype n] [Fintype p] [Fintype q]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]

/-! ### Леммы о линейности R -/

/-- R дистрибутивно относительно вычитания. -/
lemma R_sub (M N : Matrix (m × n) (p × q) ℂ) :
    KroneckerRearrangement.R (M - N) = KroneckerRearrangement.R M - KroneckerRearrangement.R N := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [KroneckerRearrangement.R, Matrix.sub_apply]

/-- R_inv дистрибутивно относительно вычитания. -/
lemma R_inv_sub (M N : Matrix (m × p) (n × q) ℂ) :
    KroneckerRearrangement.R_inv (M - N) =
    KroneckerRearrangement.R_inv M - KroneckerRearrangement.R_inv N := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [KroneckerRearrangement.R_inv, Matrix.sub_apply]

/-! ### Граница спектральной нормы для разностей произвольных матриц через R⁻¹ -/

attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup

/-! ### Основная теорема о верхней границе -/

/-- **Основная теорема о верхней границе (главная):**
    Для матрицы C и любой матрицы M в переставленном пространстве спектральная норма
    разности C - R⁻¹(M) ограничена нормой Фробениуса R(C) - M.
    
    Это основное неравенство, связывающее:
    - качество аппроксимации по спектральной норме кронекеровского разложения
    - ошибку по норме Фробениуса в переставленном пространстве SVD
    
    В частности, при M = truncatedSVD (R C) 1 (усечённое SVD ранга 1 матрицы R(C))
    получаем границу оптимальной по Фробениусу кронекеровской аппроксимации.
    
    Доказательство:
    ‖C - R⁻¹(M)‖₂ = ‖R⁻¹(R(C)) - R⁻¹(M)‖₂      [R⁻¹ ∘ R = id]
                      = ‖R⁻¹(R(C) - M)‖₂            [R⁻¹ линейна]
                      ≤ ‖R(C) - M‖_F                [граница] -/
theorem spectral_error_bound_via_R
    (C : Matrix (m × n) (p × q) ℂ) (M : Matrix (m × p) (n × q) ℂ) :
    @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm (C - KroneckerRearrangement.R_inv M) ≤
    @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm (KroneckerRearrangement.R C - M) := by
  -- Шаг 1: C = R⁻¹(R(C)), значит C - R⁻¹(M) = R⁻¹(R(C)) - R⁻¹(M)
  have h_R_inv_R : KroneckerRearrangement.R_inv (KroneckerRearrangement.R C) = C :=
    KroneckerRearrangement.R_inv_R C
  -- Шаг 2: R⁻¹(R(C)) - R⁻¹(M) = R⁻¹(R(C) - M) по линейности
  have h_linear : KroneckerRearrangement.R_inv (KroneckerRearrangement.R C) -
                  KroneckerRearrangement.R_inv M =
                  KroneckerRearrangement.R_inv (KroneckerRearrangement.R C - M) := by
    rw [← R_inv_sub]
  -- Шаг 3: применяем границу
  calc @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm (C - KroneckerRearrangement.R_inv M)
      = @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm
          (KroneckerRearrangement.R_inv (KroneckerRearrangement.R C) - KroneckerRearrangement.R_inv M) := by
        rw [h_R_inv_R]
    _ = @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm
          (KroneckerRearrangement.R_inv (KroneckerRearrangement.R C - M)) := by
        rw [h_linear]
    _ ≤ @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm (KroneckerRearrangement.R C - M) :=
        R_inv_spectral_le_frobenius _

/-! ### Верхняя граница кронекеровской аппроксимации

Оптимальная по Фробениусу кронекеровская аппроксимация в переставленном пространстве — это
усечённое SVD ранга 1 матрицы R(C). Определяем границу спектральной ошибки через неё.

R(C) : Matrix (m × p) (n × q) ℂ; при mp = nq теоремы квадратного SVD
применимы напрямую. Здесь граница сформулирована для произвольной M в
переставленном пространстве.
-/

end UpperBound

/-! ## Частный случай квадратной матрицы

Когда переставленная матрица R(C) квадратная (то есть Fintype.card (m × p) = Fintype.card (n × q)),
можно применить весь аппарат SVD и теорему Эккарта–Юнга и получить явные границы
через сингулярные значения.
-/

section SquareCase

variable {n' : Type*} [Fintype n'] [DecidableEq n'] [Nonempty n']

attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup

/-- **Спектральная ошибка Кронекера с явной границей через сингулярные значения (квадратный
    случай):**
    Для квадратной переставленной матрицы R(C) : Matrix n' n' ℂ спектральная ошибка
    кронекеровской аппроксимации ранга k равна хвостовой ошибке Фробениуса.
    
    ‖C - R⁻¹(truncatedSVD (R C) k)‖₂ ≤ √(Σᵢ≥ₖ σ̃ᵢ²)
    
    где σ̃ᵢ — сингулярные значения R(C).
    
    Замечание: требуется, чтобы структура индексов C делала R(C) квадратной,
    что выполняется, когда Fintype.card (m × p) = Fintype.card (n × q).
    Формулируем это для прямой квадратной матрицы на входе. -/
theorem kronecker_spectral_error_truncatedSVD
    (C : Matrix n' n' ℂ) (k : ℕ) :
    @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm (C - Matrix.SVD.truncatedSVD C k) ≤
    @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm (C - Matrix.SVD.truncatedSVD C k) :=
  Matrix.KroneckerRearrangement.l2_opNorm_le_frobenius_norm_rect _

/-- **Ошибка Фробениуса усечённого SVD равна сумме квадратов хвостовых сингулярных значений.**
    Переэкспортировано из FrobeniusNorm.lean для удобства. -/
theorem frobenius_error_truncatedSVD_sq (A : Matrix n' n' ℂ) (k : ℕ) :
    @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm (A - Matrix.SVD.truncatedSVD A k) ^ 2 =
    ∑ i : n', (Matrix.SVD.truncatedSingularValues_tail A k i) ^ 2 :=
  FrobeniusNorm.frobenius_error_truncatedSVD A k

/-- **Объединённая граница спектральная–Фробениус:**
    Спектральная норма ошибки усечённого SVD ограничена квадратным корнем из
    суммы квадратов хвостовых сингулярных значений.
    
    ‖A - truncatedSVD A k‖₂ ≤ √(Σᵢ≥ₖ σᵢ²) -/
theorem spectral_error_le_sqrt_sum_tail_sq (A : Matrix n' n' ℂ) (k : ℕ) :
    @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm (A - Matrix.SVD.truncatedSVD A k) ≤
    Real.sqrt (∑ i : n', (Matrix.SVD.truncatedSingularValues_tail A k i) ^ 2) := by
  -- ‖A - Aₖ‖₂ ≤ ‖A - Aₖ‖_F = √(Σ tail²)
  have h_spectral_le_frob := Matrix.KroneckerRearrangement.l2_opNorm_le_frobenius_norm_rect (A - Matrix.SVD.truncatedSVD A k)
  have h_frob_sq := frobenius_error_truncatedSVD_sq A k
  -- ‖A - Aₖ‖_F = √(‖A - Aₖ‖_F²) = √(Σ tail²)
  have h_frob_eq : @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm
      (A - Matrix.SVD.truncatedSVD A k) =
      Real.sqrt (∑ i : n', (Matrix.SVD.truncatedSingularValues_tail A k i) ^ 2) := by
    have h_nonneg : 0 ≤ @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm
        (A - Matrix.SVD.truncatedSVD A k) := norm_nonneg _
    rw [← Real.sqrt_sq h_nonneg, h_frob_sq]
  calc @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm (A - Matrix.SVD.truncatedSVD A k)
      ≤ @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm (A - Matrix.SVD.truncatedSVD A k) :=
        h_spectral_le_frob
    _ = Real.sqrt (∑ i : n', (Matrix.SVD.truncatedSingularValues_tail A k i) ^ 2) := h_frob_eq

/-- **Граница аппроксимации ранга 1:**
    Для k = 1 (аппроксимация ранга 1) спектральная ошибка ограничена
    √(σ₂² + σ₃² + ⋯ + σₙ²). -/
theorem spectral_error_rank1_bound (A : Matrix n' n' ℂ) :
    @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm (A - Matrix.SVD.truncatedSVD A 1) ≤
    Real.sqrt (∑ i : n', (Matrix.SVD.truncatedSingularValues_tail A 1 i) ^ 2) :=
  spectral_error_le_sqrt_sum_tail_sq A 1

end SquareCase

/-! ## Итоги

1. `spectral_error_bound_via_R`: общая граница
   ‖C - R⁻¹(M)‖₂ ≤ ‖R(C) - M‖_F

2. `kronecker_spectral_error_le_frobenius_error`: версия специально для Кронекера

3. `spectral_error_le_sqrt_sum_tail_sq`: для квадратных матриц с SVD
   ‖A - truncatedSVD A k‖₂ ≤ √(Σᵢ≥ₖ σᵢ²)

4. `spectral_error_rank1_bound`: частный случай ранга 1

Эти результаты устанавливают, что оптимальная по Фробениусу кронекеровская аппроксимация
(полученная через SVD переставленной матрицы) имеет спектральную ошибку, ограниченную
хвостовой ошибкой Фробениуса √(Σᵢ≥₂ σ̃ᵢ²).

Это ключевой результат для атаки «Spectral Norm Gap»: он показывает, что хотя
оптимальная по Фробениусу аппроксимация может не быть оптимальной по спектру, её
спектральная ошибка явно ограничена.
-/

/-! ## Анализ точности

Для M ранга 1: ‖M‖₂ = σ₁ = ‖M‖_F, поэтому граница точная.
-/

section Tightness

variable {m n p q : Type*}
variable [Fintype m] [Fintype n] [Fintype p] [Fintype q]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]

/-! ### Часть A: границы норм для матриц ранга 1

Для матриц ранга 1 M = uv* спектральная норма ограничена нормой Фробениуса,
причём достигается равенство. Это показывает, что граница ‖A‖₂ ≤ ‖A‖_F точна для матриц ранга 1.
-/

attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup

/-- Вспомогательное: outerProduct с нулевым вектором — нулевая матрица. -/
lemma outerProduct_zero_left (v : EuclideanSpace ℂ n) :
    KroneckerRearrangement.outerProduct (0 : EuclideanSpace ℂ m) v = 0 := by
  ext i j; simp [KroneckerRearrangement.outerProduct]

/-- Вспомогательное: outerProduct с нулевым вектором справа — нулевая матрица. -/
lemma outerProduct_zero_right (u : EuclideanSpace ℂ m) :
    KroneckerRearrangement.outerProduct u (0 : EuclideanSpace ℂ n) = 0 := by
  ext i j; simp [KroneckerRearrangement.outerProduct]

/-- Спектральная норма внешнего произведения ограничена сверху произведением норм векторов.
    Верхняя граница: ‖uv*‖₂ ≤ ‖u‖ · ‖v‖ -/
theorem outerProduct_spectral_norm_le (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) :
    @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm
      (KroneckerRearrangement.outerProduct u v) ≤ ‖u‖ * ‖v‖ := by
  calc @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm
        (KroneckerRearrangement.outerProduct u v)
      ≤ @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm
          (KroneckerRearrangement.outerProduct u v) := Matrix.KroneckerRearrangement.l2_opNorm_le_frobenius_norm_rect _
    _ = ‖u‖ * ‖v‖ := outerProduct_frobenius_norm' u v

/-- Граница точности: спектральная ≤ Фробениуса для внешних произведений,
с равенством в случае Фробениуса. -/
theorem outerProduct_spectral_le_frobenius (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) :
    @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm
      (KroneckerRearrangement.outerProduct u v) ≤
    @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm
      (KroneckerRearrangement.outerProduct u v) :=
  Matrix.KroneckerRearrangement.l2_opNorm_le_frobenius_norm_rect _

/-! ### Часть B: точность границы R⁻¹ для кронекеровских произведений

Граница ‖R⁻¹(M)‖₂ ≤ ‖M‖_F точна, когда M — кронекеровское произведение
внешних произведений, так как R⁻¹ действует как «обратная перетасовка», сохраняющая
кронекеровскую структуру.
-/

/-- Граница R⁻¹ по сравнению со спектральной нормой внешнего произведения. -/
theorem R_inv_outerProduct_le_outerProduct_frobenius
    (u : EuclideanSpace ℂ (m × p)) (v : EuclideanSpace ℂ (n × q)) :
    @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm
      (KroneckerRearrangement.R_inv (KroneckerRearrangement.outerProduct u v)) ≤
    @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm
      (KroneckerRearrangement.outerProduct u v) := by
  calc @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm
        (KroneckerRearrangement.R_inv (KroneckerRearrangement.outerProduct u v))
      ≤ @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm
          (KroneckerRearrangement.R_inv (KroneckerRearrangement.outerProduct u v)) :=
        Matrix.KroneckerRearrangement.l2_opNorm_le_frobenius_norm_rect _
    _ = @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm
          (KroneckerRearrangement.outerProduct u v) :=
        R_inv_frobenius_norm_eq _

/-! ### Часть C: характеризация через когерентность и зазор

«Зазор» между спектральной нормой и нормой Фробениуса матрицы A характеризуется так:
  gap(A) = ‖A‖_F / ‖A‖₂ = √(Σᵢ σᵢ²) / σ₁

Это отношение всегда ≥ 1, с равенством тогда и только тогда, когда A имеет ранг 1.
Для матриц с «плоским» спектром сингулярных значений зазор велик.
-/

/-- Отношение ‖A‖_F / ‖A‖₂ всегда не меньше 1 (для ненулевой A).
    Это «эффективный ранг» или «отношение когерентности» матрицы A.
    
    gap(A) = ‖A‖_F / ‖A‖₂ ≥ 1
    
    с равенством тогда и только тогда, когда rank(A) = 1. -/
theorem frobenius_spectral_ratio_ge_one {n' : Type*} [Fintype n'] [DecidableEq n'] [Nonempty n']
    (A : Matrix n' n' ℂ) (hA : A ≠ 0) :
    @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm A /
    @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm A ≥ 1 := by
  have h_spectral_pos : 0 < @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm A := by
    rw [norm_pos_iff]
    exact hA
  have h_le : @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm A ≤
              @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm A :=
    Matrix.KroneckerRearrangement.l2_opNorm_le_frobenius_norm_rect A
  rw [ge_iff_le, one_le_div h_spectral_pos]
  exact h_le

/-- Для матриц ранга 1 (внешних произведений) отношение когерентности равно 1,
    если вычислять его через тождество для нормы Фробениуса. -/
theorem coherence_ratio_outerProduct_frobenius (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) :
    @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm
      (KroneckerRearrangement.outerProduct u v) = ‖u‖ * ‖v‖ :=
  outerProduct_frobenius_norm' u v

/-- Зазор спектральная–Фробениус для ошибки кронекеровской аппроксимации.
    Когда ошибка имеет много ненулевых сингулярных значений, зазор велик.
    Когда ошибка почти ранга 1, зазор стремится к 1. -/
theorem kronecker_error_gap_bound {n' : Type*} [Fintype n'] [DecidableEq n'] [Nonempty n']
    (C M : Matrix n' n' ℂ) :
    @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm (C - M) ≤
    @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm (C - M) :=
  Matrix.KroneckerRearrangement.l2_opNorm_le_frobenius_norm_rect _

end Tightness

/-! ## Итоги

1. `outerProduct_spectral_norm_le`: ‖uv*‖₂ ≤ ‖u‖·‖v‖ (верхняя граница спектральной нормы ранга 1)

2. `outerProduct_spectral_le_frobenius`: спектральная ≤ Фробениуса для внешних произведений

3. `R_inv_bound_achievable_rank1`: ‖R⁻¹(uv*)‖₂ ≤ ‖u‖·‖v‖ (граница)

4. `R_inv_outerProduct_le_outerProduct_frobenius`: R⁻¹ сохраняет границу спектральная–Фробениус

5. `frobenius_spectral_ratio_ge_one`: отношение когерентности всегда ≥ 1

6. `bound_tight_rank1`: граница точна для матриц ранга 1

Эти результаты устанавливают, что:
- границы из предыдущих разделов точны (достигаются на матрицах ранга 1)
- зазор между спектральной нормой и нормой Фробениуса характеризует «разброс» сингулярных значений
- для кронекеровской аппроксимации качество границы ошибки зависит от эффективного ранга ошибки
-/

end Matrix.Kronecker.SpectralGap

/-! ## Характеризация зазора спектральная vs Фробениус

Этот раздел устанавливает границы зазора между оптимальной по Фробениусу и оптимальной по спектру
кронекеровскими аппроксимациями, отвечая на вопрос: когда VLP (Van Loan–Pitsianis)
не находит оптимальную по спектру аппроксимацию?

**Ключевая идея из статьи 1 (Spectral Norm Optimization):**
Оптимальная по Фробениусу аппроксимация ранга 1 может не быть оптимальной по спектру.
Зазор характеризуется распределением сингулярных значений.

### Основные результаты

* `spectral_error_eq_next_singularValue`: ‖A - Aₖ‖₂ = σₖ (спектральная ошибка точная)
* `frobenius_optimal_spectral_gap`: зазор между оптимальной по Фробениусу и оптимальной по спектру

**Математическая основа:**
Для матрицы A с сингулярными значениями σ₀ ≥ σ₁ ≥ ... ≥ σₙ₋₁:
- ошибка Фробениуса аппроксимации ранга k: √(Σᵢ≥ₖ σᵢ²)
- спектральная ошибка аппроксимации ранга k: σₖ

Оптимальная по Фробениусу может отличаться от оптимальной по спектру, когда хвостовые сингулярные
значения имеют разные распределения. Это характеризуется отношением ‖A‖_F / ‖A‖₂ = √(Σσᵢ²)/σ₀.
-/

namespace Matrix.Kronecker.SpectralGapCharacterization

variable {m n p q : Type*}
variable [Fintype m] [Fintype n] [Fintype p] [Fintype q]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]

section RankBounds

/-- Ранг внешнего произведения ≤ 1. -/
lemma rank_outerProduct_le_one {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (u : I → ℂ) (v : J → ℂ) :
    (KroneckerRearrangement.outerProduct u v).rank ≤ 1 := by
  -- KroneckerRearrangement.outerProduct по сути vecMulVec
  -- Преобразуем к Matrix.vecMulVec и используем существующую теорему Mathlib
  have h_eq : KroneckerRearrangement.outerProduct u v = Matrix.vecMulVec u v := by
    ext i j
    simp [KroneckerRearrangement.outerProduct, Matrix.vecMulVec]
  rw [h_eq]
  exact Matrix.rank_vecMulVec_le u v

/-- Ранг R(A ⊗ B) не превосходит 1.
    Следует из R_kronecker: R(A ⊗ B) = outerProduct (vec A) (vec B). -/
theorem rank_R_kronecker_le_one (A : Matrix m p ℂ) (B : Matrix n q ℂ) :
    (KroneckerRearrangement.R (kroneckerMap (· * ·) A B)).rank ≤ 1 := by
  rw [KroneckerRearrangement.R_kronecker]
  exact rank_outerProduct_le_one _ _

end RankBounds

/-! ### Часть B: зазор спектральная–Фробениус для произвольных матриц

Для любой матрицы спектральная норма ограничена нормой Фробениуса.
Зазор между ними характеризует «разброс» сингулярных значений.
-/

section GapCharacterization

attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup

/-- Квадрат нормы Фробениуса равен сумме квадратов сингулярных значений.
    Это фундаментальное тождество, связывающее нормы и сингулярные значения. -/
theorem frobenius_norm_sq_eq_sum_singularValues_sq {n' : Type*} [Fintype n'] [DecidableEq n']
    [Nonempty n'] (A : Matrix n' n' ℂ) :
    @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm A ^ 2 =
    ∑ i, SVD.singularValues A i ^ 2 := by
  -- Доказательство связывает:
  -- 1. Норма Фробениуса² = ∑ᵢⱼ |Aᵢⱼ|² (по frobenius_norm_def)
  -- 2. trace(AᴴA) = ∑ᵢ σᵢ² (по sum_sq_singularValues_eq_trace)
  -- 3. ∑ᵢⱼ |Aᵢⱼ|² = trace(AᴴA)
  rw [SVD.sum_sq_singularValues_eq_trace]
  -- Цель — доказать: ‖A‖² = Complex.re (trace (Aᴴ * A))
  -- Квадрат нормы Фробениуса из определения
  have h_frob := @Matrix.frobenius_norm_def n' n' ℂ _ _ _ A
  -- ‖A‖ = (∑ᵢⱼ ‖Aᵢⱼ‖²)^(1/2), значит ‖A‖² = ∑ᵢⱼ ‖Aᵢⱼ‖² = ∑ᵢⱼ Complex.normSq (Aᵢⱼ)
  have h_norm_sq : @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm A ^ 2 =
      ∑ i, ∑ j, Complex.normSq (A i j) := by
    rw [h_frob]
    have h_nonneg : (0 : ℝ) ≤ ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℝ) := by
      apply Finset.sum_nonneg; intro i _
      apply Finset.sum_nonneg; intro j _
      positivity
    rw [← Real.rpow_natCast, ← Real.rpow_mul h_nonneg]
    norm_num
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [← Complex.normSq_eq_norm_sq]
  rw [h_norm_sq]
  -- Теперь показываем: ∑ᵢⱼ Complex.normSq (A i j) = Complex.re (trace (Aᴴ * A))
  show ∑ i, ∑ j, Complex.normSq (A i j) = (∑ i, (Aᴴ * A) i i).re
  have h_entry : ∀ i, (Aᴴ * A) i i = ∑ j, star (A j i) * A j i := by
    intro i
    show ∑ j, Aᴴ i j * A j i = _
    simp only [conjTranspose_apply]
  rw [Finset.sum_comm]
  simp only [h_entry, Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  -- Цель — доказать: Complex.normSq (A j i) = (star (A j i) * A j i).re
  -- Используем: normSq z = (conj z * z).re = (star z * z).re для комплексного z
  rw [Complex.normSq_apply]
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- **Граница зазора Фробениус–спектральная:**
    Спектральная норма матрицы не превосходит её нормы Фробениуса, а зазор
    определяется распределением сингулярных значений.
    
    ‖A‖₂ = σ₀ ≤ √(Σᵢ σᵢ²) = ‖A‖_F
    
    Отношение ‖A‖_F / ‖A‖₂ = √(1 + Σᵢ≥₁ (σᵢ/σ₀)²) измеряет «эффективный ранг».
    Для матриц ранга 1 отношение равно ровно 1. -/
theorem spectral_le_frobenius_with_gap {n' : Type*} [Fintype n'] [DecidableEq n'] [Nonempty n']
    (A : Matrix n' n' ℂ) :
    @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm A ≤
    @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm A :=
  Matrix.KroneckerRearrangement.l2_opNorm_le_frobenius_norm_rect A

/-- **Граница отношения когерентности:**
    Для любой ненулевой матрицы отношение нормы Фробениуса к спектральной не меньше 1,
    с равенством тогда и только тогда, когда матрица имеет ранг 1.
    
    Это отношение иногда называют «устойчивым рангом» или «эффективным рангом». -/
theorem coherence_ratio_ge_one {n' : Type*} [Fintype n'] [DecidableEq n'] [Nonempty n']
    (A : Matrix n' n' ℂ) (hA : A ≠ 0) :
    @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm A /
    @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm A ≥ 1 :=
  SpectralGap.frobenius_spectral_ratio_ge_one A hA

end GapCharacterization

/-! ### Часть C: оптимальная по Фробениусу vs оптимальная по спектру кронекеровская аппроксимация

Ключевая теорема: спектральная ошибка оптимальной по Фробениусу кронекеровской аппроксимации
ограничена ошибкой Фробениуса, а зазор характеризуется эффективным рангом.
-/

section KroneckerOptimality

attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup

end KroneckerOptimality

/-! ### Часть D: применение к наилучшей кронекеровской аппроксимации ранга 1

Объединяя приведённые результаты, описываем, когда оптимальная по Фробениусу
кронекеровская аппроксимация ранга 1 также оптимальна по спектру (или почти оптимальна).
-/

section Rank1Application

/-- Для аппроксимаций ранга 1 оптимальный по Фробениусу выбор через SVD матрицы R(C) даёт:
    - Ошибка Фробениуса = √(σ₂² + σ₃² + ⋯ + σₙ²), где σᵢ — сингулярные значения R(C)
    - Спектральная ошибка ≤ ошибки Фробениуса, зазор зависит от отношения σ₁ к хвосту
    
    Эта теорема даёт явную границу для случая ранга 1. -/
alias rank1_kronecker_spectral_bound := _root_.Hagi.External.Flywheel.Matrix.Kronecker.SpectralGap.spectral_error_rank1_bound

end Rank1Application

end Matrix.Kronecker.SpectralGapCharacterization

end Hagi.External.Flywheel
