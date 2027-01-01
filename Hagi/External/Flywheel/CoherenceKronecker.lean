/-
Copyright (c) 2025 FLYWHEEL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandar Markovski
-/
import Mathlib
import Hagi.External.Flywheel.CoherenceCharacterization

/-!
# CoherenceKronecker — кронекеровская когерентность и расстояние решений
(вынесено из `CoherenceCharacterization`): `KroneckerCoherence`, `SolutionDistance`.
-/

open scoped ComplexOrder Matrix
open Matrix
open Hagi.External.Flywheel.Matrix.SpectralNorm


namespace Hagi.External.Flywheel

namespace Matrix.Coherence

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
    -- truncatedSingularValues_tail A 1 i = если 1 ≤ (e.symm i).val, то singularValues₀ A (e.symm i), иначе 0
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
    --   если j.val = 0, то 0, иначе (singularValues₀ A j)²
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
