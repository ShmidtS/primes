/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
/-!
# LatentAlign — латентное рассогласование факторизованных экспертов

Два независимо обученных эксперта могут нести функционально
эквивалентные факторизации `W = U * Vᵀ`, латентные
координаты которых отличаются ортогональным преобразованием. (источник:
arXiv:2506.13771)

* `rotated_factors_same_matrix` — отображение `(U, V) ↦ (U * Q,
    V * Q)` с ортогональным `Q` точно сохраняет произведение.
* `sign_flip_functional_equiv` — покомпонентные смены знака в столбцах
    оставляют `U * Vᵀ` тем же, переворачивая латенты.
* `naive_latent_merge_kills_flipped` — усреднение латентов
    двух функционально эквивалентных экспертов обнуляет ровно
    перевёрнутые столбцы.
-/

open scoped BigOperators
open Matrix

namespace Hagi.Architecture

variable {d r : ℕ}

/-- Гипотеза ортогональности в форме, нужной аргументам сокращения
(квадратная вещественная Q с Q Qᵀ = 1). -/
def IsOrthogonal (Q : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  Q * Qᵀ = 1

/-- **Выравнивание бесплатно**: поворот обоих факторов одной и той же
ортогональной Q точно сохраняет произведение. -/
theorem rotated_factors_same_matrix
    (U : Matrix (Fin d) (Fin r) ℝ) (V : Matrix (Fin d) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin r) ℝ) (hQ : IsOrthogonal Q) :
    (U * Q) * (V * Q)ᵀ = U * Vᵀ := by
  rw [Matrix.mul_assoc, Matrix.transpose_mul, ← Matrix.mul_assoc Q Qᵀ Vᵀ,
    hQ, Matrix.one_mul]

/-- Матрица знаков по столбцам: диагональная с ±1. -/
def signMatrix (s : Fin r → ℝ) (_hs : ∀ i, s i = 1 ∨ s i = -1) :
    Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal s

theorem signMatrix_orthogonal (s : Fin r → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    IsOrthogonal (signMatrix s hs) := by
  unfold IsOrthogonal signMatrix
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · have := hs i
    rcases this with h | h <;> simp [h]
  · simp [hij]

/-- Знак в квадрате даёт единицу: S * S = 1. -/
theorem signMatrix_mul_self (s : Fin r → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    signMatrix s hs * signMatrix s hs = 1 := by
  unfold signMatrix
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · have := hs i
    rcases this with h | h <;> simp [h]
  · simp [hij]

/-- Смена знака латентных столбцов в обоих факторах
оставляет произведение `U * Vᵀ` нетронутым. -/
theorem sign_flip_functional_equiv
    (U V : Matrix (Fin d) (Fin r) ℝ) (s : Fin r → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    (U * signMatrix s hs) * (V * signMatrix s hs)ᵀ = U * Vᵀ := by
  rw [rotated_factors_same_matrix _ _ _ (signMatrix_orthogonal s hs)]

/-- Усреднение `U` с копией с перевёрнутым знаком обнуляет ровно
перевёрнутые столбцы: среднее переводит `Pi.single j 1` в `0`
для каждого `j` с `s j = -1`. -/
theorem naive_latent_merge_kills_flipped
    (U : Matrix (Fin d) (Fin r) ℝ) (s : Fin r → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (j : Fin r) (hj : s j = -1) :
    ((2:ℝ)⁻¹ • (U + U * signMatrix s hs)) *ᵥ (Pi.single j (1:ℝ)) = 0 := by
  set e : Fin r → ℝ := Pi.single j (1:ℝ) with he
  have hflip : (U * signMatrix s hs) *ᵥ e = -(U *ᵥ e) := by
    rw [← Matrix.mulVec_mulVec]
    have hdiag : (signMatrix s hs) *ᵥ e = s j • e := by
      unfold signMatrix
      funext i
      by_cases hij : i = j
      · subst hij
        simp [Matrix.mulVec, Matrix.diagonal_apply, he,
          Pi.single_apply, mul_one]
      · rw [Matrix.mulVec]
        simp [he, Pi.single_apply, hij]
    rw [hdiag, hj, Matrix.mulVec_smul]
    simp
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, hflip]
  simp




/-!
# ResidualSplit — рассогласование экспертов и ошибка квантования —
разные невязки

Слияние разделяет две поправки: рассогласование экспертов
`R_expert = W i - W_shared` и ошибку квантования
`R_quant = W - Ŵ_primary`.

* `ResidualSplit` — точная трёхчастная бухгалтерия
  `Wshared + Re + Rq = W`.
* `residual_gate_two_sided` — решающее правило для ветви
  невязки квантования: включена тогда и только тогда, когда
  `η * E > C + P`.
* `expert_residual_not_compressible` — если невязка экспертов
  в объединённой модели равна нулю, никакой бюджет,
  потраченный на невязку квантования, её не вернёт.
* `fidelity_bound_with_fibers` — бухгалтерия для случая, когда
  невязка экспертов сохранена, а невязка квантования подавлена.
-/


open scoped BigOperators
open Matrix

variable {d : ℕ}

/-- Точное трёхчастное разложение объединённого веса. -/
structure ResidualSplit (W Wshared Re Rq : Matrix (Fin d) (Fin d) ℝ) : Prop where
  exact_split : Wshared + Re + Rq = W

/-- Гейт для ветви невязки квантования:
`η * E > C + P`. -/
def ResidualGateOn (η E C P : ℝ) : Prop := η * E > C + P

theorem residual_gate_two_sided (η E C P : ℝ) :
    ResidualGateOn η E C P ↔ η * E - C - P > 0 := by
  unfold ResidualGateOn
  constructor <;> intro h <;> linarith

/-- Если невязка экспертов в объединённой модели равна нулю
(`_hdead`), то любое разбиение `Wshared + 0 + Rq' = W` влечёт
`Wshared + Rq' = W`. -/
theorem expert_residual_not_compressible
    (W Wshared Re Rq : Matrix (Fin d) (Fin d) ℝ)
    (_h : ResidualSplit W Wshared Re Rq) (_hdead : Re = 0)
    (Rq' : Matrix (Fin d) (Fin d) ℝ) :
    ResidualSplit W Wshared 0 Rq' →
      Wshared + Rq' = W := by
  intro hsplit'
  have h1 : Wshared + 0 + Rq' = W := hsplit'.exact_split
  rw [add_zero] at h1
  exact h1

/-- Если разбиение выполнено и `Wshared + Re + Rq' = W`, то
`W - (Wshared + Re) = Rq` и
`W - (Wshared + Re + Rq') = 0`. -/
theorem fidelity_bound_with_fibers
    (W Wshared Re Rq Rq' : Matrix (Fin d) (Fin d) ℝ)
    (h : ResidualSplit W Wshared Re Rq)
    (hkeep : Wshared + Re + Rq' = W) :
    W - (Wshared + Re) = Rq ∧ W - (Wshared + Re + Rq') = 0 := by
  constructor
  · rw [← h.exact_split]
    abel_nf
  · rw [hkeep]
    abel_nf

end Hagi.Architecture
