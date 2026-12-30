import Mathlib.Tactic
set_option linter.unusedSectionVars false

/-!
# MuonRmsMatch — соответствие RMS обновления и веса (Moonlight-скейлинг)

Muon обновляет `W ← W − η·A`, где `A = NewtonSchulz(G)` имеет все сингулярные числа
`≈ 1`. В He-инициализации `E‖W_ij‖² = 1/c`, поэтому `RMS(W) = 1/√c`. Для широких матриц
(`r ≤ c`, `A Aᵀ = I_r`) `‖A‖_F² = r` и `RMS(A) = 1/√c` — обновление и вес **уже в одном
масштабе**, множитель не нужен. Для высоких (`r > c`, `Aᵀ A = I_c`) `RMS(A) = 1/√r`, и
нужен множитель `√(r/c)` (`Moonlight`, `max(1, r/c)^{1/2}`).

* `frobSq_wide_orthogonal`, `frobSq_tall_orthogonal` — энергия ортогонализованного обновления.
* `rms_he_weight` — RMS веса при He-инициализации (`Σ W_ij² = r`).
* `rms_match_wide`, `rms_match_tall_scaled` — `ΔW = η·A` (wide) и `η·√(r/c)·A` (tall)
  дают `RMS(ΔW)² = η²·RMS(W)²`.
* `rms_match_tall_unscaled` — без множителя RMS² обновления занижен в `r/c` раз.
-/

namespace Hagi.Optimization.MuonRmsMatch

open Matrix

variable {r c : Type*} [Fintype r] [Fintype c] [DecidableEq r] [DecidableEq c]

/-- Квадрат нормы Фробениуса. -/
noncomputable def frobSq (A : Matrix r c ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

theorem frobSq_eq_trace (A : Matrix r c ℝ) : frobSq A = (Aᵀ * A).trace := by
  unfold frobSq
  rw [Matrix.trace]
  have hd : ∀ i, (Aᵀ * A).diag i = ∑ j, A j i * A j i := by
    intro i; rw [Matrix.diag, Matrix.mul_apply]; simp only [Matrix.transpose_apply, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun i _ => hd i), ← Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Квадрат нормы линейно по скаляру. -/
theorem frobSq_smul (A : Matrix r c ℝ) (k : ℝ) : frobSq (k • A) = k ^ 2 * frobSq A := by
  unfold frobSq
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

/-- RMS матрицы: `‖M‖_F / √(r c)`. -/
noncomputable def rms (M : Matrix r c ℝ) : ℝ :=
  Real.sqrt (frobSq M / ((Fintype.card r : ℝ) * Fintype.card c))

theorem rms_eq (M : Matrix r c ℝ) : rms M ^ 2 = frobSq M / ((Fintype.card r : ℝ) * Fintype.card c) := by
  unfold rms; exact Real.sq_sqrt (div_nonneg (by unfold frobSq; positivity) (by positivity))

/-- **Широкая ортогональная:** `A Aᵀ = 1` ⇒ `‖A‖_F² = r`. -/
theorem frobSq_wide_orthogonal (A : Matrix r c ℝ) (hA : A * Aᵀ = 1) :
    frobSq A = (Fintype.card r : ℝ) := by
  rw [frobSq_eq_trace, Matrix.trace_mul_comm, hA]
  simp [Matrix.trace_one]

/-- **Высокая ортогональная:** `Aᵀ A = 1` ⇒ `‖A‖_F² = c`. -/
theorem frobSq_tall_orthogonal (A : Matrix r c ℝ) (hA : Aᵀ * A = 1) :
    frobSq A = (Fintype.card c : ℝ) := by
  rw [frobSq_eq_trace, hA]
  simp [Matrix.trace_one]

/-- **He-вес:** `Σ W_ij² = r` (каждая строка имеет мощность 1) ⇒ `RMS(W)² = 1/c`. -/
theorem rms_he_weight (W : Matrix r c ℝ) (hW : frobSq W = (Fintype.card r : ℝ))
    (hr : (0:ℝ) < Fintype.card r) (hc : (0:ℝ) < Fintype.card c) :
    rms W ^ 2 = 1 / (Fintype.card c : ℝ) := by
  rw [rms_eq, hW]
  field_simp

/-- **Широкая матрица: скейлинг не нужен.** `ΔW = η·A`, `A Aᵀ = 1` ⇒ `RMS(ΔW)² = η²·RMS(W)²`. -/
theorem rms_match_wide (A W : Matrix r c ℝ) (hA : A * Aᵀ = 1)
    (hW : frobSq W = (Fintype.card r : ℝ)) (η : ℝ)
    (hr : (0:ℝ) < Fintype.card r) (hc : (0:ℝ) < Fintype.card c) :
    rms (η • A) ^ 2 = η ^ 2 * rms W ^ 2 := by
  rw [rms_eq, frobSq_smul, frobSq_wide_orthogonal A hA, rms_he_weight W hW hr hc]
  field_simp

/-- **Высокая матрица: множитель `√(r/c)` восстанавливает масштаб.** -/
theorem rms_match_tall_scaled (A W : Matrix r c ℝ) (hA : Aᵀ * A = 1)
    (hW : frobSq W = (Fintype.card r : ℝ)) (η : ℝ) (hr : (0:ℝ) < Fintype.card r)
    (hc : (0:ℝ) < Fintype.card c) :
    rms ((η * Real.sqrt ((Fintype.card r : ℝ) / Fintype.card c)) • A) ^ 2 = η ^ 2 * rms W ^ 2 := by
  have hs : (η * Real.sqrt ((Fintype.card r : ℝ) / Fintype.card c)) ^ 2
      = η ^ 2 * ((Fintype.card r : ℝ) / Fintype.card c) :=
    by rw [mul_pow, Real.sq_sqrt (div_nonneg hr.le hc.le)]
  rw [rms_eq, frobSq_smul, hs, frobSq_tall_orthogonal A hA, rms_he_weight W hW hr hc]
  field_simp

/-- **Без множителя RMS² обновления занижен в `r/c` раз** (для высоких матриц). -/
theorem rms_match_tall_unscaled (A W : Matrix r c ℝ) (hA : Aᵀ * A = 1)
    (hW : frobSq W = (Fintype.card r : ℝ)) (η : ℝ) (hr : (0:ℝ) < Fintype.card r)
    (hc : (0:ℝ) < Fintype.card c) :
    rms (η • A) ^ 2 = η ^ 2 * rms W ^ 2 * ((Fintype.card c : ℝ) / Fintype.card r) := by
  rw [rms_eq, frobSq_smul, frobSq_tall_orthogonal A hA, rms_he_weight W hW hr hc]
  field_simp


-- Секции `NQM`, `AdamWTimescale`, `GradientNoiseScale`, `AdamBeta2`, `WeightDecay`,
-- `MomentumVariance`, `HalfBatchNoise` вынесены в
-- `Hagi.Math.Foundations.LearningNoiseAnalysis` (слой 0): они не ссылаются ни на `Matrix`,
-- ни на `frobSq`, ни на `rms` -- это чистый скалярный анализ, которому место ниже
-- `Optimization`. Разрезать файл слоя 3 на файлы слоя 3 запрещено `LayerLint`.

end Hagi.Optimization.MuonRmsMatch
