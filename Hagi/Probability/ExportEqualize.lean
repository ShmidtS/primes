import Hagi.Probability.FisherRowScore
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# ExportEqualize — контракт оптимального экспорта (Fisher-эквализация + равномерные биты)

Отчёт §A.6: `OptimalExport` = (1) Fisher-эквализация каналов `X → X D⁻¹`
(`rowFisherScore_eq_rotate`: Фишер изотропен), (2) совместная ротация RVQ (Адамар),
(3) range coder по битам.

Формализованные контракты:

* `equalize_roundtrip` — эквализация обратима: `(X D⁻¹) D = X` (функция модели
  сохраняется, меняется только базис квантования).
* `uniform_bits_optimal` — при изотропном Фишере (`F_j = f`) искажение
  `Σ f σ² 2^{-2b_j}` (через `exp(-2 ln2 · b)`) при бюджете `Σ b_j = B` минимально при
  **равномерном** распределении `b_j = B/n` (Jensen для выпуклой `x ↦ exp(c·x)`).
  Неравномерная аллокация выгодна только при **неизотропном** Фишере (до эквализации).
* `equalized_loss_bound` — после эквализации (`σ² = 1`) потеря экспорта
  `≤ f·n·exp(-2 ln2 · B/n) = f·n·2^{-2B/n}`.
-/

namespace Hagi.Probability.ExportEqualize

open Matrix Finset

variable {B n : ℕ}

/-- **Эквализация обратима:** `(X D⁻¹) · D = X` для любой диагональной `D` с `d_j ≠ 0`. -/
theorem equalize_roundtrip {B n : ℕ} (X : Matrix (Fin B) (Fin n) ℝ) (d : Fin n → ℝ)
    (hd : ∀ j, d j ≠ 0) :
    (X * Matrix.diagonal (fun j => (d j)⁻¹)) * Matrix.diagonal d = X := by
  ext b j
  simp [Matrix.mul_apply, Matrix.diagonal_apply, Finset.sum_ite_eq']
  have : (X b j * (d j)⁻¹) * d j = X b j * ((d j)⁻¹ * d j) := by ring
  rw [this, inv_mul_cancel₀ (hd j), mul_one]

/-- **Равномерные биты оптимальны при изотропном Фишере.** Для любых `b_j` с `Σ b_j = B`:
`n · exp(c·B/n) ≤ Σ exp(c·b_j)` для любого `c` — Jensen для выпуклой `x ↦ exp(c·x)`. -/
theorem uniform_bits_optimal {n : ℕ} (b : Fin n → ℝ) (hn : 0 < n) (c B : ℝ) (hB : ∑ j, b j = B) :
    (n : ℝ) * Real.exp (c * (B / n)) ≤ ∑ j, Real.exp (c * b j) := by
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => Real.exp (c * x)) := by
    simpa [LinearMap.smulRight_apply, smul_eq_mul, mul_comm, Function.comp_def] using
      (convexOn_exp : ConvexOn ℝ Set.univ Real.exp).comp_linearMap
        (LinearMap.smulRight (1 : ℝ →ₗ[ℝ] ℝ) c)
  have hweights : (∑ _j : Fin n, (1 / (n : ℝ))) = 1 := by simp [ne_of_gt hn]
  have hjen := hconv.map_sum_le (t := Finset.univ) (w := fun _ => 1 / (n : ℝ))
    (p := b) (fun _ _ => by positivity) hweights (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hjen
  have hsum : (∑ x : Fin n, (1 / (n : ℝ)) * b x) = B / n := by
    rw [← Finset.mul_sum, hB]; ring
  rw [hsum, ← Finset.mul_sum] at hjen
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hjen' : Real.exp (c * (B / n)) ≤ (∑ i, Real.exp (c * b i)) / n := by
    simpa [div_eq_mul_inv, one_div, mul_comm] using hjen
  have hmul := (le_div_iff₀ hnR).mp hjen'
  nlinarith

/-- **Потеря экспорта после эквализации:** при `F_j = f`, `σ² = 1` и равномерных битах
`b_j = B/n` искажение `Σ f·exp(-2 ln 2 · b_j) = f·n·2^{-2B/n}` — это минимум по всем
аллокациям (`uniform_bits_optimal`, `c = -2 ln 2`). -/
theorem equalized_loss_bound {n : ℕ} (f : ℝ) (hf : 0 ≤ f) (hn : 0 < n) (b : Fin n → ℝ)
    (B : ℝ) (hB : ∑ j, b j = B) :
    f * (n : ℝ) * Real.exp (-2 * Real.log 2 * (B / n))
      ≤ f * ∑ j, Real.exp (-2 * Real.log 2 * b j) := by
  have h := uniform_bits_optimal b hn (-2 * Real.log 2) B hB
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left h hf

end Hagi.Probability.ExportEqualize
