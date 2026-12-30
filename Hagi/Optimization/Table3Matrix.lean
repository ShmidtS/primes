import Mathlib.Tactic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Hagi.Core.FrobOuter

/-!
# Table3Matrix — матричная форма Table 3 (PolarExpress `p5(XXᵀ)·X`)

Скалярный сертификат `table3_cert` даёт `p5(σ) ∈ [0.99687, 1.002]` для всех
`σ` из таблицы. Матричная форма: для `G = XXᵀ` (симметричная PSD) и многочлена
`p` (действующего на `G` через `p(G)`), энергия `‖p(G)X‖_F² = tr(p(G)²G)`.
Если `G = UΛUᵀ` — то `tr(p(G)²G) = Σ_i p(λ_i)²λ_i`, а `‖X‖_F² = Σλ_i`, значит
отношение — взвешенное среднее `p(λ)²` с весами `λ_i / Σλ`. Отсюда матричная
граница: если `∀λ ∈ spectrum(G)`, `lo ≤ p(λ) ≤ hi`, то
`lo²‖X‖_F² ≤ ‖p(G)X‖_F² ≤ hi²‖X‖_F²`.

Часть 1 (без спектральной теоремы): `frobSq (A * X) = tr (Xᵀ * Aᵀ * A * X)` и
`frobSq (p * X)` при симметричном `p` = `tr (p * p * G)`.
-/

namespace Hagi.Optimization.Table3Matrix

open Matrix

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Квадрат нормы Фробениуса -- ЕДИНОЕ определение `Hagi.Core.frobSq`
(прежде здесь лежала седьмая копия; `abbrev`, чтобы `unfold`/`simp` видели тело). -/
abbrev frobSq (A : Matrix m n ℝ) : ℝ := Hagi.Core.frobSq A

theorem frobSq_eq_trace (A : Matrix m n ℝ) : frobSq A = (Aᵀ * A).trace := by
  unfold frobSq
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- `‖A·X‖_F² = tr(XᵀAᵀAX)`. -/
theorem frobSq_mul (A : Matrix m m ℝ) (X : Matrix m n ℝ) :
    frobSq (A * X) = (Xᵀ * Aᵀ * A * X).trace := by
  rw [frobSq_eq_trace, Matrix.transpose_mul, ← Matrix.mul_assoc]

/-- Симметричный `P`: `‖P·X‖_F² = tr(P²·XXᵀ)`. -/
theorem frobSq_symm_mul (P : Matrix m m ℝ) (hP : Pᵀ = P) (X : Matrix m n ℝ) :
    frobSq (P * X) = (P * P * (X * Xᵀ)).trace := by
  rw [frobSq_mul, hP]
  have h1 : Xᵀ * P * P * X = (Xᵀ * P) * (P * X) := by simp only [Matrix.mul_assoc]
  have h2 : P * X * (Xᵀ * P) = (P * X * Xᵀ) * P := by simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm (Xᵀ * P) (P * X), h2,
    Matrix.trace_mul_comm (P * X * Xᵀ) P]
  have h3 : P * (P * X * Xᵀ) = P * P * (X * Xᵀ) := by simp only [Matrix.mul_assoc]
  rw [h3]

/-- `frobSq X = Σ_j Σ_i X i j ^ 2` (по столбцам). -/
theorem frobSq_eq_sum_cols (X : Matrix m n ℝ) :
    frobSq X = ∑ j, (∑ i, X i j ^ 2) := by
  unfold frobSq Hagi.Core.frobSq
  rw [Finset.sum_comm]

/-- Операторная нижняя граница (`∀ v, lo·Σv² ≤ Σ(Pv)²`) ⇒ фробениусова. -/
theorem frobSq_ge_of_op_lower (P : Matrix m m ℝ) (lo : ℝ)
    (hP : ∀ v : m → ℝ, lo * (∑ i, v i ^ 2) ≤ ∑ i, (P.mulVec v) i ^ 2)
    (X : Matrix m n ℝ) : lo * frobSq X ≤ frobSq (P * X) := by
  rw [frobSq_eq_sum_cols X, frobSq_eq_sum_cols (P * X), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have := hP (fun i => X i j)
  simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct] using this

/-- Операторная верхняя граница (`∀ v, Σ(Pv)² ≤ hi·Σv²`) ⇒ фробениусова. -/
theorem frobSq_le_of_op_upper (P : Matrix m m ℝ) (hi : ℝ)
    (hP : ∀ v : m → ℝ, ∑ i, (P.mulVec v) i ^ 2 ≤ hi * (∑ i, v i ^ 2))
    (X : Matrix m n ℝ) : frobSq (P * X) ≤ hi * frobSq X := by
  rw [frobSq_eq_sum_cols X, frobSq_eq_sum_cols (P * X), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have := hP (fun i => X i j)
  simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct] using this

end Hagi.Optimization.Table3Matrix

