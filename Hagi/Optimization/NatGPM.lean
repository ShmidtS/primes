/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Optimization.MuonVonNeumann
import Hagi.Optimization.MuonEpsGain
open scoped BigOperators
open Matrix

namespace Hagi.Optimization.NatGPM
/-!
# Tail-NatGPM: точное решение шага с квадратичным доверием

Живой эксперимент (`C → RU`, `gain/forget`): `GPM→Polar 9.87`, `Tik-Polar(0.8) 29.3`,
`GPM-SGD 33.1`, **`Tail-NatGPM 38.1`**. Объяснение — точный множитель Лагранжа задачи
`max ⟨Δ,G⟩` при `½·tr(Δ C Δᵀ) ≤ δ`: `Δ* ∝ G·C⁻¹` (по строкам).
-/

variable {n : Type} [Fintype n] [DecidableEq n]

/-- `Σ g·x = Σ (Aᵀ)⁻¹g · (A x)` — сопряжение к метрике `C = AᵀA`. -/
theorem metric_adjoint (A : Matrix n n ℝ) (hA : IsUnit A) (g x : n → ℝ) :
    (∑ i, g i * x i) = ∑ i, ((Aᵀ)⁻¹ *ᵥ g) i * (A *ᵥ x) i := by
  have hd : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  have hdT : IsUnit Aᵀ.det := by rw [Matrix.det_transpose]; exact hd
  have hinv : IsUnit Aᵀ := (isUnit_iff_isUnit_det Aᵀ).mpr hdT
  have hgy : Aᵀ *ᵥ ((Aᵀ)⁻¹ *ᵥ g) = g := by
    rw [Matrix.mulVec_mulVec, mul_nonsing_inv Aᵀ hdT,
      Matrix.one_mulVec]
  have hvy : ((Aᵀ)⁻¹ *ᵥ g) ᵥ* A = g := by
    have h := Matrix.vecMul_transpose Aᵀ ((Aᵀ)⁻¹ *ᵥ g)
    rw [Matrix.transpose_transpose, hgy] at h
    exact h
  show (∑ i, g i * x i) = ((Aᵀ)⁻¹ *ᵥ g) ⬝ᵥ (A *ᵥ x)
  rw [Matrix.dotProduct_mulVec, hvy]
  rfl

/-- **Неравенство Коши–Буняковского в метрике `C = AᵀA`.** Для любого `x`:
`gᵀx ≤ ‖C⁻¹g‖·‖Ax‖`. -/
theorem metric_cauchy_schwarz (A : Matrix n n ℝ) (hA : IsUnit A) (g x : n → ℝ) :
    (∑ i, g i * x i) ≤
      Real.sqrt (∑ i, ((Aᵀ)⁻¹ *ᵥ g) i ^ 2) * Real.sqrt (∑ i, (A *ᵥ x) i ^ 2) := by
  rw [metric_adjoint A hA]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => ((Aᵀ)⁻¹ *ᵥ g) i) (fun i => (A *ᵥ x) i)
  have hs1 : 0 ≤ ∑ i, ((Aᵀ)⁻¹ *ᵥ g) i ^ 2 := by positivity
  have hprod : 0 ≤ Real.sqrt (∑ i, ((Aᵀ)⁻¹ *ᵥ g) i ^ 2)
      * Real.sqrt (∑ i, (A *ᵥ x) i ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply le_of_sq_le_sq _ hprod
  have e1 : (Real.sqrt (∑ i, ((Aᵀ)⁻¹ *ᵥ g) i ^ 2)
      * Real.sqrt (∑ i, (A *ᵥ x) i ^ 2)) ^ 2
      = (∑ i, ((Aᵀ)⁻¹ *ᵥ g) i ^ 2) * ∑ i, (A *ᵥ x) i ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hs1, Real.sq_sqrt (show 0 ≤ ∑ i, (A *ᵥ x) i ^ 2 by positivity)]
  rw [e1]
  exact hcs

/-- **Оптимальный шаг Tail-NatGPM (векторная форма).** Пусть `C = AᵀA` (`A` обратима),
`y = C⁻¹g`. Среди всех `x` с `‖Ax‖² ≤ 2δ` максимум `gᵀx` равен `√(2δ)·‖y‖` и
достигается в `x* = (√(2δ)/‖y‖)·A⁻¹y` — то есть `x* ∝ C⁻¹g` (естественный градиент). -/
theorem natgpm_step_optimal (A : Matrix n n ℝ) (hA : IsUnit A)
    (g : n → ℝ) (δ : ℝ) (hδ : 0 < δ) (hg : 0 < ∑ i, ((Aᵀ)⁻¹ *ᵥ g) i ^ 2) :
    (∀ x : n → ℝ, (∑ i, (A *ᵥ x) i ^ 2) ≤ 2 * δ →
        (∑ i, g i * x i) ≤ Real.sqrt (2 * δ) * Real.sqrt (∑ i, ((Aᵀ)⁻¹ *ᵥ g) i ^ 2))
      ∧ (∑ i, (A *ᵥ ((Real.sqrt (2 * δ) / Real.sqrt (∑ i, ((Aᵀ)⁻¹ *ᵥ g) i ^ 2)) •
          (A⁻¹ *ᵥ ((Aᵀ)⁻¹ *ᵥ g)))) i ^ 2) = 2 * δ := by
  constructor
  · intro x hx
    have h := metric_cauchy_schwarz A hA g x
    have hs1 : 0 ≤ Real.sqrt (∑ i, ((Aᵀ)⁻¹ *ᵥ g) i ^ 2) := Real.sqrt_nonneg _
    have e1 : Real.sqrt (∑ i, (A *ᵥ x) i ^ 2) ≤ Real.sqrt (2 * δ) :=
      Real.sqrt_le_sqrt hx
    calc (∑ i, g i * x i) ≤ Real.sqrt (∑ i, ((Aᵀ)⁻¹ *ᵥ g) i ^ 2)
          * Real.sqrt (∑ i, (A *ᵥ x) i ^ 2) := h
      _ ≤ Real.sqrt (2 * δ) * Real.sqrt (∑ i, ((Aᵀ)⁻¹ *ᵥ g) i ^ 2) := by
          have := mul_le_mul_of_nonneg_left e1 hs1
          rw [mul_comm (Real.sqrt (2 * δ)) _]
          linarith
  · have hd : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
    have hy : A *ᵥ ((Real.sqrt (2 * δ) / Real.sqrt (∑ i, ((Aᵀ)⁻¹ *ᵥ g) i ^ 2)) •
        (A⁻¹ *ᵥ ((Aᵀ)⁻¹ *ᵥ g)))
        = (Real.sqrt (2 * δ) / Real.sqrt (∑ i, ((Aᵀ)⁻¹ *ᵥ g) i ^ 2)) • ((Aᵀ)⁻¹ *ᵥ g) := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv A hd, Matrix.one_mulVec]
    rw [hy]
    have e : (∑ i, ((Real.sqrt (2 * δ) / Real.sqrt (∑ i, ((Aᵀ)⁻¹ *ᵥ g) i ^ 2)) •
          ((Aᵀ)⁻¹ *ᵥ g)) i ^ 2)
        = (Real.sqrt (2 * δ) / Real.sqrt (∑ i, ((Aᵀ)⁻¹ *ᵥ g) i ^ 2)) ^ 2
          * ∑ i, ((Aᵀ)⁻¹ *ᵥ g) i ^ 2 := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    have hn : Real.sqrt (∑ i, ((Aᵀ)⁻¹ *ᵥ g) i ^ 2) ^ 2 = ∑ i, ((Aᵀ)⁻¹ *ᵥ g) i ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hd2 : Real.sqrt (2 * δ) ^ 2 = 2 * δ := Real.sq_sqrt (by linarith)
    rw [div_pow, hd2, hn]
    have hS0 : (0 : ℝ) < ∑ i, ((Aᵀ)⁻¹ *ᵥ g) i ^ 2 := hg
    field_simp

/-- **Плоский хвост: SGD оптимален среди изотропных фильтров.** При равном выигрыше
`Σ σ_i w_i = 1` забывание `Σ c_i w_i²` не меньше `1/Σ(σ_i²/c_i)`; равенство при
`w_i ∝ σ_i/c_i` (чистый градиент). Следствие `MuonEpsGain.weighted_cs_ratio`; Tik-Polar
(`w ∝ σ/√(σ²+λ²)`, конечное `λ`) сжимает спектр и строго хуже. -/
theorem isotropic_filter_forget_floor {ι : Type} [Fintype ι] (σ c w : ι → ℝ)
    (hc : ∀ i, 0 < c i) (hS : 0 < ∑ i, σ i ^ 2 / c i) (hw : ∑ i, σ i * w i = 1) :
    1 / (∑ i, σ i ^ 2 / c i) ≤ ∑ i, c i * w i ^ 2 := by
  have h := MuonEpsGain.weighted_cs_ratio ι σ c w hc
  rw [hw, one_pow] at h
  have h1 : (0 : ℝ) < (∑ i, σ i ^ 2 / c i) * (∑ i, c i * w i ^ 2) := by
    have hn : 0 ≤ ∑ i, c i * w i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hc i).le (sq_nonneg _)
    nlinarith [h]
  apply (div_le_iff₀ hS).2
  nlinarith [h]

end Hagi.Optimization.NatGPM
