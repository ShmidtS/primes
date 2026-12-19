import Mathlib.Tactic

/-!
# GPM-до-Polar ломает защиту: явный контрпример 2×2

`G_k = E₁₁`, `G₀ = [[3,3],[2,3]]`; проекция `P = G₀ − E₁₁⟨E₁₁,G₀⟩ = [[0,3],[2,3]]`
(`P₀₀ = 0`). Полярный фактор `U = P(PᵀP)^{−1/2}` имеет `U₀₀ = −3√34/34 < 0`.
Формула 2×2 (Лапко–Липова): `(PᵀP)^{−1/2} = (PᵀP + √det·I)⁻¹·√(tr + 2√det)`,
здесь `det = 36`, `tr = 22`, `(M+6I)⁻¹ = (1/204)·[[24,−6],[−6,10]]`.
Доказано: `U` ортогональна и `(UᵀP)² = PᵀP` (то есть `U` — полярный фактор `P`).
-/
namespace Hagi.Optimization.GpmBeforePolar

open Matrix

/-- `P = [[0,3],[2,3]]` — результат GPM-проекции `G₀` ортогонально `E₁₁`. -/
def Pm : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0:ℝ), 3], ![2, 3]]

/-- Полярный фактор `P` (формула Лапко–Липова). -/
noncomputable def Um : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt 34 / 204) • (Pm * Matrix.of ![![(24:ℝ), -6], ![-6, 10]])

theorem Pm_anchor_orth : Pm 0 0 = 0 := rfl

theorem Um_orth : Um * Matrix.transpose Um = 1 := by
  have h : (Real.sqrt 34) ^ 2 = 34 := Real.sq_sqrt (by norm_num)
  simp only [Um]
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [h, Pm, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;> nlinarith [h]

theorem Um_transpose_P_sq : (Matrix.transpose Um * Pm) * (Matrix.transpose Um * Pm)
    = Matrix.transpose Pm * Pm := by
  have h : (Real.sqrt 34) ^ 2 = 34 := Real.sq_sqrt (by norm_num)
  simp only [Um]
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [h, Pm, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;> nlinarith [h]

/-- `⟨E₁₁, U⟩ = U₀₀ = −3√34/34 < 0`: якорь повреждается. -/
theorem Um_anchor_neg : Um 0 0 = -3 * Real.sqrt 34 / 34 ∧ Um 0 0 < 0 := by
  have h : 0 < Real.sqrt 34 := Real.sqrt_pos.2 (by norm_num)
  have e : Um 0 0 = -3 * Real.sqrt 34 / 34 := by
    simp only [Um]
    simp [Pm, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  refine ⟨e, ?_⟩
  rw [e]
  have hs : (0:ℝ) < Real.sqrt 34 := h
  nlinarith

end Hagi.Optimization.GpmBeforePolar
