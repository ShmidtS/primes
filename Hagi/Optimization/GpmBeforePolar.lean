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


/-! ## Наследование защиты правым множителем

Защита базиса `U` (`UᵀU = 1`) при **финальной** проекции есть факт о проекторе и уже установлен
(`Hagi.External.MemT.GDN2Spectral.proj_mul_UTU`: `(1 − UᵀU)(UᵀU) = 0`), поэтому она не различает
порядки операций. Что требует доказательства — как защита переживает правый множитель, то есть
запись полярного фактора в виде `M·A`.

Здесь: `(M·A)·U = M·(A·U)`, поэтому достаточно `A·U = 0`. Утверждение «из `M·U = 0` следует
`(M·A)·U = 0`» ложно — `A` может увести из `ker M`; численный опыт с полярным фактором это скрывает,
так как для `A = (MᵀM)^{-1/2}` носитель `A` лежит в строчном пространстве `M`, и `A·U = 0` есть
отдельный факт, а не следствие `M·U = 0`. См. `docs/PRIORITY-FIXES.md` P2-176.
-/

/-- **Наследование защиты правым множителем**: `(M·A)·U = 0` из `A·U = 0`. -/
theorem right_factor_preserves {m n r : Type*} [Fintype n]
    (M : Matrix m n ℝ) (A : Matrix n n ℝ) (U : Matrix n r ℝ)
    (h : A * U = 0) : M * A * U = 0 := by
  rw [Matrix.mul_assoc, h, Matrix.mul_zero]

end Hagi.Optimization.GpmBeforePolar
