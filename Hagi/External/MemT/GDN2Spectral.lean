import Mathlib.Analysis.CStarAlgebra.Matrix
import Hagi.External.MemT.GDN2

/-!
# GDN2Spectral — сжатие GDN-2 в спектральной норме (исправление `rowSumNorm`)

**Баг (аудит)**: `GDN2.rowSumNorm A = Σ_ij |A_ij|` — сумма модулей всех элементов,
а не операторная норма. Для `U = 0`: `rowSumNorm (I − UᵀU) = card d`
(`rowSumNorm_vacuous_identity`), поэтому условие `hq1 < 1` в `gdn2_horizon`,
`gdn2_perturbation`, `gdn2_stabilizes` требует `‖D‖₁ < 1/d` — вакуозно при `d ≥ 2`.

**Исправление**: спектральная норма `specNorm A := ‖toEuclideanCLM A‖` (= `‖A‖₂`).
Для `U Uᵀ = 1` оператор `P = I − UᵀU` — ортопроектор: `specNorm P ≤ 1` независимо от `d`
(`specNorm_projector_le_one`). Отсюда честное сжатие `specNorm (P * D) ≤ specNorm D`
(`specNorm_forget_decay_le`) — без роста по `d`.
-/
set_option maxHeartbeats 1000000

namespace Hagi.External.MemT

open scoped RealInnerProductSpace
open Matrix

variable {d k v : Type*} [Fintype d] [Fintype k] [Fintype v]
  [DecidableEq d] [DecidableEq k] [DecidableEq v]

/-- **Вакуозность `rowSumNorm`**: при `U = 0` `rowSumNorm (I − UᵀU) = card d`. -/
theorem rowSumNorm_vacuous_identity (U : Matrix k d ℝ) (hU : U = 0) :
    rowSumNorm ((1 : Matrix d d ℝ) - Uᵀ * U) = Fintype.card d := by
  rw [hU]
  simp only [rowSumNorm, sub_zero, Matrix.transpose_zero, Matrix.zero_mul, Matrix.one_apply]
  have : ∀ x x₁ : d, |if x = x₁ then (1:ℝ) else 0| = if x = x₁ then 1 else 0 := by
    intro x x₁; split <;> simp
  simp [this]

/-- Спектральная норма как норма CLM `toEuclideanCLM` (ℓ² → ℓ²). -/
noncomputable def specNorm (A : Matrix d d ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := d) (𝕜 := ℝ) A‖

theorem specNorm_nonneg (A : Matrix d d ℝ) : 0 ≤ specNorm A := norm_nonneg _

/-- Субмультипликативность. -/
theorem specNorm_mul_le (A B : Matrix d d ℝ) : specNorm (A * B) ≤ specNorm A * specNorm B := by
  have h : (Matrix.toEuclideanCLM (n := d) (𝕜 := ℝ) (A * B) :
      EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d) =
      (Matrix.toEuclideanCLM (n := d) (𝕜 := ℝ) A).comp (Matrix.toEuclideanCLM (n := d) (𝕜 := ℝ) B) :=
    map_mul (Matrix.toEuclideanCLM (n := d) (𝕜 := ℝ)) A B
  unfold specNorm
  rw [h]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Действие на вектор (в ℓ²): `‖A x‖₂ ≤ specNorm A · ‖x‖₂`. -/
theorem specNorm_mulVec_le (A : Matrix d d ℝ) (x : EuclideanSpace ℝ d) :
    ‖(WithLp.toLp 2 (A *ᵥ (WithLp.ofLp x)) : EuclideanSpace ℝ d)‖ ≤ specNorm A * ‖x‖ := by
  have h' : (WithLp.toLp 2 (A *ᵥ (WithLp.ofLp x)) : EuclideanSpace ℝ d)
      = (Matrix.toEuclideanCLM (n := d) (𝕜 := ℝ) A) x := by
    rw [← Matrix.ofLp_toEuclideanCLM]
  rw [h']
  exact (Matrix.toEuclideanCLM (n := d) (𝕜 := ℝ) A).le_opNorm x

/-- **Алгебра проектора**: при `U Uᵀ = 1` для `y : d → ℝ`
`(P y) ⬝ᵥ (P y) = y ⬝ᵥ y − (U y) ⬝ᵥ (U y)`, где `P = I − UᵀU`. -/
theorem projector_dot_sq (U : Matrix k d ℝ) (hU : U * Uᵀ = 1) (y : d → ℝ) :
    (((1 : Matrix d d ℝ) - Uᵀ * U) *ᵥ y) ⬝ᵥ (((1 : Matrix d d ℝ) - Uᵀ * U) *ᵥ y)
      = y ⬝ᵥ y - (U *ᵥ y) ⬝ᵥ (U *ᵥ y) := by
  have hQQ : (Uᵀ * U) * (Uᵀ * U) = Uᵀ * U := by
    have h : Uᵀ * U * (Uᵀ * U) = Uᵀ * (U * Uᵀ) * U := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc U Uᵀ U]
    rw [h, hU, Matrix.mul_one]
  have hsymm : (Uᵀ * U)ᵀ = Uᵀ * U := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hQu : ∀ z : d → ℝ, ((Uᵀ * U) *ᵥ z) ⬝ᵥ z = (U *ᵥ z) ⬝ᵥ (U *ᵥ z) := by
    intro z
    have h1 : (Uᵀ * U) *ᵥ z = Uᵀ *ᵥ (U *ᵥ z) := (Matrix.mulVec_mulVec z Uᵀ U).symm
    rw [h1]
    show ((Uᵀ *ᵥ (U *ᵥ z)) ⬝ᵥ z) = _
    conv_rhs => rw [dotProduct_mulVec]
    rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
  have hPy : ((1 : Matrix d d ℝ) - Uᵀ * U) *ᵥ y = y - (Uᵀ * U) *ᵥ y := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [hPy]
  have h1 : (y - (Uᵀ * U) *ᵥ y) ⬝ᵥ (y - (Uᵀ * U) *ᵥ y)
      = y ⬝ᵥ y - ((Uᵀ * U) *ᵥ y) ⬝ᵥ y
        - (((Uᵀ * U) *ᵥ y) ⬝ᵥ y - ((Uᵀ * U) *ᵥ y) ⬝ᵥ ((Uᵀ * U) *ᵥ y)) := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (y) ((Uᵀ * U) *ᵥ y)]
  have h2 : ((Uᵀ * U) *ᵥ y) ⬝ᵥ ((Uᵀ * U) *ᵥ y) = ((Uᵀ * U) *ᵥ y) ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm]
    have hm : ∀ (Q : Matrix d d ℝ) (z : d → ℝ), (Q : Matrix d d ℝ) *ᵥ (Q *ᵥ z) = (Q * Q) *ᵥ z :=
      fun Q z => Matrix.mulVec_mulVec z Q Q
    rw [hm, hQQ]
  rw [h1, h2, hQu y]
  ring

/-- **Проектор**: при `U Uᵀ = 1` `specNorm (I − UᵀU) ≤ 1` независимо от `d`. -/
theorem specNorm_projector_le_one (U : Matrix k d ℝ) (hU : U * Uᵀ = 1) :
    specNorm ((1 : Matrix d d ℝ) - Uᵀ * U) ≤ 1 := by
  rw [specNorm, ContinuousLinearMap.opNorm_le_iff (by norm_num : (0:ℝ) ≤ 1)]
  intro y
  have h := projector_dot_sq U hU (WithLp.ofLp y)
  have hnn : 0 ≤ (U *ᵥ (WithLp.ofLp y)) ⬝ᵥ (U *ᵥ (WithLp.ofLp y)) := by
    unfold dotProduct
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hle : (((1 : Matrix d d ℝ) - Uᵀ * U) *ᵥ (WithLp.ofLp y)) ⬝ᵥ
      (((1 : Matrix d d ℝ) - Uᵀ * U) *ᵥ (WithLp.ofLp y)) ≤ (WithLp.ofLp y) ⬝ᵥ (WithLp.ofLp y) := by
    linarith
  -- норма ℓ² через dotProduct
  have hnorm : ∀ w : d → ℝ, ‖(WithLp.toLp 2 w : EuclideanSpace ℝ d)‖ ^ 2 = w ⬝ᵥ w := by
    intro w
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]
    simp [sq]
  have hP : (WithLp.toLp 2 (((1 : Matrix d d ℝ) - Uᵀ * U) *ᵥ (WithLp.ofLp y)) : EuclideanSpace ℝ d)
      = (Matrix.toEuclideanCLM (n := d) (𝕜 := ℝ) ((1 : Matrix d d ℝ) - Uᵀ * U)) y := by
    rw [← Matrix.ofLp_toEuclideanCLM]
  have hy : (WithLp.toLp 2 (WithLp.ofLp y) : EuclideanSpace ℝ d) = y := WithLp.toLp_ofLp 2 y
  have hle' : ‖(Matrix.toEuclideanCLM (n := d) (𝕜 := ℝ) ((1 : Matrix d d ℝ) - Uᵀ * U)) y‖ ^ 2
      ≤ ‖y‖ ^ 2 := by
    rw [← hP, ← hy, hnorm, hnorm]
    exact hle
  have h2 : ‖(Matrix.toEuclideanCLM (n := d) (𝕜 := ℝ) ((1 : Matrix d d ℝ) - Uᵀ * U)) y‖ ≤ ‖y‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hle'
  rw [one_mul]
  exact h2

/-- **Честное сжатие**: `specNorm ((I − UᵀU) * D) ≤ specNorm D`. -/
theorem specNorm_forget_decay_le (U : Matrix k d ℝ) (hU : U * Uᵀ = 1) (D : Matrix d d ℝ) :
    specNorm ((1 : Matrix d d ℝ) - Uᵀ * U) * specNorm D ≤ specNorm D :=
  by rw [mul_comm]; exact mul_le_of_le_one_right (specNorm_nonneg D) (specNorm_projector_le_one U hU)

end Hagi.External.MemT
