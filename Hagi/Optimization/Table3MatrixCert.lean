import Mathlib.Tactic
import Mathlib.Analysis.Matrix.Hermitian
import Hagi.Optimization.Table3Matrix
import Hagi.Optimization.PolyOpSpectral
import Hagi.Optimization.NewtonSchulzCompose

/-!
# Table3MatrixCert — замыкание матричного Table 3

Мостик: для симметричной `G` оператор `G.toEuclideanLin` симметричен
(`Matrix.isSymmetric_toEuclideanLin_iff`), многочлен `polyOp c G.toEuclideanLin K`
переносится обратно в матрицу `polyMat c G K` через `toEuclideanLin.symm`.
`polyMat` симметрична, действует как `polyOp`, и операторная граница
`polyOp_norm_bounds` вместе с `frobSq_ge_of_op_lower`/`frobSq_le_of_op_upper`
даёт матричный сертификат: если `∀ i, lo ≤ p(λ_i)² ≤ hi` на спектре `G`, то
`lo·‖X‖_F² ≤ ‖polyMat c G K · X‖_F² ≤ hi·‖X‖_F²`. С `table3_cert` (скалярный
`p5(σ) ∈ [0.99687, 1.002]`) это — матричный Table 3 для `G = XXᵀ`, без SVD.
-/

namespace Hagi.Optimization.Table3MatrixCert

open Matrix Module Hagi.Optimization Hagi.Optimization.PolyOpSpectral Hagi.Optimization.NewtonSchulzCompose
open scoped InnerProductSpace

set_option maxHeartbeats 1000000

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Многочлен от матрицы как матрица (через операторный `polyOp`). -/
noncomputable def polyMat {d : ℕ} [DecidableEq (Fin d)] (c : ℕ → ℝ)
    (G : Matrix (Fin d) (Fin d) ℝ) (K : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.toEuclideanLin.symm (polyOp c (Matrix.toEuclideanLin G) K)

theorem toEuclideanLin_polyMat {d : ℕ} [DecidableEq (Fin d)] (c : ℕ → ℝ)
    (G : Matrix (Fin d) (Fin d) ℝ) (K : ℕ) :
    Matrix.toEuclideanLin (polyMat c G K) = polyOp c (Matrix.toEuclideanLin G) K :=
  Matrix.toEuclideanLin.apply_symm_apply _

/-- `polyMat` симметричен, если `G` симметрична. -/
theorem polyMat_symm {d : ℕ} [DecidableEq (Fin d)] (c : ℕ → ℝ)
    (G : Matrix (Fin d) (Fin d) ℝ) (hG : G.IsHermitian) (K : ℕ) :
    (polyMat c G K).IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff, toEuclideanLin_polyMat]
  exact polyOp_isSymmetric (Matrix.toEuclideanLin G) c K (Matrix.isSymmetric_toEuclideanLin_iff.mpr hG)

/-- Действие `polyMat` на вектор — это `polyOp` на `toLp`. -/
theorem polyMat_mulVec {d : ℕ} [DecidableEq (Fin d)] (c : ℕ → ℝ)
    (G : Matrix (Fin d) (Fin d) ℝ) (K : ℕ) (v : Fin d → ℝ) :
    (polyMat c G K) *ᵥ v =
      WithLp.ofLp (polyOp c (Matrix.toEuclideanLin G) K (WithLp.toLp 2 v)) := by
  have h : Matrix.toEuclideanLin (polyMat c G K) (WithLp.toLp 2 v) =
      WithLp.toLp 2 ((polyMat c G K) *ᵥ v) := Matrix.toLpLin_toLp _ _ _ _
  rw [toEuclideanLin_polyMat] at h
  exact congrArg WithLp.ofLp h.symm

/-- **Матричный Table 3**: если `∀ i, lo ≤ p(λ_i)² ≤ hi` на спектре `G`, то
`lo·‖X‖_F² ≤ ‖polyMat c G K · X‖_F² ≤ hi·‖X‖_F²`. -/
theorem polyMat_frob_bounds {d : ℕ} [DecidableEq (Fin d)] (c : ℕ → ℝ)
    (G : Matrix (Fin d) (Fin d) ℝ) (hG : G.IsHermitian) (K : ℕ) (lo hi : ℝ)
    (hlo : ∀ i, lo ≤ polyVal c K
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i) ^ 2)
    (hhi : ∀ i, polyVal c K
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i) ^ 2 ≤ hi)
    {nn : Type} [Fintype nn] (X : Matrix (Fin d) nn ℝ) :
    lo * Table3Matrix.frobSq X ≤ Table3Matrix.frobSq (polyMat c G K * X) ∧
      Table3Matrix.frobSq (polyMat c G K * X) ≤ hi * Table3Matrix.frobSq X := by
  classical
  have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hG
  have hnorm := polyOp_norm_bounds (Matrix.toEuclideanLin G) hsymm c K lo hi hlo hhi
  have hop_lo : ∀ v : Fin d → ℝ, lo * (∑ i, v i ^ 2) ≤ ∑ i, ((polyMat c G K) *ᵥ v) i ^ 2 := by
    intro v
    have hn := (hnorm (WithLp.toLp 2 v)).1
    have hsq : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ ^ 2 = ∑ i, v i ^ 2 := by
      simp [EuclideanSpace.norm_eq, sq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _)]
    have hsq' : ‖polyOp c (Matrix.toEuclideanLin G) K (WithLp.toLp 2 v)‖ ^ 2 =
        ∑ i, ((polyMat c G K) *ᵥ v) i ^ 2 := by
      have hm := polyMat_mulVec c G K v
      simp only [EuclideanSpace.norm_eq, sq]
      rw [← hm]
      simp [Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _),
        Real.mul_self_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _)]
    rw [hsq, hsq'] at hn
    exact hn
  have hop_hi : ∀ v : Fin d → ℝ, ∑ i, ((polyMat c G K) *ᵥ v) i ^ 2 ≤ hi * (∑ i, v i ^ 2) := by
    intro v
    have hn := (hnorm (WithLp.toLp 2 v)).2
    have hsq : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ ^ 2 = ∑ i, v i ^ 2 := by
      simp [EuclideanSpace.norm_eq, sq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _)]
    have hsq' : ‖polyOp c (Matrix.toEuclideanLin G) K (WithLp.toLp 2 v)‖ ^ 2 =
        ∑ i, ((polyMat c G K) *ᵥ v) i ^ 2 := by
      have hm := polyMat_mulVec c G K v
      simp only [EuclideanSpace.norm_eq, sq]
      rw [← hm]
      simp [Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _),
        Real.mul_self_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _)]
    rw [hsq, hsq'] at hn
    exact hn
  exact ⟨Table3Matrix.frobSq_ge_of_op_lower _ _ hop_lo X, Table3Matrix.frobSq_le_of_op_upper _ _ hop_hi X⟩

/-- Коэффициенты квадратного многочлена `a + b·x + c·x²`. -/
noncomputable def quad (a b c : ℝ) : ℕ → ℝ :=
  fun k => if k = 0 then a else if k = 1 then b else if k = 2 then c else 0

theorem polyVal_quad (a b c x : ℝ) : polyVal (quad a b c) 3 x = a + b * x + c * x ^ 2 := by
  unfold polyVal quad
  simp [Finset.sum_range_succ]

/-- `polyMat (quad a b c) G 3 = a•1 + b•G + c•G²` — левая грамм-форма `p5Mat`. -/
theorem polyMat_quad_eq {d : ℕ} [DecidableEq (Fin d)] (a b c : ℝ) (G : Matrix (Fin d) (Fin d) ℝ) :
    polyMat (quad a b c) G 3 = a • (1 : Matrix (Fin d) (Fin d) ℝ) + b • G + c • (G * G) := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_polyMat]
  have hT : ∀ (A : Matrix (Fin d) (Fin d) ℝ), Matrix.toEuclideanLin (A * A) =
      (Matrix.toEuclideanLin A) * (Matrix.toEuclideanLin A) := fun A => by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Module.End.mul_eq_comp]
  have h1 : (Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ)) = 1 := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one, Module.End.one_eq_id]
  have hs : polyOp (quad a b c) (Matrix.toEuclideanLin G) 3 =
      a • 1 + b • Matrix.toEuclideanLin G + c • ((Matrix.toEuclideanLin G) * (Matrix.toEuclideanLin G)) := by
    unfold polyOp
    simp [quad, Finset.sum_range_succ, pow_zero, pow_one, pow_two]
  rw [hs]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.toLpLin_one,
    map_smul, map_add, smul_eq_mul, h1, Module.End.mul_eq_comp]

/-- **Одношаговый PolarExpress**: `p5Mat a b c X = P·X` с `P = polyMat (quad a b c) G 3`,
`G = XXᵀ`; фробениусова граница из спектра `G`. -/
theorem p5Mat_frob_bounds {m : ℕ} {n : Type} [Fintype n] [DecidableEq (Fin m)]
    (a b c : ℝ) (X : Matrix (Fin m) n ℝ) (hG : (X * Xᵀ).IsHermitian) (lo hi : ℝ)
    (hlo : ∀ i, lo ≤ polyVal (quad a b c) 3
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i) ^ 2)
    (hhi : ∀ i, polyVal (quad a b c) 3
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i) ^ 2 ≤ hi) :
    lo * Table3Matrix.frobSq X ≤ Table3Matrix.frobSq (p5Mat a b c X) ∧
      Table3Matrix.frobSq (p5Mat a b c X) ≤ hi * Table3Matrix.frobSq X := by
  have hp5 : p5Mat a b c X = polyMat (quad a b c) (X * Xᵀ) 3 * X := by
    rw [p5Mat_eq_left_gram, polyMat_quad_eq]
  rw [hp5]
  exact polyMat_frob_bounds (quad a b c) (X * Xᵀ) hG 3 lo hi hlo hhi X

end Hagi.Optimization.Table3MatrixCert
