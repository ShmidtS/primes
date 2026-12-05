import Mathlib.Tactic
import Mathlib.Analysis.Matrix.Hermitian
import Hagi.Optimization.Table3Matrix
import Hagi.Optimization.PolyOpSpectral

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

open Matrix Hagi.Optimization Hagi.Optimization.PolyOpSpectral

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

end Hagi.Optimization.Table3MatrixCert
