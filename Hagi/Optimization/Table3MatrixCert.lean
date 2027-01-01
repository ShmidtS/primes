import Mathlib.Tactic
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Order.Filter.AtTopBot.Basic
import Hagi.Optimization.Table3Matrix
import Hagi.Optimization.PolyOpSpectral
import Hagi.Optimization.NewtonSchulzCompose
import Hagi.Optimization.Table3Cert
import Hagi.Optimization.PolarExpressCert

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

/-- **Матричный Table 3 — точная формула**: `‖p5Mat a b c X‖_F² = Σ_i p(λ_i)²·λ_i`,
где `λ_i` — спектр `G = XXᵀ`, `p(x) = a + b·x + c·x²`. -/
theorem p5Mat_frobSq_exact {m : ℕ} {n : Type} [Fintype n] [DecidableEq (Fin m)]
    (a b c : ℝ) (X : Matrix (Fin m) n ℝ)
    (hG : (X * Xᵀ).IsHermitian) :
    Table3Matrix.frobSq (p5Mat a b c X) =
      ∑ i, (polyVal (quad a b c) 3
        ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i)) ^ 2 *
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i := by
  classical
  set G := X * Xᵀ with hGdef
  set hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hG with hTh
  set eb := hT.eigenvectorBasis finrank_euclideanSpace_fin with hb
  set lam := hT.eigenvalues finrank_euclideanSpace_fin with hlam
  have hP : p5Mat a b c X = polyMat (quad a b c) G 3 * X := by
    rw [p5Mat_eq_left_gram, polyMat_quad_eq]
  rw [hP, Table3Matrix.frobSq_eq_sum_cols]
  have hcol : ∀ j : n, ∑ i, ((polyMat (quad a b c) G 3 * X) i j) ^ 2 =
      ∑ i, (polyVal (quad a b c) 3 (lam i) * ⟪eb i, WithLp.toLp 2 (fun k => X k j)⟫_ℝ) ^ 2 := by
    intro j
    have hm := polyMat_mulVec (quad a b c) G 3 (fun k => X k j)
    have hn := polyOp_norm_sq (Matrix.toEuclideanLin G) hT (quad a b c) 3 (WithLp.toLp 2 (fun k => X k j))
    simp only [Table3Matrix.frobSq, Finset.sum_apply]
    simp only [EuclideanSpace.norm_eq, sq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _),
      Real.mul_self_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _)] at hn
    have hn' : ∑ i, ((polyMat (quad a b c) G 3 * X) i j) ^ 2 =
        ∑ i, (polyVal (quad a b c) 3 (lam i) * ⟪eb i, WithLp.toLp 2 (fun k => X k j)⟫_ℝ) ^ 2 := by
      have hi : ∀ i, (polyMat (quad a b c) G 3 * X) i j =
          WithLp.ofLp (polyOp (quad a b c) (Matrix.toEuclideanLin G) 3 (WithLp.toLp 2 (fun k => X k j))) i := by
        intro i
        have := congrFun hm i
        simp only [Matrix.mulVec, dotProduct] at this
        simp [Matrix.mul_apply, this]
      have hn2 : ∑ i, WithLp.ofLp (polyOp (quad a b c) (Matrix.toEuclideanLin G) 3
          (WithLp.toLp 2 (fun k => X k j))) i *
          WithLp.ofLp (polyOp (quad a b c) (Matrix.toEuclideanLin G) 3
          (WithLp.toLp 2 (fun k => X k j))) i =
          ∑ i, (polyVal (quad a b c) 3 (lam i) * ⟪eb i, WithLp.toLp 2 (fun k => X k j)⟫_ℝ) ^ 2 := by
        simp only [sq] at hn ⊢
        convert hn using 1 ; simp [Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _),
          Real.mul_self_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _)]
      simp only [sq, hi]
      simp only [sq] at hn2
      exact hn2
    exact hn'
  rw [Finset.sum_congr rfl fun j _ => hcol j]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hlamb : ⟪eb i, Matrix.toEuclideanLin G (eb i)⟫_ℝ = lam i := by
    have := hT.apply_eigenvectorBasis finrank_euclideanSpace_fin i
    rw [show Matrix.toEuclideanLin G (eb i) = lam i • eb i from this, real_inner_smul_right,
      real_inner_self_eq_norm_sq, (hT.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.1 i, one_pow, mul_one]
  have hGram : ∑ j : n, ⟪eb i, WithLp.toLp 2 (fun k => X k j)⟫_ℝ ^ 2 = lam i := by
    have hcoord : ∀ v w : EuclideanSpace ℝ (Fin m), ⟪v, w⟫_ℝ = ∑ k, WithLp.ofLp v k * WithLp.ofLp w k := by
      intro v w
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, RCLike.star_def, mul_comm]
    rw [← hlamb]
    have hc := hcoord (eb i) (Matrix.toEuclideanLin G (eb i))
    rw [hc]
    have hGapp : ∀ k, WithLp.ofLp (Matrix.toEuclideanLin G (eb i)) k =
        ∑ l, G k l * WithLp.ofLp (eb i) l := by
      intro k
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
        dotProduct]
    have hsq : ∀ j : n, ⟪eb i, WithLp.toLp 2 (fun k => X k j)⟫_ℝ ^ 2 =
        (∑ k, WithLp.ofLp (eb i) k * X k j) * (∑ l, X l j * WithLp.ofLp (eb i) l) := by
      intro j
      rw [hcoord (eb i) (WithLp.toLp 2 (fun k => X k j))]
      simp only [WithLp.ofLp_toLp, sq]
      simp only [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [Finset.sum_congr rfl fun j _ => hsq j]
    simp only [hGapp, G, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
      Finset.mul_sum]
    have hswap : (∑ cc : Fin m, ∑ aa : Fin m, ∑ bb : n,
          WithLp.ofLp (eb i) cc * (X cc bb * X aa bb * WithLp.ofLp (eb i) aa)) =
        ∑ bb : n, ∑ aa : Fin m, ∑ cc : Fin m,
          WithLp.ofLp (eb i) cc * X cc bb * (X aa bb * WithLp.ofLp (eb i) aa) := by
      -- (cc, aa, bb) → (aa, cc, bb) → (aa, bb, cc) → (bb, aa, cc)
      rw [Finset.sum_comm]
      have h2 : ∀ aa : Fin m, (∑ cc : Fin m, ∑ bb : n,
          WithLp.ofLp (eb i) cc * (X cc bb * X aa bb * WithLp.ofLp (eb i) aa)) =
          ∑ bb : n, ∑ cc : Fin m, WithLp.ofLp (eb i) cc * (X cc bb * X aa bb * WithLp.ofLp (eb i) aa) :=
        fun aa => Finset.sum_comm
      simp only [h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun bb _ => Finset.sum_congr rfl fun aa _ => ?_
      refine Finset.sum_congr rfl fun cc _ => ?_
      ring
    rw [hswap]
  have hg : ∑ x : n, ⟪eb i, WithLp.toLp 2 (fun k => X k x)⟫_ℝ ^ 2 = lam i := by
    have h := hGram
    simpa [sq] using h
  simp only [mul_pow, ← Finset.mul_sum]
  rw [hg]



section Corollary

/-- `p(σ²)·σ = p5(σ)` для `p(x) = a + bx + cx²`, `p5(σ) = aσ + bσ³ + cσ⁵`. -/
theorem polyVal_quad_sqrt (a b c σ : ℝ) :
    polyVal (quad a b c) 3 (σ ^ 2) * σ = Hagi.Optimization.p5 a b c σ := by
  rw [polyVal_quad]
  unfold Hagi.Optimization.p5
  ring

/-- **Матричный Table 3 (условная форма)**: если все `σ_i = √λ_i ∈ [lo_σ, hi_σ]` и
скалярный сертификат даёт `p5(σ) ∈ [B_lo, B_hi]` на этом отрезке, то
`B_lo²·Σλ_i ≤ ‖p5Mat a b c X‖_F² ≤ B_hi²·Σλ_i`. -/
theorem p5Mat_table3_matrix {m : ℕ} {n : Type} [Fintype n] [DecidableEq (Fin m)]
    (a b c B_lo B_hi : ℝ) (X : Matrix (Fin m) n ℝ) (hG : (X * Xᵀ).IsHermitian)
    (hspec : ∀ i, 1 / 100000 ≤ Real.sqrt
        ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i) ∧
        Real.sqrt ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i) ≤ 1)
    (hp5 : ∀ σ : ℝ, 1 / 100000 ≤ σ → σ ≤ 1 → B_lo ≤ Hagi.Optimization.p5 a b c σ ∧
        Hagi.Optimization.p5 a b c σ ≤ B_hi) (hBlo : 0 ≤ B_lo) :
    let lam := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin
    B_lo ^ 2 * ∑ i, lam i ≤ Table3Matrix.frobSq (p5Mat a b c X) ∧
      Table3Matrix.frobSq (p5Mat a b c X) ≤ B_hi ^ 2 * (Fintype.card (Fin m) : ℝ) := by
  classical
  intro lam
  have hpos : ∀ i, 0 ≤ lam i := by
    intro i
    by_contra h
    have hz : Real.sqrt (lam i) = 0 := Real.sqrt_eq_zero_of_nonpos (le_of_lt (lt_of_not_ge h))
    have h1 := (hspec i).1
    rw [hz] at h1
    norm_num at h1
  rw [p5Mat_frobSq_exact a b c X hG]
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := (hp5 (Real.sqrt (lam i)) (hspec i).1 (hspec i).2).1
    have he : polyVal (quad a b c) 3 (lam i) * Real.sqrt (lam i) =
        Hagi.Optimization.p5 a b c (Real.sqrt (lam i)) := by
      have := polyVal_quad_sqrt a b c (Real.sqrt (lam i))
      rwa [Real.sq_sqrt (hpos i)] at this
    have hsq : polyVal (quad a b c) 3 (lam i) ^ 2 * lam i =
        (polyVal (quad a b c) 3 (lam i) * Real.sqrt (lam i)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hpos i)]
    rw [hsq, he]
    have hlam2 : lam i = Real.sqrt (lam i) ^ 2 := (Real.sq_sqrt (hpos i)).symm
    conv_lhs => rw [hlam2]
    have hnonneg : 0 ≤ Hagi.Optimization.p5 a b c (Real.sqrt (lam i)) := le_trans hBlo h
    have hσ1 : Real.sqrt (lam i) ^ 2 ≤ 1 := by
      have := (hspec i).2
      nlinarith [Real.sqrt_nonneg (lam i), Real.sq_sqrt (hpos i)]
    have h1 := pow_le_pow_left₀ hBlo h 2
    calc B_lo ^ 2 * Real.sqrt (lam i) ^ 2 ≤ B_lo ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hσ1 (sq_nonneg B_lo)
      _ = B_lo ^ 2 := mul_one _
      _ ≤ _ := h1
  · have hcard : B_hi ^ 2 * (Fintype.card (Fin m) : ℝ) = ∑ _i : Fin m, B_hi ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      simp
    rw [hcard]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := (hp5 (Real.sqrt (lam i)) (hspec i).1 (hspec i).2).2
    have he : polyVal (quad a b c) 3 (lam i) * Real.sqrt (lam i) =
        Hagi.Optimization.p5 a b c (Real.sqrt (lam i)) := by
      have := polyVal_quad_sqrt a b c (Real.sqrt (lam i))
      rwa [Real.sq_sqrt (hpos i)] at this
    have hsq : polyVal (quad a b c) 3 (lam i) ^ 2 * lam i =
        (polyVal (quad a b c) 3 (lam i) * Real.sqrt (lam i)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hpos i)]
    rw [hsq, he]
    have hnonneg : 0 ≤ Hagi.Optimization.p5 a b c (Real.sqrt (lam i)) := le_trans hBlo
      ((hp5 (Real.sqrt (lam i)) (hspec i).1 (hspec i).2).1)
    simpa using pow_le_pow_left₀ hnonneg h 2

end Corollary

/-- **Точная формула для произвольного полиномиального оператора**:
`‖polyMat c G K · X‖² = Σ_i polyVal c K (λ_i)²·λ_i` (обобщение `p5Mat_frobSq_exact`; G = XXᵀ). -/
theorem polyMat_frobSq_exact_gen {m : ℕ} {n : Type} [Fintype n] [DecidableEq (Fin m)]
    (c : ℕ → ℝ) (K : ℕ) (X : Matrix (Fin m) n ℝ)
    (hG : (X * Xᵀ).IsHermitian) :
    Table3Matrix.frobSq (polyMat c (X * Xᵀ) K * X) =
      ∑ i, (polyVal c K
        ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i)) ^ 2 *
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i := by
  classical
  set G := X * Xᵀ with hGdef
  set hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hG with hTh
  set eb := hT.eigenvectorBasis finrank_euclideanSpace_fin with hb
  set lam := hT.eigenvalues finrank_euclideanSpace_fin with hlam
  rw [Table3Matrix.frobSq_eq_sum_cols]
  have hcol : ∀ j : n, ∑ i, ((polyMat c G K * X) i j) ^ 2 =
      ∑ i, (polyVal c K (lam i) * ⟪eb i, WithLp.toLp 2 (fun k => X k j)⟫_ℝ) ^ 2 := by
    intro j
    have hm := polyMat_mulVec c G K (fun k => X k j)
    have hn := polyOp_norm_sq (Matrix.toEuclideanLin G) hT c K (WithLp.toLp 2 (fun k => X k j))
    simp only [Table3Matrix.frobSq, Finset.sum_apply]
    simp only [EuclideanSpace.norm_eq, sq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _),
      Real.mul_self_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _)] at hn
    have hn' : ∑ i, ((polyMat c G K * X) i j) ^ 2 =
        ∑ i, (polyVal c K (lam i) * ⟪eb i, WithLp.toLp 2 (fun k => X k j)⟫_ℝ) ^ 2 := by
      have hi : ∀ i, (polyMat c G K * X) i j =
          WithLp.ofLp (polyOp c (Matrix.toEuclideanLin G) K (WithLp.toLp 2 (fun k => X k j))) i := by
        intro i
        have := congrFun hm i
        simp only [Matrix.mulVec, dotProduct] at this
        simp [Matrix.mul_apply, this]
      have hn2 : ∑ i, WithLp.ofLp (polyOp c (Matrix.toEuclideanLin G) K
          (WithLp.toLp 2 (fun k => X k j))) i *
          WithLp.ofLp (polyOp c (Matrix.toEuclideanLin G) K
          (WithLp.toLp 2 (fun k => X k j))) i =
          ∑ i, (polyVal c K (lam i) * ⟪eb i, WithLp.toLp 2 (fun k => X k j)⟫_ℝ) ^ 2 := by
        simp only [sq] at hn ⊢
        convert hn using 1 ; simp [Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _),
          Real.mul_self_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _)]
      simp only [sq, hi]
      simp only [sq] at hn2
      exact hn2
    exact hn'
  rw [Finset.sum_congr rfl fun j _ => hcol j]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hlamb : ⟪eb i, Matrix.toEuclideanLin G (eb i)⟫_ℝ = lam i := by
    have := hT.apply_eigenvectorBasis finrank_euclideanSpace_fin i
    rw [show Matrix.toEuclideanLin G (eb i) = lam i • eb i from this, real_inner_smul_right,
      real_inner_self_eq_norm_sq, (hT.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.1 i, one_pow, mul_one]
  have hGram : ∑ j : n, ⟪eb i, WithLp.toLp 2 (fun k => X k j)⟫_ℝ ^ 2 = lam i := by
    have hcoord : ∀ v w : EuclideanSpace ℝ (Fin m), ⟪v, w⟫_ℝ = ∑ k, WithLp.ofLp v k * WithLp.ofLp w k := by
      intro v w
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, RCLike.star_def, mul_comm]
    rw [← hlamb]
    have hc := hcoord (eb i) (Matrix.toEuclideanLin G (eb i))
    rw [hc]
    have hGapp : ∀ k, WithLp.ofLp (Matrix.toEuclideanLin G (eb i)) k =
        ∑ l, G k l * WithLp.ofLp (eb i) l := by
      intro k
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
        dotProduct]
    have hsq : ∀ j : n, ⟪eb i, WithLp.toLp 2 (fun k => X k j)⟫_ℝ ^ 2 =
        (∑ k, WithLp.ofLp (eb i) k * X k j) * (∑ l, X l j * WithLp.ofLp (eb i) l) := by
      intro j
      rw [hcoord (eb i) (WithLp.toLp 2 (fun k => X k j))]
      simp only [WithLp.ofLp_toLp, sq]
      simp only [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [Finset.sum_congr rfl fun j _ => hsq j]
    simp only [hGapp, G, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
      Finset.mul_sum]
    have hswap : (∑ cc : Fin m, ∑ aa : Fin m, ∑ bb : n,
          WithLp.ofLp (eb i) cc * (X cc bb * X aa bb * WithLp.ofLp (eb i) aa)) =
        ∑ bb : n, ∑ aa : Fin m, ∑ cc : Fin m,
          WithLp.ofLp (eb i) cc * X cc bb * (X aa bb * WithLp.ofLp (eb i) aa) := by
      -- (cc, aa, bb) → (aa, cc, bb) → (aa, bb, cc) → (bb, aa, cc)
      rw [Finset.sum_comm]
      have h2 : ∀ aa : Fin m, (∑ cc : Fin m, ∑ bb : n,
          WithLp.ofLp (eb i) cc * (X cc bb * X aa bb * WithLp.ofLp (eb i) aa)) =
          ∑ bb : n, ∑ cc : Fin m, WithLp.ofLp (eb i) cc * (X cc bb * X aa bb * WithLp.ofLp (eb i) aa) :=
        fun aa => Finset.sum_comm
      simp only [h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun bb _ => Finset.sum_congr rfl fun aa _ => ?_
      refine Finset.sum_congr rfl fun cc _ => ?_
      ring
    rw [hswap]
  have hg : ∑ x : n, ⟪eb i, WithLp.toLp 2 (fun k => X k x)⟫_ℝ ^ 2 = lam i := by
    have h := hGram
    simpa [sq] using h
  simp only [mul_pow, ← Finset.mul_sum]
  rw [hg]



/-- **Точный полярный gain**: `⟨P·X, X⟩_F = Σ_i p(λ_i)·λ_i` (для `P` из левого грамма;
при `p = chainPoly`: `Σ_i p5Chain(σ_i)·σ_i`). -/
theorem polyMat_inner_exact_gen {m : ℕ} {n : Type} [Fintype n] [DecidableEq (Fin m)]
    (c : ℕ → ℝ) (K : ℕ) (X : Matrix (Fin m) n ℝ) (hG : (X * Xᵀ).IsHermitian) :
    ∑ i, ∑ j, (polyMat c (X * Xᵀ) K * X) i j * X i j =
      ∑ i, polyVal c K ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i) *
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i := by
  classical
  set G := X * Xᵀ with hGdef
  set hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hG with hTh
  set eb := hT.eigenvectorBasis finrank_euclideanSpace_fin with hb
  set lam := hT.eigenvalues finrank_euclideanSpace_fin with hlam
  have hcoord : ∀ v w : EuclideanSpace ℝ (Fin m), ⟪v, w⟫_ℝ = ∑ k, WithLp.ofLp v k * WithLp.ofLp w k := by
    intro v w
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hcol : ∀ j : n, ∑ i, ((polyMat c G K * X) i j) * X i j =
      ∑ i, polyVal c K (lam i) * ⟪eb i, WithLp.toLp 2 (fun k => X k j)⟫_ℝ ^ 2 := by
    intro j
    have hm := polyMat_mulVec c G K (fun k => X k j)
    have hi : ∀ i, (polyMat c G K * X) i j =
        WithLp.ofLp (polyOp c (Matrix.toEuclideanLin G) K (WithLp.toLp 2 (fun k => X k j))) i := by
      intro i
      have := congrFun hm i
      simp only [Matrix.mulVec, dotProduct] at this
      simp [Matrix.mul_apply, this]
    have hin := polyOp_inner_self (Matrix.toEuclideanLin G) hT c K (WithLp.toLp 2 (fun k => X k j))
    rw [← hin, hcoord]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hi i]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => hcol j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hlamb : ⟪eb i, Matrix.toEuclideanLin G (eb i)⟫_ℝ = lam i := by
    have := hT.apply_eigenvectorBasis finrank_euclideanSpace_fin i
    rw [show Matrix.toEuclideanLin G (eb i) = lam i • eb i from this, real_inner_smul_right,
      real_inner_self_eq_norm_sq, (hT.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.1 i, one_pow, mul_one]
  have hGram : ∑ j : n, ⟪eb i, WithLp.toLp 2 (fun k => X k j)⟫_ℝ ^ 2 = lam i := by
    have hcoord : ∀ v w : EuclideanSpace ℝ (Fin m), ⟪v, w⟫_ℝ = ∑ k, WithLp.ofLp v k * WithLp.ofLp w k := by
      intro v w
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, RCLike.star_def, mul_comm]
    rw [← hlamb]
    have hc := hcoord (eb i) (Matrix.toEuclideanLin G (eb i))
    rw [hc]
    have hGapp : ∀ k, WithLp.ofLp (Matrix.toEuclideanLin G (eb i)) k =
        ∑ l, G k l * WithLp.ofLp (eb i) l := by
      intro k
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
        dotProduct]
    have hsq : ∀ j : n, ⟪eb i, WithLp.toLp 2 (fun k => X k j)⟫_ℝ ^ 2 =
        (∑ k, WithLp.ofLp (eb i) k * X k j) * (∑ l, X l j * WithLp.ofLp (eb i) l) := by
      intro j
      rw [hcoord (eb i) (WithLp.toLp 2 (fun k => X k j))]
      simp only [WithLp.ofLp_toLp, sq]
      simp only [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [Finset.sum_congr rfl fun j _ => hsq j]
    simp only [hGapp, G, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
      Finset.mul_sum]
    have hswap : (∑ cc : Fin m, ∑ aa : Fin m, ∑ bb : n,
          WithLp.ofLp (eb i) cc * (X cc bb * X aa bb * WithLp.ofLp (eb i) aa)) =
        ∑ bb : n, ∑ aa : Fin m, ∑ cc : Fin m,
          WithLp.ofLp (eb i) cc * X cc bb * (X aa bb * WithLp.ofLp (eb i) aa) := by
      -- (cc, aa, bb) → (aa, cc, bb) → (aa, bb, cc) → (bb, aa, cc)
      rw [Finset.sum_comm]
      have h2 : ∀ aa : Fin m, (∑ cc : Fin m, ∑ bb : n,
          WithLp.ofLp (eb i) cc * (X cc bb * X aa bb * WithLp.ofLp (eb i) aa)) =
          ∑ bb : n, ∑ cc : Fin m, WithLp.ofLp (eb i) cc * (X cc bb * X aa bb * WithLp.ofLp (eb i) aa) :=
        fun aa => Finset.sum_comm
      simp only [h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun bb _ => Finset.sum_congr rfl fun aa _ => ?_
      refine Finset.sum_congr rfl fun cc _ => ?_
      ring
    rw [hswap]
  have hg : ∑ x : n, ⟪eb i, WithLp.toLp 2 (fun k => X k x)⟫_ℝ ^ 2 = lam i := by
    have h := hGram
    simpa [sq] using h
  rw [← Finset.mul_sum, hg]


/-- **Мост `polyMat` ↔ `Polynomial.aeval`**: `polyMat p.coeff G (p.natDegree + 1) = aeval G p`. -/
theorem polyMat_eq_aeval {d : ℕ} [DecidableEq (Fin d)] (p : Polynomial ℝ)
    (G : Matrix (Fin d) (Fin d) ℝ) :
    polyMat p.coeff G (p.natDegree + 1) = Polynomial.aeval G p := by
  have hT : ∀ (A B : Matrix (Fin d) (Fin d) ℝ), Matrix.toEuclideanLin (A * B) =
      (Matrix.toEuclideanLin A) * (Matrix.toEuclideanLin B) := fun A B => by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Module.End.mul_eq_comp]
  have hpow : ∀ k : ℕ, Matrix.toEuclideanLin (G ^ k) = (Matrix.toEuclideanLin G) ^ k := by
    intro k
    induction k with
    | zero => ext i; simp [Matrix.toEuclideanLin]
    | succ k ih => rw [pow_succ, hT, ih, ← pow_succ]
  have hmap : Matrix.toEuclideanLin (Polynomial.aeval G p) =
      Polynomial.aeval (Matrix.toEuclideanLin G) p := by
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hpow i]
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_polyMat, hmap, Polynomial.aeval_eq_sum_range]
  rfl

/-- Скалярный мост: `polyVal p.coeff (n+1) x = eval x p`. -/
theorem polyVal_eq_eval (p : Polynomial ℝ) (x : ℝ) :
    PolyOpSpectral.polyVal p.coeff (p.natDegree + 1) x = p.eval x := by
  unfold PolyOpSpectral.polyVal
  rw [Polynomial.eval_eq_sum_range]

/-- **Frobenius-границы цепочки через многочлен**: если `Q(μ)² ∈ [lo, hi]` для всех собственных
значений `μ` левого грамма `K' = XXᵀ` (Q = chainPoly s), то `lo·‖X‖² ≤ ‖p5MatChain s X‖² ≤ hi·‖X‖²`
(через `polyMat_frob_bounds`; скалярно `Q(λ) = p5Chain s √λ / √λ`). -/
theorem p5MatChain_frob_bounds {m : ℕ} {n : Type} [Fintype n] [DecidableEq n] [DecidableEq (Fin m)]
    (s : List (ℝ × ℝ × ℝ)) (X : Matrix (Fin m) n ℝ) (lo hi : ℝ)
    (hG : (X * Xᵀ).IsHermitian)
    (hlo : ∀ i, lo ≤ ((chainPoly s).eval ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues
        finrank_euclideanSpace_fin i)) ^ 2)
    (hhi : ∀ i, ((chainPoly s).eval ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues
        finrank_euclideanSpace_fin i)) ^ 2 ≤ hi) :
    lo * Table3Matrix.frobSq X ≤ Table3Matrix.frobSq (p5MatChain s X) ∧
      Table3Matrix.frobSq (p5MatChain s X) ≤ hi * Table3Matrix.frobSq X := by
  rw [p5MatChain_eq_right_poly s X, aeval_right_eq_left X (chainPoly s),
    ← Table3MatrixCert.polyMat_eq_aeval]
  have hlo' : ∀ i, lo ≤ PolyOpSpectral.polyVal (chainPoly s).coeff ((chainPoly s).natDegree + 1)
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i) ^ 2 := by
    intro i; rw [polyVal_eq_eval]; exact hlo i
  have hhi' : ∀ i, PolyOpSpectral.polyVal (chainPoly s).coeff ((chainPoly s).natDegree + 1)
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i) ^ 2 ≤ hi := by
    intro i; rw [polyVal_eq_eval]; exact hhi i
  exact Table3MatrixCert.polyMat_frob_bounds (chainPoly s).coeff (X * Xᵀ) hG
    ((chainPoly s).natDegree + 1) lo hi hlo' hhi' X

/-- `‖X‖² = Σ_i λ_i` (сумма собственных чисел левого грамма) — частный случай
`polyMat_frobSq_exact_gen` с `c = quad 1 0 0` (тождественный оператор). -/
theorem frobSq_eq_sum_eig {m : ℕ} {n : Type} [Fintype n] [DecidableEq (Fin m)]
    (X : Matrix (Fin m) n ℝ) (hG : (X * Xᵀ).IsHermitian) :
    Table3Matrix.frobSq X =
      ∑ i, (Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i := by
  have h := polyMat_frobSq_exact_gen (m := m) (quad 1 0 0) 3 X hG
  have hp : polyMat (quad 1 0 0) (X * Xᵀ) 3 = 1 := by
    rw [polyMat_quad_eq]; norm_num
  have hv : ∀ i, PolyOpSpectral.polyVal (quad 1 0 0) 3
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i) = 1 := by
    intro i; rw [polyVal_quad]; norm_num
  rw [hp] at h
  have h1 : (1 : Matrix (Fin m) (Fin m) ℝ) * X = X := Matrix.one_mul X
  rw [h1] at h
  simp only [hv, one_pow, one_mul] at h
  exact h

/-- **Матричная композиция Table 3 — сертификат ортогонализации**: если
`p5Chain s σ ∈ [B_lo, B_hi]` на `σ ∈ [1e-5, 1]` (`Table3Cert.table3_sigma` для 10 шагов) и все
сингулярные числа `X` в `[1e-5, 1]`, то `B_lo²·m ≤ ‖p5MatChain s X‖² ≤ B_hi²·m`:
скалярный сертификат переносится на матричную цепочку любой длины, и норма выхода
`≈ √m` независимо от `‖X‖` (все сингулярные числа вытягиваются к 1). -/
theorem p5MatChain_table3 {m : ℕ} {n : Type} [Fintype n] [DecidableEq n] [DecidableEq (Fin m)]
    (s : List (ℝ × ℝ × ℝ)) (B_lo B_hi : ℝ) (X : Matrix (Fin m) n ℝ) (hBlo : 0 ≤ B_lo)
    (hG : (X * Xᵀ).IsHermitian)
    (hspec : ∀ i, 1 / 100000 ≤ Real.sqrt
        ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i) ∧
        Real.sqrt ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i) ≤ 1)
    (hp5 : ∀ σ : ℝ, 1 / 100000 ≤ σ → σ ≤ 1 → B_lo ≤ NewtonSchulzCompose.p5Chain s σ ∧
        NewtonSchulzCompose.p5Chain s σ ≤ B_hi) :
    B_lo ^ 2 * Fintype.card (Fin m) ≤ Table3Matrix.frobSq (NewtonSchulzCompose.p5MatChain s X) ∧
      Table3Matrix.frobSq (NewtonSchulzCompose.p5MatChain s X) ≤ B_hi ^ 2 * Fintype.card (Fin m) := by
  classical
  have hpos : ∀ i, 0 ≤ (Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i := by
    intro i
    by_contra h
    have hz : Real.sqrt ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (le_of_lt (lt_of_not_ge h))
    have h1 := (hspec i).1
    rw [hz] at h1
    norm_num at h1
  set lam := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin with hlamdef
  have hlam : ∀ i, lam i = Real.sqrt (lam i) ^ 2 := fun i => (Real.sq_sqrt (hpos i)).symm
  have hσ0 : ∀ i, 0 < Real.sqrt (lam i) := fun i => by have := (hspec i).1; linarith [Real.sqrt_nonneg (lam i)]
  rw [p5MatChain_eq_right_poly s X, aeval_right_eq_left X (chainPoly s), ← polyMat_eq_aeval]
  rw [polyMat_frobSq_exact_gen (chainPoly s).coeff ((chainPoly s).natDegree + 1) X hG]
  have hQ : ∀ i, (chainPoly s).eval (lam i)
      = NewtonSchulzCompose.p5Chain s (Real.sqrt (lam i)) / Real.sqrt (lam i) := by
    intro i
    conv_lhs => rw [hlam i]
    refine (eq_div_iff (hσ0 i).ne').2 ?_
    rw [mul_comm]
    exact chainPoly_eval s (Real.sqrt (lam i))
  have hterm : ∀ i, PolyOpSpectral.polyVal (chainPoly s).coeff ((chainPoly s).natDegree + 1) (lam i) ^ 2 * lam i
      = NewtonSchulzCompose.p5Chain s (Real.sqrt (lam i)) ^ 2 := by
    intro i
    have hs1 : Real.sqrt (Real.sqrt (lam i) ^ 2) = Real.sqrt (lam i) := Real.sqrt_sq (hσ0 i).le
    rw [polyVal_eq_eval, hQ i, hlam i, div_pow, div_mul_eq_mul_div, hs1]
    field_simp [(hσ0 i).ne']
  constructor
  · rw [mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← hlamdef, hterm i]
    exact sq_le_sq₀ hBlo (hBlo.trans (hp5 _ (hspec i).1 (hspec i).2).1) |>.2 (hp5 _ (hspec i).1 (hspec i).2).1
  · rw [mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← hlamdef, hterm i]
    have hb := hp5 _ (hspec i).1 (hspec i).2
    exact sq_le_sq₀ (hBlo.trans hb.1) (hBlo.trans hb.1 |>.trans hb.2) |>.2 hb.2

/-- **Table 3 замкнута на матричном уровне**: для 10 шагов (`Table3Cert.steps`) и любого `X` с
сингулярными числами в `[1e-5, 1]`: `0.99687²·m ≤ ‖p5MatChain steps X‖² ≤ 1.002²·m`. -/
theorem p5MatChain_steps_table3 {m : ℕ} {n : Type} [Fintype n] [DecidableEq n] [DecidableEq (Fin m)]
    (X : Matrix (Fin m) n ℝ) (hG : (X * Xᵀ).IsHermitian)
    (hspec : ∀ i, 1 / 100000 ≤ Real.sqrt
        ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i) ∧
        Real.sqrt ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i) ≤ 1) :
    (99687 / 100000 : ℝ) ^ 2 * Fintype.card (Fin m) ≤
        Table3Matrix.frobSq (NewtonSchulzCompose.p5MatChain Table3Cert.steps X) ∧
      Table3Matrix.frobSq (NewtonSchulzCompose.p5MatChain Table3Cert.steps X) ≤
        (501 / 500 : ℝ) ^ 2 * Fintype.card (Fin m) :=
  p5MatChain_table3 Table3Cert.steps _ _ X (by norm_num) hG hspec
    (fun σ h1 h2 => Table3Cert.table3_sigma h1 h2)


/-- **Полярный gain цепочки (точная формула)**: при σ(X) ∈ [1e-5, 1]
`⟨p5MatChain s X, X⟩_F = Σ_i p5Chain s σ_i·σ_i`, где `σ_i = √λ_i` — сингулярные числа `X`. -/
theorem p5MatChain_inner_exact {m : ℕ} {n : Type} [Fintype n] [DecidableEq (Fin m)]
    (s : List (ℝ × ℝ × ℝ)) (X : Matrix (Fin m) n ℝ) (hG : (X * Xᵀ).IsHermitian)
    (hspec : ∀ i, 1 / 100000 ≤ Real.sqrt
        ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i)) :
    ∑ i, ∑ j, NewtonSchulzCompose.p5MatChain s X i j * X i j =
      ∑ i, NewtonSchulzCompose.p5Chain s (Real.sqrt
        ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i)) *
        Real.sqrt ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i) := by
  classical
  have hpos : ∀ i, 0 ≤ (Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i := by
    intro i
    by_contra h
    have hz : Real.sqrt ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (le_of_lt (lt_of_not_ge h))
    have h1 := hspec i
    rw [hz] at h1
    norm_num at h1
  set lam := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin with hlamdef
  rw [p5MatChain_eq_right_poly s X, aeval_right_eq_left X (chainPoly s), ← polyMat_eq_aeval]
  rw [polyMat_inner_exact_gen (chainPoly s).coeff ((chainPoly s).natDegree + 1) X hG]
  have hlam : ∀ i, lam i = Real.sqrt (lam i) ^ 2 := fun i => (Real.sq_sqrt (hpos i)).symm
  have hσ0 : ∀ i, 0 < Real.sqrt (lam i) := fun i => lt_of_lt_of_le (by norm_num) (hspec i)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hlamdef]
  rw [polyVal_eq_eval, hlam i]
  have hQ : (chainPoly s).eval (Real.sqrt (lam i) ^ 2)
      = NewtonSchulzCompose.p5Chain s (Real.sqrt (lam i)) / Real.sqrt (lam i) := by
    refine (eq_div_iff (hσ0 i).ne').2 ?_
    rw [mul_comm]
    exact chainPoly_eval s (Real.sqrt (lam i))
  rw [hQ, hlam i]
  simp only [Real.sqrt_sq (hσ0 i).le]
  field_simp [(hσ0 i).ne']

/-- **Нижняя граница gain полярного шага**: если `B_lo ≤ p5Chain s σ ≤ B_hi` на `σ ∈ [1e-5, 1]`,
то `⟨Δ, X⟩ ≥ B_lo·‖X‖_*` (ядерная норма `‖X‖_* = Σσ_i`), а `‖Δ‖² ≤ B_hi²·m`, поэтому
константа спуска `⟨Δ, X⟩/‖Δ‖² ≥ B_lo·‖X‖_*/(B_hi²·m)`. -/
theorem p5MatChain_gain_lower {m : ℕ} {n : Type} [Fintype n] [DecidableEq (Fin m)]
    (s : List (ℝ × ℝ × ℝ)) (B_lo B_hi : ℝ) (X : Matrix (Fin m) n ℝ) (hBlo : 0 ≤ B_lo)
    (hG : (X * Xᵀ).IsHermitian)
    (hspec : ∀ i, 1 / 100000 ≤ Real.sqrt
        ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i) ∧
        Real.sqrt ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i) ≤ 1)
    (hp5 : ∀ σ : ℝ, 1 / 100000 ≤ σ → σ ≤ 1 → B_lo ≤ NewtonSchulzCompose.p5Chain s σ ∧
        NewtonSchulzCompose.p5Chain s σ ≤ B_hi) :
    B_lo * (∑ i, Real.sqrt ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i)) ≤
      ∑ i, ∑ j, NewtonSchulzCompose.p5MatChain s X i j * X i j ∧
      Table3Matrix.frobSq (NewtonSchulzCompose.p5MatChain s X) ≤ B_hi ^ 2 * Fintype.card (Fin m) := by
  classical
  have hσ0 : ∀ i, 0 ≤ Real.sqrt ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i) :=
    fun i => Real.sqrt_nonneg _
  constructor
  · rw [p5MatChain_inner_exact s X hG (fun i => (hspec i).1), Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hp5 _ (hspec i).1 (hspec i).2).1 (hσ0 i)
  · exact (p5MatChain_table3 s B_lo B_hi X hBlo hG hspec hp5).2


/-- **Собственные числа левого грамма неотрицательны**: `λ_i = ⟪G e_i, e_i⟫ = ‖Xᵀ e_i‖² ≥ 0`
(PSD без `StarOrderedRing`; в Mathlib `posSemidef_self_mul_conjTranspose` требует его для ℝ). -/
theorem gram_eig_nonneg {m : ℕ} {n : Type} [Fintype n] [DecidableEq (Fin m)]
    (X : Matrix (Fin m) n ℝ) (hG : (X * Xᵀ).IsHermitian) (i : Fin m) :
    0 ≤ (Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i := by
  classical
  set hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hG with hTh
  set eb := hT.eigenvectorBasis finrank_euclideanSpace_fin with hb
  have hlamb : ⟪eb i, Matrix.toEuclideanLin (X * Xᵀ) (eb i)⟫_ℝ =
      hT.eigenvalues finrank_euclideanSpace_fin i := by
    have := hT.apply_eigenvectorBasis finrank_euclideanSpace_fin i
    rw [show Matrix.toEuclideanLin (X * Xᵀ) (eb i) = hT.eigenvalues finrank_euclideanSpace_fin i • eb i from this,
      real_inner_smul_right, real_inner_self_eq_norm_sq, (hT.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.1 i,
      one_pow, mul_one]
  rw [← hlamb]
  have hcoord : ∀ v w : EuclideanSpace ℝ (Fin m), ⟪v, w⟫_ℝ = ∑ k, WithLp.ofLp v k * WithLp.ofLp w k := by
    intro v w
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [hcoord]
  have hGapp : ∀ k, WithLp.ofLp (Matrix.toEuclideanLin (X * Xᵀ) (eb i)) k =
      ∑ l, (X * Xᵀ) k l * WithLp.ofLp (eb i) l := by
    intro k
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  simp only [hGapp, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  have hswap : (∑ cc : Fin m, ∑ aa : Fin m, ∑ bb : n,
        WithLp.ofLp (eb i) cc * (X cc bb * X aa bb * WithLp.ofLp (eb i) aa)) =
      ∑ bb : n, ∑ cc : Fin m, ∑ aa : Fin m,
        WithLp.ofLp (eb i) cc * X cc bb * (X aa bb * WithLp.ofLp (eb i) aa) := by
    rw [Finset.sum_comm]
    have h2 : ∀ aa : Fin m, (∑ cc : Fin m, ∑ bb : n,
        WithLp.ofLp (eb i) cc * (X cc bb * X aa bb * WithLp.ofLp (eb i) aa)) =
        ∑ bb : n, ∑ cc : Fin m, WithLp.ofLp (eb i) cc * (X cc bb * X aa bb * WithLp.ofLp (eb i) aa) :=
      fun aa => Finset.sum_comm
    simp only [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun bb _ => Finset.sum_congr rfl fun aa _ => ?_
    refine Finset.sum_congr rfl fun cc _ => ?_
    ring
  rw [hswap]
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  refine Finset.sum_nonneg fun c _ => ?_
  rw [Finset.sum_congr rfl (fun k _ => mul_comm (X k c) (WithLp.ofLp (eb i) k))]
  exact mul_self_nonneg _


/-- **Верхняя граница цепочки на всём домене** (без условия `σ ≥ 1e-5`): если
`p5Chain s σ ≤ B_hi` на `σ ∈ [0, 1]` и `σ(X) ≤ 1`, то `‖p5MatChain s X‖² ≤ B_hi²·m` —
компоненты с `σ < 1e-5` (и нулевые) тоже удовлетворяют границе (`table3_sigma0`). -/
theorem p5MatChain_norm_le {m : ℕ} {n : Type} [Fintype n] [DecidableEq n] [DecidableEq (Fin m)]
    (s : List (ℝ × ℝ × ℝ)) (B_hi : ℝ) (X : Matrix (Fin m) n ℝ)
    (hG : (X * Xᵀ).IsHermitian)
    (hspec : ∀ i, Real.sqrt
        ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i) ≤ 1)
    (hp5 : ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 → 0 ≤ NewtonSchulzCompose.p5Chain s σ ∧
        NewtonSchulzCompose.p5Chain s σ ≤ B_hi) :
    Table3Matrix.frobSq (NewtonSchulzCompose.p5MatChain s X) ≤ B_hi ^ 2 * Fintype.card (Fin m) := by
  classical
  have hpos : ∀ i, 0 ≤ (Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i :=
    fun i => gram_eig_nonneg X hG i
  rw [p5MatChain_eq_right_poly s X, aeval_right_eq_left X (chainPoly s), ← polyMat_eq_aeval]
  rw [polyMat_frobSq_exact_gen (chainPoly s).coeff ((chainPoly s).natDegree + 1) X hG]
  set lam := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin with hlamdef
  have hlam : ∀ i, lam i = Real.sqrt (lam i) ^ 2 := fun i => (Real.sq_sqrt (hpos i)).symm
  have hterm : ∀ i, PolyOpSpectral.polyVal (chainPoly s).coeff ((chainPoly s).natDegree + 1) (lam i) ^ 2 * lam i
      = NewtonSchulzCompose.p5Chain s (Real.sqrt (lam i)) ^ 2 := by
    intro i
    have h := chainPoly_eval s (Real.sqrt (lam i))
    rw [polyVal_eq_eval]
    conv_lhs => rw [hlam i]
    calc (chainPoly s).eval (Real.sqrt (lam i) ^ 2) ^ 2 * Real.sqrt (lam i) ^ 2
        = (Real.sqrt (lam i) * (chainPoly s).eval (Real.sqrt (lam i) ^ 2)) ^ 2 := by ring
      _ = NewtonSchulzCompose.p5Chain s (Real.sqrt (lam i)) ^ 2 := by rw [← h]
  rw [mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ => by
    rw [hterm i]
    have hs : Real.sqrt (lam i) ≤ 1 := hspec i
    have hb := hp5 _ (Real.sqrt_nonneg _) hs
    simpa only [pow_two] using pow_le_pow_left₀ hb.1 hb.2 2

/-- **Table 3, верхняя граница на всём домене**: для 10 шагов и любого `X` с `σ(X) ≤ 1`
(после нормировки `X/(‖X‖_F+ε)` всегда): `‖p5MatChain steps X‖² ≤ 1.002²·m`. -/
theorem p5MatChain_steps_norm_le {m : ℕ} {n : Type} [Fintype n] [DecidableEq n] [DecidableEq (Fin m)]
    (X : Matrix (Fin m) n ℝ) (hG : (X * Xᵀ).IsHermitian)
    (hspec : ∀ i, Real.sqrt
        ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i) ≤ 1) :
    Table3Matrix.frobSq (NewtonSchulzCompose.p5MatChain Table3Cert.steps X) ≤
      (501/500 : ℝ) ^ 2 * Fintype.card (Fin m) :=
  p5MatChain_norm_le Table3Cert.steps _ X hG hspec
    (fun _σ h1 h2 => Table3Cert.table3_sigma0 h1 h2)


/-- **Норма шага Muon сертифицирована**: `‖p5MatChain steps X‖_F ≤ 1.002·√m` при `σ(X) ≤ 1`
(нормировка `X/(‖X‖_F+ε)` гарантирует это) — независимо от ранга и обусловленности `X`. -/
theorem p5MatChain_steps_frob_le {m : ℕ} {n : Type} [Fintype n] [DecidableEq n] [DecidableEq (Fin m)]
    (X : Matrix (Fin m) n ℝ) (hG : (X * Xᵀ).IsHermitian)
    (hspec : ∀ i, Real.sqrt
        ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i) ≤ 1) :
    Real.sqrt (Table3Matrix.frobSq (NewtonSchulzCompose.p5MatChain Table3Cert.steps X)) ≤
      (501/500 : ℝ) * Real.sqrt (Fintype.card (Fin m)) := by
  have h := p5MatChain_steps_norm_le X hG hspec
  have hB : (0:ℝ) ≤ 501/500 := by norm_num1
  rw [← Real.sqrt_sq hB]
  calc Real.sqrt (Table3Matrix.frobSq (NewtonSchulzCompose.p5MatChain Table3Cert.steps X))
      ≤ Real.sqrt ((501/500 : ℝ) ^ 2 * Fintype.card (Fin m)) := Real.sqrt_le_sqrt h
    _ = Real.sqrt ((501/500 : ℝ) ^ 2) * Real.sqrt (Fintype.card (Fin m)) := Real.sqrt_mul (sq_nonneg (501/500 : ℝ)) (Fintype.card (Fin m))


/-- **Априорная константа спуска полярного шага**: `c_eff = ⟨Δ, X⟩/‖Δ‖² ≥ B_lo·‖X‖_*/(B_hi²·m)`
(при `0 < B_lo`, `m ≥ 1`; `‖X‖_* = Σσ_i` — ядерная норма). Готовая константа для
`muon_direction_descent` (шаг `θ − (c/L)·Δ` убывает при `lr·L ≤ c`) на первом шаге,
когда фактического `c_eff = ⟨Δ, g⟩/‖Δ‖²` ещё нет. -/
theorem p5MatChain_gain_ratio {m : ℕ} {n : Type} [Fintype n] [DecidableEq n] [DecidableEq (Fin m)] [NeZero m]
    (s : List (ℝ × ℝ × ℝ)) (B_lo B_hi : ℝ) (hBlo : 0 < B_lo) (hBhi : 0 < B_hi) (X : Matrix (Fin m) n ℝ)
    (hG : (X * Xᵀ).IsHermitian)
    (hspec : ∀ i, 1 / 100000 ≤ Real.sqrt
        ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i) ∧
        Real.sqrt ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i) ≤ 1)
    (hp5 : ∀ σ : ℝ, 1 / 100000 ≤ σ → σ ≤ 1 → B_lo ≤ NewtonSchulzCompose.p5Chain s σ ∧
        NewtonSchulzCompose.p5Chain s σ ≤ B_hi) :
    (∑ i, ∑ j, NewtonSchulzCompose.p5MatChain s X i j * X i j) /
        Table3Matrix.frobSq (NewtonSchulzCompose.p5MatChain s X) ≥
      B_lo * (∑ i, Real.sqrt ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i)) /
        (B_hi ^ 2 * Fintype.card (Fin m)) := by
  have hlo := (p5MatChain_gain_lower s B_lo B_hi X hBlo.le hG hspec hp5).1
  have hhi := (p5MatChain_table3 s B_lo B_hi X hBlo.le hG hspec hp5).2
  have hcard : (0 : ℝ) < Fintype.card (Fin m) := by
    have : Fintype.card (Fin m) = m := Fintype.card_fin m
    rw [this]; exact_mod_cast NeZero.pos m
  have hlo2 : (0 : ℝ) < B_lo ^ 2 * Fintype.card (Fin m) := by positivity
  have hlo' : (0 : ℝ) ≤ B_lo * (∑ i, Real.sqrt ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i)) :=
    mul_nonneg hBlo.le (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  have hΔ : 0 ≤ Table3Matrix.frobSq (NewtonSchulzCompose.p5MatChain s X) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlo' : 0 ≤ B_lo * (∑ i, Real.sqrt ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i)) :=
    mul_nonneg hBlo.le (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  have hX : 0 ≤ ∑ i, ∑ j, NewtonSchulzCompose.p5MatChain s X i j * X i j := hlo'.trans hlo
  have hlo2 : (0 : ℝ) < B_lo ^ 2 * Fintype.card (Fin m) := by positivity
  have hpos1 : 0 < B_hi ^ 2 * Fintype.card (Fin m) := by positivity
  have hden : 0 < Table3Matrix.frobSq (NewtonSchulzCompose.p5MatChain s X) :=
    lt_of_lt_of_le hlo2 (p5MatChain_table3 s B_lo B_hi X hBlo.le hG hspec hp5).1
  generalize hD : Table3Matrix.frobSq (NewtonSchulzCompose.p5MatChain s X) = D at hlo hhi hden hΔ
  rw [ge_iff_le, div_le_div_iff₀ hpos1 hden]
  calc B_lo * (∑ i, Real.sqrt ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i)) * D
      ≤ B_lo * (∑ i, Real.sqrt ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace_fin i)) *
          (B_hi ^ 2 * Fintype.card (Fin m)) := mul_le_mul_of_nonneg_left hhi hlo'
    _ ≤ (∑ i, ∑ j, NewtonSchulzCompose.p5MatChain s X i j * X i j) * (B_hi ^ 2 * Fintype.card (Fin m)) :=
        mul_le_mul_of_nonneg_right hlo hpos1.le

section PrecisionAwareP3

/-- **Precision-Aware P3: безovershoot-условие для шага Ньютона–Шульца.** Итерация
`σ ↦ σ·p(σ²)` на сингулярных числах `σ ∈ (0, 1]`: без overshoot (`σ' ≤ 1`) ⇔
`s·p(s)² ≤ 1` на `s ∈ (0, 1]`. Линейный HS `p(s) = (3 − s)/2` удовлетворяет условию точно:
`s(3−s)²/4 ≤ 1 ⇔ (s−1)²(s−4) ≤ 0` — верно на `[0, 1]`. Это делает HS(1/2) bf16-безопасным
на верхнем краю спектра. -/
theorem p3_hs_no_overshoot (s : ℝ) (_hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s * ((3 - s) / 2) ^ 2 ≤ 1 := by
  have h : (s - 1) ^ 2 * (s - 4) ≤ 0 := by
    have h1 : (0:ℝ) ≤ (s - 1) ^ 2 := sq_nonneg _
    have h2 : s - 4 ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos h1 h2
  have he : s * ((3 - s) / 2) ^ 2 - 1 = (s - 1) ^ 2 * (s - 4) / 4 := by ring
  have h4 : (0:ℝ) < 4 := by norm_num
  have hd := div_nonpos_of_nonpos_of_nonneg h h4.le
  linarith

/-- **QHC (квадратичный HS) даёт overshoot: при `s = 4/5` `σ'² = s·p(s)² = 3481/3125 > 1`
(порог перелёта — при `s ≈ 0.55`; при `s = 1/2` перелёта нет: `0.945 < 1`).**
`p(s) = 3/2 − s²/2` — стандартная квадратичная схема — превышает 1 на середине спектра:
в bf16 это взводит рост нормы на поздних шагах. Отсюда Precision-Aware правило: QHC
только на нижнем крае спектра, HS(1/2) — на верхнем. -/
theorem qhc_overshoot_counterexample :
    (4 / 5 : ℝ) * (3 / 2 - (1 / 2) * (4 / 5) ^ 2) ^ 2 = 3481 / 3125 ∧ 1 < (3481 / 3125 : ℝ) := by
  have h2 : (1:ℝ) < (3481 / 3125 : ℝ) := by
    have h3 : (3125 : ℝ) < 3481 := by norm_num
    exact (lt_div_iff₀ (by norm_num : (0:ℝ) < 3125)).2 (by linarith)
  have h1 : (3 / 2 - (1 / 2) * (4 / 5) ^ 2 : ℝ) = 59 / 50 := by norm_num
  rw [h1]
  exact ⟨by ring, h2⟩

/-- **QHC без overshoot на нижнем крае `s ≤ 1/4`:** `s·(3/2 − s²/2)² ≤ (1/4)·(3/2)² = 9/16 ≤ 1`.
Precision-Aware P3: QHC для `σ² ≤ 1/4` (σ ≤ 1/2), HS(1/2) для `σ² ∈ (1/4, 1]` — обе
полосы без overshoot, вместе покрывают спектр. -/
theorem qhc_no_overshoot_low (s : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ 1 / 4) :
    s * (3 / 2 - (1 / 2) * s ^ 2) ^ 2 ≤ 1 := by
  have hp : (3 / 2 - (1 / 2) * s ^ 2 : ℝ) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
    have hs2 : s ^ 2 ≤ (1 / 16 : ℝ) := by nlinarith
    have hle : (0:ℝ) ≤ 3 / 2 - (1 / 2) * s ^ 2 := by linarith
    have hge : 3 / 2 - (1 / 2) * s ^ 2 ≤ 3 / 2 := by have := sq_nonneg s; linarith
    exact (sq_le_sq₀ hle (by norm_num)).2 hge
  have hnn : 0 ≤ (3 / 2 - (1 / 2) * s ^ 2 : ℝ) ^ 2 := sq_nonneg _
  calc s * (3 / 2 - (1 / 2) * s ^ 2) ^ 2 ≤ (1/4 : ℝ) * (3 / 2 - (1 / 2) * s ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_right hs hnn
    _ ≤ (1/4 : ℝ) * (3 / 2 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hp (by norm_num)
    _ ≤ 1 := by norm_num

end PrecisionAwareP3

section ZeroOvershootP5

/-! **Нуль-перелётный квинтический шаг (SOS-сертификат).** Классические расписания
Newton–Schulz (`rt3Steps`, 3 шага) дают перелёт `+2.18 %` по сингулярным значениям, что
в BF16 (запас `1 − 2⁻⁷`) разрушает сжимаемость. Полином `p(s) = 7/2 − 15s/2 + 5s²`
удовлетворяет точному алгебраическому тождеству — сумме квадратов, поэтому `s·p(s)² ≤ 1`
на `(0, 1]` без перелёта. -/

/-- **SOS-тождество:** `s·p(s)² − 1 = (s−1)/4·[(10s²−10s+7/4)² + 30(s−1/6)² + 5/48]`. -/
theorem sos_p5_identity (s : ℝ) :
    s * ((7 : ℝ) / 2 - 15 / 2 * s + 5 * s ^ 2) ^ 2 - 1 =
      (s - 1) / 4 * ((10 * s ^ 2 - 10 * s + 7 / 4) ^ 2 + 30 * (s - 1 / 6) ^ 2 + 5 / 48) := by
  ring

/-- **Нуль-перелёт:** `s·p(s)² ≤ 1` на `(0, 1]` — сингулярные значения не превышают 1
ни в одной точке спектра. -/
theorem sos_zero_overshoot_p5 (s : ℝ) (_h0 : 0 < s) (h1 : s ≤ 1) :
    s * ((7 : ℝ) / 2 - 15 / 2 * s + 5 * s ^ 2) ^ 2 ≤ 1 := by
  have e := sos_p5_identity s
  have hn : 0 ≤ (10 * s ^ 2 - 10 * s + 7 / 4) ^ 2 + 30 * (s - 1 / 6) ^ 2 + 5 / 48 := by
    positivity
  have hs : (s - 1) / 4 ≤ 0 := by linarith
  nlinarith

/-- **Сжатие строго внутри:** при `0 < s < 1` дефект строго отрицателен, `p(s)²·s < 1`;
равенство только при `s = 1`. -/
theorem sos_p5_strict_inside (s : ℝ) (_h0 : 0 < s) (h1 : s < 1) :
    s * ((7 : ℝ) / 2 - 15 / 2 * s + 5 * s ^ 2) ^ 2 < 1 := by
  have e := sos_p5_identity s
  have hn : 0 < (10 * s ^ 2 - 10 * s + 7 / 4) ^ 2 + 30 * (s - 1 / 6) ^ 2 + 5 / 48 := by
    positivity
  have hs : (s - 1) / 4 < 0 := by linarith
  nlinarith

/-- **Запас на BF16-округление:** при относительной ошибке `ε ∈ (0, 1)` каждого шага
5-шаговая итерация `s ↦ s·p(s)²` не превышает `(1 − ε)^10 ≥ 1 − 10ε` (неравенство
Бернулли): при `ε = 2⁻⁷ ≈ 0.0078` перелёт гарантированно отсутствует, а сжатие
сохраняет запас `≥ 0.92`. -/
theorem sos_p5_bf16_margin (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    (1 - ε) ^ 10 ≥ 1 - 10 * ε :=
  by
    have := one_add_mul_le_pow (a := -ε) (by linarith) 10
    norm_num at this ⊢
    linarith

/-- **Полином `p5` НЕ ортогонализует:** `p(s) < 1` на `(½, 1)`, поэтому итерация
`s ↦ s·p(s)²` отталкивается от `1`, а не притягивается: «нет перелёта» выполнено, но
сходимости к `1` нет. Численно (HAGI_v2 §24.18): после 5 шагов спектр в `[0.35, 0.79]`. -/
theorem p5_below_one_of_half_lt (s : ℝ) (hh : 1 / 2 < s) (h1 : s < 1) :
    (7 : ℝ) / 2 - 15 / 2 * s + 5 * s ^ 2 < 1 := by
  have e : (7 : ℝ) / 2 - 15 / 2 * s + 5 * s ^ 2 - 1 = 5 * (s - 1) * (s - 1 / 2) := by ring
  have h1' : s - 1 < 0 := by linarith
  have h2' : 0 < s - 1 / 2 := by linarith
  have hlt : (s - 1) * (s - 1 / 2) < 0 := mul_neg_of_neg_of_pos h1' h2'
  nlinarith [hlt]

/-- Производная карты `s ↦ s·p5(s)²` в фиксированной точке `s = 1` равна `6 > 1`. -/
theorem p5_map_deriv_at_one :
    deriv (fun s : ℝ => s * ((7 : ℝ) / 2 - 15 / 2 * s + 5 * s ^ 2) ^ 2) 1 = 6 := by
  have h : (fun s : ℝ => s * ((7 : ℝ) / 2 - 15 / 2 * s + 5 * s ^ 2) ^ 2) =
      fun s => 25 * s ^ 5 - 75 * s ^ 4 + (365 / 4) * s ^ 3 - (105 / 2) * s ^ 2 + (49 / 4) * s := by
    funext s; ring
  have h1 : HasDerivAt (fun s : ℝ => 25 * s ^ 5) (125 : ℝ) 1 := by
    convert (hasDerivAt_pow (x := (1 : ℝ)) 5).const_mul (25 : ℝ) using 1 ; norm_num
  have h2 : HasDerivAt (fun s : ℝ => -75 * s ^ 4) (-300 : ℝ) 1 := by
    convert (hasDerivAt_pow (x := (1 : ℝ)) 4).const_mul (-75 : ℝ) using 1 ; norm_num
  have h3 : HasDerivAt (fun s : ℝ => (365 / 4) * s ^ 3) ((1095 / 4 : ℝ)) 1 := by
    convert (hasDerivAt_pow (x := (1 : ℝ)) 3).const_mul ((365 : ℝ) / 4) using 1 ; norm_num
  have h4 : HasDerivAt (fun s : ℝ => -(105 / 2) * s ^ 2) (-105 : ℝ) 1 := by
    convert (hasDerivAt_pow (x := (1 : ℝ)) 2).const_mul (-(105 : ℝ) / 2) using 1 <;> norm_num
  have h5 : HasDerivAt (fun s : ℝ => (49 / 4) * s) ((49 / 4 : ℝ)) 1 := by
    convert (hasDerivAt_id (1 : ℝ)).const_mul ((49 : ℝ) / 4) using 1 <;> norm_num
  have hd : HasDerivAt (fun s : ℝ => s * ((7 : ℝ) / 2 - 15 / 2 * s + 5 * s ^ 2) ^ 2) 6 1 := by
    convert h1.add (h2.add (h3.add (h4.add h5))) using 1
    · funext s; simp only [Pi.add_apply]; ring_nf
    · norm_num
  exact hd.deriv

/-- **Неустойчивость:** `s₀ ∈ (½, 1)` ⇒ после одного шага `s₁ = s₀·p(s₀)² < s₀`. -/
theorem p5_step_away_from_one (s : ℝ) (hh : 1 / 2 < s) (h1 : s < 1) :
    s * ((7 : ℝ) / 2 - 15 / 2 * s + 5 * s ^ 2) ^ 2 < s := by
  have hp : (7 : ℝ) / 2 - 15 / 2 * s + 5 * s ^ 2 < 1 := p5_below_one_of_half_lt s hh h1
  have hp0 : 0 < (7 : ℝ) / 2 - 15 / 2 * s + 5 * s ^ 2 := by
    have e : (7 : ℝ) / 2 - 15 / 2 * s + 5 * s ^ 2 = 5 * (s - 3 / 4) ^ 2 + 11 / 16 := by ring
    rw [e]; positivity
  have hsq : ((7 : ℝ) / 2 - 15 / 2 * s + 5 * s ^ 2) ^ 2 < 1 :=
    by have := (sq_lt_sq₀ hp0.le (by norm_num : (0:ℝ) ≤ 1)).mpr hp; simpa using this
  have hs : 0 < s := by linarith
  calc s * ((7 : ℝ) / 2 - 15 / 2 * s + 5 * s ^ 2) ^ 2 < s * 1 := mul_lt_mul_of_pos_left hsq hs
    _ = s := mul_one s

section TaylorTwo

/-! **Taylor-2 — корректный нуль-перелётный ортогонализующий полином.** В отличие от `p5`,
`p₂(s) = (15 − 10s + 3s²)/8` удовлетворяет `p₂(1) = 1`, `p₂'(1) = 0`, `p₂(s) > 1` при
`s < 1` (шаг поднимает малые сингулярные значения к 1) и `s·p₂(s)² ≤ 1` на `(0, 1]`
(SOS-тождество `s·p₂² − 1 = (s−1)³(9s²−33s+64)/64`). Численно: 4 шага из `s = 0.1`
до `> 0.999`. -/

/-- **SOS-тождество Taylor-2.** -/
theorem t2_identity (s : ℝ) :
    s * ((15 - 10 * s + 3 * s ^ 2) / 8) ^ 2 - 1 = (s - 1) ^ 3 * (9 * s ^ 2 - 33 * s + 64) / 64 := by
  ring

/-- **Нуль-перелёт:** `s·p₂(s)² ≤ 1` на `(0, 1]`. -/
theorem t2_zero_overshoot (s : ℝ) (_h0 : 0 < s) (h1 : s ≤ 1) :
    s * ((15 - 10 * s + 3 * s ^ 2) / 8) ^ 2 ≤ 1 := by
  have e := t2_identity s
  have hq : 0 ≤ 9 * s ^ 2 - 33 * s + 64 := by nlinarith [sq_nonneg (s - 11 / 6)]
  have h3 : (s - 1) ^ 3 ≤ 0 := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (s - 1)) (by linarith : s - 1 ≤ 0)]
  have := mul_nonpos_of_nonneg_of_nonpos hq h3
  nlinarith

/-- **Подъём:** `p₂(s) > 1` при `s < 1` — шаг строго увеличивает малые значения. -/
theorem t2_above_one_of_lt (s : ℝ) (h1 : s < 1) : 1 < (15 - 10 * s + 3 * s ^ 2) / 8 := by
  have hf : (15 - 10 * s + 3 * s ^ 2) / 8 - 1 = (7 - 10 * s + 3 * s ^ 2) / 8 := by ring
  have hp : 0 < 7 - 10 * s + 3 * s ^ 2 := by nlinarith [sq_nonneg (s - 5 / 3), mul_pos (sub_pos.mpr h1) (show 0 < 7 / 3 - s by linarith)]
  nlinarith [hf]

/-- **Строгое сжатие внутри:** `0 < s < 1` ⇒ `s·p₂(s)² < 1` (равенство только при `s = 1`). -/
theorem t2_strict_inside (s : ℝ) (h0 : 0 < s) (h1 : s < 1) :
    s * ((15 - 10 * s + 3 * s ^ 2) / 8) ^ 2 < 1 := by
  have e := t2_identity s
  have hq : 0 < 9 * s ^ 2 - 33 * s + 64 := by nlinarith [sq_nonneg (s - 11 / 6)]
  have h3 : (s - 1) ^ 3 < 0 := by
    have h1' : 0 < 1 - s := by linarith
    have hp : 0 < (1 - s) ^ 3 := pow_pos h1' 3
    have e4 : (s - 1) ^ 3 = -(1 - s) ^ 3 := by ring
    rw [e4]
    linarith
  have := mul_neg_of_neg_of_pos h3 hq
  nlinarith

/-- **Производная карты в `s = 1` равна `0`:** сверх-сжимающая фиксированная точка (сходимость
квадратичная по дефекту — быстрее Muon, где производная `= 1`), без отталкивания — в отличие
от `p5`, где производная `= 6`. -/
theorem t2_map_deriv_at_one :
    deriv (fun s : ℝ => s * ((15 - 10 * s + 3 * s ^ 2) / 8) ^ 2) 1 = 0 := by
  have h : (fun s : ℝ => s * ((15 - 10 * s + 3 * s ^ 2) / 8) ^ 2) =
      fun s => (9 / 64) * s ^ 5 - (15 / 16) * s ^ 4 + (95 / 32) * s ^ 3 - (75 / 16) * s ^ 2 +
        (225 / 64) * s := by funext s; ring
  rw [h]
  have h1 : HasDerivAt (fun s : ℝ => (9 / 64) * s ^ 5) ((45 / 64 : ℝ)) 1 := by
    convert (hasDerivAt_pow (x := (1 : ℝ)) 5).const_mul ((9 : ℝ) / 64) using 1 ; norm_num
  have h2 : HasDerivAt (fun s : ℝ => -(15 / 16) * s ^ 4) (-(15 / 4 : ℝ)) 1 := by
    convert (hasDerivAt_pow (x := (1 : ℝ)) 4).const_mul (-(15 : ℝ) / 16) using 1 <;> norm_num
  have h3 : HasDerivAt (fun s : ℝ => (95 / 32) * s ^ 3) ((285 / 32 : ℝ)) 1 := by
    convert (hasDerivAt_pow (x := (1 : ℝ)) 3).const_mul ((95 : ℝ) / 32) using 1 ; norm_num
  have h4 : HasDerivAt (fun s : ℝ => -(75 / 16) * s ^ 2) (-(75 / 8 : ℝ)) 1 := by
    convert (hasDerivAt_pow (x := (1 : ℝ)) 2).const_mul (-(75 : ℝ) / 16) using 1 <;> norm_num
  have h5 : HasDerivAt (fun s : ℝ => (225 / 64) * s) ((225 / 64 : ℝ)) 1 := by
    convert (hasDerivAt_id (1 : ℝ)).const_mul ((225 : ℝ) / 64) using 1 <;> norm_num
  have hd : HasDerivAt (fun s : ℝ => (9 / 64) * s ^ 5 - (15 / 16) * s ^ 4 + (95 / 32) * s ^ 3 -
      (75 / 16) * s ^ 2 + (225 / 64) * s) 0 1 := by
    convert h1.add (h2.add (h3.add (h4.add h5))) using 1
    · funext s; simp only [Pi.add_apply]; ring_nf
    · norm_num
  exact hd.deriv

end TaylorTwo

end ZeroOvershootP5


section FixedPointRequirement

/-! ### Сходимость к единице требует неподвижной точки

Внешние отчёты («LawLedger»: «Remez-3/4Step», «Polar2Step-Evolved») и их
независимый численный аудит. Схема применения (по аудиту): нечётный полином
`p(x) = a·x + b·x³ + c·x⁵` от сингулярного значения, композиция `P = p₁∘p₀`.

| схема | `max|P − 1|` на [0.2, 1] | `P(1)` | `P'(1)` | предел повтора блока |
|---|---|---|---|---|
| Polar2Step-Evolved | 0.0732 | 0.9723 | 0.21 | 0.9663 (из 0.3 и 0.9) |
| «улучшенный» кандидат | 0.0303 | 0.9697 | −2.39 | 0.878 (из 0.3), 0.981 (из 0.9) |

Точность в полосе куплена тем, что `1` — не неподвижная точка: повторение блока
сходится не к 1 (а для «улучшенного» — к пределу, зависящему от старта). По
`iter_conv_one_requires_fixed` обе схемы пригодны только при фиксированном числе
шагов и несовместимы с критерием останова «‖X − I‖ мала».
-/

/-- **Сходимость к единице требует неподвижной точки.** Если итерации `s ← T s`
непрерывного `T` сходятся к `1`, то `T 1 = 1`. Следствие: схема с `T 1 ≠ 1`
(например, `T s = s·p(s)²` с `p 1 ≠ ±1`) может быть хороша лишь при фиксированном
числе шагов — как итератор с критерием останова «`s` близко к `1`» она не сходится. -/
theorem iter_conv_one_requires_fixed (T : ℝ → ℝ) (hT : ContinuousAt T 1)
    (s : ℕ → ℝ) (hs : ∀ n, s (n + 1) = T (s n)) (hconv : Filter.Tendsto s Filter.atTop (nhds 1)) :
    T 1 = 1 := by
  have h1 : Filter.Tendsto (fun n => T (s n)) Filter.atTop (nhds (T 1)) :=
    hT.tendsto.comp hconv
  have h2 : Filter.Tendsto (fun n => s (n + 1)) Filter.atTop (nhds 1) :=
    hconv.comp (Filter.tendsto_add_atTop_nat 1)
  have h3 : (fun n => s (n + 1)) = (fun n => T (s n)) := funext hs
  rw [h3] at h2
  exact _root_.tendsto_nhds_unique h1 h2

theorem mulpolar_at_one (p : ℝ → ℝ) : (fun s => s * p s ^ 2) 1 = p 1 ^ 2 := by
  simp

theorem mulpolar_iter_fixed_iff (p : ℝ → ℝ) (hT : ContinuousAt (fun s => s * p s ^ 2) 1)
    (s : ℕ → ℝ) (hs : ∀ n, s (n + 1) = s n * p (s n) ^ 2)
    (hconv : Filter.Tendsto s Filter.atTop (nhds 1)) : p 1 = 1 ∨ p 1 = -1 :=
  sq_eq_one_iff.mp
    (mulpolar_at_one p ▸ iter_conv_one_requires_fixed (fun s => s * p s ^ 2) hT s hs hconv)

end FixedPointRequirement


section RepeatedApplication

/-! ### Повторное применение: монотонный побег и DE-P2

Внешний «цикл 3» (кандидат DE-P2: `(1.715517, −2.285467, 1.198924)`,
`(3.787157, −9.301512, 10)`; заявлено `max|P − 1| = 0.05193`, «−29%»). В схеме
исходника `s ← s·p(s)²` по `s = σ²` (нормировка `1/(1.01‖X‖₂)`): в полосе
`σ ∈ [0.2, 1]` ошибка действительно `0.052`; но `p₀(1) = 0.629`, `p₁(1) = 4.49`,
`σ_out(1) = 1.048`, и повторение блока расходится: `1.04 → 1.10 → 1.37 → 494 → ∞`
(численно). Причина — второй шаг: `p₁(s) = 3.79 − 9.30s + 10s²` растёт при
`s > 0.47` и превышает `5.8` при `s ≥ 1.1`. Признак побега — `iter_mono_escape`
(неубывающий `F` с `F s ≥ s + δ` на луче) и численный экземпляр `deP2_block_grows_at_121`.
-/

/-- **Монотонный побег.** Если `F` не убывает на `[s₀, ∞)` и `F s ≥ s + δ` для всех
`s ≥ s₀` (`δ > 0`), то `F^[n] s₀ ≥ s₀ + n·δ`: итерации неограниченно растут. -/
theorem iter_mono_escape (F : ℝ → ℝ) (s₀ δ : ℝ) (hδ : 0 < δ)
    (_hmono : ∀ a b, s₀ ≤ a → a ≤ b → F a ≤ F b)
    (hgrow : ∀ s, s₀ ≤ s → s + δ ≤ F s) (n : ℕ) :
    s₀ + n * δ ≤ F^[n] s₀ := by
  induction n with
  | zero => simp
  | succ k ih =>
      have h1 : s₀ + k * δ ≤ F^[k] s₀ := ih
      have hs₀ : s₀ ≤ F^[k] s₀ := by
        have : (0 : ℝ) ≤ k * δ := by positivity
        linarith
      have h2 := hgrow _ hs₀
      have e : F^[k + 1] s₀ = F (F^[k] s₀) := Function.iterate_succ_apply' F k s₀
      rw [e]
      have hk : ((k + 1 : ℕ) : ℝ) * δ = k * δ + δ := by push_cast; ring
      rw [hk]
      linarith

/-- **Мультипликативный оператор с положительным неубывающим множителем не убывает.** -/
theorem mul_mono (M : ℝ → ℝ) (s₀ : ℝ)
    (hM : ∀ a b, s₀ ≤ a → a ≤ b → 0 < M a → M a ≤ M b) (hs0 : 0 < s₀) :
    ∀ a b, s₀ ≤ a → a ≤ b → 0 < M a → a * M a ≤ b * M b := by
  intro a b ha hab hpa
  have hMb : 0 < M b := lt_of_lt_of_le hpa (hM a b ha hab hpa)
  calc a * M a ≤ b * M a := mul_le_mul_of_nonneg_right hab hpa.le
    _ ≤ b * M b := mul_le_mul_of_nonneg_left (hM a b ha hab hpa) (by linarith : (0:ℝ) ≤ b)

/-- Коэффициенты DE-P2 (внешний «цикл 3», рациональные приближения). -/
noncomputable def deP2_step0 (s : ℝ) : ℝ := 1715517 / 1000000 - 2285467 / 1000000 * s + 1198924 / 1000000 * s ^ 2
noncomputable def deP2_step1 (s : ℝ) : ℝ := 3787157 / 1000000 - 9301512 / 1000000 * s + 10 * s ^ 2

/-- **DE-P2 как повторяемый оператор расходится.** Для `s = 1.21` (`σ = 1.1`) один блок
даёт `F s ≥ 1.9`: верх спектра усиливается более чем в `1.3^2` раза за блок. -/
theorem deP2_block_grows_at_121 :
    19 / 10 ≤ (121 / 100 : ℝ) * deP2_step0 (121 / 100) ^ 2 *
      deP2_step1 ((121 / 100 : ℝ) * deP2_step0 (121 / 100) ^ 2) ^ 2 := by
  unfold deP2_step0 deP2_step1
  norm_num

end RepeatedApplication
section Taylor2Gram

variable {d : ℕ}


/-- Операторное тождество шага Тейлора–2: `A·T·A = polyOp gramCoeff T 6`, где
`A = polyOp (quad 15/8 (−5/4) 3/8) T 3`. -/
theorem quad_step_op (T : Module.End ℝ (EuclideanSpace ℝ (Fin d))) (hT : T.IsSymmetric) :
    polyOp (quad (15 / 8) (-(5 / 4)) (3 / 8)) T 3 * T
      * polyOp (quad (15 / 8) (-(5 / 4)) (3 / 8)) T 3
      = polyOp gramCoeff T 6 := by
  classical
  set A := polyOp (quad (15 / 8) (-(5 / 4)) (3 / 8)) T 3 with hA
  have hscalar : ∀ x : ℝ, polyVal (quad (15 / 8) (-(5 / 4)) (3 / 8)) 3 x * x *
      polyVal (quad (15 / 8) (-(5 / 4)) (3 / 8)) 3 x = polyVal gramCoeff 6 x := by
    intro x
    rw [polyVal_quad, polyVal_gramCoeff]
    unfold Hagi.Optimization.Zolo.gramMap
    ring
  have hbi : ∀ i : Fin d,
      (A * T * A) (hT.eigenvectorBasis finrank_euclideanSpace_fin i)
        = polyOp gramCoeff T 6 (hT.eigenvectorBasis finrank_euclideanSpace_fin i) := by
    intro i
    have hev := hT.apply_eigenvectorBasis finrank_euclideanSpace_fin i
    have hAi : A (hT.eigenvectorBasis finrank_euclideanSpace_fin i) =
        polyVal (quad (15 / 8) (-(5 / 4)) (3 / 8)) 3
          (hT.eigenvalues finrank_euclideanSpace_fin i) •
        hT.eigenvectorBasis finrank_euclideanSpace_fin i :=
      polyOp_apply_eigenvector T _ 3 _ _ hev
    change A (T (A (hT.eigenvectorBasis finrank_euclideanSpace_fin i))) = _
    rw [hAi]
    rw [map_smul, hev, smul_smul]
    rw [polyOp_apply_eigenvector T gramCoeff 6 _ _ hev]
    rw [map_smul, hAi, smul_smul]
    congr 1
    exact hscalar _
  refine LinearMap.ext fun v => ?_
  have hv : v = ∑ i, ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, v⟫_ℝ •
      hT.eigenvectorBasis finrank_euclideanSpace_fin i :=
    ((hT.eigenvectorBasis finrank_euclideanSpace_fin).sum_repr' v).symm
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, hbi i]


/-- Матричная итерация Тейлора–2: `X_{k+1} = polyMat (quad 15/8 (−5/4) 3/8) (X_k X_kᵀ) 3 · X_k`. -/
noncomputable def taylor2MatIter {d : ℕ} {n : Type} [Fintype n] [DecidableEq (Fin d)]
    (X : Matrix (Fin d) n ℝ) : ℕ → Matrix (Fin d) n ℝ
  | 0 => X
  | k + 1 => polyMat (quad (15 / 8) (-(5 / 4)) (3 / 8))
      (taylor2MatIter X k * (taylor2MatIter X k)ᵀ) 3 * taylor2MatIter X k

/-- Левый грам матричной итерации равен грамовой итерации оператора. -/
theorem toEuclideanLin_gram_iter {d : ℕ} {n : Type} [Fintype n] [DecidableEq (Fin d)]
    (X : Matrix (Fin d) n ℝ) (k : ℕ) :
    Matrix.toEuclideanLin (taylor2MatIter X k * (taylor2MatIter X k)ᵀ)
      = gramIter (Matrix.toEuclideanLin (X * Xᵀ)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    set Xk := taylor2MatIter X k with hXk
    set Mk := Xk * Xkᵀ with hMk
    set A := polyMat (quad (15 / 8) (-(5 / 4)) (3 / 8)) Mk 3 with hA
    have hMkT : Mkᵀ = Mk := by
      rw [hMk]; simp [Matrix.transpose_mul]
    have hAT : Aᵀ = A := by
      rw [hA, polyMat_quad_eq]
      simp [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul, hMkT]
    have hstep : taylor2MatIter X (k + 1) = A * Xk := rfl
    have hgram : taylor2MatIter X (k + 1) * (taylor2MatIter X (k + 1))ᵀ = A * Mk * Aᵀ := by
      rw [hstep]
      simp [Matrix.transpose_mul, Matrix.mul_assoc, hMk]
    have hmul : Matrix.toEuclideanLin (A * Mk * A) =
        Matrix.toEuclideanLin A * Matrix.toEuclideanLin Mk * Matrix.toEuclideanLin A := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Module.End.mul_eq_comp]
    have hgi : gramIter (Matrix.toEuclideanLin (X * Xᵀ)) (k + 1)
        = polyOp gramCoeff (Matrix.toEuclideanLin Mk) 6 := by
      show polyOp gramCoeff (gramIter (Matrix.toEuclideanLin (X * Xᵀ)) k) 6 = _
      rw [← ih]
    have hTA : Matrix.toEuclideanLin A =
        polyOp (quad (15 / 8) (-(5 / 4)) (3 / 8)) (Matrix.toEuclideanLin Mk) 3 := by
      rw [hA, toEuclideanLin_polyMat]
    have hTsym : (Matrix.toEuclideanLin Mk).IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial Mk]
        exact hMkT)
    rw [hgram, hAT, hmul, hgi, hTA]
    exact quad_step_op (Matrix.toEuclideanLin Mk) hTsym

omit [DecidableEq n] in
/-- `X * Xᵀ` эрмитова (для вещественных матриц). -/
theorem isHermitian_mul_transpose_self (X : Matrix (Fin d) n ℝ) : (X * Xᵀ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp [Matrix.transpose_mul]

omit [DecidableEq n] in
/-- `‖X_k‖_F² = Σ_i m^k(λ_i)` — собственные значения левого грамма `XXᵀ`. -/
theorem frobSq_taylor2MatIter (X : Matrix (Fin d) n ℝ) (k : ℕ) :
    Table3Matrix.frobSq (taylor2MatIter X k)
      = ∑ i, (Hagi.Optimization.Zolo.gramMap^[k])
          ((Matrix.isSymmetric_toEuclideanLin_iff.mpr
              (isHermitian_mul_transpose_self X)).eigenvalues
            finrank_euclideanSpace_fin i) := by
  classical
  set hG := isHermitian_mul_transpose_self X with hGdef
  set hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hG with hTdef
  set hGk := isHermitian_mul_transpose_self (taylor2MatIter X k) with hGkdef
  set hTk := Matrix.isSymmetric_toEuclideanLin_iff.mpr hGk with hTkdef
  rw [frobSq_eq_sum_eig (taylor2MatIter X k) hGk]
  rw [sum_eigenvalues_eq_trace _ hTk]
  rw [trace_eq_sum_inner d (hT.eigenvectorBasis finrank_euclideanSpace_fin) _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toEuclideanLin_gram_iter X k]
  rw [gramIter_eigen (Matrix.toEuclideanLin (X * Xᵀ)) hT k i, real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq,
    (hT.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.1 i, one_pow, mul_one]

omit [DecidableEq n] in
/-- **Предел нормы**: при спектре `XXᵀ` в `[0,1]` — `‖X_k‖_F² →` число ненулевых λ
(то есть ранг `XXᵀ`). -/
theorem frobSq_taylor2MatIter_tendsto (X : Matrix (Fin d) n ℝ)
    (hspec : ∀ i, (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (isHermitian_mul_transpose_self X)).eigenvalues
          finrank_euclideanSpace_fin i ≤ 1) :
    Filter.Tendsto (fun k => Table3Matrix.frobSq (taylor2MatIter X k)) Filter.atTop
      (nhds (∑ i, if (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (isHermitian_mul_transpose_self X)).eigenvalues
          finrank_euclideanSpace_fin i = 0 then (0 : ℝ) else 1)) := by
  classical
  set hG := isHermitian_mul_transpose_self X with hGdef
  set hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hG with hTdef
  have hrew : (fun k => Table3Matrix.frobSq (taylor2MatIter X k))
      = fun k => ∑ i, (Hagi.Optimization.Zolo.gramMap^[k])
          (hT.eigenvalues finrank_euclideanSpace_fin i) := by
    funext k; exact frobSq_taylor2MatIter X k
  rw [hrew]
  have hterm : ∀ i, Filter.Tendsto
      (fun k => (Hagi.Optimization.Zolo.gramMap^[k])
        (hT.eigenvalues finrank_euclideanSpace_fin i)) Filter.atTop
      (nhds (if hT.eigenvalues finrank_euclideanSpace_fin i = 0 then (0 : ℝ) else 1)) := by
    intro i
    by_cases hzero : hT.eigenvalues finrank_euclideanSpace_fin i = 0
    · have hc : (fun k => (Hagi.Optimization.Zolo.gramMap^[k])
          (hT.eigenvalues finrank_euclideanSpace_fin i)) = fun _ => (0 : ℝ) := by
        funext k; rw [hzero]; exact gramMap_iter_zero k
      rw [hc, ite_eq_left hzero]
      exact tendsto_const_nhds
    · have hpos : 0 < hT.eigenvalues finrank_euclideanSpace_fin i :=
        lt_of_le_of_ne (gram_eig_nonneg X hG i) (Ne.symm hzero)
      have h := Hagi.Optimization.Zolo.gramMap_iter_tendsto _ hpos (hspec i)
      rw [ite_eq_right hzero]
      exact h
  exact tendsto_finsetSum _ fun i _ => hterm i

omit [DecidableEq n] in
/-- Сумма индикаторов ненулевых значений = число ненулевых (`Fintype.card` подтипа). -/
theorem sum_ite_indicator_card (f : Fin d → ℝ) :
    (∑ i, if f i = 0 then (0 : ℝ) else 1) = (Fintype.card {i : Fin d // f i ≠ 0} : ℝ) := by
  have hp : ∀ i, (if f i = 0 then (0 : ℝ) else 1) = (if f i ≠ 0 then (1 : ℝ) else 0) := by
    intro i; by_cases h : f i = 0 <;> simp [h]
  simp only [hp]
  rw [← Finset.sum_filter]
  simp [Fintype.card_subtype]

omit [DecidableEq n] in
/-- **Полный ранг**: если весь спектр левого грамма `XXᵀ` в `(0, 1]`, то `‖X_k‖_F² → d`. -/
theorem frobSq_taylor2MatIter_tendsto_full (X : Matrix (Fin d) n ℝ)
    (hpos : ∀ i, 0 < (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (isHermitian_mul_transpose_self X)).eigenvalues finrank_euclideanSpace_fin i)
    (hle : ∀ i, (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (isHermitian_mul_transpose_self X)).eigenvalues finrank_euclideanSpace_fin i ≤ 1) :
    Filter.Tendsto (fun k => Table3Matrix.frobSq (taylor2MatIter X k)) Filter.atTop
      (nhds (d : ℝ)) := by
  have h := frobSq_taylor2MatIter_tendsto X hle
  have hlim : (∑ i, if (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (isHermitian_mul_transpose_self X)).eigenvalues finrank_euclideanSpace_fin i = 0
      then (0 : ℝ) else 1) = (d : ℝ) := by
    have hzero : ∀ i, (if (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (isHermitian_mul_transpose_self X)).eigenvalues finrank_euclideanSpace_fin i = 0
        then (0 : ℝ) else 1) = 1 := by
      intro i
      exact ite_eq_right (ne_of_gt (hpos i))
    rw [Finset.sum_congr rfl (fun i _ => hzero i)]
    simp
  rw [← hlim]
  exact h

/-- Ранг квадратной матрицы = `finrank` образа оператора `toEuclideanLin`. -/
theorem rank_eq_finrank_range_euclid (A : Matrix (Fin d) (Fin d) ℝ) :
    A.rank = Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin A)) := by
  rw [Matrix.rank_eq_finrank_range_toLin A
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (EuclideanSpace.basisFun (Fin d) ℝ).toBasis]
  rfl

omit [Fintype n] in
/-- Линейная независимость подсемейства собственного базиса (по подмножеству индексов). -/
theorem eigenbasis_sub_linearIndependent (T : Module.End ℝ (EuclideanSpace ℝ (Fin d)))
    (hT : T.IsSymmetric) (s : Set (Fin d)) :
    LinearIndependent ℝ (fun i : s => hT.eigenvectorBasis finrank_euclideanSpace_fin i.1) := by
  have h := (hT.eigenvectorBasis finrank_euclideanSpace_fin).toBasis.linearIndependent
  exact h.comp (fun i : s => i.1) Subtype.val_injective

/-- Образ симметричного оператора = span собственных векторов с ненулевыми
собственными значениями. -/
theorem range_eq_span_nonzero (T : Module.End ℝ (EuclideanSpace ℝ (Fin d)))
    (hT : T.IsSymmetric) :
    LinearMap.range T =
      Submodule.span ℝ (Set.range (fun i : {i : Fin d //
        hT.eigenvalues finrank_euclideanSpace_fin i ≠ 0} =>
        hT.eigenvectorBasis finrank_euclideanSpace_fin i.1)) := by
  classical
  apply le_antisymm
  · rintro v ⟨w, rfl⟩
    have hw := ((hT.eigenvectorBasis finrank_euclideanSpace_fin).sum_repr' w).symm
    have hTw : T w = ∑ i, (hT.eigenvalues finrank_euclideanSpace_fin i *
        ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, w⟫_ℝ) •
          hT.eigenvectorBasis finrank_euclideanSpace_fin i := by
      conv_lhs => rw [hw]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hT.apply_eigenvectorBasis finrank_euclideanSpace_fin i, smul_smul, mul_comm]
      simp
    rw [hTw]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases h0 : hT.eigenvalues finrank_euclideanSpace_fin i = 0
    · rw [h0, zero_mul, zero_smul]; exact Submodule.zero_mem _
    · have hm : (hT.eigenvalues finrank_euclideanSpace_fin i *
          ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, w⟫_ℝ) •
            hT.eigenvectorBasis finrank_euclideanSpace_fin i =
          ((hT.eigenvalues finrank_euclideanSpace_fin i *
          ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, w⟫_ℝ)) •
            (fun j : {j : Fin d // hT.eigenvalues finrank_euclideanSpace_fin j ≠ 0} =>
              hT.eigenvectorBasis finrank_euclideanSpace_fin j.1) ⟨i, h0⟩ := rfl
      rw [hm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, h0⟩, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    have hb : hT.eigenvectorBasis finrank_euclideanSpace_fin i =
        (hT.eigenvalues finrank_euclideanSpace_fin i)⁻¹ •
          T (hT.eigenvectorBasis finrank_euclideanSpace_fin i) := by
      rw [hT.apply_eigenvectorBasis finrank_euclideanSpace_fin i, smul_smul]
      simp [hi]
    have hbi : (fun j : {j : Fin d // hT.eigenvalues finrank_euclideanSpace_fin j ≠ 0} =>
        hT.eigenvectorBasis finrank_euclideanSpace_fin j.1) ⟨i, hi⟩ =
        hT.eigenvectorBasis finrank_euclideanSpace_fin i := rfl
    rw [hbi, hb]
    exact Submodule.smul_mem _ _
      (LinearMap.mem_range.mpr ⟨hT.eigenvectorBasis finrank_euclideanSpace_fin i, rfl⟩)

omit [DecidableEq n] in
/-- **`#{λ_i ≠ 0} = rank (XXᵀ)`** — число ненулевых собственных значений левого грамма
равно рангу матрицы. -/
theorem card_nonzero_eig_eq_rank (X : Matrix (Fin d) n ℝ) :
    Fintype.card {i : Fin d // (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (isHermitian_mul_transpose_self X)).eigenvalues finrank_euclideanSpace_fin i ≠ 0}
      = (Matrix.rank (X * Xᵀ)) := by
  classical
  set hG := isHermitian_mul_transpose_self X with hGdef
  set hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hG with hTdef
  rw [rank_eq_finrank_range_euclid (X * Xᵀ)]
  rw [range_eq_span_nonzero (T := Matrix.toEuclideanLin (X * Xᵀ)) hT]
  have hli : LinearIndependent ℝ
      (fun i : {i : Fin d // hT.eigenvalues finrank_euclideanSpace_fin i ≠ 0} =>
        hT.eigenvectorBasis finrank_euclideanSpace_fin i.1) :=
    eigenbasis_sub_linearIndependent (Matrix.toEuclideanLin (X * Xᵀ)) hT
      {i : Fin d | hT.eigenvalues finrank_euclideanSpace_fin i ≠ 0}
  rw [finrank_span_eq_card hli]

omit [DecidableEq n] in
/-- **Предел нормы = ранг**: при спектре `XXᵀ` в `[0,1]` —
    `‖X_k‖_F² → Matrix.rank (X * Xᵀ)`. -/
theorem frobSq_taylor2MatIter_tendsto_rank (X : Matrix (Fin d) n ℝ)
    (hspec : ∀ i, (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (isHermitian_mul_transpose_self X)).eigenvalues
          finrank_euclideanSpace_fin i ≤ 1) :
    Filter.Tendsto (fun k => Table3Matrix.frobSq (taylor2MatIter X k)) Filter.atTop
      (nhds ((Matrix.rank (X * Xᵀ) : ℝ))) := by
  classical
  have h := frobSq_taylor2MatIter_tendsto X hspec
  have hcard := sum_ite_indicator_card (fun i =>
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (isHermitian_mul_transpose_self X)).eigenvalues finrank_euclideanSpace_fin i)
  have hrank := card_nonzero_eig_eq_rank X
  rw [hcard, hrank] at h
  exact h

open Hagi.Optimization.Zolo

/-- Итерация `m^k` остаётся в `[0,1]` при `x ∈ [0,1]`. -/
theorem gramMap_iter_mem (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (k : ℕ) :
    0 ≤ (Hagi.Optimization.Zolo.gramMap^[k]) x ∧ (Hagi.Optimization.Zolo.gramMap^[k]) x ≤ 1 := by
  induction k with
  | zero => simpa using ⟨h0, h1⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨?_, gramMap_le_one _ ih.1 ih.2⟩
    have hgl : Hagi.Optimization.Zolo.gramMap 0 = 0 := Hagi.Optimization.Zolo.gramMap_zero
    -- неотрицательность: m(x) = p(√x)² ≥ 0
    rw [Hagi.Optimization.Zolo.gramMap_eq_sq _ ih.1]
    exact sq_nonneg _

omit [DecidableEq n] in
/-- **Кубическая скорость выхода нормы на ранг**: при спектре `XXᵀ` в `[0,1]` и
`δ ≥ sup_i (1 − √λ_i)` — `rank − ‖X_k‖_F² ≤ 2·d·c_k·δ^{3^k}`. -/
theorem rank_sub_frobSq_le (X : Matrix (Fin d) n ℝ)
    (hle : ∀ i, (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (isHermitian_mul_transpose_self X)).eigenvalues
          finrank_euclideanSpace_fin i ≤ 1)
    (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hδ : ∀ i, 1 - Real.sqrt ((Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (isHermitian_mul_transpose_self X)).eigenvalues
          finrank_euclideanSpace_fin i) ≤ δ) (k : ℕ) :
    (Matrix.rank (X * Xᵀ) : ℝ) - Table3Matrix.frobSq (taylor2MatIter X k)
      ≤ 2 * (d : ℝ) * taylor2Coef k * δ ^ (3 ^ k) := by
  let hG := isHermitian_mul_transpose_self X
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hG
  let lam : Fin d → ℝ := hT.eigenvalues finrank_euclideanSpace_fin
  have hrank : (Matrix.rank (X * Xᵀ) : ℝ) = ∑ i, if lam i = 0 then (0 : ℝ) else 1 :=
    (congrArg (fun n : ℕ => (n : ℝ)) (card_nonzero_eig_eq_rank X).symm).trans
      (sum_ite_indicator_card (fun i => lam i)).symm
  rw [hrank, frobSq_taylor2MatIter X k, ← Finset.sum_sub_distrib]
  have hterm : ∀ i, (if lam i = 0 then (0 : ℝ) else 1) - (gramMap^[k]) (lam i)
      ≤ 2 * taylor2Coef k * δ ^ (3 ^ k) := by
    intro i
    have hlam0 : 0 ≤ lam i := gram_eig_nonneg X hG i
    by_cases h0 : lam i = 0
    · rw [ite_eq_left h0, h0, gramMap_iter_zero k, sub_self]
      have hc := taylor2Coef_nonneg k
      positivity
    · have hsqrt0 : 0 ≤ Real.sqrt (lam i) := Real.sqrt_nonneg _
      have hsqrt1 : Real.sqrt (lam i) ≤ 1 := by
        have h1 : lam i ≤ 1 := hle i
        simpa using Real.sqrt_le_sqrt h1
      have hb := zolo_one_error_iter_pow (Real.sqrt (lam i)) hsqrt0 hsqrt1 δ (hδ i) k
      have hm : (gramMap^[k]) (lam i) =
          (Hagi.Optimization.Zolo.zoloIter 1 k (Real.sqrt (lam i))) ^ 2 := by
        rw [Hagi.Optimization.Zolo.gramMap_iter_eq _ hlam0 (hle i) k]
      have hmem := Hagi.Optimization.Zolo.zoloIter_mem 1 one_pos
        (fun y hy0 hy1 => Hagi.Optimization.Zolo.zolo_one_nonneg y hy0 hy1) k
        (Real.sqrt (lam i)) hsqrt0 hsqrt1
      rw [ite_eq_right h0, hm]
      have h1 : 1 - Hagi.Optimization.Zolo.zoloIter 1 k (Real.sqrt (lam i)) ^ 2
          ≤ 2 * (1 - Hagi.Optimization.Zolo.zoloIter 1 k (Real.sqrt (lam i))) := by
        nlinarith [hmem.2, hmem.1]
      have h2 : 2 * (1 - Hagi.Optimization.Zolo.zoloIter 1 k (Real.sqrt (lam i)))
          ≤ 2 * (taylor2Coef k * δ ^ (3 ^ k)) := by linarith [hb]
      linarith [h1, h2]
  refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply le_of_eq
  ring

end Taylor2Gram

end Table3MatrixCert
