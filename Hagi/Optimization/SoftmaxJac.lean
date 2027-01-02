import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Hermitian
import Hagi.Information.SoftmaxLipschitz
import Hagi.Optimization.PolyOpSpectral

/-!
# SoftmaxJac — якобиан softmax: матрица `diag p − p pᵀ`, квадратичная форма и норма

Якобиан softmax в точке `p = softDef z` — симметричная матрица `J = diag p − p pᵀ`.
Её квадратичная форма равна дисперсии `Var_p(x)`, а по `var_le_half_norm_sq` она
`≤ ½‖x‖²`. Через собственный базис симметричного оператора: `λ_i = Var_p(b_i) ∈ [0, ½]`,
`λ_i² ≤ ¼`, откуда `‖J x‖² = Σ λ_i²⟪b_i, x⟫² ≤ ¼‖x‖²`. Это ядро ℓ₂-константы
Лидшица softmax (`‖softmax a − softmax b‖₂ ≤ ½‖a − b‖₂`).
-/

open Hagi.Prelude
open scoped InnerProductSpace

namespace Hagi.Optimization.SoftmaxJac

open Hagi.Information.SoftmaxLipschitz

variable {d : ℕ}

/-- Якобиан softmax как матрица: `diag p − p pᵀ`. -/
noncomputable def softJac (p : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal p - Matrix.vecMulVec p p

theorem softJac_isHermitian (p : Fin d → ℝ) : (softJac p).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  unfold softJac
  rw [Matrix.transpose_sub, Matrix.diagonal_transpose, Matrix.transpose_vecMulVec]

/-- Квадратичная форма якобиана: `⟪J x, x⟫ = Var_p(x)`. -/
theorem inner_softJac (p : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪Matrix.toEuclideanLin (softJac p) x, x⟫_ℝ
      = (∑ i, p i * (WithLp.ofLp x i) ^ 2)
        - (∑ i, p i * WithLp.ofLp x i) ^ 2 := by
  classical
  have hcoord : ∀ v w : EuclideanSpace ℝ (Fin d),
      ⟪v, w⟫_ℝ = ∑ k, WithLp.ofLp v k * WithLp.ofLp w k := by
    intro v w
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hT : ∀ k, WithLp.ofLp (Matrix.toEuclideanLin (softJac p) x) k =
      ∑ l, (softJac p) k l * WithLp.ofLp x l := by
    intro k
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec, dotProduct]
  rw [hcoord]
  simp only [hT]
  have hexp : ∀ k l, (softJac p) k l = (if k = l then p k else 0) - p k * p l := by
    intro k l; simp [softJac, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec]
  have hsummand : ∀ k, (∑ l, softJac p k l * WithLp.ofLp x l) * WithLp.ofLp x k
      = p k * (WithLp.ofLp x k) ^ 2
        - (p k * WithLp.ofLp x k) * (∑ l, p l * WithLp.ofLp x l) := by
    intro k
    have h1 : ∑ l, softJac p k l * WithLp.ofLp x l
        = p k * WithLp.ofLp x k - p k * (∑ l, p l * WithLp.ofLp x l) := by
      have hexp' : ∀ l, softJac p k l * WithLp.ofLp x l
          = (if k = l then p k else 0) * WithLp.ofLp x l
            - p k * p l * WithLp.ofLp x l := by
        intro l; rw [hexp k l]; ring
      simp only [hexp']
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_eq_single k]
        · simp
        · intro l _ hlk; simp [Ne.symm hlk]
        · intro h; exact absurd (Finset.mem_univ k) h
      · exact Finset.sum_congr rfl fun l _ => by ring
    rw [h1]; ring
  calc ∑ k, (∑ l, softJac p k l * WithLp.ofLp x l) * WithLp.ofLp x k
      = ∑ k, (p k * (WithLp.ofLp x k) ^ 2
          - (p k * WithLp.ofLp x k) * (∑ l, p l * WithLp.ofLp x l)) :=
        Finset.sum_congr rfl fun k _ => hsummand k
    _ = ∑ k, p k * (WithLp.ofLp x k) ^ 2
          - ∑ k, (p k * WithLp.ofLp x k) * (∑ l, p l * WithLp.ofLp x l) :=
        by rw [Finset.sum_sub_distrib]
    _ = ∑ k, p k * (WithLp.ofLp x k) ^ 2
          - (∑ k, p k * WithLp.ofLp x k) * (∑ l, p l * WithLp.ofLp x l) := by
        rw [Finset.sum_mul]
    _ = (∑ k, p k * (WithLp.ofLp x k) ^ 2)
          - (∑ k, p k * WithLp.ofLp x k) ^ 2 := by
        rw [sq]
/-- Норма якобиана: `‖J x‖² ≤ ¼‖x‖²` (через собственный базис симметричного оператора:
`λ_i = Var_p(b_i) ∈ [0, ½]`). -/
theorem softJac_norm_sq_le (p : Fin d → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hpsum : ∑ i, p i = 1) (x : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin (softJac p) x‖ ^ 2 ≤ (1 / 4) * ‖x‖ ^ 2 := by
  classical
  set T := Matrix.toEuclideanLin (softJac p) with hTdef
  have hH : (softJac p).IsHermitian := softJac_isHermitian p
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  set b := hT.eigenvectorBasis finrank_euclideanSpace_fin with hb
  set lam := hT.eigenvalues finrank_euclideanSpace_fin with hlam
  -- λ_i = Var_p(b_i) ∈ [0, 1/2]
  have hlam_bd : ∀ i, 0 ≤ lam i ∧ lam i ≤ 1 / 2 := by
    intro i
    have hinner : ⟪T (b i), b i⟫_ℝ = lam i := by
      rw [hb, hlam]
      rw [hT.apply_eigenvectorBasis finrank_euclideanSpace_fin i, real_inner_smul_left,
        real_inner_self_eq_norm_sq,
        (hT.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.1 i, one_pow, mul_one]
      simp
    rw [← hinner, hTdef, inner_softJac]
    -- норма b i = 1
    have hbn : ‖b i‖ = 1 := by
      rw [hb]
      have horth := (hT.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.1 i
      simp [horth]
    have hnorm_sq : ∑ k, (WithLp.ofLp (b i) k) ^ 2 = 1 := by
      have h1 : ‖b i‖ ^ 2 = ∑ k, (WithLp.ofLp (b i) k) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
      rw [← h1, hbn, one_pow]
    have hvar := Hagi.Information.SoftmaxLipschitz.var_le_half_norm_sq p
      (fun k => WithLp.ofLp (b i) k) hp0 hpsum
    constructor
    · set c := ∑ k, p k * WithLp.ofLp (b i) k with hc
      have hid : (∑ k, p k * (WithLp.ofLp (b i) k) ^ 2) - c ^ 2
          = ∑ k, p k * (WithLp.ofLp (b i) k - c) ^ 2 := by
        have : ∀ k, p k * (WithLp.ofLp (b i) k - c) ^ 2
            = p k * (WithLp.ofLp (b i) k) ^ 2 - 2 * c * (p k * WithLp.ofLp (b i) k)
              + c ^ 2 * p k := by intro k; ring
        simp only [this]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hc, hpsum, mul_one]
        ring
      have : 0 ≤ ∑ k, p k * (WithLp.ofLp (b i) k - c) ^ 2 :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hp0 k) (sq_nonneg _)
      linarith [hid.symm ▸ this]
    · rw [hnorm_sq, mul_one] at hvar
      linarith [hvar]
  -- цепочка нормы
  have hnorm_eq : ‖T x‖ ^ 2
      = ∑ i, (lam i * ⟪b i, x⟫_ℝ) ^ 2 := by
    set c : ℕ → ℝ := fun k => if k = 1 then 1 else 0 with hc
    have hpoly : PolyOpSpectral.polyOp c T 2 = T := by
      rw [PolyOpSpectral.polyOp]
      simp [hc]
    have h := PolyOpSpectral.polyOp_norm_sq T hT c 2 x
    rw [hpoly] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hval : PolyOpSpectral.polyVal c 2
        (hT.eigenvalues finrank_euclideanSpace_fin i) = lam i := by
      rw [← hlam, PolyOpSpectral.polyVal]
      simp [hc]
    rw [hval, ← hb]
  rw [hnorm_eq]
  have hx : ‖x‖ ^ 2 = ∑ i, ⟪b i, x⟫_ℝ ^ 2 := by
    rw [hb]
    have := (hT.eigenvectorBasis finrank_euclideanSpace_fin).sum_sq_norm_inner_right x
    simpa [sq, mul_comm] using this.symm
  rw [hx, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hbd := hlam_bd i
  have hsq : (lam i) ^ 2 ≤ 1 / 4 := by nlinarith [hbd.1, hbd.2]
  calc (lam i * ⟪b i, x⟫_ℝ) ^ 2 = (lam i) ^ 2 * ⟪b i, x⟫_ℝ ^ 2 := by ring
    _ ≤ (1 / 4) * ⟪b i, x⟫_ℝ ^ 2 := by
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)


/-- Сдвиг аргумента: `shift z dd τ = z + τ·dd`. -/
def shift (z dd : Fin d → ℝ) (τ : ℝ) : Fin d → ℝ := fun j => z j + τ * dd j

/-- Производная нормирующей суммы `Z(τ) = Σ_j exp(z_j + τ dd_j)`. -/
theorem hasDerivAt_expSum (z dd : Fin d → ℝ) (τ : ℝ) :
    HasDerivAt (fun s => ∑ j, Real.exp (z j + s * dd j))
      (∑ j, dd j * Real.exp (z j + τ * dd j)) τ := by
  refine HasDerivAt.fun_sum (u := Finset.univ) fun j _ => ?_
  have hlin := by
    have h1 : HasDerivAt (fun s : ℝ => s * dd j) (dd j) τ := by
      simpa using (hasDerivAt_id τ).mul_const (dd j)
    exact h1.const_add (z j)
  have h := (Real.hasDerivAt_exp (z j + τ * dd j)).comp τ hlin
  exact h.congr_deriv (by ring)

/-- Производная координаты softmax вдоль направления:
`p_i·(dd_i − Σ p_j dd_j)`. -/
theorem hasDerivAt_softDef_coord (z dd : Fin d → ℝ) (τ : ℝ) (i : Fin d) :
    HasDerivAt (fun s => softDef (shift z dd s) i)
      (softDef (shift z dd τ) i * (dd i - ∑ j, softDef (shift z dd τ) j * dd j)) τ := by
  have hZ := hasDerivAt_expSum z dd τ
  have _ : Nonempty (Fin d) := ⟨i⟩
  have hE := by
    have hlin := by
      have h1 : HasDerivAt (fun s : ℝ => s * dd i) (dd i) τ := by
        simpa using (hasDerivAt_id τ).mul_const (dd i)
      exact h1.const_add (z i)
    have h := (Real.hasDerivAt_exp (z i + τ * dd i)).comp τ hlin
    exact h.congr_deriv (by
      ring : Real.exp (z i + τ * dd i) * dd i = dd i * Real.exp (z i + τ * dd i))
  have hZ0 : (∑ j, Real.exp (z j + τ * dd j)) ≠ 0 := by
    exact ne_of_gt (Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty)
  have hq := hE.div hZ (by simpa using hZ0)
  -- функциональная часть
  have hfun : (fun s => softDef (shift z dd s) i)
      = fun s => Real.exp (z i + s * dd i) / ∑ j, Real.exp (z j + s * dd j) := by
    funext s
    simp [softDef, shift]
  rw [hfun]
  convert hq using 1
  · -- равенство функций
    funext s
    rfl
  · -- равенство производных
    have hpi : softDef (shift z dd τ) i
        = Real.exp (z i + τ * dd i) / (∑ j, Real.exp (z j + τ * dd j)) := by
      simp [softDef, shift]
    have hsum : (∑ j, softDef (shift z dd τ) j * dd j)
        = (∑ j, dd j * Real.exp (z j + τ * dd j)) / (∑ j, Real.exp (z j + τ * dd j)) := by
      simp only [softDef, shift]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hpi, hsum]
    simp only [Function.comp_apply]
    field_simp [hZ0]


end Hagi.Optimization.SoftmaxJac
