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


/-- Билинейная форма якобиана: `⟪J v, w⟫ = Σ p v w − (Σ p v)(Σ p w)`. -/
theorem inner_softJac_apply (p : Fin d → ℝ) (v w : EuclideanSpace ℝ (Fin d)) :
    ⟪Matrix.toEuclideanLin (softJac p) v, w⟫_ℝ
      = (∑ i, p i * WithLp.ofLp v i * WithLp.ofLp w i)
        - (∑ i, p i * WithLp.ofLp v i) * (∑ i, p i * WithLp.ofLp w i) := by
  classical
  have hcoord : ∀ u w' : EuclideanSpace ℝ (Fin d),
      ⟪u, w'⟫_ℝ = ∑ k, WithLp.ofLp u k * WithLp.ofLp w' k := by
    intro u w'
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hT : ∀ k, WithLp.ofLp (Matrix.toEuclideanLin (softJac p) v) k =
      ∑ l, (softJac p) k l * WithLp.ofLp v l := by
    intro k
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec, dotProduct]
  have hrow : ∀ k, (∑ l, (softJac p) k l * WithLp.ofLp v l)
      = p k * WithLp.ofLp v k - p k * (∑ l, p l * WithLp.ofLp v l) := by
    intro k
    have hexp : ∀ l, (softJac p) k l = (if k = l then p k else 0) - p k * p l := by
      intro l; simp [softJac, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec]
    have hexp' : ∀ l, (softJac p) k l * WithLp.ofLp v l
        = (if k = l then p k else 0) * WithLp.ofLp v l - p k * p l * WithLp.ofLp v l := by
      intro l; rw [hexp l]; ring
    simp only [hexp']
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk; simp [Ne.symm hlk]
      · intro h; exact absurd (Finset.mem_univ k) h
    · exact Finset.sum_congr rfl fun l _ => by ring
  rw [hcoord]
  simp only [hT, hrow]
  set c := ∑ l, p l * WithLp.ofLp v l with hc
  have h1 : ∀ k, (p k * WithLp.ofLp v k - p k * c) * WithLp.ofLp w k
      = p k * WithLp.ofLp v k * WithLp.ofLp w k
        - p k * WithLp.ofLp w k * c := by intro k; ring
  simp only [h1]
  rw [Finset.sum_sub_distrib]
  have hsw : ∑ x, p x * WithLp.ofLp w x * c = c * ∑ x, p x * WithLp.ofLp w x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsw]


/-- Вложение функций `Fin d → ℝ` в `EuclideanSpace ℝ (Fin d)` (ℓ₂-норма). -/
noncomputable def toVec (a : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 a

@[simp] theorem ofLp_toVec (a : Fin d → ℝ) :
    WithLp.ofLp (toVec a) = a := rfl

/-- Квадрат нормы `toVec` — сумма квадратов координат. -/
theorem norm_toVec_sq (a : Fin d → ℝ) :
    ‖toVec a‖ ^ 2 = ∑ i, a i ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [toVec]


/-- **ℓ₂-Липшиц softmax с константой ½**: `‖softmax b − softmax a‖₂ ≤ ½‖b − a‖₂`.
Доказательство: скалярный MVT по отрезку `τ ↦ ⟪Φ(τ), ŵ⟫` (шаг 4). -/
theorem softDef_lipschitz (a b : Fin d → ℝ) :
    ‖toVec (fun i => softDef b i - softDef a i)‖
      ≤ (1 / 2) * ‖toVec (fun i => b i - a i)‖ := by
  classical
  set dd : Fin d → ℝ := fun i => b i - a i with hdd
  set Δ : Fin d → ℝ := fun i => softDef b i - softDef a i with hD
  by_cases hne : (Finset.univ : Finset (Fin d)).Nonempty
  · obtain ⟨i0, -⟩ := hne
    have _ : Nonempty (Fin d) := ⟨i0⟩
    by_cases hN0 : ∑ i, Δ i ^ 2 = 0
    · -- Δ ≡ 0
      have hnorm0 : ‖toVec Δ‖ = 0 := by
        have h := norm_toVec_sq Δ
        rw [hN0] at h
        nlinarith [norm_nonneg (toVec Δ)]
      rw [hnorm0]
      exact mul_nonneg (by norm_num) (norm_nonneg _)
    · -- основной случай
      have hnorm_pos : 0 < ‖toVec Δ‖ := by
        have h := norm_toVec_sq Δ
        have hne2 : ‖toVec Δ‖ ^ 2 ≠ 0 := by rw [h]; exact hN0
        have hne1 : ‖toVec Δ‖ ≠ 0 := fun h0 => hne2 (by rw [h0]; norm_num)
        exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne1)
      set w : Fin d → ℝ := fun i => Δ i / ‖toVec Δ‖ with hw
      have hw_norm_sq : ‖toVec w‖ ^ 2 = 1 := by
        rw [norm_toVec_sq]
        have h1 : ∀ i, w i ^ 2 = Δ i ^ 2 / ‖toVec Δ‖ ^ 2 := by
          intro i; simp only [hw]; rw [div_pow]
        simp only [h1]
        rw [← Finset.sum_div]
        have h2 : ∑ i, Δ i ^ 2 = ‖toVec Δ‖ ^ 2 := (norm_toVec_sq Δ).symm
        rw [h2]
        field_simp
      have hw_norm : ‖toVec w‖ = 1 := by
        have := hw_norm_sq
        nlinarith [norm_nonneg (toVec w)]
      have hderiv : ∀ τ : ℝ,
          HasDerivAt (fun τ => ∑ i, w i * softDef (shift a dd τ) i)
            (∑ i, w i * (softDef (shift a dd τ) i
              * (dd i - ∑ j, softDef (shift a dd τ) j * dd j))) τ := by
        intro τ
        refine HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ?_
        exact HasDerivAt.const_mul (w i) (hasDerivAt_softDef_coord a dd τ i)
      have hbound : ∀ τ : ℝ,
          ‖∑ i, w i * (softDef (shift a dd τ) i
              * (dd i - ∑ j, softDef (shift a dd τ) j * dd j))‖
            ≤ (1 / 2) * ‖toVec dd‖ := by
        intro τ
        set p := softDef (shift a dd τ) with hp
        have hp0 : ∀ i, 0 ≤ p i := fun i => softDef_nonneg (shift a dd τ) i
        have hpsum : ∑ i, p i = 1 := softDef_sum_one (shift a dd τ)
        have hinner : (∑ i, w i * (p i * (dd i - ∑ j, p j * dd j)))
            = ⟪Matrix.toEuclideanLin (softJac p) (toVec dd), toVec w⟫_ℝ := by
          rw [inner_softJac_apply]
          have h1 : ∀ i, w i * (p i * (dd i - ∑ j, p j * dd j))
              = p i * dd i * w i - (∑ j, p j * dd j) * (p i * w i) := by
            intro i; ring
          have h2 : ∀ i, p i * WithLp.ofLp (toVec dd) i * WithLp.ofLp (toVec w) i
              = p i * dd i * w i := by
            intro i; simp [toVec]
          have h3 : ∀ i, p i * WithLp.ofLp (toVec dd) i = p i * dd i := by
            intro i; simp [toVec]
          have h4 : ∀ i, p i * WithLp.ofLp (toVec w) i = p i * w i := by
            intro i; simp [toVec]
          simp only [h3, h4]
          simp only [h1]
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
          simp [ofLp_toVec]
        rw [hinner]
        have hJ := softJac_norm_sq_le p hp0 hpsum (toVec dd)
        have hJn : ‖Matrix.toEuclideanLin (softJac p) (toVec dd)‖
            ≤ (1 / 2) * ‖toVec dd‖ := by
          have h1 : ‖Matrix.toEuclideanLin (softJac p) (toVec dd)‖ ^ 2
              ≤ ((1 / 2) * ‖toVec dd‖) ^ 2 := by
            calc ‖Matrix.toEuclideanLin (softJac p) (toVec dd)‖ ^ 2
                ≤ (1 / 4) * ‖toVec dd‖ ^ 2 := hJ
              _ = ((1 / 2) * ‖toVec dd‖) ^ 2 := by ring
          exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h1
        calc ‖⟪Matrix.toEuclideanLin (softJac p) (toVec dd), toVec w⟫_ℝ‖
            ≤ ‖Matrix.toEuclideanLin (softJac p) (toVec dd)‖ * ‖toVec w‖ :=
              abs_real_inner_le_norm _ _
          _ = ‖Matrix.toEuclideanLin (softJac p) (toVec dd)‖ := by rw [hw_norm, mul_one]
          _ ≤ (1 / 2) * ‖toVec dd‖ := hJn
      have hMVT := norm_image_sub_le_of_norm_deriv_le_segment_01'
        (f := fun τ => ∑ i, w i * softDef (shift a dd τ) i)
        (f' := fun τ => ∑ i, w i * (softDef (shift a dd τ) i
              * (dd i - ∑ j, softDef (shift a dd τ) j * dd j)))
        (C := (1 / 2) * ‖toVec dd‖)
        (fun τ _ => (hderiv τ).hasDerivWithinAt)
        (fun τ _ => hbound τ)
      have hshift1 : shift a dd 1 = b := by funext i; simp [shift, hdd]
      have hshift0 : shift a dd 0 = a := by funext i; simp [shift, hdd]
      have hdiff : (∑ i, w i * softDef (shift a dd 1) i)
          - (∑ i, w i * softDef (shift a dd 0) i) = ‖toVec Δ‖ := by
        rw [hshift1, hshift0, ← Finset.sum_sub_distrib]
        have h1 : ∀ i, w i * softDef b i - w i * softDef a i = w i * Δ i := by
          intro i; simp only [hD]; ring
        simp only [h1]
        have h2 : ∀ i, w i * Δ i = Δ i ^ 2 / ‖toVec Δ‖ := by
          intro i; simp only [hw]; ring
        simp only [h2]
        rw [← Finset.sum_div, ← norm_toVec_sq Δ]
        field_simp
      calc ‖toVec Δ‖
          = (∑ i, w i * softDef (shift a dd 1) i)
              - (∑ i, w i * softDef (shift a dd 0) i) := hdiff.symm
        _ ≤ ‖(∑ i, w i * softDef (shift a dd 1) i)
              - (∑ i, w i * softDef (shift a dd 0) i)‖ := le_abs_self _
        _ = ‖(∑ i, w i * softDef (shift a dd 1) i)
              - (∑ i, w i * softDef (shift a dd 0) i)‖ := rfl
        _ ≤ (1 / 2) * ‖toVec dd‖ := hMVT
  · -- пустой индекс: оба вектора нулевые
    have _ : IsEmpty (Fin d) := by
      rw [← Finset.univ_eq_empty_iff]
      exact Finset.not_nonempty_iff_eq_empty.mp hne
    have hfun : Δ = dd := by
      funext i; exact isEmptyElim i
    rw [hfun]
    have hdd0 : dd = 0 := funext fun i => isEmptyElim i
    rw [hdd0]
    simp [toVec]


/-- Координатная (sqrt) форма ℓ₂-Липшица softmax: константа ½. -/
theorem softDef_lipschitz_sqrt (a b : Fin d → ℝ) :
    Real.sqrt (∑ i, (softDef b i - softDef a i) ^ 2)
      ≤ (1 / 2) * Real.sqrt (∑ i, (b i - a i) ^ 2) := by
  have h := softDef_lipschitz a b
  have h1 : ‖toVec (fun i => softDef b i - softDef a i)‖
      = Real.sqrt (∑ i, (softDef b i - softDef a i) ^ 2) := by
    rw [← norm_toVec_sq (fun i => softDef b i - softDef a i)]
    exact (Real.sqrt_sq (norm_nonneg (toVec (fun i => softDef b i - softDef a i)))).symm
  have h2 : ‖toVec (fun i => b i - a i)‖
      = Real.sqrt (∑ i, (b i - a i) ^ 2) := by
    rw [← norm_toVec_sq (fun i => b i - a i)]
    exact (Real.sqrt_sq (norm_nonneg (toVec (fun i => b i - a i)))).symm
  rw [← h1, ← h2]
  exact h

/-- ℓ₂-Липшиц softmax (общий конечный тип k): транспорт к `Fin (card k)`.
Формулировка в порядке `b − a`, как в `softDef_lipschitz_sqrt`. -/
theorem softDef_lipschitz_fintype {k : Type} [Fintype k] [Nonempty k] (a b : k → ℝ) :
    Real.sqrt (∑ i, (softDef b i - softDef a i) ^ 2)
      ≤ (1 / 2) * Real.sqrt (∑ i, (b i - a i) ^ 2) := by
  classical
  let e : k ≃ Fin (Fintype.card k) := Fintype.equivFin k
  let a' : Fin (Fintype.card k) → ℝ := fun i => a (e.symm i)
  let b' : Fin (Fintype.card k) → ℝ := fun i => b (e.symm i)
  have hsofta : ∀ i : Fin (Fintype.card k), softDef a' i = softDef a (e.symm i) := by
    intro i
    simp only [softDef, a']
    congr 1
    exact Equiv.sum_comp e.symm (fun j => Real.exp (a j))
  have hsoftb : ∀ i : Fin (Fintype.card k), softDef b' i = softDef b (e.symm i) := by
    intro i
    simp only [softDef, b']
    congr 1
    exact Equiv.sum_comp e.symm (fun j => Real.exp (b j))
  have hsum1 : ∑ i : Fin (Fintype.card k), (softDef b' i - softDef a' i) ^ 2
      = ∑ i : k, (softDef b i - softDef a i) ^ 2 := by
    rw [← Equiv.sum_comp e.symm (fun j : k => (softDef b j - softDef a j) ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsofta i, hsoftb i]
  have hsum2 : ∑ i : Fin (Fintype.card k), (b' i - a' i) ^ 2 = ∑ i : k, (b i - a i) ^ 2 := by
    rw [← Equiv.sum_comp e.symm (fun j : k => (b j - a j) ^ 2)]
  have h := softDef_lipschitz_sqrt (d := Fintype.card k) a' b'
  rw [hsum1] at h
  rw [hsum2] at h
  exact h


/-- Дисперсия ограничена ½‖u‖² для произвольного конечного типа `k` (транспорт). -/
theorem var_le_half_norm_sq_fintype {k : Type} [Fintype k] (p u : k → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1) :
    (∑ i, p i * u i ^ 2) - (∑ i, p i * u i) ^ 2 ≤ (1 / 2) * ∑ i, u i ^ 2 := by
  classical
  let e : k ≃ Fin (Fintype.card k) := Fintype.equivFin k
  let p' : Fin (Fintype.card k) → ℝ := fun i => p (e.symm i)
  let u' : Fin (Fintype.card k) → ℝ := fun i => u (e.symm i)
  have hsum : ∀ f : k → ℝ, ∑ i : Fin (Fintype.card k), f (e.symm i) = ∑ i : k, f i :=
    fun f => Equiv.sum_comp e.symm f
  have h1 : ∑ i : Fin (Fintype.card k), p' i * u' i ^ 2
      = ∑ i : k, p i * u i ^ 2 := by
    rw [← hsum (fun i => p i * u i ^ 2)]
  have h2 : ∑ i : Fin (Fintype.card k), p' i * u' i = ∑ i : k, p i * u i := by
    rw [← hsum (fun i => p i * u i)]
  have h3 : ∑ i : Fin (Fintype.card k), u' i ^ 2 = ∑ i : k, u i ^ 2 := by
    rw [← hsum (fun i => u i ^ 2)]
  have hp0' : ∀ i, 0 ≤ p' i := fun i => hp0 _
  have hp' : ∑ i, p' i = 1 := by rw [hsum]; exact hpsum
  have h := Hagi.Information.SoftmaxLipschitz.var_le_half_norm_sq p' u' hp0' hp'
  rw [h1, h2, h3] at h
  exact h


/-- Собственные значения якобиана softmax лежат в `[0, ½]`. -/
theorem softJac_eigenvalues_mem (p : Fin d → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hpsum : ∑ i, p i = 1)
    (hT : (Matrix.toEuclideanLin (softJac p)).IsSymmetric) (i : Fin d) :
    0 ≤ hT.eigenvalues finrank_euclideanSpace_fin i
      ∧ hT.eigenvalues finrank_euclideanSpace_fin i ≤ 1 / 2 := by
  classical
  set T := Matrix.toEuclideanLin (softJac p) with hTdef
  have hH : (softJac p).IsHermitian := softJac_isHermitian p
  set b := hT.eigenvectorBasis finrank_euclideanSpace_fin with hb
  set lam := hT.eigenvalues finrank_euclideanSpace_fin with hlam
  have hinner : ⟪T (b i), b i⟫_ℝ = lam i := by
    rw [hb, hlam]
    rw [hT.apply_eigenvectorBasis finrank_euclideanSpace_fin i, real_inner_smul_left,
      real_inner_self_eq_norm_sq,
      (hT.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.1 i, one_pow, mul_one]
    simp
  rw [← hinner, hTdef, inner_softJac]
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

/-- След якобиана softmax: `tr J = 1 − Σ p²` (сумма собственных значений). -/
theorem trace_softJac (p : Fin d → ℝ) (hpsum : ∑ i, p i = 1) :
    Matrix.trace (softJac p) = 1 - ∑ i, (p i) ^ 2 := by
  classical
  unfold softJac
  rw [Matrix.trace_sub, Matrix.trace_diagonal]
  have h : Matrix.trace (Matrix.vecMulVec p p) = ∑ i, (p i) ^ 2 := by
    simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec, sq]
  rw [h, hpsum]


end Hagi.Optimization.SoftmaxJac
