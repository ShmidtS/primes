import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Hagi.Optimization.ZoloZeroOvershoot

/-!
# PolyOpSpectral — операторная граница многочлена от симметричного оператора

Для симметричного `T` на `EuclideanSpace ℝ (Fin m)` с собственными значениями
`λ_i` (ортонормированный базис `eigenvectorBasis`) и многочлена
`p(x) = Σ_{k<K} c_k x^k`: `polyOp c T K (b_i) = p(λ_i) • b_i`, и
`‖polyOp c T K v‖² = Σ_i p(λ_i)² ⟪v, b_i⟫²`. Если `∀ i, lo ≤ p(λ_i)² ≤ hi`, то
`lo·‖v‖² ≤ ‖polyOp c T K v‖² ≤ hi·‖v‖²`. Вместе с `Table3Matrix.frobSq_*` это
замыкает матричный Table 3 при `T = XXᵀ`, `p = p5`, `lo/hi` — из `table3_cert`.
-/

namespace Hagi.Optimization.PolyOpSpectral

open Module Module.End LinearMap

variable {m : ℕ}

/-- Многочлен от оператора: `Σ_{k<K} c_k • T^k`. -/
def polyOp (c : ℕ → ℝ) (T : Module.End ℝ (EuclideanSpace ℝ (Fin m))) (K : ℕ) :
    Module.End ℝ (EuclideanSpace ℝ (Fin m)) :=
  ∑ k ∈ Finset.range K, c k • T ^ k

/-- Многочлен от числа. -/
def polyVal (c : ℕ → ℝ) (K : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range K, c k * x ^ k

theorem polyOp_eigenvector (T : Module.End ℝ (EuclideanSpace ℝ (Fin m)))
    (hT : T.IsSymmetric) (c : ℕ → ℝ) (K : ℕ) (i : Fin m) :
    polyOp c T K (hT.eigenvectorBasis finrank_euclideanSpace_fin i) =
      polyVal c K (hT.eigenvalues finrank_euclideanSpace_fin i) •
        hT.eigenvectorBasis finrank_euclideanSpace_fin i := by
  classical
  have hev : T (hT.eigenvectorBasis finrank_euclideanSpace_fin i) =
      hT.eigenvalues finrank_euclideanSpace_fin i •
        hT.eigenvectorBasis finrank_euclideanSpace_fin i := hT.apply_eigenvectorBasis _ i
  have hpow : ∀ k, (T ^ k) (hT.eigenvectorBasis finrank_euclideanSpace_fin i) =
      (hT.eigenvalues finrank_euclideanSpace_fin i) ^ k •
        hT.eigenvectorBasis finrank_euclideanSpace_fin i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Module.End.mul_apply, hev, map_smul, ih, smul_smul,
        pow_succ, mul_comm]
  unfold polyOp polyVal
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, hpow]
  simp only [smul_smul, mul_comm]
  rw [← Finset.sum_smul]



section Norm

open scoped InnerProductSpace

variable (T : Module.End ℝ (EuclideanSpace ℝ (Fin m))) (hT : T.IsSymmetric) (c : ℕ → ℝ) (K : ℕ)

/-- `polyOp` в базисе: `P v = Σ_i p(λ_i)·⟪b_i, v⟫ • b_i`. -/
theorem polyOp_decomp (v : EuclideanSpace ℝ (Fin m)) :
    polyOp c T K v =
      ∑ i, (polyVal c K (hT.eigenvalues finrank_euclideanSpace_fin i) *
        ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, v⟫_ℝ) •
          hT.eigenvectorBasis finrank_euclideanSpace_fin i := by
  classical
  have hv : v = ∑ i, ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, v⟫_ℝ •
      hT.eigenvectorBasis finrank_euclideanSpace_fin i :=
    ((hT.eigenvectorBasis finrank_euclideanSpace_fin).sum_repr' v).symm
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, polyOp_eigenvector T hT c K i, smul_smul, mul_comm]

/-- Внутреннее произведение с собственным вектором: `⟪b_i, P v⟫ = p(λ_i)·⟪b_i, v⟫`. -/
theorem inner_polyOp_eigenvector (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, polyOp c T K v⟫_ℝ =
      polyVal c K (hT.eigenvalues finrank_euclideanSpace_fin i) *
        ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, v⟫_ℝ := by
  classical
  rw [polyOp_decomp T hT c K v, inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
      (hT.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.1 i,
      one_pow, mul_one]
  · intro j _ hji
    have hz : ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i,
        hT.eigenvectorBasis finrank_euclideanSpace_fin j⟫_ℝ = 0 :=
      Orthonormal.inner_eq_zero (hT.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal
        (Ne.symm hji)
    simp only [real_inner_smul_right, hz, mul_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- **Внутреннее произведение с самим собой**: `⟪P v, v⟫ = Σ_i p(λ_i)·⟪b_i, v⟫²` (полярный gain). -/
theorem polyOp_inner_self (v : EuclideanSpace ℝ (Fin m)) :
    ⟪polyOp c T K v, v⟫_ℝ =
      ∑ i, polyVal c K (hT.eigenvalues finrank_euclideanSpace_fin i) *
        ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, v⟫_ℝ ^ 2 := by
  classical
  rw [real_inner_comm, ← (hT.eigenvectorBasis finrank_euclideanSpace_fin).sum_inner_mul_inner v (polyOp c T K v)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_polyOp_eigenvector T hT c K v i, real_inner_comm v (hT.eigenvectorBasis finrank_euclideanSpace_fin i), sq]
  ring

/-- **Квадрат нормы**: `‖P v‖² = Σ_i p(λ_i)²·⟪b_i, v⟫²`. -/
theorem polyOp_norm_sq (v : EuclideanSpace ℝ (Fin m)) :
    ‖polyOp c T K v‖ ^ 2 =
      ∑ i, (polyVal c K (hT.eigenvalues finrank_euclideanSpace_fin i) *
        ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, v⟫_ℝ) ^ 2 := by
  classical
  rw [← (hT.eigenvectorBasis finrank_euclideanSpace_fin).sum_sq_norm_inner_right (polyOp c T K v)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_polyOp_eigenvector T hT c K v i]
  have : 0 ≤ polyVal c K (hT.eigenvalues finrank_euclideanSpace_fin i) *
      ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, v⟫_ℝ ∨
      polyVal c K (hT.eigenvalues finrank_euclideanSpace_fin i) *
      ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, v⟫_ℝ ≤ 0 := le_total _ _
  rcases this with h | h
  · rw [Real.norm_eq_abs, abs_of_nonneg h, sq]
  · rw [Real.norm_eq_abs, abs_of_nonpos h, sq, neg_mul_eq_mul_neg]
    ring

/-- **Операторная граница**: если `∀ i, lo ≤ p(λ_i)² ≤ hi`, то
`lo·‖v‖² ≤ ‖P v‖² ≤ hi·‖v‖²`. -/
theorem polyOp_norm_bounds (lo hi : ℝ)
    (hlo : ∀ i, lo ≤ polyVal c K (hT.eigenvalues finrank_euclideanSpace_fin i) ^ 2)
    (hhi : ∀ i, polyVal c K (hT.eigenvalues finrank_euclideanSpace_fin i) ^ 2 ≤ hi)
    (v : EuclideanSpace ℝ (Fin m)) :
    lo * ‖v‖ ^ 2 ≤ ‖polyOp c T K v‖ ^ 2 ∧ ‖polyOp c T K v‖ ^ 2 ≤ hi * ‖v‖ ^ 2 := by
  classical
  have hv : ‖v‖ ^ 2 =
      ∑ i, ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, v⟫_ℝ ^ 2 := by
    have := (hT.eigenvectorBasis finrank_euclideanSpace_fin).sum_sq_norm_inner_right v
    simpa [sq, mul_comm] using this.symm
  rw [polyOp_norm_sq T hT c K v, hv]
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hnn : 0 ≤ ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, v⟫_ℝ ^ 2 := sq_nonneg _
    have h := mul_le_mul_of_nonneg_left (hlo i) hnn
    nlinarith [sq_nonneg (polyVal c K (hT.eigenvalues finrank_euclideanSpace_fin i))]
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hnn : 0 ≤ ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, v⟫_ℝ ^ 2 := sq_nonneg _
    have h := mul_le_mul_of_nonneg_left (hhi i) hnn
    nlinarith [sq_nonneg (polyVal c K (hT.eigenvalues finrank_euclideanSpace_fin i))]

end Norm



section Symm

open scoped InnerProductSpace

variable (T : Module.End ℝ (EuclideanSpace ℝ (Fin m))) (c : ℕ → ℝ) (K : ℕ)

/-- `polyOp` симметричен, если `T` симметричен. -/
theorem polyOp_isSymmetric (hT : T.IsSymmetric) : (polyOp c T K).IsSymmetric := by
  classical
  intro x y
  rw [polyOp_decomp T hT c K x, sum_inner, polyOp_decomp T hT c K y, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right, real_inner_smul_left, real_inner_comm]
  ring

end Symm

section Trace

open scoped InnerProductSpace
open Module LinearMap

/-- След эндоморфизма — сумма внутренних произведений с ортонормированным базисом. -/
theorem trace_eq_sum_inner (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (f : Module.End ℝ (EuclideanSpace ℝ (Fin m))) :
    LinearMap.trace ℝ _ f = ∑ i, ⟪b i, f (b i)⟫_ℝ := by
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis f]
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]
  simp

variable (T : Module.End ℝ (EuclideanSpace ℝ (Fin m))) (c : ℕ → ℝ) (K : ℕ)

/-- След многочлена от симметричного оператора = сумма значений на спектре. -/
theorem trace_polyOp_eq_sum (hT : T.IsSymmetric) :
    LinearMap.trace ℝ _ (polyOp c T K) =
      ∑ i, polyVal c K (hT.eigenvalues finrank_euclideanSpace_fin i) := by
  rw [trace_eq_sum_inner m (hT.eigenvectorBasis finrank_euclideanSpace_fin) (polyOp c T K)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polyOp_eigenvector T hT c K i, real_inner_smul_right, real_inner_self_eq_norm_sq,
    (hT.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.1 i,
    one_pow, mul_one]

/-- След симметричного оператора = сумма его собственных значений. -/
theorem sum_eigenvalues_eq_trace (T : Module.End ℝ (EuclideanSpace ℝ (Fin m)))
    (hT : T.IsSymmetric) :
    (∑ i, hT.eigenvalues finrank_euclideanSpace_fin i) = LinearMap.trace ℝ _ T := by
  rw [trace_eq_sum_inner m (hT.eigenvectorBasis finrank_euclideanSpace_fin) T]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hT.apply_eigenvectorBasis finrank_euclideanSpace_fin i, real_inner_smul_right,
    real_inner_self_eq_norm_sq,
    (hT.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.1 i, one_pow, mul_one]
  simp

end Trace

section Taylor2

open scoped InnerProductSpace

/-- Коэффициенты Тейлора–2: `p(x) = (15/8)x − (5/4)x³ + (3/8)x⁵` (он же `zoloP 1 x`). -/
noncomputable def taylor2Coeff : ℕ → ℝ
  | 0 => 0
  | 1 => 15 / 8
  | 3 => -(5 / 4)
  | 5 => 3 / 8
  | _ => 0

theorem polyVal_taylor2 (x : ℝ) :
    polyVal taylor2Coeff 6 x = Hagi.Optimization.Zolo.zoloP 1 x := by
  simp only [polyVal, taylor2Coeff, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [Hagi.Optimization.Zolo.zoloP, Hagi.Optimization.Zolo.zoloA,
    Hagi.Optimization.Zolo.zoloB, Hagi.Optimization.Zolo.zoloC]
  norm_num
  ring

/-- Квадрат нормы ошибки `‖v − P v‖² = Σ_i (1 − p(λ_i))²·⟪b_i, v⟫²`. -/
theorem polyOp_norm_sub_sq (T : Module.End ℝ (EuclideanSpace ℝ (Fin m))) (hT : T.IsSymmetric)
    (c : ℕ → ℝ) (K : ℕ) (v : EuclideanSpace ℝ (Fin m)) :
    ‖v - polyOp c T K v‖ ^ 2
      = ∑ i, ((1 - polyVal c K (hT.eigenvalues finrank_euclideanSpace_fin i)) *
          ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, v⟫_ℝ) ^ 2 := by
  classical
  rw [← (hT.eigenvectorBasis finrank_euclideanSpace_fin).sum_sq_norm_inner_right
    (v - polyOp c T K v)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sub_right, inner_polyOp_eigenvector T hT c K v i, Real.norm_eq_abs, sq_abs]
  ring

/-- **Кубическая ошибка Тейлора–2 на операторе**: для симметричного `T` со спектром в `[0,1]`
    и любого `δ ≥ sup_i (1 − λ_i)`:
    `‖v − p(T) v‖² ≤ (5/2)² · δ⁶ · ‖v‖²` (то есть `‖v − p(T)v‖ ≤ (5/2)δ³‖v‖`). -/
theorem polyOp_taylor2_error (T : Module.End ℝ (EuclideanSpace ℝ (Fin m))) (hT : T.IsSymmetric)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hlam0 : ∀ i, 0 ≤ hT.eigenvalues finrank_euclideanSpace_fin i)
    (hlam1 : ∀ i, hT.eigenvalues finrank_euclideanSpace_fin i ≤ 1)
    (hδi : ∀ i, 1 - hT.eigenvalues finrank_euclideanSpace_fin i ≤ δ)
    (v : EuclideanSpace ℝ (Fin m)) :
    ‖v - polyOp taylor2Coeff T 6 v‖ ^ 2 ≤ (5 / 2 : ℝ) ^ 2 * δ ^ 6 * ‖v‖ ^ 2 := by
  classical
  rw [polyOp_norm_sub_sq T hT taylor2Coeff 6 v]
  have hv : ‖v‖ ^ 2 =
      ∑ i, ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, v⟫_ℝ ^ 2 := by
    have := (hT.eigenvectorBasis finrank_euclideanSpace_fin).sum_sq_norm_inner_right v
    simpa [sq, mul_comm] using this.symm
  rw [hv, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hp := polyVal_taylor2 (hT.eigenvalues finrank_euclideanSpace_fin i)
  have hs := Hagi.Optimization.Zolo.zolo_one_error_le
    (hT.eigenvalues finrank_euclideanSpace_fin i) (hlam0 i) (hlam1 i)
  -- 1 − p(λ_i) ≤ (5/2)(1−λ_i)³
  have hle : 1 - polyVal taylor2Coeff 6 (hT.eigenvalues finrank_euclideanSpace_fin i)
      ≤ (5 / 2 : ℝ) * (1 - hT.eigenvalues finrank_euclideanSpace_fin i) ^ 3 := by
    rw [hp]; exact hs
  have hnn : 0 ≤ 1 - polyVal taylor2Coeff 6 (hT.eigenvalues finrank_euclideanSpace_fin i) := by
    rw [hp]
    have := Hagi.Optimization.Zolo.zolo_le_one 1 (hT.eigenvalues finrank_euclideanSpace_fin i)
      (show 0 < (1 : ℝ) by norm_num) (hlam0 i) (hlam1 i)
    linarith
  have hcube : (1 - hT.eigenvalues finrank_euclideanSpace_fin i) ^ 3 ≤ δ ^ 3 := by
    have h0 : 0 ≤ 1 - hT.eigenvalues finrank_euclideanSpace_fin i := by linarith [hlam1 i]
    exact pow_le_pow_left₀ h0 (hδi i) 3
  have hbound : 1 - polyVal taylor2Coeff 6 (hT.eigenvalues finrank_euclideanSpace_fin i)
      ≤ (5 / 2 : ℝ) * δ ^ 3 := by
    have : (5 / 2 : ℝ) * (1 - hT.eigenvalues finrank_euclideanSpace_fin i) ^ 3
        ≤ (5 / 2 : ℝ) * δ ^ 3 := by linarith [hcube]
    linarith
  have habs : |(1 - polyVal taylor2Coeff 6 (hT.eigenvalues finrank_euclideanSpace_fin i)) *
      ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, v⟫_ℝ|
      ≤ (5 / 2 : ℝ) * δ ^ 3 *
        |⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, v⟫_ℝ| := by
    rw [abs_mul, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right hbound (abs_nonneg _)
  have hsq : ((1 - polyVal taylor2Coeff 6 (hT.eigenvalues finrank_euclideanSpace_fin i)) *
      ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, v⟫_ℝ) ^ 2
      ≤ ((5 / 2 : ℝ) * δ ^ 3 * ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, v⟫_ℝ) ^ 2 := by
    rw [← sq_abs ((1 - polyVal taylor2Coeff 6 (hT.eigenvalues finrank_euclideanSpace_fin i)) * _),
      ← sq_abs ((5 / 2 : ℝ) * δ ^ 3 * ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, v⟫_ℝ)]
    have hpow := pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hrhs : |(5 / 2 : ℝ) * δ ^ 3 * ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, v⟫_ℝ|
        = (5 / 2 : ℝ) * δ ^ 3 * |⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, v⟫_ℝ| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (5 / 2 : ℝ) * δ ^ 3)]
    rw [hrhs]; exact hpow
  calc ((1 - polyVal taylor2Coeff 6 (hT.eigenvalues finrank_euclideanSpace_fin i)) *
          ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, v⟫_ℝ) ^ 2
      ≤ ((5 / 2 : ℝ) * δ ^ 3 * ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, v⟫_ℝ) ^ 2 := hsq
    _ = (5 / 2 : ℝ) ^ 2 * δ ^ 6 * ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, v⟫_ℝ ^ 2 := by
        ring

/-- Многочлен от оператора на собственном векторе: `T w = μ w ⇒ polyOp c T K w = p(μ) w`. -/
theorem polyOp_apply_eigenvector (T : Module.End ℝ (EuclideanSpace ℝ (Fin m))) (c : ℕ → ℝ)
    (K : ℕ) (w : EuclideanSpace ℝ (Fin m)) (μ : ℝ) (hw : T w = μ • w) :
    polyOp c T K w = polyVal c K μ • w := by
  have hpow : ∀ k, (T ^ k) w = μ ^ k • w := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Module.End.mul_apply, hw, map_smul, ih, smul_smul, pow_succ, mul_comm]
  unfold polyOp polyVal
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, hpow, smul_smul]
  rw [← Finset.sum_smul]

/-- Итерация Тейлора–2 на операторе: `T_{k+1} = p(T_k)`, `p = p_{Тейлор-2}`. -/
noncomputable def taylor2Iter (T : Module.End ℝ (EuclideanSpace ℝ (Fin m))) :
    ℕ → Module.End ℝ (EuclideanSpace ℝ (Fin m))
  | 0 => T
  | k + 1 => polyOp taylor2Coeff (taylor2Iter T k) 6

theorem taylor2Iter_isSymmetric (T : Module.End ℝ (EuclideanSpace ℝ (Fin m)))
    (hT : T.IsSymmetric) : ∀ k, (taylor2Iter T k).IsSymmetric := by
  intro k
  induction k with
  | zero => exact hT
  | succ k ih => exact polyOp_isSymmetric _ taylor2Coeff 6 ih

/-- Собственные значения итерации: `T_k b_i = p^k(λ_i) b_i`. -/
theorem taylor2Iter_eigen (T : Module.End ℝ (EuclideanSpace ℝ (Fin m))) (hT : T.IsSymmetric)
    (k : ℕ) (i : Fin m) :
    taylor2Iter T k (hT.eigenvectorBasis finrank_euclideanSpace_fin i)
      = Hagi.Optimization.Zolo.zoloIter 1 k
          (hT.eigenvalues finrank_euclideanSpace_fin i) •
        hT.eigenvectorBasis finrank_euclideanSpace_fin i := by
  induction k with
  | zero => simp [taylor2Iter, Hagi.Optimization.Zolo.zoloIter]
  | succ k ih =>
    have hev : taylor2Iter T (k + 1) = polyOp taylor2Coeff (taylor2Iter T k) 6 := rfl
    rw [hev, polyOp_apply_eigenvector (taylor2Iter T k) taylor2Coeff 6 _ _ ih,
      polyVal_taylor2]
    rfl


/-- Коэффициент кубической рекурсии ошибки: `c₀ = 1`, `c_{k+1} = (5/2)·cₖ³`. -/
noncomputable def taylor2Coef : ℕ → ℝ
  | 0 => 1
  | k + 1 => (5 / 2 : ℝ) * (taylor2Coef k) ^ 3

/-- Коэффициенты рекурсии неотрицательны. -/
theorem taylor2Coef_nonneg (k : ℕ) : 0 ≤ taylor2Coef k := by
  induction k with
  | zero => simp [taylor2Coef]
  | succ k ih => simp only [taylor2Coef]; positivity

/-- **Рекурсия ошибки по шагам**: из `1 − x ≤ δ` и `x ∈ [0,1]` —
    `1 − p^k(x) ≤ cₖ·δ^{3^k}` (кубическое усиление на каждом шаге). -/
theorem zolo_one_error_iter_pow (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (δ : ℝ) (hδ : 1 - x ≤ δ) :
    ∀ k, 1 - Hagi.Optimization.Zolo.zoloIter 1 k x ≤ taylor2Coef k * δ ^ (3 ^ k) := by
  intro k
  induction k with
  | zero => simpa [taylor2Coef, Hagi.Optimization.Zolo.zoloIter] using hδ
  | succ k ih =>
    have hmem := Hagi.Optimization.Zolo.zoloIter_mem 1 (by norm_num : (0:ℝ) < 1)
      (fun y hy0 hy1 => Hagi.Optimization.Zolo.zolo_one_nonneg y hy0 hy1) k x hx0 hx1
    have hstep := Hagi.Optimization.Zolo.zolo_one_error_iter_le x hx0 hx1 k
    have ih0 : 0 ≤ 1 - Hagi.Optimization.Zolo.zoloIter 1 k x := by linarith [hmem.2]
    calc 1 - Hagi.Optimization.Zolo.zoloIter 1 (k + 1) x
        ≤ (5 / 2 : ℝ) * (1 - Hagi.Optimization.Zolo.zoloIter 1 k x) ^ 3 := hstep
      _ ≤ (5 / 2 : ℝ) * (taylor2Coef k * δ ^ (3 ^ k)) ^ 3 := by
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ih0 ih 3) (by norm_num)
      _ = taylor2Coef (k + 1) * δ ^ (3 ^ (k + 1)) := by
          simp only [taylor2Coef]
          rw [mul_pow, ← pow_mul, ← pow_succ]
          ring

/-- `⟪b_i, T_k v⟫ = p^k(λ_i)·⟪b_i, v⟫` (симметрия итерации). -/
theorem inner_taylor2Iter (T : Module.End ℝ (EuclideanSpace ℝ (Fin m))) (hT : T.IsSymmetric)
    (k : ℕ) (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, taylor2Iter T k v⟫_ℝ
      = Hagi.Optimization.Zolo.zoloIter 1 k (hT.eigenvalues finrank_euclideanSpace_fin i) *
          ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, v⟫_ℝ := by
  have hsym := taylor2Iter_isSymmetric T hT k
  rw [← hsym _ _]
  rw [taylor2Iter_eigen T hT k i, inner_smul_left]
  simp

/-- **Квадрат нормы ошибки итерации**: `‖v − T_k v‖² = Σ_i (1 − p^k(λ_i))²·⟪b_i, v⟫²`. -/
theorem taylor2Iter_norm_sub_sq (T : Module.End ℝ (EuclideanSpace ℝ (Fin m)))
    (hT : T.IsSymmetric) (k : ℕ) (v : EuclideanSpace ℝ (Fin m)) :
    ‖v - taylor2Iter T k v‖ ^ 2
      = ∑ i, ((1 - Hagi.Optimization.Zolo.zoloIter 1 k
            (hT.eigenvalues finrank_euclideanSpace_fin i)) *
          ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, v⟫_ℝ) ^ 2 := by
  classical
  rw [← (hT.eigenvectorBasis finrank_euclideanSpace_fin).sum_sq_norm_inner_right
    (v - taylor2Iter T k v)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sub_right, inner_taylor2Iter T hT k v i, Real.norm_eq_abs, sq_abs]
  ring

/-- **Ошибка итерации кубически мала**: при спектре в `[0,1]` и `δ ≥ sup_i (1 − λ_i)` —
    `‖v − T_k v‖² ≤ cₖ²·δ^{2·3^k}·‖v‖²`. -/
theorem taylor2Iter_error (T : Module.End ℝ (EuclideanSpace ℝ (Fin m)))
    (hT : T.IsSymmetric) (δ : ℝ) (hδ : 0 ≤ δ)
    (hlam0 : ∀ i, 0 ≤ hT.eigenvalues finrank_euclideanSpace_fin i)
    (hlam1 : ∀ i, hT.eigenvalues finrank_euclideanSpace_fin i ≤ 1)
    (hδi : ∀ i, 1 - hT.eigenvalues finrank_euclideanSpace_fin i ≤ δ)
    (k : ℕ) (v : EuclideanSpace ℝ (Fin m)) :
    ‖v - taylor2Iter T k v‖ ^ 2
      ≤ (taylor2Coef k) ^ 2 * δ ^ (2 * 3 ^ k) * ‖v‖ ^ 2 := by
  classical
  rw [taylor2Iter_norm_sub_sq T hT k v]
  have hv : ‖v‖ ^ 2 =
      ∑ i, ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, v⟫_ℝ ^ 2 := by
    have := (hT.eigenvectorBasis finrank_euclideanSpace_fin).sum_sq_norm_inner_right v
    simpa [sq, mul_comm] using this.symm
  rw [hv, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  set a := ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, v⟫_ℝ
  have hp := zolo_one_error_iter_pow (hT.eigenvalues finrank_euclideanSpace_fin i)
    (hlam0 i) (hlam1 i) δ (hδi i) k
  have hnn : 0 ≤ 1 - Hagi.Optimization.Zolo.zoloIter 1 k
      (hT.eigenvalues finrank_euclideanSpace_fin i) := by
    have hmem := Hagi.Optimization.Zolo.zoloIter_mem 1 (by norm_num : (0:ℝ) < 1)
      (fun y hy0 hy1 => Hagi.Optimization.Zolo.zolo_one_nonneg y hy0 hy1) k
      (hT.eigenvalues finrank_euclideanSpace_fin i) (hlam0 i) (hlam1 i)
    linarith [hmem.2]
  have hB : 0 ≤ taylor2Coef k * δ ^ (3 ^ k) := by
    have hc := taylor2Coef_nonneg k
    positivity
  have hs : ((1 - Hagi.Optimization.Zolo.zoloIter 1 k
      (hT.eigenvalues finrank_euclideanSpace_fin i)) * a) ^ 2
      ≤ ((taylor2Coef k * δ ^ (3 ^ k)) * a) ^ 2 := by
    have h1 : |(1 - Hagi.Optimization.Zolo.zoloIter 1 k
        (hT.eigenvalues finrank_euclideanSpace_fin i)) * a|
        ≤ |(taylor2Coef k * δ ^ (3 ^ k)) * a| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hnn, abs_of_nonneg hB]
      exact mul_le_mul_of_nonneg_right hp (abs_nonneg a)
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [sq_abs, sq_abs] at h2
  calc ((1 - Hagi.Optimization.Zolo.zoloIter 1 k
          (hT.eigenvalues finrank_euclideanSpace_fin i)) * a) ^ 2
      ≤ ((taylor2Coef k * δ ^ (3 ^ k)) * a) ^ 2 := hs
    _ = (taylor2Coef k) ^ 2 * δ ^ (2 * 3 ^ k) * a ^ 2 := by
        rw [mul_pow, mul_pow, ← pow_mul]
        ring_nf

/-- Разложение итерации: `T_k v = Σ_i p^k(λ_i)·⟪b_i, v⟫·b_i`. -/
theorem taylor2Iter_decomp (T : Module.End ℝ (EuclideanSpace ℝ (Fin m))) (hT : T.IsSymmetric)
    (k : ℕ) (v : EuclideanSpace ℝ (Fin m)) :
    taylor2Iter T k v =
      ∑ i, (Hagi.Optimization.Zolo.zoloIter 1 k (hT.eigenvalues finrank_euclideanSpace_fin i) *
        ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, v⟫_ℝ) •
          hT.eigenvectorBasis finrank_euclideanSpace_fin i := by
  classical
  have hv : v = ∑ i, ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, v⟫_ℝ •
      hT.eigenvectorBasis finrank_euclideanSpace_fin i :=
    ((hT.eigenvectorBasis finrank_euclideanSpace_fin).sum_repr' v).symm
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, taylor2Iter_eigen T hT k i, smul_smul, mul_comm]

/-- При положительном `λ_i ≤ 1`: `T_k b_i → b_i`. -/
theorem taylor2Iter_eigen_tendsto (T : Module.End ℝ (EuclideanSpace ℝ (Fin m)))
    (hT : T.IsSymmetric) (i : Fin m)
    (hlam0 : 0 < hT.eigenvalues finrank_euclideanSpace_fin i)
    (hlam1 : hT.eigenvalues finrank_euclideanSpace_fin i ≤ 1) :
    Filter.Tendsto (fun k => taylor2Iter T k (hT.eigenvectorBasis finrank_euclideanSpace_fin i))
      Filter.atTop (nhds (hT.eigenvectorBasis finrank_euclideanSpace_fin i)) := by
  have h := Hagi.Optimization.Zolo.zolo_one_tendsto
    (hT.eigenvalues finrank_euclideanSpace_fin i) hlam0 hlam1
  have h2 := h.smul_const (hT.eigenvectorBasis finrank_euclideanSpace_fin i)
  simpa [one_smul, taylor2Iter_eigen T hT] using h2

/-- `zoloIter 1 k 0 = 0`. -/
theorem zoloIter_one_zero (k : ℕ) : Hagi.Optimization.Zolo.zoloIter 1 k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show Hagi.Optimization.Zolo.zoloP 1 (Hagi.Optimization.Zolo.zoloIter 1 k 0) = 0
    rw [ih]
    simp [Hagi.Optimization.Zolo.zoloP]

/-- **Сходимость итерации**: для PSD `T` со спектром в `[0,1]` и `v`, ортогонального нулевому
    собственному подпространству, `T_k v → v` (проекция на положительное спектральное
    подпространство). -/
theorem taylor2Iter_tendsto (T : Module.End ℝ (EuclideanSpace ℝ (Fin m)))
    (hT : T.IsSymmetric)
    (hlam0 : ∀ i, 0 ≤ hT.eigenvalues finrank_euclideanSpace_fin i)
    (hlam1 : ∀ i, hT.eigenvalues finrank_euclideanSpace_fin i ≤ 1)
    (v : EuclideanSpace ℝ (Fin m))
    (hv : ∀ i, hT.eigenvalues finrank_euclideanSpace_fin i = 0 →
      ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, v⟫_ℝ = 0) :
    Filter.Tendsto (fun k => taylor2Iter T k v) Filter.atTop (nhds v) := by
  classical
  set lam : Fin m → ℝ := fun i => hT.eigenvalues finrank_euclideanSpace_fin i with hlam_def
  set b : Fin m → EuclideanSpace ℝ (Fin m) :=
    fun i => hT.eigenvectorBasis finrank_euclideanSpace_fin i with hb_def
  have hterm : ∀ i, Filter.Tendsto
      (fun k => Hagi.Optimization.Zolo.zoloIter 1 k (lam i) * ⟪b i, v⟫_ℝ)
      Filter.atTop (nhds ⟪b i, v⟫_ℝ) := by
    intro i
    by_cases hzero : lam i = 0
    · have hconst : (fun k => Hagi.Optimization.Zolo.zoloIter 1 k (lam i) * ⟪b i, v⟫_ℝ)
          = fun _ => (0 : ℝ) := by
        funext k
        rw [hzero, zoloIter_one_zero k, zero_mul]
      rw [hconst, hv i hzero]
      exact tendsto_const_nhds
    · have hpos : 0 < lam i := lt_of_le_of_ne (hlam0 i) (Ne.symm hzero)
      have h := Hagi.Optimization.Zolo.zolo_one_tendsto (lam i) hpos (hlam1 i)
      simpa using h.mul_const ⟪b i, v⟫_ℝ
  have hsum : Filter.Tendsto
      (fun k => ∑ i, (Hagi.Optimization.Zolo.zoloIter 1 k (lam i) * ⟪b i, v⟫_ℝ) • b i)
      Filter.atTop (nhds (∑ i, ⟪b i, v⟫_ℝ • b i)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    exact (hterm i).smul_const (b i)
  have hrew : (fun k => taylor2Iter T k v)
      = fun k => ∑ i, (Hagi.Optimization.Zolo.zoloIter 1 k (lam i) * ⟪b i, v⟫_ℝ) • b i := by
    funext k
    exact taylor2Iter_decomp T hT k v
  rw [hrew]
  have hlim : ∑ i, ⟪b i, v⟫_ℝ • b i = v :=
    (hT.eigenvectorBasis finrank_euclideanSpace_fin).sum_repr' v
  rwa [hlim] at hsum

end Taylor2

section GramStep

open scoped InnerProductSpace

/-- Коэффициенты грамовой карты `m(x) = x·q(x)²` (`q(t) = 15/8 − (5/4)t + (3/8)t²`):
степени 1…5. -/
noncomputable def gramCoeff : ℕ → ℝ
  | 0 => 0
  | 1 => 225 / 64
  | 2 => -(75 / 16)
  | 3 => 95 / 32
  | 4 => -(15 / 16)
  | 5 => 9 / 64
  | _ => 0

theorem polyVal_gramCoeff (x : ℝ) : polyVal gramCoeff 6 x = Hagi.Optimization.Zolo.gramMap x := by
  simp only [polyVal, gramCoeff, Finset.sum_range_succ, Finset.sum_range_zero]
  unfold Hagi.Optimization.Zolo.gramMap
  norm_num
  ring

/-- Грамовая итерация оператора: `G_{k+1} = G_k·q(G_k)²`, т.е. `polyOp gramCoeff`. -/
noncomputable def gramIter (T : Module.End ℝ (EuclideanSpace ℝ (Fin m))) :
    ℕ → Module.End ℝ (EuclideanSpace ℝ (Fin m))
  | 0 => T
  | k + 1 => polyOp gramCoeff (gramIter T k) 6

theorem gramIter_isSymmetric (T : Module.End ℝ (EuclideanSpace ℝ (Fin m)))
    (hT : T.IsSymmetric) : ∀ k, (gramIter T k).IsSymmetric := by
  intro k
  induction k with
  | zero => exact hT
  | succ k ih => exact polyOp_isSymmetric _ gramCoeff 6 ih

/-- Собственные значения грамовой итерации: `G_k b_i = m^k(λ_i) b_i`. -/
theorem gramIter_eigen (T : Module.End ℝ (EuclideanSpace ℝ (Fin m))) (hT : T.IsSymmetric)
    (k : ℕ) (i : Fin m) :
    gramIter T k (hT.eigenvectorBasis finrank_euclideanSpace_fin i)
      = (Hagi.Optimization.Zolo.gramMap^[k])
          (hT.eigenvalues finrank_euclideanSpace_fin i) •
        hT.eigenvectorBasis finrank_euclideanSpace_fin i := by
  induction k with
  | zero => simp [gramIter]
  | succ k ih =>
    show polyOp gramCoeff (gramIter T k) 6 (hT.eigenvectorBasis finrank_euclideanSpace_fin i) = _
    rw [polyOp_apply_eigenvector (gramIter T k) gramCoeff 6 _ _ ih, polyVal_gramCoeff,
      Function.iterate_succ_apply']

/-- Разложение грамовой итерации: `G_k v = Σ_i m^k(λ_i)·⟪b_i, v⟫·b_i`. -/
theorem gramIter_decomp (T : Module.End ℝ (EuclideanSpace ℝ (Fin m))) (hT : T.IsSymmetric)
    (k : ℕ) (v : EuclideanSpace ℝ (Fin m)) :
    gramIter T k v =
      ∑ i, ((Hagi.Optimization.Zolo.gramMap^[k])
        (hT.eigenvalues finrank_euclideanSpace_fin i) *
        ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, v⟫_ℝ) •
          hT.eigenvectorBasis finrank_euclideanSpace_fin i := by
  classical
  have hv : v = ∑ i, ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, v⟫_ℝ •
      hT.eigenvectorBasis finrank_euclideanSpace_fin i :=
    ((hT.eigenvectorBasis finrank_euclideanSpace_fin).sum_repr' v).symm
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, gramIter_eigen T hT k i, smul_smul, mul_comm]

/-- `m^k(0) = 0`. -/
theorem gramMap_iter_zero (k : ℕ) : (Hagi.Optimization.Zolo.gramMap^[k]) 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, Hagi.Optimization.Zolo.gramMap_zero]

/-- **Сходимость грамовой итерации**: для PSD `T` со спектром в `[0,1]` и `v`,
    ортогонального нулевому собственному подпространству, `G_k v → v`. -/
theorem gramIter_tendsto (T : Module.End ℝ (EuclideanSpace ℝ (Fin m)))
    (hT : T.IsSymmetric)
    (hlam0 : ∀ i, 0 ≤ hT.eigenvalues finrank_euclideanSpace_fin i)
    (hlam1 : ∀ i, hT.eigenvalues finrank_euclideanSpace_fin i ≤ 1)
    (v : EuclideanSpace ℝ (Fin m))
    (hv : ∀ i, hT.eigenvalues finrank_euclideanSpace_fin i = 0 →
      ⟪hT.eigenvectorBasis finrank_euclideanSpace_fin i, v⟫_ℝ = 0) :
    Filter.Tendsto (fun k => gramIter T k v) Filter.atTop (nhds v) := by
  classical
  set lam : Fin m → ℝ := fun i => hT.eigenvalues finrank_euclideanSpace_fin i with hlam_def
  set b : Fin m → EuclideanSpace ℝ (Fin m) :=
    fun i => hT.eigenvectorBasis finrank_euclideanSpace_fin i with hb_def
  have hterm : ∀ i, Filter.Tendsto
      (fun k => (Hagi.Optimization.Zolo.gramMap^[k]) (lam i) * ⟪b i, v⟫_ℝ)
      Filter.atTop (nhds ⟪b i, v⟫_ℝ) := by
    intro i
    by_cases hzero : lam i = 0
    · have hconst : (fun k => (Hagi.Optimization.Zolo.gramMap^[k]) (lam i) * ⟪b i, v⟫_ℝ)
          = fun _ => (0 : ℝ) := by
        funext k
        rw [hzero, gramMap_iter_zero k, zero_mul]
      rw [hconst, hv i hzero]
      exact tendsto_const_nhds
    · have hpos : 0 < lam i := lt_of_le_of_ne (hlam0 i) (Ne.symm hzero)
      have h := Hagi.Optimization.Zolo.gramMap_iter_tendsto (lam i) hpos (hlam1 i)
      simpa using h.mul_const ⟪b i, v⟫_ℝ
  have hsum : Filter.Tendsto
      (fun k => ∑ i, ((Hagi.Optimization.Zolo.gramMap^[k]) (lam i) * ⟪b i, v⟫_ℝ) • b i)
      Filter.atTop (nhds (∑ i, ⟪b i, v⟫_ℝ • b i)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    exact (hterm i).smul_const (b i)
  have hrew : (fun k => gramIter T k v)
      = fun k => ∑ i, ((Hagi.Optimization.Zolo.gramMap^[k]) (lam i) * ⟪b i, v⟫_ℝ) • b i := by
    funext k
    exact gramIter_decomp T hT k v
  rw [hrew]
  have hlim : ∑ i, ⟪b i, v⟫_ℝ • b i = v :=
    (hT.eigenvectorBasis finrank_euclideanSpace_fin).sum_repr' v
  rwa [hlim] at hsum

end GramStep


end Hagi.Optimization.PolyOpSpectral
namespace Hagi.Optimization.GershgorinRayleigh

open scoped Matrix

/-- Граница Рэлея–Гершгорина: для симметричной вещественной `A` с row-суммами
`∑ j, |A i j| ≤ r` выполнено `xᵀ A x ≤ r·∑ x i²` (в частности `λ_max ≤ r`). -/
theorem rayleigh_le_rowsum {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (hA : A.IsSymm) (r : ℝ) (hr : ∀ i, ∑ j, |A i j| ≤ r) (x : n → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ r * ∑ i, x i ^ 2 := by
  classical
  have habs : ∀ i j : n, |A i j| = |A j i| := fun i j => by rw [hA.apply]
  have hx : x ⬝ᵥ (A *ᵥ x) = ∑ i, ∑ j, x i * A i j * x j := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hle1 : (∑ i, ∑ j, x i * A i j * x j) ≤ ∑ i, ∑ j, |x i| * |A i j| * |x j| := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => le_trans (le_abs_self _) ?_
    rw [abs_mul, abs_mul]
  have hle2 : (∑ i, ∑ j, |x i| * |A i j| * |x j|)
      ≤ ∑ i, ∑ j, (x i ^ 2 + x j ^ 2) / 2 * |A i j| := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hij : |x i| * |x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
      have h1 : |x i| ^ 2 = x i ^ 2 := sq_abs _
      have h2 : |x j| ^ 2 = x j ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|x i| - |x j|), abs_nonneg (x i), abs_nonneg (x j)]
    nlinarith [abs_nonneg (A i j)]
  have hsplit : (∑ i, ∑ j, (x i ^ 2 + x j ^ 2) / 2 * |A i j|)
      = ∑ i, x i ^ 2 * (∑ j, |A i j|) := by
    have e0 : (∑ i, ∑ j, (x i ^ 2 + x j ^ 2) / 2 * |A i j|)
        = (∑ i, ∑ j, x i ^ 2 * (|A i j| / 2)) + (∑ i, ∑ j, x j ^ 2 * (|A i j| / 2)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e1 : (∑ i, ∑ j, x i ^ 2 * (|A i j| / 2)) = ∑ i, x i ^ 2 * ((∑ j, |A i j|) / 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div, ← Finset.mul_sum]
    have e2 : (∑ i, ∑ j, x j ^ 2 * (|A i j| / 2)) = ∑ j, x j ^ 2 * ((∑ i, |A i j|) / 2) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_div, ← Finset.mul_sum]
    rw [e0, e1, e2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (∑ i_1, |A i_1 i|) = ∑ j, |A i j| from Finset.sum_congr rfl fun j _ => habs j i]
    ring
  have hfin : (∑ i, x i ^ 2 * (∑ j, |A i j|)) ≤ r * ∑ i, x i ^ 2 := by
    calc (∑ i, x i ^ 2 * (∑ j, |A i j|)) ≤ ∑ i, x i ^ 2 * r :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr i) (sq_nonneg _)
      _ = (∑ i, x i ^ 2) * r := by rw [Finset.sum_mul]
      _ = r * ∑ i, x i ^ 2 := mul_comm _ _
  rw [hx]
  exact hle1.trans (hle2.trans (hsplit.trans_le hfin))
/-- Гершгорин-ограждение полярной итерации: если `s² ≥ max_i Σ_j |(OᵀO)_ij|`,
то `O/s` — сжатие в евклидовой норме (`Σ ((O/s)·x)_i² ≤ Σ x_i²` для всех `x`);
спектр гарантированно в области сходимости `3×PE3 + k×NS5`. -/
theorem polar_gershgorin_safe {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (O : Matrix m n ℝ) (s : ℝ) (hs0 : 0 < s)
    (hs : ∀ i, ∑ j, |(Oᵀ * O) i j| ≤ s ^ 2) (x : n → ℝ) :
    ∑ i, (((s : ℝ)⁻¹ • O) *ᵥ x) i ^ 2 ≤ ∑ i, x i ^ 2 := by
  classical
  have key : ∀ v : n → ℝ, ∑ i, (O *ᵥ v) i ^ 2 = v ⬝ᵥ ((Oᵀ * O) *ᵥ v) := by
    intro v
    have h0 : ∑ i, (O *ᵥ v) i ^ 2 = (O *ᵥ v) ⬝ᵥ (O *ᵥ v) := by simp [sq, dotProduct]
    have h1 : v ⬝ᵥ (Oᵀ *ᵥ (O *ᵥ v)) = (v ᵥ* Oᵀ) ⬝ᵥ (O *ᵥ v) :=
      Matrix.dotProduct_mulVec v Oᵀ (O *ᵥ v)
    rw [Matrix.vecMul_transpose] at h1
    rw [h0, ← h1, ← Matrix.mulVec_mulVec]
  have hsq : ∑ i, (((s : ℝ)⁻¹ • O) *ᵥ x) i ^ 2 = ((s ^ 2)⁻¹) * ∑ i, (O *ᵥ x) i ^ 2 := by
    have hmul : ∀ i, (((s : ℝ)⁻¹ • O) *ᵥ x) i = (s : ℝ)⁻¹ * (O *ᵥ x) i := by
      intro i
      simp only [Matrix.mulVec, Matrix.smul_apply, smul_eq_mul, dotProduct]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e : ((s : ℝ)⁻¹ * (s : ℝ)⁻¹) = (s ^ 2)⁻¹ := by rw [← sq, inv_pow]
    calc (∑ i, (((s : ℝ)⁻¹ • O) *ᵥ x) i ^ 2)
        = ∑ i, ((s : ℝ)⁻¹ * (O *ᵥ x) i) ^ 2 := by
            congr 1
            ext i
            simp only [Matrix.mulVec, Matrix.smul_apply, smul_eq_mul, dotProduct, sq,
              Finset.mul_sum, ← Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => by ring
      _ = ((s : ℝ)⁻¹ * (s : ℝ)⁻¹) * ∑ i, (O *ᵥ x) i ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [sq, sq]; ring
      _ = (s ^ 2)⁻¹ * ∑ i, (O *ᵥ x) i ^ 2 := by rw [e]
  have hsymm : (Oᵀ * O)ᵀ = Oᵀ * O := by
    rw [Matrix.transpose_mul]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have hle : x ⬝ᵥ ((Oᵀ * O) *ᵥ x) ≤ s ^ 2 * ∑ i, x i ^ 2 := rayleigh_le_rowsum _ hsymm _ hs x
  have hpos : 0 < s ^ 2 := sq_pos_of_pos hs0
  rw [hsq, key x, inv_mul_eq_div, div_le_iff₀ hpos, mul_comm]
  exact hle

/-- EuclideanSpace-форма гершгорин-ограждения: для `x : EuclideanSpace ℝ n`
`Σ_i ((O/s)·x)_i² ≤ ‖x‖²`, если `s² ≥ max_i Σ_j |(OᵀO)_ij|`. -/
theorem polar_gershgorin_safe_euclid {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (O : Matrix m n ℝ) (s : ℝ) (hs0 : 0 < s)
    (hs : ∀ i, ∑ j, |(Oᵀ * O) i j| ≤ s ^ 2) (x : EuclideanSpace ℝ n) :
    ∑ i, (((s : ℝ)⁻¹ • O) *ᵥ x.ofLp) i ^ 2 ≤ ‖x‖ ^ 2 := by
  have hsq : ‖x‖ ^ 2 = ∑ i, (x.ofLp i) ^ 2 := by
    rw [sq, EuclideanSpace.norm_eq, ← sq, Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg _))]
    exact Finset.sum_congr rfl (fun j _ => by rw [Real.norm_eq_abs, sq_abs])
  rw [hsq]
  exact polar_gershgorin_safe O s hs0 hs x.ofLp


/-- **Парсеваль для унитарной матрицы (координатная форма).** Если `U` унитарна
(`Uᴴ * U = I`), то она сохраняет энергию: `Σ_i |(U x)_i|² = Σ_i |x_i|²`.
На этом опирается спектральное сжатие (FFT → Top-k мод): энергия спектра
равна энергии сигнала. -/
theorem unitary_preserves_energy {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hU : Uᴴ * U = 1) (x : n → ℂ) :
    ∑ i, (starRingEnd ℂ ((U *ᵥ x) i)) * (U *ᵥ x) i
      = ∑ i, (starRingEnd ℂ (x i)) * x i := by
  classical
  have hsum : ∀ v : n → ℂ, (∑ i, (starRingEnd ℂ (v i)) * v i) = (star v) ⬝ᵥ v := by
    intro v
    show (∑ i, (starRingEnd ℂ (v i)) * v i) = (∑ i, (star v) i * v i)
    rfl
  have hstar : star (U *ᵥ x) = (star x) ᵥ* Uᴴ := by
    have h := Matrix.vecMul_conjTranspose U (star x)
    simp only [star_star] at h
    exact h.symm
  rw [hsum, hsum, hstar, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]



/-- **Тождество усечения спектра.** Пусть `y = U x` — спектр (`U` унитарна),
`y'` — спектр с обнулёнными модами вне `T`, `x' = Uᴴ y'` — восстановленный сигнал.
Тогда ошибка восстановления равна энергии отброшенных мод, а энергия
восстановленного сигнала — энергии сохранённых. Отсюда оптимальность
«Top-k по энергии» при сжатии: минимум ошибки при `|T| = k` — `k` наибольших мод. -/
theorem spectral_truncation_identity {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hU : Uᴴ * U = 1) (x : n → ℂ) (T : Finset n) :
    (∑ i, (starRingEnd ℂ (x i - (Uᴴ *ᵥ (fun i => if i ∈ T then (U *ᵥ x) i else 0)) i))
        * (x i - (Uᴴ *ᵥ (fun i => if i ∈ T then (U *ᵥ x) i else 0)) i)
        = ∑ i, (if i ∈ T then (0:ℂ) else (starRingEnd ℂ ((U *ᵥ x) i)) * (U *ᵥ x) i))
    ∧ (∑ i, (starRingEnd ℂ ((Uᴴ *ᵥ (fun i => if i ∈ T then (U *ᵥ x) i else 0)) i))
        * ((Uᴴ *ᵥ (fun i => if i ∈ T then (U *ᵥ x) i else 0)) i)
        = ∑ i, (if i ∈ T then (starRingEnd ℂ ((U *ᵥ x) i)) * (U *ᵥ x) i else (0:ℂ))) := by
  classical
  have hU' : U * Uᴴ = 1 := (Matrix.mul_eq_one_comm_of_card_eq n n ℂ rfl).mp hU
  have hUh : (Uᴴ)ᴴ * Uᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hU'
  have hback : Uᴴ *ᵥ (U *ᵥ x) = x := by rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  have hdiff : (fun i => x i - (Uᴴ *ᵥ (fun i => if i ∈ T then (U *ᵥ x) i else 0)) i)
      = Uᴴ *ᵥ ((U *ᵥ x) - (fun i => if i ∈ T then (U *ᵥ x) i else 0)) := by
    rw [Matrix.mulVec_sub, hback]
    rfl
  constructor
  · have hP := unitary_preserves_energy Uᴴ hUh
      ((U *ᵥ x) - (fun i => if i ∈ T then (U *ᵥ x) i else 0))
    rw [← hdiff] at hP
    simp only [Pi.sub_apply] at hP ⊢
    rw [hP]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ T
    · rw [if_pos h, if_pos h, sub_self]; ring
    · rw [if_neg h, if_neg h, sub_zero]
  · rw [unitary_preserves_energy Uᴴ hUh]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ T
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]; ring



/-- **Оптимальность Top-k.** Если `T` доминирует: каждый элемент `T` не меньше
любого элемента вне `T` (`∀ i ∈ T, ∀ j ∉ T, e j ≤ e i`), то среди всех `S` той же
мощности сумма `Σ_{i∈S} e i` максимальна на `T`. Вместе с `spectral_truncation_identity`
это даёт: для сжатия с фиксированным `k` оптимально сохранять `k` мод с наибольшей
энергией. -/
theorem topk_optimal {n : Type} [Fintype n] [DecidableEq n] (e : n → ℝ)
    (T S : Finset n) (hdom : ∀ i ∈ T, ∀ j ∉ T, e j ≤ e i) (hcard : S.card = T.card) :
    ∑ i ∈ S, e i ≤ ∑ i ∈ T, e i := by
  classical
  have hcardAB : (S \ T).card = (T \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter (s := S) (t := T)
    have h2 := Finset.card_sdiff_add_card_inter (s := T) (t := S)
    rw [Finset.inter_comm] at h2
    omega
  have hsplitS : (∑ i ∈ S, e i) = (∑ i ∈ S \ T, e i) + (∑ i ∈ S ∩ T, e i) := by
    calc (∑ i ∈ S, e i) = (∑ i ∈ (S \ T) ∪ (S ∩ T), e i) :=
          Finset.sum_congr (Finset.sdiff_union_inter S T).symm (fun _ _ => rfl)
      _ = (∑ i ∈ S \ T, e i) + (∑ i ∈ S ∩ T, e i) :=
          Finset.sum_union (Finset.disjoint_sdiff_inter S T)
  have hsplitT : (∑ i ∈ T, e i) = (∑ i ∈ T \ S, e i) + (∑ i ∈ S ∩ T, e i) := by
    calc (∑ i ∈ T, e i) = (∑ i ∈ (T \ S) ∪ (T ∩ S), e i) :=
          Finset.sum_congr (Finset.sdiff_union_inter T S).symm (fun _ _ => rfl)
      _ = (∑ i ∈ T \ S, e i) + (∑ i ∈ T ∩ S, e i) :=
          Finset.sum_union (Finset.disjoint_sdiff_inter T S)
      _ = (∑ i ∈ T \ S, e i) + (∑ i ∈ S ∩ T, e i) := by rw [Finset.inter_comm]
  rw [hsplitS, hsplitT]
  have hequiv : ((S \ T) : Finset n) ≃ ((T \ S) : Finset n) := Finset.equivOfCardEq hcardAB
  have hle : (∑ j ∈ S \ T, e j) ≤ (∑ i ∈ T \ S, e i) := by
    rw [← Finset.sum_coe_sort (S \ T) (fun i => e i), ← Finset.sum_coe_sort (T \ S) (fun i => e i)]
    calc (∑ j : (S \ T : Finset n), e j.val)
        ≤ (∑ j : (S \ T : Finset n), e (hequiv j).val) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hjS : j.val ∈ S \ T := j.property
          have hσ : (hequiv j).val ∈ T \ S := (hequiv j).property
          exact hdom _ (Finset.mem_sdiff.1 hσ).1 _ (Finset.mem_sdiff.1 hjS).2
      _ = (∑ i : (T \ S : Finset n), e i.val) :=
        Fintype.sum_equiv hequiv (fun j => e (hequiv j).val) (fun i => e i.val) (fun _ => rfl)
  linarith



/-- **Усечение + квантование.** Если сохранённые моды спектра квантованы с ошибкой
`δ` (`δ i = 0` вне `T`), то полная ошибка восстановления `x' = Uᴴ (y' + δ)` равна
энергии отброшенных мод плюс сумма `|δ i|²` по `T`; при `|δ i| ≤ ε` она не превосходит
`Σ_{i∉T}|y i|² + |T|·ε²`. Энергия записана как вещественная часть `Σ conj·`. -/
theorem spectral_truncation_quant {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hU : Uᴴ * U = 1) (x : n → ℂ) (T : Finset n)
    (δ : n → ℂ) (hδ : ∀ i, i ∉ T → δ i = 0) (ε : ℝ) (hε : ∀ i ∈ T, ‖δ i‖ ≤ ε) :
    (∑ i, (starRingEnd ℂ (x i - (Uᴴ *ᵥ (fun i => (if i ∈ T then (U *ᵥ x) i else 0) + δ i)) i))
        * (x i - (Uᴴ *ᵥ (fun i => (if i ∈ T then (U *ᵥ x) i else 0) + δ i)) i)).re
      ≤ (∑ i, (if i ∈ T then (0:ℝ) else ‖(U *ᵥ x) i‖ ^ 2)) + (T.card : ℝ) * ε ^ 2 := by
  classical
  have hU' : U * Uᴴ = 1 := (Matrix.mul_eq_one_comm_of_card_eq n n ℂ rfl).mp hU
  have hUh : (Uᴴ)ᴴ * Uᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hU'
  have hback : Uᴴ *ᵥ (U *ᵥ x) = x := by rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  have hn2 : ∀ z : ℂ, ‖z‖ ^ 2 = (starRingEnd ℂ z) * z := fun z => (Complex.conj_mul' z).symm
  set v : n → ℂ := (U *ᵥ x) - (fun i => (if i ∈ T then (U *ᵥ x) i else 0) + δ i) with hv
  have hdiff : (fun i => x i - (Uᴴ *ᵥ (fun i => (if i ∈ T then (U *ᵥ x) i else 0) + δ i)) i)
      = Uᴴ *ᵥ v := by
    rw [hv, Matrix.mulVec_sub, hback]
    rfl
  have hP := unitary_preserves_energy Uᴴ hUh v
  rw [← hdiff] at hP
  simp only [Pi.sub_apply] at hP
  rw [hP]
  simp only [hv, Pi.sub_apply]
  have hpt : ∀ i, (starRingEnd ℂ ((U *ᵥ x) i - ((if i ∈ T then (U *ᵥ x) i else 0) + δ i)))
      * ((U *ᵥ x) i - ((if i ∈ T then (U *ᵥ x) i else 0) + δ i))
      = (if i ∈ T then (starRingEnd ℂ (δ i)) * δ i
          else (starRingEnd ℂ ((U *ᵥ x) i)) * (U *ᵥ x) i) := by
    intro i
    simp only [map_sub, map_add]
    by_cases h : i ∈ T
    · rw [if_pos h, if_pos h]
      ring
    · rw [if_neg h, if_neg h, hδ i h, map_zero]
      ring
  rw [Finset.sum_congr rfl fun i _ => hpt i, Complex.re_sum]
  have hre : ∀ z : ℂ, ((starRingEnd ℂ z) * z).re = ‖z‖ ^ 2 := by
    intro z
    rw [Complex.sq_norm, ← Complex.normSq_eq_conj_mul_self]
    exact Complex.ofReal_re _
  -- раскрываем re по развилке if по точкам
  have hreif : ∀ i, (if i ∈ T then (starRingEnd ℂ (δ i)) * δ i
        else (starRingEnd ℂ ((U *ᵥ x) i)) * (U *ᵥ x) i).re
      = (if i ∈ T then ‖δ i‖ ^ 2 else ‖(U *ᵥ x) i‖ ^ 2) := by
    intro i
    by_cases h : i ∈ T
    · rw [if_pos h, if_pos h, hre]
    · rw [if_neg h, if_neg h, hre]
  rw [Finset.sum_congr rfl fun i _ => hreif i]
  -- Σ (if i∈T then ‖δ i‖² else ‖y i‖²) ≤ Σ (if i∈T then ε² else ‖y i‖²) = Σ_{i∉T}‖y i‖² + |T|·ε²
  calc (∑ i, (if i ∈ T then ‖δ i‖ ^ 2 else ‖(U *ᵥ x) i‖ ^ 2))
      ≤ (∑ i, (if i ∈ T then ε ^ 2 else ‖(U *ᵥ x) i‖ ^ 2)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases h : i ∈ T
        · rw [if_pos h, if_pos h]
          have ha : 0 ≤ ‖δ i‖ := norm_nonneg _
          have hab : ‖δ i‖ ≤ ε := hε i h
          have hmul : 0 ≤ ‖δ i‖ * (ε - ‖δ i‖) := mul_nonneg ha (sub_nonneg.mpr hab)
          nlinarith
        · rw [if_neg h, if_neg h]
    _ = (∑ i, (if i ∈ T then (0:ℝ) else ‖(U *ᵥ x) i‖ ^ 2)) + (T.card : ℝ) * ε ^ 2 := by
      rw [Finset.sum_ite (fun i => ε ^ 2) (fun i => ‖(U *ᵥ x) i‖ ^ 2),
        Finset.sum_ite (fun i => (0:ℝ)) (fun i => ‖(U *ᵥ x) i‖ ^ 2)]
      have hfeq : Finset.univ.filter (fun i => i ∈ T) = T := by ext i; simp
      have hT : (∑ i ∈ Finset.univ.filter (fun i => i ∈ T), ε ^ 2) = (T.card : ℝ) * ε ^ 2 := by
        rw [hfeq, Finset.sum_const, nsmul_eq_mul]
      rw [hT]
      have h0 : (∑ i ∈ Finset.univ.filter (fun i => i ∈ T), (0:ℝ)) = 0 := by simp
      rw [h0, zero_add]
      ring



end Hagi.Optimization.GershgorinRayleigh
