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

section GDN2Recursion

variable {d : Type} [Fintype d] [DecidableEq d]

/-- **Оператор забывания GDN-2 не растягивает (β ∈ [0, 2], ‖k‖ = 1).** Для вектора `k`
единиичной нормы: `(I − β·kkᵀ)y = y − β·(k·y)·k`, и
`‖(I − βkkᵀ)y‖² = ‖y‖² − β(2−β)(k·y)² ≤ ‖y‖²` при `β ∈ [0,2]`. Поэтому рекурсия
`M_t = α(I − βkkᵀ)M_{t−1} + βkvᵀ` при `0 ≤ α ≤ 1` даёт `‖M_t‖ ≤ α‖M_{t−1}‖ + β‖v‖`:
ограничение `β < 1.9` (HAGI_GDN_BETA2 запись в (0, 2)) корректно — при `β ≤ 2` проекторная
часть не растёт. -/
theorem gdn2_forget_nonexpansive (k y : d → ℝ) (hk : k ⬝ᵥ k = 1) (β : ℝ)
    (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) :
    (fun i => y i - β * (k ⬝ᵥ y) * k i) ⬝ᵥ (fun i => y i - β * (k ⬝ᵥ y) * k i) ≤ y ⬝ᵥ y := by
  have hexpand : (fun i => y i - β * (k ⬝ᵥ y) * k i) ⬝ᵥ (fun i => y i - β * (k ⬝ᵥ y) * k i)
      = y ⬝ᵥ y - β * (2 - β) * (k ⬝ᵥ y) ^ 2 := by
    simp only [dotProduct]
    have h1 : ∀ i, (y i - β * (∑ j, k j * y j) * k i) * (y i - β * (∑ j, k j * y j) * k i)
        = y i * y i - 2 * β * (∑ j, k j * y j) * (k i * y i)
          + β ^ 2 * (∑ j, k j * y j) ^ 2 * (k i * k i) := by
      intro i
      ring
    have hkk : (∑ i, k i * k i) = 1 := hk
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hkk]
    ring
  rw [hexpand]
  have hcoef : 0 ≤ β * (2 - β) := mul_nonneg hβ0 (by linarith)
  have hsquare : 0 ≤ (k ⬝ᵥ y) ^ 2 := sq_nonneg _
  nlinarith

/-- **Стационарная граница** (итерация при `α < 1`): если `‖M_t‖ ≤ α‖M_{t−1}‖ + c` на каждом
шаге и `‖M_0‖ ≤ B`, то `‖M_t‖ ≤ B + c/(1−α)`. -/
theorem gdn2_stationary_bound (a c B : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (hB : 0 ≤ B)
    (hc : 0 ≤ c) (T : ℕ) (M : ℕ → ℝ) (hM0 : M 0 ≤ B)
    (hstep : ∀ t, M (t + 1) ≤ a * M t + c) :
    M T ≤ B + c / (1 - a) := by
  have hpos : 0 < 1 - a := by linarith
  have hmain : ∀ t, M t ≤ a ^ t * B + c * (1 - a ^ t) / (1 - a) := by
    intro t
    induction t with
    | zero => simp [hM0]
    | succ t ih =>
      have hage : 0 ≤ a ^ t := pow_nonneg ha0 t
      calc M (t + 1) ≤ a * M t + c := hstep t
        _ ≤ a * (a ^ t * B + c * (1 - a ^ t) / (1 - a)) + c :=
              add_le_add (mul_le_mul_of_nonneg_left ih ha0) (le_refl c)
        _ = a ^ (t + 1) * B + c * (1 - a ^ (t + 1)) / (1 - a) := by
              rw [pow_succ]
              have hpos' : (1 - a) ≠ 0 := by linarith
              field_simp [hpos']
              ring
  have hle : c * (1 - a ^ T) / (1 - a) ≤ c / (1 - a) := by
    rw [div_le_div_iff₀ hpos hpos]
    have : 0 ≤ a ^ T := pow_nonneg ha0 T
    nlinarith [mul_nonneg hc this]
  have h2 : a ^ T * B ≤ B := by
    calc a ^ T * B ≤ 1 * B := mul_le_mul_of_nonneg_right (pow_le_one₀ ha0 ha1.le) hB
      _ = B := one_mul _
  linarith [hmain T, hle, h2]

end GDN2Recursion

section Net2Widen

/-- **Net2Net-invariance forget-оператора GDN2 при widen d → d+1.** При расширении
состояния нулём (`k' = snoc k 0`, `y' = snoc y 0`) обновление забывания на расширенном
состоянии равно расширенному обновлению: `(I − βkkᵀ)` на новых осях тождественно.
Следовательно widen памяти d_h (Net2Widen) сохраняет функцию: CE до/после равны,
‖M‖-оценки переносятся (14e). -/
theorem gdn2_forget_pad_invariant (d : ℕ) (k y : Fin d → ℝ) (β : ℝ) :
    Fin.snoc (fun i : Fin d => y i - β * (k ⬝ᵥ y) * k i) (0 : ℝ)
      = fun i : Fin (d + 1) => Fin.snoc (α := fun _ => ℝ) y 0 i - β * (Fin.snoc (α := fun _ => ℝ) k 0 ⬝ᵥ Fin.snoc (α := fun _ => ℝ) y 0)
          * Fin.snoc (α := fun _ => ℝ) k 0 i := by
  have hdot : Fin.snoc (α := fun _ => ℝ) k 0 ⬝ᵥ Fin.snoc (α := fun _ => ℝ) y 0 = k ⬝ᵥ y := by
    simp [dotProduct, Fin.sum_univ_castSucc]
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro j
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, hdot]

/-- **Net2Shrink: усечение расширенного состояния (проекция на первые d осей). -/
noncomputable def shrink {d : ℕ} (k' : Fin (d + 1) → ℝ) : Fin d → ℝ :=
  fun i => k' i.castSucc

/-- **Widen → Shrink — тождество (roundtrip).** `shrink (snoc k 0) = k`: обнуление новых
осей возвращает исходное состояние точно. Поэтому rollback widen'а при
`widen_paid.ok = False` (14p: dE < 2·λ_B·δB) бесплатен по функции: CE и ‖M‖-оценки (14e)
возвращаются к до-widen значениям, Ψ₄ — к исходному (минус уже потраченные биты обучения). -/
theorem widen_shrink_roundtrip {d : ℕ} (k : Fin d → ℝ) :
    shrink (Fin.snoc (α := fun _ => ℝ) k 0) = k := by
  funext i
  exact Fin.snoc_castSucc (α := fun _ => ℝ) 0 k i

/-- **Shrink forget-обновления = forget-обновление shrink (коммутация с 14l)** при
нулевой новой компоненте ключа `k' (last) = 0` — то есть до добавления новых ключей. -/
theorem shrink_forget_commute {d : ℕ} (k' y' : Fin (d + 1) → ℝ) (β : ℝ)
    (hlast : k' (Fin.last d) = 0) :
    shrink (fun i => y' i - β * (k' ⬝ᵥ y') * k' i)
      = fun i => shrink y' i - β * (shrink k' ⬝ᵥ shrink y') * shrink k' i := by
  have hdot : shrink k' ⬝ᵥ shrink y' = k' ⬝ᵥ y' := by
    simp [dotProduct, shrink, Fin.sum_univ_castSucc, hlast]
  funext i
  simp only [shrink, dotProduct, Fin.sum_univ_castSucc, hlast, mul_zero, add_zero]
  simp [hdot]

section LyapunovHorizon

/-- **Горизонт Ляпунова (предел предсказуемости).** Если развёртка состояния имеет локальный
показатель Ляпунова `λ`: каждая ошибка состояния за шаг растёт не более чем в `e^λ` раз
(`‖δx_{t+1}‖ ≤ e^λ·‖δx_t‖`), то из начальной ошибки `ε₀` (квантование/измерение)
`‖δx_t‖ ≤ ε₀·e^{λt}`. Для допуска `Δ` точечный прогноз возможен лишь до
`t ≤ ln(Δ/ε₀)/λ` — логарифмический выигрыш от точности: удвоение бит даёт `+ln 2/λ` шагов.
За горизонтом — только вероятностный макро-прогноз (Multi-Scale Horizon Gate). -/
theorem lyapunov_error_growth (δ : ℕ → ℝ) (lam : ℝ) (hlam : 0 ≤ lam)
    (hstep : ∀ t, δ (t + 1) ≤ Real.exp lam * δ t) (h0 : 0 ≤ δ 0) (t : ℕ) :
    δ t ≤ Real.exp lam ^ t * δ 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc δ (t + 1) ≤ Real.exp lam * δ t := hstep t
      _ ≤ Real.exp lam * (Real.exp lam ^ t * δ 0) :=
        mul_le_mul_of_nonneg_left ih (Real.exp_nonneg lam)
      _ = Real.exp lam ^ (t + 1) * δ 0 := by ring

/-- **Горизонт прогноза: при `ε₀·e^{λt} ≤ Δ` ошибка остаётся в допуске; при `λ > 0`
`t ≤ ln(Δ/ε₀)/λ`.** Удвоение бит состояния (ε₀ → ε₀/2) отодвигает горизонт на `ln 2/λ` шагов. -/
theorem lyapunov_horizon (δ : ℕ → ℝ) (lam ε₀ Δ : ℝ)
    (hlam : 0 < lam) (hε : 0 < ε₀)
    (hstep : ∀ t, δ (t + 1) ≤ Real.exp lam * δ t) (hδ0 : 0 ≤ δ 0) (h0 : δ 0 ≤ ε₀) (t : ℕ)
    (ht : (t : ℝ) ≤ Real.log (Δ / ε₀) / lam) (hΔpos : 0 < Δ) :
    δ t ≤ Δ := by
  have hg := lyapunov_error_growth δ lam hlam.le hstep hδ0 t
  have hexp : Real.exp lam ^ t = Real.exp ((t : ℝ) * lam) := by
    rw [← Real.exp_nsmul]; simp
  have hlog : lam * (t : ℝ) ≤ Real.log (Δ / ε₀) := by
    have := ht
    rw [le_div_iff₀ hlam] at this
    linarith
  have h2 : Real.exp lam ^ t ≤ Real.exp (Real.log (Δ / ε₀)) := by
    rw [hexp]
    exact Real.exp_le_exp.2 (by linarith [hlog])
  rw [Real.exp_log (div_pos hΔpos hε)] at h2
  have h3 : Real.exp lam ^ t * ε₀ ≤ (Δ / ε₀) * ε₀ :=
    mul_le_mul_of_nonneg_right h2 hε.le
  rw [div_mul_cancel₀ _ hε.ne'] at h3
  have hg' : δ t ≤ Real.exp lam ^ t * ε₀ :=
    hg.trans (mul_le_mul_of_nonneg_left h0 (pow_nonneg (Real.exp_nonneg lam) t))
  linarith [hg', h3]

end LyapunovHorizon

/-- Циклический сдвиг состояния по модулю ширины: `sh d s x j = x ((j + s) % d)`. -/
def shiftMod (d s : ℕ) (x : ℕ → ℝ) : ℕ → ℝ := fun j => x ((j + s) % d)

/-- Расширение нулями: `pad d x j = x j` при `j < d`, иначе `0`. -/
def pad (d : ℕ) (x : ℕ → ℝ) : ℕ → ℝ := fun j => if j < d then x j else 0

/-- **Наивный widen ломает глобальный циклический сдвиг:** `d = 3`, `s = 1`, `x = e₀`:
`shift_3 x = e₂`, а `shift_4 (pad x) = e₃ ≠ pad (shift_3 x)` — нули новых осей
вмешиваются в цикл, старые координаты уходят на другие позиции. -/
theorem widen_breaks_shiftMod :
    pad 3 (shiftMod 3 1 (fun j => if j = 0 then (1:ℝ) else 0)) 3 = 0 ∧
    shiftMod 4 1 (pad 3 (fun j => if j = 0 then (1:ℝ) else 0)) 3 = 1 := by
  norm_num [shiftMod, pad]

/-- Блочно-изометрический сдвиг: внутри каждого блока, `i` читает `i + s`. -/
def shiftBlockB {nb B : ℕ} [NeZero B] (s : ℕ) (x : Fin nb → Fin B → ℝ) : Fin nb → Fin B → ℝ :=
  fun b i => x b ⟨(i + s) % B, Nat.mod_lt _ (NeZero.pos B)⟩

/-- Расширение на один нулевой блок. -/
def padBlock {nb B : ℕ} (x : Fin nb → Fin B → ℝ) : Fin (nb + 1) → Fin B → ℝ :=
  fun b i => if h : b.val < nb then x ⟨b.val, h⟩ i else 0

/-- **Блочный сдвиг переносится widen'ом на целый блок:** на старых блоках
`shift (pad x) = shift x`, на новом блоке — `0`. Изометрия (`‖x‖` сохраняется)
и равенство логитов при widen не зависят от `nb`. -/
theorem widen_keeps_shiftBlockB {nb B : ℕ} [NeZero B] (s : ℕ) (x : Fin nb → Fin B → ℝ) :
    ∀ b i, shiftBlockB s (padBlock x) b i = if h : b.val < nb then shiftBlockB s x ⟨b.val, h⟩ i else 0 := by
  intro b i
  unfold shiftBlockB padBlock
  split <;> rfl



end Net2Widen

section ForgetRankK

variable {k d : Type} [Fintype k] [Fintype d] [DecidableEq k] [DecidableEq d]

/-- `(A *ᵥ y) ⬝ᵥ z = y ⬝ᵥ (Aᵀ *ᵥ z)`. -/
theorem mulVec_dotProduct' {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (y : n → ℝ)
    (z : m → ℝ) :
    (A *ᵥ y) ⬝ᵥ z = y ⬝ᵥ (Aᵀ *ᵥ z) := by
  rw [dotProduct_comm (A *ᵥ y) z, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]

/-- `P = I − UᵀU` — проектор: `P · (UᵀU) = 0`, `Pᵀ = P`, `P·P = P`. -/
theorem proj_mul_UTU (U : Matrix k d ℝ) (hU : U * Uᵀ = 1) :
    ((1 : Matrix d d ℝ) - Uᵀ * U) * (Uᵀ * U) = 0 := by
  have hQQ : (Uᵀ * U) * (Uᵀ * U) = Uᵀ * U := by
    have h : Uᵀ * U * (Uᵀ * U) = Uᵀ * (U * Uᵀ) * U := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc U Uᵀ U]
    rw [h, hU, Matrix.mul_one]
  rw [Matrix.sub_mul, Matrix.one_mul, hQQ, sub_self]

theorem proj_transpose (U : Matrix k d ℝ) : ((1 : Matrix d d ℝ) - Uᵀ * U)ᵀ = (1 : Matrix d d ℝ) - Uᵀ * U := by
  simp [Matrix.transpose_sub, Matrix.transpose_mul]

theorem proj_idem (U : Matrix k d ℝ) (hU : U * Uᵀ = 1) :
    ((1 : Matrix d d ℝ) - Uᵀ * U) * ((1 : Matrix d d ℝ) - Uᵀ * U) = (1 : Matrix d d ℝ) - Uᵀ * U := by
  have hQQ : (Uᵀ * U) * (Uᵀ * U) = Uᵀ * U := by
    have h : Uᵀ * U * (Uᵀ * U) = Uᵀ * (U * Uᵀ) * U := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc U Uᵀ U]
    rw [h, hU, Matrix.mul_one]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, hQQ]
  rw [Matrix.mul_one]
  module

/-- **Идемпотентность в скалярном произведении:** `(Py)·(Py) = y·(Py)` для `P = I − UᵀU`. -/
theorem proj_self_dot (U : Matrix k d ℝ) (hU : U * Uᵀ = 1) (y : d → ℝ) :
    (((1 : Matrix d d ℝ) - Uᵀ * U) *ᵥ y) ⬝ᵥ (((1 : Matrix d d ℝ) - Uᵀ * U) *ᵥ y)
      = y ⬝ᵥ (((1 : Matrix d d ℝ) - Uᵀ * U) *ᵥ y) := by
  rw [mulVec_dotProduct', proj_transpose, Matrix.mulVec_mulVec, proj_idem U hU]

/-- **Ортогональность:** `(Py)·((UᵀU)y) = 0`. -/
theorem proj_orth (U : Matrix k d ℝ) (hU : U * Uᵀ = 1) (y : d → ℝ) :
    (((1 : Matrix d d ℝ) - Uᵀ * U) *ᵥ y) ⬝ᵥ ((Uᵀ * U) *ᵥ y) = 0 := by
  rw [mulVec_dotProduct', proj_transpose, Matrix.mulVec_mulVec, proj_mul_UTU U hU,
    Matrix.zero_mulVec]
  simp [dotProduct]

/-- **Ранг-k сжатие при `β ∈ [0,2]` (объединяет `specNorm_projector_le_one` (β = 1, ранг k) и
`gdn2_forget_nonexpansive` (ранг 1, β ∈ [0,2])):** для `U Uᵀ = I_k`
`(I − βUᵀU)y · (I − βUᵀU)y = ‖Py‖² + (1−β)²·(Uy)·(Uy) ≤ y·y`, где `P = I − UᵀU`. -/
theorem gdn2_forget_rank_k_sq (U : Matrix k d ℝ) (hU : U * Uᵀ = 1) (y : d → ℝ) (β : ℝ) :
    ((1 : Matrix d d ℝ) - β • (Uᵀ * U)) *ᵥ y ⬝ᵥ ((1 : Matrix d d ℝ) - β • (Uᵀ * U)) *ᵥ y
      = (((1 : Matrix d d ℝ) - Uᵀ * U) *ᵥ y) ⬝ᵥ (((1 : Matrix d d ℝ) - Uᵀ * U) *ᵥ y)
        + (1 - β) ^ 2 * ((U *ᵥ y) ⬝ᵥ (U *ᵥ y)) := by
  -- разложение (I − βUᵀU)y = P y + (1−β)(UᵀU)y
  have hsplit : ((1 : Matrix d d ℝ) - β • (Uᵀ * U)) *ᵥ y
      = ((1 : Matrix d d ℝ) - Uᵀ * U) *ᵥ y + (1 - β) • ((Uᵀ * U) *ᵥ y) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, add_comm]
    ext i
    have hite : ∀ x, (if i = x then (1:ℝ) else 0) * y x = if i = x then y x else 0 := by
      intro x; by_cases h : i = x <;> simp [h]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, Matrix.one_apply, Matrix.sub_apply]
    rw [Finset.sum_congr rfl (fun x _ => sub_mul ((if i = x then (1:ℝ) else 0)) ((Uᵀ * U) i x) (y x)),
      Finset.sum_sub_distrib, Finset.sum_congr rfl (fun x _ => hite x)]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  rw [hsplit]
  have hexpand : ∀ (a b : d → ℝ) (c : ℝ),
      (a + c • b) ⬝ᵥ (a + c • b) = a ⬝ᵥ a + 2 * c * (a ⬝ᵥ b) + c ^ 2 * (b ⬝ᵥ b) := by
    intro a b c
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct, add_mul, mul_add]
    have hcongr : ∀ i, a i * a i + c * b i * a i + (a i * (c * b i) + c * b i * (c * b i))
        = a i * a i + 2 * c * (a i * b i) + c ^ 2 * (b i * b i) := fun i => by ring
    rw [Finset.sum_congr rfl (fun i _ => hcongr i), Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hexpand, proj_orth U hU y]
  ring
  -- (UᵀU)y · (UᵀU)y = y·((UᵀU)(UᵀU)y) = y·((UᵀU)y) = (Uy)·(Uy)
  have hQQ : (Uᵀ * U) * (Uᵀ * U) = Uᵀ * U := by
    have h : Uᵀ * U * (Uᵀ * U) = Uᵀ * (U * Uᵀ) * U := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc U Uᵀ U]
    rw [h, hU, Matrix.mul_one]
  have hQT : (Uᵀ * U)ᵀ = Uᵀ * U := by simp [Matrix.transpose_mul]
  have hUTU : (Uᵀ * U) *ᵥ y = Uᵀ *ᵥ (U *ᵥ y) := (Matrix.mulVec_mulVec y Uᵀ U).symm
  have hnormUTU : ((Uᵀ * U) *ᵥ y) ⬝ᵥ ((Uᵀ * U) *ᵥ y) = (U *ᵥ y) ⬝ᵥ (U *ᵥ y) := by
    rw [mulVec_dotProduct' (Uᵀ * U) y ((Uᵀ * U) *ᵥ y), hQT, Matrix.mulVec_mulVec, hQQ, hUTU]
    rw [dotProduct_comm y (Uᵀ *ᵥ U *ᵥ y), mulVec_dotProduct' Uᵀ (U *ᵥ y) y, Matrix.transpose_transpose]
  rw [hnormUTU]

/-- **Ранг-k оператор забывания не расширяет:** `β ∈ [0,2]` ⇒ `‖(I − βUᵀU)y‖² ≤ ‖y‖²`. -/
theorem gdn2_forget_rank_k_nonexpansive (U : Matrix k d ℝ) (hU : U * Uᵀ = 1) (y : d → ℝ) (β : ℝ)
    (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) :
    ((1 : Matrix d d ℝ) - β • (Uᵀ * U)) *ᵥ y ⬝ᵥ ((1 : Matrix d d ℝ) - β • (Uᵀ * U)) *ᵥ y
      ≤ y ⬝ᵥ y := by
  rw [gdn2_forget_rank_k_sq U hU y β, projector_dot_sq U hU y]
  have h2 : (1 - β) ^ 2 ≤ 1 := by nlinarith
  have hnn : 0 ≤ (U *ᵥ y) ⬝ᵥ (U *ᵥ y) := by
    unfold dotProduct
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h2 hnn]

end ForgetRankK


/-- **Безцикловое ядро GDN-2:** для `U Uᵀ = I_k` и `β ∈ ℝ` оператор забывания
`I − βUᵀU` на `m` шагов равен `P + (1−β)^m Q`, где `P = I − UᵀU`, `Q = UᵀU` — проекторы с
`P Q = 0`, `Q P = 0`. Рекурсия длины `T` заменяется двумя матричными произведениями
(`h − β(h Uᵀ)U` — `O(T·d·k)`), что даёт переключение ядра по T. -/
theorem gdn2_forget_pow {k d : Type} [Fintype k] [Fintype d] [DecidableEq k] [DecidableEq d]
    (U : Matrix k d ℝ) (hU : U * Uᵀ = 1) (β : ℝ) (m : ℕ) :
    ((1 : Matrix d d ℝ) - β • (Uᵀ * U)) ^ m
      = ((1 : Matrix d d ℝ) - Uᵀ * U) + (1 - β) ^ m • (Uᵀ * U) := by
  have hQ : (Uᵀ * U) * (Uᵀ * U) = Uᵀ * U := by
    have h : Uᵀ * U * (Uᵀ * U) = Uᵀ * (U * Uᵀ) * U := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc U Uᵀ U]
    rw [h, hU, Matrix.mul_one]
  have hPQ : ((1 : Matrix d d ℝ) - Uᵀ * U) * (Uᵀ * U) = 0 := proj_mul_UTU U hU
  have hQP : (Uᵀ * U) * ((1 : Matrix d d ℝ) - Uᵀ * U) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hQ, sub_self]
  have hmul : ∀ c β' : ℝ, ((1 : Matrix d d ℝ) - c • (Uᵀ * U)) * ((1 : Matrix d d ℝ) - β' • (Uᵀ * U))
      = (1 : Matrix d d ℝ) - (c + β' - c * β') • (Uᵀ * U) := by
    intro c β'
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, hQ, smul_eq_mul]
    module
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : ((1 : Matrix d d ℝ) - Uᵀ * U) + (1 - β) ^ m • (Uᵀ * U)
        = (1 : Matrix d d ℝ) - (1 - (1 - β) ^ m) • (Uᵀ * U) := by
      module
    rw [pow_succ, ih]
    have hl : ((1 : Matrix d d ℝ) - Uᵀ * U) + (1 - β) ^ m • (Uᵀ * U)
        = (1 : Matrix d d ℝ) - (1 - (1 - β) ^ m) • (Uᵀ * U) := hsplit
    conv_lhs => rw [hl]
    rw [hmul,
      show (1 - β) ^ (m + 1) = (1 - β) * (1 - β) ^ m from by ring]
    have hc : ((1 - (1 - β) ^ m) + β - (1 - (1 - β) ^ m) * β) = 1 - (1 - β) * (1 - β) ^ m := by ring
    rw [hc]
    module


/-- Шаг забывания GDN-2 как функция ключа: `F k y = y − β·(k·y)·k`. -/
noncomputable def gdn2Step {d : Type} [Fintype d] (β : ℝ) (k y : d → ℝ) : d → ℝ :=
  y - (β * (k ⬝ᵥ y)) • k

/-- **Разложение Якоби шага GDN-2 по ключу: точное.** При возмущении `k ↦ k + h`
`F(k+h)y − F(k)y = −β·(J(h) + r(h))`, где линейная часть `J(h) = (k·y)·h + (h·y)·k`
— вклад рекуррентной ветви в якобиан выхода по W_k, а остаток `r(h) = (h·y)·h`
— второго порядка по `h`. -/
theorem gdn2Step_key_jvp_decomp {d : Type} [Fintype d] (β : ℝ) (k h y : d → ℝ) :
    gdn2Step β (k + h) y - gdn2Step β k y
      = (-β) • (((k ⬝ᵥ y) • h + (h ⬝ᵥ y) • k) + (h ⬝ᵥ y) • h) := by
  funext i
  simp only [gdn2Step, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
    Pi.add_apply, Finset.sum_add_distrib, add_mul, mul_add]
  ring

/-- **Остаток второго порядка ограничен (Коши–Буняковский):**
`‖(h·y)·h‖² ≤ ‖h‖⁴·‖y‖²`. Вместе с линейной частью `J` — точный мажорант
чувствительности состояния S_gdn к W_k за один шаг развёртки TBPTT (п. 3 отчёта v10). -/
theorem gdn2Step_key_remainder_bound {d : Type} [Fintype d] (h y : d → ℝ) :
    ((h ⬝ᵥ y) • h) ⬝ᵥ ((h ⬝ᵥ y) • h) ≤ (h ⬝ᵥ h) ^ 2 * (y ⬝ᵥ y) := by
  have hcs : (h ⬝ᵥ y) ^ 2 ≤ (h ⬝ᵥ h) * (y ⬝ᵥ y) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => h i) (fun i => y i)
    simpa [dotProduct, sq] using this
  have hid : ((h ⬝ᵥ y) • h) ⬝ᵥ ((h ⬝ᵥ y) • h) = (h ⬝ᵥ y) ^ 2 * (h ⬝ᵥ h) := by
    have hstep : ((h ⬝ᵥ y) • h) ⬝ᵥ ((h ⬝ᵥ y) • h)
        = ∑ i, ((h ⬝ᵥ y) * h i) ^ 2 := by simp [dotProduct, sq]
    have hcomp : ∀ i, (h ⬝ᵥ y * h i) ^ 2 = (h ⬝ᵥ y) ^ 2 * (h i * h i) := fun i => by ring
    rw [hstep, Finset.sum_congr rfl (fun i _ => hcomp i), ← Finset.mul_sum, ← dotProduct]
  have hhh : 0 ≤ h ⬝ᵥ h := Finset.sum_nonneg fun i _ => mul_self_nonneg (h i)
  nlinarith [mul_le_mul_of_nonneg_left hcs hhh]


/-- **Накопление возмущения по окну (сумма TBPTT).** Траектория с аддитивной ошибкой
`e` на каждом шаге (`S (i+1) = F (S i) + e i`) и точная (`T (i+1) = F (T i)`) стартуют
из одного состояния; `F` не expansive. Тогда `‖S m − T m‖ ≤ ∑_{i<m} ‖e i‖`. Для GDN-2:
`F` — шаг забывания (`gdn2_forget_nonexpansive`), `e i` — вклад `gdn2Step_key_jvp_decomp`
с границей `|β|·(‖J‖ + ‖r‖)` из `gdn2Step_key_remainder_bound`; константа растёт линейно
по длине окна `m`, а не экспоненциально. -/
theorem window_error_accum {X : Type*} [NormedAddCommGroup X] (F : X → X)
    (hF : ∀ x y, ‖F x - F y‖ ≤ ‖x - y‖) (e : ℕ → X) (S T : ℕ → X) (hS0 : S 0 = T 0)
    (hS : ∀ i, S (i + 1) = F (S i) + e i) (hT : ∀ i, T (i + 1) = F (T i)) (m : ℕ) :
    ‖S m - T m‖ ≤ ∑ i ∈ Finset.range m, ‖e i‖ := by
  induction m with
  | zero => rw [hS0, sub_self, norm_zero]; exact le_refl _
  | succ m ih =>
    have h1 : S (m + 1) - T (m + 1) = (F (S m) - F (T m)) + e m := by
      rw [hS m, hT m]; abel
    rw [h1, Finset.sum_range_succ]
    exact (norm_add_le _ _).trans ((add_le_add (hF (S m) (T m)) (le_refl _)).trans (add_le_add_left ih _))


/-- **Чувствительность шага записи GDN-2 к значению — точная и линейная.** Шаг записи
`S ↦ S + v·kᵀ` (векторно: `y ↦ y + (v·s)·k` для читающего скаляра `s`) линеен по `v`:
`G (v + h) − G v = (h·s)·k`, остатка второго порядка нет. Квадрат нормы —
`(h·s)²·‖k‖² ≤ ‖h‖²·‖s‖²·‖k‖²` (Коши–Буняковский): вклад по матрице значений за шаг ограничен
`‖h‖·‖s‖·‖k‖`, и по окну (`window_error_accum`) растёт линейно. -/
theorem gdn2Write_value_jvp {d : Type} [Fintype d] (v h s k : d → ℝ) :
    (fun i => (v + h) ⬝ᵥ s * k i) - (fun i => v ⬝ᵥ s * k i) = (h ⬝ᵥ s) • k := by
  funext i
  simp only [Pi.add_apply, dotProduct, Pi.sub_apply, Finset.sum_add_distrib, Pi.smul_apply,
    smul_eq_mul, add_mul]
  ring

theorem gdn2Write_value_bound {d : Type} [Fintype d] (h s k : d → ℝ) :
    ((h ⬝ᵥ s) • k) ⬝ᵥ ((h ⬝ᵥ s) • k) ≤ (h ⬝ᵥ h) * ((s ⬝ᵥ s) * (k ⬝ᵥ k)) := by
  have hcs : (h ⬝ᵥ s) ^ 2 ≤ (h ⬝ᵥ h) * (s ⬝ᵥ s) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => h i) (fun i => s i)
    simpa [dotProduct, sq] using this
  have hid : ((h ⬝ᵥ s) • k) ⬝ᵥ ((h ⬝ᵥ s) • k) = (h ⬝ᵥ s) ^ 2 * (k ⬝ᵥ k) := by
    have hstep : ((h ⬝ᵥ s) • k) ⬝ᵥ ((h ⬝ᵥ s) • k) = ∑ i, ((h ⬝ᵥ s) * k i) ^ 2 := by
      simp [dotProduct, sq]
    have hcomp : ∀ i, (h ⬝ᵥ s * k i) ^ 2 = (h ⬝ᵥ s) ^ 2 * (k i * k i) := fun i => by ring
    rw [hstep, Finset.sum_congr rfl (fun i _ => hcomp i), ← Finset.mul_sum, ← dotProduct]
  have hk : 0 ≤ k ⬝ᵥ k := Finset.sum_nonneg fun i _ => mul_self_nonneg (k i)
  nlinarith [mul_le_mul_of_nonneg_left hcs hk]


/-! ### Склейка шага GDN-2 с накоплением по окну -/

/-- **Шаг забывания GDN-2 как отображение `EuclideanSpace`.** -/
noncomputable def gdn2StepE {d : Type} [Fintype d] (β : ℝ) (k : d → ℝ) :
    EuclideanSpace ℝ d → EuclideanSpace ℝ d :=
  fun x => WithLp.toLp 2 (gdn2Step β k (WithLp.ofLp x))

/-- **Шаг забывания не expansive в ℓ²** — перенос `gdn2_forget_nonexpansive` на
`EuclideanSpace`: `‖F x − F y‖ ≤ ‖x − y‖` при `‖k‖ = 1`, `0 ≤ β ≤ 2`. -/
theorem gdn2StepE_nonexpansive {d : Type} [Fintype d] [DecidableEq d] (β : ℝ) (k : d → ℝ)
    (hk : k ⬝ᵥ k = 1) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (x y : EuclideanSpace ℝ d) :
    ‖gdn2StepE β k x - gdn2StepE β k y‖ ≤ ‖x - y‖ := by
  have hdiff : gdn2StepE β k x - gdn2StepE β k y
      = WithLp.toLp 2 (gdn2Step β k (WithLp.ofLp x) - gdn2Step β k (WithLp.ofLp y)) := by
    simp [gdn2StepE, sub_eq_add_neg, WithLp.toLp_add, WithLp.toLp_neg]
  have hlin : gdn2Step β k (WithLp.ofLp x) - gdn2Step β k (WithLp.ofLp y)
      = gdn2Step β k (WithLp.ofLp x - WithLp.ofLp y) := by
    funext i
    simp only [gdn2Step, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
      Pi.sub_apply, Finset.sum_sub_distrib, sub_mul, mul_sub]
    ring
  rw [hdiff, hlin]
  have h := gdn2_forget_nonexpansive k (WithLp.ofLp x - WithLp.ofLp y) hk β hβ0 hβ2
  have h' : (gdn2Step β k (WithLp.ofLp x - WithLp.ofLp y)) ⬝ᵥ
      (gdn2Step β k (WithLp.ofLp x - WithLp.ofLp y))
      ≤ (WithLp.ofLp x - WithLp.ofLp y) ⬝ᵥ (WithLp.ofLp x - WithLp.ofLp y) := by
    simp only [gdn2Step, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dotProduct] at h ⊢
    exact h
  rw [show (x - y : EuclideanSpace ℝ d) = WithLp.toLp 2 (x.ofLp - y.ofLp) by
      simp [sub_eq_add_neg, WithLp.toLp_add, WithLp.toLp_neg]]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hu : ∀ u : d → ℝ, ‖(WithLp.toLp 2 u : EuclideanSpace ℝ d)‖ ^ 2 = u ⬝ᵥ u := by
    intro u
    rw [EuclideanSpace.norm_eq]
    simp only [WithLp.toLp_ofLp, Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (u i))]
    simp [dotProduct, sq]
  rw [hu, hu]
  exact h'


/-- **Точная identity распада строки (GDN-2, аудит «Открытие 1»).** При `‖k‖ = 1`:
`‖y − β(k·y)k‖² = ‖y‖² − β(2−β)(k·y)²`. -/
theorem gdn2_forget_row_identity {d : Type} [Fintype d] (β : ℝ) (k y : d → ℝ)
    (hk : k ⬝ᵥ k = 1) :
    ∑ i, (gdn2Step β k y i) ^ 2 = (∑ i, y i ^ 2) - β * (2 - β) * (k ⬝ᵥ y) ^ 2 := by
  have hexp : ∀ i, (gdn2Step β k y i) ^ 2
      = y i ^ 2 - 2 * β * (k ⬝ᵥ y) * y i * k i + β ^ 2 * (k ⬝ᵥ y) ^ 2 * k i ^ 2 := by
    intro i
    simp only [gdn2Step, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun i _ => hexp i]
  have h1 : ∑ i, 2 * β * (k ⬝ᵥ y) * y i * k i = 2 * β * (k ⬝ᵥ y) ^ 2 := by
    calc ∑ i, 2 * β * (k ⬝ᵥ y) * y i * k i
        = ∑ i, (2 * β * (k ⬝ᵥ y)) * (y i * k i) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = (2 * β * (k ⬝ᵥ y)) * ∑ i, y i * k i := (Finset.mul_sum _ _ _).symm
      _ = 2 * β * (k ⬝ᵥ y) ^ 2 := by
        rw [show ∑ i, y i * k i = k ⬝ᵥ y from Finset.sum_congr rfl fun i _ => mul_comm (y i) (k i)]
        ring
  have hk' : ∑ i, k i ^ 2 = 1 := by
    rw [← hk]; exact Finset.sum_congr rfl fun i _ => (sq (k i))
  have h3 : ∑ i, β ^ 2 * (k ⬝ᵥ y) ^ 2 * k i ^ 2 = β ^ 2 * (k ⬝ᵥ y) ^ 2 := by
    have e1 : ∑ i, β ^ 2 * (k ⬝ᵥ y) ^ 2 * k i ^ 2
        = (β ^ 2 * (k ⬝ᵥ y) ^ 2) * ∑ i, k i ^ 2 := (Finset.mul_sum _ _ _).symm
    rw [e1, hk']
    ring
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h3]
  ring

/-- **Суммарная identity по матрице состояний.** Сумма квадратов всех строк после
забывания: `Σ_i ‖S_i(I − βkkᵀ)‖² = ‖S‖_F² − β(2−β)·Σ_i (S_i·k)²`. -/
theorem gdn2_forget_frob_identity {d : Type} [Fintype d] (β : ℝ) (k : d → ℝ)
    (hk : k ⬝ᵥ k = 1) (S : d → d → ℝ) :
    ∑ i, ∑ j, (gdn2Step β k (S i) j) ^ 2
      = (∑ i, ∑ j, S i j ^ 2) - β * (2 - β) * ∑ i, (k ⬝ᵥ S i) ^ 2 := by
  rw [Finset.sum_congr rfl fun i _ => gdn2_forget_row_identity β k (S i) hk]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Замкнутая форма аффинной рекурсии: `E_t = c^t·E₀ + b·(1 − c^t)/(1 − c)`. -/
theorem affine_rec_closed (c b E0 : ℝ) (hc1 : c ≠ 1) (t : ℕ) :
    (fun e => c * e + b)^[t] E0 = c ^ t * E0 + b * (1 - c ^ t) / (1 - c) := by
  induction t generalizing E0 with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply, ih, pow_succ]
      field_simp
      ring

/-- Неподвижная точка аффинной рекурсии: `c·x + b = x` ⇒ `x = b/(1−c)` и итерации
не уходят из неё. -/
theorem affine_fix_iter (c b x : ℝ) (hc1 : c ≠ 1) (hfix : c * x + b = x) (t : ℕ) :
    (fun e => c * e + b)^[t] x = b / (1 - c) := by
  have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc1)
  have hxb : x * (1 - c) = b := by nlinarith [hfix]
  have hx : x = b / (1 - c) := by
    calc x = (x * (1 - c)) / (1 - c) := by field_simp
      _ = b / (1 - c) := by rw [hxb]
  subst x
  induction t with
  | zero => rfl
  | succ n ih =>
      have hstep : c * (b / (1 - c)) + b = b / (1 - c) := hfix
      rw [Function.iterate_succ_apply, hstep, ih]

/-- **Стационарная норма записи GDN-2** (аудит «Открытие 1»). Если энергия состояния
удовлетворяет `E_t = c·E_{t−1} + b` с `c = α²(1 − β(2−β)/d)`, `b = β²‖v‖²`, `0 ≤ c < 1`,
и старт `E₀ ≤ b/(1−c)` (напр. `E₀ = 0`), то `E_t ≤ b/(1−c)` при всех `t`, и из
стационарного старта `E_t = b/(1−c)` — то есть
`E‖S‖_F² → β²‖v‖²/(1 − α²(1 − β(2−β)/d))`. При `α = 1, β = 2`: `c = 1` — полюс
(`E_t = 4t`, `‖S‖_F = 2√t`). -/
theorem affine_rec_bounded (c b E0 : ℝ) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hE0 : E0 ≤ b / (1 - c)) (t : ℕ) :
    (fun e => c * e + b)^[t] E0 ≤ b / (1 - c) := by
  have hc1' : c ≠ 1 := by linarith
  rw [affine_rec_closed c b E0 hc1' t]
  have hnonneg : 0 ≤ c ^ t * (b / (1 - c) - E0) := by positivity
  have : c ^ t * E0 = c ^ t * (b / (1 - c)) - c ^ t * (b / (1 - c) - E0) := by ring
  rw [this]
  have hfix : c * (b / (1 - c)) + b = b / (1 - c) := by field_simp; ring
  have hfixt := affine_rec_closed c b (b / (1 - c)) hc1' t
  rw [affine_fix_iter c b (b / (1 - c)) hc1' hfix t] at hfixt
  have hfixt' : c ^ t * (b / (1 - c)) + b * (1 - c ^ t) / (1 - c) = b / (1 - c) := hfixt.symm
  linarith

/-- **Парето-доминирование `(α = ρ, β = 2)` над `(α = 1, β = 1 + ρ)`** при равной
выживаемости чётности `ρ = α(β−1)`: стационарная энергия относится как
`((1+ρ)/2)²·d` (норма — `((1+ρ)/2)·√d`), время релаксации — как `d`. -/
theorem gdn2_pareto_refl_vs_damp (ρ d : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hd : 0 < d) :
    ((1 + ρ) * d / (1 - ρ)) / (4 / (1 - ρ ^ 2)) = ((1 + ρ) / 2) ^ 2 * d
      ∧ (d / (1 - ρ ^ 2)) / (1 / (1 - ρ ^ 2)) = d := by
  have h1 : 1 - ρ ≠ 0 := by linarith
  have h2 : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  have h3 : (0 : ℝ) < 1 - ρ ^ 2 := by nlinarith
  constructor
  · field_simp
    ring
  · field_simp


/-- **Точная identity полного шага GDN-2 (детерминированная).** При `‖k‖ = 1`,
строка `y` (одна строка `S`), `d = y·k`:
`‖α(y − βd·k) + βv·k‖² = α²‖y‖² − α²β(2−β)d² + 2αβ(1−β)d·v + β²v²`. -/
theorem gdn2_step_row_identity {d : Type} [Fintype d] (α β v : ℝ) (k y : d → ℝ)
    (hk : k ⬝ᵥ k = 1) :
    ∑ i, (α * gdn2Step β k y i + β * v * k i) ^ 2
      = α ^ 2 * (∑ i, y i ^ 2) - α ^ 2 * β * (2 - β) * (k ⬝ᵥ y) ^ 2
        + 2 * α * β * (1 - β) * (k ⬝ᵥ y) * v + β ^ 2 * v ^ 2 := by
  have hrow := gdn2_forget_row_identity β k y hk
  have hcross : ∑ i, gdn2Step β k y i * k i = (1 - β) * (k ⬝ᵥ y) := by
    have e : ∀ i, gdn2Step β k y i * k i = y i * k i - β * (k ⬝ᵥ y) * k i ^ 2 := by
      intro i
      simp only [gdn2Step, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sq]
      ring
    have hk' : ∑ i, k i ^ 2 = 1 := by
      rw [← hk]; exact Finset.sum_congr rfl fun i _ => (sq (k i))
    rw [Finset.sum_congr rfl fun i _ => e i]
    have h1 : ∑ i, (y i * k i - β * (k ⬝ᵥ y) * k i ^ 2)
        = (∑ i, y i * k i) - β * (k ⬝ᵥ y) * ∑ i, k i ^ 2 := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    rw [h1, hk']
    have h2 : ∑ i, y i * k i = k ⬝ᵥ y :=
      Finset.sum_congr rfl fun i _ => mul_comm (y i) (k i)
    rw [h2]
    ring
  have hsq : ∀ i, (α * gdn2Step β k y i + β * v * k i) ^ 2
      = α ^ 2 * (gdn2Step β k y i) ^ 2
        + 2 * (α * gdn2Step β k y i) * (β * v * k i) + (β * v * k i) ^ 2 := by
    intro i; ring
  rw [Finset.sum_congr rfl fun i _ => hsq i, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have e1 : ∑ i, α ^ 2 * (gdn2Step β k y i) ^ 2 = α ^ 2 * ∑ i, (gdn2Step β k y i) ^ 2 :=
    (Finset.mul_sum _ _ _).symm
  have e2 : ∑ i, 2 * (α * gdn2Step β k y i) * (β * v * k i)
      = 2 * α * β * v * ((1 - β) * (k ⬝ᵥ y)) := by
    calc ∑ i, 2 * (α * gdn2Step β k y i) * (β * v * k i)
        = (2 * α * β * v) * ∑ i, gdn2Step β k y i * k i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 2 * α * β * v * ((1 - β) * (k ⬝ᵥ y)) := by rw [hcross]
  have e3 : ∑ i, (β * v * k i) ^ 2 = β ^ 2 * v ^ 2 := by
    have hk' : ∑ i, k i ^ 2 = 1 := by
      rw [← hk]; exact Finset.sum_congr rfl fun i _ => (sq (k i))
    calc ∑ i, (β * v * k i) ^ 2 = (β * v) ^ 2 * ∑ i, k i ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = β ^ 2 * v ^ 2 := by rw [hk']; ring
  rw [e1, e2, e3, hrow]
  ring

/-- **Стохастическая оценка против детерминированного потолка.** При `β = 2`
energy-рекурсия: `E_t = α²E_{t−1} − 4α⟨S_{t−1}k, v⟩ + 4‖v‖²`.
Если перекрёстный член нулевой в среднем — стационарно `4‖v‖²/(1−α²)`;
если он всегда `≤ −|c|`… (резонанс `v_t = (−1)^t v₀`, `⟨d,v⟩ = −‖v‖²` при знаке
отражения) — потолок `4‖v‖²/(1−α)²`. Разрыв `(1+α)/(1−α)`. -/
theorem gdn2_stoch_vs_worst_case (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (V : ℝ) (hV : 0 < V) :
    (4 * V / (1 - α) ^ 2) / (4 * V / (1 - α ^ 2)) = (1 + α) / (1 - α) := by
  have h1 : 1 - α ≠ 0 := by linarith
  have h2 : 1 - α ^ 2 ≠ 0 := by nlinarith
  field_simp
  nlinarith


/-- **Детерминированный worst-case сертификат GDN-2 (β = 2).** Если последовательность
неотрицательных энергий удовлетворяет `√E_t ≤ α·√E_{t−1} + 2‖v‖` (следует из
`gdn2_step_row_identity` и Коши–Буняковского `|⟨d,v⟩| ≤ √E·‖v‖`), то при `0 ≤ α < 1`
`√E_t ≤ α^t·√E₀ + 2‖v‖/(1−α)` — потолок `E_∞ ≤ 4‖v‖²/(1−α)²` без предположений о
корреляции записей (резонанс `v_t = (−1)^t v₀` достигает его). -/
theorem gdn2_worst_case_norm_bound (α v r0 : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) (hv : 0 ≤ v)
    (t : ℕ) :
    (fun r => α * r + 2 * v)^[t] r0 ≤ α ^ t * r0 + 2 * v / (1 - α) := by
  have hα1' : α ≠ 1 := by linarith
  rw [affine_rec_closed α (2 * v) r0 hα1' t]
  have hc : α ^ t ≤ 1 := by
    calc α ^ t ≤ (1 : ℝ) ^ t := by gcongr
      _ = 1 := one_pow t
  have hd : 1 - α ≠ 0 := by linarith
  have hnn : 0 ≤ α ^ t / (1 - α) := div_nonneg (pow_nonneg hα0 t) (by linarith)
  have heq : (1 - α ^ t) / (1 - α) = 1 / (1 - α) - α ^ t / (1 - α) := by
    rw [div_sub_div_same]
  
  have hstep : (1 - α ^ t) / (1 - α) ≤ 1 / (1 - α) := by rw [heq]; linarith
  have hmul := mul_le_mul_of_nonneg_left hstep hv
  have heq2 : 2 * v * (1 - α ^ t) / (1 - α) = 2 * (v * ((1 - α ^ t) / (1 - α))) := by ring
  have heq3 : 2 * v / (1 - α) = 2 * (v * (1 / (1 - α))) := by ring
  rw [heq2, heq3]
  linarith


/-- Треугольник в Σ-форме: `√(Σ(a+b)²) ≤ √(Σa²) + √(Σb²)` (Коши–Буняковский). -/
theorem sum_sq_add_le {d : Type} [Fintype d] (a b : d → ℝ) :
    Real.sqrt (∑ i, (a i + b i) ^ 2)
      ≤ Real.sqrt (∑ i, (a i) ^ 2) + Real.sqrt (∑ i, (b i) ^ 2) := by
  have hA : 0 ≤ Real.sqrt (∑ i, (a i) ^ 2) := Real.sqrt_nonneg _
  have hB : 0 ≤ Real.sqrt (∑ i, (b i) ^ 2) := Real.sqrt_nonneg _
  have hA2 : Real.sqrt (∑ i, (a i) ^ 2) ^ 2 = ∑ i, (a i) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (a i))
  have hB2 : Real.sqrt (∑ i, (b i) ^ 2) ^ 2 = ∑ i, (b i) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (b i))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg hA hB, ?_⟩
  have hsq : ∀ i, (a i + b i) ^ 2 = (a i) ^ 2 + 2 * (a i * b i) + (b i) ^ 2 := by
    intro i; ring
  rw [Finset.sum_congr rfl fun i _ => hsq i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  nlinarith [hcs, hA2, hB2, mul_nonneg hA hB]

/-- **TOGGLE (α = 1, β = 2, `‖k‖ = 1`): точное отражение.** Координата чётности
`k·s` меняет знак: `k·F(s) = −(k·s)`; норма сохранена; `F∘F = id`. -/
theorem gdn2_toggle_reflection {d : Type} [Fintype d] (k s : d → ℝ) (hk : k ⬝ᵥ k = 1) :
    (k ⬝ᵥ gdn2Step 2 k s = -(k ⬝ᵥ s))
      ∧ (∑ i, (gdn2Step 2 k s i) ^ 2 = ∑ i, s i ^ 2)
      ∧ (∀ i, gdn2Step 2 k (gdn2Step 2 k s) i = s i) := by
  have hdot : k ⬝ᵥ gdn2Step 2 k s = -(k ⬝ᵥ s) := by
    have e : ∀ i, k i * gdn2Step 2 k s i = s i * k i - 2 * (k ⬝ᵥ s) * k i ^ 2 := by
      intro i
      simp only [gdn2Step, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hk' : ∑ i, k i ^ 2 = 1 := by rw [← hk]; exact Finset.sum_congr rfl fun i _ => (sq (k i))
    show (∑ i, k i * gdn2Step 2 k s i) = -(∑ i, k i * s i)
    have hsum : (∑ i, 2 * (k ⬝ᵥ s) * k i ^ 2) = (2 * (k ⬝ᵥ s)) * ∑ i, k i ^ 2 :=
      (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, hsum]
    have h2 : ∑ i, s i * k i = ∑ i, k i * s i :=
      Finset.sum_congr rfl fun i _ => mul_comm (s i) (k i)
    rw [h2, hk', show k ⬝ᵥ s = ∑ x, k x * s x from rfl]
    ring
  refine ⟨hdot, ?_, ?_⟩
  · rw [gdn2_forget_row_identity 2 k s hk]; ring
  · intro i
    simp only [gdn2Step, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [show k ⬝ᵥ (s - (2 * (k ⬝ᵥ s)) • k) = k ⬝ᵥ gdn2Step 2 k s from rfl, hdot]
    ring

/-- **NO-OP (β = 0): идеальное удержание.** `F(s) = s` — дистракторы с `β = 0` (или `k = 0`)
не трогают память. -/
theorem gdn2_noop_hold {d : Type} [Fintype d] (s : d → ℝ) (k : d → ℝ) :
    (∀ i, gdn2Step 0 k s i = s i) := by
  intro i
  simp [gdn2Step]

/-- **RESET (α < 1): затухание старого состояния.** Для строки `s`, `‖k‖ = 1`, `0 ≤ β ≤ 2`:
`‖α·F(s) + β v k‖ ≤ α·‖s‖ + β·|v|` — старое состояние гасится за `O(1/(1−α))` шагов. -/
theorem gdn2_reset_decay {d : Type} [Fintype d] (α β v : ℝ) (k s : d → ℝ)
    (hk : k ⬝ᵥ k = 1) (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) :
    Real.sqrt (∑ i, (α * gdn2Step β k s i + β * v * k i) ^ 2)
      ≤ α * Real.sqrt (∑ i, s i ^ 2) + β * |v| := by
  have hF : Real.sqrt (∑ i, (gdn2Step β k s i) ^ 2) ≤ Real.sqrt (∑ i, s i ^ 2) := by
    rw [gdn2_forget_row_identity β k s hk, Real.sqrt_le_iff]
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    have hn : 0 ≤ β * (2 - β) * (k ⬝ᵥ s) ^ 2 := by positivity
    have hnn : 0 ≤ Real.sqrt (∑ i, s i ^ 2) := Real.sqrt_nonneg _
    nlinarith [Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg (s i))]
  have hk' : ∑ i, k i ^ 2 = 1 := by rw [← hk]; exact Finset.sum_congr rfl fun i _ => (sq (k i))
  calc Real.sqrt (∑ i, (α * gdn2Step β k s i + β * v * k i) ^ 2)
      ≤ Real.sqrt (∑ i, (α * gdn2Step β k s i) ^ 2)
          + Real.sqrt (∑ i, (β * v * k i) ^ 2) := sum_sq_add_le _ _
    _ = α * Real.sqrt (∑ i, (gdn2Step β k s i) ^ 2) + β * |v| := by
        have e1 : Real.sqrt (∑ i, (α * gdn2Step β k s i) ^ 2)
            = α * Real.sqrt (∑ i, (gdn2Step β k s i) ^ 2) := by
          rw [Finset.sum_congr rfl fun i _ => show
            (α * gdn2Step β k s i) ^ 2 = α ^ 2 * (gdn2Step β k s i) ^ 2 by ring, ← Finset.mul_sum]
          rw [Real.sqrt_mul (pow_nonneg hα 2), Real.sqrt_sq hα]
        have e2 : Real.sqrt (∑ i, (β * v * k i) ^ 2) = β * |v| := by
          rw [Finset.sum_congr rfl fun i _ => show
            (β * v * k i) ^ 2 = (β * v) ^ 2 * k i ^ 2 by ring, ← Finset.mul_sum, hk']
          rw [show ((β * v) ^ 2 * 1) = (β * |v|) ^ 2 by rw [mul_pow, mul_pow, sq_abs]; ring,
            Real.sqrt_sq (mul_nonneg hβ0 (abs_nonneg v))]
        rw [e1, e2]
    _ ≤ α * Real.sqrt (∑ i, s i ^ 2) + β * |v| :=
        add_le_add (mul_le_mul_of_nonneg_left hF hα) le_rfl

/-- **Фаза `0 < β < 2`: строгое сжатие вдоль ключа.** `F(k)s = s − β(k·s)k`, `‖k‖=1`:
`k·F(k)s = (1−β)(k·s)`, поэтому после `L` повторов одного ключа координата вдоль `k`
затухает как `|1−β|^L`. (`β = 0` — тождественный, `β = 2` — отражение: `|1−β| = 1`.) -/
theorem gdn2_subcritical_contract (β : ℝ) (hβ0 : 0 < β) (hβ2 : β < 2) : |1 - β| < 1 := by
  rw [abs_lt]; constructor <;> linarith

/-- **Композиция отражений (`β = 2`) — изометрия:** для любых `j`, `k` единичной нормы
`‖F(k)(F(j)s)‖ = ‖s‖`. Замыкание `GDN-2 (β=2)` по словам — подмножество `O(d)`
(Картан–Дьёдонне: порождается всеми такими отражениями). -/
theorem gdn2_reflection_comp_isometry {d : Type} [Fintype d] (j k s : d → ℝ)
    (hj : j ⬝ᵥ j = 1) (hk : k ⬝ᵥ k = 1) :
    (∑ i, (gdn2Step 2 k (gdn2Step 2 j s) i) ^ 2) = ∑ i, s i ^ 2 := by
  rw [gdn2_forget_row_identity 2 k _ hk, gdn2_forget_row_identity 2 j s hj]
  ring

/-- **Некоммутативность двух отражений:** для `‖j‖=‖k‖=1`
`(R_k R_j − R_j R_k) s = 4(j·k)·[(j·s)k − (k·s)j]` — обращается в нуль только при
`j·k = 0` или `j = ±k`; иначе слово из отражений не коммутирует (основа групп
перестановок S3, S5). -/
theorem gdn2_reflection_commute_iff {d : Type} [Fintype d] (j k s : d → ℝ)
    (hj : j ⬝ᵥ j = 1) (hk : k ⬝ᵥ k = 1) :
    (∀ i, gdn2Step 2 k (gdn2Step 2 j s) i - gdn2Step 2 j (gdn2Step 2 k s) i
        = 4 * (j ⬝ᵥ k) * ((j ⬝ᵥ s) * k i - (k ⬝ᵥ s) * j i)) := by
  intro i
  have ek : k ⬝ᵥ (s - (2 * (j ⬝ᵥ s)) • j) = (k ⬝ᵥ s) - 2 * (j ⬝ᵥ s) * (k ⬝ᵥ j) := by
    show (∑ i, k i * (s i - 2 * (j ⬝ᵥ s) * j i))
        = (∑ i, k i * s i) - 2 * (j ⬝ᵥ s) * (∑ i, k i * j i)
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
  have ej : j ⬝ᵥ (s - (2 * (k ⬝ᵥ s)) • k) = (j ⬝ᵥ s) - 2 * (k ⬝ᵥ s) * (j ⬝ᵥ k) := by
    show (∑ i, j i * (s i - 2 * (k ⬝ᵥ s) * k i))
        = (∑ i, j i * s i) - 2 * (k ⬝ᵥ s) * (∑ i, j i * k i)
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
  have ejk : k ⬝ᵥ j = j ⬝ᵥ k := by
    show (∑ i, k i * j i) = (∑ i, j i * k i)
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp only [gdn2Step, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [ek, ej, ejk]
  ring_nf

/-- **Пара отражений фиксирует общее ортогональное дополнение.** Если `j·s = k·s = 0`,
то `(R_k R_j) s = s`: группа Кокстера, порождённая отражениями, действует
только на `span{j, k}`; для H3 достаточно `|k_i·k_j| = cos(2π/5) = (√5−1)/4`
(`BinaryIcosahedral.cos_two_pi_div_five`). -/
theorem gdn2_pair_fixes_complement {d : Type} [Fintype d] (j k s : d → ℝ)
    (hjs : j ⬝ᵥ s = 0) (hks : k ⬝ᵥ s = 0) :
    (∀ i, gdn2Step 2 k (gdn2Step 2 j s) i = s i) := by
  intro i
  simp only [gdn2Step, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hjs, mul_zero, zero_smul, sub_zero, hks]
  ring

/-- **Мёртвая зона и знак собственного значения.** Скалярная координата чётности
`p ↦ (1 − βk²)·p` (запись `βvk` вдоль ключа): при `β ≤ 1`, `|k| ≤ 1` множитель
`1 − βk² ≥ 0` — знак не меняется, чётность невыучиваема; при `β = 2`, `|k| = 1` множитель
`−1` — точное отражение; при `k² = 1/β` — неподвижная нулевая точка (`k* = 1/√β`):
`p ↦ 0` независимо от входа — притягивающая мёртвая зона прямого старта. -/
theorem gdn2_parity_sign_regimes (β k : ℝ)
    (h2 : β ≤ 1) (hk : |k| ≤ 1) : 0 ≤ 1 - β * k ^ 2 := by
  have ha := abs_le.mp hk
  have habs : |k| ^ 2 ≤ 1 := by nlinarith [abs_nonneg k]
  have hk2 : k ^ 2 ≤ 1 := by rw [← sq_abs k]; exact habs
  have : β * k ^ 2 ≤ k ^ 2 := by
    simpa using mul_le_mul_of_nonneg_right h2 (sq_nonneg k)
  nlinarith

/-- При `β = 2`, `|k| = 1`: множитель чётности равен `−1` (точное отражение). -/
theorem gdn2_parity_reflect (k : ℝ) (hk : |k| = 1) : 1 - (2 : ℝ) * k ^ 2 = -1 := by
  have : k ^ 2 = 1 := by rw [← sq_abs k, hk]; ring
  rw [this]; ring

/-- Неподвижная нулевая точка: при `k² = 1/β` (`β ≠ 0`) множитель равен `0`. -/
theorem gdn2_dead_zone (β k : ℝ) (hβ : β ≠ 0) (hk : k ^ 2 = 1 / β) : 1 - β * k ^ 2 = 0 := by
  rw [hk, one_div, mul_inv_cancel₀ hβ]; ring

/-!
# GDN-3: ранг-1 переход Дьёдонне–Стейнберга `I − βuvᵀ`
-/

/-- **Ранг-1 оператор GDN-3:** `T w = w − β(v·w)·u`. -/
noncomputable def gdn3Step {d : Type} [Fintype d] (β : ℝ) (u v : d → ℝ) (w : d → ℝ) : d → ℝ :=
  w - (β * (v ⬝ᵥ w)) • u

/-- **Собственное направление `u`:** `T u = (1 − β(u·v))·u` — фазовый множитель
`λ = 1 − β(u·v)` (GDN-2: `u = v`, `‖u‖=1`, `β=2` ⇒ `λ = −1`, отражение). -/
theorem gdn3_eigenvector {d : Type} [Fintype d] (β : ℝ) (u v : d → ℝ) :
    gdn3Step β u v u = (1 - β * (v ⬝ᵥ u)) • u := by
  show u - (β * (v ⬝ᵥ u)) • u = (1 - β * (v ⬝ᵥ u)) • u
  rw [sub_eq_iff_eq_add, ← add_smul]
  have : (1 - β * (v ⬝ᵥ u)) + β * (v ⬝ᵥ u) = 1 := by ring
  rw [this, one_smul]

/-- **Ядро — ортогональное дополнение `v`:** `v·w = 0 ⇒ T w = w`. -/
theorem gdn3_fixes_complement {d : Type} [Fintype d] (β : ℝ) (u v w : d → ℝ)
    (hv : v ⬝ᵥ w = 0) : gdn3Step β u v w = w := by
  simp only [gdn3Step, hv, mul_zero, zero_smul, sub_zero]

/-- **Фазы GDN-3 по множителю `λ = 1 − β(u·v)`.** `β(u·v) = 2` ⇒ `λ = −1` (отражение,
Кокстер `O(d)`, GDN-2 при `β = 2`); `u·v = 0` ⇒ `λ = 1` (унипотентный сдвиг SLd,
Гейзенберг); `0 < β(u·v) < 2` ⇒ `|λ| < 1` (контрактивная фаза, IFS). -/
theorem gdn3_lambda_reflection (β c : ℝ) (h : β * c = 2) : 1 - β * c = -1 := by linarith

theorem gdn3_lambda_unipotent (β c : ℝ) (h : c = 0) : 1 - β * c = 1 := by rw [h, mul_zero, sub_zero]

theorem gdn3_lambda_contraction (β c : ℝ) (h1 : 0 < β * c) (h2 : β * c < 2) :
    |1 - β * c| < 1 := by rw [abs_lt]; constructor <;> linarith

/-- **Унипотентность при `u·v = 0` (`λ = 1`):** `(T − I)² = 0`, т.е. `T²w = 2Tw − w` —
один и тот же сдвиг `−β(v·w)u` на каждом шаге (нильпотентная часть SLd, Гейзенберг). -/
theorem gdn3_unipotent {d : Type} [Fintype d] (β : ℝ) (u v : d → ℝ) (huv : v ⬝ᵥ u = 0) :
    ∀ w, gdn3Step β u v (gdn3Step β u v w)
      = (2 : ℝ) • gdn3Step β u v w - w := by
  intro w
  have hvw : v ⬝ᵥ gdn3Step β u v w = v ⬝ᵥ w := by
    have hsum : (∑ i, v i * u i) = 0 := huv
    show (∑ i, v i * (w i - β * (v ⬝ᵥ w) * u i)) = ∑ i, v i * w i
    have hp : ∀ i, v i * (w i - β * (v ⬝ᵥ w) * u i)
        = v i * w i - (β * (v ⬝ᵥ w)) * (v i * u i) := by intro i; ring
    rw [Finset.sum_congr rfl fun i _ => hp i, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum, mul_zero, sub_zero]
  show (w - (β * (v ⬝ᵥ w)) • u) - (β * (v ⬝ᵥ gdn3Step β u v w)) • u
      = (2 : ℝ) • (w - (β * (v ⬝ᵥ w)) • u) - w
  rw [hvw]
  module

/-- **Обратные пары (Гейзенберг):** при `v·u = 0` шаги `+β` и `−β` взаимно обратны:
`T_{−β}(T_β w) = w` и `T_β(T_{−β} w) = w` — авто-блокировка пар `(X, X⁻¹)` даёт нулевой дрейф. -/
theorem gdn3_inverse_pair {d : Type} [Fintype d] (β : ℝ) (u v w : d → ℝ) (huv : v ⬝ᵥ u = 0) :
    gdn3Step (-β) u v (gdn3Step β u v w) = w
      ∧ gdn3Step β u v (gdn3Step (-β) u v w) = w := by
  have hvw : v ⬝ᵥ gdn3Step β u v w = v ⬝ᵥ w := by
    have hsum : (∑ i, v i * u i) = 0 := huv
    show (∑ i, v i * (w i - (β * (v ⬝ᵥ w)) * u i)) = ∑ i, v i * w i
    have hp : ∀ i, v i * (w i - (β * (v ⬝ᵥ w)) * u i)
        = v i * w i - (β * (v ⬝ᵥ w)) * (v i * u i) := by intro i; ring
    rw [Finset.sum_congr rfl fun i _ => hp i, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum, mul_zero, sub_zero]
  have hvw' : v ⬝ᵥ gdn3Step (-β) u v w = v ⬝ᵥ w := by
    have hsum : (∑ i, v i * u i) = 0 := huv
    show (∑ i, v i * (w i - (-β * (v ⬝ᵥ w)) * u i)) = ∑ i, v i * w i
    have hp : ∀ i, v i * (w i - (-β * (v ⬝ᵥ w)) * u i)
        = v i * w i - (-β * (v ⬝ᵥ w)) * (v i * u i) := by intro i; ring
    rw [Finset.sum_congr rfl fun i _ => hp i, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum, mul_zero, sub_zero]
  constructor
  · show (w - (β * (v ⬝ᵥ w)) • u) - ((-β) * (v ⬝ᵥ gdn3Step β u v w)) • u = w
    rw [hvw]
    module
  · show (w - ((-β) * (v ⬝ᵥ w)) • u) - (β * (v ⬝ᵥ gdn3Step (-β) u v w)) • u = w
    rw [hvw']
    module
/-- Базисные матричные единицы (E с индексами i, j). -/
def E (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => if a = i ∧ b = j then 1 else 0

/-- **Гейзенберг: `[X, Y] = Z`, двухшаговая нильпотентность.** Для X = E12, Y = E23, Z = E13:
`XY − YX = Z`, `XZ = ZX = YZ = ZY = 0` (т.е. `[X,[X,Y]] = [Y,[X,Y]] = 0`) — кристаллизация этих
тождеств даёт нулевой дрейф на нильпотентной группе. -/
theorem heisenberg_jacobi :
    E 0 1 * E 1 2 - E 1 2 * E 0 1 = E 0 2 ∧ E 0 1 * E 0 2 = 0 ∧ E 0 2 * E 0 1 = 0
      ∧ E 1 2 * E 0 2 = 0 ∧ E 0 2 * E 1 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [Matrix.mul_apply, E, Fin.sum_univ_three]
/-- **Лемма Дьёдонне–Стейнберга для голов 2×2 и 3×3 (GDN-3):**
`det(I − βuvᵀ) = 1 − β(u·v)`. -/
theorem det_rank_one_two (u v : Fin 2 → ℝ) (β : ℝ) :
    (Matrix.of fun i j => (if i = j then (1 : ℝ) else 0) - β * u i * v j).det
      = 1 - β * (∑ i, u i * v i) := by
  rw [Matrix.det_fin_two]
  norm_num [Matrix.of_apply]
  have hdot : (∑ i, u i * v i) = u 0 * v 0 + u 1 * v 1 := by
    rw [Fin.sum_univ_two]
  ring

theorem det_rank_one_three (u v : Fin 3 → ℝ) (β : ℝ) :
    (Matrix.of fun i j => (if i = j then (1 : ℝ) else 0) - β * u i * v j).det
      = 1 - β * (∑ i, u i * v i) := by
  rw [Matrix.det_fin_three]
  norm_num [Matrix.of_apply]
  have hdot : (∑ i, u i * v i) = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    rw [Fin.sum_univ_three]
  rw [Fin.sum_univ_three]
  ring
end Hagi.External.MemT
