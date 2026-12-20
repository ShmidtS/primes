import Mathlib.Tactic

/-!
# Полюс преобразования Кэли: почему одиночный Кэли не накрывает `SU(3)`

HAGI v14/v15: для слова-проблемы `PSL(2, F₇)` (порядок 168, минимальное точное
представление — комплексное 3-мерное, Клейн 1879) преобразование Кэли
`U = (I − K)(I + K)⁻¹` на `U(3)` давало `tr(U_S) = +1.03` вместо `−1`: элемент `S`
порядка 2 с собственными значениями `(−1, −1, +1)` (он лежит в `SU(3)`, `det = 1`)
**недостижим** одним Кэли.

Алгебраическая причина — полюс в `λ = −1`: `U + I = 2(I + K)⁻¹` обратимо, значит `−1` не
является собственным значением `U` (`isUnit_cayley_plus_one`: `U + I` обратимо).
проекция `det ≡ 1` (устраняет также осцилляцию центра `U(1)`); это и численные результаты
(`100%` до `L = 4096`, `tr(U_T) = (−1 + i√7)/2`) здесь не формализуются.

**Доказано про вещественный случай** (кососимметрическое `K`, `Kᵀ = −K`):
`det(1−K) = det(1+K)` (`det_one_sub_skew_eq_det_one_add`) и, значит, `det C(K) = 1`
(`det_cayley_skew`) — для `SO(n)` проекция `det ≡ 1` не нужна, она выполняется
автоматически. Для комплексного `SU(3)` (косоэрмитово `K`) определитель уже не равен `1` —
там проекция необходима; это здесь не формализовано.

**Доказано про комплексный случай** (косоэрмитово `K`, `Kᴴ = −K`, любое поле со звездой):
`(1±K)ᴴ = 1∓K` и `C(K)·C(K)ᴴ = 1` (`cayley_skewHermitian_unitary`) — образ Кэли
унитарен. Определитель при этом не обязан равняться `1`: численно `det U = e^{iθ}`,
именно эту «осцилляцию `U(1)`» и снимает проекция `det ≡ 1`.
-/

namespace Hagi.Model.PoleFreeSU3Cayley

open scoped Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {𝕜 : Type} [Field 𝕜]

/-- Преобразование Кэли `U = (I − K)(I + K)⁻¹`. -/
noncomputable def cayley (K : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  (1 - K) * (1 + K)⁻¹

/-- **Полюс Кэли**: `U + I = 2(I + K)⁻¹`, когда `I + K` обратимо — значит `−1` не является
собственным значением `U`. -/
theorem cayley_plus_one (K : Matrix n n 𝕜) (hK : IsUnit (1 + K)) :
    cayley K + (1 : Matrix n n 𝕜) = (2 : 𝕜) • (1 + K)⁻¹ := by
  have h1 : (1 : Matrix n n 𝕜) = (1 + K) * (1 + K)⁻¹ :=
    (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det (1 + K)).1 hK)).symm
  unfold cayley
  have step1 : (1 - K) * (1 + K)⁻¹ + (1 : Matrix n n 𝕜)
      = (1 - K) * (1 + K)⁻¹ + (1 + K) * (1 + K)⁻¹ :=
    congrArg (fun X => (1 - K) * (1 + K)⁻¹ + X) h1
  calc (1 - K) * (1 + K)⁻¹ + 1
      = (1 - K) * (1 + K)⁻¹ + (1 + K) * (1 + K)⁻¹ := step1
    _ = ((1 - K) + (1 + K)) * (1 + K)⁻¹ := (add_mul _ _ _).symm
    _ = (2 : 𝕜) • (1 + K)⁻¹ := by
        have h2 : ((1 - K) + (1 + K) : Matrix n n 𝕜) = (2 : 𝕜) • 1 := by
          ext i j
          by_cases h : i = j <;> simp [h, sub_self] <;> ring
        rw [h2, smul_mul_assoc, one_mul]

/-- У кососимметрической матрицы определители `1 − K` и `1 + K` совпадают:
`det(1−K) = det((1−K)ᵀ) = det(1+K)`. -/
theorem det_one_sub_skew_eq_det_one_add {n : Type} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℝ) (hK : Kᵀ = -K) : (1 - K).det = (1 + K).det := by
  have h : (1 - K)ᵀ = 1 + K := by
    simp [Matrix.transpose_sub, hK]
  rw [← Matrix.det_transpose (1 - K), h]
/-- **Определитель Кэли-образа равен 1** для кососимметрического `K` с обратимым `1+K`:
`det C(K) = det(1−K)/det(1+K) = 1`. Вещественный Кэли автоматически даёт `SO(n)` —
проекция `det ≡ 1` не нужна. -/
theorem det_cayley_skew {n : Type} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℝ) (hK : Kᵀ = -K) (hK1 : IsUnit (1 + K)) : (cayley K).det = 1 := by
  have hu : IsUnit (1 - K).det := by
    rw [det_one_sub_skew_eq_det_one_add K hK]
    exact (Matrix.isUnit_iff_isUnit_det (1 + K)).1 hK1
  unfold cayley
  rw [Matrix.det_mul, Matrix.det_nonsing_inv]
  rw [det_one_sub_skew_eq_det_one_add K hK, Ring.inverse_eq_inv]
  exact mul_inv_cancel₀ (isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det (1 + K)).1 hK1))

variable {n : Type} [Fintype n] [DecidableEq n] {α : Type} [Field α] [StarRing α]

/-- Сопряжение обратимой матрицы обратимо. -/
theorem isUnit_conjTranspose {M : Matrix n n α} (hM : IsUnit M) : IsUnit Mᴴ :=
  IsUnit.of_mul_eq_one (M⁻¹)ᴴ (by
    rw [← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det M).1 hM),
      Matrix.conjTranspose_one])
/-- Косоэрмитова `K` (`Kᴴ = −K`): `(1−K)ᴴ = 1+K` и `(1+K)ᴴ = 1−K`. -/
theorem one_sub_skewHermitian (K : Matrix n n α) (hK : Kᴴ = -K) : (1 - K)ᴴ = 1 + K := by
  simp [Matrix.conjTranspose_one, hK, sub_eq_add_neg]
theorem one_add_skewHermitian (K : Matrix n n α) (hK : Kᴴ = -K) : (1 + K)ᴴ = 1 - K := by
  simp [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hK, sub_eq_add_neg]
/-- **Образ Кэли косоэрмитовой матрицы унитарен**: если `Kᴴ = −K` и `1+K` обратимо, то
`C(K)·C(K)ᴴ = 1`. Определитель при этом — любое число с `|det| = 1` («осцилляция `U(1)`»),
поэтому для `SU(3)` нужна отдельная проекция `det ≡ 1`. -/
theorem cayley_skewHermitian_unitary (K : Matrix n n α) (hK : Kᴴ = -K) (hK1 : IsUnit (1 + K)) :
    cayley K * (cayley K)ᴴ = 1 := by
  have hneg : IsUnit (1 - K) := by
    rw [← one_add_skewHermitian K hK]; exact isUnit_conjTranspose hK1
  have hcomm : (1 - K) * (1 + K) = (1 + K) * (1 - K) := by
    rw [sub_mul, add_mul]
    noncomm_ring
  have hswap : (1 + K)⁻¹ * (1 - K)⁻¹ = (1 - K)⁻¹ * (1 + K)⁻¹ := by
    rw [← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev, hcomm]
  unfold cayley
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, one_add_skewHermitian _ hK,
    one_sub_skewHermitian _ hK]
  calc (1 - K) * (1 + K)⁻¹ * ((1 - K)⁻¹ * (1 + K))
      = (1 - K) * ((1 + K)⁻¹ * (1 - K)⁻¹) * (1 + K) := by simp only [mul_assoc]
    _ = (1 - K) * ((1 - K)⁻¹ * (1 + K)⁻¹) * (1 + K) := by rw [hswap]
    _ = (1 - K) * (1 - K)⁻¹ * ((1 + K)⁻¹ * (1 + K)) := by simp only [mul_assoc]
    _ = 1 := by
      rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det (1 + K)).1 hK1), mul_one,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det (1 - K)).1 hneg)]

variable {n : Type} [Fintype n] [DecidableEq n] {𝕜 : Type} [Field 𝕜]
/-- **`−1` не является собственным значением Кэли-образа**: `U + I` обратимо, когда
обратимы `1+K` и `2`. Поэтому одиночный Кэли не даёт элемент порядка 2. -/
theorem isUnit_cayley_plus_one (K : Matrix n n 𝕜) (hK : IsUnit (1 + K)) (h2 : IsUnit (2 : 𝕜)) :
    IsUnit (cayley K + (1 : Matrix n n 𝕜)) := by
  rw [cayley_plus_one K hK]
  have hscalar : (2 : 𝕜) • (1 + K)⁻¹ = (2 : 𝕜) • (1 : Matrix n n 𝕜) * (1 + K)⁻¹ := by
    rw [smul_mul_assoc, one_mul]
  have hunit1 : IsUnit ((2 : 𝕜) • (1 : Matrix n n 𝕜)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one]
    exact h2.pow _
  have hinv : IsUnit ((1 + K)⁻¹) := IsUnit.of_mul_eq_one (1 + K)
    (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det (1 + K)).1 hK))
  have h := hunit1.mul hinv
  rw [← hscalar] at h
  exact h
/-- **Единственная инволюция без собственного значения `−1` — тождество**: если `U² = 1` и
`U + 1` обратимо, то `U = 1`. Поэтому одиночный Кэли не может дать элемент порядка 2. -/
theorem eq_one_of_sq_one_of_isUnit_add_one (U : Matrix n n 𝕜) (hsq : U * U = 1)
    (h : IsUnit (U + 1)) : U = 1 := by
  have hfactor : (U + 1) * (U - 1) = 0 := by
    rw [add_mul, one_mul, mul_sub, hsq]
    noncomm_ring
  have h0 : U - 1 = 0 := h.mul_left_cancel (by rw [hfactor, mul_zero])
  exact sub_eq_zero.1 h0

end Hagi.Model.PoleFreeSU3Cayley

