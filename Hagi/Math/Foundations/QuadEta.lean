import Mathlib.Tactic

/-!
# QuadEta — η-теоремы квадратичного шага

Чистая математика над произвольным Fintype-носителем: точное
тождество E(w − η·∇E(w)) = (1−η)²·E(w) и строгий спуск при
0 < η < 2. Градиент — истинный градиент квадратичной функции
потерь E(w) = ½‖w − a‖², никакой постулируемой динамики.
-/

namespace Hagi.Foundations

variable {k : Type*} [Fintype k]

/-- Квадратичная функция потерь: E(w) = ½Σ(w − a)². -/
noncomputable def quadLossAt (a w : k → ℝ) : ℝ :=
  ∑ i, (w i - a i) ^ 2 / 2

/-- Градиент quadLossAt (истинный): w − a. -/
def quadLossGrad (a w : k → ℝ) : k → ℝ := fun i => w i - a i

/-- ТОЧНОЕ тождество η-шага вдоль истинного градиента. -/
theorem quad_eta_identity (a w : k → ℝ) (eta : ℝ) :
    quadLossAt a (fun i => w i - eta * quadLossGrad a w i)
      = (1 - eta) ^ 2 * quadLossAt a w := by
  have hper : ∀ i, (w i - eta * quadLossGrad a w i - a i)
      = (1 - eta) * (w i - a i) := by
    intro i
    unfold quadLossGrad
    ring
  unfold quadLossAt
  rw [Finset.sum_congr rfl (fun i _ => by rw [hper i])]
  have hfac : ∑ i, ((1 - eta) * (w i - a i)) ^ 2 / 2
      = (1 - eta) ^ 2 * ∑ i, (w i - a i) ^ 2 / 2 := by
    simp [mul_pow, mul_div_assoc, Finset.mul_sum]
  rw [hfac]

/-- Строгий спуск при 0 < η < 2 (единственная гипотеза —
измеримый выбор шага). -/
theorem quad_eta_descent (a w : k → ℝ) (eta : ℝ)
    (h0 : 0 < eta) (h2 : eta < 2) (hpos : 0 < quadLossAt a w) :
    quadLossAt a (fun i => w i - eta * quadLossGrad a w i)
      < quadLossAt a w := by
  rw [quad_eta_identity]
  have hlt : (1 - eta) ^ 2 < 1 := by
    have h1 : -1 < 1 - eta := by linarith
    have h2' : 1 - eta < 1 := by linarith
    nlinarith [h1, h2', sq_nonneg (1 - eta)]
  have := mul_lt_mul_of_pos_right hlt hpos
  linarith

/-- Худший фактор сжатия GD на спектре `[μ, L]`: `ρ(η) = max(|1−ημ|, |1−ηL|)`. -/
noncomputable def worstFactor (mu L eta : ℝ) : ℝ :=
  max |1 - eta * mu| |1 - eta * L|

/-- **Оптимальный шаг GD для спектра `[μ, L]`**: `η* = 2/(L+μ)` даёт худший фактор
    `(L−μ)/(L+μ)`, и это минимум по всем `η`. -/
theorem optimal_step_gd (mu L : ℝ) (hmu : 0 < mu) (hL : mu ≤ L) :
    worstFactor mu L (2 / (L + mu)) = (L - mu) / (L + mu)
      ∧ ∀ eta : ℝ, (L - mu) / (L + mu) ≤ worstFactor mu L eta := by
  have hpos : 0 < L + mu := by linarith
  set P : ℝ := (L - mu) / (L + mu) with hP
  have hP0 : 0 ≤ P := hP ▸ div_nonneg (by linarith) hpos.le
  have hPL : P = (L - mu) * (L + mu)⁻¹ := by rw [hP, div_eq_mul_inv]
  -- ключевые значения при η*
  have e1 : 1 - 2 / (L + mu) * mu = P := by
    rw [hPL, show (2 : ℝ) / (L + mu) = 2 * (L + mu)⁻¹ by rw [div_eq_mul_inv]]
    field_simp
    ring
  have e2 : 1 - 2 / (L + mu) * L = -P := by
    rw [hPL, show (2 : ℝ) / (L + mu) = 2 * (L + mu)⁻¹ by rw [div_eq_mul_inv]]
    field_simp
    ring
  constructor
  · unfold worstFactor
    rw [e1, e2, abs_neg, abs_of_nonneg hP0, max_self]
  · intro eta
    by_cases hge : 2 / (L + mu) ≤ eta
    · have hmul : 2 / (L + mu) * L ≤ eta * L :=
        mul_le_mul_of_nonneg_right hge (by linarith)
      have eL : 2 / (L + mu) * L = P + 1 := by
        rw [hPL, show (2 : ℝ) / (L + mu) = 2 * (L + mu)⁻¹ by rw [div_eq_mul_inv]]
        field_simp
        ring
      have hle : 1 - eta * L ≤ -P := by linarith
      have habs : P ≤ |1 - eta * L| := le_abs.mpr (Or.inr (by linarith))
      rw [hP] at habs
      exact le_trans habs (le_max_right _ _)
    · have hge' : eta < 2 / (L + mu) := not_le.mp hge
      have hmul : eta * mu ≤ 2 / (L + mu) * mu :=
        mul_le_mul_of_nonneg_right hge'.le hmu.le
      have em : 2 / (L + mu) * mu = 1 - P := by
        rw [hPL, show (2 : ℝ) / (L + mu) = 2 * (L + mu)⁻¹ by rw [div_eq_mul_inv]]
        field_simp
        ring
      have hle : P ≤ 1 - eta * mu := by linarith
      have hnn : 0 ≤ 1 - eta * mu := by linarith
      have habs : P ≤ |1 - eta * mu| := by
        rw [abs_of_nonneg hnn]; exact hle
      rw [hP] at habs
      exact le_trans habs (le_max_left _ _)

/-- **Фактор сжатия при оптимальном шаге**: для любой точки спектра `a ∈ [μ, L]`
    `|1 − η*·a| ≤ (L−μ)/(L+μ)`. -/
theorem optimal_step_contract (mu L a : ℝ) (hmu : 0 < mu) (hL : mu ≤ L)
    (ha1 : mu ≤ a) (ha2 : a ≤ L) :
    |1 - 2 / (L + mu) * a| ≤ (L - mu) / (L + mu) := by
  have hpos : 0 < L + mu := by linarith
  set P : ℝ := (L - mu) / (L + mu) with hP
  have hP0 : 0 ≤ P := hP ▸ div_nonneg (by linarith) hpos.le
  have hPL : P = (L - mu) * (L + mu)⁻¹ := by rw [hP, div_eq_mul_inv]
  have eL : 2 / (L + mu) * L = 1 + P := by
    rw [hPL, show (2 : ℝ) / (L + mu) = 2 * (L + mu)⁻¹ by rw [div_eq_mul_inv]]
    field_simp
    ring
  have em : 2 / (L + mu) * mu = 1 - P := by
    rw [hPL, show (2 : ℝ) / (L + mu) = 2 * (L + mu)⁻¹ by rw [div_eq_mul_inv]]
    field_simp
    ring
  have h1 : 2 / (L + mu) * a ≤ 2 / (L + mu) * L :=
    mul_le_mul_of_nonneg_left ha2 (by positivity)
  have h2 : 2 / (L + mu) * mu ≤ 2 / (L + mu) * a :=
    mul_le_mul_of_nonneg_left ha1 (by positivity)
  rw [hP]
  rw [abs_le]
  constructor <;> linarith


/-- **Итерированное сжатие при оптимальном шаге**: `n` шагов GD вдоль точки спектра
    `a ∈ [μ, L]` дают `|(1−η*a)^n·x| ≤ ((L−μ)/(L+μ))^n·|x|`. -/
theorem optimal_step_iterate (mu L a x : ℝ) (hmu : 0 < mu) (hL : mu ≤ L)
    (ha1 : mu ≤ a) (ha2 : a ≤ L) (n : ℕ) :
    |(1 - 2 / (L + mu) * a) ^ n * x| ≤ ((L - mu) / (L + mu)) ^ n * |x| := by
  have hc := optimal_step_contract mu L a hmu hL ha1 ha2
  have hρ : 0 ≤ (L - mu) / (L + mu) := div_nonneg (by linarith) (by linarith)
  have h1 : |1 - 2 / (L + mu) * a| ^ n ≤ ((L - mu) / (L + mu)) ^ n :=
    pow_le_pow_left₀ (abs_nonneg _) hc n
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right h1 (abs_nonneg x)

end Hagi.Foundations
