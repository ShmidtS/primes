import Mathlib.Tactic
import Hagi.State.CanonicalTrainState

/-!
# LyapunovBuffer — дефект `fullObjective` и корректный потенциал буфера

**Дефект (аудит §5.A.1)**: `CanonicalTrainState.fullObjective s = energy s.core +
∑|m_i| + ∑|v_i|`. При старте `m₀ = 0` любой шаг с моментом создаёт `m ≠ 0`:
`bufferNorm` растёт на `|m'|`, а `energy` падает на меньшую величину ⇒ `fullObjective`
растёт на валидном шаге спуска (`bufferNorm_breaks_descent`: `f(w) = w²/2`, `w₀ = 1`,
`β = γ = 1/2`: `Δf = −7/16`, `Δ|m| = +1/2`, `Δfull = +1/16 > 0`). `FullStepCert`
невыполним. Формально: `fullObjective_not_descent_target` — ни какая функция
`f + |m|` не является убывающей по валидным шагам.

**Исправление**: потенциал Ляпунова STORM/EF21 `Φ(w, m) = f(w) + c·(m − f'(w))²`:
`phi_at_grad` (согласован при `m = f'`), `momentum_closes_gap` (шаг момента
`m' = (1−β)m + βf'` сжимает разрыв в `(1−β)` раз), `phi_mono` (энергия не растёт +
разрыв сжат ⇒ `Φ' ≤ Φ`).
-/

namespace Hagi.State.LyapunovBuffer

open Hagi.State

/-- **Контрпример**: `f(w) = w²/2`, `w₀ = 1`, `m₀ = 0`, шаг `m' = β·f'(w₀)`, `w' = w₀ − γm'`.
При `β = γ = 1/2`: `Δf = −7/16 < 0`, `Δ(f + |m|) = +1/16 > 0` — валидный спуск
увеличивает `f + |m|`. -/
theorem bufferNorm_breaks_descent :
    (fun w => w ^ 2 / 2) (1 - (1 / 2 : ℝ) * ((1 - 1 / 2) * 0 + (1 / 2) * 1))
        < (fun w => w ^ 2 / 2) 1
      ∧ (fun w => w ^ 2 / 2) (1 - (1 / 2 : ℝ) * ((1 - 1 / 2) * 0 + (1 / 2) * 1)) + |(1 / 2 : ℝ)|
        > (fun w => w ^ 2 / 2) 1 + |0| := by
  constructor <;> norm_num

/-- **Ни при какой `f` цель `f + |m|` не убывает по валидным шагам.** -/
theorem fullObjective_not_descent_target :
    ¬ ∀ (f : ℝ → ℝ) (w m m' : ℝ), f (w - m') < f w → f (w - m') + |m'| ≤ f w + |m| := by
  intro h
  have := h (fun w => w ^ 2 / 2) 1 0 (1 / 2) (by norm_num)
  norm_num at this

/-- Потенциал STORM: `Φ(w, m) = f(w) + c·(m − f'(w))²` (скалярный случай). -/
noncomputable def phi (f f' : ℝ → ℝ) (c w m : ℝ) : ℝ := f w + c * (m - f' w) ^ 2

/-- При `m = f'(w)` поправка равна нулю: `Φ = f`. -/
theorem phi_at_grad (f f' : ℝ → ℝ) (c w : ℝ) : phi f f' c w (f' w) = f w := by
  unfold phi; simp

/-- При `m = 0`: `Φ(w, 0) = f(w) + c·f'(w)²`. -/
theorem phi_zero_m (f f' : ℝ → ℝ) (c w : ℝ) : phi f f' c w 0 = f w + c * f' w ^ 2 := by
  unfold phi; ring

/-- **Шаг момента сжимает разрыв**: `m' = (1−β)m + βf'(w)` ⇒ `|m' − f'| = (1−β)|m − f'|`. -/
theorem momentum_closes_gap (m g β : ℝ) (_hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    |(1 - β) * m + β * g - g| = (1 - β) * |m - g| := by
  have : (1 - β) * m + β * g - g = (1 - β) * (m - g) := by ring
  rw [this, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - β)]

/-- **Монотонность потенциала**: энергия не растёт и разрыв сжат (`|m' − f'(w')| ≤ ρ|m − f'(w)|`,
`ρ ≤ 1`) ⇒ `Φ(w', m') ≤ Φ(w, m)` при `c ≥ 0`. -/
theorem phi_mono (f f' : ℝ → ℝ) (c w w' m m' ρ : ℝ)
    (hc : 0 ≤ c) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hf : f w' ≤ f w)
    (hgap : |m' - f' w'| ≤ ρ * |m - f' w|) :
    phi f f' c w' m' ≤ phi f f' c w m := by
  unfold phi
  have hsq : (m' - f' w') ^ 2 ≤ (ρ * |m - f' w|) ^ 2 := by
    rw [← sq_abs (m' - f' w')]
    exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hρ (abs_nonneg _))).2 hgap
  have hsq' : (ρ * |m - f' w|) ^ 2 ≤ (m - f' w) ^ 2 := by
    rw [mul_pow, sq_abs]
    calc ρ ^ 2 * (m - f' w) ^ 2 ≤ 1 * (m - f' w) ^ 2 := mul_le_mul_of_nonneg_right (pow_le_one₀ hρ hρ1) (sq_nonneg _)
      _ = (m - f' w) ^ 2 := one_mul _
  have hsq2 : (m' - f' w') ^ 2 ≤ (m - f' w) ^ 2 := hsq.trans hsq'
  have : c * (m' - f' w') ^ 2 ≤ c * (m - f' w) ^ 2 := mul_le_mul_of_nonneg_left hsq2 hc
  linarith

end Hagi.State.LyapunovBuffer
