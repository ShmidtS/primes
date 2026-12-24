import Hagi.Research.GrowthBridge
import Hagi.Model.SoftmaxPerturb

/-!
# FixedGainBridgeLimit — предел моста роста при фиксированном выигрыше

В `Hagi.Unified.growth_state_geometric_growth_probabilistic` (`GrowthBridge.lean`)
мост `hbridge` требует `log C_{t+1} − log C_t ≥ a·s_t − eps t`, где `C t` — capability
состояния `growCycle t (S ω)`, а `s t ω` — случайный успех. Но переход `grow` сохраняет
`effects` (`grow S).effects = S.effects`, `rfl`), поэтому выигрыш вдоль траектории
постоянен (`growCycle_growGain`) и `C t = C 0 + t·g` (`growCycle_capability`).

Отсюда точная форма приращения (`growCycle_log_increment`):
`log C_{t+1} − log C_t = log (1 + g / C_t)`, и при `g > 0` оно не превосходит `1/t`
(`log_increment_le`). Следствие `fixed_gain_bridge_fails`: при положительном старте,
положительном выигрыше, `a > 0`, `p0 > 0` и успехе не ниже `p0` мост с `eps = 0`
нарушается на некотором шаге. То есть фиксированный выигрыш несовместим с
постоянным случайным успехом: предпосылки теоремы с `eps ≡ 0` не могут все выполняться
для i.i.d.-процесса успеха с положительной вероятностью. Это ограничение самой модели
роста (`grow` с неизменными `effects`), а не доказательства.
-/

namespace Hagi.Unified

open Hagi.System
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Точный вид логарифмического приращения вдоль growCycle. -/
theorem growCycle_log_increment (S : GrowthState X) (t : ℕ)
    (hC : 0 < (growCycle t S).capability) (hg : 0 ≤ S.effects.growGain) :
    Real.log ((growCycle (t + 1) S).capability) - Real.log ((growCycle t S).capability)
      = Real.log (1 + (growCycle t S).effects.growGain / (growCycle t S).capability) := by
  have hgC : (growCycle t S).effects.growGain = S.effects.growGain := growCycle_growGain t S
  have hne : 1 + (growCycle t S).effects.growGain / (growCycle t S).capability ≠ 0 := by
    rw [hgC]; positivity
  rw [growCycle_succ, growMul_eq_grow, additive_as_multiplicative (growCycle t S) hC,
    Real.log_mul (ne_of_gt hC) hne]
  abel

/-- Для фиксированного усиления g > 0 и C > 0: log (1 + g/(C + t g)) ≤ 1/t. -/
theorem log_increment_le (C g : ℝ) (hC : 0 < C) (hg : 0 < g) (t : ℕ) (ht : 0 < t) :
    Real.log (1 + g / (C + (t : ℝ) * g)) ≤ 1 / (t : ℝ) := by
  calc Real.log (1 + g / (C + (t : ℝ) * g)) ≤ g / (C + (t : ℝ) * g) :=
        Hagi.Model.SoftmaxPerturb.log_one_add_le _ (by positivity)
    _ ≤ 1 / (t : ℝ) := by
        have hCt : 0 < C + (t : ℝ) * g := by positivity
        have ht' : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
        rw [div_le_div_iff₀ hCt ht']
        have : (C + (t : ℝ) * g) = C + (t : ℝ) * g := rfl
        nlinarith [mul_pos ht' hg, sq_nonneg C]

/-- Предел моста роста при ФИКСИРОВАННОМ усилении: положительный старт,
положительное усиление, `a > 0`, `p0 > 0`, успех ограничен снизу через `p0` —
мост с `eps = 0` терпит неудачу на некотором шаге. growCycle с фиксированным
усилением не может поддерживать устойчивый успех. -/
theorem fixed_gain_bridge_fails (S : GrowthState X) (s : ℕ → ℝ) (a p0 : ℝ)
    (hC0 : 0 < S.capability) (hg : 0 < S.effects.growGain) (ha : 0 < a) (hp0 : 0 < p0)
    (hs : ∀ t, p0 ≤ s t) :
    ∃ t : ℕ, ¬ (Real.log ((growCycle (t + 1) S).capability)
        - Real.log ((growCycle t S).capability) ≥ a * s t) := by
  have hCpos : ∀ t, 0 < (growCycle t S).capability := by
    intro t
    rw [growCycle_capability]
    have : 0 ≤ (t : ℝ) * S.effects.growGain := by positivity
    linarith
  have hp : 0 < a * p0 := mul_pos ha hp0
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ε := a * p0) hp
  refine ⟨n + 1, ?_⟩
  have ht : 0 < n + 1 := Nat.succ_pos n
  have ht' : 1 / ((n + 1 : ℕ) : ℝ) < a * p0 := by simpa using hn
  have hinc := growCycle_log_increment S (n + 1) (hCpos (n + 1)) (le_of_lt hg)
  have hle : Real.log ((growCycle (n + 1 + 1) S).capability)
      - Real.log ((growCycle (n + 1) S).capability) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
    rw [hinc, growCycle_growGain, growCycle_capability]
    exact log_increment_le S.capability S.effects.growGain hC0 hg (n + 1) ht
  intro hbridge
  have h1 : a * p0 ≤ a * s (n + 1) := mul_le_mul_of_nonneg_left (hs (n + 1)) (le_of_lt ha)
  have hcast : ((n + 1 : ℕ) : ℝ) = 1 + (n : ℝ) := by push_cast; ring
  rw [hcast] at hle
  have hn' : 1 / (1 + (n : ℝ)) < a * p0 := by
    have : (1 : ℝ) + (n : ℝ) = (n : ℝ) + 1 := by ring
    rw [this]; exact hn
  linarith

end Hagi.Unified
