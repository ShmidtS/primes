/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib

/-!
# Метаболический гомеостаз: связь пластичности с запасом энергии (EHP)

По принципу энергетического гомеостаза (Vicencio-Jimenez et al., 2022) пластичность —
локальная компенсация энергетического дисбаланса, а её интенсивность зависит от
внутреннего запаса энергии `atp ∈ [0, atpMax]`. Здесь скалярная модель трёх связей,
которых нет в остальной формализации:

1. **Голод усиливает синаптическое масштабирование.** Давление `pressure = p₀ + c·s²`
   растёт по дефициту `s = 1 − atp/atpMax`; время до обнуления слабого веса
   (`|w|(1 − pressure)^k ≤ thresh`) убывает по давлению.
2. **Рост требует энергии.** Запись `F` бит по Ландауэру стоит `c·F` энергии; доля `ρ`
   запаса идёт на запись, поэтому рост допустим ⇔ `atp ≥ c·F/ρ`.
3. **Запас ограничен.** `clamp(atp + food − spend, 0, atpMax) ∈ [0, atpMax]`.

Честная граница: уравнения запаса — модель (посылка), а не биология; константы
`p₀`, `c`, `ρ`, `c` — измеряемые величины кода, в теоремах — переменные.
-/

namespace Hagi.Energy

/-- Давление синаптического масштабирования: константа плюс квадрат дефицита. -/
noncomputable def downscalePressure (p0 c s : ℝ) : ℝ := p0 + c * s ^ 2

/-- Давление строго растёт по дефициту при `c > 0`. -/
theorem downscalePressure_strict_mono (p0 c : ℝ) (hc : 0 < c) {s₁ s₂ : ℝ}
    (h1 : 0 ≤ s₁) (h2 : s₁ < s₂) : downscalePressure p0 c s₁ < downscalePressure p0 c s₂ := by
  unfold downscalePressure
  have : s₁ ^ 2 < s₂ ^ 2 := (sq_lt_sq₀ h1 (h1.trans h2.le)).2 h2
  linarith [mul_lt_mul_of_pos_left this hc]

/-- Давление растёт при падении запаса (дефицит `s = 1 − atp/atpMax`). -/
theorem downscalePressure_antitone_atp (p0 c M : ℝ) (hc : 0 < c) (hM : 0 < M) {a₁ a₂ : ℝ}
    (_h1 : 0 ≤ a₁) (h2 : a₂ < a₁) (h3 : a₁ ≤ M) :
    downscalePressure p0 c (1 - a₁ / M) < downscalePressure p0 c (1 - a₂ / M) := by
  have hs : 1 - a₁ / M < 1 - a₂ / M := by
    have : a₂ / M < a₁ / M := by
      rw [div_lt_div_iff₀ hM hM]
      nlinarith
    linarith
  have h0 : 0 ≤ 1 - a₁ / M := by
    have : a₁ / M ≤ 1 := (div_le_one hM).2 h3
    linarith
  exact downscalePressure_strict_mono p0 c hc h0 hs

/-- Условие обнуления слабого веса за `k` шагов масштабирования — в логарифмической
форме: `k ≥ log(thresh/|w|) / log(1 − pressure)`. -/
theorem downscale_reaches_zero_iff (a b p : ℝ) (ha : 0 < a) (hb : 0 < b) (hba : b < a)
    (hp : 0 < p) (hp1 : p < 1) (k : ℕ) :
    (1 - p) ^ k * a ≤ b ↔ -Real.log (b / a) ≤ k * -Real.log (1 - p) := by
  have h1p : 0 < 1 - p := by linarith
  have hlog1 : Real.log (1 - p) < 0 := by
    have h1 : Real.log (1 - p) ≤ (1 - p) - 1 := Real.log_le_sub_one_of_pos h1p
    linarith
  have hba' : b / a < 1 := (div_lt_one ha).2 hba
  have hlogb : Real.log (b / a) < 0 := by
    have : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
    linarith
  have hpos : 0 < (1 - p) ^ k * a := mul_pos (pow_pos h1p k) ha
  have hiff : (1 - p) ^ k * a ≤ b ↔ Real.log ((1 - p) ^ k * a) ≤ Real.log b :=
    (Real.log_le_log_iff hpos hb).symm
  rw [hiff, Real.log_mul (ne_of_gt (pow_pos h1p k)) (ne_of_gt ha), Real.log_pow,
    Real.log_div (ne_of_gt hb) (ne_of_gt ha)]
  have hk : (0 : ℝ) ≤ k := by exact_mod_cast Nat.zero_le k
  constructor <;> intro h
  · nlinarith [mul_le_mul_of_nonneg_left h hk]
  · have : Real.log (1 - p) * k ≤ Real.log b - Real.log a := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (show Real.log (1 - p) * k ≤ Real.log b - Real.log a from this)
      (show (0 : ℝ) ≤ 1 / a by positivity)]

/-- **Голод обнуляет слабые веса быстрее:** при большем давлении порог достигается
за то же или меньшее число шагов. -/
theorem downscale_faster_under_pressure (a b p₁ p₂ : ℝ) (ha : 0 < a) (_hb : 0 < b)
    (_hba : b < a) (_hp1 : 0 < p₁) (hp12 : p₁ ≤ p₂) (hp2 : p₂ < 1) (k : ℕ)
    (h : (1 - p₁) ^ k * a ≤ b) : (1 - p₂) ^ k * a ≤ b := by
  have h1 : 1 - p₂ ≤ 1 - p₁ := by linarith
  have h2 : 0 < 1 - p₂ := by linarith
  have hdom : (1 - p₂) ^ k * a ≤ (1 - p₁) ^ k * a :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h2.le h1 k) ha.le
  exact hdom.trans h


/-- Бюджет записи (бит) из запаса энергии: доля `ρ` запаса, делённая на цену бита. -/
noncomputable def writeBudget (atp c ρ : ℝ) : ℝ := ρ * atp / c

/-- Рост, пишущий `F` бит, допустим ⇔ запас покрывает цену записи. -/
theorem growth_admissible_iff (atp c ρ F : ℝ) (hc : 0 < c) (hρ : 0 < ρ) :
    F ≤ writeBudget atp c ρ ↔ c * F / ρ ≤ atp := by
  unfold writeBudget
  rw [le_div_iff₀ hc, div_le_iff₀ hρ]
  constructor <;> intro h
  · exact le_of_mul_le_mul_left (by nlinarith [h]) hρ
  · nlinarith [mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ ρ by linarith), hc.le]

/-- Допустимость роста монотонна по запасу. -/
theorem growth_admissible_mono (atp₁ atp₂ c ρ F : ℝ) (hc : 0 < c) (hρ : 0 < ρ)
    (h : atp₁ ≤ atp₂) (hF : F ≤ writeBudget atp₁ c ρ) : F ≤ writeBudget atp₂ c ρ := by
  unfold writeBudget at *
  exact hF.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hρ.le) hc.le)

/-- Запас после притока и расхода остаётся в допустимых границах. -/
theorem atp_clamp_bounds (atp food spend M : ℝ) (_h0 : 0 ≤ atp) (_hM : atp ≤ M) (hM0 : 0 ≤ M) :
    0 ≤ min M (max 0 (atp + food - spend)) ∧ min M (max 0 (atp + food - spend)) ≤ M :=
  ⟨by positivity, min_le_left _ _⟩


section Starvation

/-! **Голодание без притока.** При нулевом `food` и положительном расходе `spend` запас
за `t` тактов не превышает `max 0 (atp₀ − t·spend)`: за `⌈atp₀/spend⌉` тактов запас
равен нулю, и ни рост (`growth_admissible_iff`), ни исследовательская интервенция
с положительной ценой (`F > 0`) невозможны — «скука» неминуема без внешнего притока. -/

/-- Рекуррента запаса без притока. -/
noncomputable def atpNoFood (atp spend : ℝ) : ℕ → ℝ
  | 0 => atp
  | t + 1 => max 0 (atpNoFood atp spend t - spend)

theorem atpNoFood_bound (atp spend : ℝ) (_ha : 0 ≤ atp) (hs : 0 ≤ spend) (t : ℕ) :
    atpNoFood atp spend t ≤ max 0 (atp - t * spend) := by
  induction t with
  | zero => simp [atpNoFood]
  | succ n ih =>
    have hs0 : 0 ≤ n * spend := by positivity
    have h1 : max 0 (atpNoFood atp spend n - spend) ≤ max 0 (max 0 (atp - n * spend) - spend) :=
      max_le_max (le_refl _) (sub_le_sub_right ih spend)
    have h2 : max 0 (max 0 (atp - n * spend) - spend) ≤ max 0 (atp - (n + 1) * spend) := by
      have he : atp - n * spend - spend = atp - (n + 1) * spend := by ring
      calc max 0 (max 0 (atp - n * spend) - spend)
          = max 0 (max (0 - spend) (atp - n * spend - spend)) := by
            rw [← max_sub_sub_right 0 (atp - n * spend) spend]
        _ ≤ max 0 (atp - (n + 1) * spend) := by
            rw [he]
            have e : max 0 (atp - (n + 1) * spend)
                = max 0 (max 0 (atp - (n + 1) * spend)) := by simp [max_assoc]
            rw [e]
            exact max_le_max (le_refl 0) (max_le_max (sub_nonpos.mpr hs : 0 - spend ≤ 0) (le_refl _))
    simpa [atpNoFood] using h1.trans h2

theorem atpNoFood_nonneg (atp spend : ℝ) (ha : 0 ≤ atp) (t : ℕ) : 0 ≤ atpNoFood atp spend t := by
  induction t with
  | zero => exact ha
  | succ n _ => simp [atpNoFood]

/-- За `t ≥ atp₀/spend` тактов запас равен нулю. -/
theorem atpNoFood_zero (atp spend : ℝ) (ha : 0 ≤ atp) (hs : 0 < spend) (t : ℕ)
    (ht : atp / spend ≤ t) : atpNoFood atp spend t = 0 := by
  have h := atpNoFood_bound atp spend ha hs.le t
  have hn : atp ≤ (t : ℝ) * spend := (div_le_iff₀ hs).1 ht
  have hz : max 0 (atp - (t : ℝ) * spend) = 0 := by
    rw [max_eq_left]
    linarith
  have h0 := atpNoFood_nonneg atp spend ha t
  rw [hz] at h
  exact le_antisymm h h0

/-- При нулевом запасе ни рост, ни интервенция с положительной ценой недопустимы. -/
theorem starved_blocks_actions (c ρ F : ℝ) (_hρ : 0 < ρ) (hF : 0 < F) :
    ¬ F ≤ writeBudget 0 c ρ := by
  unfold writeBudget
  simp only [mul_zero, zero_div]
  linarith

end Starvation
end Hagi.Energy
