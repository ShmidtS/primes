/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic

/-!
# ValCost — стоимость валидации: сколько окон проверять

`ADAPTER_VAL_WINDOWS = 4096` — самая дорогая фаза приёма (57 с → 12 с).
Стоимость `cost n = c₁·n + c₂·r(n)`, `r(n) = A/√n + B/n` — EB-радиус
(`PairedGain.radius`): больше окон — дороже проверка, уже граница.

* `inv_sqrt_convex` — неравенство средней точки для `1/√x`: `r` выпукла по `n`;
* `DiscreteConvex`, `discrete_convex_min` — для дискретно выпуклой
  последовательности локальный минимум глобален: `cost(k) ≤ cost(k+1)`
  достаточно, чтобы `k` был оптимумом (первый порядок `cost' = 0`).
-/

namespace Hagi.Probability.ValCost

/-- Неравенство средней точки для `1/√x` на `(0, ∞)`: выпуклость. -/
theorem inv_sqrt_convex (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    1 / Real.sqrt ((a + b) / 2) ≤ (1 / Real.sqrt a + 1 / Real.sqrt b) / 2 := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have hsm : 0 < Real.sqrt ((a + b) / 2) := Real.sqrt_pos.2 (by linarith)
  have hkey : 2 * Real.sqrt a * Real.sqrt b ≤ Real.sqrt ((a + b) / 2) * (Real.sqrt a + Real.sqrt b) := by
    have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    have hsq2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
    have hmul : Real.sqrt a * Real.sqrt b = Real.sqrt (a * b) := (Real.sqrt_mul ha.le b).symm
    have hmid : Real.sqrt ((a + b) / 2) ^ 2 = (a + b) / 2 := Real.sq_sqrt (by linarith)
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b), sq_nonneg (Real.sqrt ((a+b)/2) * (Real.sqrt a + Real.sqrt b) - 2 * Real.sqrt a * Real.sqrt b)]
  have hprod : (0:ℝ) < Real.sqrt a * Real.sqrt b := mul_pos hsa hsb
  have hsum : (0:ℝ) < Real.sqrt a + Real.sqrt b := by linarith
  have hprod : (0:ℝ) < Real.sqrt a * Real.sqrt b := mul_pos hsa hsb
  have hsum : (0:ℝ) < Real.sqrt a + Real.sqrt b := by linarith
  rw [div_le_iff₀ hsm]
  have hthis : (1 / Real.sqrt a + 1 / Real.sqrt b) / 2
      = (Real.sqrt a + Real.sqrt b) / (2 * Real.sqrt a * Real.sqrt b) := by
    field_simp [ne_of_gt hsa, ne_of_gt hsb]; ring
  rw [hthis, div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0:ℝ) < 2 * Real.sqrt a * Real.sqrt b)]
  nlinarith [hkey]

/-- Дискретная выпуклость: `f (k+1) − f k` не убывает. -/
def DiscreteConvex (f : ℕ → ℝ) : Prop := ∀ k, f (k+1) - f k ≤ f (k+2) - f (k+1)
/-- Для дискретно выпуклой `f` локальный минимум глобален. -/
theorem discrete_convex_min (f : ℕ → ℝ) (hf : DiscreteConvex f) (k : ℕ)
    (h1 : f k ≤ f (k+1)) : ∀ j, k ≤ j → f k ≤ f j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact le_refl _
  | succ j hj ih =>
    have hstep : f (j+1) - f j ≥ f (k+1) - f k := by
      have : ∀ m, k ≤ m → m ≤ j → f (m+1) - f m ≥ f (k+1) - f k := by
        intro m hm hmk
        induction m, hm using Nat.le_induction with
        | base => exact le_refl _
        | succ m hm ihm =>
          have := hf m
          have hle := ihm (Nat.le_of_succ_le hmk)
          linarith
      exact this j hj (le_refl j)
    linarith [ih]
/-- Стоимость валидации: `c₁·n + c₂·r(n)`. -/
noncomputable def cost (c₁ c₂ A B : ℝ) (n : ℕ) : ℝ :=
  c₁ * n + c₂ * (A / Real.sqrt n + B / n)

/-- Ожидаемые затраты на один ПРИНЯТЫЙ шаг при пробе-фильтре: `p` — доля шагов,
которые были бы приняты без пробы; проба стоит долю `c` полного шага и стоит
всем шагам; доля `q` провальных шагов обрывается пробой (заплатив `c`); доля `f`
успешных шагов обрывается ложной тревогой (приняты они уже не будут). -/
noncomputable def probeCost (p q c f : ℝ) : ℝ :=
  ((1 - p) * (q * c + (1 - q)) + p * (f * c + (1 - f))) / (p * (1 - f))

/-- Без пробы (проба стоит полный шаг, `c = 1`) затраты на принятый шаг равны `1/p`. -/
theorem probeCost_base (p q : ℝ) (_hp : p ≠ 0) : probeCost p q 1 0 = 1 / p := by
  have h1 : (1 - p) * (q * 1 + (1 - q)) + p * (0 * 1 + (1 - 0)) = 1 := by ring
  show ((1 - p) * (q * 1 + (1 - q)) + p * (0 * 1 + (1 - 0))) / (p * (1 - 0)) = 1 / p
  rw [h1]
  congr 1
  ring

/-- Проба без ложных тревог (`f = 0`), чувствительная (`q > 0`) и неполная (`c < 1`)
снижает затраты на принятый шаг при любом `p < 1`: экономия `(1 − p)·q·(1 − c)/p`. -/
theorem probeCost_lt_base (p q c : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q)
    (hc1 : c < 1) : probeCost p q c 0 < 1 / p := by
  unfold probeCost
  have hnum : (1 - p) * (q * c + (1 - q)) + p * (0 * c + (1 - 0))
      = 1 - (1 - p) * q * (1 - c) := by ring
  rw [hnum, show p * (1 - 0) = p by ring]
  have hpos : 0 < (1 - p) * q * (1 - c) :=
    mul_pos (mul_pos (sub_pos.mpr hp1) hq) (sub_pos.mpr hc1)
  apply div_lt_div_of_pos_right _ hp0
  linarith

/-- **Критерий проба-фильтра.** Проба выгодна тогда и только тогда, когда доля
ложных тревог `f` не превышает `(1 − c)(1 − p) q / (1 − p(1 − c))`: порог растёт
с долей провалов `1 − p`, чувствительностью `q` и дешевизной `1 − c` пробы. -/
theorem probe_worthwhile_iff (p q c f : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (_hq : 0 ≤ q) (_hq1 : q ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (_hf0 : 0 ≤ f) (hf1 : f < 1) :
    probeCost p q c f ≤ 1 / p ↔ f ≤ (1 - c) * (1 - p) * q / (1 - p * (1 - c)) := by
  have hden1 : 0 < p * (1 - f) := mul_pos hp0 (sub_pos.mpr hf1)
  have hpp : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
  have hcc : 0 ≤ 1 - c := sub_nonneg.mpr hc1.le
  have hden2 : 0 < 1 - p * (1 - c) := by nlinarith [mul_nonneg hpp hcc]
  have hpq : 0 ≤ (1 - p) * (1 - c) := mul_nonneg hpp hcc
  have e1 : (1 - c) * ((1 - p) * q + p * f) - f
      = (1 - c) * (1 - p) * q - f * (1 - p * (1 - c)) := by ring
  have e2 : (1 - p) * (q * c + (1 - q)) + p * (f * c + (1 - f))
      = 1 - (1 - c) * ((1 - p) * q + p * f) := by ring
  have e3 : 1 / p * (p * (1 - f)) = 1 - f := by field_simp
  unfold probeCost
  rw [div_le_iff₀ hden1]
  rw [e3]
  rw [e2]
  rw [le_div_iff₀ hden2]
  constructor <;> intro h <;> linarith

/-- Замкнутая форма: стоимость шага `1 − (1 − c)·((1 − p)·q + p·f)` — экономия на
прерванных провалах `(1 − p)·q` минус потерянные успешные `p·f`, обе умножены на
долю несделанного `(1 − c)`; делится на долю дошедших до приёма `p·(1 − f)`. -/
theorem probeCost_eq (p q c f : ℝ) : probeCost p q c f
    = (1 - (1 - c) * ((1 - p) * q + p * f)) / (p * (1 - f)) := by
  unfold probeCost
  ring

theorem probeCost_anti_q (p q₁ q₂ c f : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (_hq0 : 0 ≤ q₁)
    (hq : q₁ ≤ q₂) (hf : f < 1) (hc : c ≤ 1) : probeCost p q₂ c f ≤ probeCost p q₁ c f := by
  rw [probeCost_eq, probeCost_eq]
  apply div_le_div_of_nonneg_right _ (mul_nonneg hp.le (sub_nonneg.mpr hf.le))
  have : (1 - p) * q₁ ≤ (1 - p) * q₂ := mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hp1)
  have h6 : (1 - c) * ((1 - p) * q₁) ≤ (1 - c) * ((1 - p) * q₂) :=
    mul_le_mul_of_nonneg_left this (sub_nonneg.mpr hc)
  have h7 : (1 - c) * ((1 - p) * q₁ + p * f) = (1 - c) * ((1 - p) * q₁) + (1 - c) * (p * f) := by ring
  have h8 : (1 - c) * ((1 - p) * q₂ + p * f) = (1 - c) * ((1 - p) * q₂) + (1 - c) * (p * f) := by ring
  rw [h7, h8]; linarith

theorem probeCost_mono_f (p q c f u : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (hu : 0 ≤ u)
    (_hf0 : 0 ≤ f) (hfu : f + u < 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hc0 : 0 ≤ c) (hc : c ≤ 1) :
    probeCost p q c f ≤ probeCost p q c (f + u) := by
  have hp1' : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hcc : 0 ≤ 1 - c := sub_nonneg.mpr hc
  have hq' : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hkey : 0 ≤ 1 - (1 - c) * (p + (1 - p) * q) := by
    have hprod : 0 ≤ (1 - p) * (1 - q) := mul_nonneg hp1' hq'
    have hr : 1 - p - (1 - p) * q = (1 - p) * (1 - q) := by ring
    have hr2 : 1 - (1 - c) * (p + (1 - p) * q)
        = (1 - p - (1 - p) * q) + ((p + (1 - p) * q) - (1 - c) * (p + (1 - p) * q)) := by ring
    rw [hr2, hr]
    have hX : 0 ≤ p + (1 - p) * q := by nlinarith [mul_nonneg (sub_nonneg.mpr hp1) hq]
    nlinarith [mul_nonneg hc0 hX]
  have hle : (1 - c) * (p + (1 - p) * q) ≤ 1 := by linarith
  rw [probeCost_eq, probeCost_eq]
  have hden1 : 0 < p * (1 - f) := by nlinarith
  have hden2 : 0 < p * (1 - (f + u)) := by nlinarith
  rw [div_le_div_iff₀ hden1 hden2]
  have e1 : (1 - (1 - c) * ((1 - p) * q + p * (f + u))) * (p * (1 - f))
      = (1 - (1 - c) * ((1 - p) * q + p * f)) * (p * (1 - f))
        - (1 - c) * p * u * (p * (1 - f)) := by ring
  have e2 : (1 - (1 - c) * ((1 - p) * q + p * f)) * (p * (1 - (f + u)))
      = (1 - (1 - c) * ((1 - p) * q + p * f)) * (p * (1 - f))
        - (1 - (1 - c) * ((1 - p) * q + p * f)) * (p * u) := by ring
  have e3 : (1 - (1 - c) * ((1 - p) * q + p * f)) * (p * u)
        - (1 - c) * p * u * (p * (1 - f)) = p * u * (1 - (1 - c) * (p + (1 - p) * q)) := by ring
  have h3 : 0 ≤ p * u * (1 - (1 - c) * (p + (1 - p) * q)) :=
    mul_nonneg (mul_nonneg hp.le hu) hkey
  linarith

/-- Ядро тождества (степень 3). -/
theorem probe_threshold_core (A p u₁ u₂ : ℝ) :
    u₂ * A * (1 - p * u₁) - u₁ * A * (1 - p * u₂) = A * (u₂ - u₁) := by ring

/-- **Порог ложных тревог проба-фильтра убывает по цене пробы.** Дешёвый ранний гейт
терпит больше ложных тревог: `T(c) = (1−c)(1−p)q / (1 − p(1−c))` возрастает по
`1 − c` при `p ≤ 1`, `q ≥ 0`. Если вред старым доменам возникает рано и не растёт с
числом шагов (книга: доля откатов 0.67–0.79 и медиана worst_growth ≈ 1.3 nat во всех
квинтилях числа шагов, 28…11120), чувствительность `q` раннего гейта та же, и
оптимум — самая ранняя точка, где `q` уже насыщено. -/
theorem probe_threshold_anti_c (p q c₁ c₂ : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) (hq : 0 ≤ q)
    (hc₁0 : 0 ≤ c₁) (hc₂0 : 0 ≤ c₂) (_hc₁ : c₁ ≤ 1) (_hc₂ : c₂ ≤ 1) (h : c₁ ≤ c₂) :
    (1 - c₂) * (1 - p) * q / (1 - p * (1 - c₂)) ≤ (1 - c₁) * (1 - p) * q / (1 - p * (1 - c₁)) := by
  have hA : 0 ≤ (1 - p) * q := mul_nonneg (sub_nonneg.mpr hp1.le) hq
  have hpc₁ : p * (1 - c₁) ≤ p * 1 := mul_le_mul_of_nonneg_left (show 1 - c₁ ≤ 1 by linarith) hp0
  have hpc₂ : p * (1 - c₂) ≤ p * 1 := mul_le_mul_of_nonneg_left (show 1 - c₂ ≤ 1 by linarith) hp0
  rw [mul_one] at hpc₁ hpc₂
  have hd1 : 0 < 1 - p * (1 - c₁) := by linarith
  have hd2 : 0 < 1 - p * (1 - c₂) := by linarith
  rw [div_le_div_iff₀ hd2 hd1]
  have core := probe_threshold_core ((1 - p) * q) p (1 - c₁) (1 - c₂)
  have hnn : 0 ≤ (1 - p) * q * (c₂ - c₁) := mul_nonneg hA (sub_nonneg.mpr h)
  have e3 : (1 - c₂) * (1 - p) * q * (1 - p * (1 - c₁))
      - (1 - c₁) * (1 - p) * q * (1 - p * (1 - c₂)) = -(1 - p) * q * (c₂ - c₁) := by
    convert core using 1 <;> ring
  linarith




/-- **Критерий пробы с бюджетом качества.** Проба выгодна по затратам и теряет не
более `δ` принятых шагов на шаг ⟺ `f ≤ min(границы_затрат, δ/p)`. -/
theorem probe_worthwhile_budget_iff (p q c f δ : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 ≤ q)
    (hq1 : q ≤ 1) (hc0 : 0 ≤ c) (hc1 : c < 1) (hf0 : 0 ≤ f) (hf1 : f < 1) (_hδ : 0 ≤ δ) :
    probeCost p q c f ≤ 1 / p ∧ f * p ≤ δ
      ↔ f ≤ min ((1 - c) * (1 - p) * q / (1 - p * (1 - c))) (δ / p) := by
  rw [probe_worthwhile_iff p q c f hp0 hp1 hq hq1 hc0 hc1 hf0 hf1, le_min_iff]
  constructor
  · intro h
    exact ⟨h.1, (le_div_iff₀ hp0).mpr h.2⟩
  · intro h
    exact ⟨h.1, (le_div_iff₀ hp0).mp h.2⟩

end Hagi.Probability.ValCost
