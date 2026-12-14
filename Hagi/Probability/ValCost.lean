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
theorem probeCost_base (p q : ℝ) (hp : p ≠ 0) : probeCost p q 1 0 = 1 / p := by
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
theorem probe_worthwhile_iff (p q c f : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hf0 : 0 ≤ f) (hf1 : f < 1) :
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

end Hagi.Probability.ValCost
