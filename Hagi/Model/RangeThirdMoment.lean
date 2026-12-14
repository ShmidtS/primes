/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib

/-!
# RangeThirdMoment — две константы нелинейной мажоранты Беннетта для словаря

Внешний аудит (пункт B): нелинейная мажоранта линии `g_NL(η) = −ηA + (V/M²)(e^{ηM} − 1 − ηM)`
для log-sum-exp `φ(η) = ln Σ_v e^{z_v + η d_v}` требует самосогласованности
`|φ'''| ≤ M·φ''`, где `M` — размах направления `d`. Производные log-sum-exp суть моменты
`d` под softmax-весами `p`: `φ'' = Σ p (d − μ)²` (дисперсия), `φ''' = Σ p (d − μ)³` (третий
центральный момент). Обе нужные константы — элементарные утверждения о моментах величины на
отрезке, без производных:

* `third_central_moment_le_range` — `|μ₃| ≤ M·Var` (точно: двухточечное распределение
  достигает равенства);
* `variance_le_range_sq_div_four` — Поповицу `Var ≤ M²/4`.

Отношение `V/M²` из этих двух констант определяет, когда нелинейная мажоранта выигрывает
у классической диапазонной (`R²/8`): выигрыш есть при `V ≪ M²` (редкие классы создают
размах), проигрыш — при большом квадратичном члене остатка ствола.
-/

set_option relaxedAutoImplicit false

namespace Hagi.Model.RangeThirdMoment

/-- **Две константы нелинейной мажоранты Беннетта для словаря** (внешний аудит, B):
для величины `d` на отрезке `[a, b]` длины `M` с весами `p` — `|μ₃| ≤ M·Var` (третий
центральный момент против дисперсии; точно) и `Var ≤ M²/4` (Поповицу). Производные
log-sum-exp суть моменты под softmax-весами, поэтому это и есть `|φ'''| ≤ M·φ''`. -/
theorem third_central_moment_le_range {V : Type*} [Fintype V] (p d : V → ℝ) (a b μ : ℝ)
    (hp : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1) (hab : ∀ v, a ≤ d v ∧ d v ≤ b)
    (hμ : μ = ∑ v, p v * d v) :
    |∑ v, p v * (d v - μ) ^ 3| ≤ (b - a) * ∑ v, p v * (d v - μ) ^ 2 := by
  classical
  have hμa : a ≤ μ := by
    rw [hμ]
    calc a = ∑ v, p v * a := by rw [← Finset.sum_mul, hp1]; ring
      _ ≤ ∑ v, p v * d v := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hab v).1 (hp v)
  have hμb : μ ≤ b := by
    rw [hμ]
    calc ∑ v, p v * d v ≤ ∑ v, p v * b :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hab v).2 (hp v)
      _ = b := by
        rw [← Finset.sum_mul, hp1]
        ring
  have hdist : ∀ v, d v - μ ≤ b - a ∧ -(b - a) ≤ d v - μ := by
    intro v
    obtain ⟨h1, h2⟩ := hab v
    constructor <;> linarith
  have hlow : -(b - a) * ∑ v, p v * (d v - μ) ^ 2 ≤ ∑ v, p v * (d v - μ) ^ 3 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro v _
      have hnn : 0 ≤ p v * (d v - μ) ^ 2 := mul_nonneg (hp v) (sq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left (hdist v).2 hnn
      calc -(b - a) * (p v * (d v - μ) ^ 2) = p v * (d v - μ) ^ 2 * -(b - a) := by ring
        _ ≤ p v * (d v - μ) ^ 2 * (d v - μ) := hmul
        _ = p v * (d v - μ) ^ 3 := by ring
  have hup : ∑ v, p v * (d v - μ) ^ 3 ≤ (b - a) * ∑ v, p v * (d v - μ) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro v _
      have hnn : 0 ≤ p v * (d v - μ) ^ 2 := mul_nonneg (hp v) (sq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left (hdist v).1 hnn
      calc p v * (d v - μ) ^ 3 = p v * (d v - μ) ^ 2 * (d v - μ) := by ring
        _ ≤ p v * (d v - μ) ^ 2 * (b - a) := hmul
        _ = (b - a) * (p v * (d v - μ) ^ 2) := by ring
  rw [abs_le]
  constructor
  · linarith [hlow]
  · exact hup

/-- Поповицу: дисперсия величины на отрезке длины `M` не превосходит `M²/4`. Вместе с
`third_central_moment_le_range` даёт `|μ₃|/Var ≤ M` и `Var/M² ≤ 1/4` — две константы, от
которых зависит отношение нелинейной мажоранты Беннетта к классической (`V/M²`). -/
theorem variance_le_range_sq_div_four {V : Type*} [Fintype V] (p d : V → ℝ) (a b μ : ℝ)
    (hp : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1) (hab : ∀ v, a ≤ d v ∧ d v ≤ b)
    (hμ : μ = ∑ v, p v * d v) :
    ∑ v, p v * (d v - μ) ^ 2 ≤ (b - a) ^ 2 / 4 := by
  classical
  have hμa : a ≤ μ := by
    rw [hμ]
    calc a = ∑ v, p v * a := by rw [← Finset.sum_mul, hp1]; ring
      _ ≤ ∑ v, p v * d v := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hab v).1 (hp v)
  have hμb : μ ≤ b := by
    rw [hμ]
    calc ∑ v, p v * d v ≤ ∑ v, p v * b :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hab v).2 (hp v)
      _ = b := by
        rw [← Finset.sum_mul, hp1]
        ring
  -- разложение E[(X-μ)²] = E[X²] − μ²
  have hsum : ∑ v, p v * (d v - μ) ^ 2 = (∑ v, p v * d v ^ 2) - μ ^ 2 := by
    have : ∀ v, p v * (d v - μ) ^ 2 = p v * d v ^ 2 - 2 * μ * (p v * d v) + μ ^ 2 * p v := by
      intro v
      ring
    rw [Finset.sum_congr rfl (fun v _ => this v)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hμ, hp1]
    ring
  -- поточечно (d − a)(d − b) ≤ 0 ⇒ d² ≤ (a+b)·d − a·b
  have hpt : ∀ v, p v * d v ^ 2 ≤ p v * ((a + b) * d v - a * b) := by
    intro v
    obtain ⟨h1, h2⟩ := hab v
    have : (d v - a) * (d v - b) ≤ 0 := by nlinarith
    have h' : d v ^ 2 ≤ (a + b) * d v - a * b := by nlinarith
    exact mul_le_mul_of_nonneg_left h' (hp v)
  calc ∑ v, p v * (d v - μ) ^ 2 = (∑ v, p v * d v ^ 2) - μ ^ 2 := hsum
    _ ≤ (∑ v, p v * ((a + b) * d v - a * b)) - μ ^ 2 :=
        sub_le_sub_right (Finset.sum_le_sum fun v _ => hpt v) _
    _ = (a + b) * μ - a * b - μ ^ 2 := by
        rw [Finset.sum_congr rfl (fun v _ => show p v * ((a + b) * d v - a * b)
            = (a + b) * (p v * d v) - (a * b) * p v by ring)]
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hμ, hp1]
        ring
    _ = (μ - a) * (b - μ) := by ring
    _ ≤ (b - a) ^ 2 / 4 := by
        have h1 : (b - a) ^ 2 / 4 - (μ - a) * (b - μ) = ((μ - a) - (b - a) / 2) ^ 2 := by ring
        have h2 : 0 ≤ ((μ - a) - (b - a) / 2) ^ 2 := sq_nonneg _
        linarith

end Hagi.Model.RangeThirdMoment
