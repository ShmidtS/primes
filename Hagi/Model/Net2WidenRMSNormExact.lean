import Mathlib.Tactic

/-!
# Net2Widen: RMSNorm сохраняет функцию точно

HAGI v14: рост в ширину `d₀ → d₁` без изменения функции — новые строки нулевые, сумма
квадратов `ss` та же, усиление масштабируется как `g₀·√(d₀/d₁)` (`max|Δlogit| < 3e-6`
на `L = 1, d = 32 → 64`). Здесь — точное тождество: выход нормировки не зависит от новой
ширины `d₁`. (Точность `Δlogit` — численный результат, не формализуется.)
-/

namespace Hagi.Model.Net2WidenRMSNormExact

/-- **Net2Widen сохраняет RMSNorm точно.** При расширении `d₀ → d₁` новые строки нулевые
(сумма квадратов `ss` не меняется), усиление масштабируется как `g₀·√(d₀/d₁)`. Тогда
выход **не зависит от новой ширины** `d₁` и равен исходной нормировке:
`(g₀√(d₀/d₁))/√(ss/d₁ + ε·d₀/d₁) = g₀/√(ss/d₀ + ε)` (HAGI v14: `max|Δlogit| < 3e-6`). -/
theorem widen_rms_exact (ss d0 d1 g0 e : ℝ) (h0 : 0 < d0) (h1 : 0 < d1)
    (hss : 0 ≤ ss) (he : 0 ≤ e) :
    (g0 * Real.sqrt (d0 / d1)) / Real.sqrt (ss / d1 + e * d0 / d1) = g0 / Real.sqrt (ss / d0 + e) := by
  have hd0 : d0 ≠ 0 := ne_of_gt h0
  have hd1 : d1 ≠ 0 := ne_of_gt h1
  have hsum : 0 ≤ ss + e * d0 := add_nonneg hss (mul_nonneg he h0.le)
  have hnum : Real.sqrt (d0 / d1) = Real.sqrt d0 / Real.sqrt d1 := Real.sqrt_div h0.le d1
  have hden1 : ss / d1 + e * d0 / d1 = (ss + e * d0) / d1 := (add_div _ _ _).symm
  have hden : Real.sqrt (ss / d1 + e * d0 / d1) = Real.sqrt (ss + e * d0) / Real.sqrt d1 := by
    rw [hden1]; exact Real.sqrt_div hsum d1
  have hbase : (ss + e * d0) / d0 = ss / d0 + e := by
    rw [add_div, mul_div_cancel_right₀ _ hd0]
  have hbsqrt : Real.sqrt (ss / d0 + e) = Real.sqrt (ss + e * d0) / Real.sqrt d0 := by
    rw [← hbase]; exact Real.sqrt_div hsum d0
  rw [hnum, hden, hbsqrt]
  have hs1 : Real.sqrt d1 ≠ 0 := Real.sqrt_ne_zero'.2 h1
  have hs0 : Real.sqrt d0 ≠ 0 := Real.sqrt_ne_zero'.2 h0
  field_simp

end Hagi.Model.Net2WidenRMSNormExact
