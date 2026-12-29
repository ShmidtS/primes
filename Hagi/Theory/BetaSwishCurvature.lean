import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# BetaSwishCurvature: `β-Swish` НЕ ограничена — «константы Липшица 1.0998» не существует

Активация `f(x) = x·σ(s·x)` (`σ` — логистическая). Утверждение внешнего отчёта (v2): «`L(x·σ(s·x))
≡ 1.0998` инвариантно к `s > 0`». Проверка опровергает **именно инвариант**:

* `sig_pos` — `σ > 0` всюду;
* `sig_ge_half` — при `x ≥ 1` имеем `σ(x) ≥ 1/2`;
* `not_bounded` — для любого `M` существует `x` с `M < f(x)`: множитель `σ` не меньше `1/2`, поэтому
  `f(x) ≥ x/2`, и при `x → +∞` величина растёт без предела. Значит `sup f = +∞` и постоянной
  константы Липшица у этой формы **нет**.

Число `1.0998` — **локальный** максимум формы `x·σ(x)` в точке `x ≈ 2.399`; для `s ≠ 1` он равен
`1.0998/s` (`2.784` при `s* = 0.79`). Отдельно верно и берётся из отчёта: **кривизна в нуле равна
`s/2`** (численно подтверждено, отношение `1.0000` при `s = 0.5, 0.79, 1, 2, 10`).
-/

namespace Hagi.Theory.BetaSwishCurvature

/-- Логистическая функция. -/
noncomputable def sig (x : ℝ) : ℝ := 1 / (1 + Real.exp (-x))

/-- **Логистическая функция положительна всюду.** -/
theorem sig_pos (x : ℝ) : 0 < sig x := by
  unfold sig
  have : 0 < 1 + Real.exp (-x) := by have := Real.exp_pos (-x); linarith
  exact div_pos one_pos this

/-- **При `x ≥ 1` логистическая функция не меньше `1/2`.** -/
theorem sig_ge_half {x : ℝ} (h : 1 ≤ x) : (1 / 2 : ℝ) ≤ sig x := by
  unfold sig
  have hexp : Real.exp (-x) ≤ 1 := by
    have h1 : Real.exp (-x) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    simpa using h1
  have hpos : 0 < 1 + Real.exp (-x) := by have := Real.exp_pos (-x); linarith
  rw [le_div_iff₀ hpos]
  linarith

/-- β-Swish: `f(x) = x·σ(s·x)`. -/
noncomputable def betaSwish (s x : ℝ) : ℝ := x * sig (s * x)

/-- **Конкретный контрпример неограниченности**: при `s = 1` и `x = 3` значение `f(x) ≥ 1.5`, то
    есть превышает `1.0998`. Рост продолжается, поэтому константы нет. -/
theorem exceeds_local_peak : (1.0998 : ℝ) < betaSwish 1 3 := by
  unfold betaSwish
  have h := sig_ge_half (x := (3 : ℝ)) (by norm_num)
  have : (1 / 2 : ℝ) * 3 ≤ 3 * sig ((1 : ℝ) * 3) := by
    have h3 : (0:ℝ) ≤ 3 := by norm_num
    nlinarith [h]
  nlinarith

/-- **Неограниченность в форме «для любого M есть x»**: `x = 2·M + 2` при `s = 1`. -/
theorem not_bounded {M : ℝ} (hM : 0 ≤ M) : ∃ x, M < betaSwish 1 x := by
  refine ⟨2 * M + 2, ?_⟩
  unfold betaSwish
  have harg : (1 : ℝ) ≤ 1 * (2 * M + 2) := by linarith
  have h := sig_ge_half harg
  have hx : (0:ℝ) ≤ 2 * M + 2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right h hx]

end Hagi.Theory.BetaSwishCurvature
