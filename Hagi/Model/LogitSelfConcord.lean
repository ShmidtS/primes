/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# LogitSelfConcord — 1-самосогласованность логистической потери

Синтез V11 (п. А.2): для `ℓ(t) = log(1 + eᵗ)` верно точное тождество
`ℓ'''(t)/ℓ''(t) = −tanh(t/2)`, откуда `|ℓ'''| ≤ ℓ''` (1-самосогласованность,
Bachmann–Nemirovski) и глобальная граница `|ℓ'''| ≤ 1/(6√3) ≈ 0.0962`.
Это объединяет безопасный шаг `CEJacobianMajorizer`, локальную
экспоненциальную границу `BennettOneSided` и квадратичную сходимость
демпфированного Ньютона.

Формализовано (без новых аксиом):
* `hasDerivAt_logitLoss` — `ℓ' = σ`; `hasDerivAt_sigmoid_sq` — `ℓ'' = σ(1−σ)`;
  `hasDerivAt_logitLoss_third` — `ℓ''' = σ(1−σ)(1−2σ)`;
* `one_sub_two_sigmoid` — `1 − 2σ(t) = −tanh(t/2)` (точное тождество);
* `abs_third_le_second` — `|ℓ'''| ≤ ℓ''`;
* `x_one_sub_sq_le`, `abs_third_le_global` — `|ℓ'''| ≤ 1/(6√3)`;
* `second_nonneg_le` — `0 ≤ ℓ'' ≤ 1/4`.
-/

set_option relaxedAutoImplicit false

namespace Hagi.Model.LogitSelfConcord

/-- Логистическая потеря `ℓ(t) = log(1 + eᵗ)`. -/
noncomputable def logitLoss (t : ℝ) : ℝ := Real.log (1 + Real.exp t)
/-- e^t(1 + e^{-t}) = 1 + e^t. -/
theorem exp_one_add (t : ℝ) : Real.exp t * (1 + Real.exp (-t)) = 1 + Real.exp t := by
  have h : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc Real.exp t * (1 + Real.exp (-t)) = Real.exp t + Real.exp t * Real.exp (-t) := by ring
    _ = 1 + Real.exp t := by rw [h]; ring

theorem hasDerivAt_logitLoss (t : ℝ) :
    HasDerivAt logitLoss (Real.sigmoid t) t := by
  have h1 : HasDerivAt (fun t : ℝ => (1:ℝ) + Real.exp t) (Real.exp t) t := by
    convert (Real.hasDerivAt_exp t).add_const (1:ℝ) using 1 ; ring
  have h2 := (Real.hasDerivAt_log (x := 1 + Real.exp t) (by positivity : (1:ℝ) + Real.exp t ≠ 0)).comp t h1
  have hs : Real.exp t / (1 + Real.exp t) = Real.sigmoid t := by
    unfold Real.sigmoid; field_simp; exact exp_one_add t
  have h2' : HasDerivAt logitLoss (Real.exp t * (1 + Real.exp t)⁻¹) t := by
    unfold logitLoss
    simpa [Function.comp_def, mul_comm] using h2
  rw [← hs]
  convert h2' using 1 <;> ring
/-- Вторая производная: `ℓ''(t) = σ(t)·(1 − σ(t))`. -/
theorem hasDerivAt_sigmoid_sq (t : ℝ) :
    HasDerivAt Real.sigmoid (Real.sigmoid t * (1 - Real.sigmoid t)) t :=
  Real.hasDerivAt_sigmoid t
/-- Третья производная: `ℓ'''(t) = σ(1−σ)(1−2σ)`. -/
theorem hasDerivAt_logitLoss_third (t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sigmoid t * (1 - Real.sigmoid t))
      (Real.sigmoid t * (1 - Real.sigmoid t) * (1 - 2 * Real.sigmoid t)) t := by
  convert (Real.hasDerivAt_sigmoid t).mul ((hasDerivAt_const (1:ℝ) (x := t)).sub (Real.hasDerivAt_sigmoid t)) using 1
  simp only [Pi.sub_apply, zero_sub]
  ring
/-- `1 − 2σ(t) = −tanh(t/2)`. -/
theorem one_sub_two_sigmoid (t : ℝ) : 1 - 2 * Real.sigmoid t = -Real.tanh (t / 2) := by
  rw [Real.tanh_eq, Real.sigmoid_def]
  have e1 : Real.exp (-(t / 2)) = (Real.exp (t / 2))⁻¹ := Real.exp_neg (t / 2)
  have e2 : Real.exp t = Real.exp (t / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (-t) = (Real.exp (t / 2) ^ 2)⁻¹ := by rw [Real.exp_neg, e2]
  rw [e3, e1]
  field_simp
  ring
/-- **1-самосогласованность:** `|ℓ'''(t)| ≤ ℓ''(t)` для всех `t`. -/
theorem abs_third_le_second (t : ℝ) :
    |Real.sigmoid t * (1 - Real.sigmoid t) * (1 - 2 * Real.sigmoid t)|
      ≤ Real.sigmoid t * (1 - Real.sigmoid t) := by
  have h0 := Real.sigmoid_nonneg t
  have h1 := Real.sigmoid_le_one t
  have h : |1 - 2 * Real.sigmoid t| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  calc |Real.sigmoid t * (1 - Real.sigmoid t) * (1 - 2 * Real.sigmoid t)|
      = (Real.sigmoid t * (1 - Real.sigmoid t)) * |1 - 2 * Real.sigmoid t| := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1))]
    _ ≤ (Real.sigmoid t * (1 - Real.sigmoid t)) * 1 := mul_le_mul_of_nonneg_left h (mul_nonneg h0 (sub_nonneg.mpr h1))
    _ = Real.sigmoid t * (1 - Real.sigmoid t) := mul_one _
/-- **Точечная оценка:** при `0 ≤ x ≤ 1` имеем `x(1 − x²) ≤ 2/(3√3)`. -/
theorem x_one_sub_sq_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x * (1 - x ^ 2) ≤ 2 / (3 * Real.sqrt 3) := by
  have hrp : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hr2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have key : (0:ℝ) ≤ (Real.sqrt 3 * x - 1) ^ 2 * (Real.sqrt 3 * x + 2) :=
    mul_nonneg (sq_nonneg _) (by nlinarith)
  have hr3 : (Real.sqrt 3) ^ 3 = 3 * Real.sqrt 3 := by nlinarith
  have h' : (Real.sqrt 3 * x - 1) ^ 2 * (Real.sqrt 3 * x + 2)
      = 3 * (x ^ 3 * Real.sqrt 3) - 3 * (x * Real.sqrt 3) + 2 := by
    have e1 : (Real.sqrt 3 * x - 1) ^ 2 * (Real.sqrt 3 * x + 2)
        = (Real.sqrt 3 * x) ^ 3 - 3 * (Real.sqrt 3 * x) + 2 := by ring
    have e2 : (Real.sqrt 3 * x) ^ 3 = 3 * Real.sqrt 3 * x ^ 3 := by rw [mul_pow, hr3]
    rw [e1, e2]; ring
  rw [h'] at key
  rw [le_div_iff₀ (by positivity)]
  have hxx : 3 * (x * Real.sqrt 3) ≤ 3 * Real.sqrt 3 := by nlinarith
  nlinarith

/-- **Глобальная граница третьей производной:** `|ℓ'''(t)| ≤ 1/(6√3)`. -/
theorem abs_third_le_global (t : ℝ) :
    |Real.sigmoid t * (1 - Real.sigmoid t) * (1 - 2 * Real.sigmoid t)| ≤ 1 / (6 * Real.sqrt 3) := by
  have h0 := Real.sigmoid_nonneg t
  have h1 := Real.sigmoid_le_one t
  have hx : |1 - 2 * Real.sigmoid t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hx0 : (0:ℝ) ≤ |1 - 2 * Real.sigmoid t| := abs_nonneg _
  have hid : Real.sigmoid t * (1 - Real.sigmoid t) = (1 - |1 - 2 * Real.sigmoid t| ^ 2) / 4 := by
    have hs : |1 - 2 * Real.sigmoid t| ^ 2 = (1 - 2 * Real.sigmoid t) ^ 2 := sq_abs _
    rw [hs]; ring
  rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h1), hid]
  calc (1 - |1 - 2 * Real.sigmoid t| ^ 2) / 4 * |1 - 2 * Real.sigmoid t|
      = (|1 - 2 * Real.sigmoid t| * (1 - |1 - 2 * Real.sigmoid t| ^ 2)) / 4 := by ring
    _ ≤ (2 / (3 * Real.sqrt 3)) / 4 := by simpa using (div_le_div_of_nonneg_right (x_one_sub_sq_le _ hx0 hx) (by norm_num : (0:ℝ) ≤ 4))
    _ = 1 / (6 * Real.sqrt 3) := by ring

/-- **Вторая производная ограничена:** `0 ≤ ℓ''(t) ≤ 1/4`. -/
theorem second_nonneg_le (t : ℝ) : 0 ≤ Real.sigmoid t * (1 - Real.sigmoid t) ∧
    Real.sigmoid t * (1 - Real.sigmoid t) ≤ 1 / 4 := by
  have h0 := Real.sigmoid_nonneg t
  have h1 := Real.sigmoid_le_one t
  exact ⟨mul_nonneg h0 (sub_nonneg.mpr h1), by nlinarith [sq_nonneg (Real.sigmoid t - 1 / 2)]⟩

end Hagi.Model.LogitSelfConcord
