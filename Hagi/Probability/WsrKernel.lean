/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# WsrKernel — ядро WSR (пункт TO-CODE 20i): точная редукция

Утверждение 20i (численно верно, 768k точек, 0 нарушений; доказательство
получено от Oracle, см. `docs/TO-CODE-AGENT-constants.md`, 21s): для
бернуллиевской `Y` с `P(Y=1) = μ` и `ψ_E(λ) = −ln(1−λ) − λ`:

  E[exp(λ(Y−μ) − ψ_E(λ)(Y−μ)²)] ≤ 1.

Здесь формализована **алгебраическая часть** доказательства (без
производных): точная эквивалентность исходного неравенства одномерному
неравенству относительно `K = e^{λ − ψ(1−2μ)}` и тождество
`K = ρ^{2(1−μ)}/(1−λ)`, `ρ = (1−λ)e^{λ}`, на котором держится редукция.
Аналитическая часть замкнута в `Hagi.Probability.WsrKernelPointwise` (`exp_bound_all`,
Fan–Grama–Liu: `exp(λξ − ψ_E(λ)ξ²) ≤ 1 + λξ` для `ξ ≥ −1`) и следствии `wsrF_le_one`
(Бернулли: `wsrF μ λ ≤ 1`).
-/

namespace Hagi.Probability.WsrKernel

open Real

/-- `ψ_E(λ) = −ln(1−λ) − λ` — функция Беннетта для ограниченных сверху слагаемых. -/
noncomputable def psiE (lam : ℝ) : ℝ := -Real.log (1 - lam) - lam

/-- Левая часть 20i для бернуллиевской `Y`: взвешенная сумма двух значений. -/
noncomputable def wsrF (mu lam : ℝ) : ℝ :=
  (1 - mu) * Real.exp (-lam * mu - psiE lam * mu ^ 2)
    + mu * Real.exp (lam * (1 - mu) - psiE lam * (1 - mu) ^ 2)

/-- Тождество `e^{−ψ_E(λ)} = (1−λ)e^{λ}`. -/
theorem exp_neg_psiE (lam : ℝ) (hlam : lam < 1) :
    Real.exp (-psiE lam) = (1 - lam) * Real.exp lam := by
  have e : Real.exp (Real.log (1 - lam)) = 1 - lam := Real.exp_log (by linarith)
  unfold psiE
  rw [neg_sub, Real.exp_sub, Real.exp_neg, e, div_inv_eq_mul, mul_comm]

/-- **Ядро редукции:** `K = e^{λ − ψ_E(λ)(1−2μ)}` равно `ρ^{2(1−μ)}/(1−λ)`,
где `ρ = (1−λ)e^{λ} = e^{−ψ_E(λ)}`. -/
theorem wsr_K_identity (mu lam : ℝ) (hlam : lam < 1) :
    Real.exp (lam - psiE lam * (1 - 2 * mu))
      = ((1 - lam) * Real.exp lam) ^ (2 * (1 - mu)) / (1 - lam) := by
  have hrho : (0 : ℝ) < (1 - lam) * Real.exp lam := by positivity
  have h1 : (0 : ℝ) < 1 - lam := by linarith
  have hlog : Real.log ((1 - lam) * Real.exp lam) = Real.log (1 - lam) + lam := by
    rw [Real.log_mul (ne_of_gt h1) (by positivity), Real.log_exp]
  have hR : ((1 - lam) * Real.exp lam) ^ (2 * (1 - mu)) / (1 - lam)
      = Real.exp (2 * (1 - mu) * lam + (2 * (1 - mu) - 1) * Real.log (1 - lam)) := by
    rw [Real.rpow_def_of_pos hrho _, hlog, ← Real.exp_log h1, ← Real.exp_sub]
    congr 1
    simp only [Real.log_exp]
    ring
  rw [hR]
  apply Real.exp_injective
  unfold psiE
  ring

/-- `ψ_E` неотрицательна на `[0, 1)`. -/
theorem psiE_nonneg (lam : ℝ) (_h0 : 0 ≤ lam) (h1 : lam < 1) : 0 ≤ psiE lam := by
  have h := Real.log_le_sub_one_of_pos (sub_pos.mpr h1)
  have h2 : Real.log (1 - lam) ≤ -lam := by
    convert h using 1
    ring
  unfold psiE
  linarith
/-- **Центр квадрата отклонения от предсказуемого среднего** (Martinez-Taboada, Ramdas
2025, Thm 4.1): при `E X = μ` и `Var X = σ²` для любой предсказуемой точки `μ̂` выполнено
`E[(X − μ̂)²] = σ² + (μ̂ − μ)²`. Отсюда член Et в их Cor. 4.2. -/
theorem sq_center_shift {n : ℕ} (q : Fin n → ℝ) (X : Fin n → ℝ) (μ μhat σ2 : ℝ)
    (hq1 : ∑ i, q i = 1) (hmean : ∑ i, q i * X i = μ)
    (hvar : ∑ i, q i * (X i - μ) ^ 2 = σ2) :
    ∑ i, q i * (X i - μhat) ^ 2 = σ2 + (μhat - μ) ^ 2 := by
  have h : ∀ i, q i * (X i - μhat) ^ 2
      = q i * (X i - μ) ^ 2 + 2 * q i * (X i - μ) * (μ - μhat) + q i * (μ - μhat) ^ 2 := by
    intro i; ring
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib, Finset.sum_add_distrib, hvar]
  have hS2 : ∑ x, q x * (μ - μhat) ^ 2 = (μ - μhat) ^ 2 := by
    rw [← Finset.sum_mul, hq1, one_mul]
  have hS1 : ∑ x, 2 * q x * (X x - μ) * (μ - μhat) = 0 := by
    have : ∀ x, 2 * q x * (X x - μ) * (μ - μhat)
        = (2 * (μ - μhat)) * (q x * X x) - (2 * (μ - μhat) * μ) * q x := by
      intro x; ring
    rw [Finset.sum_congr rfl (fun x _ => this x)]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hmean, hq1]
    ring
  rw [hS1, hS2]
  ring

/-- Производная `ψ_E`: `ψ_E'(x) = x/(1 − x)`. -/
theorem hasDerivAt_psiE (x : ℝ) (hx : x < 1) :
    HasDerivAt psiE (x / (1 - x)) x := by
  have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
  have hlog : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - x)) x := by
    convert (hasDerivAt_log (by linarith : (1 - x : ℝ) ≠ 0)).comp x h1 using 1
    · simp only [Function.comp_def]
    · simp only [mul_neg]
      ring
  have h2 : HasDerivAt (fun y : ℝ => -Real.log (1 - y) - y) (-(-1 / (1 - x)) - 1) x :=
    hlog.neg.sub (hasDerivAt_id x)
  unfold psiE
  convert h2 using 1
  field_simp
  ring

open Real intervalIntegral MeasureTheory in
/-- **Интегральная форма `ψ_E`.** Для `x ∈ [0, 1)`: `ψ_E(x) = ∫₀^x t/(1−t) dt`. -/
theorem psiE_eq_integral (x : ℝ) (hx0 : 0 ≤ x) (hx : x < 1) :
    psiE x = ∫ t in 0..x, t / (1 - t) := by
  have hD : ∀ y ∈ Set.uIcc 0 x, HasDerivAt psiE (y / (1 - y)) y := by
    intro y hy
    rw [Set.uIcc_of_le hx0] at hy
    exact hasDerivAt_psiE y (by linarith [(Set.mem_Icc.mp hy).2])
  have hint : IntervalIntegrable (fun y : ℝ => y / (1 - y)) MeasureTheory.volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx0]
    have hc1 : ContinuousOn (fun _ : ℝ => (1:ℝ)) (Set.Icc 0 x) := continuousOn_const
    refine ContinuousOn.div continuousOn_id (hc1.sub continuousOn_id) ?_
    intro y hy
    have h2 := (Set.mem_Icc.mp hy).2
    intro h
    have h1 : (1:ℝ) = y := sub_eq_zero.mp h
    linarith
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := psiE)
    (f' := fun y => y / (1 - y)) hD hint
  have h0 : psiE 0 = 0 := by unfold psiE; norm_num
  rw [h0, sub_zero] at key
  exact key.symm

open Real intervalIntegral MeasureTheory in
/-- **Нормированная `ψ_E` — среднее по единичному отрезку.** Для `x ∈ (0, 1)`:
`ψ_E(x)/x² = ∫₀¹ s/(1 − x·s) ds` (замена `t = x·s`). -/
theorem psiE_div_sq_eq_integral (x : ℝ) (hx0 : 0 < x) (hx : x < 1) :
    psiE x / x ^ 2 = ∫ s in 0..1, s / (1 - x * s) := by
  rw [psiE_eq_integral x hx0.le hx]
  have h := intervalIntegral.smul_integral_comp_mul_right (fun t => t / (1 - t)) (a := 0) (b := 1) x
  simp only [smul_eq_mul, zero_mul, one_mul] at h
  have hcm := intervalIntegral.integral_const_mul (a := 0) (b := 1) (μ := MeasureTheory.volume)
    (x * (x ^ 2)⁻¹) (fun s : ℝ => s * x / (1 - s * x))
  rw [← h, div_eq_mul_inv]
  have hL : (x * ∫ s in 0..1, s * x / (1 - s * x)) * (x ^ 2)⁻¹
      = (x * (x ^ 2)⁻¹) * ∫ s in 0..1, s * x / (1 - s * x) := by ring
  rw [hL, ← hcm]
  refine intervalIntegral.integral_congr ?_
  intro s hs
  have hs0 : (0:ℝ) ≤ s := (Set.mem_Icc.mp hs).1
  have hs1 : s ≤ 1 := (Set.mem_Icc.mp hs).2
  have hden : 1 - s * x ≠ 0 := by
    have : s * x < 1 := by nlinarith
    linarith
  field_simp

open Real intervalIntegral MeasureTheory in
/-- **Нормированная `ψ_E` не убывает** (Martinez-Taboada, Ramdas 2025, Lemma B.1, ядро):
для `0 < x ≤ y < 1` выполнено `ψ_E(x)/x² ≤ ψ_E(y)/y²`: подынтегральное `s/(1 − x·s)`
растёт по `x` поточечно. -/
theorem psiE_div_sq_mono (x y : ℝ) (hx0 : 0 < x) (hxy : x ≤ y) (hy : y < 1) :
    psiE x / x ^ 2 ≤ psiE y / y ^ 2 := by
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  rw [psiE_div_sq_eq_integral x hx0 (lt_of_le_of_lt hxy hy), psiE_div_sq_eq_integral y hy0 hy]
  have hint : ∀ z : ℝ, z < 1 → IntervalIntegrable (fun s : ℝ => s / (1 - z * s))
      MeasureTheory.volume 0 1 := by
    intro z hz
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    have hc1 : ContinuousOn (fun _ : ℝ => (1:ℝ)) (Set.Icc 0 1) := continuousOn_const
    refine ContinuousOn.div continuousOn_id (hc1.sub (continuousOn_const.mul continuousOn_id)) ?_
    intro s hs
    have hs0 : (0:ℝ) ≤ s := (Set.mem_Icc.mp hs).1
    have hs1 : s ≤ 1 := (Set.mem_Icc.mp hs).2
    intro h
    have h1 : (1:ℝ) = z * s := sub_eq_zero.mp h
    have hlt : z * s < 1 := by nlinarith [mul_le_mul_of_nonneg_left hz.le hs0]
    linarith
  refine intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
    (hint x (lt_of_le_of_lt hxy hy)) (hint y hy) ?_
  intro s hs
  have hs0 : (0:ℝ) ≤ s := (Set.mem_Icc.mp hs).1
  have hs1 : s ≤ 1 := (Set.mem_Icc.mp hs).2
  have hdy : (0:ℝ) < 1 - y * s := by
    have : y * s < 1 := by nlinarith [mul_le_mul_of_nonneg_left hy.le hs0]
    linarith
  have hdx : (0:ℝ) < 1 - x * s := by
    have : x * s ≤ y * s := mul_le_mul_of_nonneg_right hxy hs0
    linarith
  rw [div_le_div_iff₀ hdx hdy]
  nlinarith [mul_le_mul_of_nonneg_right hxy (mul_nonneg hs0 hs0)]

open Real in
/-- **Lemma B.1** (Martinez-Taboada, Ramdas 2025): для `a ∈ (0, 1]` и `b ∈ (0, 1)`
выполнено `ψ_E(a·b) ≤ a²·ψ_E(b)`. Вместе с `psiE_nonneg` — верно и при `a = 0`. -/
theorem psiE_mul_le_sq_mul (a b : ℝ) (ha0 : 0 < a) (ha : a ≤ 1) (hb0 : 0 < b) (hb : b < 1) :
    psiE (a * b) ≤ a ^ 2 * psiE b := by
  have hab0 : 0 < a * b := mul_pos ha0 hb0
  have hab : a * b < 1 := by
    have : a * b ≤ 1 * b := mul_le_mul_of_nonneg_right ha hb0.le
    linarith
  have hab_le : a * b ≤ b := by simpa using mul_le_mul_of_nonneg_right ha hb0.le
  have h := psiE_div_sq_mono (a * b) b hab0 hab_le hb
  have hsq : (0:ℝ) < a ^ 2 := sq_pos_of_pos ha0
  have hb2 : (0:ℝ) < b ^ 2 := sq_pos_of_pos hb0
  rw [div_le_div_iff₀ (sq_pos_of_pos hab0) hb2] at h
  nlinarith [h, sq_pos_of_pos ha0, sq_pos_of_pos hb0, mul_pos hab0 hab0]

end Hagi.Probability.WsrKernel
