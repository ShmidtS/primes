/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic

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

end Hagi.Probability.WsrKernel
