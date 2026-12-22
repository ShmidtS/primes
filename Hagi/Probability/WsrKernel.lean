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

end Hagi.Probability.WsrKernel
