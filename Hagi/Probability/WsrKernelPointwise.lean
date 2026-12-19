import Hagi.Probability.WsrKernel

/-!
# Поточечное неравенство Фана–Грамы–Лю (WsrKernel, TO-CODE 20i): ингредиенты

Для `λ ∈ (0, 1)`, `ψ_E(λ) = −ln(1−λ) − λ` и всех `ξ ≥ −1`:

`exp(λξ − ψ_E(λ) ξ²) ≤ 1 + λξ`.

Беря `ξ = Y − μ` для `Y ∈ [0, 1]`, `μ = E Y` (`ξ ≥ −1`, `E ξ = 0`) и взяв
математическое ожидание, получаем `E[exp(λ(Y−μ) − ψ_E(λ)(Y−μ)²)] ≤ 1` — точное
ядро e-процесса для всех `Y ∈ [0, 1]` без разбора случаев по `μ`.

Доказательство: `f(ξ) = ln(1+λξ) − λξ + ψ ξ²`, `f(−1) = f(0) = 0`;
`f'(ξ) = ξ·h(ξ)`, `h(ξ) = 2ψ − λ²/(1+λξ)`; знаковый анализ по единственному
корню `h` в `(−1, 0)` даёт `f ≥ 0` на `[−1, ∞)`.
Здесь доказан ингредиент (2): `h` строго возрастает на `(−1, ∞)`; positivity `h(0) > 0`
получена из оценки второго порядка `λ²/2 ≤ ψ_E(λ)` (посылка; полный поточечный анализ — следующий шаг).
-/

namespace Hagi.Probability.WsrKernelPointwise

open Hagi.Probability.WsrKernel

/-- `h(0) = 2ψ − λ² ≥ 0` при `λ ∈ (0, 1)`; оценка второго порядка
`λ²/2 ≤ ψ_E(λ)` (эквивалент `ln(1−λ) ≤ −λ − λ²/2`) взята посылкой. -/
theorem h_zero_nonneg (lam : ℝ) (hpsi : lam ^ 2 / 2 ≤ psiE lam) :
    0 ≤ 2 * psiE lam - lam ^ 2 := by linarith

/-- `h(ξ) = 2ψ − λ²/(1+λξ)` строго возрастает на `(−1, ∞)` при `λ ∈ (0, 1)`. -/
theorem h_strictMono (lam : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1) :
    StrictMonoOn (fun ξ : ℝ => 2 * psiE lam - lam ^ 2 / (1 + lam * ξ))
      (Set.Ioi (-1)) := by
  have hpos : ∀ ξ : ℝ, -1 < ξ → 0 < 1 + lam * ξ := by
    intro ξ hξ
    have h1 : lam * ξ > lam * (-1) := mul_lt_mul_of_pos_left hξ hlam
    nlinarith
  apply strictMonoOn_of_deriv_pos (convex_Ioi (-1 : ℝ))
  · have hc : ContinuousOn (fun ξ : ℝ => (1 + lam * ξ : ℝ)) (Set.Ioi (-1)) := by fun_prop
    exact ContinuousOn.sub continuousOn_const
      (continuousOn_const.div hc (fun ξ hξ => (hpos ξ hξ).ne'))
  · intro ξ hξ
    have hp := hpos ξ (interior_subset hξ)
    have h1 : HasDerivAt (fun ξ : ℝ => (1 + lam * ξ : ℝ)) lam ξ := by
      simpa using (hasDerivAt_id ξ).const_mul lam
    have h2 := (hasDerivAt_const ξ (lam ^ 2 : ℝ)).div h1 (by
      have := h1
      exact (hpos ξ (interior_subset hξ)).ne')
    have h5 := (hasDerivAt_const ξ (2 * psiE lam : ℝ)).sub h2
    have hval : (2 * psiE lam : ℝ) - (0 * (1 + lam * ξ) - lam ^ 2 * lam) / (1 + lam * ξ) ^ 2
        = lam ^ 3 / (1 + lam * ξ) ^ 2 + 2 * psiE lam := by
      field_simp
      ring
    have hderiv : HasDerivAt (fun ξ : ℝ => 2 * psiE lam - lam ^ 2 / (1 + lam * ξ))
        (lam ^ 3 / (1 + lam * ξ) ^ 2) ξ := by
      convert h5 using 1 <;> nlinarith [hval]
    rw [hderiv.deriv]
    positivity

end Hagi.Probability.WsrKernelPointwise
