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
Доказаны: (1) `h` строго возрастает на `(−1, ∞)`; (2) `h(0) ≥ 0` при `λ²/2 ≤ ψ_E(λ)`;
(3) **правый хвост** `ξ ≥ 0`: `f ≥ 0`. Левый хвост `ξ ∈ [−1, 0)` требует IVT — не сделан.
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

/-- `h ≥ 0` на `[0, ∞)`: следует из строгой монотонности `h` и `h(0) ≥ 0`. -/
theorem hge (lam : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1)
    (hpsi : lam ^ 2 / 2 ≤ psiE lam) (η : ℝ) (hη : 0 ≤ η) :
    0 ≤ 2 * psiE lam - lam ^ 2 / (1 + lam * η) := by
  have h := h_strictMono lam hlam hlam1
  have h0 : 0 ≤ 2 * psiE lam - lam ^ 2 := h_zero_nonneg lam hpsi
  have m0 : (0:ℝ) ∈ Set.Ioi (-1) := Set.mem_Ioi.mpr (by norm_num)
  have mη : η ∈ Set.Ioi (-1) := Set.mem_Ioi.mpr (by nlinarith [mul_nonneg hlam.le hη])
  rcases eq_or_lt_of_le hη with rfl | hlt
  · simpa using h0
  · exact le_trans h0 (by simpa using (h m0 mη hlt).le)

/-- `ln(1+λξ)` дифференцируем с производной `λ/(1+λξ)`. -/
theorem hlog (lam η : ℝ) (hpos : 0 < 1 + lam * η) :
    HasDerivAt (fun ξ : ℝ => Real.log (1 + lam * ξ)) (lam / (1 + lam * η)) η := by
  have h1 : HasDerivAt (fun ξ : ℝ => 1 + lam * ξ) lam η := by
    simpa using (hasDerivAt_id η).const_mul lam
  convert (h1.log hpos.ne') using 1 <;> ring

/-- Производная `f' = ξ·h` для `f(ξ) = ln(1+λξ) − λξ + ψξ²`. -/
theorem fPt_deriv (lam : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1) (η : ℝ) (hη : -1 < η) :
    HasDerivAt (fun ξ => Real.log (1 + lam * ξ) - lam * ξ + psiE lam * ξ ^ 2)
      (η * (2 * psiE lam - lam ^ 2 / (1 + lam * η))) η := by
  have hpos : 0 < 1 + lam * η := by
    have h1 : lam * η > lam * (-1) := mul_lt_mul_of_pos_left hη hlam
    nlinarith
  have h1 : HasDerivAt (fun ξ : ℝ => 1 + lam * ξ) lam η := by
    simpa using (hasDerivAt_id η).const_mul lam
  have hl : HasDerivAt (fun ξ : ℝ => Real.log (1 + lam * ξ)) (lam / (1 + lam * η)) η := by
    convert (h1.log hpos.ne') using 1 <;> ring
  have hsq : HasDerivAt (fun ξ : ℝ => ξ ^ 2) (2 * η) η := by
    convert (hasDerivAt_id η).pow 2 using 1
    · ext z; simp [Pi.pow_apply]
    · simp
  convert (hl.sub ((hasDerivAt_id η).const_mul lam)).add (hsq.const_mul (psiE lam)) using 1
  · ext z; simp [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
  · have hn : (1 + η * lam : ℝ) ≠ 0 := by rw [mul_comm]; exact hpos.ne'
    field_simp [hn]
    ring

/-- **Половина поточечного неравенства Фана–Грамы–Лю (правый хвост).** Для
`λ ∈ (0, 1)` и всех `ξ ≥ 0`: `ln(1+λξ) − λξ + ψξ² ≥ 0`, то есть
`exp(λξ − ψξ²) ≤ 1 + λξ`. На `[0, ∞)` имеем `h ≥ 0`, поэтому `f' = ξ·h ≥ 0`;
`f` не убывает и `f(0) = 0`.

Левый хвост `ξ ∈ [−1, 0)`: `h` меняет знак ровно один раз (численно корень
`ξ₀ ≈ −0.67 … −0.87` при `λ ∈ [0.1, 0.99]`), `f` растёт от `f(−1) = 0` и убывает к
`f(0) = 0`; формализация требует IVT для `h` на `(−1, 0]` — не сделано. -/
theorem fPt_nonneg_right (lam : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1)
    (hpsi : lam ^ 2 / 2 ≤ psiE lam) (ξ : ℝ) (hξ : 0 ≤ ξ) :
    0 ≤ Real.log (1 + lam * ξ) - lam * ξ + psiE lam * ξ ^ 2 := by
  have hcont : ContinuousOn (fun η : ℝ => Real.log (1 + lam * η) - lam * η + psiE lam * η ^ 2)
      (Set.Icc 0 ξ) := by
    apply ContinuousOn.add
    · apply ContinuousOn.sub
      · apply ContinuousOn.log
        · exact (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        · intro η hη
          have : 0 < 1 + lam * η := by
            have := Set.mem_Icc.mp hη |>.1
            nlinarith [mul_nonneg hlam.le this]
          linarith
      · exact continuousOn_const.mul continuousOn_id
    · exact (continuousOn_id.pow 2).const_mul (psiE lam)
  have hdiff : DifferentiableOn ℝ (fun η : ℝ => Real.log (1 + lam * η) - lam * η + psiE lam * η ^ 2)
      (interior (Set.Icc 0 ξ)) := by
    intro η hη
    have hη' := Set.mem_Icc.mp (interior_subset hη)
    have hpos : 0 < 1 + lam * η := by nlinarith [mul_nonneg hlam.le hη'.1]
    have hd : DifferentiableAt ℝ (fun z : ℝ => Real.log (1 + lam * z) - lam * z + psiE lam * z ^ 2) η := by
      apply DifferentiableAt.add
      · apply DifferentiableAt.sub
        · exact (hlog lam η hpos).differentiableAt
        · exact (differentiableAt_id).const_mul lam
      · exact ((differentiableAt_id (x := η)).pow 2).const_mul (psiE lam)
    exact hd.differentiableWithinAt
  have hderiv : ∀ η ∈ interior (Set.Icc 0 ξ),
      deriv (fun η : ℝ => Real.log (1 + lam * η) - lam * η + psiE lam * η ^ 2) η ≥ 0 := by
    intro η hη
    have hη' := Set.mem_Icc.mp (interior_subset hη)
    have hpos : 0 < 1 + lam * η := by nlinarith [mul_nonneg hlam.le hη'.1]
    rw [(fPt_deriv lam hlam hlam1 η (by nlinarith [mul_nonneg hlam.le hη'.1])).deriv]
    have hg := hge lam hlam hlam1 hpsi η hη'.1
    exact mul_nonneg hη'.1 (by linarith)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 ξ) hcont hdiff hderiv
  have h := hmono (Set.mem_Icc.mpr ⟨le_refl 0, hξ⟩) (Set.mem_Icc.mpr ⟨hξ, le_refl ξ⟩) hξ
  simpa using h


end Hagi.Probability.WsrKernelPointwise
