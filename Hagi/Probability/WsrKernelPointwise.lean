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
Доказаны: (1) `h` строго возрастает на `(−1, ∞)` и непрерывна; (2) `h(0) ≥ 0` при
`λ²/2 ≤ ψ_E(λ)`; (3) **правый хвост** `ξ ≥ 0`: `f ≥ 0`; (4) граничные значения
`f(−1) = f(0) = 0`, непрерывность и дифференцируемость `f` на `[−1, b]`;
(5) **левый хвост через корень**: если `h(ξ₀) = 0` для `ξ₀ ∈ (−1, 0]`, то `f ≥ 0` на
`[−1, 0]` (`h_sign_of_root`, `fPt_nonneg_left_of_root`).
Осталось: существование корня `ξ₀` для `ψ = ψ_E(λ)` — IVT (`h → −∞` при `ξ → −1⁺`).
Численно (numpy) корень существует при всех `λ ∈ [10⁻⁴, 0.9999]`.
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


/-- `h` непрерывна на `(−1, ∞)`. -/
theorem h_cont (lam : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1) :
    ContinuousOn (fun ξ : ℝ => 2 * psiE lam - lam ^ 2 / (1 + lam * ξ)) (Set.Ioi (-1)) := by
  have hpos : ∀ ξ : ℝ, -1 < ξ → (0:ℝ) < 1 + lam * ξ := by
    intro ξ hξ
    have h1 : lam * ξ > lam * (-1) := mul_lt_mul_of_pos_left hξ hlam
    rw [mul_neg_one] at h1
    nlinarith
  have hc : ContinuousOn (fun ξ : ℝ => (1 + lam * ξ : ℝ)) (Set.Ioi (-1)) := by fun_prop
  exact continuousOn_const.sub (continuousOn_const.div hc (fun ξ hξ => (hpos ξ hξ).ne'))
/-- `f(−1) = 0`. -/
theorem fPt_neg_one (lam : ℝ) :
    Real.log (1 + lam * (-1)) - lam * (-1) + psiE lam * (-1) ^ 2 = 0 := by
  have h : (1:ℝ) + lam * (-1) = 1 - lam := by ring
  rw [h]; simp [psiE]
/-- `f(0) = 0`. -/
theorem fPt_zero (lam : ℝ) : Real.log (1 + lam * 0) - lam * 0 + psiE lam * 0 ^ 2 = 0 := by simp
/-- На `[a, b] ⊂ [−1, ∞)` функция `f` непрерывна. -/
theorem fPt_cont (lam : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1) {a b : ℝ} (ha : -1 ≤ a) :
    ContinuousOn (fun η : ℝ => Real.log (1 + lam * η) - lam * η + psiE lam * η ^ 2)
      (Set.Icc a b) := by
  have hpos : ∀ η ∈ Set.Icc a b, (0:ℝ) < 1 + lam * η := by
    intro η hη
    have h1 : -1 ≤ η := le_trans ha (Set.mem_Icc.mp hη).1
    rcases lt_or_eq_of_le h1 with h1' | h1'
    · have h2 : lam * (-1) < lam * η := mul_lt_mul_of_pos_left h1' hlam
      rw [mul_neg_one] at h2
      linarith
    · have : (1:ℝ) + lam * (-1) = 1 - lam := by ring
      rw [← h1', this]; linarith
  apply ContinuousOn.add
  · apply ContinuousOn.sub
    · apply ContinuousOn.log
      · exact (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      · exact fun η hη => (hpos η hη).ne'
    · exact continuousOn_const.mul continuousOn_id
  · exact (continuousOn_id.pow 2).const_mul (psiE lam)
/-- На `[a, b] ⊂ (−1, ∞)` функция `f` дифференцируема внутри. -/

theorem fPt_diff (lam : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1) {a b : ℝ} (ha : -1 ≤ a) :
    DifferentiableOn ℝ (fun η : ℝ => Real.log (1 + lam * η) - lam * η + psiE lam * η ^ 2)
      (interior (Set.Icc a b)) := by
  intro η hη
  have hpos : 0 < 1 + lam * η := by
    have h1 : -1 < η := lt_of_le_of_lt ha (Set.mem_Ioo.mp (by simpa [interior_Icc] using hη)).1
    have h2 : lam * (-1) < lam * η := mul_lt_mul_of_pos_left h1 hlam
    rw [mul_neg_one] at h2
    linarith
  have hd : DifferentiableAt ℝ (fun z : ℝ => Real.log (1 + lam * z) - lam * z + psiE lam * z ^ 2) η := by
    apply DifferentiableAt.add
    · apply DifferentiableAt.sub
      · exact (hlog lam η hpos).differentiableAt
      · exact (differentiableAt_id (x := η)).const_mul lam
    · exact ((differentiableAt_id (x := η)).pow 2).const_mul (psiE lam)
  exact hd.differentiableWithinAt

/-- **Правая половина левого хвоста**: если `ξ ∈ [ξ₀, 0]`, `ξ₀ > −1` и `h ≥ 0` на `[ξ₀, 0]`,
то `f(ξ) ≥ f(0) = 0`: `f' = ξ·h ≤ 0` (`ξ ≤ 0`), `f` не возрастает. -/
theorem fPt_nonneg_of_h_nonneg (lam : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1)
    {ξ₀ : ℝ} (h₀ : -1 < ξ₀) {ξ : ℝ} (hξ₁ : ξ₀ ≤ ξ) (hξ₂ : ξ ≤ 0)
    (hnn : ∀ η ∈ Set.Icc ξ₀ 0, 0 ≤ 2 * psiE lam - lam ^ 2 / (1 + lam * η)) :
    0 ≤ Real.log (1 + lam * ξ) - lam * ξ + psiE lam * ξ ^ 2 := by
  have hcont := fPt_cont lam hlam hlam1 (a := ξ₀) (b := 0) h₀.le
  have hdiff := fPt_diff lam hlam hlam1 (a := ξ₀) (b := 0) h₀.le
  have hderiv : ∀ η ∈ interior (Set.Icc ξ₀ 0),
      deriv (fun η : ℝ => Real.log (1 + lam * η) - lam * η + psiE lam * η ^ 2) η ≤ 0 := by
    intro η hη
    have hη' := Set.mem_Icc.mp (interior_subset hη)
    have hm : -1 < η := lt_of_lt_of_le h₀ hη'.1
    rw [(fPt_deriv lam hlam hlam1 η hm).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg hη'.2 (hnn η (interior_subset hη))
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc ξ₀ 0) hcont hdiff hderiv
  have h := hanti (Set.mem_Icc.mpr ⟨hξ₁, hξ₂⟩) (Set.mem_Icc.mpr ⟨by linarith, le_refl 0⟩) hξ₂
  change Real.log (1 + lam * 0) - lam * 0 + psiE lam * 0 ^ 2 ≤ _ at h
  rw [fPt_zero lam] at h
  simpa using h

/-- **Левая половина левого хвоста**: если `ξ ∈ [−1, ξ₀]`, `ξ₀ > −1` и `h ≤ 0` на `[−1, ξ₀]`,
то `f(ξ) ≥ f(−1) = 0`: `f' = ξ·h ≥ 0` (`ξ ≤ 0`), `f` не убывает. -/
theorem fPt_nonneg_of_h_nonpos (lam : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1)
    {ξ₀ : ℝ} (h₀ : -1 < ξ₀) (h₀₂ : ξ₀ ≤ 0) {ξ : ℝ} (hξ₁ : -1 ≤ ξ) (hξ₂ : ξ ≤ ξ₀)
    (hnp : ∀ η ∈ Set.Icc (-1) ξ₀, 2 * psiE lam - lam ^ 2 / (1 + lam * η) ≤ 0) :
    0 ≤ Real.log (1 + lam * ξ) - lam * ξ + psiE lam * ξ ^ 2 := by
  have hcont := fPt_cont lam hlam hlam1 (a := -1) (b := ξ₀) (le_refl (-1))
  have hdiff := fPt_diff lam hlam hlam1 (a := -1) (b := ξ₀) (le_refl (-1))
  have hderiv : ∀ η ∈ interior (Set.Icc (-1) ξ₀),
      0 ≤ deriv (fun η : ℝ => Real.log (1 + lam * η) - lam * η + psiE lam * η ^ 2) η := by
    intro η hη
    have hη' := Set.mem_Icc.mp (interior_subset hη)
    have hm : -1 < η := Set.mem_Iio.mp (Set.mem_Ioo.mp (by simpa [interior_Icc] using hη)).1
    rw [(fPt_deriv lam hlam hlam1 η hm).deriv]
    have : η ≤ 0 := le_trans hη'.2 h₀₂
    exact mul_nonneg_of_nonpos_of_nonpos this (hnp η (interior_subset hη))
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (-1) ξ₀) hcont hdiff hderiv
  have h := hmono (Set.mem_Icc.mpr ⟨le_refl (-1), by linarith⟩)
    (Set.mem_Icc.mpr ⟨hξ₁, hξ₂⟩) (by linarith)
  change Real.log (1 + lam * (-1)) - lam * (-1) + psiE lam * (-1) ^ 2 ≤ _ at h
  rw [fPt_neg_one lam] at h
  simpa using h

/-- **Знак `h` относительно корня.** Если `h(ξ₀) = 0` и `ξ₀ > −1`, то на `[−1, ξ₀]`
имеем `h ≤ 0`, а на `[ξ₀, ∞)` имеем `h ≥ 0` (строгая монотонность `h`). Точка `−1`
не входит в область монотонности; там `h(−1) = 2ψ − λ²/(1−λ) < 0`, так как
`1 − λ < 1 + λξ₀`. -/
theorem h_sign_of_root (lam : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1)
    {ξ₀ : ℝ} (h₀ : -1 < ξ₀) (hroot : 2 * psiE lam - lam ^ 2 / (1 + lam * ξ₀) = 0) :
    (∀ η ∈ Set.Icc (-1) ξ₀, 2 * psiE lam - lam ^ 2 / (1 + lam * η) ≤ 0) ∧
      ∀ η ∈ Set.Icc ξ₀ 0, 0 ≤ 2 * psiE lam - lam ^ 2 / (1 + lam * η) := by
  have hmono := h_strictMono lam hlam hlam1
  have hm₀ : ξ₀ ∈ Set.Ioi (-1) := Set.mem_Ioi.mpr h₀
  have hlt : 1 - lam < 1 + lam * ξ₀ := by
    have hm := mul_lt_mul_of_pos_left h₀ hlam
    rw [mul_neg_one] at hm
    nlinarith
  have hden : (0:ℝ) < 1 - lam := by linarith
  refine ⟨?_, ?_⟩
  · intro η hη
    rcases Set.mem_Icc.mp hη with ⟨h1, h2⟩
    rcases lt_or_eq_of_le h1 with hη1 | hη1
    · rcases lt_or_eq_of_le h2 with h2' | h2'
      · have hh := (hmono (Set.mem_Ioi.mpr hη1) hm₀ h2').le
        simp only [] at hh
        rw [hroot] at hh
        exact hh
      · rw [h2', hroot]
    · have hneg : lam ^ 2 / (1 + lam * ξ₀) < lam ^ 2 / (1 - lam) :=
        div_lt_div_of_pos_left (sq_pos_of_pos hlam) hden hlt
      have e1 : (1:ℝ) + lam * (-1) = 1 - lam := by ring
      rw [← hη1, e1, ← hroot]
      linarith
  · intro η hη
    rcases Set.mem_Icc.mp hη with ⟨h1, _⟩
    rw [← hroot]
    rcases lt_or_eq_of_le h1 with h1' | h1'
    · exact (hmono hm₀ (Set.mem_Ioi.mpr (lt_of_lt_of_le h₀ (le_of_lt h1'))) h1').le
    · rw [h1']

/-- **Левый хвост поточечного неравенства Фана–Грамы–Лю (через корень `h`).**
Если `h(ξ₀) = 0` для некоторого `ξ₀ ∈ (−1, 0]`, то `f ≥ 0` на всём `[−1, 0]`:
слева от корня `f` не убывает от `f(−1) = 0`, справа — не возрастает к `f(0) = 0`.
Существование корня для `ψ = ψ_E(λ)` — отдельный факт (IVT: `h → −∞` при `ξ → −1⁺`,
`h(0) ≥ 0`), здесь не доказан. -/
theorem fPt_nonneg_left_of_root (lam : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1)
    (hpsi : lam ^ 2 / 2 ≤ psiE lam) {ξ₀ : ℝ} (h₀ : -1 < ξ₀) (h₀₂ : ξ₀ ≤ 0)
    (hroot : 2 * psiE lam - lam ^ 2 / (1 + lam * ξ₀) = 0) {ξ : ℝ} (hξ₁ : -1 ≤ ξ) (hξ₂ : ξ ≤ 0) :
    0 ≤ Real.log (1 + lam * ξ) - lam * ξ + psiE lam * ξ ^ 2 := by
  obtain ⟨hnp, hnn⟩ := h_sign_of_root lam hlam hlam1 h₀ hroot
  rcases le_or_gt ξ ξ₀ with h | h
  · exact fPt_nonneg_of_h_nonpos lam hlam hlam1 h₀ h₀₂ hξ₁ h hnp
  · exact fPt_nonneg_of_h_nonneg lam hlam hlam1 h₀ (le_of_lt h) hξ₂ hnn


end Hagi.Probability.WsrKernelPointwise
