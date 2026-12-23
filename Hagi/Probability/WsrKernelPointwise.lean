import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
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
Существование корня ДОКАЗАНО: `h_root_exists` (IVT: `h(−1) < 0` по `psiE_root_condition` —
`2(1−λ)·ψ_E(λ) < λ²` через FTC `psiE_integral`; `h(0) ≥ 0` по посылке `λ²/2 ≤ ψ_E`).
Посылка снята: `psiE_lower` (`λ²/2 ≤ ψ_E`), `h_root_exists'` — безусловный корень.
**ИТОГ: `fPt_nonneg_all`** — `f ≥ 0` на `[−1, ∞)` и **`exp_bound_all`** —
`exp(λξ − ψ_E(λ)ξ²) ≤ 1 + λξ` для всех `ξ ≥ −1`, `0 < λ < 1`. Модуль ЗАМКНУТ.
Численно (numpy) корень существует при всех `λ ∈ [10⁻⁴, 0.9999]`.
-/

namespace Hagi.Probability.WsrKernelPointwise

open Hagi.Probability.WsrKernel

/-- `1 + λ·η > 0` при `λ ∈ (0, 1)`, `η > −1` — область определения `ln(1+λη)`. -/
theorem one_add_pos (lam : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1) {η : ℝ} (hη : -1 < η) :
    0 < 1 + lam * η := by
  have h1 : lam * (-1) < lam * η := mul_lt_mul_of_pos_left hη hlam
  rw [mul_neg_one] at h1
  linarith

/-- `h(0) = 2ψ − λ² ≥ 0` при `λ ∈ (0, 1)`; оценка второго порядка
`λ²/2 ≤ ψ_E(λ)` (эквивалент `ln(1−λ) ≤ −λ − λ²/2`) взята посылкой. -/
theorem h_zero_nonneg (lam : ℝ) (hpsi : lam ^ 2 / 2 ≤ psiE lam) :
    0 ≤ 2 * psiE lam - lam ^ 2 := by linarith

/-- `h(ξ) = 2ψ − λ²/(1+λξ)` строго возрастает на `(−1, ∞)` при `λ ∈ (0, 1)`. -/
theorem h_strictMono (lam : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1) :
    StrictMonoOn (fun ξ : ℝ => 2 * psiE lam - lam ^ 2 / (1 + lam * ξ))
      (Set.Ioi (-1)) := by
  have hpos : ∀ ξ : ℝ, -1 < ξ → 0 < 1 + lam * ξ := fun ξ hξ => one_add_pos lam hlam hlam1 hξ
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
  have hpos : 0 < 1 + lam * η := one_add_pos lam hlam hlam1 hη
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
`f(0) = 0`. Левый хвост доказан: существование корня — `h_root_exists_open` (IVT на
`(−1, 0]`), неотрицательность — `fPt_nonneg_left_of_root`; итог `fPt_nonneg_all`. -/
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
  have hpos : ∀ ξ : ℝ, -1 < ξ → (0:ℝ) < 1 + lam * ξ := fun ξ hξ => one_add_pos lam hlam hlam1 hξ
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
    rcases lt_or_eq_of_le (le_trans ha (Set.mem_Icc.mp hη).1) with hη1 | hη1
    · exact one_add_pos lam hlam hlam1 hη1
    · have h1 : (1:ℝ) + lam * (-1) = 1 - lam := by ring
      rw [← hη1, h1]; linarith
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
  have hpos : 0 < 1 + lam * η :=
    one_add_pos lam hlam hlam1 (lt_of_le_of_lt ha (Set.mem_Ioo.mp (by simpa [interior_Icc] using hη)).1)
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
`h(0) ≥ 0`) доказано ниже безусловно: `h_root_exists'` (IVT). -/
theorem fPt_nonneg_left_of_root (lam : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1)
    {ξ₀ : ℝ} (h₀ : -1 < ξ₀) (h₀₂ : ξ₀ ≤ 0)
    (hroot : 2 * psiE lam - lam ^ 2 / (1 + lam * ξ₀) = 0) {ξ : ℝ} (hξ₁ : -1 ≤ ξ) (hξ₂ : ξ ≤ 0) :
    0 ≤ Real.log (1 + lam * ξ) - lam * ξ + psiE lam * ξ ^ 2 := by
  obtain ⟨hnp, hnn⟩ := h_sign_of_root lam hlam hlam1 h₀ hroot
  rcases le_or_gt ξ ξ₀ with h | h
  · exact fPt_nonneg_of_h_nonpos lam hlam hlam1 h₀ h₀₂ hξ₁ h hnp
  · exact fPt_nonneg_of_h_nonneg lam hlam hlam1 h₀ (le_of_lt h) hξ₂ hnn


section IntegralForm

open Set MeasureTheory

/-- **FTC для `ψ_E`:** `ψ_E(λ) = ∫₀^λ t/(1−t) dt` при `0 < λ < 1`. -/
theorem psiE_integral {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam < 1) :
    ∫ t in 0..lam, t / (1 - t) = psiE lam := by
  have hzero : (0 : ℝ) ≤ lam := hlam.le
  have hderiv : ∀ x ∈ uIcc 0 lam, HasDerivAt (fun t => -Real.log (1 - t)) (1 / (1 - x)) x := by
    intro x hx
    have h1 : (1 - x : ℝ) ≠ 0 := by
      rcases Set.mem_uIcc.mp hx with ⟨h2, _⟩ | ⟨_, _⟩ <;> linarith
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x :=
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_of_eventuallyEq
        (f₁ := fun t => (1 : ℝ) - t) (by filter_upwards [] with t; rfl)).congr_deriv (by ring)
    have h := (Real.hasDerivAt_log h1).comp x hsub
    rw [Function.comp_def] at h
    exact h.neg.congr_deriv (by rw [one_div]; ring)
  have hcont : ContinuousOn (fun t : ℝ => 1 - t) (uIcc 0 lam) :=
    (continuousOn_const (c := (1 : ℝ)) (s := uIcc 0 lam)).sub continuousOn_id
  have hinv : ContinuousOn (fun t : ℝ => (1 - t)⁻¹) (uIcc 0 lam) :=
    hcont.inv₀ (fun x (hx : x ∈ uIcc 0 lam) =>
      (by rcases Set.mem_uIcc.mp hx with ⟨h2, _⟩ | ⟨_, _⟩ <;> linarith : (1 - x : ℝ) ≠ 0))
  have hint : IntervalIntegrable (fun t : ℝ => 1 / (1 - t)) volume 0 lam := by
    simpa only [one_div] using hinv.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := lam)
    (f := fun t => -Real.log (1 - t)) (f' := fun t => 1 / (1 - t)) hderiv hint
  have hsplit : ∫ t in 0..lam, (1 : ℝ) / (1 - t) - 1
      = (∫ t in 0..lam, (1 : ℝ) / (1 - t)) - ∫ t in 0..lam, (1 : ℝ) :=
    intervalIntegral.integral_sub hint intervalIntegrable_const
  have hconst : ∫ t in 0..lam, (1 : ℝ) = lam := by
    simp only [intervalIntegral.integral_const (c := (1 : ℝ)) (a := 0) (b := lam), sub_zero, smul_eq_mul, mul_one]
  have hfun : Set.EqOn (fun t : ℝ => t / (1 - t)) (fun t => (1 : ℝ) / (1 - t) - 1)
      (Set.Icc 0 lam) := by
    intro t ht
    simp only []
    have ht1 : (1 - t : ℝ) ≠ 0 := by
      have := Set.mem_Icc.mp ht
      linarith
    rw [div_eq_mul_inv, div_eq_mul_inv]
    field_simp [ht1]
    ring
  rw [intervalIntegral.integral_congr (hfun.mono (by rw [Set.uIcc_of_le hzero])), hsplit, hconst, hftc]
  simp only [psiE, sub_zero, Real.log_one]
  ring

/-- **(IN) — условие существования корня для `ψ = ψ_E(λ)`.** Для `0 < λ < 1`:
`2(1−λ)·ψ_E(λ) < λ²`, то есть `h(−1) = 2ψ_E(λ) − λ²/(1−λ) < 0`. Доказательство:
`ψ_E(λ) = ∫₀^λ t/(1−t) dt` строго меньше `∫₀^λ t/(1−λ) dt = λ²/(2(1−λ))`,
так как `1/(1−t) < 1/(1−λ)` при `0 < t < λ`. -/
theorem psiE_root_condition {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam < 1) :
    2 * (1 - lam) * psiE lam < lam ^ 2 := by
  have hpos : (0 : ℝ) < 1 - lam := by linarith
  have hc1 : ContinuousOn (fun x : ℝ => x / (1 - x)) (Icc 0 lam) :=
    (continuousOn_id (s := Icc 0 lam)).div
      ((continuousOn_const (c := (1 : ℝ)) (s := Icc 0 lam)).sub (continuousOn_id (s := Icc 0 lam)))
      (fun x hx => by have := Set.mem_Icc.mp hx; linarith)
  have hc2 : ContinuousOn (fun x : ℝ => x / (1 - lam)) (Icc 0 lam) :=
    (continuousOn_id (s := Icc 0 lam)).div (continuousOn_const (c := (1 - lam : ℝ)) (s := Icc 0 lam))
      (fun _ _ => hpos.ne')
  have hle : ∀ x ∈ Ioc 0 lam, x / (1 - x) ≤ x / (1 - lam) := by
    intro x hx
    have h0 := (Set.mem_Ioc.mp hx).1
    have h1 := (Set.mem_Ioc.mp hx).2
    have hxa : (0 : ℝ) < 1 - x := by linarith
    have hla : (0 : ℝ) < 1 - lam := by linarith
    have hinv : (1 - x : ℝ)⁻¹ ≤ (1 - lam)⁻¹ := (inv_le_inv₀ hxa hla).2 (by linarith)
    calc x / (1 - x) = x * (1 - x)⁻¹ := div_eq_mul_inv x (1 - x)
      _ ≤ x * (1 - lam)⁻¹ := mul_le_mul_of_nonneg_left hinv h0.le
      _ = x / (1 - lam) := (div_eq_mul_inv x (1 - lam)).symm
  have hpt : lam / 2 ∈ Icc 0 lam := by
    constructor
    · exact div_nonneg hlam.le (by norm_num : (0 : ℝ) ≤ 2)
    · have := div_lt_self hlam (show (1 : ℝ) < 2 by norm_num)
      linarith
  have hlt : (∫ t in 0..lam, t / (1 - t)) < ∫ t in 0..lam, t / (1 - lam) :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hlam hc1 hc2 hle
      ⟨lam / 2, hpt, by
        have h0 : (0 : ℝ) < lam / 2 := by positivity
        have h1 : (0 : ℝ) < 1 - lam / 2 := by linarith
        rw [div_lt_div_iff₀ h1 hpos]
        nlinarith⟩
  have hg : ∫ t in 0..lam, t / (1 - lam) = lam ^ 2 / (2 * (1 - lam)) := by
    rw [show (fun t : ℝ => t / (1 - lam)) = fun t => (1 / (1 - lam)) * t from by
      funext t; rw [div_eq_mul_inv, mul_comm]; ring,
      intervalIntegral.integral_const_mul, integral_id]
    simp only [pow_two]
    field_simp [hpos.ne']
    ring
  rw [psiE_integral hlam hlam1, hg] at hlt
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (1 - lam))] at hlt
  nlinarith [hlt]

/-- **Верхняя граница свободной энергии WSR**: `ψ_E(λ) ≤ λ²/(2(1−λ))` при `0<λ<1`
(подынтегральная `t/(1−t) ≤ t/(1−λ)` на `[0,λ]`). Вместе с `psiE_lower` зажимает
`ψ_E` между `λ²/2` и Hoeffding-подобной константой `λ²/(2(1−λ))`. -/
theorem psiE_upper {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam < 1) :
    psiE lam ≤ lam ^ 2 / (2 * (1 - lam)) := by
  rw [← psiE_integral hlam hlam1]
  have hc : ContinuousOn (fun x : ℝ => x / (1 - x)) (uIcc 0 lam) :=
    (continuousOn_id (s := uIcc 0 lam)).div
      ((continuousOn_const (c := (1 : ℝ)) (s := uIcc 0 lam)).sub (continuousOn_id (s := uIcc 0 lam)))
      (fun x hx => by
        rcases Set.mem_uIcc.mp hx with ⟨h2, _⟩ | ⟨_, _⟩ <;> linarith)
  have hk : ContinuousOn (fun x : ℝ => x / (1 - lam)) (uIcc 0 lam) :=
    (continuousOn_id (s := uIcc 0 lam)).div continuousOn_const
      (fun x _ => by linarith)
  have hle : ∫ t in 0..lam, t / (1 - t) ≤ ∫ t in 0..lam, t / (1 - lam) :=
    intervalIntegral.integral_mono_on hlam.le hc.intervalIntegrable hk.intervalIntegrable
      (fun x hx => by
        have h0 : (0 : ℝ) ≤ x := (Set.mem_Icc.mp hx).1
        have hx2 := (Set.mem_Icc.mp hx).2
        rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < 1 - x) (by linarith : (0 : ℝ) < 1 - lam)]
        nlinarith)
  have hid : ∫ t in 0..lam, t / (1 - lam) = lam ^ 2 / (2 * (1 - lam)) := by
    rw [show (fun t : ℝ => t / (1 - lam)) = fun t => (1 / (1 - lam)) * t by
      funext t; field_simp]
    rw [intervalIntegral.integral_const_mul, integral_id]
    have hl : (1 - lam : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  rw [hid] at hle
  exact hle


/-- **Существование корня `h`.** Для `0 < λ < 1` и `λ²/2 ≤ ψ_E(λ)` функция
`h(ξ) = 2ψ_E(λ) − λ²/(1+λξ)` имеет корень в `[−1, 0]`: `h(−1) < 0` (это
`psiE_root_condition`), `h(0) ≥ 0` (посылка `hpsi`), `h` непрерывна на `[−1, 0]`
(`1 + λξ ≥ 1 − λ > 0`). Замыкает пункт «существование корня» шапки модуля. -/
theorem h_root_exists (lam : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1)
    (hpsi : lam ^ 2 / 2 ≤ psiE lam) :
    ∃ ξ₀ ∈ Set.Icc (-1) 0, 2 * psiE lam - lam ^ 2 / (1 + lam * ξ₀) = 0 := by
  have hpos : ∀ ξ ∈ Set.Icc (-1) (0 : ℝ), (1 + lam * ξ : ℝ) ≠ 0 := by
    intro ξ hξ
    have := Set.mem_Icc.mp hξ
    have : (0 : ℝ) < 1 - lam := by linarith
    have hlb : (0 : ℝ) ≤ lam * (ξ + 1) := mul_nonneg hlam.le (by linarith)
    nlinarith
  have hc : ContinuousOn (fun ξ : ℝ => 2 * psiE lam - lam ^ 2 / (1 + lam * ξ))
      (Set.Icc (-1) (0 : ℝ)) :=
    continuousOn_const.sub (continuousOn_const.div
      ((continuousOn_const (c := (1 : ℝ)) (s := Set.Icc (-1) (0 : ℝ))).add
        ((continuousOn_const (c := lam) (s := Set.Icc (-1) (0 : ℝ))).mul
          (continuousOn_id (s := Set.Icc (-1) (0 : ℝ))))) hpos)
  have hneg : 2 * psiE lam - lam ^ 2 / (1 + lam * (-1)) < 0 := by
    have h := psiE_root_condition hlam hlam1
    have hpl : (0 : ℝ) < 1 - lam := by linarith
    have he : (1 : ℝ) + lam * (-1) = 1 - lam := by ring
    rw [he, sub_lt_zero, lt_div_iff₀ hpl]
    nlinarith [h]
  have hzero : (0 : ℝ) ≤ 2 * psiE lam - lam ^ 2 / (1 + lam * 0) := by
    have := h_zero_nonneg lam hpsi
    simpa using this
  have hiv := isPreconnected_Icc.intermediate_value (a := -1) (b := 0)
    (by simp) (by simp) hc
  have hmem : (0 : ℝ) ∈ Set.Icc (2 * psiE lam - lam ^ 2 / (1 + lam * (-1)))
      (2 * psiE lam - lam ^ 2 / (1 + lam * 0)) := ⟨by linarith, by linarith⟩
  obtain ⟨ξ₀, hξ₀, hval⟩ := hiv hmem
  exact ⟨ξ₀, hξ₀, by simpa using hval⟩

/-- **Нижняя граница `ψ_E`:** `λ²/2 ≤ ψ_E(λ)` при `0 < λ < 1`. Из FTC
(`psiE_integral`) и `t ≤ t/(1−t)` при `t ∈ [0, λ]`: `∫₀^λ t = λ²/2`.
Снимает посылку `hpsi` из `h_zero_nonneg` и `h_root_exists`. -/
theorem psiE_lower {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam < 1) :
    lam ^ 2 / 2 ≤ psiE lam := by
  rw [← psiE_integral hlam hlam1]
  have hc : ContinuousOn (fun x : ℝ => x / (1 - x)) (uIcc 0 lam) :=
    (continuousOn_id (s := uIcc 0 lam)).div
      ((continuousOn_const (c := (1 : ℝ)) (s := uIcc 0 lam)).sub (continuousOn_id (s := uIcc 0 lam)))
      (fun x hx => by
        rcases Set.mem_uIcc.mp hx with ⟨h2, _⟩ | ⟨_, _⟩ <;> linarith)
  have hle : ∫ t in 0..lam, t ≤ ∫ t in 0..lam, t / (1 - t) :=
    intervalIntegral.integral_mono_on hlam.le (continuousOn_id (s := uIcc 0 lam)).intervalIntegrable
      hc.intervalIntegrable (fun x hx => by
        have h0 : (0 : ℝ) ≤ x := (Set.mem_Icc.mp hx).1
        have hx2 := (Set.mem_Icc.mp hx).2
        rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 - x)]
        nlinarith)
  have hid : ∫ t in 0..lam, t = lam ^ 2 / 2 := by
    rw [integral_id]
    simp only [pow_two]
    ring
  rw [hid] at hle
  exact hle

/-- **Существование корня `h` — безусловное** (при `0 < λ < 1`). -/
theorem h_root_exists' (lam : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1) :
    ∃ ξ₀ ∈ Set.Icc (-1) (0 : ℝ), 2 * psiE lam - lam ^ 2 / (1 + lam * ξ₀) = 0 :=
  h_root_exists lam hlam hlam1 (psiE_lower hlam hlam1)

/-- Корень `h` строго внутри `(−1, 0]`: `h(−1) < 0`, поэтому `ξ₀ ≠ −1`. -/
theorem h_root_exists_open (lam : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1) :
    ∃ ξ₀ ∈ Set.Icc (-1) (0 : ℝ), 2 * psiE lam - lam ^ 2 / (1 + lam * ξ₀) = 0 ∧ -1 < ξ₀ := by
  obtain ⟨ξ₀, hmem, hroot⟩ := h_root_exists' lam hlam hlam1
  have hneg : 2 * psiE lam - lam ^ 2 / (1 + lam * (-1)) < 0 := by
    have h := psiE_root_condition hlam hlam1
    have hpl : (0 : ℝ) < 1 - lam := by linarith
    have he : (1 : ℝ) + lam * (-1) = 1 - lam := by ring
    rw [he, sub_lt_zero, lt_div_iff₀ hpl]
    nlinarith [h]
  refine ⟨ξ₀, hmem, hroot, ?_⟩
  by_contra hcon
  have : ξ₀ = -1 := by
    have := Set.mem_Icc.mp hmem
    linarith
  subst ξ₀
  linarith

/-- **ГЛАВНАЯ ТЕОРЕМА МОДУЛЯ (поточечное ядро Фана–Грамы–Лю).** Для всех
`0 < λ < 1` и всех `ξ ≥ −1`:
`f(ξ) = ln(1 + λξ) − λξ + ψ_E(λ)·ξ² ≥ 0`, то есть
`exp(λξ − ψ_E(λ)ξ²) ≤ 1 + λξ`.
Безусловная (посылка `hpsi` снята через `psiE_lower`); левый хвост — через
безусловный корень `h` в `(−1, 0]`. -/
theorem fPt_nonneg_all (lam : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1) (ξ : ℝ) (hξ : -1 ≤ ξ) :
    0 ≤ Real.log (1 + lam * ξ) - lam * ξ + psiE lam * ξ ^ 2 := by
  have hpsi := psiE_lower hlam hlam1
  rcases le_or_gt 0 ξ with h | h
  · exact fPt_nonneg_right lam hlam hlam1 hpsi ξ h
  · obtain ⟨ξ₀, hmem, hroot, h₀⟩ := h_root_exists_open lam hlam hlam1
    have h₀₂ : ξ₀ ≤ 0 := (Set.mem_Icc.mp hmem).2
    exact fPt_nonneg_left_of_root lam hlam hlam1 h₀ h₀₂ hroot hξ (le_of_lt h)

/-- Экспоненциальная форма: `exp(λξ − ψ_E(λ)ξ²) ≤ 1 + λξ` для `ξ ≥ −1`. -/
theorem exp_bound_all (lam : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1) (ξ : ℝ) (hξ : -1 ≤ ξ) :
    Real.exp (lam * ξ - psiE lam * ξ ^ 2) ≤ 1 + lam * ξ := by
  have hpos : (0 : ℝ) < 1 + lam * ξ := by
    rcases lt_or_eq_of_le hξ with h | h
    · exact one_add_pos lam hlam hlam1 h
    · subst ξ
      have : (0 : ℝ) < 1 - lam := by linarith
      nlinarith
  have h := fPt_nonneg_all lam hlam hlam1 ξ hξ
  calc Real.exp (lam * ξ - psiE lam * ξ ^ 2)
      ≤ Real.exp (Real.log (1 + lam * ξ)) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 + lam * ξ := Real.exp_log hpos

/-- **Ядро WSR для Бернулли (пункт 20i, замкнут).** `Y ∈ {0,1}`, `P(Y=1) = μ`, `μ ∈ [0,1]`:
`E[exp(λ(Y−μ) − ψ_E(λ)(Y−μ)²)] ≤ 1` для `λ ∈ (0,1)`. -/
theorem wsrF_le_one (mu lam : ℝ) (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1)
    (hlam : 0 < lam) (hlam1 : lam < 1) :
    Hagi.Probability.WsrKernel.wsrF mu lam ≤ 1 := by
  have h0 : -1 ≤ -mu := by linarith
  have h1 : -1 ≤ 1 - mu := by linarith
  have e0 := exp_bound_all lam hlam hlam1 (-mu) h0
  have e1 := exp_bound_all lam hlam hlam1 (1 - mu) h1
  unfold Hagi.Probability.WsrKernel.wsrF
  calc (1 - mu) * Real.exp (-lam * mu - Hagi.Probability.WsrKernel.psiE lam * mu ^ 2)
        + mu * Real.exp (lam * (1 - mu) - Hagi.Probability.WsrKernel.psiE lam * (1 - mu) ^ 2)
      = (1 - mu) * Real.exp (lam * (-mu) - Hagi.Probability.WsrKernel.psiE lam * (-mu) ^ 2)
        + mu * Real.exp (lam * (1 - mu) - Hagi.Probability.WsrKernel.psiE lam * (1 - mu) ^ 2) := by ring_nf
    _ ≤ (1 - mu) * (1 + lam * (-mu)) + mu * (1 + lam * (1 - mu)) :=
        add_le_add (mul_le_mul_of_nonneg_left e0 (by linarith)) (mul_le_mul_of_nonneg_left e1 hmu0)
    _ = 1 := by ring

end IntegralForm

/-- **Ядро WSR для произвольного `Y ∈ [0,1]`** (аудит 1.2: мост от `exp_bound_all`).
Для весов `w ≥ 0`, `∑ w = 1`, `Y` со значениями в `[0,1]`, `μ = ∑ w·Y`:
`∑ w·exp(λ(Y−μ) − ψ_E(λ)(Y−μ)²) ≤ 1` при `λ ∈ (0,1)` — через наблюдаемую дисперсию,
без априорного `hvar`. -/
theorem wsr_kernel_general_Y {α : Type} [Fintype α] (w Y : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a, w a = 1) (hY : ∀ a, 0 ≤ Y a) (hY1 : ∀ a, Y a ≤ 1)
    (lam : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1) :
    let mu := ∑ a, w a * Y a
    ∑ a, w a * Real.exp (lam * (Y a - mu) - psiE lam * (Y a - mu) ^ 2) ≤ 1 := by
  intro mu
  have hm : ∑ a, w a * Y a = mu := rfl
  have hmu : 0 ≤ mu ∧ mu ≤ 1 := by
    constructor
    · calc 0 = ∑ a, 0 := by simp
        _ ≤ ∑ a, w a * Y a := Finset.sum_le_sum fun a _ => mul_nonneg (hw a) (hY a)
    · calc mu = ∑ a, w a * Y a := rfl
        _ ≤ ∑ a, w a * 1 := Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (hY1 a) (hw a)
        _ = 1 := by simp [hw1]
  have hsum : ∑ a, w a * (1 + lam * (Y a - mu)) = 1 := by
    have e : ∑ a, w a * (1 + lam * (Y a - mu))
        = (∑ a, w a) + lam * (∑ a, w a * Y a) - lam * mu * (∑ a, w a) := by
      rw [Finset.sum_congr rfl fun a _ => show
        w a * (1 + lam * (Y a - mu)) = w a + lam * (w a * Y a) - lam * mu * w a by ring]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [e, hw1, hm]
    ring
  calc ∑ a, w a * Real.exp (lam * (Y a - mu) - psiE lam * (Y a - mu) ^ 2)
      ≤ ∑ a, w a * (1 + lam * (Y a - mu)) := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (exp_bound_all lam hlam hlam1 (Y a - mu)
          (by linarith [hY a, hmu.2])) (hw a)
    _ = 1 := hsum

open Hagi.Probability.WsrKernel Real in
/-- **Шаг (ii) из D.2:** `e^{u}(1 − u) ≤ 1` для любого `u` (без посылки). -/
theorem exp_mul_one_sub_le_one (u : ℝ) : Real.exp u * (1 - u) ≤ 1 := by
  have h := Real.one_sub_le_exp_neg u
  have he : (0:ℝ) < Real.exp u := Real.exp_pos u
  calc Real.exp u * (1 - u) ≤ Real.exp u * Real.exp (-u) :=
        mul_le_mul_of_nonneg_left h he.le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

open Real
/-- **Одношаговое ядро суперmartingale Thm 4.1** (Martinez-Taboada, Ramdas 2025, D.2):
для центрированной `Z` (`Σ q Z = 0`) с `Z ≥ −1` и `λ ∈ (0, 1)` выполнено
`Σ q·e^{λZ − ψ_E(λ)Z²} ≤ 1`. -/
theorem mr_step_kernel {V : Type*} [Fintype V] (q Z : V → ℝ) (lam : ℝ)
    (hq : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1) (hmean : ∑ v, q v * Z v = 0)
    (hZ : ∀ v, -1 ≤ Z v) (hlam : 0 < lam) (hlam1 : lam < 1) :
    ∑ v, q v * Real.exp (lam * Z v - psiE lam * Z v ^ 2) ≤ 1 := by
  have hterm : ∀ v, q v * Real.exp (lam * Z v - psiE lam * Z v ^ 2) ≤ q v * (1 + lam * Z v) :=
    fun v => mul_le_mul_of_nonneg_left
      (exp_bound_all lam hlam hlam1 (Z v) (hZ v)) (hq v)
  have hsum : (∑ v, q v * (1 + lam * Z v)) = (∑ v, q v) + lam * (∑ v, q v * Z v) := by
    simp [mul_add, Finset.sum_add_distrib, mul_one, mul_left_comm, ← Finset.mul_sum]
  calc ∑ v, q v * Real.exp (lam * Z v - psiE lam * Z v ^ 2)
      ≤ ∑ v, q v * (1 + lam * Z v) :=
        Finset.sum_le_sum (fun v _ => hterm v)
    _ = (∑ v, q v) + lam * (∑ v, q v * Z v) := hsum
    _ = 1 := by rw [hq1, hmean, mul_zero, add_zero]

open Hagi.Probability.WsrKernel Real in
/-- **Ядро с ненулевым средним:** `Σ q·e^{λZ − ψ_E(λ)Z²} ≤ 1 + λ·Σ q Z` для `Z ≥ −1`. -/
theorem mr_step_kernel_gen {V : Type*} [Fintype V] (q Z : V → ℝ) (lam : ℝ)
    (hq : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1) (hZ : ∀ v, -1 ≤ Z v)
    (hlam : 0 < lam) (hlam1 : lam < 1) :
    ∑ v, q v * Real.exp (lam * Z v - psiE lam * Z v ^ 2) ≤ 1 + lam * ∑ v, q v * Z v := by
  have hterm : ∀ v, q v * Real.exp (lam * Z v - psiE lam * Z v ^ 2) ≤ q v * (1 + lam * Z v) :=
    fun v => mul_le_mul_of_nonneg_left (exp_bound_all lam hlam hlam1 (Z v) (hZ v)) (hq v)
  have hsum : (∑ v, q v * (1 + lam * Z v)) = 1 + lam * ∑ v, q v * Z v := by
    simp [mul_add, Finset.sum_add_distrib, mul_one, mul_left_comm, ← Finset.mul_sum, hq1]
  exact (Finset.sum_le_sum (fun v _ => hterm v)).trans_eq hsum

/-- **Полный шаг D.2 (Thm 4.1, Martinez-Taboada, Ramdas 2025).** `Y` с `Σ q Y = 0`,
`Y − δ ≥ −1`, `λ ∈ (0,1)`: `Σ q·e^{λY − ψ_E(λ)(Y − δ)²} ≤ 1`. Посылка `λδ ≤ 1` из статьи
избыточна: `e^{u}(1 − u) ≤ 1` верно при любом `u`. -/
theorem mr_step_full {V : Type*} [Fintype V] (q Y : V → ℝ) (lam δ : ℝ)
    (hq : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1) (hmean : ∑ v, q v * Y v = 0)
    (hZ : ∀ v, -1 ≤ Y v - δ) (hlam : 0 < lam) (hlam1 : lam < 1) :
    ∑ v, q v * Real.exp (lam * Y v - psiE lam * (Y v - δ) ^ 2) ≤ 1 := by
  have hZm : ∑ v, q v * (Y v - δ) = -δ := by
    have : (∑ v, q v * (Y v - δ)) = (∑ v, q v * Y v) - δ * (∑ v, q v) := by
      simp [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_comm]
    rw [this, hmean, hq1, mul_one, zero_sub]
  have hker := mr_step_kernel_gen q (fun v => Y v - δ) lam hq hq1 hZ hlam hlam1
  have hsplit : ∀ v, lam * Y v - psiE lam * (Y v - δ) ^ 2
      = lam * δ + (lam * (Y v - δ) - psiE lam * (Y v - δ) ^ 2) := by
    intro v; ring
  have hE : (∑ v, q v * Real.exp (lam * Y v - psiE lam * (Y v - δ) ^ 2))
      = Real.exp (lam * δ)
          * (∑ v, q v * Real.exp (lam * (Y v - δ) - psiE lam * (Y v - δ) ^ 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro v _
    rw [hsplit v, Real.exp_add]
    ring
  rw [hE]
  refine le_trans (mul_le_mul_of_nonneg_left hker (Real.exp_pos _).le) ?_
  rw [hZm, mul_neg]
  simpa [sub_eq_add_neg] using exp_mul_one_sub_le_one (lam * δ)

open Hagi.Probability.WsrKernel Real in
/-- **Среднее с константой остаётся в `[0,1]`** (plug-in'ы Martinez-Taboada, Ramdas:
`μ̄_t = (c₄ + Σx_i)/t`, `σ̂_t² = (c₃ + Σe_i)/t`): `c ∈ [0,1]` и `t − 1` слагаемых из `[0,1]`
дают выпуклую комбинацию `t` точек отрезка. -/
theorem unit_mean_mem_unit {n : ℕ} (x : Fin n → ℝ) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    0 ≤ (c + ∑ i, x i) / (n + 1) ∧ (c + ∑ i, x i) / (n + 1) ≤ 1 := by
  have hs0 : 0 ≤ ∑ i, x i := Finset.sum_nonneg (fun i _ => (hx i).1)
  have hs1 : ∑ i, x i ≤ n := by
    calc ∑ i, x i ≤ ∑ _i : Fin n, (1:ℝ) := Finset.sum_le_sum (fun i _ => (hx i).2)
      _ = n := by simp
  constructor
  · positivity
  · rw [div_le_one (by positivity : (0:ℝ) < n + 1)]
    linarith


/-- **Предсказуемый plug-in `λ_t` положителен.** `λ_t = min(√(2ln(1/α)/(m̂₄·t·ln(1+t))), c₁)`:
корень положителен при `α < 1`, `m̂₄ > 0`, `t ≥ 1`; кэп `c₁ > 0`. -/
theorem lam_plugin_pos (m4 t α c1 : ℝ) (hm4 : 0 < m4) (ht : 1 ≤ t)
    (hα0 : 0 < α) (hα1 : α < 1) (hc1 : 0 < c1) :
    0 < min (Real.sqrt (2 * Real.log (1 / α) / (m4 * t * Real.log (1 + t)))) c1 := by
  have hinv : 1 < 1 / α := by
    rw [one_div, one_lt_inv_iff₀]
    exact ⟨hα0, hα1⟩
  have hlog : 0 < Real.log (1 / α) := Real.log_pos hinv
  have hroot : 0 < Real.sqrt (2 * Real.log (1 / α) / (m4 * t * Real.log (1 + t))) := by
    apply Real.sqrt_pos.2
    have hlogt : 0 < Real.log (1 + t) := Real.log_pos (by linarith)
    positivity
  exact lt_min hroot hc1

/-- **Предсказуемый plug-in `λ_t` меньше единицы** — кэп `c₁ < 1` (в статье `c₁ ∈ (0,1)`). -/
theorem lam_plugin_lt_one (m4 t α c1 : ℝ) (hc1lt : c1 < 1) :
    min (Real.sqrt (2 * Real.log (1 / α) / (m4 * t * Real.log (1 + t)))) c1 < (1:ℝ) :=
  lt_of_le_of_lt (min_le_right _ _) hc1lt
open Hagi.Probability.WsrKernel in
/-- **mgf центрированной ограниченной переменной (шаг симметризации Maurer–Pontil).**
Для `Z ∈ [0,1]` с весами `q` и `μ = ΣqZ`, при `λ ∈ (0,1)`:
`Σq·e^{λ(Z−μ) − ψ_E(λ)(Z−μ)²} ≤ 1`. -/
theorem mgf_centered_bounded {V : Type*} [Fintype V] (q Z : V → ℝ) (lam : ℝ)
    (hq : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1) (hZ : ∀ v, 0 ≤ Z v ∧ Z v ≤ 1)
    (hlam : 0 < lam) (hlam1 : lam < 1) :
    ∑ v, q v * Real.exp (lam * (Z v - ∑ w, q w * Z w) - psiE lam * (Z v - ∑ w, q w * Z w) ^ 2)
      ≤ 1 := by
  set μ : ℝ := ∑ w, q w * Z w with hμ
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg (fun v _ => mul_nonneg (hq v) (hZ v).1)
  have hμ1 : μ ≤ 1 := by
    calc μ ≤ ∑ v, q v * 1 :=
          Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hZ v).2 (hq v))
      _ = 1 := by simp [hq1]
  have hxi : ∀ v, -1 ≤ Z v - μ := fun v => by linarith [(hZ v).1, hμ1]
  have hterm : ∀ v, q v * Real.exp (lam * (Z v - μ) - psiE lam * (Z v - μ) ^ 2)
      ≤ q v * (1 + lam * (Z v - μ)) :=
    fun v => mul_le_mul_of_nonneg_left
      (Hagi.Probability.WsrKernelPointwise.exp_bound_all lam hlam hlam1 (Z v - μ) (hxi v)) (hq v)
  calc ∑ v, q v * Real.exp (lam * (Z v - ∑ w, q w * Z w) - psiE lam * (Z v - ∑ w, q w * Z w) ^ 2)
      = ∑ v, q v * Real.exp (lam * (Z v - μ) - psiE lam * (Z v - μ) ^ 2) := rfl
    _ ≤ ∑ v, q v * (1 + lam * (Z v - μ)) := Finset.sum_le_sum (fun v _ => hterm v)
    _ = 1 := by
        have hS1 : (∑ v, q v * (lam * Z v)) = lam * μ := by
          rw [hμ, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun v _ => by ring)
        have hS2 : (∑ v, q v * (lam * μ)) = lam * μ := by
          rw [mul_comm, ← Finset.sum_mul, hq1, one_mul]
        have hsplit : (∑ v, q v * (1 + lam * (Z v - μ)))
            = (∑ v, q v) + (∑ v, q v * (lam * Z v)) - (∑ v, q v * (lam * μ)) := by
          have hterm : ∀ v, q v * (1 + lam * (Z v - μ))
              = q v + (q v * (lam * Z v) - q v * (lam * μ)) := fun v => by ring
          rw [Finset.sum_congr rfl (fun v _ => hterm v)]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, add_sub]
        rw [hsplit, hq1, hS1, hS2]
        ring

end Hagi.Probability.WsrKernelPointwise
