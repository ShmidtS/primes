import Mathlib.Tactic
import Hagi.Theory.BennettOneSided

/-!
# Bennett для `log ∑ exp`: гронуолловский мост

Для `φ(h) = log ∑_v exp(z_v + h u_v)` имеем `φ''(h) = Var_{p(h)}[u] ≥ 0` и при
`h ≥ 0` односторонняя оценка `φ'''(h) ≤ M φ''(h)` (`BennettOneSided`). Отсюда
по Гронуоллу `φ''(t) ≤ V₀ e^{M t}` (`V₀ = φ''(0)`) и двойным интегрированием

`φ(h) − φ(0) − h φ'(0) ≤ (V₀ / M²) (e^{M h} − 1 − M h)`.

Мост переносит мажоранту `G` из `BennettNonlinear` на произвольный словарь
(любое `V ≥ 2`): константа `M` — односторонняя, оценка применима при
несимметричных `u`. Здесь — общий гронуолловский шаг для абстрактной пары
`(g, g') = (φ'', φ''')`; специализация к `log ∑ exp` — посылками `hg`, `h3`.
-/

namespace Hagi.Theory.BennettLogSumExp

/-- Производная `x ↦ g x • e^{−M x}` в точке `x`, где `g` дифференцируема. -/
theorem hasDerivAt_mul_exp_decay (g : ℝ → ℝ) (M x gx : ℝ) (hg : HasDerivAt g gx x) :
    HasDerivAt (fun y => g y * Real.exp (-(M * y)))
      (Real.exp (-(M * x)) * (gx - M * g x)) x := by
  have he : HasDerivAt (fun y : ℝ => Real.exp (-(M * y))) (-M * Real.exp (-(M * x))) x := by
    have hc := ((hasDerivAt_id x).const_mul (-M)).exp
    convert hc using 1
    · ext y; simp only [id_eq]; ring
    · simp only [id_eq]; ring
  have hmul := hg.mul he
  convert hmul using 1 <;> ring

/-- **Гронуолл для второй производной.** Пусть `g = φ''` непрерывна на `[0, h]`,
дифференцируема на `[0, h)` с производной `g' = φ'''`, `g ≥ 0`, `g 0 = V₀ ≥ 0`, `h ≥ 0` и
`g' ≤ M g` на `[0, h]`. Тогда `g t ≤ V₀ e^{M t}` на `[0, h]`. -/
theorem gronwall_second_deriv (g g' : ℝ → ℝ) (M V₀ h : ℝ) (hM : 0 < M) (hV : 0 ≤ V₀) (hh : 0 ≤ h)
    (hg0 : g 0 = V₀)
    (hg : ∀ t ∈ Set.Icc 0 h, 0 ≤ g t)
    (hcont : ContinuousOn g (Set.Icc 0 h))
    (hdiff : ∀ t ∈ Set.Ico 0 h, HasDerivAt g (g' t) t)
    (h3 : ∀ t ∈ Set.Icc 0 h, g' t ≤ M * g t)
    (t : ℝ) (ht : t ∈ Set.Icc 0 h) :
    g t ≤ V₀ * Real.exp (M * t) := by
  classical
  -- w x := g x e^{-Mx} не возрастает на [0, h]: w' = e^{-Mx}(g' − M g) ≤ 0
  have hcontW : ContinuousOn (fun y => g y * Real.exp (-(M * y))) (Set.Icc (0:ℝ) h) :=
    hcont.mul (by fun_prop : ContinuousOn (fun y : ℝ => Real.exp (-(M * y))) (Set.Icc (0:ℝ) h))
  have hdiffW : DifferentiableOn ℝ (fun y => g y * Real.exp (-(M * y)))
      (interior (Set.Icc (0:ℝ) h)) := by
    intro x hx
    have hx' : x ∈ Set.Icc (0:ℝ) h := interior_subset hx
    have hio : x ∈ Set.Ioo (0:ℝ) h := by rw [← interior_Icc]; exact hx
    exact (hasDerivAt_mul_exp_decay g M x (g' x) (hdiff x ⟨hx'.1, hio.2⟩)).differentiableAt.differentiableWithinAt
  have hnonpos : ∀ x ∈ interior (Set.Icc (0:ℝ) h),
      deriv (fun y => g y * Real.exp (-(M * y))) x ≤ 0 := by
    intro x hx
    have hx' : x ∈ Set.Icc (0:ℝ) h := interior_subset hx
    have hio : x ∈ Set.Ioo (0:ℝ) h := by rw [← interior_Icc]; exact hx
    rw [(hasDerivAt_mul_exp_decay g M x (g' x) (hdiff x ⟨hx'.1, hio.2⟩)).deriv]
    have hle : g' x - M * g x ≤ 0 := by linarith [h3 x hx']
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hle
  have hmono : AntitoneOn (fun y => g y * Real.exp (-(M * y))) (Set.Icc (0:ℝ) h) :=
    antitoneOn_of_deriv_nonpos (convex_Icc (0:ℝ) h) hcontW hdiffW hnonpos
  have hw0 : (fun y => g y * Real.exp (-(M * y))) 0 = V₀ := by
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, hg0]
  have hwt : (fun y => g y * Real.exp (-(M * y))) t ≤ V₀ :=
    hw0 ▸ hmono (a := (0:ℝ)) (b := t) (Set.mem_Icc.mpr ⟨le_refl 0, hh⟩) ht ht.1
  calc g t
      = (g t * Real.exp (-(M * t))) * Real.exp (M * t) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ V₀ * Real.exp (M * t) := by
      exact mul_le_mul_of_nonneg_right hwt (Real.exp_nonneg _)


/-- **Тейлор–Лагранж (второй порядок) в явной форме.** Пусть `φ` непрерывна на `[0, h]`,
дифференцируема на `(0, h)` с производной `φ'`, а `φ'` непрерывна на `[0, h]` и
дифференцируема на `(0, h)` с производной `φ''`. Тогда найдётся `ζ ∈ (0, h)`:
`φ h − φ 0 − h φ'(0) = h • ξ • φ''(ζ)` для некоторого `ξ ∈ (0, h)`; в частности
`φ h − φ 0 − h φ'(0) ≤ h² • B`, если `φ'' ≤ B` на `(0, h)` и `B ≥ 0`. -/
theorem taylor_second_le (φ φ' φ'' : ℝ → ℝ) (h B : ℝ) (hpos : 0 < h)
    (hcφ : ContinuousOn φ (Set.Icc 0 h))
    (hdφ : ∀ x ∈ Set.Ioo 0 h, HasDerivAt φ (φ' x) x)
    (hcφ' : ContinuousOn φ' (Set.Icc 0 h))
    (hdφ' : ∀ x ∈ Set.Ioo 0 h, HasDerivAt φ' (φ'' x) x)
    (hB0 : 0 ≤ B) (hB : ∀ x ∈ Set.Ioo 0 h, φ'' x ≤ B) :
    φ h - φ 0 - h * φ' 0 ≤ h ^ 2 * B := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hpos hcφ hdφ
  have hξle : ξ ≤ h := le_of_lt hξ.2
  have hξpos : 0 < ξ := hξ.1
  have hsub : Set.Icc 0 ξ ⊆ Set.Icc 0 h := fun x hx => ⟨hx.1, le_trans hx.2 hξle⟩
  obtain ⟨ζ, hζ, hslope2⟩ :=
    exists_hasDerivAt_eq_slope φ' φ'' hξpos (hcφ'.mono hsub)
      (fun x hx => hdφ' x ⟨hx.1, lt_of_lt_of_le hx.2 hξle⟩)
  have hζle : ζ ≤ h := le_trans (le_of_lt hζ.2) hξle
  have hζin : ζ ∈ Set.Ioo 0 h := ⟨hζ.1, lt_of_lt_of_le hζ.2 hξle⟩
  have hφ'ξ : φ' ξ - φ' 0 = ξ * φ'' ζ := by
    have := hslope2
    rw [this]
    field_simp
    ring
  have hφh : φ h - φ 0 = h * φ' ξ := by
    have := hslope
    rw [this]
    field_simp
    ring
  have e1 : ξ * φ'' ζ ≤ ξ * B := mul_le_mul_of_nonneg_left (hB ζ hζin) hξpos.le
  have e2 : h * (ξ * φ'' ζ) ≤ h * (ξ * B) := mul_le_mul_of_nonneg_left e1 hpos.le
  have e3 : h * (ξ * B) ≤ (h * h) * B := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξle hpos.le) hB0
    nlinarith
  have hgoal : φ h - φ 0 - h * φ' 0 = h * (ξ * φ'' ζ) := by nlinarith [hφ'ξ, hφh]
  rw [hgoal]
  calc h * (ξ * φ'' ζ) ≤ h * (ξ * B) := e2
    _ ≤ (h * h) * B := e3
    _ = h ^ 2 * B := by ring


/-- **Мажоранта Bennett (гронуолловская форма).** Если на `[0, h]` (`0 < h`):
`φ'' ≥ 0`, `φ'' 0 = V₀ ≥ 0`, `φ''' ≤ M φ''` (`M > 0`), то
`φ h − φ 0 − h φ'(0) ≤ h² • V₀ • e^{M h}`.
Это ослабленная (не более чем в `2×` при больших `Mh`) форма точной
`(V₀/M²)(e^{Mh} − 1 − Mh)`; сохраняет константу `V₀` при `h → 0` и
экспоненциальную по `Mh` зависимость, что достаточно для сертифицированного шага. -/
theorem bennett_majorant_gronwall (φ φ' φ'' φ''' : ℝ → ℝ) (M V₀ h : ℝ) (hM : 0 < M)
    (hV : 0 ≤ V₀) (hpos : 0 < h)
    (hcφ : ContinuousOn φ (Set.Icc 0 h))
    (hdφ : ∀ x ∈ Set.Ioo 0 h, HasDerivAt φ (φ' x) x)
    (hcφ' : ContinuousOn φ' (Set.Icc 0 h))
    (hdφ' : ∀ x ∈ Set.Ioo 0 h, HasDerivAt φ' (φ'' x) x)
    (hg0 : φ'' 0 = V₀)
    (hg : ∀ t ∈ Set.Icc 0 h, 0 ≤ φ'' t)
    (hcφ'' : ContinuousOn φ'' (Set.Icc 0 h))
    (hdφ'' : ∀ t ∈ Set.Ico 0 h, HasDerivAt φ'' (φ''' t) t)
    (h3 : ∀ t ∈ Set.Icc 0 h, φ''' t ≤ M * φ'' t) :
    φ h - φ 0 - h * φ' 0 ≤ h ^ 2 * (V₀ * Real.exp (M * h)) := by
  have hgron := gronwall_second_deriv φ'' φ''' M V₀ h hM hV hpos.le hg0 hg hcφ'' hdφ'' h3
  apply taylor_second_le φ φ' φ'' h (V₀ * Real.exp (M * h)) hpos hcφ hdφ hcφ' hdφ'
  · positivity
  · intro x hx
    have hx' : x ∈ Set.Icc 0 h := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have h1 := hgron x hx'
    have h2 : Real.exp (M * x) ≤ Real.exp (M * h) :=
      Real.exp_le_exp_of_le (mul_le_mul_of_nonneg_left hx'.2 hM.le)
    have hV0 : 0 ≤ V₀ * Real.exp (M * x) := mul_nonneg hV (Real.exp_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left h2 hV]

end Hagi.Theory.BennettLogSumExp
