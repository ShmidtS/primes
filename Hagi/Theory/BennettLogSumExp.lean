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

end Hagi.Theory.BennettLogSumExp
