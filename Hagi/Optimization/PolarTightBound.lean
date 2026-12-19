import Hagi.Optimization.NewtonSchulzCompose

/-!
# Точность верхнего сертификата: граница `BH` достигается

CGP-claim «`max P = 1.0000`, без перелёта» означает две вещи: (а) шаг не выводит
сингулярные значения за `BH` (это `PolarStepCert`); (б) граница `BH` **достигается**
на окне — сертификат нельзя ослабить, запаса нет. Здесь формализована (б):
если `PolarStepCert a b c lo hi BL BH` и найдётся `x ∈ [lo, hi]` с `p5 a b c x = BH`,
то `BH` — минимум всех верхних границ, для которых сертификат верен.
-/

namespace Hagi.Optimization.NewtonSchulzCompose

/-- Верхняя граница сертификата достигается ⟹ она минимальна. -/
theorem polar_step_upper_bound_tight (a b c lo hi BL BH : ℝ)
    (hcert : PolarStepCert a b c lo hi BL BH)
    (x : ℝ) (hxlo : lo ≤ x) (hxhi : x ≤ hi) (hx : p5 a b c x = BH) :
    ∀ BH', PolarStepCert a b c lo hi BL BH' → BH ≤ BH' := by
  intro BH' hcert'
  have := (hcert' hxlo hxhi).2
  rw [hx] at this
  exact this

/-- Для монотонного на `[0, hi]` шага точная верхняя граница — `p5 a b c hi`:
условия монотонности `polar_step_box_zero` плюс `p5 a b c hi = 1` дают сертификат с
`BH = 1`, который нельзя ослабить («`max P = 1.0000`»). -/
theorem polar_step_tight_at_hi (a b c hi : ℝ) (hc : 0 ≤ c) (hhi : 0 ≤ hi)
    (hv : 3 * b + 10 * c * (hi * hi) ≤ 0) (hQ : 0 ≤ polarQ a b c (hi * hi)) :
    PolarStepCert a b c 0 hi 0 (p5 a b c hi) ∧
      ∀ BH', PolarStepCert a b c 0 hi 0 BH' → p5 a b c hi ≤ BH' := by
  have hcert : PolarStepCert a b c 0 hi 0 (p5 a b c hi) :=
    polar_step_box_zero a b c hi (p5 a b c hi) hc hhi hv hQ le_rfl
  refine ⟨hcert, ?_⟩
  intro BH' hcert'
  have := (hcert' hhi le_rfl).2
  exact this

/-- То же для цепочки: если выход цепочки в точке `x` равен `BH`, граница цепочки
минимальна. -/
theorem polar_chain_upper_bound_tight (lo hi BL BH : ℝ) (steps : List (ℝ × ℝ × ℝ))
    (hcert : PolarChainCert lo hi steps BL BH)
    (x : ℝ) (hxlo : lo ≤ x) (hxhi : x ≤ hi) (hx : p5Chain steps x = BH) :
    ∀ BH', PolarChainCert lo hi steps BL BH' → BH ≤ BH' := by
  intro BH' hcert'
  have hrange : BL ≤ p5Chain steps x ∧ p5Chain steps x ≤ BH' := by
    exact polar_express_compose_cert hcert' hxlo hxhi
  rw [hx] at hrange
  exact hrange.2

/-- **Стандартный Muon-шаг `(3.4445, −4.7750, 2.0315)` перелетает**: на `[0,1]`
его максимум `≈ 1.2024` (при `x ≈ 0.5545`), то есть сингулярные значения среднего
диапазона увеличиваются более чем на 20% — сертификат с `BH = 1` для него невозможен.
Здесь достаточно точки `x = 3/5`: `p5 = 1.1933 > 1`. -/
theorem muon_step_overshoots_one :
    1 < p5 (3.4445) (-4.7750) (2.0315) (3 / 5 : ℝ) := by
  norm_num [p5]

/-- Первый проход Polar Express K=3 `(1.488, −0.598, 0.110)` на `[0,1]`: значение в `1`
равно `1` точно — верхняя граница `1` достигается («`max P = 1.0000`»), и по
`polar_step_tight_at_hi` она минимальна среди сертификатов с монотонным шагом. -/
theorem pe_k3_pass_one_hits_one :
    p5 (1.488) (-0.598) (0.110) (1 : ℝ) = 1 := by
  norm_num [p5]

end Hagi.Optimization.NewtonSchulzCompose
