import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# LorentzSurrogate: лоренцево ядро сглаженного порога и его предел к `sign`

Жёсткий порог `sign` имеет нулевую производную почти всюду, поэтому обучение
бинарных сетей требует *суррогата* — фиктивной производной в обратном проходе.
Самый распространённый суррогат — постоянный (STE): `d/dz sign z ↦ 1`. Он не
является производной никакой нормированной функции: площадь под ним растёт
линейно и неограниченно (`steMass_unbounded`), то есть у него нет конечной
массы, которую можно распределить по оси.

Лоренцево ядро получается из **настоящей гладкой аппроксимации** порога

`smoothedSign B u = (2/π) · arctan (B·u)`,

точная производная которой и есть ядро

`lorentzKernel B u = (2/π) · B / (1 + (B·u)²)`.

Ключевые результаты:

* `lorentzKernel_pos` — ядро строго положительно при `B > 0`. На этом
  свойстве держится знаковое правило аппаратной реализации: знак
  чувствительности совпадает со знаком входа.
* `hasDerivAt_smoothedSign` — ядро есть **точная** производная сглаженного
  порога, а не эвристика.
* `intervalIntegral_lorentzKernel` — интеграл по любому отрезку равен
  приращению сглаженного порога; как следствие полная масса ядра равна `2`
  (`lorentzMass_total`).
* `steMass_unbounded` — у постоянного STE-суррогата конечной массы нет:
  его «масса» на симметричном отрезке растёт как `2R`.
* `lorentzKernel_eq_two_atan` — тождество с формой ATan из нейроморфных
  библиотек: ядро вдвое больше `(α/2)/(1 + ((π/2)αu)²)` при `B = (π/2)·α`.
* `lorentzMass_inside` — **концентрация**: при `B → ∞` масса, попавшая в
  любую окрестность порога `[−δ, δ]`, стремится к полной массе `2`. То есть
  сглаженный порог сходится к `sign` и по массе производной.

Итог: лоренцево ядро — единственная из двух рассмотренных форм, которая имеет
конечную нормированную массу (`2`) и концентрирует её к порогу при росте `B`;
постоянный STE-суррогат массы не имеет вовсе.
-/

namespace Hagi.Optimization.LorentzSurrogate

open Real MeasureTheory intervalIntegral Filter

/-- Сглаженный порог `(2/π)·arctan(B·u)`: при `B → ∞` сходится к `sign u`. -/
noncomputable def smoothedSign (B u : ℝ) : ℝ := (2 / π) * Real.arctan (B * u)

/-- Лоренцево ядро — точная производная сглаженного порога по `u`:
`(2/π)·B/(1 + (B·u)²)`. -/
noncomputable def lorentzKernel (B u : ℝ) : ℝ := (2 / π) * B / (1 + (B * u) ^ 2)

/-- **Ядро строго положительно** при положительной крутизне. Это несущая
посылка знакового правила: знак чувствительности по каждому весу совпадает
со знаком соответствующего входа, поскольку множитель ядра положителен. -/
theorem lorentzKernel_pos {B : ℝ} (hB : 0 < B) (u : ℝ) : 0 < lorentzKernel B u := by
  have hnum : 0 < (2 / π) * B := by
    have hπ : (0 : ℝ) < π := Real.pi_pos
    positivity
  have hden : 0 < 1 + (B * u) ^ 2 := by positivity
  unfold lorentzKernel
  exact div_pos hnum hden

/-- **Ядро есть точная производная сглаженного порога.** Форма ATan
нейроморфных библиотек — это именно эта производная, а не отдельная
эвристика. -/
theorem hasDerivAt_smoothedSign (B u : ℝ) :
    HasDerivAt (smoothedSign B) (lorentzKernel B u) u := by
  have hinner : HasDerivAt (fun v : ℝ => B * v) B u := by
    simpa using (hasDerivAt_id u).const_mul B
  have hscaled : HasDerivAt (smoothedSign B)
      ((2 / π) * (1 / (1 + (B * u) ^ 2) * B)) u := by
    unfold smoothedSign
    exact ((Real.hasDerivAt_arctan (B * u)).comp u hinner).const_mul (2 / π)
  convert hscaled using 1
  unfold lorentzKernel
  have hden : (1 : ℝ) + (B * u) ^ 2 ≠ 0 := by positivity
  field_simp

/-- **Масса на отрезке = приращение сглаженного порога.** Получено заменой
переменной `v = B·u` из точного интеграла `∫ (1+v²)⁻¹ = arctan`. -/
theorem intervalIntegral_lorentzKernel {B : ℝ} (hB : B ≠ 0) (a b : ℝ) :
    ∫ u in a..b, lorentzKernel B u
      = (2 / π) * (Real.arctan (B * b) - Real.arctan (B * a)) := by
  have hpt : ∀ u : ℝ, lorentzKernel B u = (2 / π) * (B * (1 + (B * u) ^ 2)⁻¹) := by
    intro u
    unfold lorentzKernel
    have h1 : (1 : ℝ) + (B * u) ^ 2 ≠ 0 := by positivity
    field_simp
  calc ∫ u in a..b, lorentzKernel B u
      = ∫ u in a..b, (2 / π) * (B * (1 + (B * u) ^ 2)⁻¹) := by
        exact intervalIntegral.integral_congr (fun u _ => hpt u)
    _ = (2 / π) * ∫ u in a..b, B * (1 + (B * u) ^ 2)⁻¹ := by
        rw [intervalIntegral.integral_const_mul]
    _ = (2 / π) * (B * ∫ u in a..b, (1 + (B * u) ^ 2)⁻¹) := by
        rw [intervalIntegral.integral_const_mul]
    _ = (2 / π) * (B * (B⁻¹ * ∫ v in B * a..B * b, (1 + v ^ 2)⁻¹)) := by
        rw [integral_comp_mul_left (fun v : ℝ => (1 + v ^ 2)⁻¹) hB]
        simp [smul_eq_mul]
    _ = (2 / π) * (B * (B⁻¹ * (Real.arctan (B * b) - Real.arctan (B * a)))) := by
        rw [integral_inv_one_add_sq]
    _ = (2 / π) * (Real.arctan (B * b) - Real.arctan (B * a)) := by
        field_simp

/-- **Полная масса ядра равна `2`.** В отличие от постоянного суррогата у
лоренцева ядра есть конечная нормированная масса. -/
theorem lorentzMass_total {B : ℝ} (hB : 0 < B) :
    Tendsto (fun R : ℝ => ∫ u in -R..R, lorentzKernel B u) atTop (nhds 2) := by
  have harg : Tendsto (fun R : ℝ => B * R) atTop atTop := by
    simpa using Tendsto.const_mul_atTop hB (tendsto_id (α := ℝ))
  have hupper : Tendsto (fun R : ℝ => Real.arctan (B * R)) atTop (nhds (π / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp harg
  have hlower : Tendsto (fun R : ℝ => Real.arctan (-(B * R))) atTop (nhds (-(π / 2))) := by
    have hneg := hupper.neg
    refine hneg.congr (fun R => ?_)
    simp [Real.arctan_neg]
  have hdiff : Tendsto (fun R : ℝ => Real.arctan (B * R) - Real.arctan (-(B * R)))
      atTop (nhds π) := by
    have h := hupper.sub hlower
    have hsub : π / 2 - -(π / 2) = π := by ring
    rwa [hsub] at h
  have hfinal : Tendsto
      (fun R : ℝ => (2 / π) * (Real.arctan (B * R) - Real.arctan (-(B * R))))
      atTop (nhds ((2 / π) * π)) := hdiff.const_mul (2 / π)
  have hval : (2 / π) * π = 2 := by
    have hπ : π ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [hval] at hfinal
  refine hfinal.congr (fun R => ?_)
  rw [intervalIntegral_lorentzKernel (ne_of_gt hB)]
  ring_nf

/-- **Постоянный суррогат STE массы не имеет:** его «масса» на симметричном
отрезке равна `2R` и растёт неограниченно. Такую форму нельзя нормировать —
она не является производной никакой вероятностной плотности. -/
theorem steMass_unbounded (M : ℝ) :
    ∃ R : ℝ, M < ∫ _u in -R..R, (1 : ℝ) := by
  refine ⟨M / 2 + 1, ?_⟩
  rw [intervalIntegral.integral_const]
  simp only [sub_neg_eq_add, smul_eq_mul, mul_one]
  linarith

/-- **Тождество с формой ATan нейроморфных библиотек:** при `B = (π/2)·α`
лоренцево ядро вдвое больше стандартного ATan-суррогата
`(α/2)/(1 + ((π/2)·α·u)²)`. Коэффициент `2` — след нормировки `2/π`
сглаженного порога, а не ошибка. -/
theorem lorentzKernel_eq_two_atan (α u : ℝ) :
    lorentzKernel ((π / 2) * α) u
      = 2 * ((α / 2) / (1 + ((π / 2) * α * u) ^ 2)) := by
  unfold lorentzKernel
  have harg : ((π / 2) * α) * u = (π / 2) * α * u := by ring
  rw [harg]
  have h1 : (1 : ℝ) + ((π / 2) * α * u) ^ 2 ≠ 0 := by positivity
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp

/-- **Концентрация массы к порогу.** При росте крутизны `B → ∞` масса ядра в
любой наперёд заданной окрестности порога `[−δ, δ]` стремится к полной массе
`2`: сглаженный порог сходится к жёсткому `sign` и по массе производной. -/
theorem lorentzMass_inside {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun B : ℝ => ∫ u in -δ..δ, lorentzKernel B u) atTop (nhds 2) := by
  have harg : Tendsto (fun B : ℝ => B * δ) atTop atTop := by
    simpa [mul_comm] using Tendsto.const_mul_atTop hδ (tendsto_id (α := ℝ))
  have hupper : Tendsto (fun B : ℝ => Real.arctan (B * δ)) atTop (nhds (π / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp harg
  have hlower : Tendsto (fun B : ℝ => Real.arctan (-(B * δ))) atTop (nhds (-(π / 2))) := by
    have hneg := hupper.neg
    refine hneg.congr (fun B => ?_)
    simp [Real.arctan_neg]
  have hdiff : Tendsto (fun B : ℝ => Real.arctan (B * δ) - Real.arctan (-(B * δ)))
      atTop (nhds π) := by
    have h := hupper.sub hlower
    have hsub : π / 2 - -(π / 2) = π := by ring
    rwa [hsub] at h
  have hfinal : Tendsto
      (fun B : ℝ => (2 / π) * (Real.arctan (B * δ) - Real.arctan (-(B * δ))))
      atTop (nhds ((2 / π) * π)) := hdiff.const_mul (2 / π)
  have hval : (2 / π) * π = 2 := by
    have hπ : π ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [hval] at hfinal
  refine hfinal.congr (fun B => ?_)
  by_cases hB : B = 0
  · simp [hB, lorentzKernel]
  · rw [intervalIntegral_lorentzKernel hB]
    ring_nf

end Hagi.Optimization.LorentzSurrogate
