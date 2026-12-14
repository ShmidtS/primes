/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib

/-!
# BennettLine — ядро нелинейной мажоранты Беннетта для линии

Внешний аудит (пункт B): нелинейная мажоранта `g_NL(η) = −ηA + (V/M²)(e^{ηM} − 1 − ηM)`
выигрывает у классической квадратичной (`V·η²/2`) при `V ≪ M²` (измерено: медиана ×3.68 на
softmax-логитах). Её ядро — факт о скалярной функции с самосогласованной второй производной.

Формализовано (без новых аксиом):
* `gronwall_lower_of_deriv_ge` — одномерный шаг Гронуолла: `g(0) = 0`, `g' ≥ M·g` ⇒ `g ≥ 0`;
* `self_concordant_second_le_exp` — если `|G'| ≤ M·G`, `G(0) = V`, то `G(t) ≤ V·e^{Mt}`.

Для log-sum-exp посылки — моменты направления под softmax-весами
(`Hagi.Model.RangeThirdMoment`: `|φ'''| ≤ M·φ''`).
-/

set_option relaxedAutoImplicit false

open Set

namespace Hagi.Model.BennettLine

/-- **Ядро нелинейной мажоранты Беннетта (шаг Гронуолла).** Если `g` дифференцируема на
`[0, η]`, непрерывна на нём, `g 0 = 0` и `g' t ≥ M·g t` внутри интервала, то `g ≥ 0` на
`[0, η]` (множитель `e^{−Mt}` делает производную неотрицательной). -/
theorem gronwall_lower_of_deriv_ge {g : ℝ → ℝ} {M η : ℝ} (hη : 0 ≤ η)
    (hg : ∀ t ∈ Ioo 0 η, HasDerivAt g (deriv g t) t) (hgC : ContinuousOn g (Icc 0 η))
    (hg0 : g 0 = 0) (hge : ∀ t ∈ Ioo 0 η, M * g t ≤ deriv g t) :
    ∀ t ∈ Icc 0 η, 0 ≤ g t := by
  intro t ht
  have hwC : ContinuousOn (fun s => Real.exp (-(s * M)) * g s) (Icc 0 η) := by
    fun_prop
  have hwD : ∀ s ∈ Ioo 0 η, HasDerivAt (fun s => Real.exp (-(s * M)) * g s)
      (Real.exp (-(s * M)) * (deriv g s - M * g s)) s := by
    intro s hs
    have hexp : HasDerivAt (fun s => Real.exp (-(s * M))) (Real.exp (-(s * M)) * (-(M))) s := by
      have h1 : HasDerivAt (fun s => -(M) * s) (-(M)) s := by
        simpa using (hasDerivAt_id s).const_mul (-(M))
      have h2 := h1.exp
      convert h2 using 2 <;> ring
    have hmul := hexp.mul (hg s hs)
    have hval : Real.exp (-(s * M)) * -(M) * g s + Real.exp (-(s * M)) * deriv g s
        = Real.exp (-(s * M)) * (deriv g s - M * g s) := by ring
    rw [hval] at hmul
    exact hmul
  have hwmono : MonotoneOn (fun s => Real.exp (-(s * M)) * g s) (Icc 0 η) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 η) hwC
    · intro s hs
      rw [interior_Icc] at hs
      exact (hwD s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hwD s hs).deriv]
      have he : 0 ≤ Real.exp (-(s * M)) := (Real.exp_pos _).le
      exact mul_nonneg he (sub_nonneg.mpr (hge s hs))
  have hle := hwmono (left_mem_Icc.mpr hη) ht ht.1
  have hle' : (0 : ℝ) ≤ Real.exp (-(t * M)) * g t := by simpa [hg0] using hle
  have he : 0 < Real.exp (-(t * M)) := Real.exp_pos _
  exact (mul_nonneg_iff_of_pos_left he).mp hle'

/-- **Следствие Гронуолла для самосогласованной второй производной.** Если `G 0 = V`, `G`
непрерывна на `[0, η]`, дифференцируема внутри с производной `H`, и `|H| ≤ M·G`, то
`G t ≤ V·e^{Mt}` на `[0, η]`. -/
theorem self_concordant_second_le_exp {G H : ℝ → ℝ} {M V η : ℝ} (hη : 0 ≤ η)
    (hG : ∀ t ∈ Ioo 0 η, HasDerivAt G (H t) t) (hGC : ContinuousOn G (Icc 0 η))
    (h3 : ∀ t ∈ Ioo 0 η, |H t| ≤ M * G t) (hV0 : G 0 = V) :
    ∀ t ∈ Icc 0 η, G t ≤ V * Real.exp (t * M) := by
  have hexp : ∀ t, HasDerivAt (fun s => V * Real.exp (s * M))
      (V * (Real.exp (t * M) * M)) t := by
    intro t
    have h1 : HasDerivAt (fun s => s * M) M t := by
      simpa [id_eq, mul_one, mul_comm] using (hasDerivAt_id t).const_mul M
    simpa [mul_comm] using h1.exp.const_mul V
  have hgD : ∀ t ∈ Ioo 0 η, HasDerivAt (fun s => V * Real.exp (s * M) - G s)
      (V * (Real.exp (t * M) * M) - H t) t := fun t ht => (hexp t).sub (hG t ht)
  have hgC : ContinuousOn (fun s => V * Real.exp (s * M) - G s) (Icc 0 η) := by
    fun_prop
  have hg0 : V * Real.exp (0 * M) - G 0 = 0 := by simp [hV0]
  have hge : ∀ t ∈ Ioo 0 η, M * (V * Real.exp (t * M) - G t)
      ≤ deriv (fun s => V * Real.exp (s * M) - G s) t := by
    intro t ht
    rw [(hgD t ht).deriv]
    have h3t := h3 t ht
    rw [abs_le] at h3t
    nlinarith [h3t.2]
  have hpos := gronwall_lower_of_deriv_ge hη (fun t ht => ((hgD t ht).deriv) ▸ hgD t ht) hgC hg0 hge
  intro t ht
  have h := hpos t ht
  linarith

end Hagi.Model.BennettLine
