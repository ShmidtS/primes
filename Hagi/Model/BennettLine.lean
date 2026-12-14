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
* `nonneg_of_second_deriv_nonneg` — двойная монотонность: `ψ(0) = ψ'(0) = 0`, `ψ'' ≥ 0` ⇒ `ψ ≥ 0`;
* `bennett_majorant_line` — **полный шаг**: при `|f'''| ≤ M·f''` на `[0, η]`
  `f(η) − f(0) − η·f'(0) ≤ (V/M²)(e^{ηM} − 1 − ηM)`, `V = f''(0)` (`bennettU`).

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

/-- **Лемма о двойной монотонности.** Если `ψ(0) = 0`, `ψ' = P` на `[0, η]`, `P(0) = 0`,
`P` непрерывна и `P' = Q ≥ 0` внутри, то `ψ ≥ 0` на `[0, η]`. -/
theorem nonneg_of_second_deriv_nonneg {ψ P Q : ℝ → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hψ : ∀ t ∈ Icc 0 η, HasDerivAt ψ (P t) t) (hP : ∀ t ∈ Ioo 0 η, HasDerivAt P (Q t) t)
    (hPC : ContinuousOn P (Icc 0 η)) (hψ0 : ψ 0 = 0) (hP0 : P 0 = 0)
    (hQ : ∀ t ∈ Ioo 0 η, 0 ≤ Q t) :
    ∀ t ∈ Icc 0 η, 0 ≤ ψ t := by
  have hPmono : MonotoneOn P (Icc 0 η) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 η) hPC
    · intro s hs
      rw [interior_Icc] at hs
      exact (hP s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hP s hs).deriv]
      exact hQ s hs
  have hPnonneg : ∀ t ∈ Icc 0 η, 0 ≤ P t := by
    intro t ht
    have h := hPmono (left_mem_Icc.mpr hη) ht ht.1
    rw [hP0] at h
    exact h
  have hψC : ContinuousOn ψ (Icc 0 η) := fun t ht => (hψ t ht).continuousAt.continuousWithinAt
  have hψmono : MonotoneOn ψ (Icc 0 η) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 η) hψC
    · intro s hs
      rw [interior_Icc] at hs
      exact (hψ s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hψ s (Ioo_subset_Icc_self hs)).deriv]
      exact hPnonneg s (Ioo_subset_Icc_self hs)
  intro t ht
  have h := hψmono (left_mem_Icc.mpr hη) ht ht.1
  rw [hψ0] at h
  exact h

/-- Функция нелинейной мажоранты: `U t = (V/M²)(e^{tM} − 1 − tM)`. -/
noncomputable def bennettU (V M t : ℝ) : ℝ := (V / M ^ 2) * (Real.exp (t * M) - 1 - t * M)

/-- Первая производная мажоранты: `U' t = (V/M²)(e^{tM}·M − M)`. -/
noncomputable def bennettU' (V M t : ℝ) : ℝ := (V / M ^ 2) * (Real.exp (t * M) * M - M)

theorem bennettU_zero (V M : ℝ) : bennettU V M 0 = 0 := by
  simp [bennettU]

theorem bennettU'_zero (V M : ℝ) : bennettU' V M 0 = 0 := by
  simp [bennettU']

theorem hasDerivAt_bennettU (V M t : ℝ) :
    HasDerivAt (bennettU V M) (bennettU' V M t) t := by
  have h1 : HasDerivAt (fun s => Real.exp (s * M)) (Real.exp (t * M) * M) t := by
    simpa only [id_eq, one_mul, mul_one, mul_comm M] using ((hasDerivAt_id t).const_mul M).exp
  have h2 := (h1.sub_const (1 : ℝ)).sub ((hasDerivAt_id t).const_mul M)
  have h3 := h2.const_mul (V / M ^ 2)
  convert h3 using 1
  · funext y
    simp only [bennettU, Pi.sub_apply, Pi.mul_apply, id_eq, mul_one]
    ring
  · simp [bennettU', mul_sub]

theorem hasDerivAt_bennettU' (V M t : ℝ) (hM : M ≠ 0) :
    HasDerivAt (bennettU' V M) (V * Real.exp (t * M)) t := by
  have h1 : HasDerivAt (fun s => Real.exp (s * M)) (Real.exp (t * M) * M) t := by
    simpa only [id_eq, one_mul, mul_one, mul_comm M] using ((hasDerivAt_id t).const_mul M).exp
  have h2 := (h1.const_mul M).sub_const M
  have h3 := h2.const_mul (V / M ^ 2)
  have hval : (V / M ^ 2) * (Real.exp (t * M) * M * M) = V * Real.exp (t * M) := by
    field_simp
  convert h3 using 1
  · funext y
    simp only [bennettU', Pi.sub_apply, Pi.mul_apply, id_eq, mul_one]
    ring
  · calc V * Real.exp (t * M) = (V / M ^ 2) * (Real.exp (t * M) * M * M) := hval.symm
      _ = V / M ^ 2 * (M * (Real.exp (t * M) * M)) := by ring

/-- **Ядро нелинейной мажоранты Беннетта для линии.** Производные заданы явно: `F` — первая,
`G` — вторая, `H` — третья. Если на `[0, η]` верно `|H| ≤ M·G` внутри и `G 0 = V`, то
`f(η) − f(0) − η·F(0) ≤ U(η)` — классическая квадратичная мажоранта `V·η²/2` есть касательная
к `U` в нуле; разница и есть выигрыш при `V ≪ M²`. -/
theorem bennett_majorant_line {f F G H : ℝ → ℝ} {M V η : ℝ} (hM : 0 < M) (hη : 0 ≤ η)
    (hf : ∀ t ∈ Icc 0 η, HasDerivAt f (F t) t) (hF : ∀ t ∈ Icc 0 η, HasDerivAt F (G t) t)
    (hG : ∀ t ∈ Ioo 0 η, HasDerivAt G (H t) t) (hGC : ContinuousOn G (Icc 0 η))
    (h3 : ∀ t ∈ Ioo 0 η, |H t| ≤ M * G t) (hV0 : G 0 = V) :
    f η - f 0 - η * F 0 ≤ bennettU V M η := by
  classical
  have hGexp := self_concordant_second_le_exp hη hG hGC h3 hV0
  have hψ : ∀ t ∈ Icc 0 η,
      HasDerivAt (fun t => bennettU V M t - (f t - f 0 - t * F 0))
        (bennettU' V M t - (F t - F 0)) t := by
    intro t ht
    have h1 := (hasDerivAt_bennettU V M t).sub ((hf t ht).sub_const (f 0))
    have h2 := h1.add ((hasDerivAt_id t).const_mul (F 0))
    convert h2 using 1 <;> (try funext y) <;>
      simp only [id_eq, mul_one, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.neg_apply] <;> ring
  have hP : ∀ t ∈ Ioo 0 η,
      HasDerivAt (fun t => bennettU' V M t - (F t - F 0)) (V * Real.exp (t * M) - G t) t := by
    intro t ht
    have h1 := ((hasDerivAt_bennettU' V M t hM.ne').sub (hF t (Ioo_subset_Icc_self ht))).add_const
      (F 0)
    convert h1 using 1 <;> (try funext y) <;>
      simp only [id_eq, mul_one, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.neg_apply] <;> ring
  have hPC : ContinuousOn (fun t => bennettU' V M t - (F t - F 0)) (Icc 0 η) := by
    apply ContinuousOn.sub
    · intro t _
      exact (hasDerivAt_bennettU' V M t hM.ne').continuousAt.continuousWithinAt
    · apply ContinuousOn.sub
      · intro t ht
        exact (hF t ht).continuousAt.continuousWithinAt
      · exact continuousOn_const
  have hψ0 : (fun t => bennettU V M t - (f t - f 0 - t * F 0)) 0 = 0 := by
    simp [bennettU_zero]
  have hP0 : (fun t => bennettU' V M t - (F t - F 0)) 0 = 0 := by
    simp [bennettU'_zero]
  have hQ : ∀ t ∈ Ioo 0 η, 0 ≤ V * Real.exp (t * M) - G t := fun t ht =>
    sub_nonneg.mpr (hGexp t (Ioo_subset_Icc_self ht))
  have hres := nonneg_of_second_deriv_nonneg hη hψ hP hPC hψ0 hP0 hQ η (right_mem_Icc.mpr hη)
  linarith

end Hagi.Model.BennettLine
