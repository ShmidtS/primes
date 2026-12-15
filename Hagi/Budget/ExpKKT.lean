/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Budget.InterferenceKKT
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# ExpKKT — экспоненциальная полезность: KKT с интерференцией = waterfilling со сдвигом

Синтез V12 (п. II.3), второй блок: единый планировщик битового бюджета.

* `HasDerivAt.rightDerivAt`, `HasDerivAt.leftDerivAt` — мост от классической
  производной к ε-форме `MarginalValueKKT`;
* `expUtility`, `hasDerivAt_expUtility` — полезность `(c/κ)(1 − e^{−κx})`
  (остаток после `b` бит: `c·e^{−κb}`), производная `c·e^{−κx}`;
* `exp_interference_kkt` — во внутреннем оптимуме истины (бюджет `Σ w_i x_i ≤ B`,
  интерференция `S_i = Σ_k I k i`) для всех `j ≠ k`:
  `(c_j e^{−κ_j x_j} − S_j)/w_j = (c_k e^{−κ_k x_k} − S_k)/w_k`.
  Без интерференции (`S ≡ 0`, `w ≡ 1`) это в точности условие waterfilling
  `WaterFillingClamped` («активные домены имеют равную чувствительность»);
  интерференция сдвигает чувствительность на `−S_i`.

Для планировщика `HAGI_v2`: вместо waterfilling по `c_i` — по `c_i − S_i e^{κ_i x_i}`
(в лог-шкале: `κ_i x_i + ln(1 + S_i/(c_i e^{−κ_i x_i}))`).
-/

set_option relaxedAutoImplicit false

open scoped Topology
open Filter Set

namespace Hagi.Budget.MarginalValueKKT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `HasDerivAt` влечёт правую ε-производную. -/
theorem HasDerivAt.rightDerivAt {f : ℝ → ℝ} {d a : ℝ} (h : HasDerivAt f d a) :
    RightDerivAt f a d := by
  have ht : Tendsto (fun t : ℝ => t⁻¹ • (f (a + t) - f a)) (𝓝[>] (0:ℝ)) (𝓝 d) :=
    h.tendsto_slope_zero_right
  intro η ηpos
  have hball : Metric.ball d η ∈ 𝓝 d := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self ηpos)
  have hev : (fun t : ℝ => t⁻¹ • (f (a + t) - f a)) ⁻¹' Metric.ball d η ∈ 𝓝[>] (0:ℝ) :=
    ht hball
  obtain ⟨δ, δpos, hδ⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨δ, δpos, fun ε hε hεδ => ?_⟩
  have hmem : ε ∈ Metric.ball (0:ℝ) δ ∩ Ioi 0 := by
    constructor
    · simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hε.le]; linarith
    · exact mem_Ioi.mpr hε
  have hin := hδ hmem
  simp only [Metric.mem_ball, Real.dist_eq, smul_eq_mul, inv_mul_eq_div, mem_preimage] at hin
  have hlt : |f (a + ε) - f a - d * ε| / ε < η := by
    have e1 : (f (a + ε) - f a) / ε - d = (f (a + ε) - f a - d * ε) / ε := by
      field_simp
    calc |f (a + ε) - f a - d * ε| / ε = |(f (a + ε) - f a) / ε - d| := by rw [e1, abs_div, abs_of_pos hε]
      _ < η := by simpa [smul_eq_mul, inv_mul_eq_div] using hin
  rw [div_lt_iff₀ hε] at hlt
  refine le_of_lt ?_
  ring_nf at hlt ⊢
  exact hlt
/-- `HasDerivAt` влечёт левую ε-производную. -/
theorem HasDerivAt.leftDerivAt {f : ℝ → ℝ} {d a : ℝ} (h : HasDerivAt f d a) :
    LeftDerivAt f a d := by
  have ht : Tendsto (fun t : ℝ => t⁻¹ • (f (a + t) - f a)) (𝓝[<] (0:ℝ)) (𝓝 d) :=
    h.tendsto_slope_zero_left
  intro η ηpos
  have hball : Metric.ball d η ∈ 𝓝 d := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self ηpos)
  have hev : (fun t : ℝ => t⁻¹ • (f (a + t) - f a)) ⁻¹' Metric.ball d η ∈ 𝓝[<] (0:ℝ) :=
    ht hball
  obtain ⟨δ, δpos, hδ⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨δ, δpos, fun ε hε hεδ => ?_⟩
  have hmem : -ε ∈ Metric.ball (0:ℝ) δ ∩ Iio 0 := by
    refine ⟨?_, mem_Iio.mpr (neg_lt_zero.mpr hε)⟩
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hε]
    linarith [hεδ]
  have hin := hδ hmem
  simp only [Metric.mem_ball, Real.dist_eq, smul_eq_mul, inv_mul_eq_div, mem_preimage,
    neg_add_cancel_right] at hin
  have hlt : |f (a - ε) - f a + d * ε| / ε < η := by
    have e1 : (f (a - ε) - f a) / (-ε) - d = -(f (a - ε) - f a + d * ε) / ε := by
      field_simp; ring
    calc |f (a - ε) - f a + d * ε| / ε = |(f (a - ε) - f a) / (-ε) - d| := by
          rw [e1, abs_div, abs_neg, abs_of_pos hε]
      _ < η := by simpa [smul_eq_mul, inv_mul_eq_div, sub_eq_add_neg] using hin
  rw [div_lt_iff₀ hε] at hlt
  refine le_of_lt ?_
  ring_nf at hlt ⊢
  exact hlt

/-- Экспоненциальная полезность `e(x) = (c/κ)·(1 − e^{−κx})`: предельная ценность `c·e^{−κx}`. -/
noncomputable def expUtility (c κ : ℝ) (x : ℝ) : ℝ := (c / κ) * (1 - Real.exp (-κ * x))
theorem hasDerivAt_expUtility (c κ a : ℝ) (hκ : κ ≠ 0) :
    HasDerivAt (expUtility c κ) (c * Real.exp (-κ * a)) a := by
  unfold expUtility
  have h1 : HasDerivAt (fun x : ℝ => -κ * x) (-κ) a := by
    convert (hasDerivAt_const (-κ) (x := a)).mul (hasDerivAt_id a) using 1
    · funext x; simp [Pi.mul_apply]
    · ring
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-κ * x)) (Real.exp (-κ * a) * -κ) a := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_exp (-κ * a)).comp a h1
  have h : HasDerivAt (fun x : ℝ => 1 - Real.exp (-κ * x)) (κ * Real.exp (-κ * a)) a := by
    convert (hasDerivAt_const (1:ℝ) (x := a)).sub h2 using 1 <;> simp [Function.comp_def] <;> ring
  convert h.const_mul (c / κ) using 1 <;> field_simp
/-- **Экспоненциальная полезность с интерференцией: KKT = waterfilling со сдвигом.**
Во внутреннем оптимуме истины для всех `j ≠ k`:
`(c_j e^{−κ_j x_j} − S_j) / w_j = (c_k e^{−κ_k x_k} − S_k) / w_k` — условие
waterfilling «активные имеют равную чувствительность» с эффективной
чувствительностью `c e^{−κx} − S`. -/
theorem exp_interference_kkt (c κ w : ι → ℝ) (I : ι → ι → ℝ) (B : ℝ) (x : ι → ℝ) (j k : ι)
    (_hc : ∀ i, 0 < c i) (hκ : ∀ i, 0 < κ i) (hw : ∀ i, 0 < w i)
    (hx : ∀ i, 0 ≤ x i) (hcost : ∑ i, w i * x i ≤ B)
    (hmax : ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → (∑ i, w i * y i ≤ B) →
        MarginalValueKKT.trueObjective (fun i => expUtility (c i) (κ i)) I y
          ≤ MarginalValueKKT.trueObjective (fun i => expUtility (c i) (κ i)) I x)
    (hpos : ∀ i, 0 < x i) (hjk : j ≠ k) :
    (c j * Real.exp (-κ j * x j) - MarginalValueKKT.interfSum I j) / w j
      = (c k * Real.exp (-κ k * x k) - MarginalValueKKT.interfSum I k) / w k := by
  have hmax' : ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → (∑ i, w i * y i ≤ B) →
      (∑ i, (expUtility (c i) (κ i) (y i) - MarginalValueKKT.interfSum I i * y i))
        ≤ ∑ i, (expUtility (c i) (κ i) (x i) - MarginalValueKKT.interfSum I i * x i) := by
    intro y hy hcy
    rw [← MarginalValueKKT.trueObjective_eq_sum, ← MarginalValueKKT.trueObjective_eq_sum]
    exact hmax y hy hcy
  exact MarginalValueKKT.marginal_value_interior_eq
    (fun i => fun t => expUtility (c i) (κ i) t - MarginalValueKKT.interfSum I i * t) w B x
    (fun i => c i * Real.exp (-κ i * x i) - MarginalValueKKT.interfSum I i) hw hx hcost hmax' hpos
    (fun i => MarginalValueKKT.RightDerivAt.sub_lin (expUtility (c i) (κ i)) (x i)
      (c i * Real.exp (-κ i * x i)) (MarginalValueKKT.interfSum I i)
      (MarginalValueKKT.HasDerivAt.rightDerivAt (hasDerivAt_expUtility (c i) (κ i) (x i) (ne_of_gt (hκ i)))))
    (fun i => MarginalValueKKT.LeftDerivAt.sub_lin (expUtility (c i) (κ i)) (x i)
      (c i * Real.exp (-κ i * x i)) (MarginalValueKKT.interfSum I i)
      (MarginalValueKKT.HasDerivAt.leftDerivAt (hasDerivAt_expUtility (c i) (κ i) (x i) (ne_of_gt (hκ i)))))
    j k hjk

end Hagi.Budget.MarginalValueKKT
