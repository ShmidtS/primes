import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Bernoulli

/-!
# PiIndependence — координаты произведения вероятностных мер независимы; i.i.d.-свидетель

`iIndepFun_eval_infinitePi`: координаты `eval i` под `Measure.infinitePi μ` независимы на
любом типе индекса, в том числе счётном. В Mathlib прямой теоремы нет (только обращение и
конечный случай). Доказательство: критерий `iIndepFun_iff_measure_inter_preimage_eq_mul` и
формула цилиндра `infinitePi_pi`; маргинал координаты — `infinitePi_map_eval`.

Для конечного индекса — `iIndepFun_eval_pi_fin`, `map_eval_pi`. `bern_bool_mean`: среднее
индикатора `true` под `Ber(true, false, p)` равно `p`.

Свидетель. Вероятностные предпосылки `h_emp_01`, `h_emp_meas`, `h_emp_p`, `h_emp_indep`
(`ConditionalSuccess`, `GrowthBridge`, `MasterHAGI`) — условия на произвольный процесс
`S : ℕ → Ω → ℝ`. Процесс `bernoulliProc` — индикатор координаты `t` на `ℕ → Bool` под
произведением мер Бернулли `bernoulliMeasureNat`; для него все четыре свойства доказаны
(`bernoulliProc_mem`, `bernoulliProc_measurable`, `bernoulliProc_indep`, `bernoulliProc_mean`),
и `success_count_witness_nat` собирает их в непустоту предпосылок теоремы
`success_count_lower_p0`. Свидетель не снимает binder'ы из теорем — они остаются условиями.
`Hagi.Probability.BernoulliWitness` — конечномерный вариант того же свидетеля.
-/

namespace Hagi.Probability

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- Маргинал `i`-й координаты произведения равен `i`-му фактору. -/
theorem map_eval_pi {ι : Type*} {α : ι → Type*} [Fintype ι] [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] (i : ι) :
    (Measure.pi μ).map (fun x : ∀ j, α j => x i) = μ i :=
  (measurePreserving_eval μ i).map_eq

/-- Координаты произведения вероятностных мер независимы. -/
theorem iIndepFun_eval_pi_fin {ι : Type*} {α : ι → Type*} [Fintype ι] [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] [∀ i, IsProbabilityMeasure (μ i)] :
    iIndepFun (fun i : ι => (fun x : ∀ j, α j => x i)) (Measure.pi μ) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (μ := Measure.pi μ)]
  · show Measure.map id (Measure.pi μ) = _
    rw [Measure.map_id]
    exact congrArg (Measure.pi (α := α)) (funext fun i => (map_eval_pi μ i).symm)
  · intro i; exact (measurable_pi_apply i).aemeasurable

/-- Среднее индикатора `true` под `Ber(true, false, p)` равно `p`. -/
theorem bern_bool_mean (p : unitInterval) :
    ∫ b : Bool, (if b then (1 : ℝ) else 0) ∂(bernoulliMeasure true false p) = (p : ℝ) := by
  have hint : ∀ (c : ℝ≥0) (x : Bool), Integrable (fun b : Bool => if b then (1:ℝ) else 0)
      (c • Measure.dirac x) := by
    intro c x
    have : IsFiniteMeasure (c • Measure.dirac (α := Bool) x) := isFiniteMeasureSMulNNReal
    exact Integrable.of_bound AEStronglyMeasurable.of_discrete 1
      (by filter_upwards with b; split <;> norm_num)
  rw [bernoulliMeasure_def, integral_add_measure (hint _ _) (hint _ _)]
  have h1 : ∫ x : Bool, (if x then (1:ℝ) else 0) ∂(unitInterval.toNNReal p • Measure.dirac true)
      = (p : ℝ) := by simp [NNReal.smul_def]
  have h0 : ∫ x : Bool, (if x then (1:ℝ) else 0)
      ∂(unitInterval.toNNReal (unitInterval.symm p) • Measure.dirac false) = 0 := by simp
  rw [h1, h0, add_zero]

open Classical in
/-- Intersection of coordinate preimages = cylinder with `univ` outside the Finset. -/
theorem iInter_eval_preimage_eq_cylinder {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (S : Finset ι) (sets : ∀ i, Set (X i)) :
    (⋂ i ∈ S, (fun x : ∀ j, X j => x i) ⁻¹' sets i)
      = (S : Set ι).pi (fun i => if i ∈ S then sets i else Set.univ) := by
  ext x
  simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_pi]
  constructor
  · intro h i hi
    by_cases hS : i ∈ S
    · simpa [hS] using h i hS
    · exact absurd hi (by simpa using hS)
  · intro h i hi
    have := h i (Finset.mem_coe.mpr hi)
    simpa [Finset.mem_coe.mp hi] using this

/-- Marginal of one coordinate: `infinitePi (eval i ⁻¹' A) = μ i A`. -/
theorem infinitePi_eval_preimage {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (i : ι) {A : Set (X i)}
    (hA : MeasurableSet A) :
    Measure.infinitePi μ ((fun x : ∀ j, X j => x i) ⁻¹' A) = μ i A := by
  rw [← Measure.infinitePi_map_eval μ i, Measure.map_apply (measurable_pi_apply i) hA]

/-- Coordinates of an infinite product of probability measures are independent - on ANY index
type (Mathlib proves the finite case only). -/
theorem iIndepFun_eval_infinitePi {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] :
    iIndepFun (fun i : ι => (fun x : ∀ j, X j => x i)) (Measure.infinitePi μ) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  rw [iInter_eval_preimage_eq_cylinder, Measure.infinitePi_pi]
  · refine Finset.prod_congr rfl fun i hi => ?_
    simp only [hi, ↓reduceIte]
    exact (infinitePi_eval_preimage μ i (hsets i hi)).symm
  · intro i hi
    simpa [hi] using hsets i hi

open Classical in
/-- The i.i.d. Bernoulli process on ℕ → Bool: the indicator of coordinate t. -/
noncomputable def bernoulliProc (t : ℕ) : (ℕ → Bool) → ℝ :=
  fun ω => if ω t then (1 : ℝ) else 0
/-- The Bernoulli product measure on ℕ → Bool with success probability p. -/
noncomputable def bernoulliMeasureNat (p : unitInterval) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ => bernoulliMeasure true false p
theorem bernoulliProc_mem (t : ℕ) (ω : ℕ → Bool) : bernoulliProc t ω ∈ Set.Icc (0 : ℝ) 1 := by
  unfold bernoulliProc; split <;> norm_num
theorem bernoulliProc_measurable (t : ℕ) : Measurable (bernoulliProc t) :=
  (Measurable.of_discrete : Measurable (fun b : Bool => if b then (1 : ℝ) else 0)).comp
    (measurable_pi_apply t)
/-- The process is i.i.d.: the indicators of the coordinates are independent. -/
theorem bernoulliProc_indep (p : unitInterval) :
    iIndepFun bernoulliProc (bernoulliMeasureNat p) :=
  (iIndepFun_eval_infinitePi _).comp (fun _ => fun b : Bool => if b then (1 : ℝ) else 0)
    (fun _ => Measurable.of_discrete)
/-- The mean of the process is p at every t. -/
theorem bernoulliProc_mean (p : unitInterval) (t : ℕ) :
    ∫ ω, bernoulliProc t ω ∂(bernoulliMeasureNat p) = (p : ℝ) := by
  unfold bernoulliProc
  have key : ∫ ω, (if ω t then (1 : ℝ) else 0) ∂(bernoulliMeasureNat p)
      = ∫ b, (if b then (1:ℝ) else 0) ∂((bernoulliMeasureNat p).map (fun ω => ω t)) := by
    refine (integral_map (μ := bernoulliMeasureNat p)
      (φ := fun ω : ℕ → Bool => ω t) (f := fun b : Bool => if b then (1:ℝ) else 0)
      (measurable_pi_apply t).aemeasurable ?_).symm
    exact AEStronglyMeasurable.of_discrete
  show _ = (p : ℝ)
  have hm : ((bernoulliMeasureNat p).map (fun ω => ω t)) = bernoulliMeasure true false p := by
    unfold bernoulliMeasureNat
    exact Measure.infinitePi_map_eval _ t
  rw [key, hm, bern_bool_mean]

/-- The witness on ℕ: for any p0 ≤ p the four probabilistic premises of
`success_count_lower_p0` hold for one concrete i.i.d. process - no finite cube, no constant tail. -/
theorem success_count_witness_nat (p : unitInterval) (p0 : ℝ) (hp0 : p0 ≤ (p : ℝ)) :
    ∃ Sc : ℕ → (ℕ → Bool) → ℝ,
      (∀ t, Measurable (Sc t)) ∧ (∀ t ω, Sc t ω ∈ Set.Icc 0 1) ∧
      iIndepFun Sc (bernoulliMeasureNat p) ∧
      ∀ t, p0 ≤ ∫ ω, Sc t ω ∂(bernoulliMeasureNat p) := by
  refine ⟨bernoulliProc, bernoulliProc_measurable, bernoulliProc_mem, bernoulliProc_indep p, ?_⟩
  intro t
  rw [bernoulliProc_mean p t]; exact hp0
end Hagi.Probability

