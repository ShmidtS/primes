import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Bernoulli

/-!
# PiIndependence — координаты произведения вероятностных мер независимы

`iIndepFun_eval_infinitePi`: координаты `eval i` под `Measure.infinitePi μ` независимы на
ЛЮБОМ типе индекса, в том числе счётном (`ℕ`). В `Mathlib` прямой теоремы нет (только
обращение — `iIndepFun_iff_map_fun_eq_pi_map` при `Fintype`). Доказательство: критерий
`iIndepFun_iff_measure_inter_preimage_eq_mul` + формула цилиндра `infinitePi_pi`;
маргинал координаты — `infinitePi_map_eval` (`infinitePi_eval_preimage`).

Для конечного индекса — `iIndepFun_eval_pi_fin`, `map_eval_pi`. `bern_bool_mean` — среднее
индикатора `true` под `Ber(true, false, p)` равно `p`.

Зачем: вероятностные предпосылки `h_emp_01 / h_emp_meas / h_emp_p / h_emp_indep`
(`ConditionalSuccess`, `GrowthBridge`, `MasterHAGI`) — условия на произвольный процесс
`S : ℕ → Ω → ℝ`. Со `infinitePi` i.i.d.-свидетель строится прямо на `ℕ → Bool`, без
конечного куба. Замечание для `BernoulliWitness`: там процесс живёт на `Fin n → Bool` и
вырожден после `n` — это ограничение того свидетеля, а не Mathlib.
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

end Hagi.Probability
