import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Distributions.Bernoulli

/-!
# PiIndependence — координаты произведения независимы; среднее индикатора Бернулли

В `Mathlib` независимость координат произведения есть только как промежуточный шаг
доказательства (`iIndepFun_iff_map_fun_eq_pi_map`), отдельной теоремы нет. Здесь она
выписана явно: `iIndepFun_eval_pi_fin` — координаты `eval i` на `Measure.pi μ`
независимы (`Fintype ι`, факторы — вероятностные меры). Доказательство — критерий
`iIndepFun_iff_map_fun_eq_pi_map`: `map (fun ω i => ω i) μ = μ` и маргинал `i`-й
координаты равен `μ i` (`measurePreserving_eval`).

`bern_bool_mean` — среднее индикатора `true` под `Ber(true, false, p)` равно `p`.

Зачем: вероятностные предпосылки `h_emp_01 / h_emp_meas / h_emp_p / h_emp_indep`
(`ConditionalSuccess`, `GrowthBridge`, `MasterHAGI`) — условия на произвольный
процесс `S : ℕ → Ω → ℝ`; для конкретного процесса они снимаются, и эти две теоремы —
фундамент такого свидетеля. Оговорка: на бесконечном индексе в этой версии `Mathlib`
`Measure.pi` не определена (требует `Fintype ι`), расширения Колмогорова нет —
свидетелий строится на конечном кубе `Fin n → Bool`.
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

end Hagi.Probability
