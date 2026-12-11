/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Probability.Freedman
import Hagi.Unified.AnytimeMartingale

/-!
# Мост между конечными PMF и MeasureTheory

Библиотека говорила на двух несвязанных вероятностных
языках. Башня 1: конечные суммы — механизм `pmfMean`
(`Hagi.Probability.FreedmanTwoSided`, концентрация в стиле
Фридмана/Азумы на конечных PMF-законах). Башня 2: теория меры —
`Mathlib.Supermartingale`, неравенства Вилля и бюджеты
e-процессов (`Hagi.Unified.AnytimeMartingale`,
`Hagi.Contracts.VilleMonitor`). Этот модуль — односторонний клей
между ними.

Замечание о слоях: модуль лежит в `Hagi/Unified` (слой 6, слой
слияния), потому что мост потребляет механизм Вилля из
`Hagi.Unified.AnytimeMartingale`; `Hagi/Probability` (слой 2)
не может импортировать вверх.

Содержание (в порядке моста):

* `Hagi.Probability.pmfMean_eq_integral` — клей вложения:
  `pmfMean` (конечная взвешенная сумма) — это в точности интеграл
  Бохнера по канонической мере `PMF.toMeasure`
  (через `PMF.integral_eq_sum`).
* `Hagi.Probability.integrable_toMeasure_of_fintype` — всякая
  вещественная функция на конечном типе интегрируема по мере PMF
  (ограниченность конечной суммой).
* `Hagi.Unified.supermartingale_of_pmfMean_nonincreasing` —
  процесс с `pmfMean`-монотонными условными математическими ожиданиями
  (выраженными как суммы индикаторов по измеримым множествам, словарём
  башни 1) после вложения является `Mathlib.Supermartingale`.
* `Hagi.Unified.pmfMean_anytime_false_alarm` — потребляемый
  мост: anytime-оценка Вилля ложной тревоги из башни 2
  (`ville_anytime_false_alarm`), применённая к чистому `pmfMean`-процессу
  башни 1. Факты концентрации, доказанные через `pmfMean`,
  приобретают anytime-валидную форму через этот гейт.

Ограничения: только конечные меры (`PMF` над `Fintype`);
нет плотностей, нет непрерывного времени, нет API условных ожиданий
уровня `condExp` на стороне башни 1.
-/

open MeasureTheory PMF ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Hagi.Probability

section Glue

variable {α : Type*} [Fintype α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

/-- Связующий клей моста: ожидание `pmfMean` в виде конечной суммы из
башни 1 — это интеграл по канонической мере `PMF.toMeasure` из
башни 2. Специализированный перенос `PMF.integral_eq_sum`. -/
theorem pmfMean_eq_integral (p : PMF α) (f : α → ℝ) :
    pmfMean p f = ∫ a, f a ∂(p.toMeasure) := by
  simp only [pmfMean, PMF.integral_eq_sum, smul_eq_mul]

omit [MeasurableSingletonClass α] in
/-- Всякая вещественная функция на конечном типе интегрируема по
мере PMF: `‖f‖₊` мажорируется конечной суммой
`∑ b, ‖f b‖₊ < ⊤`, а мера является вероятностной. -/
theorem integrable_toMeasure_of_fintype (p : PMF α) (f : α → ℝ)
    (hf : Measurable f) : Integrable f p.toMeasure := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  have hle : ∀ᵐ a ∂p.toMeasure, ‖f a‖₊ ≤ (∑ b, (‖f b‖₊ : ℝ≥0∞)) :=
    ae_of_all _ fun a =>
      Finset.single_le_sum_of_canonicallyOrdered
        (f := fun b => ((‖f b‖₊ : ℝ≥0) : ℝ≥0∞)) (Finset.mem_univ a)
  have h1 : ∫⁻ a, ‖f a‖₊ ∂p.toMeasure
      ≤ (∑ b, (‖f b‖₊ : ℝ≥0∞)) * p.toMeasure Set.univ :=
    calc ∫⁻ a, ‖f a‖₊ ∂p.toMeasure
        ≤ ∫⁻ a, (∑ b, (‖f b‖₊ : ℝ≥0∞)) ∂p.toMeasure := lintegral_mono_ae hle
      _ = (∑ b, (‖f b‖₊ : ℝ≥0∞)) * p.toMeasure Set.univ :=
          lintegral_const _
  refine lt_of_le_of_lt h1 ?_
  rw [measure_univ, mul_one]
  simp

end Glue

end Hagi.Probability

namespace Hagi.Unified

/-! ## Процессы башни 1 как супермартингалы башни 2 -/

variable {Ω : Type*} {m0 : MeasurableSpace Ω} [Fintype Ω]
  [MeasurableSingletonClass Ω] {𝒢 : Filtration ℕ m0} {f : ℕ → Ω → ℝ}

/-- Сам мост: процесс, чьи *условные ожидания монотонны по
pmfMean* — в стиле башни 1, выраженные как суммы индикаторов по
измеримым множествам, без `condExp`, — является `Supermartingale`
по Mathlib после вложения `p.toMeasure`. Согласованность с
фильтрацией даёт интегрируемость на конечном типе. -/
theorem supermartingale_of_pmfMean_nonincreasing (p : PMF Ω)
    (hadp : StronglyAdapted 𝒢 f)
    (hmono : ∀ i (s : Set Ω), MeasurableSet[𝒢 i] s →
      Hagi.Probability.pmfMean p (fun ω => s.indicator (f (i + 1)) ω) ≤
      Hagi.Probability.pmfMean p (fun ω => s.indicator (f i) ω)) :
    Supermartingale f 𝒢 p.toMeasure := by
  refine supermartingale_of_setIntegral_succ_le hadp ?_ ?_
  · intro i
    exact Hagi.Probability.integrable_toMeasure_of_fintype p (f i)
      ((hadp i).mono (𝒢.le i)).measurable
  · intro i s hs
    have hs0 : @MeasurableSet Ω m0 s := (𝒢.le' i) s hs
    have hA : ∫ ω in s, f (i + 1) ω ∂(p.toMeasure)
        = ∫ ω, s.indicator (f (i + 1)) ω ∂(p.toMeasure) :=
      (integral_indicator hs0).symm
    have hB : ∫ ω in s, f i ω ∂(p.toMeasure)
        = ∫ ω, s.indicator (f i) ω ∂(p.toMeasure) :=
      (integral_indicator hs0).symm
    have hC : ∫ ω, s.indicator (f (i + 1)) ω ∂(p.toMeasure)
        = Hagi.Probability.pmfMean p (fun ω => s.indicator (f (i + 1)) ω) := by
      rw [Hagi.Probability.pmfMean_eq_integral]
    have hD : ∫ ω, s.indicator (f i) ω ∂(p.toMeasure)
        = Hagi.Probability.pmfMean p (fun ω => s.indicator (f i) ω) := by
      rw [Hagi.Probability.pmfMean_eq_integral]
    rw [hA, hB, hC, hD]
    exact hmono i s hs

/-- Потребляемый мост: вневременная оценка ложной тревоги Вилля (башня 2,
`ville_anytime_false_alarm`), инстанцированная для процесса `pmfMean`
башни 1. Каждая посылка — утверждение о `pmfMean`: неотрицательность,
монотонность по индикаторному условному ожиданию и бюджет
`pmfMean p (f 0) ≤ 1`; заключение оценивает вероятность пересечения для
вложенной меры. e-Процесс, доказанный через `pmfMean`, получает гарантию
ложной тревоги, верную в любой момент времени. -/
theorem pmfMean_anytime_false_alarm (p : PMF Ω) {δ : ℝ} (hδ : 0 < δ)
    (hadp : StronglyAdapted 𝒢 f) (hnn : ∀ i, 0 ≤ f i)
    (hmono : ∀ i (s : Set Ω), MeasurableSet[𝒢 i] s →
      Hagi.Probability.pmfMean p (fun ω => s.indicator (f (i + 1)) ω) ≤
      Hagi.Probability.pmfMean p (fun ω => s.indicator (f i) ω))
    (h0 : Hagi.Probability.pmfMean p (f 0) ≤ 1) (n : ℕ) :
    p.toMeasure.real {ω | ∃ t ∈ Finset.range (n + 1), δ⁻¹ ≤ f t ω} ≤ δ :=
  Hagi.Unified.ville_anytime_false_alarm
    (supermartingale_of_pmfMean_nonincreasing p hadp hmono)
    hnn (by rw [← Hagi.Probability.pmfMean_eq_integral p (f 0)]; exact h0) n hδ

end Hagi.Unified
