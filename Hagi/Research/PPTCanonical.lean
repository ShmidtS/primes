/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Research.PPT
import Hagi.Probability.PMFBridge

/-!
Карантин (происхождение): архивный исследовательский код, вне сборки по
умолчанию; не живой код.
# Канонический конечный носитель для `discovery_prob_stationary`

Для заданного конечного вероятностного вектора сэмплирование тождества
измеряется его массами на одноэлементных множествах. Два эмпирических входа
общей теоремы тем самым становятся доказанными фактами на этом построенном
носителе. Это ничего не говорит о том, как инициализируется рабочая цепь PPT
или как она перемешивается.
-/

namespace Hagi.Discovery

open Finset Real MeasureTheory

/-- Для конечного нормированного закона тождественный сэмплер по
соответствующей PMF имеет ровно указанную вероятность хорошего множества.
Доказательство выводит посылки общей теоремы о слое и о распределении, а не
постулирует их. -/
theorem discovery_prob_stationary_identity
    {Seq : Type} [Fintype Seq] [Nonempty Seq]
    [MeasurableSpace Seq] [MeasurableSingletonClass Seq]
    (V : Seq → ℝ) (gamma : ℝ) (pi : Seq → ℝ)
    (hnn : ∀ x, 0 ≤ pi x) (hsum : ∑ x, pi x = 1) :
    (Hagi.Probability.toPMF pi hnn hsum).toMeasure.real
        {ω | gamma ≤ V (id ω)}
      = ∑ x ∈ goodSet V gamma, pi x := by
  classical
  have hfiber : ∀ x : Seq, MeasurableSet {ω : Seq | id ω = x} := by
    intro x
    simpa only [id_eq, Set.ofPred_eq_eq_singleton] using
      measurableSet_singleton x
  have hdist : ∀ x : Seq,
      (Hagi.Probability.toPMF pi hnn hsum).toMeasure.real
        {ω : Seq | id ω = x} = pi x := by
    intro x
    have hset : {ω : Seq | id ω = x} = {x} := by
      ext ω
      simp only [Set.mem_ofPred_eq, id_eq, Set.mem_singleton_iff]
    rw [hset, MeasureTheory.Measure.real,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      Hagi.Probability.toPMF_apply]
    exact ENNReal.toReal_ofReal (hnn x)
  exact discovery_prob_stationary
    (Hagi.Probability.toPMF pi hnn hsum).toMeasure
    V gamma pi id hfiber hdist

end Hagi.Discovery
