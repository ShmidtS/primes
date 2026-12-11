/-
Copyright (c) 2026 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/
import Hagi.Probability.LinkedFlip
import Hagi.Probability.PMFBridge
import Hagi.Probability.Freedman
import Hagi.Probability.FreedmanMarkov
import Hagi.Probability.FreedmanHistory

/-!
Конечное категориальное байесовское обусловливание и решения «ноль-один» для
последовательностей. Носитель латентной переменной конечен, но наблюдение не обязано
принадлежать конечному носителю. Положительное свидетельство — явная посылка.
-/

set_option relaxedAutoImplicit false

namespace Hagi.Probability.FiniteBayes

open scoped BigOperators ENNReal

open Hagi.Probability.LinkedFlip

/-- Совместное свидетельство в одном заданном наблюдении. -/
noncomputable def observationEvidence {X Y : Type} [Fintype X]
    (p₀ : PMF X) (K : X → PMF Y) (y : Y) : ENNReal :=
  (p₀.bind K) y

theorem observationEvidence_eq_sum {X Y : Type} [Fintype X]
    (p₀ : PMF X) (K : X → PMF Y) (y : Y) :
    observationEvidence p₀ K y = ∑ x, p₀ x * K x y := by
  simp only [observationEvidence, PMF.bind_apply, tsum_fintype]

/-- Положительное свидетельство даёт свидетеля носителя латентной переменной, в том
числе когда некоторые другие латентные состояния имеют нулевую апостериорную массу. -/
theorem observationEvidence_pos_nonempty {X Y : Type} [Fintype X]
    (p₀ : PMF X) (K : X → PMF Y) (y : Y)
    (hobs : 0 < observationEvidence p₀ K y) : Nonempty X := by
  have hy : y ∈ (p₀.bind K).support := by
    apply (PMF.apply_pos_iff (p₀.bind K) y).mp
    simpa only [observationEvidence] using hobs
  obtain ⟨x, _, _⟩ := (PMF.mem_support_bind_iff p₀ K y).mp hy
  exact ⟨x⟩

/-- Точная нормированная апостериорная мера; при нулевом свидетельстве запасного варианта нет. -/
noncomputable def posterior {X Y : Type} [Fintype X]
    (p₀ : PMF X) (K : X → PMF Y) (y : Y)
    (hobs : 0 < observationEvidence p₀ K y) : PMF X := by
  classical
  refine PMF.ofFintype
    (fun x => p₀ x * K x y / observationEvidence p₀ K y) ?_
  simp only [ENNReal.div_eq_inv_mul]
  rw [← Finset.mul_sum, ← observationEvidence_eq_sum, mul_comm]
  exact ENNReal.mul_inv_cancel (ne_of_gt hobs) ((p₀.bind K).apply_ne_top y)

@[simp] theorem posterior_apply {X Y : Type} [Fintype X]
    (p₀ : PMF X) (K : X → PMF Y) (y : Y)
    (hobs : 0 < observationEvidence p₀ K y) (x : X) :
    posterior p₀ K y hobs x =
      p₀ x * K x y / observationEvidence p₀ K y := by
  rfl

/-- Нормированная апостериорная мера зависит только от модели, а не от
выбранных доказательств положительности свидетельства. -/
theorem posterior_congr_of_model_eq {X Y : Type} [Fintype X]
    (m₀ m₁ : PMF X × (X → PMF Y)) (obs : Y)
    (h₀ : 0 < observationEvidence m₀.1 m₀.2 obs)
    (h₁ : 0 < observationEvidence m₁.1 m₁.2 obs) (h : m₀ = m₁) :
    posterior m₀.1 m₀.2 obs h₀ = posterior m₁.1 m₁.2 obs h₁ := by
  subst m₁
  rfl

/-- Вещественные апостериорные массы суммируются в единицу на непустом конечном носителе. -/
theorem posterior_sum_toReal {X Y : Type} [Fintype X]
    (p₀ : PMF X) (K : X → PMF Y) (y : Y)
    (hobs : 0 < observationEvidence p₀ K y) :
    ∑ x, (posterior p₀ K y hobs x).toReal = 1 := by
  let _ : Nonempty X := observationEvidence_pos_nonempty p₀ K y hobs
  exact Hagi.Probability.fromPMF_sum (posterior p₀ K y hobs)

/-- Апостериорная мера при связанном шуме, где все события равных масок объединены
в индуцированном законе масок, а не трактуются как независимые события координат. -/
theorem linkedPosterior_apply {I : Type} [Fintype I] [DecidableEq I]
    (neighbors : I → Finset I) (ν : PMF (Option I)) (p₀ : PMF (Plane I))
    (y : Plane I)
    (hobs : 0 < observationEvidence p₀ (linkedChannel neighbors ν) y)
    (x : Plane I) :
    posterior p₀ (linkedChannel neighbors ν) y hobs x =
      p₀ x * (ν.map (eventMask neighbors)) (flip x y) /
        observationEvidence p₀ (linkedChannel neighbors ν) y := by
  have hmask : linkedChannel neighbors ν x y =
      (ν.map (eventMask neighbors)) (flip x y) := by
    rw [linkedChannel_apply]
    congr 1
  rw [posterior_apply, hmask]

/-- Ожидаемый loss за ошибку в любой части реконструкции. -/
noncomputable def zeroOneLoss {X : Type} [Fintype X]
    (q : PMF X) (d : X) : ℝ := by
  classical
  exact ∑ x, (q x).toReal * if x = d then 0 else 1

/-- Точный апостериорный риск для loss «ноль-один» по всей латентной переменной. -/
theorem zeroOneLoss_eq_one_sub {X : Type} [Fintype X] [Nonempty X]
    (q : PMF X) (d : X) : zeroOneLoss q d = 1 - (q d).toReal := by
  classical
  have hsplit : (∑ x, (q x).toReal * if x = d then 0 else 1) =
      (∑ x, (q x).toReal) - ∑ x, if x = d then (q d).toReal else 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x = d <;> simp [hx]
  rw [zeroOneLoss, hsplit, Hagi.Probability.fromPMF_sum]
  simp

/-- Один классический максимизатор апостериорной меры по всему конечному носителю. -/
noncomputable def mode {X Y : Type} [Fintype X]
    (p₀ : PMF X) (K : X → PMF Y) (y : Y)
    (hobs : 0 < observationEvidence p₀ K y) : X :=
  let _ : Nonempty X := observationEvidence_pos_nonempty p₀ K y hobs
  Classical.choose (Finite.exists_max (posterior p₀ K y hobs))

theorem mode_posterior_le {X Y : Type} [Fintype X]
    (p₀ : PMF X) (K : X → PMF Y) (y : Y)
    (hobs : 0 < observationEvidence p₀ K y) (x : X) :
    posterior p₀ K y hobs x ≤ posterior p₀ K y hobs (mode p₀ K y hobs) := by
  let _ : Nonempty X := observationEvidence_pos_nonempty p₀ K y hobs
  exact Classical.choose_spec
    (Finite.exists_max (posterior p₀ K y hobs)) x

/-- Мода апостериорной меры минимизирует риск «ноль-один» для всей последовательности
на полном конечном семействе; эта цель отлична от риска по координатному расстоянию Хэмминга. -/
theorem mode_zeroOneLoss_le {X Y : Type} [Fintype X]
    (p₀ : PMF X) (K : X → PMF Y) (y : Y)
    (hobs : 0 < observationEvidence p₀ K y) (d : X) :
    zeroOneLoss (posterior p₀ K y hobs) (mode p₀ K y hobs) ≤
      zeroOneLoss (posterior p₀ K y hobs) d := by
  let _ : Nonempty X := observationEvidence_pos_nonempty p₀ K y hobs
  rw [zeroOneLoss_eq_one_sub, zeroOneLoss_eq_one_sub]
  apply sub_le_sub_left _ 1
  exact ENNReal.toReal_mono
    ((posterior p₀ K y hobs).apply_ne_top (mode p₀ K y hobs))
    (mode_posterior_le p₀ K y hobs d)

/-- Оптимум для заданной апостериорной меры не рискованнее, чем возврат самого наблюдения;
никаких утверждений о строгом или эмпирическом улучшении не делается. -/
theorem mode_zeroOneLoss_le_observation {X : Type} [Fintype X]
    (p₀ : PMF X) (K : X → PMF X) (y : X)
    (hobs : 0 < observationEvidence p₀ K y) :
    zeroOneLoss (posterior p₀ K y hobs) (mode p₀ K y hobs) ≤
      zeroOneLoss (posterior p₀ K y hobs) y :=
  mode_zeroOneLoss_le p₀ K y hobs y

end Hagi.Probability.FiniteBayes

/-!
Точные покоординатные решения для конечных булевых апостериорных законов. Целевая
функция — ожидаемое число изменённых бит, она отлична от loss «ноль-один» для всей
плоскости. Перебор и эффективность времени выполнения не утверждаются.
-/

set_option relaxedAutoImplicit false

namespace Hagi.Probability.FiniteHamming

open scoped BigOperators ENNReal
open Hagi.Probability.LinkedFlip
open Hagi.Probability.FiniteBayes

/-- Закон одной булевой координаты при заданном законе плоскости. -/
noncomputable def coordinateLaw {I : Type*} (q : PMF (Plane I)) (i : I) : PMF Bool :=
  q.map (fun x => x i)

/-- Один обычный максимум апостериорной массы на булевой координате. -/
noncomputable def coordinateMode {I : Type*} (q : PMF (Plane I)) (i : I) : Bool :=
  Classical.choose (Finite.exists_max (coordinateLaw q i))

/-- Декодер по апостериорным маргиналам координат. -/
noncomputable def coordinateDecoder {I : Type*} (q : PMF (Plane I)) : Plane I :=
  fun i => coordinateMode q i

/-- Ожидаемое число изменённых координат при заданном законе плоскости. -/
noncomputable def hammingRisk {I : Type*} [Fintype I] [DecidableEq I]
    (q : PMF (Plane I)) (d : Plane I) : ℝ := by
  classical
  exact pmfMean q (fun x => (changedCount x d : ℝ))

/-- Число изменений — конечная сумма несовпадений булевых координат. -/
theorem changedCount_eq_sum {I : Type*} [Fintype I]
    (x d : Plane I) :
    (changedCount x d : ℝ) = ∑ i, if x i = d i then 0 else 1 := by
  classical
  simp only [changedCount, Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x i = d i <;> simp [h, bne_iff_ne]

/-- Точное доминирование маргинальной массы для выбранной моды координаты. -/
theorem coordinateLaw_le_coordinateMode {I : Type*} (q : PMF (Plane I)) (i : I)
    (b : Bool) :
    coordinateLaw q i b ≤ coordinateLaw q i (coordinateMode q i) := by
  exact Classical.choose_spec (Finite.exists_max (coordinateLaw q i)) b

/-- Координатный риск в точности равен соответствующему loss «ноль-один» на Bool. -/
theorem coordinateLoss_eq_pmfMean {I : Type*} [Fintype I] [DecidableEq I]
    (q : PMF (Plane I)) (i : I) (b : Bool) :
    zeroOneLoss (coordinateLaw q i) b =
      pmfMean q (fun x => if x i = b then 0 else 1) := by
  have hzero : zeroOneLoss (coordinateLaw q i) b =
      pmfMean (coordinateLaw q i) (fun c => if c = b then 0 else 1) := by
    simp only [zeroOneLoss, pmfMean]
    apply Finset.sum_congr rfl
    intro c _
    split_ifs <;> rfl
  rw [hzero, coordinateLaw, pmfMean_map]

/-- Ожидаемое число изменённых бит раскладывается в покоординатный риск «ноль-один».
Никакой независимости или факторизации закона плоскости не предполагается. -/
theorem hammingRisk_eq_sum_coordinateLoss {I : Type*} [Fintype I]
    [DecidableEq I] (q : PMF (Plane I)) (d : Plane I) :
    hammingRisk q d = ∑ i, zeroOneLoss (coordinateLaw q i) (d i) := by
  classical
  unfold hammingRisk
  simp_rw [changedCount_eq_sum]
  rw [pmfMean_finset_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (coordinateLoss_eq_pmfMean q i (d i)).symm

/-- Выбранная координата минимизирует булев loss «ноль-один». -/
theorem coordinateMode_zeroOneLoss_le {I : Type*} (q : PMF (Plane I)) (i : I)
    (b : Bool) :
    zeroOneLoss (coordinateLaw q i) (coordinateMode q i) ≤
      zeroOneLoss (coordinateLaw q i) b := by
  rw [zeroOneLoss_eq_one_sub, zeroOneLoss_eq_one_sub]
  apply sub_le_sub_left _ 1
  exact ENNReal.toReal_mono
    ((coordinateLaw q i).apply_ne_top (coordinateMode q i))
    (coordinateLaw_le_coordinateMode q i b)

/-- Покоординатное декодирование по апостериорным маргиналам минимизирует ожидаемое число
изменённых бит на всём конечном носителе плоскости; это не MAP-оптимальность последовательности. -/
theorem hammingRisk_coordinateDecoder_le {I : Type*} [Fintype I]
    [DecidableEq I] (q : PMF (Plane I)) (d : Plane I) :
    hammingRisk q (coordinateDecoder q) ≤ hammingRisk q d := by
  rw [hammingRisk_eq_sum_coordinateLoss, hammingRisk_eq_sum_coordinateLoss]
  apply Finset.sum_le_sum
  intro i _
  exact coordinateMode_zeroOneLoss_le q i (d i)

/-- Тот же точный оптимум риска применим к любой конечной апостериорной мере. -/
theorem posterior_coordinateDecoder_le {I Y : Type} [Fintype I]
    [DecidableEq I] (p₀ : PMF (Plane I)) (K : Plane I → PMF Y) (y : Y)
    (hobs : 0 < observationEvidence p₀ K y) (d : Plane I) :
    hammingRisk (posterior p₀ K y hobs) (coordinateDecoder (posterior p₀ K y hobs)) ≤
      hammingRisk (posterior p₀ K y hobs) d := by
  exact hammingRisk_coordinateDecoder_le (posterior p₀ K y hobs) d

/-- При наблюдении на том же носителе возврат наблюдаемой плоскости — лишь нестрогая
базовая линия для оптимума маргинализованного риска Хэмминга. -/
theorem posterior_coordinateDecoder_le_observation {I : Type} [Fintype I]
    [DecidableEq I] (p₀ : PMF (Plane I)) (K : Plane I → PMF (Plane I))
    (y : Plane I) (hobs : 0 < observationEvidence p₀ K y) :
    hammingRisk (posterior p₀ K y hobs) (coordinateDecoder (posterior p₀ K y hobs)) ≤
      hammingRisk (posterior p₀ K y hobs) y := by
  exact posterior_coordinateDecoder_le p₀ K y hobs y

end Hagi.Probability.FiniteHamming
