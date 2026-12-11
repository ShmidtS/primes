/-
Copyright (c) 2025 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/
import Hagi.Math.Foundations.StageCalculus
import Hagi.Math.Foundations.Potential
import Hagi.Math.Foundations.Telescope
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import Hagi.Learning.TrainingTransition
import Hagi.System.GrowthState

/-!
# GrowthState: пересчёт effects и привязка capability

Два ограничения операций `grow`/`merge`/`joint`/`compress`, сформулированных
как теоремы:

* **Устаревшие effects.** Операции пишут каналы уровня состояния по
  измеренной записи `S.effects`, но саму запись переносят неизменной.
  Между поколениями ничто не заставляет effects состояния после цикла
  быть новым измерением (`stale_effects_gap_witness`).
* **Привязка capability.** Канал `cap` главного инварианта — это
  абстрактная последовательность `ℕ → ℝ`; без `cap t = (St t).capability`
  теорема роста не сертифицирует рост capability состояния. Эта посылка —
  `CapabilityTie`; она выполняется для свежих операций
  (`capability_telescope_fresh`).

Свежие операции `growR`, `mergeR`, `jointR`, `compressR` выполняют те же
сертифицированные обновления каналов, что `grow`/`merge`/`joint`/`compress`,
но устанавливают переданную вызывающим заново измеренную запись `e'`
в поле `effects` состояния после операции. Переоценка абстрактна (её
поставляет вызывающий); если она возвращает ту же запись, свежие операции
совпадают со старыми (`growR_eq_grow`, `cycleR_eq_cycle`).

-/

open Finset Real InnerProductSpace

namespace Hagi.System

noncomputable section Recompute

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-! ### Пределы как теоремы -/

/-- Операции `grow`/`merge`/`joint`/`compress` переносят запись effects
через полное поколение неизменной: после `compress (joint (merge (grow S)))`
`effects` состояния — по-прежнему запись измерений до цикла. -/
theorem effects_carry_stale_cycle (S : GrowthState X) :
    (compress (joint (merge (grow S)))).effects = S.effects := by rfl

/-- Учёт capability одного составного поколения: capability растёт
ровно на измеренный `growGain`. -/
theorem capability_cycle_exact (S : GrowthState X) :
    (compress (joint (merge (grow S)))).capability
      = S.capability + S.effects.growGain := by rfl

/-- Стадийные константы носителя свидетеля: вырожденное окно нулевой
стоимости (η = 0, κ = 0, s = 0). -/
noncomputable def witParams : StageParams where
  eta := 0
  L := 1
  kappa := 0
  s := 0

/-- Effects свидетеля: энергия 10 → 9 на grow, постоянна на
merge/joint/compress, при growGain = 1. -/
noncomputable def witEffects : StageEffects where
  growGain := 1
  growCost := 0
  growRisk := 0
  growEnergy := 9
  mergeEnergy := 9
  mergeRisk := 0
  mergeCost := 0
  jointEnergy := 9
  jointRisk := 0
  jointCost := 0
  quantErr := 0
  compressEnergy := 9
  compressRisk := 0
  compressCost := 0

/-- Состояние свидетеля: все стадийные цепочки выполняются в поколении 1
(10 → 9 → 9 → 9 → 9 с приростом 1), но перенесённая запись ломает
посылку поколения 2 `9 ≤ 9 − 1`. -/
noncomputable def witState : GrowthState (EuclideanSpace ℝ (Fin 1)) where
  weightDim := 1
  weights := fun _ => 0
  params := 0
  experts := 0
  energy := 10
  protectedRisk := 0
  budget := 1
  gap := 0
  dataField := 0
  capability := 0
  verifier := 0
  runtimeError := 0
  stepDir := 0
  grad := 0
  sp := witParams
  effects := witEffects

/-- **Разрыв устаревших effects**: существует состояние, у которого все
посылки сертификации поколения 1 выполняются (знак разрыва плюс четыре
стадийные цепочки h_emp_ в вырожденном окне нулевой стоимости), но в
состоянии после цикла посылка h_emp_grow поколения 2 не выполняется.
Свежесть effects между поколениями из этих операций не выводится; её
нужно перемерять (операции `*R` ниже). -/
theorem stale_effects_gap_witness :
    ∃ S : GrowthState (EuclideanSpace ℝ (Fin 1)),
      (0 ≤ S.gap
        ∧ S.effects.growEnergy ≤ S.energy - S.effects.growGain
        ∧ S.effects.mergeEnergy ≤ S.effects.growEnergy - S.gap
        ∧ S.effects.jointEnergy ≤ S.effects.mergeEnergy)
      ∧ ¬ (S.effects.growEnergy
            ≤ (compress (joint (merge (grow S)))).energy
              - (compress (joint (merge (grow S)))).effects.growGain) := by
  refine ⟨witState, ⟨?_, ?_⟩⟩
  · norm_num [witState, witEffects, witParams]
  · intro h
    simp only [grow, merge, joint, compress, witState, witEffects, witParams] at h
    linarith

/-! ### Свежие операции (пересчитанные effects) -/

/-- **growR**: сертифицированный переход grow с заново измеренной
записью effects. Обновления каналов в точности как у `grow` (измеренные
в состоянии до операции `S`); поле `effects` состояния после операции —
переданная вызывающим переоценка `e'`. -/
def growR (S : GrowthState X) (e' : StageEffects) : GrowthState X where
  weightDim := S.weightDim
  weights := S.weights
  params := S.params
  experts := S.experts + 1
  energy := S.effects.growEnergy
  protectedRisk := S.protectedRisk + S.effects.growRisk
  budget := S.budget - S.effects.growCost
  gap := S.gap
  dataField := S.dataField
  capability := S.capability + S.effects.growGain
  verifier := S.verifier
  runtimeError := S.runtimeError
  stepDir := S.stepDir
  grad := S.grad
  sp := S.sp
  effects := e'

/-- **mergeR**: переход merge, потребляющий ПЕРЕИЗМЕРЕННУЮ запись
`e` в состоянии после grow (`energy := e.mergeEnergy`) и устанавливающий
следующую переоценку `e'`. -/
def mergeR (S : GrowthState X) (e' : StageEffects) : GrowthState X where
  weightDim := S.weightDim
  weights := S.weights
  params := S.params
  experts := S.experts
  energy := S.effects.mergeEnergy
  protectedRisk := S.protectedRisk + S.effects.mergeRisk
  budget := S.budget - S.effects.mergeCost
  gap := S.gap
  dataField := S.dataField
  capability := S.capability
  verifier := S.verifier
  runtimeError := S.runtimeError
  stepDir := S.stepDir
  grad := S.grad
  sp := S.sp
  effects := e'

/-- **jointR**: шаг уточнения SafeQP, потребляющий переизмеренную запись
и устанавливающий следующую переоценку `e'`. -/
def jointR (S : GrowthState X) (e' : StageEffects) : GrowthState X where
  weightDim := S.weightDim
  weights := S.weights
  params := S.params - S.sp.eta • S.stepDir
  experts := S.experts
  energy := S.effects.jointEnergy
  protectedRisk := S.protectedRisk + S.effects.jointRisk
  budget := S.budget - S.effects.jointCost
  gap := S.gap
  dataField := S.dataField
  capability := S.capability
  verifier := S.verifier
  runtimeError := S.runtimeError
  stepDir := S.stepDir
  grad := S.grad
  sp := S.sp
  effects := e'

/-- **compressR**: переход compress, потребляющий переизмеренную запись
и устанавливающий итоговую переоценку поколения `e'`. -/
def compressR (S : GrowthState X) (e' : StageEffects) : GrowthState X where
  weightDim := S.weightDim
  weights := S.weights
  params := S.params
  experts := S.experts
  energy := S.effects.compressEnergy
  protectedRisk := S.protectedRisk + S.effects.compressRisk
  budget := S.budget - S.effects.compressCost
  gap := S.gap
  dataField := S.dataField
  capability := S.capability
  verifier := S.verifier
  runtimeError := S.runtimeError
  stepDir := S.stepDir
  grad := S.grad
  sp := S.sp
  effects := e'

/-- Составное свежее поколение: каждая стадия потребляет запись,
переизмеренную на выходе предыдущей стадии. -/
def cycleR (S : GrowthState X) (e₁ e₂ e₃ e₄ : StageEffects) : GrowthState X :=
  compressR (jointR (mergeR (growR S e₁) e₂) e₃) e₄

/-! ### Леммы о свежести и безопасности переноса -/

/-- Свежесть по построению: effects состояния после операции — это и
есть переизмеренная запись. -/
theorem growR_effects (S : GrowthState X) (e' : StageEffects) :
    (growR S e').effects = e' := by rfl

theorem mergeR_effects (S : GrowthState X) (e' : StageEffects) :
    (mergeR S e').effects = e' := by rfl

theorem jointR_effects (S : GrowthState X) (e' : StageEffects) :
    (jointR S e').effects = e' := by rfl

theorem compressR_effects (S : GrowthState X) (e' : StageEffects) :
    (compressR S e').effects = e' := by rfl

/-- Составное свежее поколение заканчивается итоговой переоценкой
поколения в качестве записи effects. -/
theorem cycleR_effects (S : GrowthState X) (e₁ e₂ e₃ e₄ : StageEffects) :
    (cycleR S e₁ e₂ e₃ e₄).effects = e₄ := by rfl

/-- Точный учёт capability одного свежего шага grow. -/
theorem growR_capability (S : GrowthState X) (e' : StageEffects) :
    (growR S e').capability = S.capability + S.effects.growGain := by rfl

/-- Точный учёт capability полного свежего поколения (канал capability
сдвигает только стадия grow). -/
theorem cycleR_capability (S : GrowthState X) (e₁ e₂ e₃ e₄ : StageEffects) :
    (cycleR S e₁ e₂ e₃ e₄).capability
      = S.capability + S.effects.growGain := by rfl

/-- Безопасность переноса: если переоценка возвращает ту же запись,
свежая операция совпадает с `grow`. -/
theorem growR_eq_grow (S : GrowthState X) : growR S S.effects = grow S := by rfl

/-- Безопасность переноса для составного поколения: тождественная
переоценка на каждой стадии воспроизводит составной цикл. -/
theorem cycleR_eq_cycle (S : GrowthState X) :
    cycleR S S.effects S.effects S.effects S.effects
      = compress (joint (merge (grow S))) := by rfl

/-! ### Привязка capability: канал против состояния -/

/-- Абстрактный канал capability `cap` в `CertifiedHAGIInvariant`
равен проекции `GrowthState.capability` траектории. Без этой посылки
конъюнкт capability_growth сертифицирует абстрактный канал, а не рост
capability состояния. -/
def CapabilityTie (St : ℕ → GrowthState X) (cap : ℕ → ℝ) : Prop :=
  ∀ t, cap t = (St t).capability

/-- Привязка выполняется для свежих операций: вдоль траектории `growR`
канал capability эволюционирует по точному аддитивному учёту `growGain`. -/
theorem capability_telescope_fresh {T : ℕ} (St : ℕ → GrowthState X)
    (e : ℕ → StageEffects)
    (hstep : ∀ t, t < T → St (t + 1) = growR (St t) (e t)) :
    (St T).capability = (St 0).capability
      + ∑ t ∈ Finset.range T, (St t).effects.growGain := by
  induction T with
  | zero => simp
  | succ T ih =>
      have h1 : St (T + 1) = growR (St T) (e T) := hstep T (Nat.lt_succ_self T)
      rw [h1]
      have hgrow : (growR (St T) (e T)).capability
          = (St T).capability + (St T).effects.growGain := by rfl
      rw [hgrow, ih (fun t ht => hstep t (Nat.lt_trans ht (Nat.lt_succ_self T)))]
      rw [Finset.sum_range_succ]
      ring

/-- При посылке привязки конечная точка абстрактного канала — это и
есть учёт состояния: `capability_telescope_fresh` на `cap`. -/
theorem capability_channel_of_tie {T : ℕ} (St : ℕ → GrowthState X)
    (cap : ℕ → ℝ) (e : ℕ → StageEffects)
    (htie : CapabilityTie St cap)
    (hstep : ∀ t, t < T → St (t + 1) = growR (St t) (e t)) :
    cap T = cap 0 + ∑ t ∈ Finset.range T, (St t).effects.growGain := by
  rw [htie T, htie 0]
  exact capability_telescope_fresh St e hstep

end Recompute

end Hagi.System
