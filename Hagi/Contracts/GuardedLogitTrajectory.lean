/-
Copyright (c) 2026 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/
import Hagi.Unified.ParetoExecution
import Hagi.Contracts.ObjectiveTrajectory
set_option linter.style.header false

/-!
# Охраняемые скалярные траектории logistic-CE

Конкретный охраняемый логистический последователь определяет рекурсивный скалярный путь.
Его фактическое значение `-logitCE` монотонно, поэтому логистическая перекрёстная энтропия
антитонна и сходится к инфимуму. Фактические падения CE за шаг точно телескопируются,
суммируемы, стремятся к нулю, а их сумма не превосходит начального CE.

Это безусловные утверждения для фиксированного скалярного охраняемого контроллера. Они не
отождествляют предельное CE с глобальным оптимумом или `0` и не утверждают сходимость
сырых состояний, калибровку оценки, обобщающую способность или границы на суммарный
физический ресурс.
-/

namespace Hagi.Contracts.GuardedLogitTrajectory

open Hagi.Model
open Hagi.Unified.ParetoExecution
open Hagi.Unified.GuardedRobustTrajectory
open Hagi.Unified.GuardedRobustLogit
open Hagi.Unified.ParetoLogit
open Hagi.Unified.LogitCert
open Filter Topology

/-- Рекурсивный путь конкретного охраняемого логистического контроллера: на каждом шаге
используются одна и та же фиксированная оценка и точный радиус ошибки `1 / 2`. -/
noncomputable def guardedLogitPath (eta : ℝ) (M C : ℕ) (w : ℝ) : ℕ → ℝ :=
  guardedRobustPath (logitProblem eta) (fun _ => logitEstimate) (fun _ => 1 / 2)
    M C (0 : Fin 2) (logit_feasible_zero eta M C) w

@[simp] theorem guardedLogitPath_zero (eta : ℝ) (M C : ℕ) (w : ℝ) :
    guardedLogitPath eta M C w 0 = w := by
  simp only [guardedLogitPath, guardedRobustPath_zero]

/-- Каждый последователь по определению есть проверенный конкретный охраняемый логистический
последователь, применённый к фактическому текущему состоянию пути. -/
@[simp] theorem guardedLogitPath_succ (eta : ℝ) (M C : ℕ) (w : ℝ) (t : ℕ) :
    guardedLogitPath eta M C w (t + 1) =
      guardedLogitNext eta M C (guardedLogitPath eta M C w t) := by
  simp only [guardedLogitPath, guardedRobustPath_succ, guardedLogitNext]

private theorem logitProblem_stay_step (eta : ℝ) (w : ℝ) :
    (logitProblem eta).step (0 : Fin 2) w = w :=
  logitStepFun_zero eta w

/-- Точная ошибка оценки доступна на каждом допустимом последователе при фактическом
текущем рекурсивном состоянии, без предположений положительности или ресурса. -/
private theorem guardedLogitPath_error_bound (eta : ℝ) (M C : ℕ) (w : ℝ)
    (t : ℕ) (a : Fin 2) (_ha : a ∈ feasible (logitProblem eta) M C) :
    |(logitProblem eta).value
          ((logitProblem eta).step a (guardedLogitPath eta M C w t)) -
        logitEstimate ((logitProblem eta).step a
          (guardedLogitPath eta M C w t))| ≤ 1 / 2 := by
  exact le_of_eq (logitEstimate_error_action eta a (guardedLogitPath eta M C w t))

private theorem guardedLogitPath_quality_monotone (eta : ℝ) (M C : ℕ) (w : ℝ) :
    Monotone (fun t =>
      (logitProblem eta).value (guardedLogitPath eta M C w t)) := by
  exact guardedRobustPath_quality_monotone (logitProblem eta)
    (fun _ => logitEstimate) (fun _ => 1 / 2) M C (0 : Fin 2)
    (logit_feasible_zero eta M C) w (logitProblem_stay_step eta)
    (guardedLogitPath_error_bound eta M C w)

/-- Фактическая логистическая CE никогда не возрастает вдоль охраняемого пути при любом
размере шага и всех логических лимитах ресурса на действие. -/
theorem guardedLogitPath_logitCE_antitone (eta : ℝ) (M C : ℕ) (w : ℝ) :
    Antitone (fun t => logitCE (guardedLogitPath eta M C w t)) := by
  intro s t hst
  have h := guardedLogitPath_quality_monotone eta M C w hst
  change -logitCE (guardedLogitPath eta M C w s) ≤
    -logitCE (guardedLogitPath eta M C w t) at h
  exact neg_le_neg_iff.mp h

/-- Неотрицательная антитонная логистическая CE сходится к своему вещественному инфимуму;
никакое значение этого инфимума сверх утверждения о сходимости не утверждается. -/
theorem guardedLogitPath_logitCE_tendsto_ciInf (eta : ℝ) (M C : ℕ) (w : ℝ) :
    Tendsto (fun t => logitCE (guardedLogitPath eta M C w t)) atTop
      (𝓝 (⨅ t, logitCE (guardedLogitPath eta M C w t))) := by
  exact Hagi.Contracts.ObjectiveTrajectory.tendsto_ciInf_of_antitone_nonneg _
    (guardedLogitPath_logitCE_antitone eta M C w)
    (fun t => logitCE_nonneg _)

private theorem guardedLogitPath_value_le_zero
    (eta : ℝ) (M C : ℕ) (w : ℝ) (t : ℕ) :
    (logitProblem eta).value (guardedLogitPath eta M C w t) ≤ 0 := by
  simp only [logitProblem_value, neg_nonpos]
  exact logitCE_nonneg _

/-- Фактическое уменьшение логистической CE за один охраняемый шаг. -/
noncomputable def guardedLogitDrop (eta : ℝ) (M C : ℕ) (w : ℝ) (t : ℕ) : ℝ :=
  logitCE (guardedLogitPath eta M C w t) -
    logitCE (guardedLogitPath eta M C w (t + 1))

/-- Каждое фактическое падение логистической CE за шаг неотрицательно. -/
theorem guardedLogitDrop_nonneg (eta : ℝ) (M C : ℕ) (w : ℝ) (t : ℕ) :
    0 ≤ guardedLogitDrop eta M C w t := by
  exact sub_nonneg.mpr
    (guardedLogitPath_logitCE_antitone eta M C w (Nat.le_succ t))

/-- Смена знака значения модели обращает вычитание, поэтому фактическое падение CE
в точности равно соответствующему общему фактическому приросту качества. -/
private theorem guardedLogitDrop_eq_gain (eta : ℝ) (M C : ℕ) (w : ℝ) (t : ℕ) :
    guardedLogitDrop eta M C w t =
      guardedRobustGain (logitProblem eta) (fun _ => logitEstimate)
        (fun _ => 1 / 2) M C (0 : Fin 2) (logit_feasible_zero eta M C) w t := by
  simp only [guardedLogitDrop, guardedRobustGain, guardedLogitPath,
    logitProblem_value]
  ring

/-- Конечные фактические падения CE точно телескопируются, включая горизонт ноль. -/
theorem guardedLogitDrop_sum_range (eta : ℝ) (M C : ℕ) (w : ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, guardedLogitDrop eta M C w t =
      logitCE (guardedLogitPath eta M C w 0) -
        logitCE (guardedLogitPath eta M C w T) := by
  calc
    ∑ t ∈ Finset.range T, guardedLogitDrop eta M C w t =
        ∑ t ∈ Finset.range T,
          guardedRobustGain (logitProblem eta) (fun _ => logitEstimate)
            (fun _ => 1 / 2) M C (0 : Fin 2)
            (logit_feasible_zero eta M C) w t := by
      apply Finset.sum_congr rfl
      intro t _ht
      exact guardedLogitDrop_eq_gain eta M C w t
    _ = (logitProblem eta).value
          (guardedRobustPath (logitProblem eta) (fun _ => logitEstimate)
            (fun _ => 1 / 2) M C (0 : Fin 2) (logit_feasible_zero eta M C) w T) -
        (logitProblem eta).value
          (guardedRobustPath (logitProblem eta) (fun _ => logitEstimate)
            (fun _ => 1 / 2) M C (0 : Fin 2) (logit_feasible_zero eta M C) w 0) :=
      guardedRobustGain_sum_range (logitProblem eta) (fun _ => logitEstimate)
        (fun _ => 1 / 2) M C (0 : Fin 2) (logit_feasible_zero eta M C) w T
    _ = logitCE (guardedLogitPath eta M C w 0) -
        logitCE (guardedLogitPath eta M C w T) := by
      simp only [logitProblem_value, guardedLogitPath]
      ring

/-- Фактические падения логистической CE суммируемы по общей теореме о приросте с
верхней оценкой качества `B = 0`. -/
theorem guardedLogitDrop_summable (eta : ℝ) (M C : ℕ) (w : ℝ) :
    Summable (guardedLogitDrop eta M C w) := by
  have hfun : guardedLogitDrop eta M C w =
      guardedRobustGain (logitProblem eta) (fun _ => logitEstimate)
        (fun _ => 1 / 2) M C (0 : Fin 2) (logit_feasible_zero eta M C) w := by
    funext t
    exact guardedLogitDrop_eq_gain eta M C w t
  rw [hfun]
  exact guardedRobustGain_summable (logitProblem eta) (fun _ => logitEstimate)
    (fun _ => 1 / 2) M C (0 : Fin 2) (logit_feasible_zero eta M C) w
    (logitProblem_stay_step eta) (guardedLogitPath_error_bound eta M C w)
    0 (guardedLogitPath_value_le_zero eta M C w)

/-- Фактические падения логистической CE за шаг стремятся к нулю; это не влечёт ни
сходимости сырых скалярных состояний, ни того, что контроллер перестаёт менять состояние. -/
theorem guardedLogitDrop_tendsto_zero (eta : ℝ) (M C : ℕ) (w : ℝ) :
    Tendsto (guardedLogitDrop eta M C w) atTop (𝓝 0) := by
  have hfun : guardedLogitDrop eta M C w =
      guardedRobustGain (logitProblem eta) (fun _ => logitEstimate)
        (fun _ => 1 / 2) M C (0 : Fin 2) (logit_feasible_zero eta M C) w := by
    funext t
    exact guardedLogitDrop_eq_gain eta M C w t
  rw [hfun]
  exact guardedRobustGain_tendsto_zero (logitProblem eta)
    (fun _ => logitEstimate) (fun _ => 1 / 2) M C (0 : Fin 2)
    (logit_feasible_zero eta M C) w (logitProblem_stay_step eta)
    (guardedLogitPath_error_bound eta M C w) 0
    (guardedLogitPath_value_le_zero eta M C w)

/-- Суммарное фактическое уменьшение логистической CE не превосходит начальной CE. -/
theorem guardedLogitDrop_tsum_le (eta : ℝ) (M C : ℕ) (w : ℝ) :
    ∑' t, guardedLogitDrop eta M C w t ≤
      logitCE (guardedLogitPath eta M C w 0) := by
  calc
    ∑' t, guardedLogitDrop eta M C w t =
        ∑' t, guardedRobustGain (logitProblem eta) (fun _ => logitEstimate)
          (fun _ => 1 / 2) M C (0 : Fin 2) (logit_feasible_zero eta M C) w t := by
      apply tsum_congr
      intro t
      exact guardedLogitDrop_eq_gain eta M C w t
    _ ≤ 0 - (logitProblem eta).value
        (guardedRobustPath (logitProblem eta) (fun _ => logitEstimate)
          (fun _ => 1 / 2) M C (0 : Fin 2) (logit_feasible_zero eta M C) w 0) :=
      guardedRobustGain_tsum_le (logitProblem eta) (fun _ => logitEstimate)
        (fun _ => 1 / 2) M C (0 : Fin 2) (logit_feasible_zero eta M C) w
        (logitProblem_stay_step eta) (guardedLogitPath_error_bound eta M C w)
        0 (guardedLogitPath_value_le_zero eta M C w)
    _ = logitCE (guardedLogitPath eta M C w 0) := by
      simp only [logitProblem_value, guardedLogitPath, zero_sub, neg_neg]

end Hagi.Contracts.GuardedLogitTrajectory

set_option relaxedAutoImplicit false

/-!
# Дискретный прогресс и конечная стабилизация охраняемых логистических путей

Для конкретного логистического контроллера с двумя действиями активная модернизация
с запасом оценки имеет свидетеля действия `1`, чьё истинное падение logistic-CE не меньше
`1`. Следовательно, каждое фактическое падение CE за один шаг либо ноль, либо не меньше
единицы, без заранее предполагаемых положительности размера шага или лимитов ресурса:
эти факты выводятся из активного свидетеля.

Число строго положительных внешних шагов улучшения CE ограничено начальным CE.
Если это начальное CE меньше единицы, каждый охраняемый последователь остаётся в
своём начальном скалярном состоянии. Во всех случаях сходимость падений к нулю и
дискретный пол влекут, что сырой путь в конце концов постоянен и сходится к своему
конечному предельному значению. Эти утверждения не утверждают глобальный оптимум,
нулевое предельное CE, границы физического объёма вычислений или сходимость
произвольных параметров модели.
-/

namespace Hagi.Contracts.GuardedLogitProgress

open Hagi.Model
open Hagi.Unified.ParetoExecution
open Hagi.Unified.GuardedRobustSelection
open Hagi.Unified.GuardedRobustLogit
open Hagi.Unified.ParetoLogit
open Hagi.Unified.LogitCert
open Hagi.Contracts.GuardedLogitTrajectory
open Hagi.Unified.FixedBiasBinaryProgress
open Filter Topology

private theorem logitUpgrade_one_spec (eta : ℝ) (M C : ℕ) (w : ℝ)
    (hup : estimatedUpgrade (logitProblem eta) logitEstimate (1 / 2) w M C
      (0 : Fin 2)) :
    (1 : Fin 2) ∈ feasible (logitProblem eta) M C ∧
      1 ≤ logitCE w - logitCE (w + eta / (1 + Real.exp w)) := by
  obtain ⟨a, ha, hmargin⟩ := hup
  have ha_one : a = 1 := by
    fin_cases a
    · exfalso
      have hself : logitEstimate w + 2 * (1 / 2) ≤ logitEstimate w := by
        simpa [logitProblem_step, logitStepFun] using hmargin
      unfold logitEstimate at hself
      linarith
    · rfl
  subst a
  refine ⟨ha, ?_⟩
  simp only [logitProblem_step, logitStepFun_zero, logitStepFun_one] at hmargin
  unfold logitEstimate at hmargin
  linarith

private theorem logitUpgrade_resources (eta : ℝ) (M C : ℕ) (w : ℝ)
    (hup : estimatedUpgrade (logitProblem eta) logitEstimate (1 / 2) w M C
      (0 : Fin 2)) :
    1 ≤ M ∧ 2 ≤ C := by
  have hfeasible := (logitUpgrade_one_spec eta M C w hup).1
  have hresources := (mem_feasible.mp hfeasible).2
  constructor
  · simpa [logitProblem] using hresources.1
  · simpa [logitProblem] using hresources.2

private theorem logitUpgrade_pos_eta (eta : ℝ) (M C : ℕ) (w : ℝ)
    (hup : estimatedUpgrade (logitProblem eta) logitEstimate (1 / 2) w M C
      (0 : Fin 2)) :
    0 < eta := by
  have hdrop := (logitUpgrade_one_spec eta M C w hup).2
  have hce : logitCE (w + eta / (1 + Real.exp w)) < logitCE w := by
    linarith only [hdrop]
  have hw : w < w + eta / (1 + Real.exp w) := by
    rcases lt_trichotomy (w + eta / (1 + Real.exp w)) w with hlt | heq | hgt
    · have hcontra := logitCE_strictAnti hlt
      linarith only [hce, hcontra]
    · exfalso
      rw [heq] at hce
      exact lt_irrefl _ hce
    · exact hgt
  have hstep : 0 < eta / (1 + Real.exp w) := by
    linarith only [hw]
  have hdenominator : 0 < 1 + Real.exp w := by positivity
  exact (div_pos_iff_of_pos_right hdenominator).mp hstep

/-- Активная защита по запасу оценки исполняет фактическое скалярное обновление для
произвольных параметров. Положительность и оценки ресурса выводятся из активного свидетеля
действия `1`, а не добавляются как гипотезы. -/
theorem guardedLogitNext_eq_update_of_any_upgrade (eta : ℝ) (M C : ℕ) (w : ℝ)
    (hup : estimatedUpgrade (logitProblem eta) logitEstimate (1 / 2) w M C
      (0 : Fin 2)) :
    guardedLogitNext eta M C w = w + eta / (1 + Real.exp w) := by
  have hresources := logitUpgrade_resources eta M C w hup
  have heta := logitUpgrade_pos_eta eta M C w hup
  exact guardedLogitNext_eq_update_of_upgrade eta heta M C hresources.1
    hresources.2 w hup

/-- Исходный путь логитов по определению есть общий путь с фиксированным смещением;
единственное изменение оценки — точное упрощение `value = -logitCE`. -/
private theorem guardedLogitPath_eq_fixedBiasBinaryPath
    (eta : ℝ) (M C : ℕ) (w : ℝ) :
    guardedLogitPath eta M C w =
      fixedBiasBinaryPath (logitProblem eta) M C (logit_feasible_zero eta M C) w := by
  unfold guardedLogitPath fixedBiasBinaryPath
  have hestimate : (fun _ : ℕ => logitEstimate) =
      (fun _ : ℕ => fixedBiasBinaryValueEstimate (logitProblem eta)) := by
    funext t s
    simp only [logitEstimate, fixedBiasBinaryValueEstimate, logitProblem_value]
  rw [hestimate]

/-- Фактическое падение CE равно общему фактическому приросту значения, включая оба
знака минус. -/
private theorem guardedLogitDrop_eq_fixedBiasBinaryGain
    (eta : ℝ) (M C : ℕ) (w : ℝ) (t : ℕ) :
    guardedLogitDrop eta M C w t =
      fixedBiasBinaryGain (logitProblem eta) M C (logit_feasible_zero eta M C) w t := by
  rw [fixedBiasBinaryGain_eq_sub]
  unfold guardedLogitDrop
  rw [guardedLogitPath_eq_fixedBiasBinaryPath]
  simp only [logitProblem_value]
  ring

private theorem fixedBiasLogitPath_value_le_zero
    (eta : ℝ) (M C : ℕ) (w : ℝ) (t : ℕ) :
    (logitProblem eta).value
      (fixedBiasBinaryPath (logitProblem eta) M C (logit_feasible_zero eta M C) w t) ≤ 0 := by
  simp only [logitProblem_value, neg_nonpos]
  exact logitCE_nonneg _

/-- Каждое фактическое рекурсивное падение логистической CE либо ноль, либо не меньше единицы. -/
theorem guardedLogitDrop_eq_zero_or_one_le (eta : ℝ) (M C : ℕ) (w : ℝ)
    (t : ℕ) :
    guardedLogitDrop eta M C w t = 0 ∨
      1 ≤ guardedLogitDrop eta M C w t := by
  rw [guardedLogitDrop_eq_fixedBiasBinaryGain]
  exact fixedBiasBinaryGain_eq_zero_or_one_le (logitProblem eta) M C
    (logit_feasible_zero eta M C) w (logitProblem_stay_step eta) t

/-- Число внешних шагов со строго положительным фактическим уменьшением логистической CE.
Здесь не считаются ни вычисления оценки, ни примитивные операции,
ни работа по часам. -/
noncomputable def guardedLogitProgressCount (eta : ℝ) (M C : ℕ) (w : ℝ)
    (T : ℕ) : ℕ := by
  classical
  exact {t ∈ Finset.range T | 0 < guardedLogitDrop eta M C w t}.card

/-- Фильтры равны благодаря поточечному доказательству в каждом элементе диапазона,
а не лишь асимптотической эквивалентности положительных падений и приростов. -/
private theorem guardedLogitProgressCount_eq_fixedBiasBinaryProgressCount
    (eta : ℝ) (M C : ℕ) (w : ℝ) (T : ℕ) :
    guardedLogitProgressCount eta M C w T =
      fixedBiasBinaryProgressCount (logitProblem eta) M C
        (logit_feasible_zero eta M C) w T := by
  classical
  unfold guardedLogitProgressCount fixedBiasBinaryProgressCount
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro t _ht
  rw [guardedLogitDrop_eq_fixedBiasBinaryGain]

/-- Вещественное число строго положительных шагов улучшения CE не превосходит
начальной логистической CE — благодаря дискретному полу падения и точной телескопии. -/
theorem guardedLogitProgressCount_le_logitCE (eta : ℝ) (M C : ℕ) (w : ℝ)
    (T : ℕ) :
    (guardedLogitProgressCount eta M C w T : ℝ) ≤
      logitCE (guardedLogitPath eta M C w 0) := by
  rw [guardedLogitProgressCount_eq_fixedBiasBinaryProgressCount]
  have hbound := fixedBiasBinaryProgressCount_le (logitProblem eta) M C
    (logit_feasible_zero eta M C) w (logitProblem_stay_step eta) 0
    (fixedBiasLogitPath_value_le_zero eta M C w) T
  rw [← guardedLogitPath_eq_fixedBiasBinaryPath] at hbound
  simpa only [logitProblem_value, zero_sub, neg_neg] using hbound

/-- Если начальная логистическая CE меньше единицы, охраняемый сырой путь никогда не движется.
Это консервативная гарантия отсутствия малых обновлений, а не утверждение оптимальности. -/
theorem guardedLogitPath_forall_eq_of_CE_lt_one (eta : ℝ) (M C : ℕ) (w : ℝ)
    (hsmall : logitCE (guardedLogitPath eta M C w 0) < 1) :
    ∀ t, guardedLogitPath eta M C w t = w := by
  have hgap : 0 - (logitProblem eta).value
      (fixedBiasBinaryPath (logitProblem eta) M C (logit_feasible_zero eta M C) w 0) < 1 := by
    rw [← guardedLogitPath_eq_fixedBiasBinaryPath]
    simpa only [logitProblem_value, zero_sub, neg_neg] using hsmall
  have hconst := fixedBiasBinaryPath_forall_eq_of_gap_lt_one (logitProblem eta)
    M C (logit_feasible_zero eta M C) w (logitProblem_stay_step eta) 0
    (fixedBiasLogitPath_value_le_zero eta M C w) hgap
  intro t
  rw [guardedLogitPath_eq_fixedBiasBinaryPath]
  exact hconst t

/-- В конце концов каждый фактический сырой последователь охраняемых логитов равен своему текущему
состоянию; доказательство использует сходимость неотрицательных падений к нулю при радиусе 1. -/
theorem guardedLogitPath_eventually_succ_eq (eta : ℝ) (M C : ℕ) (w : ℝ) :
    ∃ N, ∀ t ≥ N,
      guardedLogitPath eta M C w (t + 1) = guardedLogitPath eta M C w t := by
  have h := fixedBiasBinaryPath_eventually_succ_eq (logitProblem eta) M C
    (logit_feasible_zero eta M C) w (logitProblem_stay_step eta) 0
    (fixedBiasLogitPath_value_le_zero eta M C w)
  rw [← guardedLogitPath_eq_fixedBiasBinaryPath] at h
  exact h

/-- Фактический сырой путь в конце концов равен одному конечному состоянию пути. -/
theorem guardedLogitPath_eventually_eq (eta : ℝ) (M C : ℕ) (w : ℝ) :
    ∃ N, ∀ t ≥ N, guardedLogitPath eta M C w t =
      guardedLogitPath eta M C w N := by
  have h := fixedBiasBinaryPath_eventually_eq (logitProblem eta) M C
    (logit_feasible_zero eta M C) w (logitProblem_stay_step eta) 0
    (fixedBiasLogitPath_value_le_zero eta M C w)
  rw [← guardedLogitPath_eq_fixedBiasBinaryPath] at h
  exact h

/-- Фактический сырой путь сходится к своему конечному предельному значению. -/
theorem guardedLogitPath_tendsto_eventual_value (eta : ℝ) (M C : ℕ) (w : ℝ) :
    ∃ N, Tendsto (guardedLogitPath eta M C w) atTop
      (𝓝 (guardedLogitPath eta M C w N)) := by
  have h := fixedBiasBinaryPath_tendsto_eventual_value (logitProblem eta) M C
    (logit_feasible_zero eta M C) w (logitProblem_stay_step eta) 0
    (fixedBiasLogitPath_value_le_zero eta M C w)
  rw [← guardedLogitPath_eq_fixedBiasBinaryPath] at h
  exact h

end Hagi.Contracts.GuardedLogitProgress
