/-
Copyright (c) 2026 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/
import Hagi.Growth.SelfDevelopment
import Hagi.Model.StageSemantics
import Mathlib.Tactic
import Hagi.Model.SoftmaxStep
import Hagi.Unified.LogitCert
import Hagi.State.TrainState
import Hagi.Unified.ParetoExecution.Controller
import Mathlib.Data.List.MinMax
set_option linter.style.header false

/-!
# Защищённые робастные траектории со свежими оценками

На каждом временном шаге рекурсивный путь применяет существующий защищённый робастный
селектор к фактическому текущему состоянию, используя оценку и радиус
ошибки этого шага. Если действие «остаться» фиксирует каждое состояние и каждый допустимый преемник
удовлетворяет данной поточечной оценке ошибки, фактическое качество модели монотонно.
Тогда верхняя оценка фактического качества даёт сходимость к его условному
супремуму.

Фактические последовательные выигрыши качества неотрицательны, телескопируются точно
и суммируемы с итогом не более данной оценки качества минус начальное
качество. Это детерминированные утверждения только о качестве модели. Они не
утверждают сходимость состояний или параметров, калибровку оценщика,
оптимальность, стохастическую эффективность или физическую безопасность.
-/

namespace Hagi.Unified.GuardedRobustTrajectory

open Hagi.Unified.ParetoExecution
open Hagi.Unified.GuardedRobustSelection
open Filter Topology

variable {A : Type} {S : Type*} [Fintype A]

/-- Защищённый рекурсивный путь из `s0` со свежими `estimate t` и `eps t`,
используемыми для преемника, выбранного в момент `t`. -/
noncomputable def guardedRobustPath (p : ControllerProblem A S)
    [DecidablePred p.safe] (estimate : ℕ → S → ℝ) (eps : ℕ → ℝ)
    (M C : ℕ) (stay : A) (h0 : stay ∈ feasible p M C) (s0 : S) : ℕ → S
  | 0 => s0
  | t + 1 => guardedRobustNext p (estimate t) (eps t)
      (guardedRobustPath p estimate eps M C stay h0 s0 t) M C stay h0

@[simp] theorem guardedRobustPath_zero (p : ControllerProblem A S)
    [DecidablePred p.safe] (estimate : ℕ → S → ℝ) (eps : ℕ → ℝ)
    (M C : ℕ) (stay : A) (h0 : stay ∈ feasible p M C) (s0 : S) :
    guardedRobustPath p estimate eps M C stay h0 s0 0 = s0 := rfl

@[simp] theorem guardedRobustPath_succ (p : ControllerProblem A S)
    [DecidablePred p.safe] (estimate : ℕ → S → ℝ) (eps : ℕ → ℝ)
    (M C : ℕ) (stay : A) (h0 : stay ∈ feasible p M C) (s0 : S) (t : ℕ) :
    guardedRobustPath p estimate eps M C stay h0 s0 (t + 1) =
      guardedRobustNext p (estimate t) (eps t)
        (guardedRobustPath p estimate eps M C stay h0 s0 t) M C stay h0 := rfl

/-- Каждый рекурсивный преемник — фактический преемник исходного допустимого
действия в фактическом текущем состоянии пути. -/
theorem guardedRobustPath_succ_exists (p : ControllerProblem A S)
    [DecidablePred p.safe] (estimate : ℕ → S → ℝ) (eps : ℕ → ℝ)
    (M C : ℕ) (stay : A) (h0 : stay ∈ feasible p M C) (s0 : S) (t : ℕ) :
    ∃ a ∈ feasible p M C,
      guardedRobustPath p estimate eps M C stay h0 s0 (t + 1) =
        p.step a (guardedRobustPath p estimate eps M C stay h0 s0 t) := by
  rw [guardedRobustPath_succ]
  exact guardedRobustNext_exists p (estimate t) (eps t)
    (guardedRobustPath p estimate eps M C stay h0 s0 t) M C stay h0

/-- Свежие оценки ошибки допустимого преемника и тождественное действие «остаться» влекут,
что фактическое качество модели не убывает ни на одном рекурсивном шаге. -/
theorem guardedRobustPath_quality_step (p : ControllerProblem A S)
    [DecidablePred p.safe] (estimate : ℕ → S → ℝ) (eps : ℕ → ℝ)
    (M C : ℕ) (stay : A) (h0 : stay ∈ feasible p M C) (s0 : S)
    (hid : ∀ s, p.step stay s = s)
    (h_bounds : ∀ t a, a ∈ feasible p M C →
      |p.value (p.step a (guardedRobustPath
          p estimate eps M C stay h0 s0 t)) -
        estimate t (p.step a (guardedRobustPath
          p estimate eps M C stay h0 s0 t))| ≤ eps t) (t : ℕ) :
    p.value (guardedRobustPath p estimate eps M C stay h0 s0 t) ≤
      p.value (guardedRobustPath p estimate eps M C stay h0 s0 (t + 1)) := by
  rw [guardedRobustPath_succ]
  have hstay := guardedRobustNext_quality_ge_stay p (estimate t) (eps t)
    (guardedRobustPath p estimate eps M C stay h0 s0 t) M C stay h0
    (h_bounds t)
  rwa [hid] at hstay

/-- Фактическое качество вдоль защищённого рекурсивного пути монотонно. -/
theorem guardedRobustPath_quality_monotone (p : ControllerProblem A S)
    [DecidablePred p.safe] (estimate : ℕ → S → ℝ) (eps : ℕ → ℝ)
    (M C : ℕ) (stay : A) (h0 : stay ∈ feasible p M C) (s0 : S)
    (hid : ∀ s, p.step stay s = s)
    (h_bounds : ∀ t a, a ∈ feasible p M C →
      |p.value (p.step a (guardedRobustPath
          p estimate eps M C stay h0 s0 t)) -
        estimate t (p.step a (guardedRobustPath
          p estimate eps M C stay h0 s0 t))| ≤ eps t) :
    Monotone (fun t => p.value (guardedRobustPath
      p estimate eps M C stay h0 s0 t)) :=
  monotone_nat_of_le_succ
    (guardedRobustPath_quality_step p estimate eps M C stay h0 s0 hid h_bounds)

/-- Ограниченное монотонное фактическое качество сходится к своему условному супремуму;
не утверждается, что супремум равен данной оценке или глобальному оптимуму. -/
theorem guardedRobustPath_quality_tendsto_ciSup (p : ControllerProblem A S)
    [DecidablePred p.safe] (estimate : ℕ → S → ℝ) (eps : ℕ → ℝ)
    (M C : ℕ) (stay : A) (h0 : stay ∈ feasible p M C) (s0 : S)
    (hid : ∀ s, p.step stay s = s)
    (h_bounds : ∀ t a, a ∈ feasible p M C →
      |p.value (p.step a (guardedRobustPath
          p estimate eps M C stay h0 s0 t)) -
        estimate t (p.step a (guardedRobustPath
          p estimate eps M C stay h0 s0 t))| ≤ eps t)
    (B : ℝ)
    (hB : ∀ t, p.value (guardedRobustPath
      p estimate eps M C stay h0 s0 t) ≤ B) :
    Tendsto (fun t => p.value (guardedRobustPath
      p estimate eps M C stay h0 s0 t)) atTop
      (𝓝 (⨆ t, p.value (guardedRobustPath
        p estimate eps M C stay h0 s0 t))) := by
  apply tendsto_atTop_ciSup
    (guardedRobustPath_quality_monotone p estimate eps M C stay h0 s0 hid h_bounds)
  refine ⟨B, ?_⟩
  rintro x ⟨t, rfl⟩
  exact hB t

/-- Фактический выигрыш за один шаг вдоль защищённого рекурсивного пути. -/
noncomputable def guardedRobustGain (p : ControllerProblem A S)
    [DecidablePred p.safe] (estimate : ℕ → S → ℝ) (eps : ℕ → ℝ)
    (M C : ℕ) (stay : A) (h0 : stay ∈ feasible p M C) (s0 : S) (t : ℕ) : ℝ :=
  p.value (guardedRobustPath p estimate eps M C stay h0 s0 (t + 1)) -
    p.value (guardedRobustPath p estimate eps M C stay h0 s0 t)

/-- Каждый фактический выигрыш качества за один шаг неотрицателен. -/
theorem guardedRobustGain_nonneg (p : ControllerProblem A S)
    [DecidablePred p.safe] (estimate : ℕ → S → ℝ) (eps : ℕ → ℝ)
    (M C : ℕ) (stay : A) (h0 : stay ∈ feasible p M C) (s0 : S)
    (hid : ∀ s, p.step stay s = s)
    (h_bounds : ∀ t a, a ∈ feasible p M C →
      |p.value (p.step a (guardedRobustPath
          p estimate eps M C stay h0 s0 t)) -
        estimate t (p.step a (guardedRobustPath
          p estimate eps M C stay h0 s0 t))| ≤ eps t) (t : ℕ) :
    0 ≤ guardedRobustGain p estimate eps M C stay h0 s0 t :=
  sub_nonneg.mpr
    (guardedRobustPath_quality_step p estimate eps M C stay h0 s0 hid h_bounds t)

/-- Конечные фактические выигрыши телескопируются точно в конечное качество минус начальное. -/
theorem guardedRobustGain_sum_range (p : ControllerProblem A S)
    [DecidablePred p.safe] (estimate : ℕ → S → ℝ) (eps : ℕ → ℝ)
    (M C : ℕ) (stay : A) (h0 : stay ∈ feasible p M C) (s0 : S) (T : ℕ) :
    ∑ t ∈ Finset.range T, guardedRobustGain p estimate eps M C stay h0 s0 t =
      p.value (guardedRobustPath p estimate eps M C stay h0 s0 T) -
        p.value (guardedRobustPath p estimate eps M C stay h0 s0 0) := by
  simpa only [guardedRobustGain] using
    Finset.sum_range_sub
      (fun t => p.value (guardedRobustPath p estimate eps M C stay h0 s0 t)) T

/-- Данная верхняя оценка качества ограничивает каждую конечную сумму фактических выигрышей. -/
theorem guardedRobustGain_sum_range_le (p : ControllerProblem A S)
    [DecidablePred p.safe] (estimate : ℕ → S → ℝ) (eps : ℕ → ℝ)
    (M C : ℕ) (stay : A) (h0 : stay ∈ feasible p M C) (s0 : S)
    (B : ℝ)
    (hB : ∀ t, p.value (guardedRobustPath
      p estimate eps M C stay h0 s0 t) ≤ B) (T : ℕ) :
    ∑ t ∈ Finset.range T, guardedRobustGain p estimate eps M C stay h0 s0 t ≤
      B - p.value (guardedRobustPath p estimate eps M C stay h0 s0 0) := by
  calc
    ∑ t ∈ Finset.range T, guardedRobustGain p estimate eps M C stay h0 s0 t =
        p.value (guardedRobustPath p estimate eps M C stay h0 s0 T) -
          p.value (guardedRobustPath p estimate eps M C stay h0 s0 0) :=
      guardedRobustGain_sum_range p estimate eps M C stay h0 s0 T
    _ ≤ B - p.value (guardedRobustPath p estimate eps M C stay h0 s0 0) :=
      sub_le_sub_right (hB T) _

/-- Неотрицательные фактические выигрыши, частичные суммы которых ограничены, суммируемы. -/
theorem guardedRobustGain_summable (p : ControllerProblem A S)
    [DecidablePred p.safe] (estimate : ℕ → S → ℝ) (eps : ℕ → ℝ)
    (M C : ℕ) (stay : A) (h0 : stay ∈ feasible p M C) (s0 : S)
    (hid : ∀ s, p.step stay s = s)
    (h_bounds : ∀ t a, a ∈ feasible p M C →
      |p.value (p.step a (guardedRobustPath
          p estimate eps M C stay h0 s0 t)) -
        estimate t (p.step a (guardedRobustPath
          p estimate eps M C stay h0 s0 t))| ≤ eps t)
    (B : ℝ)
    (hB : ∀ t, p.value (guardedRobustPath
      p estimate eps M C stay h0 s0 t) ≤ B) :
    Summable (guardedRobustGain p estimate eps M C stay h0 s0) :=
  summable_of_sum_range_le
    (guardedRobustGain_nonneg p estimate eps M C stay h0 s0 hid h_bounds)
    (guardedRobustGain_sum_range_le p estimate eps M C stay h0 s0 B hB)

/-- Суммируемость на бесконечном времени заставляет фактические одношаговые выигрыши качества стремиться к нулю;
это не влечёт стационарности состояний или параметров. -/
theorem guardedRobustGain_tendsto_zero (p : ControllerProblem A S)
    [DecidablePred p.safe] (estimate : ℕ → S → ℝ) (eps : ℕ → ℝ)
    (M C : ℕ) (stay : A) (h0 : stay ∈ feasible p M C) (s0 : S)
    (hid : ∀ s, p.step stay s = s)
    (h_bounds : ∀ t a, a ∈ feasible p M C →
      |p.value (p.step a (guardedRobustPath
          p estimate eps M C stay h0 s0 t)) -
        estimate t (p.step a (guardedRobustPath
          p estimate eps M C stay h0 s0 t))| ≤ eps t)
    (B : ℝ)
    (hB : ∀ t, p.value (guardedRobustPath
      p estimate eps M C stay h0 s0 t) ≤ B) :
    Tendsto (guardedRobustGain p estimate eps M C stay h0 s0) atTop (𝓝 0) :=
  (guardedRobustGain_summable p estimate eps M C stay h0 s0 hid h_bounds
    B hB).tendsto_atTop_zero

/-- Полный фактический выигрыш качества не более данной оценки минус начальное
качество; сходимость лежащего в основе состояния или параметров не утверждается. -/
theorem guardedRobustGain_tsum_le (p : ControllerProblem A S)
    [DecidablePred p.safe] (estimate : ℕ → S → ℝ) (eps : ℕ → ℝ)
    (M C : ℕ) (stay : A) (h0 : stay ∈ feasible p M C) (s0 : S)
    (hid : ∀ s, p.step stay s = s)
    (h_bounds : ∀ t a, a ∈ feasible p M C →
      |p.value (p.step a (guardedRobustPath
          p estimate eps M C stay h0 s0 t)) -
        estimate t (p.step a (guardedRobustPath
          p estimate eps M C stay h0 s0 t))| ≤ eps t)
    (B : ℝ)
    (hB : ∀ t, p.value (guardedRobustPath
      p estimate eps M C stay h0 s0 t) ≤ B) :
    ∑' t, guardedRobustGain p estimate eps M C stay h0 s0 t ≤
      B - p.value (guardedRobustPath p estimate eps M C stay h0 s0 0) :=
  (guardedRobustGain_summable p estimate eps M C stay h0 s0 hid h_bounds
    B hB).tsum_le_of_sum_range_le
      (guardedRobustGain_sum_range_le p estimate eps M C stay h0 s0 B hB)

end Hagi.Unified.GuardedRobustTrajectory

set_option relaxedAutoImplicit false

/-!
# Дискретный прогресс для защищённых путей с двумя действиями и фиксированным смещением

Для контроллера с двумя действиями, у которого действие «остаться» тождественно, оценка
`value - 1 / 2` и радиус защиты `1 / 2` дают детерминированную дискретную
альтернативу: каждый фактический одношаговый выигрыш значения равен нулю или не менее единицы. Поэтому
число положительных выигрышей ограничено любой данной верхней оценкой
значения минус начальное значение. Зазор ниже единицы замораживает путь; в общем
случае выигрыши, стремящиеся к нулю, влекут окончательную постоянность и сходимость к окончательному
состоянию.

Это утверждения только о качестве конечной модели. Они не утверждают глобальный
оптимум, калибровку оценщика, оценки физических ресурсов или сходимость для
произвольного конечного семейства действий.
-/

namespace Hagi.Unified.FixedBiasBinaryProgress

open Hagi.Unified.ParetoExecution
open Hagi.Unified.GuardedRobustSelection
open Hagi.Unified.GuardedRobustTrajectory
open Filter Topology

variable {S : Type*}

/-- Истинное значение контроллера с постоянным пессимистическим смещением `-1 / 2`. -/
noncomputable def fixedBiasBinaryValueEstimate (p : ControllerProblem (Fin 2) S)
    (s : S) : ℝ :=
  p.value s - 1 / 2

/-- Абсолютная поточечная ошибка оценки с фиксированным смещением равна в точности `1/2`. -/
theorem fixedBiasBinaryValueEstimate_error (p : ControllerProblem (Fin 2) S)
    (s : S) :
    |p.value s - fixedBiasBinaryValueEstimate p s| = 1 / 2 := by
  unfold fixedBiasBinaryValueEstimate
  norm_num

/-- Родительский защищённый робастный путь с той же оценкой с фиксированным смещением и
постоянным радиусом на каждом шаге. Новая рекурсия пути не вводится. -/
noncomputable def fixedBiasBinaryPath (p : ControllerProblem (Fin 2) S)
    [DecidablePred p.safe] (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C)
    (s0 : S) : ℕ → S :=
  guardedRobustPath p (fun _ => fixedBiasBinaryValueEstimate p)
    (fun _ => 1 / 2) M C (0 : Fin 2) h0 s0

@[simp] theorem fixedBiasBinaryPath_zero (p : ControllerProblem (Fin 2) S)
    [DecidablePred p.safe] (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C)
    (s0 : S) :
    fixedBiasBinaryPath p M C h0 s0 0 = s0 := by
  simp only [fixedBiasBinaryPath, guardedRobustPath_zero]

@[simp] theorem fixedBiasBinaryPath_succ (p : ControllerProblem (Fin 2) S)
    [DecidablePred p.safe] (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C)
    (s0 : S) (t : ℕ) :
    fixedBiasBinaryPath p M C h0 s0 (t + 1) =
      guardedRobustNext p (fixedBiasBinaryValueEstimate p) (1 / 2)
        (fixedBiasBinaryPath p M C h0 s0 t) M C (0 : Fin 2) h0 := by
  simp only [fixedBiasBinaryPath, guardedRobustPath_succ]

/-- Фактический выигрыш значения родителя для пути с фиксированным смещением. -/
noncomputable def fixedBiasBinaryGain (p : ControllerProblem (Fin 2) S)
    [DecidablePred p.safe] (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C)
    (s0 : S) (t : ℕ) : ℝ :=
  guardedRobustGain p (fun _ => fixedBiasBinaryValueEstimate p)
    (fun _ => 1 / 2) M C (0 : Fin 2) h0 s0 t

/-- Выигрыш с фиксированным смещением — фактическое значение преемника минус текущее значение. -/
theorem fixedBiasBinaryGain_eq_sub (p : ControllerProblem (Fin 2) S)
    [DecidablePred p.safe] (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C)
    (s0 : S) (t : ℕ) :
    fixedBiasBinaryGain p M C h0 s0 t =
      p.value (fixedBiasBinaryPath p M C h0 s0 (t + 1)) -
        p.value (fixedBiasBinaryPath p M C h0 s0 t) := rfl

private theorem fixedBiasBinaryPath_error_bound
    (p : ControllerProblem (Fin 2) S) [DecidablePred p.safe]
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C) (s0 : S)
    (t : ℕ) (a : Fin 2) (_ha : a ∈ feasible p M C) :
    |p.value (p.step a (fixedBiasBinaryPath p M C h0 s0 t)) -
      fixedBiasBinaryValueEstimate p
        (p.step a (fixedBiasBinaryPath p M C h0 s0 t))| ≤ 1 / 2 :=
  le_of_eq (fixedBiasBinaryValueEstimate_error p _)

private theorem fixedBiasBinaryPath_quality_monotone
    (p : ControllerProblem (Fin 2) S) [DecidablePred p.safe]
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C) (s0 : S)
    (hid : ∀ s, p.step (0 : Fin 2) s = s) :
    Monotone (fun t => p.value (fixedBiasBinaryPath p M C h0 s0 t)) := by
  exact guardedRobustPath_quality_monotone p
    (fun _ => fixedBiasBinaryValueEstimate p) (fun _ => 1 / 2)
    M C (0 : Fin 2) h0 s0 hid
    (fixedBiasBinaryPath_error_bound p M C h0 s0)

private theorem fixedBiasBinaryGain_nonneg
    (p : ControllerProblem (Fin 2) S) [DecidablePred p.safe]
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C) (s0 : S)
    (hid : ∀ s, p.step (0 : Fin 2) s = s) (t : ℕ) :
    0 ≤ fixedBiasBinaryGain p M C h0 s0 t := by
  exact guardedRobustGain_nonneg p (fun _ => fixedBiasBinaryValueEstimate p)
    (fun _ => 1 / 2) M C (0 : Fin 2) h0 s0 hid
    (fixedBiasBinaryPath_error_bound p M C h0 s0) t

private theorem twoActionUpgrade_spec
    (p : ControllerProblem (Fin 2) S) [DecidablePred p.safe]
    (estimate : S → ℝ) (eps : ℝ) (M C : ℕ) (s : S)
    (hid : ∀ s, p.step (0 : Fin 2) s = s) (heps : 0 < eps)
    (hup : estimatedUpgrade p estimate eps s M C (0 : Fin 2)) :
    (1 : Fin 2) ∈ feasible p M C ∧
      estimate (p.step (0 : Fin 2) s) + 2 * eps ≤
        estimate (p.step (1 : Fin 2) s) := by
  obtain ⟨a, ha, hmargin⟩ := hup
  have ha_one : a = 1 := by
    have hval : a.val = 0 ∨ a.val = 1 := by omega
    rcases hval with hzero | hone
    · exfalso
      have ha_zero : a = 0 := Fin.ext hzero
      subst a
      rw [hid] at hmargin
      linarith only [hmargin, heps]
    · exact Fin.ext hone
  subst a
  exact ⟨ha, hmargin⟩

/-- При двух действиях активное улучшение с фиксированным смещением — в точности свидетель
действия-единицы с фактическим выигрышем значения не менее единицы над состоянием «остаться» тождественно. -/
private theorem fixedBiasBinaryUpgrade_spec
    (p : ControllerProblem (Fin 2) S) [DecidablePred p.safe]
    (M C : ℕ) (s : S) (hid : ∀ s, p.step (0 : Fin 2) s = s)
    (hup : estimatedUpgrade p (fixedBiasBinaryValueEstimate p) (1 / 2)
      s M C (0 : Fin 2)) :
    (1 : Fin 2) ∈ feasible p M C ∧
      1 ≤ p.value (p.step (1 : Fin 2) s) - p.value s := by
  obtain ⟨ha, hmargin⟩ := twoActionUpgrade_spec p
    (fixedBiasBinaryValueEstimate p) (1 / 2) M C s hid (by norm_num) hup
  refine ⟨ha, ?_⟩
  rw [hid] at hmargin
  unfold fixedBiasBinaryValueEstimate at hmargin
  linarith

private theorem twoActionNext_eq_step_one_of_upgrade
    (p : ControllerProblem (Fin 2) S) [DecidablePred p.safe]
    (estimate : S → ℝ) (eps : ℝ) (M C : ℕ)
    (h0 : (0 : Fin 2) ∈ feasible p M C) (s : S)
    (hid : ∀ s, p.step (0 : Fin 2) s = s) (heps : 0 < eps)
    (hup : estimatedUpgrade p estimate eps s M C (0 : Fin 2)) :
    guardedRobustNext p estimate eps s M C (0 : Fin 2) h0 =
      p.step (1 : Fin 2) s := by
  have hup := hup
  obtain ⟨ha, hmargin⟩ := twoActionUpgrade_spec
    p estimate eps M C s hid heps hup
  have hm0 := (mem_feasible_withEstimatedValue p estimate).mpr h0
  have hm1 := (mem_feasible_withEstimatedValue p estimate).mpr ha
  have hvalue : estimate (p.step (0 : Fin 2) s) <
      estimate (p.step (1 : Fin 2) s) := by
    linarith only [hmargin, heps]
  have hselection := selection_eq_one_of_value_lt
    (withEstimatedValue p estimate) s M C hm0 hm1 hvalue
  unfold guardedRobustNext
  rw [ite_eq_left hup]
  change p.step (selection (withEstimatedValue p estimate)
    s M C (0 : Fin 2) hm0) s = p.step (1 : Fin 2) s
  rw [hselection]

private theorem fixedBiasBinaryNext_eq_step_one_of_upgrade
    (p : ControllerProblem (Fin 2) S) [DecidablePred p.safe]
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C) (s : S)
    (hid : ∀ s, p.step (0 : Fin 2) s = s)
    (hup : estimatedUpgrade p (fixedBiasBinaryValueEstimate p) (1 / 2)
      s M C (0 : Fin 2)) :
    guardedRobustNext p (fixedBiasBinaryValueEstimate p) (1 / 2)
      s M C (0 : Fin 2) h0 = p.step (1 : Fin 2) s := by
  exact twoActionNext_eq_step_one_of_upgrade p
    (fixedBiasBinaryValueEstimate p) (1 / 2) M C h0 s hid
    (by norm_num) hup

private theorem fixedBiasBinaryPath_succ_eq_step_one_of_upgrade
    (p : ControllerProblem (Fin 2) S) [DecidablePred p.safe]
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C) (s0 : S)
    (hid : ∀ s, p.step (0 : Fin 2) s = s) (t : ℕ)
    (hup : estimatedUpgrade p (fixedBiasBinaryValueEstimate p) (1 / 2)
      (fixedBiasBinaryPath p M C h0 s0 t) M C (0 : Fin 2)) :
    fixedBiasBinaryPath p M C h0 s0 (t + 1) =
      p.step (1 : Fin 2) (fixedBiasBinaryPath p M C h0 s0 t) := by
  rw [fixedBiasBinaryPath_succ]
  exact fixedBiasBinaryNext_eq_step_one_of_upgrade p M C h0 _ hid hup

private theorem fixedBiasBinaryPath_succ_eq_current_of_no_upgrade
    (p : ControllerProblem (Fin 2) S) [DecidablePred p.safe]
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C) (s0 : S)
    (hid : ∀ s, p.step (0 : Fin 2) s = s) (t : ℕ)
    (hup : ¬ estimatedUpgrade p (fixedBiasBinaryValueEstimate p) (1 / 2)
      (fixedBiasBinaryPath p M C h0 s0 t) M C (0 : Fin 2)) :
    fixedBiasBinaryPath p M C h0 s0 (t + 1) =
      fixedBiasBinaryPath p M C h0 s0 t := by
  rw [fixedBiasBinaryPath_succ,
    guardedRobustNext_of_no_upgrade p (fixedBiasBinaryValueEstimate p)
      (1 / 2) _ M C (0 : Fin 2) h0 hup, hid]

/-- Каждый фактический выигрыш пути с фиксированным смещением либо нуль, либо не меньше единицы. -/
theorem fixedBiasBinaryGain_eq_zero_or_one_le
    (p : ControllerProblem (Fin 2) S) [DecidablePred p.safe]
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C) (s0 : S)
    (hid : ∀ s, p.step (0 : Fin 2) s = s) (t : ℕ) :
    fixedBiasBinaryGain p M C h0 s0 t = 0 ∨
      1 ≤ fixedBiasBinaryGain p M C h0 s0 t := by
  classical
  by_cases hup : estimatedUpgrade p (fixedBiasBinaryValueEstimate p) (1 / 2)
      (fixedBiasBinaryPath p M C h0 s0 t) M C (0 : Fin 2)
  · right
    rw [fixedBiasBinaryGain_eq_sub,
      fixedBiasBinaryPath_succ_eq_step_one_of_upgrade p M C h0 s0 hid t hup]
    exact (fixedBiasBinaryUpgrade_spec p M C _ hid hup).2
  · left
    rw [fixedBiasBinaryGain_eq_sub,
      fixedBiasBinaryPath_succ_eq_current_of_no_upgrade p M C h0 s0 hid t hup,
      sub_self]

private theorem fixedBiasBinaryNext_eq_current_of_gain_lt_one
    (p : ControllerProblem (Fin 2) S) [DecidablePred p.safe]
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C) (s0 : S)
    (hid : ∀ s, p.step (0 : Fin 2) s = s) (t : ℕ)
    (hlt : fixedBiasBinaryGain p M C h0 s0 t < 1) :
    guardedRobustNext p (fixedBiasBinaryValueEstimate p) (1 / 2)
      (fixedBiasBinaryPath p M C h0 s0 t) M C (0 : Fin 2) h0 =
        fixedBiasBinaryPath p M C h0 s0 t := by
  classical
  by_cases hup : estimatedUpgrade p (fixedBiasBinaryValueEstimate p) (1 / 2)
      (fixedBiasBinaryPath p M C h0 s0 t) M C (0 : Fin 2)
  · exfalso
    have hone : 1 ≤ fixedBiasBinaryGain p M C h0 s0 t := by
      rw [fixedBiasBinaryGain_eq_sub,
        fixedBiasBinaryPath_succ_eq_step_one_of_upgrade p M C h0 s0 hid t hup]
      exact (fixedBiasBinaryUpgrade_spec p M C _ hid hup).2
    linarith only [hlt, hone]
  · rw [guardedRobustNext_of_no_upgrade p (fixedBiasBinaryValueEstimate p)
      (1 / 2) _ M C (0 : Fin 2) h0 hup, hid]

/-- Число внешних шагов со строго положительным фактическим выигрышем значения. Это
не счёт вычислений оценщика, операций или работы wall-clock. -/
noncomputable def fixedBiasBinaryProgressCount
    (p : ControllerProblem (Fin 2) S) [DecidablePred p.safe]
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C) (s0 : S) (T : ℕ) : ℕ := by
  classical
  exact {t ∈ Finset.range T | 0 < fixedBiasBinaryGain p M C h0 s0 t}.card

/-- Вещественнозначный счёт положительных выигрышей не более данной верхней оценки
значения минус фактическое начальное значение пути. -/
theorem fixedBiasBinaryProgressCount_le
    (p : ControllerProblem (Fin 2) S) [DecidablePred p.safe]
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C) (s0 : S)
    (hid : ∀ s, p.step (0 : Fin 2) s = s) (B : ℝ)
    (hB : ∀ t, p.value (fixedBiasBinaryPath p M C h0 s0 t) ≤ B) (T : ℕ) :
    (fixedBiasBinaryProgressCount p M C h0 s0 T : ℝ) ≤
      B - p.value (fixedBiasBinaryPath p M C h0 s0 0) := by
  classical
  have hcard : fixedBiasBinaryProgressCount p M C h0 s0 T =
      ∑ t ∈ Finset.range T,
        if 0 < fixedBiasBinaryGain p M C h0 s0 t then 1 else 0 := by
    unfold fixedBiasBinaryProgressCount
    exact (Finset.sum_boole
      (fun t => 0 < fixedBiasBinaryGain p M C h0 s0 t) (Finset.range T)).symm
  rw [hcard, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  calc
    (∑ t ∈ Finset.range T,
        if 0 < fixedBiasBinaryGain p M C h0 s0 t then (1 : ℝ) else 0) ≤
        ∑ t ∈ Finset.range T, fixedBiasBinaryGain p M C h0 s0 t := by
      apply Finset.sum_le_sum
      intro t _ht
      by_cases hpos : 0 < fixedBiasBinaryGain p M C h0 s0 t
      · rw [ite_eq_left hpos]
        rcases fixedBiasBinaryGain_eq_zero_or_one_le p M C h0 s0 hid t with
          hzero | hone
        · linarith only [hpos, hzero]
        · exact hone
      · rw [ite_eq_right hpos]
        exact fixedBiasBinaryGain_nonneg p M C h0 s0 hid t
    _ = p.value (fixedBiasBinaryPath p M C h0 s0 T) -
        p.value (fixedBiasBinaryPath p M C h0 s0 0) := by
      exact guardedRobustGain_sum_range p
        (fun _ => fixedBiasBinaryValueEstimate p) (fun _ => 1 / 2)
        M C (0 : Fin 2) h0 s0 T
    _ ≤ B - p.value (fixedBiasBinaryPath p M C h0 s0 0) :=
      sub_le_sub_right (hB T) _

/-- Если данный зазор значений меньше единицы, каждый шаг остаётся в начальном
состоянии. Это использует монотонность и дискретный пол выигрыша, а не ограничения ресурсов. -/
theorem fixedBiasBinaryPath_forall_eq_of_gap_lt_one
    (p : ControllerProblem (Fin 2) S) [DecidablePred p.safe]
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C) (s0 : S)
    (hid : ∀ s, p.step (0 : Fin 2) s = s) (B : ℝ)
    (hB : ∀ t, p.value (fixedBiasBinaryPath p M C h0 s0 t) ≤ B)
    (hsmall : B - p.value (fixedBiasBinaryPath p M C h0 s0 0) < 1) :
    ∀ t, fixedBiasBinaryPath p M C h0 s0 t = s0 := by
  intro t
  induction t with
  | zero => exact fixedBiasBinaryPath_zero p M C h0 s0
  | succ t ih =>
      have hinitial : p.value (fixedBiasBinaryPath p M C h0 s0 0) ≤
          p.value (fixedBiasBinaryPath p M C h0 s0 t) :=
        fixedBiasBinaryPath_quality_monotone p M C h0 s0 hid (Nat.zero_le t)
      have hgain : fixedBiasBinaryGain p M C h0 s0 t < 1 := by
        rw [fixedBiasBinaryGain_eq_sub]
        have hnext := hB (t + 1)
        linarith only [hinitial, hnext, hsmall]
      rw [fixedBiasBinaryPath_succ,
        fixedBiasBinaryNext_eq_current_of_gain_lt_one p M C h0 s0 hid t hgain]
      exact ih

/-- Выигрыши, стремящиеся к нулю, заставляют каждый достаточно поздний преемник
оставаться в своём текущем состоянии. -/
theorem fixedBiasBinaryPath_eventually_succ_eq
    (p : ControllerProblem (Fin 2) S) [DecidablePred p.safe]
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C) (s0 : S)
    (hid : ∀ s, p.step (0 : Fin 2) s = s) (B : ℝ)
    (hB : ∀ t, p.value (fixedBiasBinaryPath p M C h0 s0 t) ≤ B) :
    ∃ N, ∀ t ≥ N,
      fixedBiasBinaryPath p M C h0 s0 (t + 1) =
        fixedBiasBinaryPath p M C h0 s0 t := by
  have htendsto : Tendsto (fixedBiasBinaryGain p M C h0 s0) atTop (𝓝 0) := by
    exact guardedRobustGain_tendsto_zero p
      (fun _ => fixedBiasBinaryValueEstimate p) (fun _ => 1 / 2)
      M C (0 : Fin 2) h0 s0 hid (fixedBiasBinaryPath_error_bound p M C h0 s0)
      B hB
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 htendsto) 1 zero_lt_one
  have hgain : ∀ t ≥ N, fixedBiasBinaryGain p M C h0 s0 t < 1 := by
    intro t ht
    have hdist := hN t ht
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (fixedBiasBinaryGain_nonneg p M C h0 s0 hid t)] at hdist
    exact hdist
  refine ⟨N, fun t ht => ?_⟩
  rw [fixedBiasBinaryPath_succ]
  exact fixedBiasBinaryNext_eq_current_of_gain_lt_one p M C h0 s0 hid t
    (hgain t ht)

/-- Защищённый путь с фиксированным смещением в конце концов равен одному из своих состояний. -/
theorem fixedBiasBinaryPath_eventually_eq
    (p : ControllerProblem (Fin 2) S) [DecidablePred p.safe]
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C) (s0 : S)
    (hid : ∀ s, p.step (0 : Fin 2) s = s) (B : ℝ)
    (hB : ∀ t, p.value (fixedBiasBinaryPath p M C h0 s0 t) ≤ B) :
    ∃ N, ∀ t ≥ N, fixedBiasBinaryPath p M C h0 s0 t =
      fixedBiasBinaryPath p M C h0 s0 N := by
  obtain ⟨N, hN⟩ := fixedBiasBinaryPath_eventually_succ_eq p M C h0 s0 hid B hB
  refine ⟨N, ?_⟩
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
      rw [hN n hmn]
      exact ih

/-- При любой топологии на пространстве состояний путь сходится к своему окончательному
состоянию. Отождествления с глобальным оптимумом не делается. -/
theorem fixedBiasBinaryPath_tendsto_eventual_value [TopologicalSpace S]
    (p : ControllerProblem (Fin 2) S) [DecidablePred p.safe]
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C) (s0 : S)
    (hid : ∀ s, p.step (0 : Fin 2) s = s) (B : ℝ)
    (hB : ∀ t, p.value (fixedBiasBinaryPath p M C h0 s0 t) ≤ B) :
    ∃ N, Tendsto (fixedBiasBinaryPath p M C h0 s0) atTop
      (𝓝 (fixedBiasBinaryPath p M C h0 s0 N)) := by
  obtain ⟨N, hN⟩ := fixedBiasBinaryPath_eventually_eq p M C h0 s0 hid B hB
  refine ⟨N, ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with t ht
  exact (hN t ht).symm

/-- Положительное масштабирование целевой функции меняет только значение модели. -/
@[reducible] noncomputable def inverseScaledController (p : ControllerProblem (Fin 2) S)
    (δ : ℝ) : ControllerProblem (Fin 2) S where
  value := fun s => δ⁻¹ * p.value s
  step := p.step
  memory := p.memory
  operations := p.operations
  safe := p.safe

private theorem feasible_inverseScaledController_iff
    (p : ControllerProblem (Fin 2) S) [DecidablePred p.safe] (δ : ℝ)
    (M C : ℕ) (a : Fin 2) :
    a ∈ feasible p M C ↔ a ∈ feasible (inverseScaledController p δ) M C := by
  simp only [mem_feasible]

/-- Оценка, абсолютная ошибка которой равна в точности `δ/2` при положительном `δ`. -/
noncomputable def scaledBiasBinaryValueEstimate
    (p : ControllerProblem (Fin 2) S) (δ : ℝ) (s : S) : ℝ :=
  p.value s - δ / 2

/-- Оценка имеет заявленную детерминированную ошибку при положительном `δ`. -/
theorem scaledBiasBinaryValueEstimate_error
    (p : ControllerProblem (Fin 2) S) (δ : ℝ) (hδ : 0 < δ) (s : S) :
    |p.value s - scaledBiasBinaryValueEstimate p δ s| = δ / 2 := by
  have hrhs : p.value s - scaledBiasBinaryValueEstimate p δ s = δ / 2 := by
    unfold scaledBiasBinaryValueEstimate
    ring
  rw [hrhs, abs_of_pos (by positivity)]

/-- Исходный защищённый путь с масштабированным порогом `δ`. -/
noncomputable def scaledBiasBinaryPath (p : ControllerProblem (Fin 2) S)
    (δ : ℝ) [DecidablePred p.safe] (M C : ℕ)
    (h0 : (0 : Fin 2) ∈ feasible p M C) (s0 : S) : ℕ → S :=
  guardedRobustPath p (fun _ => scaledBiasBinaryValueEstimate p δ)
    (fun _ => δ / 2) M C (0 : Fin 2) h0 s0

@[simp] theorem scaledBiasBinaryPath_zero (p : ControllerProblem (Fin 2) S)
    (δ : ℝ) [DecidablePred p.safe] (M C : ℕ)
    (h0 : (0 : Fin 2) ∈ feasible p M C) (s0 : S) :
    scaledBiasBinaryPath p δ M C h0 s0 0 = s0 := rfl

@[simp] theorem scaledBiasBinaryPath_succ (p : ControllerProblem (Fin 2) S)
    (δ : ℝ) [DecidablePred p.safe] (M C : ℕ)
    (h0 : (0 : Fin 2) ∈ feasible p M C) (s0 : S) (t : ℕ) :
    scaledBiasBinaryPath p δ M C h0 s0 (t + 1) =
      guardedRobustNext p (scaledBiasBinaryValueEstimate p δ) (δ / 2)
        (scaledBiasBinaryPath p δ M C h0 s0 t) M C (0 : Fin 2) h0 := rfl

/-- Масштабированный защищённый путь монотонен по фактическому качеству модели. -/
theorem scaledBiasBinaryPath_quality_step
    (p : ControllerProblem (Fin 2) S) (δ : ℝ) (hδ : 0 < δ)
    [DecidablePred p.safe] (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C)
    (s0 : S) (hid : ∀ s, p.step (0 : Fin 2) s = s) (t : ℕ) :
    p.value (scaledBiasBinaryPath p δ M C h0 s0 t) ≤
      p.value (scaledBiasBinaryPath p δ M C h0 s0 (t + 1)) := by
  exact guardedRobustPath_quality_step p
    (fun _ => scaledBiasBinaryValueEstimate p δ) (fun _ => δ / 2)
    M C (0 : Fin 2) h0 s0 hid
    (fun i a _ha => le_of_eq (scaledBiasBinaryValueEstimate_error p δ hδ _)) t

/-- Точный выигрыш исходной целевой функции на пути с масштабированным порогом. -/
noncomputable def scaledBiasBinaryGain (p : ControllerProblem (Fin 2) S)
    (δ : ℝ) [DecidablePred p.safe] (M C : ℕ)
    (h0 : (0 : Fin 2) ∈ feasible p M C) (s0 : S) (t : ℕ) : ℝ :=
  guardedRobustGain p (fun _ => scaledBiasBinaryValueEstimate p δ)
    (fun _ => δ / 2) M C (0 : Fin 2) h0 s0 t

@[simp] theorem scaledBiasBinaryGain_eq_sub (p : ControllerProblem (Fin 2) S)
    (δ : ℝ) [DecidablePred p.safe] (M C : ℕ)
    (h0 : (0 : Fin 2) ∈ feasible p M C) (s0 : S) (t : ℕ) :
    scaledBiasBinaryGain p δ M C h0 s0 t =
      p.value (scaledBiasBinaryPath p δ M C h0 s0 (t + 1)) -
        p.value (scaledBiasBinaryPath p δ M C h0 s0 t) := rfl

private lemma scaled_bias_gap_iff (x y δ : ℝ) (hδ : 0 < δ) :
    x + δ / 2 ≤ y - δ / 2 ↔ δ⁻¹ * x + 1 / 2 ≤ δ⁻¹ * y - 1 / 2 := by
  have hin : 0 < δ⁻¹ := inv_pos.mpr hδ
  constructor
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h hin.le
    have hl : δ⁻¹ * (x + δ / 2) = δ⁻¹ * x + 1 / 2 := by field_simp
    have hr : δ⁻¹ * (y - δ / 2) = δ⁻¹ * y - 1 / 2 := by field_simp
    rwa [hl, hr] at hmul
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h hδ.le
    have hl : δ * (δ⁻¹ * x + 1 / 2) = x + δ / 2 := by field_simp
    have hr : δ * (δ⁻¹ * y - 1 / 2) = y - δ / 2 := by field_simp
    rwa [hl, hr] at hmul

private theorem estimatedUpgrade_scaled_iff (p : ControllerProblem (Fin 2) S)
    (δ : ℝ) (hδ : 0 < δ) [DecidablePred p.safe] (M C : ℕ) (s : S) :
    estimatedUpgrade p (scaledBiasBinaryValueEstimate p δ) (δ / 2)
        s M C (0 : Fin 2) ↔
      estimatedUpgrade (inverseScaledController p δ)
        (fixedBiasBinaryValueEstimate (inverseScaledController p δ)) (1 / 2)
        s M C (0 : Fin 2) := by
  constructor
  · rintro ⟨a, ha, hmargin⟩
    refine ⟨a, ha, ?_⟩
    have hsc : δ⁻¹ * p.value (p.step (0 : Fin 2) s) + 1 / 2 ≤
        δ⁻¹ * p.value (p.step a s) - 1 / 2 :=
      (scaled_bias_gap_iff _ _ _ hδ).mp (by
        unfold scaledBiasBinaryValueEstimate at hmargin
        linarith only [hmargin])
    unfold fixedBiasBinaryValueEstimate inverseScaledController
    convert hsc using 1; ring
  · rintro ⟨a, ha, hmargin⟩
    refine ⟨a, ha, ?_⟩
    have hnorm : δ⁻¹ * p.value (p.step (0 : Fin 2) s) + 1 / 2 ≤
        δ⁻¹ * p.value (p.step a s) - 1 / 2 := by
      unfold fixedBiasBinaryValueEstimate inverseScaledController at hmargin
      convert hmargin using 1; ring
    have hsc := (scaled_bias_gap_iff (p.value (p.step (0 : Fin 2) s))
      (p.value (p.step a s)) δ hδ).mpr hnorm
    unfold scaledBiasBinaryValueEstimate at ⊢
    linarith only [hsc]

private theorem fixedScaledBiasPath_eq_scaledBiasPath
    (p : ControllerProblem (Fin 2) S) (δ : ℝ) (hδ : 0 < δ)
    [DecidablePred p.safe] (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C)
    (s0 : S) (hid : ∀ s, p.step (0 : Fin 2) s = s) (t : ℕ) :
    fixedBiasBinaryPath (inverseScaledController p δ) M C
      ((feasible_inverseScaledController_iff p δ M C (0 : Fin 2)).mp h0) s0 t =
      scaledBiasBinaryPath p δ M C h0 s0 t := by
  have hid_scaled : ∀ s, (inverseScaledController p δ).step (0 : Fin 2) s = s :=
    hid
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [fixedBiasBinaryPath_succ, scaledBiasBinaryPath_succ, ih]
      by_cases hup : estimatedUpgrade p (scaledBiasBinaryValueEstimate p δ)
          (δ / 2) (scaledBiasBinaryPath p δ M C h0 s0 t) M C (0 : Fin 2)
      · have hup_scaled := (estimatedUpgrade_scaled_iff p δ hδ M C
          (scaledBiasBinaryPath p δ M C h0 s0 t)).mp hup
        rw [twoActionNext_eq_step_one_of_upgrade
          (inverseScaledController p δ)
          (fixedBiasBinaryValueEstimate (inverseScaledController p δ))
          (1 / 2) M C ((feasible_inverseScaledController_iff p δ M C
            (0 : Fin 2)).mp h0) _ hid_scaled (by norm_num) hup_scaled,
          twoActionNext_eq_step_one_of_upgrade p
          (scaledBiasBinaryValueEstimate p δ) (δ / 2) M C h0 _ hid
          (by positivity) hup]
      · have hup_scaled : ¬ estimatedUpgrade (inverseScaledController p δ)
            (fixedBiasBinaryValueEstimate (inverseScaledController p δ))
            (1 / 2) (scaledBiasBinaryPath p δ M C h0 s0 t) M C (0 : Fin 2) := by
          rw [← estimatedUpgrade_scaled_iff p δ hδ M C]
          exact hup
        rw [guardedRobustNext_of_no_upgrade p
          (scaledBiasBinaryValueEstimate p δ) (δ / 2) _ M C
          (0 : Fin 2) h0 hup,
          guardedRobustNext_of_no_upgrade (inverseScaledController p δ)
          (fixedBiasBinaryValueEstimate (inverseScaledController p δ))
          (1 / 2) _ M C (0 : Fin 2) ((feasible_inverseScaledController_iff p δ
            M C (0 : Fin 2)).mp h0) hup_scaled, hid]

private lemma fixedScaledBiasGain_eq_scaledBiasGain
    (p : ControllerProblem (Fin 2) S) (δ : ℝ) (hδ : 0 < δ)
    [DecidablePred p.safe] (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C)
    (s0 : S) (hid : ∀ s, p.step (0 : Fin 2) s = s) (t : ℕ) :
    fixedBiasBinaryGain (inverseScaledController p δ) M C
      ((feasible_inverseScaledController_iff p δ M C (0 : Fin 2)).mp h0) s0 t =
      δ⁻¹ * scaledBiasBinaryGain p δ M C h0 s0 t := by
  rw [fixedBiasBinaryGain_eq_sub, scaledBiasBinaryGain_eq_sub]
  change δ⁻¹ * p.value (fixedBiasBinaryPath (inverseScaledController p δ)
      M C ((feasible_inverseScaledController_iff p δ M C (0 : Fin 2)).mp h0)
      s0 (t + 1)) -
    δ⁻¹ * p.value (fixedBiasBinaryPath (inverseScaledController p δ)
      M C ((feasible_inverseScaledController_iff p δ M C (0 : Fin 2)).mp h0)
      s0 t) = _
  rw [fixedScaledBiasPath_eq_scaledBiasPath p δ hδ M C h0 s0 hid (t + 1),
    fixedScaledBiasPath_eq_scaledBiasPath p δ hδ M C h0 s0 hid t]
  ring

/-- Единичный выигрыш после нормализации — это в точности выигрыш `δ` до неё. -/
theorem scaledBiasBinaryGain_eq_zero_or_delta_le
    (p : ControllerProblem (Fin 2) S) (δ : ℝ) (hδ : 0 < δ)
    [DecidablePred p.safe] (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C)
    (s0 : S) (hid : ∀ s, p.step (0 : Fin 2) s = s) (t : ℕ) :
    scaledBiasBinaryGain p δ M C h0 s0 t = 0 ∨
      δ ≤ scaledBiasBinaryGain p δ M C h0 s0 t := by
  have hid_scaled : ∀ s, (inverseScaledController p δ).step (0 : Fin 2) s = s :=
    hid
  rcases fixedBiasBinaryGain_eq_zero_or_one_le
    (inverseScaledController p δ) M C
      ((feasible_inverseScaledController_iff p δ M C (0 : Fin 2)).mp h0)
      s0 hid_scaled t with hzero | hone
  · left
    have hg := hzero
    rw [fixedScaledBiasGain_eq_scaledBiasGain p δ hδ M C h0 s0 hid t] at hg
    exact (mul_eq_zero.mp hg).resolve_left (inv_ne_zero (ne_of_gt hδ))
  · right
    rw [fixedScaledBiasGain_eq_scaledBiasGain p δ hδ M C h0 s0 hid t] at hone
    have hmul := mul_le_mul_of_nonneg_left hone hδ.le
    calc
      δ = δ * 1 := by ring
      _ ≤ δ * (δ⁻¹ * scaledBiasBinaryGain p δ M C h0 s0 t) := hmul
      _ = scaledBiasBinaryGain p δ M C h0 s0 t := by field_simp

/-- Строго положительные исходные выигрыши пути с масштабированным порогом. -/
noncomputable def scaledBiasBinaryProgressCount
    (p : ControllerProblem (Fin 2) S) (δ : ℝ) [DecidablePred p.safe]
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C) (s0 : S) (T : ℕ) : ℕ := by
  classical
  exact {t ∈ Finset.range T | 0 < scaledBiasBinaryGain p δ M C h0 s0 t}.card

@[simp] theorem scaledBiasBinaryProgressCount_succ
    (p : ControllerProblem (Fin 2) S) (δ : ℝ) [DecidablePred p.safe]
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C) (s0 : S) (T : ℕ) :
    scaledBiasBinaryProgressCount p δ M C h0 s0 (T + 1) =
      scaledBiasBinaryProgressCount p δ M C h0 s0 T +
        if 0 < scaledBiasBinaryGain p δ M C h0 s0 T then 1 else 0 := by
  have hcard : ∀ N : ℕ,
      scaledBiasBinaryProgressCount p δ M C h0 s0 N =
        ∑ t ∈ Finset.range N,
          if 0 < scaledBiasBinaryGain p δ M C h0 s0 t then 1 else 0 := by
    intro N
    unfold scaledBiasBinaryProgressCount
    exact (Finset.sum_boole
      (fun t => 0 < scaledBiasBinaryGain p δ M C h0 s0 t) (Finset.range N)).symm
  rw [hcard (T + 1), hcard T, Finset.sum_range_succ]

private theorem fixedScaledBiasCount_eq_scaledCount
    (p : ControllerProblem (Fin 2) S) (δ : ℝ) (hδ : 0 < δ)
    [DecidablePred p.safe] (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C)
    (s0 : S) (hid : ∀ s, p.step (0 : Fin 2) s = s) (T : ℕ) :
    fixedBiasBinaryProgressCount (inverseScaledController p δ) M C
      ((feasible_inverseScaledController_iff p δ M C (0 : Fin 2)).mp h0) s0 T =
      scaledBiasBinaryProgressCount p δ M C h0 s0 T := by
  classical
  unfold fixedBiasBinaryProgressCount scaledBiasBinaryProgressCount
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro t _ht
  rw [fixedScaledBiasGain_eq_scaledBiasGain p δ hδ M C h0 s0 hid t]
  exact mul_pos_iff_of_pos_left (inv_pos.mpr hδ)

private theorem fixedScaledBiasPath_upper
    (p : ControllerProblem (Fin 2) S) (δ : ℝ) (hδ : 0 < δ)
    [DecidablePred p.safe] (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C)
    (s0 : S) (hid : ∀ s, p.step (0 : Fin 2) s = s) (B : ℝ)
    (hB : ∀ t, p.value (scaledBiasBinaryPath p δ M C h0 s0 t) ≤ B) :
    ∀ t, (inverseScaledController p δ).value
      (fixedBiasBinaryPath (inverseScaledController p δ) M C
      ((feasible_inverseScaledController_iff p δ M C (0 : Fin 2)).mp h0) s0 t) ≤
        δ⁻¹ * B := by
  intro t
  change δ⁻¹ * p.value
    (fixedBiasBinaryPath (inverseScaledController p δ) M C
      ((feasible_inverseScaledController_iff p δ M C (0 : Fin 2)).mp h0) s0 t) ≤ δ⁻¹ * B
  rw [fixedScaledBiasPath_eq_scaledBiasPath p δ hδ M C h0 s0 hid t]
  exact mul_le_mul_of_nonneg_left (hB t) (inv_nonneg.mpr hδ.le)

/-- Оценка числа единичных выигрышей, нормированная на положительный порог `δ`. -/
theorem scaledBiasBinaryProgressCount_mul_le
    (p : ControllerProblem (Fin 2) S) (δ : ℝ) (hδ : 0 < δ)
    [DecidablePred p.safe] (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C)
    (s0 : S) (hid : ∀ s, p.step (0 : Fin 2) s = s) (B : ℝ)
    (hB : ∀ t, p.value (scaledBiasBinaryPath p δ M C h0 s0 t) ≤ B) (T : ℕ) :
    δ * (scaledBiasBinaryProgressCount p δ M C h0 s0 T : ℝ) ≤
      B - p.value (scaledBiasBinaryPath p δ M C h0 s0 0) := by
  rw [← fixedScaledBiasCount_eq_scaledCount p δ hδ M C h0 s0 hid T]
  have hcount := fixedBiasBinaryProgressCount_le
    (inverseScaledController p δ) M C
      ((feasible_inverseScaledController_iff p δ M C (0 : Fin 2)).mp h0) s0 hid (δ⁻¹ * B)
    (fixedScaledBiasPath_upper p δ hδ M C h0 s0 hid B hB) T
  have hmul := mul_le_mul_of_nonneg_left hcount hδ.le
  calc
    δ * (fixedBiasBinaryProgressCount (inverseScaledController p δ)
        M C ((feasible_inverseScaledController_iff p δ M C (0 : Fin 2)).mp h0)
        s0 T : ℝ) ≤ δ * (δ⁻¹ * B -
          (inverseScaledController p δ).value
            (fixedBiasBinaryPath (inverseScaledController p δ) M C
      ((feasible_inverseScaledController_iff p δ M C (0 : Fin 2)).mp h0) s0 0)) := hmul
    _ = B - p.value (scaledBiasBinaryPath p δ M C h0 s0 0) := by
      simp only [fixedBiasBinaryPath_zero, scaledBiasBinaryPath_zero,
        inverseScaledController]
      field_simp

/-- Соответствующая форма оценки конечного числа через деление. -/
theorem scaledBiasBinaryProgressCount_le_div
    (p : ControllerProblem (Fin 2) S) (δ : ℝ) (hδ : 0 < δ)
    [DecidablePred p.safe] (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C)
    (s0 : S) (hid : ∀ s, p.step (0 : Fin 2) s = s) (B : ℝ)
    (hB : ∀ t, p.value (scaledBiasBinaryPath p δ M C h0 s0 t) ≤ B) (T : ℕ) :
    (scaledBiasBinaryProgressCount p δ M C h0 s0 T : ℝ) ≤
      (B - p.value (scaledBiasBinaryPath p δ M C h0 s0 0)) / δ := by
  apply (le_div_iff₀ hδ).mpr
  rw [mul_comm]
  exact scaledBiasBinaryProgressCount_mul_le p δ hδ M C h0 s0 hid B hB T

/-- Разрыв качества ниже `δ` замораживает каждого защищённого преемника. -/
theorem scaledBiasBinaryPath_forall_eq_of_gap_lt_delta
    (p : ControllerProblem (Fin 2) S) (δ : ℝ) (hδ : 0 < δ)
    [DecidablePred p.safe] (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C)
    (s0 : S) (hid : ∀ s, p.step (0 : Fin 2) s = s) (B : ℝ)
    (hB : ∀ t, p.value (scaledBiasBinaryPath p δ M C h0 s0 t) ≤ B)
    (hsmall : B - p.value (scaledBiasBinaryPath p δ M C h0 s0 0) < δ) :
    ∀ t, scaledBiasBinaryPath p δ M C h0 s0 t = s0 := by
  intro t
  rw [← fixedScaledBiasPath_eq_scaledBiasPath p δ hδ M C h0 s0 hid t]
  apply fixedBiasBinaryPath_forall_eq_of_gap_lt_one
    (inverseScaledController p δ) M C
      ((feasible_inverseScaledController_iff p δ M C (0 : Fin 2)).mp h0) s0 hid (δ⁻¹ * B)
    (fixedScaledBiasPath_upper p δ hδ M C h0 s0 hid B hB)
  change δ⁻¹ * B - δ⁻¹ * p.value
    (fixedBiasBinaryPath (inverseScaledController p δ) M C
      ((feasible_inverseScaledController_iff p δ M C (0 : Fin 2)).mp h0) s0 0) < 1
  rw [fixedScaledBiasPath_eq_scaledBiasPath p δ hδ M C h0 s0 hid 0,
    scaledBiasBinaryPath_zero]
  calc
    δ⁻¹ * B - δ⁻¹ * p.value s0 = δ⁻¹ * (B - p.value s0) := by ring
    _ < δ⁻¹ * δ := mul_lt_mul_of_pos_left (by simpa using hsmall) (inv_pos.mpr hδ)
    _ = 1 := by field_simp

/-- В конце концов каждый преемник по масштабированному порогу сохраняет состояние целиком. -/
theorem scaledBiasBinaryPath_eventually_succ_eq
    (p : ControllerProblem (Fin 2) S) (δ : ℝ) (hδ : 0 < δ)
    [DecidablePred p.safe] (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C)
    (s0 : S) (hid : ∀ s, p.step (0 : Fin 2) s = s) (B : ℝ)
    (hB : ∀ t, p.value (scaledBiasBinaryPath p δ M C h0 s0 t) ≤ B) :
    ∃ N, ∀ t ≥ N, scaledBiasBinaryPath p δ M C h0 s0 (t + 1) =
      scaledBiasBinaryPath p δ M C h0 s0 t := by
  obtain ⟨N, hN⟩ := fixedBiasBinaryPath_eventually_succ_eq
    (inverseScaledController p δ) M C
      ((feasible_inverseScaledController_iff p δ M C (0 : Fin 2)).mp h0) s0 hid (δ⁻¹ * B)
    (fixedScaledBiasPath_upper p δ hδ M C h0 s0 hid B hB)
  refine ⟨N, fun t ht => ?_⟩
  rw [← fixedScaledBiasPath_eq_scaledBiasPath p δ hδ M C h0 s0 hid (t + 1),
    ← fixedScaledBiasPath_eq_scaledBiasPath p δ hδ M C h0 s0 hid t]
  exact hN t ht

/-- Путь с масштабированным порогом в итоге равен одному из своих состояний в конечный момент. -/
theorem scaledBiasBinaryPath_eventually_eq
    (p : ControllerProblem (Fin 2) S) (δ : ℝ) (hδ : 0 < δ)
    [DecidablePred p.safe] (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C)
    (s0 : S) (hid : ∀ s, p.step (0 : Fin 2) s = s) (B : ℝ)
    (hB : ∀ t, p.value (scaledBiasBinaryPath p δ M C h0 s0 t) ≤ B) :
    ∃ N, ∀ t ≥ N, scaledBiasBinaryPath p δ M C h0 s0 t =
      scaledBiasBinaryPath p δ M C h0 s0 N := by
  obtain ⟨N, hN⟩ := fixedBiasBinaryPath_eventually_eq
    (inverseScaledController p δ) M C
      ((feasible_inverseScaledController_iff p δ M C (0 : Fin 2)).mp h0) s0 hid (δ⁻¹ * B)
    (fixedScaledBiasPath_upper p δ hδ M C h0 s0 hid B hB)
  refine ⟨N, fun t ht => ?_⟩
  rw [← fixedScaledBiasPath_eq_scaledBiasPath p δ hδ M C h0 s0 hid t,
    ← fixedScaledBiasPath_eq_scaledBiasPath p δ hδ M C h0 s0 hid N]
  exact hN t ht

/-- При любой заданной топологии состояний сходимость следует из постоянства. -/
theorem scaledBiasBinaryPath_tendsto_eventual_value [TopologicalSpace S]
    (p : ControllerProblem (Fin 2) S) (δ : ℝ) (hδ : 0 < δ)
    [DecidablePred p.safe] (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C)
    (s0 : S) (hid : ∀ s, p.step (0 : Fin 2) s = s) (B : ℝ)
    (hB : ∀ t, p.value (scaledBiasBinaryPath p δ M C h0 s0 t) ≤ B) :
    ∃ N, Tendsto (scaledBiasBinaryPath p δ M C h0 s0) atTop
      (𝓝 (scaledBiasBinaryPath p δ M C h0 s0 N)) := by
  obtain ⟨N, hN⟩ := fixedBiasBinaryPath_tendsto_eventual_value
    (inverseScaledController p δ) M C
      ((feasible_inverseScaledController_iff p δ M C (0 : Fin 2)).mp h0) s0 hid (δ⁻¹ * B)
    (fixedScaledBiasPath_upper p δ hδ M C h0 s0 hid B hB)
  refine ⟨N, ?_⟩
  have hfun : fixedBiasBinaryPath (inverseScaledController p δ) M C
      ((feasible_inverseScaledController_iff p δ M C (0 : Fin 2)).mp h0) s0 =
      scaledBiasBinaryPath p δ M C h0 s0 := by
    funext t
    exact fixedScaledBiasPath_eq_scaledBiasPath p δ hδ M C h0 s0 hid t
  rw [hfun] at hN
  exact hN

/-- Улучшение при положительном пороге выбирает действие один. -/
theorem scaledBiasBinaryPath_succ_eq_step_one_of_upgrade
    (p : ControllerProblem (Fin 2) S) (δ : ℝ) (hδ : 0 < δ)
    [DecidablePred p.safe] (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C)
    (s0 : S) (hid : ∀ s, p.step (0 : Fin 2) s = s) (t : ℕ)
    (hup : estimatedUpgrade p (scaledBiasBinaryValueEstimate p δ) (δ / 2)
      (scaledBiasBinaryPath p δ M C h0 s0 t) M C (0 : Fin 2)) :
    scaledBiasBinaryPath p δ M C h0 s0 (t + 1) =
      p.step (1 : Fin 2) (scaledBiasBinaryPath p δ M C h0 s0 t) := by
  rw [scaledBiasBinaryPath_succ]
  exact twoActionNext_eq_step_one_of_upgrade p
    (scaledBiasBinaryValueEstimate p δ) (δ / 2) M C h0 _ hid
    (by positivity) hup

/-- Пороговое улучшение также делает фактический выигрыш пути строго положительным. -/
theorem scaledBiasBinaryGain_pos_of_upgrade
    (p : ControllerProblem (Fin 2) S) (δ : ℝ) (hδ : 0 < δ)
    [DecidablePred p.safe] (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C)
    (s0 : S) (hid : ∀ s, p.step (0 : Fin 2) s = s) (t : ℕ)
    (hup : estimatedUpgrade p (scaledBiasBinaryValueEstimate p δ) (δ / 2)
      (scaledBiasBinaryPath p δ M C h0 s0 t) M C (0 : Fin 2)) :
    0 < scaledBiasBinaryGain p δ M C h0 s0 t := by
  have hup := hup
  obtain ⟨_, hmargin⟩ := twoActionUpgrade_spec p
    (scaledBiasBinaryValueEstimate p δ) (δ / 2) M C _ hid (by positivity) hup
  rw [scaledBiasBinaryGain_eq_sub,
    scaledBiasBinaryPath_succ_eq_step_one_of_upgrade p δ hδ M C h0 s0 hid t hup]
  unfold scaledBiasBinaryValueEstimate at hmargin
  rw [hid] at hmargin
  linarith only [hmargin, hδ]

/-- Строго положительный выигрыш влечёт шаг действием один. -/
theorem scaledBiasBinaryPath_succ_eq_step_one_of_gain_pos
    (p : ControllerProblem (Fin 2) S) (δ : ℝ) (hδ : 0 < δ)
    [DecidablePred p.safe] (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C)
    (s0 : S) (hid : ∀ s, p.step (0 : Fin 2) s = s) (t : ℕ)
    (hpos : 0 < scaledBiasBinaryGain p δ M C h0 s0 t) :
    scaledBiasBinaryPath p δ M C h0 s0 (t + 1) =
      p.step (1 : Fin 2) (scaledBiasBinaryPath p δ M C h0 s0 t) := by
  classical
  by_cases hup : estimatedUpgrade p (scaledBiasBinaryValueEstimate p δ)
      (δ / 2) (scaledBiasBinaryPath p δ M C h0 s0 t) M C (0 : Fin 2)
  · exact scaledBiasBinaryPath_succ_eq_step_one_of_upgrade
      p δ hδ M C h0 s0 hid t hup
  · exfalso
    rw [scaledBiasBinaryGain_eq_sub] at hpos
    rw [scaledBiasBinaryPath_succ,
      guardedRobustNext_of_no_upgrade p (scaledBiasBinaryValueEstimate p δ)
        (δ / 2) _ M C (0 : Fin 2) h0 hup, hid, sub_self] at hpos
    exact lt_irrefl 0 hpos

/-- Порог, равный единице, в точности восстанавливает старый путь с фиксированным смещением. -/
theorem fixedBiasBinaryPath_eq_scaled_one
    (p : ControllerProblem (Fin 2) S) [DecidablePred p.safe]
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C) (s0 : S) :
    fixedBiasBinaryPath p M C h0 s0 =
      scaledBiasBinaryPath p 1 M C h0 s0 := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [fixedBiasBinaryPath_succ, scaledBiasBinaryPath_succ, ih]
      have hval : fixedBiasBinaryValueEstimate p =
          scaledBiasBinaryValueEstimate p 1 := by
        funext s
        unfold fixedBiasBinaryValueEstimate scaledBiasBinaryValueEstimate
        norm_num
      rw [hval]

/-- Порог, равный единице, восстанавливает старый выигрыш, не меняя его определения. -/
theorem fixedBiasBinaryGain_eq_scaled_one
    (p : ControllerProblem (Fin 2) S) [DecidablePred p.safe]
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C) (s0 : S) (t : ℕ) :
    fixedBiasBinaryGain p M C h0 s0 t =
      scaledBiasBinaryGain p 1 M C h0 s0 t := by
  rw [fixedBiasBinaryGain_eq_sub, scaledBiasBinaryGain_eq_sub]
  simp only [fixedBiasBinaryPath_eq_scaled_one]

/-- Порог, равный единице, сохраняет точный фильтр строгой положительности и число. -/
theorem fixedBiasBinaryProgressCount_eq_scaled_one
    (p : ControllerProblem (Fin 2) S) [DecidablePred p.safe]
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C) (s0 : S) (T : ℕ) :
    fixedBiasBinaryProgressCount p M C h0 s0 T =
      scaledBiasBinaryProgressCount p 1 M C h0 s0 T := by
  classical
  unfold fixedBiasBinaryProgressCount scaledBiasBinaryProgressCount
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro t _ht
  rw [fixedBiasBinaryGain_eq_sub, scaledBiasBinaryGain_eq_sub]
  simp only [fixedBiasBinaryPath_eq_scaled_one]

/-- Общий конечный телескоп положительных выигрышей для объявленного поля FLOP
`TrainState`. Вызывающий должен доказать фактический прирост действия-единицы; ничего
о вычислениях оценщика, времени wall-clock или физической работе не выводится. -/
theorem scaledBiasBinaryTrainPath_flops_eq
    {n a r c k : ℕ} (p : ControllerProblem (Fin 2) (Hagi.State.TrainState n a r c k))
    (δ : ℝ) (hδ : 0 < δ) [DecidablePred p.safe]
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C)
    (s0 : Hagi.State.TrainState n a r c k)
    (hid : ∀ s, p.step (0 : Fin 2) s = s) (opCost : ℝ)
    (hpositive : ∀ t, 0 < scaledBiasBinaryGain p δ M C h0 s0 t →
      (p.step (1 : Fin 2) (scaledBiasBinaryPath p δ M C h0 s0 t)).res.flops =
        (scaledBiasBinaryPath p δ M C h0 s0 t).res.flops + opCost)
    (T : ℕ) :
    (scaledBiasBinaryPath p δ M C h0 s0 T).res.flops =
      s0.res.flops + opCost * (scaledBiasBinaryProgressCount p δ M C h0 s0 T : ℝ) := by
  classical
  induction T with
  | zero => simp only [scaledBiasBinaryPath_zero, scaledBiasBinaryProgressCount,
      Finset.range_zero, Finset.filter_empty, Finset.card_empty, Nat.cast_zero,
      mul_zero, add_zero]
  | succ T ih =>
      by_cases hpos : 0 < scaledBiasBinaryGain p δ M C h0 s0 T
      · have hsucc := scaledBiasBinaryPath_succ_eq_step_one_of_gain_pos
          p δ hδ M C h0 s0 hid T hpos
        rw [hsucc, hpositive T hpos, ih, scaledBiasBinaryProgressCount_succ,
          Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_eq_left hpos]
        ring
      · have hzero : scaledBiasBinaryGain p δ M C h0 s0 T = 0 := by
          rcases scaledBiasBinaryGain_eq_zero_or_delta_le
            p δ hδ M C h0 s0 hid T with hzero | hpositive
          · exact hzero
          · exact False.elim (hpos (lt_of_lt_of_le hδ hpositive))
        have hnoup : ¬ estimatedUpgrade p (scaledBiasBinaryValueEstimate p δ)
            (δ / 2) (scaledBiasBinaryPath p δ M C h0 s0 T) M C (0 : Fin 2) := by
          intro hup
          exact hpos (scaledBiasBinaryGain_pos_of_upgrade p δ hδ M C h0 s0 hid T hup)
        rw [scaledBiasBinaryPath_succ,
          guardedRobustNext_of_no_upgrade p (scaledBiasBinaryValueEstimate p δ)
            (δ / 2) _ M C (0 : Fin 2) h0 hnoup, hid,
          ih, scaledBiasBinaryProgressCount_succ,
          Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
          ite_eq_right hpos, add_zero]

/-- Если фактические значения неположительны, а данная стоимость неотрицательна,
общий телескоп положительных выигрышей ограничен `(opCost / δ) * -value(s0)`.
Это оценка учёта только для принятых переходов. -/
theorem scaledBiasBinaryTrainPath_flops_le_of_value_nonpos
    {n a r c k : ℕ} (p : ControllerProblem (Fin 2) (Hagi.State.TrainState n a r c k))
    (δ : ℝ) (hδ : 0 < δ) [DecidablePred p.safe]
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C)
    (s0 : Hagi.State.TrainState n a r c k)
    (hid : ∀ s, p.step (0 : Fin 2) s = s) (opCost : ℝ) (hcost : 0 ≤ opCost)
    (hvalue : ∀ s, p.value s ≤ 0)
    (hpositive : ∀ t, 0 < scaledBiasBinaryGain p δ M C h0 s0 t →
      (p.step (1 : Fin 2) (scaledBiasBinaryPath p δ M C h0 s0 t)).res.flops =
        (scaledBiasBinaryPath p δ M C h0 s0 t).res.flops + opCost)
    (T : ℕ) :
    (scaledBiasBinaryPath p δ M C h0 s0 T).res.flops ≤
      s0.res.flops + (opCost / δ) * (-p.value s0) := by
  rw [scaledBiasBinaryTrainPath_flops_eq p δ hδ M C h0 s0 hid opCost hpositive T]
  have hcount := scaledBiasBinaryProgressCount_le_div p δ hδ M C h0 s0 hid 0
    (fun t => hvalue (scaledBiasBinaryPath p δ M C h0 s0 t)) T
  rw [scaledBiasBinaryPath_zero] at hcount
  calc
    s0.res.flops + opCost * (scaledBiasBinaryProgressCount p δ M C h0 s0 T : ℝ) ≤
        s0.res.flops + opCost * ((0 - p.value s0) / δ) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hcount hcost) _
    _ = s0.res.flops + (opCost / δ) * (-p.value s0) := by ring

end Hagi.Unified.FixedBiasBinaryProgress
set_option linter.style.header false

