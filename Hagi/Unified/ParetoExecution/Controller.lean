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
import Hagi.Unified.ParetoExecution.Selection
import Mathlib.Data.List.MinMax
set_option linter.style.header false

set_option linter.style.header false

/-!
# ParetoLogit — конечный Pareto-контроллер на реальной
скалярной логистической цели

Мост между конечным контроллером над РЕАЛЬНЫМИ преемниками и
робастным отбором с ограниченной ошибкой оценки (Selection.lean) и
точной логистической сертификацией LogitCert (`logitCE`,
`descent_step_strict`, `logitStepCertExact`, `certified_loop`):

* `logitProblem eta` — конечная задача `Fin 2 → ℝ` с целью
  `-logitCE`: действие 0 — тождественный шаг, действие 1 —
  РЕАЛЬНЫЙ градиентный шаг `w + eta/(1+exp w)`; память и
  операции — явные модельные единицы (индексы `Fin 2`);
  безопасность каждого действия — фактическое неувеличение CE
  на всех скалярных состояниях (для действия 1 — строгий
  спуск при `eta > 0`, для действия 0 — тождество).
* `logit_selectedNext` — при допустимости обоих действий
  выбранный преемник РОВНО реальный шаг обновления для любого
  состояния и любого `eta > 0`; базовое тождественное действие
  исключается именно строгим улучшением CE.
* `logitEstimate` — детерминированный пессимистичный
  оцениватель `-logitCE w - 1/2` с ТОЧНОЙ ошибкой `1/2`;
  робастный отбор по нему всё равно исполняет реальный шаг
  (порядок оценок совпадает с порядком истинных значений).
  Это НЕ стохастическая калибровка, НЕ IID-модель и НЕ гарантия
  для произвольных искажённых оценок за пределами границы.
* `logit_budget_loop` — многошаговый бюджетный сертификат
  через существующий `certified_loop`/`certified_loop_all`/
  `certified_loop_strict` (без дублирующей индукции):
  полы качества на всех состояниях, точный телескоп CE-спусков,
  неотрицательный остаточный бюджет, строгий спуск при `n ≥ 1`.
* `logit_quadratic_bound` — квадратичная гарантия спуска из
  СУЩЕСТВУЮЩЕЙ `logitCE_trajectory_bound` (без второго
  телескопа) при ограниченных шагах `0 < eta t ≤ 2`.

Все утверждения — о данной одномерной one-example модели и
данном конечном семействе действий; это не глобально
оптимальная скорость обучения, не оптимальный нейрооптимизатор,
не минимальное число операций и не общая теория сходимости.
-/

namespace Hagi.Unified.ParetoLogit

open Hagi.Model Hagi.Unified.ParetoExecution Hagi.Unified.LogitCert
  Hagi.Unified.LinkedQVec Hagi.Unified.CertifiedLoop

/-! ### Конечная задача управления с реальной целью `-logitCE` -/

/-- Реальный преемник: действие 1 исполняет точный скалярный
градиентный шаг `w + eta/(1 + exp w)`, действие 0 — тождество. -/
noncomputable def logitStepFun (eta : ℝ) (a : Fin 2) (w : ℝ) : ℝ :=
  if a = 1 then w + eta / (1 + Real.exp w) else w

@[simp] theorem logitStepFun_zero (eta : ℝ) (w : ℝ) :
    logitStepFun eta 0 w = w := by
  simp [logitStepFun]

@[simp] theorem logitStepFun_one (eta : ℝ) (w : ℝ) :
    logitStepFun eta 1 w = w + eta / (1 + Real.exp w) := by
  simp [logitStepFun]

/-- Безопасность действия — ФАКТИЧЕСКОЕ неувеличение CE
преемника на всех скалярных состояниях (не безусловное
`True`): для действия 1 это строгий спуск при `eta > 0`,
для действия 0 — тождество. -/
def logitSafe (eta : ℝ) (a : Fin 2) : Prop :=
  ∀ w : ℝ, logitCE (logitStepFun eta a w) ≤ logitCE w

theorem logitSafe_zero (eta : ℝ) : logitSafe eta 0 := by
  intro w
  rw [logitStepFun_zero]

theorem logitSafe_one (eta : ℝ) (heta : 0 < eta) : logitSafe eta 1 := by
  intro w
  exact le_of_lt (descent_step_strict w eta heta)

/-- Именованный некомпьютабельный DecidablePred-инстанс
безопасности (через Classical.propDecidable). -/
noncomputable instance logitSafeDecidable (eta : ℝ) :
    DecidablePred (logitSafe eta) :=
  fun _ => Classical.propDecidable _

/-- Конечная задача управления over `Fin 2` и скалярного состояния:
цель в точности `-logitCE`, шаг — реальный преемник модели,
память/операции — явные модельные единицы (счётчики индексов). -/
noncomputable def logitProblem (eta : ℝ) : ControllerProblem (Fin 2) ℝ where
  value := fun w => -logitCE w
  step := logitStepFun eta
  memory := fun a => a.val
  operations := fun a => 2 * a.val
  safe := logitSafe eta

noncomputable instance logitProblemSafeDecidable (eta : ℝ) :
    DecidablePred (logitProblem eta).safe :=
  fun _ => Classical.propDecidable _

@[simp] theorem logitProblem_value (eta w : ℝ) :
    (logitProblem eta).value w = -logitCE w := rfl

@[simp] theorem logitProblem_step (eta : ℝ) (a : Fin 2) (w : ℝ) :
    (logitProblem eta).step a w = logitStepFun eta a w := rfl

/-- Допустимость тождественного действия при любых лимитах. -/
theorem logit_feasible_zero (eta : ℝ) (M C : ℕ) :
    (0 : Fin 2) ∈ feasible (logitProblem eta) M C := by
  refine mem_feasible.mpr ⟨logitSafe_zero eta, ?_, ?_⟩ <;>
    simp [logitProblem]

/-- Допустимость реального шага обновления при `eta > 0` и
достаточных лимитах (память 1, операции 2 — модельные
единицы действия 1). -/
theorem logit_feasible_one (eta : ℝ) (heta : 0 < eta) (M C : ℕ)
    (hM : 1 ≤ M) (hC : 2 ≤ C) :
    (1 : Fin 2) ∈ feasible (logitProblem eta) M C := by
  refine mem_feasible.mpr ⟨logitSafe_one eta heta, ?_, ?_⟩ <;>
    simp [logitProblem] <;> omega

/-! ### Точный отбор: преемник — реальный шаг обновления -/

/-- При допустимости обоих действий выбранный преемник РОВНО
реальный шаг `w + eta/(1+exp w)` для ЛЮБОГО состояния `w` и
любого `eta > 0`. Базовое тождественное действие исключается
именно строгим улучшением CE (`descent_step_strict`), а не
схемой перебора. Утверждение — о данном конечном семействе,
не о глобально оптимальной скорости обучения. -/
theorem logit_selection_eq_one (eta : ℝ) (heta : 0 < eta) (w : ℝ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (logitProblem eta) M C)
    (h1 : (1 : Fin 2) ∈ feasible (logitProblem eta) M C) :
    selection (logitProblem eta) w M C 0 h0 = 1 := by
  apply selection_eq_one_of_value_lt (logitProblem eta) w M C h0 h1
  simp only [logitProblem_value, logitProblem_step, logitStepFun_zero,
    logitStepFun_one]
  have hdesc := descent_step_strict w eta heta
  linarith

/-- Выбранный преемник равен точному реальному шагу
обновления — при всех ресурсных предпосылках, оставшихся
видимыми (`h0`, `h1`). -/
theorem logit_selectedNext (eta : ℝ) (heta : 0 < eta) (w : ℝ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (logitProblem eta) M C)
    (h1 : (1 : Fin 2) ∈ feasible (logitProblem eta) M C) :
    selectedNext (logitProblem eta) w M C 0 h0
      = w + eta / (1 + Real.exp w) := by
  unfold selectedNext
  rw [logit_selection_eq_one eta heta w M C h0 h1]
  exact logitStepFun_one eta w

/-- Выбранный преемник строго снижает CE (одношаговый отбор
качества общего вида — по любому состоянию, не только по
константному). -/
theorem logit_selected_strict (eta : ℝ) (heta : 0 < eta) (w : ℝ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (logitProblem eta) M C)
    (h1 : (1 : Fin 2) ∈ feasible (logitProblem eta) M C) :
    logitCE (selectedNext (logitProblem eta) w M C 0 h0) < logitCE w := by
  rw [logit_selectedNext eta heta w M C h0 h1]
  exact descent_step_strict w eta heta

/-! ### Робастный отбор с детерминированным пессимистичным
оценивателем (ошибка ровно 1/2; не стохастика и не IID) -/

/-- Оцениватель: истинная цель плюс постоянный
пессимистичный сдвиг `-1/2`. Детерминированная функция
состояния; НЕ стохастическая уверенность и НЕ выборка. -/
noncomputable def logitEstimate (w : ℝ) : ℝ := -logitCE w - 1 / 2

/-- Абсолютная ошибка оценивателя ТОЧНО равна `1/2` в каждом
состоянии. -/
theorem logitEstimate_error (w : ℝ) :
    |-logitCE w - logitEstimate w| = 1 / 2 := by
  unfold logitEstimate
  norm_num

/-- Ошибка оценивателя ровно `1/2` на всех преемниках всех
действий задачи (конечное семейство). -/
theorem logitEstimate_error_action (eta : ℝ) (a : Fin 2) (w : ℝ) :
    |(logitProblem eta).value ((logitProblem eta).step a w)
      - logitEstimate ((logitProblem eta).step a w)| = 1 / 2 :=
  logitEstimate_error _

/-- При допустимости обоих действий робастный отбор по
оценивателю с постоянным сдвигом снова исполняет РЕАЛЬНЫЙ
шаг обновления: порядок оценок совпадает с порядком истинных
значений цели. -/
theorem logit_robust_selection_eq_one (eta : ℝ) (heta : 0 < eta)
    (w : ℝ) (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (logitProblem eta) M C)
    (h1 : (1 : Fin 2) ∈ feasible (logitProblem eta) M C) :
    selection (withEstimatedValue (logitProblem eta) logitEstimate)
      w M C 0 ((mem_feasible_withEstimatedValue _ _).mpr h0) = 1 := by
  have hm0 : (0 : Fin 2) ∈ feasible
      (withEstimatedValue (logitProblem eta) logitEstimate) M C :=
    (mem_feasible_withEstimatedValue _ _).mpr h0
  apply selection_eq_one_of_value_lt
    (withEstimatedValue (logitProblem eta) logitEstimate) w M C hm0
    ((mem_feasible_withEstimatedValue _ _).mpr h1)
  change logitEstimate ((logitProblem eta).step 0 w) <
    logitEstimate ((logitProblem eta).step 1 w)
  simp only [logitProblem_step, logitStepFun_zero, logitStepFun_one]
  unfold logitEstimate
  have hdesc := descent_step_strict w eta heta
  linarith

/-- Робастный преемник — реальный скалярный шаг обновления,
следовательно строгий спуск CE. -/
theorem logit_robustNext (eta : ℝ) (heta : 0 < eta) (w : ℝ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (logitProblem eta) M C)
    (h1 : (1 : Fin 2) ∈ feasible (logitProblem eta) M C) :
    robustNext (logitProblem eta) logitEstimate w M C 0 h0
      = w + eta / (1 + Real.exp w) := by
  have hsel := logit_robust_selection_eq_one eta heta w M C h0 h1
  change (withEstimatedValue (logitProblem eta) logitEstimate).step
    (selection (withEstimatedValue (logitProblem eta) logitEstimate) w M C 0
      ((mem_feasible_withEstimatedValue _ _).mpr h0)) w = _
  rw [hsel]
  exact logitStepFun_one eta w

theorem logit_robust_strict (eta : ℝ) (heta : 0 < eta) (w : ℝ)
    (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible (logitProblem eta) M C)
    (h1 : (1 : Fin 2) ∈ feasible (logitProblem eta) M C) :
    logitCE (robustNext (logitProblem eta) logitEstimate w M C 0 h0)
      < logitCE w := by
  rw [logit_robustNext eta heta w M C h0 h1]
  exact descent_step_strict w eta heta

/-- При нулевых лимитах единственно допустимо тождественное
действие: робастный запасной итог — исходное состояние
(независимо от оценивателя; за пределами этих явных лимитов
неубывание базы для произвольных искажённых оценок НЕ
выводится). -/
theorem logit_robustNext_fallback (eta : ℝ) (w : ℝ) :
    robustNext (logitProblem eta) logitEstimate w 0 0 0
      (logit_feasible_zero eta 0 0) = w := by
  refine robustNext_fallback (logitProblem eta) logitEstimate w 0 0 0
    (logit_feasible_zero eta 0 0) ?_ ?_
  · intro a ha hm
    have hlt : a.val < 2 := a.isLt
    have hne : a.val ≠ 0 := fun h => ha (Fin.ext h)
    have h1 := (mem_feasible.mp hm).2.1
    simp only [logitProblem] at h1
    omega
  · rw [logitProblem_step]
    exact logitStepFun_zero eta w

/-! ### Многошаговый бюджетный сертификат через certified_loop -/

/-- Локальная (действительно используемая) индукция: из
точного бюджетного телескопа и пошаговых ограничений `eta t ≤ b t`
бюджет неотрицателен на всей цепочке `t ≤ n`. -/
theorem logit_budget_nonneg {n : ℕ} {b eta : ℕ → ℝ} (hb0 : 0 ≤ b 0)
    (htel : ∀ t < n, b (t + 1) = b t - eta t)
    (hle : ∀ t < n, eta t ≤ b t) : ∀ t ≤ n, 0 ≤ b t := by
  intro t
  induction t with
  | zero => intro _; exact hb0
  | succ t ih =>
    intro ht
    have htn : t < n := by omega
    have hbt : 0 ≤ b t := ih (by omega)
    rw [htel t htn]
    have := hle t htn
    linarith

/-- Пошаговый сертификат цепочки: реальный переход
`w t → w (t+1)` с точным фактическим спуском, тратой бюджета
`eta t`, нулевым риском и полами `logitCE ≥ 0` (floor 0 на всех
пяти каналах `logitMeasured`). riskLim = 0 равномерно по цепочке. -/
noncomputable def logitTrajCert (n : ℕ) (w eta b : ℕ → ℝ)
    (hrec : ∀ t < n, w (t + 1) = w t + eta t / (1 + Real.exp (w t)))
    (hpos : ∀ t < n, 0 < eta t)
    (hbnn : ∀ t ≤ n, 0 ≤ b t)
    (hbd : ∀ t < n, b (t + 1) ≤ b t - eta t) (t : Fin n) :
    StepCert (fun w => logitCE w) logitMeasured (fun _ => 0) 0
      (w t.val) (w (t.val + 1)) (b t.val) (b (t.val + 1)) where
  riskSpend := 0
  budgetSpend := eta t.val
  trans :=
    let core := logitStepCertExact (w t.val) (eta t.val) 0 (eta t.val)
      (b (t.val + 1)) (hpos t.val t.isLt)
      (hbnn (t.val + 1) (Nat.succ_le_of_lt t.isLt)) (le_refl 0)
    { objectiveDrop := core.objectiveDrop,
      objectiveDrop_pos := core.objectiveDrop_pos,
      actualDescent := by
        rw [hrec t.val t.isLt]
        exact core.actualDescent,
      riskBound := le_refl 0,
      budgetBound := hbnn (t.val + 1) (Nat.succ_le_of_lt t.isLt) }
  hriskSpend_nn := le_refl 0
  hbudgetSpend_nn := (hpos t.val t.isLt).le
  hdec := hbd t.val t.isLt
  quality := fun _ => logitCE_nonneg _

/-- **Многошаговый бюджетный сертификат логит-цикла** (через
существующие `certified_loop`, `certified_loop_all`,
`certified_loop_strict`; без дублирующей монотонной индукции).
Для точной рекуррентности `w(t+1) = w t + eta t/(1+exp(w t))`,
`0 < eta t ≤ 2`, `0 ≤ b 0`, `b(t+1) = b t − eta t`, `eta t ≤ b t`:
(a) все пять полей качества `logitMeasured` держатся на всех
фактических состояниях `t ≤ n` (в скалярной форме: `0 ≤ logitCE`);
(b) точный телескоп фактических спусков;
(c) неотрицательный остаточный бюджет и бюджетный телескоп
`b n ≤ b 0 − Σ eta t`;
(d) при `n ≥ 1` строгий спуск CE. -/
theorem logit_budget_loop (n : ℕ) (w eta b : ℕ → ℝ)
    (hrec : ∀ t < n, w (t + 1) = w t + eta t / (1 + Real.exp (w t)))
    (heta : ∀ t < n, 0 < eta t ∧ eta t ≤ 2)
    (hb0 : 0 ≤ b 0)
    (htel : ∀ t < n, b (t + 1) = b t - eta t)
    (hle : ∀ t < n, eta t ≤ b t) :
    (∀ t ≤ n, FloorKept logitMeasured (w t) (fun _ => 0))
      ∧ (∀ t ≤ n, 0 ≤ logitCE (w t))
      ∧ (∑ t ∈ Finset.range n, (logitCE (w t) - logitCE (w (t + 1)))
          ≤ logitCE (w 0) - logitCE (w n))
      ∧ (0 ≤ b n ∧ b n ≤ b 0 - ∑ t ∈ Finset.range n, eta t)
      ∧ (1 ≤ n → logitCE (w n) < logitCE (w 0)) := by
  have hpos : ∀ t < n, 0 < eta t := fun t ht => (heta t ht).1
  have hbnn := logit_budget_nonneg hb0 htel hle
  have hbd : ∀ t < n, b (t + 1) ≤ b t - eta t :=
    fun t ht => le_of_eq (htel t ht)
  have h₀ : FloorKept logitMeasured (w 0) (fun _ => 0) :=
    fun _ => logitCE_nonneg _
  have hdrops : ∀ t : Fin n,
      (logitCE (w t.val) - logitCE (w (t.val + 1)))
        = (logitTrajCert n w eta b hrec hpos hbnn hbd t).trans.objectiveDrop :=
    fun t => by
      simp only [logitTrajCert, logitStepCertExact, hrec t.val t.isLt]
  have hspends : ∀ t : Fin n, eta t.val
      = (logitTrajCert n w eta b hrec hpos hbnn hbd t).budgetSpend :=
    fun _ => rfl
  obtain ⟨h1, h2, h3, h4⟩ := certified_loop (fun w => logitCE w)
    logitMeasured (fun _ => 0) 0 w b
    (fun t => logitCE (w t) - logitCE (w (t + 1))) eta n
    h₀ hb0 (logitTrajCert n w eta b hrec hpos hbnn hbd) hdrops hspends
  refine ⟨certified_loop_all (fun w => logitCE w) logitMeasured
    (fun _ => 0) 0 w b (fun t => logitCE (w t) - logitCE (w (t + 1)))
    eta n h₀ hb0 (logitTrajCert n w eta b hrec hpos hbnn hbd) hdrops hspends, ?_, h1, ⟨h3, h4⟩, ?_⟩
  · intro t _
    exact logitCE_nonneg (w t)
  · intro hn
    have hstrict := certified_loop_strict (fun w => logitCE w)
      logitMeasured (fun _ => 0) 0 w b
      (fun t => logitCE (w t) - logitCE (w (t + 1))) n
      h₀ hb0 (logitTrajCert n w eta b hrec hpos hbnn hbd) hdrops hn
    exact hstrict.1

/-! ### Квадратичная гарантия из существующего телескопа -/

/-- Квадратичная гарантия спуска для ограниченных шагов
`0 < eta t ≤ 2` — ПРЯМОЕ переиспользование существующей
`Hagi.Model.logitCE_trajectory_bound` с направлением
`d t = 1/(1+exp(w t))` и его точным `hdir`-тождеством (второй
телескоп не доказывается). -/
theorem logit_quadratic_bound (n : ℕ) (w eta : ℕ → ℝ)
    (hrec : ∀ t < n, w (t + 1) = w t + eta t / (1 + Real.exp (w t)))
    (heta : ∀ t < n, 0 < eta t ∧ eta t ≤ 2) :
    logitCE (w n) ≤ logitCE (w 0)
      - ∑ t ∈ Finset.range n, eta t * (1 / (1 + Real.exp (w t))) ^ 2 / 2 := by
  have hstep : ∀ t < n, w (t + 1)
      = w t + eta t * (1 / (1 + Real.exp (w t))) := by
    intro t ht
    rw [hrec t ht, mul_one_div]
  have hdir : ∀ t < n, (1 / (1 + Real.exp (w t))) ^ 2
      ≤ (-logitGrad (w t)) * (1 / (1 + Real.exp (w t))) := by
    intro t _
    have hgrad : -logitGrad (w t) = 1 / (1 + Real.exp (w t)) := by
      change -(-1 / (1 + Real.exp (w t))) = 1 / (1 + Real.exp (w t))
      field_simp
    rw [hgrad]
    exact le_of_eq (sq (1 / (1 + Real.exp (w t))))
  exact logitCE_trajectory_bound n w eta
    (fun t => 1 / (1 + Real.exp (w t))) hstep heta hdir

end Hagi.Unified.ParetoLogit
set_option linter.style.header false

/-!
# QualityResourceMin — точный минимум модельных ресурсов при
нижней грани цели

Дополняет ориентированный на качество `ParetoExecution.selection`:
для конечного семейства кандидатов выбрать действие минимальной стоимости, у которого
ФАКТИЧЕСКИЙ преемник имеет `qfloor ≤ p.value (p.step a s)`. Допустимость —
существующая конъюнкция модельной безопасности и обоих лимитов ресурсов.

* `qualityEligible` — это в точности существующее условие `feasible` плюс
  нижняя грань цели; это не внешне объявленный желаемый эффект.
* `resourceCost` — это `(memory, operations)` в `ℕ ×ₗ ℕ`, явно
  с приоритетом памяти. Никакая произвольная скаляризация не смешивает разные единицы.
* `exists_minimum_resource` переиспользует `Finset.exists_min_image`
  из Mathlib; `minimumResource` — соответствующий некомпутабельный свидетель через
  `Classical.choose`.
* Если допустимое множество пусто, свидетель предоставить нельзя. API
  не фабрикует fallback, улучшение качества или допустимое
 действие сверх бюджета.

Это точный минимум только внутри явно заданного конечного
семейства и его модельной стоимости/цели. Он не сертифицирует глобальный
архитектурный оптимум, минимальную сложность поиска/FLOPs, физические байты,
задержку оборудования, точность задачи или исполняемый оптимизатор над ℝ.
-/

namespace Hagi.Unified.QualityResourceMin

open Prod.Lex Hagi.Unified.ParetoExecution

variable {A : Type} {S : Type*}

/-- Явная стоимость ресурсов с приоритетом памяти в объявленных модельных единицах.
Операции решают только ничьи по памяти; никакой смешанной скалярной цели. -/
def resourceCost (p : ControllerProblem A S) (a : A) : ℕ ×ₗ ℕ :=
  toLex (p.memory a, p.operations a)

/-- Действие допустимо, если оно принадлежит исходному конечному допустимому
семейству И его фактический преемник удовлетворяет нижней грани цели. -/
def qualityEligible (p : ControllerProblem A S) [Fintype A]
    [DecidablePred p.safe] (s : S) (M C : ℕ) (qfloor : ℝ) (a : A) : Prop :=
  a ∈ feasible p M C ∧ qfloor ≤ p.value (p.step a s)

/-- Непустое допустимое конечное семейство имеет действие минимальной стоимости ресурсов,
используя существующий `Finset.exists_min_image` из Mathlib. -/
theorem exists_minimum_resource (p : ControllerProblem A S) [Fintype A]
    [DecidablePred p.safe] (s : S) (M C : ℕ) (qfloor : ℝ) (a0 : A)
    (h0 : qualityEligible p s M C qfloor a0) :
    ∃ a, qualityEligible p s M C qfloor a
      ∧ ∀ b, qualityEligible p s M C qfloor b →
          resourceCost p a ≤ resourceCost p b := by
  classical
  let U := Finset.univ.filter (qualityEligible p s M C qfloor)
  have hne : U.Nonempty :=
    ⟨a0, Finset.mem_filter.mpr ⟨Finset.mem_univ a0, h0⟩⟩
  obtain ⟨a, ha, hmin⟩ :=
    Finset.exists_min_image U (resourceCost p) hne
  refine ⟨a, (Finset.mem_filter.mp ha).2, ?_⟩
  intro b hb
  exact hmin b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)

/-- Точный отбор в конечном семействе при минимальной объявленной стоимости ресурсов.
Свидетель допустимости исключает случай пустого семейства; выбор —
математический отбор, а не сертифицированный исполняемый алгоритм поиска. -/
noncomputable def minimumResource (p : ControllerProblem A S) [Fintype A]
    [DecidablePred p.safe] (s : S) (M C : ℕ) (qfloor : ℝ) (a0 : A)
    (h0 : qualityEligible p s M C qfloor a0) : A :=
  Classical.choose (exists_minimum_resource p s M C qfloor a0 h0)

/-- Полная спецификация: выбранное действие допустимо, и никакое другое
допустимое действие не имеет меньшей стоимости ресурсов. Порядок стоимостей — явно
заданный лексикографический порядок с приоритетом памяти, а не универсальное предпочтение. -/
theorem minimumResource_spec (p : ControllerProblem A S) [Fintype A]
    [DecidablePred p.safe] (s : S) (M C : ℕ) (qfloor : ℝ) (a0 : A)
    (h0 : qualityEligible p s M C qfloor a0) :
    qualityEligible p s M C qfloor (minimumResource p s M C qfloor a0 h0)
      ∧ ∀ b, qualityEligible p s M C qfloor b →
          resourceCost p (minimumResource p s M C qfloor a0 h0)
            ≤ resourceCost p b :=
  Classical.choose_spec (exists_minimum_resource p s M C qfloor a0 h0)

/-- Выбранное действие сохраняет исходную модельную безопасность и оба
точных лимита ресурсов; никакого исключения для нижней грани цели не вводится. -/
theorem minimumResource_feasible (p : ControllerProblem A S) [Fintype A]
    [DecidablePred p.safe] (s : S) (M C : ℕ) (qfloor : ℝ) (a0 : A)
    (h0 : qualityEligible p s M C qfloor a0) :
    minimumResource p s M C qfloor a0 h0 ∈ feasible p M C :=
  (minimumResource_spec p s M C qfloor a0 h0).1.1

/-- Качество проверяется на ФАКТИЧЕСКОМ преемнике выбранного действия,
а не на свидетеле или синтезированных метаданных. -/
theorem minimumResource_next_quality_ge (p : ControllerProblem A S)
    [Fintype A] [DecidablePred p.safe] (s : S) (M C : ℕ) (qfloor : ℝ)
    (a0 : A) (h0 : qualityEligible p s M C qfloor a0) :
    qfloor ≤ p.value (p.step (minimumResource p s M C qfloor a0 h0) s) :=
  (minimumResource_spec p s M C qfloor a0 h0).1.2

/-- Никакое допустимое действие не имеет меньшей объявленной стоимости ресурсов, чем
выбранное действие. Это относительно класса, и стоимость — не физическое
измерение и не утверждение о минимальном времени поиска. -/
theorem minimumResource_cost_min (p : ControllerProblem A S) [Fintype A]
    [DecidablePred p.safe] (s : S) (M C : ℕ) (qfloor : ℝ) (a0 : A)
    (h0 : qualityEligible p s M C qfloor a0) :
    ∀ b, qualityEligible p s M C qfloor b →
      resourceCost p (minimumResource p s M C qfloor a0 h0)
        ≤ resourceCost p b :=
  (minimumResource_spec p s M C qfloor a0 h0).2

/-- Выбранное действие сохраняет исходный предикат безопасности на уровне модели.
Это не отождествляет этот предикат с физической безопасностью. -/
theorem minimumResource_safe (p : ControllerProblem A S) [Fintype A]
    [DecidablePred p.safe] (s : S) (M C : ℕ) (qfloor : ℝ) (a0 : A)
    (h0 : qualityEligible p s M C qfloor a0) :
    p.safe (minimumResource p s M C qfloor a0 h0) :=
  (mem_feasible.mp (minimumResource_feasible p s M C qfloor a0 h0)).1

end Hagi.Unified.QualityResourceMin
set_option linter.style.header false

/-!
# Гейтированный робастный отбор для скалярного логистического контроллера

Это одношаговая специализация `guardedRobustNext` к фактической
`logitProblem`, с `logitEstimate` и радиусом гварда `1 / 2`.  Выбранный
преемник всегда является фактическим допустимым логистическим преемником.  Без оценённого
улучшения это в точности состояние ожидания; во всех случаях его логистическая перекрёстная энтропия
не больше значения ожидания.

Точное обновление требует и допустимости действия `1`, и оценённого
улучшения.  Улучшение можно также получить из явного падения истинного CE
не менее `1`; меньшие падения не обязаны проходить гейт `2 * (1 / 2)`.
Это детерминированные одношаговые утверждения, а не утверждения о вероятности, обобщении
или сходимости параметров.
-/

namespace Hagi.Unified.GuardedRobustLogit

open Hagi.Model
open Hagi.Unified.ParetoExecution
open Hagi.Unified.GuardedRobustSelection
open Hagi.Unified.ParetoLogit
open Hagi.Unified.LogitCert

/-- Гейтированный робастный преемник, специализированный к скалярной логистической задаче. -/
noncomputable def guardedLogitNext (eta : ℝ) (M C : ℕ) (w : ℝ) : ℝ :=
  guardedRobustNext (logitProblem eta) logitEstimate (1 / 2) w M C
    (0 : Fin 2) (logit_feasible_zero eta M C)

/-- Гейтированный преемник — фактический шаг некоторого исходного допустимого действия. -/
theorem guardedLogitNext_exists (eta : ℝ) (M C : ℕ) (w : ℝ) :
    ∃ a ∈ feasible (logitProblem eta) M C,
      guardedLogitNext eta M C w = logitStepFun eta a w := by
  simpa only [guardedLogitNext, logitProblem_step] using
    (guardedRobustNext_exists (logitProblem eta) logitEstimate (1 / 2) w M C
      (0 : Fin 2) (logit_feasible_zero eta M C))

/-- Если ни одно допустимое действие не проходит гейт маржи оценки, фактический
преемник — в точности состояние ожидания. -/
theorem guardedLogitNext_of_no_upgrade (eta : ℝ) (M C : ℕ) (w : ℝ)
    (h : ¬ estimatedUpgrade (logitProblem eta) logitEstimate (1 / 2) w M C
      (0 : Fin 2)) :
    guardedLogitNext eta M C w = w := by
  unfold guardedLogitNext
  rw [guardedRobustNext_of_no_upgrade (logitProblem eta) logitEstimate (1 / 2)
    w M C (0 : Fin 2) (logit_feasible_zero eta M C) h]
  exact logitStepFun_zero eta w

/-- Безусловная одношаговая нерегрессия логистического CE.  Никаких предположений
о положительности или ресурсах не требуется: оценка ошибки выполняется на каждом допустимом
преемнике, включая всегда допустимое действие ожидания. -/
theorem logitCE_guardedLogitNext_le (eta : ℝ) (M C : ℕ) (w : ℝ) :
    logitCE (guardedLogitNext eta M C w) ≤ logitCE w := by
  have h := guardedRobustNext_quality_ge_stay (logitProblem eta) logitEstimate
    (1 / 2) w M C (0 : Fin 2) (logit_feasible_zero eta M C)
    (fun a _ => le_of_eq (logitEstimate_error_action eta a w))
  change -logitCE w ≤ -logitCE (guardedLogitNext eta M C w) at h
  linarith only [h]

/-- Падение истинного CE не менее `1` при действии `1` даёт точную
маржу оценённого улучшения `2 * (1 / 2)`. -/
theorem estimatedUpgrade_of_logitCE_drop (eta : ℝ) (heta : 0 < eta)
    (M C : ℕ) (hM : 1 ≤ M) (hC : 2 ≤ C) (w : ℝ)
    (hdrop : 1 ≤ logitCE w - logitCE (w + eta / (1 + Real.exp w))) :
    estimatedUpgrade (logitProblem eta) logitEstimate (1 / 2) w M C
      (0 : Fin 2) := by
  refine ⟨1, logit_feasible_one eta heta M C hM hC, ?_⟩
  simp only [logitProblem_step, logitStepFun_zero, logitStepFun_one]
  unfold logitEstimate
  norm_num
  linarith only [hdrop]

/-- При допустимом действии `1` и активном гейте оценённого улучшения
обёртка исполняет существующее робастное логистическое обновление в точности. -/
theorem guardedLogitNext_eq_update_of_upgrade (eta : ℝ) (heta : 0 < eta)
    (M C : ℕ) (hM : 1 ≤ M) (hC : 2 ≤ C) (w : ℝ)
    (hup : estimatedUpgrade (logitProblem eta) logitEstimate (1 / 2) w M C
      (0 : Fin 2)) :
    guardedLogitNext eta M C w = w + eta / (1 + Real.exp w) := by
  unfold guardedLogitNext guardedRobustNext
  rw [ite_eq_left hup]
  exact logit_robustNext eta heta w M C (logit_feasible_zero eta M C)
    (logit_feasible_one eta heta M C hM hC)

/-- То же точное обновление следует из явного падения истинного CE не менее
`1`, а не из заранее установленного свидетеля оценённого улучшения. -/
theorem guardedLogitNext_eq_update_of_logitCE_drop (eta : ℝ) (heta : 0 < eta)
    (M C : ℕ) (hM : 1 ≤ M) (hC : 2 ≤ C) (w : ℝ)
    (hdrop : 1 ≤ logitCE w - logitCE (w + eta / (1 + Real.exp w))) :
    guardedLogitNext eta M C w = w + eta / (1 + Real.exp w) := by
  exact guardedLogitNext_eq_update_of_upgrade eta heta M C hM hC w
    (estimatedUpgrade_of_logitCE_drop eta heta M C hM hC w hdrop)

/-- При ресурсах точного обновления и активном гейте логистический CE строго
убывает по существующей скалярной теореме спуска. -/
theorem logitCE_guardedLogitNext_lt_of_upgrade (eta : ℝ) (heta : 0 < eta)
    (M C : ℕ) (hM : 1 ≤ M) (hC : 2 ≤ C) (w : ℝ)
    (hup : estimatedUpgrade (logitProblem eta) logitEstimate (1 / 2) w M C
      (0 : Fin 2)) :
    logitCE (guardedLogitNext eta M C w) < logitCE w := by
  rw [guardedLogitNext_eq_update_of_upgrade eta heta M C hM hC w hup]
  exact descent_step_strict w eta heta

end Hagi.Unified.GuardedRobustLogit
set_option linter.style.header false

/-!
# RobustResourceMin — минимальные объявленные ресурсы при нижней грани
качества с ограниченной оценкой

Точная конечная политика QualityResourceMin требует значение цели преемника
напрямую. Здесь может быть доступна только `estimate`, но каждый фактический
преемник имеет ошибку, ограниченную равномерной `eps`. Используется консервативный
критерий допустимости
`qfloor + eps ≤ estimate (p.step a s)`. Он влечёт нижнюю грань истинной цели
`qfloor ≤ p.value (p.step a s)` элементарной арифметикой.

`robustMinimumResource` напрямую переиспользует `minimumResource` на существующей
задаче `withEstimatedValue`. Стоимости ресурсов и фактические преемники остаются
таковыми у `p`; нет синтетического эффекта, второй машины минимизации или
исключения по ресурсам на границе улучшения. Свидетель поставляет
непустоту, а оценка ошибки поставляет все количественные утверждения.

Оптимальность ТОЛЬКО среди кандидатов, сертифицированных по нижней оценке. Более дешёвый
кандидат может удовлетворять ИСТИННОЙ грани, но быть исключён, потому что его нижняя
оценка не может его сертифицировать. Поэтому нет утверждения о минимальной стоимости
среди всех действительно допустимых по грани действий, ни глобальной/NAS/аппаратной/поисковой
оптимальности. Посылка абсолютной ошибки детерминированная; это не
статистический уровень доверия, утверждение о калибровке или физическое измерение.
-/

namespace Hagi.Unified.RobustResourceMin

open Hagi.Unified.ParetoExecution Hagi.Unified.QualityResourceMin

variable {A : Type} {S : Type*}

/-- Выбрать действие минимальных ресурсов в оценённом консервативном
классе грани. Безопасность, лимиты и фактический шаг определением не меняются. -/
noncomputable def robustMinimumResource {p : ControllerProblem A S}
    [Fintype A] [DecidablePred p.safe] (estimate : S → ℝ)
    (s : S) (M C : ℕ) (qfloor eps : ℝ) (a0 : A)
    (h0 : qualityEligible (withEstimatedValue p estimate) s M C
      (qfloor + eps) a0) : A :=
  minimumResource (withEstimatedValue p estimate) s M C
    (qfloor + eps) a0 h0

/-- Оценка выбранного кандидата удовлетворяет сдвинутой грани, и он
допустим в политике исходного шага / исходных ресурсов. -/
theorem robustMinimumResource_eligible {p : ControllerProblem A S}
    [Fintype A] [DecidablePred p.safe] (estimate : S → ℝ)
    (s : S) (M C : ℕ) (qfloor eps : ℝ) (a0 : A)
    (h0 : qualityEligible (withEstimatedValue p estimate) s M C
      (qfloor + eps) a0) :
    qualityEligible (withEstimatedValue p estimate) s M C (qfloor + eps)
      (robustMinimumResource estimate s M C qfloor eps a0 h0) :=
  (minimumResource_spec (withEstimatedValue p estimate) s M C
    (qfloor + eps) a0 h0).1

/-- Выбранное действие по-прежнему имеет исходную модельную безопасность и оба
точных лимита ресурсов, независимо от ошибки оценки качества. -/
theorem robustMinimumResource_feasible {p : ControllerProblem A S}
    [Fintype A] [DecidablePred p.safe] (estimate : S → ℝ)
    (s : S) (M C : ℕ) (qfloor eps : ℝ) (a0 : A)
    (h0 : qualityEligible (withEstimatedValue p estimate) s M C
      (qfloor + eps) a0) :
    robustMinimumResource estimate s M C qfloor eps a0 h0 ∈ feasible p M C := by
  have hf := minimumResource_feasible (withEstimatedValue p estimate) s M C
    (qfloor + eps) a0 h0
  exact (mem_feasible_withEstimatedValue p estimate).mp hf

/-- Фактический преемник удовлетворяет истинной грани. Единственная связь оценки с истиной —
явно заданная равномерная оценка абсолютной ошибки. -/
theorem robustMinimumResource_actual_quality_ge {p : ControllerProblem A S}
    [Fintype A] [DecidablePred p.safe] (estimate : S → ℝ)
    (s : S) (M C : ℕ) (qfloor eps : ℝ) (a0 : A)
    (h0 : qualityEligible (withEstimatedValue p estimate) s M C
      (qfloor + eps) a0)
    (herr : ∀ a, |p.value (p.step a s) - estimate (p.step a s)| ≤ eps) :
    qfloor ≤ p.value (p.step (robustMinimumResource estimate s M C
      qfloor eps a0 h0) s) := by
  have hq := minimumResource_next_quality_ge (withEstimatedValue p estimate)
    s M C (qfloor + eps) a0 h0
  have he := (abs_le.mp (herr (robustMinimumResource estimate s M C
    qfloor eps a0 h0))).1
  change qfloor + eps ≤ estimate (p.step (robustMinimumResource estimate s M C
    qfloor eps a0 h0) s) at hq
  linarith

/-- Ни один конкурент, сертифицированный по нижней оценке, не имеет меньшей объявленной
стоимости ресурсов. Это намеренно НЕ квантифицирует по каждому действительно допустимому b. -/
theorem robustMinimumResource_cost_min {p : ControllerProblem A S}
    [Fintype A] [DecidablePred p.safe] (estimate : S → ℝ)
    (s : S) (M C : ℕ) (qfloor eps : ℝ) (a0 : A)
    (h0 : qualityEligible (withEstimatedValue p estimate) s M C
      (qfloor + eps) a0) :
    ∀ b, qualityEligible (withEstimatedValue p estimate) s M C
      (qfloor + eps) b →
      resourceCost p (robustMinimumResource estimate s M C qfloor eps a0 h0)
        ≤ resourceCost p b := by
  intro b hb
  exact minimumResource_cost_min (withEstimatedValue p estimate) s M C
    (qfloor + eps) a0 h0 b hb

/-- При точной цели в качестве оценки и нулевой ошибке этот коннектор
по определению совпадает с предыдущим точным селектором минимальных ресурсов. В этом точном
частном случае не добавляется новый алгоритм или консервативность. -/
theorem robustMinimumResource_zero_exact {p : ControllerProblem A S}
    [Fintype A] [DecidablePred p.safe] (s : S) (M C : ℕ) (qfloor : ℝ)
    (a0 : A) (h0 : qualityEligible p s M C qfloor a0) :
    robustMinimumResource p.value s M C qfloor 0 a0 (by simpa using h0)
      = minimumResource p s M C qfloor a0 h0 := by
  simp [robustMinimumResource, withEstimatedValue, minimumResource]

end Hagi.Unified.RobustResourceMin
set_option linter.style.header false

/-!
# Гейтированный отбор минимальных ресурсов с защитой базовой линии

Когда допустимое действие имеет оценённое качество не менее чем на `2 * eps` выше
действия ожидания, эта обёртка использует существующий робастный селектор минимальных ресурсов.
Явная односторонняя оценка ошибки базовой линии `hbase` превращает этот гейт в
сертификат фактической грани качества ожидания. Иначе возвращается `stay`.

При поточечных оценках ошибки на текущих допустимых действиях выбранное действие
имеет фактическое качество не ниже, чем `stay`. Его объявленная стоимость ресурсов с приоритетом
памяти минимальна среди указанных ниже конкурентов, сертифицированных по нижней оценке,
а не среди всех действительно невозрастающих действий или архитектур.
-/

namespace Hagi.Unified.GuardedRobustResourceMin

open Hagi.Unified.ParetoExecution Hagi.Unified.QualityResourceMin
open Hagi.Unified.GuardedRobustSelection Hagi.Unified.RobustResourceMin

variable {A : Type} {S : Type*} [Fintype A]

/-- Оценённое улучшение и односторонняя оценка ошибки базовой линии сертифицируют
фактическую грань качества ожидания для исходного допустимого действия `a`. -/
theorem baselineCertificate_of_margin (p : ControllerProblem A S)
    [DecidablePred p.safe] (estimate : S → ℝ) (eps : ℝ) (s : S)
    (M C : ℕ) (stay a : A) (ha : a ∈ feasible p M C)
    (hbase : p.value (p.step stay s) - estimate (p.step stay s) ≤ eps)
    (hmargin : estimate (p.step stay s) + 2 * eps ≤ estimate (p.step a s)) :
    qualityEligible (withEstimatedValue p estimate) s M C
      (p.value (p.step stay s) + eps) a := by
  refine ⟨(mem_feasible_withEstimatedValue p estimate).mpr ha, ?_⟩
  change p.value (p.step stay s) + eps ≤ estimate (p.step a s)
  linarith

/-- Использовать существующее робастное действие минимальных ресурсов, когда есть оценённое улучшение,
иначе ожидать. Оценка базовой линии поставляет сертификат
допустимости; никакого дополнительного действия или машины оптимизации не вводится. -/
noncomputable def guardedMinimumResource (p : ControllerProblem A S)
    [DecidablePred p.safe] (estimate : S → ℝ) (eps : ℝ) (s : S)
    (M C : ℕ) (stay : A) (h0 : stay ∈ feasible p M C)
    (hbase : p.value (p.step stay s) - estimate (p.step stay s) ≤ eps) : A := by
  classical
  have _ := h0
  exact if h_up : estimatedUpgrade p estimate eps s M C stay then
    robustMinimumResource estimate s M C (p.value (p.step stay s)) eps
      (Classical.choose h_up)
      (baselineCertificate_of_margin p estimate eps s M C stay
        (Classical.choose h_up) (Classical.choose_spec h_up).1 hbase
        (Classical.choose_spec h_up).2)
  else
    stay

/-- Без оценённого улучшения гейтированное действие — в точности `stay`. -/
theorem guardedMinimumResource_of_no_upgrade (p : ControllerProblem A S)
    [DecidablePred p.safe] (estimate : S → ℝ) (eps : ℝ) (s : S)
    (M C : ℕ) (stay : A) (h0 : stay ∈ feasible p M C)
    (hbase : p.value (p.step stay s) - estimate (p.step stay s) ≤ eps)
    (h : ¬ estimatedUpgrade p estimate eps s M C stay) :
    guardedMinimumResource p estimate eps s M C stay h0 hbase = stay := by
  classical
  rw [guardedMinimumResource, dite_eq_right]
  exact h

/-- Гейтированное действие остаётся допустимым для исходной задачи в обеих
ветках — улучшения и fallback. -/
theorem guardedMinimumResource_feasible (p : ControllerProblem A S)
    [DecidablePred p.safe] (estimate : S → ℝ) (eps : ℝ) (s : S)
    (M C : ℕ) (stay : A) (h0 : stay ∈ feasible p M C)
    (hbase : p.value (p.step stay s) - estimate (p.step stay s) ≤ eps) :
    guardedMinimumResource p estimate eps s M C stay h0 hbase ∈
      feasible p M C := by
  classical
  by_cases hup : estimatedUpgrade p estimate eps s M C stay
  · unfold guardedMinimumResource
    rw [dite_eq_left]
    · exact robustMinimumResource_feasible _ _ _ _ _ _ _ _
    · exact hup
  · rw [guardedMinimumResource_of_no_upgrade
      p estimate eps s M C stay h0 hbase hup]
    exact h0

/-- При ошибках оценки, ограниченных на текущих допустимых действиях, гейтированное
действие минимальных ресурсов имеет фактическое качество не ниже, чем у `stay`. -/
theorem guardedMinimumResource_quality_ge_stay (p : ControllerProblem A S)
    [DecidablePred p.safe] (estimate : S → ℝ) (eps : ℝ) (s : S)
    (M C : ℕ) (stay : A) (h0 : stay ∈ feasible p M C)
    (hbase : p.value (p.step stay s) - estimate (p.step stay s) ≤ eps)
    (herr : ∀ a ∈ feasible p M C,
      |p.value (p.step a s) - estimate (p.step a s)| ≤ eps) :
    p.value (p.step stay s) ≤ p.value (p.step
      (guardedMinimumResource p estimate eps s M C stay h0 hbase) s) := by
  classical
  by_cases hup : estimatedUpgrade p estimate eps s M C stay
  · let a0 := Classical.choose hup
    let hcert := baselineCertificate_of_margin p estimate eps s M C stay a0
      (Classical.choose_spec hup).1 hbase (Classical.choose_spec hup).2
    have hquality : p.value (p.step stay s) ≤ p.value (p.step
        (robustMinimumResource estimate s M C (p.value (p.step stay s)) eps
          a0 hcert) s) := by
      have hfeasible := robustMinimumResource_feasible estimate s M C
        (p.value (p.step stay s)) eps a0 hcert
      have hq := (robustMinimumResource_eligible estimate s M C
        (p.value (p.step stay s)) eps a0 hcert).2
      have he := (abs_le.mp (herr _ hfeasible)).1
      change p.value (p.step stay s) + eps ≤ estimate (p.step
        (robustMinimumResource estimate s M C (p.value (p.step stay s)) eps
          a0 hcert) s) at hq
      linarith
    unfold guardedMinimumResource
    rw [dite_eq_left]
    exact hquality
  · rw [guardedMinimumResource_of_no_upgrade
      p estimate eps s M C stay h0 hbase hup]

/-- Для любого допустимого конкурента, чьё фактическое качество превосходит качество ожидания
по крайней мере на `2 * eps`, гейтированное улучшение имеет не большую объявленную стоимость
ресурсов. Это существующий минимум сертифицированного класса, а не глобальная оптимальность. -/
theorem guardedMinimumResource_cost_le (p : ControllerProblem A S)
    [DecidablePred p.safe] (estimate : S → ℝ) (eps : ℝ) (s : S)
    (M C : ℕ) (stay : A) (h0 : stay ∈ feasible p M C)
    (hbase : p.value (p.step stay s) - estimate (p.step stay s) ≤ eps)
    (h_up : estimatedUpgrade p estimate eps s M C stay)
    (b : A) (hb : b ∈ feasible p M C)
    (hgain : p.value (p.step stay s) + 2 * eps ≤ p.value (p.step b s))
    (herr : ∀ a ∈ feasible p M C,
      |p.value (p.step a s) - estimate (p.step a s)| ≤ eps) :
    resourceCost p (guardedMinimumResource p estimate eps s M C stay h0 hbase) ≤
      resourceCost p b := by
  classical
  have hb_upper := (abs_le.mp (herr b hb)).2
  have hbCert : qualityEligible (withEstimatedValue p estimate) s M C
      (p.value (p.step stay s) + eps) b := by
    refine ⟨(mem_feasible_withEstimatedValue p estimate).mpr hb, ?_⟩
    change p.value (p.step stay s) + eps ≤ estimate (p.step b s)
    linarith
  unfold guardedMinimumResource
  rw [dite_eq_left]
  · exact robustMinimumResource_cost_min _ _ _ _ _ _ _ _ b hbCert
  · exact h_up

end Hagi.Unified.GuardedRobustResourceMin
set_option linter.style.header false

/-!
# RobustCostSensitivity — радиус неопределённости и наименьшая
сертифицированная стоимость ресурсов

Увеличение epsilon сдвигает грань оценки ВВЕРХ, следовательно сжимает
конечный класс, сертифицированный по нижней оценке. Если оба уровня радиуса имеют допустимых
свидетелей, минимальная объявленная стоимость ресурсов не может убывать: минимум
при малом радиусе можно сравнить с выбранным кандидатом при большом радиусе,
чья допустимость переносится в меньший класс.

Порядок остаётся явным порядком `(memory, operations)` Prod.Lex.
Сама память монотонна; ни строгая монотонность, ни отдельная
монотонность операций-времени/FLOPs не следует. Обе гипотезы-свидетеля остаются
видимыми, потому что достаточно высокая неопределённость может сделать класс пустым.
Это не оптимизирует по более широкому действительно допустимому классу и не
измеряет физические ресурсы и не делает статистического утверждения о доверии.
-/

namespace Hagi.Unified.RobustCostSensitivity

open Hagi.Unified.ParetoExecution Hagi.Unified.QualityResourceMin
open Hagi.Unified.RobustResourceMin

variable {A : Type} {S : Type*}

/-- Больший радиус влечёт принадлежность классу, сертифицированному при меньшем
радиусе. Компонента фактической допустимости не меняется. -/
theorem robustEligible_mono_epsilon {p : ControllerProblem A S}
    [Fintype A] [DecidablePred p.safe] (estimate : S → ℝ)
    (s : S) (M C : ℕ) (qfloor eps1 eps2 : ℝ)
    (h_eps : eps1 ≤ eps2) {a : A}
    (ha : qualityEligible (withEstimatedValue p estimate) s M C
      (qfloor + eps2) a) :
    qualityEligible (withEstimatedValue p estimate) s M C
      (qfloor + eps1) a := by
  exact ⟨ha.1, by linarith [ha.2]⟩

/-- Минимальная объявленная стоимость ресурсов не убывает с ростом радиуса
робастности. Требуются оба свидетеля допустимости; это не
утверждение существования для пустых сертифицированных классов. -/
theorem robustMinimumResource_cost_mono {p : ControllerProblem A S}
    [Fintype A] [DecidablePred p.safe] (estimate : S → ℝ)
    (s : S) (M C : ℕ) (qfloor eps1 eps2 : ℝ) (a1 a2 : A)
    (h_eps : eps1 ≤ eps2)
    (h_small : qualityEligible (withEstimatedValue p estimate) s M C
      (qfloor + eps1) a1)
    (h_large : qualityEligible (withEstimatedValue p estimate) s M C
      (qfloor + eps2) a2) :
    resourceCost p (robustMinimumResource estimate s M C qfloor eps1 a1 h_small)
      ≤ resourceCost p
          (robustMinimumResource estimate s M C qfloor eps2 a2 h_large) := by
  apply robustMinimumResource_cost_min estimate s M C qfloor eps1 a1 h_small
    (robustMinimumResource estimate s M C qfloor eps2 a2 h_large)
  exact robustEligible_mono_epsilon estimate s M C qfloor eps1 eps2 h_eps
    (robustMinimumResource_eligible estimate s M C qfloor eps2 a2 h_large)

/-- Первая координата памяти не убывает при тех же посылках-свидетелях.
Никакого отдельного утверждения о монотонности операций не делается. -/
theorem robustMinimumResource_memory_mono {p : ControllerProblem A S}
    [Fintype A] [DecidablePred p.safe] (estimate : S → ℝ)
    (s : S) (M C : ℕ) (qfloor eps1 eps2 : ℝ) (a1 a2 : A)
    (h_eps : eps1 ≤ eps2)
    (h_small : qualityEligible (withEstimatedValue p estimate) s M C
      (qfloor + eps1) a1)
    (h_large : qualityEligible (withEstimatedValue p estimate) s M C
      (qfloor + eps2) a2) :
    p.memory (robustMinimumResource estimate s M C qfloor eps1 a1 h_small)
      ≤ p.memory
          (robustMinimumResource estimate s M C qfloor eps2 a2 h_large) := by
  have hcost := robustMinimumResource_cost_mono estimate s M C qfloor
    eps1 eps2 a1 a2 h_eps h_small h_large
  exact Prod.Lex.monotone_fst _ _ hcost

end Hagi.Unified.RobustCostSensitivity
set_option linter.style.header false

/-!
# RobustRadius — точная граница допустимости грани оценки

Для заданной нижней грани цели класс, сертифицированный по нижней оценке, непуст
тогда и только тогда, когда `eps ≤ maxEstimate − qfloor`, где `maxEstimate` —
оценённое значение существующего конечного селектора на его ФАКТИЧЕСКОМ преемнике.
Граница включена; больший радиус не имеет допустимых действий.

Это переиспользует `ParetoExecution.selection` над `withEstimatedValue`.
`h_stay` поставляет только непустое исходное допустимое множество, а не произвольную
допустимость робастной грани. Лимиты ресурсов остаются исходными, и никакая машина
минимальных ресурсов или времени поиска не дублируется.

Скалярная маржа — не алгоритм конического/MIP-радиуса робастной допустимости,
не архитектурный оптимум, не сертификация физических ресурсов и не статистическое
доверие. Качество по фактической грани цели по-прежнему требует отдельной
гипотезы абсолютной ошибки из предыдущего коннектора.
-/

namespace Hagi.Unified.RobustRadius

open Hagi.Unified.ParetoExecution Hagi.Unified.QualityResourceMin

variable {A : Type} {S : Type*}

/-- Максимальное оценённое значение на фактическом преемнике, вычисленное
существующим конечным селектором. В марже важна только его оценка значения. -/
noncomputable def estimatedMaxValue {p : ControllerProblem A S}
    [Fintype A] [DecidablePred p.safe] (estimate : S → ℝ)
    (s : S) (M C : ℕ) (stay : A) (h_stay : stay ∈ feasible p M C) : ℝ :=
  (withEstimatedValue p estimate).value
    (selectedNext (withEstimatedValue p estimate) s M C stay
      ((mem_feasible_withEstimatedValue p estimate).mpr h_stay))

/-- Выбранный максимум доминирует над оценённым значением на каждом фактическом
преемнике каждого исходно допустимого кандидата. -/
theorem estimatedMaxValue_upper {p : ControllerProblem A S}
    [Fintype A] [DecidablePred p.safe] (estimate : S → ℝ)
    (s : S) (M C : ℕ) (stay : A) (h_stay : stay ∈ feasible p M C)
    {a : A} (ha : a ∈ feasible p M C) :
    estimate (p.step a s) ≤ estimatedMaxValue estimate s M C stay h_stay := by
  have h := selection_quality_optimal (withEstimatedValue p estimate)
    s M C stay ((mem_feasible_withEstimatedValue p estimate).mpr h_stay)
    a ((mem_feasible_withEstimatedValue p estimate).mpr ha)
  exact h

/-- Точный критерий допустимости существования консервативного
действия, сертифицированного по грани. Граничная точка включена. -/
theorem robust_eligible_iff_radius_le_margin {p : ControllerProblem A S}
    [Fintype A] [DecidablePred p.safe] (estimate : S → ℝ)
    (s : S) (M C : ℕ) (qfloor eps : ℝ) (stay : A)
    (h_stay : stay ∈ feasible p M C) :
    (∃ a, qualityEligible (withEstimatedValue p estimate) s M C
      (qfloor + eps) a) ↔
      eps ≤ estimatedMaxValue estimate s M C stay h_stay - qfloor := by
  constructor
  · rintro ⟨a, hfe, hq⟩
    have hb := estimatedMaxValue_upper estimate s M C stay h_stay hfe
    exact sub_nonneg.mp (by linarith : 0 ≤
      estimatedMaxValue estimate s M C stay h_stay - qfloor - eps)
  · intro he
    let hse : stay ∈ feasible (withEstimatedValue p estimate) M C :=
      (mem_feasible_withEstimatedValue p estimate).mpr h_stay
    refine ⟨selection (withEstimatedValue p estimate) s M C stay hse,
      selection_admissible (withEstimatedValue p estimate) s M C stay hse, ?_⟩
    change qfloor + eps ≤ estimate (p.step
      (selection (withEstimatedValue p estimate) s M C stay hse) s)
    dsimp [estimatedMaxValue, selectedNext] at he
    linarith

/-- После максимальной оценённой маржи ни один кандидат не может быть допустимым. -/
theorem no_robust_eligible_above_margin {p : ControllerProblem A S}
    [Fintype A] [DecidablePred p.safe] (estimate : S → ℝ)
    (s : S) (M C : ℕ) (qfloor eps : ℝ) (stay : A)
    (h_stay : stay ∈ feasible p M C)
    (h_eps : estimatedMaxValue estimate s M C stay h_stay - qfloor < eps) :
    ∀ a, ¬ qualityEligible (withEstimatedValue p estimate) s M C
      (qfloor + eps) a := by
  intro a ha
  have hb := estimatedMaxValue_upper estimate s M C stay h_stay ha.1
  have hq := ha.2
  linarith

end Hagi.Unified.RobustRadius
set_option linter.style.header false

/-!
# Исполняемый конечный отбор с логическим гвардом и счётчиками отношений

Этот модуль инструментирует существующие алгоритмы `List.filter` и `List.argmin`.
Он не реализует ещё одну машину минимизации. Логические вызовы
составного гварда и парных отношений подсчитываются, а не физические
инструкции, время работы, FLOPs или аллокации. В частности, сравнение
может вычислять свою функцию стоимости более одного раза, а
гвард с коротким замыканием не обязан вычислять каждое поле или преемника.
-/

namespace Hagi.Unified.ExecutableSelection

/-- Отфильтровать конечный список, подсчитывая логические вызовы составного гварда. -/
def auditedFilter {α : Type*} (guard : α → Bool) : List α → List α × ℕ
  | [] => ([], 0)
  | a :: as =>
      let (accepted, n) := auditedFilter guard as
      (if guard a then a :: accepted else accepted, n + 1)

/-- Инструментированный фильтр сохраняет в точности кандидаты обычного
фильтра. -/
theorem auditedFilter_fst {α : Type*} (guard : α → Bool) (as : List α) :
    (auditedFilter guard as).1 = as.filter guard := by
  induction as with
  | nil => rfl
  | cons a as ih =>
      cases h : guard a <;> simp [auditedFilter, h, ih]

/-- Каждое поданное действие проверяется одним логическим составным гвардом. -/
theorem auditedFilter_snd {α : Type*} (guard : α → Bool) (as : List α) :
    (auditedFilter guard as).2 = as.length := by
  induction as with
  | nil => rfl
  | cons a as ih =>
      cases h : guard a <;> simp [auditedFilter, h, ih]

/-- Тот же шаг, что свёртка argmin из библиотеки, плюс одно приращение счётчика,
когда есть действующий кандидат и, следовательно, вызов отношения. -/
private def argminStep {α R : Type*} [LinearOrder R] (cost : α → R)
    (incumbent : Option α × ℕ) (a : α) : Option α × ℕ :=
  (List.argAux (fun b c => cost b < cost c) incumbent.1 a,
    incumbent.2 + if incumbent.1.isSome then 1 else 0)

/-- Аудируемый конечный минимум. Вторая компонента подсчитывает ячейки отношений,
посещённые свёрткой; это не измерение инструкций времени работы. -/
def auditedArgmin {α R : Type*} [LinearOrder R] (cost : α → R) (as : List α) :
    Option α × ℕ :=
  as.foldl (argminStep cost) (none, 0)

private theorem foldl_argminStep_fst {α R : Type*} [LinearOrder R]
    (cost : α → R) (as : List α) (best : Option α) (n : ℕ) :
    (as.foldl (argminStep cost) (best, n)).1 =
      as.foldl (List.argAux fun b c => cost b < cost c) best := by
  induction as generalizing best n with
  | nil => rfl
  | cons a as ih =>
      simp only [List.foldl_cons]
      exact ih _ _

private theorem foldl_argminStep_snd_some {α R : Type*} [LinearOrder R]
    (cost : α → R) (as : List α) (a : α) (n : ℕ) :
    (as.foldl (argminStep cost) (some a, n)).2 = n + as.length := by
  induction as generalizing a n with
  | nil => rfl
  | cons b as ih =>
      simp only [List.foldl_cons]
      by_cases h : cost b < cost a
      · have hi := ih b (n + 1)
        simp only [argminStep, List.argAux, h, ↓reduceIte,
          Option.isSome_some, List.length_cons]
        omega
      · have hi := ih a (n + 1)
        simp only [argminStep, List.argAux, h, ↓reduceIte,
          Option.isSome_some, List.length_cons]
        omega

private theorem foldl_argminStep_snd_none_cons {α R : Type*} [LinearOrder R]
    (cost : α → R) (a : α) (as : List α) (n : ℕ) :
    ((a :: as).foldl (argminStep cost) (none, n)).2 = n + as.length := by
  simp only [List.foldl_cons]
  simpa [argminStep, List.argAux] using foldl_argminStep_snd_some cost as a n

/-- Аудируемая свёртка выбирает в точности того же кандидата, что `List.argmin`;
его свойства «первый при ничьей» и всех минимумов наследуются, а не дублируются. -/
theorem auditedArgmin_fst {α R : Type*} [LinearOrder R] (cost : α → R)
    (as : List α) : (auditedArgmin cost as).1 = List.argmin cost as := by
  exact foldl_argminStep_fst cost as none 0

/-- Ноль сравнений при отсутствии кандидатов; иначе ровно на одно меньше,
чем число допущенных кандидатов. Это следует из самой свёртки. -/
theorem auditedArgmin_snd {α R : Type*} [LinearOrder R] (cost : α → R)
    (as : List α) : (auditedArgmin cost as).2 = as.length - 1 := by
  cases as with
  | nil => rfl
  | cons a as =>
      simpa [auditedArgmin] using foldl_argminStep_snd_none_cons cost a as 0

end Hagi.Unified.ExecutableSelection


/-!
# Исполняемый дискретный конечный отбор ресурсов

Поданный список действий фильтруется конкретным Bool-гвардом, затем
существующий `List.argmin` выбирает минимальную стоимость ресурсов с приоритетом памяти среди
допустимых по качеству действий **в этом списке**. Не добавляются `Classical.choose`, действие
по умолчанию, утверждение о физической безопасности или произвольный вещественный поиск.

Адаптер точечной модели приводит целочисленное качество к старому интерфейсу контроллера
с вещественными значениями. Его эквивалентность гварда и равенство со старой
минимальной стоимостью используют эту модель приведения; они не исполняют произвольный вещественный CE.
Полнота входного списка — отдельная явная посылка всякий раз,
когда утверждается минимальность по всему Fintype. Инструментированные счётчики — логические
вызовы гварда и парных отношений, а не аппаратные инструкции или задержка.
-/

namespace Hagi.Unified.ExecutableController

open Hagi.Unified.ExecutableSelection
open Hagi.Unified.ParetoExecution Hagi.Unified.QualityResourceMin

/-- Поданная дискретная точечная модель с носителем действий `A : Type`
старого контроллера. `safetyGuard` — только булев гейт допуска модели,
а не свидетельство физической безопасности. -/
structure DiscreteProgram (A : Type) (S : Type*) where
  actions : List A
  state : S
  step : A → S → S
  quality : S → ℤ
  safetyGuard : A → S → Bool
  memory : A → ℕ
  operations : A → ℕ
  memoryCap : ℕ
  operationsCap : ℕ
  qualityFloor : ℤ

/-- Полный исполняемый допуск в поданном состоянии. Качество проверяется
на фактическом преемнике. Булево короткое замыкание означает, что отклонённый
префикс не обязан вычислять каждое позднейшее поле или преемника. -/
def admissionGuard {A : Type} {S : Type*} (p : DiscreteProgram A S) (a : A) : Bool :=
  p.safetyGuard a p.state && decide (p.memory a ≤ p.memoryCap) &&
    decide (p.operations a ≤ p.operationsCap) &&
    decide (p.qualityFloor ≤ p.quality (p.step a p.state))

theorem admissionGuard_eq_true {A : Type} {S : Type*} (p : DiscreteProgram A S) (a : A) :
    admissionGuard p a = true ↔
      p.safetyGuard a p.state = true ∧
        p.memory a ≤ p.memoryCap ∧ p.operations a ≤ p.operationsCap ∧
        p.qualityFloor ≤ p.quality (p.step a p.state) := by
  simp [admissionGuard, and_assoc]

/-- Адаптер поданной точечной модели в старый контроллер
с вещественными значениями. Приводится только значение качества; `step` и ресурсы
не меняются. `safe` фиксирует гвард в фиксированном поданном состоянии. -/
@[reducible] def toController {A : Type} {S : Type*} (p : DiscreteProgram A S) :
    ControllerProblem A S where
  value s := (p.quality s : ℝ)
  step := p.step
  memory := p.memory
  operations := p.operations
  safe a := p.safetyGuard a p.state = true

instance {A : Type} {S : Type*} (p : DiscreteProgram A S) :
    DecidablePred (toController p).safe :=
  fun a => inferInstanceAs (Decidable (p.safetyGuard a p.state = true))

/-- Исполняемый гейт — в точности старая допустимость в контроллере
с целочисленным приведением. Оба направления покрывают произвольные знаки целочисленного качества. -/
theorem admissionGuard_iff_qualityEligible {A : Type} {S : Type*} [Fintype A]
    (p : DiscreteProgram A S) (a : A) :
    admissionGuard p a = true ↔
      qualityEligible (p := toController p) p.state p.memoryCap p.operationsCap
        (p.qualityFloor : ℝ) a := by
  rw [admissionGuard_eq_true, qualityEligible, mem_feasible (p := toController p)]
  constructor
  · rintro ⟨hsafe, hmemory, hoperations, hquality⟩
    refine ⟨⟨hsafe, hmemory, hoperations⟩, ?_⟩
    change (p.qualityFloor : ℝ) ≤ (p.quality (p.step a p.state) : ℝ)
    exact_mod_cast hquality
  · rintro ⟨⟨hsafe, hmemory, hoperations⟩, hquality⟩
    refine ⟨hsafe, hmemory, hoperations, ?_⟩
    change (p.qualityFloor : ℝ) ≤ (p.quality (p.step a p.state) : ℝ) at hquality
    exact_mod_cast hquality

/-- Результат отбора вместе с его явными счётчиками логической работы.
Это модельные счётчики, а не автоматически сгенерированный нативный профиль. -/
structure SelectionReport (A : Type) where
  selected : Option A
  guardCalls : ℕ
  comparisons : ℕ

/-- Один гейтируемый фильтр и одна существующая свёртка argmin. Оба проверяются
только через аудируемое ядро; вторая алгоритм минимизации не используется. -/
def selectionReport {A : Type} {S : Type*} (p : DiscreteProgram A S) : SelectionReport A :=
  let admitted := auditedFilter (admissionGuard p) p.actions
  let best := auditedArgmin (fun a => resourceCost (toController p) a) admitted.1
  { selected := best.1
    guardCalls := admitted.2
    comparisons := best.2 }

/-- Исполняемый отбор как опция; никакого искусственного действия по умолчанию. -/
def finiteSelection {A : Type} {S : Type*} (p : DiscreteProgram A S) : Option A :=
  (selectionReport p).selected

/-- Фактический преемник возвращённого действия в поданном состоянии. -/
def selectedNext {A : Type} {S : Type*} (p : DiscreteProgram A S) : Option S :=
  (finiteSelection p).map (fun a => p.step a p.state)

private theorem finiteSelection_eq_argmin {A : Type} {S : Type*} (p : DiscreteProgram A S) :
    finiteSelection p =
      List.argmin (fun a => resourceCost (toController p) a)
        (p.actions.filter (admissionGuard p)) := by
  unfold finiteSelection selectionReport
  simp only [auditedArgmin_fst, auditedFilter_fst]

private theorem finiteSelection_mem_argmin {A : Type} {S : Type*} (p : DiscreteProgram A S)
    {a : A} (ha : finiteSelection p = some a) :
    a ∈ List.argmin (fun a => resourceCost (toController p) a)
      (p.actions.filter (admissionGuard p)) := by
  rw [← finiteSelection_eq_argmin]
  simp [ha]

/-- Возвращённое действие действительно встречается в поданном списке и прошло
полный составной гвард. -/
theorem finiteSelection_mem {A : Type} {S : Type*} (p : DiscreteProgram A S)
    {a : A} (ha : finiteSelection p = some a) :
    a ∈ p.actions ∧ admissionGuard p a = true := by
  exact List.mem_filter.mp (List.argmin_mem (finiteSelection_mem_argmin p ha))

/-- Минимальная стоимость ресурсов с приоритетом памяти по всем допустимым элементам
входного списка. О незаявленных кандидатах ничего не утверждается. -/
theorem finiteSelection_minimum {A : Type} {S : Type*} (p : DiscreteProgram A S)
    {a : A} (ha : finiteSelection p = some a) (b : A)
    (hb : b ∈ p.actions) (hguard : admissionGuard p b = true) :
    resourceCost (toController p) a ≤ resourceCost (toController p) b := by
  exact List.le_of_mem_argmin (List.mem_filter.mpr ⟨hb, hguard⟩)
    (finiteSelection_mem_argmin p ha)

/-- Ни одно возвращённое действие ровно тогда, когда каждое входное действие не проходит гейт.
Свидетеля fallback нет, и теоремы о неизменности физического состояния нет. -/
theorem finiteSelection_none_iff {A : Type} {S : Type*} (p : DiscreteProgram A S) :
    finiteSelection p = none ↔
      ∀ a ∈ p.actions, admissionGuard p a = false := by
  rw [finiteSelection_eq_argmin, List.argmin_eq_none, List.filter_eq_nil_iff]
  constructor
  · intro h a ha
    have hg := h a ha
    cases hb : admissionGuard p a <;> simp_all
  · intro h a ha
    have hb := h a ha
    simp [hb]

/-- Опциональный преемник — фактический `step`, а не запись эффектов. -/
theorem selectedNext_eq_some {A : Type} {S : Type*} (p : DiscreteProgram A S)
    {a : A} (ha : finiteSelection p = some a) :
    selectedNext p = some (p.step a p.state) := by
  simp [selectedNext, ha]

/-- Счётчик гварда равен в точности числу поданных действий, включая
случай, когда отфильтрованный список кандидатов пуст. -/
theorem selectionReport_guardCalls {A : Type} {S : Type*} (p : DiscreteProgram A S) :
    (selectionReport p).guardCalls = p.actions.length := by
  simpa [selectionReport] using auditedFilter_snd (admissionGuard p) p.actions

/-- Сравнения парных отношений — на одно меньше, чем допущенных кандидатов,
или ноль, если нет допущенного кандидата. -/
theorem selectionReport_comparisons {A : Type} {S : Type*} (p : DiscreteProgram A S) :
    (selectionReport p).comparisons =
      (p.actions.filter (admissionGuard p)).length - 1 := by
  simpa [selectionReport, auditedFilter_fst] using
    auditedArgmin_snd (fun a => resourceCost (toController p) a)
      (auditedFilter (admissionGuard p) p.actions).1

/-- Счётчик вызовов отношений модели ограничен полным числом входов, но это
не минимум CPU, FLOPs, времени работы и не универсальная нижняя оценка поиска. -/
theorem selectionReport_comparisons_le {A : Type} {S : Type*} (p : DiscreteProgram A S) :
    (selectionReport p).comparisons ≤ p.actions.length := by
  rw [selectionReport_comparisons]
  exact (Nat.sub_le _ _).trans (List.length_filter_le _ _)

/-- Равенство со старой математической минимальной стоимостью в модели приведения,
при условии, что входной список покрывает каждое действие. Конкретные выбранные
действия могут различаться при ничьих по стоимости; равны только их стоимости ресурсов. -/
theorem finiteSelection_cost_eq_minimumResource {A : Type} {S : Type*} [Fintype A]
    (p : DiscreteProgram A S) {a : A} (ha : finiteSelection p = some a)
    (hcomplete : ∀ b, b ∈ p.actions) :
    resourceCost (toController p) a = resourceCost (toController p)
      (minimumResource (toController p) p.state p.memoryCap p.operationsCap
        (p.qualityFloor : ℝ) a
        ((admissionGuard_iff_qualityEligible p a).mp (finiteSelection_mem p ha).2)) := by
  let hquality : qualityEligible (toController p) p.state p.memoryCap p.operationsCap
      (p.qualityFloor : ℝ) a :=
    (admissionGuard_iff_qualityEligible p a).mp (finiteSelection_mem p ha).2
  change resourceCost (toController p) a = resourceCost (toController p)
    (minimumResource (toController p) p.state p.memoryCap p.operationsCap
      (p.qualityFloor : ℝ) a hquality)
  have hmin := minimumResource_spec (toController p) p.state p.memoryCap
    p.operationsCap (p.qualityFloor : ℝ) a hquality
  exact le_antisymm
    (finiteSelection_minimum p ha _ (hcomplete _)
      ((admissionGuard_iff_qualityEligible p _).mpr hmin.1))
    (hmin.2 a hquality)

end Hagi.Unified.ExecutableController
set_option linter.style.header false



