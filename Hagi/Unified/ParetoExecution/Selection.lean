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
import Mathlib.Data.List.MinMax
set_option linter.style.header false
set_option linter.unusedFintypeInType false

/-!
# Конечный контроллер исполнения Парето с ограничениями

Хорошо специфицированная КОНЕЧНАЯ политика на явно заданном семействе действий-
кандидатов: максимизировать цель при предикате модельной безопасности и отдельных
бюджетных потолках памяти / числа операций, используя РЕАЛЬНУЮ функцию следования
`step : A → S → S` математической модели (никакие синтезированные записи
«желаемых эффектов» не исполняются).

Проект:

* `feasible` переиспользует `Hagi.Growth.safeCandidates` на
  `safe a ∧ memory a ≤ M ∧ operations a ≤ C`.
* `score` — вложенный максимум Mathlib `Prod.Lex`
  `(value (step a s), −memory, −operations)`: качество имеет лексикографический
  приоритет, а меньшие ресурсы выигрывают при равном качестве БЕЗ произвольных
  весов скаляризации.
* `selection` — свидетель `Classical.choose` для `Finset.exists_max_image` по
  непустому допустимому множеству; `selectedNext` — его реальный последователь.

Точные границы области действия:

* Недоминирование (`selection_pareto`) выполняется ТОЛЬКО внутри заданного
  конечного допустимого семейства — не по всем возможным архитектурам и не как
  автоматическая оптимальность на реальных задачах.
* `value`, `memory`, `operations` — заявленные МОДЕЛЬНЫЕ цели и модельные единицы,
  подаваемые с задачей, а не физические измерения (никаких утверждений об
  оборудовании/IEEE/полном размере/универсальном обучении).
* Селектор использует `Classical.choice` и `ℝ`, так что это точный конечный
  математический выбор; исполняемый нативный оптимизатор не сертифицируется.
-/

namespace Hagi.Unified.ParetoExecution

open Prod.Lex

variable {A S : Type*}

/--  Конечная допустимая задача контроллера на явном семействе
кандидатов `A` и пространстве состояний `S`. Все поля — данные
модельного уровня, объявленные с задачей (цели/единицы), не измерения. -/
structure ControllerProblem (A S : Type*) where
  /-- Модельная цель для максимизации (больше — лучше). -/
  value : S → ℝ
  /-- Реальная функция следования модели: действие, состояние, следующее состояние. -/
  step : A → S → S
  /-- Стоимость действия по памяти, в модельных единицах. -/
  memory : A → ℕ
  /-- Стоимость действия по числу операций, в модельных единицах. -/
  operations : A → ℕ
  /-- Model-safety predicate (conditional on its model, not physical
  safety). -/
  safe : A → Prop

section Finite

variable {A : Type} {S : Type*} [Fintype A] {s : S}

@[reducible]
private def feasPred (p : ControllerProblem A S) (M C : ℕ) : A → Prop :=
  fun a => p.safe a ∧ p.memory a ≤ M ∧ p.operations a ≤ C

instance {p : ControllerProblem A S} [DecidablePred p.safe] (M C : ℕ) :
    DecidablePred (feasPred p M C) :=
  fun _ => inferInstance

/--  Конечное допустимое множество: `Hagi.Growth.safeCandidates` по
безопасности и потолкам памяти/операций. -/
def feasible (p : ControllerProblem A S) (memoryLimit operationLimit : ℕ)
    [DecidablePred p.safe] : Finset A :=
  Hagi.Growth.safeCandidates (feasPred p memoryLimit operationLimit)

@[simp] theorem mem_feasible {p : ControllerProblem A S} [DecidablePred p.safe]
    {M C : ℕ} {a : A} :
    a ∈ feasible p M C ↔ p.safe a ∧ p.memory a ≤ M ∧ p.operations a ≤ C := by
  simp [feasible, feasPred, Hagi.Growth.safeCandidates]

/--  Лексикографический счёт: сначала качество, затем МЕНЬШЕ памяти,
затем меньше операций. Неотрицательные целые стоимости ресурсов
берутся с отрицательным знаком, чтобы `≤` в порядке max-lex
предпочитало более дешёвые действия, без произвольных скалярных весов. -/
def score (p : ControllerProblem A S) (s : S) (a : A) : ℝ ×ₗ (ℤ ×ₗ ℤ) :=
  toLex (p.value (p.step a s), toLex (-(p.memory a : ℤ), -(p.operations a : ℤ)))

omit [Fintype A] in
/-- Действие с максимальным `score` в явном непустом конечном множестве `kept`.
В отличие от `selection`, этот сырой выбор не требует ни `Fintype A`, ни экземпляра safety. -/
noncomputable def selectionIn
    (p : ControllerProblem A S) (s : S)
    (kept : Finset A) (stay : A) (h_stay : stay ∈ kept) : A :=
  Classical.choose
    (Finset.exists_max_image kept (score p s) ⟨stay, h_stay⟩)

/-- Выбранное действие: свидетель `Classical.choose` максимального
`score` по непустому допустимому множеству (точный конечный выбор
через `Finset.exists_max_image`; невычислимо, потому что счёт в `ℝ`
в общем случае неразрешим). -/
noncomputable def selection (p : ControllerProblem A S) [DecidablePred p.safe] (s : S) (M C : ℕ)
    (stay : A) (h_stay : stay ∈ feasible p M C) : A :=
  selectionIn p s (feasible p M C) stay h_stay

/--  Мастер-спецификация выбора: допустимость выбранного действия плюс
свойство лексикографического максимума на допустимом множестве. -/
theorem selection_spec (p : ControllerProblem A S) [DecidablePred p.safe]
    (s : S) (M C : ℕ) (stay : A)
    (h_stay : stay ∈ feasible p M C) :
    selection p s M C stay h_stay ∈ feasible p M C
      ∧ ∀ a ∈ feasible p M C, score p s a ≤ score p s (selection p s M C stay h_stay) :=
  by
  have h := Classical.choose_spec
    (Finset.exists_max_image (feasible p M C) (score p s) ⟨stay, h_stay⟩)
  exact h

/--  Выбранное действие допустимо (безопасно и в пределах обоих
потолков ресурсов). -/
theorem selection_admissible (p : ControllerProblem A S) [DecidablePred p.safe] (s : S) (M C : ℕ)
    (stay : A) (h_stay : stay ∈ feasible p M C) :
    selection p s M C stay h_stay ∈ feasible p M C :=
  (selection_spec p s M C stay h_stay).1

/--  Выбранное действие максимизирует lex-счёт на допустимом множестве. -/
theorem selection_optimal (p : ControllerProblem A S) [DecidablePred p.safe]
    (s : S) (M C : ℕ) (stay : A)
    (h_stay : stay ∈ feasible p M C) :
    ∀ a ∈ feasible p M C, score p s a ≤ score p s (selection p s M C stay h_stay) :=
  (selection_spec p s M C stay h_stay).2

/--  Сужение допустимых действий до покрывающего по счёту подмножества
сохраняет выбранный счёт: оба выбора достигают одного лексикографического максимума. -/
theorem selection_score_eq_selectionIn
    (p : ControllerProblem A S) [DecidablePred p.safe]
    (s : S) (M C : ℕ)
    (kept : Finset A) (stay : A)
    (h_stay : stay ∈ kept)
    (hsub : kept ⊆ feasible p M C)
    (hcover : ∀ a ∈ feasible p M C,
      ∃ b ∈ kept, score p s a ≤ score p s b) :
    score p s (selection p s M C stay (hsub h_stay)) =
      score p s (selectionIn p s kept stay h_stay) := by
  have hkept :
      selectionIn p s kept stay h_stay ∈ kept ∧
        ∀ a ∈ kept,
          score p s a ≤ score p s (selectionIn p s kept stay h_stay) :=
    Classical.choose_spec
      (Finset.exists_max_image kept (score p s) ⟨stay, h_stay⟩)
  apply le_antisymm
  · obtain ⟨b, hb_kept, hb_score⟩ :=
      hcover (selection p s M C stay (hsub h_stay))
        (selection_admissible p s M C stay (hsub h_stay))
    exact hb_score.trans (hkept.2 b hb_kept)
  · exact selection_optimal p s M C stay (hsub h_stay)
      (selectionIn p s kept stay h_stay)
      (hsub hkept.1)

/--  Допустимые действия, слабо доминирующие некоторое действие из kept. -/
noncomputable def scoreDominatingIn
    (p : ControllerProblem A S) [DecidablePred p.safe]
    (s : S) (M C : ℕ) (kept : Finset A) : Finset A :=
  by
    classical
    exact (feasible p M C).filter
      (fun a => ∃ b ∈ kept, score p s b ≤ score p s a)

/--  Конверт, доминирующий банк, сохраняет точный выбранный счёт
без отдельной гипотезы покрытия. -/
theorem selection_score_eq_selectionIn_scoreDominatingIn
    (p : ControllerProblem A S) [DecidablePred p.safe]
    (s : S) (M C : ℕ)
    (kept : Finset A) (stay : A)
    (h_stay : stay ∈ kept)
    (hsub : kept ⊆ feasible p M C) :
    score p s (selection p s M C stay (hsub h_stay)) =
      score p s (selectionIn p s (scoreDominatingIn p s M C kept) stay
        (by
          exact Finset.mem_filter.mpr
            ⟨hsub h_stay, stay, h_stay, le_rfl⟩)) := by
  classical
  let h_new_stay : stay ∈ scoreDominatingIn p s M C kept := by
    exact Finset.mem_filter.mpr ⟨hsub h_stay, stay, h_stay, le_rfl⟩
  have hsub_new : scoreDominatingIn p s M C kept ⊆ feasible p M C := by
    intro a ha
    exact (Finset.mem_filter.mp ha).1
  apply selection_score_eq_selectionIn p s M C
    (scoreDominatingIn p s M C kept) stay h_new_stay hsub_new
  intro a ha
  let m := selection p s M C stay (hsub h_stay)
  have hm_feasible : m ∈ feasible p M C := by
    exact selection_admissible p s M C stay (hsub h_stay)
  have hm_new : m ∈ scoreDominatingIn p s M C kept := by
    apply Finset.mem_filter.mpr
    refine ⟨hm_feasible, stay, h_stay, ?_⟩
    exact selection_optimal p s M C stay (hsub h_stay) stay (hsub h_stay)
  exact ⟨m, hm_new, selection_optimal p s M C stay (hsub h_stay) a ha⟩

/--  При двух допустимых действиях строгое возрастание цели от действия `0`
к действию `1` заставляет лексикографический выбор взять действие `1`. -/
theorem selection_eq_one_of_value_lt {S : Type*}
    (p : ControllerProblem (Fin 2) S) [DecidablePred p.safe]
    (w : S) (M C : ℕ) (h0 : (0 : Fin 2) ∈ feasible p M C)
    (h1 : (1 : Fin 2) ∈ feasible p M C)
    (hvalue : p.value (p.step 0 w) < p.value (p.step 1 w)) :
    selection p w M C 0 h0 = 1 := by
  have hval : (selection p w M C 0 h0).val = 0
      ∨ (selection p w M C 0 h0).val = 1 := by omega
  rcases hval with h | h
  · exfalso
    have hs := selection_optimal p w M C 0 h0 1 h1
    have hsel : selection p w M C 0 h0 = 0 := Fin.ext h
    rw [hsel] at hs
    have hfst : p.value (p.step 1 w) ≤ p.value (p.step 0 w) :=
      Prod.Lex.monotone_fst _ _ hs
    linarith
  · exact Fin.ext h

/--  Реальное состояние-последователь, порождённое выбранным действием. -/
noncomputable def selectedNext (p : ControllerProblem A S) [DecidablePred p.safe]
    (s : S) (M C : ℕ) (stay : A)
    (h_stay : stay ∈ feasible p M C) : S :=
  p.step (selection p s M C stay h_stay) s

/--  Оптимальность качества внутри допустимого семейства: ни у одного
допустимого действия нет следующего состояния с более высокой целью. -/
theorem selection_quality_optimal (p : ControllerProblem A S)
    [DecidablePred p.safe] (s : S) (M C : ℕ)
    (stay : A) (h_stay : stay ∈ feasible p M C) :
    ∀ a ∈ feasible p M C,
      p.value (p.step a s) ≤ p.value (selectedNext p s M C stay h_stay) := by
  intro a ha
  exact Prod.Lex.monotone_fst _ _ (selection_optimal p s M C stay h_stay a ha)

/--  Если базовая линия сохраняет состояние неизменным, выбор не хуже
её по качеству. -/
theorem selection_quality_ge_stay (p : ControllerProblem A S)
    [DecidablePred p.safe] (s : S) (M C : ℕ)
    (stay : A) (h_stay : stay ∈ feasible p M C) (hid : p.step stay s = s) :
    p.value s ≤ p.value (selectedNext p s M C stay h_stay) := by
  have h := selection_quality_optimal p s M C stay h_stay stay h_stay
  rwa [hid] at h

/--  Потолки ресурсов выполнены для выбранного действия (из допустимости). -/
theorem selection_memory_le (p : ControllerProblem A S) [DecidablePred p.safe]
    (s : S) (M C : ℕ) (stay : A)
    (h_stay : stay ∈ feasible p M C) : p.memory (selection p s M C stay h_stay) ≤ M :=
  (mem_feasible.mp (selection_admissible p s M C stay h_stay)).2.1

/--  Потолки ресурсов выполнены для выбранного действия (из допустимости). -/
theorem selection_operations_le (p : ControllerProblem A S) [DecidablePred p.safe]
    (s : S) (M C : ℕ) (stay : A)
    (h_stay : stay ∈ feasible p M C) : p.operations (selection p s M C stay h_stay) ≤ C :=
  (mem_feasible.mp (selection_admissible p s M C stay h_stay)).2.2

/-- **Парето-недоминирование внутри точного конечного допустимого
множества.** Если допустимый конкурент сравнялся с выбранным
качеством, расходуя не больше памяти и не больше операций, то все три
координаты РАВНЫ: ни одно допустимое действие не доминирует выбор
строго. Это не утверждение обо всех возможных архитектурах, не
скаляризация и не автоматическая оптимальность на реальных задачах. -/
theorem selection_pareto (p : ControllerProblem A S) [DecidablePred p.safe]
    (s : S) (M C : ℕ) (stay : A)
    (h_stay : stay ∈ feasible p M C) {a : A} (ha : a ∈ feasible p M C)
    (hq : p.value (selectedNext p s M C stay h_stay) ≤ p.value (p.step a s))
    (hm : p.memory a ≤ p.memory (selection p s M C stay h_stay))
    (ho : p.operations a ≤ p.operations (selection p s M C stay h_stay)) :
    p.value (p.step a s) = p.value (selectedNext p s M C stay h_stay)
      ∧ p.memory a = p.memory (selection p s M C stay h_stay)
      ∧ p.operations a = p.operations (selection p s M C stay h_stay) := by
  have hsa : score p s a ≤ score p s (selection p s M C stay h_stay) :=
    selection_optimal p s M C stay h_stay a ha
  have hle1 : p.value (p.step a s) ≤
      p.value (p.step (selection p s M C stay h_stay) s) :=
    Prod.Lex.monotone_fst _ _ hsa
  have hveq : p.value (p.step a s) =
      p.value (p.step (selection p s M C stay h_stay) s) :=
    le_antisymm hle1 hq
  have hlex : p.value (p.step a s) <
      p.value (p.step (selection p s M C stay h_stay) s)
      ∨ (p.value (p.step a s) =
          p.value (p.step (selection p s M C stay h_stay) s)
          ∧ toLex (-(p.memory a : ℤ), -(p.operations a : ℤ))
              ≤ toLex (-(p.memory (selection p s M C stay h_stay) : ℤ),
                  -(p.operations (selection p s M C stay h_stay) : ℤ))) :=
    Prod.Lex.toLex_le_toLex.mp hsa
  rcases hlex with hlt | hval
  · linarith
  · obtain ⟨hval, hinner⟩ := hval
    rcases Prod.Lex.toLex_le_toLex.mp hinner with hlt2 | ⟨heq2, hle2⟩
    · exact absurd hlt2 (by omega)
    · have hmeq : p.memory a = p.memory (selection p s M C stay h_stay) := by
        have hz : (p.memory a : ℤ) = p.memory (selection p s M C stay h_stay) := by
          linarith
        omega
      have hoeq : p.operations a = p.operations (selection p s M C stay h_stay) := by
        have hz : (p.operations a : ℤ) = p.operations (selection p s M C stay h_stay) := by
          have h2 : (p.operations (selection p s M C stay h_stay) : ℤ) ≤ p.operations a := by
            linarith
          have h1 : (p.operations a : ℤ) ≤ p.operations (selection p s M C stay h_stay) := by
            exact_mod_cast ho
          linarith
        omega
      exact ⟨hveq, hmeq, hoeq⟩

/--  **Откат к тождеству.** Если базовая линия `stay` — единственное
допустимое действие, выбор равен в точности `stay`. -/
theorem selection_fallback (p : ControllerProblem A S) [DecidablePred p.safe]
    (s : S) (M C : ℕ) (stay : A)
    (h_stay : stay ∈ feasible p M C)
    (honly : ∀ a, a ≠ stay → a ∉ feasible p M C) :
    selection p s M C stay h_stay = stay := by
  by_contra hne
  exact honly _ hne (selection_admissible p s M C stay h_stay)

/--  При откате с базовой линией, фиксирующей состояние, исполненный
последователь — в точности текущее состояние: никакой иной эффект не исполняется. -/
theorem next_fallback (p : ControllerProblem A S) [DecidablePred p.safe]
    (s : S) (M C : ℕ) (stay : A)
    (h_stay : stay ∈ feasible p M C)
    (honly : ∀ a, a ≠ stay → a ∉ feasible p M C) (hid : p.step stay s = s) :
    selectedNext p s M C stay h_stay = s := by
  rw [selectedNext, selection_fallback p s M C stay h_stay honly, hid]

end Finite

section Robust

/-!
### Устойчивый выбор при ограниченной оценке

Фронтир за пределами точного выбора: контроллеру может быть доступна только
`estimate` модельной цели в состояниях-последователях, с равномерной оценкой
ошибки `eps ≥ 0` по реальным последователям семейства кандидатов. Запуск ТОЧНОГО
конечного селектора на задаче с заменённой оценкой даёт последователя,
`2*eps`-приближённо оптимального по ИСТИННОЙ цели против каждого
допустимого конкурента — и это лучшее, что можно утверждать: в пределах оценки выбранный
по оценке последователь может быть РЕАЛЬНО хуже базовой линии, если не выполнены
дальнейшие условия (`p.safe`, положительные зазоры). Потолки ресурсов остаются
точными, потому что допустимость использует исходные поля
`memory`/`operations`, которых замена оценки не касается.
-/

variable {A : Type} {S : Type*} [Fintype A]

/-- Обновление записи, заменяющее ТОЛЬКО модельную цель `value` на
`estimate : S → ℝ`. `step`, `memory`, `operations` и `safe`
сохраняются по определению. Помечено reducible, чтобы поиск экземпляров и
`rfl` видят неизменённые поля. -/
@[reducible] def withEstimatedValue (p : ControllerProblem A S)
    (estimate : S → ℝ) : ControllerProblem A S := { p with value := estimate }

omit [Fintype A] in
@[simp] theorem withEstimatedValue_step (p : ControllerProblem A S)
    (estimate : S → ℝ) (a : A) (s : S) :
    (withEstimatedValue p estimate).step a s = p.step a s := rfl

/-- Допустимость не затронута обновлением оценки: допустимое множество
зависит только от `safe`/`memory`/`operations`, поэтому потолки
бюджета остаются точными при ограниченной оценке качества. -/
theorem mem_feasible_withEstimatedValue (p : ControllerProblem A S)
    [DecidablePred p.safe] (estimate : S → ℝ) {M C : ℕ} {a : A} :
    a ∈ feasible (withEstimatedValue p estimate) M C ↔ a ∈ feasible p M C := by
  simp [mem_feasible]

/--  Устойчивый последователь: запуск точного конечного селектора на
задаче с заменённой оценкой. Его выход — РЕАЛЬНЫЙ последователь
ИСХОДНОГО `p.step`, исполненный допустимым действием ИСХОДНОЙ задачи
(см. `robustNext_eq`); ничего в оценивании качества не меняет
потолки ресурсов или модельную безопасность. -/
noncomputable def robustNext (p : ControllerProblem A S) [DecidablePred p.safe]
    (estimate : S → ℝ) (s : S) (M C : ℕ) (stay : A)
    (h_stay : stay ∈ feasible p M C) : S :=
  selectedNext (withEstimatedValue p estimate) s M C stay
    ((mem_feasible_withEstimatedValue p estimate).mpr h_stay)

/--  Устойчивый последователь — реальный последователь `p.step` от
допустимого действия ИСХОДНОЙ задачи: точная безопасность и потолки
ресурсов, оценивалась только цель. -/
theorem robustNext_eq (p : ControllerProblem A S) [DecidablePred p.safe]
    (estimate : S → ℝ) (s : S) (M C : ℕ) (stay : A)
    (h_stay : stay ∈ feasible p M C) :
    ∃ a ∈ feasible p M C, robustNext p estimate s M C stay h_stay = p.step a s := by
  have h' : stay ∈ feasible (withEstimatedValue p estimate) M C :=
    (mem_feasible_withEstimatedValue p estimate).mpr h_stay
  exact ⟨selection (withEstimatedValue p estimate) s M C stay h',
    (mem_feasible_withEstimatedValue p estimate).mp
      (selection_admissible (withEstimatedValue p estimate) s M C stay h'), rfl⟩

/--  **Нижняя оценка приближённого качества.** Если `estimate`
равномерно приближает истинную цель на реальных последователях в
пределах `eps`, то для КАЖДОГО допустимого действия исходной задачи
истинное качество устойчивого последователя ниже качества этого
действия самое большее на `2*eps`: `q_a ≤ est_a + eps ≤ est_sel + eps ≤ q_sel + 2*eps`.
Для этой приближённой гарантии порог положительного зазора не нужен. -/
theorem robust_quality_lower (p : ControllerProblem A S) [DecidablePred p.safe]
    (estimate : S → ℝ) (s : S) (M C : ℕ) (stay : A)
    (h_stay : stay ∈ feasible p M C) (eps : ℝ) (_heps : 0 ≤ eps)
    (herr : ∀ a : A, |p.value (p.step a s) - estimate (p.step a s)| ≤ eps) :
    ∀ a ∈ feasible p M C,
      p.value (p.step a s) - 2 * eps
        ≤ p.value (robustNext p estimate s M C stay h_stay) := by
  intro a ha
  have h' : stay ∈ feasible (withEstimatedValue p estimate) M C :=
    (mem_feasible_withEstimatedValue p estimate).mpr h_stay
  have hsel := selection_quality_optimal (withEstimatedValue p estimate) s M C stay h' a
    ((mem_feasible_withEstimatedValue p estimate).mpr ha)
  have ha1 := (abs_le.mp (herr a)).1
  have ha2 := (abs_le.mp (herr a)).2
  set sel := selection (withEstimatedValue p estimate) s M C stay h' with hseldef
  have hs1 := (abs_le.mp (herr sel)).1
  have hs2 := (abs_le.mp (herr sel)).2
  have h3 : estimate (p.step a s) ≤ estimate (p.step sel s) := hsel
  change p.value (p.step a s) - 2 * eps ≤ p.value (p.step sel s)
  linarith

/--  Семейство с полным прокси-счётом сохраняет ограниченную гарантию истинного качества. -/
theorem robust_quality_lower_selectionIn
    (p : ControllerProblem A S) [DecidablePred p.safe]
    (estimate : S → ℝ) (s : S) (M C : ℕ)
    (kept : Finset A) (stay : A) (h_stay : stay ∈ kept)
    (hsub : kept ⊆ feasible p M C)
    (hcover : ∀ a ∈ feasible (withEstimatedValue p estimate) M C,
      ∃ b ∈ kept,
        score (withEstimatedValue p estimate) s a ≤
          score (withEstimatedValue p estimate) s b)
    (eps : ℝ) (_heps : 0 ≤ eps)
    (herr : ∀ a : A,
      |p.value (p.step a s) - estimate (p.step a s)| ≤ eps) :
    ∀ a ∈ feasible p M C,
      p.value (p.step a s) - 2 * eps ≤
        p.value (p.step
          (selectionIn (withEstimatedValue p estimate)
            s kept stay h_stay) s) := by
  have hsube : kept ⊆ feasible (withEstimatedValue p estimate) M C :=
    fun _ ha => (mem_feasible_withEstimatedValue p estimate).mpr (hsub ha)
  have hscore := selection_score_eq_selectionIn
    (withEstimatedValue p estimate) s M C kept stay h_stay hsube hcover
  have hfst_le := Prod.Lex.monotone_fst _ _ hscore.le
  have hfst_ge := Prod.Lex.monotone_fst _ _ hscore.ge
  change estimate (p.step (selection (withEstimatedValue p estimate)
      s M C stay (hsube h_stay)) s) ≤
    estimate (p.step (selectionIn (withEstimatedValue p estimate)
      s kept stay h_stay) s) at hfst_le
  change estimate (p.step (selectionIn (withEstimatedValue p estimate)
      s kept stay h_stay) s) ≤
    estimate (p.step (selection (withEstimatedValue p estimate)
      s M C stay (hsube h_stay)) s) at hfst_ge
  have hest := le_antisymm hfst_le hfst_ge
  intro a ha
  have hopt := selection_quality_optimal (withEstimatedValue p estimate)
    s M C stay (hsube h_stay) a
    ((mem_feasible_withEstimatedValue p estimate).mpr ha)
  change estimate (p.step a s) ≤
    estimate (p.step (selection (withEstimatedValue p estimate)
      s M C stay (hsube h_stay)) s) at hopt
  have ha2 := (abs_le.mp (herr a)).2
  have hn1 := (abs_le.mp (herr
    (selectionIn (withEstimatedValue p estimate) s kept stay h_stay))).1
  linarith only [ha2, hopt, hest, hn1]

/--  Конверт, доминирующий банк, сохраняет ограниченную гарантию истинного
качества без отдельной посылки покрытия. Собственный максимизатор конверта покрывает
всё допустимое семейство за счёт точного равенства счёта глобального и суженного. -/
theorem robust_quality_lower_selectionIn_scoreDominatingIn
    (p : ControllerProblem A S) [DecidablePred p.safe]
    (estimate : S → ℝ) (s : S) (M C : ℕ)
    (kept : Finset A) (stay : A) (h_stay : stay ∈ kept)
    (hsub : kept ⊆ feasible p M C)
    (eps : ℝ) (_heps : 0 ≤ eps)
    (herr : ∀ a : A,
      |p.value (p.step a s) - estimate (p.step a s)| ≤ eps) :
    ∀ a ∈ feasible p M C,
      p.value (p.step a s) - 2 * eps ≤
        p.value (p.step
          (selectionIn (withEstimatedValue p estimate)
            s (scoreDominatingIn (withEstimatedValue p estimate)
              s M C kept) stay (by
                exact Finset.mem_filter.mpr
                  ⟨(mem_feasible_withEstimatedValue p estimate).mpr
                    (hsub h_stay), stay, h_stay, le_rfl⟩)) s) := by
  classical
  let pE := withEstimatedValue p estimate
  let E := scoreDominatingIn pE s M C kept
  have hsubE : kept ⊆ feasible pE M C := by
    intro a ha
    exact (mem_feasible_withEstimatedValue p estimate).mpr (hsub ha)
  have hStayE : stay ∈ E := by
    exact Finset.mem_filter.mpr ⟨hsubE h_stay, stay, h_stay, le_rfl⟩
  have hEnvelopeSub : E ⊆ feasible pE M C := by
    intro a ha
    exact (Finset.mem_filter.mp ha).1
  have hscore := selection_score_eq_selectionIn_scoreDominatingIn
    pE s M C kept stay h_stay hsubE
  have hrestricted :
      selectionIn pE s E stay hStayE ∈ E :=
    (Classical.choose_spec
      (Finset.exists_max_image E (score pE s) ⟨stay, hStayE⟩)).1
  have hcover : ∀ a ∈ feasible pE M C,
      ∃ b ∈ E, score pE s a ≤ score pE s b := by
    intro a ha
    refine ⟨selectionIn pE s E stay hStayE, hrestricted, ?_⟩
    exact (selection_optimal pE s M C stay (hsubE h_stay) a ha).trans_eq hscore
  have hsubActual : E ⊆ feasible p M C := by
    intro a ha
    exact (mem_feasible_withEstimatedValue p estimate).mp (hEnvelopeSub ha)
  exact robust_quality_lower_selectionIn p estimate s M C E stay hStayE
    hsubActual hcover eps _heps herr

/--  **Устранение противоречивого зазора.** При той же ограниченной ошибке
РЕАЛЬНОЕ качество ни одного допустимого кандидата не может строго превосходить
качество устойчивого последователя более чем на `2*eps`. Это прямое устранение
через `robust_quality_lower`, а не истинная теорема о точном argmax. -/
theorem robust_quality_gap (p : ControllerProblem A S) [DecidablePred p.safe]
    (estimate : S → ℝ) (s : S) (M C : ℕ) (stay : A)
    (h_stay : stay ∈ feasible p M C) (eps : ℝ) (_heps : 0 ≤ eps)
    (herr : ∀ a : A, |p.value (p.step a s) - estimate (p.step a s)| ≤ eps) :
    ∀ a ∈ feasible p M C,
      ¬ (p.value (robustNext p estimate s M C stay h_stay) + 2 * eps
          < p.value (p.step a s)) := by
  intro a ha hcontra
  have h := robust_quality_lower p estimate s M C stay h_stay eps _heps herr a ha
  linarith

/--  **Откат устойчив к порче.** Если базовая линия `stay` — единственное допустимое
действие ИСХОДНОЙ задачи и фиксирует состояние, устойчивый последователь равен
в точности `s` — даже при произвольно испорченных оценках, так как все
альтернативы недопустимы. Заметьте, это НЕ обещает реального улучшения качества
в общем случае: при испорченной оценке, допускающей улучшение, неотставание от
базовой линии может нарушаться в пределах оценки `2*eps`, если не выполнены
дополнительные условия безопасности/зазора. -/
theorem robustNext_fallback (p : ControllerProblem A S) [DecidablePred p.safe]
    (estimate : S → ℝ) (s : S) (M C : ℕ) (stay : A)
    (h_stay : stay ∈ feasible p M C)
    (honly : ∀ a, a ≠ stay → a ∉ feasible p M C) (hid : p.step stay s = s) :
    robustNext p estimate s M C stay h_stay = s := by
  have h' : stay ∈ feasible (withEstimatedValue p estimate) M C :=
    (mem_feasible_withEstimatedValue p estimate).mpr h_stay
  have honly' : ∀ a, a ≠ stay → a ∉ feasible (withEstimatedValue p estimate) M C :=
    fun a ha hmem => honly a ha ((mem_feasible_withEstimatedValue p estimate).mp hmem)
  exact next_fallback (withEstimatedValue p estimate) s M C stay h' honly' hid

end Robust

section Stage

variable {A : Type*} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/--  **Модельный адаптер от свежих входов этапа к реальным
последователям**: последователь каждого действия — существующий
`Hagi.Model.advance`, применённый к свежему `StageInput` на действие.
Это отображает измеренные входы цикла в реальную функцию следования
модели — это математический адаптер, а не исполнение на оборудовании. -/
def stageFamily (inputs : A → Hagi.Model.StageInput X) :
    A → Hagi.System.GrowthState X → Hagi.System.GrowthState X :=
  fun a S => Hagi.Model.advance S (inputs a)

/--  Ledger возможностей адаптера берётся дословно из входа цикла:
свежие приращения на цикл, а не скопированная запись эффектов. -/
theorem stageFamily_capability (inputs : A → Hagi.Model.StageInput X) (a : A)
    (S : Hagi.System.GrowthState X) :
    (stageFamily inputs a S).capability = S.capability + (inputs a).eff.growGain :=
  Hagi.Model.advance_capability S (inputs a)

end Stage

end Hagi.Unified.ParetoExecution
set_option linter.style.header false

/-!
# Устойчивый выбор с защитой и неотставанием от базовой линии

Этот аддитивный контроллер использует существующий устойчивый конечный селектор
только когда некоторое допустимое действие улучшает оценочное качество последователя
stay не менее чем на `2 * eps`. Иначе он прямо исполняет последователя stay.

При поточечной оценке абсолютной ошибки на всех текущих допустимых последователях
истинная модельная оценка выбранного последователя не ниже, чем у последователя stay.
Это детерминированное условное утверждение, а не утверждение о вероятности,
эмпирической эффективности или физической безопасности.
-/

namespace Hagi.Unified.GuardedRobustSelection

open Hagi.Unified.ParetoExecution

variable {A : Type} {S : Type*} [Fintype A]

/--  Некоторое исходное допустимое действие имеет оценочное качество
последователя минимум на `2 * eps` выше оценочного качества последователя stay. -/
def estimatedUpgrade (p : ControllerProblem A S) [DecidablePred p.safe]
    (estimate : S → ℝ) (eps : ℝ) (s : S) (M C : ℕ) (stay : A) : Prop :=
  ∃ a ∈ feasible p M C,
    estimate (p.step stay s) + 2 * eps ≤ estimate (p.step a s)

/--  Использовать существующий устойчивый последователь ровно когда
выполнено `estimatedUpgrade`; иначе вернуть реального последователя stay. -/
noncomputable def guardedRobustNext (p : ControllerProblem A S)
    [DecidablePred p.safe] (estimate : S → ℝ) (eps : ℝ) (s : S)
    (M C : ℕ) (stay : A) (h0 : stay ∈ feasible p M C) : S := by
  classical
  exact if estimatedUpgrade p estimate eps s M C stay then
    robustNext p estimate s M C stay h0
  else
    p.step stay s

/--  Без оценённого улучшения обёртка исполняет последователя stay. -/
theorem guardedRobustNext_of_no_upgrade (p : ControllerProblem A S)
    [DecidablePred p.safe] (estimate : S → ℝ) (eps : ℝ) (s : S)
    (M C : ℕ) (stay : A) (h0 : stay ∈ feasible p M C)
    (h : ¬ estimatedUpgrade p estimate eps s M C stay) :
    guardedRobustNext p estimate eps s M C stay h0 = p.step stay s := by
  unfold guardedRobustNext
  exact if_neg h

/--  Защищённый последователь — реальный последователь исходного
допустимого действия, взята ли устойчивая ветка или ветка stay. -/
theorem guardedRobustNext_exists (p : ControllerProblem A S)
    [DecidablePred p.safe] (estimate : S → ℝ) (eps : ℝ) (s : S)
    (M C : ℕ) (stay : A) (h0 : stay ∈ feasible p M C) :
    ∃ a ∈ feasible p M C,
      guardedRobustNext p estimate eps s M C stay h0 = p.step a s := by
  classical
  by_cases hup : estimatedUpgrade p estimate eps s M C stay
  · obtain ⟨a, ha, hnext⟩ := robustNext_eq p estimate s M C stay h0
    refine ⟨a, ha, ?_⟩
    unfold guardedRobustNext
    rw [if_pos hup]
    exact hnext
  · exact ⟨stay, h0, guardedRobustNext_of_no_upgrade
      p estimate eps s M C stay h0 hup⟩

/--  Ограниченная поточечная ошибка оценки и защитный порог `2 * eps`
влекут неотставание истинного качества от реального последователя stay. -/
theorem guardedRobustNext_quality_ge_stay (p : ControllerProblem A S)
    [DecidablePred p.safe] (estimate : S → ℝ) (eps : ℝ) (s : S)
    (M C : ℕ) (stay : A) (h0 : stay ∈ feasible p M C)
    (herr : ∀ a ∈ feasible p M C,
      |p.value (p.step a s) - estimate (p.step a s)| ≤ eps) :
    p.value (p.step stay s) ≤
      p.value (guardedRobustNext p estimate eps s M C stay h0) := by
  classical
  by_cases hup : estimatedUpgrade p estimate eps s M C stay
  · have hguard : guardedRobustNext p estimate eps s M C stay h0 =
        robustNext p estimate s M C stay h0 := by
      unfold guardedRobustNext
      rw [if_pos hup]
    obtain ⟨a, ha, hmargin⟩ := hup
    obtain ⟨b, hb, hnext⟩ :=
      guardedRobustNext_exists p estimate eps s M C stay h0
    have hm0 := (mem_feasible_withEstimatedValue p estimate).mpr h0
    have hchoice := selection_quality_optimal (withEstimatedValue p estimate)
      s M C stay hm0 a ((mem_feasible_withEstimatedValue p estimate).mpr ha)
    have hrob : robustNext p estimate s M C stay h0 = p.step b s :=
      hguard.symm.trans hnext
    change estimate (p.step a s) ≤
      estimate (robustNext p estimate s M C stay h0) at hchoice
    rw [hrob] at hchoice
    have hbase := (abs_le.mp (herr stay h0)).2
    have hb_error := (abs_le.mp (herr b hb)).1
    rw [hnext]
    linarith
  · rw [guardedRobustNext_of_no_upgrade p estimate eps s M C stay h0 hup]

end Hagi.Unified.GuardedRobustSelection
