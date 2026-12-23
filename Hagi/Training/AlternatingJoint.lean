/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Hagi.Model.CEJacobianMajorizer
import Hagi.Training.CRMSM
import Hagi.Theory.MasterTheorem
import Hagi.State.TrainTrajectory

/-!
# Чередующееся совместное обновление — кусочно-сертифицированная траектория с фазовыми гейтами

Это ОСЛАБЛЯЕТ предел `crmsm_joint_separation`
через ЧЕРЕДУЮЩЕЕСЯ расписание. Экстрактор обновляется РЕДКО
(на границах фаз, каждые `K` шагов, период) и
допускается только через гейт повторной сертификации; между границами
экстрактор ЗАМОРОЖЕН, поэтому теоремы спуска head (через
связку, мастер-шаги) применимы ДОСЛОВНО — предусловие
леммы о разделении выполняется благодаря ЗАМОРОЗКЕ, а не равенству
совместного обновления. Гарантия каждого раунда
условна по замороженной другой стороне.

## Что доказывает этот модуль

- ВНУТРИ фазы (`HeadPhase`, `head_phase_certified`,
  `head_phase_bound`): при замороженном экстракторе каждый шаг head
  несёт `HeadControl` (мост применяется без изменений), и
  фаза телескопически суммирует универсальные падения.
- НА границе (`ExtractorBoundary`, `extractor_phase_admitted`,
  `boundary_refusal_freezes`): экстрактор может сдвигаться ТОЛЬКО через
  правило допуска (никаких свободно плавающих решений; неположительная
  маржа ⇒ отказ), ТОЛЬКО в кратных периода расписания `K`,
  а изменение loss через границу ограничено явной
  посылкой `delta ≥ 0`. Отказ замораживает экстрактор —
  следующая фаза идёт при ТОМ ЖЕ экстракторе, так что теоремы
  для head применимы снова (безопасная деградация, а НЕ тупик).
- ПО всей траектории (`AlternatingTrajectory`,
  `alternating_trajectory_bound`): полная цель ограничена
  старт − Σ сертифицированных падений + Σ штрафов + Σ повреждений на границах
  (телескоп по дисциплине видов шагов).

## Чего этот модуль НЕ доказывает

`crmsm_joint_separation` НАМЕРЕННО не затронут: одновременное
одношаговое совместное обновление экстрактора+head остаётся
непокрытым. Чередование даёт кусочно-сертифицированную
траекторию выше; это частичный результат, а не её замена.
замена этой теоремы.

## Штырьки честности

- **Оценка повреждения — ПОСЫЛКА, с ВЫВЕДЕННЫМ аналогом.**
  `delta` — связывающий параметр на границу: `fullObjective s' ≤
  fullObjective s + delta`, `delta ≥ 0`. Выведенный аналог оценивает
  повреждение CE-канала: head CE 2-липшицева по логитам
  (sup-норма, `ce_head_lipschitz_in_logits`), отображение логитов head
  `headLip`-липшицево по ПРИЗНАКАМ (посылка), а ИЗМЕРЕННОЕ
  смещение экстрактора `D` — свежий незацикленный
  параметр (`ExtractorSpec.lip` оценивает ОДИН экстрактор на ДВУХ
  входах — он не может оценить два экстрактора). Композиция:
  `boundary_damage_bound` / `derived_boundary_damage` дают
  `|ΔCE| ≤ 2 * headLip * D`, а вариант траектории
  `alternating_trajectory_bound_derived` заменяет каждое `delta`
  на выведенное `2 * headLip * D`. Мост признак → fullObjective
  остаётся ОТКРЫТЫМ: в выведенном варианте канал fullObjective
  остаётся в форме посылки с ВЫВЕДЕННОЙ константой.
- **Повторная сертификация — посылка СУЩЕСТВОВАНИЯ.** При допуске
 свежий сертифицированный носитель head `U'` (свежие константы
 согласования/кривизны A', C' из полей `UniversalSafeStep`) должен СУЩЕСТВОВАТЬ
 при новом экстракторе. Это канал потребителя для запуска
 следующей `HeadPhase`; оценка траектории от него не зависит,
 и его значения здесь не строятся.
- Содержание оценки — РАЗЛОЖЕНИЕ (падения, штрафы,
 повреждения на границах разделены) плюс теоремы дисциплины (экстрактор
 сдвигают только допущенные границы и только в кратных
 `K`); потребитель, подставляющий огромные `delta`, получает слабую оценку —
 это честная цена формы посылки.

Решение по слою: Training, как и CRMSM — модуль
единственный слой, который видит скелет CR-MSM, мастер-теорему и
носитель.
-/


open Hagi.Semantics Hagi.Training Hagi.Theory Hagi.State
open Hagi.Training.CRMSM

namespace Hagi.Training.AlternatingJoint

/-! ## Чередующееся расписание -/

/-- Чередующееся расписание: экстрактор может обновляться только каждые
`K` шагов (период редких обновлений). Сама дисциплина периода
переносится `AlternatingTrajectory.periodic`; эта запись
закрепляет период и его положительность. -/
structure AlternatingSchedule where
  /-- Период редкости: шаги экстрактора только в кратных K. -/
  K : ℕ
  /-- Период положителен (вырожденное расписание K = 0 сделало бы
 каждый шаг границей и исключено). -/
  K_pos : 0 < K

/-! ## Фазы head: экстрактор заморожен -/

variable {Θ X V F : Type} [NormedAddCommGroup X] [NormedAddCommGroup F]
variable {mE rE dE : ℕ}

/-- Фаза head длины `K` при ЗАМОРОЖЕННОМ экстракторе: последовательность
блоков CR-MSM, экстракторы которых все равны экстрактору начала фазы,
и траектория параметров head, следующая
универсальным шагам. Посылка заморозки — это именно то, что позволяет
 применить связку head — предусловие леммы о разделении выполняется
благодаря заморозке, а не аргументу о совместном обновлении. -/
structure HeadPhase (K : ℕ) (U : Hagi.Theory.CEChain.UniversalSafeStep Θ)
    where
  /-- Блоки CR-MSM на протяжении фазы. -/
  blocks : ℕ → CRMSMBlock Θ X V F mE rE dE
  /-- Параметры head после каждого шага. -/
  θs : ℕ → Θ
  /-- Экстрактор ЗАМОРОЖЕН внутри фазы: экстрактор каждого блока
 равен экстрактору начала фазы. -/
  frozen : ∀ j ≤ K, (blocks j).extractor = (blocks 0).extractor
  /-- Head следует универсальному шагу с универсальным
 размером шага. -/
  headSteps : ∀ j < K, θs (j + 1) =
    U.step (θs j) (Hagi.Theory.CEChain.universalStepSize U (θs j))
  /-- Посылка кривизны выполняется в каждой посещённой точке head. -/
  curvaturePos : ∀ j ≤ K, 0 < U.curvature (θs j)

/-- Сертификация фазы: внутри фазы head КАЖДЫЙ шаг несёт
`HeadControl` — мост при фиксированном экстракторе применяется дословно,
канал равенства экстракторов поставляется заморозкой. Это
фазовый пересказ `crmsm_head_step_safe` для замороженной
последовательности; никакой новой математики. -/
theorem head_phase_certified (K : ℕ)
    (U : Hagi.Theory.CEChain.UniversalSafeStep Θ)
    (hp : HeadPhase (Θ := Θ) (X := X) (V := V) (F := F)
      (mE := mE) (rE := rE) (dE := dE) K U) (j : ℕ) (hj : j < K) :
    HeadControl (hp.blocks j) (hp.blocks (j + 1)) U (hp.θs j) :=
  crmsm_head_step_safe _ _
    ((hp.frozen j (by omega)).trans (hp.frozen (j + 1) (by omega)).symm)
    U _ (hp.curvaturePos j (by omega))

/-- Оценка фазы: при замороженном экстракторе loss head телескопически
складывает универсальные падения по всей фазе — фазовый
аналог пошагового `universal_descent`. -/
theorem head_phase_bound (K : ℕ)
    (U : Hagi.Theory.CEChain.UniversalSafeStep Θ)
    (hp : HeadPhase (Θ := Θ) (X := X) (V := V) (F := F)
      (mE := mE) (rE := rE) (dE := dE) K U) :
    U.loss (hp.θs K) ≤ U.loss (hp.θs 0)
      - ∑ j ∈ Finset.range K, Hagi.Theory.CEChain.universalDrop U (hp.θs j) := by
  have key : ∀ j < K, U.loss (hp.θs (j + 1))
      ≤ U.loss (hp.θs j)
        - Hagi.Theory.CEChain.universalDrop U (hp.θs j) := by
    intro j hj
    rw [hp.headSteps j hj]
    exact Hagi.Theory.CEChain.universal_descent U (hp.θs j)
      (hp.curvaturePos j (by omega))
  have h := obj_telescope_err K (fun j => U.loss (hp.θs j))
    (fun j => Hagi.Theory.CEChain.universalDrop U (hp.θs j))
    (fun _ => (0 : ℝ)) (fun j hj => by linarith [key j hj])
  simpa using h

/-! ## Границы экстрактора: гейтируются допуском + посылкой повреждения -/

variable {n a e q r c k : ℕ}

/-- Граница фаз: событие обновления экстрактора между двумя
каноническими состояниями, ГЕЙТИРУЕМОЕ правилом допуска (никаких
свободно плавающих решений — записанное решение — В ТОЧНОСТИ
`admitRule proposal`), с честным учётом повреждений:
- экстрактор сдвигается ТОЛЬКО при допущенном решении (iff);
- изменение полной цели через границу ограничено
 ПОСЫЛКОЙ `delta ≥ 0` (см. границы модуля: гарантии спуска для
невыпуклого обновления экстрактора нет, и дешёвого моста `ExtractorSpec.lip` →
 `fullObjective` не существует);
- при допуске свежий сертифицированный носитель head должен СУЩЕСТВОВАТЬ при
 новом экстракторе (повторная сертификация, посылка существования). -/
structure ExtractorBoundary (s s' : Hagi.State.CanonicalTrainState n a e q r c k)
    where
  /-- Блок до границы. -/
  block : CRMSMBlock Θ X V F mE rE dE
  /-- Блок после границы. -/
  block' : CRMSMBlock Θ X V F mE rE dE
  /-- Предложение допуска обновления экстрактора. -/
  proposal : AdmissionProposal
  /-- Записанное решение. -/
  decision : Bool
  /-- Нет дрейфа: решение — в точности выход правила. -/
  admit_ok : decision = admitRule proposal
  /-- Экстрактор сдвигается ТОГДА И ТОЛЬКО ТОГДА, когда граница допущена. -/
  extractor_moves_iff :
    decision = true ↔ block'.extractor ≠ block.extractor
  /-- Оценка повреждения границы (форма посылки). -/
  delta : ℝ
  /-- Оценка повреждения неотрицательна. -/
  delta_nonneg : 0 ≤ delta
  /-- Полная цель меняется не более чем на `delta` через
 границу (ПОСЫЛКА: единственная оценка повреждения от обновления экстрактора). -/
  damage : Hagi.State.fullObjective s' ≤ Hagi.State.fullObjective s + delta
  /-- Повторная сертификация (посылка существования): при допуске свежий
 сертифицированный носитель head существует при новом экстракторе —
 свежие константы согласования/кривизны A', C' следующей фазы. -/
  recertified : decision = true →
    ∃ U' : Hagi.Theory.CEChain.UniversalSafeStep Θ,
      ∀ θ : Θ, 0 < U'.curvature θ

/-- Гейт границы, направление допуска: допущенное обновление экстрактора
влечёт строго положительную маржу допуска И выполнение
посылки повторной сертификации. Экстрактор не может сдвинуться
против гейта (направление отказа:
`boundary_refusal_freezes` ниже). -/
theorem extractor_phase_admitted
    {s s' : Hagi.State.CanonicalTrainState n a e q r c k}
    (hb : ExtractorBoundary (Θ := Θ) (X := X) (V := V) (F := F)
      (mE := mE) (rE := rE) (dE := dE) s s')
    (hd : hb.decision = true) :
    0 < admissionMargin hb.proposal ∧
      ∃ U' : Hagi.Theory.CEChain.UniversalSafeStep Θ,
        ∀ θ : Θ, 0 < U'.curvature θ := by
  refine ⟨?_, hb.recertified hd⟩
  have hrule : admitRule hb.proposal = true := by
    rw [← hb.admit_ok]; exact hd
  exact admitRule_iff hb.proposal |>.mp hrule

/-- Гейт границы, направление отказа (безопасная деградация):
отказанная граница оставляет экстрактор НЕИЗМЕННЫМ — следующая фаза
идёт при ТОМ ЖЕ экстракторе, так что `head_phase_certified` применяется
дословно к продолжению (не тупик) — и оценка
повреждения по-прежнему выполняется. -/
theorem boundary_refusal_freezes
    {s s' : Hagi.State.CanonicalTrainState n a e q r c k}
    (hb : ExtractorBoundary (Θ := Θ) (X := X) (V := V) (F := F)
      (mE := mE) (rE := rE) (dE := dE) s s')
    (hd : hb.decision = false) :
    hb.block'.extractor = hb.block.extractor ∧
      Hagi.State.fullObjective s' ≤ Hagi.State.fullObjective s + hb.delta := by
  refine ⟨?_, hb.damage⟩
  by_contra hne
  have := hb.extractor_moves_iff.mpr hne
  exact absurd this (by rw [hd]; simp)

/-! ## Чередующаяся траектория -/

/-- Вид шага чередующейся траектории: сертифицированный шаг head
(экстрактор заморожен), шаг границы экстрактора (гейтируется
допуском, ограничен по повреждению) или удержание (тождество, семантика). -/
inductive AltStepKind where
  /-- Шаг head при замороженном экстракторе (несёт CRMSMStep). -/
  | headStep : AltStepKind
  /-- Граница экстрактора (несёт ExtractorBoundary). -/
  | extractorStep : AltStepKind
  /-- Удержание: состояние не двигается. -/
  | holdStep : AltStepKind
deriving DecidableEq

/-- Чередующаяся траектория: `T` шагов канонического состояния, каждый —
сертифицированный шаг head (`CRMSMStep` — а значит
`MasterStepCert`), гейтируемая допуском граница экстрактора или
удержание. Дисциплина редких обновлений явная: границы экстрактора
встречаются ТОЛЬКО в индексах `j` с `(j + 1) % K = 0`. -/
structure AlternatingTrajectory (T : ℕ) where
  /-- Чередующееся расписание (период редкости K). -/
  sch : AlternatingSchedule
  /-- Состояния: `states j` после j шагов. -/
  states : ℕ → Hagi.State.CanonicalTrainState n a e q r c k
  /-- Вид каждого шага. -/
  kinds : ℕ → AltStepKind
  /-- Шаги head несут сертификат шага CR-MSM (при
 замороженном экстракторе, с мастер-сертификатом внутри). -/
  headCerts : ∀ j < T, kinds j = AltStepKind.headStep →
    CRMSMStep (Θ := Θ) (X := X) (V := V) (F := F)
      (mE := mE) (rE := rE) (dE := dE) (states j) (states (j + 1))
  /-- Шаги экстрактора несут запись гейтируемой границы. -/
  boundaries : ∀ j < T, kinds j = AltStepKind.extractorStep →
    ExtractorBoundary (Θ := Θ) (X := X) (V := V) (F := F)
      (mE := mE) (rE := rE) (dE := dE) (states j) (states (j + 1))
  /-- Удержания — тождества (безопасный отказ). -/
  holdIds : ∀ j < T, kinds j = AltStepKind.holdStep →
    states (j + 1) = states j
  /-- Дисциплина редких обновлений: границы экстрактора только в
 кратных периода расписания (паттерн). -/
  periodic : ∀ j < T, kinds j = AltStepKind.extractorStep →
    (j + 1) % sch.K = 0

/-- Сертифицированное падение шага `j` как тотальная функция: падение
мастер-сертификата на шагах head, иначе 0. -/
noncomputable def AlternatingTrajectory.stepDrop (T : ℕ)
    (tr : AlternatingTrajectory (n := n) (a := a) (e := e) (q := q)
      (r := r) (c := c) (k := k) (Θ := Θ) (X := X) (V := V) (F := F)
      (mE := mE) (rE := rE) (dE := dE) T) (j : ℕ) : ℝ :=
  if h : j < T ∧ tr.kinds j = AltStepKind.headStep then
    (tr.headCerts j h.1 h.2).master.drop else 0

/-- Штраф сжатия шага `j` как тотальная функция: штраф
мастер-сертификата на шагах head, иначе 0. -/
noncomputable def AlternatingTrajectory.stepPenalty (T : ℕ)
    (tr : AlternatingTrajectory (n := n) (a := a) (e := e) (q := q)
      (r := r) (c := c) (k := k) (Θ := Θ) (X := X) (V := V) (F := F)
      (mE := mE) (rE := rE) (dE := dE) T) (j : ℕ) : ℝ :=
  if h : j < T ∧ tr.kinds j = AltStepKind.headStep then
    (tr.headCerts j h.1 h.2).master.penalty else 0

/-- Повреждение границы на шаге `j` как тотальная функция: посылка
`delta` на границах экстрактора, иначе 0. -/
noncomputable def AlternatingTrajectory.stepDamage (T : ℕ)
    (tr : AlternatingTrajectory (n := n) (a := a) (e := e) (q := q)
      (r := r) (c := c) (k := k) (Θ := Θ) (X := X) (V := V) (F := F)
      (mE := mE) (rE := rE) (dE := dE) T) (j : ℕ) : ℝ :=
  if h : j < T ∧ tr.kinds j = AltStepKind.extractorStep then
    (tr.boundaries j h.1 h.2).delta else 0

/-- Оценка чередующейся траектории: за `T` шагов полная
цель ограничена своим стартом МИНУС сумма сертифицированных падений head
ПЛЮС сумма штрафов сжатия ПЛЮС сумма
повреждений на границах. Фазы head спускаются (экстрактор
заморожен); границы экстрактора платят своё повреждение-посылку; удержания
бесплатны. Разложение и есть результат — одновременное совместное
обновление остаётся непокрытым (`crmsm_joint_separation`, не затронут).
Доказательство: пошаговый ключ по дисциплине видов, затем родовой
телескоп `obj_telescope_err`. -/
theorem alternating_trajectory_bound (T : ℕ)
    (tr : AlternatingTrajectory (n := n) (a := a) (e := e) (q := q)
      (r := r) (c := c) (k := k) (Θ := Θ) (X := X) (V := V) (F := F)
      (mE := mE) (rE := rE) (dE := dE) T) :
    Hagi.State.fullObjective (tr.states T) ≤ Hagi.State.fullObjective (tr.states 0)
      - ∑ j ∈ Finset.range T, tr.stepDrop T j
      + ∑ j ∈ Finset.range T, tr.stepPenalty T j
      + ∑ j ∈ Finset.range T, tr.stepDamage T j := by
  have key : ∀ j < T, Hagi.State.fullObjective (tr.states (j + 1))
      ≤ Hagi.State.fullObjective (tr.states j) - tr.stepDrop T j
        + tr.stepPenalty T j + tr.stepDamage T j := by
    intro j hj
    cases hkind : tr.kinds j with
    | headStep =>
      have hd : tr.stepDrop T j =
          (tr.headCerts j hj hkind).master.drop := by
        simp [AlternatingTrajectory.stepDrop, hkind, hj]
      have hp : tr.stepPenalty T j =
          (tr.headCerts j hj hkind).master.penalty := by
        simp [AlternatingTrajectory.stepPenalty, hkind, hj]
      have hdm : tr.stepDamage T j = 0 := by
        simp [AlternatingTrajectory.stepDamage, hkind]
      rw [hd, hp, hdm]
      have := (tr.headCerts j hj hkind).master.descent
      linarith
    | extractorStep =>
      have hd : tr.stepDrop T j = 0 := by
        simp [AlternatingTrajectory.stepDrop, hkind]
      have hp : tr.stepPenalty T j = 0 := by
        simp [AlternatingTrajectory.stepPenalty, hkind]
      have hdm : tr.stepDamage T j =
          (tr.boundaries j hj hkind).delta := by
        simp [AlternatingTrajectory.stepDamage, hkind, hj]
      rw [hd, hp, hdm]
      have := (tr.boundaries j hj hkind).damage
      linarith
    | holdStep =>
      rw [tr.holdIds j hj hkind]
      have hd : tr.stepDrop T j = 0 := by
        simp [AlternatingTrajectory.stepDrop, hkind]
      have hp : tr.stepPenalty T j = 0 := by
        simp [AlternatingTrajectory.stepPenalty, hkind]
      have hdm : tr.stepDamage T j = 0 := by
        simp [AlternatingTrajectory.stepDamage, hkind]
      rw [hd, hp, hdm]
      linarith
  have h := obj_telescope_err T (fun j => Hagi.State.fullObjective (tr.states j))
    (tr.stepDrop T) (fun j => tr.stepPenalty T j + tr.stepDamage T j)
    (fun j hj => by linarith [key j hj])
  rw [Finset.sum_add_distrib] at h
  linarith

/-! ## мост повреждения экстрактора (выведенное повреждение границы)

Повреждение границы было в форме посылки (`delta`). Этот раздел
ВЫВОДИТ повреждение CE-канала head из двух честных входов:
head CE 2-липшицева по логитам (sup-норма), а отображение логитов
head липшицево по ПРИЗНАКАМ с параметром потребителя
`headLip`; композиция с ИЗМЕРЕННЫМ параметром смещения
экстрактора `D` на границе даёт выведенное повреждение `2 * headLip * D`.
Объявления выше ЗАМОРОЖЕНЫ и не затронуты. -/

/-- Односторонняя оценка сдвига для `lse`: если каждая координата `a`
не превосходит `b + d`, то `lse a ≤ lse b + d`. Элементарно:
монотонность exp, оценка суммы, затем логарифм произведения. -/
theorem lse_shift_le {κ : Type} [Fintype κ] [Nonempty κ] (d : ℝ)
    (a b : κ → ℝ) (h : ∀ v, a v ≤ b v + d) :
    Hagi.Core.lse a ≤ Hagi.Core.lse b + d := by
  have hsum : ∑ v, Real.exp (a v) ≤ Real.exp d * ∑ v, Real.exp (b v) := by
    have hexp : ∀ v : κ, Real.exp (a v) ≤ Real.exp d * Real.exp (b v) := by
      intro v
      calc Real.exp (a v) ≤ Real.exp (b v + d) := Real.exp_le_exp.mpr (h v)
        _ = Real.exp d * Real.exp (b v) := by rw [Real.exp_add]; ring
    calc ∑ v, Real.exp (a v)
        ≤ ∑ v, Real.exp d * Real.exp (b v) :=
          Finset.sum_le_sum fun v _ => hexp v
      _ = Real.exp d * ∑ v, Real.exp (b v) := by rw [Finset.mul_sum]
  have hlog := Real.log_le_log (by positivity) hsum
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at hlog
  simp only [Hagi.Core.lse]
  linarith

/-- `lse` 1-липшицева в pi sup-норме пространства логитов. -/
theorem lse_lipschitz {κ : Type} [Fintype κ] [Nonempty κ] (a b : κ → ℝ) :
    |Hagi.Core.lse a - Hagi.Core.lse b| ≤ ‖a - b‖ := by
  have hpt : ∀ i : κ, |(a - b) i| ≤ ‖a - b‖ := by
    have hx : ∀ i : κ, ‖(a - b) i‖ ≤ ‖a - b‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg (a - b))).mp le_rfl
    exact hx
  apply abs_le.mpr
  constructor
  · have e2 := lse_shift_le ‖a - b‖ b a
        (fun v => by
          have h1 := abs_le.mp (hpt v)
          simp only [Pi.sub_apply] at h1
          linarith)
    linarith
  · have e1 := lse_shift_le ‖a - b‖ a b
        (fun v => by
          have h1 := abs_le.mp (hpt v)
          simp only [Pi.sub_apply] at h1
          linarith)
    linarith

/-- Head CE 2-липшицева по логитам (pi sup-норма на
пространстве логитов): оба слагаемых `ceOneHot t z = lse z − z t`
индивидуально 1-липшицевы в ТОЙ ЖЕ норме, так что L_x = 2 без
контрабанды норм. Это константа со стороны head в выведенной
оценке повреждения ниже. -/
theorem ce_head_lipschitz_in_logits {κ : Type} [Fintype κ] [Nonempty κ]
    (t : κ) (z z' : κ → ℝ) :
    |Hagi.Core.ceOneHot t z - Hagi.Core.ceOneHot t z'| ≤ 2 * ‖z - z'‖ := by
  have hpt : ∀ i : κ, |(z - z') i| ≤ ‖z - z'‖ := by
    have hx : ∀ i : κ, ‖(z - z') i‖ ≤ ‖z - z'‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg (z - z'))).mp le_rfl
    exact hx
  have h1 := lse_lipschitz z z'
  have h2 := hpt t
  have hsplit : Hagi.Core.lse z - z t - (Hagi.Core.lse z' - z' t)
      = (Hagi.Core.lse z - Hagi.Core.lse z') - (z t - z' t) := by ring
  have htr : (Hagi.Core.lse z - Hagi.Core.lse z') - (z t - z' t)
      = (Hagi.Core.lse z - Hagi.Core.lse z') + (-(z t - z' t)) := by ring
  have habs : |z t - z' t| ≤ ‖z - z'‖ := by
    simpa [Pi.sub_apply, Real.norm_eq_abs] using h2
  unfold Hagi.Core.ceOneHot
  rw [hsplit, htr]
  calc |Hagi.Core.lse z - Hagi.Core.lse z' + -(z t - z' t)|
      ≤ |Hagi.Core.lse z - Hagi.Core.lse z'| + |-(z t - z' t)| :=
          abs_add_le _ _
    _ ≤ ‖z - z'‖ + |-(z t - z' t)| := add_le_add h1 (le_refl _)
    _ ≤ ‖z - z'‖ + ‖z - z'‖ := by
        rw [abs_neg]
        exact add_le_add (le_refl _) habs
    _ = 2 * ‖z - z'‖ := by ring

/-! ### Составная оценка повреждения на границе

ВЫВЕДЕННОЕ повреждение: изменение цели CE-head через границу
экстрактора, вычисленное при любых параметрах head, входе и
цели, ограничено `2 * headLip * D`, где
- `headLip` — константа Липшица отображения логитов head по его
 аргументу-ПРИЗНАКУ (посылка потребителя; для линейной head это
 оценка операторной нормы), и
- `D` — ИЗМЕРЕННОЕ смещение экстрактора на границе —
 параметр `‖spec'.extract x − spec.extract x‖ ≤ D`.

Честность: `D` НЕ выводится из `ExtractorSpec.lip` — это
поле оценивает ОДИН экстрактор на ДВУХ входах, тогда как граница
меняет сам экстрактор; вывод D из lip был бы
зацикленным (величина обновления — неизвестная, которую измеряют).
`D` — свежий, незацикленный параметр измеренного изменения. -/

/-- Составная оценка повреждения границы: на границе фаз
экстрактор переходит из `spec` в `spec'`; если отображение логитов head
`headLip`-липшицево по аргументу-признаку и измеренное
смещение экстрактора в `x` не превосходит `D`, то цель CE-head
меняется не более чем на `2 * headLip * D` (head CE
2-липшицева по логитам, sup-норма — `ce_head_lipschitz_in_logits`). -/
theorem boundary_damage_bound {V : Type} [Fintype V] [Nonempty V]
    (head : Θ → F → (V → ℝ)) (headLip : ℝ) (headLip_nonneg : 0 ≤ headLip)
    (hlip : ∀ θ : Θ, ∀ f f' : F, ‖head θ f - head θ f'‖ ≤ headLip * ‖f - f'‖)
    (spec spec' : ExtractorSpec X F) (x : X) (D : ℝ)
    (disp : ‖spec'.extract x - spec.extract x‖ ≤ D)
    (θ : Θ) (t : V) :
    |Hagi.Core.ceOneHot t (head θ (spec'.extract x))
      - Hagi.Core.ceOneHot t (head θ (spec.extract x))|
      ≤ 2 * headLip * D := by
  have hhead := hlip θ (spec'.extract x) (spec.extract x)
  have hce := ce_head_lipschitz_in_logits t
    (head θ (spec'.extract x)) (head θ (spec.extract x))
  have h2 := hce.trans (by
    calc 2 * ‖head θ (spec'.extract x) - head θ (spec.extract x)‖
        ≤ 2 * (headLip * ‖spec'.extract x - spec.extract x‖) := by
          gcongr
      _ ≤ 2 * (headLip * D) := by
          gcongr
      _ = 2 * headLip * D := by ring)
  exact h2

/-! ### Выведенный вариант границы и следствие для траектории -/

/-- ВЫВЕДЕННЫЙ вариант `ExtractorBoundary`: та же
гейтируемая допуском запись границы БЕЗ непрозрачной посылки
повреждения `delta`. Вместо этого граница несёт отображение логитов head,
его константу `headLip` липшицевости по признакам и ИЗМЕРЕННЫЙ
параметр смещения экстрактора `D`; тогда повреждение CE-канала —
ТЕОРЕМА (`derived_boundary_damage`), а канал fullObjective
сохраняет посылку, КОНСТАНТА которой — выведенное значение
`2 * headLip * D` (мост признак → fullObjective остаётся
открытым). -/
structure DerivedExtractorBoundary [Fintype V] [Nonempty V]
    (s s' : Hagi.State.CanonicalTrainState n a e q r c k) where
  /-- Блок до границы. -/
  block : CRMSMBlock Θ X V F mE rE dE
  /-- Блок после границы. -/
  block' : CRMSMBlock Θ X V F mE rE dE
  /-- Предложение допуска обновления экстрактора. -/
  proposal : AdmissionProposal
  /-- Записанное решение. -/
  decision : Bool
  /-- Нет дрейфа: решение — в точности выход правила. -/
  admit_ok : decision = admitRule proposal
  /-- Экстрактор сдвигается ТОГДА И ТОЛЬКО ТОГДА, когда граница допущена. -/
  extractor_moves_iff :
    decision = true ↔ block'.extractor ≠ block.extractor
  /-- Отображение логитов head: параметры head и ПРИЗНАКИ в логиты
 (форма `ModelSpec.head` с пространством признаков на входе). -/
  head : Θ → F → (V → ℝ)
  /-- Константа Липшица head по аргументу-ПРИЗНАКУ. -/
  headLip : ℝ
  /-- Константа Липшица head неотрицательна. -/
  headLip_nonneg : 0 ≤ headLip
  /-- Закон Липшица head по аргументу-признаку (посылка;
 для линейной head это оценка операторной нормы). -/
  head_lip : ∀ θ : Θ, ∀ f f' : F,
    ‖head θ f - head θ f'‖ ≤ headLip * ‖f - f'‖
  /-- ИЗМЕРЕННОЕ смещение экстрактора на границе
 (незацикленный параметр: НЕ выводится из `ExtractorSpec.lip`). -/
  D : ℝ
  /-- Смещение неотрицательно. -/
  D_nonneg : 0 ≤ D
  /-- Смещение признаков каждого входа не превосходит `D`. -/
  disp : ∀ x : X, ‖block'.extractor.extract x - block.extractor.extract x‖ ≤ D
  /-- Канал fullObjective (форма посылки) с
 ВЫВЕДЕННОЙ константой `2 * headLip * D`. -/
  damage_derived : Hagi.State.fullObjective s'
    ≤ Hagi.State.fullObjective s + 2 * headLip * D

/-- Выведенное повреждение границы (CE-канал, полностью ВЫВЕДЕНО): на
выведенной границе изменение цели CE-head через границу
не превосходит `2 * headLip * D` — для каждой точки параметров head,
входа и цели. Это мост, заменяющий непрозрачную
посылку `delta` на CE-канале head. -/
theorem derived_boundary_damage [Fintype V] [Nonempty V]
    {s s' : Hagi.State.CanonicalTrainState n a e q r c k}
    (hb : DerivedExtractorBoundary (Θ := Θ) (X := X) (V := V) (F := F)
      (mE := mE) (rE := rE) (dE := dE) s s')
    (θ : Θ) (x : X) (t : V) :
    |Hagi.Core.ceOneHot t (hb.head θ (hb.block'.extractor.extract x))
      - Hagi.Core.ceOneHot t (hb.head θ (hb.block.extractor.extract x))|
      ≤ 2 * hb.headLip * hb.D :=
  boundary_damage_bound hb.head hb.headLip hb.headLip_nonneg hb.head_lip
    hb.block.extractor hb.block'.extractor x hb.D (hb.disp x) θ t

/-- Выведенная чередующаяся траектория: та же дисциплина, что
`AlternatingTrajectory`, но границы экстрактора несут
ВЫВЕДЕННУЮ структуру повреждения (`DerivedExtractorBoundary`) вместо
непрозрачной посылки `delta`. -/
structure DerivedAlternatingTrajectory [Fintype V] [Nonempty V] (T : ℕ) where
  /-- Чередующееся расписание (период редкости K). -/
  sch : AlternatingSchedule
  /-- Состояния: `states j` после j шагов. -/
  states : ℕ → Hagi.State.CanonicalTrainState n a e q r c k
  /-- Вид каждого шага. -/
  kinds : ℕ → AltStepKind
  /-- Шаги head несут сертификат шага CR-MSM. -/
  headCerts : ∀ j < T, kinds j = AltStepKind.headStep →
    CRMSMStep (Θ := Θ) (X := X) (V := V) (F := F)
      (mE := mE) (rE := rE) (dE := dE) (states j) (states (j + 1))
  /-- Шаги экстрактора несут ВЫВЕДЕННУЮ запись границы. -/
  boundaries : ∀ j < T, kinds j = AltStepKind.extractorStep →
    DerivedExtractorBoundary (Θ := Θ) (X := X) (V := V) (F := F)
      (mE := mE) (rE := rE) (dE := dE) (states j) (states (j + 1))
  /-- Удержания — тождества (безопасный отказ). -/
  holdIds : ∀ j < T, kinds j = AltStepKind.holdStep →
    states (j + 1) = states j
  /-- Дисциплина редких обновлений: границы экстрактора только в
 кратных периода расписания (паттерн). -/
  periodic : ∀ j < T, kinds j = AltStepKind.extractorStep →
    (j + 1) % sch.K = 0

/-- Сертифицированное падение шага `j` выведенной траектории: падение
мастер-сертификата на шагах head, иначе 0. -/
noncomputable def DerivedAlternatingTrajectory.stepDrop' [Fintype V] [Nonempty V] (T : ℕ)
    (tr : DerivedAlternatingTrajectory (n := n) (a := a) (e := e) (q := q)
      (r := r) (c := c) (k := k) (Θ := Θ) (X := X) (V := V) (F := F)
      (mE := mE) (rE := rE) (dE := dE) T) (j : ℕ) : ℝ :=
  if h : j < T ∧ tr.kinds j = AltStepKind.headStep then
    (tr.headCerts j h.1 h.2).master.drop else 0

/-- Штраф сжатия шага `j` выведенной траектории: штраф
мастер-сертификата на шагах head, иначе 0. -/
noncomputable def DerivedAlternatingTrajectory.stepPenalty' [Fintype V] [Nonempty V] (T : ℕ)
    (tr : DerivedAlternatingTrajectory (n := n) (a := a) (e := e) (q := q)
      (r := r) (c := c) (k := k) (Θ := Θ) (X := X) (V := V) (F := F)
      (mE := mE) (rE := rE) (dE := dE) T) (j : ℕ) : ℝ :=
  if h : j < T ∧ tr.kinds j = AltStepKind.headStep then
    (tr.headCerts j h.1 h.2).master.penalty else 0

/-- Выведенное повреждение границы шага `j`: ВЫВЕДЕННАЯ константа
`2 * headLip * D` на шагах экстрактора, иначе 0. -/
noncomputable def DerivedAlternatingTrajectory.derivedStepDamage [Fintype V] [Nonempty V] (T : ℕ)
    (tr : DerivedAlternatingTrajectory (n := n) (a := a) (e := e) (q := q)
      (r := r) (c := c) (k := k) (Θ := Θ) (X := X) (V := V) (F := F)
      (mE := mE) (rE := rE) (dE := dE) T) (j : ℕ) : ℝ :=
  if h : j < T ∧ tr.kinds j = AltStepKind.extractorStep then
    2 * (tr.boundaries j h.1 h.2).headLip * (tr.boundaries j h.1 h.2).D
  else 0

/-- ВЫВЕДЕННАЯ оценка чередующейся траектории: за `T`
шагов полная цель ограничена своим стартом МИНУС сумма
сертифицированных падений head ПЛЮС сумма штрафов сжатия ПЛЮС
сумма ВЫВЕДЕННЫХ повреждений границ `2 * headLip * D` — нигде нет непрозрачного
параметра `delta`. Компонента повреждения каждой
границы по CE-каналу полностью выведена
(`derived_boundary_damage`); канал fullObjective сохраняет
 посылку с выведенной константой. Доказательство повторяет
`alternating_trajectory_bound` (пошаговый ключ по дисциплине видов,
затем родовой телескоп). -/
theorem alternating_trajectory_bound_derived [Fintype V] [Nonempty V] (T : ℕ)
    (tr : DerivedAlternatingTrajectory (n := n) (a := a) (e := e) (q := q)
      (r := r) (c := c) (k := k) (Θ := Θ) (X := X) (V := V) (F := F)
      (mE := mE) (rE := rE) (dE := dE) T) :
    Hagi.State.fullObjective (tr.states T) ≤ Hagi.State.fullObjective (tr.states 0)
      - ∑ j ∈ Finset.range T, tr.stepDrop' T j
      + ∑ j ∈ Finset.range T, tr.stepPenalty' T j
      + ∑ j ∈ Finset.range T, tr.derivedStepDamage T j := by
  have key : ∀ j < T, Hagi.State.fullObjective (tr.states (j + 1))
      ≤ Hagi.State.fullObjective (tr.states j) - tr.stepDrop' T j
        + tr.stepPenalty' T j + tr.derivedStepDamage T j := by
    intro j hj
    cases hkind : tr.kinds j with
    | headStep =>
      have hd : tr.stepDrop' T j =
          (tr.headCerts j hj hkind).master.drop := by
        simp [DerivedAlternatingTrajectory.stepDrop', hkind, hj]
      have hp : tr.stepPenalty' T j =
          (tr.headCerts j hj hkind).master.penalty := by
        simp [DerivedAlternatingTrajectory.stepPenalty', hkind, hj]
      have hdm : tr.derivedStepDamage T j = 0 := by
        simp [DerivedAlternatingTrajectory.derivedStepDamage, hkind]
      rw [hd, hp, hdm]
      have := (tr.headCerts j hj hkind).master.descent
      linarith
    | extractorStep =>
      have hd : tr.stepDrop' T j = 0 := by
        simp [DerivedAlternatingTrajectory.stepDrop', hkind]
      have hp : tr.stepPenalty' T j = 0 := by
        simp [DerivedAlternatingTrajectory.stepPenalty', hkind]
      have hdm : tr.derivedStepDamage T j =
          2 * (tr.boundaries j hj hkind).headLip
            * (tr.boundaries j hj hkind).D := by
        simp [DerivedAlternatingTrajectory.derivedStepDamage, hkind, hj]
      rw [hd, hp, hdm]
      have := (tr.boundaries j hj hkind).damage_derived
      linarith
    | holdStep =>
      rw [tr.holdIds j hj hkind]
      have hd : tr.stepDrop' T j = 0 := by
        simp [DerivedAlternatingTrajectory.stepDrop', hkind]
      have hp : tr.stepPenalty' T j = 0 := by
        simp [DerivedAlternatingTrajectory.stepPenalty', hkind]
      have hdm : tr.derivedStepDamage T j = 0 := by
        simp [DerivedAlternatingTrajectory.derivedStepDamage, hkind]
      rw [hd, hp, hdm]
      linarith
  have h := obj_telescope_err T (fun j => Hagi.State.fullObjective (tr.states j))
    (tr.stepDrop' T) (fun j => tr.stepPenalty' T j + tr.derivedStepDamage T j)
    (fun j hj => by linarith [key j hj])
  rw [Finset.sum_add_distrib] at h
  linarith

/-- **Возмущение логитов с sup-нормой ≤ `b` сдвигает CE не более чем на `2b`.**
Следствие `ce_head_lipschitz_in_logits`: если блок добавляет к логитам `h`
с `|h i| ≤ b` для всех `i`, то CE любой метки меняется не более чем на `2b` —
условие, при котором вето роста по старым доменам (`post − pre > tol`, `2b ≤ tol`)
невозможно. -/
theorem ce_shift_bounded {κ : Type} [Fintype κ] [Nonempty κ] (t : κ) (z h : κ → ℝ) (b : ℝ)
    (hb : ∀ i, |h i| ≤ b) :
    |Hagi.Core.ceOneHot t (z + h) - Hagi.Core.ceOneHot t z| ≤ 2 * b := by
  have hz : z + h - z = h := by funext i; simp
  have hn : ∀ i : κ, ‖h i‖ ≤ b := by
    intro i
    rw [Real.norm_eq_abs]
    exact hb i
  have hb0 : 0 ≤ b := (norm_nonneg (h (Classical.arbitrary κ))).trans (hn (Classical.arbitrary κ))
  have hnorm : ‖h‖ ≤ b := (pi_norm_le_iff_of_nonneg hb0).mpr hn
  have h := ce_head_lipschitz_in_logits t (z + h) z
  rw [hz] at h
  exact h.trans (mul_le_mul_of_nonneg_left hnorm (by norm_num : (0:ℝ) ≤ 2))

/-- CE инвариантна к общему сдвигу логитов. -/
theorem ceOneHot_add_const {κ : Type} [Fintype κ] [Nonempty κ] (t : κ) (z : κ → ℝ) (c : ℝ) :
    Hagi.Core.ceOneHot t (fun a => z a + c) = Hagi.Core.ceOneHot t z := by
  have hsum : ∑ b, Real.exp (z b + c) = Real.exp c * ∑ b, Real.exp (z b) := by
    rw [Finset.sum_congr rfl (fun b _ => Real.exp_add (z b) c), Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have hpos : 0 < ∑ b, Real.exp (z b) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hlse : Hagi.Core.lse (fun a => z a + c) = c + Hagi.Core.lse z := by
    unfold Hagi.Core.lse
    rw [hsum, Real.log_mul (Real.exp_pos _).ne' (ne_of_gt hpos), Real.log_exp]
  unfold Hagi.Core.ceOneHot
  rw [hlse]
  ring
/-- Сдвиг-инвариантная граница возмущения CE: остаток зависит только от разброса
`h i − h t`, а не от общего уровня `h` (при общем сдвиге `c` даёт `0`, а не `2c`). -/
theorem ce_shift_bounded_centered {κ : Type} [Fintype κ] [Nonempty κ] (t : κ) (z h : κ → ℝ)
    (b : ℝ) (hb : ∀ i, |h i - h t| ≤ b) :
    |Hagi.Core.ceOneHot t (z + h) - Hagi.Core.ceOneHot t z| ≤ 2 * b := by
  have hc : (z + fun a => h a) = ((z + fun a => h a - h t) + fun _ => h t) := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [hc, show ((z + fun a => h a - h t) + fun _ => h t) =
    (fun a => (z + fun a => h a - h t) a + h t) from rfl,
    ceOneHot_add_const]
  exact ce_shift_bounded t z (fun a => h a - h t) b hb


/-- **Бюджет якоря:** цепочка блоков — каждый добавляет к логитам `h` с sup-нормой ≤ `c` —
сдвигает CE любого окна не более чем на `2·Σ c`. Вето роста по старым доменам
(`post − pre > tol`) невозможно, пока `2·Σ c ≤ tol`, при любом числе блоков. -/
theorem ce_shift_budget {κ : Type} [Fintype κ] [Nonempty κ] (t : κ) (z : κ → ℝ)
    (blocks : List ((κ → ℝ) × ℝ))
    (hbound : ∀ p ∈ blocks, ∀ i, |p.1 i| ≤ p.2) :
    Hagi.Core.ceOneHot t (z + (blocks.map Prod.fst).foldr (· + ·) 0)
        - Hagi.Core.ceOneHot t z
      ≤ 2 * (blocks.map Prod.snd).foldr (· + ·) 0 := by
  induction blocks generalizing z with
  | nil => simp
  | cons p ps ih =>
    have hb : ∀ i, |p.1 i| ≤ p.2 := hbound p (List.mem_cons.mpr (Or.inl rfl))
    have hrest : ∀ q ∈ ps, ∀ i, |q.1 i| ≤ q.2 := fun q hq i => hbound q (List.mem_cons.mpr (Or.inr hq)) i
    have hstep := ce_shift_bounded t z p.1 p.2 hb
    have hle : Hagi.Core.ceOneHot t (z + p.1) - Hagi.Core.ceOneHot t z ≤ 2 * p.2 := by
      have := abs_le.1 hstep; linarith
    have ih' := ih (z + p.1) hrest
    have hfold : ((p :: ps).map Prod.fst).foldr (· + ·) 0
        = p.1 + (ps.map Prod.fst).foldr (· + ·) 0 := by simp
    have hz : z + (p.1 + (ps.map Prod.fst).foldr (· + ·) 0)
        = (z + p.1) + (ps.map Prod.fst).foldr (· + ·) 0 := by funext i; simp; ring
    rw [hfold, hz, List.map_cons, List.foldr_cons]
    calc Hagi.Core.ceOneHot t ((z + p.1) + (ps.map Prod.fst).foldr (· + ·) 0)
          - Hagi.Core.ceOneHot t z
        = (Hagi.Core.ceOneHot t ((z + p.1) + (ps.map Prod.fst).foldr (· + ·) 0)
            - Hagi.Core.ceOneHot t (z + p.1))
            + (Hagi.Core.ceOneHot t (z + p.1) - Hagi.Core.ceOneHot t z) := by ring
      _ ≤ 2 * (ps.map Prod.snd).foldr (· + ·) 0 + 2 * p.2 := add_le_add ih' hle
      _ = 2 * (p.2 + (ps.map Prod.snd).foldr (· + ·) 0) := by ring

/-- **Сдвиг CE при ограниченном сдвиге логитов через фактор усиления:** если
`‖z' − z‖ ≤ L·d` (например, добавка `δ` к скрытому состоянию с `‖δ‖ ≤ d` проходит
хвост сети с усилением `L`), то CE любой метки меняется не более чем на `2·L·d`. -/
theorem ce_shift_via_gain {κ : Type} [Fintype κ] [Nonempty κ] (t : κ) (z z' : κ → ℝ)
    (L d : ℝ) (hL : 0 ≤ L) (hd : 0 ≤ d) (h : ‖z' - z‖ ≤ L * d) :
    |Hagi.Core.ceOneHot t z' - Hagi.Core.ceOneHot t z| ≤ 2 * (L * d) :=
  (ce_head_lipschitz_in_logits t z' z).trans (mul_le_mul_of_nonneg_left h (by norm_num))

/-- **Слагаемое разложения нормировки:** `‖(‖x‖⁻¹ − ‖y‖⁻¹)·y‖ = |‖y‖ − ‖x‖|/‖x‖`. -/
theorem normalize_split_second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖(‖x‖⁻¹ - ‖y‖⁻¹) • y‖ = |‖y‖ - ‖x‖| / ‖x‖ := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy
  have e : ‖x‖⁻¹ - ‖y‖⁻¹ = (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) := by field_simp
  rw [e, norm_smul, norm_div]
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos hxn, abs_of_pos hyn]
  field_simp
/-- **Нормировка `x ↦ x/‖x‖` липшицева с константой `2/min(‖x‖,‖y‖)`:** при `x, y ≠ 0`
`‖ ‖x‖⁻¹·x − ‖y‖⁻¹·y ‖ ≤ 2·‖x − y‖/min(‖x‖,‖y‖)`. Для RMS-нормы (`rms(x) = √d·x/‖x‖`)
константа умножается на `√d` — так возникает фактор `√d/‖h‖` из 21zg. -/
theorem normalize_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 * ‖x - y‖ / min ‖x‖ ‖y‖ := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hmin : 0 < min ‖x‖ ‖y‖ := lt_min_iff.2 ⟨hxn, hyn⟩
  have hsplit : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = ‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y := by
    rw [smul_sub]
    module
  rw [hsplit]
  have h1 : ‖‖x‖⁻¹ • (x - y)‖ = ‖x - y‖ / ‖x‖ := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hxn, mul_comm, ← div_eq_mul_inv]
  have h2 := normalize_split_second x y hx hy
  have hnd : |‖y‖ - ‖x‖| ≤ ‖y - x‖ := abs_norm_sub_norm_le y x
  have hsub : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
  have hle1 : ‖x - y‖ / ‖x‖ ≤ ‖x - y‖ / min ‖x‖ ‖y‖ :=
    div_le_div_of_nonneg_left (norm_nonneg _) hmin (min_le_left _ _)
  have hle2 : |‖y‖ - ‖x‖| / ‖x‖ ≤ ‖x - y‖ / min ‖x‖ ‖y‖ := by
    refine le_trans (div_le_div_of_nonneg_right (hnd.trans_eq hsub) hxn.le) hle1
  calc ‖‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y‖ ≤ ‖‖x‖⁻¹ • (x - y)‖ + ‖(‖x‖⁻¹ - ‖y‖⁻¹) • y‖ := norm_add_le _ _
    _ = ‖x - y‖ / ‖x‖ + |‖y‖ - ‖x‖| / ‖x‖ := by rw [h1, h2]
    _ ≤ 2 * ‖x - y‖ / min ‖x‖ ‖y‖ := by
      rw [← add_div]
      rw [(div_le_div_iff₀ hxn hmin)]
      have hA : 0 ≤ ‖x - y‖ := norm_nonneg _
      have hB : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := hnd.trans_eq hsub
      have hm1 : ‖x‖⁻¹ ≥ 0 := by positivity
      have hprod : (‖x - y‖ + |‖y‖ - ‖x‖|) * min ‖x‖ ‖y‖ ≤ (‖x - y‖ + |‖y‖ - ‖x‖|) * ‖x‖ :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (add_nonneg hA (abs_nonneg _))
      nlinarith

/-- **Фактор RMS-нормы:** `rms(x) = √d·(‖x‖⁻¹·x)` меняется не больше чем на
`2·√d·‖x − y‖/min(‖x‖,‖y‖)`. С `ce_shift_via_gain` даёт сертификат якоря для
добавки к скрытому состоянию: `|ΔCE| ≤ 2·max‖emb_i‖·out_scale·√d·d/min‖h‖` —
для него нужна нижняя граница `‖h‖` на входах старых доменов. -/
theorem rms_factor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℝ) (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖s • (‖x‖⁻¹ • x) - s • (‖y‖⁻¹ • y)‖ ≤ |s| * (2 * ‖x - y‖ / min ‖x‖ ‖y‖) := by
  have h := normalize_lipschitz x y hx hy
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg s)



/-- **Относительный вклад добавки в RMS-нормированный выход.** Если `b` — добавка к
остатку `a` (например, выход памяти `y·W`), то после RMS-нормы её вклад
`‖a+b‖⁻¹•b` не превосходит `2‖b‖/‖a‖`, пока `‖b‖ ≤ ‖a‖/2`: вклад любой ветви,
попадающей в общий остаток перед нормой, подавляется ростом нормы остатка как
`1/‖a‖`. -/
theorem rms_add_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) (ha : a ≠ 0) (hb : ‖b‖ ≤ ‖a‖ / 2) :
    ‖(‖a + b‖⁻¹ : ℝ) • b‖ ≤ 2 * ‖b‖ / ‖a‖ := by
  have htab : ‖a‖ / 2 ≤ ‖a + b‖ := by
    have h1 : ‖a‖ - ‖a + b‖ ≤ ‖a - (a + b)‖ := norm_sub_norm_le a (a + b)
    have h2 : ‖a - (a + b)‖ = ‖b‖ := by
      simp only [show a - (a + b) = -b by abel, norm_neg]
    rw [h2] at h1
    have hnn : 0 ≤ ‖a + b‖ := norm_nonneg _
    linarith
  have hpos : (0 : ℝ) < ‖a + b‖ := lt_of_lt_of_le (by
    have : 0 < ‖a‖ := norm_pos_iff.2 ha
    linarith) htab
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos)]
  have hnn : 0 ≤ ‖b‖ := norm_nonneg _
  have hapos : 0 < ‖a‖ := norm_pos_iff.2 ha
  apply (inv_mul_le_iff₀ hpos).2
  have hk : (0 : ℝ) ≤ 2 * ‖b‖ / ‖a‖ := by positivity
  calc ‖a + b‖ * (2 * ‖b‖ / ‖a‖)
      ≥ (‖a‖ / 2) * (2 * ‖b‖ / ‖a‖) := mul_le_mul_of_nonneg_right htab hk
    _ = ‖b‖ := by field_simp

universe u v

/-- **Разложение нормированного выхода по источникам.** Для остатка `h = ∑ s_i`
(внимание, память уровней 1 и 2, MLP, блоки роста) и нормированного выхода
`u = h/‖h‖` скалярные доли `⟨u, s_i⟩/‖h‖` в сумме дают ровно 1: выход полностью
разложен по источникам, доля может быть отрицательной (источник работает против
выхода). По таблице норм это единственная корректная метрика «кто определяет
нормированный выход»: отношения норм `‖s_i‖/‖h‖` такой суммы не дают. -/
theorem rms_share_sum {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ι : Type v} [Fintype ι] (s : ι → E) (h : ‖∑ i, s i‖ ≠ 0) :
    (∑ i, inner ℝ ((‖∑ j, s j‖⁻¹ : ℝ) • (∑ j, s j)) ((‖∑ j, s j‖⁻¹ : ℝ) • s i)) = 1 := by
  have hn : (0 : ℝ) < ‖(∑ j : ι, s j)‖ := lt_of_le_of_ne (norm_nonneg _) h.symm
  have h0 : ((∑ j : ι, s j)) ≠ 0 := norm_ne_zero_iff.1 h
  set c : ℝ := (‖(∑ j : ι, s j)‖⁻¹ : ℝ) with hc
  have e : (∑ i : ι, c • s i) = c • (∑ j : ι, s j) := (Finset.smul_sum).symm
  calc (∑ i : ι, inner ℝ (c • (∑ j : ι, s j)) (c • s i))
      = inner ℝ (c • (∑ j : ι, s j)) (∑ i : ι, c • s i) := (inner_sum Finset.univ _ _).symm
    _ = inner ℝ (c • (∑ j : ι, s j)) (c • (∑ j : ι, s j)) := by rw [← e]
    _ = 1 := by
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
        rw [hc]
        have hnz : (‖(∑ j : ι, s j)‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 h0
        field_simp


/-! **Маскированный шаг смещает стационарную точку** (optimal_lm.py `TRUNK_MASK_K`, `0324f3c`/`57a022f`;
книга 21zz add.44–45: выигрыш раунда ремонта на выученном страже +0.05 при `K = 0` против −0.60 при `K = 4`).
Каждый `K`-й шаг идёт по другой цели: в квадратичной модели целевая `f θ = ‖θ − a‖²/2` (полный контекст),
маскированная `h θ = ‖θ − b‖²/2` (без словаря, состояние с нуля), средний градиент шага
`(1 − w) ∇f + w ∇h` при `w = 1/K`. Стационарная точка — выпуклая комбинация оптимумов. -/

theorem masked_mix_stationary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) (w : ℝ) :
    (1 - w) • ((1 - w) • a + w • b - a) + w • ((1 - w) • a + w • b - b) = (0 : E) := by
  module

/-- **Вред целевой цели от маскированных шагов** — `½·w²·‖a − b‖²` (без множителя `½`):
квадрат доли маскированных шагов, умноженный на квадрат расстояния между оптимумами.
При `K = 4`: `w = 1/4`, вред `‖a − b‖²/16` по квадрату нормы; при `K = 0` — нуль. Убывает как `1/K²`. -/
theorem masked_mix_harm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) (w : ℝ) : ‖(1 - w) • a + w • b - a‖ ^ 2 = w ^ 2 * ‖a - b‖ ^ 2 := by
  have h : (1 - w) • a + w • b - a = w • (b - a) := by module
  have key : ∀ (r : ℝ) (x : E), ‖r • x‖ ^ 2 = r ^ 2 * ‖x‖ ^ 2 := by
    intro r x
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_smul_left, inner_smul_right]
    simp [sq]
    ring
  rw [h, key, norm_sub_rev]

/-- **Вред строго положителен**, пока маскированные шаги есть и оптимумы различны. -/
theorem masked_mix_harm_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) (w : ℝ) (hw : 0 < w) (hab : a ≠ b) : 0 < ‖(1 - w) • a + w • b - a‖ ^ 2 := by
  rw [masked_mix_harm]
  have h : a - b ≠ 0 := sub_ne_zero_of_ne hab
  have hn : ‖a - b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h)
  exact mul_pos (sq_pos_of_pos hw) (lt_of_le_of_ne (sq_nonneg _) hn.symm)


/-! **Оптимальная доля маскированных шагов** (21zz add.51: дефолт `TRUNK_MASK_K` 4 → 0, цена ×1.6–2.4 времени).
Время до заданного качества `f k = (1 − c/k)·(1 + a/k²)` при `k = K`: время приёма `(1 − c/k)`
(маскированный шаг дешевле, доля `1/k`) и число приёмов `(1 + a/k²)` (вред маскированных шагов
`w²‖a−b‖²`, `w = 1/k`, `masked_mix_harm`; `a > 0` — относительный вред, `c > 0` — относительная экономия). -/

/-- **Стационарные точки `f`** при `k > 0` — корни `c·k² − 2a·k + 3ac = 0`. -/
theorem mask_cost_deriv_eq (c a k : ℝ) (hk : 0 < k)
    (h : c / k ^ 2 - 2 * a / k ^ 3 + 3 * a * c / k ^ 4 = 0) : c * k ^ 2 - 2 * a * k + 3 * a * c = 0 := by
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hk)
  have hk4 : k ^ 4 ≠ 0 := pow_ne_zero 4 (ne_of_gt hk)
  have : k ^ 4 * (c / k ^ 2 - 2 * a / k ^ 3 + 3 * a * c / k ^ 4) = 0 := by rw [h]; ring
  have e1 : k ^ 4 * (c / k ^ 2) = c * k ^ 2 := by field_simp
  have e2 : k ^ 4 * (2 * a / k ^ 3) = 2 * a * k := by field_simp
  have e3 : k ^ 4 * (3 * a * c / k ^ 4) = 3 * a * c := by field_simp
  have e4 : k ^ 4 * (c / k ^ 2 - 2 * a / k ^ 3 + 3 * a * c / k ^ 4) = k ^ 4 * (c / k ^ 2) - k ^ 4 * (2 * a / k ^ 3) + k ^ 4 * (3 * a * c / k ^ 4) := by ring
  rw [e4, e1, e2, e3] at this
  linarith

/-- **Внутренняя стационарная точка существует только при `3c² ≤ a`** (дискриминант неотрицателен):
пока относительный вред маскированных шагов меньше трёх квадратов относительной экономии, компромисса
«время против вреда» внутри диапазона нет — минимум на краю. -/
theorem mask_cost_stationary_requires (c a k : ℝ) (hc : 0 < c) (ha : 0 < a)
    (h : c * k ^ 2 - 2 * a * k + 3 * a * c = 0) : 3 * c ^ 2 ≤ a := by
  have hs : (c * k - a) ^ 2 = a ^ 2 - 3 * a * c ^ 2 := by nlinarith
  have hnonneg : 0 ≤ a ^ 2 - 3 * a * c ^ 2 := by linarith [sq_nonneg (c * k - a)]
  have : 3 * a * c ^ 2 ≤ a * a := by nlinarith
  exact le_of_mul_le_mul_left (by nlinarith [this]) ha

/-- Сдвиг-инвариантная версия: достаточно односторонней центрированной ошибки
`e v − e y ≤ ρ·(η‖d‖)²` (где `e = f(θ+ηd) − fθ − ηJd`), и в границе стоит `ρ` вместо
`2ρ` (общий дрейф логитов `c` даёт `0`, а не `2c`). -/
theorem ceOneHot_line_majorize_of_remainder_at_endpoint_centered
    {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype V] [Nonempty V]
    (f : E → V → ℝ) (J : E →L[ℝ] (V → ℝ)) (θ d : E) (y : V)
    (R ρ A η : ℝ)
    (hf : HasFDerivAt f J θ)
    (hA : A = -(fderiv ℝ (fun w => Hagi.ceOneHot y (f w)) θ d))
    (hR : ∀ u v, (J d) u - (J d) v ≤ R)
    (hremc : ∀ v, (f (θ + η • d) v - f θ v - η * J d v)
        - (f (θ + η • d) y - f θ y - η * J d y) ≤ ρ * (η * ‖d‖) ^ 2)
    (hη : 0 ≤ η) :
    Hagi.ceOneHot y (f (θ + η • d)) ≤
      Hagi.ceOneHot y (f θ) - η * A +
        η ^ 2 * (R ^ 2 / 8 + ρ * ‖d‖ ^ 2) := by
  classical
  let q : V → ℝ := η • J d
  let ey : ℝ := f (θ + η • d) y - f θ y - q y
  let ρ' : ℝ := ρ * (η * ‖d‖) ^ 2
  have hgy : (f (θ + η • d) y - ey) = f θ y + q y := by simp only [ey]; ring
  have hsup : ∀ v : V, ((f (θ + η • d) v - ey) - (f θ v + q v)) ≤ ρ' := by
    intro v
    have h1 : (f (θ + η • d) v - ey) - (f θ v + q v)
        = (f (θ + η • d) v - f θ v - η * J d v)
          - (f (θ + η • d) y - f θ y - η * J d y) := by
      simp only [q, Pi.smul_apply, smul_eq_mul, ey]
      ring
    rw [h1]
    exact hremc v
  have hE : 0 < ∑ v, Real.exp (f θ v + q v) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hX : 0 < ∑ v, Real.exp (f (θ + η • d) v - ey) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hterm : ∀ v : V, Real.exp (f (θ + η • d) v - ey)
      ≤ Real.exp ρ' * Real.exp (f θ v + q v) := by
    intro v
    have h1 : f (θ + η • d) v - ey ≤ f θ v + q v + ρ' := by have := hsup v; linarith
    have h2 : Real.exp (f (θ + η • d) v - ey) ≤ Real.exp (f θ v + q v + ρ') := by
      apply Real.exp_le_exp.mpr h1
    calc Real.exp (f (θ + η • d) v - ey)
        ≤ Real.exp (f θ v + q v + ρ') := h2
      _ = Real.exp ρ' * Real.exp (f θ v + q v) := by rw [Real.exp_add]; ring
  have hsum : (∑ v, Real.exp (f (θ + η • d) v - ey))
      ≤ Real.exp ρ' * ∑ v, Real.exp (f θ v + q v) := by
    calc (∑ v, Real.exp (f (θ + η • d) v - ey))
        ≤ ∑ v, Real.exp ρ' * Real.exp (f θ v + q v) := Finset.sum_le_sum (fun v _ => hterm v)
      _ = Real.exp ρ' * ∑ v, Real.exp (f θ v + q v) := by rw [Finset.mul_sum]
  have hlse_le : Real.log (∑ v, Real.exp (f (θ + η • d) v - ey))
      ≤ Real.log (∑ v, Real.exp (f θ v + q v)) + ρ' := by
    have hratio : 0 < (∑ v, Real.exp (f (θ + η • d) v - ey))
        / (Real.exp ρ' * ∑ v, Real.exp (f θ v + q v)) := by positivity
    have h1 := Real.log_le_sub_one_of_pos hratio
    rw [Real.log_div (ne_of_gt hX) (by positivity : (Real.exp ρ' * ∑ v, Real.exp (f θ v + q v)) ≠ 0),
      Real.log_mul (Real.exp_pos ρ').ne' (ne_of_gt hE), Real.log_exp] at h1
    have h2 : (∑ v, Real.exp (f (θ + η • d) v - ey))
        / (Real.exp ρ' * ∑ v, Real.exp (f θ v + q v)) ≤ 1 :=
      (div_le_one (by positivity)).mpr hsum
    linarith
  -- сдвиг: CE(f(θ+ηd)) = CE(f(θ+ηd) − ey)
  have hshift : Hagi.ceOneHot y (f (θ + η • d))
      = Hagi.ceOneHot y (fun v => f (θ + η • d) v - ey) := by
    have h := (Hagi.Training.AlternatingJoint.ceOneHot_add_const y (f (θ + η • d)) (-ey)).symm
    rw [show (fun a => f (θ + η • d) a + -ey) = (fun (v : V) => f (θ + η • d) v - ey) from rfl] at h
    exact h
  have hperturb :
      Hagi.ceOneHot y (f (θ + η • d)) ≤
        Hagi.ceOneHot y (fun v => f θ v + q v) + ρ' := by
    have h' := hshift
    simp only [Hagi.ceOneHot, Hagi.Core.ceOneHot] at h'
    rw [hgy] at h'
    simp only [Hagi.ceOneHot, Hagi.Core.ceOneHot]
    show Hagi.Core.lse (f (θ + η • d)) - f (θ + η • d) y
        ≤ Hagi.Core.lse (fun v => f θ v + q v) - (f θ y + q y) + ρ'
    unfold Hagi.Core.lse at h' hlse_le ⊢
    simp only [] at h' ⊢
    linarith
  have hrange : ∀ u v,
      ((f θ u + q u) - f θ u) - ((f θ v + q v) - f θ v) ≤ η * R := by
    intro u v
    calc
      ((f θ u + q u) - f θ u) - ((f θ v + q v) - f θ v) =
          η * ((J d) u - (J d) v) := by
        simp only [q, Pi.smul_apply, smul_eq_mul]
        ring
      _ ≤ η * R := mul_le_mul_of_nonneg_left (hR u v) hη
  have hlse := Hagi.Energy.lse_shift_upper (f θ)
    (fun v => f θ v + q v) (η * R) hrange
  have hmid :
      Hagi.ceOneHot y (fun v => f θ v + q v) ≤
        Hagi.ceOneHot y (f θ) +
          (∑ v, (Hagi.Prelude.softDef (f θ) v -
            if v = y then 1 else 0) * q v) + (η * R) ^ 2 / 8 := by
    have hone : (∑ v, (if v = y then (1 : ℝ) else 0) * q v) = q y := by
      simp
    simp only [Hagi.ceOneHot, Hagi.Core.ceOneHot, Hagi.Core.lse,
      sub_mul, Finset.sum_sub_distrib, hone]
    change Real.log (∑ v, Real.exp (f θ v + q v)) ≤ _ at hlse
    rw [Hagi.Energy.smax_eq_softDef (f θ)] at hlse
    simp only [add_sub_cancel_left] at hlse
    linarith
  have hlinear :
      (∑ v, (Hagi.Prelude.softDef (f θ) v -
        if v = y then 1 else 0) * q v) = -η * A := by
    calc
      (∑ v, (Hagi.Prelude.softDef (f θ) v -
          if v = y then 1 else 0) * q v) =
          η * ∑ v, (Hagi.Prelude.softDef (f θ) v -
            if v = y then 1 else 0) * (J d) v := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _hv
        simp only [q, Pi.smul_apply, smul_eq_mul]
        ring
      _ = η * fderiv ℝ (fun w => Hagi.ceOneHot y (f w)) θ d := by
        rw [Hagi.Model.CEGradient.fderiv_ceOneHot_comp_apply f J θ d y hf]
      _ = -η * A := by rw [hA]; ring
  have hp' := hperturb
  simp only [ρ', mul_pow] at hp'
  linarith [hp', hmid, hlinear]



/-- **Перенос остатка с точки измерения на весь отрезок.** Мажоризация по остатку в конечной
точке (`ceOneHot_line_majorize_of_remainder_at_endpoint_centered`) — точечное утверждение: `ρ`
должен быть измерен в той точке шага, где применяется мажоранта. Если `ρ` измерен один раз в
`η₀`, то для шага `η ≤ η₀` нужно, чтобы остаток всюду на `[0, η₀]` не превосходил остатка в `η₀`
(монотонность ρ вдоль луча) — код переставляет шаг с `η₀` на `η_cert < η₀`, сохраняя `ρ(η₀)`. -/
theorem line_majorize_uniform_of_mono
    {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype V] [Nonempty V]
    (f : E → V → ℝ) (J : E →L[ℝ] (V → ℝ)) (θ d : E) (y : V) (R ρ A η₀ : ℝ)
    (hf : HasFDerivAt f J θ)
    (hA : A = -(fderiv ℝ (fun w => Hagi.ceOneHot y (f w)) θ d))
    (hR : ∀ u v, (J d) u - (J d) v ≤ R)
    (hmono : ∀ η v, 0 ≤ η → η ≤ η₀ →
      (f (θ + η • d) v - f θ v - η * J d v)
        - (f (θ + η • d) y - f θ y - η * J d y) ≤ ρ * (η * ‖d‖) ^ 2)
    (hη₀ : 0 ≤ η₀) :
    ∀ η : ℝ, 0 ≤ η → η ≤ η₀ →
      Hagi.ceOneHot y (f (θ + η • d)) ≤
        Hagi.ceOneHot y (f θ) - η * A + η ^ 2 * (R ^ 2 / 8 + ρ * ‖d‖ ^ 2) := by
  intro η hη hη₀
  exact ceOneHot_line_majorize_of_remainder_at_endpoint_centered f J θ d y R ρ A η hf hA hR
    (fun v => hmono η v hη hη₀) hη

/-- **Двух замеров остатка достаточно, если `ρ` монотонна на отрезке шага.** При монотонной
`ρ` на `[a, b]` внутренние значения не превосходят `max(ρ a, ρ b)`. -/
theorem two_measurements_suffice_of_monotone (ρ : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hmono : MonotoneOn ρ (Set.Icc a b)) :
    ∀ η ∈ Set.Icc a b, ρ η ≤ max (ρ a) (ρ b) := by
  intro η hη
  have h2 : η ≤ b := (Set.mem_Icc.mp hη).2
  by_cases hb : η ≤ b
  · have hb' : b ∈ Set.Icc a b := Set.mem_Icc.mpr ⟨hab, le_rfl⟩
    exact (hmono hη hb' hb).trans (le_max_right _ _)
  · exact absurd h2 hb

/-- **Без монотонности — недостаточно:** `ρ` с внутренним пиком над обоими концами. -/
theorem two_measurements_insufficient :
    ∃ ρ : ℝ → ℝ, ∃ η ∈ Set.Icc (0 : ℝ) 1, max (ρ 0) (ρ 1) < ρ η := by
  refine ⟨fun x => 4 * x * (1 - x), 1 / 2, Set.mem_Icc.mpr (by norm_num), ?_⟩
  norm_num

open scoped BigOperators
theorem derivWithin_Icc_zero (g : ℝ → ℝ) (η : ℝ) (hη : 0 < η) (h2 : ContDiff ℝ 2 g) :
    derivWithin g (Set.Icc 0 η) 0 = deriv g 0 := by
  have hinter : (interior (Set.Icc 0 η)).Nonempty := by
    rw [interior_Icc]
    refine ⟨η / 2, ?_⟩
    constructor
    · positivity
    · linarith
  exact ((h2.differentiable (by norm_num)).differentiableAt.hasDerivAt.hasDerivWithinAt).derivWithin
    (uniqueDiffWithinAt_convex (convex_Icc 0 η) hinter (by simpa using hη.le))

/-- Остаток первого порядка — весовой интеграл второй производной. -/
theorem remainder_eq_integral (g : ℝ → ℝ) (η : ℝ) (hη : 0 < η) (h2 : ContDiff ℝ 2 g) :
    g η - g 0 - η * deriv g 0 = ∫ t in 0..η, (η - t) * iteratedDeriv 2 g t := by
  have key := taylor_integral_remainder (f := g) (x := η) (x₀ := 0) (n := 1)
    (h2.contDiffOn)
  rw [Set.uIcc_of_le hη.le] at key
  norm_num [taylorWithinEval_succ, derivWithin_Icc_zero g η hη h2] at key
  have hwithin : ∀ t ∈ Set.Icc 0 η,
      iteratedDerivWithin 2 g (Set.Icc 0 η) t = iteratedDeriv 2 g t := fun t ht =>
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hη) (h2.contDiffAt) ht
  have hint : (∫ t in 0..η, (η - t) * iteratedDerivWithin 2 g (Set.Icc 0 η) t)
      = ∫ t in 0..η, (η - t) * iteratedDeriv 2 g t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [Set.uIoc_of_le hη.le] at ht
    exact congrArg _ (hwithin t (Set.mem_Icc_of_Ioc ht))
  rw [hint] at key
  linarith [key]

/-- Остаток в нормированном виде: `e(η)/η² = ∫₀^1 (1−s)·g″(ηs) ds` — весовое среднее второй
производной по отрезку `[0, η]` с весом, убывающим к концу. -/
theorem remainder_div_sq_eq (g : ℝ → ℝ) (η : ℝ) (hη : 0 < η) (h2 : ContDiff ℝ 2 g) :
    (g η - g 0 - η * deriv g 0) / η ^ 2 = ∫ s in 0..1, (1 - s) * iteratedDeriv 2 g (η * s) := by
  rw [remainder_eq_integral g η hη h2]
  have hsub : (∫ t in 0..η, (η - t) * iteratedDeriv 2 g t)
      = η * ∫ s in 0..1, (η - η * s) * iteratedDeriv 2 g (η * s) := by
    have h := intervalIntegral.smul_integral_comp_mul_right
      (fun t => (η - t) * iteratedDeriv 2 g t) (a := 0) (b := 1) η
    simp only [smul_eq_mul, zero_mul, one_mul] at h
    simpa [mul_comm] using h.symm
  rw [hsub]
  have hint : (∫ s in 0..1, (η - η * s) * iteratedDeriv 2 g (η * s))
      = η * ∫ s in 0..1, (1 - s) * iteratedDeriv 2 g (η * s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hs
    ring_nf
  rw [hint]
  field_simp

/-- **Монотонная вторая производная даёт монотонную норму остатка.** Если `g″` не убывает на
луче, то `e(η)/η²` не убывает по `η`: весовое среднее `g″` по `[0, η]` с весом `(1−s)`
сравнивается поточечно после замены `t = ηs`. -/
theorem rho_mono_of_deriv2_mono (g : ℝ → ℝ) (η₁ η₂ : ℝ) (h₁ : 0 < η₁) (h₂ : η₁ ≤ η₂)
    (h2 : ContDiff ℝ 2 g) (hmono : Monotone (iteratedDeriv 2 g)) :
    (g η₁ - g 0 - η₁ * deriv g 0) / η₁ ^ 2
      ≤ (g η₂ - g 0 - η₂ * deriv g 0) / η₂ ^ 2 := by
  rw [remainder_div_sq_eq g η₁ h₁ h2, remainder_div_sq_eq g η₂ (by linarith) h2]
  have hcont : ∀ η : ℝ, Continuous (fun s => (1 - s) * iteratedDeriv 2 g (η * s)) :=
    fun η => (continuous_const (y := (1 : ℝ))).sub continuous_id |>.mul
      ((h2.continuous_iteratedDeriv 2 le_rfl).comp
        ((continuous_const (y := η)).mul continuous_id))
  have hi₁ : IntervalIntegrable (fun s => (1 - s) * iteratedDeriv 2 g (η₁ * s))
      MeasureTheory.volume 0 1 := (hcont η₁).intervalIntegrable 0 1
  have hi₂ : IntervalIntegrable (fun s => (1 - s) * iteratedDeriv 2 g (η₂ * s))
      MeasureTheory.volume 0 1 := (hcont η₂).intervalIntegrable 0 1
  refine intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) hi₁ hi₂ ?_
  intro s hs
  have hs0 : (0 : ℝ) ≤ 1 - s := by simp [Set.mem_Icc] at hs; linarith
  exact mul_le_mul_of_nonneg_left (hmono (mul_le_mul_of_nonneg_right h₂ (Set.mem_Icc.mp hs).1)) hs0

/-- **Норма остатка ограничена половиной супремума второй производной.** Если на луче `[0, η]`
вторая производная не превосходит `M`, то `e(η)/η² ≤ M/2`: вес `(1 − s)` суммируется к `½`. -/
theorem rho_le_half_sup_deriv2 (g : ℝ → ℝ) (η M : ℝ) (hη : 0 < η) (h2 : ContDiff ℝ 2 g)
    (hM : ∀ x ∈ Set.Icc 0 η, iteratedDeriv 2 g x ≤ M) :
    (g η - g 0 - η * deriv g 0) / η ^ 2 ≤ M / 2 := by
  rw [remainder_div_sq_eq g η hη h2]
  have hcont : Continuous (fun s => (1 - s) * iteratedDeriv 2 g (η * s)) :=
    ((continuous_const (y := (1 : ℝ))).sub continuous_id).mul
      ((h2.continuous_iteratedDeriv 2 le_rfl).comp (continuous_const.mul continuous_id))
  have hcM : Continuous (fun s : ℝ => (1 - s) * M) :=
    ((continuous_const (y := (1 : ℝ))).sub continuous_id).mul continuous_const
  have hi₁ : IntervalIntegrable (fun s => (1 - s) * iteratedDeriv 2 g (η * s))
      MeasureTheory.volume 0 1 := hcont.intervalIntegrable 0 1
  have hi₂ : IntervalIntegrable (fun s : ℝ => (1 - s) * M) MeasureTheory.volume 0 1 :=
    hcM.intervalIntegrable 0 1
  have hpt : ∀ s ∈ Set.Icc (0:ℝ) 1, (1 - s) * iteratedDeriv 2 g (η * s) ≤ (1 - s) * M := by
    intro s hs
    have hs0 : (0 : ℝ) ≤ 1 - s := by simp [Set.mem_Icc] at hs; linarith
    have hin : η * s ∈ Set.Icc 0 η := by
      simp only [Set.mem_Icc]; constructor <;> nlinarith [Set.mem_Icc.mp hs]
    exact mul_le_mul_of_nonneg_left (hM _ hin) hs0
  calc (∫ s in 0..1, (1 - s) * iteratedDeriv 2 g (η * s))
      ≤ ∫ s in 0..1, (1 - s) * M :=
        intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) hi₁ hi₂ hpt
    _ = M / 2 := by
      have h : (∫ x : ℝ in 0..1, (1:ℝ) - x) = (∫ x : ℝ in 0..1, (1:ℝ)) - (∫ x : ℝ in 0..1, x) :=
        intervalIntegral.integral_sub (f := fun x : ℝ => (1:ℝ)) (g := fun x : ℝ => x)
          (continuous_const.intervalIntegrable 0 1) (continuous_id.intervalIntegrable 0 1)
      have hcm : (∫ s in 0..1, (1 - s) * M) = M * ∫ s in 0..1, (1 - s) := by
        rw [intervalIntegral.integral_congr (fun s _ => mul_comm (1 - s) M)]
        rw [intervalIntegral.integral_const_mul]
      simp [h, hcm]
      ring

/-- **Схема концов не мажорирует убывающую нелинейность.** Для `g η = c·η·√η` норма остатка
`ρ(η) = e(η)/η² = c/√η` строго убывает, поэтому для любого `η* > 0` найдётся `η ≤ η*` с
`ρ(η*) < ρ(η)`: значение в правом конце (и в любой конечной сетке концов) не является верхней
оценкой `ρ` на `[0, η*]`. -/
theorem endpoint_scheme_fails_decreasing (c : ℝ) (hc : 0 < c) :
    ∀ ηstar : ℝ, 0 < ηstar →
    (c * (ηstar / 4) * Real.sqrt (ηstar / 4)) / (ηstar / 4) ^ 2
      > (c * ηstar * Real.sqrt ηstar) / ηstar ^ 2 := by
  intro ηstar hηstar
  have hsq : Real.sqrt (ηstar / 4) = Real.sqrt ηstar / 2 := by
    rw [div_eq_mul_inv, Real.sqrt_mul (by positivity : (0:ℝ) ≤ ηstar)]
    norm_num [one_mul]
    ring
  rw [hsq, div_pow, show (4:ℝ) ^ 2 = 16 by norm_num]
  have hsqrt : 0 < Real.sqrt ηstar := Real.sqrt_pos.2 hηstar
  field_simp
  nlinarith [sq_nonneg (Real.sqrt ηstar), mul_pos hsqrt hsqrt]

set_option maxHeartbeats 1000000 in
open Filter in
/-- Точность границы `ce_shift_bounded`: на насыщенной softmax (истинный класс отстаёт,
`x → -∞`) возмущение `h` с `|h i − h t| ≤ b` даёт вред, стремящийся к `2b`. -/
theorem ce_shift_bound_sharp (b : ℝ) :
    Tendsto (fun x : ℝ =>
      Hagi.Core.ceOneHot 0 (![x, 0] + ![b, 0 - b]) - Hagi.Core.ceOneHot 0 (![x, 0]))
      atBot (nhds (0 - 2 * b)) := by
  have key : (fun x : ℝ =>
      Hagi.Core.ceOneHot 0 (![x, 0] + ![b, 0 - b]) - Hagi.Core.ceOneHot 0 (![x, 0]))
      =ᶠ[atBot] fun x : ℝ =>
      Real.log (Real.exp (x + b) + Real.exp (0 - b)) - Real.log (Real.exp x + 1) + (0 - b) := by
    filter_upwards with x
    unfold Hagi.Core.ceOneHot Hagi.Core.lse
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Matrix.cons_val_fin_one, Real.exp_zero]
    ring
  have e0 : Tendsto (fun x : ℝ => Real.exp x) atBot (nhds 0) := Real.tendsto_exp_atBot
  have e1 : Tendsto (fun x : ℝ => Real.exp (x + b)) atBot (nhds 0) := by
    have h := e0.mul_const (Real.exp b)
    have h' : Tendsto (fun x : ℝ => Real.exp (x + b)) atBot (nhds (0 * Real.exp b)) := by
      simpa [mul_comm, Real.exp_add] using h
    simpa [zero_mul] using h'
  have h3 : Tendsto (fun x : ℝ => Real.log (Real.exp (x + b) + Real.exp (0 - b))) atBot
      (nhds (Real.log (Real.exp (0 - b)))) := by
    have h := (e1.add (tendsto_const_nhds (x := Real.exp (0 - b)))).log (by positivity)
    simpa [zero_add] using h
  have h5 : Tendsto (fun x : ℝ => Real.log (Real.exp x + 1)) atBot (nhds 0) := by
    have h := (e0.add (tendsto_const_nhds (x := 1))).log (by norm_num)
    simpa [Real.log_one] using h
  have h6 := h3.sub h5
  rw [Real.log_exp] at h6
  have h7 := h6.add (tendsto_const_nhds (x := 0 - b))
  have h7' : Tendsto (fun x : ℝ =>
      Real.log (Real.exp (x + b) + Real.exp (0 - b)) - Real.log (Real.exp x + 1) + (0 - b))
      atBot (nhds (0 - 2 * b)) := by
    convert h7 using 1 <;> ring
  exact Tendsto.congr' key.symm h7'


/-- **Равномерный сдвиг сохраняет `ΔCE`**: одна и та же константа до и после шага ствола. -/
theorem ceOneHot_delta_shift_invariant {κ : Type} [Fintype κ] [Nonempty κ]
    (z₀ z₁ : κ → ℝ) (c : ℝ) (t : κ) :
    Hagi.Core.ceOneHot t (fun v => z₁ v + c) - Hagi.Core.ceOneHot t (fun v => z₀ v + c)
      = Hagi.Core.ceOneHot t z₁ - Hagi.Core.ceOneHot t z₀ := by
  rw [ceOneHot_add_const, ceOneHot_add_const]
end Hagi.Training.AlternatingJoint
