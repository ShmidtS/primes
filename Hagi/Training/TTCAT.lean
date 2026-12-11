/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Hagi.Training.AlternatingJoint
import Hagi.Training.MacroStatCert
import Hagi.Theory.MasterTheorem
import Hagi.Theory.MasterEF

/-!
Объединённая теорема контроллера для двухуровневого обучения.

Состав контроллера TT-CAT: чередующийся
микроуровень (фазы + защищённые гейтом границы
с выведенными повреждениями), события допуска и макро-
контрольные точки Commit/Hold/Rollback (маршрут адаптивности) — в
ОДНОЙ записи, и ОДНА объединённая теорема `ttcat_complete`: с высокой
вероятностью — объединение по ВСЕМ событиям сбоя (микро δ +
δ допуска + δ макро, одна явная Σ) — ЛИБО каждый уровень отработал
корректно и траектория удовлетворяет мастер-оценке с
ВЫВЕДЕННЫМИ повреждениями, бюджетом и конечной точкой EF,
ЛИБО произошёл откат и восстановлена последняя зафиксированная
контрольная точка ТОЙ ЖЕ траектории. Это итоговое утверждение проекта
«сертифицировано или безопасно».

## Спецификация, строка за строкой

Микроцикл (работает T шагов, экстрактор заморожен внутри фаз):
1. прямой проход по замороженному блоку CR-MSM — `alt.headCerts`
   (`CRMSMStep`);
2. сертифицированный шаг головы при замороженном экстракторе —
   универсальный шаг внутри `HeadPhase` (`head_phase_certified`);
3. квантованное обновление с обратной связью по ошибке и переносом остатка —
   канал EF, чья оценка конечной точки `master_trajectory_bound_ef_closed`
   переносится как конъюнкт EF в `ttcat_complete`;
4. учёт штрафа за сжатие (форма `2·L_lip·ε_q`) —
   `alt.stepPenalty'` (мастер-сертификаты);
5. расход ресурсного реестра на каждом шаге — `master.stepCost`,
   суммируемый против B бюджетным конъюнктом (маршрут:
   посылка `MasterBudgetCert`, конструкция
   `masterBudgetCert_of_resource_ledger`);
6. редкая граница экстрактора каждые K шагов через гейт допуска
   с ВЫВЕДЕННЫМ повреждением `2·headLip·D` — `alt.boundaries`
   (`DerivedExtractorBoundary`).

Макроцикл (каждые K шагов, окна контрольных точек `cp m → cp m + 1`):
1. окно закрывается в плановом индексе контрольной точки — `cp`/`cp_lt`;
2. оценка качества ΔQ̂_K с ТИПИЗИРОВАННЫМ радиусом доверия —
   `macros m`.deltaQ / r_conf;
3. трёхстороннее решение LCB/UCB commit/hold/rollback —
   `macros m`.decision, закреплённое через `decide_ok`;
4. учёт контрольных точек: цель отката — РАНЕЕ
   ИСПОЛНЕННАЯ граница окна той же траектории (или начальное
   состояние) — `checkpoint_ok`;
5. бюджетный учёт против B — бюджетный конъюнкт;
6. anytime-валидный учёт α, включая адаптивный маршрут — семейство
   макро α в оценке объединения (маршрут разряда `commit_sound` /
   `adaptive_commit_bridge`).

## Что объединённая теорема добавляет к конъюнкции частей

Конъюнкция ∧ ∧ допускает межуровневую
несогласованность: макро-COMMIT, записанный на состояниях, которые микро-
траектория не посещала, или ROLLBACK к «контрольной точке» вне
исполненной траектории. Уравнения версий контроллера
(`macro_before`/`macro_after`) закрепляют каждый макро-
сертификат на ТЕХ ЖЕ состояниях, которые сертифицировала чередующаяся
траектория, а `checkpoint_ok` закрепляет цель отката на той же
траектории — смешение невыразимо в типе.
`ttcat_commit_installs` и `ttcat_rollback_preserves` извлекают это
в виде теорем: макро-commit устанавливает РОВНО состояние конца окна
микротраектории; откат восстанавливает РОВНО ранее исполненную
границу окна (восстановление полного состояния).

## Закрепления честности

- **Посылки мер имеют форму посылок** (соглашение репозитория): уровневые
  оценки `hMicro`/`hAdm`/`hMacro` для каждого события
  разряжает потребитель. Маршруты разряда ЦИТИРУЮТСЯ, а не
  пересказываются (дисциплина запрета дублирования утверждений): макро α —
  `commit_sound` (одно окно) и `adaptive_commit_bridge`
  (адаптивное семейство, Σ α, покрывает любой график выбора); α допуска —
  `admit_sound`. Посылки e-процессов этих
  маршрутов условны (свежая выборка) — полное переиспользование НЕ покрывается
  (наследуется отрицательное закрепление).
- **Поля решения не зависят от ω** (соглашение):
  контроллер записывает ОДНУ последовательность решений; только
  предикаты goodGain/micro-realization зависят от ω.
- **`master` — БЮДЖЕТОНОСЯЩИЙ взгляд** на те же состояния
  (`masterStates`); связность канала выброса между мастер-взглядом
  и чередующимся взглядом НЕ утверждается (два взгляда разделяют
  только состояния и канал стоимости).
- **Конъюнкт EF — УПАКОВАННАЯ оценка конечной точки** по явному
  параметру `EFTrajectory` на произвольном нормированном пространстве W;
  мост носителя (итерация головы ↔ канонические состояния) остаётся
  закреплением — никакой сфабрикованной посылки-связки.
- **microBad — канал whp в форме посылки**: microBad j ω —
  предикат потребителя «реализованный спуск микрошага j не прошёл
  свой сертификат» (соглашение δ_t из `master_union_bound`).
  соглашение потребителя).
- **Выведенные повреждения сохраняют закрепление**: канал fullObjective
  границы остаётся в форме посылки с ВЫВЕДЕННОЙ константой
  `2·headLip·D`.

Решение по слою: Training, как AlternatingJoint/MacroStatCert
— единственный слой, который видит чередующуюся траекторию, макро-
сертификаты и теорию.
-/

set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory
open Hagi.State Hagi.Theory Hagi.Training Hagi.Step.ErrorFeedback

namespace Hagi.Training.TTCAT

/-! ## Запись контроллера -/

variable {Θ X V F : Type} [NormedAddCommGroup X] [NormedAddCommGroup F]
variable [Fintype V] [Nonempty V] {mE rE dE n a e q r c k : ℕ}

/-- Контроллер TT-CAT (двухуровневый цикл, одна запись):
чередующаяся микротраектория (`alt`, выведенный вариант — фазы
головы при замороженном экстракторе, границы через гейт допуска с
выведенными повреждениями, удержания), бюджетоносящий мастер-взгляд на
ТЕ ЖЕ состояния (`master` + `masterStates`), бюджетная посылка B
(`MasterBudgetCert`; маршрут конструкции), окна макро-
контрольных точек (`cp`) и макро-сертификаты —
закреплённые уравнениями версий на состояниях чередующейся
траектории (механизм), причём цель отката закреплена на ранее
исполненной границе окна ТОЙ ЖЕ траектории. -/
structure TTCATController (T M : ℕ) where
  /-- Чередующаяся микротраектория (выведенный вариант). -/
  alt : Hagi.Training.AlternatingJoint.DerivedAlternatingTrajectory
    (n := n) (a := a) (e := e) (q := q) (r := r) (c := c) (k := k)
    (Θ := Θ) (X := X) (V := V) (F := F) (mE := mE) (rE := rE) (dE := dE) T
  /-- Бюджетоносящий мастер-взгляд. -/
  master : MasterTrajectory (n := n) (a := a) (e := e) (q := q)
    (r := r) (c := c) (k := k) T
  /-- Мастер-взгляд работает на ТЕХ ЖЕ состояниях, что чередующаяся
  траектория (согласованность версий канала бюджета). -/
  masterStates : master.states = alt.states
  /-- Бюджетный уровень B. -/
  B : ℝ
  /-- Сертификат бюджетной посылки (маршрут конструкции
  `masterBudgetCert_of_resource_ledger`). -/
  budget : MasterBudgetCert T master B
  /-- Начало окна макроконтрольной точки. -/
  cp : Fin M → ℕ
  /-- Каждое окно лежит внутри траектории. -/
  cp_lt : ∀ m : Fin M, cp m + 1 ≤ T
  /-- Макро-сертификаты, по одному на окно контрольных точек. -/
  macros : Fin M → MacroStatCert (CanonicalTrainState n a e q r c k)
    fullObjective
  /-- hversion: окно макро m начинается в состоянии
  чередующейся траектории `cp m` (механизм — без межуровневого
  смешения состояний). -/
  macro_before : ∀ m : Fin M, (macros m).sBefore = alt.states (cp m)
  /-- hversion: окно макро m заканчивается в состоянии
  чередующейся траектории `cp m + 1`. -/
  macro_after : ∀ m : Fin M, (macros m).sAfter = alt.states (cp m + 1)
  /-- Согласованность цели отката: при откате восстановленная
  контрольная точка — либо РАНЕЕ ИСПОЛНЕННАЯ граница макро-окна
  ТОЙ ЖЕ траектории, либо начальное состояние — последняя
  зафиксированная точка всегда есть состояние, реально посещённое микроуровнем. -/
  checkpoint_ok : ∀ m : Fin M,
    (macros m).decision = MacroDecision.rollback →
    (∃ m' : Fin M, (m' : ℕ) < (m : ℕ) ∧
      (macros m).sCheckpoint = alt.states (cp m'))
    ∨ (macros m).sCheckpoint = alt.states 0

/-! ## Межуровневая согласованность (что добавляет композиция) -/

/-- Макро-COMMIT устанавливает РОВНО состояние конца окна
микротраектории — через уравнение версий `macro_after` макро-
решение и микротраектория доказуемо действуют на ОДНИХ И ТЕХ ЖЕ
состояниях, а не на двух раздельно версионируемых копиях (
механизм, извлечённый как теорема). -/
theorem ttcat_commit_installs (T M : ℕ)
    (ctl : TTCATController (Θ := Θ) (X := X) (V := V) (F := F)
      (mE := mE) (rE := rE) (dE := dE) (n := n) (a := a) (e := e) (q := q)
      (r := r) (c := c) (k := k) T M)
    (m : Fin M) (h : (ctl.macros m).decision = MacroDecision.commit) :
    applyDecision (objective := fullObjective) (ctl.macros m)
      = ctl.alt.states (ctl.cp m + 1) := by
  simp only [applyDecision, h]
  rw [ctl.macro_after m]
  rfl

/-- Макро-ROLLBACK восстанавливает последнюю зафиксированную контрольную
точку (восстановление полного состояния `rollback_sound` /) И
восстановленное состояние — ранее исполненная граница окна ТОЙ ЖЕ
траектории (или начальное состояние) — согласованность отката
между уровнями: контроллер никогда не может оказаться в состоянии,
которое микроуровень не сертифицировал. -/
theorem ttcat_rollback_preserves (T M : ℕ)
    (ctl : TTCATController (Θ := Θ) (X := X) (V := V) (F := F)
      (mE := mE) (rE := rE) (dE := dE) (n := n) (a := a) (e := e) (q := q)
      (r := r) (c := c) (k := k) T M)
    (m : Fin M) (h : (ctl.macros m).decision = MacroDecision.rollback) :
    applyDecision (objective := fullObjective) (ctl.macros m)
      = (ctl.macros m).sCheckpoint
    ∧ ((∃ m' : Fin M, (m' : ℕ) < (m : ℕ) ∧
        (ctl.macros m).sCheckpoint = ctl.alt.states (ctl.cp m'))
      ∨ (ctl.macros m).sCheckpoint = ctl.alt.states 0) :=
  ⟨rollback_sound _ h, ctl.checkpoint_ok m h⟩

/-! ## События сбоя и хороший исход -/

/-- События сбоя TT-CAT на ОДНОМ вероятностном пространстве Ω
(неоднородные уровни нормализованы к Ω-предикатам; решения —
не зависящие от ω поля записи, соглашение): сбои микро-
реализации (`microBad` — канал whp,
в форме посылки), ложные допуски (`admBad`), ложные
коммиты (`macroBad`) с явными уровнями δ,
α_adm, α_macro. -/
structure TTCATEvents (T M : ℕ) (Ω : Type*) where
  /-- Реализованный спуск микрошага j не прошёл свой сертификат (канал
  whp δ, потребительский предикат в форме посылки). -/
  microBad : ℕ → Ω → Prop
  /-- Граница i была ложным допуском (маршрут: `admit_sound`). -/
  admBad : ℕ → Ω → Prop
  /-- Макро-окно m было ложным коммитом (маршрут:
  `commit_sound` / `adaptive_commit_bridge`). -/
  macroBad : ℕ → Ω → Prop
  /-- Уровни микро-сбоев δ_j. -/
  δ : ℕ → ℝ
  /-- Уровни сбоев допуска α_adm,i. -/
  α_adm : ℕ → ℝ
  /-- Уровни макро-сбоев α_macro,m. -/
  α_macro : ℕ → ℝ

/-- Хороший исход контроллера TT-CAT при ω: ЛИБО откат
никогда не решался и каждый уровень отработал корректно (без ложного
коммита, без ложного допуска, без сбоя микро-реализации), ЛИБО
произошёл откат и последняя зафиксированная контрольная точка сохранена
(детерминированная + `checkpoint_ok` согласованность). Носитель
траектория/бюджет/EF детерминирован и переносится
`ttcat_complete` отдельными конъюнктами. -/
def TTCATGood (T M : ℕ)
    (ctl : TTCATController (Θ := Θ) (X := X) (V := V) (F := F)
      (mE := mE) (rE := rE) (dE := dE) (n := n) (a := a) (e := e) (q := q)
      (r := r) (c := c) (k := k) T M)
    (ev : TTCATEvents T M Ω) (ω : Ω) : Prop :=
  ((∀ m : Fin M, (ctl.macros m).decision ≠ MacroDecision.rollback
      ∧ ¬ ev.macroBad m ω)
    ∧ (∀ i : Fin T, ¬ ev.admBad i ω)
    ∧ ∀ j : Fin T, ¬ ev.microBad j ω)
  ∨ ∃ m : Fin M, (ctl.macros m).decision = MacroDecision.rollback
    ∧ ((∃ m' : Fin M, (m' : ℕ) < (m : ℕ) ∧
        (ctl.macros m).sCheckpoint = ctl.alt.states (ctl.cp m'))
      ∨ (ctl.macros m).sCheckpoint = ctl.alt.states 0)

/-- Неоднородное семейство событий сбоя на ОДНОМ типе индексов
`Fin T ⊕ (Fin T ⊕ Fin M)` — нормализация уровней
микро/допуск/макро к одному утверждению о вероятностном пространстве. -/
def ttcatFailSet {T M : ℕ} {Ω : Type*} (ev : TTCATEvents T M Ω)
    (i : Fin T ⊕ (Fin T ⊕ Fin M)) : Set Ω :=
  {ω | Sum.elim (fun j : Fin T => ev.microBad j)
    (Sum.elim (fun i : Fin T => ev.admBad i)
      (fun m : Fin M => ev.macroBad m)) i ω}

/-- Плохой исход покрывается неоднородным объединением: если
хороший исход не наступил, то либо произошёл откат (тогда выполнялась бы
дизъюнкта хорошего отката — противоречие), либо сработало некоторое
событие сбоя микро / допуска / макро. -/
theorem ttcat_bad_subset_fail (T M : ℕ)
    (ctl : TTCATController (Θ := Θ) (X := X) (V := V) (F := F)
      (mE := mE) (rE := rE) (dE := dE) (n := n) (a := a) (e := e) (q := q)
      (r := r) (c := c) (k := k) T M)
    {Ω : Type*} (ev : TTCATEvents T M Ω) (ω : Ω)
    (hng : ¬ TTCATGood T M ctl ev ω) :
    ω ∈ ⋃ i : Fin T ⊕ (Fin T ⊕ Fin M), ttcatFailSet ev i := by
  by_cases hr : ∃ m : Fin M,
      (ctl.macros m).decision = MacroDecision.rollback
  · exact absurd (Or.inr (let ⟨m, hm⟩ := hr; ⟨m, hm, ctl.checkpoint_ok m hm⟩)) hng
  · by_contra hno
    have hma : ∀ m : Fin M, ¬ ev.macroBad m ω :=
      fun m h => hno (Set.mem_iUnion.2 ⟨Sum.inr (Sum.inr m), h⟩)
    have had : ∀ i : Fin T, ¬ ev.admBad i ω :=
      fun i h => hno (Set.mem_iUnion.2 ⟨Sum.inr (Sum.inl i), h⟩)
    have hmi : ∀ j : Fin T, ¬ ev.microBad j ω :=
      fun j h => hno (Set.mem_iUnion.2 ⟨Sum.inl j, h⟩)
    refine hng (Or.inl ⟨fun m => ⟨fun hdec => hr ⟨m, hdec⟩, hma m⟩, had, hmi⟩)

/-! ## ОБЪЕДИНЁННАЯ ТЕОРЕМА -/

/-- **ttcat_complete (итоговое утверждение проекта
«сертифицировано или безопасно»)**: для любого исполнения контроллера TT-CAT,
при посылках мер по семействам (форма посылки,
соглашение репозитория; маршруты разряда ЦИТИРУЮТСЯ: макро α —
`commit_sound` / `adaptive_commit_bridge`, α допуска — через
 `admit_sound`, микро δ — через канал whp):
1. траектория удовлетворяет мастер-оценке с ВЫВЕДЕННЫМИ
   повреждениями границ (`2·headLip·D`, без непрозрачного δ);
2. полная стоимость мастер-взгляда остаётся в пределах бюджета B (
   канал посылки, маршрут конструкции);
3. конечная точка EF удовлетворяет замкнутой оценке (упакована над
   явным параметром `EFTrajectory`; мост носителя остаётся
 закреплением);
4. с высокой вероятностью исход ХОРОШИЙ: ЛИБО каждый уровень
   отработал корректно (без ложного коммита, без ложного допуска, без сбоя
   микро-реализации, и откат не понадобился), ЛИБО произошёл откат
   и восстановлена последняя зафиксированная контрольная точка ТОЙ ЖЕ
   траектории — вероятность сбоя ограничена ОДНОЙ явной суммой
   объединения Σδ + Σα_adm + Σα_macro по неоднородному семейству
   событий трёх уровней. -/
theorem ttcat_complete (T M : ℕ)
    (ctl : TTCATController (Θ := Θ) (X := X) (V := V) (F := F)
      (mE := mE) (rE := rE) (dE := dE) (n := n) (a := a) (e := e) (q := q)
      (r := r) (c := c) (k := k) T M)
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ev : TTCATEvents T M Ω)
    (hMicro : ∀ j : Fin T, μ.real {ω | ev.microBad j ω} ≤ ev.δ j)
    (hAdm : ∀ i : Fin T, μ.real {ω | ev.admBad i ω} ≤ ev.α_adm i)
    (hMacro : ∀ m : Fin M, μ.real {ω | ev.macroBad m ω} ≤ ev.α_macro m)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (eftr : EFTrajectory (V := W) T) (L ε : ℝ) (hL : 0 ≤ L)
    (hlip : ∀ (u v : W), |eftr.f u - eftr.f v| ≤ L * ‖u - v‖)
    (hQ : boundedErrorCompressor eftr.Q ε) (he0 : ‖eftr.e 0‖ ≤ ε) :
    Hagi.State.fullObjective (ctl.alt.states T)
      ≤ Hagi.State.fullObjective (ctl.alt.states 0)
        - ∑ j ∈ Finset.range T, ctl.alt.stepDrop' T j
        + ∑ j ∈ Finset.range T, ctl.alt.stepPenalty' T j
        + ∑ j ∈ Finset.range T, ctl.alt.derivedStepDamage T j
    ∧ ∑ j ∈ Finset.range T, ctl.master.stepCost T j ≤ ctl.B
    ∧ eftr.f (eftr.xef T) ≤ eftr.f (eftr.xef 0)
        - ∑ t ∈ Finset.range T, eftr.drop t + 2 * L * ε
    ∧ μ.real {ω | ¬ TTCATGood T M ctl ev ω}
      ≤ ((∑ j : Fin T, ev.δ j) + ∑ i : Fin T, ev.α_adm i)
        + ∑ m : Fin M, ev.α_macro m := by
  refine ⟨?_, ctl.budget.budget_ok,
    master_trajectory_bound_ef_closed T eftr L ε hL hlip hQ he0, ?_⟩
  · exact Hagi.Training.AlternatingJoint.alternating_trajectory_bound_derived
      T ctl.alt
  · have h1 := measureReal_iUnion_fintype_le (μ := μ)
      (f := fun i : Fin T ⊕ (Fin T ⊕ Fin M) => ttcatFailSet ev i)
    rw [Fintype.sum_sum_type] at h1
    rw [Fintype.sum_sum_type] at h1
    calc μ.real {ω | ¬ TTCATGood T M ctl ev ω}
        ≤ μ.real (⋃ i : Fin T ⊕ (Fin T ⊕ Fin M), ttcatFailSet ev i) :=
          measureReal_mono
            (fun ω h => by
              obtain ⟨i, hi⟩ := ttcat_bad_subset_fail T M ctl ev ω h
              exact ⟨i, hi⟩)
            (by finiteness)
      _ ≤ (∑ j : Fin T, μ.real {ω | ev.microBad j ω})
        + ((∑ i : Fin T, μ.real {ω | ev.admBad i ω})
          + ∑ m : Fin M, μ.real {ω | ev.macroBad m ω}) := h1
      _ ≤ (∑ j : Fin T, ev.δ j)
        + ((∑ i : Fin T, ev.α_adm i) + ∑ m : Fin M, ev.α_macro m) := by
          refine add_le_add (Finset.sum_le_sum fun j _ => hMicro j) ?_
          exact add_le_add (Finset.sum_le_sum fun i _ => hAdm i)
            (Finset.sum_le_sum fun m _ => hMacro m)
      _ = ((∑ j : Fin T, ev.δ j) + ∑ i : Fin T, ev.α_adm i)
        + ∑ m : Fin M, ev.α_macro m := by ring

/-! ## Следствие: учёт оптимальности по качеству -/

/-- **Форма оптимальности по качеству (следствие)**: полное изменение
качества принятой траектории — убывание полной целевой функции —
не меньше суммы сертифицированных падений МИНУС штрафы за сжатие
МИНУС выведенные повреждения границ: разрыв оптимальности —
РОВНО учтённые штрафы и повреждения, ничего неучтённого
(прямой учёт из выведенной оценки). -/
theorem ttcat_quality_optimality (T M : ℕ)
    (ctl : TTCATController (Θ := Θ) (X := X) (V := V) (F := F)
      (mE := mE) (rE := rE) (dE := dE) (n := n) (a := a) (e := e) (q := q)
      (r := r) (c := c) (k := k) T M) :
    Hagi.State.fullObjective (ctl.alt.states 0)
      - Hagi.State.fullObjective (ctl.alt.states T)
      ≥ (∑ j ∈ Finset.range T, ctl.alt.stepDrop' T j)
        - (∑ j ∈ Finset.range T, ctl.alt.stepPenalty' T j)
        - ∑ j ∈ Finset.range T, ctl.alt.derivedStepDamage T j := by
  have h := Hagi.Training.AlternatingJoint.alternating_trajectory_bound_derived
    T ctl.alt
  linarith

end Hagi.Training.TTCAT
