/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Runtime.CertChecker
import Hagi.Theory.CertifyThenCommit
import Mathlib.Tactic

set_option relaxedAutoImplicit false

/-!
# Полный конвейер — единый шестифазный цикл

Режимы бенча прорабатывали фазы
РАЗДЕЛЬНО (cert-ce, ef21-step, hadamard-tern, grow, grow-stop);
ни одна сертифицированная траектория не проходила ВЕСЬ жизненный цикл
по одной цепочке целей. Модуль добавляет единую композицию: ОДНА задача
проходит шесть фаз подряд — TRAIN, EF21 (квантованное сжатие внутри шага),
HADAMARD-TERN (тернарный прыжок под гейтом по измеренной когерентности),
GROW (допуск блока), MERGE (слияние ветвей по измеренному δ),
STOP (anytime-остановка Ville по holdout) — как ОДИН след `CertStepData`.

## Только координация — математика живёт в компонентах

Этот модуль — КЛЕЙ композиции; каждый содержательный участок —
СУЩЕСТВУЮЩАЯ теорема, цитируемая как маршрут конструкции:

- **TRAIN** → маршрут `headStep`: спуск через адаптивный мажорант
  `Hagi.Theory.AdaptiveMajorizer.adaptive_descent` (лицо бенча:
  сертифицированные шаги GD с η = 1/L, BlockSmooth).
- **EF21** → маршрут `compress`: тождества внутри шага из
  `Hagi.Theory.EF21InStep` (телескоп, расщепление энергии; семантика
  reject-hold `ef21_reject_hold`) на квантователе фиксированного масштаба.
- **HADAMARD-TERN** → маршрут `compress`: измеренный гейт
  `Hagi.Theory.HadamardIncoherence.hadamardRotateBenefits`
  (поворот, если измеренно лучше) с критерием тернарного прыжка
  (`Hagi.Theory.CertTernaryJump.ternary_hold_rejected` для удержаний).
- **GROW** → маршрут `growBlock`: запас допуска
  `Hagi.Theory.BlockAdmission.block_admission_sound` /
  `noBlockAdmissionWithoutMargin`.
- **MERGE** → маршрут `compress`: гейт по измеренному δ
  `Hagi.Theory.NonlinearMerge.nonlinear_merge_bound` /
  `merge_gate_meas` (`merge_unsafe_without_measurement` показывает, зачем
  нужен измеренный остаток).
- **STOP** → маршрут `growBlock`: остановка Ville
  `Hagi.Theory.AnytimeHoldoutStop.grow_stop_sound` /
  `stop_blocks_admission` — остановка живёт ВНУТРИ гейта роста.

Теорема цикла, потребляемая ниже, — `certify_then_commit_sound`:
раунды принадлежат владельцам-гейтам, коммиты несут сертифицированные шаги
реестра, удержания — пустые действия, остановка блокирует коммиты.

## Ограничения

- **НОВО здесь только клей**: тип-метка шести фаз, карта маршрутов
  в четыре владельца-гейта, специализация T = 6 теоремы
  `certify_then_commit_sound` и мост свидетеля
  (`full_traj_drop_pos`) от исполняемого списочного чекера
  (`checkTrajectory`) к позитивности drop на каждом шаге. Математика
  компонентов не пересказывается.
- **Карта маршрутов — это МЕТКА**, а не утверждение о повторном выводе
  компонент: пайплайн бенча (`scripts/bench_bridge.py`,
  `--mode full-pipeline`) разряжает гейт каждой фазы через
  цитируемый компонент; теория здесь лишь проверяет, что шестифазный
  цикл ЕСТЬ цикл certify-then-commit.
- **Мост — списочный**: `checkTrajectory` проверяет заявленные
  показания (положительный drop, реальный спуск, сцепленные
  цели); он заново не выводит вероятностные посылки остановки —
  те остаются в форме посылок.

Слой: Theory (7), как CertifyThenCommit — модуль должен видеть
цикл (7) и Runtime-чекер (3).
-/

open MeasureTheory
open Hagi.Theory.CertifyThenCommit
open Hagi.Cert (SystemMetrics StepObligations FloorsKept)
open Hagi.Runtime

namespace Hagi.Theory.FullPipeline

/-! ## Шесть фаз и их маршруты к гейтам -/

/-- Шесть фаз единого полного конвейера (бенч
`--mode full-pipeline`): сертифицированное обучение, квантованное сжатие
EF21 внутри шага, прыжок через гейт когерентности, допуск
блока роста, слияние ветвей по измеренному δ и anytime-остановка
Ville. -/
inductive FullPipelinePhase where
  /-- Сертифицированные шаги обучения (маршрут headStep). -/
  | train
  /-- Шаги EF21 с квантованием внутри шага и обратной связью по ошибке. -/
  | ef21Step
  /-- Тернарный прыжок квантования через гейт когерентности. -/
  | hadamardTern
  /-- Допуск блока роста по запасу LCB. -/
  | grow
  /-- Слияние ветвей под гейтом измеренного δ. -/
  | merge
  /-- Anytime-остановка Ville по holdout. -/
  | stop
deriving Inhabited
/-- Карта маршрутов конструкции от шести фаз пайплайна к четырём
владельцам-гейтам. Каждый маршрут называет семейство теорем компонента,
которое разряжает гейт фазы (ссылки см. в docstring модуля);
карта — МЕТКА: теорема цикла ниже потребляет
только интерфейс `CertStep`. -/
def fullPhaseRoute : FullPipelinePhase → CTCRound
  | .train => .headStep
  | .ef21Step => .compress
  | .hadamardTern => .compress
  | .grow => .growBlock
  | .merge => .compress
  | .stop => .growBlock

/-- Канонический порядок фаз единого пайплайна: train,
ef21, hadamard-tern, grow, merge, stop — один раунд на фазу на
горизонте T = 6 (след бенча реализует каждую фазу хотя бы одним
зафиксированным шагом или честным удержанием). Реализовано как поиск
по списку, чтобы компилятор уравнений не порождал леммы сопоставления. -/
def fullPhaseList : List FullPipelinePhase :=
  [.train, .ef21Step, .hadamardTern, .grow, .merge, .stop]

def fullPipelinePhases : Fin 6 → FullPipelinePhase :=
  fun i => fullPhaseList.getD i.val default

theorem fullPipelinePhases_stop : fullPipelinePhases ⟨5, by omega⟩ = .stop := by
  simp [fullPipelinePhases, fullPhaseList]

theorem fullPipelinePhases_eq_stop {i : Fin 6}
    (h : fullPipelinePhases i = .stop) : i = ⟨5, by omega⟩ := by
  fin_cases i <;> simp [fullPipelinePhases, fullPhaseList] at h ⊢

/-! ## Теорема композиционной корректности -/

variable {S TaskId : Type}

/-- **full_pipeline_sound**: шестираундовый цикл certify-then-commit,
раунды которого следуют каноническому порядку фаз полного пайплайна
(каждый раунд принадлежит маршрутизированному гейту), наследует полную
  сквозную гарантию на горизонте конвейера: цель телескопируется
по зафиксированным спускам, с вероятностью ≥ 1 −
δtotal ни один коммит не ложен, риск holdout растёт не более чем на ε,
бюджетный ledger сходится, бюджет остаётся неотрицательным, нижние
границы соблюдены — И терминальный раунд (stop) принадлежит гейту
роста, маршруту, которым остановка блокирует каждый
последующий коммит. Всё содержание — цитируемая специализация
`certify_then_commit_sound`; НОВО только
клей шести фаз (маршрутизация `hkind` и следствие для
терминального раунда). -/
theorem full_pipeline_sound {M : SystemMetrics S TaskId}
    {obl : StepObligations TaskId}
    (cyc : CertifyThenCommitCycle M obl 6)
    (hkind : ∀ i : Fin 6,
      cyc.kind i = fullPhaseRoute (fullPipelinePhases i))
    {Ω : Type} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (falseCommit : Fin 6 → Ω → Prop) (δ : Fin 6 → ℝ)
    (hFalse : ∀ i : Fin 6, μ.real {ω | falseCommit i ω} ≤ δ i)
    {δtotal : ℝ} (hsumd : ∑ i : Fin 6, δ i ≤ δtotal)
    {ε : ℝ} (hε : ∑ i : Fin 6, cyc.e i ≤ ε) :
    -- (b) objective telescope against the committed drops
    M.objective (cyc.t 6) ≤ M.objective (cyc.t 0)
      - ∑ i : Fin 6, cyc.dropV i
    -- (c) with high probability no commit is false
    ∧ μ.real {ω | ∃ i : Fin 6,
        cyc.commit i = true ∧ falseCommit i ω} ≤ δtotal
    -- (d) holdout risk grows by at most ε
    ∧ M.risk (cyc.t 6) ≤ M.risk (cyc.t 0) + ε
    -- (e) budget balance + nonnegativity + floors
    ∧ M.budget (cyc.t 6) + ∑ i : Fin 6, cyc.spendV i
        = M.budget (cyc.t 0)
    ∧ 0 ≤ M.budget (cyc.t 6) ∧ FloorsKept M obl (cyc.t 6)
    -- (f) the terminal stop round is owned by the growth gate
    ∧ cyc.kind ⟨5, by omega⟩ = CTCRound.growBlock := by
  obtain ⟨hb, hc, hd, he, hnn, hfl⟩ :=
    certify_then_commit_sound cyc falseCommit δ hFalse hsumd hε
  refine ⟨hb, hc, hd, he, hnn, hfl, ?_⟩
  rw [hkind ⟨5, by omega⟩]
  rfl

/-- **Раунды остановки полного конвейера никогда не коммитят** (
закон координации в специализации к порядку шести фаз): когда
раунд стоп-фазы конвейера запускает anytime-остановку по holdout, этот
раунд УДЕРЖИВАЕТ — ни блока роста, ни записи в ledger, ни утверждения о спуске
(`stop_never_commits`). -/
theorem full_pipeline_stop_never_commits {M : SystemMetrics S TaskId}
    {obl : StepObligations TaskId}
    (cyc : CertifyThenCommitCycle M obl 6)
    (i : Fin 6) (_hphase : fullPipelinePhases i = .stop)
    (hstop : cyc.stop i = true) : cyc.commit i = false :=
  stop_never_commits cyc i hstop

/-! ## Мост свидетеля (checkTrajectory → позитивность drop) -/

/-- **full_traj_drop_pos**: если исполняемый списочный чекер
принимает свидетеля траектории (бенч выдаёт ОДИН след
`CertStepData` на весь шестифазный цикл), то КАЖДЫЙ шаг следа
имеет положительный заявленный drop — машинно-проверенная причина,
почему сломанная фаза (раздутый или неположительный drop)
никогда не может проехать по единой траектории. Это мост от
`checkTrajectory` к позитивности на раунд, которую потребляет
реестр. -/
theorem full_traj_drop_pos (start : ℚ)
    (ds : List Hagi.Runtime.CertStepData)
    (h : Hagi.Runtime.checkTrajectory start ds = true)
    (j : ℕ) (hj : j < ds.length) :
    0 < (ds.getD j default).drop :=
  (Hagi.Runtime.checkStep_spec
    (Hagi.Runtime.checkStep_of_checkTrajectory start ds h j hj)).1

end Hagi.Theory.FullPipeline

/-! ## TrunkTrain — клей сертификации цикла ствола (ns Hagi.Theory.TrunkTrain сохранён) -/

set_option relaxedAutoImplicit false

/-!
# Обучение ствола — сертифицированные совместные шаги ствол+head

Каждый режим бенча обучал ЛИНЕЙНЫЙ head на
замороженном носителе; совместная теория
(`Hagi.Training.JointTrunkHead`) не имела исполняемого воплощения на Python.
Модуль добавляет бенч обучения ствола (`scripts/bench_bridge.py`,
`--mode trunk-train`): НЕЛИНЕЙНЫЙ ствол — рациональный суррогат RMSNorm
со знаменателем L1 (истинный RMSNorm делит на иррациональное
√; суррогат x/(|x|+ε) точен в Fraction, сказано в docstring
бенча), линейный W1, ReLU, линейный W2 — обучаемый СОВМЕСТНО с
линейным head сертифицированными шагами.

## Только координация — математика живёт в компонентах

Этот модуль — КЛЕЙ композиции (паттерн `FullPipeline`);
каждый содержательный участок — СУЩЕСТВУЮЩАЯ теорема, цитируемая как
маршрут конструкции:

- **СОВМЕСТНЫЙ шаг** → маршрут `headStep`: совместная мажоранта
  `Hagi.Training.JointTrunkHead.joint_head_trunk_step_le`
  (CE ≤ CE − 2A²/R² + 2·HL·dd) с параметрическими атомами липшица
  (`rms_gain_param_disp`, `mlp_param_lip`) и критерием строгого коммита
  `joint_step_commit_strict` (2·HL·dd < 2A²/R²).
- **Дообучение ГОЛОВЫ** → маршрут `headStep`: спуск через
  адаптивный мажорант (`Hagi.Theory.AdaptiveMajorizer.adaptive_descent`),
  как в TRAIN.

## Ограничения

- Шаг бенча — проба по конечным разностям, прижатая к сетке;
  спуск 2A²/R² для него НЕ утверждается. ЖИВАЯ гарантия —
  ИЗМЕРЕННЫЙ спуск на шаг (drop = obj − obj' > 0, вычисленный точно
  в `Fraction` на фактических параметрах) с охраняемым откатом
  (drop ≤ 0 ⇒ HOLD, параметры восстановлены) — семантика
  удержания. A, R, dd — телеметрия; критерий строгого коммита
  рекомендателен. Критерий коммита, потребляемый циклом, —
  реализованный drop > 0, ровно как в
  `Hagi.Theory.CertifyThenCommit.commit_drop_checked`.
- `trunkPhaseRoute` — МЕТКА, а не утверждение о повторном выводе
  компонент; карта маршрутов лишь проверяет, что двухфазный цикл
  ствола ЕСТЬ цикл certify-then-commit.
- `trunk_traj_drop_pos` — списочный мост от исполняемого чекера
  (`checkTrajectory`) к позитивности drop на каждом шаге — тот же
  паттерн, что `full_traj_drop_pos`; вероятностные посылки остановки
  он заново не выводит.

Слой: Theory (7), как FullPipeline — модуль должен видеть
цикл (7) и Runtime-чекер (3).
-/

open MeasureTheory
open Hagi.Theory.CertifyThenCommit
open Hagi.Cert (SystemMetrics StepObligations FloorsKept)
open Hagi.Runtime

namespace Hagi.Theory.TrunkTrain

/-! ## Фазы ствола и их маршруты к гейтам -/

/-- Две фазы бенча обучения ствола
(`--mode trunk-train`): сертифицированный СОВМЕСТНЫЙ шаг ствол+head и
сертифицированное дообучение head на замороженном стволе. -/
inductive TrunkTrainPhase where
  /-- СОВМЕСТНЫЙ шаг ствол+голова (маршрут `joint_head_trunk_step_le`;
  бенч допускает его по измеренному drop с охраняемым
  откатом). -/
  | jointStep
  /-- Шаг дообучения головы на замороженном стволе
  (маршрут headStep через адаптивный мажорант, как TRAIN). -/
  | headFinetune
deriving Inhabited

/-- Карта маршрутов конструкции от фаз ствола к
владельцам-гейтам. Оба маршрута принадлежат гейту головы: совместный
шаг ЕСТЬ сертифицированный безопасный шаг головы плюс измеренное
повреждение от смещения ствола (аддитивная мажоранта), а дообучение
головы — обычный шаг головы. Карта — МЕТКА: теорема цикла ниже
потребляет только интерфейс `CertStep`. -/
def trunkPhaseRoute : TrunkTrainPhase → CTCRound
  | .jointStep => .headStep
  | .headFinetune => .headStep

/-- Канонический порядок фаз цикла обучения ствола: совместный
шаг, затем дообучение головы на горизонте T = 2 (след бенча
реализует каждую фазу зафиксированными шагами измеренного спуска;
удержания — честные пустые действия). -/
def trunkPhaseList : List TrunkTrainPhase := [.jointStep, .headFinetune]

def trunkPipelinePhases : Fin 2 → TrunkTrainPhase :=
  fun i => trunkPhaseList.getD i.val default

/-! ## Теорема композиционной корректности -/

variable {S TaskId : Type}

/-- **trunk_cycle_sound**: двухраундовый цикл certify-then-commit,
раунды которого следуют каноническому порядку фаз обучения ствола
(каждый раунд принадлежит маршрутизированному гейту), наследует полную
  сквозную гарантию на горизонте цикла ствола: цель телескопируется
по зафиксированным спускам, с вероятностью ≥ 1 −
δtotal ни один коммит не ложен, риск holdout растёт не более чем на ε,
бюджетный ledger сходится, бюджет остаётся неотрицательным, нижние
границы соблюдены — И оба раунда принадлежат гейту head, маршруту,
которым совместный шаг и дообучение разряжают
свои сертифицированные спуски. Всё содержание — цитируемая специализация
`certify_then_commit_sound`; НОВО только клей
двух фаз (маршрутизация `hkind`). -/
theorem trunk_cycle_sound {M : SystemMetrics S TaskId}
    {obl : StepObligations TaskId}
    (cyc : CertifyThenCommitCycle M obl 2)
    (hkind : ∀ i : Fin 2,
      cyc.kind i = trunkPhaseRoute (trunkPipelinePhases i))
    {Ω : Type} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (falseCommit : Fin 2 → Ω → Prop) (δ : Fin 2 → ℝ)
    (hFalse : ∀ i : Fin 2, μ.real {ω | falseCommit i ω} ≤ δ i)
    {δtotal : ℝ} (hsumd : ∑ i : Fin 2, δ i ≤ δtotal)
    {ε : ℝ} (hε : ∑ i : Fin 2, cyc.e i ≤ ε) :
    -- (b) objective telescope against the committed drops
    M.objective (cyc.t 2) ≤ M.objective (cyc.t 0)
      - ∑ i : Fin 2, cyc.dropV i
    -- (c) with high probability no commit is false
    ∧ μ.real {ω | ∃ i : Fin 2,
        cyc.commit i = true ∧ falseCommit i ω} ≤ δtotal
    -- (d) holdout risk grows by at most ε
    ∧ M.risk (cyc.t 2) ≤ M.risk (cyc.t 0) + ε
    -- (e) budget balance + nonnegativity + floors
    ∧ M.budget (cyc.t 2) + ∑ i : Fin 2, cyc.spendV i
        = M.budget (cyc.t 0)
    ∧ 0 ≤ M.budget (cyc.t 2) ∧ FloorsKept M obl (cyc.t 2)
    -- (f) both rounds are owned by the head gate
    ∧ ∀ i : Fin 2, cyc.kind i = CTCRound.headStep := by
  obtain ⟨hb, hc, hd, he, hnn, hfl⟩ :=
    certify_then_commit_sound cyc falseCommit δ hFalse hsumd hε
  refine ⟨hb, hc, hd, he, hnn, hfl, ?_⟩
  intro i
  rw [hkind i]
  cases h : trunkPipelinePhases i <;> rfl

/-! ## Мост свидетеля (checkTrajectory → позитивность drop) -/

/-- **trunk_traj_drop_pos**: если исполняемый списочный чекер
принимает свидетеля траектории обучения ствола (бенч выдаёт
ОДИН след `CertStepData` на совместный цикл), то КАЖДЫЙ шаг
следа имеет положительный заявленный drop — машинно-проверенная
причина, почему несертифицированный шаг ствола (раздутый или
неположительный drop) никогда не может проехать по траектории ствола.
Это мост от `checkTrajectory` к позитивности на раунд, которую
потребляет реестр; тот же паттерн, что `full_traj_drop_pos`. -/
theorem trunk_traj_drop_pos (start : ℚ)
    (ds : List Hagi.Runtime.CertStepData)
    (h : Hagi.Runtime.checkTrajectory start ds = true)
    (j : ℕ) (hj : j < ds.length) :
    0 < (ds.getD j default).drop :=
  (Hagi.Runtime.checkStep_spec
    (Hagi.Runtime.checkStep_of_checkTrajectory start ds h j hj)).1

end Hagi.Theory.TrunkTrain

