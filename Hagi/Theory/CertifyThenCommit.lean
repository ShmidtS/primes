/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Cert.Core
import Hagi.Runtime.CertChecker
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Real

set_option relaxedAutoImplicit false

/-!
# Certify-then-commit — сквозная теорема цикла

Транзитная теорема (THROUGH-CYCLE) цикла certify-then-commit —
T раундов, каждый раунд принадлежит одному из четырёх гейтов
(HeadStep / GrowBlock / Compress / SelfEdit), каждый раунд либо
КОММИТИТ сертифицированный шаг ledger, либо УДЕРЖИВАЕТ (без смены
состояния), а anytime-останов по holdout может БЛОКИРОВАТЬ коммиты.
С вероятностью ≥ 1 − δtotal: цель телескопируется по
закоммиченным спускам, риск holdout растёт не более чем на ε,
бюджетный ledger сходится, ложных коммитов нет.

## Только координация — математика живёт в компонентах


Каждый содержательный этап — СУЩЕСТВУЮЩАЯ теорема, цитируемая здесь
как путь построения для поставки `CertStep` на раунд (только поля
интерфейса; ничего не переформулируется):

- **HeadStep** (адаптивный мажоризатор): сертифицированный спуск
  `A ^ 2 / (4 * C)` на ограниченном безопасном шаге —
  `Hagi.Theory.AdaptiveMajorizer.adaptive_descent` и его CE-реализация
  `ce_adaptive_descent`.
- **GrowBlock**: допуск с запасом LCB
  `λM·Δcost + λR·Δrisk + ε_cert ≤ drop` —
  `Hagi.Theory.BlockAdmission.block_admission_sound`
  (проверено чекером `CertStepData`); anytime-останов по holdout —
  `Hagi.Theory.AnytimeHoldoutStop.grow_stop_sound` /
  `false_stop_bound` (ложная остановка ≤ δ, Вилль) и закон блокировки
  `admitWithStop` / `stop_blocks_admission` (здесь: `stop_blocks`).
- **Compress** (MDL-отсечение): цель не растёт, стоимость кода
  строго убывает, полы волокон сохраняются —
  `Hagi.Theory.MDLPrune.mdl_prune_cycle_sound`,
  `prune_preserves_fiber_floor`.
- **SelfEdit** (строгий гейт приёма): приёмы строго увеличивают
  счёт на конечном пространстве ручек —
  `Hagi.Theory.SelfEditGate.adopt_chain_terminates`,
  `Hagi.Theory.KnobMomentum.momentum_adopt_gated` /
  `momentum_chain_terminates`.
- **Исполняемый чекер**: `Hagi.Runtime.checkStep` /
  `checkStep_sound` — данные зафиксированного раунда проверяются
  машиной (положительный спуск, реальный декремент) — этап (a).
- **Вероятностный клей (сшивка Вилля): посылки уровня ложных
  коммитов на раунд РАЗРЕШАЮТСЯ через
  `Hagi.Training.AdaptiveAnytime.adaptive_anytime_valid`
  (сшитый мастер, Σ весов ≤ 1, ≤ K·α) или
  `adaptive_anytime_budget_split` (≤ α); этап объединения здесь —
  паттерн `ttcat_complete` (`measureReal_iUnion_fintype_le`).

## Ограничения

- **Индукция смешанного hold/commit НОВА, но это чистая ledger-бухгалтерия**
  (`ctc_mixed_ledger`): linarith по `descent`, `budget_next`, `riskStep`
  и равенствам удержания. Это чистая координационная бухгалтерия,
  без новой математики компонентов.
- **`CertStep` НЕ влечёт монотонность риска** (знак `riskSpend`
  свободен): канал holdout (d) — в форме посылок: разрешения на раунд
  `e i ≥ 0` с `Σ e ≤ ε`, снимаемые через канал риска / маршруты
  остановки. ε — посылка, а не выводимая величина.
- **Посылки по мере — в ФОРМЕ ПОСЫЛОК** (конвенция репозитория):
  `μ.real {falseCommit i} ≤ δ i` — обязанность потребителя
  (пути снятия процитированы выше); `commit`/`stop` —
  ω-НЕЗАВИСИМЫЕ поля записи (конвенция).
- Этап чекера (a) проверяет заявленные показания (`checkStep`);
  полный мост от данных к ядру — `Hagi.Runtime.mkCertStep`
  (цитируется; свёртка `checkTrajectory` на уровне списка здесь
  не дублируется — циклу нужны только положительность спуска и
  связка с ledger).
- Траектория зафиксирована только на `0..T`; ядро бухгалтерии
  сформулировано для `n ≤ T` (никаких утверждений о системе после
  горизонта, никакого продолжения траектории).

Слой: Theory (7), как BlockAdmission/CertCEHoldout —
модуль должен видеть ядро Cert (2), чекер Runtime (3)
и словарь Measure (Mathlib); слой 7 видит их все.
-/

open MeasureTheory
open Hagi.Cert (SystemMetrics StepObligations FloorsKept CertStep)

namespace Hagi.Theory.CertifyThenCommit

/-! ## Виды раундов -/

/-- Четыре владельца-гейта раунда certify-then-commit: шаг головы
(адаптивный мажоризатор), допуск ростового блока,
отсечение MDL-сжатия или приём self-edit строгим гейтом.
Вид — ЯРЛЫК маршрута построения (процитирован в docstring модуля);
цикл потребляет `CertStep`. -/
inductive CTCRound where
  /-- Сертифицированный шаг головы: падение A²/4C на ограниченном безопасном шаге
  (`adaptive_descent` / `ce_adaptive_descent`). -/
  | headStep
  /-- Допуск блока роста с запасом LCB и anytime-остановом
  (`block_admission_sound` `grow_stop_sound`). -/
  | growBlock
  /-- Отсечение MDL-сжатия (`mdl_prune_cycle_sound`). -/
  | compress
  /-- Приём self-edit строгим гейтом (`adoptGate` /
 momentum). -/
  | selfEdit

/-! ## Запись цикла (только поля интерфейса) -/

variable {S TaskId : Type}

/--  ЦИКЛ certify-then-commit на T раундов: носитель ledger
(`M`/`obl`, ядро), виды раундов, траектория состояний
(раунд `i` занимает `t i → t (i + 1)`), ω-независимые решения
о коммите, сертифицированные шаги ledger при коммитах (`step` —
интерфейс, через который каждый гейт разряжается своей
процитированной теоремой компонента), закон удержания (нет коммита ⇒
нет смены состояния), anytime-останов по holdout с его законом
блокировки, каналы считывания ledger (значения drop/spend,
сцепленные с шагами; удержания платят 0) и посылки канала
(d) (разрешения `e ≥ 0` на риск holdout на раунд, полы и бюджет). -/
structure CertifyThenCommitCycle (M : SystemMetrics S TaskId)
    (obl : StepObligations TaskId) (T : ℕ) where
  /-- Какой гейт владеет раундом i (ярлык маршрута построения). -/
  kind : Fin T → CTCRound
  /-- Траектория состояний; раунд i занимает `t i → t (i + 1)`. -/
  t : ℕ → S
  /-- Решение о коммите раунда i (ω-независимое). -/
  commit : Fin T → Bool
  /-- Сертифицированная запись ledger скоммиченного раунда (интерфейс
  ядра; маршруты построения указаны в docstring модуля). -/
  step : ∀ i : Fin T, commit i = true → CertStep M obl (t i) (t (i + 1))
  /-- Удержанный раунд холостой: состояние не сдвигается. -/
  held : ∀ i : Fin T, commit i = false → t (i + 1) = t i
  /-- Флаг anytime-остановки по holdout в раунде i. -/
  stop : Fin T → Bool
  /-- Сработавший останов блокирует коммит (`admitWithStop` /
  `stop_blocks_admission`): рост можно только остановить, но никогда
  не закоммитить сквозь остановку. -/
  stop_blocks : ∀ i : Fin T, stop i = true → commit i = false
  /-- Канал падения ledger: сертифицированное падение каждого коммита
  (0 для удержаний). -/
  dropV : Fin T → ℝ
  drop_step : ∀ i : Fin T, (h : commit i = true) → dropV i = (step i h).drop
  drop_hold : ∀ i : Fin T, commit i = false → dropV i = 0
  /-- Канал траты бюджета ledger (0 для удержаний). -/
  spendV : Fin T → ℝ
  spend_step : ∀ i : Fin T, (h : commit i = true) →
    spendV i = (step i h).budgetSpend
  spend_hold : ∀ i : Fin T, commit i = false → spendV i = 0
  /-- Разрешение на риск holdout на раунд
  (канал посылки формы (d); разряжается через канал риска /
  маршруты останова). -/
  e : Fin T → ℝ
  e_nonneg : ∀ i : Fin T, 0 ≤ e i
  riskStep : ∀ i : Fin T, M.risk (t (i + 1)) ≤ M.risk (t i) + e i
  /-- Инварианты полов и бюджета в начальном состоянии. -/
  init_floors : FloorsKept M obl (t 0)
  init_budget : 0 ≤ M.budget (t 0)

/-! ## Ядро бухгалтерии -/

/--  **Бухгалтерия смешанногоledger hold/commit** (чистая бухгалтерия — linarith по `descent`,
`budget_next`, `riskStep` и равенствам удержания, БЕЗ математики
компонентов): на любой траектории горизонта N из сертифицированных
коммитов и холостых удержаний со сцепленными каналами drop/spend в
каждый момент n ≤ N цель телескопируется по закоммиченным спускам,
бюджетledger СХОДИТСЯ равенством, риск вырос не более чем на Σ
разрешений, инварианты бюджета/полов сохраняются. Сформулировано
только для `n ≤ N` — никаких утверждений за горизонтом. -/
theorem ctc_mixed_ledger {M : SystemMetrics S TaskId}
    {obl : StepObligations TaskId} (t : ℕ → S) (commit : ℕ → Bool)
    (N : ℕ)
    (step : ∀ j : ℕ, j < N → commit j = true →
      CertStep M obl (t j) (t (j + 1)))
    (held : ∀ j : ℕ, j < N → commit j = false → t (j + 1) = t j)
    (dropV spendV erisk : ℕ → ℝ)
    (hd : ∀ j (hj : j < N) (h : commit j = true),
      dropV j = (step j hj h).drop)
    (hd0 : ∀ j (_hj : j < N) (_h : commit j = false), dropV j = 0)
    (hsd : ∀ j (hj : j < N) (h : commit j = true),
      spendV j = (step j hj h).budgetSpend)
    (hsd0 : ∀ j (_hj : j < N) (_h : commit j = false), spendV j = 0)
    (henn : ∀ j : ℕ, 0 ≤ erisk j)
    (hrisk : ∀ j : ℕ, j < N → M.risk (t (j + 1)) ≤ M.risk (t j) + erisk j)
    (h0f : FloorsKept M obl (t 0)) (h0b : 0 ≤ M.budget (t 0)) :
    ∀ n ≤ N, M.objective (t n) ≤ M.objective (t 0)
        - ∑ j ∈ Finset.range n, dropV j
      ∧ M.budget (t n) + ∑ j ∈ Finset.range n, spendV j
          = M.budget (t 0)
      ∧ M.risk (t n) ≤ M.risk (t 0) + ∑ j ∈ Finset.range n, erisk j
      ∧ 0 ≤ M.budget (t n) ∧ FloorsKept M obl (t n) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨?_, ?_, ?_, h0b, h0f⟩ <;> simp
  | succ n ih =>
    intro hN
    obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ := ih (Nat.le_of_succ_le hN)
    have hnlt : n < N := Nat.lt_of_succ_le hN
    by_cases hcb : commit n = true
    · -- commit round
      set hs := step n hnlt hcb with hsd0
      have hdn : dropV n = hs.drop := hd n hnlt hcb
      have hsn : spendV n = hs.budgetSpend := hsd n hnlt hcb
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      rw [hdn, hsn]
      refine ⟨by linarith [ih1, hs.descent], ?_, by linarith [ih3, hrisk n hnlt],
        hs.budget_nonneg, hs.floorsKept⟩
      rw [hs.budget_next]
      linarith
    · -- hold round
      have hcf : commit n = false := by simpa using hcb
      have hhold : t (n + 1) = t n := held n hnlt hcf
      have hdn : dropV n = 0 := hd0 n hnlt hcf
      have hsn : spendV n = 0 := hsd0 n hnlt hcf
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      rw [hdn, hsn]
      simp only [add_zero]
      rw [hhold]
      exact ⟨ih1, ih2, by linarith [henn n], ih4, ih5⟩

/-! ## Законы координации -/

/--  **Сработавший стоп никогда не коммитит** (закон координации,
чистое следствие полей из `stop_blocks`): когда anytime-останов по
holdout срабатывает в раунде i, раунд УДЕРЖИВАЕТ — ни ростового блока,
ни записи в ledger, ни утверждения о спуске. -/
theorem stop_never_commits {M : SystemMetrics S TaskId}
    {obl : StepObligations TaskId} {T : ℕ}
    (cyc : CertifyThenCommitCycle M obl T) (i : Fin T)
    (h : cyc.stop i = true) : cyc.commit i = false :=
  cyc.stop_blocks i h

/-! ## Этап (a): чекер проверяет каждый коммит -/

/--  **Этап (a)**: каждый раунд с КОММИТОМ даёт
проверенную МАШИНОЙ запись шага: если данные показаний `data i`
раунда i проходят исполняемый чекер (`checkStep`) и заявленный
спуск совпадает с записьюledger, то закоммиченный спуск
положителен — сертифицированно-нисходящая сторона
`certify_then_commit_sound`, установленная этапом
`checkStep_sound` (мост от данных к ядру —
`Hagi.Runtime.mkCertStep`, цитируется). -/
theorem commit_drop_checked {M : SystemMetrics S TaskId}
    {obl : StepObligations TaskId} {T : ℕ}
    (cyc : CertifyThenCommitCycle M obl T)
    (data : Fin T → Hagi.Runtime.CertStepData)
    (i : Fin T) (_hcom : cyc.commit i = true)
    (hagree : ((data i).drop : ℝ) = cyc.dropV i)
    (hchk : Hagi.Runtime.checkStep (data i) = true) :
    0 < ((data i).drop : ℝ) ∧ ((data i).drop : ℝ) = cyc.dropV i :=
  ⟨(Hagi.Runtime.checkStep_sound hchk).1, hagree⟩

/-! ## Механика подъёма Fin → ℕ (чистое приведение, без содержания) -/

variable {T : ℕ}

/--  Поднимает булеву последовательность на `Fin T` до ℕ (ложь за
горизонтом). Чистая механика. -/
def liftCommit (commit : Fin T → Bool) : ℕ → Bool :=
  fun j => if h : j < T then commit ⟨j, h⟩ else false

/--  Поднимает вещественный канал на `Fin T` до ℕ (ноль за горизонтом).
Чистая механика. -/
def liftFun (f : Fin T → ℝ) : ℕ → ℝ :=
  fun j => if h : j < T then f ⟨j, h⟩ else 0

theorem liftCommit_of_lt {commit : Fin T → Bool} {j : ℕ} (hj : j < T) :
    liftCommit commit j = commit ⟨j, hj⟩ := by
  simp only [liftCommit, dite_eq_left hj]

theorem liftFun_of_lt {f : Fin T → ℝ} {j : ℕ} (hj : j < T) :
    liftFun f j = f ⟨j, hj⟩ := by
  simp only [liftFun, dite_eq_left hj]

theorem liftFun_of_ge {f : Fin T → ℝ} {j : ℕ} (hj : ¬ j < T) :
    liftFun f j = 0 := by
  simp only [liftFun, dite_eq_right hj]

theorem liftFun_nonneg {f : Fin T → ℝ} (hf : ∀ i, 0 ≤ f i) (j : ℕ) :
    0 ≤ liftFun f j := by
  by_cases hj : j < T
  · rw [liftFun_of_lt hj]; exact hf _
  · rw [liftFun_of_ge hj]

theorem liftFun_sum (f : Fin T → ℝ) :
    ∑ i : Fin T, f i = ∑ j ∈ Finset.range T, liftFun f j := by
  rw [← Fin.sum_univ_eq_sum_range (f := fun j => liftFun f j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [liftFun_of_lt i.2]

/-! ## Основная теорема -/

variable {Ω : Type}

/--  Семейство событий ложного коммита цикла:
раунд i закоммичен (`commit i = true`), а закоммиченное
утверждение ложно (`falseCommit i ω` — предикат потребителя,
в форме посылки). -/
def ctcFalseCommitSet (commit : Fin T → Bool)
    (falseCommit : Fin T → Ω → Prop) (i : Fin T) : Set Ω :=
  {ω | commit i = true ∧ falseCommit i ω}

/--  **certify_then_commit_sound — сквозная теорема
цикла**: для любого цикла certify-then-commit из T раундов при
посылках меры ложного коммита на раунд (форма посылок; маршруты
снятия ПРОЦИТИРОВАНЫ: `adaptive_anytime_valid` — сшитый мастер
Вилля с Σ весов ≤ 1 — или `adaptive_commit_bridge`; для раундов
через стоп — `false_stop_bound`), с уровнями, суммирующимися
не более чем в `δtotal`, и разрешениями holdout на раунд в сумме
не более `ε`:
- (b) цель ТЕЛЕСКОПИРУЕТСЯ: `obj (t T) ≤ obj (t 0) − Σ drops`
  по закоммиченным записямledger;
- (c) с вероятностью ≥ 1 − δtotal ни один коммит не ложен: этап
  границы объединения по T событиям ложного коммита;
- (d) риск holdout вырос не более чем на ε (канал в форме посылки);
- (e) бюджетledger СХОДИТСЯ (`budget (t T) + Σ spends =
  budget (t 0)`), бюджет остаётся неотрицательным и полы
  сохраняются в конечном состоянии. -/
theorem certify_then_commit_sound {M : SystemMetrics S TaskId}
    {obl : StepObligations TaskId} {T : ℕ}
    (cyc : CertifyThenCommitCycle M obl T)
    {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (falseCommit : Fin T → Ω → Prop) (δ : Fin T → ℝ)
    (hFalse : ∀ i : Fin T, μ.real {ω | falseCommit i ω} ≤ δ i)
    {δtotal : ℝ} (hsumd : ∑ i : Fin T, δ i ≤ δtotal)
    {ε : ℝ} (hε : ∑ i : Fin T, cyc.e i ≤ ε) :
    -- (b) objective telescope against the committed drops
    M.objective (cyc.t T) ≤ M.objective (cyc.t 0)
      - ∑ i : Fin T, cyc.dropV i
    -- (c) with high probability no commit is false
    ∧ μ.real {ω | ∃ i : Fin T,
        cyc.commit i = true ∧ falseCommit i ω} ≤ δtotal
    -- (d) holdout risk grows by at most ε
    ∧ M.risk (cyc.t T) ≤ M.risk (cyc.t 0) + ε
    -- (e) budget balance + nonnegativity + floors
    ∧ M.budget (cyc.t T) + ∑ i : Fin T, cyc.spendV i = M.budget (cyc.t 0)
    ∧ 0 ≤ M.budget (cyc.t T) ∧ FloorsKept M obl (cyc.t T) := by
  -- the lifted ℕ-indexed supply (pure plumbing)
  have hcom : ∀ j (hj : j < T) (h : liftCommit cyc.commit j = true),
      cyc.commit ⟨j, hj⟩ = true := by
    intro j hj h
    rw [liftCommit_of_lt hj] at h
    exact h
  have hcomf : ∀ j (hj : j < T) (h : liftCommit cyc.commit j = false),
      cyc.commit ⟨j, hj⟩ = false := by
    intro j hj h
    rw [liftCommit_of_lt hj] at h
    exact h
  have key := ctc_mixed_ledger (N := T) cyc.t (liftCommit cyc.commit)
    (fun j hj h => cyc.step ⟨j, hj⟩ (hcom j hj h))
    (fun j hj h => cyc.held ⟨j, hj⟩ (hcomf j hj h))
    (liftFun cyc.dropV) (liftFun cyc.spendV) (liftFun cyc.e)
    (fun j hj _h => by
      rw [liftFun_of_lt hj]
      exact cyc.drop_step ⟨j, hj⟩ (hcom j hj _h))
    (fun j hj h => by
      rw [liftFun_of_lt hj]
      exact cyc.drop_hold ⟨j, hj⟩ (hcomf j hj h))
    (fun j hj _h => by
      rw [liftFun_of_lt hj]
      exact cyc.spend_step ⟨j, hj⟩ (hcom j hj _h))
    (fun j hj h => by
      rw [liftFun_of_lt hj]
      exact cyc.spend_hold ⟨j, hj⟩ (hcomf j hj h))
    (fun j => liftFun_nonneg cyc.e_nonneg j)
    (fun j hj => by
      rw [liftFun_of_lt hj]
      exact cyc.riskStep ⟨j, hj⟩)
    cyc.init_floors cyc.init_budget T (le_refl T)
  obtain ⟨kb, kbud, krisk, knn, kfl⟩ := key
  -- (b)
  have hsd : ∑ i : Fin T, cyc.dropV i
      = ∑ j ∈ Finset.range T, liftFun cyc.dropV j := liftFun_sum cyc.dropV
  have hss : ∑ i : Fin T, cyc.spendV i
      = ∑ j ∈ Finset.range T, liftFun cyc.spendV j := liftFun_sum cyc.spendV
  have hse : ∑ i : Fin T, cyc.e i
      = ∑ j ∈ Finset.range T, liftFun cyc.e j := liftFun_sum cyc.e
  -- (c)
  have hset : {ω | ∃ i : Fin T, cyc.commit i = true ∧ falseCommit i ω}
      = ⋃ i : Fin T, ctcFalseCommitSet cyc.commit falseCommit i := by
    ext ω
    simp [ctcFalseCommitSet]
  have hper : ∀ i : Fin T,
      μ.real (ctcFalseCommitSet cyc.commit falseCommit i) ≤ δ i := by
    intro i
    refine le_trans (measureReal_mono
      (fun ω ⟨_hc, hf⟩ => hf) (by finiteness)) (hFalse i)
  refine ⟨by linarith [kb, hsd], ?_, by linarith [krisk, hse, hε],
    by rw [hss]; exact kbud, knn, kfl⟩
  rw [hset]
  calc μ.real (⋃ i : Fin T, ctcFalseCommitSet cyc.commit falseCommit i)
      ≤ ∑ i : Fin T,
          μ.real (ctcFalseCommitSet cyc.commit falseCommit i) :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ i : Fin T, δ i := Finset.sum_le_sum fun i _ => hper i
    _ ≤ δtotal := hsumd

end Hagi.Theory.CertifyThenCommit
