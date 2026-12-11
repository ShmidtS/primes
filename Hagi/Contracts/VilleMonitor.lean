/-
Copyright (c) 2026 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE file.
Authors: HAGI_v2 formalization team
-/
import Mathlib.Tactic
import Hagi.Unified.StitchingEProcess
import Hagi.Unified.CountableStitching
import Hagi.System.CanaryRamp
import Hagi.Probability.Concentration
set_option linter.style.header false

/-!
# Мост монитора Ville

Переиспользуемый интерфейс МОНИТОРА, соединяющий существующие механизмы
Ville / e-процесса с наблюдателем вреда/выигрыша во времени выполнения, на который
в форме посылок ссылаются канареечный запуск (`Hagi.System.canaryVilleMonitorHold`)
и ledger аудита (события вреда через посылку вложения).
ТОНКИЙ, только композиция: единственное новое — слой адаптера,
отождествляющий порог монитора `1/α` с порогом Ville `δ⁻¹`
при `δ := α`; каждое утверждение о вероятности ниже — ПРЯМАЯ
конкретизация цитируемой
теоремы-носителя.

* `EProcMonitor` — состояние монитора: уровень значимости `α`
  (`α_pos`), текущее e-значение `M`, журнал обновлений `updates` и
  инвариант `hM : M = updates.foldr (· * ·) 1` (e-значение — ровно
  произведение применённых факторов).
* `monitorUpdate` — умножить e-значение на фактор приращения и
  поместить его в журнал (инвариант сохраняется; один `mul_comm`).
* `monitorFires` — предикат срабатывания `α⁻¹ ≤ M` (форма Ville
  `M_t ≥ 1/α`).
* `monitor_ville_valid` — оценка срабатывания при нулевой гипотезе:
  для неотрицательной супермартингальной траектории с `μ[L 0] ≤ 1`
  `μ.real {∃ t ≤ n, α⁻¹ ≤ L t} ≤ α` сразу для каждого горизонта `n`.
  Прямая конкретизация
  `Hagi.Unified.ville_anytime_false_alarm` при `δ := α`.
* `monitor_ville_valid_stitched` — та же оценка для конечного
  сшитого мастера `Hagi.Unified.stitchedMaster` (точная
  ссылка на `Hagi.Unified.stitching_eprocess_anytime`).
* `monitor_ville_valid_countable` — та же оценка для счётного
  tsum-мастера `Hagi.Unified.stitchedMasterCountable`
  (точная ссылка на `Hagi.Unified.stitching_countable_ville`).
* `canary_monitor_fires` — адаптер (одна строка): при
  `thresh = α⁻¹` канареечный контракт в форме посылки
  `Hagi.System.canaryVilleMonitorHold` — ЭТО импликация
  «срабатывание монитора ⇒ сертифицированный HOLD» (дефинициональное
  развёртывание). Поставка свидетелей удержания — форма посылки.
* `audit_monitor_fires` — адаптер: если каждое событие вреда
  `F t` вложено в пересечение порога монитором (`F t ω → α⁻¹ ≤ L t ω`,
  точная форма посылки вложения из
  `Hagi.Contracts.GatePipeline.gate_anytime_valid`), то `μ.real {∃ t ≤ n, F t} ≤ α`.
* `monitorAnchor` / `monitorAnchorQuiet` / `monitor_anchor_fires` /
  `monitor_anchor_quiet` / `monitor_anchor_traj` — числовые якоря:
  факторы `2, 2` при `α = 1/4` срабатывают ровно на пересечении
  (`4 ≥ 4`); одиночный фактор `2` остаётся тихим (`2 < 4`);
  траектория `2^t` впервые пересекает `(1/4)⁻¹` при `t = 2`.

Честная область действия: anytime-обоснованность приходит ЦЕЛИКОМ из
цитируемых носителей (сшивание, двигатель Ville под ними, форма
 вложения) — ни новой концентрации, ни нового замыкания супермартингалов,
ни построения e-процессов по экспертам. То, что приращение — ВАЛИДНЫЙ
фактор e-процесса, имеет форму посылки и несётся посылкой
супермартингала теорем обоснованности. Runtime-интерфейс —
детерминированная бухгалтерия; утверждения о вероятности живут на
индексированной по Ω траектории, которую подают в монитор.
-/

open Finset MeasureTheory ProbabilityTheory

namespace Hagi.Contracts.VilleMonitor

/-! ## Состояние монитора -/

/-- Состояние монитора e-процесса во времени выполнения: уровень значимости `α`
(порог `α⁻¹ = 1/α`), текущее e-значение `M` (в использовании
неотрицательно; оценку несёт посылка нулевой гипотезы) и журнал
обновлений — применённые мультипликативные факторы e-процесса,
причём `M` — ровно их произведение (`hM`). -/
structure EProcMonitor where
  /-- Уровень значимости α — бюджет ложной тревоги (Ville δ). -/
  α : ℝ
  /-- Уровень положителен (Ville `0 < δ`). -/
  α_pos : 0 < α
  /-- Текущее e-значение M (произведение применённых факторов). -/
  M : ℝ
  /-- Журнал обновлений: мультипликативные факторы приращения, самые
  недавние первыми. -/
  updates : List ℝ
  /-- E-значение — ровно произведение журнала обновлений. -/
  hM : M = updates.foldr (· * ·) 1

/-- Одно обновление монитора: умножить e-значение на фактор
приращения `fac` и поместить его в журнал обновлений. Форма ПОСЫЛКИ:
то, что `fac` — валидный фактор e-процесса (неотрицателен, условное
среднее ≤ 1 при нулевой гипотезе), здесь НЕ проверяется — это ровно
то, что несёт посылка супермартингала теоремы `monitor_ville_valid`. -/
def monitorUpdate (mon : EProcMonitor) (fac : ℝ) : EProcMonitor where
  α := mon.α
  α_pos := mon.α_pos
  M := mon.M * fac
  updates := fac :: mon.updates
  hM := by
    rw [List.foldr_cons, ← mon.hM]
    exact mul_comm mon.M fac

/-- Монитор срабатывает: e-значение достигло порога Ville
`1/α` (форма `M_t ≥ 1/α`). -/
def monitorFires (mon : EProcMonitor) : Prop := mon.α⁻¹ ≤ mon.M

/-! ## Оценка срабатывания Ville (прямые конкретизации носителей) -/

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ m0}

/-- **Оценка срабатывания монитора (Ville, одиночный носитель)**: при
нулевой гипотезе — подаваемая траектория `L` есть неотрицательный
супермартингал с `μ[L 0] ≤ 1` (e-процесс в форме посылки) — монитор
срабатывает к горизонту `n` с вероятностью не более `α`, сразу
для КАЖДОГО горизонта `n`. Прямая конкретизация
`Hagi.Unified.ville_anytime_false_alarm` при `δ := α`;
содержимое адаптера — ровно это отождествление. -/
theorem monitor_ville_valid (mon : EProcMonitor)
    {L : ℕ → Ω → ℝ} (hL : Supermartingale L 𝒢 μ) (hLnn : 0 ≤ L)
    (hL0 : μ[L 0] ≤ 1) (n : ℕ) :
    μ.real {ω | ∃ t ∈ Finset.range (n + 1), mon.α⁻¹ ≤ L t ω} ≤ mon.α :=
  Hagi.Unified.ville_anytime_false_alarm hL hLnn hL0 n mon.α_pos

/-- Конкретизация: монитор над конечным сшитым мастером
`Hagi.Unified.stitchedMaster w E` (неотрицательные веса с суммой ≤ 1
по неотрицательным супермартингальным экспертам с единичным бюджетом)
срабатывает с вероятностью ≤ α сразу для каждого горизонта. Прямое
применение `Hagi.Unified.stitching_eprocess_anytime` при
`δ := α`. -/
theorem monitor_ville_valid_stitched (mon : EProcMonitor)
    {k : Type} [Fintype k] [DecidableEq k] [Nonempty k]
    (w : k → ℝ) (hw : ∀ i, 0 ≤ w i) (hwsum : ∑ i, w i ≤ 1)
    (E : k → ℕ → Ω → ℝ) (hE : ∀ i, Supermartingale (E i) 𝒢 μ)
    (hEnn : ∀ i, 0 ≤ E i) (hE0 : ∀ i, μ[E i 0] ≤ 1) (n : ℕ) :
    μ.real {ω | ∃ t ∈ Finset.range (n + 1),
      mon.α⁻¹ ≤ Hagi.Unified.stitchedMaster w E t ω} ≤ mon.α :=
  Hagi.Unified.stitching_eprocess_anytime w hw hwsum E hE hEnn hE0
    mon.α_pos n

/-- Конкретизация: монитор над счётным tsum-мастером
`Hagi.Unified.stitchedMasterCountable w E` (суммируемые
неотрицательные веса с tsum ≤ 1) срабатывает с вероятностью ≤ α,
сразу для каждого горизонта. Прямое применение
`Hagi.Unified.stitching_countable_ville` при `δ := α`. -/
theorem monitor_ville_valid_countable (mon : EProcMonitor)
    (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (hwsumm : Summable w)
    (hwsum : ∑' k, w k ≤ 1)
    (E : ℕ → ℕ → Ω → ℝ) (hE : ∀ k, Supermartingale (E k) 𝒢 μ)
    (hEnn : ∀ k t ω, 0 ≤ E k t ω) (hE0 : ∀ k, μ[E k 0] ≤ 1)
    (hsum : ∀ t ω, Summable fun k => w k * E k t ω) (n : ℕ) :
    μ.real {ω | ∃ t ∈ Finset.range (n + 1),
      mon.α⁻¹ ≤ Hagi.Unified.stitchedMasterCountable w E t ω}
      ≤ mon.α :=
  Hagi.Unified.stitching_countable_ville w E hw hwsumm hwsum hE hEnn hE0
    hsum mon.α_pos n

/-! ## Мосты к потребителям (по одной строке) -/

/-- **Канареечный адаптер**: при пороге `thresh = α⁻¹` канареечный
контракт монитора в форме посылки `Hagi.System.canaryVilleMonitorHold` —
РОВНО импликация «срабатывание монитора ⇒ сертифицированный HOLD» —
дефинициональное развёртывание, ничего нового. Мост снимает
отождествление порога; поставка свидетелей
удержания `steps` — форма посылки. -/
theorem canary_monitor_fires {S TaskId : Type*}
    (M : Hagi.Cert.SystemMetrics S TaskId)
    (obl : Hagi.Cert.StepObligations TaskId)
    (t : ℕ → S) (eProc : ℕ → ℝ) (mon : EProcMonitor)
    (steps : ∀ j, Hagi.Cert.TransitionStep M obl (t j) (t (j + 1))) :
    Hagi.System.canaryVilleMonitorHold M obl t eProc mon.α⁻¹ steps ↔
      ∀ j, mon.α⁻¹ ≤ eProc j →
        ∃ h : Hagi.Cert.HoldStep M obl (t j) (t (j + 1)),
          steps j = Hagi.Cert.TransitionStep.hold h :=
  Iff.rfl

/-- **Аудиторский адаптер**: если каждое событие вреда `F t` (тревога
наблюдателя вреда во времени выполнения) вложено в пересечение порога монитором
в момент `t` — точная форма посылки вложения `hF` из
`Hagi.Contracts.GatePipeline.gate_anytime_valid`, — то вероятность того,
что ХОТЯ БЫ ОДНО событие вреда сработает к горизонту `n`, не превосходит α.
Доказательство: `monitor_ville_valid` + монотонность, та же схема
доказательства, что у `gate_anytime_valid`. Форма посылок там, где
оригиналы — посылки: вложение `hF` и посылки e-процесса снимает
потребитель. -/
theorem audit_monitor_fires (mon : EProcMonitor)
    {L : ℕ → Ω → ℝ} (hL : Supermartingale L 𝒢 μ) (hLnn : 0 ≤ L)
    (hL0 : μ[L 0] ≤ 1) (n : ℕ) (F : ℕ → Ω → Prop)
    (hF : ∀ t ∈ Finset.range (n + 1), ∀ ω, F t ω → mon.α⁻¹ ≤ L t ω) :
    μ.real {ω | ∃ t ∈ Finset.range (n + 1), F t ω} ≤ mon.α := by
  have hmain := monitor_ville_valid mon hL hLnn hL0 n
  refine le_trans ?_ hmain
  refine measureReal_mono ?_ (by finiteness)
  rintro ω ⟨t, ht, hFt⟩
  exact ⟨t, ht, hF t ht ω hFt⟩

/-! ## Числовые якоря -/

/-- Якорный монитор: уровень `α = 1/4` (порог `1/α = 4`),
e-значение 4 с журналом обновлений `[2, 2]` (два удваивающих фактора) —
сработал ровно на пересечении. -/
noncomputable def monitorAnchor : EProcMonitor where
  α := 1 / 4
  α_pos := by norm_num
  M := 4
  updates := [2, 2]
  hM := by norm_num

/-- Тихий якорь: уровень `α = 1/4`, e-значение 2 с журналом обновлений
`[2]` (один удваивающий фактор) — НЕ сработал. -/
noncomputable def monitorAnchorQuiet : EProcMonitor where
  α := 1 / 4
  α_pos := by norm_num
  M := 2
  updates := [2]
  hM := by norm_num

/-- Якорь (срабатывание на пересечении): два фактора `2, 2` при
`α = 1/4` доводят e-значение до `4 = 1/α` — монитор срабатывает
РОВНО на шаге пересечения. -/
theorem monitor_anchor_fires : monitorFires monitorAnchor := by
  simp only [monitorFires, monitorAnchor]
  norm_num

/-- Якорь (тихий): одиночный фактор `2` при `α = 1/4` оставляет
e-значение на `2 < 4 = 1/α` — монитор НЕ срабатывает. -/
theorem monitor_anchor_quiet : ¬ monitorFires monitorAnchorQuiet := by
  simp only [monitorFires, monitorAnchorQuiet]
  norm_num

/-- Якорь (пересечение траектории): траектория e-процесса
`t ↦ 2 ^ t` (факторы 2 на каждом шаге) пересекает якорный порог
`(1/4)⁻¹ = 4` в первые три шага — впервые при `t = 2`. -/
theorem monitor_anchor_traj :
    ∃ t ∈ Finset.range 3, monitorAnchor.α⁻¹ ≤ (2 : ℝ) ^ t := by
  rw [show monitorAnchor.α = 1 / 4 from rfl]
  exact ⟨2, by norm_num, by norm_num⟩

/-! ## Единый канал Ville -/

/-- **Anytime-обоснованный мастер на единой записи посылок**
для `ConcVilleChannel` — уровень α, фильтрация, e-процесс с посылками
супермартингала / неотрицательности / единичного бюджета — вероятность
пересечения не превосходит α сразу для КАЖДОГО горизонта n.
Одна ссылка на двигатель Ville
(`ville_anytime_false_alarm`) против записи слоя 2
`Hagi.Probability.ConcVilleChannel`; `monitor_ville_valid` выше —
представление ТОГО ЖЕ утверждения в форме EProcMonitor. Оговорка
об адаптивных данных наследуется без изменений: посылки e-процесса —
форма посылок. -/
theorem concVilleAnytime {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (C : Hagi.Probability.ConcVilleChannel μ) (n : ℕ) :
    μ.real {ω | ∃ t ∈ Finset.range (n + 1), C.level⁻¹ ≤ C.L t ω}
      ≤ C.level :=
  Hagi.Unified.ville_anytime_false_alarm C.hsuper C.hnn C.hL0 n C.hlevel

end Hagi.Contracts.VilleMonitor
