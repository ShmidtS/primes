import Mathlib.Tactic
import Hagi.Contracts.VilleMonitor
import Hagi.State.CanonicalTrainState
import Hagi.Cert.EvalBinding
import Hagi.Probability.Concentration

/-!
# MacroStatCert — статистически обоснованный сертификат макроцикла (TT-CAT)

Сертификат макроцикла двухуровневой схемы обучения TT-CAT:
каждые `K` микрошагов контроллер строит оценку качества `ΔQ̂_K`
с типизированным радиусом доверия и принимает ОДНО из трёх решений:
`commit` (LCB `ΔQ̂_K − r_conf` выше порога), `hold` (зона
статистической неопределённости — состояние не меняется), `rollback`
(UCB подтверждает деградацию ИЛИ нарушен жёсткий предел —
восстановить последний зафиксированный чекпоинт).

Композиция, без новой вероятности:

* посылку anytime-обоснованности несёт `Hagi.Contracts.VilleMonitor.EProcMonitor`
 — решение использует α монитора и предикат срабатывания;
* `commit_sound` — прямой спуск из
  `Hagi.Contracts.VilleMonitor.monitor_ville_valid` (двигатель
  Ville) по форме посылки вложения `gate_anytime_valid`:
  событие ложного commit вложено в пересечение e-процессом порога;
* `rollback_sound` / `hold_safe` работают на механизмах
  `Hagi.State.applyStep` / `hold_rollback_total` (откат полного
  состояния, частичный откат невыразим);
* `r_conf` имеет тип `Hagi.Cert.ConfidenceRadius` — радиус никогда
  молча не смешивается с уровнем риска.

Честные пределы («простого Фридмана на переиспользованных данных недостаточно»):

1. **Связыватель свежести/независимости данных (форма посылки)**:
   факторы e-процесса должны иметь условное среднее ≤ 1 на данных,
   которые макроцикл НЕ выбирал адаптивно (свежие выборки после
   разделения). Демо ниже конкретизирует именно этот путь. НИКАКИХ
   оценок для адаптивно переиспользованных данных не заявляется.
2. **Связыватель обоснованности e-процесса (форма посылки)**: посылки
   супермартингала `hL`/`hLnn`/`hL0` теоремы `commit_sound` — их
   снимает потребитель.
3. **Путь адаптивных данных**: конкретизирован в `Hagi.Training.AdaptiveAnytime`
   через сшитые мастера (`stitching_eprocess_anytime`,
   `stitching_countable_ville`) монитора `EProcMonitor` при условной
   обоснованности по раундам. -/

set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory
open Hagi.Contracts.VilleMonitor Hagi.Cert Hagi.State

namespace Hagi.Training

/-! ## Решение с тремя исходами -/

/-- Решение макроцикла (TT-CAT): зафиксировать новое состояние,
удержать (состояние не меняется) или откатиться к последнему чекпоинту. -/
inductive MacroDecision where
  /-- LCB выше порога — зафиксировать новое состояние. -/
  | commit : MacroDecision
  /-- Статистически неопределённо — удержать текущее состояние. -/
  | hold : MacroDecision
  /-- Деградация подтверждена (UCB) или нарушен жёсткий предел — откат. -/
  | rollback : MacroDecision

/-- Чистая функция решения с тремя исходами: по оценке качества
`dQ` (= `ΔQ̂_K`), радиусу доверия `r`, порогу commit `threshold`
и флагу нарушения жёсткого предела `breach`:
`breach` доминирует (rollback); затем `commit` ровно если LCB
`dQ − r.val` строго выше `threshold`; затем `rollback` ровно если
UCB `dQ + r.val` строго ниже `-threshold` (деградация подтверждена);
иначе `hold` (зона неопределённости).

Разрешимость — `Real.decidableLT` (решение — спецификация,
а не вычислимый рантайм — поэтому `noncomputable`). -/
noncomputable def macroDecide (dQ : ℝ) (r : ConfidenceRadius) (threshold : ℝ)
    (breach : Bool) : MacroDecision :=
  if breach then MacroDecision.rollback
  else if threshold < dQ - r.val then MacroDecision.commit
  else if dQ + r.val < -threshold then MacroDecision.rollback
  else MacroDecision.hold

/-- Исчерпывающий разбор, случай commit: без нарушения жёсткого предела
решение — `commit` ТОЧНО тогда, когда LCB `dQ − r` выше
порога. -/
@[simp] theorem macroDecide_eq_commit_iff (dQ : ℝ) (r : ConfidenceRadius)
    (threshold : ℝ) (breach : Bool) :
    macroDecide dQ r threshold breach = MacroDecision.commit ↔
      ¬breach ∧ threshold < dQ - r.val := by
  cases breach with
  | false =>
      unfold macroDecide
      rw [ite_eq_right (by simp)]
      split
      · next h1 => simp [h1]
      · next h1 =>
        split
        · next h2 => simp [h1, h2]
        · next h2 => simp [h1, h2]
  | true => simp [macroDecide]

/-- Исчерпывающий разбор, случай hold: решение — `hold` ТОЧНО в
зоне статистической неопределённости — нет нарушения, LCB не выше
порога, UCB не ниже `-threshold`. -/
@[simp] theorem macroDecide_eq_hold_iff (dQ : ℝ) (r : ConfidenceRadius)
    (threshold : ℝ) (breach : Bool) :
    macroDecide dQ r threshold breach = MacroDecision.hold ↔
      ¬breach ∧ ¬(threshold < dQ - r.val) ∧ ¬(dQ + r.val < -threshold) := by
  cases breach with
  | false =>
      unfold macroDecide
      rw [ite_eq_right (by simp)]
      split
      · next h1 => simp [h1]
      · next h1 =>
        split
        · next h2 => simp [h1, h2]
        · next h2 => simp [h1, h2]
  | true => simp [macroDecide]

/-- Исчерпывающий разбор, случай rollback: решение — `rollback`
ТОЧНО когда нарушен жёсткий предел ИЛИ UCB подтверждает
деградацию. -/
@[simp] theorem macroDecide_eq_rollback_iff (dQ : ℝ) (r : ConfidenceRadius)
    (threshold : ℝ) (breach : Bool) :
    macroDecide dQ r threshold breach = MacroDecision.rollback ↔
      breach ∨ (¬breach ∧ ¬(threshold < dQ - r.val)
        ∧ dQ + r.val < -threshold) := by
  cases breach with
  | false =>
      unfold macroDecide
      rw [ite_eq_right (by simp)]
      split
      · next h1 => simp [h1]
      · next h1 =>
        split
        · next h2 => simp [h1, h2]
        · next h2 => simp [h1, h2]
  | true => simp [macroDecide]

/-! ## Сертификат макроцикла -/

/-- Макростатистический сертификат (правило четырёх сертификатов):
версионированный переход состояния `sBefore → sAfter` (связыватель
`S_t → S_{t+1}`, общий для всех четырёх), последний
зафиксированный чекпоинт `sCheckpoint` (цель отката), оценка
качества `deltaQ` (`ΔQ̂_K`), ТИПИЗИРОВАННЫЙ радиус доверия `r_conf`
(— радиус, а не уровень риска), порог commit `threshold`,
флаг нарушения жёсткого предела `breach`, носитель посылки
anytime-обоснованности `mon` (`EProcMonitor`) и `decision` —
`decide_ok` закрепляет его как ровно вывод `macroDecide` (нет свободных решений). -/
structure MacroStatCert (S : Type*) (objective : S → ℝ) where
  /-- Состояние ДО этого макроцикла (S_t). -/
  sBefore : S
  /-- Состояние ПОСЛЕ этого макроцикла (S_{t+1}). -/
  sAfter : S
  /-- Последний зафиксированный чекпоинт — цель отката. -/
  sCheckpoint : S
  /-- Оценка качества ΔQ̂_K на окне макроцикла. -/
  deltaQ : ℝ
  /-- Типизированный радиус доверия r_conf. -/
  r_conf : ConfidenceRadius
  /-- Порог commit. -/
  threshold : ℝ
  /-- Флаг нарушения жёсткого предела. -/
  breach : Bool
  /-- Носитель посылки anytime-обоснованности (монитор). -/
  mon : EProcMonitor
  /-- Фактически принятое решение. -/
  decision : MacroDecision
  /-- Решение — ровно вывод `macroDecide`, без расхождения. -/
  decide_ok :
    decision = macroDecide deltaQ r_conf threshold breach

/-- Исполнить решение сертификата над предсостоянием через семантику
 шага полного состояния: `commit` устанавливает `sAfter`,
`hold` сохраняет `sBefore` (полный откат), `rollback` восстанавливает
последний зафиксированный чекпоинт `sCheckpoint`. -/
def applyDecision {S : Type*} {objective : S → ℝ}
    (cert : MacroStatCert S objective) : S :=
  match cert.decision with
  | MacroDecision.commit => applyStep cert.sBefore (Outcome.progress cert.sAfter)
  | MacroDecision.hold => applyStep cert.sBefore Outcome.hold
  | MacroDecision.rollback =>
      applyStep cert.sBefore (Outcome.progress cert.sCheckpoint)

/-! ## Обоснованность решения -/

/-- **hold_safe**: решение Hold НИЧЕГО не меняет — `applyDecision`
возвращает предсостояние в точности, по инварианту полного отката
`Hagi.State.hold_rollback_total` (частичное изменение состояния
невыразимо). -/
theorem hold_safe {S : Type*} {objective : S → ℝ}
    (cert : MacroStatCert S objective)
    (h : cert.decision = MacroDecision.hold) :
    applyDecision cert = cert.sBefore := by
  simp only [applyDecision, h]
  exact hold_rollback_total cert.sBefore

/-- **rollback_sound**: решение Rollback восстанавливает ПОСЛЕДНИЙ
ЗАФИКСИРОВАННЫЙ ЧЕКПОИНТ — восстановление полного состояния через
семантику `applyStep` (весь носитель, включая веса и буферы
оптимизатора, заменяется состоянием чекпоинта; частичный
откат невыразим). -/
theorem rollback_sound {S : Type*} {objective : S → ℝ}
    (cert : MacroStatCert S objective)
    (h : cert.decision = MacroDecision.rollback) :
    applyDecision cert = cert.sCheckpoint := by
  simp only [applyDecision, h]
  rfl

/-- **commit_sound (anytime-обоснованный, форма вложения)**: при
посылках e-процесса — траектория `L`, подаваемая в монитор, есть
неотрицательный супермартингал с `μ[L 0] ≤ 1` (обоснованность
e-процесса в форме посылки; на АДАПТИВНО переиспользованных данных эта
посылка НЕ выводима — см. пределы модуля) — и двух посылках политики:
`hembed` (форма вложения `gate_anytime_valid`): если
зафиксированный выигрыш ЛОЖЕН (`¬goodGain`), e-процесс к горизонту `n`
пересёк порог `mon.α⁻¹` — e-процесс ОБНАРУЖИВАЕТ ложный commit;
commit;
`hguard`: сработавший к горизонту `n` монитор никогда не выдавал
решение `commit` —
тогда вероятность ЛОЖНОГО COMMIT не превосходит `α`, то есть
`μ.real {ω | committed ∧ ¬goodGain ω} ≤ mon.α`. Доказательство: прямой спуск
из `Hagi.Contracts.VilleMonitor.monitor_ville_valid` (двигатель
Ville) по монотонности меры. -/
theorem commit_sound {S : Type*} {objective : S → ℝ}
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ m0}
    (cert : MacroStatCert S objective)
    {L : ℕ → Ω → ℝ} (hL : Supermartingale L 𝒢 μ) (hLnn : 0 ≤ L)
    (hL0 : μ[L 0] ≤ 1) (n : ℕ) {goodGain : Ω → Prop}
    (hembed : ∀ ω, ¬ goodGain ω →
      ∃ t ∈ Finset.range (n + 1), cert.mon.α⁻¹ ≤ L t ω)
    (hguard : ∀ ω, cert.decision = MacroDecision.commit →
      ¬ ∃ t ∈ Finset.range (n + 1), cert.mon.α⁻¹ ≤ L t ω) :
    μ.real {ω | cert.decision = MacroDecision.commit ∧ ¬ goodGain ω}
      ≤ cert.mon.α := by
  -- the radius now flows through the unified premise record
  -- (`ConcVilleChannel`) instead of the raw monitor form.
  have hmain := Hagi.Contracts.VilleMonitor.concVilleAnytime
    (C := ⟨cert.mon.α, cert.mon.α_pos, 𝒢, L, hL, hLnn, hL0⟩) n

  refine le_trans ?_ hmain
  refine measureReal_mono ?_ (by finiteness)
  rintro ω ⟨hcom, hbad⟩
  exact absurd (hembed ω hbad) (hguard ω hcom)

/-! ## Демо: конкретизация на свежих выборках после разделения -/

/-- Монитор над СВЕЖИМ (после разделения) батчем факторов (первая
конкретизация критерия приёмки): уровень `α`, e-значение — ровно
произведение списка факторов. ВАЛИДНОСТЬ ФАКТОРОВ (у каждого
условное среднее ≤ 1 на данных после разделения) — ФОРМА ПОСЫЛКИ;
здесь не заявляется оценка для адаптивно переиспользованных данных. -/
def freshBatchMonitor (α : ℝ) (hα : 0 < α) (facs : List ℝ) :
    EProcMonitor where
  α := α
  α_pos := hα
  M := facs.foldr (· * ·) 1
  updates := facs
  hM := rfl

/-- Якорный сертификат commit (S := ℝ, objective := id): оценка
`ΔQ̂_K = 1`, радиус `1/4`, порог `1/2`, без нарушения — LCB
`1 − 1/4 = 3/4 > 1/2`: чистая функция решения говорит COMMIT. -/
theorem macroDecide_anchor_commit :
    macroDecide 1 ⟨1 / 4, by norm_num⟩ (1 / 2) false
      = MacroDecision.commit := by
  simp only [macroDecide, Bool.false_eq_true, ite_false]
  norm_num

/-- Якорный сертификат hold: оценка `ΔQ̂_K = 0`, радиус `1/2`,
порог `1` — LCB `−1/2 ≤ 1` и UCB `1/2 > −1`: зона статистической
неопределённости, решение HOLD. -/
theorem macroDecide_anchor_hold :
    macroDecide 0 ⟨1 / 2, by norm_num⟩ 1 false = MacroDecision.hold := by
  simp only [macroDecide, Bool.false_eq_true, ite_false]
  norm_num

/-- Якорный сертификат rollback: оценка `ΔQ̂_K = −2`, радиус
`1/2`, порог `1/2` — UCB `−3/2 < −1/2` подтверждает деградацию (нарушение
не нужно; одного флага нарушения тоже достаточно для отката). -/
theorem macroDecide_anchor_rollback :
    macroDecide (-2) ⟨1 / 2, by norm_num⟩ (1 / 2) false
      = MacroDecision.rollback := by
  simp only [macroDecide, Bool.false_eq_true, ite_false]
  norm_num

/-- Якорь жёсткого предела: нарушенный жёсткий предел влечёт откат
независимо от оценки. -/
theorem macroDecide_anchor_breach :
    macroDecide 1 ⟨1 / 4, by norm_num⟩ (1 / 2) true
      = MacroDecision.rollback := by
  simp only [macroDecide]
  rfl

/-- Полный якорный сертификат (S := ℝ, objective := id) с решением
COMMIT над монитором свежего батча при `α = 1/4` и
факторах `[2, 2]` (якорный срабатывающий батч). -/
noncomputable def macroCertAnchor : MacroStatCert ℝ id where
  sBefore := 0
  sAfter := 1
  sCheckpoint := 0
  deltaQ := 1
  r_conf := ⟨1 / 4, by norm_num⟩
  threshold := 1 / 2
  breach := false
  mon := freshBatchMonitor (1 / 4) (by norm_num) [2, 2]
  decision := MacroDecision.commit
  decide_ok := by
    simp only [macroDecide]
    norm_num

/-- Исполненное решение якорного сертификата устанавливает новое
состояние (`sAfter = 1`). -/
theorem applyDecision_anchor_commit :
    applyDecision macroCertAnchor = 1 := rfl

/-- Монитор якорного сертификата — ровно срабатывающий
якорный батч: факторы `[2, 2]` при `α = 1/4` доводят e-значение до `4`,
и монитор СРАБАТЫВАЕТ (ложный commit при этом мониторе ловится
теоремой `commit_sound` на уровне `α = 1/4`). -/
theorem freshBatchMonitor_anchor_fires :
    monitorFires (freshBatchMonitor (1 / 4) (by norm_num) [2, 2]) := by
  simp only [monitorFires, freshBatchMonitor]
  norm_num

end Hagi.Training
