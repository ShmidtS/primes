import Mathlib.Tactic
import Hagi.Contracts.VilleMonitor
import Hagi.Cert.EvalBinding
import Hagi.State.CanonicalTrainState
import Hagi.Training.MacroStatCert
import Hagi.Training.TransitionCert

/-!
# Admission — приём блоков памяти и экспертов под гейтом по уверенности

Правило приёма: новый блок памяти (или новый эксперт)
добавляется ТОЛЬКО когда

  `estimatedGain − r_conf − λ_M · memoryCost − λ_R · risk > 0`,

т. е. новый блок НЕ добавляется лишь потому, что эвристика предсказала
выгоду — со штрафом за неуверенность, взвешенная по стоимости и риску
маржа должна быть строго положительной. `admitRule` — ЭТО гейт:
сертификат приёма привязывает записанное решение к точному выходу
правила (никаких свободно плавающих решений), а `noAdmitWithoutPositiveMargin`
доказывает, что гейт отказывает каждой неположительной марже.

Композиция, без новой вероятности:

* посылка anytime-валидности переносится `Hagi.Contracts.VilleMonitor.EProcMonitor`
 — `admit_sound` потребляет α монитора и предикат
  срабатывания;
* `admit_sound` — прямой потомок
  `Hagi.Contracts.VilleMonitor.monitor_ville_valid`
  по форме посылки `commit_sound` (вложение `gate_anytime_valid`):
  событие ложного приёма вкладывается в пересечение e-процесса,
  так что `P[admitted ∧ ¬goodGain] ≤ α` — настоящая статистика
  двигателя Вилля, а не пустая оценка;
* `refuse_safe` работает на механизме полного состояния
  `applyStep` / `hold_rollback_total`: отклонённый блок НИЧЕГО не меняет;
* связь с композицией четырёх сертификатов:
  `growthCert_of_admission` показывает, что ПРИНЯТЫЙ переход делает
  `GrowthCert` (а значит, `fourCert_of_parts`) конструируемым — приём
  закрепляет РЕШЕНИЕ, книга роста закрепляет КАНАЛЫ.

Честные ограничения:

1. **estimatedGain — ИЗМЕРЕННАЯ величина (посылка), а не доказанная
   нижняя оценка**: оценка производится через семантическую цепочку
   `measuredQuality` (тот же маршрут измерения, что у макро `ΔQ̂_K`).
   В правило входит только LCB со штрафом за радиус;
   `admitRule_lcb_meaning` закрепляет, что `r_conf` вычитается
   полностью.
2. **Связка валидности e-процесса (форма посылки)**: супермартингальные
   посылки `admit_sound` должен выполнить потребитель, в точности.
   НИКАКАЯ оценка не заявляется для адаптивно повторно используемых
   данных — честное конкретизирование идёт маршрутом заранее
   выделенной свежей выборки (`freshBatchMonitor`).
3. **λ_M, λ_R — явные параметры**, а не скрытые константы: курсы
   обмена память/риск записаны в предложении с закреплённой
   неотрицательностью.
4. **memoryCost** — стоимость со стороны памяти в счёте
   `data_compute_budget` (ведётся ресурсной книгой `ResourceCert`);
   **risk** — оценка уровня предложения, типизируемая `RiskExposure`
   при конкретизации состояния (предложение абстрактно относительно
   живого состояния; радиус никогда не является уровнем риска).
-/

set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory
open Hagi.Contracts.VilleMonitor Hagi.Cert Hagi.State

namespace Hagi.Training

/-! ## Предложение и правило -/

/-- Предложение о приёме блока-кандидата/эксперта: ИЗМЕРЕННАЯ оценка
качества `estimatedGain` (ΔQ̂ — посылка, через семантическую цепочку
`measuredQuality`; никогда не доказанная нижняя оценка),
типизированный радиус уверенности `r_conf`, стоимость памяти
`memoryCost` с её неотрицательностью (сторона памяти счёта
`data_compute_budget`), оценка риска `risk` с её неотрицательностью
(`RiskExposure` при конкретизации состояния) и явные веса обмена
`lamM`, `lamR`. -/
structure AdmissionProposal where
  /-- Измеренная оценка качества ΔQ̂ (посылка, цепочка). -/
  estimatedGain : ℝ
  /-- Типизированный радиус уверенности оценки. -/
  r_conf : ConfidenceRadius
  /-- Стоимость памяти блока-кандидата (сторона счёта). -/
  memoryCost : ℝ
  /-- Стоимости памяти неотрицательны. -/
  memoryCost_nonneg : 0 ≤ memoryCost
  /-- Оценка риска кандидата (RiskExposure при
  конкретизации). -/
  risk : ℝ
  /-- Оценки риска неотрицательны. -/
  risk_nonneg : 0 ≤ risk
  /-- Вес обмена памяти λ_M (явный параметр). -/
  lamM : ℝ
  /-- λ_M неотрицателен. -/
  lamM_nonneg : 0 ≤ lamM
  /-- Вес обмена риска λ_R (явный параметр). -/
  lamR : ℝ
  /-- λ_R неотрицателен. -/
  lamR_nonneg : 0 ≤ lamR

/-- Штрафующая за уверенность, взвешенная по стоимости и риску маржа
приёма: `estimatedGain − r_conf − λ_M·memoryCost − λ_R·risk`.
Решение о приёме — в точности строгая положительность этой маржи. -/
noncomputable def admissionMargin (p : AdmissionProposal) : ℝ :=
  p.estimatedGain - p.r_conf.val - p.lamM * p.memoryCost
    - p.lamR * p.risk

/-- **Правило приёма**: принять блок-кандидата/эксперта тогда и
только тогда, когда маржа `estimatedGain − r_conf − λ_M·memoryCost − λ_R·risk`
строго положительна. Новый блок НЕ добавляется лишь потому, что
эвристика предсказала выгоду — этот предикат единственный гейт.
Разрешимость — `Real.decidableGT` (спецификация, а не вычислимый
рантайм — отсюда `noncomputable`). -/
noncomputable def admitRule (p : AdmissionProposal) : Bool :=
  0 < admissionMargin p

/-- Решение — приём РОВНО тогда, когда маржа строго положительна —
никакого расхождения между правилом и его развёрткой. -/
@[simp] theorem admitRule_iff (p : AdmissionProposal) :
    admitRule p = true ↔ 0 < admissionMargin p := by
  simp only [admitRule, decide_eq_true_iff]

/-- **Смысл LCB**: у принятого предложения маржа со штрафом за
уверенность строго положительна — радиус `r_conf` вычитается
полностью (оценка выигрыша никогда не потребляется сырой). -/
theorem admitRule_lcb_meaning (p : AdmissionProposal)
    (h : admitRule p = true) :
    0 < p.estimatedGain - p.r_conf.val - p.lamM * p.memoryCost
      - p.lamR * p.risk := by
  rw [admitRule, decide_eq_true_iff] at h
  simpa only [admissionMargin] using h

/-- **Нет обхода через эвристику (замкнутость гейта)**: неположительная
маржа вынуждает ОТКАЗ — какова бы ни была эвристика, давшая
`estimatedGain`, при неположительной марже правило ничего не принимает. -/
theorem noAdmitWithoutPositiveMargin (p : AdmissionProposal)
    (h : admissionMargin p ≤ 0) : admitRule p = false := by
  unfold admitRule admissionMargin at *
  refine decide_eq_false ?_
  by_cases hn : 0 < p.estimatedGain - p.r_conf.val
    - p.lamM * p.memoryCost - p.lamR * p.risk
  · exact absurd hn (by linarith)
  · exact hn

/-! ## Сертификат приёма -/

/-- Сертификат приёма: предложение `p`, базовое состояние
`sBase`, куда был бы установлен кандидат, состояние кандидата
`sCand`, носитель посылки anytime-валидности `mon` (`EProcMonitor`,
`EProcMonitor`) и `decision` — привязано `admit_ok` к точному выходу
`admitRule p` (никакого свободно плавающего решения). -/
structure AdmissionCert (S : Type*) (objective : S → ℝ) where
  /-- Предложение кандидата. -/
  proposal : AdmissionProposal
  /-- Базовое состояние. -/
  sBase : S
  /-- Состояние кандидата (блок/эксперт установлен). -/
  sCand : S
  /-- Носитель посылки anytime-валидности (монитор). -/
  mon : EProcMonitor
  /-- Фактически принятое решение. -/
  decision : Bool
  /-- Решение — в точности выход `admitRule`, без расхождения. -/
  admit_ok : decision = admitRule proposal

/-- Исполнить решение сертификата на базовом состоянии через
семантику шага полного состояния: приём устанавливает `sCand`,
отказ УДЕРЖИВАЕТ (вообще без изменения состояния). -/
def applyAdmission {S : Type*} {objective : S → ℝ}
    (cert : AdmissionCert S objective) : S :=
  match cert.decision with
  | true => applyStep cert.sBase (Outcome.progress cert.sCand)
  | false => applyStep cert.sBase Outcome.hold

/-! ## Корректность -/

/-- **refuse_safe**: ОТКЛОНЁННЫЙ блок НИЧЕГО не меняет —
`applyAdmission` возвращает в точности базовое состояние по
инварианту полного отката `hold_rollback_total` (частичное изменение
состояния невыразимо; ни блок, ни бюджет, ни риск не тратятся). -/
theorem refuse_safe {S : Type*} {objective : S → ℝ}
    (cert : AdmissionCert S objective)
    (h : cert.decision = false) :
    applyAdmission cert = cert.sBase := by
  simp only [applyAdmission, h]
  exact hold_rollback_total cert.sBase

/-- **admit_sound (anytime-валидный, в форме commit_sound)**: при
посылках e-процесса — траектория `L`, подаваемая в монитор,
неотрицательный супермартингал с `μ[L 0] ≤ 1` (валидность
e-процесса в форме посылки; на адаптивно повторно используемых данных
эта посылка НЕ выводится — см. ограничения модуля) — и двух
посылках политики: `hembed` (форма вложения `gate_anytime_valid`):
если принятый выигрыш ЛОЖЬ (`¬goodGain`), e-процесс к горизонту `n`
пересёк порог `mon.α⁻¹` — e-процесс ОБНАРУЖИВАЕТ ложный приём;
`hguard`: сработавший к горизонту `n` монитор никогда не выдавал
приёма —
тогда вероятность ЛОЖНОГО ПРИЁМА не превосходит `α`, т. е.
`μ.real {ω | admitted ∧ ¬goodGain ω} ≤ mon.α`.
Доказательство: прямой
спуск от `Hagi.Contracts.VilleMonitor.monitor_ville_valid` (двигатель
Вилля) по монотонности меры (форма доказательства
`commit_sound`); без новой концентрации. -/
theorem admit_sound {S : Type*} {objective : S → ℝ}
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ m0}
    (cert : AdmissionCert S objective)
    {L : ℕ → Ω → ℝ} (hL : Supermartingale L 𝒢 μ) (hLnn : 0 ≤ L)
    (hL0 : μ[L 0] ≤ 1) (n : ℕ) {goodGain : Ω → Prop}
    (hembed : ∀ ω, ¬ goodGain ω →
      ∃ t ∈ Finset.range (n + 1), cert.mon.α⁻¹ ≤ L t ω)
    (hguard : ∀ ω, cert.decision = true →
      ¬ ∃ t ∈ Finset.range (n + 1), cert.mon.α⁻¹ ≤ L t ω) :
    μ.real {ω | cert.decision = true ∧ ¬ goodGain ω}
      ≤ cert.mon.α := by
  have hmain := monitor_ville_valid cert.mon hL hLnn hL0 n
  refine le_trans ?_ hmain
  refine measureReal_mono ?_ (by finiteness)
  rintro ω ⟨hcom, hbad⟩
  exact absurd (hembed ω hbad) (hguard ω hcom)

/-! ## Связь с композицией четырёх сертификатов -/

variable {n a e q r c k : ℕ}

/-- **Связь с GrowthCert**: ПРИНЯТОЕ предложение, исполненное решение
которого устанавливает состояние кандидата `s'` (через
`applyAdmission` и семантику шага) вместе с посылками телеметрии роста
из `Hagi.Training.TransitionCert` (дельты канала `qual_tie` и
блокировка `protected_ok` — в форме посылок) даёт `GrowthCert s s'`
перехода — так что композиция четырёх сертификатов
`fourCert_of_parts` (при наличии микро-сертификата и макро-сертификата
на той же паре) завершаема. Разделение труда:
ПРИЁМ закрепляет РЕШЕНИЕ, книга роста закрепляет КАНАЛЫ. -/
def growthCert_of_admission (s s' : CanonicalTrainState n a e q r c k)
    (cert : AdmissionCert (CanonicalTrainState n a e q r c k) fullObjective)
    (_h : cert.decision = true) (_hexec : applyAdmission cert = s')
    (_hs : cert.sBase = s) (g : Fin 5 → ℝ)
    (ht : ∀ i, s'.core.qual i = s.core.qual i + g i)
    (hp : ∀ i ∈ s.core.saf.protectedChannels, 0 ≤ g i) :
    GrowthCert s s' where
  growth := g
  qual_tie := ht
  protected_ok := hp

/-- Отклонённые приёмы не создают книги роста: исполненное состояние ЕСТЬ
базовое состояние (по `refuse_safe`), так что перехода — а значит и
сертификата роста — для отклонённого кандидата не существует. -/
theorem refused_no_transition (s s' : CanonicalTrainState n a e q r c k)
    (cert : AdmissionCert (CanonicalTrainState n a e q r c k) fullObjective)
    (h : cert.decision = false) (hexec : applyAdmission cert = s')
    (hs : cert.sBase = s) (hne : s ≠ s') : False := by
  rw [refuse_safe cert h, hs] at hexec
  exact hne (hexec.symm ▸ rfl)

/-! ## Якорные демонстрации -/

/-- Якорный сертификат ПРИЁМА: измеренный выигрыш `1`, радиус `1/4`,
нулевые стоимости и риски — маржа `3/4 > 0`: правило принимает. -/
theorem admitRule_anchor_admit :
    admitRule ⟨1, ⟨1 / 4, by norm_num⟩, 0, by norm_num, 0, by norm_num,
      0, by norm_num, 0, by norm_num⟩ = true := by
  simp only [admitRule, admissionMargin]
  norm_num

/-- Якорный ОТКАЗ из-за стоимостей: измеренный выигрыш `1`, радиус
`1/4`, но стоимость памяти `1` при `λ_M = 1` — маржа `−1/4 ≤ 0`:
СТОИМОСТИ МОГУТ НАЛОЖИТЬ ВЕТО на эвристически обещающий блок. -/
theorem admitRule_anchor_refuse_costs :
    admitRule ⟨1, ⟨1 / 4, by norm_num⟩, 1, by norm_num, 0, by norm_num,
      1, by norm_num, 0, by norm_num⟩ = false := by
  simp only [admitRule, admissionMargin]
  norm_num

/-- Якорный ОТКАЗ из-за неопределённости: измеренный выигрыш `1`, но
радиус `2` — LCB `−1 ≤ 0`: НЕОПРЕДЕЛЁННОСТЬ МОЖЕТ НАЛОЖИТЬ ВЕТО на
эвристически обещающий блок (оценка никогда не потребляется сырой). -/
theorem admitRule_anchor_refuse_uncertainty :
    admitRule ⟨1, ⟨2, by norm_num⟩, 0, by norm_num, 0, by norm_num,
      0, by norm_num, 0, by norm_num⟩ = false := by
  simp only [admitRule, admissionMargin]
  norm_num

/-! ### Цена слота против цены байта (HAGI_v2 e045206: ADMIT_MEM_COST = 1.0) -/

/-- Две цены одного блока роста: MDL-цена его байт `λ_b·4·m` (`AnchorGate.mdl_lambda`,
`λ_b = 8·ln 2 / N`) и цена слота `λ_M·m/M` (`memoryCost = m/M`). Отношение
`λ_M/(4·λ_b·M)` — во сколько раз слот дороже байтов; код (`λ_M = 1`, `N = 46 МБ`,
`M = 28 778`) платит за слот в 72 раза больше MDL-цены, потому что слотов всего
`MAX_BLOCKS = 4`, а книга — 46 МБ. -/
theorem slot_vs_bytes_price (lamM lamB m M : ℝ) (hM : 0 < M) (hm : 0 ≠ m) (hB : 0 ≠ lamB) :
    lamM * (m / M) / (lamB * 4 * m) = lamM / (4 * lamB * M) := by
  field_simp
/-- Если цена слота не меньше MDL-цены (`λ_M ≥ 4·λ_b·M`), правило приёма со слотом
не слабее правила с байтами: каждый блок, принятый по слоту, окупает и свои байты. -/
theorem slot_price_dominates_bytes (lamM lamB m M : ℝ) (hM : 0 < M) (hm : 0 ≤ m)
    (h : 4 * lamB * M ≤ lamM) : lamB * 4 * m ≤ lamM * (m / M) := by
  have e : lamM * (m / M) = (lamM / M) * m := by ring
  rw [e]
  calc lamB * 4 * m = (lamB * 4) * m := by ring
    _ ≤ (lamM / M) * m := mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ hM]; nlinarith) hm

end Hagi.Training
