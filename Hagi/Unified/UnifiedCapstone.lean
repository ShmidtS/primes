import Mathlib.Tactic
import Hagi.Cert.Core
import Hagi.Cert.Telescope
import Hagi.Unified.StepProtocol
import Hagi.Unified.UnifiedThreshold
import Hagi.Unified.IdealModel
import Hagi.Unified.CertifiedLoop
import Hagi.State.CeLedgerRel
import Hagi.Unified.PsiStorm

/-!
# UnifiedCapstone — именованная структура капстоуна с независимыми линиями

Три семейства капстоунов (`MasterTheoremV3.hagi_master_v35`, `FullPipeline`, `TTCAT`)
до сих пор склеивались простой конъюнкцией несвязанных теорем — из такой конъюнкции
нельзя вывести ни одного импликационного моста, но создаётся иллюзия единства.
Здесь капстоун — **структура с явными полями**, каждое поле — своя линия со своим
`hypothesis_set` и `LaneStatus`; перекрёстные импликации между линиями НЕ декларируются.

Линии: `batchCE_lane` (CE-спуск + телескоп), `accounting_lane` (`fullObjective`),
`kernel_soundness` (`Hagi.Cert.Core`), `state_coherence`, `statistical_gates`
(`UnifiedThreshold` + Ville), `pareto_bytes` (`IdealModel`), и
`ce_ledger_rel : Option … := none` — связь CE-гейта с бухгалтерским телескопом
НЕ установлена (слот пуст по умолчанию; заполняется только доказанным мостом).
-/

namespace Hagi.Unified.UnifiedCapstone

/-- Статус линии: доказана в Lean / условная / измерение. -/
inductive LaneStatus where
  | proven : LaneStatus
  | conditional : LaneStatus
  | measured : LaneStatus

/-- Носитель линии: посылки, статус, утверждение. -/
structure Lane (Prem Stmt : Type) where
  hypothesis_set : Prem
  status : LaneStatus
  statement : Stmt

/-- Капстоун: шесть линий как явные поля, без перекрёстных импликаций. -/
structure Capstone
    (PremCE StmtCE PremAcc StmtAcc PremK StmtK PremS StmtS PremG StmtG PremP StmtP RelL : Type)
    where
  batchCE_lane : Lane PremCE StmtCE
  accounting_lane : Lane PremAcc StmtAcc
  kernel_soundness : Lane PremK StmtK
  state_coherence : Lane PremS StmtS
  statistical_gates : Lane PremG StmtG
  pareto_bytes : Lane PremP StmtP
  /-- Связь CE-гейта с бухгалтерским телескопом: `none` по умолчанию. -/
  ce_ledger_rel : Option RelL := none

variable {PremCE StmtCE PremAcc StmtAcc PremK StmtK PremS StmtS PremG StmtG PremP StmtP RelL : Type}

/-- Капстоун «полностью доказан», если все линии имеют статус `proven`. -/
def allProven (c : Capstone PremCE StmtCE PremAcc StmtAcc PremK StmtK PremS StmtS PremG StmtG PremP StmtP RelL) : Prop :=
  c.batchCE_lane.status = LaneStatus.proven ∧ c.accounting_lane.status = LaneStatus.proven ∧
    c.kernel_soundness.status = LaneStatus.proven ∧ c.state_coherence.status = LaneStatus.proven ∧
    c.statistical_gates.status = LaneStatus.proven ∧ c.pareto_bytes.status = LaneStatus.proven

/-- Все линии доказаны ⇒ каждая линия доказана (проекция; никаких импликаций между
линиями не выводится). -/
theorem lane_of_allProven
    {c : Capstone PremCE StmtCE PremAcc StmtAcc PremK StmtK PremS StmtS PremG StmtG PremP StmtP RelL}
    (h : allProven c) : c.kernel_soundness.status = LaneStatus.proven := h.2.2.1

/-- `ce_ledger_rel` по умолчанию пуст. -/
theorem ce_ledger_rel_default
    (ce : Lane PremCE StmtCE) (acc : Lane PremAcc StmtAcc) (k : Lane PremK StmtK)
    (s : Lane PremS StmtS) (g : Lane PremG StmtG) (p : Lane PremP StmtP) :
    (Capstone.mk ce acc k s g p (none)).ce_ledger_rel = (none : Option RelL) := rfl

/-- Линия с `Unit`-посылками тривиально имеет пустой `hypothesis_set`. -/
theorem unit_lane_premise {Stmt : Type} (l : Lane Unit Stmt) : l.hypothesis_set = () := rfl

/-! ### Заполнение слота `ce_ledger_rel` через `BennettLyapunovDualTrust`
Отрицательный результат `CeLedgerRel.ce_gate_no_ledger_implication` говорит, что
CE-гейт *сам по себе* не имплицирует спуск `fullObjective`. Слот заполняется
**дополнительной посылкой** — демпфером буфера DualTrust: сертифицированное падение
энергии `ΔE ≥ 0` + масштабирование момента `m' = β·m_raw` с
`β·‖m_raw‖₁ ≤ ‖m‖₁ + ΔE/2` дают `fullObjective s' + ΔE/2 ≤ fullObjective (с E + ΔE)`. -/

open Hagi.State in
/- **Предупреждение (P0).** `EnergySemantics.dualTrustRel_forces_zero_drop`: `dualTrustRel`
допускает только `ΔE = 0` — этот слот не может сертифицировать убывание
энергии; для цели спуска используйте STORM (`StormStep.storm_step_gen`). -/
/-- Отношение CE-гейта с бухгалтерией: «переход сертифицирован по энергии и демпфирован
по буферу ⇒ полная цель убывает минимум на `ΔE/2`». -/
def dualTrustRel {n a e q r c k : ℕ}
    (s : CanonicalTrainState n a e q r c k) (s' : CanonicalTrainState n a e q r c k) : Prop :=
  ∃ (ΔE : ℝ) (mraw : Fin n → ℝ) (β : ℝ), 0 ≤ ΔE ∧ 0 ≤ β ∧ s' = { s with core := { s.core with opt := { s.core.opt with m := fun i => β * mraw i } } } ∧
    β * ∑ i, |mraw i| ≤ ∑ i, |s.core.opt.m i| + ΔE / 2 ∧
    energy s.core = energy s'.core + ΔE

open Hagi.State in
/-- **Заполненный слот**: если переход `(s, s')` удовлетворяет `dualTrustRel` с энергией
`ΔE`, то `fullObjective s' + ΔE/2 ≤ fullObjective (s с энергией E' + ΔE)` —
`DualTrust` замыкает разрыв `CeLedgerRel` без зажима шага. -/
theorem ce_ledger_rel_dual_trust {n a e q r c k : ℕ} (s s' : CanonicalTrainState n a e q r c k)
    (ΔE : ℝ) (mraw : Fin n → ℝ) (β : ℝ) (hΔ0 : 0 ≤ ΔE) (hβ0 : 0 ≤ β)
    (hs' : s' = { s with core := { s.core with opt := { s.core.opt with m := fun i => β * mraw i } } })
    (hβ : β * ∑ i, |mraw i| ≤ ∑ i, |s.core.opt.m i| + ΔE / 2)
    (hE : energy s.core = energy s'.core + ΔE) :
    fullObjective s' + ΔE / 2 ≤ fullObjective s := by
  have h := Hagi.State.CeLedgerRel.dual_trust_damp_l1 s ΔE hΔ0 mraw β hβ0 hβ
  have h2 := h
  rw [show { s with core := { s.core with opt := { s.core.opt with m := fun i => β * mraw i } } } = s' from hs'.symm] at h2
  unfold fullObjective bufferNorm
  rw [hE]
  have := h2
  ring_nf at this ⊢
  linarith

/-- Слот `ce_ledger_rel` капстоуна заполняется конкретным отношением:
`(Capstone.mk … (some Rel)).ce_ledger_rel = some Rel` (например, `Rel = dualTrustRel`). -/
theorem ce_ledger_rel_filled (ce : Lane PremCE StmtCE) (acc : Lane PremAcc StmtAcc) (k : Lane PremK StmtK)
    (s : Lane PremS StmtS) (g : Lane PremG StmtG) (p : Lane PremP StmtP) (Rel : RelL) :
    (Capstone.mk ce acc k s g p (some Rel)).ce_ledger_rel = some Rel := rfl

/-- **Слот `ce_ledger_rel`, заполненный через STORM (аудит, P1).** Если переход
удовлетворяет `PsiStorm.stormLedgerRel` (т.е. это `StormOptEvent` — например, шаг
Recursive-STORM по `storm_step_recursive_event`), то потенциал `psiS` убывает на `dE`
целиком. Сравните с `ce_ledger_rel_dual_trust`: тот даёт `ΔE/2` и лишь при `ΔE = 0`
(`EnergySemantics.dualTrustRel_forces_zero_drop`), т.е. не сертифицирует спуска;
этот — полное `dE ≥ 0` без вырожденных посылок. -/
theorem ce_ledger_rel_storm {S : Type*} (E gap B F R : S → ℝ) (lam lamB lamF lamR dE : ℝ)
    (hlam : 0 ≤ lam) (hlamB : 0 ≤ lamB) (hlamF : 0 ≤ lamF) (hlamR : 0 ≤ lamR)
    (s s' : S) (h : Hagi.Unified.PsiStorm.stormLedgerRel E gap B F R lam dE s s') :
    Hagi.Unified.PsiStorm.psiS E gap B F R lam lamB lamF lamR s' + dE
      ≤ Hagi.Unified.PsiStorm.psiS E gap B F R lam lamB lamF lamR s :=
  Hagi.Unified.PsiStorm.storm_ledger_rel_drop E gap B F R lam lamB lamF lamR dE
    hlam hlamB hlamF hlamR s s' h

/-- **Proof-carrying капстоун.** Каждая линия несёт не статус-флаг, а терм-свидетель
своего утверждения. `allProven` статусного капстоуна — следствие (Goodhart: флаг
`proven` без свидетеля ничего не гарантирует; здесь свидетель обязателен). -/
structure PCapstone (StmtCE StmtAcc StmtK StmtS StmtG StmtP : Type) where
  batchCE : StmtCE
  accounting : StmtAcc
  kernel_soundness : StmtK
  state_coherence : StmtS
  statistical_gates : StmtG
  pareto_bytes : StmtP

/-- Из proof-carrying капстоуна строится статусный капстоун, все линии которого `proven`,
и это доказано теоремой (а не заявлено флагом). -/
def PCapstone.toCapstone (StmtCE StmtAcc StmtK StmtS StmtG StmtP : Type)
    (p : PCapstone StmtCE StmtAcc StmtK StmtS StmtG StmtP) :
    Capstone Unit StmtCE Unit StmtAcc Unit StmtK Unit StmtS Unit StmtG Unit StmtP Unit :=
  Capstone.mk (Lane.mk () LaneStatus.proven p.batchCE)
    (Lane.mk () LaneStatus.proven p.accounting)
    (Lane.mk () LaneStatus.proven p.kernel_soundness)
    (Lane.mk () LaneStatus.proven p.state_coherence)
    (Lane.mk () LaneStatus.proven p.statistical_gates)
    (Lane.mk () LaneStatus.proven p.pareto_bytes) (none : Option Unit)

theorem PCapstone.allProven_toCapstone (StmtCE StmtAcc StmtK StmtS StmtG StmtP : Type)
    (p : PCapstone StmtCE StmtAcc StmtK StmtS StmtG StmtP) :
    allProven (PCapstone.toCapstone StmtCE StmtAcc StmtK StmtS StmtG StmtP p) := by
  unfold allProven PCapstone.toCapstone
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Статус `proven` статусного капстоуна ничего не говорит об утверждении линии:
существует капстоун с `allProven` и произвольными (в т.ч. пустыми) утверждениями. -/
theorem allProven_carries_no_witness
    (StmtCE StmtAcc StmtK StmtS StmtG StmtP : Type) [Inhabited StmtCE] [Inhabited StmtAcc]
    [Inhabited StmtK] [Inhabited StmtS] [Inhabited StmtG] [Inhabited StmtP] :
    ∃ c : Capstone Unit StmtCE Unit StmtAcc Unit StmtK Unit StmtS Unit StmtG Unit StmtP Unit,
      allProven c :=
  ⟨Capstone.mk (Lane.mk () LaneStatus.proven default) (Lane.mk () LaneStatus.proven default)
    (Lane.mk () LaneStatus.proven default) (Lane.mk () LaneStatus.proven default)
    (Lane.mk () LaneStatus.proven default) (Lane.mk () LaneStatus.proven default)
    (none : Option Unit),
    by unfold allProven; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
end Hagi.Unified.UnifiedCapstone
