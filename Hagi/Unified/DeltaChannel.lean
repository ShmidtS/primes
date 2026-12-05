import Mathlib.Tactic
import Hagi.Unified.CertifiedLoop

/-!
# DeltaChannel — вырождение `delta := 0` в адаптерах `toCertStepGen` (аудит А.3) и его修复

Все адаптеры `*.toCertStepGen` (`StepCert`, `StepCert.toCertStepGenBounded`, `GateCert`,
`TransitionCert`, `CertifiedTransitionV3`, `fullStepCert_toCertStepGen`, CRAM) строят
`CertStepGen K ⟨floor⟩ (fun _ => 0)` с `delta := 0`. Ниже доказано, что такой канал
**пуст**: сумма δ = 0, уровень δ-бюджета не меняется, `delta_telescope_gen` даёт
`0 ≤ 0` — гарантия «ложные приёмы ≤ δ₀» не несёт содержания.

Ремонт: `StepCert.toCertStepGenDelta` — адаптер с **реальным** δ = вероятность ложного
приёма шага (α гейта, LCB), носитель `deltaLevel s = αrem` — остаток δ-бюджета.
Посылки: `αrem' = αrem − δ`, `αrem' ≥ 0`. Тогда `delta_telescope_gen` даёт
`Σ δ_j ≤ αrem₀` — настоящий бюджет ложных приёмов на траектории
(`trajectory_delta_budget`). Связь с кодом: `δ_j` = `α` из `unified_gate_sound`
(`UnifiedThreshold`), `αrem` = `1 − Σ_{принятых} α` по `domains[·].ce_ledger`.
-/

namespace Hagi.Unified.DeltaChannel

open Hagi.Cert Hagi.Unified Hagi.Unified.CertifiedLoop Hagi.Unified.LinkedQVec

variable {S TaskId : Type*}

/-- **Вырождение**: если каждый шаг имеет `delta = 0`, то сумма δ по траектории равна 0
и `delta_telescope_gen` даёт `0 ≤ deltaLevel (t 0)` — тривиальную оценку. -/
theorem delta_zero_trivial (M : SystemMetrics S TaskId) (obl : StepObligations TaskId)
    (deltaLevel : S → ℝ) (n : ℕ) (t : ℕ → S)
    (steps : ∀ j : ℕ, CertStepGen M obl deltaLevel (t j) (t (j + 1)))
    (hzero : ∀ j : ℕ, (steps j).delta = 0) :
    ∑ j ∈ Finset.range n, (steps j).delta = 0 ∧ deltaLevel (t n) = deltaLevel (t 0) := by
  constructor
  · simp [hzero]
  · induction n with
    | zero => rfl
    | succ m ih =>
      have h := (steps m).delta_next
      rw [hzero m] at h
      simp only [sub_zero] at h
      exact h.trans ih

/-- **Уровень δ-бюджета сохраняется при `delta = 0`** — компактная форма для
потребителей: `deltaLevel` постоянна вдоль траектории. -/
theorem deltaLevel_const_of_zero (M : SystemMetrics S TaskId) (obl : StepObligations TaskId)
    (deltaLevel : S → ℝ) (n : ℕ) (t : ℕ → S)
    (steps : ∀ j : ℕ, CertStepGen M obl deltaLevel (t j) (t (j + 1)))
    (hzero : ∀ j : ℕ, (steps j).delta = 0) :
    deltaLevel (t n) = deltaLevel (t 0) := (delta_zero_trivial M obl deltaLevel n t steps hzero).2

/-- **Ремонт**: адаптер `StepCert → CertStepGen` с реальным δ-каналом.
`alpha_rem` — остаток δ-бюджета (носитель `deltaLevel : S → ℝ` по состоянию; посылки
`hd : deltaLevel s = αrem`, `hd' : deltaLevel s' = αrem'`, закон `alpha_rem' = alpha_rem − δ`). -/
def StepCert.toCertStepGenDelta {obj : S → ℝ}
    {M : MeasuredState S} {floor : Fin 5 → ℝ} {riskLim : ℝ}
    {s s' : S} {bt b' riskRem αrem αrem' : ℝ} {deltaLevel : S → ℝ}
    (hstep : StepCert obj M floor riskLim s s' bt b')
    (K : Hagi.Cert.SystemMetrics S (Fin 5))
    (hobj : K.objective = obj)
    (hbud : K.budget s = bt) (hbudeq : b' = bt - hstep.budgetSpend)
    (hbud' : K.budget s' = b')
    (hrisk : K.risk s = hstep.riskSpend + riskRem)
    (hrisk' : K.risk s' = riskRem)
    (hrem : 0 ≤ riskRem)
    (hfloors : Hagi.Cert.FloorsKept K ⟨floor⟩ s')
    (δ : ℝ) (hd : deltaLevel s = αrem) (hd' : deltaLevel s' = αrem')
    (hrem' : αrem' = αrem - δ) (hrem'0 : 0 ≤ αrem') :
    Hagi.Cert.CertStepGen K ⟨floor⟩ deltaLevel s s' where
  drop := hstep.trans.objectiveDrop
  drop_pos := hstep.trans.objectiveDrop_pos
  descent := by rw [hobj]; exact hstep.trans.actualDescent
  budgetSpend := hstep.budgetSpend
  budget_next := by
    show K.budget s' = K.budget s - hstep.budgetSpend
    rw [hbud, hbud']
    exact hbudeq
  budget_nonneg := by rw [hbud']; exact hstep.trans.budgetBound
  riskSpend := hstep.riskSpend
  riskRem := riskRem
  risk_next := hrisk'
  risk_split := hrisk
  risk_nonneg := hrem
  delta := δ
  delta_next := by rw [hd, hd']; exact hrem'
  delta_nonneg := by rw [hd']; exact hrem'0
  floorsKept := hfloors

end Hagi.Unified.DeltaChannel
