/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Hagi.Theory.MasterEF
import Hagi.Unified.StepContract

/-!
# EFStepBridge — EF-траектория как сертификат шага (моноид StepContract)

`master_trajectory_bound_ef_closed`: за `T` тактов исполняемая EF-траектория теряет не меньше
`∑ drop_t − 2Lε`, где поправка `2Lε` **не зависит от `T`** (T-инвариантность переноса ошибки
сжатия). Отсюда EF-траектория порождает единый `StepContract` с доказанным падением
`∑ drop − 2Lε`, нулевым риском и стоимостью тактов `T·c_op`, и предельная теорема
`f(x_T) ≤ f(x_0) − decrease` наследуется всей 4-канальной сертификацией.
-/

namespace Hagi.Theory.EFStepBridge

open Hagi.Theory Hagi.Unified.StepCert

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Мост**: EF-траектория за `T` тактов — сертификат шага с доказанным падением
`∑ drop − 2Lε` (неотрицательным при `2Lε ≤ ∑ drop`), риском 0 и бюджетом `T·c_op`. -/
def efStepContract (T : ℕ) (tr : Hagi.Theory.EFTrajectory (V := V) T)
    (L ε cOp : ℝ) (hcOp : 0 ≤ cOp)
    (hpos : 2 * L * ε ≤ ∑ t ∈ Finset.range T, tr.drop t) : StepContract where
  decrease := ∑ t ∈ Finset.range T, tr.drop t - 2 * L * ε
  riskCost := 0
  budgetSpend := T * cOp
  hDecreasePos := sub_nonneg.mpr hpos
  hRiskNonneg := le_refl 0
  hBudgetNonneg := mul_nonneg (Nat.cast_nonneg T) hcOp

/-- **Наследование предельной теоремы**: по контракту EF-траектории цель не возрастает
сверх доказанного падения. -/
theorem ef_contract_objective (T : ℕ) (tr : Hagi.Theory.EFTrajectory (V := V) T)
    (L ε cOp : ℝ) (hL : 0 ≤ L) (hcOp : 0 ≤ cOp)
    (hlip : ∀ (u v : V), |tr.f u - tr.f v| ≤ L * ‖u - v‖)
    (hQ : Hagi.Step.ErrorFeedback.boundedErrorCompressor tr.Q ε) (he0 : ‖tr.e 0‖ ≤ ε)
    (hpos : 2 * L * ε ≤ ∑ t ∈ Finset.range T, tr.drop t) :
    tr.f (tr.xef T) ≤ tr.f (tr.xef 0) - (efStepContract T tr L ε cOp hcOp hpos).decrease := by
  have h := Hagi.Theory.master_trajectory_bound_ef_closed T tr L ε hL hlip hQ he0
  simp only [efStepContract]
  linarith

/-- **Композиция двух фаз EF** (моноид): падения складываются, поправки — тоже;
T-инвариантность каждой фазы сохраняется. -/
theorem ef_compose_decrease (T₁ T₂ : ℕ) (tr₁ : Hagi.Theory.EFTrajectory (V := V) T₁)
    (tr₂ : Hagi.Theory.EFTrajectory (V := V) T₂) (L ε cOp : ℝ) (hcOp : 0 ≤ cOp)
    (h₁ : 2 * L * ε ≤ ∑ t ∈ Finset.range T₁, tr₁.drop t)
    (h₂ : 2 * L * ε ≤ ∑ t ∈ Finset.range T₂, tr₂.drop t) :
    (StepCert.compose (efStepContract T₁ tr₁ L ε cOp hcOp h₁) (efStepContract T₂ tr₂ L ε cOp hcOp h₂)).decrease
      = (∑ t ∈ Finset.range T₁, tr₁.drop t + ∑ t ∈ Finset.range T₂, tr₂.drop t) - 2 * (2 * L * ε) := by
  simp only [efStepContract, StepCert.compose]
  ring

end Hagi.Theory.EFStepBridge
