import Hagi.Contracts.BatchCEBudgetGuard

/-!
# Budgeted Pareto step certificate

Lifts the strict arithmetic-mean batch CE safe-step certificate to a
genuinely admitted guarded budgeted Pareto successor `StepCert`: floor,
risk limit and budget come from the exact `trainStep` bookkeeping, the
descent is derived, not assigned.
-/

set_option relaxedAutoImplicit false

namespace Hagi.Contracts.BudgetedParetoStepCert

open Hagi.State Hagi.Model Hagi.Model.BatchCEDescent
open Hagi.Contracts.BatchCEStep Hagi.Contracts.BudgetedBatchCE
open Hagi.Contracts.CEStep
open Hagi.Unified.HonestTransition Hagi.Unified.CertifiedLoop

variable {V : Type} [Fintype V]
variable {B n a r c k : ℕ}

/-- Lift the existing strict arithmetic-mean CE certificate to a genuinely
admitted guarded budgeted Pareto successor. The full guard premise excludes
its rejected full-state holds; positive range proves a nonempty batch,
hence supplies vocabulary nonempty through the supplied labels. -/
noncomputable def budgetedParetoStepCert
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (floor : QualityVector) (riskLim : ℝ)
    (hR : 0 < batchRangeSquare X (coreParameters S) y)
    (hOpRisk : 0 ≤ opRisk) (hRiskLim : opRisk ≤ riskLim)
    (hFloor : FloorHeld S floor)
    (hActive : (0 ≤ opCost ∧ opCost ≤ S.res.budget) ∧ ∀ b,
      batchSampleCE X y b (batchTrainStep X y S opCost opRisk write) ≤
        batchSampleCE X y b S) :
    StepCert (batchCEObjective X y) trainMeasured floor riskLim S
      (budgetedParetoBatchTrainStep X y S opCost opRisk write)
      S.res.budget (budgetedParetoBatchTrainStep X y S opCost opRisk write).res.budget := by
  have hBpos : 0 < B :=
    batch_pos_of_rangeSquare_pos X (coreParameters S) y hR
  let _ : Inhabited V := ⟨y ⟨0, hBpos⟩⟩
  let base := batchTrainStepCert X y S opCost opRisk write floor riskLim hR
    hOpRisk hActive.1.1 hRiskLim hFloor hActive.1.2
  refine
    { riskSpend := opRisk
      budgetSpend := opCost
      trans := ?_
      hriskSpend_nn := hOpRisk
      hbudgetSpend_nn := hActive.1.1
      hdec := ?_
      quality := ?_ }
  · rw [budgetedParetoBatchTrainStep_of_active X y S opCost opRisk write hActive]
    exact base.trans
  · rw [budgetedParetoBatchTrainStep_of_active X y S opCost opRisk write hActive]
    exact base.hdec
  · rw [budgetedParetoBatchTrainStep_of_active X y S opCost opRisk write hActive]
    exact base.quality


section FractionalBudget

/-- **Оптимальность жадного шага при дробном бюджете (сертифицированный шаг масштабируем:
`η ∈ [0, η*]`).** Два admissible шага с ценами `c₁, c₂ > 0`, выигрышами `g₁, g₂ > 0`,
бюджет `c₁ ≤ B < c₁ + c₂`. Максимум `g₁x₁ + g₂x₂`, `x ∈ [0,1]²`, `c₁x₁ + c₂x₂ ≤ B`, при
`g₁/c₁ ≥ g₂/c₂` достигается в `x₁ = 1`, `x₂ = (B − c₁)/c₂` — сначала шаг с наибольшим
удельным выигрышем (gain/price). Точный смысл «программа класса оптимальна»: каждый шаг
берёт максимум admissible gain на единицу цены. -/
theorem fractional_step_optimum (g1 g2 c1 c2 B x1 x2 : ℝ)
    (hg1 : 0 < g1) (hg2 : 0 < g2) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hB1 : c1 ≤ B) (hB2 : B < c1 + c2)
    (hratio : g2 / c2 ≤ g1 / c1)
    (hx1 : 0 ≤ x1) (hx1' : x1 ≤ 1) (hx2 : 0 ≤ x2) (hx2' : x2 ≤ 1)
    (hbudget : c1 * x1 + c2 * x2 ≤ B) :
    g1 * x1 + g2 * x2 ≤ g1 + g2 * ((B - c1) / c2) := by
  have hsplit : g1 + g2 * ((B - c1) / c2) - (g1 * x1 + g2 * x2)
      = (g1 - g1 * x1) - (g2 / c2) * (c1 + c2 * x2 - B) := by
    field_simp
    ring
  have hb : c1 + c2 * x2 - B ≤ c1 * (1 - x1) := by nlinarith
  by_cases hz : c1 + c2 * x2 - B ≤ 0
  · have h1 : (g2 / c2) * (c1 + c2 * x2 - B) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg hg2.le hc2.le) hz
    have h2 : 0 ≤ g1 - g1 * x1 := by nlinarith
    linarith [hsplit]
  · push_neg at hz
    have hc1x : 0 ≤ c1 * (1 - x1) := mul_nonneg hc1.le (by linarith)
    have h1 : (g2 / c2) * (c1 + c2 * x2 - B) ≤ (g2 / c2) * (c1 * (1 - x1)) :=
      mul_le_mul_of_nonneg_left hb (div_nonneg hg2.le hc2.le)
    have h1' : (g2 / c2) * (c1 * (1 - x1)) ≤ (g1 / c1) * (c1 * (1 - x1)) :=
      mul_le_mul_of_nonneg_right hratio hc1x
    have h2 : (g1 / c1) * (c1 * (1 - x1)) = g1 - g1 * x1 := by field_simp
    rw [h2] at h1'
    nlinarith [hsplit, h1, h1']


/-- **Неделимый случай (2 шага): жадный выбор ≥ ½ оптимума.** Оба шага индивидуально
допустимы (`c₁, c₂ ≤ B`), но не вместе (`B < c₁ + c₂`): целочисленный оптимум `max g₁ g₂`
(ровно один шаг). Дробный оптимум `g₁ + g₂(B − c₁)/c₂` (при `g₁/c₁ ≥ g₂/c₂`) не меньше
целочисленного (план `x₂ = 1` допустим) и не превосходит `g₁ + g₂ ≤ 2·max g₁ g₂`.
Итого `OPT_int ≤ OPT_frac ≤ 2·OPT_int`. -/
theorem int_le_frac_le_two_int (g1 g2 c1 c2 B : ℝ)
    (hg1 : 0 < g1) (hg2 : 0 < g2) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hB1 : c1 ≤ B) (hB2 : B < c1 + c2) (hc2B : c2 ≤ B)
    (hratio : g2 / c2 ≤ g1 / c1) :
    max g1 g2 ≤ g1 + g2 * ((B - c1) / c2) ∧ g1 + g2 * ((B - c1) / c2) ≤ 2 * max g1 g2 := by
  have hB : 0 ≤ (B - c1) / c2 := div_nonneg (by linarith) hc2.le
  have hB1' : (B - c1) / c2 < 1 := (div_lt_one hc2).2 (by linarith)
  constructor
  · have h1 : g1 ≤ g1 + g2 * ((B - c1) / c2) := by
      exact le_add_of_nonneg_right (mul_nonneg hg2.le hB)
    have h2 : g2 ≤ g1 + g2 * ((B - c1) / c2) := by
      have hslack : c1 + c2 - B ≤ c1 := by linarith
      have hkey : g2 / c2 * (c1 + c2 - B) ≤ g1 := by
        calc g2 / c2 * (c1 + c2 - B) ≤ g2 / c2 * c1 :=
              mul_le_mul_of_nonneg_left hslack (div_nonneg hg2.le hc2.le)
          _ ≤ (g1 / c1) * c1 := mul_le_mul_of_nonneg_right hratio hc1.le
          _ = g1 := by field_simp
      have hid : g2 * ((B - c1) / c2) = g2 - g2 / c2 * (c1 + c2 - B) := by
        field_simp
        ring
      rw [hid]
      linarith
    exact max_le h1 h2
  · have h2 : g2 * ((B - c1) / c2) ≤ g2 := by
      have hle := mul_le_mul_of_nonneg_left hB1'.le hg2.le
      norm_num at hle
      exact hle
    rcases le_total g1 g2 with h | h
    · rw [max_eq_right h]
      nlinarith
    · rw [max_eq_left h]
      nlinarith

end FractionalBudget

end Hagi.Contracts.BudgetedParetoStepCert
