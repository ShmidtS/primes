import Hagi.Contracts.BatchCEBudgetGuard
import Hagi.Contracts.BatchCEBudgetPareto

/-!
# Сертификат бюджетированного шага Парето

Поднимает строгий сертификат безопасного шага среднего арифметического батчевого CE
до подлинно допущенного охраняемого бюджетированного преемника Парето `StepCert`:
пол, лимит риска и бюджет берутся из точного учёта `trainStep`, а спуск
выводится, а не назначается.
-/

set_option relaxedAutoImplicit false

namespace Hagi.Contracts.BudgetedParetoStepCert

open Hagi.State Hagi.Model Hagi.Model.BatchCEDescent
open Hagi.Contracts.BatchCEStep Hagi.Contracts.BudgetedBatchCE
open Hagi.Contracts.CEStep
open Hagi.Unified.HonestTransition Hagi.Unified.CertifiedLoop

variable {V : Type} [Fintype V]
variable {B n a r c k : ℕ}

/-- Поднимает существующий строгий сертификат CE среднего арифметического до
до подлинно допущённого бюджетированного преемника Парето под guard. Полная посылка
guard исключает его отвергнутые удержания полного состояния; положительный диапазон
доказывает непустоту батча, а значит даёт непустоту словаря через заданные метки. -/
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


section KnapsackHalf

variable {K : Type} [Fintype K] [DecidableEq K]

/-- **Неделимый рюкзак: жадный план + первый невлезший элемент ≥ OPT.** Элементы `i` с ценой
`c i > 0` и выигрышем `g i ≥ 0`; жадный план — множество `S` (сумма цен ≤ `B`); `k ∉ S` — первый
невлезший (`B − ∑_S c < c k`), и для всех `i ∉ S` удельный выигрыш не выше `k`-го
(`g i / c i ≤ g k / c k`). Тогда любой допустимый целочисленный план `y` даёт не больше
`∑_S g + g k`; так как `g k ≤ OPT_int` при `c k ≤ B` и `∑_S g ≤ OPT_int`, жадный план
(или один `k`) достигает ≥ ½ оптимума. -/
theorem knapsack_greedy_half (c g : K → ℝ) (B : ℝ) (S : Finset K) (k : K)
    (hc : ∀ i, 0 < c i) (hg : ∀ i, 0 ≤ g i) (hS : ∑ i ∈ S, c i ≤ B)
    (hkS : k ∉ S) (hk : B - ∑ i ∈ S, c i < c k)
    (hratio : ∀ i, i ∉ S → g i / c i ≤ g k / c k)
    (hratioS : ∀ i, i ∈ S → g k / c k ≤ g i / c i)
    (y : K → ℝ) (hy0 : ∀ i, 0 ≤ y i) (hy1 : ∀ i, y i ≤ 1)
    (hyB : ∑ i, y i * c i ≤ B) :
    ∑ i, y i * g i ≤ ∑ i ∈ S, g i + g k := by
  have hsplit : ∑ i, y i * g i = ∑ i ∈ S, y i * g i + ∑ i ∉ S, y i * g i := by
    classical
    classical
    have hS' : S = Finset.univ.filter (fun i => i ∈ S) := by ext i; simp
    rw [hS', Finset.compl_filter,
      ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i => i ∈ S)
      (fun i => y i * g i)]
  have hyS : ∑ i ∈ S, y i * c i ≤ ∑ i ∈ S, c i :=
    Finset.sum_le_sum fun i _ => by nlinarith [hy1 i, hc i]
  have hrest : ∑ i ∉ S, y i * c i ≤ B - ∑ i ∈ S, y i * c i := by
    classical
    have hsum : ∑ i, y i * c i = ∑ i ∈ S, y i * c i + ∑ i ∈ Sᶜ, y i * c i := by
      have hS' : S = Finset.univ.filter (fun i => i ∈ S) := by ext i; simp
      rw [hS', Finset.compl_filter,
        ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i => i ∈ S)
        (fun i => y i * c i)]
    have h := hyB
    rw [hsum] at h
    linarith
  have hnonS : ∀ i ∉ S, y i * g i ≤ y i * ((g k / c k) * c i) := by
    intro i hi
    have hle : g i ≤ (g k / c k) * c i := by
      have h1 : g i / c i * c i ≤ g k / c k * c i :=
        mul_le_mul_of_nonneg_right (hratio i hi) (hc i).le
      have h2 : g i / c i * c i = g i := div_mul_cancel₀ _ (hc i).ne'
      rw [h2] at h1
      exact h1
    exact mul_le_mul_of_nonneg_left hle (hy0 i)
  have hsumNonS : ∑ i ∈ Sᶜ, y i * g i ≤ (g k / c k) * ∑ i ∈ Sᶜ, y i * c i := by
    calc ∑ i ∈ Sᶜ, y i * g i ≤ ∑ i ∈ Sᶜ, y i * ((g k / c k) * c i) :=
          Finset.sum_le_sum fun i hi => hnonS i (Finset.mem_compl.1 hi)
      _ = (g k / c k) * ∑ i ∈ Sᶜ, y i * c i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  have hck : 0 < c k := hc k
  have hkey : (g k / c k) * ∑ i ∈ Sᶜ, y i * c i ≤ g k + ∑ i ∈ S, (1 - y i) * g i := by
    have h1 : (g k / c k) * ∑ i ∉ S, y i * c i ≤ (g k / c k) * (c k + (∑ i ∈ S, c i - ∑ i ∈ S, y i * c i)) := by
      refine mul_le_mul_of_nonneg_left (hrest.trans ?_) (div_nonneg (hg k) hck.le)
      have hySnn : 0 ≤ ∑ i ∈ S, y i * c i := Finset.sum_nonneg fun i _ => mul_nonneg (hy0 i) (hc i).le
      linarith [hk, hySnn]
    have h2 : (g k / c k) * (c k + (∑ i ∈ S, c i - ∑ i ∈ S, y i * c i))
        = (g k / c k) * c k + (g k / c k) * (∑ i ∈ S, c i - ∑ i ∈ S, y i * c i) := by ring
    have h3 : (g k / c k) * (∑ i ∈ S, c i - ∑ i ∈ S, y i * c i) = (g k / c k) * ∑ i ∈ S, (1 - y i) * c i := by
      have heq : ∀ i ∈ S, (1 - y i) * c i = c i - y i * c i := fun i _ => by ring
      rw [Finset.sum_congr rfl heq, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.mul_sum]
    have h4 : (g k / c k) * ∑ i ∈ S, (1 - y i) * c i = ∑ i ∈ S, (1 - y i) * ((g k / c k) * c i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have h5 : ∀ i ∈ S, (1 - y i) * ((g k / c k) * c i) ≤ (1 - y i) * g i := by
      intro i hi
      have hle : (g k / c k) * c i ≤ g i := by
        have h1 : g k / c k * c i ≤ g i / c i * c i :=
          mul_le_mul_of_nonneg_right (hratioS i hi) (hc i).le
        have h2 : g i / c i * c i = g i := div_mul_cancel₀ _ (hc i).ne'
        rw [h2] at h1
        exact h1
      exact mul_le_mul_of_nonneg_left hle (sub_nonneg.2 (hy1 i))
    have hsum5 : ∑ i ∈ S, (1 - y i) * ((g k / c k) * c i) ≤ ∑ i ∈ S, (1 - y i) * g i :=
      Finset.sum_le_sum fun i hi => h5 i hi
    have hcanc : g k / c k * c k = g k := div_mul_cancel₀ _ (hc k).ne'
    linarith [h1, h2, h3, h4, hsum5, hcanc]
  rw [hsplit]
  have hfinal : ∑ i ∈ S, y i * g i + ∑ i ∈ Sᶜ, y i * g i
      ≤ ∑ i ∈ S, y i * g i + g k + ∑ i ∈ S, (1 - y i) * g i := by linarith [hsumNonS, hkey]
  have hid : ∑ i ∈ S, y i * g i + ∑ i ∈ S, (1 - y i) * g i = ∑ i ∈ S, g i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

end KnapsackHalf

end Hagi.Contracts.BudgetedParetoStepCert
