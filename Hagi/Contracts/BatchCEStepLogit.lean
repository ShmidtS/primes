import Hagi.Contracts.BatchCEStepCore

/-!
# BatchCEStepLogit — ParetoStepCert на остром drop

Шаг обучения с η' = 4A/R'² (R'² — средний квадрат logit-диапазона) вместо
η = 4A/Q̄ (Q̄ — диапазон по словарю). Тот же `trainStep`, меняется только поле `eta`
входа; guard-ветки не дублируются. Даёт `StepCert` (floor, риск, бюджет) и
строгое падение CE при 0 < R'². Поскольку R'² ≤ Q̄, η ≤ η' (drop ≤ drop').
-/

set_option relaxedAutoImplicit false

namespace Hagi.Contracts.BatchCEStep

open Hagi.State Hagi.Model Hagi.Model.BatchCEDescent
open Hagi.Contracts.CEStep Hagi.Unified.CertifiedLoop Hagi.Unified.HonestTransition

variable {V : Type} [Fintype V]
variable {B n a r c k : ℕ}

/-- Logit-range step as a raw subtraction of the mean residual. -/
theorem batchLogitNextParameters_eq_sub [Nonempty V]
    (X : Fin B → Matrix V (Fin n) ℝ) (θ : EuclideanSpace ℝ (Fin n)) (y : Fin B → V) :
    batchLogitNextParameters X θ y =
      (WithLp.toLp 2 (fun j => θ.ofLp j - batchLogitSafeStep X θ y * meanResidualTranspose X θ y j)) := by
  rw [batchLogitNextParameters, batchMeanDirection_eq_neg_meanResidualTranspose, alongNext]
  apply PiLp.ext
  intro i
  simp [sub_eq_add_neg]

noncomputable def batchTrainInputLogit [Nonempty V] (X : Fin B → Matrix V (Fin n) ℝ)
    (y : Fin B → V) (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) : TrainingInput n c where
  grad := meanResidualTranspose X (coreParameters S) y
  eta := batchLogitSafeStep X (coreParameters S) y
  opCost := opCost
  opRisk := opRisk
  write := write

noncomputable def batchTrainStepLogit [Nonempty V] (X : Fin B → Matrix V (Fin n) ℝ)
    (y : Fin B → V) (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) : TrainState n a r c k :=
  trainStep S (batchTrainInputLogit X y S opCost opRisk write)

theorem coreParameters_batchTrainStepLogit [Nonempty V]
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    coreParameters (batchTrainStepLogit X y S opCost opRisk write) =
      batchLogitNextParameters X (coreParameters S) y := by
  rw [batchTrainStepLogit, batchTrainInputLogit, batchLogitNextParameters_eq_sub]
  apply PiLp.ext
  intro i
  simp [trainStep, coreParameters]

theorem batchCEObjective_batchTrainStepLogit_lt [Nonempty V]
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (hR : 0 < batchLogitRangeSquare X (coreParameters S) y) :
    batchCEObjective X y (batchTrainStepLogit X y S opCost opRisk write) <
      batchCEObjective X y S := by
  rw [batchCEObjective, batchCEObjective, coreParameters_batchTrainStepLogit]
  exact batchLoss_logitSafeStep_lt X (coreParameters S) y hR

theorem qual_batchTrainStepLogit [Nonempty V]
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    (batchTrainStepLogit X y S opCost opRisk write).qual = S.qual := rfl

/-- Sharp certificate: drop' = 2A²/R'² (R'² the logit range-square). -/
noncomputable def batchTrainStepLogitCert [Nonempty V]
    (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ))
    (floor : QualityVector) (riskLim : ℝ)
    (hR : 0 < batchLogitRangeSquare X (coreParameters S) y)
    (hrisk : 0 ≤ opRisk) (hcost : 0 ≤ opCost)
    (hriskLim : opRisk ≤ riskLim) (hfloor : FloorHeld S floor)
    (hbudget : opCost ≤ S.res.budget) :
    StepCert (batchCEObjective X y) trainMeasured floor riskLim S
      (batchTrainStepLogit X y S opCost opRisk write) S.res.budget
      (batchTrainStepLogit X y S opCost opRisk write).res.budget where
  riskSpend := opRisk
  budgetSpend := opCost
  trans :=
    { objectiveDrop :=
        batchCEObjective X y S - batchCEObjective X y (batchTrainStepLogit X y S opCost opRisk write)
      objectiveDrop_pos := sub_pos.mpr
        (batchCEObjective_batchTrainStepLogit_lt X y S opCost opRisk write hR)
      actualDescent := by
        have hlt := batchCEObjective_batchTrainStepLogit_lt X y S opCost opRisk write hR
        linarith
      riskBound := hriskLim
      budgetBound := by
        rw [batchTrainStepLogit, trainStep_budget, batchTrainInputLogit]
        exact sub_nonneg.mpr hbudget }
  hriskSpend_nn := hrisk
  hbudgetSpend_nn := hcost
  hdec := le_of_eq (trainStep_budget S (batchTrainInputLogit X y S opCost opRisk write))
  quality := by
    intro i
    change floor i ≤ (batchTrainStepLogit X y S opCost opRisk write).qual i
    rw [qual_batchTrainStepLogit]
    exact hfloor i

/-- The sharp step is never smaller than the vocabulary-wide one: drop' ≥ drop. -/
theorem batchTrainStepLogit_ge [Nonempty V] (X : Fin B → Matrix V (Fin n) ℝ) (y : Fin B → V)
    (S : TrainState n a r c k) (hR : 0 < batchLogitRangeSquare X (coreParameters S) y) :
    batchSafeStep X (coreParameters S) y ≤ batchLogitSafeStep X (coreParameters S) y :=
  batchLogitSafeStep_ge_batchSafeStep X (coreParameters S) y hR

/-! ### Точность константы A²/(4C): оптимум шага в классе мажорант -/

/-- Максимальное гарантированное падение для мажоранты CE(θ − ηu) ≤ CE(θ) − η·A + η²·C
(C > 0): certified drop CE(θ) − CE(θ − ηu) ≥ η·A − η²·C, и для любого η
η·A − η²·C ≤ A²/(4C). Следовательно η* = A/(2C) максимизирует гарантию во всём классе. -/
theorem certified_drop_le_A2_4C {A C η d : ℝ} (hC : 0 < C)
    (hdrop : d ≤ η * A - η ^ 2 * C) : d ≤ A ^ 2 / (4 * C) := by
  have hC4 : (0:ℝ) < 4 * C := by linarith
  refine hdrop.trans ?_
  rw [le_div_iff₀ hC4]
  have h2 : (0:ℝ) ≤ (2 * C * η - A) ^ 2 := sq_nonneg _
  nlinarith

/-- Точность: при η = A/(2C) гарантия падения η·A − η²·C равна ровно A²/(4C) —
константа не улучшаема в классе мажорант. -/
theorem certified_drop_tight {A C : ℝ} (hC : 0 < C) :
    (A / (2 * C)) * A - (A / (2 * C)) ^ 2 * C = A ^ 2 / (4 * C) := by
  field_simp
  ring

/-- Любое отклонение от η* = A/(2C) уменьшает гарантию ровно на C·(η − η*)²:
η·A − η²·C = A²/(4C) − C·(η − A/(2C))². -/
theorem certified_drop_decomposition {A C η : ℝ} (hC : C ≠ 0) :
    η * A - η ^ 2 * C = A ^ 2 / (4 * C) - C * (η - A / (2 * C)) ^ 2 := by
  field_simp
  ring
end Hagi.Contracts.BatchCEStep
