import Hagi.Contracts.BatchCEAlignmentBudget

/-!
# Сходимость среднего предсказания на тождественных признаках

На тождественных признаках средняя невязка фиксированного батча равна средней
модельной вероятности минус эмпирическое среднее one-hot. Реальный
предел среднего градиента поэтому даёт согласование маргинальных моментов
на положительном батче, со случаем одноэлементного батча. Эти утверждения
не заявляют ни сходимости параметров, ни сходимости предсказаний
на отдельном смешанном батче, ни обобщения на holdout, ни оптимальности архитектуры.
-/

set_option relaxedAutoImplicit false

namespace Hagi.Contracts.IdentityMomentConvergence

open Hagi.State Hagi.Model Hagi.Model.BatchCEDescent Hagi.Contracts.CEStep
open Hagi.Contracts.BatchCEStep Hagi.Contracts.BatchCETrajectory
open Hagi.Contracts.BatchCEAlignmentBudget Hagi.Prelude
open Filter Topology

variable {B n a r c k : ℕ}

/-- Средние арифметические модельные вероятности при одном текущем векторе
параметров. Усреднение по пустому батчу здесь тотализировано, но исключено
из пределов вероятностей посылкой о положительном батче. -/
noncomputable def meanPrediction (X : Fin B → Matrix (Fin n) (Fin n) ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ :=
  fun v => (1 / (B : ℝ)) *
    ∑ b, softDef (ceLogits (X b) θ) v

/-- Средние арифметические меток one-hot на заданном конечном батче. -/
noncomputable def empiricalTarget (y : Fin B → Fin n) : Fin n → ℝ :=
  fun v => (1 / (B : ℝ)) * ∑ b, ((Pi.single (y b) (1 : ℝ) : Fin n → ℝ)) v

/-- Точное тождество знаковой невязки для тождественных признаков. -/
private theorem meanPrediction_sub_empiricalTarget_eq_meanResidualTranspose
    (X : Fin B → Matrix (Fin n) (Fin n) ℝ) (hX : ∀ b, X b = 1)
    (θ : EuclideanSpace ℝ (Fin n)) (y : Fin B → Fin n) (hB : 0 < B) (v : Fin n) :
    meanPrediction X θ v - empiricalTarget y v =
      meanResidualTranspose X θ y v := by
  classical
  have hres (b : Fin B) :
      residualTranspose (X b) θ (y b) v =
        softDef (ceLogits (X b) θ) v - ((Pi.single (y b) (1 : ℝ) : Fin n → ℝ)) v := by
    rw [hX b]
    simp [residualTranspose, ceResidual, Hagi.Prelude.softDef, Matrix.one_apply,
      Pi.single_apply]
  unfold meanPrediction empiricalTarget meanResidualTranspose
  simp_rw [hres]
  rw [Finset.sum_sub_distrib]
  have hBne : (B : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hB)
  field_simp

/-- Прямое следствие реального предела градиента на реальной
траектории фиксированного батча: средние вероятности на тождественных
признаках приближаются к заданному эмпирическому среднему one-hot. -/
theorem fixedBatch_meanPrediction_tendsto_empiricalTarget
    (X : Fin B → Matrix (Fin n) (Fin n) ℝ) (hX : ∀ b, X b = 1)
    (y : Fin B → Fin n) (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) (hB : 0 < B) :
    Tendsto (fun t => meanPrediction X
      (coreParameters (fixedBatchState X y S opCost opRisk write t)))
      atTop (𝓝 (empiricalTarget y)) := by
  have hlim :=
    Hagi.Contracts.BatchCEAlignmentBudget.fixedBatch_meanGradient_tendsto_zero
      X y S opCost opRisk write
  rw [tendsto_pi_nhds]
  intro v
  have hcoord : Tendsto (fun t => meanResidualTranspose X
      (coreParameters (fixedBatchState X y S opCost opRisk write t)) y v)
      atTop (𝓝 0) := by
    exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) v).continuousAt.tendsto.comp
      hlim
  have hdiff : Tendsto (fun t => meanPrediction X
      (coreParameters (fixedBatchState X y S opCost opRisk write t)) v -
        empiricalTarget y v) atTop (𝓝 0) := by
    convert hcoord using 1
    funext t
    exact meanPrediction_sub_empiricalTarget_eq_meanResidualTranspose
      X hX _ y hB v
  simpa using hdiff.add_const (empiricalTarget y v)

/-- Для одноэлементного батча это сходимость реального предсказания
для того одного заданного примера, а не для любого примера общего датасета. -/
theorem fixedBatch_meanPrediction_tendsto_empiricalTarget_batch_one
    (X : Fin 1 → Matrix (Fin n) (Fin n) ℝ) (hX : ∀ b, X b = 1)
    (y : Fin 1 → Fin n) (S : TrainState n a r c k) (opCost opRisk : ℝ)
    (write : Option (Σ _ : ℕ, Fin c → ℝ)) :
    Tendsto (fun t => softDef (ceLogits (X 0)
      (coreParameters (fixedBatchState X y S opCost opRisk write t))))
      atTop (𝓝 ((Pi.single (y 0) (1 : ℝ) : Fin n → ℝ))) := by
  have hpred : (fun t => softDef (ceLogits (X 0)
      (coreParameters (fixedBatchState X y S opCost opRisk write t)))) =
      (fun t => meanPrediction X
        (coreParameters (fixedBatchState X y S opCost opRisk write t))) := by
    funext t v
    simp [meanPrediction]
  have htarget : (Pi.single (y 0) (1 : ℝ) : Fin n → ℝ) = empiricalTarget y := by
    funext v
    simp [empiricalTarget]
  rw [hpred, htarget]
  exact fixedBatch_meanPrediction_tendsto_empiricalTarget X hX y S opCost opRisk
    write (by norm_num)

end Hagi.Contracts.IdentityMomentConvergence
