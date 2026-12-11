import Hagi.Model.CEDescent
import Hagi.Probability.FiniteFamilyConfidenceEmpirical
import Hagi.Model.BatchCEDescent

/-!
# Фиксаторы BatchCEDescentFixtures

Пробы `mixedFeatures`/`sameZeroLabels`: сокращение, нулевое выравнивание, сохранение loss, спуск.
-/

set_option relaxedAutoImplicit false

open scoped Matrix
open InnerProductSpace

namespace Hagi.Model.BatchCEDescent

/-- Две копии единичных признаков, только как конечная алгебраическая проба. -/
abbrev mixedFeatures : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 1

/-- Подлинно смешанная по меткам выборка `[0, 1]`, а не свидетель с общими метками. -/
def mixedLabels : Fin 2 → Fin 2 := fun i => if i = 0 then 0 else 1

/-- У пустых батчей raw loss и все коэффициенты равны нулю по соглашению Lean о
делении; они не входят в утверждение о спуске при положительном диапазоне. -/
theorem empty_batch_convention {V : Type} [Fintype V] {d : ℕ}
    (X : Fin 0 → Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (y : Fin 0 → V) :
    batchLoss X θ y = 0 ∧ batchMeanDirection X θ y = 0 ∧
      batchAlignment X θ y = 0 ∧ batchRangeSquare X θ y = 0 ∧
      batchSafeStep X θ y = 0 ∧ batchNextParameters X θ y = θ := by
  have hR : batchRangeSquare X θ y = 0 := by
    simp [batchRangeSquare]
  refine ⟨?_, ?_, ?_, hR, ?_, ?_⟩
  · simp [batchLoss, Hagi.Probability.FiniteFamilyConfidence.empiricalMean]
  · apply PiLp.ext
    intro j
    simp [batchMeanDirection_ofLp]
  · simp [batchAlignment, meanResidualTranspose]
  · exact batchSafeStep_of_rangeSquare_eq_zero X θ y hR
  · exact batchNextParameters_eq_of_rangeSquare_eq_zero X θ y hR

/-- При нулевых параметрах два собственных направления в точности сокращаются. -/
theorem mixed_own_directions_cancel :
    ceDirection (mixedFeatures 0) 0 (mixedLabels 0) +
      ceDirection (mixedFeatures 1) 0 (mixedLabels 1) = 0 := by
  apply PiLp.ext
  intro j
  fin_cases j <;>
    norm_num [mixedFeatures, mixedLabels, ceDirection, residualTranspose,
      ceResidual, ceLogits, Hagi.Prelude.softDef,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Нулём является общее среднее направление, а не собственные направления. -/
theorem mixed_meanDirection_eq_zero :
    batchMeanDirection mixedFeatures 0 mixedLabels = 0 := by
  apply PiLp.ext
  intro j
  fin_cases j <;>
    norm_num [batchMeanDirection, mixedFeatures, mixedLabels, ceDirection,
      residualTranspose, ceResidual, ceLogits, Hagi.Prelude.softDef,
      Hagi.Prelude.softDef, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem mixed_alignment_eq_zero :
    batchAlignment mixedFeatures 0 mixedLabels = 0 := by
  norm_num [batchAlignment, meanResidualTranspose, mixedFeatures, mixedLabels,
    residualTranspose, ceResidual, ceLogits, Hagi.Prelude.softDef,
    Hagi.Prelude.softDef, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Среднее арифметическое квадратов диапазонов равно нулю потому, что общее
направление равно нулю, а не потому, что каждый остаточный градиент был нулём. -/
theorem mixed_rangeSquare_eq_zero :
    batchRangeSquare mixedFeatures 0 mixedLabels = 0 := by
  simp [batchRangeSquare, dirRange, ceLogits, mixed_meanDirection_eq_zero,
    Matrix.mulVec, dotProduct]

theorem mixed_safeStep_eq_zero :
    batchSafeStep mixedFeatures 0 mixedLabels = 0 :=
  batchSafeStep_of_rangeSquare_eq_zero _ _ _ mixed_rangeSquare_eq_zero

theorem mixed_nextParameters_eq_zero :
    batchNextParameters mixedFeatures 0 mixedLabels = 0 :=
  batchNextParameters_eq_of_rangeSquare_eq_zero _ _ _ mixed_rangeSquare_eq_zero

/-- Каждый начальный двухклассовый CE в точности равен `log 2`. -/
theorem identity_CE_zero_parameters (t : Fin 2) :
    Hagi.ceOneHot t (ceLogits (1 : Matrix (Fin 2) (Fin 2) ℝ) 0) =
      Real.log 2 := by
  fin_cases t <;>
    norm_num [ceLogits, Hagi.ceOneHot, Hagi.Core.lse, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]

/-- Среднее по смешанным меткам остаётся в точности `log 2` после общего безопасного шага. -/
theorem mixed_batchLoss_before_eq_log_two :
    batchLoss mixedFeatures 0 mixedLabels = Real.log 2 := by
  norm_num [batchLoss, Hagi.Probability.FiniteFamilyConfidence.empiricalMean,
    Fin.sum_univ_two, mixedFeatures, mixedLabels,
    identity_CE_zero_parameters]

theorem mixed_batchLoss_after_eq_log_two :
    batchLoss mixedFeatures (batchNextParameters mixedFeatures 0 mixedLabels)
      mixedLabels = Real.log 2 := by
  rw [batchNextParameters_eq_of_rangeSquare_eq_zero _ _ _
    mixed_rangeSquare_eq_zero]
  exact mixed_batchLoss_before_eq_log_two

theorem mixed_batchLoss_preserved :
    batchLoss mixedFeatures (batchNextParameters mixedFeatures 0 mixedLabels)
      mixedLabels = batchLoss mixedFeatures 0 mixedLabels :=
  batchLoss_batchNext_eq_of_rangeSquare_eq_zero _ _ _ mixed_rangeSquare_eq_zero

/-- Прежний безопасный шаг с нулевой целью — по-прежнему ненулевое обновление параметров. -/
theorem old_target_zero_next :
    ceNextParameters (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
        (safeStepSize (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0) =
      WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (1 : ℝ) / 4 else -1 / 4) := by
  rw [identityTwoClass_safeStepSize_test]
  apply PiLp.ext
  intro i
  fin_cases i <;>
    norm_num [ceNextParameters, ceDirection, residualTranspose, ceResidual,
      ceLogits, Hagi.Prelude.softDef, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]

/-- Прежнее обновление с одной целью увеличивает среднее арифметическое raw loss по
смешанным меткам — ровно тот сбой, которого избегает обнуление общего направления. -/
theorem old_singleTarget_mixed_increases :
    batchLoss mixedFeatures 0 mixedLabels <
      batchLoss mixedFeatures
        (ceNextParameters (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
          (safeStepSize (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0)) mixedLabels := by
  rw [old_target_zero_next, mixed_batchLoss_before_eq_log_two]
  norm_num [batchLoss, Hagi.Probability.FiniteFamilyConfidence.empiricalMean,
    Fin.sum_univ_two, mixedFeatures, mixedLabels, ceLogits,
    Hagi.ceOneHot, Hagi.Core.lse, Matrix.mulVec, dotProduct, Matrix.one_apply]
  have hpos : (1 / 4 : ℝ) + 1 < Real.exp (1 / 4 : ℝ) :=
    Real.add_one_lt_exp (show (1 / 4 : ℝ) ≠ 0 by norm_num)
  have hnonneg : (-1 / 4 : ℝ) + 1 ≤ Real.exp (-1 / 4 : ℝ) :=
    Real.add_one_le_exp (-1 / 4)
  have hsum : (2 : ℝ) < Real.exp (1 / 4 : ℝ) + Real.exp (-1 / 4 : ℝ) := by
    nlinarith
  have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) hsum
  linarith

/-- Вторая проба на двух образцах с общими метками делает теорему о строгом батче
явно непустой; она дополняет, а не заменяет приведённый выше контрпример со
смешанным нулевым направлением. -/
def sameZeroLabels : Fin 2 → Fin 2 := fun _ => 0

theorem sameZero_alignment :
    batchAlignment mixedFeatures 0 sameZeroLabels = 1 / 2 := by
  norm_num [batchAlignment, meanResidualTranspose, mixedFeatures,
    sameZeroLabels, residualTranspose, ceResidual, ceLogits,
    Hagi.Prelude.softDef, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

theorem sameZero_rangeSquare :
    batchRangeSquare mixedFeatures 0 sameZeroLabels = 4 := by
  norm_num [batchRangeSquare, batchMeanDirection, dirRange, mixedFeatures,
    sameZeroLabels, ceDirection, residualTranspose, ceResidual, ceLogits,
    Hagi.Prelude.softDef, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

theorem sameZero_rangeSquare_pos :
    0 < batchRangeSquare mixedFeatures 0 sameZeroLabels := by
  rw [sameZero_rangeSquare]
  norm_num

theorem sameZero_safeStep :
    batchSafeStep mixedFeatures 0 sameZeroLabels = 1 / 2 := by
  rw [batchSafeStep, sameZero_rangeSquare, sameZero_alignment]
  norm_num

theorem sameZero_batchLoss_before :
    batchLoss mixedFeatures 0 sameZeroLabels = Real.log 2 := by
  norm_num [batchLoss, Hagi.Probability.FiniteFamilyConfidence.empiricalMean,
    Fin.sum_univ_two, mixedFeatures, sameZeroLabels,
    identity_CE_zero_parameters]

theorem sameZero_batchLoss_descent :
    batchLoss mixedFeatures
      (batchNextParameters mixedFeatures 0 sameZeroLabels) sameZeroLabels <
      batchLoss mixedFeatures 0 sameZeroLabels :=
  batchLoss_safeStep_lt _ _ _ sameZero_rangeSquare_pos

theorem sameZero_batchLoss_after_lt_log_two :
    batchLoss mixedFeatures
      (batchNextParameters mixedFeatures 0 sameZeroLabels) sameZeroLabels <
      Real.log 2 := by
  rw [← sameZero_batchLoss_before]
  exact sameZero_batchLoss_descent

/-! Общее окно полуотступа вычисляется до любого необязательного ограничения. -/


end Hagi.Model.BatchCEDescent
