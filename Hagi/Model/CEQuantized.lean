/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Model.CEDescent
import Hagi.Runtime.TernaryExact

/-!
# Оценки качества для шагов cross-entropy с тернарным квантованием

Для конечного непустого носителя классов one-hot cross-entropy меняется не
более чем на удвоенную равномерную оценку изменения логитов. В сочетании с
реальным насыщающимся тернарным квантователем это даёт два сертификата:
штраф за наблюдаемое смещение логитов и структурный штраф, использующий
доказанный бюджет квадратичной ошибки квантования. Их минимум
используется только после того, как сертифицированы обе ветви.

Это конечные оценки качества после обучения. Они ничего не утверждают о
размере метаданных, точности на валидации, обобщающей способности или
оптимальной архитектуре модели.
-/

set_option relaxedAutoImplicit false

open scoped Matrix

namespace Hagi.Model.CEQuantized

/-- One-hot cross-entropy является `2`-липшицевой при равномерной оценке
изменения всех логитов. Доказательство использует только монотонность
exp/log и координату целевого класса. -/
theorem ceOneHot_le_of_abs_sub_le {V : Type} [Fintype V] [Nonempty V]
    (t : V) (z y : V → ℝ) (r : ℝ)
    (h : ∀ v, |z v - y v| ≤ r) :
    Hagi.ceOneHot t z ≤ Hagi.ceOneHot t y + 2 * r := by
  have hzy : ∀ v, z v ≤ y v + r := by
    intro v
    have habs := h v
    have hself := le_abs_self (z v - y v)
    linarith
  have hexp : (∑ v, Real.exp (z v)) ≤ ∑ v, Real.exp (y v + r) := by
    apply Finset.sum_le_sum
    intro v _hv
    exact Real.exp_le_exp.mpr (hzy v)
  have hsum : (∑ v, Real.exp (y v + r)) =
      Real.exp r * ∑ v, Real.exp (y v) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _hv
    rw [Real.exp_add, mul_comm]
  have hlog := Real.log_le_log (Hagi.Core.exp_sum_pos z) hexp
  rw [hsum, Real.log_mul (Real.exp_ne_zero r)
    (ne_of_gt (Hagi.Core.exp_sum_pos y)), Real.log_exp] at hlog
  have ht : y t - z t ≤ r := by
    have habs := h t
    rw [abs_sub_comm] at habs
    have hself := le_abs_self (y t - z t)
    linarith
  unfold Hagi.ceOneHot Hagi.Core.lse
  linarith

/-- Покоординатное применение реального насыщающегося тернарного
квантователя на евклидовом носителе параметров. -/
noncomputable def ternaryCEParameters {d : ℕ} (s : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j => Hagi.Runtime.qTern s (w.ofLp j))

/-- Наблюдаемый штраф равен удвоенной фактической сумме модулей изменений
логитов после квантования `w`. -/
noncomputable def ceQuantObservedPenalty {V : Type} [Fintype V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (s : ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * ∑ v, |ceLogits X (ternaryCEParameters s w) v - ceLogits X w v|

/-- Структурный штраф сочетает конечную сумму модулей признаков с учётом
насыщения бюджетом квадратичной ошибки для реального квантователя. -/
noncomputable def ceQuantStructuralPenalty {V : Type} [Fintype V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (s : ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * (∑ v, ∑ j, |X v j|) *
    Real.sqrt ((d : ℝ) * (s / 2) ^ 2 + Hagi.Runtime.satTail s w.ofLp)

/-- Сертификат по наблюдаемому смещению логитов, верный для каждого
вещественного масштаба (включая нулевой и отрицательные масштабы). -/
theorem ceOneHot_ternary_le_observed {V : Type} [Fintype V] [Nonempty V]
    {d : ℕ} (X : Matrix V (Fin d) ℝ) (t : V) (s : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    Hagi.ceOneHot t (ceLogits X (ternaryCEParameters s w)) ≤
      Hagi.ceOneHot t (ceLogits X w) + ceQuantObservedPenalty X s w := by
  unfold ceQuantObservedPenalty
  apply ceOneHot_le_of_abs_sub_le
  intro v
  exact Finset.single_le_sum
    (fun u _hu => abs_nonneg
      (ceLogits X (ternaryCEParameters s w) u - ceLogits X w u))
    (Finset.mem_univ v)

/-- Каждая координата ошибки туда-обратно ограничена общим бюджетом
квадратного корня. Ориентация здесь намеренно `w - qTern`. -/
private theorem abs_qTern_sub_le_sqrt_sum {d : ℕ} (s : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    |Hagi.Runtime.qTern s (w.ofLp j) - w.ofLp j| ≤
      Real.sqrt (∑ k, (w.ofLp k - Hagi.Runtime.qTern s (w.ofLp k)) ^ 2) := by
  rw [abs_sub_comm, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum
    (fun k _hk => sq_nonneg
      (w.ofLp k - Hagi.Runtime.qTern s (w.ofLp k)))
    (Finset.mem_univ j)

/-- Алгебра ошибок признаков для одного логита. Никакая матричная норма и
никакая посылка о попадании в диапазон не вводится. -/
private theorem abs_ceLogits_ternary_sub_le {V : Type} [Fintype V]
    {d : ℕ} (X : Matrix V (Fin d) ℝ) (s : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (v : V) :
    |ceLogits X (ternaryCEParameters s w) v - ceLogits X w v| ≤
      (∑ u, ∑ j, |X u j|) *
        Real.sqrt (∑ j, (w.ofLp j - Hagi.Runtime.qTern s (w.ofLp j)) ^ 2) := by
  have hdiff :
      ceLogits X (ternaryCEParameters s w) v - ceLogits X w v =
        ∑ j, X v j * (Hagi.Runtime.qTern s (w.ofLp j) - w.ofLp j) := by
    change (∑ j, X v j * Hagi.Runtime.qTern s (w.ofLp j)) -
      (∑ j, X v j * w.ofLp j) = _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _hj
    ring
  have hA : (∑ j, |X v j|) ≤ ∑ u, ∑ j, |X u j| := by
    exact Finset.single_le_sum
      (fun u _hu => Finset.sum_nonneg (fun j _hj => abs_nonneg (X u j)))
      (Finset.mem_univ v)
  rw [hdiff]
  calc
    |∑ j, X v j * (Hagi.Runtime.qTern s (w.ofLp j) - w.ofLp j)| ≤
        ∑ j, |X v j * (Hagi.Runtime.qTern s (w.ofLp j) - w.ofLp j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |X v j| * |Hagi.Runtime.qTern s (w.ofLp j) - w.ofLp j| := by
      apply Finset.sum_congr rfl
      intro j _hj
      rw [abs_mul]
    _ ≤ ∑ j, |X v j| *
        Real.sqrt (∑ k, (w.ofLp k - Hagi.Runtime.qTern s (w.ofLp k)) ^ 2) := by
      apply Finset.sum_le_sum
      intro j _hj
      exact mul_le_mul_of_nonneg_left (abs_qTern_sub_le_sqrt_sum s w j)
        (abs_nonneg (X v j))
    _ = (∑ j, |X v j|) *
        Real.sqrt (∑ k, (w.ofLp k - Hagi.Runtime.qTern s (w.ofLp k)) ^ 2) := by
      rw [Finset.sum_mul]
    _ ≤ (∑ u, ∑ j, |X u j|) *
        Real.sqrt (∑ k, (w.ofLp k - Hagi.Runtime.qTern s (w.ofLp k)) ^ 2) :=
      mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg _)

/-- Структурный сертификат с учётом насыщения. Его единственная посылка о
квантователе — положительный масштаб; насыщение учтено в `satTail`. -/
theorem ceOneHot_ternary_le_structural {V : Type} [Fintype V] [Nonempty V]
    {d : ℕ} (X : Matrix V (Fin d) ℝ) (t : V) (s : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (hs : 0 < s) :
    Hagi.ceOneHot t (ceLogits X (ternaryCEParameters s w)) ≤
      Hagi.ceOneHot t (ceLogits X w) + ceQuantStructuralPenalty X s w := by
  have hA : 0 ≤ ∑ u, ∑ j, |X u j| :=
    Finset.sum_nonneg (fun u _hu => Finset.sum_nonneg
      (fun j _hj => abs_nonneg (X u j)))
  unfold ceQuantStructuralPenalty
  rw [mul_assoc]
  apply ceOneHot_le_of_abs_sub_le
  intro v
  exact (abs_ceLogits_ternary_sub_le X s w v).trans
    (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (Hagi.Runtime.ternary_split_le s hs w.ofLp)) hA)

/-- Сертифицированный штраф — более точная из двух доказанных оценок сверху. -/
noncomputable def ceQuantPenalty {V : Type} [Fintype V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d)) (s : ℝ) : ℝ :=
  min (ceQuantObservedPenalty X s w) (ceQuantStructuralPenalty X s w)

/-- Минимум наблюдаемого и структурного штрафов также ограничивает
фактический прирост квантованной cross-entropy. -/
theorem ceOneHot_ternary_le_ceQuantPenalty {V : Type} [Fintype V]
    [Nonempty V] {d : ℕ} (X : Matrix V (Fin d) ℝ) (t : V) (s : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (hs : 0 < s) :
    Hagi.ceOneHot t (ceLogits X (ternaryCEParameters s w)) ≤
      Hagi.ceOneHot t (ceLogits X w) + ceQuantPenalty X w s := by
  by_cases h : ceQuantObservedPenalty X s w ≤ ceQuantStructuralPenalty X s w
  · rw [ceQuantPenalty, min_eq_left h]
    exact ceOneHot_ternary_le_observed X t s w
  · have h' : ceQuantStructuralPenalty X s w ≤ ceQuantObservedPenalty X s w :=
      le_of_not_ge h
    rw [ceQuantPenalty, min_eq_right h']
    exact ceOneHot_ternary_le_structural X t s w hs

/-- Если сертифицированный штраф за квантование меньше точного остатка
безопасного шага `CEDescent`, реальное тернарное квантование сохраняет
строгое убывание cross-entropy. -/
theorem ceOneHot_ternary_safeStep_lt {V : Type} [Fintype V] [Nonempty V]
    {d : ℕ} (X : Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (t : V) (s : ℝ) (hs : 0 < s) (hr : 0 < ceStepRange X θ t)
    (hp : ceQuantPenalty X
        (ceNextParameters X θ t (safeStepSize X θ t)) s <
      2 * (ceAlignment X θ t) ^ 2 / (ceStepRange X θ t) ^ 2) :
    Hagi.ceOneHot t (ceLogits X (ternaryCEParameters s
      (ceNextParameters X θ t (safeStepSize X θ t)))) <
      Hagi.ceOneHot t (ceLogits X θ) := by
  have hquant := ceOneHot_ternary_le_ceQuantPenalty X t s
    (ceNextParameters X θ t (safeStepSize X θ t)) hs
  have hsafe := ceOneHot_safeStep_le_residual X θ t hr
  change Hagi.ceOneHot t (ceLogits X
    (ceNextParameters X θ t (safeStepSize X θ t))) ≤ _ at hsafe
  linarith

/-- Нулевые признаки обращают в ноль оба штрафа, а значит, и их минимум.
Это покрывает и нульмерный носитель признаков. -/
theorem ceQuantPenalty_zeroMatrix {V : Type} [Fintype V] {d : ℕ}
    (s : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    ceQuantPenalty (0 : Matrix V (Fin d) ℝ) w s = 0 := by
  have hobs : ceQuantObservedPenalty (0 : Matrix V (Fin d) ℝ) s w = 0 := by
    simp [ceQuantObservedPenalty, ceLogits, Matrix.mulVec, dotProduct]
  have hstruct : 0 ≤ ceQuantStructuralPenalty (0 : Matrix V (Fin d) ℝ) s w := by
    unfold ceQuantStructuralPenalty
    positivity
  rw [ceQuantPenalty, hobs, min_eq_left hstruct]

/-- Тождество для двух классов, дополненное тремя намеренно нулевыми
столбцами признаков. Это малый невырожденный тестовый носитель, а не
утверждение о разреженности или оптимальности архитектуры. -/
def ceQuantWitnessFeatures : Matrix (Fin 2) (Fin 5) ℝ :=
  fun i j => if (i : ℕ) = (j : ℕ) then 1 else 0

/-- Свидетель имеет тот же ненулевой диапазон, что и тождество двух классов. -/
theorem ceQuantWitness_range :
    ceStepRange ceQuantWitnessFeatures 0 0 = 2 := by
  norm_num [ceStepRange, ceAlignment, residualTranspose, ceResidual,
    ceDirection, ceLogits, Hagi.Prelude.softDef,
    ceQuantWitnessFeatures, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Fin.sum_univ_succ]

/-- Свидетель имеет ненулевое выравнивание `1/2`. -/
theorem ceQuantWitness_alignment :
    ceAlignment ceQuantWitnessFeatures 0 0 = 1 / 2 := by
  norm_num [ceAlignment, residualTranspose, ceResidual, ceLogits,
    Hagi.Prelude.softDef, ceQuantWitnessFeatures,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_succ]

/-- Реальный безопасный следующий шаг `CEDescent`, полученный
раскрытием `ceNextParameters` и `safeStepSize`, — это указанный сырой
вектор. -/
theorem ceQuantWitness_safeSuccessor :
    (ceNextParameters ceQuantWitnessFeatures 0 0
      (safeStepSize ceQuantWitnessFeatures 0 0)).ofLp =
      ![1 / 4, -1 / 4, 0, 0, 0] := by
  have heta : safeStepSize ceQuantWitnessFeatures 0 0 = 1 / 2 := by
    rw [safeStepSize, ite_eq_right (by rw [ceQuantWitness_range]; norm_num),
      ceQuantWitness_alignment, ceQuantWitness_range]
    norm_num
  rw [heta]
  ext j
  fin_cases j <;>
    norm_num [ceNextParameters, ceDirection, residualTranspose, ceResidual,
      ceLogits, Hagi.Prelude.softDef,
      ceQuantWitnessFeatures, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_succ]

/-- При масштабе `1/4` реальный насыщающийся квантователь фиксирует каждую
координату вычисленного безопасного следующего шага. -/
theorem ceQuantWitness_ternaryCEParameters :
    ternaryCEParameters (1 / 4)
      (ceNextParameters ceQuantWitnessFeatures 0 0
        (safeStepSize ceQuantWitnessFeatures 0 0)) =
      ceNextParameters ceQuantWitnessFeatures 0 0
        (safeStepSize ceQuantWitnessFeatures 0 0) := by
  ext j
  change Hagi.Runtime.qTern (1 / 4)
    ((ceNextParameters ceQuantWitnessFeatures 0 0
      (safeStepSize ceQuantWitnessFeatures 0 0)).ofLp j) = _
  rw [ceQuantWitness_safeSuccessor]
  fin_cases j <;> norm_num [Hagi.Runtime.qTern, Hagi.Energy.roundTern]

/-- Точная представимость делает наблюдаемый штраф за смещение логитов
нулевым. -/
theorem ceQuantWitness_observedPenalty :
    ceQuantObservedPenalty ceQuantWitnessFeatures (1 / 4)
      (ceNextParameters ceQuantWitnessFeatures 0 0
        (safeStepSize ceQuantWitnessFeatures 0 0)) = 0 := by
  rw [ceQuantObservedPenalty, ceQuantWitness_ternaryCEParameters]
  simp

/-- Минимальный штраф равен нулю за счёт наблюдаемой ветви; оптимальность
структурной ветви по численным показателям не утверждается. -/
theorem ceQuantWitness_ceQuantPenalty :
    ceQuantPenalty ceQuantWitnessFeatures
      (ceNextParameters ceQuantWitnessFeatures 0 0
        (safeStepSize ceQuantWitnessFeatures 0 0)) (1 / 4) = 0 := by
  have hstruct : 0 ≤ ceQuantStructuralPenalty ceQuantWitnessFeatures (1 / 4)
      (ceNextParameters ceQuantWitnessFeatures 0 0
        (safeStepSize ceQuantWitnessFeatures 0 0)) := by
    unfold ceQuantStructuralPenalty
    positivity
  rw [ceQuantPenalty, ceQuantWitness_observedPenalty, min_eq_left hstruct]

/-- Строгая посылка безопасного шага выполнена, так как сертифицированный
по наблюдениям минимум равен нулю, а остаток равен `1/8`. -/
theorem ceQuantWitness_strict_margin :
    ceQuantPenalty ceQuantWitnessFeatures
      (ceNextParameters ceQuantWitnessFeatures 0 0
        (safeStepSize ceQuantWitnessFeatures 0 0)) (1 / 4) <
      2 * (ceAlignment ceQuantWitnessFeatures 0 0) ^ 2 /
        (ceStepRange ceQuantWitnessFeatures 0 0) ^ 2 := by
  rw [ceQuantWitness_ceQuantPenalty, ceQuantWitness_alignment,
    ceQuantWitness_range]
  norm_num

/-- Конкретизированное реальное квантованное убывание CE безопасного шага
для свидетельства `2 × 5`. -/
theorem ceQuantWitness_strict_descent :
    Hagi.ceOneHot 0 (ceLogits ceQuantWitnessFeatures
      (ternaryCEParameters (1 / 4)
        (ceNextParameters ceQuantWitnessFeatures 0 0
          (safeStepSize ceQuantWitnessFeatures 0 0)))) <
      Hagi.ceOneHot 0 (ceLogits ceQuantWitnessFeatures 0) := by
  apply ceOneHot_ternary_safeStep_lt ceQuantWitnessFeatures 0 0 (1 / 4)
  · norm_num
  · rw [ceQuantWitness_range]
    norm_num
  · exact ceQuantWitness_strict_margin

end Hagi.Model.CEQuantized
