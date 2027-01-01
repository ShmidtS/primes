/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Model.CEDescent
import Hagi.Probability.FiniteFamilyConfidenceEmpirical
import Hagi.Step.SafeQPStep
import Hagi.Step.ProjectionDescent
import Hagi.Model.CEGroupedScale
import Hagi.Model.BatchCEDescent

/-!
# BatchCEDescentDirection — направление и хвостовые сертификаты (P2-401)

Вторая половина `Hagi/Model/BatchCEDescent.lean` (было 1714 строк):
блок `BatchCEDescentDirection` и замыкающий блок namespace
`Hagi.Model.BatchCEDescent`.
-/


/-!
# BatchCEDescentDirection

Семейство безопасного шага в произвольном направлении: `batchDirectionSafeWindow`/`SafeEta`/`NextParameters`, маржи и сравнение с окном общего минимизатора.
-/


open scoped Matrix
open InnerProductSpace

namespace Hagi.Model.BatchCEDescent

/-- Отрицательное направленное действие влечёт положительный точный диапазон логитов CE. -/
theorem dirRange_pos_of_dirAction_neg {V : Type} [Fintype V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d)) (t : V)
    (D : EuclideanSpace ℝ (Fin d)) (hA : dirAction X θ t D < 0) :
    0 < dirRange X D := by
  by_contra hpos
  have hR : dirRange X D = 0 :=
    le_antisymm (le_of_not_gt hpos) (dirRange_nonneg _ _)
  have hzero := (dirRange_eq_zero_iff X D).mp hR
  have hA0 : dirAction X θ t D = 0 := by
    simp [dirAction, hzero]
  linarith

/-- Сертифицированное отрицательное действие на каждом образце исключает и нулевой
направление параметров без каких-либо гипотез о выпуклой оболочке или минимизаторе. -/
theorem batchDirection_ne_zero_of_forall_dirAction_neg
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) [Nonempty (Fin B)]
    (hneg : ∀ b, dirAction (X b) θ (y b) D < 0) : D ≠ 0 := by
  let b0 : Fin B := Classical.choice (inferInstance : Nonempty (Fin B))
  intro hD
  have hA := hneg b0
  rw [dirAction_eq_inner, hD, inner_zero_right] at hA
  exact (lt_irrefl 0) hA

/-- Свободное от конфликтов окно для произвольного направления, использующее каждое точное
отрицательное направленное действие CE как его маржу.  Знаменатель кривизны —
`‖D‖²`, поэтому нормировка обобщённого SafeQP даёт точный порог CE. -/
noncomputable def batchDirectionSafeWindow {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) [Nonempty (Fin B)] : ℝ :=
  Hagi.Step.safeqpEtaMaxConflictFree
    (fun b => -dirAction (X b) θ (y b) D)
    (fun b => (dirRange (X b) D) ^ 2 / (4 * ‖D‖ ^ 2))
    D

/-- Окно произвольного направления положительно при поточечном сертификате
отрицательной производной CE. -/
theorem batchDirectionSafeWindow_pos {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) [Nonempty (Fin B)]
    (hneg : ∀ b, dirAction (X b) θ (y b) D < 0) :
    0 < batchDirectionSafeWindow X θ y D := by
  have hD := batchDirection_ne_zero_of_forall_dirAction_neg X θ y D hneg
  unfold batchDirectionSafeWindow
  apply Hagi.Step.safeqpEtaMaxConflictFree_pos
  · intro b
    exact div_pos (sq_pos_of_pos (dirRange_pos_of_dirAction_neg
      (X b) θ (y b) D (hneg b)))
      (mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hD)))
  · intro b
    exact neg_pos.mpr (hneg b)
  · exact hD

/-- Каждый порог SafeQP для сырого градиента — в точности порог мажоризатора CE
для произвольного направления; два множителя квадрата нормы сокращаются. -/
theorem batchDirectionSafeWindow_le_threshold {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) [Nonempty (Fin B)]
    (hneg : ∀ b, dirAction (X b) θ (y b) D < 0) (b : Fin B) :
    batchDirectionSafeWindow X θ y D ≤
      8 * (-dirAction (X b) θ (y b) D) / (dirRange (X b) D) ^ 2 := by
  have hraw := ((Hagi.Step.le_safeqpEtaMaxConflictFree_iff
    (fun b => -dirAction (X b) θ (y b) D)
    (fun b => (dirRange (X b) D) ^ 2 / (4 * ‖D‖ ^ 2)) D).mp
      (le_refl (batchDirectionSafeWindow X θ y D))).2 b
  have hD := batchDirection_ne_zero_of_forall_dirAction_neg X θ y D hneg
  have hN : ‖D‖ ^ 2 ≠ 0 :=
    ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hD))
  have hR : (dirRange (X b) D) ^ 2 ≠ 0 :=
    ne_of_gt (sq_pos_of_pos
      (dirRange_pos_of_dirAction_neg (X b) θ (y b) D (hneg b)))
  unfold batchDirectionSafeWindow
  calc
    Hagi.Step.safeqpEtaMaxConflictFree
        (fun b => -dirAction (X b) θ (y b) D)
        (fun b => (dirRange (X b) D) ^ 2 / (4 * ‖D‖ ^ 2)) D ≤
      2 * (-dirAction (X b) θ (y b) D) /
        ((dirRange (X b) D) ^ 2 / (4 * ‖D‖ ^ 2) * ‖D‖ ^ 2) := hraw
    _ = 8 * (-dirAction (X b) θ (y b) D) / (dirRange (X b) D) ^ 2 := by
      field_simp [hN, hR]
      ring

/-- Половина сертифицированного окна произвольного направления.  Тотализированное значение
равно нулю, если только батч не непуст и каждая направленная производная CE не
строго отрицательна. -/
noncomputable def batchDirectionSafeEta {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if hcert : Nonempty (Fin B) ∧
      ∀ b, dirAction (X b) θ (y b) D < 0 then
    letI := hcert.1
    batchDirectionSafeWindow X θ y D / 2
  else 0

/-- На сертифицированной ветке выбранный шаг — в точности половина окна. -/
theorem batchDirectionSafeEta_of_neg {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) [Nonempty (Fin B)]
    (hneg : ∀ b, dirAction (X b) θ (y b) D < 0) :
    batchDirectionSafeEta X θ y D = batchDirectionSafeWindow X θ y D / 2 := by
  classical
  have hcert : Nonempty (Fin B) ∧
      ∀ b, dirAction (X b) θ (y b) D < 0 := ⟨inferInstance, hneg⟩
  rw [batchDirectionSafeEta, dite_eq_left hcert]

/-- Положительность тотализированного шага — это в точности полный сертификат.  В
частности, пустой батч не может за счёт пустого выполнения универсального условия
дать положительный шаг. -/
theorem batchDirectionSafeEta_pos_iff {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) :
    0 < batchDirectionSafeEta X θ y D ↔
      Nonempty (Fin B) ∧ ∀ b, dirAction (X b) θ (y b) D < 0 := by
  classical
  constructor
  · intro heta
    by_contra hcert
    have hzero : batchDirectionSafeEta X θ y D = 0 := by
      simp [batchDirectionSafeEta, hcert]
    linarith
  · intro hcert
    let _ : Nonempty (Fin B) := hcert.1
    rw [batchDirectionSafeEta_of_neg X θ y D hcert.2]
    exact half_pos (batchDirectionSafeWindow_pos X θ y D hcert.2)

/-- Невыполнение любого из конъюнктов выбирает точный нулевой шаг. -/
theorem batchDirectionSafeEta_eq_zero {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d))
    (hcert : ¬ (Nonempty (Fin B) ∧
      ∀ b, dirAction (X b) θ (y b) D < 0)) :
    batchDirectionSafeEta X θ y D = 0 := by
  classical
  simp [batchDirectionSafeEta, hcert]

theorem batchDirectionSafeEta_nonneg {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) :
    0 ≤ batchDirectionSafeEta X θ y D := by
  by_cases hcert : Nonempty (Fin B) ∧
      ∀ b, dirAction (X b) θ (y b) D < 0
  · exact ((batchDirectionSafeEta_pos_iff X θ y D).2 hcert).le
  · rw [batchDirectionSafeEta_eq_zero X θ y D hcert]

@[simp] theorem batchDirectionSafeEta_empty {V : Type} [Fintype V] {d : ℕ}
    (X : Fin 0 → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin 0 → V) (D : EuclideanSpace ℝ (Fin d)) :
    batchDirectionSafeEta X θ y D = 0 := by
  simp [batchDirectionSafeEta]

/-- Половина конечного окна строго ниже точного порога квадратичного спуска CE
каждого образца. -/
theorem batchDirectionSafeEta_lt_threshold {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) [Nonempty (Fin B)]
    (hneg : ∀ b, dirAction (X b) θ (y b) D < 0) (b : Fin B) :
    batchDirectionSafeEta X θ y D <
      8 * (-dirAction (X b) θ (y b) D) / (dirRange (X b) D) ^ 2 := by
  rw [batchDirectionSafeEta_of_neg X θ y D hneg]
  have hwindow := batchDirectionSafeWindow_pos X θ y D hneg
  have hle := batchDirectionSafeWindow_le_threshold X θ y D hneg b
  have hR : 0 < (dirRange (X b) D) ^ 2 :=
    sq_pos_of_pos (dirRange_pos_of_dirAction_neg (X b) θ (y b) D (hneg b))
  have hthreshold : 0 < 8 * (-dirAction (X b) θ (y b) D) /
      (dirRange (X b) D) ^ 2 :=
    div_pos (mul_pos (by norm_num) (neg_pos.mpr (hneg b))) hR
  linarith

/-- Обновление параметров вдоль произвольного направления с его тотализированным
сертифицированным шагом. -/
noncomputable def batchDirectionNextParameters {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  alongNext θ D (batchDirectionSafeEta X θ y D)

/-- Без полного сертификата обновление по направлению сохраняет фактические
параметры модели; это ничего не говорит о других полях состояния обучения. -/
theorem batchDirectionNextParameters_eq_zero
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d))
    (hcert : ¬ (Nonempty (Fin B) ∧
      ∀ b, dirAction (X b) θ (y b) D < 0)) :
    batchDirectionNextParameters X θ y D = θ := by
  rw [batchDirectionNextParameters,
    batchDirectionSafeEta_eq_zero X θ y D hcert, alongNext_zero]

@[simp] theorem batchDirectionNextParameters_empty
    {V : Type} [Fintype V] {d : ℕ}
    (X : Fin 0 → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin 0 → V) (D : EuclideanSpace ℝ (Fin d)) :
    batchDirectionNextParameters X θ y D = θ := by
  rw [batchDirectionNextParameters, batchDirectionSafeEta_empty, alongNext_zero]

/-- Точный полный квадратичный остаток при произвольном заданном eta.  Это
остаток мажоризатора, а не точная фактическая разность CE. -/
noncomputable def batchDirectionQuadraticMargin {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) (eta : ℝ) (b : Fin B) : ℝ :=
  eta * (-dirAction (X b) θ (y b) D) - (eta * dirRange (X b) D) ^ 2 / 8

/-- При любом eta внутри половины порога образца его полулинейная маржа не
больше полного квадратичного остатка.  Положительный диапазон поставляется
реальным сертификатом отрицательной производной в месте вызова. -/
theorem halfAction_le_quadraticMargin_of_le_threshold
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) (eta : ℝ) (b : Fin B)
    (heta : 0 ≤ eta) (hR : 0 < dirRange (X b) D)
    (hbound : eta ≤ 4 * (-dirAction (X b) θ (y b) D) /
      (dirRange (X b) D) ^ 2) :
    eta * (-dirAction (X b) θ (y b) D) / 2 ≤
      batchDirectionQuadraticMargin X θ y D eta b := by
  have hscaled : eta * (dirRange (X b) D) ^ 2 ≤
      4 * (-dirAction (X b) θ (y b) D) :=
    (le_div_iff₀ (sq_pos_of_pos hR)).mp hbound
  have hmul := mul_le_mul_of_nonneg_left hscaled heta
  unfold batchDirectionQuadraticMargin
  nlinarith

/-- Точная локальная маржа CE каждого образца, даваемая шагом в половину окна.
Это математическая нижняя оценка гарантированного падения, а не физическая
стоимость, эмпирическая скорость или скидка на всю траекторию. -/
noncomputable def batchDirectionMargin {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) (b : Fin B) : ℝ :=
  batchDirectionSafeEta X θ y D * (-dirAction (X b) θ (y b) D) / 2

/-- Локальная маржа неотрицательна даже без полного сертификата:
на этой ветке тотализированный шаг равен нулю. -/
theorem batchDirectionMargin_nonneg {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) (b : Fin B) :
    0 ≤ batchDirectionMargin X θ y D b := by
  by_cases hcert : Nonempty (Fin B) ∧
      ∀ b, dirAction (X b) θ (y b) D < 0
  · exact div_nonneg
      (mul_nonneg (batchDirectionSafeEta_nonneg X θ y D)
        (neg_nonneg.mpr (hcert.2 b).le)) (by norm_num)
  · simp [batchDirectionMargin, batchDirectionSafeEta_eq_zero X θ y D hcert]

/-- Полный сертификат отрицательной производной делает каждую локальную маржу
строго положительной. -/
theorem batchDirectionMargin_pos_of_neg {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) [Nonempty (Fin B)]
    (hneg : ∀ b, dirAction (X b) θ (y b) D < 0) (b : Fin B) :
    0 < batchDirectionMargin X θ y D b := by
  have heta := (batchDirectionSafeEta_pos_iff X θ y D).2 ⟨inferInstance, hneg⟩
  exact div_pos (mul_pos heta (neg_pos.mpr (hneg b))) (by norm_num)

/-- Каждое обновление в произвольном направлении уменьшает фактический CE каждого образца
по крайней мере на его точную локальную маржу.  Без полного сертификата исчезают и шаг, и
маржа, поэтому в формулировке не нужна условная посылка. -/
theorem ceOneHot_batchDirectionNextParameters_le_margin
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) (b : Fin B) :
    Hagi.ceOneHot (y b)
        (ceLogits (X b) (batchDirectionNextParameters X θ y D)) ≤
      Hagi.ceOneHot (y b) (ceLogits (X b) θ) -
        batchDirectionMargin X θ y D b := by
  by_cases hcert : Nonempty (Fin B) ∧
      ∀ b, dirAction (X b) θ (y b) D < 0
  · let _ : Nonempty (Fin B) := hcert.1
    let _ : Nonempty V := ⟨y b⟩
    have heta := batchDirectionSafeEta_nonneg X θ y D
    have hR := dirRange_pos_of_dirAction_neg (X b) θ (y b) D (hcert.2 b)
    have hwindow := batchDirectionSafeWindow_le_threshold X θ y D hcert.2 b
    have heta_le : batchDirectionSafeEta X θ y D ≤
        4 * (-dirAction (X b) θ (y b) D) / (dirRange (X b) D) ^ 2 := by
      rw [batchDirectionSafeEta_of_neg X θ y D hcert.2]
      calc
        batchDirectionSafeWindow X θ y D / 2 ≤
            (8 * (-dirAction (X b) θ (y b) D) / (dirRange (X b) D) ^ 2) / 2 :=
          div_le_div_of_nonneg_right hwindow (by norm_num)
        _ = 4 * (-dirAction (X b) θ (y b) D) / (dirRange (X b) D) ^ 2 := by ring
    have hmargin := halfAction_le_quadraticMargin_of_le_threshold
      X θ y D (batchDirectionSafeEta X θ y D) b heta hR heta_le
    have hbase := ceOneHot_alongNext_le (X b) θ D (y b) heta
    rw [← batchDirectionNextParameters] at hbase
    unfold batchDirectionQuadraticMargin at hmargin
    unfold batchDirectionMargin
    linarith
  · rw [batchDirectionNextParameters_eq_zero X θ y D hcert]
    simp [batchDirectionMargin, batchDirectionSafeEta_eq_zero X θ y D hcert]

/-- Loss арифметического среднего уменьшается по крайней мере на арифметическое среднее тех же
точных локальных марж.  Конвенция Lean для нулевого знаменателя обрабатывает
пустой батч без введения посылки о ненулевом батче. -/
theorem batchLoss_batchDirectionNextParameters_le_margin_sum
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) :
    batchLoss X (batchDirectionNextParameters X θ y D) y ≤
      batchLoss X θ y - (∑ b, batchDirectionMargin X θ y D b) / (B : ℝ) := by
  have hsum : (∑ b, Hagi.ceOneHot (y b)
        (ceLogits (X b) (batchDirectionNextParameters X θ y D))) ≤
      ∑ b, (Hagi.ceOneHot (y b) (ceLogits (X b) θ) -
        batchDirectionMargin X θ y D b) :=
    Finset.sum_le_sum (fun b _hb =>
      ceOneHot_batchDirectionNextParameters_le_margin X θ y D b)
  have hdiv := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg B)
  unfold batchLoss Hagi.Probability.FiniteFamilyConfidence.empiricalMean
  calc
    (∑ b, Hagi.ceOneHot (y b)
        (ceLogits (X b) (batchDirectionNextParameters X θ y D))) / (B : ℝ) ≤
      (∑ b, (Hagi.ceOneHot (y b) (ceLogits (X b) θ) -
        batchDirectionMargin X θ y D b)) / (B : ℝ) := hdiv
    _ = (∑ b, Hagi.ceOneHot (y b) (ceLogits (X b) θ)) / (B : ℝ) -
        (∑ b, batchDirectionMargin X θ y D b) / (B : ℝ) := by
      rw [Finset.sum_sub_distrib, sub_div]

/-- Точная половина окна даёт строгий фактический спуск CE на каждом образце
только при сертификате отрицательной направленной производной. -/
theorem ceOneHot_batchDirectionNextParameters_lt
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) [Nonempty (Fin B)]
    (hneg : ∀ b, dirAction (X b) θ (y b) D < 0) (b : Fin B) :
    Hagi.ceOneHot (y b)
        (ceLogits (X b) (batchDirectionNextParameters X θ y D)) <
      Hagi.ceOneHot (y b) (ceLogits (X b) θ) := by
  have hbound := ceOneHot_batchDirectionNextParameters_le_margin X θ y D b
  have hmargin := batchDirectionMargin_pos_of_neg X θ y D hneg b
  linarith

/-- Каждый образец не возрастает, включая ветку точного нулевого шага, когда
у какого-либо образца нет отрицательной направленной производной. -/
theorem ceOneHot_batchDirectionNextParameters_le
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) (b : Fin B) :
    Hagi.ceOneHot (y b)
        (ceLogits (X b) (batchDirectionNextParameters X θ y D)) ≤
      Hagi.ceOneHot (y b) (ceLogits (X b) θ) := by
  by_cases hcert : Nonempty (Fin B) ∧
      ∀ b, dirAction (X b) θ (y b) D < 0
  · let _ : Nonempty (Fin B) := hcert.1
    exact (ceOneHot_batchDirectionNextParameters_lt X θ y D hcert.2 b).le
  · rw [batchDirectionNextParameters_eq_zero X θ y D hcert]

@[simp] theorem ceOneHot_batchDirectionNextParameters_eq_zero
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d))
    (hcert : ¬ (Nonempty (Fin B) ∧
      ∀ b, dirAction (X b) θ (y b) D < 0)) (b : Fin B) :
    Hagi.ceOneHot (y b)
        (ceLogits (X b) (batchDirectionNextParameters X θ y D)) =
      Hagi.ceOneHot (y b) (ceLogits (X b) θ) := by
  rw [batchDirectionNextParameters_eq_zero X θ y D hcert]

@[simp] theorem batchLoss_batchDirectionNextParameters_empty
    {V : Type} [Fintype V] {d : ℕ}
    (X : Fin 0 → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin 0 → V) (D : EuclideanSpace ℝ (Fin d)) :
    batchLoss X (batchDirectionNextParameters X θ y D) y = batchLoss X θ y := by
  rw [batchDirectionNextParameters_empty]

/-- Строгий спуск по компонентам и непустой конечный знаменатель дают
строгий спуск среднего арифметического CE на заданном батче. -/
theorem batchLoss_batchDirectionNextParameters_lt
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (D : EuclideanSpace ℝ (Fin d)) [Nonempty (Fin B)]
    (hneg : ∀ b, dirAction (X b) θ (y b) D < 0) :
    batchLoss X (batchDirectionNextParameters X θ y D) y < batchLoss X θ y := by
  obtain ⟨b0⟩ := (inferInstance : Nonempty (Fin B))
  have hB : 0 < B := by
    by_contra h
    have hB0 : B = 0 := Nat.eq_zero_of_not_pos h
    subst B
    exact Fin.elim0 b0
  have hsum : 0 < ∑ b, batchDirectionMargin X θ y D b :=
    Finset.sum_pos (fun b _hb => batchDirectionMargin_pos_of_neg X θ y D hneg b)
      Finset.univ_nonempty
  have hmean : 0 < (∑ b, batchDirectionMargin X θ y D b) / (B : ℝ) :=
    div_pos hsum (Nat.cast_pos.mpr hB)
  have hbound := batchLoss_batchDirectionNextParameters_le_margin_sum X θ y D
  linarith

/-- При ненулевом точном сыром градиенте минимальной нормы ККТ делает каждую фактическую
направленную производную CE вдоль `-ω` строго отрицательной. -/
theorem dirAction_neg_batchGradientMinimizer_lt
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (hω : batchGradientMinimizer X θ y ≠ 0) (b : Fin B) :
    dirAction (X b) θ (y b) (-batchGradientMinimizer X θ y) < 0 := by
  have hA := dirAction_neg_batchGradientMinimizer_le X θ y b
  have hN : 0 < ‖batchGradientMinimizer X θ y‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hω)
  linarith

/-- Старый точный минимизатор даёт полный сертификат для произвольного направления,
включая настоящую непустоту батча. -/
theorem neg_batchGradientMinimizer_descent_certificate
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (hω : batchGradientMinimizer X θ y ≠ 0) :
    Nonempty (Fin B) ∧ ∀ b,
      dirAction (X b) θ (y b) (-batchGradientMinimizer X θ y) < 0 :=
  ⟨nonempty_fin_batch_of_minimizer_ne_zero X θ y hω,
    dirAction_neg_batchGradientMinimizer_lt X θ y hω⟩

/-- Старое консервативное окно не больше окна, учитывающего сертификат,
вдоль `-ω`; их семейства кривизны совпадают после `norm_neg`. -/
theorem batchCommonSafeWindow_le_batchDirectionSafeWindow_neg_minimizer
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) [Nonempty (Fin B)]
    (hω : batchGradientMinimizer X θ y ≠ 0) :
    batchCommonSafeWindow X θ y ≤
      batchDirectionSafeWindow X θ y (-batchGradientMinimizer X θ y) := by
  have hNpos : 0 < ‖batchGradientMinimizer X θ y‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hω)
  have hN : ‖batchGradientMinimizer X θ y‖ ^ 2 ≠ 0 := ne_of_gt hNpos
  have hone : batchCommonSafeWindow X θ y ≤ 1 := by
    unfold batchCommonSafeWindow Hagi.Step.safeqpEtaMaxConflictFree
    exact min_le_left _ _
  unfold batchDirectionSafeWindow
  apply (Hagi.Step.le_safeqpEtaMaxConflictFree_iff _ _ _).2
  refine ⟨hone, ?_⟩
  intro b
  have hold := ((Hagi.Step.le_safeqpEtaMaxConflictFree_iff
    (fun _ : Fin B => ‖batchGradientMinimizer X θ y‖ ^ 2)
    (fun b => (dirRange (X b) (-batchGradientMinimizer X θ y)) ^ 2 /
      (4 * ‖batchGradientMinimizer X θ y‖ ^ 2))
    (batchGradientMinimizer X θ y)).mp
      (le_refl (batchCommonSafeWindow X θ y))).2 b
  have heps : ‖batchGradientMinimizer X θ y‖ ^ 2 ≤
      -dirAction (X b) θ (y b) (-batchGradientMinimizer X θ y) := by
    have hA := dirAction_neg_batchGradientMinimizer_le X θ y b
    linarith
  have hR : (dirRange (X b) (-batchGradientMinimizer X θ y)) ^ 2 ≠ 0 :=
    ne_of_gt (sq_pos_of_pos
      (dirRange_neg_batchGradientMinimizer_pos X θ y hω b))
  calc
    batchCommonSafeWindow X θ y ≤
      2 * ‖batchGradientMinimizer X θ y‖ ^ 2 /
        ((dirRange (X b) (-batchGradientMinimizer X θ y)) ^ 2 /
          (4 * ‖batchGradientMinimizer X θ y‖ ^ 2) *
            ‖batchGradientMinimizer X θ y‖ ^ 2) := hold
    _ = 8 * ‖batchGradientMinimizer X θ y‖ ^ 2 /
        (dirRange (X b) (-batchGradientMinimizer X θ y)) ^ 2 := by
      field_simp [hN, hR]
      ring
    _ ≤ 8 * (-dirAction (X b) θ (y b) (-batchGradientMinimizer X θ y)) /
        (dirRange (X b) (-batchGradientMinimizer X θ y)) ^ 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left heps (by norm_num)) (sq_nonneg _)
    _ = 2 * (-dirAction (X b) θ (y b) (-batchGradientMinimizer X θ y)) /
        ((dirRange (X b) (-batchGradientMinimizer X θ y)) ^ 2 /
          (4 * ‖-batchGradientMinimizer X θ y‖ ^ 2) *
            ‖-batchGradientMinimizer X θ y‖ ^ 2) := by
      rw [norm_neg]
      field_simp [hN, hR]
      ring

/-- Старый выбранный шаг консервативно не больше нового шага для
каждого старого тотализированного минимизатора.  Это неравенство, а не равенство eta или
сравнение их фактических значений CE. -/
theorem batchCommonSafeEta_le_batchDirectionSafeEta_neg_minimizer
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) :
    batchCommonSafeEta X θ y ≤
      batchDirectionSafeEta X θ y (-batchGradientMinimizer X θ y) := by
  classical
  by_cases hω : batchGradientMinimizer X θ y = 0
  · rw [batchCommonSafeEta_of_minimizer_eq_zero X θ y hω]
    exact batchDirectionSafeEta_nonneg X θ y _
  · let _ : Nonempty (Fin B) := nonempty_fin_batch_of_minimizer_ne_zero X θ y hω
    have hneg := dirAction_neg_batchGradientMinimizer_lt X θ y hω
    rw [batchCommonSafeEta, dite_eq_left (inferInstance : Nonempty (Fin B)),
      dite_eq_right hω, batchDirectionSafeEta_of_neg X θ y _ hneg]
    exact div_le_div_of_nonneg_right
      (batchCommonSafeWindow_le_batchDirectionSafeWindow_neg_minimizer
        X θ y hω) (by norm_num)

end Hagi.Model.BatchCEDescent

namespace Hagi.Model.BatchCEDescent

/-- Мост 55 ↔ 58 для линейных логитов: CE вдоль `θ + η•u` имеет в нуле производную
`dirAction X θ t u`; сигнал шага Беннетта `A = −dirAction` — первая производная CE по
параметру вдоль `u`. Логиты линейны ⇒ JVP точен, `direction_fd_error` равно 0. -/
theorem hasDerivAt_ce_along (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (θ u : EuclideanSpace ℝ (Fin d)) (t : V) :
    HasDerivAt (fun η : ℝ => Hagi.ceOneHot t (ceLogits X (θ + η • u))) (dirAction X θ t u) (0:ℝ) := by
  have hceL : ∀ η w : ℝ → EuclideanSpace ℝ (Fin d), True := fun _ _ => trivial
  have hf : HasFDerivAt (fun w => Hagi.ceOneHot t (ceLogits X w)) _ θ :=
    Hagi.Model.CEGradient.hasFDerivAt_ceOneHot_linear X t θ
  have hf' : HasFDerivAt (fun w => Hagi.ceOneHot t (ceLogits X w))
      (fderiv ℝ (fun w => Hagi.ceOneHot t (ceLogits X w)) θ) ((fun η : ℝ => θ + η • u) 0) := by
    rw [hf.fderiv]
    simpa using hf
  have hc : HasDerivAt (fun η : ℝ => θ + η • u) u 0 :=
    by simpa [id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const u).const_add θ
  have hf' : HasFDerivAt (fun w => Hagi.ceOneHot t (ceLogits X w))
      (fderiv ℝ (fun w => Hagi.ceOneHot t (ceLogits X w)) θ) ((fun η : ℝ => θ + η • u) 0) := by
    rw [hf.fderiv]
    simpa using hf
  have hcomp := HasFDerivAt.comp (x := (0:ℝ)) hf' hc
  have hceSmul : ∀ η : ℝ, ceLogits X (η • u) = η • ceLogits X u := by
    intro η; funext v; simp [ceLogits, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  have hlin' : ∀ η : ℝ, dirAction X θ t (η • u) = η * dirAction X θ t u := by
    intro η
    unfold dirAction
    simp only [hceSmul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => mul_left_comm _ _ _
  rw [hasDerivAt_iff_hasFDerivAt]
  have hfd : fderiv ℝ (fun w => Hagi.ceOneHot t (ceLogits X w)) θ = (fderiv ℝ (fun w => Hagi.ceOneHot t (ceLogits X w)) θ) := rfl
  have hfd' : ∀ D : EuclideanSpace ℝ (Fin d), fderiv ℝ (fun w => Hagi.ceOneHot t (ceLogits X w)) θ D = dirAction X θ t D :=
    fun D => fderiv_dirAction X θ D t
  apply HasFDerivAt.congr_fderiv hcomp
  ext η
  simp only [ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.comp_apply]
  rw [hfd', hlin', one_mul, one_smul]

/-! ## Оптимальный шаг квадратичного мажоризатора

То, что реализует certified_step в HAGI_v2: `η* = −4·dirAction/dirRange²` и гарантированное
убытие `2·dirAction²/dirRange²`. -/

/-- **Значение параболы в оптимуме.** Квадратичный мажоризатор `a·η + (R·η)²/8`
(первый член `CE` опущен) в точке `η* = −4a/R²` равен `−2a²/R²`. -/
theorem majorizer_parabola_value (a R : ℝ) (hR : R ≠ 0) :
    (-4 * a / R ^ 2) * a + ((-4 * a / R ^ 2) * R) ^ 2 / 8 = -2 * a ^ 2 / R ^ 2 := by
  field_simp
  ring

/-- **Оптимум — глобальный минимум.** Для любого `η` значение параболы не меньше
`−2a²/R²`: разность равна `(4a + η·R²)²/(8R²) ≥ 0`. При `R = 0` парабола вырождена
(линейна), минимума нет — поэтому `R ≠ 0` существенно. -/
theorem majorizer_parabola_min (a R η : ℝ) (hR : R ≠ 0) :
    -2 * a ^ 2 / R ^ 2 ≤ η * a + (η * R) ^ 2 / 8 := by
  have key : η * a + (η * R) ^ 2 / 8 - (-2 * a ^ 2 / R ^ 2)
      = (4 * a + η * R ^ 2) ^ 2 / (8 * R ^ 2) := by
    field_simp
    ring
  have h : 0 ≤ (4 * a + η * R ^ 2) ^ 2 / (8 * R ^ 2) := by positivity
  linarith

/-- **Гарантированное убывание.** Если CE после шага мажорируется параболой, то шаг
`η* = −4a/R²` даёт `CE_after ≤ CE0 − 2a²/R²`. Вместе с `ceOneHot_alongNext_le`
(парабола мажорирует CE вдоль направления) это замыкает цепочку: мажоризатор →
оптимальный шаг → гарантированное убывание. -/
theorem majorizer_guaranteed_drop (CE0 CE_after a R : ℝ) (hR : R ≠ 0)
    (hmaj : CE_after ≤ CE0 + ((-4 * a / R ^ 2) * a + ((-4 * a / R ^ 2) * R) ^ 2 / 8)) :
    CE_after ≤ CE0 - 2 * a ^ 2 / R ^ 2 := by
  rw [majorizer_parabola_value a R hR] at hmaj
  have h : CE0 + -2 * a ^ 2 / R ^ 2 = CE0 - 2 * a ^ 2 / R ^ 2 := by ring
  rw [h] at hmaj
  exact hmaj

/-! ## Спуск по мажоризатору без L-гладкости -/


/-- **Гарантия спуска не нуждается в L-гладкости.** Если посылка мажоризатора выполнена и
`a ≠ 0`, то `CE_after < CE0` — строгое убывание. В посылке нет ни `L`, ни нормы шага:
вся гладкость уже «съедена» неравенством мажоризатора. -/
theorem majorizer_strict_drop (CE0 CE_after a R : ℝ) (hR : R ≠ 0) (ha : a ≠ 0)
    (hmaj : CE_after ≤ CE0 + ((-4 * a / R ^ 2) * a + ((-4 * a / R ^ 2) * R) ^ 2 / 8)) :
    CE_after < CE0 := by
  have h := majorizer_guaranteed_drop CE0 CE_after a R hR hmaj
  have hpos : 0 < 2 * a ^ 2 / R ^ 2 := by positivity
  linarith

end Hagi.Model.BatchCEDescent
