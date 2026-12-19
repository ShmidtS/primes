import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Группа Кокстера A₄ из отражений Хаусхолдера (порядок 3 произведения)

HAGI v14 (символьная проверка 4): четыре нормали с углом `120°` между соседними
(`⟪uᵢ, uᵢ₊₁⟫ = −1/2`, дальние ортогональны) порождают группу Кокстера `A₄ ≅ S₅`
(120 матриц в `O(4)`). Численно (numpy, независимый пересчёт): нормали
`eᵢ − eᵢ₊₁` в подпространстве с нулевой суммой в `ℝ⁵` дают `(sᵢsᵢ₊₁)³ = e`,
порядок группы ровно 120. Замечание: нормали граней 4-симплекса (cos = −1/3)
этому НЕ удовлетворяют — вращение не 120°.

Здесь — ядро, независимое от конкретных нормалей: для любых единичных `u, v`
`⟪u,v⟫ = −1/2 ⟹ sᵤsᵥ` имеет порядок ровно 3; `⟪u,v⟫ = 0 ⟹ sᵤsᵥ = sᵥsᵤ`.
Вместе это все соотношения диаграммы `A₄` (рёбра — порядок 3, прочие пары — коммутирование).
-/

namespace Hagi.Model.CoxeterA4Householder

open scoped RealInnerProductSpace

/-- Отражение Хаусхолдера: `x ↦ x − 2⟪u,x⟫u` для единичной нормали `u`. -/
noncomputable def H {n : ℕ} (u x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - (2 * inner ℝ u x) • u
/-- **Соотношение Кокстера `(sᵤsᵥ)³ = e`.** Для единичных нормалей с `⟪u,v⟫ = −1/2`. -/
theorem cox3 {n : ℕ} (u v x : EuclideanSpace ℝ (Fin n)) (hu : inner ℝ u u = 1)
    (hv : inner ℝ v v = 1) (huv : inner ℝ u v = -1 / 2) :
    H u (H v (H u (H v (H u (H v x))))) = x := by
  have hvuv : inner ℝ v u = -1 / 2 := by rw [real_inner_comm]; exact huv
  unfold H
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, neg_smul, one_smul,
    inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, starRingEnd_apply,
    smul_smul, smul_neg, neg_smul, smul_add, smul_sub, sub_eq_add_neg, hu, hv, huv, hvuv]
  module
/-- Точное действие: `sᵤsᵥ(u) = v`. -/
theorem cox_map (u v : EuclideanSpace ℝ (Fin n)) (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1)
    (huv : inner ℝ u v = -1 / 2) : H u (H v u) = v := by
  have hvuv : inner ℝ v u = -1 / 2 := by rw [real_inner_comm]; exact huv
  unfold H
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, neg_smul, one_smul,
    inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, starRingEnd_apply,
    smul_smul, smul_neg, neg_smul, smul_add, smul_sub, sub_eq_add_neg, hu, hv, huv, hvuv]
  module
/-- **Порядок `sᵤsᵥ` равен точно 3.** -/
theorem cox_order_three (u v : EuclideanSpace ℝ (Fin n)) (hu : inner ℝ u u = 1)
    (hv : inner ℝ v v = 1) (huv : inner ℝ u v = -1 / 2) :
    H u (H v u) ≠ u := by
  rw [cox_map u v hu hv huv]
  intro h
  rw [← h, hv] at huv
  norm_num at huv

/-- Отражения с ортогональными нормалями коммутируют: `sᵤsᵥ = sᵥsᵤ` при `⟪u,v⟫ = 0`. -/
theorem cox_comm {n : ℕ} (u v x : EuclideanSpace ℝ (Fin n)) (hu : inner ℝ u u = 1)
    (hv : inner ℝ v v = 1) (huv : inner ℝ u v = 0) :
    H u (H v x) = H v (H u x) := by
  have hvuv : inner ℝ v u = 0 := by rw [real_inner_comm]; exact huv
  unfold H
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, neg_smul, one_smul,
    inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, starRingEnd_apply,
    smul_smul, smul_neg, neg_smul, smul_add, smul_sub, sub_eq_add_neg, hu, hv, huv, hvuv]
  module

/-- Отражение Хаусхолдера — инволюция: `sᵤ² = e`. -/
theorem cox_invol {n : ℕ} (u x : EuclideanSpace ℝ (Fin n)) (hu : inner ℝ u u = 1) :
    H u (H u x) = x := by
  unfold H
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, neg_smul, one_smul,
    inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, starRingEnd_apply,
    smul_smul, smul_neg, neg_smul, smul_add, smul_sub, sub_eq_add_neg, hu]
  module
/-- **Остаток с отражением = удвоенная проекция на дополнение `u`.** -/
theorem cox_res {n : ℕ} (u x : EuclideanSpace ℝ (Fin n)) :
    x + H u x = (2 : ℝ) • (x - (inner ℝ u x) • u) := by
  unfold H
  module
/-- **Компонента вдоль `u` безвозвратно теряется**: `⟪x + sᵤ(x), u⟫ = 0`. -/
theorem cox_res_orth {n : ℕ} (u x : EuclideanSpace ℝ (Fin n)) (hu : inner ℝ u u = 1) :
    inner ℝ (x + H u x) u = 0 := by
  rw [cox_res u x, real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_comm, hu]
  ring

end Hagi.Model.CoxeterA4Householder
