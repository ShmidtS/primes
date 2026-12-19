import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Tactic

/-!
# Отражение Хаусхолдера: алгебра, чётность, соотношения Кокстера, проекция

Одна конструкция в двух представлениях:

* **Матричная (гейтованная голова `EXACT-HH`)**: `hh P g = I − 2gP`, где `P = k̂k̂ᵀ` —
  идемпотентный проектор. Архитектурный результат HAGI v6.x: `GDN2` с `β ≡ 1.9` теряет
  длину на чётности (`N=3 → N=8: 36%`), тогда как `EXACT-HH` (`β ≡ 2`, `S₀ = I`, бинарные
  гейты) даёт `100%` на `N=8` и `81%` на `N=16` (`v5.0`); в `v6.2` добавлена пятой головой
  (`avg6_tail 2.2929 → 2.2315`).
  - `householder_closure`: `H(g₁)·H(g₂) = H(g₁ + g₂ − 2g₁g₂)` — полилинейное расширение `XOR`;
  - `householder_parity`: для бинарных гейтов произведение равно `H(Σg mod 2)`.
* **Векторная (HAGI v14, символьная проверка 4 — группа Кокстера `A₄`)**: `refl u x = x − 2⟪u,x⟫u`
  для единичной нормали `u`.
  - `cox_invol`: `sᵤ² = e`;
  - `cox_order_three`: при `⟪u,v⟫ = −1/2` порядок `sᵤsᵥ` равен ровно 3;
  - `cox_comm`: при `⟪u,v⟫ = 0` отражения коммутируют.
  Вместе — все соотношения диаграммы `A₄ ≅ S₅` (120 матриц в `O(4)`).
  Численно (numpy, независимый пересчёт): нормали `eᵢ − eᵢ₊₁` на подпространстве с нулевой
  суммой в `ℝ⁵` дают порядок группы ровно 120. Нормали *граней* 4-симплекса (cos = −1/3)
  этому НЕ удовлетворяют — вращение не 120°.
  - `cox_res`: `x + sᵤ(x) = 2·(x − ⟪u,x⟫·u)` — остаток с отражением есть удвоенная проекция
    на дополнение `u`, т.е. линейный слой ранга `d − 1`.

Численные claims (36%, 100%, 81%, 120) здесь не формализуются — только алгебра.
-/

namespace Hagi.Model.HouseholderReflection

open scoped RealInnerProductSpace

variable {n : Type} [Fintype n] [DecidableEq n]

/-- `H(g) = I − 2gP` для идемпотентного `P`. -/
def hh (P : Matrix n n ℝ) (g : ℝ) : Matrix n n ℝ := 1 - (2 * g) • P

/-- `(a • P) * (b • P) = (ab) • P` для идемпотентного `P`. -/
theorem smul_mul_smul_of_idem (P : Matrix n n ℝ) (hP : P * P = P) (a b : ℝ) :
    ((a • P) * (b • P)) = (a * b) • P := by
  calc (a • P) * (b • P)
      = a • (P * (b • P)) := smul_mul_assoc _ _ _
    _ = a • (b • (P * P)) := by rw [Matrix.mul_smul]
    _ = a • (b • P) := by rw [hP]
    _ = (a * b) • P := by rw [smul_smul]

/-- **Замыкание полугруппы Хаусхолдера**: `H(g₁)·H(g₂) = H(g₁ + g₂ − 2g₁g₂)`. -/
theorem householder_closure (P : Matrix n n ℝ)
    (hP : P * P = P) (g₁ g₂ : ℝ) :
    (1 - (2 * g₁) • P) * (1 - (2 * g₂) • P) = 1 - (2 * (g₁ + g₂ - 2 * g₁ * g₂)) • P := by
  have e := smul_mul_smul_of_idem P hP (2 * g₁) (2 * g₂)
  simp only [mul_sub, sub_mul, one_mul, mul_one, e]
  have hl : ∀ a c : ℝ, (a • P) - (c • P) = (a - c) • P := fun a c => by rw [sub_smul]
  have ha : ∀ X Y : Matrix n n ℝ, (1:Matrix n n ℝ) - X - Y = 1 - (X + Y) := by
    intro X Y; abel
  have hsum : (2 * g₁) • P + ((2 * g₂) • P - (2 * g₁ * (2 * g₂)) • P)
      = (2 * g₁ + (2 * g₂ - 2 * g₁ * (2 * g₂))) • P := by
    rw [hl (2 * g₂) (2 * g₁ * (2 * g₂)), ← add_smul]
  rw [ha, hsum]
  congr 1
  ring

/-- **Точная чётность.** Произведение отражений с бинарными гейтами зависит только от
чётности числа отражений. -/
theorem householder_parity (P : Matrix n n ℝ) (hP : P * P = P) (g : List Bool) :
    (g.map (fun b => hh P (if b then 1 else 0))).prod
      = hh P (((g.count true) % 2 : ℕ) : ℝ) := by
  induction g with
  | nil => simp [hh]
  | cons b g ih =>
      have hc : ∀ b, (List.count true (b :: g)) % 2
          = ((if b then 1 else 0) + List.count true g) % 2 := by
        intro b; cases b <;> simp <;> omega
      rw [List.map_cons, List.prod_cons, ih, hc b]
      by_cases hb : b
      · subst hb
        simp only [reduceIte, hh]
        rw [householder_closure P hP 1 (((List.count true g) % 2 : ℕ) : ℝ)]
        have hmod : (1 + List.count true g) % 2 = (List.count true g % 2 + 1) % 2 := by omega
        rw [hmod]
        congr 2
        by_cases hc0 : List.count true g % 2 = 0
        · rw [hc0]; norm_num
        · have hc1 : List.count true g % 2 = 1 := by omega
          rw [hc1]; norm_num
      · have hif : (if b = true then (1:ℕ) else 0) = 0 := by rw [if_neg (fun h => hb h)]
        simp only [if_neg (fun h => hb h), hh,
          zero_smul, sub_zero, one_mul, hc b, hif, Nat.cast_zero, zero_smul, sub_zero]
        simp

/-- Отражение Хаусхолдера с единичной нормалью: `x ↦ x − 2⟪u,x⟫u`. -/
noncomputable def refl {m : ℕ} (u x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  x - (2 * inner ℝ u x) • u
/-- **Соотношение Кокстера `(sᵤsᵥ)³ = e`.** Для единичных нормалей с `⟪u,v⟫ = −1/2`. -/
theorem cox3 {m : ℕ} (u v x : EuclideanSpace ℝ (Fin m)) (hu : inner ℝ u u = 1)
    (hv : inner ℝ v v = 1) (huv : inner ℝ u v = -1 / 2) :
    refl u (refl v (refl u (refl v (refl u (refl v x))))) = x := by
  have hvuv : inner ℝ v u = -1 / 2 := by rw [real_inner_comm]; exact huv
  unfold refl
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, neg_smul, one_smul,
    inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, starRingEnd_apply,
    smul_smul, smul_neg, neg_smul, smul_add, smul_sub, sub_eq_add_neg, hu, hv, huv, hvuv]
  module
/-- Точное действие: `sᵤsᵥ(u) = v`. -/
theorem cox_map {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1)
    (huv : inner ℝ u v = -1 / 2) : refl u (refl v u) = v := by
  have hvuv : inner ℝ v u = -1 / 2 := by rw [real_inner_comm]; exact huv
  unfold refl
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, neg_smul, one_smul,
    inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, starRingEnd_apply,
    smul_smul, smul_neg, neg_smul, smul_add, smul_sub, sub_eq_add_neg, hu, hv, huv, hvuv]
  module
/-- **Порядок `sᵤsᵥ` равен точно 3.** -/
theorem cox_order_three {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) (hu : inner ℝ u u = 1)
    (hv : inner ℝ v v = 1) (huv : inner ℝ u v = -1 / 2) :
    refl u (refl v u) ≠ u := by
  rw [cox_map u v hu hv huv]
  intro h
  rw [← h, hv] at huv
  norm_num at huv

/-- Отражения с ортогональными нормалями коммутируют: `sᵤsᵥ = sᵥsᵤ` при `⟪u,v⟫ = 0`. -/
theorem cox_comm {m : ℕ} (u v x : EuclideanSpace ℝ (Fin m)) (hu : inner ℝ u u = 1)
    (hv : inner ℝ v v = 1) (huv : inner ℝ u v = 0) :
    refl u (refl v x) = refl v (refl u x) := by
  have hvuv : inner ℝ v u = 0 := by rw [real_inner_comm]; exact huv
  unfold refl
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, neg_smul, one_smul,
    inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, starRingEnd_apply,
    smul_smul, smul_neg, neg_smul, smul_add, smul_sub, sub_eq_add_neg, hu, hv, huv, hvuv]
  module

/-- Отражение Хаусхолдера — инволюция: `sᵤ² = e`. -/
theorem cox_invol {m : ℕ} (u x : EuclideanSpace ℝ (Fin m)) (hu : inner ℝ u u = 1) :
    refl u (refl u x) = x := by
  unfold refl
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, neg_smul, one_smul,
    inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, starRingEnd_apply,
    smul_smul, smul_neg, neg_smul, smul_add, smul_sub, sub_eq_add_neg, hu]
  module
/-- **Остаток с отражением = удвоенная проекция на дополнение `u`.** -/
theorem cox_res {m : ℕ} (u x : EuclideanSpace ℝ (Fin m)) :
    x + refl u x = (2 : ℝ) • (x - (inner ℝ u x) • u) := by
  unfold refl
  module
/-- **Компонента вдоль `u` безвозвратно теряется**: `⟪x + sᵤ(x), u⟫ = 0`. -/
theorem cox_res_orth {m : ℕ} (u x : EuclideanSpace ℝ (Fin m)) (hu : inner ℝ u u = 1) :
    inner ℝ (x + refl u x) u = 0 := by
  rw [cox_res u x, real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_comm, hu]
  ring

end Hagi.Model.HouseholderReflection
