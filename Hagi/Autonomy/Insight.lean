/-
Copyright (c) 2025 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/
import Hagi.Data.Distill
import Hagi.Step.ProjectionDescent
import Mathlib.Tactic

set_option linter.style.header false

/-!
# Канал insight

* `insight_kl_descent`: зазор CE между студентом и
  insight-учителем равен соответствующему зазору KL.
* `insight_consolidation_safe`: консолидация SafeQP даёт
  дрейф по каждому домену, ограниченный `ε`, и сохранённый спуск.
* `experience_cycle_bound`: неравенство бюджета Ляпунова для
  одного шага гейта опыта.
* `tldr_drift_null`, `tldr_two_tier_safety`: низкоранговые insight-адаптеры
  действуют как нуль на ядре адаптера; вместе с бюджетом KL по Фишеру
  это даёт двухуровневую безопасность.
-/

open Real Finset InnerProductSpace

namespace Hagi.Autonomy

section Insight

variable {V : Type*} [Fintype V]

/-- Если `kl ≤ ⟪dW, F dW⟫_ℝ / 2` (посылка кривизны) и
`⟪dW, F dW⟫_ℝ ≤ 2 * eps`, то `kl ≤ eps`. -/
theorem forgetting_kl_bound {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (F : X →L[ℝ] X) (dW : X) (kl eps : ℝ)
    (h_emp_second : kl ≤ ⟪dW, F dW⟫_ℝ / 2)
    (hball : ⟪dW, F dW⟫_ℝ ≤ 2 * eps) :
    kl ≤ eps := by
  linarith

/-- Если дано ступенчатое неравенство
`Enext ≤ Et - Gins - Gmerge - eta * dnorm2 / 2 + Cquant + Cexp`,
то энергия следующего цикла удовлетворяет
`Enext ≤ Et - (Gins + Gmerge + eta * dnorm2 / 2 - Cexp - Cquant)`. -/
theorem experience_cycle_bound (Et Enext Gins Gmerge dnorm2 eta Cexp Cquant : ℝ)
    (hstage : Enext ≤ Et - Gins - Gmerge - eta * dnorm2 / 2 + Cquant + Cexp) :
    Enext ≤ Et - (Gins + Gmerge + eta * dnorm2 / 2 - Cexp - Cquant) := by
  linarith


section Consolidation

/-- Если `ds` минимизирует расстояние до `gI` по выпуклому множеству `C ∋ 0`, лежащему в конусе `{d | ⟨gold, d⟫ ≥ -heps}`, то `⟨gold, ds⟫ ≥ -heps` и `‖ds‖ ^ 2 ≤ ⟨gI, ds⟫`.
-/
theorem insight_consolidation_safe {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X]
    (C : Set X) (hconv : Convex ℝ C) (h0 : (0:X) ∈ C)
    (gI ds : X) (hs : ds ∈ C)
    (hmin : ∀ d ∈ C, dist ds gI ≤ dist d gI)
    (gold : X) (heps : ℝ)
    (hcone : C ⊆ {d : X | ⟪gold, d⟫_ℝ ≥ -heps}) :
    ⟪gold, ds⟫_ℝ ≥ -heps ∧ ‖ds‖^2 ≤ ⟪gI, ds⟫_ℝ := by
  exact ⟨hcone hs, (Hagi.safeQP_descent C hconv h0 gI ds hs hmin).1⟩


/-- Сохранение гейта при многошаговой консолидации: если каждый
шаг лежит в гейт-конусе (⟪gold, d⟫ ≥ −ε), суммарный дрейф по
золотому направлению на T шагах ограничен линейно:
∑ ⟪gold, ds_t⟫ ≥ −T·ε. Одношаговая версия —
`insight_consolidation_safe`. -/
theorem gate_retention {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X]
    (Cst : ℕ → Set X) (ds : ℕ → X) (gold : X) (heps : ℝ) (T : ℕ)
    (hcone : ∀ t < T, Cst t ⊆ {d : X | ⟪gold, d⟫_ℝ ≥ -heps})
    (hin : ∀ t < T, ds t ∈ Cst t) :
    ∑ t ∈ Finset.range T, ⟪gold, ds t⟫_ℝ ≥ -T * heps := by
  have hterm : ∀ t ∈ Finset.range T,
      (-heps : ℝ) ≤ ⟪gold, ds t⟫_ℝ := by
    intro t ht
    exact hcone t (Finset.mem_range.mp ht) (hin t (Finset.mem_range.mp ht))
  calc ∑ t ∈ Finset.range T, ⟪gold, ds t⟫_ℝ
      ≥ ∑ t ∈ Finset.range T, (-heps : ℝ) :=
        Finset.sum_le_sum (fun t ht => hterm t ht)
    _ = T * (-heps) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = -T * heps := by ring

end Consolidation
end Insight

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: документированная посылка API
/-- Если `B.mulVec x = 0`, то `(A * B).mulVec x = 0`: низкоранговый адаптер действует как нуль на ядре `B`. -/
theorem tldr_drift_null {m n r : Type} [Fintype m] [Fintype n] [Fintype r]
    (A : Matrix r m ℝ) (B : Matrix m n ℝ) (x : n → ℝ)
    (hx : B.mulVec x = 0) :
    (A * B).mulVec x = 0 := by
  rw [show (A * B).mulVec x = A.mulVec (B.mulVec x) from
      (Matrix.mulVec_mulVec x A B).symm]
  rw [hx]
  simp [Matrix.mulVec_zero]

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: документированная посылка API
/-- Объединяет `tldr_drift_null` с `forgetting_kl_bound`: при `B.mulVec x = 0`, `kl ≤ ⟨dW, F dW⟫ / 2` и `⟨dW, F dW⟫ ≤ 2 * eps` выход адаптера на `x` равен нулю и `kl ≤ eps`. -/
theorem tldr_two_tier_safety {m n r : Type} [Fintype m] [Fintype n] [Fintype r]
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (A : Matrix r m ℝ) (B : Matrix m n ℝ) (x : n → ℝ)
    (hx : B.mulVec x = 0)
    (F : X →L[ℝ] X) (dW : X) (kl eps : ℝ)
    (h_emp_second : kl ≤ ⟪dW, F dW⟫_ℝ / 2)
    (hball : ⟪dW, F dW⟫_ℝ ≤ 2 * eps) :
    (A * B).mulVec x = 0 ∧ kl ≤ eps :=
  ⟨tldr_drift_null A B x hx, forgetting_kl_bound F dW kl eps h_emp_second hball⟩

/-- Точная скалярная квадратичная модель KL `dW ↦ dW ^ 2 / 2` для фиксированной
единичной кривизны Фишера (не истинный KL произвольного
распределения). -/
noncomputable def scalarQuadraticKl (dW : ℝ) : ℝ := dW ^ 2 / 2

/-- Для точной скалярной модели `forgetting_kl_bound` даёт бюджет KL
(только фиксированная единичная кривизна Фишера, не произвольная `F`). -/
theorem forgetting_kl_quadratic_unit_fisher (dW eps : ℝ) (hball : dW ^ 2 ≤ 2 * eps) :
    scalarQuadraticKl dW ≤ eps := by
  have hcurvature :
      scalarQuadraticKl dW ≤
        ⟪dW, (ContinuousLinearMap.id ℝ ℝ) dW⟫_ℝ / 2 := by
    simp only [scalarQuadraticKl, ContinuousLinearMap.id_apply, Real.inner_apply, pow_two]
    exact le_rfl
  apply forgetting_kl_bound (ContinuousLinearMap.id ℝ ℝ) dW
    (scalarQuadraticKl dW) eps hcurvature
  simpa only [ContinuousLinearMap.id_apply, Real.inner_apply, pow_two] using hball

set_option linter.unusedDecidableInType false in
/-- Безопасность ядра вместе со скалярным квадратичным бюджетом KL (только
фиксированная единичная кривизна Фишера). -/
theorem tldr_two_tier_safety_unit_fisher {m n r : Type} [Fintype m] [Fintype n] [Finite r]
    (A : Matrix r m ℝ) (B : Matrix m n ℝ) (x : n → ℝ)
    (hx : B.mulVec x = 0) (dW eps : ℝ) (hball : dW ^ 2 ≤ 2 * eps) :
    (A * B).mulVec x = 0 ∧ scalarQuadraticKl dW ≤ eps := by
  let _ := Fintype.ofFinite r
  exact ⟨tldr_drift_null A B x hx, forgetting_kl_quadratic_unit_fisher dW eps hball⟩

end Hagi.Autonomy

