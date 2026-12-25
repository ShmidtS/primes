/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib

/-!
# PersistentExcitation — почему без вариативности действий ошибка модели невидима

Модель `P_b` ошибается в направлении `b` на величину `b·(A − E[A|X])`, где `A` — выполненное
действие, `X` — состояние, `E[A|X]` — действие, предсказываемое по состоянию (поведение
эксперта). Разница потерь между ошибающейся моделью `P_b` и истинной `F`:

    L(P_b) − L(F) = ‖b‖²·q(v),   q(v) = E[(v·(A − E[A|X]))²]

где `v = b/‖b‖` — направление ошибки. Если `q(v) = 0` (эксперт детерминирован в этом
направлении), ошибка **любого** размера невидима для обучающей потери. Это формальная причина,
по которой обучение на демонстрациях эксперта учит продолжению, а не последствиям действий
(A²-JEPA, Proposition 3.1). Формализация — в конечной вероятностной постановке.
-/

open Finset MeasureTheory ProbabilityTheory Real

namespace Hagi.Causality.PersistentExcitation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d : Type*} [Fintype d] [MeasurableSpace d]

/-- Условная вариативность действия в направлении `v`: `q(v) = E[(v·R)²]`,
где `R = A − E[A|X]` — отклонение выполненного действия от предсказываемого по состоянию. -/
noncomputable def condVar (μ : Measure Ω) (R : Ω → (d → ℝ)) (v : d → ℝ) : ℝ :=
  ∫ ω, (v ⬝ᵥ R ω) ^ 2 ∂μ

omit [IsProbabilityMeasure μ] [MeasurableSpace d] in
/-- **Вариативность действия неотрицательна.** -/
theorem condVar_nonneg (R : Ω → (d → ℝ)) (v : d → ℝ) :
    0 ≤ condVar μ R v := by
  unfold condVar
  exact integral_nonneg fun ω => sq_nonneg _

omit [IsProbabilityMeasure μ] [MeasurableSpace d] in
/-- **Если вариативности в направлении `v` нет, ошибка любого размера невидима.** Если
`q(v) = 0`, то для любого `c` разница потерь между моделью, ошибающейся на `c·v`, и истинной
равна нулю: `L(P_{cv}) = L(F)`. Обучающая потеря не различает модели с любой ошибкой
в этом направлении. -/
theorem invisible_error_of_zero_var (R : Ω → (d → ℝ)) (v : d → ℝ) (c : ℝ)
    (hq : condVar μ R v = 0) :
    (∫ ω, ((c • v) ⬝ᵥ R ω) ^ 2 ∂μ) = 0 := by
  have hdotsmul : ∀ ω, ((c • v) ⬝ᵥ R ω) = c * (v ⬝ᵥ R ω) := by
    intro ω
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [hdotsmul, mul_pow]
  unfold condVar at hq
  rw [MeasureTheory.integral_const_mul, hq]
  ring


omit [IsProbabilityMeasure μ] [MeasurableSpace d] in
/-- **Разница потерь растёт квадратично по величине ошибки с коэффициентом `q(v)`.** Для
`b = c·v`: `L(P_b) − L(F) = c²·q(v)`. -/
theorem loss_gap_quadratic (R : Ω → (d → ℝ)) (v : d → ℝ) (c : ℝ) :
    (∫ ω, ((c • v) ⬝ᵥ R ω) ^ 2 ∂μ) = c ^ 2 * condVar μ R v := by
  have hdotsmul : ∀ ω, ((c • v) ⬝ᵥ R ω) = c * (v ⬝ᵥ R ω) := by
    intro ω
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [hdotsmul, mul_pow]
  rw [MeasureTheory.integral_const_mul]
  rfl

omit [IsProbabilityMeasure μ] [MeasurableSpace d] in
/-- **Неотрицательная нижняя граница идентифицируемости.** Чтобы модель с ошибкой `c·v`
имела разницу потерь не меньше `ε > 0`, нужно `q(v) ≥ ε/c²`: без вариативности действий
нельзя обнаружить ошибку динамики в этом направлении. -/
theorem identifiability_lower_bound (R : Ω → (d → ℝ)) (v : d → ℝ) (c ε : ℝ)
    (hc : c ≠ 0)
    (hgap : ε ≤ ∫ ω, ((c • v) ⬝ᵥ R ω) ^ 2 ∂μ) :
    ε / c ^ 2 ≤ condVar μ R v := by
  rw [loss_gap_quadratic] at hgap
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hq : ε ≤ condVar μ R v * c ^ 2 := by rw [mul_comm]; exact hgap
  exact (div_le_iff₀ hc2).2 hq

end Hagi.Causality.PersistentExcitation
