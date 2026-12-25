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

/-! ## Направленное покрытие: λ_min(Q) > 0, а не след

`q(v) = vᵀQv` для `Q = E[R Rᵀ]`. След `Q` не гарантирует покрытия направлений (контрпример `diag(1,0)`); положительная определённость — гарантирует: это и есть `λ_min(Q) > 0`. -/

variable {n : Type*} [Fintype n]

open Matrix

/-- Условная ковариация действий `Q`: `q(v) = vᵀQv = v ⬝ᵥ (Q *ᵥ v)`. -/
noncomputable def qForm (Q : Matrix n n ℝ) (v : n → ℝ) : ℝ := v ⬝ᵥ (Q *ᵥ v)

/-- **`Q` положительно определена ⟺ вариативность положительна во всех ненулевых
направлениях** (для симметричной `Q`). Это и есть `λ_min(Q) > 0`: невидимых направлений нет. -/
theorem qForm_pos_iff_posDef (Q : Matrix n n ℝ) (hQ : Q.IsSymm) :
    (∀ v, v ≠ 0 → 0 < qForm Q v) ↔ Q.PosDef :=
  ⟨fun h => Matrix.posDef_iff_dotProduct_mulVec.2 ⟨hQ, fun v hv => by
    simpa [qForm, star_trivial] using h v hv⟩,
   fun h v hv => by
    have := (Matrix.posDef_iff_dotProduct_mulVec.1 h).2 hv
    simpa [qForm, star_trivial] using this⟩

/-- **Контрпример к следу.** `Q₁ = diag(1,0)`: `trace Q₁ = 1`, но направление `e₂` невидимо:
`q(e₂) = 0`, ошибка любого размера вдоль него даёт нулевую разницу потерь. -/
theorem trace_does_not_guarantee_coverage :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    Q.trace = 1 ∧ qForm Q ![0, 1] = 0 ∧ ¬ Q.PosDef := by
  intro Q
  refine ⟨?_, ?_, ?_⟩
  · simp [Q, Matrix.trace, Matrix.diagonal]
  · simp [qForm, Q, Matrix.mulVec, Matrix.diagonal, dotProduct]
  · intro h
    have hv : (![0, 1] : Fin 2 → ℝ) ≠ 0 := by intro h0; have := congrFun h0 1; norm_num at this
    have := (Matrix.posDef_iff_dotProduct_mulVec.1 h).2 hv
    simp [Q, Matrix.mulVec, Matrix.diagonal, dotProduct, star_trivial] at this

/-- **Главное следствие: при положительно определённой `Q` невидимых ошибок нет.** Если `Q`
положительно определена, то для любого ненулевого `v` и любой ошибки `c ≠ 0` разница потерь
строго положительна. Обратное тоже верно: если `PosDef` не выполняется, найдётся ненулевое `v`
с `q(v) = 0` — невидимое направление. -/
theorem no_invisible_error_iff_posDef (Q : Matrix n n ℝ) (hQ : Q.IsSymm) :
    Q.PosDef ↔ ∀ (v : n → ℝ), v ≠ 0 → ∀ c : ℝ, c ≠ 0 → 0 < qForm Q (c • v) := by
  constructor
  · intro h v hv c hc
    have hv' : c • v ≠ 0 := fun h0 => hv (by
      have : v = c⁻¹ • (c • v) := by
        rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [this, h0, smul_zero])
    exact (qForm_pos_iff_posDef Q hQ).2 h _ hv'
  · intro h
    refine (qForm_pos_iff_posDef Q hQ).1 fun v hv => ?_
    have := h v hv 1 one_ne_zero
    simpa [smul_eq_mul, mul_one] using this

variable {Ω : Type*} [Fintype Ω]

/-- Ковариация остатка действия как сумма внешних произведений: `Q i j = Σ ω R ω i · R ω j`. -/
noncomputable def covQ (R : Ω → (n → ℝ)) : Matrix n n ℝ :=
  Matrix.of fun i j => ∑ ω, R ω i * R ω j

/-- **Мост между скалярной и матричной формой:** `qForm (covQ R) v = Σ ω (v · R ω)²`. -/
theorem qForm_covQ_eq (R : Ω → (n → ℝ)) (v : n → ℝ) :
    qForm (covQ R) v = ∑ ω, (v ⬝ᵥ R ω) ^ 2 := by
  simp only [qForm, covQ, Matrix.mulVec, dotProduct, Matrix.of_apply, sq]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext ω; rw [Finset.sum_comm]
  have step : ∀ (ω : Ω) (i j : n), v i * (R ω i * R ω j * v j) = v j * R ω j * (v i * R ω i) :=
    fun ω i j => by ring
  apply Eq.trans (Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun ω _ => Finset.sum_congr rfl (fun i _ => step ω i j))))
  rw [Finset.sum_comm]

omit [Fintype n] in
/-- **`covQ` симметрична.** -/
theorem covQ_isSymm (R : Ω → (n → ℝ)) : (covQ R).IsSymm := by
  unfold covQ
  ext i j
  simp only [Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro ω _
  ring

/-- **Если `covQ R` положительно определена, невидимых ошибок нет — в терминах данных `R`.**
Любая ненулевая ошибка `c • v` в любом ненулевом направлении даёт строго положительный
вклад в квадратичную форму, то есть строго положительную разницу потерь (Prop. 3.1). -/
theorem no_invisible_of_covQ_posDef (R : Ω → (n → ℝ)) (h : (covQ R).PosDef) (v : n → ℝ)
    (hv : v ≠ 0) (c : ℝ) (hc : c ≠ 0) : 0 < qForm (covQ R) (c • v) :=
  (no_invisible_error_iff_posDef _ (covQ_isSymm R)).1 h v hv c hc

/-- **Если какое-то ненулевое направление постоянно нулевое в данных, оно невидимо.**
Если `v · R ω = 0` для всех `ω`, то `q(v) = 0`: ошибка любого размера вдоль `v` не меняет
обучающую потерю. Это диагностируемое условие: проверяется по данным напрямую. -/
theorem invisible_of_orthogonal (R : Ω → (n → ℝ)) (v : n → ℝ) (hv : v ≠ 0)
    (h : ∀ ω, v ⬝ᵥ R ω = 0) : ¬ (covQ R).PosDef := by
  intro hp
  have := (qForm_pos_iff_posDef _ (covQ_isSymm R)).2 hp v hv
  rw [qForm_covQ_eq] at this
  simp [h] at this

end Hagi.Causality.PersistentExcitation
