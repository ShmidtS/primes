/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Hagi.System.GrowthState
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
set_option linter.style.header false

/-!
# DerivedState — энергия/эффекты как ФУНКЦИИ весов

В абстрактном `GrowthState` поля `weights`/`energy`/`effects`
независимы и связаны только через посылки h_emp_ теорем стадий.
Этот модуль добавляет КОНСТРУКТИВНЫЙ аналог: `derivedGrowthState` — `GrowthState`, у
которого `energy` и ВСЕ поля эффектов ВЫЧИСЛЕНЫ из весов и
фиксированного конечного набора данных (`FixedDataset`, носитель `Fintype`):


* `energyOf ds θ := ∑ i, (⟪a i, θ⟫ − y i)² / 2` — loss на фиксированном
  наборе данных как чистая функция весов;
* `gradOf` / `smoothL` — согласованные градиент и константа гладкости;
* `derivedEffects ds η θ` — каждый канал `StageEffects` есть функция от
  (веса, набор данных); канал joint вычисляет реальный шаг градиента
  `θ − η • ∇`;
* `derived_emp_grow` / `derived_emp_smooth` / `derived_potential_joint` —
  посылки h_emp_ для `potential_grow` / `potential_joint` ВЫВЕДЕНЫ
  (разряжены) для производного состояния; флагману `derived_potential_joint`
  эмпирические посылки не нужны вовсе: убывание потенциала `η‖∇‖²/2`
  выполняется ПО ПОСТРОЕНИЮ при `η ≤ 1/L`.

Инвариант согласованности (`coherentGrowth`, веса = проекция params)
выполняется для `derivedGrowthState` по построению (`weights := θ`,
`params := θ`); настоящая связь живёт в мосте слоя 5
`Hagi/Semantics/DerivedStateCoherence.lean`.

## Честные закрепления

* `energyOf` — loss наименьших квадратов на фиксированном наборе данных, а НЕ
  токенный KL-CE абстрактной энергии: аппарат гладкости CE живёт на слое
  Model 4, недостижимом из этого модуля слоя System; измеренное поле
  энергии абстрактного `GrowthState` остаётся для общего случая.
  Производный вариант — канонический ВЫЧИСЛЕННЫЙ представитель
  (ср. `GrowthComputed.growthQuad`, представитель чистого ε).
  the pure-ε representative).
* Производные стадии grow/merge/compress не двигают веса, поэтому их
  каналы эффектов приращения/риска/затрат — честные нули, а каналы
  энергии равны `energyOf ds θ`; только стадия joint вычисляет реальный
  шаг параметров.
* Каналы способности/верификатора/зазора остаются абстрактными нулями — вне области действия.
-/

open Finset Real InnerProductSpace

namespace Hagi.System.DerivedState

variable {d : ℕ} {I : Type} [Fintype I]

/-! ### Фиксированный конечный набор данных и вычисленная энергия -/

/-- Фиксированный набор данных: конечный носитель `Fintype` из векторов
признаков `a i` с целями регрессии `y i`. Набор данных — это ДАННЫЕ, а не
состояние: энергия есть функция только весов. -/
structure FixedDataset (I : Type) [Fintype I] (d : ℕ) where
  /-- Вектор признаков образца `i`. -/
  a : I → EuclideanSpace ℝ (Fin d)
  /-- Цель регрессии образца `i`. -/
  y : I → ℝ

/-- Вычисленная энергия: loss наименьших квадратов весов `θ` на
фиксированном наборе данных — `energy θ := lossOn fixedData θ`. -/
noncomputable def energyOf (ds : FixedDataset I d)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, (⟪ds.a i, θ⟫_ℝ - ds.y i) ^ 2 / 2

/-- Вычисленный градиент `energyOf` (точный для квадратичного loss —
без какого-либо измерения). -/
noncomputable def gradOf (ds : FixedDataset I d)
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ i, (⟪ds.a i, θ⟫_ℝ - ds.y i) • ds.a i

/-- Константа гладкости `energyOf`: `L = ∑ i, ‖a i‖²`. -/
noncomputable def smoothL (ds : FixedDataset I d) : ℝ :=
  ∑ i, ‖ds.a i‖ ^ 2

/-! ### Настоящая математика: квадратичное тождество и гладкость по Коши–Буняковскому -/

/-- Спаривание с градиентом есть сумма остаток-признак (линейная алгебра
по сумме `Finset`). -/
theorem gradOf_inner (ds : FixedDataset I d)
    (θ δ : EuclideanSpace ℝ (Fin d)) :
    ⟪gradOf ds θ, δ⟫_ℝ
      = ∑ i, (⟪ds.a i, θ⟫_ℝ - ds.y i) * ⟪ds.a i, δ⟫_ℝ := by
  rw [gradOf, real_inner_comm, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [inner_smul_right, real_inner_comm]

/-- Коши–Буняковский в квадратичной форме. -/
theorem inner_sq_le (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, y⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  have h := abs_real_inner_le_norm x y
  have habs : (0:ℝ) ≤ |⟪x, y⟫_ℝ| := abs_nonneg _
  calc ⟪x, y⟫_ℝ ^ 2 = |⟪x, y⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ (‖x‖ * ‖y‖) ^ 2 := by
        rw [sq, sq]; exact mul_self_le_mul_self habs h
    _ = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by ring

/-- ТОЧНОЕ разложение второго порядка вычисленной энергии: без
неравенства, без измерения — остаточная алгебра фиксированного
набора данных. -/
theorem energyOf_quad_ident (ds : FixedDataset I d)
    (θ δ : EuclideanSpace ℝ (Fin d)) :
    energyOf ds (θ + δ)
      = energyOf ds θ + ⟪gradOf ds θ, δ⟫_ℝ
        + ∑ i, ⟪ds.a i, δ⟫_ℝ ^ 2 / 2 := by
  have hper : ∀ i : I, (⟪ds.a i, θ + δ⟫_ℝ - ds.y i) ^ 2 / 2
      = (⟪ds.a i, θ⟫_ℝ - ds.y i) ^ 2 / 2
        + (⟪ds.a i, θ⟫_ℝ - ds.y i) * ⟪ds.a i, δ⟫_ℝ
        + ⟪ds.a i, δ⟫_ℝ ^ 2 / 2 := by
    intro i
    rw [inner_add_right]
    ring
  have hg := gradOf_inner ds θ δ
  simp only [energyOf]
  rw [Finset.sum_congr rfl (fun i _ => hper i), hg]
  simp only [Finset.sum_add_distrib]

/-- Оценка гладкости вычисленной энергии: точное разложение
оценивается через `L/2 · ‖δ‖²` почленно по Коши–Буняковскому — выведенный
аналог класса посылки гладкости для `potential_joint`. -/
theorem energyOf_smooth_le (ds : FixedDataset I d)
    (θ δ : EuclideanSpace ℝ (Fin d)) :
    energyOf ds (θ + δ)
      ≤ energyOf ds θ + ⟪gradOf ds θ, δ⟫_ℝ
        + smoothL ds / 2 * ‖δ‖ ^ 2 := by
  have hident := energyOf_quad_ident ds θ δ
  have hcs : ∀ i : I, ⟪ds.a i, δ⟫_ℝ ^ 2 / 2
      ≤ ‖ds.a i‖ ^ 2 * ‖δ‖ ^ 2 / 2 := fun i => by
    have := inner_sq_le (ds.a i) δ
    linarith
  have hsum : ∑ i, ⟪ds.a i, δ⟫_ℝ ^ 2 / 2
      ≤ ∑ i, ‖ds.a i‖ ^ 2 * ‖δ‖ ^ 2 / 2 :=
    Finset.sum_le_sum (fun i _ => hcs i)
  have hsplit : ∑ i, ‖ds.a i‖ ^ 2 * ‖δ‖ ^ 2 / 2
      = smoothL ds / 2 * ‖δ‖ ^ 2 := by
    have hre : ∀ i : I, ‖ds.a i‖ ^ 2 * ‖δ‖ ^ 2 / 2
        = (‖δ‖ ^ 2 / 2) * ‖ds.a i‖ ^ 2 := fun i => by ring
    rw [Finset.sum_congr rfl (fun i _ => hre i), ← Finset.mul_sum, smoothL]
    ring
  rw [hsplit] at hsum
  linarith

/-! ### Производное состояние роста: энергия и эффекты ВЫЧИСЛЕНЫ -/

/-- Запись производных эффектов: каждый канал `StageEffects` — ФУНКЦИЯ от
(веса, набор данных). Стадии grow/merge/compress не двигают веса,
поэтому их каналы энергии равны `energyOf ds θ`, а каналы
приращения/риска/затрат — честные нули; канал joint вычисляет
реальный шаг градиента `θ − η • gradOf ds θ`. -/
noncomputable def derivedEffects (ds : FixedDataset I d) (η : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : StageEffects where
  growGain := 0
  growCost := 0
  growRisk := 0
  growEnergy := energyOf ds θ
  mergeEnergy := energyOf ds θ
  mergeRisk := 0
  mergeCost := 0
  jointEnergy := energyOf ds (θ - η • gradOf ds θ)
  jointRisk := 0
  jointCost := 0
  quantErr := 0
  compressEnergy := energyOf ds θ
  compressRisk := 0
  compressCost := 0

/-- Производное состояние роста: `energy := energyOf ds θ` (вычислена, а не
измерена), `weights := θ`, `params := θ` (согласовано по построению —
инвариант здесь не требует теоремы восстановления), `grad = stepDir :=
gradOf ds θ`, гладкость `L := smoothL ds`, и ВСЯ запись эффектов
вычислена. -/
noncomputable def derivedGrowthState (ds : FixedDataset I d) (η : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    GrowthState (EuclideanSpace ℝ (Fin d)) where
  weightDim := d
  weights := (θ : Fin d → ℝ)
  params := θ
  experts := 0
  energy := energyOf ds θ
  protectedRisk := 0
  budget := 1
  gap := 0
  dataField := 0
  capability := 0
  verifier := 0
  runtimeError := 0
  stepDir := gradOf ds θ
  grad := gradOf ds θ
  sp := { eta := η, L := smoothL ds, kappa := 0, s := 0 }
  effects := derivedEffects ds η θ

/-- Канал вычисленной энергии: поле энергии состояния ЕСТЬ loss его
весов на фиксированном наборе данных (определяющее свойство
производного состояния, сформулированное на записи). -/
theorem derived_energy_channel (ds : FixedDataset I d) (η : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    (derivedGrowthState ds η θ).energy = energyOf ds θ := by
  simp [derivedGrowthState]

/-- Согласованность weights/params, уровень построения: сжатые веса —
координатное представление параметров; недостающий инвариант
абстрактного состояния выполняется для производного состояния ПО
ПОСТРОЕНИЮ. -/
theorem derived_coe (ds : FixedDataset I d) (η : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (derivedGrowthState ds η θ).weights i
      = ((derivedGrowthState ds η θ).params : Fin d → ℝ) i := by
  simp [derivedGrowthState]

/-! ### Посылки h_emp_, РАЗРЯЖЕННЫЕ для производного состояния -/

/-- Посылка h_emp_ стадии grow для `potential_grow` ВЫВЕДЕНА: в
производном состоянии стадия grow не двигает веса, поэтому посылка
энергии grow выполняется с равенством (приращение нулевое) —
эмпирическая посылка становится теоремой
построения. -/
theorem derived_emp_grow (ds : FixedDataset I d) (η : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    (derivedGrowthState ds η θ).effects.growEnergy
      ≤ (derivedGrowthState ds η θ).energy
        - gainGrow (derivedGrowthState ds η θ) := by
  simp [derivedEffects, derivedGrowthState, gainGrow]

/-- Посылка гладкости h_emp_ стадии joint для `potential_joint` ВЫВЕДЕНА:
канал joint `energyOf (θ − η • ∇)` удовлетворяет посылке гладкости
с вычисленной константой `smoothL ds` — математика Коши–Буняковского,
а не измерение. -/

theorem derived_emp_smooth (ds : FixedDataset I d) (η : ℝ)
    (hη : 0 ≤ η) (θ : EuclideanSpace ℝ (Fin d)) :
    (derivedGrowthState ds η θ).effects.jointEnergy
      ≤ (derivedGrowthState ds η θ).energy
        - η * ⟪gradOf ds θ, gradOf ds θ⟫_ℝ
        + smoothL ds * η ^ 2 * ‖gradOf ds θ‖ ^ 2 / 2 := by
  have hsm := energyOf_smooth_le ds θ (-(η • gradOf ds θ))
  have h1 : ⟪gradOf ds θ, η • gradOf ds θ⟫_ℝ
      = η * ⟪gradOf ds θ, gradOf ds θ⟫_ℝ := by rw [inner_smul_right]
  have h2 : ‖η • gradOf ds θ‖ ^ 2 = η ^ 2 * ‖gradOf ds θ‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη]
    ring
  have h3 : ⟪gradOf ds θ, -(η • gradOf ds θ)⟫_ℝ
      = -(η * ⟪gradOf ds θ, gradOf ds θ⟫_ℝ) := by
    rw [inner_neg_right, inner_smul_right]
  have h4 : ‖-(η • gradOf ds θ)‖ ^ 2 = η ^ 2 * ‖gradOf ds θ‖ ^ 2 := by
    rw [norm_neg]; exact h2
  simp only [derivedEffects, derivedGrowthState, sub_eq_add_neg] at hsm ⊢
  rw [h3, h4] at hsm
  linarith

/-- **Флагман**: НИ ОДНА эмпирическая посылка не остаётся. Для производного
состояния с `η ≤ 1/L` (и любым фиксированным набором данных с `L > 0`)
потенциал `Φ = energy + protectedRisk` убывает минимум на
`η · ‖∇‖² / 2` под шагом joint — каждая посылка `potential_joint`
(условие спуска по точному спариванию с градиентом, гладкость по
Коши–Буняковскому) РАЗРЯЖЕНА построением. -/
theorem derived_potential_joint (ds : FixedDataset I d) (η : ℝ)
    (hη0 : 0 ≤ η) (hL : 0 < smoothL ds) (heta : η ≤ 1 / smoothL ds)
    (θ : EuclideanSpace ℝ (Fin d)) :
    potential (joint (derivedGrowthState ds η θ))
      - potential (derivedGrowthState ds η θ)
        ≤ -(η * ‖gradOf ds θ‖ ^ 2 / 2) := by
  have hd : ‖(derivedGrowthState ds η θ).stepDir‖ ^ 2
      ≤ ⟪(derivedGrowthState ds η θ).grad,
          (derivedGrowthState ds η θ).stepDir⟫_ℝ := by
    simp only [derivedGrowthState]
    rw [real_inner_self_eq_norm_sq]
  have hmain := potential_joint (derivedGrowthState ds η θ) hL heta hη0 hd
    (derived_emp_smooth ds η hη0 θ)
  have hgj : gainJoint (derivedGrowthState ds η θ)
      = η * ‖gradOf ds θ‖ ^ 2 / 2 := by
    simp [gainJoint, derivedGrowthState]
  have hrj : riskJoint (derivedGrowthState ds η θ) = 0 := by
    simp [riskJoint, derivedEffects, derivedGrowthState]
  have hp : potential (joint (derivedGrowthState ds η θ))
      = energyOf ds (θ - η • gradOf ds θ) := by
    simp [potential, joint, derivedGrowthState, derivedEffects]
  have hps : potential (derivedGrowthState ds η θ) = energyOf ds θ := by
    simp [potential, derivedGrowthState]
  rw [hp, hps, hgj, hrj] at hmain
  rw [hp, hps]
  linarith

end Hagi.System.DerivedState
