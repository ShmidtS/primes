/-
Copyright (c) 2026 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic
import Hagi.System.GrowthState
import Hagi.Optimization.Momentum
import Hagi.Optimization.DREAM

/-!
# StageSemantics — входы стадий на каждый цикл

Исправление двух структурных дефектов, доказанных
регрессиями (`corePremises_two_step_decrease_nonpos`,
`full_cycle_two_step_growth_inconsistent`):

* измеренные эффекты стадий — ВХОД каждого цикла
 (`StageInput`), а не хранимая фиксированная запись; последовательные циклы
 могут нести РАЗНЫЕ измерения;
* траты неотрицательны, а шаг SafeQP активен
 (`0 < eta`) по построению — часть типа входа;
* закон роста сформулирован как ОКНО
 `(1+α_min)·C_t ≤ C_{t+1} ≤ (1+α_cap)·C_t` с
 `α_min ≤ α_cap` — без выдавливания в точную сатурацию
 (контраст: `FrontierScaling.cone_edge_geometric_growth`).

Основные пункты:

* `advance` — один составной цикл по свежим измерениям;
* `Trajectory` — состояния, связанные `advance` с входами на цикл;
* `advance_energy_drop` — однокцикловый сертификат энергии;
* `cone_growth_window` — закон роста без выдавливания;
* ЕДИНАЯ СЕМАНТИКА ПЕРЕХОДА : `advance` —
канон; compose grow/merge/joint/compress эквивалентен ему
по всем полям (`advance_decompose`, rfl); CycleCertificate —
сертификатный контракт (не переход); UnifiedStep —
специализированная реализация (Quantized Mirror Descent),
не дубликат канона.
* `two_cycle_varying_gain_nonvacuous` — конкретный двухцикловый
 свидетель со строго положительными, РАЗЛИЧНЫми усилениями и строго
 убывающей энергией (невозможно в модели фиксированных эффектов
 по `full_cycle_two_step_growth_inconsistent`).
-/

namespace Hagi.Model

open Hagi.System InnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Измеренное свидетельство ОДНОГО цикла роста (с временным индексом).
Неотрицательность трат и активность шага SafeQP —
ПОЛЯ ДОКАЗАТЕЛЬСТВА типа (траты не могут быть отрицательными кредитами;
ненулевое направление должно действовать). -/
structure StageInput (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] where
  /-- Измеренные константы стадий этого цикла. -/
  sp : StageParams
  /-- Измеренные эффекты стадий этого цикла. -/
  eff : StageEffects
  /-- Измеренный зазор слияния этого цикла. -/
  gap : ℝ
  /-- Направление спуска SafeQP этого цикла. -/
  stepDir : X
  /-- Градиент энергии этого цикла. -/
  grad : X
  /-- Траты вычислений честные (неотрицательные) — ВСЕ четыре
 стадии (слияние и сжатие не бесплатны). -/
  h_costs_nn : 0 ≤ eff.growCost ∧ 0 ≤ eff.mergeCost
    ∧ 0 ≤ eff.jointCost ∧ 0 ≤ eff.compressCost
  /-- Траты защищённого риска честные (неотрицательные). -/
  h_risks_nn : 0 ≤ eff.growRisk ∧ 0 ≤ eff.mergeRisk
    ∧ 0 ≤ eff.jointRisk ∧ 0 ≤ eff.compressRisk
  /-- Шаг АКТИВЕН: ненулевое направление действительно двигается. -/
  h_eta_pos : 0 < sp.eta

/-- Один составной цикл роста по СВЕЖИМ измерениям на цикл:
состояние-преемник `S` под входом `u`. Энергия и
ledger берутся из `u` (не хранятся), усиление возможности —
измеренное усиление ЭТОГО цикла. -/
def advance (S : GrowthState X) (u : StageInput X) : GrowthState X where
  weightDim := S.weightDim
  weights := S.weights
  params := S.params - u.sp.eta • u.stepDir
  experts := S.experts + 1
  energy := u.eff.compressEnergy
  protectedRisk := S.protectedRisk + u.eff.growRisk + u.eff.mergeRisk
    + u.eff.jointRisk + u.eff.compressRisk
  budget := S.budget - u.eff.growCost - u.eff.mergeCost
      - u.eff.jointCost - u.eff.compressCost
  gap := u.gap
  dataField := S.dataField
  capability := S.capability + u.eff.growGain
  verifier := S.verifier
  runtimeError := S.runtimeError
  stepDir := u.stepDir
  grad := u.grad
  sp := u.sp
  effects := u.eff

/-- Прогон из `T` циклов: состояния, связанные `advance` с
входами на цикл этого прогона. -/
structure Trajectory (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] where
  /-- Горизонт (число циклов). -/
  T : ℕ
  /-- Состояния `0 .. T`. -/
  state : ℕ → GrowthState X
  /-- Входы на цикл `0 .. T-1`. -/
  input : ℕ → StageInput X
  /-- Каждый шаг — это advance над входом этого цикла. -/
  h_step : ∀ t < T, state (t + 1) = advance (state t) (input t)

/-! ### Зависящие от состояния эффекты (оплачиваемый рост)

Двухшаговая несогласованность
(`Examples/Nonvacuity.full_cycle_two_step_growth_inconsistent`)
показала, что ФИКСИРОВАННЫЙ эффект на траекторию не может поддерживать
геометрический закон роста: усиление должно перевычисляться ИЗ
ТЕКУЩЕГО СОСТОЯНИЯ на каждом цикле. Этот слой делает это явным —
и ОПЛАЧИВАЕМЫМ: стоимость бюджета пропорциональна возможности
(рост не бесплатен), а честность стоимости переносится
конструктивно вдоль последовательности. -/

/-- **Зависящие от состояния эффекты цикла**: измеренные эффекты,
вычисленные ИЗ текущего состояния, а не переносимые. Усиление
`alpha * C_t` (геометрический закон), стоимость бюджета `mu * C_t` (рост
оплачен); остальные элементы — нейтральные заполнители, поэтому
продуктивная динамика изучается изолированно. -/
def stateGrowthEffects (alpha mu : ℝ) (S : GrowthState X) : StageEffects where
  growGain := alpha * S.capability
  growCost := mu * S.capability
  growRisk := 0
  growEnergy := S.energy
  mergeEnergy := S.energy
  mergeRisk := 0
  mergeCost := 0
  jointEnergy := S.energy
  jointRisk := 0
  jointCost := 0
  quantErr := 0
  compressEnergy := S.energy
  compressRisk := 0
  compressCost := 0

/-- Вход на цикл для оплачиваемого цикла продуктивного роста:
эффекты перевычисляются из ТЕКУЩЕГО состояния `S`; честность
пропорциональной траты бюджета — в точности `hcost`. -/
noncomputable def growInput (alpha mu : ℝ) (S : GrowthState X)
    (hcost : 0 ≤ mu * S.capability) : StageInput X where
  sp.eta := 1
  sp.L := 1
  sp.kappa := 0
  sp.s := 0
  eff := stateGrowthEffects alpha mu S
  gap := 0
  stepDir := 0
  grad := 0
  h_costs_nn := ⟨hcost, le_refl _, le_refl _, le_refl _⟩
  h_risks_nn := ⟨le_refl _, ⟨le_refl _, ⟨le_refl _, le_refl _⟩⟩⟩
  h_eta_pos := by norm_num

/-- Один продуктивный цикл роста через зависящую от состояния
семантику: возможность получает в точности `alpha * C_t` — усиление
перевычисляется из ТЕКУЩЕГО состояния на каждом цикле. -/
theorem growAdvance_capability (alpha mu : ℝ) (S : GrowthState X)
    (hcost : 0 ≤ mu * S.capability) :
    (advance S (growInput alpha mu S hcost)).capability
      = S.capability + alpha * S.capability := by
  simp [advance, growInput, stateGrowthEffects]

/-- Один оплаченный цикл тратит в точности `mu * C_t` бюджета. -/
theorem growAdvance_budget (alpha mu : ℝ) (S : GrowthState X)
    (hcost : 0 ≤ mu * S.capability) :
    (advance S (growInput alpha mu S hcost)).budget
      = S.budget - mu * S.capability := by
  simp [advance, growInput, stateGrowthEffects]

/-- **Двухшаговая согласованность (зеркало двухшаговой
несогласованности)**: при оплачиваемых зависящих от состояния эффектах
геометрический закон роста ВЫПОЛНИМ на двух последовательных циклах
— второй цикл перевычисляет И своё усиление, И свою стоимость из
УЖЕ ВЫРОСШЕГО состояния. -/
theorem grow_two_step_consistent (alpha mu : ℝ) (S : GrowthState X)
    (hcost : 0 ≤ mu * S.capability) (hα1 : 0 ≤ 1 + alpha) :
    (advance (advance S (growInput alpha mu S hcost))
      (growInput alpha mu (advance S (growInput alpha mu S hcost))
        (by
          have hcap := growAdvance_capability alpha mu S hcost
          rw [hcap]
          have hrid : mu * (S.capability + alpha * S.capability)
            = (1 + alpha) * (mu * S.capability) := by ring
          rw [hrid]
          exact mul_nonneg hα1 hcost))).capability
      = (1 + alpha) ^ 2 * S.capability := by
  have hcap' : 0 ≤ mu
      * (advance S (growInput alpha mu S hcost)).capability := by
    have h1 := growAdvance_capability alpha mu S hcost
    rw [h1]
    have hrid : mu * (S.capability + alpha * S.capability)
      = (1 + alpha) * (mu * S.capability) := by ring
    rw [hrid]
    exact mul_nonneg hα1 hcost
  have h1 := growAdvance_capability alpha mu S hcost
  have h2 := growAdvance_capability alpha mu
    (advance S (growInput alpha mu S hcost)) hcap'
  rw [h1] at h2
  rw [h2]
  ring

/-- На горизонте оплачиваемый зависящий от состояния цикл
строго продуктивен (возможность строго растёт, когда
`alpha > 0` и старт положителен). -/
theorem grow_strict_productive (alpha mu : ℝ) (S : GrowthState X)
    (hcost : 0 ≤ mu * S.capability) (hα : 0 < alpha)
    (hC : 0 < S.capability) :
    S.capability < (advance S (growInput alpha mu S hcost)).capability := by
  rw [growAdvance_capability]
  linarith [mul_pos hα hC]

/-! ### Устойчивый взлёт на честной оплачиваемой траектории

Рост возможности,
поддерживаемый по ВСЕМУ горизонту настоящими переходами `advance`
с оплачиваемыми зависящими от состояния эффектами, на ОДНОЙ
траектории, несущей возможность, энергию И ledger
бюджета (все метрики из одной динамики). Честность
стоимости `0 <= mu * C_t` переносится КОНСТРУКТИВНО на
каждом шаге, поэтому рекурсии не нужен внешний инвариант. -/

/-- Честная оплачиваемая продуктивная последовательность: каждое состояние несёт
инвариант `0 <= mu * capability`, делая стоимость каждого цикла
честной по построению (в рекурсии внешний инвариант не нужен).
рекурсии). -/
noncomputable def growSeq (alpha mu : ℝ) (hmu : 0 ≤ mu)
    (hα1 : 0 ≤ 1 + alpha)
    (S0 : {s : GrowthState X // 0 ≤ mu * s.capability}) :
    ℕ → {s : GrowthState X // 0 ≤ mu * s.capability}
  | 0 => S0
  | t + 1 =>
    let S := growSeq alpha mu hmu hα1 S0 t
    ⟨advance S.val (growInput alpha mu S.val S.property),
      by
        have hcap := growAdvance_capability alpha mu S.val S.property
        have hrid : mu * (S.val.capability + alpha * S.val.capability)
          = (1 + alpha) * (mu * S.val.capability) := by ring
        rw [hcap, hrid]
        exact mul_nonneg hα1 S.property⟩

/-- **Устойчивый взлёт (закон роста честной траектории)**:
после `t` настоящих оплаченных циклов
`capability = (1 + alpha)^t * C0` — каждый множитель вложен настоящим
переходом, чьё усиление И стоимость перевычислены из
текущего состояния. -/
theorem growSeq_capability (alpha mu : ℝ) (hmu : 0 ≤ mu)
    (hα1 : 0 ≤ 1 + alpha)
    (S0 : {s : GrowthState X // 0 ≤ mu * s.capability}) (t : ℕ) :
    (growSeq alpha mu hmu hα1 S0 t).val.capability
      = (1 + alpha) ^ t * S0.val.capability := by
  induction t with
  | zero => simp [growSeq]
  | succ t ih =>
      have hcap := growAdvance_capability alpha mu (growSeq alpha mu hmu hα1 S0 t).val
        (growSeq alpha mu hmu hα1 S0 t).property
      simp only [growSeq]
      rw [hcap, ih, pow_succ]
      ring

/-- **Единый ledger бюджета на той же траектории**
(возможность и бюджет из ОДНОЙ динамики):
после `t` оплаченных циклов оставшийся бюджет плюс полная трата,
записанная цикл за циклом, равны начальному бюджету в точности:

  `budget(t) + mu * SUM_{i<t} C_i = budget(0)`,

где `C_i = (1 + alpha)^i * C0` — ТА ЖЕ последовательность возможности, что
в `growSeq_capability`. -/
theorem growSeq_budget_ledger (alpha mu : ℝ) (hmu : 0 ≤ mu)
    (hα1 : 0 ≤ 1 + alpha)
    (S0 : {s : GrowthState X // 0 ≤ mu * s.capability}) (t : ℕ) :
    (growSeq alpha mu hmu hα1 S0 t).val.budget
      + mu * (∑ i ∈ Finset.range t,
        (growSeq alpha mu hmu hα1 S0 i).val.capability)
      = S0.val.budget := by
  induction t with
  | zero => simp [growSeq]
  | succ t ih =>
      have hcost := (growSeq alpha mu hmu hα1 S0 t).property
      have hbud := growAdvance_budget alpha mu (growSeq alpha mu hmu hα1 S0 t).val hcost
      have hsum : (∑ i ∈ Finset.range (t + 1),
          (growSeq alpha mu hmu hα1 S0 i).val.capability)
        = (∑ i ∈ Finset.range t,
            (growSeq alpha mu hmu hα1 S0 i).val.capability)
          + (growSeq alpha mu hmu hα1 S0 t).val.capability := by
        rw [Finset.sum_range_succ]
      simp only [growSeq]
      rw [hbud, hsum]
      have hsplit : mu * ((∑ i ∈ Finset.range t,
            (growSeq alpha mu hmu hα1 S0 i).val.capability)
          + (growSeq alpha mu hmu hα1 S0 t).val.capability)
        = mu * (∑ i ∈ Finset.range t,
            (growSeq alpha mu hmu hα1 S0 i).val.capability)
          + mu * (growSeq alpha mu hmu hα1 S0 t).val.capability := by ring
      rw [hsplit]
      linarith [ih]

/-- Оплачиваемая честная траектория на горизонте `T`, собранная из
последовательности, несущей инвариант. -/
noncomputable def growTraj (alpha mu : ℝ) (hmu : 0 ≤ mu)
    (hα1 : 0 ≤ 1 + alpha)
    (S0 : {s : GrowthState X // 0 ≤ mu * s.capability}) (T : ℕ) :
    Trajectory X where
  T := T
  state := fun t => (growSeq alpha mu hmu hα1 S0 t).val
  input := fun t => growInput alpha mu (growSeq alpha mu hmu hα1 S0 t).val
    (growSeq alpha mu hmu hα1 S0 t).property
  h_step := fun t _ => rfl

/-! ### Одноцикловый сертификат энергии -/

/-- **Падение энергии за один цикл по свежим измерениям**: при
законах стадий на цикл (рост / слияние / совместная гладкость / честный
ledger сжатия) энергия после цикла ограничена энергией до цикла минус
сертифицированное падение цикла
`gain + gap + (⟨grad, d⟩ − L·η²‖d‖²/2) − κ·s·quantErr`.
Чистая бухгалтерия: насыщение окна не нужно, и падение может
быть СТРОГО положительным много циклов подряд, потому что каждый
цикл перевымеряет. -/
theorem advance_energy_drop (S : GrowthState X) (u : StageInput X)
    (hgain : u.eff.growEnergy ≤ S.energy - u.eff.growGain)
    (hgap0 : 0 ≤ u.gap)
    (hmerge : u.eff.mergeEnergy
      ≤ u.eff.growEnergy - u.gap)
    (hL : 0 < u.sp.L)
    (heta : u.sp.eta ≤ 1 / u.sp.L)
    (hdesc : ‖u.stepDir‖ ^ 2 ≤ ⟪u.grad, u.stepDir⟫_ℝ)
    (hjoint : u.eff.jointEnergy
      ≤ u.eff.mergeEnergy - u.sp.eta * ⟪u.grad, u.stepDir⟫_ℝ
        + u.sp.L * u.sp.eta ^ 2 * ‖u.stepDir‖ ^ 2 / 2)
    (hledger : u.eff.compressEnergy - u.eff.jointEnergy
      ≤ u.sp.kappa * u.sp.s * u.eff.quantErr) :
    u.eff.compressEnergy ≤ S.energy - (u.eff.growGain + u.gap
      + (u.sp.eta * ⟪u.grad, u.stepDir⟫_ℝ
        - u.sp.L * u.sp.eta ^ 2 * ‖u.stepDir‖ ^ 2 / 2)
      - u.sp.kappa * u.sp.s * u.eff.quantErr) := by
  linarith [hgain, hmerge, hjoint, hledger]

/-! ### Окно роста без выдавливания -/

/-- **Окно роста (без выдавливания в сатурацию)**:
при конусе с минимальной скоростью `α_min` (через продукцию
`γ·D ≤ G`) и ВЕРХНЕМ ОГРАНИЧЕНИИ на РАЗЛИЧНОЙ скорости `α_cap ≥ α_min`
возможность остаётся в окне
`(1+α_min)·C_t ≤ C_{t+1} ≤ (1+α_cap)·C_t` — обе оценки
одновременно выполнимы ПОТОМУ ЧТО они различны (контраст:
точная сатурация `C_{t+1} = (1+α)·C_t`, навязанная, когда одна α
играет обе роли, `FrontierScaling.cone_edge_geometric_growth`). -/
theorem cone_growth_window (C G D : ℕ → ℝ) (α_min α_cap γ : ℝ)
    (hγ : 0 < γ) (hmin : 0 ≤ α_min) (hsep : α_min ≤ α_cap)
    (h_step : ∀ t, C (t + 1) = C t + G t)
    (h_gain : ∀ t, γ * D t ≤ G t)
    (h_cone : ∀ t, α_min / γ * C t ≤ D t)
    (h_upper : ∀ t, G t ≤ α_cap * C t) :
    (1 + α_min) * C t ≤ C (t + 1)
      ∧ C (t + 1) ≤ (1 + α_cap) * C t := by
  -- нижняя граница: конус + отдача
  have hc := h_cone t
  have hg := h_gain t
  have he : γ * (α_min / γ * C t) = α_min * C t := by field_simp
  have hchain : α_min * C t ≤ G t := by
    have h1 : γ * (α_min / γ * C t) ≤ γ * D t :=
      mul_le_mul_of_nonneg_left hc hγ.le
    rw [he] at h1
    exact le_trans h1 hg
  have hlow : (1 + α_min) * C t ≤ C (t + 1) := by
    have hr : (1 + α_min) * C t = C t + α_min * C t := by ring
    rw [h_step t, hr]
    linarith
  -- верхняя граница: cap на прирост
  have hhi : C (t + 1) ≤ (1 + α_cap) * C t := by
    have hu := h_upper t
    have hr : (1 + α_cap) * C t = C t + α_cap * C t := by ring
    rw [h_step t, hr]
    linarith
  exact ⟨hlow, hhi⟩

/-! ### Исправленная семантика непуста: два активных цикла -/

/-- Измерение цикла 2: усиление `4`, зазор `1`, цепочка `19 >= 18 >= 17`
— ещё одно, строго большее усиление. -/
noncomputable def wU2 : StageInput ℝ where
  sp := { eta := 1, L := 1, kappa := 0, s := 0 }
  eff :=
    { growGain := 4, growCost := 1, growRisk := 0, growEnergy := 19
      mergeEnergy := 18, mergeRisk := 0, mergeCost := 0
      jointEnergy := 17, jointRisk := 0, jointCost := 1
      quantErr := 0, compressEnergy := 17, compressRisk := 0, compressCost := 0 }
  gap := 1
  stepDir := 1
  grad := 1
  h_costs_nn := by norm_num
  h_risks_nn := by norm_num
  h_eta_pos := by norm_num


/-- Состояние-свидетель (носитель `X = ℝ`): энергия до цикла `10`,
возможность `1`; направление и градиент `1` (так что окно SafeQP
выполняется точно при `η = 1, L = 1`). -/
noncomputable def wS0 : GrowthState ℝ where
  weightDim := 0
  weights := fun _ => 0
  params := 1
  experts := 0
  energy := 30
  protectedRisk := 0
  budget := 100
  gap := 0
  dataField := 0
  capability := 1
  verifier := 0
  runtimeError := 0
  stepDir := 1
  grad := 1
  sp := { eta := 1, L := 1, kappa := 0, s := 0 }
  effects :=
    { growGain := 0, growCost := 0, growRisk := 0, growEnergy := 0
      mergeEnergy := 0, mergeRisk := 0, mergeCost := 0
      jointEnergy := 0, jointRisk := 0, jointCost := 0
      quantErr := 0, compressEnergy := 0, compressRisk := 0, compressCost := 0 }

/-- Измерение цикла 0: усиление `1`, зазор `1`, цепочка `29 >= 8 >= 7`. -/
noncomputable def wU0 : StageInput ℝ where
  sp := { eta := 1, L := 1, kappa := 0, s := 0 }
  eff :=
    { growGain := 1, growCost := 1, growRisk := 0, growEnergy := 29
      mergeEnergy := 28, mergeRisk := 0, mergeCost := 0
      jointEnergy := 27, jointRisk := 0, jointCost := 1
      quantErr := 0, compressEnergy := 27, compressRisk := 0, compressCost := 0 }
  gap := 1
  stepDir := 1
  grad := 1
  h_costs_nn := by norm_num
  h_risks_nn := by norm_num
  h_eta_pos := by norm_num

/-- Измерение цикла 1: усиление `2`, зазор `1`, цепочка `26 >= 4 >= 3`
— ДРУГОЕ, строго большее усиление. -/
noncomputable def wU1 : StageInput ℝ where
  sp := { eta := 1, L := 1, kappa := 0, s := 0 }
  eff :=
    { growGain := 2, growCost := 1, growRisk := 0, growEnergy := 25
      mergeEnergy := 24, mergeRisk := 0, mergeCost := 0
      jointEnergy := 23, jointRisk := 0, jointCost := 1
      quantErr := 0, compressEnergy := 23, compressRisk := 0, compressCost := 0 }
  gap := 1
  stepDir := 1
  grad := 1
  h_costs_nn := by norm_num
  h_risks_nn := by norm_num
  h_eta_pos := by norm_num

/-- Посылка активности входа переживает один advance: направление
шага/ledger энергии преемника — вход ТОГО ЖЕ цикла,
но СЛЕДУЮЩИЙ цикл перевымеряет; здесь записываем тривиальную
лемму, что `advance` копирует `sp` из входа. -/
theorem advance_sp (S : GrowthState X) (u : StageInput X) :
    (advance S u).sp = u.sp := rfl

theorem eta_pos_of_advance (S : GrowthState X) (u : StageInput X) :
    0 < (advance S u).sp.eta := u.h_eta_pos

/-- **Трёхцикловый свидетель (исправленная семантика непуста
на трёх циклах)**: три последовательных цикла `advance`
по свежим входам со строго положительными РАЗЛИЧНЫМИ измеренными усилениями
(`1`, `2`, `4`), строго убывающей энергией (`30 - 27 - 23 - 17`),
геометрически растущей возможностью (`1 - 2 - 4 - 8`, окно конуса
при `alpha = 1`), активными шагами и честными неотрицательными тратами. В
старой модели фиксированных эффектов это НЕВОЗМОЖНО
(`Hagi.Examples.full_cycle_two_step_growth_inconsistent`). -/
theorem three_cycle_varying_gain_nonvacuous :
    (advance wS0 wU0).energy = 27
    ∧ (advance (advance wS0 wU0) wU1).energy = 23
    ∧ (advance (advance (advance wS0 wU0) wU1) wU2).energy = 17
    ∧ (advance wS0 wU0).capability = 2
    ∧ (advance (advance wS0 wU0) wU1).capability = 4
    ∧ (advance (advance (advance wS0 wU0) wU1) wU2).capability = 8
    ∧ 0 < wU0.eff.growGain
    ∧ 0 < wU1.eff.growGain
    ∧ 0 < wU2.eff.growGain
    ∧ wU0.eff.growGain ≠ wU1.eff.growGain
    ∧ wU1.eff.growGain ≠ wU2.eff.growGain
    ∧ 0 < (advance wS0 wU0).sp.eta
    ∧ 0 < (advance (advance wS0 wU0) wU1).sp.eta
    ∧ 0 < (advance (advance (advance wS0 wU0) wU1) wU2).sp.eta := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [advance, wS0, wU0]; all_goals norm_num
  · simp [advance, wS0, wU0, wU1]; all_goals norm_num
  · simp [advance, wS0, wU0, wU1, wU2]; all_goals norm_num
  · simp [advance, wS0, wU0]; all_goals norm_num
  · simp [advance, wS0, wU0, wU1]; all_goals norm_num
  · simp [advance, wS0, wU0, wU1, wU2]; all_goals norm_num
  · simp [wU0]; all_goals norm_num
  · simp [wU1]; all_goals norm_num
  · simp [wU2]; all_goals norm_num
  · exact ne_of_lt (by simp [wU0, wU1]; all_goals norm_num)
  · exact ne_of_lt (by simp [wU1, wU2]; all_goals norm_num)
  · exact eta_pos_of_advance wS0 wU0
  · exact eta_pos_of_advance (advance wS0 wU0) wU1
  · exact eta_pos_of_advance (advance (advance wS0 wU0) wU1) wU2

/-- Оба цикла-свидетеля удовлетворяют законам стадий на цикл, поэтому
`advance_energy_drop` сертифицирует строго положительные падения. -/
theorem two_cycle_certified_descent :
    (advance wS0 wU0).energy
      <= wS0.energy - (wU0.eff.growGain + wU0.gap
        + (wU0.sp.eta * ⟪wU0.grad, wU0.stepDir⟫_ℝ
          - wU0.sp.L * wU0.sp.eta ^ 2 * ‖wU0.stepDir‖ ^ 2 / 2)
        - wU0.sp.kappa * wU0.sp.s * wU0.eff.quantErr)
    ∧ (advance (advance wS0 wU0) wU1).energy
      <= (advance wS0 wU0).energy - (wU1.eff.growGain + wU1.gap
        + (wU1.sp.eta * ⟪wU1.grad, wU1.stepDir⟫_ℝ
          - wU1.sp.L * wU1.sp.eta ^ 2 * ‖wU1.stepDir‖ ^ 2 / 2)
        - wU1.sp.kappa * wU1.sp.s * wU1.eff.quantErr)
    ∧ (advance (advance (advance wS0 wU0) wU1) wU2).energy
      <= (advance (advance wS0 wU0) wU1).energy - (wU2.eff.growGain
        + wU2.gap
        + (wU2.sp.eta * ⟪wU2.grad, wU2.stepDir⟫_ℝ
          - wU2.sp.L * wU2.sp.eta ^ 2 * ‖wU2.stepDir‖ ^ 2 / 2)
        - wU2.sp.kappa * wU2.sp.s * wU2.eff.quantErr) := by
  constructor
  · refine advance_energy_drop wS0 wU0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals (simp [wS0, wU0]; all_goals norm_num)
  constructor
  · refine advance_energy_drop (advance wS0 wU0) wU1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals (simp [advance, wS0, wU0, wU1]; all_goals norm_num)
  · show wU2.eff.compressEnergy
      <= (advance (advance wS0 wU0) wU1).energy
        - (wU2.eff.growGain + wU2.gap
          + (wU2.sp.eta * ⟪wU2.grad, wU2.stepDir⟫_ℝ
            - wU2.sp.L * wU2.sp.eta ^ 2 * ‖wU2.stepDir‖ ^ 2 / 2)
          - wU2.sp.kappa * wU2.sp.s * wU2.eff.quantErr)
    refine advance_energy_drop (advance (advance wS0 wU0) wU1) wU2
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals (simp [advance, wS0, wU0, wU1, wU2]; all_goals norm_num)

/-! ### Усиление: поля, телескоп, привязанный к состоянию взлёт -/

/-- Ledger энергии преемника дословно берётся из входа
цикла. -/
theorem advance_energy (S : GrowthState X) (u : StageInput X) :
    (advance S u).energy = u.eff.compressEnergy := rfl

/-- Возможность преемника прибавляет измеренное усиление ЭТОГО цикла. -/
theorem advance_capability (S : GrowthState X) (u : StageInput X) :
    (advance S u).capability = S.capability + u.eff.growGain := rfl

/-- **Привязанная к состоянию геометрическая амплификация** (исправленный взлёт):
если каждый цикл траектории измеряет усиление не менее
`alpha * C_t` (коллапс конус+продукция из
`cone_edge_geometric_growth`, теперь с усилениями на цикл, СВОБОДНО меняющимися), то
возможность растёт геометрически:
`(state T).capability >= (1+alpha)^T * (state 0).capability`.
В отличие от гипотез вида `state_capability_takeoff` (невыполнимых
при `T >= 2` в модели фиксированных эффектов,
`full_cycle_two_step_growth_inconsistent`), эти гипотезы
РЕАЛИЗУЮТСЯ свидетелем ниже. -/
theorem capability_growth_amplified (tr : Trajectory X) (alpha : ℝ)
    (hα : 0 ≤ alpha)
    (hgain : ∀ t < tr.T,
      alpha * (tr.state t).capability ≤ (tr.input t).eff.growGain)
    (t : ℕ) (ht : t ≤ tr.T) :
    (1 + alpha) ^ t * (tr.state 0).capability
      ≤ (tr.state t).capability := by
  induction t with
  | zero => simp
  | succ n ih =>
    have hn : n ≤ tr.T := by omega
    have hstep := tr.h_step n (by omega)
    have hg := hgain n (by omega)
    have hcap : (tr.state (n + 1)).capability
        = (tr.state n).capability + (tr.input n).eff.growGain := by
      rw [hstep]; exact advance_capability _ _
    have h1p : 0 ≤ 1 + alpha := by linarith
    have hmul : (1 + alpha) ^ n * (1 + alpha) * (tr.state 0).capability
        ≤ (1 + alpha) * (tr.state n).capability := by
      have hih := ih (by omega)
      have hII : (1 + alpha) ^ n * (tr.state 0).capability * (1 + alpha)
          ≤ (tr.state n).capability * (1 + alpha) :=
        mul_le_mul_of_nonneg_right hih h1p
      have hI2 : (1 + alpha) ^ n * (1 + alpha) * (tr.state 0).capability
          = (1 + alpha) ^ n * (tr.state 0).capability * (1 + alpha) := by
        ring
      rw [hI2, mul_comm (1 + alpha) (tr.state n).capability]
      exact hII
    have hr2 : (1 + alpha) * (tr.state n).capability
        = (tr.state n).capability
          + alpha * (tr.state n).capability := by ring
    calc (1 + alpha) ^ (n + 1) * (tr.state 0).capability
        = (1 + alpha) ^ n * (1 + alpha) * (tr.state 0).capability := by ring
      _ ≤ (1 + alpha) * (tr.state n).capability := hmul
      _ ≤ (tr.state n).capability + (tr.input n).eff.growGain := by
          rw [hr2]; linarith [hg]
      _ = (tr.state (n + 1)).capability := by rw [hcap]

/-- **Телескоп сертифицированных падений на цикл**: если каждый цикл
траектории сертифицирует падение энергии не менее `d0 >= 0` по
СВЕЖЕМУ измерению (`advance_energy_drop`, насыщенный до `d0`), то
`(state t).energy <= (state 0).energy - t * d0` — многоцикловый
сертификат прогресса (невозможен в модели фиксированных эффектов,
где два цикла уже делают сертификат неположительным,
`corePremises_two_step_decrease_nonpos`). -/
theorem trajectory_energy_telescope (tr : Trajectory X) (d0 : ℝ)
    (hd0 : 0 ≤ d0)
    (hdrop : ∀ t < tr.T,
      (tr.input t).eff.compressEnergy
        ≤ (tr.state t).energy - d0)
    (t : ℕ) (ht : t ≤ tr.T) :
    (tr.state t).energy ≤ (tr.state 0).energy - (t : ℝ) * d0 := by
  induction t with
  | zero => simp
  | succ n ih =>
    have hn : n ≤ tr.T := by omega
    have hstep := tr.h_step n (by omega)
    have hd := hdrop n (by omega)
    have hE : (tr.state (n + 1)).energy
        = (tr.input n).eff.compressEnergy := by
      rw [hstep]; exact advance_energy _ _
    have hprev := ih hn
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_cast
    calc (tr.state (n + 1)).energy
        = (tr.input n).eff.compressEnergy := hE
      _ ≤ (tr.state n).energy - d0 := hd
      _ ≤ (tr.state 0).energy - (n : ℝ) * d0 - d0 := by
          linarith [hprev]
      _ = (tr.state 0).energy - ((n + 1 : ℕ) : ℝ) * d0 := by
          rw [hcast]; linarith [hd0]

/-! ### Унификация: старый сертификат доминируется падением цикла -/

/-- **Доминирование сертификатов (мост старый → новый)**: одно полное
падение на цикл (скобка `advance_energy_drop`) доминирует над
старым сертификатом `System.verify` `growGain + gap + eta*||d||^2/2 -
kappa*s/2` whenever the SafeQP window holds (`eta <= 1/L`,
`||d||^2 <= <grad,d>`): окно насыщает
`L*eta^2*||d||^2 <= eta*||d||^2`, а конус даёт
`eta*||d||^2 <= eta*<grad,d>` — то же выдавливание, что вызывало
двухцикловое препятствие, теперь использованное конструктивно: LEDGER
старой модели — НИЖНЯЯ ОЦЕНКА реального прогресса на цикл
исправленной. -/
theorem cycle_drop_ge_certificate (u : StageInput X)
    (hdesc : ‖u.stepDir‖ ^ 2 ≤ ⟪u.grad, u.stepDir⟫_ℝ)
    (heta : u.sp.eta ≤ 1 / u.sp.L)
    (hL : 0 < u.sp.L) :
    u.eff.growGain + u.gap
      + (u.sp.eta * ⟪u.grad, u.stepDir⟫_ℝ
        - u.sp.L * u.sp.eta ^ 2 * ‖u.stepDir‖ ^ 2 / 2)
      ≥ u.eff.growGain + u.gap + u.sp.eta * ‖u.stepDir‖ ^ 2 / 2 := by
  set eta := u.sp.eta with hE
  set L := u.sp.L with hLE
  set N := ‖u.stepDir‖ ^ 2 with hN
  set I := ⟪u.grad, u.stepDir⟫_ℝ with hI
  have heta0 : 0 ≤ eta := le_trans (by linarith) (le_of_lt u.h_eta_pos)
  have hetaL : eta * L ≤ 1 := by
    calc eta * L ≤ (1 / L) * L := mul_le_mul_of_nonneg_right heta hL.le
      _ = 1 := by field_simp
  have hGN : 0 ≤ eta * N := mul_nonneg heta0 (sq_nonneg _)
  have h1a : eta * N ≤ eta * I := mul_le_mul_of_nonneg_left hdesc heta0
  have h1b : L * eta ^ 2 * N ≤ eta * N := by nlinarith [hetaL, hGN]
  linarith

/-! ### Унификация: свидетель реализует амплификацию -/

/-- Трёхцикловая траектория-свидетель: состояния, связанные
`advance` по свежим входам `wU0, wU1, wU2`. -/
noncomputable def wTraj : Trajectory ℝ where
  T := 3
  state := fun t =>
    if t = 0 then wS0
    else if t = 1 then advance wS0 wU0
    else if t = 2 then advance (advance wS0 wU0) wU1
    else advance (advance (advance wS0 wU0) wU1) wU2
  input := fun t =>
    if t = 0 then wU0 else if t = 1 then wU1 else wU2
  h_step := by
    intro t ht
    have ht3 : t < 3 := ht
    interval_cases t
    all_goals simp [advance]

/-- Двухцикловая траектория-свидетель:
первые два шага wTraj, горизонт T = 2. -/
noncomputable def wTraj2 : Trajectory ℝ where
  T := 2
  state := fun t =>
    if t = 0 then wS0
    else if t = 1 then advance wS0 wU0
    else advance (advance wS0 wU0) wU1
  input := fun t => if t = 0 then wU0 else wU1
  h_step := by
    intro t ht
    have ht2 : t < 2 := ht
    interval_cases t
    all_goals simp [advance]

/-- VACUITY-GATE WITNESS: рост на T = 2 СТРОГО реализован — (1+1)^2 * 1 = 4
— минимальный горизонт, на котором старая linked-форма капстоуна
уже противоречива. -/
theorem witness_geometric_growth_realized_T2 :
    (1 + (1:ℝ)) ^ 2 * (wTraj2.state 0).capability
      ≤ (wTraj2.state 2).capability := by
  have hα : 0 ≤ (1:ℝ) := by norm_num
  have hg : ∀ t < wTraj2.T,
      (1:ℝ) * (wTraj2.state t).capability
        ≤ (wTraj2.input t).eff.growGain := by
    intro t ht
    have ht2 : t < 2 := ht
    interval_cases t
    all_goals simp [wTraj2, advance, wS0, wU0, wU1]
    all_goals norm_num
  have hT : (2:ℕ) ≤ wTraj2.T := by simp [wTraj2]
  have hres := capability_growth_amplified wTraj2 (1:ℝ) hα hg 2 hT
  have hstate2 : wTraj2.state 2
      = advance (advance wS0 wU0) wU1 := by
    simp [wTraj2]
  have hcap2 : (advance (advance wS0 wU0) wU1).capability = 4 := by
    simp [advance, wS0, wU0, wU1]
    all_goals norm_num
  have hstate0 : wTraj2.state 0 = wS0 := by simp [wTraj2]
  rw [hstate0, hstate2, hcap2]
  have hcap0 : wS0.capability = 1 := by simp [wS0]
  rw [hcap0]
  norm_num

/-- Теорема об амплификации на свидетеле: привязанный
к состоянию геометрический взлёт `(1+1)^3 * 1 = 8` РЕАЛИЗУЕТСЯ —
исправленная семантика доказывает ключевой рост, который СТАРАЯ модель
могла лишь пусто сформулировать (linked-форма была несогласованна
при `T >= 2`). -/
theorem witness_geometric_growth_realized :
    (1 + (1:ℝ)) ^ 3 * (wTraj.state 0).capability
      ≤ (wTraj.state 3).capability := by
  have hα : 0 ≤ (1:ℝ) := by norm_num
  have hg : ∀ t < wTraj.T,
      (1:ℝ) * (wTraj.state t).capability
        ≤ (wTraj.input t).eff.growGain := by
    intro t ht
    have ht3 : t < 3 := ht
    interval_cases t
    all_goals simp [wTraj, advance, wS0, wU0, wU1, wU2]
    all_goals norm_num
  have hT : (3:ℕ) ≤ wTraj.T := by simp [wTraj]
  have hres := capability_growth_amplified wTraj (1:ℝ) hα hg 3 hT
  have hstate3 : wTraj.state 3
      = advance (advance (advance wS0 wU0) wU1) wU2 := by
    simp [wTraj]
  have hcap3 : (advance (advance (advance wS0 wU0) wU1) wU2).capability = 8 := by
    simp [advance, wS0, wU0, wU1, wU2]
    all_goals norm_num
  have hstate0 : wTraj.state 0 = wS0 := by simp [wTraj]
  rw [hstate0, hstate3, hcap3]
  have hcap0 : wS0.capability = 1 := by simp [wS0]
  rw [hcap0]
  norm_num

/-! ### Завершение: исправленная модель завершается по расписанию -/

/-- **Оценка завершения для исправленных траекторий** (унификация
с канонической машиной Ляпунова): если каждый цикл сертифицирует
падение не менее `d0 > 0` и энергия никогда не опускается ниже
пола `Emin`, весь горизонт ограничен бюджетом:
`T <= (E_0 - Emin)/d0`. Это многоцикловое обобщение
арифметики одноциклового сертификата — в СТАРОЙ модели фиксированных эффектов
два последовательных цикла уже делали сертифицированное падение
неположительным (`corePremises_two_step_decrease_nonpos`), так что
горизонт с ПОЛОЖИТЕЛЬНЫМ `d0` был невыполним; в исправленной семантике
он реализуется (см. `two_cycle_certified_descent`). Цепочка
делегирования: `trajectory_energy_telescope` + пол энергии +
арифметика в стиле `Hagi.Foundations.lyapunov_divides`. -/
theorem trajectory_termination (tr : Trajectory X) (Emin d0 : ℝ)
    (hd0 : 0 < d0)
    (hdrop : ∀ t < tr.T,
      (tr.input t).eff.compressEnergy
        ≤ (tr.state t).energy - d0)
    (hfloor : ∀ t ≤ tr.T, Emin ≤ (tr.state t).energy) :
    (tr.T : ℝ) ≤ ((tr.state 0).energy - Emin) / d0 := by
  have htel := trajectory_energy_telescope tr d0 hd0.le hdrop tr.T
    (Nat.le_refl _)
  have hEk : Emin ≤ (tr.state tr.T).energy := hfloor tr.T (Nat.le_refl _)
  have hkey : (tr.state 0).energy - Emin ≥ (tr.T : ℝ) * d0 := by
    calc (tr.state 0).energy - Emin
        ≥ (tr.state 0).energy - (tr.state tr.T).energy := by
          linarith [hEk]
      _ ≥ (tr.T : ℝ) * d0 := by linarith [htel]
  exact (le_div_iff₀ hd0).mpr hkey

/-! ### Честные ledger'ы: типизированная неотрицательность двигает бухгалтерию -/

/-- **Бюджет никогда не растёт** (типизированная честность): траты
вычислений неотрицательны по ПОЛЯМ ДОКАЗАТЕЛЬСТВА
входа (`StageInput.h_costs_nn`), поэтому ledger бюджета строго следует
тратам — advance может только сжигать, а не чеканить бюджет. -/
theorem advance_budget_le (S : GrowthState X) (u : StageInput X) :
    (advance S u).budget ≤ S.budget := by
  have h1 : (0:ℝ) ≤ u.eff.growCost + u.eff.mergeCost
      + u.eff.jointCost + u.eff.compressCost := by
    obtain ⟨h1, h2, h3, h4⟩ := u.h_costs_nn
    linarith
  have hE : (advance S u).budget
      = S.budget - (u.eff.growCost + u.eff.mergeCost
          + u.eff.jointCost + u.eff.compressCost) := by
    simp only [advance]; ring
  linarith

/-- **Защищённый риск никогда не убывает** (типизированная честность): траты
риска неотрицательны по `StageInput.h_risks_nn`, поэтому
ledger защищённой области только накапливается. -/
theorem advance_risk_ge (S : GrowthState X) (u : StageInput X) :
    S.protectedRisk ≤ (advance S u).protectedRisk := by
  have h1 : (0:ℝ) ≤ u.eff.growRisk + u.eff.mergeRisk
      + u.eff.jointRisk + u.eff.compressRisk := by
    obtain ⟨h1, h2, h3, h4⟩ := u.h_risks_nn
    linarith
  have hE : (advance S u).protectedRisk
      = S.protectedRisk + (u.eff.growRisk + u.eff.mergeRisk
        + u.eff.jointRisk + u.eff.compressRisk) := by
    simp [advance]; ring
  linarith

/-- **Монотонность ledger вдоль траектории** (унификация
типизированной неотрицательности с многоцикловой бухгалтерией): на любом прогоне
бюджет не растёт, а защищённый риск не сокращается. -/
theorem trajectory_ledgers_monotone (tr : Trajectory X) (t : ℕ)
    (ht : t ≤ tr.T) :
    (tr.state t).budget ≤ (tr.state 0).budget
    ∧ (tr.state 0).protectedRisk ≤ (tr.state t).protectedRisk := by
  induction t with
  | zero => simp
  | succ n ih =>
    have hn : n ≤ tr.T := by omega
    obtain ⟨hb, hr⟩ := ih hn
    have hstep := tr.h_step n (by omega)
    constructor
    · rw [hstep]
      exact le_trans (advance_budget_le _ _) hb
    · rw [hstep]
      exact le_trans hr (advance_risk_ge _ _)

end Hagi.Model
