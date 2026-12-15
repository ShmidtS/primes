/-
Copyright (c) 2025 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/
import Hagi.Math.Foundations.StageCalculus
import Hagi.Math.Foundations.Potential
import Hagi.Math.Foundations.Telescope
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import Hagi.Learning.TrainingTransition

import Hagi.Math.Foundations.StageCalculus
import Hagi.Math.Foundations.Potential
import Hagi.Math.Foundations.Telescope
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import Hagi.Learning.TrainingTransition
set_option linter.style.header false

/-!
# Единая структура цикла роста

Состояние цикла роста, потенциал `Φ = energy + protectedRisk`,
четыре перехода стадий (рост, слияние, совместный шаг, сжатие) и
законы потенциала по стадиям и в композиции. Измеренные эффекты стадий —
входы `h_emp_`: за ними не стоит никакой теоремы обучения или верификатора.
-/

open Finset Real InnerProductSpace

namespace Hagi.System

/-! ## Защищённый бюджет ошибок между поколениями -/

/-- Если `reg (t+1) − reg t ≤ epsReg` и
`spend (t+1) − spend t ≤ b` для всех `t < T`, то
`reg T − reg 0 ≤ T * epsReg` и `spend T − spend 0 ≤ T * b`. -/
theorem protected_generation_budget (T : ℕ) (epsReg b : ℝ)
    (reg spend : ℕ → ℝ)
    (hreg : ∀ t, t < T → reg (t + 1) - reg t ≤ epsReg)
    (hspend : ∀ t, t < T → spend (t + 1) - spend t ≤ b) :
    reg T - reg 0 ≤ T * epsReg ∧ spend T - spend 0 ≤ T * b := by
  -- -- автономная вспомогательная телескопическая лемма
  have hsum : ∀ (T : ℕ) (f : ℕ → ℝ) (c : ℝ),
      (∀ t, t < T → f (t + 1) - f t ≤ c) → f T - f 0 ≤ T * c := by
    intro T
    induction T with
    | zero => intro f c _; simp
    | succ T ih =>
        intro f c hf
        have hlt : T < T + 1 := Nat.lt_succ_self T
        have hstep := hf T hlt
        have hprev : f T - f 0 ≤ T * c :=
          ih f c (fun t ht => hf t (Nat.lt_trans ht hlt))
        have hcast : ((T + 1 : ℕ) : ℝ) = (T : ℝ) + 1 := by
          norm_num
        rw [hcast]
        linarith
  constructor
  · exact hsum T reg epsReg hreg
  · exact hsum T spend b hspend

/-! ## Семантика цикла роста

Запись состояния `GrowthState` с потенциалом
`Φ = energy + protectedRisk` (energy = сертифицированная по весам токенов
обратная KL; protectedRisk = бюджет регрессии на защищённом домене)
и картами наблюдений verify / measure / discover.
discover. -/

noncomputable section GrowthLoop

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Измеренные константы стадий одного поколения роста:
η (шаг SafeQP), L (гладкость), κ (кривизна энергии), s (сетка). -/
structure StageParams where
  /-- Размер шага SafeQP η (аналитически: ≤ 1/L). -/
  eta : ℝ
  /-- Измеренная константа гладкости L энергии. -/
  L : ℝ
  /-- Измеренная кривизна энергии κ относительно квантования. -/
  kappa : ℝ
  /-- Шаг троичной сетки s. -/
  s : ℝ

structure StageEffects where
  /-- Стадия роста: измеренный выигрыш, стоимость бюджета, защищённый риск, энергия после.
    -- -- пробел реализации: нет конкретной операции синтеза экспертов. -/
  growGain : ℝ
  growCost : ℝ
  growRisk : ℝ
  growEnergy : ℝ
  /-- Стадия слияния: энергия после и защищённый риск (миксер F3;
       часть параметров — ортонормальный путь миксера RealF3 — `reBlock`,
       ортогональность). -/
  mergeEnergy : ℝ
  mergeRisk : ℝ
  /-- Стадия слияния: стоимость вычислений. -/
  mergeCost : ℝ
  /-- Стадия совместного шага: энергия после, защищённый риск, стоимость вычислений. -/
  jointEnergy : ℝ
  jointRisk : ℝ
  jointCost : ℝ
  /-- Стадия сжатия: относительное искажение квантования (≤ 1/2),
       энергия после, защищённый риск.
    -- -- пробел реализации: нет конкретного поднятия до Fin троичного
       округления (`Hagi/Energy/Ternary` — только входной уровень). -/
  quantErr : ℝ
  compressEnergy : ℝ
  compressRisk : ℝ
  /-- Стадия сжатия: стоимость вычислений. -/
  compressCost : ℝ

/-- Состояние цикла роста: веса, параметры, число экспертов,
измеренная энергия (сертифицированная по весам токенов обратная KL),
защищённый риск, бюджет, зазор Дженсена и измеренные
поля эффекта энергия/риск/стоимость по стадиям (входы h_emp_
теорем о стадиях). -/
structure GrowthState (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] where
  /-- Число сжатых весов. -/
  weightDim : ℕ
  /-- Сжатые веса (полезная нагрузка до сжатия). -/
  weights : Fin weightDim → ℝ
  /-- Вектор параметров слитой модели. -/
  params : X
  /-- Число доменных экспертов в пуле. -/
  experts : ℕ
  /-- Сертификат E обратной KL / CE по весам токенов (`tokenKLTotal`). -/
  energy : ℝ
  /-- Накопленная регрессия на защищённом домене (`protected_generation_budget`). -/
  protectedRisk : ℝ
  /-- Оставшийся бюджет вычислений (`marginalValue_law`). -/
  budget : ℝ
  /-- Зазор Дженсена / ансамбля G ≥ 0 (`merge_stage_concat_adapter`). -/
  gap : ℝ
  /-- Расходимость D-поля смеси данных (`divField`). -/
  dataField : ℝ
  /-- Сертификат способности Γ (`capability_gain_transfer`). -/
  capability : ℝ
  /-- Доверие к верификатору.
  -- -- пробел реализации: теории доверия верификатору/аудиту пока нет. -/
  verifier : ℝ
  /-- Оценка ошибки времени исполнения (телескоп ErrorProp). -/
  runtimeError : ℝ
  /-- Направление спуска SafeQP d* (выход `safeQP_descent`). -/
  stepDir : X
  /-- Градиент энергии g₀ в текущих параметрах. -/
  grad : X
  /-- Измеренные константы стадий. -/
  sp : StageParams
  /-- Измеренные поля эффекта по стадиям (входы h_emp_),
   сгруппированные в одну запись. -/
  effects : StageEffects

/-- Потенциал `Φ := energy + protectedRisk`. -/
def potential (S : GrowthState X) : ℝ := S.energy + S.protectedRisk

/-- Сертифицированный выигрыш стадии роста (измеренное поле; никакая
теорема обучения за ним не стоит). -/
def gainGrow (S : GrowthState X) : ℝ := S.effects.growGain

/-- Стоимость стадии роста по Φ (защищённый риск; бюджет вне Φ). -/
def riskGrow (S : GrowthState X) : ℝ := S.effects.growRisk

/-- Сертифицированный выигрыш стадии слияния: сам зазор Дженсена G. -/
def gainMerge (S : GrowthState X) : ℝ := S.gap

/-- Стоимость стадии слияния по Φ (защищённый риск). -/
def riskMerge (S : GrowthState X) : ℝ := S.effects.mergeRisk

/-- Выигрыш стадии совместного шага `eta * ‖stepDir‖² / 2`. -/
def gainJoint (S : GrowthState X) : ℝ := S.sp.eta * ‖S.stepDir‖ ^ 2 / 2

/-- Стоимость стадии совместного шага по Φ (защищённый риск). -/
def riskJoint (S : GrowthState X) : ℝ := S.effects.jointRisk

/-- Выигрыш стадии сжатия: ИЗМЕРЕННАЯ экономия энергии
стадии сжатия (энергия до − compressEnergy), а не
объявленный ноль. Если сжатие не понижает энергию, выигрыш
≤ 0, и оценка потенциала соответственно ухудшается. -/
def gainCompress (S : GrowthState X) : ℝ :=
  S.energy - S.effects.compressEnergy

/-- Стоимость стадии сжатия `kappa * s / 2 + compressRisk`. -/
def costCompress (S : GrowthState X) : ℝ :=
  S.sp.kappa * S.sp.s / 2 + S.effects.compressRisk

/-! ### Переходы стадий -/

/-- **Рост**: новое поколение из данных фронтира — добавлены один эксперт и
одна трата бюджета; эффекты энергия/риск — измеренные
поля (честный пробел: нет конкретного синтеза экспертов). -/
def grow (S : GrowthState X) : GrowthState X where
  weightDim := S.weightDim
  weights := S.weights
  params := S.params
  experts := S.experts + 1
  energy := S.effects.growEnergy
  protectedRisk := S.protectedRisk + S.effects.growRisk
  budget := S.budget - S.effects.growCost
  gap := S.gap
  dataField := S.dataField
  capability := S.capability + S.effects.growGain
  verifier := S.verifier
  runtimeError := S.runtimeError
  stepDir := S.stepDir
  grad := S.grad
  sp := S.sp
  effects := S.effects

/-- **Слияние**: пул, слитый через F3 (путь параметров: ортонормальный
миксер RealF3); эффект энергии — закон зазора адаптера Concat
на `mergeEnergy`. -/
def merge (S : GrowthState X) : GrowthState X where
  weightDim := S.weightDim
  weights := S.weights
  params := S.params
  experts := S.experts
  energy := S.effects.mergeEnergy
  protectedRisk := S.protectedRisk + S.effects.mergeRisk
  budget := S.budget - S.effects.mergeCost
  gap := S.gap
  dataField := S.dataField
  capability := S.capability
  verifier := S.verifier
  runtimeError := S.runtimeError
  stepDir := S.stepDir
  grad := S.grad
  sp := S.sp
  effects := S.effects

/-- **Совместный шаг**: один сертифицированный SafeQP шаг уточнения — обновление
параметров θ ↦ θ − η·d* КОНКРЕТНО (`safeQP_descent` даёт d*); энергия
после шага — измеренная `jointEnergy`. -/
def joint (S : GrowthState X) : GrowthState X where
  weightDim := S.weightDim
  weights := S.weights
  params := S.params - S.sp.eta • S.stepDir
  experts := S.experts
  energy := S.effects.jointEnergy
  protectedRisk := S.protectedRisk + S.effects.jointRisk
  budget := S.budget - S.effects.jointCost
  gap := S.gap
  dataField := S.dataField
  capability := S.capability
  verifier := S.verifier
  runtimeError := S.runtimeError
  stepDir := S.stepDir
  grad := S.grad
  sp := S.sp
  effects := S.effects

/-- **Сжатие**: троичное сжатие весов; само округление
весов — пробел реализации (теория только входного уровня в
`Hagi/Energy/Ternary`), эффект энергии — измеренная
`compressEnergy`, ограниченная через `compress_stage`. -/
def compress (S : GrowthState X) : GrowthState X where
  weightDim := S.weightDim
  weights := S.weights
  params := S.params
  experts := S.experts
  energy := S.effects.compressEnergy
  protectedRisk := S.protectedRisk + S.effects.compressRisk
  budget := S.budget - S.effects.compressCost
  gap := S.gap
  dataField := S.dataField
  capability := S.capability
  verifier := S.verifier
  runtimeError := S.runtimeError
  stepDir := S.stepDir
  grad := S.grad
  sp := S.sp
  effects := S.effects

/-! ### Карты наблюдений -/

/-- Сертификат завершения: сертифицированное убывание Φ за цикл
(сумма стадий), трата защищённого риска и трата бюджета. -/
structure Certificate where
  /-- Сертифицированное убывание Φ за поколение (сумма стадий). -/
  decrease : ℝ
  /-- Защищённый риск, потраченный в поколении. -/
  riskSpend : ℝ
  /-- Вычислительный бюджет, потраченный в поколении.
   Семантика учёта (единый план §5.4):
   покрывает ТОЛЬКО стадии роста и совместного шага
   (`growCost + jointCost`); стоимость сжатия
  `costCompress` намеренно НЕ является тратой бюджета
  — она входит в потенциал Φ через `riskSpend`/
  `potential_compress` (штраф, а не ресурс). -/
  budgetSpend : ℝ

/-- Запись измерения: наблюдаемый снимок состояния по
энергия/шаг/зазор/риск/бюджет. -/
structure Metrics where
  energy : ℝ
  stepNorm : ℝ
  gap : ℝ
  risk : ℝ
  budget : ℝ

/-- Действие-кандидат контроллера, ранжируемое по приросту индекса Гиттинса
на единицу стоимости (`gittins_index_max`). -/
structure Candidate where
  /-- Сертифицированный выигрыш ΔI кандидата. -/
  gain : ℝ
  /-- Стоимость кандидата ΔT по астрономическому времени. -/
  cost : ℝ

/-- **verify**: сертификат, испускаемый из сертифицированных величин
состояния — сумма стадий growGain + G + η‖d*‖²/2 − κs/2. Корректность —
`certificate_sound`: когда гипотезы стадий выполнены, реальное
убывание Φ не меньше сертификатного. -/
def verify (S : GrowthState X) : Certificate where
  decrease := S.effects.growGain + S.gap + gainJoint S
      - S.sp.kappa * S.sp.s / 2
  riskSpend := S.effects.growRisk + S.effects.mergeRisk
      + S.effects.jointRisk + S.effects.compressRisk
  budgetSpend := S.effects.growCost + S.effects.mergeCost
      + S.effects.jointCost + S.effects.compressCost

/-- `verify` дефинициально разворачивается в сумму стадий
`growGain + gap + eta*||stepDir||^2/2 - kappa*s/2`). -/
theorem verify_decrease (S : GrowthState X) :
    (verify S).decrease
      = S.effects.growGain + S.gap
        + S.sp.eta * ‖S.stepDir‖ ^ 2 / 2
        - S.sp.kappa * S.sp.s / 2 := rfl

/-- **measure**: наблюдаемый снимок состояния. -/
def measure (S : GrowthState X) : Metrics where
  energy := S.energy
  stepNorm := ‖S.stepDir‖
  gap := S.gap
  risk := S.protectedRisk
  budget := S.budget

/-- **discover**: кандидат роста фронтира с его отношением Гиттинса.
 -- пробел реализации: реальное перечисление кандидатов (скан
архитектурного компилятора) не формализовано; карта возвращает
сертифицированную пару действия роста. -/
def discover (S : GrowthState X) : Candidate where
  gain := S.effects.growGain
  cost := S.effects.growCost

/-! ### Законы потенциала по стадиям -/

/-- Если измеренная энергия стадии роста убывает на выигрыш
(h_emp_grow), то Φ убывает не менее чем на
`gainGrow − riskGrow`. -/
theorem potential_grow (S : GrowthState X)
    (h_emp_grow : S.effects.growEnergy ≤ S.energy - gainGrow S) :
    potential (grow S) - potential S ≤ -gainGrow S + riskGrow S := by
  have hp : potential (grow S)
      = S.effects.growEnergy + (S.protectedRisk + S.effects.growRisk) := rfl
  have hps : potential S = S.energy + S.protectedRisk := rfl
  have hgg : gainGrow S = S.effects.growGain := rfl
  have hcg : riskGrow S = S.effects.growRisk := rfl
  linarith

/-- Если измеренная энергия стадии слияния убывает на зазор
(h_emp_merge), то Φ убывает не менее чем на
`gainMerge − riskMerge`. -/
theorem potential_merge (S : GrowthState X)
    (h_emp_merge : S.effects.mergeEnergy ≤ S.energy - gainMerge S) :
    potential (merge S) - potential S ≤ -gainMerge S + riskMerge S := by
  -- -- содержание — `merge_stage` (Emerged ≤ Emean − G); знак
  -- -- G ≥ 0 принадлежит адаптеру Concat — свободного параметра нет
  have hp : potential (merge S)
      = S.effects.mergeEnergy + (S.protectedRisk + S.effects.mergeRisk) := rfl
  have hps : potential S = S.energy + S.protectedRisk := rfl
  have hgm : gainMerge S = S.gap := rfl
  have hcm : riskMerge S = S.effects.mergeRisk := rfl
  linarith

/-- При `0 < L`, `0 ≤ eta ≤ 1/L`, гипотезе спуска SafeQP
и посылке гладкости (h_emp_) Φ убывает
не менее чем на `gainJoint − riskJoint`. -/
theorem potential_joint (S : GrowthState X)
    (hL : 0 < S.sp.L) (heta : S.sp.eta ≤ 1 / S.sp.L) (heta0 : 0 ≤ S.sp.eta)
    (hdescent : ‖S.stepDir‖ ^ 2 ≤ ⟪S.grad, S.stepDir⟫_ℝ)
    (h_emp_smooth : S.effects.jointEnergy ≤ S.energy - S.sp.eta * ⟪S.grad, S.stepDir⟫_ℝ
      + S.sp.L * S.sp.eta ^ 2 * ‖S.stepDir‖ ^ 2 / 2) :
    potential (joint S) - potential S ≤ -gainJoint S + riskJoint S := by
  have hj : S.effects.jointEnergy ≤ S.energy - gainJoint S :=
    Hagi.Foundations.joint_stage S.sp.L S.sp.eta ‖S.stepDir‖ ⟪S.grad, S.stepDir⟫_ℝ
      S.effects.jointEnergy S.energy hL heta heta0 hdescent h_emp_smooth
  have hp : potential (joint S)
      = S.effects.jointEnergy + (S.protectedRisk + S.effects.jointRisk) := rfl
  have hps : potential S = S.energy + S.protectedRisk := rfl
  have hcj : riskJoint S = S.effects.jointRisk := rfl
  linarith

/-- При посылках стадии сжатия (h_emp_ — искажение и
оценки Липшица) Φ возрастает не более чем
на `costCompress` (выигрышная сторона ноль). -/
theorem potential_compress (S : GrowthState X)
    (hkappa : 0 ≤ S.sp.kappa) (hs : 0 ≤ S.sp.s) (hdn : 0 ≤ S.effects.quantErr)
    (h_emp_dist : S.effects.quantErr ≤ 1 / 2)
    (h_emp_lip : S.effects.compressEnergy - S.energy ≤ S.sp.kappa * S.sp.s * S.effects.quantErr) :
    potential (compress S) - potential S
      ≤ -gainCompress S + costCompress S := by
  have hc : S.effects.compressEnergy - S.energy ≤ S.sp.kappa * S.sp.s / 2 :=
    Hagi.Foundations.compress_stage S.sp.kappa S.sp.s S.effects.quantErr
      S.effects.compressEnergy S.energy hkappa hs hdn h_emp_dist h_emp_lip
  have hp : potential (compress S)
      = S.effects.compressEnergy + (S.protectedRisk + S.effects.compressRisk) := rfl
  have hps : potential S = S.energy + S.protectedRisk := rfl
  have hcc : costCompress S = S.sp.kappa * S.sp.s / 2 + S.effects.compressRisk := rfl
  have hgc : gainCompress S = S.energy - S.effects.compressEnergy := rfl
  have hknn : (0:ℝ) ≤ S.sp.kappa * S.sp.s / 2 := by positivity
  linarith

/-! ### Составное поколение -/

/-- При сцепленных посылках стадий (h_emp_ для каждой стадии, измеренных
относительно выхода предыдущей стадии) одно полное поколение
grow → merge → joint → compress удовлетворяет
`Φ' − Φ ≤ −(growGain + gap + eta·‖stepDir‖²/2) +
(growRisk + mergeRisk + jointRisk + costCompress)`. -/
theorem growth_cycle_potential (S : GrowthState X)
    (hgap : 0 ≤ S.gap)
    (h_emp_grow : S.effects.growEnergy ≤ S.energy - S.effects.growGain)
    (h_emp_merge : S.effects.mergeEnergy ≤ S.effects.growEnergy - S.gap)
    (hL : 0 < S.sp.L) (heta : S.sp.eta ≤ 1 / S.sp.L) (heta0 : 0 ≤ S.sp.eta)
    (hdescent : ‖S.stepDir‖ ^ 2 ≤ ⟪S.grad, S.stepDir⟫_ℝ)
    (h_emp_smooth : S.effects.jointEnergy ≤ S.effects.mergeEnergy - S.sp.eta * ⟪S.grad, S.stepDir⟫_ℝ
      + S.sp.L * S.sp.eta ^ 2 * ‖S.stepDir‖ ^ 2 / 2)
    (hkappa : 0 ≤ S.sp.kappa) (hs : 0 ≤ S.sp.s) (hdn : 0 ≤ S.effects.quantErr)
    (h_emp_dist : S.effects.quantErr ≤ 1 / 2)
    (h_emp_lip : S.effects.compressEnergy - S.effects.jointEnergy
      ≤ S.sp.kappa * S.sp.s * S.effects.quantErr) :
    potential (compress (joint (merge (grow S)))) - potential S
      ≤ -(S.effects.growGain + gainMerge S + gainJoint S)
        + (S.effects.growRisk + S.effects.mergeRisk + S.effects.jointRisk + costCompress S) := by
  -- -- числовое содержание: лежащие в основе теоремы о стадиях на сцепленных
  -- -- энергиях после (точка композиции, как в macro_step_decrease)
  have hg : S.effects.growEnergy ≤ S.energy - S.effects.growGain := h_emp_grow
  have hm : S.effects.mergeEnergy ≤ S.effects.growEnergy - S.gap := h_emp_merge
  -- -- знак зазора входит через merge_stage (Emerged ≤ Emean при G ≥ 0)
  have hmw : S.effects.mergeEnergy ≤ S.effects.growEnergy :=
    Hagi.Foundations.merge_stage S.effects.growEnergy S.gap S.effects.mergeEnergy h_emp_merge hgap
  have hj : S.effects.jointEnergy
      ≤ S.effects.mergeEnergy - S.sp.eta * ‖S.stepDir‖ ^ 2 / 2 :=
    Hagi.Foundations.joint_stage S.sp.L S.sp.eta ‖S.stepDir‖
      ⟪S.grad, S.stepDir⟫_ℝ
      S.effects.jointEnergy S.effects.mergeEnergy hL heta heta0
      hdescent h_emp_smooth
  have hc : S.effects.compressEnergy - S.effects.jointEnergy
      ≤ S.sp.kappa * S.sp.s / 2 :=
    Hagi.Foundations.compress_stage S.sp.kappa S.sp.s S.effects.quantErr
      S.effects.compressEnergy S.effects.jointEnergy
      hkappa hs hdn h_emp_dist h_emp_lip
  -- -- алгебра переходов: составной потенциал телескопируется
  have hp : potential (compress (joint (merge (grow S))))
      = S.effects.compressEnergy + (S.protectedRisk + S.effects.growRisk + S.effects.mergeRisk
        + S.effects.jointRisk + S.effects.compressRisk) := rfl
  have hps : potential S = S.energy + S.protectedRisk := rfl
  have hgj : gainJoint S = S.sp.eta * ‖S.stepDir‖ ^ 2 / 2 := rfl
  have hcc : costCompress S = S.sp.kappa * S.sp.s / 2 + S.effects.compressRisk := rfl
  have hgm : gainMerge S = S.gap := rfl
  linarith

/-- При тех же посылках стадий, что `growth_cycle_potential`,
реальное убывание Φ доминирует `decrease` сертификата
`verify` минус его объявленный `riskSpend`. -/
theorem certificate_sound (S : GrowthState X)
    (hgap : 0 ≤ S.gap)
    (h_emp_grow : S.effects.growEnergy ≤ S.energy - S.effects.growGain)
    (h_emp_merge : S.effects.mergeEnergy ≤ S.effects.growEnergy - S.gap)
    (hL : 0 < S.sp.L) (heta : S.sp.eta ≤ 1 / S.sp.L) (heta0 : 0 ≤ S.sp.eta)
    (hdescent : ‖S.stepDir‖ ^ 2 ≤ ⟪S.grad, S.stepDir⟫_ℝ)
    (h_emp_smooth : S.effects.jointEnergy ≤ S.effects.mergeEnergy - S.sp.eta * ⟪S.grad, S.stepDir⟫_ℝ
      + S.sp.L * S.sp.eta ^ 2 * ‖S.stepDir‖ ^ 2 / 2)
    (hkappa : 0 ≤ S.sp.kappa) (hs : 0 ≤ S.sp.s) (hdn : 0 ≤ S.effects.quantErr)
    (h_emp_dist : S.effects.quantErr ≤ 1 / 2)
    (h_emp_lip : S.effects.compressEnergy - S.effects.jointEnergy
      ≤ S.sp.kappa * S.sp.s * S.effects.quantErr) :
    potential (compress (joint (merge (grow S))))
      ≤ potential S - (verify S).decrease + (verify S).riskSpend := by
  have hcycle := growth_cycle_potential S hgap h_emp_grow h_emp_merge hL heta heta0
    hdescent h_emp_smooth hkappa hs hdn h_emp_dist h_emp_lip
  have hv : (verify S).decrease
      = S.effects.growGain + S.gap + gainJoint S
        - S.sp.kappa * S.sp.s / 2 := rfl
  have hr : (verify S).riskSpend
      = S.effects.growRisk + S.effects.mergeRisk
        + S.effects.jointRisk + S.effects.compressRisk := rfl
  have hgj : gainJoint S = S.sp.eta * ‖S.stepDir‖ ^ 2 / 2 := rfl
  have hgm : gainMerge S = S.gap := rfl
  have hcc : costCompress S = S.sp.kappa * S.sp.s / 2 + S.effects.compressRisk := rfl
  linarith

/-- Составной бюджет после одного поколения равен
`S.budget − (verify S).budgetSpend`. -/
theorem budget_account (S : GrowthState X) :
    (compress (joint (merge (grow S)))).budget
      = S.budget - (verify S).budgetSpend := by
  have hb : (compress (joint (merge (grow S)))).budget
      = S.budget - S.effects.growCost - S.effects.mergeCost
          - S.effects.jointCost - S.effects.compressCost := rfl
  have hv : (verify S).budgetSpend = S.effects.growCost
      + S.effects.mergeCost + S.effects.jointCost
      + S.effects.compressCost := rfl
  linarith

/-! ### StageCertificate -/

/-- Сертификат стадий одного поколения: потенциалы до
и после составного поколения плюс сертификат верификатора,
который он испускает. Смежность траектории таких сертификатов —
посылка `stage_certificate_telescope` (без скрытого тождества
состояний). -/
structure StageCertificate where
  /-- Φ состояния до поколения. -/
  before : ℝ
  /-- Φ состояния после поколения. -/
  after : ℝ
  /-- Испущенный сертификат верификатора (decrease/riskSpend/budgetSpend). -/
  cert : Certificate

/-- `stageCertificate S`: сертификат одного составного
поколения на `S`. -/
def stageCertificate (S : GrowthState X) : StageCertificate where
  before := potential S
  after := potential (compress (joint (merge (grow S))))
  cert := verify S

/-- **Корректность сертификата стадий**: ровно при
посылках стадий `certificate_sound` записанный потенциал после
не превосходят потенциала до минус сертифицированное убывание плюс
сертифицированная трата риска. -/
theorem stage_certificate_sound (S : GrowthState X)
    (hgap : 0 ≤ S.gap)
    (h_emp_grow : S.effects.growEnergy ≤ S.energy - S.effects.growGain)
    (h_emp_merge : S.effects.mergeEnergy ≤ S.effects.growEnergy - S.gap)
    (hL : 0 < S.sp.L) (heta : S.sp.eta ≤ 1 / S.sp.L) (heta0 : 0 ≤ S.sp.eta)
    (hdescent : ‖S.stepDir‖ ^ 2 ≤ ⟪S.grad, S.stepDir⟫_ℝ)
    (h_emp_smooth : S.effects.jointEnergy ≤ S.effects.mergeEnergy - S.sp.eta * ⟪S.grad, S.stepDir⟫_ℝ
      + S.sp.L * S.sp.eta ^ 2 * ‖S.stepDir‖ ^ 2 / 2)
    (hkappa : 0 ≤ S.sp.kappa) (hs : 0 ≤ S.sp.s) (hdn : 0 ≤ S.effects.quantErr)
    (h_emp_dist : S.effects.quantErr ≤ 1 / 2)
    (h_emp_lip : S.effects.compressEnergy - S.effects.jointEnergy
      ≤ S.sp.kappa * S.sp.s * S.effects.quantErr) :
    (stageCertificate S).after
      ≤ (stageCertificate S).before
        - ((stageCertificate S).cert).decrease
        + ((stageCertificate S).cert).riskSpend :=
  certificate_sound S hgap h_emp_grow h_emp_merge hL heta heta0 hdescent
    h_emp_smooth hkappa hs hdn h_emp_dist h_emp_lip

/-- **Телескоп по смежной траектории сертификатов**:
если сертификат стадий каждого поколения корректен и цепочка
смежна (`before (t+1) = after t`), конечный потенциал не
более начального минус сумма сертифицированных убываний плюс
сумма трат риска. -/
theorem stage_certificate_telescope {T : ℕ} (cs : ℕ → StageCertificate)
    (hT : 0 < T)
    (hcontig : ∀ t, t + 1 < T → (cs (t + 1)).before = (cs t).after)
    (hsound : ∀ t, t < T →
      (cs t).after ≤ (cs t).before - ((cs t).cert).decrease
        + ((cs t).cert).riskSpend) :
    (cs (T - 1)).after ≤ (cs 0).before
      - ∑ t ∈ Finset.range T, ((cs t).cert).decrease
      + ∑ t ∈ Finset.range T, ((cs t).cert).riskSpend := by
  -- -- тождество цепочки: конечный потенциал после — это начальный
  -- -- потенциал до плюс сумма шагов по сертификатам
  have hsum : (cs (T - 1)).after = (cs 0).before
      + ∑ t ∈ Finset.range T, ((cs t).after - (cs t).before) := by
    revert hsound
    revert hcontig
    induction T with
    | zero =>
        intro _ _
        exact absurd hT (Nat.not_lt_zero 0)
    | succ T ih =>
        intro hcontig hsound
        cases Nat.eq_zero_or_pos T with
        | inl h0 =>
            subst h0
            have h1 : (0 + 1 - 1 : ℕ) = 0 := by norm_num
            rw [h1, Finset.sum_range_one]
            ring
        | inr hpos =>
            have hb : (cs (T - 1 + 1)).before = (cs (T - 1)).after :=
              hcontig (T - 1) (by omega)
            have hidx : T - 1 + 1 = T := by omega
            rw [hidx] at hb
            have hrec := ih hpos
              (fun t ht => hcontig t (by omega))
              (fun t ht => hsound t (by omega))
            have hstep : (cs T).after - (cs (T - 1)).after
                = (cs T).after - (cs T).before := by
              rw [hb]
            have hidx2 : T + 1 - 1 = T := by omega
            rw [hidx2, Finset.sum_range_succ]
            linarith
  -- -- каждый шаг ограничен своим сертификатом
  have hsteps : ∀ t ∈ Finset.range T,
      (cs t).after - (cs t).before
        ≤ -((cs t).cert).decrease + ((cs t).cert).riskSpend :=
    fun t ht => by
      have h := hsound t (Finset.mem_range.mp ht)
      linarith
  have hsumbound : ∑ t ∈ Finset.range T, ((cs t).after - (cs t).before)
      ≤ ∑ t ∈ Finset.range T, ( - ((cs t).cert).decrease
        + ((cs t).cert).riskSpend) :=
    Finset.sum_le_sum hsteps
  have hsplit : ∑ t ∈ Finset.range T, ( - ((cs t).cert).decrease
        + ((cs t).cert).riskSpend)
      = - ∑ t ∈ Finset.range T, ((cs t).cert).decrease
        + ∑ t ∈ Finset.range T, ((cs t).cert).riskSpend := by
    simp [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  linarith

end GrowthLoop

/--
`termination_from_telescope`: если каждое сертифицированное поколение
уменьшает потенциал не менее чем на `ε`, тратя не более
`r < ε` риска, то число поколений ограничено величиной
`(Φ₀ − φmin)/(ε − r)`: цикл не может работать вечно. Это
композиция `stage_certificate_telescope` с оценкой шагов
по Ляпунову (ср. `lyapunov_termination_fin`).
-/
theorem termination_from_telescope {T : ℕ} (cs : ℕ → StageCertificate)
    (φmin ε r : ℝ)
    (hT : 0 < T)
    (hcontig : ∀ t, t + 1 < T → (cs (t + 1)).before = (cs t).after)
    (hsound : ∀ t, t < T →
      (cs t).after ≤ (cs t).before - ((cs t).cert).decrease
        + ((cs t).cert).riskSpend)
    (hfloor : φmin ≤ (cs (T - 1)).after)
    (hdec : ∀ t ∈ Finset.range T, ε ≤ ((cs t).cert).decrease)
    (hrisk : ∀ t ∈ Finset.range T, ((cs t).cert).riskSpend ≤ r)
    (_hε : 0 < ε) (_hr : 0 ≤ r) (hεr : r < ε)
    : (T : ℝ) ≤ ((cs 0).before - φmin) / (ε - r) := by
  have htel := stage_certificate_telescope cs hT hcontig hsound
  have hsumdec : T * ε ≤ ∑ t ∈ Finset.range T, ((cs t).cert).decrease := by
    calc T * ε = ∑ t ∈ Finset.range T, ε := by simp
      _ ≤ ∑ t ∈ Finset.range T, ((cs t).cert).decrease :=
          Finset.sum_le_sum hdec
  have hsumrisk : ∑ t ∈ Finset.range T, ((cs t).cert).riskSpend ≤ T * r := by
    calc ∑ t ∈ Finset.range T, ((cs t).cert).riskSpend
        ≤ ∑ t ∈ Finset.range T, r := Finset.sum_le_sum hrisk
      _ = T * r := by simp
  have hkey : T * (ε - r) ≤ (cs 0).before - φmin := by
    have h1 : (cs (T - 1)).after ≤ (cs 0).before
        - ∑ t ∈ Finset.range T, ((cs t).cert).decrease
        + ∑ t ∈ Finset.range T, ((cs t).cert).riskSpend := htel
    nlinarith
  have hpos : 0 < ε - r := by linarith
  rw [le_div_iff₀ hpos]
  exact hkey

end Hagi.System
namespace Hagi
export Hagi.System (StageParams GrowthState potential gainJoint grow merge joint compress Certificate verify measure StageCertificate stage_certificate_telescope certificate_sound budget_account)
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Специализация канона: Φ2 при λ=1, ν=0 — это в точности
потенциал состояния Φ1 (единственность базовой шкалы). -/
theorem hagiPotential_special_eq (S : GrowthState X) :
    Hagi.Foundations.hagiPotential S.energy S.protectedRisk 0 0 S.capability 1
      = potential S := by
  simp [Hagi.Foundations.hagiPotential, potential]

/-- Мост убывания: при λ=1 и ν ≥ 0 убывание базового
потенциала Φ1 вместе с НЕубыванием качества переносится на
канонический потенциал Φ2 — штраф недостижения цели только
помогает (не растёт при росте качества). -/
theorem potential_decrease_bridge (S S' : GrowthState X)
    (nu qTarget : ℝ) (hnu : 0 ≤ nu)
    (hcap : S.capability ≤ S'.capability)
    (hPhi1 : potential S' ≤ potential S) :
    Hagi.Foundations.hagiPotential S'.energy S'.protectedRisk nu qTarget
        S'.capability 1
      ≤ Hagi.Foundations.hagiPotential S.energy S.protectedRisk nu qTarget
          S.capability 1 := by
  -- penalty не растёт при росте качества
  have hpen : max 0 (qTarget - S'.capability)
      ≤ max 0 (qTarget - S.capability) := by
    have h1 : qTarget - S'.capability ≤ qTarget - S.capability := by
      linarith
    exact max_le_max (le_refl _) h1
  -- развернуть оба потенциала
  unfold Hagi.Foundations.hagiPotential potential at *
  linarith [hpen, mul_le_mul_of_nonneg_left hpen hnu]

end Hagi
set_option linter.style.header false
