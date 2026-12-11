/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Model.CEModel
import Hagi.Model.GatedCEDescent
import Hagi.Model.CEGlobalConvergence
import Hagi.Model.CEMarginPL
import Hagi.Unified.StochasticCELearning

/-! # Единая теоретическая цепочка перекрёстной энтропии

Семейство CE — ОДНА математическая цепочка, где каждый этап есть специализация предыдущего через
явный мост, а не конкурирующий вариант:

```
CrossEntropy ──▶ Gradient ──▶ Curvature ──▶ SafeStep ──▶ Batch ──▶ Stochastic ──▶ Convergence
```
CrossEntropy ──▶ Gradient ──▶ Curvature ──▶ SafeStep ──▶ Batch ──▶ Stochastic ──▶ Convergence
  `Hagi.ceOneHot`  majorizer   `η = A / 2C`   universal   batch     accept-form     `ce_global_convergence_reg_closed`
  (Core.Concat)    L ≤ L−ηA+η²C  drop A²/4C    form once   mean      Â−r / Ĉ+u       `_margin` / whp loop
```
  * ЯДРО — функционал SSOT `Hagi.ceOneHot` (оценка снизу `Hagi.Model.CEHeldout.ceOneHot_nonneg`,
  градиент `Hagi.Model.CEGradient.fderiv_ceOneHot_mulVec`).

  * ШАГ — этот модуль один раз доказывает универсальную теорему о безопасном шаге: для любой модели
  с квадратичной мажорантой `L(step θ η) ≤ L θ - η * A + η ^ 2 * C` (`η ≥ 0`) шаг
  `universalStepSize = A / (2 * C)` даёт снижение `universalDrop = A ^ 2 / (4 * C)`
  (`universal_descent`). Каждое зрелое правило безопасного шага семейства — тогда ОДНОСТРОЧНЫЙ
  экземпляр:

    - `singleSampleStep` — `Model.CEDescent`: кривизна `(ceStepRange) ^ 2 / 8`, поэтому
    `η* = 4A / R ^ 2`, а снижение равно `2 * A ^ 2 / R ^ 2` (`singleSample_stepSize_ident`,
    `singleSample_drop_ident`, `singleSample_descent`).

    - `batchStep` — `Model.BatchCEDescentSafeStep`: кривизна `batchRangeSquare / 8`, та же строчная
    форма (`batch_stepSize_ident`, `batch_descent`).

    - `gatedStep` — `Model.GatedCESafeStep`: кривизна `gatedCurvature`, поэтому `η* = A / 2C`, а
    снижение равно `A ^ 2 / (4 * C)` дословно (`gated_stepSize_ident`, `gated_descent`).

  У каждого следствия о спуске терм доказательства — `universal_descent _ θ hC`: аргумент
  квадратичной минимизации, который три модуля-источника доказывали каждый заново, теперь
  сформулирован и доказан ровно один раз; формулировки в источниках не изменены (заморожены) и
  остаются потребителями SSOT.

  * БАТЧ — носитель батча — та же конструкция на мажоранте среднего арифметического (`batchStep`), а
  не новая теория.

  * СТОХАСТИКА — `universal_accept_form`: при оценке согласования `Â` с неотрицательной
  неопределённостью `r` и оценке кривизны `Ĉ` с неопределённостью `u` условие принятия
  `0 < Â - r ∧ 0 < Ĉ + u` сертифицирует нижнюю оценку снижения `(Â - r) ^ 2 / (4 * (Ĉ + u))` прямо
  из универсальной формы (чистая алгебра; вероятностей здесь нет). Сквозная теорема обучения whp
  остаётся в `Hagi.Unified.StochasticCELearning` (переэкспортирована ниже).

  * СХОДИМОСТЬ — голова цепочки: `ce_global_convergence_reg_closed` (геометрическая скорость PL для
  регуляризованной головы) и `ce_global_convergence_margin`, переэкспортированные в терминах
  цепочки.

## Границы (что действительно остаётся отдельным)

  - Откат на юнит при нулевой кривизне в GatedCE (`η = 1`, снижение `A`) лежит вне универсальной
  формы: квадратичная форма вырождается. Он остаётся в `Model.GatedCESafeStep` (точечный закон
  кривизны `0 < R ^ 2 → 0 < A` там ложен).

  - Контракт спуска `η = 4A / R ^ 2` из `Model.CEModel` на `loss/next/alignment/rangeSquare`:
  параллельная упаковка тех же фактов для одного образца/батча; этот модуль его не меняет.

  - `Model.NonlinearCE` / `Model.CEJacobianMajorizer` (шар остатка Якобиана), `Model.CEQuantized`
  (константы штрафа) и комбинация целей `Semantics.Split` — отдельные транши, а не экземпляры
  квадратичной формы.

  - Маршрут сходимости через зазор/реализуемость остаётся открытым (границы
  `Model.CEGlobalConvergence`).


-/

set_option relaxedAutoImplicit false

namespace Hagi.Theory.CEChain

/-! ## Этап 2 — универсальный безопасный шаг, доказан один раз -/

variable {Θ : Type}

/-- Универсальные данные квадратичной мажоранты шага CE: loss, обновление, параметризованное `η`,
согласование первого порядка `A` и кривизна `C`, с единственным законом, который каждый зрелый транш
CE доказывает для всех неотрицательных шагов: `L(step θ η) ≤ L θ - η * A + η ^ 2 * C`.
 -/
structure UniversalSafeStep (Θ : Type) where
  /-- Оптимизируемый loss. -/
  loss : Θ → ℝ
  /-- Обновление параметров при размере шага `η`. -/
  step : Θ → ℝ → Θ
  /-- Согласование первого порядка направления обновления. -/
  alignment : Θ → ℝ
  /-- Коэффициент квадратичной кривизны мажоранты. -/
  curvature : Θ → ℝ
  /-- Согласование неотрицательно. -/
  alignment_nonneg : ∀ θ : Θ, 0 ≤ alignment θ
  /-- Кривизна неотрицательна. -/
  curvature_nonneg : ∀ θ : Θ, 0 ≤ curvature θ
  /-- Закон квадратичной мажоранты: для каждого неотрицательного размера шага loss после шага
  ограничен сверху `L θ - η * A + η ^ 2 * C`.
 -/
  majorizes : ∀ θ : Θ, ∀ η : ℝ, 0 ≤ η →
    loss (step θ η) ≤ loss θ - η * alignment θ + η ^ 2 * curvature θ

/-- Универсальный безопасный размер шага `A / (2 * C)`: стационарная точка квадратичной мажоранты.
 -/
noncomputable def universalStepSize (U : UniversalSafeStep Θ)
    (θ : Θ) : ℝ :=
  U.alignment θ / (2 * U.curvature θ)

/-- Универсальное сертифицированное снижение `A ^ 2 / (4 * C)`: значение `η * A - η ^ 2 * C` на
безопасном шаге. -/
noncomputable def universalDrop (U : UniversalSafeStep Θ)
    (θ : Θ) : ℝ :=
  (U.alignment θ) ^ 2 / (4 * U.curvature θ)

/-- ТЕОРЕМА о безопасном шаге, один раз для всего семейства CE: при положительной кривизне шаг
`A / (2 * C)` уменьшает loss не менее чем на `A ^ 2 / (4 * C)`. Три повторных доказательства этой
квадратичной минимизации по траншам становятся ниже однострочными экземплярами.
 -/
theorem universal_descent (U : UniversalSafeStep Θ) (θ : Θ)
    (hC : 0 < U.curvature θ) :
    U.loss (U.step θ (universalStepSize U θ))
      ≤ U.loss θ - universalDrop U θ := by
  have hη : 0 ≤ universalStepSize U θ :=
    div_nonneg (U.alignment_nonneg θ) (by positivity)
  have h := U.majorizes θ (universalStepSize U θ) hη
  have key : universalStepSize U θ * U.alignment θ
      - (universalStepSize U θ) ^ 2 * U.curvature θ
      = universalDrop U θ := by
    simp only [universalStepSize, universalDrop]
    field_simp
    ring
  linarith [h, key]

/-- Сертифицированное снижение монотонно по односторонним оценкам: если истинное согласование не
меньше `Al > 0`, а истинная кривизна не больше `Cu > 0`, снижение не меньше `Al ^ 2 / (4 * Cu)`.
 -/
theorem universalDrop_ge_of_bounds (U : UniversalSafeStep Θ) (θ : Θ)
    {Al Cu : ℝ} (hCpos : 0 < U.curvature θ)
    (hAl : Al ≤ U.alignment θ) (hCu : U.curvature θ ≤ Cu)
    (hAlpos : 0 < Al) (hCupos : 0 < Cu) :
    Al ^ 2 / (4 * Cu) ≤ universalDrop U θ := by
  have hA : 0 < U.alignment θ := lt_of_lt_of_le hAlpos hAl
  have hsq : Al ^ 2 ≤ (U.alignment θ) ^ 2 := by nlinarith
  simp only [universalDrop]
  rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 4 * Cu)
    (by positivity : (0:ℝ) < 4 * U.curvature θ)]
  nlinarith

/-- Форма принятия универсального шага (целевая форма): при оценке согласования `Â` с
неотрицательной неопределённостью `r` и оценке кривизны `Ĉ` с неопределённостью `u` условие принятия
`0 < Â - r ∧ 0 < Ĉ + u` сертифицирует, исходя только из универсальной формы, нижнюю оценку снижения
`(Â - r) ^ 2 / (4 * (Ĉ + u))`. Вероятностей здесь нет; теорема о радиусе Фридмана —
`Hagi.Unified.StochasticCELearning`.

 -/
theorem universal_accept_form (U : UniversalSafeStep Θ) (θ : Θ)
    {Â Ĉ r u : ℝ} (hCpos : 0 < U.curvature θ)
    (hA : Â - r ≤ U.alignment θ) (hC : U.curvature θ ≤ Ĉ + u) :
    0 < Â - r → 0 < Ĉ + u →
      U.loss (U.step θ (universalStepSize U θ))
        ≤ U.loss θ - (Â - r) ^ 2 / (4 * (Ĉ + u)) := by
  intro h1 h2
  have hd := universalDrop_ge_of_bounds U θ hCpos hA hC h1 h2
  have hd2 := universal_descent U θ hCpos
  linarith

/-! ## Этап 2/3 — специализация для одного образца (CEDescent) -/

variable {V : Type} [Fintype V] [Nonempty V] {d : ℕ}

/-- Модель CE на одном образце как `UniversalSafeStep`: носитель `Model.CEDescent`, кривизна
`(ceStepRange) ^ 2 / 8`. Поле `majorizes` — это мажоранта, обобщённая по η,
`ceOneHot_next_le_majorizer`: заключение о безопасном шаге выводится, а не импортируется.

 -/
noncomputable def singleSampleStep (X : Matrix V (Fin d) ℝ) (t : V) :
    UniversalSafeStep (EuclideanSpace ℝ (Fin d)) where
  loss θ := Hagi.ceOneHot t (Hagi.Model.ceLogits X θ)
  step θ η := Hagi.Model.ceNextParameters X θ t η
  alignment θ := Hagi.Model.ceAlignment X θ t
  curvature θ := (Hagi.Model.ceStepRange X θ t) ^ 2 / 8
  alignment_nonneg θ := Hagi.Model.ceAlignment_nonneg X θ t
  curvature_nonneg θ := by positivity
  majorizes θ η hη := by
    have h := Hagi.Model.ceOneHot_next_le_majorizer X θ t hη
    calc Hagi.ceOneHot t (Hagi.Model.ceLogits X
          (Hagi.Model.ceNextParameters X θ t η))
        ≤ Hagi.ceOneHot t (Hagi.Model.ceLogits X θ)
            - η * Hagi.Model.ceAlignment X θ t
            + (η * Hagi.Model.ceStepRange X θ t) ^ 2 / 8 :=
          by simpa only [Hagi.Model.ceNextLogits,
            Hagi.Model.ceMajorizer] using h
      _ = Hagi.ceOneHot t (Hagi.Model.ceLogits X θ)
            - η * Hagi.Model.ceAlignment X θ t
            + η ^ 2 * ((Hagi.Model.ceStepRange X θ t) ^ 2 / 8) := by
            ring

/-- Отождествление A/C, один образец: универсальный размер шага и ЕСТЬ безопасный шаг
`4 * A / R ^ 2` в строчной форме из `Model.CEDescent`. -/
theorem singleSample_stepSize_ident (X : Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (t : V)
    (hR : Hagi.Model.ceStepRange X θ t ≠ 0) :
    universalStepSize (singleSampleStep X t) θ
      = Hagi.Model.safeStepSize X θ t := by
  simp only [universalStepSize, singleSampleStep,
    Hagi.Model.safeStepSize, hR, ↓reduceIte]
  field_simp
  ring_nf

/-- Отождествление A/C, один образец: универсальное снижение и ЕСТЬ гарантированное уменьшение
`2 * A ^ 2 / R ^ 2` из `Model.CEDescent`. -/
theorem singleSample_drop_ident (X : Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (t : V)
    (hR : Hagi.Model.ceStepRange X θ t ≠ 0) :
    universalDrop (singleSampleStep X t) θ
      = 2 * (Hagi.Model.ceAlignment X θ t) ^ 2
        / (Hagi.Model.ceStepRange X θ t) ^ 2 := by
  simp only [universalDrop, singleSampleStep]
  field_simp
  ring_nf

/-- Специализация 1 (одна строка): спуск по безопасному шагу из `Model.CEDescent` на одном образце —
экземпляр `universal_descent`. -/
theorem singleSample_descent (X : Matrix V (Fin d) ℝ) (t : V)
    (θ : EuclideanSpace ℝ (Fin d))
    (hC : 0 < (singleSampleStep X t).curvature θ) :
    (singleSampleStep X t).loss
        ((singleSampleStep X t).step θ
          (universalStepSize (singleSampleStep X t) θ))
      ≤ (singleSampleStep X t).loss θ
        - universalDrop (singleSampleStep X t) θ :=
  universal_descent _ θ hC

/-! ## Этап 3 — специализация для батча (BatchCEDescentSafeStep) -/

/-- Модель CE батча со средним арифметическим как `UniversalSafeStep`: носитель
`Model.BatchCEDescentSafeStep`, кривизна `batchRangeSquare / 8` — та же конструкция, что для одного
образца, на усреднённой мажоранте.
 -/
noncomputable def batchStep {B : ℕ} (X : Fin B → Matrix V (Fin d) ℝ)
    (y : Fin B → V) :
    UniversalSafeStep (EuclideanSpace ℝ (Fin d)) where
  loss θ := Hagi.Model.BatchCEDescent.batchLoss X θ y
  step θ η :=
    Hagi.Model.BatchCEDescent.alongNext θ
      (Hagi.Model.BatchCEDescent.batchMeanDirection X θ y) η
  alignment θ := Hagi.Model.BatchCEDescent.batchAlignment X θ y
  curvature θ := Hagi.Model.BatchCEDescent.batchRangeSquare X θ y / 8
  alignment_nonneg θ :=
    Hagi.Model.BatchCEDescent.batchAlignment_nonneg X θ y
  curvature_nonneg θ := by
    exact div_nonneg
      (Hagi.Model.BatchCEDescent.batchRangeSquare_nonneg X θ y)
      (by positivity)
  majorizes θ η hη := by
    have h :=
      Hagi.Model.BatchCEDescent.batchLoss_alongNext_le_batchMajorizer
        X θ y hη
    calc Hagi.Model.BatchCEDescent.batchLoss X
          (Hagi.Model.BatchCEDescent.alongNext θ
            (Hagi.Model.BatchCEDescent.batchMeanDirection X θ y) η) y
        ≤ Hagi.Model.BatchCEDescent.batchLoss X θ y
            - η * Hagi.Model.BatchCEDescent.batchAlignment X θ y
            + η ^ 2 * Hagi.Model.BatchCEDescent.batchRangeSquare X θ y
              / 8 := h
      _ = Hagi.Model.BatchCEDescent.batchLoss X θ y
            - η * Hagi.Model.BatchCEDescent.batchAlignment X θ y
            + η ^ 2 * (Hagi.Model.BatchCEDescent.batchRangeSquare
                X θ y / 8) := by ring

/-- Отождествление A/C, батч: универсальный размер шага и ЕСТЬ безопасный шаг батча
`4 * Ā / R̄ ^ 2`. -/
theorem batch_stepSize_ident {B : ℕ} (X : Fin B → Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (y : Fin B → V)
    (hR : Hagi.Model.BatchCEDescent.batchRangeSquare X θ y ≠ 0) :
    universalStepSize (batchStep X y) θ
      = Hagi.Model.BatchCEDescent.batchSafeStep X θ y := by
  simp only [universalStepSize, batchStep,
    Hagi.Model.BatchCEDescent.batchSafeStep, hR, ↓reduceIte]
  field_simp
  ring_nf

/-- Специализация 2 (одна строка): спуск по безопасному шагу батча из `Model.BatchCEDescentSafeStep`
— экземпляр `universal_descent`.
 -/
theorem batch_descent {B : ℕ} (X : Fin B → Matrix V (Fin d) ℝ)
    (y : Fin B → V) (θ : EuclideanSpace ℝ (Fin d))
    (hC : 0 < (batchStep X y).curvature θ) :
    (batchStep X y).loss
        ((batchStep X y).step θ (universalStepSize (batchStep X y) θ))
      ≤ (batchStep X y).loss θ - universalDrop (batchStep X y) θ :=
  universal_descent _ θ hC

/-! ## Этап 2 — гейтированная специализация (GatedCESafeStep) -/

/-- Гейтированная модель CE как `UniversalSafeStep`: носитель
`Model.GatedCEDescent`/`Model.GatedCESafeStep`, кривизна `gatedCurvature` — ветвь семейства с
мажорантой `taylor`; её правило `η = A / 2C` — универсальная форма дословно.
 -/
noncomputable def gatedStep (X : Matrix V (Fin d) ℝ) (t : V) :
    UniversalSafeStep (EuclideanSpace ℝ (Fin d)) where
  loss θ := Hagi.ceOneHot t (Hagi.Model.GatedCEGradient.gatedForward X θ)
  step θ η := Hagi.Model.GatedCEDescent.gatedNextParameters X θ t η
  alignment θ := Hagi.Model.GatedCEDescent.gatedAlignment X θ t
  curvature θ := Hagi.Model.GatedCESafeStep.gatedCurvature X θ t
  alignment_nonneg θ :=
    Hagi.Model.GatedCEDescent.gatedAlignment_nonneg X θ t
  curvature_nonneg θ :=
    Hagi.Model.GatedCESafeStep.gatedCurvature_nonneg X θ t
  majorizes θ _η hη :=
    Hagi.Model.GatedCESafeStep.gated_ceOneHot_le_majorizer X θ t hη

/-- Отождествление A/C, гейт: универсальный размер шага и ЕСТЬ гейтированный безопасный шаг
`A / (2 * C)` (ветвь положительной кривизны). -/
theorem gated_stepSize_ident (X : Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (t : V)
    (hC : Hagi.Model.GatedCESafeStep.gatedCurvature X θ t ≠ 0) :
    universalStepSize (gatedStep X t) θ
      = Hagi.Model.GatedCESafeStep.gatedSafeStepSize X θ t := by
  simp only [universalStepSize, gatedStep,
    Hagi.Model.GatedCESafeStep.gatedSafeStepSize, hC, ↓reduceIte]

/-- Специализация 3 (одна строка): спуск по гейтированному безопасному шагу из
`Model.GatedCESafeStep` — экземпляр `universal_descent` (ветвь положительной кривизны; откат на юнит
при нулевой кривизне остаётся посылкой модуля-источника).
 -/
theorem gated_descent (X : Matrix V (Fin d) ℝ) (t : V)
    (θ : EuclideanSpace ℝ (Fin d))
    (hC : 0 < (gatedStep X t).curvature θ) :
    (gatedStep X t).loss
        ((gatedStep X t).step θ
          (universalStepSize (gatedStep X t) θ))
      ≤ (gatedStep X t).loss θ
        - universalDrop (gatedStep X t) θ :=
  universal_descent _ θ hC

/-! ## Этап 4 — указатель на стохастику (полная теорема) -/

/-- Указатель цепочки на сквозную теорему стохастического обучения: спуск whp настоящей
регуляризованной головы при SGD на свежих выборках с радиусом Фридмана. Алгебра формы принятия выше
— её интерфейс.
 -/
alias stochasticLearning :=
  Hagi.Unified.StochasticCELearning.stochastic_ce_loop_whp_pl

/-! ## Этап 5 — голова сходимости -/

/-- Указатель цепочки на замкнутую теорему сходимости с геометрической скоростью PL для
регуляризованной головы CE (цепочка: выпуклость → гладкость → PL → скорость, достижение выведено).
 -/
alias convergenceRegClosed :=
  Hagi.Model.CEGlobalConvergence.ce_global_convergence_reg_closed

/-- Указатель цепочки на вариант сходимости через зазор-PL (локальная в шаре константа PL из
коэффициента зазора и радиуса). -/
alias convergenceMargin :=
  Hagi.Model.CEMarginPL.ce_global_convergence_margin

end Hagi.Theory.CEChain
