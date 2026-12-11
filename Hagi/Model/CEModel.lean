/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Model.SoftmaxHead
import Hagi.Model.CEDescent
import Hagi.Model.BatchCEDescent

/-!
# Общий интерфейс моделей перекрёстной энтропии

Семейство CE в `Hagi/Model` повторяет одну теорию по трём осям
изменчивости — носитель (один пример / батч / стохастика), голова
(тождественная / гейтированная / нелинейная), численный режим (точный / квантованный).
Транши с одним примером (`Model.CEDescent`) и батчевый
(`Model.BatchCEDescent`) делят, утверждение в утверждение, *контракт
спуска безопасным шагом*: величины
`A(θ)` (согласование, квадрат нормы направления отрицательного градиента
невязки), `R²(θ)` (коэффициент квадратичного диапазона, член кривизны
Бёнинга), обновление `next θ`, делаемое на безопасном шаге
`η = 4A/R²`, пол `0 ≤ L`, перенос невырожденности
`0 < R² → 0 < A`, и гарантированное уменьшение
`L(next θ) ≤ L(θ) − 2A²/R²`.

Этот модуль — тот контракт, единожды: `CEModel Θ` — это структура
данных носителя плюс доказательства контракта.  Две соединённые специализации
инстанцируют её из существующих теорем SSOT, а теоремы-потребители
(`strictDescent`, `safeStep_decrease_le_loss`) доказаны
единожды на интерфейсе.

## Честный реестр (вне интерфейса)

- `StochasticCE`: сквозная теорема стохастического обучения живёт в
  `Hagi.Unified.StochasticCELearning`, выше этого слоя; это
  потребитель той же SSOT `ceOneHot` и цель указателя, а не
  мост здесь.

- `GatedCE`: `Model.GatedCEDescent` использует шаг, выбранный по кривизне
  (`nSize`), иную форму контракта.
- `NonlinearCE`: `Model.CEJacobianMajorizer` мажорирует через шар
  остатка якобиана; его разбиение `A`/`R`/остаток не соединено
  с этим интерфейсом мостом.
- `QuantizedCE`: `Model.CEQuantized` меняет константы штрафа, а не
  функционал; моста нет.

Функционал CE остаётся `Hagi.ceOneHot` (`Core.Concat`); параметрическая
голова остаётся `Model.SoftmaxHead` (`headCE`, `headLoss`).
-/

set_option relaxedAutoImplicit false

namespace Hagi.Model

variable {Θ : Type}

/-- Общий контракт спуска безопасным шагом семейства CE: loss,
его безопасное обновление, согласование `A` и квадрат диапазона `R²`
лежащей в основе квадратичной мажоранты, плюс законы: пол, неотрицательность согласования,
перенос невырожденности и гарантированное уменьшение
`L(next θ) ≤ L(θ) − 2A²/R²` шага, делаемого при `η = 4A/R²`. -/
structure CEModel (Θ : Type) where
  /-- Loss, по которому идёт спуск. -/
  loss : Θ → ℝ
  /-- Обновление параметров на безопасном шаге. -/
  next : Θ → Θ
  /-- Согласование первого порядка: квадрат нормы направления
  отрицательного градиента невязки. -/
  alignment : Θ → ℝ
  /-- Коэффициент квадратичного диапазона мажоранты (член кривизны
  Бёнинга). -/
  rangeSquare : Θ → ℝ
  /-- Пол: loss неотрицателен. -/
  loss_nonneg : ∀ θ : Θ, 0 ≤ loss θ
  /-- Согласование неотрицательно. -/
  alignment_nonneg : ∀ θ : Θ, 0 ≤ alignment θ
  /-- Перенос невырожденности: положительный диапазон даёт положительное
согласование. -/
  alignment_pos_of_range_pos :
    ∀ θ : Θ, 0 < rangeSquare θ → 0 < alignment θ
  /-- Контракт спуска безопасным шагом: обновление при `η = 4A/R²`
  уменьшает loss минимум на `2A²/R²`. -/
  safeStep_descent :
    ∀ θ : Θ, 0 < rangeSquare θ →
      loss (next θ) ≤ loss θ - 2 * (alignment θ) ^ 2 / rangeSquare θ

/-! ## Родовые потребители: доказаны единожды на интерфейсе -/

/-- Строгий спуск в невырожденной точке, единожды для каждой модели CE. -/
theorem strictDescent (M : CEModel Θ) (θ : Θ) (hR : 0 < M.rangeSquare θ) :
    M.loss (M.next θ) < M.loss θ := by
  have hA := M.alignment_pos_of_range_pos θ hR
  have hbound := M.safeStep_descent θ hR
  have hpos : 0 < 2 * (M.alignment θ) ^ 2 / M.rangeSquare θ := by
    positivity
  linarith

/-- Гарантированное уменьшение не может превышать текущий loss, потому что
следующий loss всё ещё выше пола. -/
theorem safeStep_decrease_le_loss (M : CEModel Θ) (θ : Θ)
    (hR : 0 < M.rangeSquare θ) :
    2 * (M.alignment θ) ^ 2 / M.rangeSquare θ ≤ M.loss θ := by
  have hbound := M.safeStep_descent θ hR
  have hfloor := M.loss_nonneg (M.next θ)
  linarith

/-! ## Мост: специализация с одним примером (CEDescent) -/

variable {V : Type} [Fintype V] [Nonempty V] {d : ℕ}

/-- Модель CE с одним примером: данные носителя `Model.CEDescent`
при матрице признаков `X` и цели `t`.  Каждое поле доказательства —
существующая теорема `Model.CEDescent`; `rangeSquare` упаковывает диапазон
шага как его квадрат, соответствуя `batchRangeSquare` батчевого транша. -/
noncomputable def singleSampleCE (X : Matrix V (Fin d) ℝ) (t : V) :
    CEModel (EuclideanSpace ℝ (Fin d)) where
  loss θ := Hagi.ceOneHot t (ceLogits X θ)
  next θ := ceNextParameters X θ t (safeStepSize X θ t)
  alignment θ := ceAlignment X θ t
  rangeSquare θ := (ceStepRange X θ t) ^ 2
  loss_nonneg θ := Hagi.Model.CEHeldout.ceOneHot_nonneg _ _
  alignment_nonneg θ := ceAlignment_nonneg X θ t
  alignment_pos_of_range_pos θ hR := by
    exact ceAlignment_pos_of_range_pos X θ t
      (lt_of_le_of_ne (ceStepRange_nonneg X θ t) (Ne.symm (sq_pos_iff.mp hR)))
  safeStep_descent θ hR :=
    ceOneHot_safeStep_le_residual X θ t
      (lt_of_le_of_ne (ceStepRange_nonneg X θ t) (Ne.symm (sq_pos_iff.mp hR)))

/-! ## Мост: батчевая специализация (BatchCEDescentSafeStep) -/

variable [Nonempty V]

/-- Модель батчевого CE со средним арифметическим: данные носителя
`Model.BatchCEDescent` при батче признаков `X` и метках `y`.
Каждое поле доказательства — существующая теорема `BatchCEDescent`; пол —
эмпирическое среднее неотрицательных loss по примерам. -/
noncomputable def batchCE {B : ℕ} (X : Fin B → Matrix V (Fin d) ℝ)
    (y : Fin B → V) : CEModel (EuclideanSpace ℝ (Fin d)) where
  loss θ := BatchCEDescent.batchLoss X θ y
  next θ := BatchCEDescent.batchNextParameters X θ y
  alignment θ := BatchCEDescent.batchAlignment X θ y
  rangeSquare θ := BatchCEDescent.batchRangeSquare X θ y
  loss_nonneg θ := by
    unfold BatchCEDescent.batchLoss
      Hagi.Probability.FiniteFamilyConfidence.empiricalMean ceLogits
    exact div_nonneg
      (Finset.sum_nonneg fun b _ =>
        Hagi.Model.CEHeldout.ceOneHot_nonneg _ _)
      (by positivity)
  alignment_nonneg θ := BatchCEDescent.batchAlignment_nonneg X θ y
  alignment_pos_of_range_pos θ hR :=
    BatchCEDescent.batchAlignment_pos_of_rangeSquare_pos X θ y hR
  safeStep_descent θ hR :=
    BatchCEDescent.batchLoss_safeStep_le_residual X θ y hR

/-! ## Демонстрация: одна родовая теорема, два инстанцирования -/

/-- Следствие интерфейса (доказательство: родовой `strictDescent`): строгий
спуск CE с одним примером `Model.CEDescent` на безопасном шаге. -/
theorem singleSampleCE_strictDescent (X : Matrix V (Fin d) ℝ) (t : V)
    (θ : EuclideanSpace ℝ (Fin d))
    (hR : 0 < (singleSampleCE X t).rangeSquare θ) :
    (singleSampleCE X t).loss ((singleSampleCE X t).next θ)
      < (singleSampleCE X t).loss θ :=
  strictDescent _ θ hR

/-- Следствие интерфейса (доказательство: родовой `strictDescent`): строгий
спуск батчевого CE `Model.BatchCEDescent` на общем безопасном
шаге. -/
theorem batchCE_strictDescent {B : ℕ} (X : Fin B → Matrix V (Fin d) ℝ)
    (y : Fin B → V) (θ : EuclideanSpace ℝ (Fin d))
    (hR : 0 < (batchCE X y).rangeSquare θ) :
    (batchCE X y).loss ((batchCE X y).next θ) < (batchCE X y).loss θ :=
  strictDescent _ θ hR

end Hagi.Model
