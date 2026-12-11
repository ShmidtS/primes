/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Core.Concat
import Hagi.Model.CEHeldout
import Hagi.Model.CEDescent
import Hagi.Model.CEModel

/-!
# Независимые спецификации модели и цели, соединённые в семантике

Сторона модели и сторона цели задачи обучения определяются
НЕЗАВИСИМО,

над общими типами признаков и предсказаний; их конкретные
комбинации создаются здесь, в семантике — не через циклические
импорты между модулями модели и цели.

- `ModelSpec Θ X V` — сторона модели: логитное (признаковое) отображение
  `head : Θ → X → (V → ℝ)` плюс закон диапазона стороны модели.
- `ObjectiveSpec V` — сторона цели: loss на предсказанных логитах
  и целевом векторе плюс закон нижней границы.
- `combineObjective` — единственный способ их соединения: чистая композиция
  `loss (head θ x) y`, где закон нижней границы перенесён из
  спецификации цели, а закон диапазона — из спецификации модели.

Две демонстрационные комбинации ниже (тождественная голова × кросс-энтропия и
тождественная голова × квадрат разности) наглядно доказывают независимость:
одна и та же часть модели сочетается с двумя разными частями цели, и
полученные семантики действительно различаются.  Определённый мост
(`singleSampleCE_eq_combine`) предъявляет существующий интерфейс безопасного
шага CE `Model.CEModel.singleSampleCE` как одну из таких комбинаций.

## Реестр: сторона модели / сторона цели / смешанное

- Сторона модели (отображения head/logit и их факты): `Model.SoftmaxHead`
  (`LogitMap`, параметрическое ядро головы), `Model.CEDescent.ceLogits`
  (линейная голова), семейства голов gated/tanh/packed (`GatedCE*`,
  `TanhCEStep`, `CEPackedStep`).
- Сторона цели (функционалы loss и их законы): `Hagi.ceOneHot` /
  `Hagi.Core.lse` (`Core.Concat`, SSOT-функционал CE),
  `Model.CEHeldout.ceOneHot_nonneg` (нижняя граница), `Model.LabelSmoothing`,
  `Model.Mixup`, `Model.Losses`, контрастивное семейство `Data.InfoNCE` /
  `Step.NCEExact`.
- Смешанное (голова, loss и спуск слиты в одном утверждении):
  `Model.CEDescent` и всё семейство `Model.BatchCEDescent*`, а также
  шаги CE с гейтом/нелинейностью/квантованием.
- `sqDiffObjective` ниже — ДЕМО-цель (SSOT для L2 на логитах в репозитории
  отсутствует).
-/

set_option relaxedAutoImplicit false

namespace Hagi.Semantics

/-! ## Сторона модели -/

/-- Сторона модели в задаче обучения, независимая от любого loss: отображение,
переводящее параметры и признаки в предсказанные логиты по
словарю `V`, вместе с законом диапазона стороны модели (квадратичный
коэффициент диапазона смещения логитов, которое способна вызвать голова).
Закон имеет форму гипотезы: это данные, которые несёт каждый экземпляр,
а не теорема о фиксированной голове. -/
structure ModelSpec (Θ X V : Type) where
  /-- Отображение логитов (признаков): параметры и один признак в
  предсказанные логиты по словарю. -/
  head : Θ → X → (V → ℝ)
  /-- Квадратичный коэффициент диапазона стороны модели. -/
  rangeSquare : Θ → X → ℝ
  /-- Закон диапазона стороны модели: коэффициент неотрицателен. -/
  rangeSquare_nonneg : ∀ θ x, 0 ≤ rangeSquare θ x

/-! ## Сторона цели -/

/-- Сторона цели в задаче обучения, независимая от любой
модели: loss на предсказанных логитах и целевом векторе вместе с законом
нижней границы.  Закон имеет форму гипотезы.  (Выпуклость по логитам не
входит в поля: мажоранта CE живёт в теоремах потребителей.) -/
structure ObjectiveSpec (V : Type) where
  /-- Loss: предсказанные логиты и целевой вектор в вещественную цену. -/
  loss : (V → ℝ) → (V → ℝ) → ℝ
  /-- Закон нижней границы: loss неотрицателен. -/
  loss_nonneg : ∀ z y, 0 ≤ loss z y

/-! ## Комбинация, в семантике -/

variable {Θ X V : Type}

/-- Комбинированная семантическая цель: loss из спецификации цели, применённый
к предсказанным логитам из спецификации модели.  Построена ТОЛЬКО из двух
записей — конкретные модули модели или цели не участвуют. -/
def combineObjective (m : ModelSpec Θ X V) (o : ObjectiveSpec V) :
    Θ → X → (V → ℝ) → ℝ :=
  fun θ x y => o.loss (m.head θ x) y

/-- Закон нижней границы переносится: комбинированная цель неотрицательна,
поскольку выполняется закон нижней границы спецификации цели — сторона модели
не играет никакой роли. -/
theorem combineObjective_nonneg (m : ModelSpec Θ X V) (o : ObjectiveSpec V)
    (θ : Θ) (x : X) (y : V → ℝ) :
    0 ≤ combineObjective m o θ x y :=
  o.loss_nonneg _ _

/-! ## Экземпляры стороны модели -/

variable {V : Type} [Fintype V]

/-- Тождественная голова: сам вектор признаков является вектором логитов
(семантический аналог `Model.SoftmaxHead.LogitMap.ident`); носитель
признаков — сырой вектор логит-признаков `V → ℝ`.  Коэффициент
диапазона равен нулю: тождественная голова не добавляет кривизны
со стороны модели. -/
def identHeadSpec : ModelSpec (V → ℝ) (V → ℝ) V where
  head _ x := x
  rangeSquare _ _ := 0
  rangeSquare_nonneg θ x := le_refl 0

/-- Фиксированная конечная категориальная линейная голова из `Model.CEDescent`:
признаки переносит матрица `X`, поэтому слот признаков
занят `Unit`. -/
noncomputable def linearHeadSpec {d : ℕ} (X : Matrix V (Fin d) ℝ) :
    ModelSpec (EuclideanSpace ℝ (Fin d)) Unit V where
  head θ _ := Hagi.Model.ceLogits X θ
  rangeSquare _ _ := 0
  rangeSquare_nonneg θ x := le_refl 0

/-! ## Экземпляры стороны цели -/

variable {V : Type} [Fintype V] [Nonempty V]

/-- Цель one-hot кросс-энтропии: репозиторный SSOT `Hagi.ceOneHot`
по целевому индексу `t`.  Слот целевого вектора сохраняет единообразие
интерфейса; эта цель закрепляет цель по её one-hot индексу (собственная
форма SSOT).  Нижняя граница — `Model.CEHeldout.ceOneHot_nonneg`. -/
noncomputable def ceOneHotObjective (t : V) : ObjectiveSpec V where
  loss z _ := Hagi.ceOneHot t z
  loss_nonneg z _ := Hagi.Model.CEHeldout.ceOneHot_nonneg t z

/-- Цель квадратичной разности: сумма квадратов разностей
между предсказанными логитами и целевым вектором.  ДЕМО-цель;
нижняя граница — тривиальная
неотрицательность суммы квадратов. -/
def sqDiffObjective : ObjectiveSpec V where
  loss z y := ∑ v, (z v - y v) ^ 2
  loss_nonneg z y := Finset.sum_nonneg fun v _ => sq_nonneg _

/-! ## Мост: существующий интерфейс CE как одна комбинация -/

open Hagi.Model in
/-- Интерфейс безопасного шага одно выборочного CE `Model.CEModel`
  ЕСТЬ комбинация спецификации линейной головы с целью
one-hot кросс-энтропии: по определению обе стороны равны
`Hagi.ceOneHot t (Model.CEDescent.ceLogits X θ)`. -/
theorem singleSampleCE_eq_combine {d : ℕ} (X : Matrix V (Fin d) ℝ) (t : V)
    (θ : EuclideanSpace ℝ (Fin d)) (y : V → ℝ) :
    combineObjective (linearHeadSpec X) (ceOneHotObjective t) θ () y
      = (Hagi.Model.singleSampleCE X t).loss θ := by
  simp only [combineObjective, linearHeadSpec, ceOneHotObjective,
    Hagi.Model.singleSampleCE, Hagi.Model.ceLogits]

/-! ## Демонстрация независимости: одна модель, две цели -/

/-- Логиты-свидетели one-hot на двухбуквенном словаре: `z true
= 1`, `z false = 0` — в точности one-hot вложение цели. -/
private def witnessZ : Bool → ℝ := fun v => if v = true then 1 else 0

/-- В свидетеле one-hot комбинированная цель квадратичной разности
равна нулю: логиты в точности равны цели. -/
theorem combine_sqDiff_witness_eq_zero :
    combineObjective (identHeadSpec : ModelSpec (Bool → ℝ) (Bool → ℝ) Bool)
      sqDiffObjective witnessZ witnessZ witnessZ = 0 := by
  unfold combineObjective identHeadSpec sqDiffObjective witnessZ
  simp

/-- В свидетеле one-hot комбинированная цель кросс-энтропии
строго положительна: `log(e + 1) − 1 = log((e+1)/e) > 0`, поскольку
экспонента цели строго ниже нормировщика log-sum-exp. -/
theorem combine_ce_witness_pos :
    0 < combineObjective
      (identHeadSpec : ModelSpec (Bool → ℝ) (Bool → ℝ) Bool)
      (ceOneHotObjective true) witnessZ witnessZ witnessZ := by
  have hval : Hagi.ceOneHot true witnessZ
      = Real.log (Real.exp 1 + 1) - 1 := by
    unfold Hagi.ceOneHot Hagi.Core.lse witnessZ
    simp [Real.exp_zero]
  have he : Real.exp (1:ℝ) ≠ 0 := Real.exp_ne_zero 1
  have hgt : (1:ℝ) < (Real.exp 1 + 1) / Real.exp 1 := by
    rw [one_lt_div (Real.exp_pos 1)]
    linarith [Real.exp_pos 1]
  have hlog : 0 < Real.log ((Real.exp 1 + 1) / Real.exp 1) :=
    Real.log_pos hgt
  rw [Real.log_div (by positivity) he] at hlog
  rw [Real.log_exp] at hlog
  show 0 < Hagi.ceOneHot true witnessZ
  rw [hval]
  linarith

/-- Независимость наглядно: ТА ЖЕ часть модели в сочетании с
двумя частями цели даёт действительно разные семантики — семантика
квадратичной разности в свидетеле равна нулю, а семантика
кросс-энтропии там строго положительна. -/
theorem objectives_differ :
    combineObjective (identHeadSpec : ModelSpec (Bool → ℝ) (Bool → ℝ) Bool)
        sqDiffObjective witnessZ witnessZ witnessZ
      ≠ combineObjective
        (identHeadSpec : ModelSpec (Bool → ℝ) (Bool → ℝ) Bool)
        (ceOneHotObjective true) witnessZ witnessZ witnessZ := by
  rw [combine_sqDiff_witness_eq_zero]
  exact (ne_of_gt combine_ce_witness_pos).symm

end Hagi.Semantics
