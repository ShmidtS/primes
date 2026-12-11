import Mathlib.Tactic
import Hagi.Model.BatchCEDescent
import Hagi.Model.Logic.VennHead
import Hagi.Cert.Adapters
import Hagi.Contracts.BatchCETrajectory
import Hagi.Model.BatchCEDescentLogitRange

/-!
# CE-обучаемый выбор маски поверх точной головы Венна

Первый гибридный нейро-символьный сертификат. 16 булевых масок решётки Венна
(`Fin 4 → Bool`, `Fintype` размера 16) — это КЛАССЫ задачи выбора:
лог-линейная голова по четырём признакам атомов Венна оценивает каждую
маску-кандидата, а выбор обучается кросс-энтропией под существующей защитой
сертифицированного спуска.
the existing certified descent guard.

Связка, от начала до конца:

- `choiceFeatures` — матрица признаков головы выбора:
  `X v j = vAtoms A B j * maskReal (cand v) j`, так что логит класса `v`
  при всех единичных параметрах РОВНО равен `vennHead (maskReal
  (cand v)) A B` (`choiceFeatures_logit_ones`): лог-линейная голова выбора
  оценивает маску точным выходом головы Венна для этой маски на тех же входах.

- CE выбора — это аппарат CE батча (`Hagi.Model.BatchCEDescent`),
  инстанцированный на батче выбора: сертифицированный спуск
  `2 * batchAlignment^2 / batchLogitRangeSquare`
  (`batchLoss_logitSafeStep_le_residual`) и строгий спуск
  `batchLoss_logitSafeStep_lt` применяются дословно — новой математики спуска нет.
- `choiceCEMetrics` + `choiceCE_transitionStep_progress` — канонический переход
  `Hagi.Cert`: `TransitionStep`, у которого целевой функционал `CertStep` —
  спуск CE выбора, а полы выполняются тривиально из неотрицательности CE,
  а ТОЧНОСТЬ ИСПОЛНЕНИЯ даётся модулем
  `Hagi.Model.Logic.VennHead.vennHead_exact` (исполненная голова любого
  кандидата вычисляет истинностное значение этой маски).
- `choice_certified_behavior` — экземпляр-свидетель: конкретный крошечный батч
  (две маски-кандидата — константная ложь и AND — один образец на входах
  `(1, 1)`, нулевые стартовые параметры, цель AND), где сертифицированный
  безопасный шаг доказуемо строго уменьшает CE выбора
  (`batchLogitRangeSquare = 1/4`, вычислено точно), И каждая исполненная
  голова кандидата точна (мост на 64 случаях).

ЧЕСТНАЯ ГРАНИЦА («точно ≠ истинно»): сертификат CE-выбора покрывает
СПУСК CE ВЫБОРА — прогресс обучения к размеченной маске — и ТОЧНОЕ
ИСПОЛНЕНИЕ той маски, на которой остановится голова. Он НЕ сертифицирует,
что выбранная функция верна: голова может честно спускать свой CE и всё
равно выбрать неверную маску, а точная голова Венна честно вычисляет маску,
которая может быть ложной для мира. Спуск — свойство обучения, точность —
свойство исполнения; правильность выбранной гипотезы не является ни тем, ни другим.

-/

set_option linter.style.header false
set_option relaxedAutoImplicit false

open scoped Matrix

namespace Hagi.Contracts.LogicChoiceCert

open Hagi.Model Hagi.Model.BatchCEDescent Hagi.Model.Logic
open Hagi.Data.BoolVenn Hagi.Cert.Adapters

/-! ## Мост выбора: лог-линейная голова над признаками атомов Венна -/

/-- Все единичные параметры головы выбора (параметризация, при которой
логиты выбора ЕСТЬ выходы головы Венна). -/
noncomputable def onesV : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun _ => (1 : ℝ)

theorem onesV_ofLp (j : Fin 4) : onesV.ofLp j = 1 := rfl

/-- Признаки выбора: класс `v` (маска-кандидат) оценивается атомами,
которые он выбирает, — `X v j = atom j * mask weight of v at j`. Для
полной решётки возьмите `ι = (Fin 4 → Bool)` (16 классов); любое семейство
кандидатов вкладывается так же. -/
noncomputable def choiceFeatures {ι : Type} [Fintype ι]
    (cand : ι → (Fin 4 → Bool)) (A B : ℝ) : Matrix ι (Fin 4) ℝ :=
  Matrix.of fun v j => vAtoms A B j * maskReal (cand v) j

/-- МОСТ: при всех единичных параметрах логит класса `v` ровно равен
выходу головы Венна для маски `cand v` на тех же входах — нейро-символьное
соединение головы выбора и слоя точной логики. -/
theorem choiceFeatures_logit_ones {ι : Type} [Fintype ι]
    (cand : ι → (Fin 4 → Bool)) (A B : ℝ) (v : ι) :
    ceLogits (choiceFeatures cand A B) onesV v
      = vennHead (maskReal (cand v)) A B := by
  simp only [ceLogits, choiceFeatures, vennHead, Matrix.mulVec,
    Matrix.of_apply, dotProduct, onesV_ofLp]
  exact Finset.sum_congr rfl fun j _hj => by ring

/-! ## Батч-свидетель: сертифицированный спуск CE выбора -/

/-- Маски-кандидаты свидетеля: константная ложь и AND. -/
def witCand : Fin 2 → (Fin 4 → Bool) :=
  ![fun _ => false, ![true, false, false, false]]

/-- Признаки свидетеля на входах `(A, B) = (1, 1)`: атом AND
активен. -/
noncomputable def witX : Fin 1 → Matrix (Fin 2) (Fin 4) ℝ :=
  ![choiceFeatures witCand 1 1]

/-- Стартовые параметры свидетеля: нули. -/
noncomputable def witθ : EuclideanSpace ℝ (Fin 4) := 0

/-- Цели свидетеля: класс 1 = маска AND. -/
def witY : Fin 1 → Fin 2 := ![1]

/-- Элементы признаков свидетеля: ровно один активный (класс 1, атом 0). -/
theorem wit_entry (v : Fin 2) (j : Fin 4) :
    witX 0 v j = if v = 1 ∧ j = 0 then (1:ℝ) else 0 := by
  simp only [witX, choiceFeatures, witCand, vAtoms, vAtom, relu,
    maskReal]
  fin_cases v <;> fin_cases j <;> norm_num

theorem wit_logits_zero (v : Fin 2) : ceLogits (witX 0) witθ v = 0 := by
  simp [ceLogits, witθ]

theorem wit_smax (v : Fin 2) :
    Hagi.Prelude.softDef (ceLogits (witX 0) witθ) v = 1 / 2 := by
  unfold Hagi.Prelude.softDef
  simp only [wit_logits_zero]
  simp

theorem wit_residual (v : Fin 2) :
    Hagi.Model.ceResidual (witX 0) witθ (witY 0) v
      = if v = 1 then -1 / 2 else 1 / 2 := by
  unfold Hagi.Model.ceResidual
  simp only [wit_smax, witY]
  fin_cases v <;> norm_num

theorem wit_residualTranspose (j : Fin 4) :
    Hagi.Model.residualTranspose (witX 0) witθ (witY 0) j
      = if j = 0 then -1 / 2 else 0 := by
  unfold Hagi.Model.residualTranspose
  simp only [Fin.sum_univ_two, wit_entry, wit_residual]
  fin_cases j <;> norm_num

theorem wit_meanDirection (j : Fin 4) :
    (batchMeanDirection witX witθ witY).ofLp j
      = if j = 0 then 1 / 2 else 0 := by
  rw [batchMeanDirection_eq_neg_meanResidualTranspose]
  show -(meanResidualTranspose witX witθ witY j) = _
  unfold meanResidualTranspose
  rw [Finset.sum_eq_single 0
    (fun b _ hb => absurd (Subsingleton.elim b 0) hb)
    (by simp)]
  rw [wit_residualTranspose]
  split <;> norm_num

theorem wit_dirLogit (v : Fin 2) :
    ceLogits (witX 0) (batchMeanDirection witX witθ witY) v
      = if v = 1 then 1 / 2 else 0 := by
  simp only [ceLogits, Matrix.mulVec, dotProduct, wit_meanDirection,
    wit_entry]
  fin_cases v <;> norm_num

theorem wit_sup_pos :
    Finset.sup' (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty
      (fun v => ceLogits (witX 0) (batchMeanDirection witX witθ witY) v)
      = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le Finset.univ_nonempty
      (fun v => ceLogits (witX 0) (batchMeanDirection witX witθ witY) v)
      (fun v _ => by rw [wit_dirLogit]; split <;> norm_num)
  · have hf1 : ceLogits (witX 0) (batchMeanDirection witX witθ witY) 1
        = 1 / 2 := by rw [wit_dirLogit]; norm_num
    exact (le_of_eq hf1.symm).trans (Finset.le_sup'
      (f := fun v => ceLogits (witX 0) (batchMeanDirection witX witθ witY) v)
      (Finset.mem_univ 1))

theorem wit_sup_neg :
    Finset.sup' (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty
      (fun v => -ceLogits (witX 0) (batchMeanDirection witX witθ witY) v)
      = 0 := by
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le Finset.univ_nonempty
      (fun v => -ceLogits (witX 0) (batchMeanDirection witX witθ witY) v)
      (fun v _ => by rw [wit_dirLogit]; split <;> norm_num)
  · have hf0 : -ceLogits (witX 0) (batchMeanDirection witX witθ witY) 0
        = 0 := by rw [wit_dirLogit]; norm_num
    exact (le_of_eq hf0.symm).trans (Finset.le_sup'
      (f := fun v => -ceLogits (witX 0) (batchMeanDirection witX witθ witY) v)
      (Finset.mem_univ 0))

theorem wit_dirLogitRange :
    dirLogitRange (witX 0) (batchMeanDirection witX witθ witY) = 1 / 2 := by
  unfold dirLogitRange
  rw [wit_sup_pos, wit_sup_neg]; norm_num

theorem wit_rangeSquare_sum :
    ∑ b, (dirLogitRange (witX b)
      (batchMeanDirection witX witθ witY)) ^ 2 = 1 / 4 := by
  rw [Finset.sum_eq_single 0
    (fun b _ hb => absurd (Subsingleton.elim b 0) hb)
    (by simp)]
  rw [wit_dirLogitRange]; norm_num

/-- Батч выбора свидетеля имеет положительный квадрат диапазона: `R' = 1/4`
(атом AND различает два класса-кандидата). -/
theorem wit_rangeSquare_pos : 0 < batchLogitRangeSquare witX witθ witY := by
  unfold batchLogitRangeSquare
  rw [wit_rangeSquare_sum]
  norm_num

/-! ## Канонический переход: CE выбора под сертифицированной защитой -/

/-- Конкретные метрики системы для настройки CE выбора: целевой функционал —
истинная CE выбора (среднее арифметическое; CE батча по классам масок);
риск и бюджет — конкретные остатки, даваемые вызывающим (как в
`Hagi.Contracts.BatchRangeBF16Cert.batchCEMetrics`);
тег задачи `Unit`. -/
noncomputable def choiceCEMetrics {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (y : Fin B → V)
    (riskRem budgetRem : ℝ) :
    Hagi.Cert.SystemMetrics (EuclideanSpace ℝ (Fin d)) Unit where
  objective := fun θ => batchLoss X θ y
  risk := fun _ => riskRem
  budget := fun _ => budgetRem
  task := fun _ => ()

/-- Закон проекции: отсчёт конкретного функционала — CE выбора. -/
theorem choiceCEMetrics_objective {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (y : Fin B → V)
    (riskRem budgetRem : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    (choiceCEMetrics X y riskRem budgetRem).objective θ = batchLoss X θ y :=
  rfl

/-- Закон проекции: уровень риска — постоянный параметр остатка риска
в каждом состоянии. -/
theorem choiceCEMetrics_risk {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (y : Fin B → V)
    (riskRem budgetRem : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    (choiceCEMetrics X y riskRem budgetRem).risk θ = riskRem := rfl

/-- Закон проекции: уровень бюджета — постоянный параметр остатка бюджета
в каждом состоянии. -/
theorem choiceCEMetrics_budget {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (y : Fin B → V)
    (riskRem budgetRem : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    (choiceCEMetrics X y riskRem budgetRem).budget θ = budgetRem := rfl

/-- Сертифицированный безопасный шаг на батче выбора собирается в
канонический прогресс `TransitionStep`: целевой функционал `CertStep` —
спуск CE выбора с сертифицированным спадом
`2 * batchAlignment^2 / batchLogitRangeSquare`, бюджет/риск сохранены
(нулевой расход, неотрицательные остатки), полы выполняются тривиально из
неотрицательности CE. Это сертифицирует СПУСК CE ВЫБОРА, а не то,
что выбранная функция верна (см. границу в модульном
комментарии). -/
noncomputable def choiceCE_transitionStep_progress {V : Type} [Fintype V]
    [Nonempty V] {B d : ℕ} (X : Fin B → Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (y : Fin B → V)
    (riskRem budgetRem : ℝ)
    (hR : 0 < batchLogitRangeSquare X θ y)
    (hbudgetnn : 0 ≤ budgetRem) (hrisknn : 0 ≤ riskRem) :
    Hagi.Cert.TransitionStep (choiceCEMetrics X y riskRem budgetRem)
      (zeroFloorObligations Unit) θ (batchLogitNextParameters X θ y) := by
  have hdesc : (choiceCEMetrics X y riskRem budgetRem).objective
      (batchLogitNextParameters X θ y)
      ≤ (choiceCEMetrics X y riskRem budgetRem).objective θ
        - (2 * (batchAlignment X θ y) ^ 2 / batchLogitRangeSquare X θ y) := by
    rw [choiceCEMetrics_objective, choiceCEMetrics_objective]
    exact batchLoss_logitSafeStep_le_residual X θ y hR
  have hdrop : 0 < 2 * (batchAlignment X θ y) ^ 2
      / batchLogitRangeSquare X θ y := by
    exact div_pos (mul_pos (by norm_num)
      (sq_pos_of_pos
        (batchAlignment_pos_of_logitRangeSquare_pos X θ y hR))) hR
  have hfloors : Hagi.Cert.FloorsKept (choiceCEMetrics X y riskRem budgetRem)
      (zeroFloorObligations Unit) (batchLogitNextParameters X θ y) :=
    floorsKept_zeroFloor
      (Hagi.Contracts.BatchCETrajectory.batchLoss_nonneg X
        (batchLogitNextParameters X θ y) y)
  have hbudget : (choiceCEMetrics X y riskRem budgetRem).budget
      (batchLogitNextParameters X θ y)
      = (choiceCEMetrics X y riskRem budgetRem).budget θ :=
    (choiceCEMetrics_budget X y riskRem budgetRem
      (batchLogitNextParameters X θ y)).trans
      ((choiceCEMetrics_budget X y riskRem budgetRem θ).symm)
  have hrisk : (choiceCEMetrics X y riskRem budgetRem).risk
      (batchLogitNextParameters X θ y)
      = (choiceCEMetrics X y riskRem budgetRem).risk θ :=
    (choiceCEMetrics_risk X y riskRem budgetRem
      (batchLogitNextParameters X θ y)).trans
      ((choiceCEMetrics_risk X y riskRem budgetRem θ).symm)
  exact Hagi.Cert.TransitionStep.progress
    (descentCertStep _ hdrop hdesc hbudget hbudgetnn hrisk hrisknn hfloors)

/-! ## Свидетель от начала до конца: сертифицированный спуск + точное исполнение -/

/-- СВИДЕТЕЛЬ ОТ НАЧАЛА ДО КОНЦА: на конкретном батче выбора есть
положительный сертифицированный спад `Δ`, такой что безопасный шаг
уменьшает CE выбора минимум на `Δ`, И исполненная голова каждого
кандидата точна (мост Венна на 64 случаях). Вместе: сертифицированный спуск
CE выбора плюс точное исполнение выбранной функции — гибридный
нейро-символьный сертификат. Утверждение ничего не говорит о том,
что выбранная маска верна для задачи (честная граница, модульный
комментарий). -/
theorem choice_certified_behavior :
    ∃ Δ : ℝ, 0 < Δ ∧
      batchLoss witX (batchLogitNextParameters witX witθ witY) witY
        ≤ batchLoss witX witθ witY - Δ ∧
      ∀ (i : Fin 2) (a b : Bool),
        vennHead (maskReal (witCand i)) (s a) (s b)
          = (if vennBool (witCand i) a b then (1:ℝ) else 0) := by
  refine ⟨2 * (batchAlignment witX witθ witY) ^ 2
      / batchLogitRangeSquare witX witθ witY, ?_, ?_, fun i a b =>
        vennHead_exact (witCand i) a b⟩
  · exact div_pos (mul_pos (by norm_num)
      (sq_pos_of_pos
        (batchAlignment_pos_of_logitRangeSquare_pos witX witθ witY
          wit_rangeSquare_pos))) wit_rangeSquare_pos
  · exact batchLoss_logitSafeStep_le_residual witX witθ witY
      wit_rangeSquare_pos

end Hagi.Contracts.LogicChoiceCert
