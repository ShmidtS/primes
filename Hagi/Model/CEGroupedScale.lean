/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic
import Hagi.Model.CEQuantized
import Hagi.Runtime.TernaryExact

/-!
# CEGroupedScale — канон группированных диадических масштабов

Включает лист `featureAbsSum` и секцию полезной нагрузки
упакованного шага.  Пространства имён не изменены.
-/

/-!
# Квантованный безопасный шаг как фактическая полезная нагрузка параметров

Этот модуль соединяет сертифицированного по качеству преемника с конечным кодеком
общего масштаба: 16-битный объект кодирует те же параметры, чей CE строго
убывает после квантования. Недопустимые блоки остаются `None`. Свидетель —
одна явная полезная нагрузка после обучения, а не результат обо всей памяти обучения и
не утверждение оптимальности архитектуры, оборудования или отложенных данных.
-/

set_option relaxedAutoImplicit false

open scoped Matrix

namespace Hagi.Model.CEPackedStep

/-- Фактический безопасный преемник, используемый для формирования кодируемого блока. -/
noncomputable def rawSuccessor : EuclideanSpace ℝ (Fin 5) :=
  ceNextParameters CEQuantized.ceQuantWitnessFeatures 0 0
    (safeStepSize CEQuantized.ceQuantWitnessFeatures 0 0)

/-- Преобразование фактического преемника из вещественного в трит на
представленном общем уровне. -/
noncomputable def encodedWord : Fin 5 → Fin 3 := fun j =>
  Hagi.Runtime.ternaryValueEncode
    (Hagi.Runtime.dyadicLevel Hagi.Runtime.knownSampleScale) (rawSuccessor.ofLp j)

/-- Фактический упакованный шестнадцатибитный блок этого преемника. -/
noncomputable def packedStep : BitVec 16 :=
  Hagi.Runtime.dyadicBlock Hagi.Runtime.knownSampleScale encodedWord

/-- Decode a payload, preserving invalid-input rejection. -/
noncomputable def decodeStep (block : BitVec 16) :
    Option (EuclideanSpace ℝ (Fin 5)) :=
  (Hagi.Runtime.dyadicBlockDecode block).map fun p =>
    WithLp.toLp 2 (fun j =>
      Hagi.Runtime.ternaryValueDecode (Hagi.Runtime.dyadicLevel p.1) (p.2 j))

/-- Фактическое обновление кодирует то же слово положительный/отрицательный/ноль, что и
свидетель кодека, а не несвязанный образец. -/
theorem encodedWord_eq_known : encodedWord = Hagi.Runtime.knownSampleWord := by
  change (fun j => Hagi.Runtime.ternaryValueEncode
    (Hagi.Runtime.dyadicLevel Hagi.Runtime.knownSampleScale)
      (rawSuccessor.ofLp j)) = Hagi.Runtime.knownSampleWord
  rw [Hagi.Runtime.knownSampleScale_level]
  change (fun j => Hagi.Runtime.ternaryValueEncode (1 / 4)
    ((ceNextParameters CEQuantized.ceQuantWitnessFeatures 0 0
      (safeStepSize CEQuantized.ceQuantWitnessFeatures 0 0)).ofLp j)) =
    Hagi.Runtime.knownSampleWord
  rw [CEQuantized.ceQuantWitness_safeSuccessor]
  funext j
  fin_cases j <;>
    norm_num [Hagi.Runtime.ternaryValueEncode, Hagi.Runtime.knownSampleWord]

/-- Сам байтовый объект несёт полезную нагрузку `8311`. -/
theorem packedStep_payload : packedStep.toFin.val = 8311 := by
  change Hagi.Runtime.dyadicPayload Hagi.Runtime.knownSampleScale encodedWord = 8311
  rw [encodedWord_eq_known]
  exact Hagi.Runtime.knownSample_payload

/-- Упакованные байты декодируются в фактический троичный преемник, а не во
вновь выбранный вектор параметров. -/
theorem decodeStep_packedStep : decodeStep packedStep =
    some (CEQuantized.ternaryCEParameters (1 / 4) rawSuccessor) := by
  unfold decodeStep packedStep
  rw [Hagi.Runtime.dyadicBlockDecode_encode]
  simp only [Option.map_some]
  congr 1
  ext j
  change Hagi.Runtime.ternaryValueDecode
    (Hagi.Runtime.dyadicLevel Hagi.Runtime.knownSampleScale)
    (Hagi.Runtime.ternaryValueEncode
      (Hagi.Runtime.dyadicLevel Hagi.Runtime.knownSampleScale)
      (rawSuccessor.ofLp j)) =
    Hagi.Runtime.qTern (1 / 4) (rawSuccessor.ofLp j)
  rw [Hagi.Runtime.ternaryValueDecode_encode,
    Hagi.Runtime.knownSampleScale_level]

/-- Допустимая упакованная полезная нагрузка имеет свидетеля декодированных параметров с фактическим
строгим спуском CE. Это один явный результат после обучения, а не утверждение
обо всей памяти обучения или оптимальности универсальной архитектуры модели. -/
theorem decoded_packedStep_strict_descent :
    ∃ w : EuclideanSpace ℝ (Fin 5), decodeStep packedStep = some w ∧
      Hagi.ceOneHot 0 (ceLogits CEQuantized.ceQuantWitnessFeatures w) <
        Hagi.ceOneHot 0 (ceLogits CEQuantized.ceQuantWitnessFeatures 0) := by
  refine ⟨CEQuantized.ternaryCEParameters (1 / 4) rawSuccessor,
    decodeStep_packedStep, ?_⟩
  exact CEQuantized.ceQuantWitness_strict_descent

end Hagi.Model.CEPackedStep

/-!
# Точный конечный выбор среди 255 сертифицированных диадических масштабов

Селектор минимизирует доказанную оценку роста CE, а не истинный CE.
Его 255 вычислений счета кандидатов — не подсчёт флопов, а его 16-битная
логическая полезная нагрузка — не измерение физической памяти.  Реализация
следует `Finset.exists_min_image` из Mathlib и локальному шаблону `Classical.choose`
из `Hagi/Unified/ParetoExecution.lean` без импорта слоя Unified.
Слой Unified.
-/

set_option relaxedAutoImplicit false

open scoped Matrix

namespace Hagi.Model.CEScaleSelection

/-- Сертифицированный штраф за прирост CE на общем уровне, кодируемом `k`. -/
noncomputable def scalePenalty {V : Type} [Fintype V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d))
    (k : Hagi.Runtime.DyadicScaleCode) : ℝ :=
  CEQuantized.ceQuantPenalty X w (Hagi.Runtime.dyadicLevel k)

/-- И фактически наблюдаемый, и учитывающий насыщение структурный штрафы
неотрицательны, в том числе для произвольных данных признаков и насыщенных входов. -/
theorem scalePenalty_nonneg {V : Type} [Fintype V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d))
    (k : Hagi.Runtime.DyadicScaleCode) : 0 ≤ scalePenalty X w k := by
  apply le_min
  · unfold CEQuantized.ceQuantObservedPenalty
    positivity
  · unfold CEQuantized.ceQuantStructuralPenalty
    positivity

/-- Число счетов кандидатов, сравниваемых при конечном выборе масштаба. -/
def scaleEvaluationCount : ℕ := Fintype.card Hagi.Runtime.DyadicScaleCode

/-- Полный конечный класс кандидатов содержит 255 элементов; эта теорема
не считает арифметические инструкции внутри каждого вычисления счета. -/
theorem scaleEvaluationCount_eq : scaleEvaluationCount = 255 := by
  norm_num [scaleEvaluationCount, Hagi.Runtime.DyadicScaleCode]

/-- Точный минимизатор сертифицированной оценки по всем 255 кодам. -/
noncomputable def selectedScale {V : Type} [Fintype V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    Hagi.Runtime.DyadicScaleCode :=
  Classical.choose
    (Finset.exists_min_image (Finset.univ : Finset Hagi.Runtime.DyadicScaleCode)
      (scalePenalty X w)
      ⟨Hagi.Runtime.knownSampleScale, Finset.mem_univ _⟩)

/-- Выбранный код принадлежит полному конечному множеству и достигает его
минимального штрафа. -/
theorem selectedScale_spec {V : Type} [Fintype V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    selectedScale X w ∈ (Finset.univ : Finset Hagi.Runtime.DyadicScaleCode) ∧
      ∀ k ∈ (Finset.univ : Finset Hagi.Runtime.DyadicScaleCode),
        scalePenalty X w (selectedScale X w) ≤ scalePenalty X w k := by
  exact Classical.choose_spec
    (Finset.exists_min_image (Finset.univ : Finset Hagi.Runtime.DyadicScaleCode)
      (scalePenalty X w)
      ⟨Hagi.Runtime.knownSampleScale, Finset.mem_univ _⟩)

/-- Выбранная оценка не больше оценки любого кандидата. -/
theorem selectedScale_score_le {V : Type} [Fintype V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d))
    (k : Hagi.Runtime.DyadicScaleCode) :
    scalePenalty X w (selectedScale X w) ≤ scalePenalty X w k :=
  (selectedScale_spec X w).2 k (Finset.mem_univ k)

/-- Каждый выбранный общий уровень положителен. -/
theorem selectedScale_level_pos {V : Type} [Fintype V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    0 < Hagi.Runtime.dyadicLevel (selectedScale X w) :=
  Hagi.Runtime.dyadicLevel_pos _

/-- Выбранный фактический квантованный преемник удовлетворяет минимизированной
сертифицированной оценке роста CE; это не утверждение о минимальном CE. -/
theorem selectedScale_ce_le {V : Type} [Fintype V] [Nonempty V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (t : V) (w : EuclideanSpace ℝ (Fin d)) :
    Hagi.ceOneHot t (ceLogits X (CEQuantized.ternaryCEParameters
      (Hagi.Runtime.dyadicLevel (selectedScale X w)) w)) ≤
      Hagi.ceOneHot t (ceLogits X w) + scalePenalty X w (selectedScale X w) := by
  exact CEQuantized.ceOneHot_ternary_le_ceQuantPenalty X t
    (Hagi.Runtime.dyadicLevel (selectedScale X w)) w (selectedScale_level_pos X w)

/-- Любой допустимый кандидат делает выбранную сертифицированную оценку допустимой. -/
theorem selectedScale_strict_margin_of_exists {V : Type} [Fintype V]
    {d : ℕ} (X : Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (t : V)
    (h : ∃ k, scalePenalty X
        (ceNextParameters X θ t (safeStepSize X θ t)) k <
      2 * (ceAlignment X θ t) ^ 2 / (ceStepRange X θ t) ^ 2) :
    scalePenalty X (ceNextParameters X θ t (safeStepSize X θ t))
        (selectedScale X (ceNextParameters X θ t (safeStepSize X θ t))) <
      2 * (ceAlignment X θ t) ^ 2 / (ceStepRange X θ t) ^ 2 := by
  obtain ⟨k, hk⟩ := h
  exact lt_of_le_of_lt
    (selectedScale_score_le X (ceNextParameters X θ t (safeStepSize X θ t)) k) hk

/-- Условный фактический строгий спуск CE для общего безопасного преемника.
Без отображённой посылки существования кандидата спуск не утверждается. -/
theorem selectedScale_strict_descent_of_exists {V : Type} [Fintype V]
    [Nonempty V] {d : ℕ} (X : Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (t : V)
    (hr : 0 < ceStepRange X θ t)
    (h : ∃ k, scalePenalty X
        (ceNextParameters X θ t (safeStepSize X θ t)) k <
      2 * (ceAlignment X θ t) ^ 2 / (ceStepRange X θ t) ^ 2) :
    Hagi.ceOneHot t (ceLogits X (CEQuantized.ternaryCEParameters
      (Hagi.Runtime.dyadicLevel
        (selectedScale X (ceNextParameters X θ t (safeStepSize X θ t))))
      (ceNextParameters X θ t (safeStepSize X θ t)))) <
      Hagi.ceOneHot t (ceLogits X θ) := by
  apply CEQuantized.ceOneHot_ternary_safeStep_lt X θ t
    (Hagi.Runtime.dyadicLevel
      (selectedScale X (ceNextParameters X θ t (safeStepSize X θ t))))
  · exact selectedScale_level_pos X (ceNextParameters X θ t (safeStepSize X θ t))
  · exact hr
  · exact selectedScale_strict_margin_of_exists X θ t h

/-- Известный код 31 имеет нулевой сертифицированный штраф для фактического преемника-свидетеля
по вычислению наблюдаемого штрафа выше. -/
theorem ceQuantWitness_knownSampleScale_score :
    scalePenalty CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor
      Hagi.Runtime.knownSampleScale = 0 := by
  rw [scalePenalty, Hagi.Runtime.knownSampleScale_level]
  exact CEQuantized.ceQuantWitness_ceQuantPenalty

/-- Счёт выбранного свидетеля в точности ноль: минимален над нулевым счётом
кода 31 и неотрицателен под ним.  Сам выбранный код не фиксирован. -/
theorem ceQuantWitness_selectedScale_score :
    scalePenalty CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor
      (selectedScale CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor) = 0 := by
  apply le_antisymm
  · exact (selectedScale_score_le CEQuantized.ceQuantWitnessFeatures
      CEPackedStep.rawSuccessor Hagi.Runtime.knownSampleScale).trans_eq
        ceQuantWitness_knownSampleScale_score
  · exact scalePenalty_nonneg _ _ _

/-- Выведенный зазор выбранного масштаба для известного свидетеля. -/
theorem ceQuantWitness_selectedScale_strict_margin :
    scalePenalty CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor
        (selectedScale CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor) <
      2 * (ceAlignment CEQuantized.ceQuantWitnessFeatures 0 0) ^ 2 /
        (ceStepRange CEQuantized.ceQuantWitnessFeatures 0 0) ^ 2 := by
  rw [ceQuantWitness_selectedScale_score, CEQuantized.ceQuantWitness_alignment,
    CEQuantized.ceQuantWitness_range]
  norm_num

/-- Фактический строгий спуск CE на том масштабе, который выбрал конечный селектор. -/
theorem ceQuantWitness_selectedScale_strict_descent :
    Hagi.ceOneHot 0 (ceLogits CEQuantized.ceQuantWitnessFeatures
      (CEQuantized.ternaryCEParameters
        (Hagi.Runtime.dyadicLevel
          (selectedScale CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor))
        CEPackedStep.rawSuccessor)) <
      Hagi.ceOneHot 0 (ceLogits CEQuantized.ceQuantWitnessFeatures 0) := by
  change Hagi.ceOneHot 0 (ceLogits CEQuantized.ceQuantWitnessFeatures
    (CEQuantized.ternaryCEParameters _
      (ceNextParameters CEQuantized.ceQuantWitnessFeatures 0 0
        (safeStepSize CEQuantized.ceQuantWitnessFeatures 0 0)))) < _
  apply CEQuantized.ceOneHot_ternary_safeStep_lt
  · exact selectedScale_level_pos _ _
  · rw [CEQuantized.ceQuantWitness_range]
    norm_num
  · exact ceQuantWitness_selectedScale_strict_margin

/-- Вещественная 16-битная полезная нагрузка, содержащая выбранный масштаб и точное
троичное слово фактического сырого преемника на том же масштабе. -/
noncomputable def packedSelected : BitVec 16 :=
  Hagi.Runtime.dyadicBlock
    (selectedScale CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor)
    (fun j => Hagi.Runtime.ternaryValueEncode
      (Hagi.Runtime.dyadicLevel
        (selectedScale CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor))
      (CEPackedStep.rawSuccessor.ofLp j))

/-- Декодирование выбранной полезной нагрузки возвращает именно выбранные квантованные
параметры, сохраняя общий масштаб между кодированием и декодированием. -/
theorem decodeStep_packedSelected : CEPackedStep.decodeStep packedSelected =
    some (CEQuantized.ternaryCEParameters
      (Hagi.Runtime.dyadicLevel
        (selectedScale CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor))
      CEPackedStep.rawSuccessor) := by
  unfold CEPackedStep.decodeStep packedSelected
  rw [Hagi.Runtime.dyadicBlockDecode_encode]
  simp only [Option.map_some]
  congr 1
  ext j
  exact Hagi.Runtime.ternaryValueDecode_encode _ _

/-- Декодированный выбранный упакованный свидетель имеет фактический строгий спуск CE. -/
theorem decoded_packedSelected_strict_descent :
    ∃ decoded_w : EuclideanSpace ℝ (Fin 5),
      CEPackedStep.decodeStep packedSelected = some decoded_w ∧
      Hagi.ceOneHot 0 (ceLogits CEQuantized.ceQuantWitnessFeatures decoded_w) <
        Hagi.ceOneHot 0 (ceLogits CEQuantized.ceQuantWitnessFeatures 0) := by
  refine ⟨CEQuantized.ternaryCEParameters
    (Hagi.Runtime.dyadicLevel
      (selectedScale CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor))
    CEPackedStep.rawSuccessor, decodeStep_packedSelected, ?_⟩
  exact ceQuantWitness_selectedScale_strict_descent

end Hagi.Model.CEScaleSelection

/-!
# Лист абсолютной массы признаков

Единственное определение только на Mathlib `featureAbsSum`, которое потребляет
общая часть батчевого спуска.
-/

set_option relaxedAutoImplicit false

open scoped Matrix

namespace Hagi.Model.CEGroupedScale

/-- Полная абсолютная масса признаков.  Никакой внутриблочный множитель не подставляется
вместо полной суммы по всем столбцам признаков и всем логитам. -/
noncomputable def featureAbsSum {V : Type} [Fintype V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) : ℝ :=
  ∑ v, ∑ j, |X v j|

end Hagi.Model.CEGroupedScale

/-!
# Независимые конечные масштабы для непересекающихся блоков из пяти весов

Для явной эквивалентности между `Fin G × Fin 5` и `Fin (5 * G)`
каждый блок получает один из 255 существующих положительных диадических уровней.  Каждый
локальный счёт использует одну и ту же сырую базу.  Их сумма — сертифицированная верхняя
оценка одного фактического совместного обновления, а не точная глобальная наблюдаемая ошибка и
не минимум истинной перекрёстной энтропии.

Два представления ошибки адаптируют `Model/CEQuantized.lean` к непересекающимся блокам.  Переиндексация использует
проверенную `finProdFinEquiv` из Mathlib (`Logic/Equiv/Fin/Basic.lean`) и
`Equiv.sum_comp`.  `localEvaluationCount` считает вызовы математического счёта,
а не флопы или время; `groupPayloadBits` считает логическую полезную нагрузку кодека
фиксированной ширины, а не физическую память или энтропийно-оптимальный агрегированный код.
Носитель состоит только из полных кратных пяти.
-/

set_option relaxedAutoImplicit false
set_option linter.style.openClassical false

open scoped Matrix

namespace Hagi.Model.CEGroupedScale

open Hagi.Model

/-- Явное соглашение об индексации: сначала координата группы,
затем внутриблочная координата.  Никакого предположения об индексе тождественности не делается. -/
noncomputable def blockParameters {G : ℕ}
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (w : EuclideanSpace ℝ (Fin (5 * G))) (g : Fin G)
    (k : Hagi.Runtime.DyadicScaleCode) : EuclideanSpace ℝ (Fin (5 * G)) :=
  WithLp.toLp 2 (fun j =>
    if (e.symm j).1 = g then
      Hagi.Runtime.qTern (Hagi.Runtime.dyadicLevel k) (w.ofLp j)
    else w.ofLp j)

/-- Совместное обновление квантует каждую координату на уровне её собственной группы. -/
noncomputable def jointParameters {G : ℕ}
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (w : EuclideanSpace ℝ (Fin (5 * G)))
    (scales : Fin G → Hagi.Runtime.DyadicScaleCode) :
    EuclideanSpace ℝ (Fin (5 * G)) :=
  WithLp.toLp 2 (fun j =>
    Hagi.Runtime.qTern
      (Hagi.Runtime.dyadicLevel (scales (e.symm j).1)) (w.ofLp j))

/-- На своём собственном блоке `blockParameters` применяет заявленный квантователь. -/
@[simp] theorem blockParameters_own {G : ℕ}
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (w : EuclideanSpace ℝ (Fin (5 * G))) (g : Fin G)
    (k : Hagi.Runtime.DyadicScaleCode) (i : Fin 5) :
    (blockParameters e w g k).ofLp (e (g, i)) =
      Hagi.Runtime.qTern (Hagi.Runtime.dyadicLevel k) (w.ofLp (e (g, i))) := by
  simp [blockParameters]

/-- Обновление блока оставляет каждую координату каждого другого блока неизменной. -/
@[simp] theorem blockParameters_other {G : ℕ}
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (w : EuclideanSpace ℝ (Fin (5 * G))) (g h : Fin G)
    (k : Hagi.Runtime.DyadicScaleCode) (i : Fin 5) (hgh : h ≠ g) :
    (blockParameters e w g k).ofLp (e (h, i)) = w.ofLp (e (h, i)) := by
  simp [blockParameters, hgh]

/-- Совместное обновление использует в точности масштаб, назначенный блоку
координаты, в том числе когда другие блоки имеют иные масштабы. -/
@[simp] theorem jointParameters_own {G : ℕ}
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (w : EuclideanSpace ℝ (Fin (5 * G)))
    (scales : Fin G → Hagi.Runtime.DyadicScaleCode)
    (g : Fin G) (i : Fin 5) :
    (jointParameters e w scales).ofLp (e (g, i)) =
      Hagi.Runtime.qTern (Hagi.Runtime.dyadicLevel (scales g))
        (w.ofLp (e (g, i))) := by
  simp [jointParameters]

/-- Точная невмешательство на каждой сырой координате: все локальные смещения,
вычисленные из одного и того же `w`, складываются в совместное смещение. -/
theorem joint_sub_eq_sum_blocks {G : ℕ}
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (w : EuclideanSpace ℝ (Fin (5 * G)))
    (scales : Fin G → Hagi.Runtime.DyadicScaleCode) (j : Fin (5 * G)) :
    (jointParameters e w scales).ofLp j - w.ofLp j =
      ∑ g, ((blockParameters e w g (scales g)).ofLp j - w.ofLp j) := by
  classical
  obtain ⟨⟨g, i⟩, rfl⟩ := e.surjective j
  rw [jointParameters_own, Finset.sum_eq_single g]
  · rw [blockParameters_own]
  · intro h _hh hne
    rw [blockParameters_other e w h g (scales h) i hne.symm]
    ring
  · simp

/-- Изменение логита как конечное взвешенное признаками смещение координат. -/
theorem ceLogits_sub_eq_sum {V : Type} [Fintype V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (p q : EuclideanSpace ℝ (Fin d)) (v : V) :
    ceLogits X p v - ceLogits X q v =
      ∑ j, X v j * (p.ofLp j - q.ofLp j) := by
  change (∑ j, X v j * p.ofLp j) - (∑ j, X v j * q.ofLp j) = _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _hj
  ring

/-- Полное совместное смещение логитов — в точности сумма смещений логитов
блоков; это тождество предшествует оценкам CE и не использует их. -/
theorem ceLogits_joint_sub_eq_sum_blocks {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G)))
    (scales : Fin G → Hagi.Runtime.DyadicScaleCode) (v : V) :
    ceLogits X (jointParameters e w scales) v - ceLogits X w v =
      ∑ g, (ceLogits X (blockParameters e w g (scales g)) v - ceLogits X w v) := by
  simp_rw [ceLogits_sub_eq_sum]
  calc
    (∑ j, X v j * ((jointParameters e w scales).ofLp j - w.ofLp j)) =
        ∑ j, X v j * ∑ g,
          ((blockParameters e w g (scales g)).ofLp j - w.ofLp j) := by
      apply Finset.sum_congr rfl
      intro j _hj
      rw [joint_sub_eq_sum_blocks]
    _ = ∑ j, ∑ g, X v j *
        ((blockParameters e w g (scales g)).ofLp j - w.ofLp j) := by
      apply Finset.sum_congr rfl
      intro j _hj
      rw [Finset.mul_sum]
    _ = ∑ g, ∑ j, X v j *
        ((blockParameters e w g (scales g)).ofLp j - w.ofLp j) :=
      Finset.sum_comm

/-- Фактический сырой пятимерный вектор одного блока в данной эквивалентности. -/
noncomputable def blockWeights {G : ℕ}
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (w : EuclideanSpace ℝ (Fin (5 * G))) (g : Fin G) : Fin 5 → ℝ :=
  fun i => w.ofLp (e (g, i))

/- `featureAbsSum` определена в секции листа выше (то же
пространство имён). -/

/-- Удвоенная фактическая сумма модулей изменений логитов одного блока. -/
noncomputable def groupObservedPenalty {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G))) (g : Fin G)
    (k : Hagi.Runtime.DyadicScaleCode) : ℝ :=
  2 * ∑ v, |ceLogits X (blockParameters e w g k) v - ceLogits X w v|

/-- Учитывающий насыщение структурный счёт фактических пяти сырых весов. -/
noncomputable def groupStructuralPenalty {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G))) (g : Fin G)
    (k : Hagi.Runtime.DyadicScaleCode) : ℝ :=
  2 * featureAbsSum X *
    Real.sqrt (5 * (Hagi.Runtime.dyadicLevel k / 2) ^ 2 +
      Hagi.Runtime.satTail (Hagi.Runtime.dyadicLevel k) (blockWeights e w g))

/-- Сертифицированная локальная целевая функция: минимум двух независимо
доказанных верхних оценок, а не точное локальное изменение CE. -/
noncomputable def blockPenalty {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G))) (g : Fin G)
    (k : Hagi.Runtime.DyadicScaleCode) : ℝ :=
  min (groupObservedPenalty e X w g k) (groupStructuralPenalty e X w g k)

/-- Переиндексирует разность логитов блока в точности до пяти матричных произведений. -/
theorem ceLogits_block_sub_eq_five {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G))) (g : Fin G)
    (k : Hagi.Runtime.DyadicScaleCode) (v : V) :
    ceLogits X (blockParameters e w g k) v - ceLogits X w v =
      ∑ i, X v (e (g, i)) *
        (Hagi.Runtime.qTern (Hagi.Runtime.dyadicLevel k) (blockWeights e w g i) -
          blockWeights e w g i) := by
  classical
  rw [ceLogits_sub_eq_sum]
  calc
    (∑ j, X v j * ((blockParameters e w g k).ofLp j - w.ofLp j)) =
        ∑ p : Fin G × Fin 5, X v (e p) *
          ((blockParameters e w g k).ofLp (e p) - w.ofLp (e p)) :=
      (Equiv.sum_comp e (fun j => X v j *
        ((blockParameters e w g k).ofLp j - w.ofLp j))).symm
    _ = ∑ h, ∑ i, X v (e (h, i)) *
        ((blockParameters e w g k).ofLp (e (h, i)) - w.ofLp (e (h, i))) :=
      Fintype.sum_prod_type _
    _ = ∑ i, X v (e (g, i)) *
        ((blockParameters e w g k).ofLp (e (g, i)) - w.ofLp (e (g, i))) := by
      rw [Finset.sum_eq_single g]
      · intro h _hh hne
        apply Finset.sum_eq_zero
        intro i _hi
        rw [blockParameters_other e w g h k i hne]
        ring
      · simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _hi
      rw [blockParameters_own]
      rfl

/-- Одна фактическая ошибка координаты ограничена пятимерным
бюджетом квадратичной ошибки; насыщение ещё не идеализировано. -/
theorem abs_qTern_block_le_sqrt {G : ℕ}
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (w : EuclideanSpace ℝ (Fin (5 * G))) (g : Fin G) (s : ℝ) (i : Fin 5) :
    |Hagi.Runtime.qTern s (blockWeights e w g i) - blockWeights e w g i| ≤
      Real.sqrt (∑ j, (blockWeights e w g j -
        Hagi.Runtime.qTern s (blockWeights e w g j)) ^ 2) := by
  rw [abs_sub_comm, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum
    (fun j _hj => sq_nonneg (blockWeights e w g j -
      Hagi.Runtime.qTern s (blockWeights e w g j)))
    (Finset.mem_univ i)

/-- Пять признаков блока мажорируются полной абсолютной массой признаков. -/
theorem blockFeatureAbs_le {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (g : Fin G) (v : V) :
    (∑ i, |X v (e (g, i))|) ≤ featureAbsSum X := by
  have hrow : (∑ i, |X v (e (g, i))|) ≤ ∑ j, |X v j| := by
    rw [← Equiv.sum_comp e (fun j => |X v j|), Fintype.sum_prod_type]
    exact Finset.single_le_sum
      (fun h _hh => Finset.sum_nonneg (fun i _hi => abs_nonneg (X v (e (h, i)))))
      (Finset.mem_univ g)
  exact hrow.trans (Finset.single_le_sum
    (fun u _hu => Finset.sum_nonneg (fun j _hj => abs_nonneg (X u j)))
    (Finset.mem_univ v))

/-- Поточечная структурная ошибка до применения `ternary_split_le`. -/
theorem abs_blockLogit_le_sqrt {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G))) (g : Fin G)
    (k : Hagi.Runtime.DyadicScaleCode) (v : V) :
    |ceLogits X (blockParameters e w g k) v - ceLogits X w v| ≤
      featureAbsSum X * Real.sqrt (∑ i, (blockWeights e w g i -
        Hagi.Runtime.qTern (Hagi.Runtime.dyadicLevel k) (blockWeights e w g i)) ^ 2) := by
  rw [ceLogits_block_sub_eq_five]
  calc
    |∑ i, X v (e (g, i)) *
        (Hagi.Runtime.qTern (Hagi.Runtime.dyadicLevel k) (blockWeights e w g i) -
          blockWeights e w g i)| ≤
        ∑ i, |X v (e (g, i)) *
          (Hagi.Runtime.qTern (Hagi.Runtime.dyadicLevel k) (blockWeights e w g i) -
            blockWeights e w g i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |X v (e (g, i))| *
        |Hagi.Runtime.qTern (Hagi.Runtime.dyadicLevel k) (blockWeights e w g i) -
          blockWeights e w g i| := by
      apply Finset.sum_congr rfl
      intro i _hi
      rw [abs_mul]
    _ ≤ ∑ i, |X v (e (g, i))| *
        Real.sqrt (∑ j, (blockWeights e w g j -
          Hagi.Runtime.qTern (Hagi.Runtime.dyadicLevel k) (blockWeights e w g j)) ^ 2) := by
      apply Finset.sum_le_sum
      intro i _hi
      exact mul_le_mul_of_nonneg_left (abs_qTern_block_le_sqrt e w g _ i)
        (abs_nonneg (X v (e (g, i))))
    _ = (∑ i, |X v (e (g, i))|) *
        Real.sqrt (∑ j, (blockWeights e w g j -
          Hagi.Runtime.qTern (Hagi.Runtime.dyadicLevel k) (blockWeights e w g j)) ^ 2) := by
      rw [Finset.sum_mul]
    _ ≤ featureAbsSum X * Real.sqrt (∑ j, (blockWeights e w g j -
        Hagi.Runtime.qTern (Hagi.Runtime.dyadicLevel k) (blockWeights e w g j)) ^ 2) :=
      mul_le_mul_of_nonneg_right (blockFeatureAbs_le e X g v) (Real.sqrt_nonneg _)

/-- Оба фактических представления ошибки дают один и тот же сертифицированный структурный счёт с
множителем из пяти ячеек, используя доказанное разбиение насыщающего квантователя. -/
theorem abs_blockLogit_le_structural_half {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G))) (g : Fin G)
    (k : Hagi.Runtime.DyadicScaleCode) (v : V) :
    |ceLogits X (blockParameters e w g k) v - ceLogits X w v| ≤
      groupStructuralPenalty e X w g k / 2 := by
  have hs := Hagi.Runtime.dyadicLevel_pos k
  have hsplit := Hagi.Runtime.ternary_split_le
    (Hagi.Runtime.dyadicLevel k) hs (blockWeights e w g)
  norm_num at hsplit
  have hmass : 0 ≤ featureAbsSum X := by
    unfold featureAbsSum
    positivity
  calc
    |ceLogits X (blockParameters e w g k) v - ceLogits X w v| ≤
        featureAbsSum X * Real.sqrt (∑ i, (blockWeights e w g i -
          Hagi.Runtime.qTern (Hagi.Runtime.dyadicLevel k) (blockWeights e w g i)) ^ 2) :=
      abs_blockLogit_le_sqrt e X w g k v
    _ ≤ featureAbsSum X * Real.sqrt (5 * (Hagi.Runtime.dyadicLevel k / 2) ^ 2 +
        Hagi.Runtime.satTail (Hagi.Runtime.dyadicLevel k) (blockWeights e w g)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsplit) hmass
    _ = groupStructuralPenalty e X w g k / 2 := by
      unfold groupStructuralPenalty
      ring

/-- Наблюдаемая ветвь напрямую ограничивает каждое смещение логита. -/
theorem abs_blockLogit_le_observed_half {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G))) (g : Fin G)
    (k : Hagi.Runtime.DyadicScaleCode) (v : V) :
    |ceLogits X (blockParameters e w g k) v - ceLogits X w v| ≤
      groupObservedPenalty e X w g k / 2 := by
  have h := Finset.single_le_sum
    (fun u _hu => abs_nonneg
      (ceLogits X (blockParameters e w g k) u - ceLogits X w u))
    (Finset.mem_univ v)
  unfold groupObservedPenalty
  linarith

/-- Наблюдаемый счёт неотрицателен для произвольных вещественных данных. -/
theorem groupObservedPenalty_nonneg {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G))) (g : Fin G)
    (k : Hagi.Runtime.DyadicScaleCode) : 0 ≤ groupObservedPenalty e X w g k := by
  unfold groupObservedPenalty
  positivity

/-- Структурный счёт неотрицателен, включая насыщенные веса. -/
theorem groupStructuralPenalty_nonneg {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G))) (g : Fin G)
    (k : Hagi.Runtime.DyadicScaleCode) : 0 ≤ groupStructuralPenalty e X w g k := by
  unfold groupStructuralPenalty featureAbsSum
  positivity

/-- Взятие минимума сохраняет неотрицательность, так как обе ветви
неотрицательны; это не знаковое вычисление точной ошибки. -/
theorem blockPenalty_nonneg {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G))) (g : Fin G)
    (k : Hagi.Runtime.DyadicScaleCode) : 0 ≤ blockPenalty e X w g k :=
  le_min (groupObservedPenalty_nonneg e X w g k)
    (groupStructuralPenalty_nonneg e X w g k)

/-- Ключевая поточечная оценка для локальной сертифицированной целевой функции. -/
theorem abs_blockLogit_le_blockPenalty_half {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G))) (g : Fin G)
    (k : Hagi.Runtime.DyadicScaleCode) (v : V) :
    |ceLogits X (blockParameters e w g k) v - ceLogits X w v| ≤
      blockPenalty e X w g k / 2 := by
  rcases le_total (groupObservedPenalty e X w g k)
      (groupStructuralPenalty e X w g k) with h | h
  · rw [blockPenalty, min_eq_left h]
    exact abs_blockLogit_le_observed_half e X w g k v
  · rw [blockPenalty, min_eq_right h]
    exact abs_blockLogit_le_structural_half e X w g k v

/-- Полная оценка CE для one-hot фактического совместного обновления.  Доказательство — это
точное глобальное тождество логитов, неравенство треугольника и существующая
`ceOneHot_le_of_abs_sub_le`; локальные значения CE никогда не складываются. -/
theorem ceOneHot_joint_le_blockPenalties {G : ℕ} {V : Type} [Fintype V]
    [Nonempty V] (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ) (t : V)
    (w : EuclideanSpace ℝ (Fin (5 * G)))
    (scales : Fin G → Hagi.Runtime.DyadicScaleCode) :
    Hagi.ceOneHot t (ceLogits X (jointParameters e w scales)) ≤
      Hagi.ceOneHot t (ceLogits X w) +
        ∑ g, blockPenalty e X w g (scales g) := by
  have hpoint : ∀ v,
      |ceLogits X (jointParameters e w scales) v - ceLogits X w v| ≤
        ∑ g, blockPenalty e X w g (scales g) / 2 := by
    intro v
    rw [ceLogits_joint_sub_eq_sum_blocks]
    calc
      |∑ g, (ceLogits X (blockParameters e w g (scales g)) v - ceLogits X w v)| ≤
          ∑ g, |ceLogits X (blockParameters e w g (scales g)) v - ceLogits X w v| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ g, blockPenalty e X w g (scales g) / 2 := by
        apply Finset.sum_le_sum
        intro g _hg
        exact abs_blockLogit_le_blockPenalty_half e X w g (scales g) v
  have hce := CEQuantized.ceOneHot_le_of_abs_sub_le t
    (ceLogits X (jointParameters e w scales)) (ceLogits X w)
    (∑ g, blockPenalty e X w g (scales g) / 2) hpoint
  have htwice : 2 * (∑ g, blockPenalty e X w g (scales g) / 2) =
      ∑ g, blockPenalty e X w g (scales g) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _hg
    ring
  rw [htwice] at hce
  exact hce

/-- Независимый выбор одного точного конечного минимизатора на блок.  Универсальное
конечное множество — все 255 кодов; образец — лишь непустота. -/
noncomputable def selectedGroupScales {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G))) :
    Fin G → Hagi.Runtime.DyadicScaleCode := fun g =>
  Classical.choose
    (Finset.exists_min_image (Finset.univ : Finset Hagi.Runtime.DyadicScaleCode)
      (blockPenalty e X w g)
      ⟨Hagi.Runtime.knownSampleScale, Finset.mem_univ _⟩)

/-- Каждый выбранный код принадлежит полному семейству из 255 кодов и
достигает минимума объявленной сертифицированной целевой функции этого блока. -/
theorem selectedGroupScales_spec {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G))) (g : Fin G) :
    selectedGroupScales e X w g ∈
        (Finset.univ : Finset Hagi.Runtime.DyadicScaleCode) ∧
      ∀ k ∈ (Finset.univ : Finset Hagi.Runtime.DyadicScaleCode),
        blockPenalty e X w g (selectedGroupScales e X w g) ≤
          blockPenalty e X w g k := by
  exact Classical.choose_spec
    (Finset.exists_min_image (Finset.univ : Finset Hagi.Runtime.DyadicScaleCode)
      (blockPenalty e X w g)
      ⟨Hagi.Runtime.knownSampleScale, Finset.mem_univ _⟩)

/-- Выбранный счёт блока не больше счёта любого кандидата-блока. -/
theorem selectedGroupScales_score_le {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G))) (g : Fin G)
    (k : Hagi.Runtime.DyadicScaleCode) :
    blockPenalty e X w g (selectedGroupScales e X w g) ≤
      blockPenalty e X w g k :=
  (selectedGroupScales_spec e X w g).2 k (Finset.mem_univ k)

/-- Точная минимизация сепарабельного сертификата по всем назначениям.
Это не утверждение, что истинный CE или наилучшая совместная структурная оценка
минимизированы, и перечисление совместного семейства не выполняется. -/
theorem selectedGroupScales_total_le {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G)))
    (alternative : Fin G → Hagi.Runtime.DyadicScaleCode) :
    (∑ g, blockPenalty e X w g (selectedGroupScales e X w g)) ≤
      ∑ g, blockPenalty e X w g (alternative g) := by
  apply Finset.sum_le_sum
  intro g _hg
  exact selectedGroupScales_score_le e X w g (alternative g)

/-- Каждый независимо выбранный уровень остаётся положительным. -/
theorem selectedGroupScales_level_pos {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G))) (g : Fin G) :
    0 < Hagi.Runtime.dyadicLevel (selectedGroupScales e X w g) :=
  Hagi.Runtime.dyadicLevel_pos _

/-- Неотрицательный выбранный сепарабельный сертификат. -/
theorem selectedGroupScales_total_nonneg {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G))) :
    0 ≤ ∑ g, blockPenalty e X w g (selectedGroupScales e X w g) := by
  apply Finset.sum_nonneg
  intro g _hg
  exact blockPenalty_nonneg e X w g _

/-- Число математических совместных назначений масштабов в полном конечном
семействе.  Алгоритм выбора не перечисляет столько объектов. -/
def jointCandidateCount (G : ℕ) : ℕ := 255 ^ G

/-- Совместный счёт — мощность всех назначений кодов. -/
theorem jointCandidateCount_eq_card (G : ℕ) :
    jointCandidateCount G =
      Fintype.card (Fin G → Hagi.Runtime.DyadicScaleCode) := by
  simp [jointCandidateCount]

/-- Число вычислений локального счёта в явной модели независимого поиска:
одно на группу и код, а не утверждение о флопах, инструкциях или времени. -/
def localEvaluationCount (G : ℕ) : ℕ := G * 255

/-- Число вычислений — мощность всех пар группа/код. -/
theorem localEvaluationCount_eq_card (G : ℕ) :
    localEvaluationCount G =
      Fintype.card (Fin G × Hagi.Runtime.DyadicScaleCode) := by
  simp [localEvaluationCount]

/-- Существует ровно одно пустое совместное назначение. -/
theorem jointCandidateCount_zero : jointCandidateCount 0 = 1 := by
  norm_num [jointCandidateCount]

/-- Пустой носитель не требует вызовов локального счёта. -/
theorem localEvaluationCount_zero : localEvaluationCount 0 = 0 := by
  norm_num [localEvaluationCount]

private lemma le_twoFiftyFive_pow {G : ℕ} (hG : 0 < G) : G ≤ 255 ^ (G - 1) := by
  induction G with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      simp
    · have hi := ih (Nat.pos_of_ne_zero hn)
      have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      have hp : 255 ^ n = 255 ^ (n - 1) * 255 := by
        calc
          255 ^ n = 255 ^ (n - 1 + 1) := by congr 1; omega
          _ = 255 ^ (n - 1) * 255 := Nat.pow_succ _ _
      have hpow1 : 1 ≤ 255 ^ (n - 1) := Nat.one_le_pow _ _ (by norm_num)
      simp only [Nat.add_sub_cancel]
      omega

/-- Независимые локальные поиски используют не больше вычислений математического счёта,
чем назначений в полном совместном семействе кандидатов. -/
theorem localEvaluationCount_le_jointCandidateCount {G : ℕ} (hG : 0 < G) :
    localEvaluationCount G ≤ jointCandidateCount G := by
  unfold localEvaluationCount jointCandidateCount
  calc
    G * 255 ≤ 255 ^ (G - 1) * 255 :=
      Nat.mul_le_mul_right 255 (le_twoFiftyFive_pow hG)
    _ = 255 ^ (G - 1 + 1) := (Nat.pow_succ _ _).symm
    _ = 255 ^ G := by
      congr 1
      exact Nat.sub_add_cancel hG

private lemma succ_add_three_le_twoFiftyFive_pow (n : ℕ) : n + 3 ≤ 255 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hp : 255 ^ (n + 1) ≤ 255 ^ (n + 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- При не менее чем двух группах независимые локальные поиски используют строго меньше
вычислений математического счёта, чем полное число совместных кандидатов. -/
theorem localEvaluationCount_lt_jointCandidateCount {G : ℕ} (hG : 2 ≤ G) :
    localEvaluationCount G < jointCandidateCount G := by
  unfold localEvaluationCount jointCandidateCount
  have hn : ∃ n : ℕ, G = n + 2 := ⟨G - 2, by omega⟩
  obtain ⟨n, rfl⟩ := hn
  have hs : n + 3 ≤ 255 ^ (n + 1) := succ_add_three_le_twoFiftyFive_pow n
  calc
    (n + 2) * 255 < (n + 3) * 255 := by omega
    _ ≤ 255 ^ (n + 1) * 255 := Nat.mul_le_mul_right 255 hs
    _ = 255 ^ (n + 2) := (Nat.pow_succ _ _).symm

/-- Именованный счётчик бит для `5 * G` опорных весов, по 64
бит на каждый.  Это не модель нативного хранения или всей памяти обучения. -/
def groupReference64BitCounter (G : ℕ) : ℕ := (5 * G) * 64

/-- Одно фактическое 16-битное слово на группу в кодеке блоков фиксированной ширины. -/
def groupPayloadBits (G : ℕ) : ℕ := 16 * G

/-- Логическая полезная нагрузка блока меньше отдельно именованного
опорного счётчика 64 бита на вес для любого непустого семейства блоков. -/
theorem groupPayloadBits_lt_groupReference64BitCounter {G : ℕ} (hG : 0 < G) :
    groupPayloadBits G < groupReference64BitCounter G := by
  unfold groupPayloadBits groupReference64BitCounter
  omega

/-- Пустой носитель имеет ноль логических бит полезной нагрузки. -/
theorem groupPayloadBits_zero : groupPayloadBits 0 = 0 := by
  norm_num [groupPayloadBits]

/-- Любое допустимое полное назначение делает независимо выбранный суммарный
сертифицированный штраф допустимым благодаря доказанному общему минимуму. -/
theorem selectedGroupScales_strict_margin_of_exists {G : ℕ} {V : Type}
    [Fintype V] (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ) (θ : EuclideanSpace ℝ (Fin (5 * G)))
    (t : V)
    (h : ∃ scales : Fin G → Hagi.Runtime.DyadicScaleCode,
      (∑ g, blockPenalty e X
          (ceNextParameters X θ t (safeStepSize X θ t)) g (scales g)) <
        2 * (ceAlignment X θ t) ^ 2 / (ceStepRange X θ t) ^ 2) :
    (∑ g, blockPenalty e X
        (ceNextParameters X θ t (safeStepSize X θ t)) g
        (selectedGroupScales e X
          (ceNextParameters X θ t (safeStepSize X θ t)) g)) <
      2 * (ceAlignment X θ t) ^ 2 / (ceStepRange X θ t) ^ 2 := by
  obtain ⟨scales, hscales⟩ := h
  exact lt_of_le_of_lt
    (selectedGroupScales_total_le e X
      (ceNextParameters X θ t (safeStepSize X θ t)) scales) hscales

/-- Условный строгий спуск CE фактического выбранного совместного преемника.
Без посылки существования нет утверждения строгого спуска, и
не утверждается ни обратное, ни минимизация сырого CE. -/
theorem selectedGroupScales_strict_descent_of_exists {G : ℕ} {V : Type}
    [Fintype V] [Nonempty V] (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ) (θ : EuclideanSpace ℝ (Fin (5 * G)))
    (t : V) (hr : 0 < ceStepRange X θ t)
    (h : ∃ scales : Fin G → Hagi.Runtime.DyadicScaleCode,
      (∑ g, blockPenalty e X
          (ceNextParameters X θ t (safeStepSize X θ t)) g (scales g)) <
        2 * (ceAlignment X θ t) ^ 2 / (ceStepRange X θ t) ^ 2) :
    Hagi.ceOneHot t (ceLogits X
        (jointParameters e (ceNextParameters X θ t (safeStepSize X θ t))
          (selectedGroupScales e X
            (ceNextParameters X θ t (safeStepSize X θ t))))) <
      Hagi.ceOneHot t (ceLogits X θ) := by
  have hquant := ceOneHot_joint_le_blockPenalties e X t
    (ceNextParameters X θ t (safeStepSize X θ t))
    (selectedGroupScales e X
      (ceNextParameters X θ t (safeStepSize X θ t)))
  have hmargin := selectedGroupScales_strict_margin_of_exists e X θ t h
  have hsafe := ceOneHot_safeStep_le_residual X θ t hr
  change Hagi.ceOneHot t (ceLogits X
      (ceNextParameters X θ t (safeStepSize X θ t))) ≤ _ at hsafe
  linarith

/-- Фактический квантованный блок из пяти ячеек на заданном общем уровне. -/
noncomputable def quantizedBlock {G : ℕ}
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (w : EuclideanSpace ℝ (Fin (5 * G))) (g : Fin G)
    (k : Hagi.Runtime.DyadicScaleCode) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 (fun i =>
    Hagi.Runtime.qTern (Hagi.Runtime.dyadicLevel k) (blockWeights e w g i))

/-- Каждый выбранный масштаб упакован вместе со словом, полученным из
того же сырого блока и того же выбранного уровня, через существующий кодек. -/
noncomputable def packedBlocks {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G))) : Fin G → BitVec 16 := fun g =>
  Hagi.Runtime.dyadicBlock (selectedGroupScales e X w g) (fun i =>
    Hagi.Runtime.ternaryValueEncode
      (Hagi.Runtime.dyadicLevel (selectedGroupScales e X w g))
      (blockWeights e w g i))

/-- Каждая упакованная группа декодируется через `CEPackedStep.decodeStep` в
точности фактические выбранные квантованные параметры из пяти ячеек или в `none`
только для недопустимых внешних входов, не порождаемых этим кодировщиком. -/
theorem decodeStep_packedBlocks {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G))) (g : Fin G) :
    CEPackedStep.decodeStep (packedBlocks e X w g) =
      some (quantizedBlock e w g (selectedGroupScales e X w g)) := by
  unfold CEPackedStep.decodeStep packedBlocks quantizedBlock
  rw [Hagi.Runtime.dyadicBlockDecode_encode]
  simp only [Option.map_some]
  congr 1
  ext i
  exact Hagi.Runtime.ternaryValueDecode_encode _ _

/-- Совместимость по координатам эквивалентности: декодированное/вещественное значение блока `i`
— в точности совместное обновление в `e (g, i)`, без переассоциации масштабов
или полезной нагрузки между разными группами. -/
theorem jointParameters_selected_eq_quantizedBlock {G : ℕ} {V : Type}
    [Fintype V] (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G))) (g : Fin G) (i : Fin 5) :
    (jointParameters e w (selectedGroupScales e X w)).ofLp (e (g, i)) =
      (quantizedBlock e w g (selectedGroupScales e X w g)).ofLp i := by
  rw [jointParameters_own]
  rfl

/-- Каноническая эквивалентность «группа первой».  Произведение эквивалентностей Mathlib
приземляется в `Fin (G * 5)` и отображает `(g,i)` в `i + 5*g`; `finCongr` выполняет
лишь необходимое коммутативное приведение к основному носителю `Fin (5 * G)`. -/
def canonicalBlockEquiv (G : ℕ) : (Fin G × Fin 5) ≃ Fin (5 * G) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm G 5))

/-- На одном блоке каноническая эквивалентность — в буквальном смысле координата `i`. -/
theorem canonicalBlockEquiv_one_apply (i : Fin 5) :
    canonicalBlockEquiv 1 (0, i) = i := by
  rfl

/-- Для одного блока локальное обновление — в точности существующий квантователь
общего масштаба при канонической эквивалентности. -/
theorem blockParameters_one_eq_ternaryCEParameters
    (w : EuclideanSpace ℝ (Fin (5 * 1))) (g : Fin 1)
    (k : Hagi.Runtime.DyadicScaleCode) :
    blockParameters (canonicalBlockEquiv 1) w g k =
      CEQuantized.ternaryCEParameters (Hagi.Runtime.dyadicLevel k) w := by
  have hg : g = 0 := Subsingleton.elim _ _
  subst g
  ext j
  obtain ⟨⟨h, i⟩, rfl⟩ := (canonicalBlockEquiv 1).surjective j
  have hh : h = 0 := Subsingleton.elim _ _
  subst h
  rw [blockParameters_own, canonicalBlockEquiv_one_apply]
  rfl

/-- Известный код фиксирует фактического сырого преемника на
свидетеле одного блока. -/
theorem ceQuantWitness_blockParameters_knownSample (g : Fin 1) :
    blockParameters (canonicalBlockEquiv 1) CEPackedStep.rawSuccessor g
      Hagi.Runtime.knownSampleScale = CEPackedStep.rawSuccessor := by
  rw [blockParameters_one_eq_ternaryCEParameters,
    Hagi.Runtime.knownSampleScale_level]
  exact CEQuantized.ceQuantWitness_ternaryCEParameters

/-- Код 31 имеет нулевой объявленный локальный сертификат через свою фактическую
наблюдаемую ветвь.  Выбранный код намеренно не идентифицируется. -/
theorem ceQuantWitness_knownSample_blockPenalty (g : Fin 1) :
    blockPenalty (canonicalBlockEquiv 1) CEQuantized.ceQuantWitnessFeatures
      CEPackedStep.rawSuccessor g Hagi.Runtime.knownSampleScale = 0 := by
  have hobs : groupObservedPenalty (canonicalBlockEquiv 1)
      CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor g
      Hagi.Runtime.knownSampleScale = 0 := by
    unfold groupObservedPenalty
    rw [ceQuantWitness_blockParameters_knownSample]
    simp
  rw [blockPenalty, hobs, min_eq_left
    (groupStructuralPenalty_nonneg (canonicalBlockEquiv 1)
      CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor g
      Hagi.Runtime.knownSampleScale)]

/-- Какой бы код ни выбрал точный конечный селектор, штраф его локального свидетеля
равен нулю благодаря оценке минимума и неотрицательности. -/
theorem ceQuantWitness_selectedGroupScale_score (g : Fin 1) :
    blockPenalty (canonicalBlockEquiv 1) CEQuantized.ceQuantWitnessFeatures
      CEPackedStep.rawSuccessor g
      (selectedGroupScales (canonicalBlockEquiv 1)
        CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor g) = 0 := by
  apply le_antisymm
  · exact (selectedGroupScales_score_le (canonicalBlockEquiv 1)
      CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor g
      Hagi.Runtime.knownSampleScale).trans_eq
      (ceQuantWitness_knownSample_blockPenalty g)
  · exact blockPenalty_nonneg _ _ _ _ _

/-- Фактический совместный выбранный преемник одного блока строго уменьшает CE.
Допустимое назначение — постоянное назначение известного образца; не утверждается,
что минимизатор возвращает именно это назначение. -/
theorem ceQuantWitness_selectedGroupScales_strict_descent :
    Hagi.ceOneHot 0 (ceLogits CEQuantized.ceQuantWitnessFeatures
        (jointParameters (canonicalBlockEquiv 1) CEPackedStep.rawSuccessor
          (selectedGroupScales (canonicalBlockEquiv 1)
            CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor))) <
      Hagi.ceOneHot 0 (ceLogits CEQuantized.ceQuantWitnessFeatures 0) := by
  apply selectedGroupScales_strict_descent_of_exists (canonicalBlockEquiv 1)
    CEQuantized.ceQuantWitnessFeatures 0 0
  · rw [CEQuantized.ceQuantWitness_range]
    norm_num
  · refine ⟨fun _ => Hagi.Runtime.knownSampleScale, ?_⟩
    rw [Fin.sum_univ_one]
    change blockPenalty (canonicalBlockEquiv 1)
      CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor 0
      Hagi.Runtime.knownSampleScale < _
    rw [ceQuantWitness_knownSample_blockPenalty,
      CEQuantized.ceQuantWitness_alignment, CEQuantized.ceQuantWitness_range]
    norm_num

/-- На одном блоке полный выбранный совместный вектор параметров — в точности
квантованный блок, представленный его упакованной полезной нагрузкой. -/
theorem ceQuantWitness_joint_selected_eq_quantizedBlock (g : Fin 1) :
    jointParameters (canonicalBlockEquiv 1) CEPackedStep.rawSuccessor
        (selectedGroupScales (canonicalBlockEquiv 1)
          CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor) =
      quantizedBlock (canonicalBlockEquiv 1) CEPackedStep.rawSuccessor g
        (selectedGroupScales (canonicalBlockEquiv 1)
          CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor g) := by
  have hg : g = 0 := Subsingleton.elim _ _
  subst g
  ext j
  obtain ⟨⟨h, i⟩, rfl⟩ := (canonicalBlockEquiv 1).surjective j
  have hh : h = 0 := Subsingleton.elim _ _
  subst h
  rw [jointParameters_selected_eq_quantizedBlock, canonicalBlockEquiv_one_apply]

/-- Сам вещественный упакованный блок даёт декодированный вектор параметров одного
блока со строгим спуском CE, доказанным выше. -/
theorem ceQuantWitness_decoded_packedBlock_strict_descent :
    ∃ decoded_w : EuclideanSpace ℝ (Fin 5),
      CEPackedStep.decodeStep
          (packedBlocks (canonicalBlockEquiv 1)
            CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor 0) =
        some decoded_w ∧
      Hagi.ceOneHot 0 (ceLogits CEQuantized.ceQuantWitnessFeatures decoded_w) <
        Hagi.ceOneHot 0 (ceLogits CEQuantized.ceQuantWitnessFeatures 0) := by
  refine ⟨jointParameters (canonicalBlockEquiv 1) CEPackedStep.rawSuccessor
    (selectedGroupScales (canonicalBlockEquiv 1)
      CEQuantized.ceQuantWitnessFeatures CEPackedStep.rawSuccessor), ?_, ?_⟩
  · rw [decodeStep_packedBlocks,
      ceQuantWitness_joint_selected_eq_quantizedBlock]
  · exact ceQuantWitness_selectedGroupScales_strict_descent


/-! ## Вычислимый селектор масштабов на блок

Исполняемый аналог `selectedGroupScales`: явный argmin через
`List.foldl` по всем 255 диадическим кодам с затравкой в
`knownSampleScale` (тот же свидетель непустоты, что у канона на choose).
Честность: сравнение на ℝ классическое, поэтому определение
остаётся `noncomputable`, но АЛГОРИТМ выбора — явный конечный
сворот по конкретным данным, а не оператор выбора.  Мост к канону —
РАВЕНСТВО СТОИМОСТИ (штрафы равны, минимизирующие коды могут отличаться
при ничьих — шаблон моста по стоимости `finiteSelection`). -/

open Classical in
/-- Инвариант сворта явного argmin: свёрнутая затравка достигает
минимума `f` по затравке и всему пройденному списку. -/
theorem foldl_argmin_inv (f : Hagi.Runtime.DyadicScaleCode → ℝ)
    (l : List Hagi.Runtime.DyadicScaleCode) :
    ∀ seed : Hagi.Runtime.DyadicScaleCode,
      f (l.foldl (fun acc k => if f k < f acc then k else acc) seed) ≤ f seed ∧
        ∀ k ∈ l,
          f (l.foldl (fun acc k => if f k < f acc then k else acc) seed) ≤ f k := by
  induction l with
  | nil =>
    intro seed
    exact ⟨le_rfl, fun k hk => absurd hk (by simp)⟩
  | cons a l ih =>
    intro seed
    obtain ⟨h1, h2⟩ := ih (if f a < f seed then a else seed)
    have hstep_le_seed : f (if f a < f seed then a else seed) ≤ f seed := by
      split_ifs with h
      · exact le_of_lt h
      · exact le_rfl
    have hstep_le_a : f (if f a < f seed then a else seed) ≤ f a := by
      split_ifs with h
      · exact le_rfl
      · exact not_lt.mp h
    refine ⟨le_trans h1 hstep_le_seed, fun k hk => ?_⟩
    rcases List.mem_cons.mp hk with rfl | hk'
    · exact le_trans h1 hstep_le_a
    · exact h2 k hk'

open Classical in
/-- Исполняемый селектор масштабов на блок: явный argmin через foldl
по всем 255 диадическим кодам с затравкой в `knownSampleScale`. -/
noncomputable def selectedGroupScalesExec {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G))) (g : Fin G) :
    Hagi.Runtime.DyadicScaleCode :=
  (List.finRange 255).foldl
    (fun acc k =>
      if blockPenalty e X w g k < blockPenalty e X w g acc then k else acc)
    Hagi.Runtime.knownSampleScale

/-- Счёт блока у exec-селектора не больше, чем у любого кандидата
— та же форма, что `selectedGroupScales_score_le`. -/
theorem selectedGroupScalesExec_score_le {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G))) (g : Fin G)
    (k : Hagi.Runtime.DyadicScaleCode) :
    blockPenalty e X w g (selectedGroupScalesExec e X w g) ≤
      blockPenalty e X w g k := by
  have := (foldl_argmin_inv (blockPenalty e X w g) (List.finRange 255)
    Hagi.Runtime.knownSampleScale).2 k (List.mem_finRange (n := 255) k)
  exact this

/-- РАВЕНСТВО СТОИМОСТИ с каноном на choose (честная форма,
толерантная к ничьим: одинаковые штрафы, возможно разные минимизирующие коды —
шаблон моста по стоимости `finiteSelection`). -/
theorem selectedGroupScalesExec_cost_eq {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G))) (g : Fin G) :
    blockPenalty e X w g (selectedGroupScalesExec e X w g) =
      blockPenalty e X w g (selectedGroupScales e X w g) :=
  le_antisymm
    (selectedGroupScalesExec_score_le e X w g (selectedGroupScales e X w g))
    (selectedGroupScales_score_le e X w g (selectedGroupScalesExec e X w g))

/-- Исполняемый итог: оценка сепарабельного сертификата дословно
выполняется для exec-селектора. -/
theorem selectedGroupScalesExec_total_le {G : ℕ} {V : Type} [Fintype V]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G)) (X : Matrix V (Fin (5 * G)) ℝ)
    (w : EuclideanSpace ℝ (Fin (5 * G)))
    (alternative : Fin G → Hagi.Runtime.DyadicScaleCode) :
    (∑ g, blockPenalty e X w g (selectedGroupScalesExec e X w g)) ≤
      ∑ g, blockPenalty e X w g (alternative g) := by
  apply Finset.sum_le_sum
  intro g _hg
  exact selectedGroupScalesExec_score_le e X w g (alternative g)

end Hagi.Model.CEGroupedScale
