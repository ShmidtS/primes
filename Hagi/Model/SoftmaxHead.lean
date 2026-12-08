/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Core.Concat
import Hagi.Model.CEHeldout
import Hagi.Model.CEQuantized
import Hagi.Model.CEPadding
import Hagi.Model.BatchCEDescent
import Hagi.Model.BatchCEDescentHalfEta

/-!
# Ядро параметрического softmax head

Семейство перекрёстной энтропии (гейтированное, tanh, упакованное, сгруппированное/совместный масштаб,
паддинг, доверие на holdout, батчевый спуск) состоит из вариантов одной теории, чьи
дефинициальные оси — поточечное преобразование логитов и батчевая
агрегация.  Здесь эти оси становятся
индуктивной конфигурацией, CE-функционал определяется рекурсией по
ней, а общие классы теорем (пол, оценка Липшица) доказываются
один раз, параметрически по конфигурации.

Единственный источник истины для CE-функционала остаётся
`Hagi.ceOneHot`; конфигурация лишь репараметризует его аргумент.
Существующие утверждения о `Hagi.ceOneHot` — экземпляры при
`LogitMap.ident`.

Ось масштаб/квантователь намеренно не является конструктором здесь: она
меняет константы штрафа, а не CE-функционал, а индуктивный
тип там вынудил бы перепроверять оценки штрафа для каждого конструктора.
-/

set_option relaxedAutoImplicit false

namespace Hagi.Model.SoftmaxHead

/-! ## Axis (a): the pointwise logit transform -/

/-- Поточечное преобразование, применяемое к сырым логитам перед softmax.
`ident` — классический линейный head; `tanh` — насыщающий head
гейтированного семейства. -/
inductive LogitMap where
  | ident
  | tanh
  deriving Repr

/-- `LogitMap.apply` — рекурсия, определяющая преобразование; это
единственная точка рекурсии конфигурации. -/
noncomputable def LogitMap.apply : LogitMap → ℝ → ℝ
  | .ident, x => x
  | .tanh, x => Real.tanh x

/-! ## Axis (b): the batch aggregation -/

/-- Агрегация по примерам батчевого редуцирования: равномерные
веса или явный вектор весов. -/
inductive Reduction (ι : Type) where
  | uniform : Reduction ι
  | weighted (w : ι → ℝ) : Reduction ι

/-- `Reduction.weight` — вес одного примера по рекурсии по
редуцированию; агрегация — взвешенная сумма. -/
def Reduction.weight : Reduction ι → ι → ℝ
  | .uniform => fun _ => 1
  | .weighted w => w

/-- The full head configuration: a logit map and a reduction. -/
structure HeadConfig (ι : Type) where
  /-- Pointwise logit transform. -/
  logitMap : LogitMap
  /-- Batch aggregation. -/
  reduction : Reduction ι

/-! ## The CE functional by recursion on the configuration -/

variable {V : Type} [Fintype V] [Nonempty V] {ι : Type} [Fintype ι]

/-- Перекрёстная энтропия one-hot отображённых логитов; `Hagi.ceOneHot`
применяется к `LogitMap.apply` в композиции с сырым вектором логитов. -/
noncomputable def headCE (m : LogitMap) (t : V) (z : V → ℝ) : ℝ :=
  Hagi.ceOneHot t (fun v => m.apply (z v))

/-- Батчевый CE-функционал: взвешенная по `Reduction.weight` сумма
посемпловых `headCE`. -/
noncomputable def headLoss (cfg : HeadConfig ι) (t : ι → V)
    (z : ι → V → ℝ) : ℝ :=
  ∑ i, cfg.reduction.weight i * headCE cfg.logitMap (t i) (z i)

/-! ## The definitional bridge to the existing machinery -/

/-- При тождественном отображении логитов `headCE` — буквально `Hagi.ceOneHot`:
каждое существующее утверждение о CE — экземпляр `LogitMap.ident`. -/
theorem headCE_ident (t : V) (z : V → ℝ) :
    headCE .ident t z = Hagi.ceOneHot t z := rfl

/-! ## P-FLOOR: the parametric floor -/

/-- Неотрицательность параметрического CE для каждого отображения логитов.  Это
конфигурационно-общая форма утверждений о поле семейств holdout
и штрафа. -/
theorem headCE_nonneg (m : LogitMap) (t : V) (z : V → ℝ) :
    0 ≤ headCE m t z :=
  Hagi.Model.CEHeldout.ceOneHot_nonneg t _

/-! ## P-LIPSCHITZ: the parametric two-Lipschitz estimate -/

/-- Равномерная оценка изменения отображённых логитов ограничивает
параметрический CE удвоенной этой оценкой для каждого отображения логитов.  Экземпляр
`LogitMap.ident` — это
`Hagi.Model.CEQuantized.ceOneHot_le_of_abs_sub_le`, который используется,
а не переформулируется. -/
theorem headCE_le_of_abs_sub_le (m : LogitMap) (t : V) (y z : V → ℝ)
    (r : ℝ) (h : ∀ v, |m.apply (y v) - m.apply (z v)| ≤ r) :
    headCE m t y ≤ headCE m t z + 2 * r :=
  Hagi.Model.CEQuantized.ceOneHot_le_of_abs_sub_le t _ _ r h

/-! ## Bridge demo: a variant as a one-line instantiation -/

/-- Вариант tanh оценки 2-Липшица в одну строку из
параметрической формы. -/
theorem headCE_tanh_le_of_abs_tanh_sub_le (t : V) (y z : V → ℝ)
    (r : ℝ) (h : ∀ v, |Real.tanh (y v) - Real.tanh (z v)| ≤ r) :
    headCE .tanh t y ≤ headCE .tanh t z + 2 * r :=
  headCE_le_of_abs_sub_le _ t y z r h

/-- Для отображения tanh гипотеза оценки Липшица всегда
выполнена при `r = 2`, так как `|tanh| < 1`. -/
theorem headCE_tanh_le_add_four (t : V) (y z : V → ℝ) :
    headCE .tanh t y ≤ headCE .tanh t z + 4 := by
  have h2 : headCE .tanh t y ≤ headCE .tanh t z + 2 * 2 := by
    refine headCE_le_of_abs_sub_le _ t y z 2 ?_
    intro v
    simp only [LogitMap.apply]
    have h1 : |Real.tanh (y v)| < 1 := Real.abs_tanh_lt_one _
    have h2' : |Real.tanh (z v)| < 1 := Real.abs_tanh_lt_one _
    have h3 : |Real.tanh (y v) - Real.tanh (z v)| ≤
        |Real.tanh (y v)| + |Real.tanh (z v)| := abs_sub _ _
    linarith
  linarith

/-! ## The reduction-agnostic floor -/

/-- Пол батча: неотрицательные веса дают неотрицательный
`headLoss` для каждого отображения логитов и каждого редуцирования. -/
theorem headLoss_nonneg_of_nonneg_weight
    (cfg : HeadConfig ι) (t : ι → V) (z : ι → V → ℝ)
    (hw : ∀ i, 0 ≤ cfg.reduction.weight i) :
    0 ≤ headLoss cfg t z := by
  refine Finset.sum_nonneg ?_
  intro i _hi
  exact mul_nonneg (hw i) (headCE_nonneg _ _ _)

/-- Равномерное редуцирование несёт неотрицательные веса, поэтому батчевый
пол выполняется для него безусловно. -/
theorem headLoss_nonneg_uniform (m : LogitMap) (t : ι → V)
    (z : ι → V → ℝ) :
    0 ≤ headLoss ⟨m, .uniform⟩ t z := by
  refine headLoss_nonneg_of_nonneg_weight _ t z ?_
  intro i
  simp [Reduction.weight]

/-!
## Параметрическая оценка размаха и мосты ident

Класс оценок размаха и мосты `LogitMap.ident` для утверждений о поле,
Липшице и паддинге из `CEHeldout`, `CEQuantized` и
`CEPadding`, каждое выведено из параметрического ядра выше.  Мосты
несут те же константы заключения с `headCE .ident` вместо
`Hagi.ceOneHot` (дефинициально равны по `headCE_ident`).
-/

/-- P-RANGE-BOUND, параметрически по отображению логитов: равномерная оценка
отображённых логитов ограничивает параметрический CE удвоенной этой оценкой плюс
логарифм мощности для каждого `LogitMap`.  Доказано одним применением
утверждения `CEHeldout` к отображённому вектору логитов. -/
theorem headCE_le_two_add_log_card (m : LogitMap) (t : V) (z : V → ℝ)
    (r : ℝ) (h : ∀ v, |m.apply (z v)| ≤ r) :
    headCE m t z ≤ 2 * r + Real.log (Fintype.card V : ℝ) :=
  Hagi.Model.CEHeldout.ceOneHot_le_two_add_log_card t _ r h

/-- Параметрический экземпляр (ядро): насыщающий `tanh` head всегда
удовлетворяет гипотезе оценки размаха при `r = 1`, так как
`|tanh| < 1`. -/
theorem headCE_tanh_le_two_add_log_card (t : V) (z : V → ℝ) :
    headCE .tanh t z ≤ 2 * 1 + Real.log (Fintype.card V : ℝ) := by
  refine headCE_le_two_add_log_card _ t z 1 ?_
  intro v
  exact le_of_lt (Real.abs_tanh_lt_one _)

/-- Параметрический экземпляр (ядро) P-FLOOR при `LogitMap.ident`:
мостовая форма `CEHeldout.ceOneHot_nonneg` с той же
константой заключения `0`, выведенная из `headCE_nonneg`. -/
theorem ceOneHot_nonneg_param (t : V) (z : V → ℝ) :
    0 ≤ headCE .ident t z :=
  headCE_nonneg .ident t z

/-- Параметрический экземпляр (ядро) P-LIPSCHITZ при
`LogitMap.ident`: мостовая форма
`CEQuantized.ceOneHot_le_of_abs_sub_le` с той же константой
заключения `2 * r` и тем же шаблоном гипотезы, выведенная из
`headCE_le_of_abs_sub_le`. -/
theorem ceOneHot_le_of_abs_sub_le_param (t : V) (z y : V → ℝ) (r : ℝ)
    (h : ∀ v, |z v - y v| ≤ r) :
    headCE .ident t z ≤ headCE .ident t y + 2 * r :=
  headCE_le_of_abs_sub_le .ident t z y r h

/-- Параметрический экземпляр (ядро) P-RANGE-BOUND при
`LogitMap.ident`: мостовая форма
`CEHeldout.ceOneHot_le_two_add_log_card` с той же константой
заключения `2 * r + log card`, выведенная из `headCE_le_two_add_log_card`.
-/
theorem ceOneHot_le_two_add_log_card_param (t : V) (z : V → ℝ) (r : ℝ)
    (hz : ∀ v, |z v| ≤ r) :
    headCE .ident t z ≤ 2 * r + Real.log (Fintype.card V : ℝ) :=
  headCE_le_two_add_log_card .ident t z r hz

/-- Параметрический экземпляр (ядро) P-LIPSCHITZ при радиусе ноль:
мостовая форма `CEPadding.ceOneHot_padVector`, равенство
перекрёстной энтропии до и после нулевого паддинга, выведенная из двух
применений `headCE_le_of_abs_sub_le` при `r = 0` (специфичное для паддинга
содержание поставляет `CEPadding.ceLogits_padVector_fun`).
-/
theorem ceOneHot_padVector_param {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d)) (t : V) :
    headCE .ident t (Hagi.Model.ceLogits X w) =
      headCE .ident t (Hagi.Model.ceLogits
        (CEPadding.padFeatures X) (CEPadding.padVector w)) := by
  have hfun : Hagi.Model.ceLogits X w =
      Hagi.Model.ceLogits (CEPadding.padFeatures X)
        (CEPadding.padVector w) :=
    CEPadding.ceLogits_padVector_fun X w
  have hrw : ∀ v, |Hagi.Model.ceLogits X w v -
      Hagi.Model.ceLogits (CEPadding.padFeatures X)
        (CEPadding.padVector w) v| ≤ 0 := by
    intro v
    rw [hfun]
    simp
  have h1 : headCE .ident t (Hagi.Model.ceLogits X w) ≤
      headCE .ident t (Hagi.Model.ceLogits
        (CEPadding.padFeatures X) (CEPadding.padVector w)) + 2 * 0 :=
    headCE_le_of_abs_sub_le .ident t _ _ 0 hrw
  have h2 : headCE .ident t (Hagi.Model.ceLogits
        (CEPadding.padFeatures X) (CEPadding.padVector w)) ≤
      headCE .ident t (Hagi.Model.ceLogits X w) + 2 * 0 :=
    headCE_le_of_abs_sub_le .ident t _ _ 0
      (fun v => by rw [abs_sub_comm]; exact hrw v)
  simp only [mul_zero, add_zero] at h1 h2
  exact le_antisymm h1 h2

/-!
## Ядро теоремы батчевой агрегации и мосты ident

Одна параметрическая ядровая теорема о батче (композиция `Finset.sum`, которую
семейство батчевого спуска повторяет инлайн), дефинициальный мост от
`BatchCEDescent.batchLoss` к `headLoss` при редуцировании с обратной мощностью,
следствие P-FLOOR для батча, мост теоремы о сумме запасов батча
и мосты оценки размаха для декодированного кодбука.  Мосты
несут те же константы заключения, что оригиналы.
-/

/-- P-AGGREGATE (параметрическое ядро батча): неотрицательные
веса поднимают посемпловую оценку CE до loss батча.  Это композиция
`Finset.sum_le_sum`, которую семейство батчевого спуска повторяет
инлайн в каждом файле; параметрическая форма формулирует её один раз для каждого
отображения логитов и каждого редуцирования. -/
theorem headLoss_le_of_forall_headCE_le
    (cfg : HeadConfig ι) (t : ι → V) (z z' : ι → V → ℝ) (F : ι → ℝ)
    (hw : ∀ i, 0 ≤ cfg.reduction.weight i)
    (h : ∀ i, headCE cfg.logitMap (t i) (z i) ≤
      headCE cfg.logitMap (t i) (z' i) + F i) :
    headLoss cfg t z ≤ headLoss cfg t z' +
      ∑ i, cfg.reduction.weight i * F i := by
  unfold headLoss
  have hsum : ∑ i, cfg.reduction.weight i *
      headCE cfg.logitMap (t i) (z i) ≤
      ∑ i, (cfg.reduction.weight i *
        headCE cfg.logitMap (t i) (z' i) +
        cfg.reduction.weight i * F i) :=
    Finset.sum_le_sum (fun i _hi => by
      have hb := mul_le_mul_of_nonneg_left (h i) (hw i)
      linarith)
  rw [Finset.sum_add_distrib] at hsum
  exact hsum

/-- Дефинициальный мост: `batchLoss` семейства батча ЕСТЬ
параметрический `headLoss` при `LogitMap.ident` с редуцированием,
взвешенным обратной мощностью.  Безусловно, включая пустой батч (обе
стороны там равны `0`). -/
theorem batchLoss_param {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) :
    headLoss ⟨.ident, .weighted fun _ => (B : ℝ)⁻¹⟩ y
        (fun b => Hagi.Model.ceLogits (X b) θ) =
      Hagi.Model.BatchCEDescent.batchLoss X θ y := by
  unfold headLoss Hagi.Model.BatchCEDescent.batchLoss
    Hagi.Probability.FiniteFamilyConfidence.empiricalMean headCE
    Reduction.weight
  rw [div_eq_inv_mul, ← Finset.mul_sum]
  rfl

/-- P-FLOOR на уровне батча (следствие с новой константой, оригинал
не переформулируется): loss семейства батча неотрицателен —
параметрический батчевый пол.
-/
theorem batchLoss_nonneg_param {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) :
    0 ≤ Hagi.Model.BatchCEDescent.batchLoss X θ y := by
  rw [← batchLoss_param X θ y]
  refine headLoss_nonneg_of_nonneg_weight
    ⟨.ident, .weighted fun _ => (B : ℝ)⁻¹⟩ y _ ?_
  intro i
  exact inv_nonneg.mpr (Nat.cast_nonneg B)

/-- Шаблон спуска P-AGGREGATE, один раз: любая следующая точка
параметров, чей посемпловый CE ограничен `ceOneHot (y b) θ - m b`,
имеет loss батча, ограниченный `batchLoss θ - (∑ m)/B`.  Три
моста `*_le_*_sum_param` ниже — однострочные экземпляры. -/
theorem batchLoss_next_le_of_forall_ceOneHot_le {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ)
    (θ θ' : EuclideanSpace ℝ (Fin d)) (y : Fin B → V)
    (m : Fin B → ℝ)
    (h : ∀ b, Hagi.ceOneHot (y b) (Hagi.Model.ceLogits (X b) θ') ≤
      Hagi.ceOneHot (y b) (Hagi.Model.ceLogits (X b) θ) - m b) :
    Hagi.Model.BatchCEDescent.batchLoss X θ' y ≤
      Hagi.Model.BatchCEDescent.batchLoss X θ y -
        (∑ b, m b) / (B : ℝ) := by
  have hcore :=
    headLoss_le_of_forall_headCE_le
      (⟨.ident, .weighted fun _ => (B : ℝ)⁻¹⟩ : HeadConfig (Fin B)) y
      (fun b => Hagi.Model.ceLogits (X b) θ')
      (fun b => Hagi.Model.ceLogits (X b) θ)
      (fun b => -m b)
      (fun i => inv_nonneg.mpr (Nat.cast_nonneg B))
      (fun b => h b)
  rw [batchLoss_param X θ' y,
    batchLoss_param X θ y] at hcore
  have hsum : ∑ i : Fin B, (B : ℝ)⁻¹ * (-m i) =
      -((∑ b, m b) / (B : ℝ)) := by
    rw [← Finset.mul_sum, Finset.sum_neg_distrib, ← neg_div,
      div_eq_inv_mul]
  simp only [Reduction.weight] at hcore
  rw [hsum] at hcore
  rw [sub_eq_add_neg]
  exact hcore

/-- Параметрический экземпляр P-AGGREGATE на оценке запаса
семейства батча: мостовая форма
`BatchCEDescent.batchLoss_batchDirectionNextParameters_le_margin_sum`
с теми же константами заключения (`- (∑ margin) / ↑B`);
посемпловая гипотеза — теорема о запасе из `BatchCEDescent`. -/
theorem batchLoss_batchDirectionNextParameters_le_margin_sum_param
    {B d : ℕ} (X : Fin B → Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (y : Fin B → V)
    (D : EuclideanSpace ℝ (Fin d)) :
    Hagi.Model.BatchCEDescent.batchLoss X
        (Hagi.Model.BatchCEDescent.batchDirectionNextParameters X θ y D) y ≤
      Hagi.Model.BatchCEDescent.batchLoss X θ y -
        (∑ b, Hagi.Model.BatchCEDescent.batchDirectionMargin X θ y D b) /
          (B : ℝ) :=
  batchLoss_next_le_of_forall_ceOneHot_le X θ _ y
    (fun b => Hagi.Model.BatchCEDescent.batchDirectionMargin X θ y D b)
    (fun b =>
      Hagi.Model.BatchCEDescent.ceOneHot_batchDirectionNextParameters_le_margin X θ y D b)

/-- Параметрический экземпляр P-RANGE-BOUND по логитам
декодированного кодбука: мостовая форма
`CEHeldout.ceOneHot_decodeJoint_le_log_card_add` с теми же
константами заключения (`log card + 4 * featureAbsSum`);
гипотеза оценки размаха — замороженная `abs_ceLogits_decodeJoint_le`
на радиусе `2 * featureAbsSum`.
-/
theorem ceOneHot_decodeJoint_le_log_card_add_param {G : ℕ}
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ) (t : V)
    (c : Hagi.Model.CEHeldout.JointCode G) :
    headCE .ident t
        (Hagi.Model.ceLogits X (Hagi.Model.CEHeldout.decodeJoint e c)) ≤
      Real.log (Fintype.card V : ℝ) +
        4 * Hagi.Model.CEGroupedScale.featureAbsSum X := by
  have h := headCE_le_two_add_log_card .ident t
      (fun v => Hagi.Model.ceLogits X (Hagi.Model.CEHeldout.decodeJoint e c) v)
      (2 * Hagi.Model.CEGroupedScale.featureAbsSum X)
      (fun v => Hagi.Model.CEHeldout.abs_ceLogits_decodeJoint_le e X c v)
  refine le_trans h ?_
  linarith

/-- Параметрический экземпляр: следствие ceBound, мостовая форма
`CEHeldout.ceOneHot_decodeJoint_le_ceBound` с той же
константой заключения `ceBound X`, выведенная из моста оценки размаха
выше плюс неотрицательность массы признаков. -/
theorem ceOneHot_decodeJoint_le_ceBound_param {G : ℕ}
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix V (Fin (5 * G)) ℝ) (t : V)
    (c : Hagi.Model.CEHeldout.JointCode G) :
    headCE .ident t
        (Hagi.Model.ceLogits X (Hagi.Model.CEHeldout.decodeJoint e c)) ≤
      Hagi.Model.CEHeldout.ceBound X := by
  have h := ceOneHot_decodeJoint_le_log_card_add_param e X t c
  have hmass := Hagi.Model.CEHeldout.featureAbsSum_nonneg X
  unfold Hagi.Model.CEHeldout.ceBound at *
  linarith

/-!
## Мост одношемплового спуска

Одношаговый сертификат спуска `CEDescent.ceOneHot_next_le` целиком живёт на
поточечном CE-функционале, поэтому он дефинициально мостится к `headCE` при `LogitMap.ident`
(константы дословно), а ось батча тривиально компонуется
через ядро P-AGGREGATE при `Reduction.uniform`
по одноэлементному батчу.  `ce_first_order_eq` — машинерия
уровня доказательства, потребляемая внутри него.
-/

/-- Параметрический экземпляр P-DESCENT на одношемпловом
сертификате: мостовая форма `CEDescent.ceOneHot_next_le` с теми же
константами заключения (`- eta * ceAlignment +
(eta * ceStepRange) ^ 2 / 8`). -/
theorem ceOneHot_next_le_param {V : Type} [Fintype V] [Nonempty V]
    {d : ℕ} (X : Matrix V (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (t : V) {eta : ℝ} (heta : 0 ≤ eta) :
    headCE .ident t (Hagi.Model.ceNextLogits X θ t eta) ≤
      headCE .ident t (Hagi.Model.ceLogits X θ) -
        eta * Hagi.Model.ceAlignment X θ t
        + (eta * Hagi.Model.ceStepRange X θ t) ^ 2 / 8 :=
  Hagi.Model.ceOneHot_next_le X θ t heta

/-- Параметрический экземпляр: одношемпловый спуск, скомпонованный
через ядро батчевой агрегации при `Reduction.uniform` +
`LogitMap.ident` по одноэлементному батчу, заключение в свёрнутой
форме констант. -/
theorem headLoss_uniform_next_le_param {V : Type} [Fintype V]
    [Nonempty V] {d : ℕ} (X : Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (t : V) {eta : ℝ} (heta : 0 ≤ eta) :
    headLoss (⟨.ident, .uniform⟩ : HeadConfig (Fin 1)) (fun _ => t)
        (fun _ => Hagi.Model.ceNextLogits X θ t eta) ≤
      headLoss (⟨.ident, .uniform⟩ : HeadConfig (Fin 1)) (fun _ => t)
        (fun _ => Hagi.Model.ceLogits X θ) -
        eta * Hagi.Model.ceAlignment X θ t
        + (eta * Hagi.Model.ceStepRange X θ t) ^ 2 / 8 := by
  have h := headLoss_le_of_forall_headCE_le
    (⟨.ident, .uniform⟩ : HeadConfig (Fin 1)) (fun _ => t)
    (fun _ => Hagi.Model.ceNextLogits X θ t eta)
    (fun _ => Hagi.Model.ceLogits X θ)
    (fun _ => -eta * Hagi.Model.ceAlignment X θ t
      + (eta * Hagi.Model.ceStepRange X θ t) ^ 2 / 8)
    (fun i => by simp [Reduction.weight])
    (fun i => by
      show headCE LogitMap.ident t (Hagi.Model.ceNextLogits X θ t eta) ≤
        headCE LogitMap.ident t (Hagi.Model.ceLogits X θ) +
        (-eta * Hagi.Model.ceAlignment X θ t
          + (eta * Hagi.Model.ceStepRange X θ t) ^ 2 / 8)
      linarith [ceOneHot_next_le_param X θ t heta])
  simp only [headLoss, Reduction.weight, Fin.sum_univ_one, one_mul]
    at h ⊢
  linarith

/-!
## Оставшаяся пара P-DESCENT с суммой запасов и мосты-обёртки
contracts

Эта-адаптивные теоремы о сумме запасов полуокна из
`BatchCEDescentHalfEta`, переброшенные через ядро P-AGGREGATE
(параметрический шаблон спуска ЕСТЬ теорема агрегации).  Мосты-обёртки
contracts (обёртки P-FLOOR из
`Hagi.Contracts.BatchCEBudgetGuard`) живут в том файле Contracts.  Утверждения
спуска с агрегацией мажоризатора
(`batchLoss_alongNext_le_batchMajorizer` и т.п.) не параметрические:
их правая часть — агрегат зазора Дженсена, а не композиция `∑ w * F`.
-/

/-- Параметрический экземпляр P-DESCENT на эта-адаптивном
полуокне: мостовая форма `BatchCEDescentHalfEta.
batchLoss_batchDirectionHalfNextParameters_le_quadraticMargin_sum` с
теми же константами заключения (`- (∑ quadraticMargin (halfEta)) /
↑B`, применение eta дословно); посемпловая гипотеза —
теорема о квадратичном запасе из `BatchCEDescentHalfEta`. -/
theorem batchLoss_batchDirectionHalfNextParameters_le_quadraticMargin_sum_param
    {B d : ℕ} (X : Fin B → Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (y : Fin B → V)
    (D : EuclideanSpace ℝ (Fin d)) :
    Hagi.Model.BatchCEDescent.batchLoss X
        (Hagi.Model.BatchCEDescent.batchDirectionHalfNextParameters X θ y D) y ≤
      Hagi.Model.BatchCEDescent.batchLoss X θ y -
        (∑ b, Hagi.Model.BatchCEDescent.batchDirectionQuadraticMargin X θ y D
          (Hagi.Model.BatchCEDescent.batchDirectionHalfEta X θ y D) b) /
          (B : ℝ) :=
  batchLoss_next_le_of_forall_ceOneHot_le X θ _ y
    (fun b => Hagi.Model.BatchCEDescent.batchDirectionQuadraticMargin X θ y D
      (Hagi.Model.BatchCEDescent.batchDirectionHalfEta X θ y D) b)
    (fun b =>
      Hagi.Model.BatchCEDescent.ceOneHot_batchDirectionHalfNextParameters_le_quadraticMargin
          X θ y D b)

/-- Параметрический экземпляр P-DESCENT на эта-адаптивном
полуокне: мостовая форма `BatchCEDescentHalfEta.
batchLoss_batchDirectionHalfNextParameters_le_margin_sum` с
теми же константами заключения (`- (∑ batchDirectionMargin) / ↑B`);
посемпловая гипотеза — замороженная посемпловая теорема о запасе,
используемая, а не переформулируемая. -/
theorem batchLoss_batchDirectionHalfNextParameters_le_margin_sum_param
    {B d : ℕ} (X : Fin B → Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (y : Fin B → V)
    (D : EuclideanSpace ℝ (Fin d)) :
    Hagi.Model.BatchCEDescent.batchLoss X
        (Hagi.Model.BatchCEDescent.batchDirectionHalfNextParameters X θ y D) y ≤
      Hagi.Model.BatchCEDescent.batchLoss X θ y -
        (∑ b, Hagi.Model.BatchCEDescent.batchDirectionMargin X θ y D b) /
          (B : ℝ) :=
  batchLoss_next_le_of_forall_ceOneHot_le X θ _ y
    (fun b => Hagi.Model.BatchCEDescent.batchDirectionMargin X θ y D b)
    (fun b =>
      Hagi.Model.BatchCEDescent.ceOneHot_batchDirectionHalfNextParameters_le_margin
          X θ y D b)
