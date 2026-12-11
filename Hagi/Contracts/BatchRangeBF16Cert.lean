/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Model.BatchCEDescent
import Hagi.Model.CEQuantized
import Hagi.Cert.Adapters
import Hagi.Contracts.BatchCEBudgetGuard
import Hagi.Runtime.BF16Delta
import Hagi.Model.BatchCEDescentLogitRange

/-!
# Спуск с безопасным по диапазону шагом батча под guard BF16 и переход сертификата

Этот файл подключает безопасный по диапазону шаг для батча к каноническому
ядром переходов `Hagi.Cert` под guard от ошибки представления BF16.

Сертифицированный спуск — точное выражение
`2 * batchAlignment^2 / batchLogitRangeSquare` из
`Hagi.Model.BatchCEDescent.batchLoss_logitSafeStep_le_residual`. Если
обновление логитов проходит через представление BF16 с равномерной
ошибкой на логит не более `eps` (посылка, даваемая вызывающим — никакое
универсальное утверждение об округлении bf16 не делается) и строгий гейт
`4 * eps < certified drop` выполнен, то реальное следующее состояние bf16
строго уменьшает истинную кросс-энтропию батча (среднее арифметическое) на
`Δ = drop - 2 * eps > 0` (штраф за возмущение среднего — `2 * eps`
по 2-липшицевой оценке CE с one-hot:
`Hagi.Model.CEQuantized.ceOneHot_le_of_abs_sub_le`; гейт сохраняет
двукратный запас безопасности). Режим eps = 0 отвечает точному
считыванию логитов, сертифицированному на уровне кода модулем
`Hagi.Runtime.BF16Delta.exists_sameBinade_difference` (разности
одинаковых положительных нормальных бинад представимы точно); код-носитель
рациональный `decode`, а логиты вещественные, поэтому теорема для eps = 0
берёт посылку точного равенства логитов, а не приведение типа.

Конкретное инстанцирование `batchCEMetrics` помещает истинный loss батча на
евклидов носитель параметров с постоянными остатками бюджета/риска
(`riskRem = riskTotalLimit - protectedRisk` даётся вызывающим, так как
носитель GrowthState живёт в карантине `Hagi.Research.Legacy`), а два
конструктора `TransitionStep` реализуют срез двухстадийного гейта приёма:
прогресс, когда гейт активен и `0 ≤ riskRem - opRisk`, удержание через
`HoldStep.id` иначе. Это формальные одношаговые сертификаты, не код рантайма.
These are formal one-step certificates, not runtime code.
-/

set_option relaxedAutoImplicit false

open scoped Matrix

namespace Hagi.Contracts.BatchRangeBF16Cert

open Hagi.Model
open Hagi.Model.BatchCEDescent

/-! ## Спуск под защитой BF16 -/

/-- Равномерная оценка возмущения логитов: если каждый логит `θ'`
находится в `eps` от соответствующего логита `θ`, истинный loss батча
(среднее арифметическое) меняется не более чем на `2 * eps` (2-липшицевая
кросс-энтропия с one-hot на пример). -/
theorem batchLoss_le_of_logitPerturbation {V : Type} [Fintype V] [Nonempty V]
    {B d : ℕ} (X : Fin B → Matrix V (Fin d) ℝ)
    (θ θ' : EuclideanSpace ℝ (Fin d)) (y : Fin B → V) {eps : ℝ}
    (heps : 0 ≤ eps)
    (h : ∀ b v, |ceLogits (X b) θ' v - ceLogits (X b) θ v| ≤ eps) :
    batchLoss X θ' y ≤ batchLoss X θ y + 2 * eps := by
  have hsum : (∑ b, Hagi.ceOneHot (y b) (ceLogits (X b) θ')) ≤
      ∑ b, (Hagi.ceOneHot (y b) (ceLogits (X b) θ) + 2 * eps) :=
    Finset.sum_le_sum fun b _hb =>
      Hagi.Model.CEQuantized.ceOneHot_le_of_abs_sub_le (y b)
        (ceLogits (X b) θ') (ceLogits (X b) θ) eps (h b)
  by_cases hB : B = 0
  · subst hB
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    simp [batchLoss, Hagi.Probability.FiniteFamilyConfidence.empiricalMean]
    linarith
  · have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB)
    unfold batchLoss Hagi.Probability.FiniteFamilyConfidence.empiricalMean
    have hsplit : (∑ b, (Hagi.ceOneHot (y b) (ceLogits (X b) θ) + 2 * eps)) =
        (∑ b, Hagi.ceOneHot (y b) (ceLogits (X b) θ)) + (B : ℝ) * (2 * eps) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hsplit] at hsum
    show (∑ b, Hagi.ceOneHot (y b) (ceLogits (X b) θ')) / (B : ℝ)
        ≤ (∑ b, Hagi.ceOneHot (y b) (ceLogits (X b) θ)) / (B : ℝ) + 2 * eps
    have hkey : ((∑ b, Hagi.ceOneHot (y b) (ceLogits (X b) θ')) : ℝ) / (B : ℝ)
        ≤ ((∑ b, Hagi.ceOneHot (y b) (ceLogits (X b) θ)) + (B : ℝ) * (2 * eps))
            / (B : ℝ) :=
      div_le_div_of_nonneg_right hsum (Nat.cast_nonneg B)
    have h2 : ((∑ b, Hagi.ceOneHot (y b) (ceLogits (X b) θ)) : ℝ) / (B : ℝ)
        + 2 * eps = ((∑ b, Hagi.ceOneHot (y b) (ceLogits (X b) θ))
          + (B : ℝ) * (2 * eps)) / (B : ℝ) := by
      rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hBpos)]
    rw [h2]
    exact hkey

/-- Рабочая лошадка: сертифицированный спуск безопасного по диапазону шага
`2 * batchAlignment^2 / batchLogitRangeSquare` переживает равномерную
ошибку представления BF16 на логит `eps`, когда строгий гейт
`4 * eps < certified drop` выполнен; сохранённый запас —
`drop - 2 * eps`. -/
theorem bf16_guarded_ceRange_descent_le {V : Type} [Fintype V] [Nonempty V]
    {B d : ℕ} (X : Fin B → Matrix V (Fin d) ℝ)
    (θ θbf : EuclideanSpace ℝ (Fin d)) (y : Fin B → V) {eps : ℝ}
    (heps : 0 ≤ eps)
    (hbf : ∀ b v, |ceLogits (X b) θbf v
      - ceLogits (X b) (batchLogitNextParameters X θ y) v| ≤ eps)
    (hR : 0 < batchLogitRangeSquare X θ y)
    (hgate : 4 * eps <
      2 * (batchAlignment X θ y) ^ 2 / batchLogitRangeSquare X θ y) :
    batchLoss X θbf y ≤ batchLoss X θ y
      - (2 * (batchAlignment X θ y) ^ 2 / batchLogitRangeSquare X θ y
          - 2 * eps) := by
  have hres := batchLoss_logitSafeStep_le_residual X θ y hR
  have hpert := batchLoss_le_of_logitPerturbation X
    (batchLogitNextParameters X θ y) θbf y heps hbf
  linarith

/-- ГЛАВНОЕ: при защите от ошибки BF16 на логит и строгом гейте
`4 * eps < 2 * batchAlignment^2 / batchLogitRangeSquare` реальное
следующее состояние bf16 строго уменьшает истинную кросс-энтропию батча
(среднее арифметическое) на некоторый положительный сертифицированный `Δ`. -/
theorem bf16_guarded_ceRange_descent {V : Type} [Fintype V] [Nonempty V]
    {B d : ℕ} (X : Fin B → Matrix V (Fin d) ℝ)
    (θ θbf : EuclideanSpace ℝ (Fin d)) (y : Fin B → V) {eps : ℝ}
    (heps : 0 ≤ eps)
    (hbf : ∀ b v, |ceLogits (X b) θbf v
      - ceLogits (X b) (batchLogitNextParameters X θ y) v| ≤ eps)
    (hR : 0 < batchLogitRangeSquare X θ y)
    (hgate : 4 * eps <
      2 * (batchAlignment X θ y) ^ 2 / batchLogitRangeSquare X θ y) :
    ∃ Δ : ℝ, 0 < Δ ∧ batchLoss X θbf y ≤ batchLoss X θ y - Δ := by
  refine ⟨2 * (batchAlignment X θ y) ^ 2 / batchLogitRangeSquare X θ y
    - 2 * eps, ?_, ?_⟩
  · linarith
  · exact bf16_guarded_ceRange_descent_le X θ θbf y heps hbf hR hgate

/-- Режим eps = 0: когда считывание bf16 точно воспроизводит идеальные
логиты безопасного по диапазону шага (случай точной разности,
сертифицированный на уровне кода модулем
`Hagi.Runtime.BF16Delta.exists_sameBinade_difference`), сохраняется весь
сертифицированный спуск. -/
theorem bf16_exact_binade_ceRange_descent {V : Type} [Fintype V] [Nonempty V]
    {B d : ℕ} (X : Fin B → Matrix V (Fin d) ℝ)
    (θ θbf : EuclideanSpace ℝ (Fin d)) (y : Fin B → V)
    (hbf : ∀ b v, ceLogits (X b) θbf v
      = ceLogits (X b) (batchLogitNextParameters X θ y) v)
    (hR : 0 < batchLogitRangeSquare X θ y) :
    ∃ Δ : ℝ, 0 < Δ ∧ batchLoss X θbf y ≤ batchLoss X θ y - Δ := by
  refine bf16_guarded_ceRange_descent X θ θbf y (le_refl 0)
    (fun b v => by simp [hbf b v]) hR ?_
  have hA := batchAlignment_pos_of_logitRangeSquare_pos X θ y hR
  norm_num
  exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos hA)) hR

/-! ## Инстанцирование Cert/Core TransitionStep для настройки batch-CE -/

open Hagi.Cert.Adapters

/-- Конкретные метрики системы для настройки batch-CE на евклидовом
носителе параметров: целевой функционал — истинный loss батча (среднее
арифметическое); риск и бюджет — конкретные остатки (вызывающий даёт
`riskRem = riskTotalLimit - protectedRisk`, так как носитель GrowthState
живёт в карантине `Hagi.Research.Legacy`); тег задачи — `Unit`. -/
noncomputable def batchCEMetrics {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (y : Fin B → V)
    (riskRem budgetRem : ℝ) :
    Hagi.Cert.SystemMetrics (EuclideanSpace ℝ (Fin d)) Unit where
  objective := fun θ => batchLoss X θ y
  risk := fun _ => riskRem
  budget := fun _ => budgetRem
  task := fun _ => ()

/-- Закон проекции: отсчёт конкретного функционала — истинный loss
батча. Две стороны не синтаксически идентичны, поэтому это
доказательство рефлексивности включает определительное развёртывание (законно). -/
theorem batchCEMetrics_objective {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (y : Fin B → V)
    (riskRem budgetRem : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    (batchCEMetrics X y riskRem budgetRem).objective θ = batchLoss X θ y :=
  rfl

/-- Закон проекции: уровень риска — постоянный параметр остатка риска
в каждом состоянии. -/
theorem batchCEMetrics_risk {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (y : Fin B → V)
    (riskRem budgetRem : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    (batchCEMetrics X y riskRem budgetRem).risk θ = riskRem := rfl

/-- Закон проекции: уровень бюджета — постоянный параметр остатка бюджета
в каждом состоянии. -/
theorem batchCEMetrics_budget {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ) (y : Fin B → V)
    (riskRem budgetRem : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    (batchCEMetrics X y riskRem budgetRem).budget θ = budgetRem := rfl

/-- Ветка активного гейта: спуск по диапазону под guard bf16 собирается
в канонический прогресс `TransitionStep` на метриках batch-CE с
нулевыми обязательствами пола. Уровни бюджета/риска сохраняются (нулевой
расход) и должны быть неотрицательными; гейт операционного риска
`0 ≤ riskRem - opRisk` — явная посылка (`opRisk` остаётся символическим,
пока нет потребителя медленного цикла). -/
noncomputable def batchCE_bf16_transitionStep_progress {V : Type} [Fintype V]
    [Nonempty V] {B d : ℕ} (X : Fin B → Matrix V (Fin d) ℝ)
    (θ θbf : EuclideanSpace ℝ (Fin d)) (y : Fin B → V) {eps : ℝ}
    (heps : 0 ≤ eps) (opRisk riskRem budgetRem : ℝ)
    (hbf : ∀ b v, |ceLogits (X b) θbf v
      - ceLogits (X b) (batchLogitNextParameters X θ y) v| ≤ eps)
    (hR : 0 < batchLogitRangeSquare X θ y)
    (hgate : 4 * eps <
      2 * (batchAlignment X θ y) ^ 2 / batchLogitRangeSquare X θ y)
    (hbudgetnn : 0 ≤ budgetRem) (hrisknn : 0 ≤ riskRem)
    (hriskgate : 0 ≤ riskRem - opRisk) :
    Hagi.Cert.TransitionStep (batchCEMetrics X y riskRem budgetRem)
      (zeroFloorObligations Unit) θ θbf := by
  have hdesc : (batchCEMetrics X y riskRem budgetRem).objective θbf
      ≤ (batchCEMetrics X y riskRem budgetRem).objective θ
        - (2 * (batchAlignment X θ y) ^ 2 / batchLogitRangeSquare X θ y
            - 2 * eps) := by
    rw [batchCEMetrics_objective, batchCEMetrics_objective]
    exact bf16_guarded_ceRange_descent_le X θ θbf y heps hbf hR hgate
  have hdrop : 0 < 2 * (batchAlignment X θ y) ^ 2 / batchLogitRangeSquare X θ y
      - 2 * eps := by linarith
  have hfloors : Hagi.Cert.FloorsKept (batchCEMetrics X y riskRem budgetRem)
      (zeroFloorObligations Unit) θbf :=
    floorsKept_zeroFloor
      (Hagi.Contracts.BatchCETrajectory.batchLoss_nonneg X θbf y)
  have hbudget : (batchCEMetrics X y riskRem budgetRem).budget θbf
      = (batchCEMetrics X y riskRem budgetRem).budget θ :=
    (batchCEMetrics_budget X y riskRem budgetRem θbf).trans
      ((batchCEMetrics_budget X y riskRem budgetRem θ).symm)
  have hrisk : (batchCEMetrics X y riskRem budgetRem).risk θbf
      = (batchCEMetrics X y riskRem budgetRem).risk θ :=
    (batchCEMetrics_risk X y riskRem budgetRem θbf).trans
      ((batchCEMetrics_risk X y riskRem budgetRem θ).symm)
  have hbudgetnn : 0 ≤ (batchCEMetrics X y riskRem budgetRem).budget θbf := by
    rw [batchCEMetrics_budget]
    exact hbudgetnn
  have hrisknn : 0 ≤ (batchCEMetrics X y riskRem budgetRem).risk θbf := by
    rw [batchCEMetrics_risk]
    exact hrisknn
  exact Hagi.Cert.TransitionStep.progress
    (descentCertStep _ hdrop hdesc hbudget hbudgetnn hrisk hrisknn hfloors)

/-- Ветка неактивного гейта: в любом состоянии параметров, сохраняющем пол,
доступно тождественное удержание `TransitionStep` без утверждения о прогрессе. -/
noncomputable def batchCE_transitionStep_hold {V : Type} [Fintype V]
    [Nonempty V] {B d : ℕ} (X : Fin B → Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (y : Fin B → V)
    (riskRem budgetRem : ℝ) :
    Hagi.Cert.TransitionStep (batchCEMetrics X y riskRem budgetRem)
      (zeroFloorObligations Unit) θ θ :=
  holdTransition (floorsKept_zeroFloor
    (Hagi.Contracts.BatchCETrajectory.batchLoss_nonneg X θ y))


/-! ## Мост для производного eps от рационального носителя BF16

Посылка eps для гейта спуска под guard обычно даётся вызывающим.
Для рациональных целевых логитов внутри нормального диапазона bf16,
считанных обратно через ближайшие коды, возмущение на логит ограничено
ВЫВЕДЕННЫМ `eps = 2 ^ (-8) * M` (округление единицы 8-битного по значащим
битам носителя, `Hagi.Runtime.BF16Delta.abs_sub_le_of_isNearest_normal`),
что убирает ручную посылку eps. Необходимость мастера FP32 документирована
якорным контрпримером на проход туда-обратно:
`Hagi.Runtime.BF16Delta.bf16_nearestRoundTrip_relativeError_gt`. -/

/-- `bf16_logitPerturbation_of_nearestNormalCodes`: если каждый целевой
логит `θtarget` — приведение рационального числа из нормального диапазона bf16,
а следующее состояние bf16 `θbf` считывает каждый логит через ближайший
конечный код, то равномерное возмущение на логит не превосходит
выведенного `eps = 2 ^ (-8) * M` для любой оценки `M` целевых логитов.
Посылка рациональности логитов явная — рациональный носитель не может
округлять произвольные вещественные логиты, универсального утверждения об округлении нет. -/
theorem bf16_logitPerturbation_of_nearestNormalCodes
    {V : Type} [Fintype V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ)
    (θtarget θbf : EuclideanSpace ℝ (Fin d))
    (M : ℝ) (hM : 0 ≤ M)
    (hlogit : ∀ b v, |ceLogits (X b) θtarget v| ≤ M)
    (hcode : ∀ b v, ∃ q : ℚ, ∃ c : Hagi.Runtime.BF16Delta.Code,
      ceLogits (X b) θtarget v = (q : ℝ) ∧
        (2 : ℚ) ^ (-126 : ℤ) ≤ |q| ∧ |q| ≤ (2 : ℚ) ^ (127 : ℤ) ∧
        Hagi.Runtime.BF16Delta.IsNearest q c ∧
        ceLogits (X b) θbf v = ((Hagi.Runtime.BF16Delta.decode c : ℚ) : ℝ)) :
    ∀ b v, |ceLogits (X b) θbf v - ceLogits (X b) θtarget v| ≤
      ((2 : ℚ) ^ (-8 : ℤ) : ℝ) * M := by
  intro b v
  obtain ⟨q, c, hq, hmin, hmax, hnear, hread⟩ := hcode b v
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, abs_zero] at hmin
    exact absurd hmin (not_le.mpr (by positivity))
  have hbound := Hagi.Runtime.BF16Delta.abs_sub_le_of_isNearest_normal hq0 hmin hmax hnear
  rw [hread, hq]
  have hcast : |((Hagi.Runtime.BF16Delta.decode c : ℚ) : ℝ) - ((q : ℚ) : ℝ)| =
      (((|Hagi.Runtime.BF16Delta.decode c - q| : ℚ)) : ℝ) := by
    rw [Rat.cast_abs]
    congr 1
    push_cast
    ring
  rw [hcast]
  have h2 := (by exact_mod_cast hbound :
    (((|Hagi.Runtime.BF16Delta.decode c - q| : ℚ)) : ℝ) ≤
      (((2 : ℚ) ^ (-8 : ℤ) * |q| : ℚ) : ℝ))
  rw [Rat.cast_mul, show (((|q| : ℚ)) : ℝ) =
    |ceLogits (X b) θtarget v| from by rw [Rat.cast_abs, ← hq]] at h2
  push_cast at h2 ⊢
  exact h2.trans (mul_le_mul_of_nonneg_left (hlogit b v)
    (by positivity : (0 : ℝ) ≤ ((2 : ℚ) ^ (-8 : ℤ) : ℝ)))

/-- `bf16_guarded_ceRange_descent_of_nearestNormalCodes`:
гейт защищённого спуска с посылкой eps, ВЫВЕДЕННОЙ из рационального
носителя BF16, а не заданной вручную: когда гипотезы считывания через
ближайшие коды из моста выполнены и строгий гейт
`4 * (2 ^ (-8) * M) < 2 * batchAlignment^2 / batchLogitRangeSquare`
выполнен, реальное следующее состояние bf16 строго уменьшает истинную
кросс-энтропию батча на некоторый положительный сертифицированный запас. -/
theorem bf16_guarded_ceRange_descent_of_nearestNormalCodes
    {V : Type} [Fintype V] [Nonempty V] {B d : ℕ}
    (X : Fin B → Matrix V (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (θbf : EuclideanSpace ℝ (Fin d))
    (y : Fin B → V) (M : ℝ) (hM : 0 ≤ M)
    (hlogit : ∀ b v,
      |ceLogits (X b) (batchLogitNextParameters X θ y) v| ≤ M)
    (hcode : ∀ b v, ∃ q : ℚ, ∃ c : Hagi.Runtime.BF16Delta.Code,
      ceLogits (X b) (batchLogitNextParameters X θ y) v = (q : ℝ) ∧
        (2 : ℚ) ^ (-126 : ℤ) ≤ |q| ∧ |q| ≤ (2 : ℚ) ^ (127 : ℤ) ∧
        Hagi.Runtime.BF16Delta.IsNearest q c ∧
        ceLogits (X b) θbf v = ((Hagi.Runtime.BF16Delta.decode c : ℚ) : ℝ))
    (hR : 0 < batchLogitRangeSquare X θ y)
    (hgate : 4 * (((2 : ℚ) ^ (-8 : ℤ) : ℝ) * M) <
      2 * batchAlignment X θ y ^ 2 / batchLogitRangeSquare X θ y) :
    ∃ Δ : ℝ, 0 < Δ ∧ batchLoss X θbf y ≤ batchLoss X θ y - Δ := by
  have hheps : 0 ≤ ((2 : ℚ) ^ (-8 : ℤ) : ℝ) * M :=
    mul_nonneg (by positivity) hM
  have hbf := bf16_logitPerturbation_of_nearestNormalCodes X
    (batchLogitNextParameters X θ y) θbf M hM hlogit hcode
  exact bf16_guarded_ceRange_descent X θ θbf y hheps hbf hR hgate

end Hagi.Contracts.BatchRangeBF16Cert
