/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/
import Mathlib.Probability.Moments.SubGaussian
import Hagi.Math.Info.InfoCore

/-!
Quarantine (provenance): архивный исследовательский код вне сборки по умолчанию; не живой код.

# Слой обнаружения PPT (arXiv 2609.38104, «Explore Broadly, Reason Sharply»)

Конкретный механизм `discover` для цикла роста HAGI: параллельный температурный
сэмплинг / сэмплинг из степенной цели на КОНЕЧНОМ пространстве последовательностей.
Этот модуль превращает `Hagi.System.GrowthState.discover` из голого носителя
`Candidate` в семантику сэмплинга: кандидат, который находит цикл роста, —
последовательность, извлечённая из степенной цели pi_α(x) ∝ p(x)^α, уточнённая
суффиксным ядром Метрополиса–Хастингса, перемешанная обменами реплик и
оцененная составным индикатором успеха `pptSuccess`.

**Область действия (честная граница).** Всё живёт на Fintype `Seq` из
последовательностей: общность за пределами конечных пространств состояний
ЗДЕСЬ ВНЕ ОБЛАСТИ (никакой топологической или теоретико-мерной структуры на
`Seq` не предполагается, кроме измеримости одноточечных множеств там, где нужно).

**ПРЕДУПРЕЖДЕНИЕ — заострение на уровне последовательностей не есть температура по токенам.**
Степенная цель pi_α(x) ∝ p(x)^α возводит СОВМЕСТНУЮ вероятность
последовательности в степень. Это ДРУГАЯ операция, чем температура /
масштабирование логитов токенов: закон инвариантности softmax из Hagi.Core/Concat
(softmax(cz) ≠ softmax(z) при c ≠ 1, т.е. масштабирование логитов токенов МЕНЯЕТ
распределение токенов) не переносится, и НИКАКОЙ эквивалентности между
степенным заострением последовательностей и температурой по токенам не утверждается.

Содержание:
* `pptTarget` — степенная цель pi_α(x) = p(x)^α / Z_α с
  `pptTarget_isProbability` (неотрицательность, сумма 1) и `pptTarget_pos`.
* `mh_stationary` — сохранение цели через детальный баланс: стохастическое
  ядро с pi(x)K(x,y) = pi(y)K(y,x) имеет стационарную pi.
* `pptSwapAccept` / `pptSwapKernel` — вероятность приёма обмена реплик
  A = min(1, pi1(y₁)pi2(y₂)/(pi1(x₁)pi2(x₂))) и ядро обмена на
  произведении пространств; `pptSwap_detailedBalance` + `pptSwap_stationary`
  доказывают сохранение стационарного распределения произведения.
* `truncation_bias` — предупреждающая теорема: ядро, запертое в S ⊂ Seq,
  не может сохранять цель с массой вне S. Это формализованный пол
  структурного смещения из статьи (предупреждение о сжатии replay / памяти опыта).

* `pptMixing` — геометрическое сжатие Дёблина: если K ≥ ε по всем элементам, то
  TV(μ K^n, pi) ≤ (1 − |Seq|·ε)^n · TV(μ, pi) ≤ (1 − ε)^n (точная константа —
  1 − |Seq|·ε; стилеобразная 1 − ε из статьи — более слабое следствие).
* ppt_discovery_gain — событие обнаружения Good = {V x ≥ γ} при
  стационарной степенной цели: `discovery_prob_stationary`,
  `discovery_prob_lower`, `stationary_value_ge` и составной индикатор
  `pptSuccess` с `pptSuccess_union_bound` /
  `pptSuccess_lower` (оценка объединения: Pr[S=1] ≥ Pr[good] − Pr[reject] −
  Pr[overrun]).

**Честные пробелы.** (1) Непрерывные / бесконечные пространства
последовательностей не покрыты. (2) ДИЗАЙН лестницы α (какие степени α₀ < α₁ < …
выбирать, их оптимизация) не формализован — α свободный параметр. (3) Адаптивные
лестницы (α выбирается онлайн) открыты. (4) Перемешивание доказано лишь при сильном
поточечном полу Дёблина; путь через спектральную щель открыт. (5) События
верификатора и бюджета в `pptSuccess` входят именованными гипотезами — теории
верификатора пока нет (тот же пробел, что `GrowthState.verifier`). -/

open Finset Real MeasureTheory

namespace Hagi.Discovery

section PPT

variable {Seq : Type*} [Fintype Seq] [DecidableEq Seq] [Nonempty Seq]

/-! ## 1. Степенная цель -/

/-- Нормировщик Z_α = Σ_x p(x)^α (конечная сумма; положителен, если p
везде положительна, а α вещественно — ограничение на знак α для
положительности не нужно). -/
noncomputable def pptNorm (p : Seq → ℝ) (α : ℝ) : ℝ :=
  ∑ x, (p x) ^ α

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
theorem pptNorm_pos (p : Seq → ℝ) (α : ℝ) (hp : ∀ x, 0 < p x) :
    0 < pptNorm p α :=
  Finset.sum_pos (fun x _ => Real.rpow_pos_of_pos (hp x) α)
    ⟨Classical.arbitrary Seq, Finset.mem_univ _⟩

/-- **Степенная цель** pi_α(x) = p(x)^α / Z_α — заострение базовой модели p
степенью α на уровне последовательностей. ПРЕДУПРЕЖДЕНИЕ: это степень СОВМЕСТНОЙ
вероятности последовательности, а не температура по токенам (см. модульный комментарий). -/
noncomputable def pptTarget (p : Seq → ℝ) (α : ℝ) (x : Seq) : ℝ :=
  (p x) ^ α / pptNorm p α

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
/-- Степенная цель — вектор вероятностей: неотрицательный и с суммой
единица по конечному пространству последовательностей. -/
theorem pptTarget_isProbability (p : Seq → ℝ) (α : ℝ) (hp : ∀ x, 0 < p x) :
    (∀ x, 0 ≤ pptTarget p α x) ∧ ∑ x, pptTarget p α x = 1 :=
  ⟨fun x => div_nonneg (Real.rpow_nonneg (hp x).le α) (pptNorm_pos p α hp).le,
    by
      simp only [pptTarget, pptNorm]
      rw [← Finset.sum_div]
      exact div_self (pptNorm_pos p α hp).ne'⟩

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
/-- Степенная цель везде строго положительна (степень α положительной
базы, нормированная на положительную константу) — невырожденность,
нужная ядрам MH и обмена. -/
theorem pptTarget_pos (p : Seq → ℝ) (α : ℝ) (hp : ∀ x, 0 < p x) (x : Seq) :
    0 < pptTarget p α x :=
  div_pos (Real.rpow_pos_of_pos (hp x) α) (pptNorm_pos p α hp)

/-! ## 2. Уточнение суффикса по Метрополису–Хастингсу: сохранение цели -/

/-- Стохастическая матрица на пространстве последовательностей: неотрицательные
элементы, суммы по строкам равны единице. (Стохастичность по строкам = один
шаг уточнения MH, применённый к текущему суффиксу.) -/
def pptKernel (K : Seq → Seq → ℝ) : Prop :=
  (∀ x y, 0 ≤ K x y) ∧ (∀ x, ∑ y, K x y = 1)

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
theorem pptKernel_nonneg {K : Seq → Seq → ℝ} (hK : pptKernel K) (x y : Seq) :
    0 ≤ K x y := hK.1 x y

/-- **Детальный баланс**: pi(x)·K(x,y) = pi(y)·K(y,x) — условие
обратимости, которому удовлетворяет ядро Метрополиса–Хастингса, построенное
из симметричного предложения, относительно своей цели. Здесь берётся как
определяющая гипотеза ядра (конкретное построение предложения/приёма MH —
внешнее, честный пробел: не формализовано поэлементно). -/
def pptDetailedBalance (pi : Seq → ℝ) (K : Seq → Seq → ℝ) : Prop :=
  ∀ x y, pi x * K x y = pi y * K y x

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
/-- **Сохранение цели в MH**: стохастическое ядро в детальном балансе
с pi имеет стационарную pi — Σ_x pi(x)·K(x,y) = pi(y). Это половина
сохранения цикла PPT: шаги уточнения не уводят со степенной цели.
Доказательство: обратить баланс, затем использовать сумму по строке. -/
theorem mh_stationary (K : Seq → Seq → ℝ) (pi : Seq → ℝ)
    (hK : pptKernel K) (hdb : pptDetailedBalance pi K) (y : Seq) :
    ∑ x, pi x * K x y = pi y := by
  have hswap : ∑ x, pi x * K x y = ∑ x, pi y * K y x :=
    Finset.sum_congr rfl fun x _ => hdb x y
  rw [hswap]
  have hcomm : ∑ x, pi y * K y x = ∑ x, K y x * pi y :=
    Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [hcomm, ← Finset.sum_mul, hK.2 y, one_mul]

/-! ## 3. Обмены реплик -/

/-- **Приём обмена реплик** для соседних температур
A(x₁,x₂) = min(1, pi1(x₂)·pi2(x₁) / (pi1(x₁)·pi2(x₂))) — состояния двух реплик
обмениваются, если обменённая конфигурация не менее вероятна при цели
на произведении. -/
noncomputable def pptSwapAccept (pi1 pi2 : Seq → ℝ) (x : Seq × Seq) : ℝ :=
  min 1 (pi1 x.2 * pi2 x.1 / (pi1 x.1 * pi2 x.2))

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
theorem pptSwapAccept_nonneg (pi1 pi2 : Seq → ℝ)
    (h1 : ∀ x, 0 < pi1 x) (h2 : ∀ x, 0 < pi2 x) (x : Seq × Seq) :
    0 ≤ pptSwapAccept pi1 pi2 x :=
  le_min (by norm_num)
    (div_nonneg (mul_nonneg (h1 x.2).le (h2 x.1).le)
      (mul_nonneg (h1 x.1).le (h2 x.2).le))

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
theorem pptSwapAccept_le_one (pi1 pi2 : Seq → ℝ) (x : Seq × Seq) :
    pptSwapAccept pi1 pi2 x ≤ 1 := min_le_left _ _

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
theorem pptSwapAccept_mem (pi1 pi2 : Seq → ℝ)
    (h1 : ∀ x, 0 < pi1 x) (h2 : ∀ x, 0 < pi2 x) (x : Seq × Seq) :
    pptSwapAccept pi1 pi2 x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨pptSwapAccept_nonneg pi1 pi2 h1 h2 x, pptSwapAccept_le_one pi1 pi2 x⟩

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
/-- **Тождество баланса приёма обмена**: обменянная масса симметрична —
Π(x)·A(x) = Π(swap x)·A(swap x), где Π(x) = pi1(x₁)·pi2(x₂).
Это в точности содержание детального баланса приёма с минимумом:
принимает та сторона, что в гору, с компенсирующим отношением. -/
theorem pptSwap_balance (pi1 pi2 : Seq → ℝ)
    (h1 : ∀ x, 0 < pi1 x) (h2 : ∀ x, 0 < pi2 x) (x : Seq × Seq) :
    pi1 x.1 * pi2 x.2 * pptSwapAccept pi1 pi2 x
      = pi1 x.2 * pi2 x.1 * pptSwapAccept pi1 pi2 (x.2, x.1) := by
  set a : ℝ := pi1 x.1 * pi2 x.2 with ha
  set b : ℝ := pi1 x.2 * pi2 x.1 with hb
  have hapos : 0 < a := mul_pos (h1 x.1) (h2 x.2)
  have hbpos : 0 < b := mul_pos (h1 x.2) (h2 x.1)
  have haccx : pptSwapAccept pi1 pi2 x = min 1 (b / a) := rfl
  have haccs : pptSwapAccept pi1 pi2 (x.2, x.1) = min 1 (a / b) := rfl
  rcases le_total a b with hab | hba
  · have hr : (1 : ℝ) ≤ b / a := (le_div_iff₀ hapos).mpr (by linarith)
    have hrs : a / b ≤ (1 : ℝ) := (div_le_iff₀ hbpos).mpr (by linarith)
    rw [haccx, haccs, min_eq_left hr, min_eq_right hrs, mul_div_cancel₀ _ hbpos.ne',
      mul_one]
  · have hr : b / a ≤ (1 : ℝ) := (div_le_iff₀ hapos).mpr (by linarith)
    have hrs : (1 : ℝ) ≤ a / b := (le_div_iff₀ hbpos).mpr (by linarith)
    rw [haccx, haccs, min_eq_right hr, min_eq_left hrs, mul_div_cancel₀ _ hapos.ne',
      mul_one]

/-- **Ядро обмена** на произведении пространств: с вероятностью A(x) две
реплики обмениваются состояниями (переход в (x₂,x₁)), иначе обе остаются. -/
noncomputable def pptSwapKernel (pi1 pi2 : Seq → ℝ) (x y : Seq × Seq) : ℝ :=
  pptSwapAccept pi1 pi2 x * (if y = (x.2, x.1) then (1 : ℝ) else 0)
    + (1 - pptSwapAccept pi1 pi2 x) * (if y = x then (1 : ℝ) else 0)

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
theorem pptSwapKernel_nonneg (pi1 pi2 : Seq → ℝ)
    (h1 : ∀ x, 0 < pi1 x) (h2 : ∀ x, 0 < pi2 x) (x y : Seq × Seq) :
    0 ≤ pptSwapKernel pi1 pi2 x y := by
  have hA := pptSwapAccept_mem pi1 pi2 h1 h2 x
  have h1' : 0 ≤ pptSwapAccept pi1 pi2 x * (if y = (x.2, x.1) then (1 : ℝ) else 0) := by
    refine mul_nonneg hA.1 ?_; split <;> norm_num
  have h2' : 0 ≤ (1 - pptSwapAccept pi1 pi2 x) * (if y = x then (1 : ℝ) else 0) := by
    refine mul_nonneg (sub_nonneg.mpr hA.2) ?_; split <;> norm_num
  exact add_nonneg h1' h2'

/-- **Ядро обмена стохастично**: суммы по строкам равны единице — принятая
доля A(x) и отклонённая доля 1 − A(x) обе попадают куда-то. -/
theorem pptSwapKernel_sum (pi1 pi2 : Seq → ℝ)
    (h1 : ∀ x, 0 < pi1 x) (h2 : ∀ x, 0 < pi2 x) (x : Seq × Seq) :
    ∑ y, pptSwapKernel pi1 pi2 x y = 1 := by
  have hA : pptSwapAccept pi1 pi2 x ∈ Set.Icc (0 : ℝ) 1 :=
    pptSwapAccept_mem pi1 pi2 h1 h2 x
  have key : ∀ s : Seq × Seq,
      ∑ y : Seq × Seq, (if y = s then (1 : ℝ) else 0) = 1 := by
    intro s; simp
  change ∑ y : Seq × Seq, (pptSwapAccept pi1 pi2 x
      * (if y = (x.2, x.1) then (1 : ℝ) else 0)
      + (1 - pptSwapAccept pi1 pi2 x) * (if y = x then (1 : ℝ) else 0)) = 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, key, key]
  ring

theorem pptSwapKernel_isKernel (pi1 pi2 : Seq → ℝ)
    (h1 : ∀ x, 0 < pi1 x) (h2 : ∀ x, 0 < pi2 x) :
    pptKernel (pptSwapKernel pi1 pi2) :=
  ⟨pptSwapKernel_nonneg pi1 pi2 h1 h2, pptSwapKernel_sum pi1 pi2 h1 h2⟩

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
/-- **Ядро обмена в детальном балансе относительно цели на произведении**
Π(x₁,x₂) = π₁(x₁)·π₂(x₂): недиагональный шаг обмена меняет ровно
компенсирующие массы (`pptSwap_balance` — здесь и работает форма приёма с
минимумом), тождественная часть балансирует тривиально, а все прочие
переходы нулевые с обеих сторон. -/
theorem pptSwap_detailedBalance (pi1 pi2 : Seq → ℝ)
    (h1 : ∀ x, 0 < pi1 x) (h2 : ∀ x, 0 < pi2 x)
    (x y : Seq × Seq) :
    pi1 x.1 * pi2 x.2 * pptSwapKernel pi1 pi2 x y
      = pi1 y.1 * pi2 y.2 * pptSwapKernel pi1 pi2 y x := by
  by_cases hyx : y = x
  · subst hyx; rfl
  by_cases hy : y = (x.2, x.1)
  · subst hy
    have heta : ((x.2, x.1).2, (x.2, x.1).1) = x := by ext <;> simp
    have e1 : (if ((x.2, x.1) = (x.2, x.1)) then (1 : ℝ) else 0) = 1 := ite_eq_left rfl
    have e2 : (if ((x.2, x.1) = x) then (1 : ℝ) else 0) = 0 := ite_eq_right hyx
    have e3 : (if (x = ((x.2, x.1).2, (x.2, x.1).1)) then (1 : ℝ) else 0) = 1 :=
      ite_eq_left heta
    have e4 : (if (x = (x.2, x.1)) then (1 : ℝ) else 0) = 0 :=
      ite_eq_right fun h => hyx h.symm
    rw [pptSwapKernel, pptSwapKernel, e1, e2, e3, e4]
    norm_num
    exact pptSwap_balance pi1 pi2 h1 h2 x
  · have hne : ¬(x : Seq × Seq) = y := fun h => hyx h.symm
    have hne2 : ¬(x : Seq × Seq) = (y.2, y.1) := by
      intro h
      apply hy
      have hmk : ((x.2, x.1) : Seq × Seq) = (y.1, y.2) := by rw [h]
      have heta : ((y.1, y.2) : Seq × Seq) = y := rfl
      exact (hmk.trans heta).symm
    change pi1 x.1 * pi2 x.2 * (pptSwapAccept pi1 pi2 x
        * (if y = (x.2, x.1) then (1 : ℝ) else 0)
        + (1 - pptSwapAccept pi1 pi2 x) * (if y = x then (1 : ℝ) else 0))
      = pi1 y.1 * pi2 y.2 * (pptSwapAccept pi1 pi2 y
        * (if x = (y.2, y.1) then (1 : ℝ) else 0)
        + (1 - pptSwapAccept pi1 pi2 y) * (if x = y then (1 : ℝ) else 0))
    rw [ite_eq_right hy, ite_eq_right hyx, ite_eq_right hne2, ite_eq_right hne]
    ring

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
/-- **Цель на произведении — вероятность на пространстве пар.** -/
theorem pptSwap_productProb (pi1 pi2 : Seq → ℝ)
    (hs1 : ∑ x, pi1 x = 1) (hs2 : ∑ x, pi2 x = 1) :
    ∑ z : Seq × Seq, pi1 z.1 * pi2 z.2 = 1 := by
  rw [Fintype.sum_prod_type]
  dsimp only
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hs1, hs2, one_mul]

/-- **Обмены реплик сохраняют стационарное распределение произведения** —
теорема сохранения цели температурной лестницы: чередование шагов
уточнения MH (каждое `mh_stationary` для своей π_k) с шагами обмена
(настоящая теорема) держит цепь произведения на степенной цели произведения. -/
theorem pptSwap_stationary (pi1 pi2 : Seq → ℝ)
    (h1 : ∀ x, 0 < pi1 x) (h2 : ∀ x, 0 < pi2 x)
    (_hs1 : ∑ x, pi1 x = 1) (_hs2 : ∑ x, pi2 x = 1) (y : Seq × Seq) :
    ∑ z : Seq × Seq, (pi1 z.1 * pi2 z.2) * pptSwapKernel pi1 pi2 z y
      = pi1 y.1 * pi2 y.2 :=
  mh_stationary _ _ (pptSwapKernel_isKernel pi1 pi2 h1 h2)
    (fun x y => pptSwap_detailedBalance pi1 pi2 h1 h2 x y) y

/-! ## 4. Смещение усечения: предупреждающая теорема -/

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
/-- **Пол структурного смещения (односторонний провал усечения)**: если
ядро ЗАПЕРТО в подмножестве S (переходы в состояния вне S имеют
нулевую вероятность — режим replay / сжатия памяти опыта),
то любое его стационарное распределение несёт НУЛЕВУЮ массу вне S. Значит,
цель π с π(y₀) > 0 для некоторого y₀ ∉ S не стационарна для
запертого ядра: одностороннее усечение необратимо смещает сэмплер с
истинной цели. Это формализованный пол смещения усечения из статьи. -/
theorem truncation_bias (K : Seq → Seq → ℝ) (pi : Seq → ℝ) (S : Set Seq)
    (hconf : ∀ x y, y ∉ S → K x y = 0)
    (hstat : ∀ y, ∑ x, pi x * K x y = pi y)
    (y₀ : Seq) (hy₀ : y₀ ∉ S) (hpi : 0 < pi y₀) : False := by
  have h0 : ∑ x, pi x * K x y₀ = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [hconf x y₀ hy₀, mul_zero]
  have h := hstat y₀
  rw [h0] at h
  linarith

/-! ## 5. Перемешивание Дёблина -/

/- TV: канонический Prelude.tvDef. -/

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
theorem tvDist_nonneg (mu pi : Seq → ℝ) : 0 ≤ Hagi.Prelude.tvDef mu pi :=
  div_nonneg (Finset.sum_nonneg fun y _ => abs_nonneg _) (by norm_num)

/-- |a − b| = a + b − 2·min(a,b) — тождество L¹ в основе
оценки связи (coupling). -/
theorem abs_sub_eq_add_sub_two_min (a b : ℝ) :
    |a - b| = a + b - 2 * min a b := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (by linarith : a - b ≤ 0), min_eq_left h]
    ring
  · rw [abs_of_nonneg (by linarith : 0 ≤ a - b), min_eq_right h]
    ring

/-- Один шаг ядра, применённый к вектору массы: (μK)(y) = Σ_x μ(x)·K(x,y). -/
def vecMul (mu : Seq → ℝ) (K : Seq → Seq → ℝ) : Seq → ℝ :=
  fun y => ∑ x, mu x * K x y

/-- n-шаговая цепь μKⁿ итерированием одношагового прямого образа. -/
def chainAt (mu : Seq → ℝ) (K : Seq → Seq → ℝ) : ℕ → Seq → ℝ
  | 0 => mu
  | n + 1 => vecMul (chainAt mu K n) K

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
theorem chainAt_succ (mu : Seq → ℝ) (K : Seq → Seq → ℝ) (n : ℕ) :
    chainAt mu K (n + 1) = vecMul (chainAt mu K n) K := rfl

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
theorem vecMul_sum (K : Seq → Seq → ℝ) (hK : pptKernel K) (mu : Seq → ℝ)
    (hmu : ∑ x, mu x = 1) : ∑ y, vecMul mu K y = 1 := by
  have h : ∑ y, vecMul mu K y = ∑ y, ∑ x, mu x * K x y := rfl
  rw [h, Finset.sum_comm,
    Finset.sum_congr rfl fun x _ => by
      rw [← Finset.mul_sum, hK.2 x, mul_one],
    hmu]

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
theorem vecMul_nonneg (K : Seq → Seq → ℝ) (hK : pptKernel K) (mu : Seq → ℝ)
    (hnn : ∀ x, 0 ≤ mu x) (y : Seq) : 0 ≤ vecMul mu K y :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hnn x) (hK.1 x y)

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
/-- Пол Дёблина не превосходит 1/|Seq|: этого требуют суммы по строкам. -/
theorem ppt_card_eps_le_one (K : Seq → Seq → ℝ) (hK : pptKernel K)
    (eps : ℝ) (heps : ∀ x y, eps ≤ K x y) :
    (Fintype.card Seq : ℝ) * eps ≤ 1 := by
  obtain ⟨a⟩ : Nonempty Seq := inferInstance
  have h1 : ∑ y : Seq, eps ≤ ∑ y : Seq, K a y :=
    Finset.sum_le_sum fun y _ => heps a y
  have h2 : ∑ y : Seq, eps = (Fintype.card Seq : ℝ) * eps := by
    simp
  rw [h2, hK.2 a] at h1
  exact h1

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
/-- **Одношаговое сжатие Дёблина**: если каждый элемент ядра ≥ ε и
π стационарна, то TV(μK, π) ≤ (1 − |Seq|·ε)·TV(μ, π). Точная константа —
1 − |Seq|·ε ≥ 1 − ε (`ppt_card_eps_le_one`); учебниковое «1 − ε» — более
слабое следствие `pptMixing_doeblin`. Элементарное доказательство без связи:
разбить знакопеременную разность μ − π на положительную часть (на A) и
отрицательную часть (на B); каждая, пропущенная через ядро, остаётся ≥ ε·δ
поточечно (δ = TV(μ,π) = Σ_A(μ−π)); тождество
|P − Q| = P + Q − 2·min(P,Q) затем сжимает полную массу 2δ на
2·|Seq|·ε·δ. -/
theorem ppt_tvContraction (K : Seq → Seq → ℝ) (hK : pptKernel K)
    (eps : ℝ) (heps : ∀ x y, eps ≤ K x y)
    (mu pi : Seq → ℝ)
    (hmu : ∑ x, mu x = 1) (hpi : ∑ x, pi x = 1)
    (_hmunn : ∀ x, 0 ≤ mu x) (_hpinn : ∀ x, 0 ≤ pi x)
    (hstat : ∀ y, vecMul pi K y = pi y) :
    Hagi.Prelude.tvDef (vecMul mu K) pi
      ≤ (1 - (Fintype.card Seq : ℝ) * eps) * Hagi.Prelude.tvDef mu pi := by
  set A : Finset Seq := Finset.univ.filter (fun x => 0 ≤ mu x - pi x) with hAdef
  set B : Finset Seq := Finset.univ.filter (fun x => ¬ 0 ≤ mu x - pi x) with hBdef
  have hAnn : ∀ x ∈ A, 0 ≤ mu x - pi x := by
    intro x hx
    rw [hAdef] at hx
    exact (Finset.mem_filter.mp hx).2
  have hBnn : ∀ x ∈ B, mu x - pi x ≤ 0 := by
    intro x hx
    rw [hBdef] at hx
    exact (not_le.mp (Finset.mem_filter.mp hx).2).le
  have hAB : (∑ x ∈ A, (mu x - pi x)) + (∑ x ∈ B, (mu x - pi x))
      = ∑ x : Seq, (mu x - pi x) := by
    rw [hAdef, hBdef]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x => 0 ≤ mu x - pi x) (fun x => mu x - pi x)
  have hdsum : ∑ x : Seq, (mu x - pi x) = 0 := by
    rw [Finset.sum_sub_distrib, hmu, hpi, sub_self]
  set delta : ℝ := ∑ x ∈ A, (mu x - pi x) with hdeltadef
  have hBdelta : ∑ x ∈ B, (mu x - pi x) = -delta := by linarith
  have hdeltann : 0 ≤ delta := Finset.sum_nonneg fun x hx => hAnn x hx
  set P : Seq → ℝ := fun y => ∑ x ∈ A, (mu x - pi x) * K x y with hPdef
  set Q : Seq → ℝ := fun y => -∑ x ∈ B, (mu x - pi x) * K x y with hQdef
  have hPy : ∀ y, P y = ∑ x ∈ A, (mu x - pi x) * K x y := fun _ => rfl
  have hQy : ∀ y, Q y = -∑ x ∈ B, (mu x - pi x) * K x y := fun _ => rfl
  -- протолкнутая знаковая разность
  have hdiff : ∀ y, vecMul mu K y - pi y = P y - Q y := by
    intro y
    have hstaty : pi y = ∑ x : Seq, pi x * K x y := (hstat y).symm
    have hsplitA : (∑ x ∈ A, (mu x - pi x) * K x y)
        + (∑ x ∈ B, (mu x - pi x) * K x y)
        = ∑ x : Seq, (mu x - pi x) * K x y := by
      rw [hAdef, hBdef]
      exact Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun x => 0 ≤ mu x - pi x) (fun x => (mu x - pi x) * K x y)
    calc vecMul mu K y - pi y
        = (∑ x : Seq, mu x * K x y) - (∑ x : Seq, pi x * K x y) := by
          rw [hstaty]; rfl
      _ = ∑ x : Seq, (mu x - pi x) * K x y := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun x _ => (sub_mul _ _ _).symm
      _ = (∑ x ∈ A, (mu x - pi x) * K x y)
          + (∑ x ∈ B, (mu x - pi x) * K x y) := hsplitA.symm
      _ = P y - Q y := by rw [hPy y, hQy y]; ring
  -- обе половины остаются выше нижней границы Дёблина
  have hPge : ∀ y, eps * delta ≤ P y := by
    intro y
    rw [hPy y]
    calc eps * delta = ∑ x ∈ A, eps * (mu x - pi x) := by
          rw [hdeltadef, ← Finset.mul_sum]
      _ = ∑ x ∈ A, (mu x - pi x) * eps :=
          Finset.sum_congr rfl fun x _ => mul_comm _ _
      _ ≤ ∑ x ∈ A, (mu x - pi x) * K x y :=
          Finset.sum_le_sum fun x hx =>
            mul_le_mul_of_nonneg_left (heps x y) (hAnn x hx)
  have hQge : ∀ y, eps * delta ≤ Q y := by
    intro y
    rw [hQy y]
    have h1 : ∑ x ∈ B, (mu x - pi x) * K x y
        ≤ eps * (∑ x ∈ B, (mu x - pi x)) := by
      calc ∑ x ∈ B, (mu x - pi x) * K x y
          ≤ ∑ x ∈ B, (mu x - pi x) * eps :=
            Finset.sum_le_sum fun x hx =>
              mul_le_mul_of_nonpos_left (heps x y) (hBnn x hx)
        _ = eps * (∑ x ∈ B, (mu x - pi x)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by ring
    rw [hBdelta] at h1
    calc -∑ x ∈ B, (mu x - pi x) * K x y ≥ -(eps * -delta) := neg_le_neg h1
      _ = eps * delta := by ring
  -- totals
  have hinner : ∀ x : Seq, ∑ y : Seq, (mu x - pi x) * K x y = (mu x - pi x) := by
    intro x
    rw [← Finset.mul_sum, hK.2 x, mul_one]
  have hPsum : ∑ y, P y = delta := by
    have hswap : ∑ y, P y = ∑ y, ∑ x ∈ A, (mu x - pi x) * K x y :=
      Finset.sum_congr rfl fun y _ => hPy y
    rw [hswap, Finset.sum_comm, Finset.sum_congr rfl fun x hx => hinner x]
  have hQsum : ∑ y, Q y = delta := by
    have hstep : ∑ y, ∑ x ∈ B, (mu x - pi x) * K x y = ∑ x ∈ B, (mu x - pi x) := by
      rw [Finset.sum_comm, Finset.sum_congr rfl fun x hx => hinner x]
    calc ∑ y, Q y = -∑ y, ∑ x ∈ B, (mu x - pi x) * K x y := by
          rw [← Finset.sum_neg_distrib]
      _ = -∑ x ∈ B, (mu x - pi x) := by rw [hstep]
      _ = delta := by rw [hBdelta]; ring
  -- L1-масса знаковой разности
  have hL1d : ∑ x : Seq, |mu x - pi x| = 2 * delta := by
    have hAabs : ∑ x ∈ A, |mu x - pi x| = ∑ x ∈ A, (mu x - pi x) :=
      Finset.sum_congr rfl fun x hx => abs_of_nonneg (hAnn x hx)
    have hBabs : ∑ x ∈ B, |mu x - pi x| = ∑ x ∈ B, -(mu x - pi x) :=
      Finset.sum_congr rfl fun x hx => abs_of_nonpos (hBnn x hx)
    have hsplit : (∑ x ∈ A, |mu x - pi x|) + (∑ x ∈ B, |mu x - pi x|)
        = ∑ x : Seq, |mu x - pi x| := by
      rw [hAdef, hBdef]
      exact Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun x => 0 ≤ mu x - pi x) (fun x => |mu x - pi x|)
    have hneg : ∑ x ∈ B, -(mu x - pi x) = -∑ x ∈ B, (mu x - pi x) := by
      simp
    rw [← hsplit, hAabs, hBabs, hneg, hBdelta]
    ring
  -- нижняя граница минимального перекрытия
  have hsummin : (Fintype.card Seq : ℝ) * (eps * delta) ≤ ∑ y, min (P y) (Q y) := by
    calc (Fintype.card Seq : ℝ) * (eps * delta)
        = ∑ y : Seq, eps * delta := by simp
      _ ≤ ∑ y, min (P y) (Q y) :=
          Finset.sum_le_sum fun y _ => le_min (hPge y) (hQge y)
  -- assemble
  change (∑ y, |vecMul mu K y - pi y|) / 2
      ≤ (1 - (Fintype.card Seq : ℝ) * eps) * ((∑ y, |mu y - pi y|) / 2)
  calc (∑ y, |vecMul mu K y - pi y|) / 2
      = (∑ y, |P y - Q y|) / 2 := by
        refine congrArg (fun t => t / 2) (Finset.sum_congr rfl fun y _ => ?_)
        rw [hdiff y]
    _ = (∑ y, (P y + Q y - 2 * min (P y) (Q y))) / 2 := by
        refine congrArg (fun t => t / 2) (Finset.sum_congr rfl fun y _ => ?_)
        exact abs_sub_eq_add_sub_two_min _ _
    _ = ((∑ y, P y) + (∑ y, Q y) - 2 * ∑ y, min (P y) (Q y)) / 2 := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ ((2 * delta) - 2 * ((Fintype.card Seq : ℝ) * (eps * delta))) / 2 := by
        nlinarith [hPsum, hQsum]
    _ = (1 - (Fintype.card Seq : ℝ) * eps) * ((∑ y, |mu y - pi y|) / 2) := by
        rw [hL1d]; ring

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
theorem chainAt_isProb (K : Seq → Seq → ℝ) (hK : pptKernel K) (mu : Seq → ℝ)
    (hmu : ∑ x, mu x = 1) (hnn : ∀ x, 0 ≤ mu x) (n : ℕ) :
    ∑ y, chainAt mu K n y = 1 ∧ ∀ y, 0 ≤ chainAt mu K n y := by
  induction n with
  | zero => exact ⟨hmu, hnn⟩
  | succ n ih =>
      rw [chainAt_succ]
      exact ⟨vecMul_sum K hK _ ih.1, fun y => vecMul_nonneg K hK _ ih.2 y⟩

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
/-- **Геометрическое перемешивание при поле Дёблина** (точная константа):
TV(μKⁿ, π) ≤ (1 − |Seq|·ε)ⁿ · TV(μ, π) для любого старта μ, если каждый
элемент ядра ≥ ε и π стационарна. Индукция по n с одношаговым сжатием
`ppt_tvContraction`. -/
theorem pptMixing (K : Seq → Seq → ℝ) (hK : pptKernel K)
    (eps : ℝ) (heps : ∀ x y, eps ≤ K x y)
    (mu pi : Seq → ℝ)
    (hmu : ∑ x, mu x = 1) (hpi : ∑ x, pi x = 1)
    (hmunn : ∀ x, 0 ≤ mu x) (hpinn : ∀ x, 0 ≤ pi x)
    (hstat : ∀ y, vecMul pi K y = pi y) (n : ℕ) :
    Hagi.Prelude.tvDef (chainAt mu K n) pi
      ≤ (1 - (Fintype.card Seq : ℝ) * eps) ^ n * Hagi.Prelude.tvDef mu pi := by
  have hcard : (Fintype.card Seq : ℝ) * eps ≤ 1 := ppt_card_eps_le_one K hK eps heps
  have hcnn : 0 ≤ 1 - (Fintype.card Seq : ℝ) * eps := by linarith
  induction n with
  | zero =>
      rw [pow_zero, one_mul]
      exact le_refl _
  | succ n ih =>
      rw [chainAt_succ, pow_succ]
      have hprob := chainAt_isProb K hK mu hmu hmunn n
      calc Hagi.Prelude.tvDef (vecMul (chainAt mu K n) K) pi
          ≤ (1 - (Fintype.card Seq : ℝ) * eps) * Hagi.Prelude.tvDef (chainAt mu K n) pi :=
            ppt_tvContraction K hK eps heps _ pi hprob.1 hpi hprob.2 hpinn hstat
        _ ≤ (1 - (Fintype.card Seq : ℝ) * eps)
              * ((1 - (Fintype.card Seq : ℝ) * eps) ^ n * Hagi.Prelude.tvDef mu pi) :=
            mul_le_mul_of_nonneg_left ih hcnn
        _ = (1 - (Fintype.card Seq : ℝ) * eps) ^ (n + 1) * Hagi.Prelude.tvDef mu pi := by ring

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
theorem tvDist_le_one (mu pi : Seq → ℝ)
    (hmu : ∑ x, mu x = 1) (hpi : ∑ x, pi x = 1)
    (hmunn : ∀ x, 0 ≤ mu x) (hpinn : ∀ x, 0 ≤ pi x) :
    Hagi.Prelude.tvDef mu pi ≤ 1 := by
  have h1 : ∑ y, |mu y - pi y| ≤ ∑ y, (mu y + pi y) :=
    Finset.sum_le_sum fun y _ => abs_le.2 ⟨by linarith [hmunn y, hpinn y],
      by linarith [hmunn y, hpinn y]⟩
  rw [Finset.sum_add_distrib, hmu, hpi] at h1
  unfold Hagi.Prelude.tvDef
  linarith

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
/-- **Геометрическое перемешивание при поле Дёблина** (константа в стиле статьи):
если каждый элемент ядра ≥ ε и π стационарна, то ЛЮБОЙ старт μ
удовлетворяет TV(μKⁿ, π) ≤ (1 − ε)ⁿ. Точная оценка — версия |Seq|·ε
(`pptMixing`); так как |Seq| ≥ 1, 1 − |Seq|·ε ≤ 1 − ε и TV(μ, π) ≤ 1. -/
theorem pptMixing_doeblin (K : Seq → Seq → ℝ) (hK : pptKernel K)
    (eps : ℝ) (heps0 : 0 ≤ eps) (heps : ∀ x y, eps ≤ K x y)
    (mu pi : Seq → ℝ)
    (hmu : ∑ x, mu x = 1) (hpi : ∑ x, pi x = 1)
    (hmunn : ∀ x, 0 ≤ mu x) (hpinn : ∀ x, 0 ≤ pi x)
    (hstat : ∀ y, vecMul pi K y = pi y) (n : ℕ) :
    Hagi.Prelude.tvDef (chainAt mu K n) pi ≤ (1 - eps) ^ n := by
  have hcard : (Fintype.card Seq : ℝ) * eps ≤ 1 := ppt_card_eps_le_one K hK eps heps
  have hcard1 : (1 : ℝ) ≤ Fintype.card Seq := by
    obtain ⟨a⟩ : Nonempty Seq := inferInstance
    rw [← Nat.cast_one, Nat.cast_le]
    exact Finset.one_le_card.2 ⟨a, Finset.mem_univ a⟩
  have heps1 : eps ≤ 1 := by
    have hc0 : (0 : ℝ) < Fintype.card Seq := by linarith
    have hc : eps * (Fintype.card Seq : ℝ) ≤ 1 := by rw [mul_comm]; exact hcard
    calc eps ≤ 1 / (Fintype.card Seq : ℝ) := (le_div_iff₀ hc0).mpr hc
      _ ≤ 1 := (div_le_one hc0).mpr hcard1
  have hsharp := pptMixing K hK eps heps mu pi hmu hpi hmunn hpinn hstat n
  have hge : eps ≤ (Fintype.card Seq : ℝ) * eps := by
    nlinarith [hcard1, heps0]
  have hle : (1 - (Fintype.card Seq : ℝ) * eps) ^ n ≤ (1 - eps) ^ n :=
    pow_le_pow_left₀ (by linarith) (by linarith [hge]) n
  have htv : Hagi.Prelude.tvDef mu pi ≤ 1 := tvDist_le_one mu pi hmu hpi hmunn hpinn
  have hnn : (0 : ℝ) ≤ 1 - eps := by linarith
  calc Hagi.Prelude.tvDef (chainAt mu K n) pi
      ≤ (1 - (Fintype.card Seq : ℝ) * eps) ^ n * Hagi.Prelude.tvDef mu pi := hsharp
    _ ≤ (1 - eps) ^ n * Hagi.Prelude.tvDef mu pi :=
        mul_le_mul_of_nonneg_right hle (tvDist_nonneg _ _)
    _ ≤ (1 - eps) ^ n * 1 :=
        mul_le_mul_of_nonneg_left htv (pow_nonneg hnn n)
    _ = (1 - eps) ^ n := mul_one _

/-! ## 6. Выигрыш обнаружения: хорошее множество при стационарной степенной цели -/

section Discovery

variable {Ω : Type*} [MeasurableSpace Ω]
variable (nu : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure nu]

/-- Хорошее множество: последовательности, у которых измеренное значение
кандидата V не ниже порога γ (V — вход h_emp_, оракул измеренного значения). -/
noncomputable def goodSet (V : Seq → ℝ) (gamma : ℝ) : Finset Seq :=
  Finset.univ.filter fun x => gamma ≤ V x

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
/-- **Вероятность обнаружения в стационарности**: если сэмплер извлекает
`sample` из степенной цели π (h_emp_dist: точечные массы совпадают с π;
h_emp_meas: измеримость; h_emp_single: одноточечные множества измеримы на
пространстве последовательностей), то вероятность извлечь γ-хорошего
кандидата РОВНО равна стационарной массе хорошего множества — цепь,
стартовавшая В стационарности, сэмплирует хорошее множество с её стационарным весом. -/
theorem discovery_prob_stationary (V : Seq → ℝ) (gamma : ℝ)
    (pi : Seq → ℝ) (sample : Ω → Seq)
    (h_emp_fiber : ∀ x : Seq, MeasurableSet {ω | sample ω = x})
    (h_emp_dist : ∀ x, nu.real {ω | sample ω = x} = pi x) :
    nu.real {ω | gamma ≤ V (sample ω)} = ∑ x ∈ goodSet V gamma, pi x := by
  have hpreim_meas : ∀ s : Finset Seq, MeasurableSet {ω | sample ω ∈ s} := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
        have hset : {ω | sample ω ∈ insert a s}
            = {ω | sample ω = a} ∪ {ω | sample ω ∈ s} := by
          ext ω; simp
        rw [hset]
        exact (h_emp_fiber a).union ih
  have hpreim : ∀ s : Finset Seq,
      nu.real {ω | sample ω ∈ s} = ∑ x ∈ s, pi x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        have hset : {ω | sample ω ∈ insert a s}
            = {ω | sample ω = a} ∪ {ω | sample ω ∈ s} := by
          ext ω; simp
        have hdis : Disjoint {ω | sample ω = a} {ω | sample ω ∈ s} := by
          rw [Set.disjoint_iff]
          intro ω hω
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hω
          exact absurd (hω.1 ▸ hω.2) ha
        have hru : nu.real ({ω | sample ω = a} ∪ {ω | sample ω ∈ s})
            = nu.real {ω | sample ω = a} + nu.real {ω | sample ω ∈ s} := by
          simp only [MeasureTheory.Measure.real]
          rw [measure_union hdis (hpreim_meas s),
            ENNReal.toReal_add (measure_ne_top nu _) (measure_ne_top nu _)]
        rw [hset, hru, h_emp_dist a, ih, Finset.sum_insert ha]
  have hgood : {ω | gamma ≤ V (sample ω)} = {ω | sample ω ∈ goodSet V gamma} := by
    ext ω
    simp only [Set.mem_ofPred_eq, goodSet, Finset.mem_filter, Finset.mem_univ,
      true_and]
  rw [hgood, hpreim (goodSet V gamma)]

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
/-- **Оценка стационарной массы**: если хорошее множество несёт
стационарную массу ≥ p, то цепь, сэмплированная в стационарности, находит
γ-хорошего кандидата с вероятностью ≥ p. -/
theorem discovery_prob_lower (V : Seq → ℝ) (gamma : ℝ)
    (pi : Seq → ℝ) (sample : Ω → Seq) (p : ℝ)
    (h_emp_fiber : ∀ x : Seq, MeasurableSet {ω | sample ω = x})
    (h_emp_dist : ∀ x, nu.real {ω | sample ω = x} = pi x)
    (hmass : p ≤ ∑ x ∈ goodSet V gamma, pi x) :
    p ≤ nu.real {ω | gamma ≤ V (sample ω)} := by
  rw [discovery_prob_stationary nu V gamma pi sample h_emp_fiber
    h_emp_dist]
  exact hmass

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
/-- **Пол γ для стационарного ожидания**: при неотрицательных
измеренных значениях стационарное ожидание V не меньше γ, умноженного на
вероятность обнаружения — выигрыш обнаружения в точности равен массе хорошего
множества, умноженной на порог. -/
theorem stationary_value_ge (V : Seq → ℝ) (gamma : ℝ) (pi : Seq → ℝ)
    (hV : ∀ x, 0 ≤ V x) (hpinn : ∀ x, 0 ≤ pi x)
    (_hmu : ∑ x, pi x = 1) :
    gamma * (∑ x ∈ goodSet V gamma, pi x) ≤ ∑ x, pi x * V x := by
  have hgood : ∀ x ∈ goodSet V gamma, gamma * pi x ≤ pi x * V x := by
    intro x hx
    have hg : gamma ≤ V x := (Finset.mem_filter.mp hx).2
    have hpx : 0 ≤ pi x := hpinn x
    nlinarith [mul_le_mul_of_nonneg_left hg hpx]
  have hsplit : (∑ x ∈ goodSet V gamma, pi x * V x)
      + (∑ x ∈ Finset.univ.filter fun x => ¬ gamma ≤ V x, pi x * V x)
      = ∑ x : Seq, pi x * V x :=
    Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x => gamma ≤ V x) (fun x => pi x * V x)
  have hleft : gamma * (∑ x ∈ goodSet V gamma, pi x)
      ≤ ∑ x ∈ goodSet V gamma, pi x * V x := by
    calc gamma * (∑ x ∈ goodSet V gamma, pi x)
        = ∑ x ∈ goodSet V gamma, gamma * pi x := by rw [Finset.mul_sum]
      _ ≤ ∑ x ∈ goodSet V gamma, pi x * V x :=
          Finset.sum_le_sum fun x hx => hgood x hx
  have hright : (0 : ℝ) ≤ ∑ x ∈ Finset.univ.filter fun x => ¬ gamma ≤ V x,
      pi x * V x :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hpinn x) (hV x)
  linarith

end Discovery

/-! ## 7. Составной индикатор успеха -/

section Success

variable {Ω : Type*} [MeasurableSpace Ω]
variable (nu : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure nu]

/-- **Составное событие успеха PPT**: S_t = 1 тогда и только тогда, когда
выборка PPT γ-хорошая, верификатор принимает и бюджет соблюдён. События
верификатора/бюджета входят как именованные множества событий (честная
граница: теории верификатора пока нет — тот же пробел, что `GrowthState.verifier`). -/
def pptSuccess (V : Seq → ℝ) (gamma : ℝ) (sample : Ω → Seq)
    (verOK budOK : Set Ω) : Set Ω :=
  {ω | gamma ≤ V (sample ω)} ∩ (verOK ∩ budOK)

/-- Событие «верификатор отклоняет хорошее»: выборка хорошая, но
верификатор её не пропустил (ложное отрицание стадии проверки). -/
def pptRejectGood (V : Seq → ℝ) (gamma : ℝ) (sample : Ω → Seq)
    (verOK : Set Ω) : Set Ω :=
  {ω | gamma ≤ V (sample ω)} ∩ verOKᶜ

/-- Событие превышения бюджета: выборка хорошая и проверенная, но лимит
бюджета превышен. -/
def pptOverrun (V : Seq → ℝ) (gamma : ℝ) (sample : Ω → Seq)
    (budOK : Set Ω) : Set Ω :=
  {ω | gamma ≤ V (sample ω)} ∩ budOKᶜ

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
/-- **Разложение составного успеха оценкой объединения**: событие
обнаружения (хорошей выборки) содержится в объединении события успеха,
события «верификатор отклоняет хорошее» и события превышения бюджета —
отсюда Pr[good] ≤ Pr[S=1] + Pr[reject-good] + Pr[overrun]. Честно и
явно: каждый способ, которым хорошая выборка не становится успехом, —
один из двух именованных каналов провала. -/
theorem pptSuccess_union_bound (V : Seq → ℝ) (gamma : ℝ) (sample : Ω → Seq)
    (verOK budOK : Set Ω) :
    nu.real {ω | gamma ≤ V (sample ω)}
      ≤ nu.real (pptSuccess V gamma sample verOK budOK)
        + nu.real (pptRejectGood V gamma sample verOK)
        + nu.real (pptOverrun V gamma sample budOK) := by
  have hsub : {ω | gamma ≤ V (sample ω)}
      ⊆ pptSuccess V gamma sample verOK budOK
          ∪ (pptRejectGood V gamma sample verOK
            ∪ pptOverrun V gamma sample budOK) := by
    intro ω hω
    by_cases hv : ω ∈ verOK
    · by_cases hb : ω ∈ budOK
      · exact Or.inl ⟨hω, hv, hb⟩
      · exact Or.inr (Or.inr ⟨hω, hb⟩)
    · exact Or.inr (Or.inl ⟨hω, hv⟩)
  have h1 := measureReal_mono hsub
    (measure_ne_top nu (pptSuccess V gamma sample verOK budOK
      ∪ (pptRejectGood V gamma sample verOK
        ∪ pptOverrun V gamma sample budOK)))
  have key : ∀ A B : Set Ω, nu.real (A ∪ B) ≤ nu.real A + nu.real B := by
    intro A B
    have hu := measure_union_le (μ := nu) A B
    have htop : (nu A + nu B) ≠ ⊤ := by
      rw [ENNReal.add_ne_top]
      exact ⟨measure_ne_top nu A, measure_ne_top nu B⟩
    have h2 := (ENNReal.toReal_le_toReal (measure_ne_top nu (A ∪ B)) htop).mpr hu
    simp only [
      ENNReal.toReal_add (measure_ne_top nu A) (measure_ne_top nu B)] at h2
    exact h2
  have h3 := key (pptSuccess V gamma sample verOK budOK)
    (pptRejectGood V gamma sample verOK
      ∪ pptOverrun V gamma sample budOK)
  have h4 := key (pptRejectGood V gamma sample verOK)
    (pptOverrun V gamma sample budOK)
  linarith

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: задокументированная посылка API
/-- **Оценка снизу составного успеха через оценку объединения** (честная
составная форма): если хорошее множество несёт стационарную массу ≥ p, то
Pr[S_t = 1] ≥ p − Pr[верификатор отклоняет хорошую выборку]
− Pr[превышение бюджета на хорошей выборке]. -/
theorem pptSuccess_lower (V : Seq → ℝ) (gamma : ℝ) (sample : Ω → Seq)
    (verOK budOK : Set Ω) (p : ℝ)
    (hmass : p ≤ nu.real {ω | gamma ≤ V (sample ω)}) :
    p - nu.real (pptRejectGood V gamma sample verOK)
      - nu.real (pptOverrun V gamma sample budOK)
      ≤ nu.real (pptSuccess V gamma sample verOK budOK) := by
  have hub := pptSuccess_union_bound nu V gamma sample verOK budOK
  linarith

end Success

end PPT
end Hagi.Discovery

namespace Hagi
export Hagi.Discovery (vecMul)
end Hagi
