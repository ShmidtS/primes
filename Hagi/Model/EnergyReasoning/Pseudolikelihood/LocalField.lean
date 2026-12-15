/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Math.Info.InfoCore
import Hagi.Core.Concat
import Hagi.Energy.PairwiseCategorical
import Hagi.Optimization.InexactContraction
import Hagi.Energy.SingleCellDescent
import Mathlib.Tactic
import Hagi.Runtime.BF16Delta
import Hagi.Probability.MirrorHedgeMWU
import Hagi.Cert.Core
import Hagi.Cert.StepGen
import Hagi.Probability.Concentration
import Hagi.Model.CEGradient
import Hagi.Probability.FiniteFamilyConfidence
import Hagi.Model.EnergyReasoning.Pseudolikelihood.Core

set_option linter.style.header false
/-!
# Разреженное локальное поле: суммы по соседям и подсчёт операций

Заявленное преимущество ЛОКАЛЬНЫХ (разреженных) связей по флопам,
превращённое в теоремы. Плотное `localField`
`L_i(a) = B i a + Σ_{j ≠ i} K i j a (y j)` суммирует по ВСЕМ недиагональным
ячейкам; когда связь `K` НОСИТЕЛЬНО опирается на множества соседей
`N : ι → Finset ι` (`j ∉ N i → K i j a b = 0`), суммирование только по
`N i` вычисляет В ТОЧНОСТИ то же поле, а тождество дельты одной ячейки
компонуется без изменений. Преимущество по стоимости — формальное
ℕ-неравенство: разреженная работа `(N i).card · (card α)²` ≤ плотная работа
`card(univ \ {i}) · (card α)²`, СТРОГО при собственном подмножестве соседей
— подсчёт Finset, а НЕ схема сложности.

* `couplingSupportedOn` — носитель в форме посылки: `K` обращается в ноль вне
   множеств соседей (на уровне функции, все четыре аргумента связи).
* `sparseLocalField` — поле, ограниченное соседями:
   `B i a + Σ_{j ∈ N i}, K i j a (y j)`.
* `sparse_neighbours_subset` — отсутствие само-соседа (`i ∉ N i`) даёт
   `N i ⊆ univ \ {i}` ДОСЛОВНО: разреженное разбиение уважает
   соглашение об упорядоченных парах (недиагональность, `1/2` снаружи в энергии;
   поле одностороннее и не создаёт/не уничтожает диагональный элемент).
* `sparse_localField_eq_dense` — при носителе и
   отсутствии само-соседа разреженное поле РАВНО плотному `localField`:
   нулевые связи ничего не дают (`Finset.sum_subset`).
* `sparse_update_energy_delta_eq` — при симметричном `K` точная
   дельта энергии одной ячейки есть разность РАЗРЕЖЕННЫХ полей —
 `single_cell_move_energy_delta_symm` в композиции (цитируется, не
   перепроверяется) через указанную эквивалентность.
* `neighbour_card_le` — `(N i).card ≤ Fintype.card ι`
  (`Finset.subset_univ`): не более всех ячеек.
* `localField_dense_work` / `localField_sparse_work` — произведения работы в ℕ
  products `card(univ \ {i}) · (card α)²` / `(N i).card · (card α)²`
  (форма Σ_{j ∈ N i} card α² как одно произведение; на каждое значение `a` поле
  читает card записей связи).
* `localField_op_count_le` — `N i ⊆ univ \ {i}` ⇒ разреженная
   работа ≤ плотная работа.
* `localField_op_count_lt` — СТРОГО при собственном подмножестве соседей
  и `0 < card α` (необходимо: пустой тип значений обнуляет оба
  произведения): формальное преимущество локальных связей по флопам.
* `sparse_support_of_symmetric` — симметричное `K` + носитель ⇒ транспонированная
   сторона тоже обращается в ноль (`i ∉ N j → K i j a b = 0`): симметричное
  хранение не может протащить ненулевую запись вне множеств соседей.

## Честные границы

* Подсчёты операций — подсчёты ПРОИЗВЕДЕНИЙ в ℕ (чтений записей на значение поля);
   НИКАКОЙ асимптотики, никакой машинной модели арифметики — `localField_sparse_work`
  есть ОПРЕДЕЛЕНИЕ модели работы, а теоремы — о произведениях.
* Носитель — в форме ПОСЫЛКИ: носитель данных поставляет `N`; ни одна теорема не утверждает,
  что произвольный `K` допускает малое `N` (это модельное предположение
  за разреженными связями, а не результат).
* Для конструктивно симметризованного ядра (`both directed edges in
   every entry` `attentionCoupling` recipe) носитель направленных частей
  даёт носитель ядра на множествах формы `N i ∪ N j`;
  это замечание — документация, а не теорема здесь.
-/

namespace Hagi.Model.EnergyReasoning

open Hagi.Energy (localField pairwiseEnergy single_cell_move_energy_delta_symm)

section Definitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Носитель связи в форме посылки: `K i j` обращается в ноль на каждой паре
аргументов, когда `j` вне множества соседей `N i`
(модельное предположение за разреженными связями). -/
def couplingSupportedOn (N : ι → Finset ι) (K : ι → ι → α → α → ℝ) : Prop :=
  ∀ i j a b, j ∉ N i → K i j a b = 0

/-- Локальное поле, ограниченное соседями (разреженное):
`B i a + Σ_{j ∈ N i}, K i j a (y j)` — сумма ТОЛЬКО по множеству
соседей, а не по всем недиагональным ячейкам. -/
noncomputable def sparseLocalField (N : ι → Finset ι)
    (B : ι → α → ℝ) (K : ι → ι → α → α → ℝ)
    (y : ι → α) (i : ι) (a : α) : ℝ :=
  B i a + ∑ j ∈ N i, K i j a (y j)

/-- Плотная работа на ячейку (определение модели работы): чтение каждой
недиагональной записи связи для одного значения поля стоит
`card(univ \ {i}) · (card α)²` чтений записей (считывание всех пар α²
для Σ-формы задачи, упакованное как одно произведение в ℕ). -/
def localField_dense_work (α : Type*) [Fintype α] (i : ι) : ℕ :=
  (Finset.univ \ ({i} : Finset ι)).card * (Fintype.card α) ^ 2

/-- Разреженная работа на ячейку (определение модели работы): сумма по соседям
стоит `(N i).card · (card α)²` чтений записей — форма Σ_{j ∈ N i} card α²
как одно произведение в ℕ. -/
def localField_sparse_work (α : Type*) [Fintype α]
    (N : ι → Finset ι) (i : ι) : ℕ :=
  (N i).card * (Fintype.card α) ^ 2

end Definitions

section Equivalence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Отсутствие само-соседа (`∀ i, i ∉ N i`) помещает каждое множество соседей
внутрь плотной недиагональной части `univ \ {i}` ДОСЛОВНО
(соглашение об упорядоченных парах; поле одностороннее; разреженное разбиение
не создаёт и не уничтожает диагональный элемент). -/
theorem sparse_neighbours_subset (N : ι → Finset ι)
    (hN : ∀ i, i ∉ N i) (i : ι) : N i ⊆ Finset.univ \ {i} := by
  intro j hj
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
  by_contra hji
  rw [hji] at hj
  exact absurd hj (hN i)

omit [Fintype α] [DecidableEq α] in
/-- При носителе связи и отсутствии само-соседа РАЗРЕЖЕННОЕ
поле РАВНО плотному `localField`: нулевые связи ничего не дают
(`Finset.sum_subset` по `N i ⊆ univ \ {i}`). -/
theorem sparse_localField_eq_dense (N : ι → Finset ι)
    (B : ι → α → ℝ) (K : ι → ι → α → α → ℝ) (y : ι → α)
    (hs : couplingSupportedOn N K) (hN : ∀ i, i ∉ N i)
    (i : ι) (a : α) :
    sparseLocalField N B K y i a = localField B K y i a := by
  rw [sparseLocalField, localField]
  congr 1
  exact Finset.sum_subset (sparse_neighbours_subset N hN i)
    (fun j _ hj => hs i j a (y j) hj)

omit [Fintype α] [DecidableEq α] in
/-- При симметричном `K` точная дельта одноячеечного хода
ПЛОТНОЙ попарной энергии есть разность РАЗРЕЖЕННЫХ полей —
`single_cell_move_energy_delta_symm` в композиции (цитируется, не перепроверяется)
через `sparse_localField_eq_dense`. -/
theorem sparse_update_energy_delta_eq (N : ι → Finset ι)
    (B : ι → α → ℝ) (K : ι → ι → α → α → ℝ)
    (hK : ∀ i j a b, K i j a b = K j i b a) (y : ι → α)
    (hs : couplingSupportedOn N K) (hN : ∀ i, i ∉ N i)
    (i : ι) (a : α) :
    pairwiseEnergy B K (Function.update y i a) - pairwiseEnergy B K y
      = sparseLocalField N B K y i a
        - sparseLocalField N B K y i (y i) := by
  rw [single_cell_move_energy_delta_symm B K hK y i a,
    sparse_localField_eq_dense N B K y hs hN i a,
    sparse_localField_eq_dense N B K y hs hN i (y i)]

end Equivalence

section OpCount

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq ι] in
/-- Число соседей не превосходит полного числа ячеек
(`Finset.subset_univ` + `card_le_card`): не более всех ячеек. -/
theorem neighbour_card_le (N : ι → Finset ι) (i : ι) :
    (N i).card ≤ Fintype.card ι :=
  Finset.card_le_card (Finset.subset_univ (N i))

omit [DecidableEq α] in
/-- Оценка числа операций: при `N i` внутри недиагонали
произведение РАЗРЕЖЕННОЙ работы ≤ произведение ПЛОТНОЙ работы (монотонность card в Finset
при общем множителе `(card α)²`). -/
theorem localField_op_count_le (N : ι → Finset ι)
    (hN : ∀ i, i ∉ N i) (i : ι) :
    localField_sparse_work α N i ≤ localField_dense_work α i := by
  unfold localField_sparse_work localField_dense_work
  exact Nat.mul_le_mul_right _
    (Finset.card_le_card (sparse_neighbours_subset N hN i))

omit [DecidableEq α] in
/-- СТРОГОЕ преимущество по числу операций: СОБСТВЕННОЕ подмножество соседей
(`N i ⊂ univ \ {i}`) при `0 < card α` даёт строго меньше работы, чем
плотное поле. Посылка `0 < card α` НЕОБХОДИМА, а не
декоративна: пустой тип значений обнуляет оба произведения. -/
theorem localField_op_count_lt (N : ι → Finset ι) (i : ι)
    (hsub : N i ⊂ Finset.univ \ {i}) (hα : 0 < Fintype.card α) :
    localField_sparse_work α N i < localField_dense_work α i := by
  unfold localField_sparse_work localField_dense_work
  have hcard : (N i).card < (Finset.univ \ {i} : Finset ι).card :=
    Finset.card_lt_card hsub
  have hα2 : 0 < (Fintype.card α) ^ 2 := by positivity
  exact (Nat.mul_lt_mul_right hα2).mpr hcard

end OpCount

section SymmetricStorage

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] in
/-- Симметричное `K` + носитель переносятся на ТРАНСПОНИРОВАННУЮ сторону:
`i ∉ N j → K i j a b = 0` (через `K i j a b = K j i b a` и носитель в
`(j, i)`). Симметричное хранение не может протащить ненулевую запись связи
вне множеств соседей. -/
theorem sparse_support_of_symmetric (N : ι → Finset ι)
    (K : ι → ι → α → α → ℝ)
    (hK : ∀ i j a b, K i j a b = K j i b a)
    (hs : couplingSupportedOn N K)
    (i j : ι) (a b : α) (h : i ∉ N j) : K i j a b = 0 := by
  rw [hK i j a b]
  exact hs j i b a h

end SymmetricStorage

/-! ## Fin 4 anchor (2 of 3 neighbours; sparse = dense; 8 < 12) -/

section Carrier

open Hagi.Energy

-- -- Ячейка 0 имеет ровно 2 из 3 возможных соседей.
private def Nex : Fin 4 → Finset (Fin 4) :=
  fun i => if i = 0 then {1, 3} else ∅

-- -- Связь с носителем на N (записи вне носителя равны 0).
private noncomputable def Kex4 : Fin 4 → Fin 4 → Bool → Bool → ℝ :=
  fun i j a b => if j ∈ Nex i && a && b then (i : ℝ) + (j : ℝ) + 1 else 0

private def Bex4 : Fin 4 → Bool → ℝ := fun i a => if a then (i : ℝ) + 1 else 0
private def yex4 : Fin 4 → Bool := fun i => i % 2 == 0

private theorem carrier_supported : couplingSupportedOn Nex Kex4 := by
  intro i j a b hj
  by_cases h0 : i = 0
  · subst h0
    simp [Nex] at hj
    simp [Nex, Kex4, hj]
  · simp [Nex, h0, Kex4]

private theorem carrier_no_self : ∀ i, i ∉ Nex i := by
  intro i
  by_cases h0 : i = 0
  · subst h0; decide
  · simp [Nex, h0]

/-- Проверка непустоты/эквивалентности: на носителе разреженное поле равно
плотному полю для каждой ячейки и значения. -/
example (i : Fin 4) (c : Bool) :
    sparseLocalField Nex Bex4 Kex4 yex4 i c
      = localField Bex4 Kex4 yex4 i c :=
  sparse_localField_eq_dense Nex Bex4 Kex4 yex4 carrier_supported
    carrier_no_self i c

/-- Проверка непустоты: ячейка 0 имеет 2 соседей, 3 недиагональные ячейки;
работа Bool на значение `(card α)² = 4`: разреженная `2·4 = 8 < 12 = 3·4`
плотная (decide). -/
example : localField_sparse_work Bool Nex 0
    < localField_dense_work Bool (0 : Fin 4) := by
  decide

end Carrier

end Hagi.Model.EnergyReasoning

set_option linter.style.header false

/-!
# Мосты числовой ошибки: защищённый спуск энергии при шуме локального поля

Вычисленные решателем CRAM локальные
поля `L̂_i` (например, округлённые до BF16 вычисления) несут ошибку на значение
`|L̂_i(a) − L_i(a)| ≤ ε`. Этот файл перекидывает мост от этой числовой посылки к
спуску в точной арифметике из `Hagi.Energy.SingleCellDescent`:

* `guarded_energy_delta_error` — ошибка дельты энергии не более
   `2ε`: дельта одной ячейки `Δ = E(y^{i←a}) − E(y)` равна
  `L_i(a) − L_i(y_i)` (симметричное `K`) и включает ДВА вычисления
   поля, каждое ±ε; константа `2ε` ТОЧНА (оба возмущения
  в одном направлении дают ровно `2ε` — оценка только через `ε` была бы
  ошибкой одного вычисления).
* `guarded_energy_delta` — гейт КОРРЕКТЕН: вычисленный запас улучшения
   `2ε < L̂_i(y_i) − L̂_i(a)` ⇒ ИСТИННАЯ энергия строго
  убывает (устойчивый к шуму строгий спуск; приём только когда
  запас перекрывает полные `2ε` люфта).
* `localField_visibleBiasWithZ` — сдвиг смещения при замороженном z добавляет
   константу `zc i` к каждому значению локального поля (шов композиции).
* `guarded_greedy_strict_drop` — композиция защищённого приёма
  с `Hagi.Energy.strict_drop_of_positive_margin` в двухфазной
  установке с замороженным z (`visibleBiasWithZ`): повышает точный спуск
  в точной арифметике до устойчивого к шуму спуска. СОВМЕСТНЫЕ обновления `(z, y)`
  остаются ЗАПРЕЩЁННЫМИ двухфазным протоколом.
* `latent_update_degree_zero_exact_after_one` /
   `latent_update_degree_zero_one_step_is_fixed` — вырожденный случай `Δ = 0`
   (все окрестности пусты): латентное обновление — постоянное
  отображение, а потому ТОЧНО после одного шага; каждый старт достигает
  неподвижной точки за один шаг. `LatentEnergy.latent_iterate_err_bound`
  требует `0 < Δ` (повторно используемый `inexact_contraction_bound` нуждается в
  коэффициенте из `(0,1)`), поэтому вырожденный случай — ОТДЕЛЬНАЯ теорема —
  не скрытая, не смешиваемая с асимптотическим полом
  `ε_round/(1−q)`, который существует только при настоящем сжатии.

## Честные границы (оба направления гейта)

Приём корректен (доказано). ОТКАЗ не несёт информации: вычисленный
запас `≤ 2ε` может возникнуть, когда истинный запас строго
положителен — гейт консервативно отклоняет ИСТИННОЕ падение (свидетель
ниже: `ε = 1`, истинный запас `2`, вычисленный запас `0`). Решатель
может поэтому застрять ниже шумового пола `2ε`; это цена
корректности, сформулированная, а не скрытая.

## Конкретизация посылки ε для BF16 (отображение, без повторного доказательства)

Посылка ε конкретизируется относительно СУЩЕСТВУЮЩЕЙ модели округления до ближайшего BF16
из `Hagi.Runtime.BF16Delta`: для значения `x` в нормальном диапазоне
`2⁻¹²⁶ ≤ |x| ≤ 2¹²⁷` и ближайшего кода `c`
`abs_sub_le_of_isNearest_normal` даёт `|decode c − x| ≤ 2⁻⁸ · |x|`
над точным рациональным носителем. Рецепт конкретизации: взять
`L̂ i a = (decode c(i,a) : ℝ)` с каждым `c(i,a)`, выбранным как ближайшее в
нормальном диапазоне, и положить АБСОЛЮТНУЮ оценку посылки
`ε = 2⁻⁸ · max_b |L i b|` (привести оценку на значение через `Rat.cast_le`);
тогда гейт принимает ровно когда вычисленный запас превосходит
`2⁻⁷ · max_b |L i b|`. Переход от относительной оценки к абсолютной
записан как рецепт (повторное использование, не переопределение); ниже нормального диапазона
относительная оценка действительно не выполняется (см. свидетель кругового прохода BF16),
и посылка ε там не утверждается.
-/

namespace Hagi.Model.EnergyReasoning

open Hagi.Energy (localField pairwiseEnergy strict_drop_of_positive_margin)

/-! ## Guarded local-field margins -/
section Guard

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*}

/-- **`guarded_energy_delta_error`** — вычисленная дельта
энергии одной ячейки `Δ̂ = L̂_i(a) − L̂_i(y_i)` приближает ИСТИННУЮ
дельту `Δ = E(y^{i←a}) − E(y)` в пределах `2ε`: дельта включает ДВА вычисления
поля (`L̂ i a` и `L̂ i (y i)`), каждое в пределах `ε` от точного
локального поля (симметричное `K` — точная дельта есть разность односторонних
`localField`; БЕЗ симметрии дельта использует симметризованное
поле, и посылки только о `localField` для её оценки НЕ ХВАТИЛО бы).
Константа `2ε` точна. -/
theorem guarded_energy_delta_error (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ) (hK : ∀ i j a b, K i j a b = K j i b a)
    (y : ι → α) (i : ι) (a : α) (Lhat : ι → α → ℝ) (ε : ℝ) (_hε : 0 ≤ ε)
    (herr : ∀ b, |Lhat i b - localField B K y i b| ≤ ε) :
    |(Lhat i a - Lhat i (y i))
      - (pairwiseEnergy B K (Function.update y i a) - pairwiseEnergy B K y)|
      ≤ 2 * ε := by
  have hd := Hagi.Energy.single_cell_move_energy_delta_symm B K hK y i a
  have h1 := abs_le.mp (herr a)
  have h2 := abs_le.mp (herr (y i))
  rw [hd]
  have key : (Lhat i a - Lhat i (y i))
      - (localField B K y i a - localField B K y i (y i))
      = (Lhat i a - localField B K y i a)
        - (Lhat i (y i) - localField B K y i (y i)) := by ring
  rw [key, abs_le]
  constructor <;> linarith

/-- **`guarded_energy_delta`** — гейт КОРРЕКТЕН: если
ВЫЧИСЛЕННЫЙ запас улучшения перекрывает полный шумовой люфт,
`2ε < L̂_i(y_i) − L̂_i(a)`, то ИСТИННАЯ энергия строго убывает.
Отказ (`margin ≤ 2ε`) не несёт информации — см. свидетель
ниже: гейт может консервативно отклонить истинное падение. -/
theorem guarded_energy_delta (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ) (hK : ∀ i j a b, K i j a b = K j i b a)
    (y : ι → α) (i : ι) (a : α) (Lhat : ι → α → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (herr : ∀ b, |Lhat i b - localField B K y i b| ≤ ε)
    (hguard : 2 * ε < Lhat i (y i) - Lhat i a) :
    pairwiseEnergy B K (Function.update y i a) < pairwiseEnergy B K y := by
  have hb := abs_le.mp
    (guarded_energy_delta_error B K hK y i a Lhat ε hε herr)
  have hd := Hagi.Energy.single_cell_move_energy_delta_symm B K hK y i a
  linarith

/-- Честный свидетель отказа (указаны ОБА направления): вычисленный
запас `≤ 2ε` может сосуществовать со строго положительным ИСТИННЫМ запасом —
корректный гейт консервативно отклоняет настоящее падение (здесь: истинный запас
`2`, вычисленный запас `0`, `ε = 1`). Застревание ниже шумового пола
`2ε` возможно; это цена корректности. -/
example : ∃ lhatHi lhatLo lHi lLo ε : ℝ, 0 ≤ ε ∧ 0 < lHi - lLo ∧
    |lhatHi - lHi| ≤ ε ∧ |lhatLo - lLo| ≤ ε ∧ lhatHi - lhatLo ≤ 2 * ε := by
  refine ⟨1, 1, 2, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

end Guard

/-! ## Frozen-z composition (two-phase protocol) -/
section FrozenZ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*}

/-- **`localField_visibleBiasWithZ`** — сдвиг смещения при замороженном z добавляет
КОНСТАНТУ `zc i` к каждому значению локального поля ячейки `i` (независимо
от кандидата `a`): шов композиции между двухфазным
протоколом и аппаратом локального поля. -/
theorem localField_visibleBiasWithZ (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ) (zc : ι → ℝ) (y : ι → α) (i : ι) (a : α) :
    localField (visibleBiasWithZ B zc) K y i a
      = localField B K y i a + zc i := by
  unfold localField visibleBiasWithZ
  ring

/-- **`guarded_greedy_strict_drop`** — (композиция с
`strict_drop_of_positive_margin`) защищённый приём в двухфазной
установке с замороженным z: вычисленные поля энергии со замороженным смещением
`pairwiseEnergy (visibleBiasWithZ B zc) K` с запасом, перекрывающим `2ε`,
дают СТРОГОЕ падение той ИСТИННОЙ энергии. Это повышает спуск
в точной арифметике до устойчивого к шуму спуска. Посылка замороженного `z`
структурна: совместные обновления `(z, y)` остаются запрещёнными —
z-шаг посреди спуска меняет смещение и обесценивает тождество дельты. -/
theorem guarded_greedy_strict_drop (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ) (hK : ∀ i j a b, K i j a b = K j i b a)
    (zc : ι → ℝ) (y : ι → α) (i : ι) (a : α) (Lhat : ι → α → ℝ)
    (ε : ℝ) (hε : 0 ≤ ε)
    (herr : ∀ b, |Lhat i b - localField (visibleBiasWithZ B zc) K y i b| ≤ ε)
    (hguard : 2 * ε < Lhat i (y i) - Lhat i a) :
    pairwiseEnergy (visibleBiasWithZ B zc) K (Function.update y i a)
      < pairwiseEnergy (visibleBiasWithZ B zc) K y :=
  guarded_energy_delta (visibleBiasWithZ B zc) K hK y i a Lhat ε hε herr hguard

end FrozenZ

/-! ## Latent Δ = 0 degenerate case -/
section LatentZero

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **`latent_update_degree_zero_exact_after_one`** — при
`Δ = 0` (все окрестности пусты) латентное обновление есть ПОСТОЯННОЕ
отображение `1[i = G]/m`, а потому точно после ОДНОГО шага — ни коэффициента сжатия,
ни асимптотического пола `ε_round/(1−q)` (этот пол принадлежит настоящему
сжатию с `0 < Δ`; см. `LatentEnergy.latent_iterate_err_bound`
и `Hagi.Optimization.inexact_contraction_bound`, которые ТРЕБУЮТ
`0 < Δ`). Отдельная теорема, а не протаскиваемый частный случай. -/
theorem latent_update_degree_zero_exact_after_one (N : ι → Finset ι)
    (m : ℝ) (G : ι) (hN : ∀ i, N i = ∅) (z : ι → ℝ) :
    latentUpdate N m G (latentUpdate N m G z) = latentUpdate N m G z := by
  funext i
  simp [latentUpdate, hN i]

/-- **`latent_update_degree_zero_one_step_is_fixed`** — каждый старт
достигает ТОЙ самой неподвижной точки за один шаг (значение постоянного отображения):
ошибка итераты при `Δ = 0` в точности ноль после одного шага для любой неподвижной
точки `zstar`. -/
theorem latent_update_degree_zero_one_step_is_fixed (N : ι → Finset ι)
    (m : ℝ) (G : ι) (hN : ∀ i, N i = ∅) (zstar z : ι → ℝ)
    (hz : latentUpdate N m G zstar = zstar) :
    latentUpdate N m G z = zstar := by
  funext i
  simpa [latentUpdate, hN i] using congrFun hz i

end LatentZero

end Hagi.Model.EnergyReasoning

set_option linter.style.header false

/-!
# Носитель латентной неподвижной точки и достижимость

Свойства носителя/связности ЛАТЕНТНОЙ
неподвижной точки `z*` отображения `latentUpdate` (носитель `LatentEnergy.lean`,
уравнение неподвижной точки `z* i = (Σ_{j ∈ N i} z* j + 1[i = G])/m`
с симметричной смежностью, оценкой степени `(N i).card ≤ Δ`, `m > Δ`).

Основные результаты:

* `latent_fixed_unique` — единственность неподвижной точки (напрямую из
   `latent_update_contraction`: `‖z − z'‖ ≤ (Δ/m)·‖z − z'‖` с
   `Δ/m < 1` принуждает равенство), повторно используется в `latent_fixed_zero_off_closed`.
* `latent_fixed_nonneg` — единственная неподвижная точка
   неотрицательна: в индексе аргминума инъекция цели `1[i = G] ≥ 0`
   и члены по соседям дают `m·z i ≥ card(N i)·z i`, поэтому
  `(m − card(N i))·z i ≥ 0` с `m > Δ ≥ card` принуждает `z i ≥ 0`.
* `latent_fixed_goal_pos` — член источника цели: `1/m ≤ z* G`.
* `latent_fixed_ge_of_neighbour` — распространение через ребро:
   `i ∈ N j → z* j / m ≤ z* i` (симметрия несущая: она помещает `j`
   в `N i`; неотрицательность обрабатывает остальные члены по соседям).
* `LatentPath` — индуктивная достижимость из цели по
   отношению соседства (длина пути = число рёбер).
* `latent_fixed_pos_of_reachable` — если `LatentPath N G i k`,
   то `(1/m)^(k+1) ≤ z* i`, в частности `0 < z* i`: положительность
   распространяется из цели вдоль каждого пути.
* `latent_fixed_upper_bound` — глобальная sup-оценка `z* i ≤ 1/(m − Δ)`
   (зеркальный аргумент аргмакса к аргументу неотрицательности).
* `latent_fixed_zero_off_closed` — на множестве `C'`, замкнутом
   относительно соседей (`∀ i ∈ C', N i ⊆ C'`), без цели
  (`∀ i ∈ C', i ≠ G`), неподвижная точка обращается в ноль: кусок `z*`, равный 0 на C',
  снова неподвижная точка (замкнутость для `i ∈ C'`; СИММЕТРИЯ для
  `i ∉ C'` — сосед в `C'` втянул бы `i` в `C'`), и
  `latent_fixed_unique` возвращает его обратно на `z*`.

## Честные границы

* НИКАКОЙ верхней оценки ЗАТУХАНИЯ по расстоянию (`z* i ≤ z_G/m^k · const`)
  не утверждается: для неё нужна структура графа сверх ограниченности степени (`z i`
  получает вклады от ВСЕХ своих соседей, поэтому рёбра вне пути
  ломают чистую оценку затухания по пути). Доказуемое общее утверждение —
  глобальная sup-оценка `1/(m − Δ)` (см. `latent_fixed_upper_bound`);
  имя `latent_fixed_decay_upper` не существует. Честность важнее полноты.
* Все теоремы — о НЕПОДВИЖНОЙ ТОЧКЕ `latentUpdate` (она существует
   и единственна по теореме Банаха из `LatentEnergy.lean`); утверждений об итератах
  здесь не дублируется (см. `latent_iterate_err_bound` там).

Числовой якорь (берётся из замороженной фикстуры `LatentEnergy.lean`):
`zstar4 = ![21/55, 8/55, 3/55, 1/55]` на пути `Fin 4` при
`m = 3`, `G = 0`: все элементы положительны, `(1/3)^4 = 1/81 ≤ 1/55`
(достижимость на расстоянии 3), `21/55 ≤ 1 = 1/(3 − 2)` (верхняя оценка).
-/

namespace Hagi.Model.EnergyReasoning

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Uniqueness and nonnegativity -/
section Support

/-- **`latent_fixed_unique`** — две неподвижные точки латентного обновления
совпадают (прямое следствие ℓ∞-сжатия
`latent_update_contraction` с коэффициентом `Δ/m < 1`). -/
theorem latent_fixed_unique (N : ι → Finset ι) (m : ℝ) (G : ι)
    {Δ : ℕ} (hΔ : ∀ i, (N i).card ≤ Δ) (hm : (Δ : ℝ) < m)
    (z z' : ι → ℝ)
    (hz : latentUpdate N m G z = z) (hz' : latentUpdate N m G z' = z') : z = z' := by
  by_contra hne
  have hm0 : 0 < m := by
    have : (0:ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg _; linarith
  have h := latent_update_contraction N m G hΔ hm z z'
  rw [hz, hz'] at h
  have h0 : 0 < ‖z - z'‖ := norm_pos_iff.mpr (fun h0 => hne (sub_eq_zero.mp h0))
  have hlt : ((Δ : ℝ) / m) * ‖z - z'‖ < ‖z - z'‖ := by
    have e : ((Δ : ℝ) / m) * ‖z - z'‖ < (m / m) * ‖z - z'‖ :=
      mul_lt_mul_of_pos_right (div_lt_div_iff_of_pos_right hm0 |>.mpr (by linarith)) h0
    rw [div_self (ne_of_gt hm0), one_mul] at e
    exact e
  linarith

/-- **`latent_fixed_nonneg`** — при `m > Δ` любая неподвижная точка
латентного обновления неотрицательна (аргумент минимума: в индексе аргминума
`m·z i = Σ_{N i} z j + 1[i = G] ≥ card(N i)·z i`, и
`m − card(N i) > 0`, так как `card ≤ Δ < m`). -/
theorem latent_fixed_nonneg (N : ι → Finset ι) (m : ℝ) (G : ι)
    {Δ : ℕ} (hΔ : ∀ i, (N i).card ≤ Δ) (hm : (Δ : ℝ) < m)
    (zstar : ι → ℝ) (hz : latentUpdate N m G zstar = zstar) :
    ∀ i, 0 ≤ zstar i := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨i₀, hi₀⟩ := hcon
  obtain ⟨i, -, hile⟩ := Finset.exists_min_image Finset.univ zstar ⟨i₀, by simp⟩
  have hmin : ∀ j, zstar i ≤ zstar j := fun j => hile j (Finset.mem_univ j)
  have hm0 : 0 < m := by
    have : (0:ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg _; linarith
  have hfix : zstar i = (∑ j ∈ N i, zstar j + (if i = G then (1:ℝ) else 0)) / m :=
    (congrFun hz i).symm
  have hsumge : ((N i).card : ℝ) * zstar i ≤ ∑ j ∈ N i, zstar j := by
    have e1 : ∑ j ∈ N i, zstar i = ((N i).card : ℝ) * zstar i := by
      rw [Finset.sum_const]; simp
    calc ((N i).card : ℝ) * zstar i = ∑ j ∈ N i, zstar i := e1.symm
      _ ≤ ∑ j ∈ N i, zstar j := Finset.sum_le_sum fun j _ => hmin j
  have hind : (0:ℝ) ≤ (if i = G then (1:ℝ) else 0) := by split <;> norm_num
  have hkey : ((N i).card : ℝ) * zstar i ≤ m * zstar i := by
    have e : m * zstar i = ∑ j ∈ N i, zstar j + (if i = G then (1:ℝ) else 0) := by
      rw [hfix]; exact mul_div_cancel₀ _ (ne_of_gt hm0)
    linarith
  have hzineg : zstar i < 0 := lt_of_le_of_lt (hmin i₀) hi₀
  have hpos : (0:ℝ) < m - (N i).card := by
    have hcard : ((N i).card : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ i
    have : (0:ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg _; linarith
  have hfinal : (0:ℝ) ≤ m * zstar i - ((N i).card : ℝ) * zstar i := by linarith
  have hznn : (0:ℝ) ≤ zstar i := by
    have e : m * zstar i - ((N i).card : ℝ) * zstar i
        = (m - ((N i).card : ℝ)) * zstar i := by ring
    rw [e] at hfinal
    exact (mul_nonneg_iff_of_pos_left hpos).mp hfinal
  exact absurd hzineg (not_lt.mpr hznn)

/-- **`latent_fixed_goal_pos`** — член источника цели: `1/m ≤ z* G`
(уравнение неподвижной точки в `G` читается `m·z* G = Σ_{N G} z* j + 1`). -/
theorem latent_fixed_goal_pos (N : ι → Finset ι) (m : ℝ) (G : ι)
    {Δ : ℕ} (hΔ : ∀ i, (N i).card ≤ Δ) (hm : (Δ : ℝ) < m)
    (zstar : ι → ℝ) (hz : latentUpdate N m G zstar = zstar) :
    1 / m ≤ zstar G := by
  have hm0 : 0 < m := by
    have : (0:ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg _; linarith
  have hfix : zstar G = (∑ j ∈ N G, zstar j + (if G = G then (1:ℝ) else 0)) / m :=
    (congrFun hz G).symm
  have e : zstar G = (∑ j ∈ N G, zstar j + 1) / m := by
    rw [hfix]; congr 1; simp
  rw [e, le_div_iff₀ hm0]
  have hsum : (0:ℝ) ≤ ∑ j ∈ N G, zstar j :=
    Finset.sum_nonneg fun j _ => latent_fixed_nonneg N m G hΔ hm zstar hz j
  have hone : (1:ℝ) / m * m = 1 := by field_simp
  linarith

end Support

/-! ## Neighbour propagation and reachability -/
section Reach

/-- **`latent_fixed_ge_of_neighbour`** — распространение через ребро:
`i ∈ N j → z* j / m ≤ z* i`. Симметрия несущая (она помещает `j`
в `N i`); неотрицательность_handle обрабатывает остальные члены по соседям. -/
theorem latent_fixed_ge_of_neighbour (N : ι → Finset ι) (m : ℝ) (G : ι)
    (hNsymm : ∀ i j, j ∈ N i ↔ i ∈ N j)
    {Δ : ℕ} (hΔ : ∀ i, (N i).card ≤ Δ) (hm : (Δ : ℝ) < m)
    (zstar : ι → ℝ) (hz : latentUpdate N m G zstar = zstar)
    {i j : ι} (hn : i ∈ N j) : zstar j / m ≤ zstar i := by
  have hm0 : 0 < m := by
    have : (0:ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg _; linarith
  have hfix : zstar i = (∑ j' ∈ N i, zstar j' + (if i = G then (1:ℝ) else 0)) / m :=
    (congrFun hz i).symm
  have hn' : j ∈ N i := (hNsymm j i).mp hn
  have hnn : ∀ j', (0:ℝ) ≤ zstar j' := latent_fixed_nonneg N m G hΔ hm zstar hz
  have hge : zstar j ≤ ∑ j' ∈ N i, zstar j' :=
    Finset.single_le_sum (f := zstar) (fun j' _ => hnn j') hn'
  have hind : (0:ℝ) ≤ (if i = G then (1:ℝ) else 0) := by split <;> norm_num
  rw [hfix, le_div_iff₀ hm0]
  have hjm : zstar j / m * m = zstar j := by field_simp
  linarith

/-- **`LatentPath`** — индуктивная достижимость из цели `G` по
отношению соседства; индекс в ℕ — длина пути (число
рёбер). -/
inductive LatentPath (N : ι → Finset ι) (G : ι) : ι → ℕ → Prop
  | goal : LatentPath N G G 0
  | step {j i : ι} {k : ℕ} (h : LatentPath N G j k) (hn : i ∈ N j) :
      LatentPath N G i (k + 1)

/-- **`latent_fixed_pos_of_reachable`** — если `i` достижимо
из цели путём длины `k`, то `(1/m)^(k+1) ≤ z* i`; в
частности `0 < z* i`: положительность распространяется из члена источника цели
вдоль каждого пути. -/
theorem latent_fixed_pos_of_reachable (N : ι → Finset ι) (m : ℝ) (G : ι)
    (hNsymm : ∀ i j, j ∈ N i ↔ i ∈ N j)
    {Δ : ℕ} (hΔ : ∀ i, (N i).card ≤ Δ) (hm : (Δ : ℝ) < m)
    (zstar : ι → ℝ) (hz : latentUpdate N m G zstar = zstar) :
    ∀ {i k}, LatentPath N G i k → (1 / m) ^ (k + 1) ≤ zstar i := by
  have hm0 : 0 < m := by
    have : (0:ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg _; linarith
  intro i k hp
  induction hp with
  | goal =>
      simpa using latent_fixed_goal_pos N m G hΔ hm zstar hz
  | @step j i k h hn ih =>
      have h1 := latent_fixed_ge_of_neighbour N m G hNsymm hΔ hm zstar hz hn
      have hexp : (1 / m) ^ (k + 1 + 1) = (1 / m) ^ (k + 1) / m := by
        rw [pow_succ]; field_simp
      rw [hexp, div_le_iff₀ hm0]
      have h2 : m * (zstar j / m) = zstar j := by field_simp
      calc (1 / m) ^ (k + 1) ≤ zstar j := ih
        _ = m * (zstar j / m) := h2.symm
        _ ≤ m * zstar i := mul_le_mul_of_nonneg_left h1 (le_of_lt hm0)
        _ = zstar i * m := by ring

/-- **`latent_fixed_upper_bound`** — глобальная sup-оценка: каждый элемент
неподвижной точки подчиняется `z* i ≤ 1/(m − Δ)` (зеркальный аргумент аргмакса к
аргументу неотрицательности: `m·z_max = Σ + 1[i = G] ≤ Δ·z_max + 1`). Это
доказуемое общее верхнее утверждение; оценка затухания по расстоянию требует
структуры графа сверх ограниченности степени и НЕ утверждается. -/
theorem latent_fixed_upper_bound (N : ι → Finset ι) (m : ℝ) (G : ι)
    {Δ : ℕ} (hΔ : ∀ i, (N i).card ≤ Δ) (hm : (Δ : ℝ) < m)
    (zstar : ι → ℝ) (hz : latentUpdate N m G zstar = zstar) :
    ∀ i, zstar i ≤ 1 / (m - (Δ : ℝ)) := by
  have hm0 : 0 < m := by
    have : (0:ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg _; linarith
  by_contra hcon
  push_neg at hcon
  obtain ⟨i₀, hi₀⟩ := hcon
  obtain ⟨i, -, hile⟩ := Finset.exists_max_image Finset.univ zstar ⟨i₀, by simp⟩
  have hmax : ∀ j, zstar j ≤ zstar i := fun j => hile j (Finset.mem_univ j)
  have hfix : zstar i = (∑ j ∈ N i, zstar j + (if i = G then (1:ℝ) else 0)) / m :=
    (congrFun hz i).symm
  have hcard : ((N i).card : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ i
  have hsumle : ∑ j ∈ N i, zstar j ≤ ((N i).card : ℝ) * zstar i := by
    have e1 : ∑ j ∈ N i, zstar i = ((N i).card : ℝ) * zstar i := by
      rw [Finset.sum_const]; simp
    calc ∑ j ∈ N i, zstar j ≤ ∑ j ∈ N i, zstar i :=
          Finset.sum_le_sum fun j _ => hmax j
      _ = ((N i).card : ℝ) * zstar i := e1
  have hind : (if i = G then (1:ℝ) else 0) ≤ 1 := by split <;> norm_num
  have e : m * zstar i = ∑ j ∈ N i, zstar j + (if i = G then (1:ℝ) else 0) := by
    rw [hfix]; exact mul_div_cancel₀ _ (ne_of_gt hm0)
  have hviol : 1 / (m - (Δ:ℝ)) < zstar i := lt_of_lt_of_le hi₀ (hmax i₀)
  have hgap : (0:ℝ) < m - (Δ : ℝ) := by linarith
  have hnnz : (0:ℝ) ≤ zstar i := latent_fixed_nonneg N m G hΔ hm zstar hz i
  have hcz : ((N i).card : ℝ) * zstar i ≤ ((Δ:ℝ)) * zstar i :=
    mul_le_mul_of_nonneg_right hcard hnnz
  have h1 : ∑ j ∈ N i, zstar j + (if i = G then (1:ℝ) else 0)
      ≤ ((Δ:ℝ)) * zstar i + 1 := by linarith
  have hle : (m - (Δ:ℝ)) * zstar i ≤ 1 := by nlinarith [e, h1]
  have hone : (m - (Δ:ℝ)) * (1 / (m - (Δ:ℝ))) = 1 := by field_simp
  have hlt : (m - (Δ:ℝ)) * (1 / (m - (Δ:ℝ))) < (m - (Δ:ℝ)) * zstar i :=
    mul_lt_mul_of_pos_left hviol hgap
  rw [hone] at hlt
  linarith

end Reach

/-! ## Zero on neighbour-closed goal-free regions -/
section Closed

/-- **`latent_fixed_zero_off_closed`** — если `C'` замкнуто
относительно соседей (`∀ i ∈ C', N i ⊆ C'`) и не содержит цели
(`∀ i ∈ C', i ≠ G`), то неподвижная точка обращается в ноль на `C'`: кусок
`z*` с нулями на `C'` — снова неподвижная точка (замкнутость для
`i ∈ C'`; СИММЕТРИЯ для `i ∉ C'` — сосед в `C'` втянул бы `i`
в `C'`), и `latent_fixed_unique` возвращает его обратно на `z*`. -/
theorem latent_fixed_zero_off_closed (N : ι → Finset ι) (m : ℝ) (G : ι)
    (hNsymm : ∀ i j, j ∈ N i ↔ i ∈ N j)
    {Δ : ℕ} (hΔ : ∀ i, (N i).card ≤ Δ) (hm : (Δ : ℝ) < m)
    (C' : Finset ι)
    (hC : ∀ i ∈ C', N i ⊆ C') (hG : ∀ i ∈ C', i ≠ G)
    (zstar : ι → ℝ) (hz : latentUpdate N m G zstar = zstar) :
    ∀ i ∈ C', zstar i = 0 := by
  set z' : ι → ℝ := fun i => if i ∈ C' then 0 else zstar i with hz'def
  have hfixz' : latentUpdate N m G z' = z' := by
    funext i
    by_cases hmem : i ∈ C'
    · have hsub : ∀ j ∈ N i, z' j = 0 := by
        intro j hj
        simp [hz'def, hC i hmem hj]
      have hsum : ∑ j ∈ N i, z' j = 0 := Finset.sum_eq_zero hsub
      have hind : (if i = G then (1:ℝ) else 0) = 0 := by simp [hG i hmem]
      show (∑ j ∈ N i, z' j + (if i = G then (1:ℝ) else 0)) / m = z' i
      rw [hsum, hind]
      simp [hz'def, hmem]
    · have hnot : ∀ j ∈ N i, z' j = zstar j := by
        intro j hj
        have hnc : j ∉ C' := by
          intro hc
          exact hmem ((hC j hc) ((hNsymm i j).mp hj))
        simp [hz'def, hnc]
      show (∑ j ∈ N i, z' j + (if i = G then (1:ℝ) else 0)) / m = z' i
      have hsum' : ∑ j ∈ N i, z' j = ∑ j ∈ N i, zstar j :=
        Finset.sum_congr rfl hnot
      have hzi : z' i = zstar i := by rw [hz'def]; simp [hmem]
      rw [hsum', hzi]
      exact congrFun hz i
  have heq : z' = zstar := latent_fixed_unique N m G hΔ hm z' zstar hfixz' hz
  intro i hi
  have hz'i : z' i = 0 := by simp [hz'def, hi]
  rw [← heq]
  exact hz'i

end Closed

/-! ## Fixtures and numeric anchors -/
section Fixture

/-- Числовой якорь: каждый элемент замороженной неподвижной точки графа-пути
`zstar4 = ![21/55, 8/55, 3/55, 1/55]` строго положителен. -/
example : ∀ i, (0:ℝ) < zstar4 i := by
  intro i; fin_cases i <;> norm_num [zstar4]

/-- Числовой якорь (достижимость): ячейка `3` на пути на расстоянии `3` от
цели `0` подчиняется `(1/3)^(3+1) = 1/81 ≤ 1/55 = zstar4 3`. -/
example : (1:ℝ) / 3 ^ (3+1) ≤ zstar4 3 := by norm_num [zstar4]

/-- Числовой якорь (верхняя оценка): `zstar4 0 = 21/55 ≤ 1 = 1/(3 − 2)`
(`m = 3`, `Δ = 2`). -/
example : zstar4 0 ≤ 1 / (3 - (2:ℝ)) := by norm_num [zstar4]

/-- **`emptyN2`** — фикстура `Fin 2` с пустой смежностью (якорь
обращения в ноль вне замкнутой области). -/
def emptyN2 : Fin 2 → Finset (Fin 2) := fun _ => ∅

/-- **`zstar2`** — единственная неподвижная точка обновления с пустой смежностью
при `m = 3`, `G = 0`: `![1/3, 0]` (ячейка `1` недостижима и лежит в
замкнутой области без цели `{1}`). -/
noncomputable def zstar2 : Fin 2 → ℝ := fun i => if i = 0 then (1:ℝ)/3 else 0

/-- Numeric anchor: `zstar2` solves the fixed-point equation. -/
example : latentUpdate emptyN2 3 0 zstar2 = zstar2 := by
  funext i; fin_cases i <;> simp [latentUpdate, emptyN2, zstar2]

/-- Числовой якорь (обращение в ноль вне замкнутой области): на замкнутой области без цели
`C' = {1}` неподвижная точка обращается в ноль. -/
example : ∀ i ∈ ({1} : Finset (Fin 2)), zstar2 i = 0 := by
  have hsymm : ∀ i j, j ∈ emptyN2 i ↔ i ∈ emptyN2 j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [emptyN2]
  have hΔ : ∀ i, (emptyN2 i).card ≤ 0 := by
    intro i; fin_cases i <;> simp [emptyN2]
  have hC : ∀ i ∈ ({1} : Finset (Fin 2)), emptyN2 i ⊆ {1} := by
    intro i hi
    have hi1 : i = 1 := by simpa [Finset.mem_singleton] using hi
    rw [hi1]; simp [emptyN2]
  have hG : ∀ i ∈ ({1} : Finset (Fin 2)), i ≠ 0 := by
    intro i hi
    have hi1 : i = 1 := by simpa [Finset.mem_singleton] using hi
    rw [hi1]; simp
  have hfix : latentUpdate emptyN2 3 0 zstar2 = zstar2 := by
    funext i; fin_cases i <;> simp [latentUpdate, emptyN2, zstar2]
  intro i hi
  exact latent_fixed_zero_off_closed emptyN2 3 0 hsymm hΔ (by norm_num) {1}
    hC hG zstar2 hfix i hi

end Fixture

end Hagi.Model.EnergyReasoning

set_option linter.style.header false

/-!
# Связь внимания: звено поля латентное-к-видимому L_ij(z)

Звено CRAM+Z — латентное
состояние `z` связывается с ВИДИМОЙ попарной энергией через ядро связи
с весами внимания K(z), а не только через аддитивное смещение
(аддитивный маршрут — `LatentEnergy.visibleBiasWithZ`, двухфазный
шов — существуют оба, этот файл добавляет мультипликативную
связь через внимание).

Конструкция: при ЗАМОРОЖЕННОМ `z` (двухфазный протокол; `z`
дискретно/заморожено — дифференцируемость по `z` не утверждается), скоры
`s : ι → ι → ℝ` порождают веса внимания softmax
`attentionWeights s i j = exp(s i j) / ∑_k exp(s i k)`, а связь
несёт ОБА направленных ребра в каждой записи:

   `L_ij(a,b) = κ_ij · w_ij · f(a,b) + κ_ji · w_ji · f(b,a)`.

* `attentionWeights_nonneg` / `attentionWeights_le_one` /
   `attentionWeights_sum` — факты симплекса softmax (веса в
   `[0,1]`, суммы строк `1`; посылка `[Nonempty ι]`: для пустого типа индексов
   softmax нет).
* `attention_coupling_symmetric` — `L_ij(a,b) = L_ji(b,a)`
   ПО ПОСТРОЕНИЮ: два направленных вклада в точности обмениваются. Это
   приём верхнего треугольника — оба направленных ребра встроены в
  каждое `L_ij`, поэтому ядро удовлетворяет посылке `hK` БЕЗ
  гипотезы симметрии `κ` или `w`. Числовой якорь Fin 3 ниже использует
  намеренно АСИММЕТРИЧНОЕ `κ`, чтобы поймать любую путаницу ролей индексов.
* `attention_coupling_bounded` — `|L_ij(a,b)| ≤ 2·κmax·fmax`, когда
   `0 ≤ κ ≤ κmax`, `w ∈ [0,1]`, `|f| ≤ fmax`. Константа `2`
  ТОЧНА: два направленных вклада, каждый `≤ κmax·fmax` (свидетель: постоянное `f`
  `±fmax` достигает обоих одновременно).
* `attentionK` — ядро `K(z)` при замороженном `z` (`w = α(·; z)`),
   `attention_K_symmetric` — посылка дословно.
* `frozen_z_field_with_attention` — локальное поле для `K(z)` хорошо
  определено, и аппарат применим при замороженном `z`: ход в
  минимизатор локального поля не увеличивает
  `pairwiseEnergy B (attentionK κ (attentionWeights s) f)`.
* `attention_coupling_field_diff` — дрейф весов `|w1 − w2| ≤ δ`
  (посылка) ⇒ возмущение локального поля
  `≤ |S_i| · 2κmax·fmax·δ`, `S_i = univ \ {i}`.
* `latent_error_couples_field` — составной контракт латентной ошибки
   (В ФОРМЕ ПОСЫЛКИ, честный): `‖z − z*‖ ≤ η` плюс ПОСЫЛКА о липшицевости
  softmax `|w(z) − w(z*)| ≤ L_sm·η` (такая лемма для этого носителя
  не утверждается; `z` заморожено) ограничивает возмущение поля величиной
  `|S_i|·2κmax·fmax·L_sm·η`.
* `latent_attention_guarded_drop` — гейт ПОГЛОЩАЕТ латентную
  ошибку: при `ε := |S_i|·2κmax·fmax·L_sm·η` вычисленный запас
  `2ε < L̂(y_i) − L̂(a)` на полях `K(z)` даёт СТРОГОЕ падение
  ИСТИННОЙ энергии `pairwiseEnergy B (attentionK κ w(z*) f)` — рецепт гейта
  2ε из `guarded_energy_delta`, конкретизированный оценкой
  связи.

## Честные границы

Это только СТРУКТУРНЫЙ мост CRAM+Z. Полная семантика Maze-Hard —
носитель `z*`, достижимость и СОВМЕСТНЫЕ обновления `(z, y)` — остаются
ОТКРЫТЫМИ: совместные обновления по-прежнему запрещены двухфазным протоколом
(z-шаг посреди спуска меняет ядро и обесценивает тождество
дельты; совместной теоремы нет и она не утверждается). Шаг липшицевости
softmax по z — посылка, а не теорема.
-/

namespace Hagi.Model.EnergyReasoning

open Hagi.Energy (localField pairwiseEnergy greedy_single_cell_nonincreasing)

/-! ## Softmax attention weights (z frozen in the scores s) -/
section Weights

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **`attentionWeights`** — вес внимания softmax
`α_ij = exp(s i j) / ∑_k exp(s i k)`; латентное состояние `z` ЗАМОРОЖЕНО
внутри скоров `s` (скоры в форме посылки: `z` дискретно/заморожено,
дифференцируемость по `z` не утверждается). -/
noncomputable def attentionWeights (s : ι → ι → ℝ) (i j : ι) : ℝ :=
  Real.exp (s i j) / ∑ k, Real.exp (s i k)

/-- **`attentionWeights_nonneg`** — веса softmax неотрицательны
(знаменатель — сумма положительных экспонент). -/
theorem attentionWeights_nonneg (s : ι → ι → ℝ) (i j : ι) :
    0 ≤ attentionWeights s i j := by
  have hZ : (0:ℝ) < ∑ k, Real.exp (s i k) :=
    Finset.sum_pos' (fun k _ => (Real.exp_pos (s i k)).le)
      ⟨i, Finset.mem_univ i, Real.exp_pos (s i i)⟩
  exact div_nonneg (Real.exp_nonneg _) (le_of_lt hZ)

/-- **`attentionWeights_le_one`** — каждый вес softmax не более
`1` (числитель — одно слагаемое знаменателя). -/
theorem attentionWeights_le_one (s : ι → ι → ℝ) (i j : ι) :
    attentionWeights s i j ≤ 1 := by
  have hZ : (0:ℝ) < ∑ k, Real.exp (s i k) :=
    Finset.sum_pos' (fun k _ => (Real.exp_pos (s i k)).le)
      ⟨i, Finset.mem_univ i, Real.exp_pos (s i i)⟩
  have hle : Real.exp (s i j) ≤ ∑ k, Real.exp (s i k) :=
    Finset.single_le_sum (fun k _ => (Real.exp_pos (s i k)).le)
      (Finset.mem_univ j)
  unfold attentionWeights
  rw [div_le_iff₀ hZ]
  exact hle.trans_eq (one_mul _).symm

/-- **`attentionWeights_sum`** — строка softmax суммируется в `1`
(посылка `[Nonempty ι]`: на пустом типе индексов знаменатель равен
`0` и softmax нет). -/
theorem attentionWeights_sum (s : ι → ι → ℝ) (i : ι) :
    ∑ j, attentionWeights s i j = 1 := by
  have hZ : (0:ℝ) < ∑ k, Real.exp (s i k) :=
    Finset.sum_pos' (fun k _ => (Real.exp_pos (s i k)).le)
      ⟨i, Finset.mem_univ i, Real.exp_pos (s i i)⟩
  unfold attentionWeights
  rw [← Finset.sum_div, div_self hZ.ne']

end Weights

/-! ## The attention coupling and its constructive symmetry -/
section Coupling

variable {ι : Type*}
variable {α : Type*}

/-- **`attentionCoupling`** — связь через внимание
`L_ij(a,b) = κ_ij·w_ij·f(a,b) + κ_ji·w_ji·f(b,a)`: ОБА направленных
ребра встроены в каждую запись (построение верхнего треугольника);
`w` — функция веса внимания (например,
`attentionWeights s` при замороженном `z`). -/
noncomputable def attentionCoupling (κ w : ι → ι → ℝ) (f : α → α → ℝ)
    (i j : ι) (a b : α) : ℝ :=
  κ i j * w i j * f a b + κ j i * w j i * f b a

/-- **`attention_coupling_symmetric`** — симметрия ПО
ПОСТРОЕНИЮ: `L_ij(a,b) = L_ji(b,a)` — два направленных
вклада в точности обмениваются (add_comm; НЕТ посылки симметрии `κ` или
`w`). Поэтому ядро `attentionK` удовлетворяет посылке
`hK` дословно. -/
theorem attention_coupling_symmetric (κ w : ι → ι → ℝ) (f : α → α → ℝ)
    (i j : ι) (a b : α) :
    attentionCoupling κ w f i j a b = attentionCoupling κ w f j i b a := by
  unfold attentionCoupling
  ring

/-- **`attention_coupling_bounded`** — при `0 ≤ κ ≤ κmax`, весах
в `[0,1]` (факты softmax) и `|f| ≤ fmax`:
`|L_ij(a,b)| ≤ 2·κmax·fmax`. Константа `2` ТОЧНА — два
направленных вклада, каждый `≤ κmax·fmax`. -/
theorem attention_coupling_bounded (κ w : ι → ι → ℝ) (f : α → α → ℝ)
    {κmax fmax : ℝ} (hκ : ∀ i j, 0 ≤ κ i j ∧ κ i j ≤ κmax)
    (hw : ∀ i j, 0 ≤ w i j ∧ w i j ≤ 1)
    (hf : ∀ a b, |f a b| ≤ fmax) (i j : ι) (a b : α) :
    |attentionCoupling κ w f i j a b| ≤ 2 * κmax * fmax := by
  have hκmax : (0:ℝ) ≤ κmax := le_trans (hκ i i).1 (hκ i i).2
  have hterm : ∀ (p q : ι) (a b : α), |κ p q * w p q * f a b| ≤ κmax * fmax := by
    intro p q a b
    have h1 := (hκ p q).1
    have h2 := (hκ p q).2
    have h3 := (hw p q).1
    have h4 := (hw p q).2
    have habs : |κ p q * w p q * f a b| = κ p q * w p q * |f a b| := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg h1 h3)]
    rw [habs]
    have hkw : κ p q * w p q ≤ κmax := by
      nlinarith [mul_le_mul_of_nonneg_left h4 h1]
    exact mul_le_mul hkw (hf a b) (abs_nonneg _) hκmax
  have h1 := hterm i j a b
  have h2 := hterm j i b a
  calc |attentionCoupling κ w f i j a b|
      = |κ i j * w i j * f a b + κ j i * w j i * f b a| := rfl
    _ ≤ |κ i j * w i j * f a b| + |κ j i * w j i * f b a| := abs_add_le _ _
    _ ≤ 2 * κmax * fmax := by linarith

end Coupling

/-! ## The kernel K(z) and the frozen-z visible field -/
section Kernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*}

/-- **`attentionK`** — ЯДРО связи через внимание `K(z)` при замороженном
`z`: `K(z) i j a b = attentionCoupling κ w f i j a b` с `w = α(·;z)` —
замороженными весами внимания. -/
noncomputable def attentionK (κ w : ι → ι → ℝ) (f : α → α → ℝ) :
    ι → ι → α → α → ℝ :=
  fun i j a b => attentionCoupling κ w f i j a b

/-- **`attention_K_symmetric`** — `K(z)` удовлетворяет посылке
`hK` дословно для ЛЮБЫХ `κ` и `w` (конструктивная симметрия). -/
theorem attention_K_symmetric (κ w : ι → ι → ℝ) (f : α → α → ℝ) :
    ∀ i j a b, attentionK κ w f i j a b = attentionK κ w f j i b a :=
  fun i j a b => attention_coupling_symmetric κ w f i j a b

/-- **`frozen_z_field_with_attention`** — (тонкая по замыслу)
локальное поле для `K(z)` хорошо определено, и аппарат
применим ПРИ ЗАМОРОЖЕННОМ `z`: перевод ячейки `i` в минимизатор локального поля
`pairwiseEnergy B (attentionK κ (attentionWeights s) f)` не увеличивает
энергию. Спуск — В ФОРМЕ ПОСЫЛКИ, совместной теоремы
`(z, y)` не существует и не утверждается (двухфазный протокол:
z-шаг посреди спуска меняет ядро и обесценивает тождество
дельты). -/
theorem frozen_z_field_with_attention (B : ι → α → ℝ)
    (κ : ι → ι → ℝ) (s : ι → ι → ℝ) (f : α → α → ℝ)
    (y : ι → α) (i : ι) (a : α)
    (hmin : ∀ a', localField B (attentionK κ (attentionWeights s) f) y i a
      ≤ localField B (attentionK κ (attentionWeights s) f) y i a') :
    pairwiseEnergy B (attentionK κ (attentionWeights s) f)
        (Function.update y i a)
      ≤ pairwiseEnergy B (attentionK κ (attentionWeights s) f) y :=
  greedy_single_cell_nonincreasing B _ (attention_K_symmetric _ _ _) y i a hmin

end Kernel

/-! ## Weight drift ⇒ local-field perturbation -/
section FieldDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*}

/-- **`attention_coupling_field_diff`** — дрейф весов
`|w1 − w2| ≤ δ` (посылка; шаг липшицевости softmax здесь НЕ утверждается)
возмущает локальное поле не более чем на
`|S_i| · 2κmax·fmax·δ`, `S_i = Finset.univ \ {i}`: каждая разность
связи равна `κ·|Δw|·|f|` в каждом из двух направленных слагаемых
(треугольник + `Finset.abs_sum_le_sum_abs` + `Finset.sum_const`). -/
theorem attention_coupling_field_diff (B : ι → α → ℝ) (κ w1 w2 : ι → ι → ℝ)
    (f : α → α → ℝ)
    {κmax fmax δ : ℝ} (hκ : ∀ i j, 0 ≤ κ i j ∧ κ i j ≤ κmax)
    (hf : ∀ a b, |f a b| ≤ fmax)
    (hw : ∀ i j, |w1 i j - w2 i j| ≤ δ) (y : ι → α) (i : ι) (a : α) :
    |localField B (attentionK κ w1 f) y i a
      - localField B (attentionK κ w2 f) y i a|
      ≤ ((Finset.univ \ {i}).card : ℝ) * (2 * κmax * fmax * δ) := by
  have hκmax : (0:ℝ) ≤ κmax := le_trans (hκ i i).1 (hκ i i).2
  have hone : ∀ (p q : ι) (c d : α),
      |κ p q * (w1 p q - w2 p q) * f c d| ≤ κmax * fmax * δ := by
    intro p q c d
    have habs : |κ p q * (w1 p q - w2 p q) * f c d|
        = κ p q * |w1 p q - w2 p q| * |f c d| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (hκ p q).1]
    rw [habs]
    have hδ0 : (0:ℝ) ≤ δ := le_trans (abs_nonneg _) (hw p q)
    have hinner : |w1 p q - w2 p q| * |f c d| ≤ δ * fmax :=
      mul_le_mul (hw p q) (hf c d) (abs_nonneg _) hδ0
    have hstep : κ p q * (|w1 p q - w2 p q| * |f c d|) ≤ κmax * (δ * fmax) :=
      mul_le_mul (hκ p q).2 hinner
        (mul_nonneg (abs_nonneg (w1 p q - w2 p q)) (abs_nonneg (f c d))) hκmax
    have hlhs : κ p q * |w1 p q - w2 p q| * |f c d|
        = κ p q * (|w1 p q - w2 p q| * |f c d|) := by ring
    have hrhs : κmax * (δ * fmax) = κmax * fmax * δ := by ring
    rw [hlhs]
    exact le_trans hstep (le_of_eq hrhs)
  have hterm : ∀ j ∈ Finset.univ \ {i},
      |attentionCoupling κ w1 f i j a (y j)
        - attentionCoupling κ w2 f i j a (y j)| ≤ 2 * κmax * fmax * δ := by
    intro j _
    have h1 := hone i j a (y j)
    have h2 := hone j i (y j) a
    have heq : κ i j * w1 i j * f a (y j) + κ j i * w1 j i * f (y j) a
          - (κ i j * w2 i j * f a (y j) + κ j i * w2 j i * f (y j) a)
        = κ i j * (w1 i j - w2 i j) * f a (y j)
          + κ j i * (w1 j i - w2 j i) * f (y j) a := by ring
    unfold attentionCoupling
    rw [heq]
    calc |κ i j * (w1 i j - w2 i j) * f a (y j)
          + κ j i * (w1 j i - w2 j i) * f (y j) a|
        ≤ |κ i j * (w1 i j - w2 i j) * f a (y j)|
          + |κ j i * (w1 j i - w2 j i) * f (y j) a| := abs_add_le _ _
      _ ≤ 2 * κmax * fmax * δ := by linarith
  have hfield : localField B (attentionK κ w1 f) y i a
      - localField B (attentionK κ w2 f) y i a
      = ∑ j ∈ Finset.univ \ {i},
        (attentionCoupling κ w1 f i j a (y j)
          - attentionCoupling κ w2 f i j a (y j)) := by
    unfold localField attentionK
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  rw [hfield]
  have hsum : |∑ j ∈ Finset.univ \ {i},
      (attentionCoupling κ w1 f i j a (y j)
        - attentionCoupling κ w2 f i j a (y j))|
      ≤ ∑ j ∈ Finset.univ \ {i}, 2 * κmax * fmax * δ :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j hj => hterm j hj)
  have hconst : ∑ j ∈ Finset.univ \ {i}, 2 * κmax * fmax * δ
      = ((Finset.univ \ {i}).card : ℝ) * (2 * κmax * fmax * δ) := by
    rw [Finset.sum_const]; simp
  linarith [hsum.trans_eq hconst]

end FieldDiff

/-! ## The composed latent-error contract and the guarded drop -/
section LatentLink

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*}

/-- **`latent_error_couples_field`** — цепочка В ФОРМЕ
ПОСЫЛКИ, честная) составной контракт латентной ошибки: если допуск успокоения
латентного состояния даёт `‖z − z*‖ ≤ η`, а внимание softmax липшицево
по `z` с константой `L_sm` (ПОСЫЛКА — такая лемма для этого носителя
не утверждается; `z` заморожено), то локальное поле `K(z)`
отличается от локального поля `K(z*)` не более чем на `|S_i|·2κmax·fmax·L_sm·η`. Это
значение — явный составной контракт `η → δ_w → возмущение
поля`; каждая стрелка проверяема. -/
theorem latent_error_couples_field (B : ι → α → ℝ) (κ : ι → ι → ℝ)
    (w1 w2 : ι → ι → ℝ) (f : α → α → ℝ)
    {κmax fmax Lsm η : ℝ} (hκ : ∀ i j, 0 ≤ κ i j ∧ κ i j ≤ κmax)
    (hf : ∀ a b, |f a b| ≤ fmax)
    (hsoft : ∀ i j, |w1 i j - w2 i j| ≤ Lsm * η)
    (y : ι → α) (i : ι) (a : α) :
    |localField B (attentionK κ w1 f) y i a
      - localField B (attentionK κ w2 f) y i a|
      ≤ ((Finset.univ \ {i}).card : ℝ) * (2 * κmax * fmax * (Lsm * η)) :=
  attention_coupling_field_diff B κ w1 w2 f hκ hf hsoft y i a

/-- **`latent_attention_guarded_drop`** — гейт
ПОГЛОЩАЕТ латентную ошибку: при
`ε := |S_i|·2κmax·fmax·L_sm·η` (оценка связи) вычисленный
запас улучшения `2ε < L̂(y_i) − L̂(a)` на полях `K(z)` даёт
СТРОГОЕ падение ИСТИННОЙ энергии
`pairwiseEnergy B (attentionK κ w2 f)` — рецепт гейта `2ε` из
`guarded_energy_delta`, конкретизированный оценкой связи через внимание.
Отказ по-прежнему не несёт информации (честность). Совместные
обновления `(z, y)` остаются ЗАПРЕЩЁННЫМИ. -/
theorem latent_attention_guarded_drop [Nonempty α] (B : ι → α → ℝ)
    (κ : ι → ι → ℝ) (w1 w2 : ι → ι → ℝ) (f : α → α → ℝ)
    {κmax fmax Lsm η : ℝ} (hκ : ∀ i j, 0 ≤ κ i j ∧ κ i j ≤ κmax)
    (hf : ∀ a b, |f a b| ≤ fmax)
    (hsoft : ∀ i j, |w1 i j - w2 i j| ≤ Lsm * η)
    (y : ι → α) (i : ι) (a : α)
    (hguard : 2 * (((Finset.univ \ {i}).card : ℝ)
        * (2 * κmax * fmax * (Lsm * η)))
      < localField B (attentionK κ w1 f) y i (y i)
        - localField B (attentionK κ w1 f) y i a) :
    pairwiseEnergy B (attentionK κ w2 f) (Function.update y i a)
      < pairwiseEnergy B (attentionK κ w2 f) y := by
  refine guarded_energy_delta B (attentionK κ w2 f)
    (attention_K_symmetric κ w2 f) y i a
    (fun _ b => localField B (attentionK κ w1 f) y i b)
    (((Finset.univ \ {i}).card : ℝ) * (2 * κmax * fmax * (Lsm * η)))
    (by
      have a0 := Classical.arbitrary α
      have hf0 : (0:ℝ) ≤ fmax :=
        le_trans (abs_nonneg (f a0 a0)) (hf a0 a0)
      have hκ0 : (0:ℝ) ≤ κmax := le_trans (hκ i i).1 (hκ i i).2
      have hδ0 : (0:ℝ) ≤ Lsm * η :=
        le_trans (abs_nonneg _) (hsoft i i)
      exact mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hκ0) hf0) hδ0)) ?_ hguard
  intro b
  exact latent_error_couples_field B κ w1 w2 f hκ hf hsoft y i b

end LatentLink

/-! ## Fixtures and witnesses -/
section Fixture

/-- **`κa3`** — намеренно АСИММЕТРИЧНОЕ ядро расстояния на `Fin 3`
(якорь: конструктивная симметрия должна выжить при асимметричном `κ`). -/
noncomputable def κa3 : Fin 3 → Fin 3 → ℝ := fun i j => (i.val + 2 * j.val : ℝ) / 4 + 1

/-- **`wa3`** — nonconstant weight fixture on `Fin 3`. -/
noncomputable def wa3 : Fin 3 → Fin 3 → ℝ := fun i j => (i.val * j.val : ℝ) / 8 + 1 / 8

/-- **`fa3`** — value-coupling fixture on `Bool`. -/
def fa3 : Bool → Bool → ℝ := fun a b => if a then (if b then 3 else 1) else -2

/-- Числовой якорь (Fin 3): `L_02(tt, ff) = L_20(ff, tt)` на
АСИММЕТРИЧНОМ `κ` — роли индексов в точности обмениваются. -/
example : attentionCoupling κa3 wa3 fa3 0 2 true false
    = attentionCoupling κa3 wa3 fa3 2 0 false true := by
  unfold attentionCoupling κa3 wa3 fa3
  norm_num

end Fixture

end Hagi.Model.EnergyReasoning

