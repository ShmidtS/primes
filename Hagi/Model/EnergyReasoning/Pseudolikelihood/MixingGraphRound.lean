/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Math.Info.InfoCore
import Hagi.Core.Concat
import Hagi.Energy.PairwiseCategorical
import Hagi.Math.Foundations.InexactContraction
import Hagi.Energy.SingleCellDescent
import Mathlib.Tactic
import Hagi.Runtime.BF16Delta
import Hagi.Probability.MirrorHedgeMWU
import Hagi.Probability.MirrorHedgeMWUExtra
import Hagi.Cert.Core
import Hagi.Cert.StepGen
import Hagi.Probability.Concentration
import Hagi.Model.CEGradient
import Hagi.Probability.FiniteFamilyConfidence
import Hagi.Model.EnergyReasoning.Pseudolikelihood.LocalField
import Hagi.Model.EnergyReasoning.Pseudolikelihood.Mixing

/-!
# Конкретное разделение допустимости для штрафных энергий

Посылка разделения
"H(y) ≤ τ ⇒ valid(y)" КОНКРЕТИЗИРОВАНА для штрафных энергий —
доказана, а не постулирована. Основной экземпляр: раскраска графа с
энергией подсчёта конфликтов, реализованной как парная энергия
`Hagi.Energy.pairwiseEnergy`.

* `energy_threshold_lt_min_penalty_implies_valid` — если энергия — конечная сумма неотрицательных
 штрафов, каждый ненулевой штраф не меньше `pmin > 0`, а нулевые
 штрафы влекут допустимость, то энергия `< pmin` даёт допустимость.
 Это переиспользуемое ядро, покрывающее семейства целочисленных штрафов
 (штрафы ячеек/дубликатов судоку, пары атак nqueens) в
 форме посылки: каждое семейство поставляет свои `hviol`/`hvalid`.
* `graph_coloring_zero_energy_iff_valid` — энергия подсчёта конфликтов
 `pairwiseEnergy 0 (coloringCoupling edges) y` равна НУЛЮ тогда и только тогда, когда
 `y` — правильная раскраска `edges` (независимо от смежности: `edges` —
 Finset упорядоченных пар; внедиагональная посылка `hnodiag`).
* `graph_coloring_separation` — ПОСЫЛКА РАЗДЕЛЕНИЯ ДОКАЗАНА для
 семейства раскрасок при любом `τ < 1`: конфигурация с энергией
 `≤ τ` сохраняет заданные (унарная часть штрафа, через ключевую
 лемму) и является правильной раскраской (парная часть: каждое нарушенное
 неориентированное ребро стоит ровно 1 — оба упорядоченных индикатора при
конвенции `½` упорядоченных пар — так что любое нарушение влечёт
 энергию ≥ 1 > τ; оптимальный для семейства порог, `τ < 1`).
* `graph_coloring_stop_sep_valid` — `EnergyStop` при `τ < 1`
ПРОИЗВОДИТ `ValidityCertificate` через
`stopping_sound_of_separation` с посылкой разделения, доказанной
выше (экземпляр, а не аксиома).
* `graph_coloring_stop_proper` — теорема-компаньон, несущая
ПОЛНОЕ содержание правильной раскраски того же останова.

## Честные границы

* Слот унарных ограничений `C : ι → α → Prop`
 не может выразить бинарное реберное ограничение «цвета различны вдоль
 каждого ребра»; поэтому `ValidityCertificate` ниже фиксирует
 унарную часть (`preserves_givens` + отличие от каждого ЗАДАННО раскрашенного
 соседа), а полное содержание правильной раскраски поставляется как
 `graph_coloring_stop_proper`. Не делается утверждения, что
 один сертификат кодирует правильную раскраску.
* У ОБУЧЕННЫХ энергий НЕТ такого разделения: низкая обученная энергия
 НЕ влечёт допустимость (свидетель нулевого поля в
 `EnergyStop`: нулевая энергия, недопустимая
 доска). Принятие выхода обученного сэмплера — только через
 независимый валидатор — маршрут `CRAMAcceptedSolution` из
 маршрута `CRAMAcceptedSolution`.
* `τ < 1` требует посылку симметрии `hsym` на множестве упорядоченных рёбер
 (одно нарушенное неориентированное ребро даёт два упорядоченных индикатора;
 без симметрии один направленный конфликт стоит только `½`). Равенство
 нулевой энергии iff требует только `hnodiag`.
* Sudoku/nqueens здесь НЕ конкретизируются отдельно; общее
 ядро покрывает их абстрактно в форме посылки.
-/

namespace Hagi.Model.EnergyReasoning

open Hagi.Energy

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- (форма посылки) Разделение энергии для целочисленных сумм
штрафов: если энергия — конечная сумма неотрицательных штрафов
(`hpen`), каждый ненулевой штраф не меньше `pmin > 0` (`hviol`),
а нулевые штрафы влекут допустимость (`hvalid`), то энергия ниже
`pmin` даёт `Valid y`. Посылка `hvalid` по замыслу однонаправленная:
нужно только «нулевые штрафы ⇒ допустимость»; обратное не
протаскивается. Переиспользуемо для семейств целочисленных штрафов (конфликты
раскрасок здесь; штрафы sudoku/nqueens в форме посылки). -/
theorem energy_threshold_lt_min_penalty_implies_valid
    {κ : Type*} [Fintype κ] {Valid : (ι → α) → Prop}
    (penalty : (ι → α) → κ → ℝ) {pmin : ℝ} (_hpmin : 0 < pmin)
    (hpen : ∀ y' k, 0 ≤ penalty y' k)
    (hviol : ∀ y' k, penalty y' k ≠ 0 → pmin ≤ penalty y' k)
    (hvalid : ∀ y' : ι → α, (∀ k, penalty y' k = 0) → Valid y')
    {y : ι → α} (h : ∑ k, penalty y k < pmin) : Valid y := by
  refine hvalid y (fun k => ?_)
  by_contra h0
  have hne : penalty y k ≠ 0 := fun hc => h0 hc
  have hle : penalty y k ≤ ∑ k', penalty y k' :=
    Finset.single_le_sum (fun k' _ => hpen y k') (Finset.mem_univ k)
  have := hviol y k hne
  linarith

end General

section Coloring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Правильная раскраска, независимо от смежности: `y` правильна для графа,
заданного множеством рёбер из упорядоченных пар `edges`, когда цвета различны вдоль
каждого ребра. `edges` — упорядоченное представление (граф — его
симметричная оболочка; посылки `hsym` делают это явным там, где нужно). -/
def isProperColoring (edges : Finset (ι × ι)) (y : ι → α) : Prop :=
  ∀ p ∈ edges, y p.1 ≠ y p.2

/-- Связующая раскраска: парное ядро, реализующее энергию
подсчёта конфликтов — `K i j a b = 1` в точности на упорядоченных рёбрах с
равными цветами концов, `0` иначе. При конвенции
(`pairwiseEnergy B K y = Σᵢ B i (y i) + ½·Σ_{i≠j} K i j (y i) (y j)`)
эта энергия и ЕСТЬ (полуупорядоченный) подсчёт конфликтов: никакая отдельная функция
подсчёта не утверждена равной H — H есть подсчёт конфликтов по
построению. -/
def coloringCoupling (edges : Finset (ι × ι)) : ι → ι → α → α → ℝ :=
  fun i j a b => if (i, j) ∈ edges ∧ a = b then (1 : ℝ) else 0

/-- Унарный штраф нарушения заданного: `B i a = 1`, когда ячейка `i` имеет
заданный цвет и `a` отличается от него, `0` иначе (штраф предраскраски
для `givens` сертификата). -/
def coloringField (givens : ι → Option α) : ι → α → ℝ :=
  fun i a => if ∃ b, givens i = some b ∧ a ≠ b then (1 : ℝ) else 0

/-- Нулевая энергия iff допустимость для чистого семейства раскрасок (без унарного
поля): энергия подсчёта конфликтов обращается в нуль в точности на правильных
раскрасках. Внедиагональная посылка `hnodiag` (диагональное «ребро»
`(i, i)` никогда не имеет различных цветов концов, так что нулевая энергия не может
влечь правильность там; диагональные пары ничего не дают в
упорядоченную сумму). -/
theorem graph_coloring_zero_energy_iff_valid (edges : Finset (ι × ι))
    (y : ι → α) (hnodiag : ∀ i, (i, i) ∉ edges) :
    pairwiseEnergy (fun _ _ => (0 : ℝ)) (coloringCoupling edges) y = 0
      ↔ isProperColoring edges y := by
  have hnn : ∀ i j, (0 : ℝ) ≤ coloringCoupling edges i j (y i) (y j) := by
    intro i j; unfold coloringCoupling; split <;> norm_num
  have hinn : ∀ i, (0 : ℝ) ≤ ∑ j ∈ Finset.univ \ {i},
      coloringCoupling edges i j (y i) (y j) :=
    fun i => Finset.sum_nonneg fun j _ => hnn i j
  constructor
  · rintro h ⟨a, b⟩ hab hcon
    -- hab : (a, b) ∈ edges, hcon : y a = y b; выводим energy > 0
    have hoff : a ≠ b := by
      intro he
      rw [he] at hab
      exact hnodiag b hab
    have h1 : coloringCoupling edges a b (y a) (y b) = 1 := by
      unfold coloringCoupling; rw [ite_eq_left ⟨hab, hcon⟩]
    have hinner1 : (1 : ℝ) ≤ ∑ j ∈ Finset.univ \ {a},
        coloringCoupling edges a j (y a) (y j) := by
      rw [← h1]
      exact Finset.single_le_sum (fun j _ => hnn a j)
        (Finset.mem_sdiff.2 ⟨Finset.mem_univ b,
          fun hb => hoff (Finset.mem_singleton.1 hb).symm⟩)
    have hge : (1 : ℝ) ≤ pairwiseInteractionSum (coloringCoupling edges) y := by
      rw [pairwiseInteractionSum]
      calc (1:ℝ) ≤ ∑ j ∈ Finset.univ \ {a},
          coloringCoupling edges a j (y a) (y j) := hinner1
        _ ≤ ∑ i, ∑ j ∈ Finset.univ \ {i},
            coloringCoupling edges i j (y i) (y j) :=
          Finset.single_le_sum (fun i _ => hinn i) (Finset.mem_univ a)
    rw [pairwiseEnergy, Finset.sum_const_zero, zero_add] at h
    linarith
  · intro h
    have hzero : pairwiseInteractionSum (coloringCoupling edges) y = 0 := by
      rw [pairwiseInteractionSum]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
      have hne : i ≠ j := by
        simp only [Finset.mem_sdiff, Finset.mem_singleton] at hj
        obtain ⟨_, hj'⟩ := hj
        exact fun he => hj' he.symm
      unfold coloringCoupling
      by_cases hc : (i, j) ∈ edges ∧ y i = y j
      · exact (h (i, j) hc.1 hc.2).elim
      · rw [ite_eq_right hc]
    rw [pairwiseEnergy, Finset.sum_const_zero, zero_add, hzero, mul_zero]

/-- Посылка разделения, ДОКАЗАННАЯ для семейства раскрасок при любом
`τ < 1`: конфигурация `y` с энергией конфликтов-плюс-заданные `≤ τ`
сохраняет каждое заданное значение и является правильной раскраской. Унарная часть через
ключевую лемму `energy_threshold_lt_min_penalty_implies_valid` (каждое
нарушение заданного стоит `1`); парная часть —
симметричным удвоением: нарушенное неориентированное ребро даёт ОБА
упорядоченных индикатора при конвенции `½`, так что любое нарушение
влечёт энергию `≥ 1 > τ` (оптимально для семейства: одно нарушенное
неориентированное ребро стоит ровно `1`). -/
theorem graph_coloring_separation (givens : ι → Option α)
    (edges : Finset (ι × ι)) (τ : ℝ)
    (hsym : ∀ i j, (i, j) ∈ edges → (j, i) ∈ edges)
    (hnodiag : ∀ i, (i, i) ∉ edges) (hτ : τ < 1)
    (y : ι → α)
    (h : pairwiseEnergy (coloringField givens) (coloringCoupling edges) y ≤ τ) :
    (∀ i a, givens i = some a → y i = a) ∧ isProperColoring edges y := by
  have hBnn : ∀ i, (0 : ℝ) ≤ coloringField givens i (y i) := by
    intro i; unfold coloringField; split <;> norm_num
  have hBsum : (0 : ℝ) ≤ ∑ i, coloringField givens i (y i) :=
    Finset.sum_nonneg fun i _ => hBnn i
  have hKnn : ∀ i j, (0 : ℝ) ≤ coloringCoupling edges i j (y i) (y j) := by
    intro i j; unfold coloringCoupling; split <;> norm_num
  have hintnn : ∀ i, (0 : ℝ) ≤ ∑ j ∈ Finset.univ \ {i},
      coloringCoupling edges i j (y i) (y j) :=
    fun i => Finset.sum_nonneg fun j _ => hKnn i j
  rw [pairwiseEnergy] at h
  constructor
  · -- унарные члены при штрафах через основную лемму, pmin = 1
    have hBlt : ∑ i, coloringField givens i (y i) < 1 := by
      have hnn' : (0 : ℝ) ≤ pairwiseInteractionSum (coloringCoupling edges) y :=
        Finset.sum_nonneg fun i _ => hintnn i
      linarith
    exact energy_threshold_lt_min_penalty_implies_valid
      (ι := ι) (α := α) (κ := ι)
      (Valid := fun y' => ∀ i a, givens i = some a → y' i = a)
      (penalty := fun y' i => coloringField givens i (y' i))
      (pmin := 1) (by norm_num)
      (fun y' i => by unfold coloringField; split <;> norm_num)
      (fun y' i _hne => by
        rcases Classical.em (∃ b, givens i = some b ∧ y' i ≠ b) with hc | hc
        · unfold coloringField; rw [ite_eq_left hc]
        · unfold coloringField at _hne ⊢
          rw [ite_eq_right hc] at _hne; exact absurd rfl _hne)
      (fun y' hz i a hg => by
        by_contra hcon
        have h1 : coloringField givens i (y' i) = 1 := by
          unfold coloringField
          rw [ite_eq_left ⟨a, hg, hcon⟩]
        rw [hz i] at h1
        norm_num at h1)
      hBlt
  · -- парные конфликты: каждое нарушенное (симметричное) ребро стоит ≥ 1
    by_contra hpr
    obtain ⟨p, hp0⟩ := not_forall.mp hpr
    obtain ⟨hp, hpne⟩ := not_imp.mp hp0
    have hconf : y p.1 = y p.2 := by
      by_contra hc
      exact hpne hc
    have hpe : (p.1, p.2) ∈ edges := by rw [Prod.mk.eta]; exact hp
    have hoff : p.1 ≠ p.2 := by
      intro he
      rw [he] at hpe
      exact hnodiag p.2 hpe
    have hin1 : coloringCoupling edges p.1 p.2 (y p.1) (y p.2) = 1 := by
      unfold coloringCoupling; rw [ite_eq_left ⟨hpe, hconf⟩]
    have hin2 : coloringCoupling edges p.2 p.1 (y p.2) (y p.1) = 1 := by
      unfold coloringCoupling; rw [ite_eq_left ⟨hsym p.1 p.2 hpe, hconf.symm⟩]
    have hinner1 : (1 : ℝ) ≤ ∑ j ∈ Finset.univ \ {p.1},
        coloringCoupling edges p.1 j (y p.1) (y j) := by
      rw [← hin1]
      exact Finset.single_le_sum (fun j _ => hKnn p.1 j)
        (Finset.mem_sdiff.2 ⟨Finset.mem_univ p.2,
          fun hb => hoff (Finset.mem_singleton.1 hb).symm⟩)
    have hinner2 : (1 : ℝ) ≤ ∑ j ∈ Finset.univ \ {p.2},
        coloringCoupling edges p.2 j (y p.2) (y j) := by
      rw [← hin2]
      exact Finset.single_le_sum (fun j _ => hKnn p.2 j)
        (Finset.mem_sdiff.2 ⟨Finset.mem_univ p.1,
          fun hb => hoff (Finset.mem_singleton.1 hb)⟩)
    have hpair : ∑ i ∈ ({p.1, p.2} : Finset ι), ∑ j ∈ Finset.univ \ {i},
        coloringCoupling edges i j (y i) (y j)
        = (∑ j ∈ Finset.univ \ {p.1}, coloringCoupling edges p.1 j (y p.1) (y j))
          + ∑ j ∈ Finset.univ \ {p.2}, coloringCoupling edges p.2 j (y p.2) (y j) :=
      Finset.sum_pair hoff
    have hrest : (0 : ℝ) ≤ ∑ i ∈ Finset.univ \ ({p.1, p.2} : Finset ι),
        ∑ j ∈ Finset.univ \ {i}, coloringCoupling edges i j (y i) (y j) :=
      Finset.sum_nonneg fun i _ => hintnn i
    have hsplit := Finset.sum_sdiff
      (s₁ := ({p.1, p.2} : Finset ι)) (s₂ := (Finset.univ : Finset ι))
      (f := fun i => ∑ j ∈ Finset.univ \ {i},
        coloringCoupling edges i j (y i) (y j))
      (Finset.subset_univ _)
    have hintge : (2 : ℝ) ≤ pairwiseInteractionSum (coloringCoupling edges) y := by
      rw [pairwiseInteractionSum]
      linarith
    linarith

/-- `EnergyStop` для семейства раскрасок при `τ < 1` ПРОИЗВОДИТ
`ValidityCertificate` — перенос разделения с посылкой,
ДОКАЗАННОЙ здесь (экземпляр, а не аксиома): слот унарных ограничений
фиксирует «отличие от каждого ЗАДАННО раскрашенного соседа» плюс
`preserves_givens`. ЧЕСТНАЯ ГРАНИЦА: унарный слот не может выразить
бинарное реберное ограничение; ПОЛНОЕ содержание правильной раскраски поставляется
компаньоном `graph_coloring_stop_proper`. -/
def graph_coloring_stop_sep_valid (givens : ι → Option α)
    (edges : Finset (ι × ι)) (τ : ℝ)
    (hsym : ∀ i j, (i, j) ∈ edges → (j, i) ∈ edges)
    (hnodiag : ∀ i, (i, i) ∉ edges) (hτ : τ < 1)
    (s : EnergyStop (coloringField givens) (coloringCoupling edges) τ) :
    ValidityCertificate givens
      (fun i a => ∀ j b, (i, j) ∈ edges ∧ givens j = some b → a ≠ b) :=
  stopping_sound_of_separation _ _ _ _ _
    (fun y' hy' => by
      obtain ⟨hgiv, hprop⟩ :=
        graph_coloring_separation givens edges τ hsym hnodiag hτ y' hy'
      refine ⟨hgiv, fun i j b hj => ?_⟩
      obtain ⟨hmem, hgb⟩ := hj
      have h1 : y' j = b := hgiv j b hgb
      have h2 : y' i ≠ y' j := hprop (i, j) hmem
      exact fun hc => h2 (hc.trans h1.symm))
    s

/-- Теорема-компаньон, несущая ПОЛНОЕ содержание правильной раскраски
того же останова энергии: остановленная конфигурация — правильная
раскраска `edges` (бинарные ограничения — за пределами унарного слота
`ValidityCertificate`, см. `graph_coloring_stop_sep_valid`). -/
theorem graph_coloring_stop_proper (givens : ι → Option α)
    (edges : Finset (ι × ι)) (τ : ℝ)
    (hsym : ∀ i j, (i, j) ∈ edges → (j, i) ∈ edges)
    (hnodiag : ∀ i, (i, i) ∉ edges) (hτ : τ < 1)
    (s : EnergyStop (coloringField givens) (coloringCoupling edges) τ) :
    isProperColoring edges s.y :=
  (graph_coloring_separation givens edges τ hsym hnodiag hτ s.y
    s.energy_bound).2

end Coloring

/-! ## Фикстура треугольника (Fin 3): якоря разделения -/

section Fixture

/-- Треугольник K₃ как симметричное множество упорядоченных рёбер (Fin 3). -/
private def tri : Finset (Fin 3 × Fin 3) :=
  {(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)}

private theorem tri_nodiag : ∀ i : Fin 3, (i, i) ∉ tri := by
  intro i hi
  simp only [tri, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq] at hi
  rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at h2 <;> exact absurd h2 (by decide)

/-- Якорь: 2 цветов НЕ достаточно — правильной 2-раскраски
треугольника не существует (семейство разделения непустое: конфигурации нулевой
энергии существуют только при ≥ 3 цветах). -/
example : ¬ ∃ y : Fin 3 → Bool, isProperColoring tri y := by
  rintro ⟨y, hy⟩
  have h01 := hy (0, 1) (by simp [tri])
  have h02 := hy (0, 2) (by simp [tri])
  have h12 := hy (1, 2) (by simp [tri])
  revert h01 h02 h12
  cases h0 : y 0 <;> cases h1 : y 1 <;> cases h2 : y 2 <;>
    simp_all [h0, h1, h2]

/-- Якорь: 3 цветов достаточно — тождественная раскраска треугольника
имеет НУЛЕВУЮ энергию (`iff` в направлении нулевого разделения). -/
example : pairwiseEnergy (fun _ _ => (0 : ℝ)) (coloringCoupling tri)
    (fun i => i) = 0 := by
  have hprop : isProperColoring tri (fun i : Fin 3 => i) := by
    intro p hp
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  exact (graph_coloring_zero_energy_iff_valid tri _ tri_nodiag).2 hprop

/-- Якорь: монохромная раскраска имеет конфликты, а значит НЕБУЛЕВУЮ
энергию (`iff` в обратном направлении). -/
example : pairwiseEnergy (fun _ _ => (0 : ℝ)) (coloringCoupling tri)
    (fun _ => (0 : Fin 3)) ≠ 0 := by
  intro hc
  have := (graph_coloring_zero_energy_iff_valid tri _ tri_nodiag).1 hc
    (0, 1) (by simp [tri])
  simp at this

end Fixture

end Hagi.Model.EnergyReasoning


/-!
# Чередующийся раунд (z, y): строгий спуск с неточным латентным блоком

Совместный латентно-видимый спуск организован ЧЕРЕДУЮЩИМИСЯ РАУНДАМИ
с допусками на раунд:

  раунд t = z-фаза (осадить `z` к `z*` с допуском η_t) +
            y-фаза (один гейтируемый видимый ход по вычисленным
            `K(z_t)`-полям с СОСТАВНЫМ гвардом).

Структурный факт, движущий дизайн: `latentUpdate N m G` и
`latentEnergy N m G` НЕ зависят от видимого состояния `y`, поэтому
латентная неподвижная точка `z*` СТАТИЧНА между раундами — связь
односторонняя (z → видимое через `attentionK`), так что нет движущейся
латентной цели, а значит и ненулевого асимптотического пола; совместная функция Ляпунова
`E_vis + c·‖z−z*‖²` НЕ преследуется (ей нужна
z-дифференцируемость, которую двухфазный протокол запрещает утверждать).

Основные результаты:

* `alternating_round_nonincreasing` — (ТЕОРЕМА О РАУНДЕ,
 строгая форма) один полный раунд z-затем-y с НЕТОЧНЫМ латентным блоком: если
 z-фаза доставляет `‖z_t − z*‖ ≤ η` (форма посылки: контракция
 через объявленную посылку softmax-Липшица
 `hsoft : |w(z_t) − w(z*)| ≤ Lsm·η`, лемма доставки
 `LatentEnergy.latent_settle_tolerance`), вычисленные поля
 `L̂` энергии `K(z_t)` несут численную ошибку ≤ ε (посылка),
 а вычисленная маржа перекрывает СОСТАВНОЙ зазор
 `2·(ε + |S_i|·2κmax·fmax·L_sm·η)` (2ε из `guarded_energy_delta` плюс
 оценка связи `latent_attention_guarded_drop`), тогда видимая энергия на ИСТИННОМ ядре с замороженным z*
 `pairwiseEnergy B (attentionK κ w(z*) f)` СТРОГО убывает
 через раунд. Композиция `guarded_energy_delta` с
`latent_error_couples_field` через неравенство треугольника — замороженные
утверждения используются, а не переформулируются. Аддитивно поверх
`latent_attention_guarded_drop`: ОТДЕЛЬНАЯ численная ε сверх
связи η и упаковки раунда.
* `alternating_zphase_one_step_error` — (кирпич учёта η)
 один шаг z-фазы из ЛЮБОГО состояния контрагирует латентную ошибку:
 `‖latentUpdate N m G z − z*‖ ≤ (Δ/m)·‖z − z*‖` для неподвижной точки
 `z*` — допуски на раунд удовлетворяют η_t ≤ q·η_{t−1}, q = Δ/m,
 БЕЗ перезапуска (вход суммируемости дизайна).
* `alternating_round_slack_summable` — СУММИРУЕМОСТЬ
 ОШИБКИ РАУНДА: последовательность зазоров гварда раунда с геометрическим
затуханием в форме посылки `slack (t+1) ≤ (Δ/m)·slack t` (доставляется
для части связи `alternating_zphase_one_step_error`) имеет
 ВСЕ частичные суммы, ограниченные геометрическим бюджетом
`slack 0 · m/(m−Δ)`.
* `alternating_trajectory_bound` / `alternating_trajectory_
descent_budget` — ТЕЛЕСКОП ТРАЕКТОРИИ: раунды,
 каждый с падением `d t` (форма посылки), телескопически дают
 `E (y N) ≤ E (y 0) − Σ d t`; при посылке ОГРАНИЧЕННОСТИ СНИЗУ
 `Emin ≤ E (y t)` полный спуск ограничен бюджетом
 `E (y 0) − Emin` (пол — гипотеза, а не заключение).
* `alternating_rounds_converge` — ТЕРМИНАЛЬНАЯ КОНЕЧНАЯ
 ФОРМА: на конечном пространстве конфигураций строго убывающие
 чередующиеся раунды завершаются (длина ≤ мощности образа
 энергии) — оценка ранжирования переиспользуется; безусловная
 аналитическая сходимость не утверждается.

## Честные границы

* ФОРМА ПОСЫЛКИ повсюду: неточность z-фазы (η, `hsoft`) и
 численная ошибка поля (ε) — ГИПОТЕЗЫ, а не заключения;
 шаг softmax-Липшица остаётся объявленной посылкой, а отказ
 ниже зазора не несёт информации.
* БЕЗУСЛОВНОЙ теоремы совместной сходимости `(z, y)` не существует и
 она не утверждается: имена `alternating_round_converges` и
 `visible_descent_joint_z` НЕ СУЩЕСТВУЮТ. Доказано: ОДИН раунд,
 строго, при посылках, плюс утверждения о цепи/суммируемости
 в форме посылки ниже.
* Латентный блок раунда неточен, но со СТАТИЧНОЙ ЦЕЛЬЮ: независимость
 `z*` от y — причина, почему не появляется пол `ε_round/(1−q)`;
 латентная энергия, зависящая от y, потребовала бы аргумента о малом усилении,
 которого этот файл не предоставляет.
* Подъём сходимости остаётся в форме посылки и конечным: геометрическое
 затухание зазора и падения на раунд — ГИПОТЕЗЫ; пол энергии
 `Emin` — ПОСЫЛКА; терминальное утверждение — только
 конечная/строгая форма (оценка длины через аргумент ранжирования).
 БЕЗУСЛОВНОЕ аналитическое утверждение о сходимости
 `alternating_round_converges` не существует и остаётся
 несуществующим; почти-имя
 `alternating_rounds_converge` (во множественном числе) — конечная терминальная
 форма и утверждает завершение, а НЕ сходимость к минимизатору.
-/

namespace Hagi.Model.EnergyReasoning

open Hagi.Energy (localField pairwiseEnergy)

/-! ## Теорема о раунде -/
section Round

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*}

/-- **`alternating_round_nonincreasing`** — (ТЕОРЕМА О РАУНДЕ,
строгая форма) один полный раунд z-затем-y с неточным латентным блоком: если
веса осаждённого состояния z-фазы `w1 = w(z_t)` в пределах `Lsm·η` от
весов неподвижной точки `w2 = w(z*)` (доставка в форме посылки: η —
допуск осаждения из `latent_settle_tolerance`, скомпонованный через
объявленную посылку softmax-Липшица), вычисленные поля `L̂`
энергии `K(z_t)` в пределах ε от точных (численная
посылка), а вычисленная маржа перекрывает СОСТАВНОЙ зазор
`2·(ε + |S_i|·2κmax·fmax·(Lsm·η))`, то видимая энергия на ИСТИННОМ
ядре с замороженным z* СТРОГО убывает через раунд. -/
theorem alternating_round_nonincreasing [Nonempty α]
    (B : ι → α → ℝ) (κ : ι → ι → ℝ) (w1 w2 : ι → ι → ℝ) (f : α → α → ℝ)
    {κmax fmax Lsm η ε : ℝ} (hκ : ∀ i j, 0 ≤ κ i j ∧ κ i j ≤ κmax)
    (hf : ∀ a b, |f a b| ≤ fmax)
    (hε : 0 ≤ ε)
    (hsoft : ∀ i j, |w1 i j - w2 i j| ≤ Lsm * η)
    (y : ι → α) (i : ι) (a : α) (Lhat : ι → α → ℝ)
    (herr : ∀ b, |Lhat i b - localField B (attentionK κ w1 f) y i b| ≤ ε)
    (hguard : 2 * (ε + ((Finset.univ \ {i}).card : ℝ)
        * (2 * κmax * fmax * (Lsm * η)))
      < Lhat i (y i) - Lhat i a) :
    pairwiseEnergy B (attentionK κ w2 f) (Function.update y i a)
      < pairwiseEnergy B (attentionK κ w2 f) y := by
  have hfmax : (0:ℝ) ≤ fmax := le_trans (abs_nonneg (f (Classical.arbitrary α)
    (Classical.arbitrary α))) (hf _ _)
  have hκmax : (0:ℝ) ≤ κmax := le_trans (hκ i i).1 (hκ i i).2
  have hLη : (0:ℝ) ≤ Lsm * η := le_trans (abs_nonneg _) (hsoft i i)
  set C : ℝ := ((Finset.univ \ {i}).card : ℝ) * (2 * κmax * fmax * (Lsm * η))
    with hC
  have hC0 : (0:ℝ) ≤ C :=
    mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hκmax) hfmax) hLη)
  have htot : ∀ b, |Lhat i b - localField B (attentionK κ w2 f) y i b| ≤ ε + C := by
    intro b
    have h1 := herr b
    have h2 := latent_error_couples_field B κ w1 w2 f hκ hf hsoft y i b
    calc |Lhat i b - localField B (attentionK κ w2 f) y i b|
        = |(Lhat i b - localField B (attentionK κ w1 f) y i b)
            + (localField B (attentionK κ w1 f) y i b
                - localField B (attentionK κ w2 f) y i b)| := by ring_nf
      _ ≤ |Lhat i b - localField B (attentionK κ w1 f) y i b|
          + |localField B (attentionK κ w1 f) y i b
              - localField B (attentionK κ w2 f) y i b| := abs_add_le _ _
      _ ≤ ε + C := by linarith
  exact guarded_energy_delta B (attentionK κ w2 f)
    (attention_K_symmetric κ w2 f) y i a Lhat (ε + C)
    (by linarith) htot hguard

end Round

/-! ## Кирпич учёта η -/
section ZPhase

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **`alternating_zphase_one_step_error`** — (кирпич учёта
η) один шаг z-фазы контрагирует латентную ошибку к
(независимой от y, статической) неподвижной точке: при `latentUpdate N m G zstar =
zstar`, `‖latentUpdate N m G z − zstar‖ ≤ (Δ/m)·‖z − zstar‖`. Это
вход суммируемости дизайна (допуск на раунд
η_t ≤ q·η_{t−1}, q = Δ/m, без перезапуска цикла осаждения); само
утверждение о суммируемом ряде здесь НЕ утверждается. -/
theorem alternating_zphase_one_step_error (N : ι → Finset ι) (m : ℝ) (G : ι)
    {Δ : ℕ} (hΔ : ∀ i, (N i).card ≤ Δ) (hm : (Δ : ℝ) < m)
    (zstar z : ι → ℝ) (hz : latentUpdate N m G zstar = zstar) :
    ‖latentUpdate N m G z - zstar‖ ≤ ((Δ : ℝ) / m) * ‖z - zstar‖ := by
  have h := latent_update_contraction N m G hΔ hm z zstar
  rw [hz] at h
  exact h

end ZPhase

/-! ## Суммируемость ошибки раунда (бюджет геометрического зазора) -/
section SlackSummable

private theorem slack_partial_sum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (slack : ℕ → ℝ) (hs0 : 0 ≤ slack 0)
    (hslack : ∀ t, slack (t + 1) ≤ q * slack t) (N : ℕ) :
    ∑ t ∈ Finset.range N, slack t
      ≤ slack 0 * (1 - q ^ N) / (1 - q) := by
  have hdec : ∀ t, slack t ≤ q ^ t * slack 0 := fun t =>
    Hagi.Probability.compounding_bound q hq0 slack hslack t
  induction N with
  | zero => simp
  | succ n ih =>
    have hqn : 0 ≤ q ^ n := pow_nonneg hq0 n
    have h1 : (0:ℝ) < 1 - q := by linarith
    have h2 := hdec n
    have h3 : (1 - q) * slack n ≤ (1 - q) * (q ^ n * slack 0) :=
      mul_le_mul_of_nonneg_left h2 h1.le
    have h5 : (0:ℝ) ≤ q ^ n * slack 0 := mul_nonneg hqn hs0
    rw [Finset.sum_range_succ]
    calc ∑ t ∈ Finset.range n, slack t + slack n
        ≤ slack 0 * (1 - q ^ n) / (1 - q) + slack n :=
            add_le_add ih (le_refl _)
      _ ≤ slack 0 * (1 - q ^ (n + 1)) / (1 - q) := by
          have h4 : q ^ (n + 1) = q ^ n * q := pow_succ q n
          rw [h4]
          field_simp
          nlinarith [hqn, h5, h3]

/-- **`alternating_round_slack_summable`** — (СУММИРУЕМОСТЬ ОШИБКИ РАУНДА) составной зазор гварда раунда с
геометрическим затуханием (форма посылки `slack (t+1) ≤ (Δ/m)·slack t`;
доставка для части C·η_t — `alternating_zphase_one_step_error`)
имеет ВСЕ частичные суммы, ограниченные бюджетом геометрического ряда
`slack 0 * m/(m−Δ)`. Форма посылки: затухание — ГИПОТЕЗА;
цепь от контракции латентной ошибки к затуханию зазора задокументирована,
а не утверждается здесь. -/
theorem alternating_round_slack_summable {Δ : ℕ} {m : ℝ}
    (hm : 0 < m) (hΔm : (Δ : ℝ) < m)
    (slack : ℕ → ℝ) (hs0 : 0 ≤ slack 0)
    (hslack : ∀ t, slack (t + 1) ≤ ((Δ : ℝ) / m) * slack t)
    (N : ℕ) :
    ∑ t ∈ Finset.range N, slack t ≤ slack 0 * m / (m - Δ) := by
  set q : ℝ := (Δ : ℝ) / m with hq
  have hq0 : 0 ≤ q := by rw [hq]; exact div_nonneg (Nat.cast_nonneg _) hm.le
  have hq1 : q < 1 := by
    rw [hq]
    exact (div_lt_one hm).2 hΔm
  have hbound := slack_partial_sum hq0 hq1 slack hs0 hslack N
  have hqN : 0 ≤ q ^ N := pow_nonneg hq0 N
  have hp : (0:ℝ) < 1 - q := by linarith
  have hinner : slack 0 * (1 - q ^ N) ≤ slack 0 * 1 :=
    mul_le_mul_of_nonneg_left (by linarith) hs0
  have hle1 : slack 0 * (1 - q ^ N) / (1 - q)
      ≤ slack 0 * 1 / (1 - q) :=
    (div_le_div_iff₀ hp hp).2 (mul_le_mul_of_nonneg_right hinner hp.le)
  have hfinal : slack 0 * 1 / (1 - q) = slack 0 * m / (m - Δ) := by
    rw [hq]
    field_simp
  linarith [hbound, hle1, hfinal.ge]

end SlackSummable

/-! ## Телескоп траектории и бюджет спуска -/
section Trajectory

variable {γ : Type*}

/-- **`alternating_trajectory_bound`** — (ТЕЛЕСКОП
ТРАЕКТОРИИ) траектория раундов `y 0, y 1, …`, каждый из которых удовлетворяет
посылке строгого падения с падением на раунд `d t` (форма посылки),
телескопически даёт: конечная видимая энергия не больше начальной минус
суммарное падение. -/
theorem alternating_trajectory_bound {E : γ → ℝ} (y : ℕ → γ)
    (d : ℕ → ℝ) (N : ℕ)
    (hstep : ∀ t < N, E (y (t + 1)) ≤ E (y t) - d t) :
    E (y N) ≤ E (y 0) - ∑ t ∈ Finset.range N, d t := by
  have hkey : ∀ (n : ℕ), (∀ t < n, E (y (t + 1)) ≤ E (y t) - d t) →
      E (y n) ≤ E (y 0) - ∑ t ∈ Finset.range n, d t := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : ∀ t < k, E (y (t + 1)) ≤ E (y t) - d t :=
        fun t ht => hk t (by omega)
      have hstep' := hk k (by omega)
      have hrec := ih hk'
      rw [Finset.sum_range_succ]
      have : E (y 0) - (∑ t ∈ Finset.range k, d t + d k)
          = E (y 0) - ∑ t ∈ Finset.range k, d t - d k := by ring
      rw [this]
      linarith
  exact hkey N hstep

/-- **`alternating_trajectory_descent_budget`** — (следствие о поле) при видимой энергии, ОГРАНИЧЕННОЙ СНИЗУ `Emin`
(честная посылка пола — неотрицательность или ограниченность снизу по
построению; ГИПОТЕЗА, а не заключение), полный спуск
строго убывающей траектории ограничен: Σ падений ≤
`E (y 0) − Emin`. В сочетании с `alternating_round_slack_
summable`: a per-round drop `d t = c − slack t` с геометрическим
зазором даёт кумулятивный бюджет спуска `c·N − slack 0·m/(m−Δ)
≤ E (y 0) − Emin`, ограничивая достижимое число гейтируемых
раундов (замечание, а не теорема — упаковка посылок на раунд
в цепь — следующее записанное утверждение). -/
theorem alternating_trajectory_descent_budget {E : γ → ℝ} (y : ℕ → γ)
    (d : ℕ → ℝ) (N : ℕ) (Emin : ℝ)
    (hfloor : ∀ t, Emin ≤ E (y t))
    (hstep : ∀ t < N, E (y (t + 1)) ≤ E (y t) - d t) :
    ∑ t ∈ Finset.range N, d t ≤ E (y 0) - Emin := by
  have hb := alternating_trajectory_bound (E := E) y d N hstep
  have hf := hfloor N
  linarith

end Trajectory

/-! ## Терминальное утверждение, конечная форма -/
section TerminalFinite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- **`alternating_rounds_converge`** — (ТЕРМИНАЛЬНАЯ
КОНЕЧНАЯ ФОРМА) на конечном пространстве конфигураций траектория
чередующихся раундов, вдоль которой видимая энергия на ИСТИННОМ
ядре с замороженным z* `pairwiseEnergy B (attentionK κ w f)` строго
убывает на каждой паре, имеет длину не больше числа РАЗЛИЧНЫХ
значений энергии — оценка ранжирования переиспользуется
(`greedy_strict_search_terminates` цитируется, а не переформулируется). Следовательно, бесконечный
строго улучшающий чередующийся запуск НЕ МОЖЕТ существовать: процесс
достигает раунда, где составной гвард отказывает (ЗАЯТИЕ —
честный терминальный исход; НЕ утверждение о глобальном минимуме).
Отношение к закреплённому негативу: БЕЗУСЛОВНОЕ аналитическое
утверждение о сходимости alternating_round_converges НЕ
существует; эта конечная/строгая версия утверждает
только ЗАВЕРШЕНИЕ. -/
theorem alternating_rounds_converge (B : ι → α → ℝ) (κ : ι → ι → ℝ)
    (w : ι → ι → ℝ) (f : α → α → ℝ) (l : List (ι → α))
    (h : l.Pairwise (fun a b =>
      pairwiseEnergy B (attentionK κ w f) b
        < pairwiseEnergy B (attentionK κ w f) a)) :
    l.length ≤ Fintype.card (Set.image
      (pairwiseEnergy B (attentionK κ w f))
      (Set.univ : Set (ι → α))) :=
  greedy_strict_search_terminates _ l h

end TerminalFinite

/-! ## Числовые якоря -/
section Anchors

/-- ЯКОРЬ (численная проверка суммы геометрического зазора): slack t = (1/2)^t
(q = Δ/m = 1/2, Δ = 1, m = 2): бюджет равен slack 0 * m/(m−Δ) = 2,
а частичная сумма Σ_{t<5} (1/2)^t = 31/16 ≤ 2 через саму
теорему. -/
example : ∑ t ∈ Finset.range 5, (1 / 2 : ℝ) ^ t ≤ 2 := by
  have h := alternating_round_slack_summable (Δ := 1) (m := 2)
    (by norm_num) (by norm_num) (fun t => (1 / 2 : ℝ) ^ t) (by norm_num)
    (fun t => by simp [pow_succ, mul_comm]) 5
  simp at h
  linarith

/-- ЯКОРЬ (численная проверка телескопа траектории): E = 10 − t,
d = 1, N = 3: окончательно 7 ≤ 10 − 3 через саму теорему. -/
example : (fun t => (10 : ℝ) - t) 3
    ≤ (fun t => (10 : ℝ) - t) 0 - ∑ _t ∈ Finset.range 3, (1 : ℝ) := by
  have h := alternating_trajectory_bound (E := fun t => (10 : ℝ) - t)
    (fun t => t) (fun _ => 1) 3
    (by intro _t _; simp only [Nat.cast_succ]; linarith)
  show (10:ℝ) - 3 ≤ 10 - 0 - ∑ _t ∈ Finset.range 3, (1:ℝ)
  exact_mod_cast h

end Anchors

/-! ## Фикстуры и свидетели -/
section Fixture

/-- **`fan2`** — связывание значений-согласования на `Bool`
(`f a b = −1` тогда и только тогда, когда `a = b`). -/
noncomputable def fan2 : Bool → Bool → ℝ := fun a b => if a = b then -1 else 0

/-- **`yan2`** — несовпадающая фикстура на `Fin 2` (ячейка 0 ≠ ячейка 1). -/
noncomputable def yan2 : Fin 2 → Bool := ![true, false]

/-- Числовой якорь (Fin 2 / Bool, ПРИМЕНЁН через теорему о раунде):
при постоянных весах (`w1 = w2`, так что латентный зазор `Lsm·η = 0`),
точных полях (ε = 0) и ядре согласования перемещение ячейки 0
`![true, false]` в `false` СОГЛАСУЕТСЯ с ячейкой 1 и СТРОГО понижает
энергию `0 → −2` — теорема о раунде срабатывает на конкретном
экземпляре, а не только на тождестве norm_num. -/
example : pairwiseEnergy (fun _ _ => (0:ℝ))
    (attentionK (fun _ _ => (1:ℝ)) (fun _ _ => (1:ℝ)) fan2)
    (Function.update yan2 0 false)
    < pairwiseEnergy (fun _ _ => (0:ℝ))
    (attentionK (fun _ _ => (1:ℝ)) (fun _ _ => (1:ℝ)) fan2) yan2 := by
  refine alternating_round_nonincreasing (κmax := 1) (fmax := 1)
    (Lsm := 0) (η := 0) (ε := 0)
    (fun _ _ => (0:ℝ))
    (fun _ _ => (1:ℝ)) (fun _ _ => (1:ℝ)) (fun _ _ => (1:ℝ)) fan2
    (fun i j => ⟨by norm_num, le_refl _⟩)
    (fun a b => by unfold fan2; split <;> simp) (by norm_num)
    (fun i j => by simp) yan2 0 false
    (fun _ b => localField (fun _ _ => (0:ℝ))
      (attentionK (fun _ _ => (1:ℝ)) (fun _ _ => (1:ℝ)) fan2) yan2 0 b)
    (fun b => by
      unfold localField attentionK attentionCoupling fan2 yan2
      simp)
    (by
      unfold localField attentionK attentionCoupling fan2 yan2
      simp)

end Fixture

end Hagi.Model.EnergyReasoning

