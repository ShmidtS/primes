/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import Hagi.Math.Info.InfoCore

set_option linter.style.header false

/-!
# Попарная энергия категорий и её свободная энергия среднего поля

Дискретная попарная энергия (CRAM / arXiv:2611.17309)
на конечных конфигурациях переменных и свободная энергия среднего поля
на состояниях с произведением маргиналов, объединённые двумя точными тождествами.

* `pairwise_energy_onehot` — (E1a) свободная энергия среднего поля в
  one-hot состоянии маргиналов `δ_x` РАВНА дискретной энергии `H(x)`,
  точно, при любом `β` (энтропийный член `1 · log 1` исчезает):
  вершина симплекса произведений и есть конфигурация.
* `meanfield_decomposition` — (E1b) свободная энергия среднего поля
  в точности раскладывается как `F(p) = E_{∏p_i}[H] + (1/β) Σ_i Σ_a p i a · log (p i a)`;
  в форме энтропии Шеннона `F(p) = E_{∏p_i}[H] − (1/β) Σ_i H(p_i)` с
  `H(p_i) = −Σ_a p i a · log (p i a)`.

## Соглашение (закреплено задачей, E1)

Член взаимодействия — это сумма по УПОРЯДОЧЕННЫМ парам
`pairwiseInteractionSum K x = Σ_i Σ_{j ≠ i} K i j (x i) (x j)` и
энергия несёт множитель `1/2` снаружи него:
`pairwiseEnergy B K x = Σ_i B i (x i) + (1/2) * pairwiseInteractionSum K x`.
Это в точности форма CRAM `E_θ(p) = (1/β)Σ p log p + Σ Bᵀp +
(1/2)Σ_{i≠j} pᵢᵀ K_{ij} p_j`. NO symmetry of `K` не предполагается; при
симметричном `K` множитель `1/2` компенсирует упорядоченный двойной счёт, без
симметрии это фиксированное соглашение — одно соглашение всюду в H и F,
поэтому `pairwise_energy_onehot` не несёт скрытой диагональной поправки.

## Предупреждение о знаковом адаптере (CRAM против классического Hopfield)

CRAM/EBR использует `exp(−E/T)`: НИЗКАЯ энергия = ВЫСОКИЙ условный логит (условные
логиты в `Hagi.Model.EnergyReasoning.Pseudolikelihood` — это
`z_ia = −H(y^{i←a})`). Классический файл Hopfield
`Hagi/StatMech/Hopfield/Model.lean` использует ПРОТИВОПОЛОЖНОЕ соглашение
`Z = Σ_σ exp(β·E(σ))` с гамильтонианом `H = −E`. Любой мост между
этим модулем и классическим Hopfield ОБЯЗАН проходить через явный знаковый
адаптер; такой мост здесь не заявляется (область E2+).

## Честные границы

* `expectedPairwiseEnergy` упаковывает ожидание по произведению маргиналов на
  уровне маргиналов (`P(X_i = a, X_j = b) = p i a * p j b` при
  независимости); упаковка в терминах теории меры не заявляется.
* Здесь ничего не утверждается о спуске, сходимости или корректности
  какого-либо правила обновления — это сертификаты уровня E2+, а не тождества E1.
-/

namespace Hagi.Energy

section Definitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Сумма взаимодействия упорядоченных пар
`Σ_i Σ_{j ≠ i} K i j (x i) (x j)` (соглашение E1: множитель `1/2`
энергии компенсирует упорядоченный двойной счёт; симметрия `K`
не предполагается). -/
noncomputable def pairwiseInteractionSum (K : ι → ι → α → α → ℝ)
    (x : ι → α) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ \ {i}, K i j (x i) (x j)

/-- Дискретная попарная энергия на конфигурациях
`H(x) = Σ_i B i (x i) + (1/2) * pairwiseInteractionSum K x`
(унарные поля `B`, попарные связи `K`). -/
noncomputable def pairwiseEnergy (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ) (x : ι → α) : ℝ :=
  ∑ i, B i (x i) + (1 / 2) * pairwiseInteractionSum K x

/-- Состояние one-hot маргиналов в конфигурации `x`
(вершина `δ_x` симплекса произведений). -/
noncomputable def oneHotState (x : ι → α) : ι → (α → ℝ) :=
  fun i => Pi.single (x i) 1

/-- Свободная энергия среднего поля на состояниях с произведением
маргиналов `p`, сырая форма CRAM: `F(p) = (1/β) Σ_i Σ_a p i a · log (p i a)
+ Σ_i Σ_a B i a * p i a + (1/2) Σ_i Σ_{j≠i} Σ_a Σ_b K i j a b *
(p i a * p j b)`. -/
noncomputable def meanFieldFreeEnergy (β : ℝ) (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ) (p : ι → (α → ℝ)) : ℝ :=
  (1 / β) * ∑ i, ∑ a, p i a * Real.log (p i a)
  + ∑ i, ∑ a, B i a * p i a
  + (1 / 2) * ∑ i, ∑ j ∈ Finset.univ \ {i}, ∑ a, ∑ b, K i j a b * (p i a * p j b)

/-- Ожидание дискретной энергии `pairwiseEnergy` под
произведением мер маргиналов `p` (независимые координаты:
`P(X_i = a, X_j = b) = p i a * p j b`):
`E_{∏p_i}[H] = Σ_i Σ_a B i a * p i a + (1/2) Σ_{i≠j} Σ_a Σ_b
K i j a b * (p i a * p j b)`. -/
noncomputable def expectedPairwiseEnergy (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ) (p : ι → (α → ℝ)) : ℝ :=
  ∑ i, ∑ a, B i a * p i a
  + (1 / 2) * ∑ i, ∑ j ∈ Finset.univ \ {i}, ∑ a, ∑ b, K i j a b * (p i a * p j b)

end Definitions

/-! ## Конкретный носитель 2×2 (переменные на Fin 2, значения Bool) -/

section Carrier

noncomputable def Bex : Fin 2 → Bool → ℝ := fun i a => if a then (i : ℝ) + 1 else 0
noncomputable def Kex : Fin 2 → Fin 2 → Bool → Bool → ℝ :=
  fun i j a b => if a && b then (i : ℝ) + (j : ℝ) + 1 else 0
noncomputable def xex : Fin 2 → Bool := fun i => i == 0
noncomputable def xtt : Fin 2 → Bool := fun _ => true

/-- Проверка непустоты: `x = (true, false)` — недиагональные упорядоченные пары
`(0,1)`, `(1,0)` каждая попадает на ложный литерал, взаимодействие `0`. -/
example : pairwiseInteractionSum Kex xex = 0 := by
  simp [pairwiseInteractionSum, Fin.sum_univ_two, xex, Kex, Finset.sum_singleton]

/-- Проверка непустоты: `x = (true, true)` — упорядоченные пары `(0,1)` и
`(1,0)` дают вклад `2` каждая, сумма взаимодействия `4` (НЕ `8`: упорядоченная
сумма считает оба направления по одному разу, `1/2` в энергии восстанавливает
вес ребра). -/
example : pairwiseInteractionSum Kex xtt = 4 := by
  simp [pairwiseInteractionSum, Fin.sum_univ_two, xtt, Kex, Finset.sum_singleton]
  norm_num

/-- Проверка непустоты: `H(xtt) = Σ B (1 + 2) + (1/2) * 4 = 5`. -/
example : pairwiseEnergy Bex Kex xtt = 5 := by
  have h : pairwiseInteractionSum Kex xtt = 4 := by
    simp [pairwiseInteractionSum, Fin.sum_univ_two, xtt, Kex,
      Finset.sum_singleton]
    norm_num
  simp [pairwiseEnergy, h, Fin.sum_univ_two, Bex, xtt]
  norm_num

end Carrier

section Identities

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- (E1a) Свободная энергия среднего поля в one-hot состоянии `δ_x` —
В ТОЧНОСТИ дискретная энергия `H(x)` — при любом `β` (также `β = 0`:
энтропийный член `1 · log 1 = 0` убивает множитель `(1/β)`). Вершина
симплекса произведений и есть сама конфигурация: ничего
в `δ_x` не сглаживается. -/
theorem pairwise_energy_onehot (β : ℝ) (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ) (x : ι → α) :
    meanFieldFreeEnergy β B K (oneHotState x) = pairwiseEnergy B K x := by
  rw [meanFieldFreeEnergy]
  have hent : ∑ i, ∑ a, oneHotState x i a * Real.log (oneHotState x i a) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases h : a = x i
    · subst h; simp [oneHotState]
    · simp [oneHotState, Pi.single_apply, h]
  rw [hent, mul_zero, zero_add, pairwiseEnergy]
  have hB : ∑ i, ∑ a, B i a * oneHotState x i a = ∑ i, B i (x i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [oneHotState, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.mem_univ]
  have hK : ∑ i, ∑ j ∈ Finset.univ \ {i}, ∑ a, ∑ b,
      K i j a b * (oneHotState x i a * oneHotState x j b)
      = pairwiseInteractionSum K x := by
    rw [pairwiseInteractionSum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at hj
    simp [oneHotState, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.mem_univ]
  rw [hB, hK]

omit [DecidableEq α] in
/-- (E1b) Точное разложение среднего поля:
`F(p) = E_{∏p_i}[H] + (1/β) Σ_i Σ_a p i a · log (p i a)` — свободная
энергия есть ожидание энергии по произведению маргиналов плюс (отрицательная)
энтропийная надбавка. В форме Шеннона
`F(p) = E_{∏p_i}[H] − (1/β) Σ_i H(p_i)`, `H(p_i) = −Σ_a p i a · log (p i a)`.
Содержание произведения мер сидит в `expectedPairwiseEnergy`
(`P(X_i = a, X_j = b) = p i a * p j b`); само тождество — это
точная перестановка сырой формы CRAM. -/
theorem meanfield_decomposition (β : ℝ) (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ) (p : ι → (α → ℝ)) :
    meanFieldFreeEnergy β B K p
      = expectedPairwiseEnergy B K p
        + (1 / β) * ∑ i, ∑ a, p i a * Real.log (p i a) := by
  rw [meanFieldFreeEnergy, expectedPairwiseEnergy]
  ring

end Identities

end Hagi.Energy
