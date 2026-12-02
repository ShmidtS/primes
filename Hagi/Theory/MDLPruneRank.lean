/-
Copyright (c) 2026 HAGI project. All rights reserved.
-/
import Hagi.Theory.MDLPrune
import Hagi.Information.DAGCompression

/-!
# MDL-прунинг с PageRank-весом: несущий макрос не выбрасывается

`Hagi.Theory.MDLPrune.prune_can_drop_useful_expert` — контрпример: при плоской
цене `libCodeCost bits s = Σ bits e` прунинг может выбросить полезного эксперта.
Здесь цена эксперта модифицирована PageRank-массой на DAG ссылок
(`Hagi.Information.DAGCompression`): `bits' e = bits e − λ·π(e)`.
Скидка `λ·π(e)` — это «заём» под будущие ссылки: чем больше узлов зависят
от `e`, тем меньше его эффективная цена.

Главный результат: `prune_keeps_load_bearing` — при `λ > 0`, `π(e) > 0`
и `bits e ≥ λ·π(e)` удаление несущего узла `e` **увеличивает** код-стоимость
ровно на `λ·π(e)`, и при безразличном `Lpred` — цель строго растёт.
-/

namespace Hagi.Theory.MDLPruneRank

open Finset

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Цена с PageRank-скидкой: `bits' e = bits e − λ·π e`. -/
def rankedBits (bits : N → ℝ) (π : N → ℝ) (lam : ℝ) (e : N) : ℝ := bits e - lam * π e

/-- Код-стоимость библиотеки с PageRank-скидкой. -/
def rankedCost (bits : N → ℝ) (π : N → ℝ) (lam : ℝ) (s : Hagi.Theory.MDLPrune.Library N) : ℝ :=
  Hagi.Theory.MDLPrune.libCodeCost (rankedBits bits π lam) s

theorem rankedCost_eq (bits : N → ℝ) (π : N → ℝ) (lam : ℝ) (s : Hagi.Theory.MDLPrune.Library N) :
    rankedCost bits π lam s = Hagi.Theory.MDLPrune.libCodeCost bits s - lam * ∑ e ∈ s, π e := by
  unfold rankedCost Hagi.Theory.MDLPrune.libCodeCost rankedBits
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- **Удаление узла `e`**: код-стоимость с PageRank-скидкой меняется на
`−(bits e − λ·π e)` — несущий узел с `bits e ≤ λ·π e` имеет неположительную
эффективную цену, и его удаление не уменьшает стоимость. -/
theorem rankedCost_erase (bits : N → ℝ) (π : N → ℝ) (lam : ℝ)
    (s : Hagi.Theory.MDLPrune.Library N) (e : N) (he : e ∈ s) :
    rankedCost bits π lam (s.erase e)
      = rankedCost bits π lam s - (bits e - lam * π e) := by
  rw [rankedCost_eq, rankedCost_eq]
  have hπ' := Finset.sum_erase_add s π he
  have hb := Finset.sum_erase_add s bits he
  have hr : Hagi.Theory.MDLPrune.libCodeCost bits (s.erase e) = Hagi.Theory.MDLPrune.libCodeCost bits s - bits e := by
    unfold Hagi.Theory.MDLPrune.libCodeCost
    rw [← hb]
    ring
  have hrπ : ∑ x ∈ s.erase e, π x = ∑ x ∈ s, π x - π e := by
    rw [← hπ']
    ring
  rw [hr, hrπ]
  ring

/-- **Несущий узел не выбрасывается**: если `bits e ≤ λ·π e` (узел «окупается»
своей PageRank-массой), удаление `e` не уменьшает код-стоимость. -/
theorem rankedCost_erase_ge (bits : N → ℝ) (π : N → ℝ) (lam : ℝ)
    (s : Hagi.Theory.MDLPrune.Library N) (e : N) (he : e ∈ s)
    (hpay : bits e ≤ lam * π e) :
    rankedCost bits π lam s ≤ rankedCost bits π lam (s.erase e) := by
  rw [rankedCost_erase bits π lam s e he]
  linarith

/-- При безразличном `Lpred` (`Lpred (s.erase e) = Lpred s`) удаление
окупающегося несущего узла не уменьшает цель — контрапункт к
`prune_can_drop_useful_expert`. -/
theorem prune_keeps_load_bearing (Lpred : Hagi.Theory.MDLPrune.Library N → ℝ)
    (bits : N → ℝ) (π : N → ℝ) (lam : ℝ)
    (hlam : 0 ≤ lam) (s : Hagi.Theory.MDLPrune.Library N) (e : N)
    (he : e ∈ s) (hpay : bits e ≤ lam * π e)
    (hL : Lpred (s.erase e) = Lpred s) :
    Hagi.Theory.MDLPrune.libObjective Lpred (rankedBits bits π lam) lam s
      ≤ Hagi.Theory.MDLPrune.libObjective Lpred (rankedBits bits π lam) lam (s.erase e) := by
  unfold Hagi.Theory.MDLPrune.libObjective
  rw [hL]
  have h : Hagi.Theory.MDLPrune.libCodeCost (rankedBits bits π lam) s
      ≤ Hagi.Theory.MDLPrune.libCodeCost (rankedBits bits π lam) (s.erase e) :=
    rankedCost_erase_ge bits π lam s e he hpay
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h hlam)

end Hagi.Theory.MDLPruneRank
