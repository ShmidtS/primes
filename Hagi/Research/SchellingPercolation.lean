/-
Copyright (c) 2026 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/
import Hagi.Research.Schelling
import Hagi.Research.Site

/-!
Карантин (происхождение): архивный исследовательский код вне сборки по умолчанию; не живой код.
# Точный конечный мост между локальной совместимостью и перколяцией узлов

Добавление рёбер сохраняет отфильтрованную мощность совместимых соседей, но локальное
удовлетворение сохраняется только с явной старой посылкой непустого счёта
`k ≤ G.degree v`: квота `min k degree` может расти вместе с графом.

На `paritySeed` порог 1 имеет ровно две открытые диагональные ячейки. Прямой конечный
расчёт показывает, что открытый граф не имеет рёбер, каждая ячейка локально
удовлетворена при `k = 1`, и применима существующая теорема об отсутствии кроссинга. При
пороге 2 применим существующий свидетель кроссинга, а постоянная отрицательная
совместимость делает каждую ячейку неудовлетворённой. Постоянная положительная совместимость —
отдельно выбранные локальные данные, при которых каждая ячейка удовлетворена. Здесь нет
ни критической точки, ни асимптотической компоненты, ни обучения, ни качества модели.
-/

set_option relaxedAutoImplicit false

namespace Hagi.Optimization.SchellingPercolation

open Hagi.Optimization.Schelling Hagi.Percolation

universe u

variable {Vertex : Type u}

open Classical in
/-- Добавление рёбер сохраняет каждого старого совместимого реального соседа. -/
theorem localCompatibleDegree_mono (G G' : SimpleGraph Vertex)
    (compatibility : Vertex → Vertex → ℝ) (k : ℕ) (v : Vertex)
    [Fintype (G.neighborSet v)] [Fintype (G'.neighborSet v)] (hGG' : G ≤ G') :
    localCompatibleDegree G compatibility k v ≤
      localCompatibleDegree G' compatibility k v := by
  change (((G.neighborFinset v).filter fun w =>
    (k : ℝ) ≤ compatibility v w).card : ENNReal) ≤
      (((G'.neighborFinset v).filter fun w =>
        (k : ℝ) ≤ compatibility v w).card : ENNReal)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  intro w hw
  rw [SimpleGraph.mem_neighborFinset] at hw ⊢
  exact hGG' hw

open Classical in
/-- При непустой старой квоте локальное удовлетворение переживает добавление рёбер.
Оба минимума равны `k`; это не безусловная теорема монотонности. -/
theorem locallySatisfied_mono_of_le (G G' : SimpleGraph Vertex)
    (compatibility : Vertex → Vertex → ℝ) (k : ℕ) (v : Vertex)
    [Fintype (G.neighborSet v)] [Fintype (G'.neighborSet v)]
    (hGG' : G ≤ G') (hk : k ≤ G.degree v)
    (hs : locallySatisfied G compatibility k v) :
    locallySatisfied G' compatibility k v := by
  have hk' : k ≤ G'.degree v :=
    hk.trans (SimpleGraph.degree_le_of_le hGG')
  have hmin : min k (G.degree v) = k := Nat.min_eq_left hk
  have hmin' : min k (G'.degree v) = k := Nat.min_eq_left hk'
  simp only [locallySatisfied, hmin] at hs
  simp only [locallySatisfied, hmin']
  exact hs.trans (localCompatibleDegree_mono G G' compatibility k v hGG')

open Classical in
/-- При пороге 1 открыты ровно две диагональные ячейки. -/
private theorem parity_open1 (c : Hagi.Percolation.V 2) :
    openAt 1 paritySeed c ↔ c = (0, 0) ∨ c = (1, 1) := by
  fin_cases c <;> norm_num [openAt, paritySeed, seedParity]

open Classical in
/-- При пороге 1 каждая ячейка изолирована: открытые ячейки только диагональные. -/
private theorem parity_isolated1 (c : Hagi.Percolation.V 2) :
    (openGraph (openAt 1 paritySeed)).IsIsolated c := by
  intro w hAdj
  fin_cases c <;> fin_cases w <;>
    norm_num [openGraph, openAt, paritySeed, seedParity, cellAdj, step] at hAdj

open Classical in
/-- При пороге 2 у каждой ячейки есть горизонтальный сосед в открытом графе. -/
private theorem parity_degree_pos2 (c : Hagi.Percolation.V 2) :
    0 < (openGraph (openAt 2 paritySeed)).degree c := by
  rw [SimpleGraph.degree_pos_iff_exists_adj]
  fin_cases c
  · exact ⟨(0, 1), by
      norm_num [openGraph, cellAdj, step, openAt, paritySeed, seedParity]⟩
  · exact ⟨(0, 0), by
      norm_num [openGraph, cellAdj, step, openAt, paritySeed, seedParity]⟩
  · exact ⟨(1, 1), by
      norm_num [openGraph, cellAdj, step, openAt, paritySeed, seedParity]⟩
  · exact ⟨(1, 0), by
      norm_num [openGraph, cellAdj, step, openAt, paritySeed, seedParity]⟩

open Classical in
/-- Мощность совместимых соседей при `k = 1` обращается в нуль для константы `-1`. -/
private theorem parity_negative2 (c : Hagi.Percolation.V 2) :
    ¬ locallySatisfied (openGraph (openAt 2 paritySeed))
      (fun _ _ => (-1 : ℝ)) 1 c := by
  have hdegree := parity_degree_pos2 c
  have hmin : min 1 ((openGraph (openAt 2 paritySeed)).degree c) = 1 :=
    Nat.min_eq_left hdegree
  have hcount : localCompatibleDegree (openGraph (openAt 2 paritySeed))
      (fun _ _ => (-1 : ℝ)) 1 c = 0 := by
    norm_num [localCompatibleDegree]
  intro hs
  simp only [locallySatisfied, hmin, hcount] at hs
  norm_num at hs

open Classical in
/-- Выбранная совместимость — константа `+1` — допускает каждого реального соседа q2. -/
private theorem parity_positive2 (c : Hagi.Percolation.V 2) :
    locallySatisfied (openGraph (openAt 2 paritySeed))
      (fun _ _ => (1 : ℝ)) 1 c := by
  have hcount : localCompatibleDegree (openGraph (openAt 2 paritySeed))
      (fun _ _ => (1 : ℝ)) 1 c =
        ((openGraph (openAt 2 paritySeed)).degree c : ENNReal) := by
    norm_num [localCompatibleDegree]
  simp only [locallySatisfied, hcount]
  exact Nat.cast_le.mpr (Nat.min_le_right _ _)

open Classical in
/-- Точная граница q1: изоляция локально одобряет каждую ячейку, но не даёт
кроссинга. Локальное утверждение вычисляется из изоляции, а не наоборот. -/
theorem parity_boundary1 :
    (∀ c, openAt 1 paritySeed c ↔ c = (0, 0) ∨ c = (1, 1)) ∧
      (∀ c, (openGraph (openAt 1 paritySeed)).IsIsolated c) ∧
      (∀ c, locallySatisfied (openGraph (openAt 1 paritySeed))
        (fun _ _ => (-1 : ℝ)) 1 c) ∧
      ¬ crossing rowTop rowBot 1 paritySeed := by
  refine ⟨parity_open1, parity_isolated1, ?_, parity_not_crossing1⟩
  intro c
  exact locallySatisfied_isolated _ _ _ _ (parity_isolated1 c)

open Classical in
/-- Точная положительная связность q2 и локальные фикстуры знаков. Вместе с
компонентой локального удовлетворения q1 из `parity_boundary1` компонента отрицательного q2
опровергает безусловное сохранение локального удовлетворения при вложении графов. -/
theorem parity_threshold2 :
    openGraph (openAt 1 paritySeed) ≤ openGraph (openAt 2 paritySeed) ∧
      crossing rowTop rowBot 2 paritySeed ∧
      (∀ c, ¬ locallySatisfied (openGraph (openAt 2 paritySeed))
        (fun _ _ => (-1 : ℝ)) 1 c) ∧
      (∀ c, locallySatisfied (openGraph (openAt 2 paritySeed))
        (fun _ _ => (1 : ℝ)) 1 c) := by
  refine ⟨?_, parity_crossing2, parity_negative2, parity_positive2⟩
  intro x y hxy
  have hle : (1 : ℕ) ≤ 2 := by omega
  exact ⟨hxy.1, Nat.lt_of_lt_of_le hxy.2.1 hle,
    Nat.lt_of_lt_of_le hxy.2.2 hle⟩

end Hagi.Optimization.SchellingPercolation
