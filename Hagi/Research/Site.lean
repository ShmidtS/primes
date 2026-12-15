/-
Copyright (c) 2026 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

open scoped Classical

set_option linter.style.header false

/-!
Карантин (происхождение): архивный исследовательский код вне сборки по умолчанию; не живой код.

# Перколяция по узлам на конечной квадратной решётке (слои 1–2)

Контрольная система для вопроса о пороге HAGI (аудит §5): КОНКРЕТНАЯ
случайная микродинамика, из которой возникает макросвойство (пересечение).
Здесь всё конечно и точно — никакое асимптотическое утверждение не
выдаётся за доказанное.

* Слой 1 (геометрия): решётка `L × L` `V = Fin L × Fin L`,
  смежность ячеек `cellAdj` и подграф открытых ячеек
  `openGraph S` (рёбра только между открытыми ячейками).
* Слой 2 (случайность): общий случайный seed `ω : V → Fin M`
  (один независимый равномерный уровень на ячейку) и пороговая
  фильтрация `openAt qv ω c = (ω c).val < qv`. Большие пороги открывают
  БОЛЬШЕ ячеек на ТОМ ЖЕ seed — стандартная связка, поэтому
  вложенность структурна.
* Пересечение `crossing T B qv ω`: некоторая ячейка верхнего множества `T` и
  некоторая ячейка нижнего множества `B` соединены через открытые
  ячейки (T/B — параметры: покрыта любая связка границ —
  лево-право, верх-низ или иная).

Теоремы (утверждения аудита 1–3, все точные):

* `crossing_mono` — открытие дополнительных ячеек никогда не разрушает
  существующий путь пересечения (утверждение 1): больший порог даёт
  надграф графа открытых ячеек на том же seed;
* `R_monotone` — вероятность пересечения `R`, определённая как ТОЧНАЯ
  конечная сумма индикатора пересечения по всем конфигурациям seed при
  равномерной мере (утверждение 3: точное перечисление — дефиниционально),
  не убывает по порогу на том же seed (утверждение 2) — в силу поточечной
  вложенности, без теории меры;
  теории меры;
* `card_Ω` — пространство seed имеет ровно `M ^ (L*L)` состояний, поэтому
  `R` — равномерное среднее индикатора пересечения.

Честная граница (утверждение аудита 4): решёточный порог
`p_c ≈ 0.5927` бесконечной квадратной перколяции по узлам здесь НЕ
выводится — никакая асимптотика не притворяется. Мост к взлёту HAGI
(пороговый закон, ВЫВЕДЕННЫЙ из микродинамики, а не принятый по сертификату) —
это пробел слоя 4 из аудита; модуль делает этот пробел конкретным, а не
аналогичным.
-/

namespace Hagi.Percolation

variable {L M : ℕ}

/-- Вершины решётки. -/
abbrev V (L : ℕ) := Fin L × Fin L

/-- Один шаг смежности в фиксированном направлении (ранги). -/
def step (x y : ℕ) : Prop := x + 1 = y ∨ y + 1 = x

/-- Смежность ячеек: одна строка или один столбец, на шаг друг от друга. -/
def cellAdj (a b : V L) : Prop :=
  (a.1 = b.1 ∧ step a.2.val b.2.val) ∨
  (a.2 = b.2 ∧ step a.1.val b.1.val)

theorem cellAdj_symm (a b : V L) (hab : cellAdj a b) : cellAdj b a := by
  rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨h1.symm, ?_⟩
    rcases h2 with h | h
    · exact Or.inr h
    · exact Or.inl h
  · refine Or.inr ⟨h1.symm, ?_⟩
    rcases h2 with h | h
    · exact Or.inr h
    · exact Or.inl h

theorem cellAdj_loopless (a : V L) : ¬ cellAdj a a := by
  intro hab
  rcases hab with ⟨_, h⟩ | ⟨_, h⟩
  · rcases h with h | h <;> omega
  · rcases h with h | h <;> omega

/-- (Неориентированный) граф решётки на всех ячейках. -/
def cellGraph : SimpleGraph (V L) where
  Adj := cellAdj
  symm := ⟨fun a b hab => cellAdj_symm a b hab⟩
  loopless := ⟨fun a hab => cellAdj_loopless a hab⟩

/-- Подграф открытых ячеек: ребро есть только между двумя ОТКРЫТЫМИ
ячейками конфигурации `S`. -/
def openGraph (S : V L → Prop) : SimpleGraph (V L) where
  Adj a b := cellAdj a b ∧ S a ∧ S b
  symm := ⟨fun a b hab => ⟨cellAdj_symm a b hab.1, hab.2.2, hab.2.1⟩⟩
  loopless := ⟨fun a hab => cellAdj_loopless a hab.1⟩

/-- Открытые ячейки при пороге `qv` на seed `ω`: ячейка `c` открыта
тогда и только тогда, когда её независимый равномерный уровень ниже порога. -/
def openAt (qv : ℕ) (ω : V L → Fin M) (c : V L) : Prop :=
  (ω c).val < qv

/-- **Событие пересечения**: некоторая ячейка верхнего множества `T` и
некоторая ячейка нижнего множества `B` соединены через открытые ячейки. -/
def crossing (T B : V L → Prop) (qv : ℕ) (ω : V L → Fin M) : Prop :=
  ∃ a b, T a ∧ B b ∧ (openGraph (openAt qv ω)).Reachable a b

/-- **Утверждение 1 (аудит)**: открытие дополнительных ячеек никогда не
разрушает существующий путь пересечения. Структурно: больший порог даёт
НАДГРАФ графа открытых ячеек на том же seed, а достижимость монотонна по
надграфам. -/
theorem crossing_mono (T B : V L → Prop) (ω : V L → Fin M)
    {qv qv' : ℕ} (hqq : qv ≤ qv') (hc : crossing T B qv ω) :
    crossing T B qv' ω := by
  classical
  obtain ⟨a, b, hT', hB', hreach⟩ := hc
  have hSsub : ∀ c : V L, openAt qv ω c → openAt qv' ω c := fun c hc =>
    Nat.lt_of_lt_of_le hc hqq
  have hgle : openGraph (openAt qv ω) ≤ openGraph (openAt qv' ω) := by
    intro x y hxy
    exact ⟨hxy.1, hSsub _ hxy.2.1, hSsub _ hxy.2.2⟩
  exact ⟨a, b, hT', hB', SimpleGraph.Reachable.mono hgle hreach⟩

/-- Пространство seed: один независимый равномерный уровень на ячейку. -/
abbrev Ω (L M : ℕ) := V L → Fin M

/-- Решётка `L × L` имеет ровно `L*L` ячеек, поэтому пространство seed
имеет ровно `M ^ (L*L)` конфигураций (утверждение 3: точное
перечисление — дефиниционально). -/
theorem card_Ω : Fintype.card (Ω L M) = M ^ (L * L) := by
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, pow_mul]

/-- **R_L**: вероятность пересечения при пороге `qv` — ТОЧНАЯ конечная
сумма индикатора пересечения по всем
конфигурациям seed при равномерной мере на `Ω` (утверждение 3).
Без сэмплирования, без приближений. -/
noncomputable def R (M : ℕ) (T B : V L → Prop) (qv : ℕ) : ℝ :=
  ((Fintype.card (Ω L M) : ℕ) : ℝ)⁻¹
    * ∑ ω ∈ (Finset.univ : Finset (Ω L M)),
      if crossing T B qv ω then (1 : ℝ) else 0

/-- **Утверждение 2 (аудит)**: вероятность пересечения не убывает при
открытии большего числа ячеек. Поточечно на ОБЩЕМ seed: событие пересечения
при меньшем пороге содержится в событии при большем, поэтому
событием при большем, поэтому
индикатор каждой конфигурации лишь растёт — аргумент связки, сделанный
точно и без теории меры. -/
theorem R_monotone (M : ℕ) (T B : V L → Prop) {qv qv' : ℕ} (hqq : qv ≤ qv') :
    R M T B qv ≤ R M T B qv' := by
  classical
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
  exact Finset.sum_le_sum fun ω _ => by
    by_cases h : crossing T B qv ω
    · rw [ite_eq_left h, ite_eq_left (crossing_mono T B ω hqq h)]
    · rw [ite_eq_right h]
      by_cases h2' : crossing T B qv' ω
      · rw [ite_eq_left h2']
        norm_num
      · rw [ite_eq_right h2']


/-! ### Скачок эмержентности: одна ячейка переворачивает макросвойство -/

/-- Seed чётности на решётке `2 × 2`: сумма рангов по модулю 2. -/
def seedParity (x y : ℕ) : Fin 2 :=
  ⟨(x + y) % 2, Nat.mod_lt _ (by omega)⟩

/-- Графы без рёбер соединяют вершину только с ней самой. -/
theorem edgeless_reachable_eq {V : Type*} {G : SimpleGraph V}
    (hno : ∀ x y : V, ¬ G.Adj x y) {u v : V} (h : G.Reachable u v) : u = v := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons hz _ => exact absurd hz (hno _ _)

/-- Seed чётности на решётке `2 × 2` (сумма рангов по модулю 2). -/
def paritySeed : V 2 → Fin 2 := fun c => seedParity c.1.val c.2.val

/-- Граница верхней строки для свидетеля эмержентности `2 × 2`. -/
def rowTop : V 2 → Prop := fun c => c.1.val = 0

/-- Граница нижней строки для свидетеля эмержентности `2 × 2`. -/
def rowBot : V 2 → Prop := fun c => c.1.val = 1

/-- На seed чётности пересечение никогда не выполняется при пороге 1:
единственные открытые ячейки `(0,0)` и `(1,1)` взаимно несмежны. -/
theorem parity_not_crossing1 :
    ¬ crossing rowTop rowBot 1 paritySeed := by
  classical
  rintro ⟨a, b, haT, hbB, hreach⟩
  have hno : ∀ x y : V 2, ¬ (openGraph (openAt 1 paritySeed)).Adj x y := by
    intro x y hp
    obtain ⟨hca, hx, hy⟩ := hp
    have hx1 : x = (0, 0) ∨ x = (1, 1) := by
      obtain ⟨x1, x2⟩ := x
      simp only [openAt] at hx
      have hx2 : (seedParity x1.val x2.val).val < 1 := hx
      simp only [seedParity] at hx2
      have h4 : x1.val = 0 ∨ x1.val = 1 := by
        have hlt := x1.isLt; omega
      have h5 : x2.val = 0 ∨ x2.val = 1 := by
        have hlt := x2.isLt; omega
      rcases h4 with h4 | h4
      · rcases h5 with h5 | h5
        · rw [h4, h5] at hx2
          left
          refine Prod.ext ?_ ?_
          · exact Fin.val_injective (by simp [h4])
          · exact Fin.val_injective (by simp [h5])
        · rw [h4, h5] at hx2; omega
      · rcases h5 with h5 | h5
        · rw [h4, h5] at hx2; omega
        · rw [h4, h5] at hx2
          simp only [Nat.mod_self] at hx2
          right
          refine Prod.ext ?_ ?_
          · exact Fin.val_injective (by simp [h4])
          · exact Fin.val_injective (by simp [h5])
    have hy1 : y = (0, 0) ∨ y = (1, 1) := by
      obtain ⟨y1, y2⟩ := y
      simp only [openAt] at hy
      have hy2 : (seedParity y1.val y2.val).val < 1 := hy
      simp only [seedParity] at hy2
      have h4 : y1.val = 0 ∨ y1.val = 1 := by
        have hlt := y1.isLt; omega
      have h5 : y2.val = 0 ∨ y2.val = 1 := by
        have hlt := y2.isLt; omega
      rcases h4 with h4 | h4
      · rcases h5 with h5 | h5
        · rw [h4, h5] at hy2
          left
          refine Prod.ext ?_ ?_
          · exact Fin.val_injective (by simp [h4])
          · exact Fin.val_injective (by simp [h5])
        · rw [h4, h5] at hy2; omega
      · rcases h5 with h5 | h5
        · rw [h4, h5] at hy2; omega
        · rw [h4, h5] at hy2
          simp only [Nat.mod_self] at hy2
          right
          refine Prod.ext ?_ ?_
          · exact Fin.val_injective (by simp [h4])
          · exact Fin.val_injective (by simp [h5])
    rcases hx1 with rfl | rfl <;>
    rcases hy1 with rfl | rfl
    · exact cellAdj_loopless _ hca
    · have h2 : ¬ cellAdj ((0 : Fin 2), (0 : Fin 2))
          ((1 : Fin 2), (1 : Fin 2)) := by simp [cellAdj, step]
      exact h2 hca
    · have h2 : ¬ cellAdj ((1 : Fin 2), (1 : Fin 2))
          ((0 : Fin 2), (0 : Fin 2)) := by simp [cellAdj, step]
      exact h2 hca
    · exact cellAdj_loopless _ hca
  have hab' : a = b := edgeless_reachable_eq hno hreach
  subst hab'
  have h0 : a.1.val = 0 := haT
  have h1 : a.1.val = 1 := hbB
  omega

/-- На seed чётности порог 2 открывает полный соединяющий путь
путь `(0,0) → (0,1) → (1,1)`. -/
theorem parity_crossing2 : crossing rowTop rowBot 2 paritySeed := by
  classical
  refine ⟨(0, 0), (1, 1), rfl, rfl, ⟨?_⟩⟩
  have h01 : (openGraph (openAt 2 paritySeed)).Adj (0, 0) (0, 1) := by
    refine ⟨?_, ?_, ?_⟩
    · simp [cellAdj, step]
    · simp [openAt, paritySeed, seedParity]
    · simp [openAt, paritySeed, seedParity]
  have h11 : (openGraph (openAt 2 paritySeed)).Adj (0, 1) (1, 1) := by
    refine ⟨?_, ?_, ?_⟩
    · simp [cellAdj, step]
    · simp [openAt, paritySeed, seedParity]
    · simp [openAt, paritySeed, seedParity]
  exact SimpleGraph.Walk.cons h01
    (SimpleGraph.Walk.cons h11 SimpleGraph.Walk.nil)

/-- **Свидетель скачка эмержентности** (контрольный результат слоя 3):
повышение порога с `1` до `2` ПЕРЕВОРАЧИВАЕТ макросвойство на ТОМ ЖЕ seed —
глобальная capability из ОДНОГО локального события. -/
theorem emergence_jump_witness :
    ∃ ω : V 2 → Fin 2,
      ¬ crossing rowTop rowBot 1 ω ∧ crossing rowTop rowBot 2 ω :=
  ⟨paritySeed, parity_not_crossing1, parity_crossing2⟩
/-- **Строгий скачок `R`** (слой 3, количественно): свидетель эмержентности
заставляет вероятность пересечения СТРОГО возрасти от порога `1` до порога
`2` на той же решётке `2 × 2` —
весь строгий прирост идёт от единственного seed `paritySeed`,
остальные seed лишь монотонно двигают индикатор. -/
theorem R_strict_jump :
    R 2 rowTop rowBot 1 < R 2 rowTop rowBot 2 := by
  classical
  have hc16 : (Fintype.card (Ω 2 2) : ℕ) = 16 := by rw [card_Ω]; norm_num
  have hcpos : (0 : ℝ) < ((Fintype.card (Ω 2 2) : ℕ) : ℝ) := by norm_num [hc16]
  set S1 : ℝ := ∑ ω ∈ (Finset.univ : Finset (Ω 2 2)),
    (if crossing rowTop rowBot 1 ω then (1 : ℝ) else 0) with hS1
  set S2 : ℝ := ∑ ω ∈ (Finset.univ : Finset (Ω 2 2)),
    (if crossing rowTop rowBot 2 ω then (1 : ℝ) else 0) with hS2
  have hR1 : R 2 rowTop rowBot 1
      = ((Fintype.card (Ω 2 2) : ℕ) : ℝ)⁻¹ * S1 := rfl
  have hR2 : R 2 rowTop rowBot 2
      = ((Fintype.card (Ω 2 2) : ℕ) : ℝ)⁻¹ * S2 := rfl
  have hd : ∀ ω : Ω 2 2,
      (if crossing rowTop rowBot 1 ω then (1 : ℝ) else 0)
        + ((if crossing rowTop rowBot 2 ω then (1 : ℝ) else 0)
            - (if crossing rowTop rowBot 1 ω then (1 : ℝ) else 0))
      = (if crossing rowTop rowBot 2 ω then (1 : ℝ) else 0) := by
    intro ω
    by_cases hc1 : crossing rowTop rowBot 1 ω
    · rw [ite_eq_left hc1, ite_eq_left (crossing_mono rowTop rowBot ω (Nat.le_succ 1) hc1)]; ring
    · rw [ite_eq_right hc1]
      by_cases hc2 : crossing rowTop rowBot 2 ω
      · rw [ite_eq_left hc2]; ring
      · rw [ite_eq_right hc2]; ring
  have hps : (if crossing rowTop rowBot 2 paritySeed then (1 : ℝ) else 0)
      - (if crossing rowTop rowBot 1 paritySeed then (1 : ℝ) else 0) = 1 := by
    rw [ite_eq_left parity_crossing2, ite_eq_right parity_not_crossing1]; ring
  have hnn : ∀ ω ∈ (Finset.univ : Finset (Ω 2 2)),
      (0 : ℝ) ≤ (if crossing rowTop rowBot 2 ω then (1 : ℝ) else 0)
        - (if crossing rowTop rowBot 1 ω then (1 : ℝ) else 0) := by
    intro ω _
    by_cases hc1 : crossing rowTop rowBot 1 ω
    · rw [ite_eq_left hc1, ite_eq_left (crossing_mono rowTop rowBot ω (Nat.le_succ 1) hc1)]; norm_num
    · rw [ite_eq_right hc1]; split <;> norm_num
  set D : ℝ := ∑ ω ∈ (Finset.univ : Finset (Ω 2 2)),
    ((if crossing rowTop rowBot 2 ω then (1 : ℝ) else 0)
      - (if crossing rowTop rowBot 1 ω then (1 : ℝ) else 0)) with hD
  have h1le : (1 : ℝ) ≤ D := by
    have hge := Finset.single_le_sum hnn (Finset.mem_univ paritySeed)
    rw [← hD] at hge
    rw [← hps]
    exact hge
  have hsum : S1 + 1 ≤ S2 := by
    have hgc : S2 = ∑ ω ∈ (Finset.univ : Finset (Ω 2 2)),
        ((if crossing rowTop rowBot 1 ω then (1 : ℝ) else 0)
          + ((if crossing rowTop rowBot 2 ω then (1 : ℝ) else 0)
              - (if crossing rowTop rowBot 1 ω then (1 : ℝ) else 0))) := by
      rw [hS2]
      exact Finset.sum_congr rfl fun ω _ => (hd ω).symm
    rw [hgc, Finset.sum_add_distrib, ← hS1, ← hD]
    linarith [h1le]
  rw [hR1, hR2, inv_mul_eq_div, inv_mul_eq_div]
  rw [div_lt_div_iff₀ hcpos hcpos]
  nlinarith [hsum, hcpos]

/-! ### Интерфейс пороговой системы (унификация с линией HAGI) -/

/-- **Монотонная пороговая система** (общая форма за перколяцией `R` и
моделями capability HAGI `θ`): семейство «уровней capability»,
индексированное интенсивностью, не убывающее по интенсивности. И `R_monotone`
(перколяция: интенсивность = порог), и модели growth-θ из аудита
(интенсивность = поглощённый кредит) — экземпляры этой формы, поэтому
аргументы монотонного порога — например, доминирование Парето
оптимального разбиения — переносятся один раз на каждую систему,
реализующую интерфейс. -/
class ThresholdSystem (Ints : Type) [Preorder Ints] where
  /-- Capability как функция интенсивности. -/
  cap : Ints → ℝ
  /-- Не убывает по интенсивности. -/
  mono : ∀ i j : Ints, i ≤ j → cap i ≤ cap j

export ThresholdSystem (cap mono)

/-- **Перколяция — пороговая система**: интенсивность = порог;
монотонность — это в точности `R_monotone`. -/
noncomputable def percolationSystem (L M : ℕ) (T B : V L → Prop) :
    ThresholdSystem ℕ where
  cap := R M T B
  mono := fun _i _j h => R_monotone M T B h

end Hagi.Percolation
