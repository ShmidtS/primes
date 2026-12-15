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
import Hagi.Model.EnergyReasoning.Pseudolikelihood.LocalField

set_option linter.style.header false
/-!
# Оценка перемешивания Дёблина для ядра heat-bath

Путь контракции Дёблина — заново выведен в main из первых принципов
(карантинный модуль `Hagi.Research.PPT` несёт ту же математику для
игрушечного носителя `Seq` за границей карантина; здесь он НЕ импортируется).
carrier behind the quarantine boundary; it is NOT imported here).

* `doeblinMinorized` — предикат миноризации Дёблина: `0 < c` и
  каждый элемент ядра `≥ c`.
* `vecMul` / `hbChain` — одношаговый пушфорвард и n-шаговая цепь
 конечного ядра.
* `tv_pair_contraction` — (первые принципы) любые два вектора мер
 РАВНОЙ полной массы контрагируют под стохастическим по строкам ядром
 с нижней гранью элементов `c`: `TV(μK, νK) ≤ (1 − |S|·c)·TV(μ, ν)`. Элементарное
 разбиение знаковой разности `μ − ν` на положительную/отрицательную
 части; парная форма НЕ требует стационарности (стационарность входит только
 через следствия `tv_contraction_stationary_sharp` /
 `tv_contraction_stationary` — слабая форма `(1 − c)`).
* `heatbathWeight_floor` — посылка разброса поля: если все разности
 локальных полей в ячейке не превосходят `M`, то каждый вес heat-bath
 `≥ exp(−M/T)/card α` (каждая экспонента softmax отличается от
 лучшей не более чем на `M/T`).
* `heatbath_doeblin_floor` — (форма посылки) при оценке
 разброса поля и посылке НОСИТЕЛЯ (каждая цель `z` —
 одноклеточный ход — безусловно верно, когда `ι` — подсинглтон,
 см. `heatbath_doeblin_floor_subsingleton`), ядро heat-bath
 `doeblinMinorized` с `c = exp(−M/T)/card α`.
* `stationaryDensity` — нормированная плотность Больцмана; стационарна
 для ядра heat-bath (из `heatbath_stationary` по линейности).
* `heatbath_tv_contraction` — посылка Дёблина на
 ядре heat-bath ⇒ `TV(μK, π̂) ≤ (1 − c)·TV(μ, π̂)` (точная константа
 `(1 − |ι→α|·c)` в `heatbath_tv_contraction_sharp`).
* `heatbath_mixing` / `heatbath_mixing_time` — геометрическое
 перемешивание `TV(μKⁿ, π̂) ≤ (1 − c)ⁿ` и явное следствие
 о времени перемешивания: `n ≥ log e / log(1 − c)` шагов достаточно для `TV ≤ e`.

## Честные границы

* Поточечная нижняя грань — ПОСЫЛКА для безусловного одноклеточного
 ядра: при `card ι ≥ 2` элементы вне носителя в точности НУЛЬ,
 так что посылка Дёблина НЕ ВЫПОЛНЯЕТСЯ, если её не предоставит потребитель (напр.
 смесь сканирования или `card ι ≤ 1`). Посылка нижней грани поглощает
 неразложимость и апериодичность — для безусловного ядра они НЕ утверждаются
 (имена `heatbath_irreducible` /
 `heatbath_aperiodic` не существуют).
* Сфокусированная (зависящая от состояния) смесь ВНЕ области действия: показано,
 что посылка ИНВАРИАНТНОСТИ может нарушаться; рассматривается только
 простое одноклеточное ядро heat-bath.
* Никаких утверждений о спектральной щели или cutoff; только геометрическая скорость Дёблина.
-/

namespace Hagi.Model.EnergyReasoning

open Hagi.Energy Hagi.Prelude

section Generic

variable {S : Type*} [Fintype S] [Nonempty S]

/-- Миноризация Дёблина: строго положительная нижняя грань `c` под КАЖДЫМ
элементом ядра (стохастичность по строкам отдельно переносится теоремами,
которые потребляют этот предикат). -/
def doeblinMinorized (K : S → S → ℝ) (c : ℝ) : Prop :=
  0 < c ∧ ∀ x y, c ≤ K x y

/-- Один шаг ядра, применённый к вектору меры: `(μK)(y) = Σ_x μ(x)·K(x,y)`. -/
noncomputable def vecMul (mu : S → ℝ) (K : S → S → ℝ) : S → ℝ :=
  fun y => ∑ x, mu x * K x y

/-- N-шаговая цепь `μKⁿ` итерированием одношагового пушфорварда. -/
noncomputable def hbChain (mu : S → ℝ) (K : S → S → ℝ) : ℕ → S → ℝ
  | 0 => mu
  | n + 1 => vecMul (hbChain mu K n) K

omit [Nonempty S] in
/-- Полная вариация неотрицательна (половина суммы модулей;
 константа деления положительна). -/
theorem tvDef_nonneg (mu nu : S → ℝ) : 0 ≤ Hagi.Prelude.tvDef mu nu := by
  unfold Hagi.Prelude.tvDef
  exact div_nonneg (Finset.sum_nonneg fun y _ => abs_nonneg _) (by norm_num)

omit [Nonempty S] in
/-- Пушфорвард сохраняет полную массу под стохастическими по строкам
 ядрами. -/
theorem vecMul_sum (K : S → S → ℝ) (hrow : ∀ x, ∑ y, K x y = 1)
    (mu : S → ℝ) : ∑ y, vecMul mu K y = ∑ x, mu x := by
  calc ∑ y, vecMul mu K y = ∑ y, ∑ x, mu x * K x y := Finset.sum_congr rfl fun y _ => rfl
    _ = ∑ x, ∑ y, mu x * K x y := Finset.sum_comm
    _ = ∑ x, mu x * ∑ y, K x y := by
        refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum Finset.univ (fun y => K x y) (mu x)).symm
    _ = ∑ x, mu x * 1 := Finset.sum_congr rfl fun x _ => by rw [hrow x]
    _ = ∑ x, mu x := Finset.sum_congr rfl fun x _ => mul_one _

omit [Nonempty S] in
/-- Пушфорвард неотрицательного вектора неотрицателен под
 неотрицательным ядром. -/
theorem vecMul_nonneg (K : S → S → ℝ) (hnn : ∀ x y, 0 ≤ K x y)
    (mu : S → ℝ) (hmunn : ∀ x, 0 ≤ mu x) (y : S) :
    0 ≤ vecMul mu K y :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hmunn x) (hnn x y)

omit [Nonempty S] in
/-- Уравнение шага цепи (`hbChain` на `n + 1` проталкивает n-ю итерату
 через ядро). -/
theorem hbChain_succ (mu : S → ℝ) (K : S → S → ℝ) (n : ℕ) :
    hbChain mu K (n + 1) = vecMul (hbChain mu K n) K := rfl

omit [Nonempty S] in
/-- Цепь сохраняет единичную массу под стохастическим по строкам ядром. -/
theorem hbChain_sum (K : S → S → ℝ) (hrow : ∀ x, ∑ y, K x y = 1)
    (mu : S → ℝ) (hmass : ∑ x, mu x = 1) (n : ℕ) :
    ∑ y, hbChain mu K n y = 1 := by
  induction n with
  | zero => exact hmass
  | succ n ih =>
      rw [hbChain_succ, vecMul_sum K hrow, ih]

omit [Nonempty S] in
/-- Цепь сохраняет неотрицательность под неотрицательным ядром. -/
theorem hbChain_nonneg (K : S → S → ℝ) (hnn : ∀ x y, 0 ≤ K x y)
    (mu : S → ℝ) (hmunn : ∀ x, 0 ≤ mu x) (n : ℕ) (y : S) :
    0 ≤ hbChain mu K n y := by
  have key : ∀ (n : ℕ) (y : S), 0 ≤ hbChain mu K n y := by
    intro n
    induction n with
    | zero => intro y; exact hmunn y
    | succ n ih =>
        intro y
        rw [hbChain_succ]
        exact vecMul_nonneg K hnn _ ih y
  exact key n y

/-- (первые принципы) Одношаговая ПАРНАЯ контракция Дёблина: для
любого стохастического по строкам ядра с нижней гранью элементов `c` и любых двух векторов
мер РАВНОЙ полной массы `TV(μK, νK) ≤ (1 − |S|·c)·TV(μ, ν)`.
Элементарное доказательство: разбить знаковую разность `μ − ν` на
положительную часть (на `A`) и отрицательную (на `B`); каждая, протолкнутая через
ядро, остаётся поточечно `≥ c·δ` (`δ = Σ_A (μ − ν)` — значение TV);
тождество `|P − Q| = P + Q − 2·min(P, Q)` затем сжимает
полную массу `2δ` на `2·|S|·c·δ`. Не нужны ни стационарность, ни неотрицательность
`μ`, `ν` — только равенство полных масс. Константа
`1 − |S|·c` точна; `1 − c` — слабое следствие
ниже. -/
theorem tv_pair_contraction (K : S → S → ℝ) (hrow : ∀ x, ∑ y, K x y = 1)
    (c : ℝ) (hc : ∀ x y, c ≤ K x y) (mu nu : S → ℝ)
    (hmass : ∑ x, mu x = ∑ x, nu x) :
    Hagi.Prelude.tvDef (vecMul mu K) (vecMul nu K)
      ≤ (1 - (Fintype.card S : ℝ) * c) * Hagi.Prelude.tvDef mu nu := by
  classical
  set A : Finset S := Finset.univ.filter (fun x => 0 ≤ mu x - nu x) with hAdef
  set B : Finset S := Finset.univ.filter (fun x => ¬ 0 ≤ mu x - nu x) with hBdef
  have hAnn : ∀ x ∈ A, 0 ≤ mu x - nu x := by
    intro x hx
    rw [hAdef] at hx
    exact (Finset.mem_filter.mp hx).2
  have hBnn : ∀ x ∈ B, mu x - nu x ≤ 0 := by
    intro x hx
    rw [hBdef] at hx
    exact (not_le.mp (Finset.mem_filter.mp hx).2).le
  have hAB : (∑ x ∈ A, (mu x - nu x)) + (∑ x ∈ B, (mu x - nu x))
      = ∑ x : S, (mu x - nu x) := by
    rw [hAdef, hBdef]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x => 0 ≤ mu x - nu x) (fun x => mu x - nu x)
  have hdsum : ∑ x : S, (mu x - nu x) = 0 := by
    rw [Finset.sum_sub_distrib, hmass, sub_self]
  set delta : ℝ := ∑ x ∈ A, (mu x - nu x) with hdeltadef
  have hBdelta : ∑ x ∈ B, (mu x - nu x) = -delta := by linarith
  have hdeltann : 0 ≤ delta := Finset.sum_nonneg fun x hx => hAnn x hx
  set P : S → ℝ := fun y => ∑ x ∈ A, (mu x - nu x) * K x y with hPdef
  set Q : S → ℝ := fun y => -∑ x ∈ B, (mu x - nu x) * K x y with hQdef
  have hPy : ∀ y, P y = ∑ x ∈ A, (mu x - nu x) * K x y := fun _ => rfl
  have hQy : ∀ y, Q y = -∑ x ∈ B, (mu x - nu x) * K x y := fun _ => rfl
  -- протолкнутая знаковая разность (парная форма: без стационарности)
  have hdiff : ∀ y, vecMul mu K y - vecMul nu K y = P y - Q y := by
    intro y
    have hsplitA : (∑ x ∈ A, (mu x - nu x) * K x y)
        + (∑ x ∈ B, (mu x - nu x) * K x y)
        = ∑ x : S, (mu x - nu x) * K x y := by
      rw [hAdef, hBdef]
      exact Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun x => 0 ≤ mu x - nu x) (fun x => (mu x - nu x) * K x y)
    calc vecMul mu K y - vecMul nu K y
        = (∑ x, mu x * K x y) - (∑ x, nu x * K x y) := rfl
      _ = ∑ x, (mu x - nu x) * K x y := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun x _ => (sub_mul _ _ _).symm
      _ = (∑ x ∈ A, (mu x - nu x) * K x y)
          + (∑ x ∈ B, (mu x - nu x) * K x y) := hsplitA.symm
      _ = P y - Q y := by rw [hPy y, hQy y]; ring
  -- обе половины остаются выше нижней грани Дёблина
  have hPge : ∀ y, c * delta ≤ P y := by
    intro y
    rw [hPy y]
    calc c * delta = ∑ x ∈ A, c * (mu x - nu x) := by
          rw [hdeltadef, ← Finset.mul_sum]
      _ = ∑ x ∈ A, (mu x - nu x) * c :=
          Finset.sum_congr rfl fun x _ => mul_comm _ _
      _ ≤ ∑ x ∈ A, (mu x - nu x) * K x y :=
          Finset.sum_le_sum fun x hx =>
            mul_le_mul_of_nonneg_left (hc x y) (hAnn x hx)
  have hQge : ∀ y, c * delta ≤ Q y := by
    intro y
    rw [hQy y]
    have h1 : ∑ x ∈ B, (mu x - nu x) * K x y
        ≤ c * (∑ x ∈ B, (mu x - nu x)) := by
      calc ∑ x ∈ B, (mu x - nu x) * K x y
          ≤ ∑ x ∈ B, (mu x - nu x) * c :=
            Finset.sum_le_sum fun x hx =>
              mul_le_mul_of_nonpos_left (hc x y) (hBnn x hx)
        _ = c * (∑ x ∈ B, (mu x - nu x)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by ring
    rw [hBdelta] at h1
    calc -∑ x ∈ B, (mu x - nu x) * K x y ≥ -(c * -delta) := neg_le_neg h1
      _ = c * delta := by ring
  -- полные массы
  have hinner : ∀ x : S, ∑ y : S, (mu x - nu x) * K x y = (mu x - nu x) := by
    intro x
    calc ∑ y : S, (mu x - nu x) * K x y
        = ∑ y : S, K x y * (mu x - nu x) :=
            Finset.sum_congr rfl fun y _ => mul_comm _ _
      _ = (∑ y : S, K x y) * (mu x - nu x) :=
            (Finset.sum_mul Finset.univ (fun y => K x y) (mu x - nu x)).symm
      _ = 1 * (mu x - nu x) := by rw [hrow x]
      _ = mu x - nu x := one_mul _
  have hPsum : ∑ y, P y = delta := by
    have hswap : ∑ y, P y = ∑ y, ∑ x ∈ A, (mu x - nu x) * K x y :=
      Finset.sum_congr rfl fun y _ => hPy y
    rw [hswap, Finset.sum_comm, Finset.sum_congr rfl fun x hx => hinner x]
  have hQsum : ∑ y, Q y = delta := by
    have hstep : ∑ y, ∑ x ∈ B, (mu x - nu x) * K x y = ∑ x ∈ B, (mu x - nu x) := by
      rw [Finset.sum_comm, Finset.sum_congr rfl fun x hx => hinner x]
    calc ∑ y, Q y = -∑ y, ∑ x ∈ B, (mu x - nu x) * K x y := by
          rw [← Finset.sum_neg_distrib]
      _ = -∑ x ∈ B, (mu x - nu x) := by rw [hstep]
      _ = delta := by rw [hBdelta]; ring
  -- L1-масса знаковой разности
  have hL1d : ∑ x : S, |mu x - nu x| = 2 * delta := by
    have hAabs : ∑ x ∈ A, |mu x - nu x| = ∑ x ∈ A, (mu x - nu x) :=
      Finset.sum_congr rfl fun x hx => abs_of_nonneg (hAnn x hx)
    have hBabs : ∑ x ∈ B, |mu x - nu x| = ∑ x ∈ B, -(mu x - nu x) :=
      Finset.sum_congr rfl fun x hx => abs_of_nonpos (hBnn x hx)
    have hsplit : (∑ x ∈ A, |mu x - nu x|) + (∑ x ∈ B, |mu x - nu x|)
        = ∑ x : S, |mu x - nu x| := by
      rw [hAdef, hBdef]
      exact Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun x => 0 ≤ mu x - nu x) (fun x => |mu x - nu x|)
    have hneg : ∑ x ∈ B, -(mu x - nu x) = -∑ x ∈ B, (mu x - nu x) := by
      simp
    rw [← hsplit, hAabs, hBabs, hneg, hBdelta]
    ring
  -- нижняя грань через минимум пересечения
  have hsummin : (Fintype.card S : ℝ) * (c * delta) ≤ ∑ y, min (P y) (Q y) := by
    calc (Fintype.card S : ℝ) * (c * delta)
        = ∑ y : S, c * delta := by simp
      _ ≤ ∑ y, min (P y) (Q y) :=
          Finset.sum_le_sum fun y _ => le_min (hPge y) (hQge y)
  -- L1-тождество за оценкой связывания
  have habs : ∀ y, |vecMul mu K y - vecMul nu K y|
      = P y + Q y - 2 * min (P y) (Q y) := by
    intro y
    rw [hdiff y]
    rcases le_total (P y) (Q y) with h | h
    · rw [abs_of_nonpos (by linarith : P y - Q y ≤ 0), min_eq_left h]
      ring
    · rw [abs_of_nonneg (by linarith : 0 ≤ P y - Q y), min_eq_right h]
      ring
  -- сборка
  change (∑ y, |vecMul mu K y - vecMul nu K y|) / 2
      ≤ (1 - (Fintype.card S : ℝ) * c) * ((∑ y, |mu y - nu y|) / 2)
  calc (∑ y, |vecMul mu K y - vecMul nu K y|) / 2
      = (∑ y, (P y + Q y - 2 * min (P y) (Q y))) / 2 := by
        refine congrArg (fun t => t / 2) (Finset.sum_congr rfl fun y _ => habs y)
    _ = ((∑ y, P y) + (∑ y, Q y) - 2 * ∑ y, min (P y) (Q y)) / 2 := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ ((2 * delta) - 2 * ((Fintype.card S : ℝ) * (c * delta))) / 2 := by
        nlinarith [hPsum, hQsum]
    _ = (1 - (Fintype.card S : ℝ) * c) * ((∑ y, |mu y - nu y|) / 2) := by
        rw [hL1d]; ring

/-- Одношаговая контракция К СТАЦИОНАРНОЙ мере (точная
константа): если `π` стационарна для стохастического по строкам ядра с
нижней гранью элементов `c`, то `TV(μK, π) ≤ (1 − |S|·c)·TV(μ, π)` для любого `μ`
с той же полной массой, что `π`. -/
theorem tv_contraction_stationary_sharp (K : S → S → ℝ)
    (hrow : ∀ x, ∑ y, K x y = 1) (c : ℝ) (hc : ∀ x y, c ≤ K x y)
    (pi : S → ℝ) (hstat : ∀ y, vecMul pi K y = pi y) (mu : S → ℝ)
    (hmass : ∑ x, mu x = ∑ x, pi x) :
    Hagi.Prelude.tvDef (vecMul mu K) pi
      ≤ (1 - (Fintype.card S : ℝ) * c) * Hagi.Prelude.tvDef mu pi := by
  have hpi : vecMul pi K = pi := funext hstat
  have halign : Hagi.Prelude.tvDef (vecMul mu K) pi
      = Hagi.Prelude.tvDef (vecMul mu K) (vecMul pi K) := by rw [hpi]
  rw [halign]
  exact tv_pair_contraction K hrow c hc mu pi hmass

omit [Nonempty S] in
/-- `(1 : ℝ) ≤ |S|` для непустого конечного типа. -/
theorem one_le_card_fin (S : Type*) [Fintype S] [Nonempty S] :
    (1 : ℝ) ≤ (Fintype.card S : ℝ) := by
  obtain ⟨a⟩ := ‹Nonempty S›
  rw [← Nat.cast_one, Nat.cast_le]
  exact Finset.one_le_card.2 ⟨a, Finset.mem_univ a⟩

/-- Одношаговая контракция к стационарной мере, слабая
константа: `TV(μK, π) ≤ (1 − c)·TV(μ, π)` (точная константа —
`(1 − |S|·c)`, см. `tv_contraction_stationary_sharp`; `0 ≤ c` и
непустота делают слабую форму следствием). -/
theorem tv_contraction_stationary (K : S → S → ℝ)
    (hrow : ∀ x, ∑ y, K x y = 1) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ x y, c ≤ K x y)
    (pi : S → ℝ) (hstat : ∀ y, vecMul pi K y = pi y) (mu : S → ℝ)
    (hmass : ∑ x, mu x = ∑ x, pi x) :
    Hagi.Prelude.tvDef (vecMul mu K) pi
      ≤ (1 - c) * Hagi.Prelude.tvDef mu pi := by
  refine le_trans (tv_contraction_stationary_sharp K hrow c hc pi hstat mu hmass) ?_
  have h1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := one_le_card_fin S
  have hnn : 0 ≤ Hagi.Prelude.tvDef mu pi := tvDef_nonneg mu pi
  have key : (1 - (Fintype.card S : ℝ) * c) * Hagi.Prelude.tvDef mu pi
      ≤ (1 - c) * Hagi.Prelude.tvDef mu pi := by
    have hnnn : 0 ≤ ((Fintype.card S : ℝ) - 1) * c * Hagi.Prelude.tvDef mu pi :=
      mul_nonneg (mul_nonneg (by linarith) hc0) hnn
    have hident : (1 - c) * Hagi.Prelude.tvDef mu pi
        - (1 - (Fintype.card S : ℝ) * c) * Hagi.Prelude.tvDef mu pi
        = ((Fintype.card S : ℝ) - 1) * c * Hagi.Prelude.tvDef mu pi := by ring
    linarith
  linarith

omit [Nonempty S] in
/-- TV между двумя векторами вероятностей не превосходит единицы. -/
theorem tvDef_le_one_of_prob (mu nu : S → ℝ)
    (hnn1 : ∀ x, 0 ≤ mu x) (hnn2 : ∀ x, 0 ≤ nu x)
    (hs1 : ∑ x, mu x = 1) (hs2 : ∑ x, nu x = 1) :
    Hagi.Prelude.tvDef mu nu ≤ 1 := by
  have h1 : ∑ y, |mu y - nu y| ≤ ∑ y, (mu y + nu y) :=
    Finset.sum_le_sum fun y _ => abs_le.2 ⟨by linarith [hnn1 y, hnn2 y],
      by linarith [hnn1 y, hnn2 y]⟩
  rw [Finset.sum_add_distrib, hs1, hs2] at h1
  unfold Hagi.Prelude.tvDef
  linarith

end Generic

section WeightFloor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- Нижняя грань веса при разбросе поля: если все разности локальных полей
в ячейке `i` ограничены по модулю `M` и `T > 0`, то КАЖДЫЙ
вес heat-bath не меньше `exp(−M/T) / card α` — каждая экспонента softmax
отличается от наибольшей не более чем на `M/T`, так что нормализатор не
более чем в `card α · exp(M/T)` раз превосходит числитель. -/
theorem heatbathWeight_floor (B : ι → α → ℝ) (K : ι → ι → α → α → ℝ)
    (T : ℝ) (y : ι → α) (i : ι) (M : ℝ)
    (hM : ∀ a b, |localField B K y i a - localField B K y i b| ≤ M)
    (hT : 0 < T) (a : α) :
    Real.exp (-(M / T)) / (Fintype.card α : ℝ)
      ≤ heatbathWeight B K T y i a := by
  have hcardpos : 0 < (Fintype.card α : ℝ) :=
    Nat.cast_pos.2 (Fintype.card_pos)
  unfold heatbathWeight softDef
  set La : ℝ := -(localField B K y i a) / T with hLa
  set Z : ℝ := ∑ b : α, Real.exp (-(localField B K y i b) / T) with hZ
  have hZpos : 0 < Z :=
    Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty
  have hmem : ∀ b : α, Real.exp (-(localField B K y i b) / T)
      ≤ Real.exp La * Real.exp (M / T) := by
    intro b
    have hL : localField B K y i a - localField B K y i b ≤ M :=
      (abs_le.mp (hM a b)).2
    have hexp : -(localField B K y i b) / T ≤ La + M / T := by
      have key : -localField B K y i b / T
          ≤ (-localField B K y i a + M) / T := by
        rw [div_le_div_iff₀ hT hT]
        nlinarith [hT]
      have hsplit : (-localField B K y i a + M) / T
          = -localField B K y i a / T + M / T := by
        rw [add_div]
      linarith
    calc Real.exp (-(localField B K y i b) / T)
        ≤ Real.exp (La + M / T) := Real.exp_le_exp.2 hexp
      _ = Real.exp La * Real.exp (M / T) := Real.exp_add _ _
  have hZle : Z ≤ (Fintype.card α : ℝ) * (Real.exp La * Real.exp (M / T)) := by
    calc Z = ∑ b, Real.exp (-(localField B K y i b) / T) := rfl
      _ ≤ ∑ b : α, Real.exp La * Real.exp (M / T) :=
          Finset.sum_le_sum fun b _ => hmem b
      _ = (Fintype.card α : ℝ) * (Real.exp La * Real.exp (M / T)) := by
          have hsc : ∑ b : α, Real.exp (M / T)
              = (Fintype.card α : ℝ) * Real.exp (M / T) := by simp
          rw [← Finset.mul_sum, hsc]
          ring
  have hexp1 : Real.exp (-(M / T)) * Real.exp (M / T) = 1 := by
    have h0 : (-(M / T)) + M / T = 0 := by ring
    rw [← Real.exp_add, h0, Real.exp_zero]
  have h1 : Real.exp (-(M / T)) * Z
      ≤ Real.exp La * (Fintype.card α : ℝ) := by
    have h2 : Real.exp (-(M / T)) * Z
        ≤ Real.exp (-(M / T))
            * ((Fintype.card α : ℝ) * (Real.exp La * Real.exp (M / T))) :=
      mul_le_mul_of_nonneg_left hZle (Real.exp_nonneg _)
    have h3 : Real.exp (-(M / T))
        * ((Fintype.card α : ℝ) * (Real.exp La * Real.exp (M / T)))
        = Real.exp La * (Fintype.card α : ℝ) := by
      linear_combination (Real.exp La * (Fintype.card α : ℝ)) * hexp1
    linarith
  rw [div_le_div_iff₀ hcardpos hZpos]
  linarith

/-- (форма посылки) Нижняя грань Дёблина для ядра heat-bath:
при оценке разброса поля `hM` в ячейке `i`, температуре `T > 0`
и посылке НОСИТЕЛЯ `hsupp` (каждая цель `z` совпадает с
источником `y` вне ячейки `i` — т.е. каждый переход — одноклеточный
ход) ядро heat-bath `doeblinMinorized` с нижней гранью
`exp(−M/T)/card α`. ЧЕСТНО: при `card ι ≥ 2` безусловное
одноклеточное ядро НЕ удовлетворяет `hsupp` (элементы вне носителя —
ноль) — нижняя грань является посылкой, которую должен закрыть потребитель (см.
`heatbath_doeblin_floor_subsingleton` для случая, где она выполняется
безусловно). -/
theorem heatbath_doeblin_floor (B : ι → α → ℝ) (K : ι → ι → α → α → ℝ)
    (T : ℝ) (i : ι) (M : ℝ)
    (hM : ∀ y a b, |localField B K y i a - localField B K y i b| ≤ M)
    (hT : 0 < T)
    (hsupp : ∀ (y z : ι → α), ∀ j, j ≠ i → z j = y j) :
    doeblinMinorized (heatbathKernel B K T i)
      (Real.exp (-(M / T)) / (Fintype.card α : ℝ)) := by
  have hcardpos : 0 < (Fintype.card α : ℝ) :=
    Nat.cast_pos.2 (Fintype.card_pos)
  refine ⟨div_pos (Real.exp_pos _) hcardpos, ?_⟩
  intro y z
  classical
  simp only [heatbathKernel]
  split
  · exact heatbathWeight_floor B K T y i M (hM y) hT (z i)
  · next h => exact absurd (fun j hj => hsupp y z j hj) h

/-- Посылка носителя `heatbath_doeblin_floor` выполняется
безусловно, когда тип индекса ячеек — подсинглтон (одноклеточное
пространство конфигураций: каждая цель тривиально совпадает с
источником вне единственной ячейки). -/
theorem heatbath_doeblin_floor_subsingleton (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ) (T : ℝ) (i : ι) (M : ℝ)
    (hM : ∀ y a b, |localField B K y i a - localField B K y i b| ≤ M)
    (hT : 0 < T) [Subsingleton ι] :
    doeblinMinorized (heatbathKernel B K T i)
      (Real.exp (-(M / T)) / (Fintype.card α : ℝ)) :=
  heatbath_doeblin_floor B K T i M hM hT
    (fun _y _z j hj => absurd (Subsingleton.elim j i) hj)

end WeightFloor

section Stationary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- НОРМИРОВАННАЯ плотность Больцмана: `boltzmannDensity`, делённая на
свою полную массу (настоящий вектор вероятностей на конечном
пространстве конфигураций). -/
noncomputable def stationaryDensity (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ) (T : ℝ) : (ι → α) → ℝ :=
  fun y => boltzmannDensity B K T y / (∑ z, boltzmannDensity B K T z)

/-- Нормализатор строго положителен (сумма экспонент по
 непустому пространству). -/
theorem stationaryDensity_norm_pos (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ) (T : ℝ) :
    0 < ∑ z, boltzmannDensity B K T z :=
  Finset.sum_pos (fun _z _ => Real.exp_pos _) Finset.univ_nonempty

/-- Стационарная плотность строго положительна всюду. -/
theorem stationaryDensity_pos (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ) (T : ℝ) (y : ι → α) :
    0 < stationaryDensity B K T y := by
  unfold stationaryDensity
  exact div_pos (Real.exp_pos _) (stationaryDensity_norm_pos B K T)

/-- Стационарная плотность суммируется в единицу. -/
theorem stationaryDensity_sum_one (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ) (T : ℝ) :
    ∑ y, stationaryDensity B K T y = 1 := by
  have hZ : 0 < ∑ z, boltzmannDensity B K T z := stationaryDensity_norm_pos B K T
  unfold stationaryDensity
  rw [← Finset.sum_div, div_self (ne_of_gt hZ)]

/-- Нормированная плотность Больцмана стационарна для ядра heat-bath
(ненормированная `heatbath_stationary`, делённая на
постоянный нормализатор). -/
theorem stationaryDensity_stationary (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ) (hK : ∀ i j a b, K i j a b = K j i b a)
    (hT : T ≠ 0) (i : ι) (z : ι → α) :
    vecMul (stationaryDensity B K T) (heatbathKernel B K T i) z
      = stationaryDensity B K T z := by
  have hZ : 0 < ∑ w, boltzmannDensity B K T w := stationaryDensity_norm_pos B K T
  have hstat := heatbath_stationary B K hK hT i z
  unfold kernelStationary at hstat
  unfold stationaryDensity vecMul
  have hsplit : ∀ y : ι → α,
      (boltzmannDensity B K T y / ∑ w, boltzmannDensity B K T w)
          * heatbathKernel B K T i y z
      = (boltzmannDensity B K T y * heatbathKernel B K T i y z)
          / ∑ w, boltzmannDensity B K T w := by
    intro y
    rw [div_mul_eq_mul_div]
  rw [Finset.sum_congr rfl fun y _ => hsplit y, ← Finset.sum_div, hstat]

/-- Одношаговая TV-контракция для ядра heat-bath,
слабая константа: ЕСЛИ ядро миноризовано по Дёблину с
нижней гранью `c` (ПОСЫЛКА — см. `heatbath_doeblin_floor`, когда она
выполняется), ТО `TV(μK, π̂) ≤ (1 − c)·TV(μ, π̂)` для каждого вектора
вероятностей `μ`, где `π̂` — нормированная плотность Больцмана. -/
theorem heatbath_tv_contraction (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ) (T : ℝ) (i : ι) (c : ℝ)
    (hD : doeblinMinorized (heatbathKernel B K T i) c)
    (hK : ∀ i j a b, K i j a b = K j i b a) (hT : T ≠ 0)
    (mu : (ι → α) → ℝ) (hmu : ∑ x, mu x = 1) :
    Hagi.Prelude.tvDef (vecMul mu (heatbathKernel B K T i))
        (stationaryDensity B K T)
      ≤ (1 - c) * Hagi.Prelude.tvDef mu (stationaryDensity B K T) :=
  tv_contraction_stationary (heatbathKernel B K T i)
    (fun y => heatbathKernel_rowsum B K T i y) c (le_of_lt hD.1) hD.2 _
    (stationaryDensity_stationary B K hK hT i) mu
    (by rw [hmu, stationaryDensity_sum_one])

/-- Одношаговая TV-контракция для ядра heat-bath, ТОЧНАЯ
константа `1 − |ι→α|·c` (форма `1 − c` —
`heatbath_tv_contraction`; суммы строк дают `c ≤ 1/|ι→α|`, так что
точная константа — большая скорость контракции). -/
theorem heatbath_tv_contraction_sharp (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ) (T : ℝ) (i : ι) (c : ℝ)
    (hD : doeblinMinorized (heatbathKernel B K T i) c)
    (hK : ∀ i j a b, K i j a b = K j i b a) (hT : T ≠ 0)
    (mu : (ι → α) → ℝ) (hmu : ∑ x, mu x = 1) :
    Hagi.Prelude.tvDef (vecMul mu (heatbathKernel B K T i))
        (stationaryDensity B K T)
      ≤ (1 - (Fintype.card (ι → α) : ℝ) * c)
          * Hagi.Prelude.tvDef mu (stationaryDensity B K T) :=
  tv_contraction_stationary_sharp (heatbathKernel B K T i)
    (fun y => heatbathKernel_rowsum B K T i y) c hD.2 _
    (stationaryDensity_stationary B K hK hT i) mu
    (by rw [hmu, stationaryDensity_sum_one])

/-- Геометрическое перемешивание: при посылке Дёблина n-шаговая
цепь heat-bath из ЛЮБОГО начального распределения `μ` удовлетворяет
`TV(μKⁿ, π̂) ≤ (1 − c)ⁿ`. Цепь остаётся вектором вероятностей
(`hbChain_sum` / `hbChain_nonneg`) и `TV(μ, π̂) ≤ 1`
(`tvDef_le_one_of_prob`). -/
theorem heatbath_mixing (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ) (T : ℝ) (i : ι) (c : ℝ)
    (hD : doeblinMinorized (heatbathKernel B K T i) c)
    (hK : ∀ i j a b, K i j a b = K j i b a) (hT : T ≠ 0)
    (mu : (ι → α) → ℝ) (hmu : ∑ x, mu x = 1)
    (hnn : ∀ x, 0 ≤ mu x) (n : ℕ) :
    Hagi.Prelude.tvDef (hbChain mu (heatbathKernel B K T i) n)
        (stationaryDensity B K T)
      ≤ (1 - c) ^ n := by
  have hrow : ∀ x, ∑ y, heatbathKernel B K T i x y = 1 :=
    fun x => heatbathKernel_rowsum B K T i x
  have hnnK : ∀ x y, 0 ≤ heatbathKernel B K T i x y :=
    fun x y => heatbathKernel_nonneg B K T i x y
  -- c ≤ 1: суммы строк дают card · c ≤ 1
  obtain ⟨x0⟩ : Nonempty (ι → α) := inferInstance
  have hcard1 : (1 : ℝ) ≤ (Fintype.card (ι → α) : ℝ) := one_le_card_fin _
  have hcardc : (Fintype.card (ι → α) : ℝ) * c ≤ 1 := by
    have h1 : ∑ y : ι → α, c ≤ ∑ y : ι → α, heatbathKernel B K T i x0 y :=
      Finset.sum_le_sum fun y _ => hD.2 x0 y
    have h2 : ∑ y : ι → α, c = (Fintype.card (ι → α) : ℝ) * c := by simp
    rw [h2, hrow x0] at h1
    exact h1
  have hc1 : 0 ≤ 1 - c := by nlinarith
  have hstep : ∀ m : (ι → α) → ℝ, ∑ x, m x = 1 →
      Hagi.Prelude.tvDef (vecMul m (heatbathKernel B K T i))
          (stationaryDensity B K T)
        ≤ (1 - c) * Hagi.Prelude.tvDef m (stationaryDensity B K T) :=
    fun m hm =>
      heatbath_tv_contraction B K T i c hD hK hT m hm
  induction n with
  | zero =>
      show Hagi.Prelude.tvDef mu (stationaryDensity B K T) ≤ 1
      have hpi : ∀ x, 0 ≤ stationaryDensity B K T x :=
        fun x => le_of_lt (stationaryDensity_pos B K T x)
      exact tvDef_le_one_of_prob mu (stationaryDensity B K T) hnn hpi hmu
        (stationaryDensity_sum_one B K T)
  | succ n ih =>
      have hsumn : ∑ x, hbChain mu (heatbathKernel B K T i) n x = 1 :=
        hbChain_sum (heatbathKernel B K T i) hrow mu hmu n
      show Hagi.Prelude.tvDef
          (vecMul (hbChain mu (heatbathKernel B K T i) n)
            (heatbathKernel B K T i)) (stationaryDensity B K T)
        ≤ (1 - c) ^ (n + 1)
      calc Hagi.Prelude.tvDef
            (vecMul (hbChain mu (heatbathKernel B K T i) n)
              (heatbathKernel B K T i)) (stationaryDensity B K T)
          ≤ (1 - c) * Hagi.Prelude.tvDef
              (hbChain mu (heatbathKernel B K T i) n)
              (stationaryDensity B K T) := hstep _ hsumn
        _ ≤ (1 - c) * ((1 - c) ^ n) :=
            mul_le_mul_of_nonneg_left ih hc1
        _ = (1 - c) ^ (n + 1) := by rw [pow_succ]; ring

/-- Следствие о времени перемешивания: при посылке Дёблина с
`c < 1` после `n ≥ log e / log (1 − c)` шагов цепь находится в пределах
`e` (любое `e > 0`) от стационарной плотности по TV. Путь: геометрическая
оценка `heatbath_mixing` плюс `exp (n · log (1 − c)) ≤ e`
(основание `1 − c` лежит в `(0, 1)`, поэтому `log (1 − c) < 0` и
деление меняет знак). -/
theorem heatbath_mixing_time (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ) (T : ℝ) (i : ι) (c : ℝ)
    (hD : doeblinMinorized (heatbathKernel B K T i) c)
    (hK : ∀ i j a b, K i j a b = K j i b a) (hT : T ≠ 0)
    (mu : (ι → α) → ℝ) (hmu : ∑ x, mu x = 1)
    (hnn : ∀ x, 0 ≤ mu x)
    (e : ℝ) (he : 0 < e) (hc1 : c < 1) (n : ℕ)
    (hn : Real.log e / Real.log (1 - c) ≤ n) :
    Hagi.Prelude.tvDef (hbChain mu (heatbathKernel B K T i) n)
        (stationaryDensity B K T)
      ≤ e := by
  have hmix := heatbath_mixing B K T i c hD hK hT mu hmu hnn n
  have h01 : 0 < 1 - c := by linarith [hD.1]
  have hc0 : 0 < c := hD.1
  have hlogneg : Real.log (1 - c) < 0 := by
    have hlt : 1 - c < (1 : ℝ) := by linarith
    have h := Real.log_lt_log h01 hlt
    rw [Real.log_one] at h
    linarith
  have hnpow : (1 - c) ^ n ≤ e := by
    have hkey : (n : ℝ) * Real.log (1 - c) ≤ Real.log e := by
      have hLne : Real.log (1 - c) ≠ 0 := by
        intro h0
        rw [h0] at hlogneg
        exact absurd hlogneg (by norm_num : ¬(0 : ℝ) < 0)
      have hdiv : Real.log e / Real.log (1 - c) * Real.log (1 - c)
          = Real.log e := by
        field_simp
      calc (n : ℝ) * Real.log (1 - c)
          ≤ (Real.log e / Real.log (1 - c)) * Real.log (1 - c) :=
            mul_le_mul_of_nonpos_right hn (by linarith)
        _ = Real.log e := hdiv
    calc (1 - c) ^ n
        = Real.exp ((n : ℝ) * Real.log (1 - c)) := by
            rw [Real.exp_nat_mul, Real.exp_log h01]
      _ ≤ Real.exp (Real.log e) := Real.exp_le_exp.2 hkey
      _ = e := Real.exp_log he
  linarith

end Stationary

section Fixture
/-! ## Фикстура Fin 2 × Bool (носители Bex/Kex/xtt) -/

open Hagi.Energy

/-- Числовой якорь для `heatbathWeight_floor` (без теоремы, голые
числа): при локальных полях `0` и `3` в состоянии фикстуры
разброс равен `3`, а нижняя грань `exp(−3)/2` ниже точного веса
`1/(1 + exp(−3))` лучшего значения. -/
example : Real.exp (-(3 : ℝ)) / (Fintype.card Bool : ℝ)
    ≤ 1 / (1 + Real.exp (-(3 : ℝ))) := by
  have hpos : 0 < Real.exp (-(3 : ℝ)) := Real.exp_pos _
  have hle : Real.exp (-(3 : ℝ)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.2 (by norm_num : -(3 : ℝ) ≤ 0)
  have hcard : (Fintype.card Bool : ℝ) = 2 := by norm_num
  have hden : 0 < 1 + Real.exp (-(3 : ℝ)) := by positivity
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [hcard, div_le_div_iff₀ h2 hden]
  nlinarith [hpos, hle, mul_le_mul_of_nonneg_left hle (le_of_lt hpos)]

/-- Тот же якорь ЧЕРЕЗ `heatbathWeight_floor`: поля фикстуры
`L_0(f) = 0`, `L_0(t) = 3` (разброс `3` при `T = 1`) дают весу
лучшего значения `f` нижнюю грань `exp(−3)/2`. -/
example : Real.exp (-(3 : ℝ)) / (Fintype.card Bool : ℝ)
    ≤ heatbathWeight Bex Kex 1 xtt 0 false := by
  have hM : ∀ a b : Bool,
      |localField Bex Kex xtt 0 a - localField Bex Kex xtt 0 b| ≤ (3 : ℝ) := by
    intro a b
    have hLt : localField Bex Kex xtt 0 true = 3 := by
      simp only [localField, xtt, Bex, Kex]
      norm_num
    have hLf : localField Bex Kex xtt 0 false = 0 := by
      simp only [localField, xtt, Bex, Kex]
      norm_num
    cases a <;> cases b <;> simp only [hLt, hLf] <;> norm_num
  have hf := heatbathWeight_floor Bex Kex 1 xtt 0 3 hM (by norm_num) false
  simpa using hf

end Fixture

end Hagi.Model.EnergyReasoning

set_option linter.style.header false

/-!
# Жадное конечное завершение и посылка инвариантности сфокусированной политики

Два честных замыкания истории
жадного одноклеточного поиска на КОНЕЧНОМ пространстве конфигураций.

* `greedy_strict_search_terminates` — на конечном пространстве
 строго улучшающая траектория не может быть длинной: список
 конфигураций, вдоль которого энергия `H` строго убывает на
 каждой паре, имеет длину не больше числа РАЗЛИЧНЫХ значений энергии
 `Fintype.card (Set.image H univ)` (оценка ранжирования: бесконечная
 строго убывающая цепь дала бы сколь угодно длинные такие
 списки). Никаких утверждений о скорости или сложности не делается.
* `greedy_search_terminal_is_coordinate_minimum` — терминальное
 состояние жадного поиска строгих улучшений — то, где НИ один
 одноклеточный ход не имеет положительной маржи локального поля — является
 КООРДИНАТНЫМ минимумом (`IsCoordinateMinimum` переиспользуется дословно).
* `focusedDisagreementWeight` — ПРАКТИЧЕСКОЕ правило сфокусированного выбора
 сфокусированной политики поиска: ячейка `i` взвешивается её СОБСТВЕНным несогласием
 `Σ_a max 0 (L_i(y_i) − L_i(a))` (зависит от состояния через сам y_i).
* `concrete_focus_policy_violates_invariance` — (НЕГАТИВНОЕ
 свидетель) вес несогласия МЕНЯЕТСЯ при ходе его собственной
 ячейки (фикстура: `3 → 0`), поэтому посылка ИНВАРИАНТНОСТИ
 `w(y^{i←a})_i = w(y)_i` для `focused_mixture_stationary` НЕ ВЫПОЛНЯЕТСЯ для
 этой политики: стационарность практического сфокусированного сэмплера НЕ
 сертифицирована — только форма посылки.

## Честные границы

* КООРДИНАТНЫЙ МИНИМУМ ≠ ГЛОБАЛЬНЫЙ МИНИМУМ ≠ ДОПУСТИМОЕ РЕШЕНИЕ: терминальное
 состояние жадного поиска — только координатный минимум (ничьи допустимы;
 свидетель в `Hagi.Energy.SingleCellDescent`: состояние координатного минимума,
 не являющееся глобальным); энергия ничего не говорит об ограничениях (см.
 `EnergyStop`).
* Оценка завершения — оценка СПИСКА на конечном типе; никакой
 теоретико-мерной упаковки, никакого времени перемешивания, никакой скорости сходимости.
* Негативный результат закрывает вопрос инвариантности конкретным
 свидетелем; он НЕ определяет альтернативную инвариантную политику (правило,
 измеримое относительно y-минус-i, удовлетворяло бы посылке).
-/

namespace Hagi.Model.EnergyReasoning

open Hagi.Energy

section Termination

variable {γ : Type*} [Fintype γ]

omit [Fintype γ] in
/-- Значения энергии вдоль попарно строго улучшающей траектории
попарно РАЗЛИЧНЫ (строго убывают), так что отображённый список
`Nodup`. -/
private theorem nodup_map_energy_of_pairwise {H : γ → ℝ} {l : List γ}
    (h : l.Pairwise (fun a b => H b < H a)) : (List.map H l).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rcases List.pairwise_cons.1 h with ⟨hhead, hchain⟩
    have hnod : (List.map H xs).Nodup := ih hchain
    have hlt : ∀ v ∈ (List.map H xs), v < H x := by
      intro v hv
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
      exact hhead b hb
    rw [List.map_cons, List.nodup_cons]
    exact ⟨fun hmem => absurd (hlt (H x) hmem) (lt_irrefl (H x)), hnod⟩

/-- Жадное конечное завершение: на КОНЕЧНОМ пространстве
конфигураций строго улучшающая траектория (список конфигураций,
вдоль которого энергия `H` строго убывает на каждой паре —
транзитивное замыкание пошагового строгого падения) имеет длину не больше
числа РАЗЛИЧНЫХ значений энергии `Fintype.card (Set.image H
univ)`. Бесконечная строго убывающая цепь дала бы
сколь угодно длинные такие списки, поэтому её не существует. Оценка — честная
формулировка ранжирования; НИКАКИХ утверждений о скорости, сложности или времени перемешивания,
а утверждение о терминальном состоянии — `greedy_search_terminal_is_
coordinate_minimum` ниже. -/
theorem greedy_strict_search_terminates (H : γ → ℝ) (l : List γ)
    (h : l.Pairwise (fun a b => H b < H a)) :
    l.length ≤ Fintype.card (Set.image H (Set.univ : Set γ)) := by
  have himage : ∀ v ∈ (List.map H l), v ∈ Set.image H (Set.univ : Set γ) := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    exact ⟨x, Set.mem_univ _, rfl⟩
  have hnodup : (List.map H l).Nodup := nodup_map_energy_of_pairwise h
  let m : List {x // x ∈ Set.image H (Set.univ : Set γ)} :=
    (List.map H l).attach.map (fun p => ⟨p.1, himage p.1 p.2⟩)
  have hml : m.length = l.length := by simp [m, List.length_attach]
  have hmn : m.Nodup :=
    List.Nodup.map
      (fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab))
      (List.nodup_attach.mpr hnodup)
  calc l.length = m.length := hml.symm
    _ ≤ Fintype.card {x // x ∈ Set.image H (Set.univ : Set γ)} :=
        hmn.length_le_card

end Termination

section Terminal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*}

/-- Терминальное состояние жадного поиска строгих улучшений
— КООРДИНАТНЫЙ минимум: если в `y` НИ один одноклеточный ход не имеет строго
положительной маржи локального поля (`0 < L_i(y_i) − L_i(a)` не выполняется
для каждой ячейки `i` и значения `a` — строгое улучшение недоступно),
то `y` — `IsCoordinateMinimum` (ни один одноклеточный ход не уменьшает
энергию; ничьи допустимы). ЧЕСТНАЯ ОБЛАСТЬ: координатный минимум — НЕ
глобальный минимум (свидетель в `Hagi.Energy.SingleCellDescent`) и
НЕ сертификат допустимости (см. `EnergyStop`). -/
theorem greedy_search_terminal_is_coordinate_minimum (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ) (hK : ∀ i j a b, K i j a b = K j i b a)
    (y : ι → α)
    (h : ∀ (i : ι) (a : α),
      ¬ 0 < localField B K y i (y i) - localField B K y i a) :
    IsCoordinateMinimum B K y := by
  intro i a
  have hd := single_cell_move_energy_delta_symm B K hK y i a
  have hle : localField B K y i (y i) ≤ localField B K y i a := by
    linarith [h i a]
  linarith

end Terminal

section FocusAudit

/-! ## Практическое правило сфокусированного выбора
Посылка ИНВАРИАНТНОСТИ. Правило взвешивает ячейку `i` её СОБСТВЕНным
несогласием — зависит от состояния через САМ y_i, что
в точности запрещено посылкой инвариантности. -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- ПРАКТИЧЕСКИЙ вес сфокусированного выбора:
ячейка `i` взвешивается её собственным несогласием
`Σ_a max 0 (L_i(y_i) − L_i(a))` с `L` `localField`.
Зависит от состояния через сам y_i (и через другие ячейки посредством
поля). Это правило, которое реально использует сфокусированный сэмплер CRAM;
посылкам `focused_mixture_stationary` оно удовлетворяет
Носитель структурно (ядра heat-bath), но ИНВАРИАНТНОСТЬ — только как
НЕПРОВЕРЕННАЯ посылка — см. свидетель ниже. -/
noncomputable def focusedDisagreementWeight (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ) (y : ι → α) (i : ι) : ℝ :=
  ∑ a, max 0 (localField B K y i (y i) - localField B K y i a)

/-- Числовой якорь: при `xtt = (t, t)` вес несогласия
ячейки `0` равен `max 0 (3 − 3) + max 0 (3 − 0) = 3`. -/
example : focusedDisagreementWeight Bex Kex xtt 0 = 3 := by
  have hL : ∀ c, localField Bex Kex xtt 0 c = if c then (3 : ℝ) else 0 := by
    intro c
    simp only [localField, Bex, Kex]
    fin_cases c <;> norm_num [xtt]
  simp only [focusedDisagreementWeight, hL, xtt]
  norm_num

/-- (НЕГАТИВНОЕ СВИДЕТЕЛЬСТВО) Практическое правило сфокусированного выбора
НАРУШАЕТ посылку ИНВАРИАНТНОСТИ `focused_mixture_stationary`
после жадного хода ячейки `0` из `t` в `f` (её минимизатор локального
поля на фикстуре): вес ячейки `0` ПАДАЕТ с
`3` до `0` — `w(y^{0←f})_0 ≠ w(y)_0`. Вес зависит от y_0
самого через `L_i(y_i)`, что в точности запрещено посылкой.
Последствие, сформулированное честно: теорема стационарности
применима к практическому сфокусированному сэмплеру ТОЛЬКО в
форме посылки — посылка ИНВАРИАНТНОСТИ ЛОЖНА для этой политики, поэтому
НИКАКОЕ утверждение о стационарности практического сфокусированного сэмплера здесь не
сертифицировано. -/
theorem concrete_focus_policy_violates_invariance :
    focusedDisagreementWeight Bex Kex (Function.update xtt 0 false) 0
      ≠ focusedDisagreementWeight Bex Kex xtt 0 := by
  have hy0 : Function.update xtt 0 false 0 = false :=
    Function.update_self 0 false xtt
  have hL : ∀ c, localField Bex Kex (Function.update xtt 0 false) 0 c
      = if c then (3 : ℝ) else 0 := by
    intro c
    simp only [localField, Bex, Kex]
    fin_cases c <;> norm_num [xtt]
  have hw0 : focusedDisagreementWeight Bex Kex
      (Function.update xtt 0 false) 0 = 0 := by
    simp only [focusedDisagreementWeight, hL, hy0]
    norm_num
  have hw1 : focusedDisagreementWeight Bex Kex xtt 0 = 3 := by
    have hL' : ∀ c, localField Bex Kex xtt 0 c = if c then (3 : ℝ) else 0 := by
      intro c
      simp only [localField, Bex, Kex]
      fin_cases c <;> norm_num [xtt]
    simp only [focusedDisagreementWeight, hL', xtt]
    norm_num
  rw [hw0, hw1]
  norm_num

end FocusAudit

section Fixture
/-! ## Фикстура Fin 2 × Bool: оценка завершения замыкается на
конкретной двухсостояной траектории (носители). -/

/-- Фикстура оценки: двухсостояная строго убывающая траектория
`[true, false]` при `H = fun b => if b then 1 else 0` имеет длину
`2` — не больше мощности двухэлементного образа энергии. -/
example :
    ([true, false] : List Bool).length ≤
    Fintype.card (Set.image (fun b => if b then (1 : ℝ) else 0)
      (Set.univ : Set Bool)) := by
  refine greedy_strict_search_terminates _ _ ?_
  simp [List.pairwise_cons]

end Fixture

end Hagi.Model.EnergyReasoning

set_option linter.style.header false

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
  · -- unary given penalties via the core lemma, pmin = 1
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
  · -- pairwise conflicts: each violated (symmetric) edge costs ≥ 1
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

set_option linter.style.header false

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

