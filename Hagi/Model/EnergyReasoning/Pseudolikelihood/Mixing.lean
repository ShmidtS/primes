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
import Hagi.Model.EnergyReasoning.Pseudolikelihood.CoreHeatBath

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
