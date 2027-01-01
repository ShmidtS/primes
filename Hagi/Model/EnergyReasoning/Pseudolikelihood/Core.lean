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
import Hagi.Cert.Core
import Hagi.Cert.StepGen
import Hagi.Probability.Concentration
import Hagi.Model.CEGradient
import Hagi.Probability.FiniteFamilyConfidence
open Hagi.Math.Foundations.InexactContraction


/-!
# Псевдоправдоподобие как локальная условная перекрёстная энтропия

CRAM (arXiv:2611.17309): целевая функция псевдоправдоподобия
категориальной попарной энергии — это В ТОЧНОСТИ средняя локальная
перекрёстная энтропия по условным логитам со знаком CRAM — что сводит её к
существующему аппарату `Hagi.Prelude.ceDef` / `Hagi.Prelude.softDef`
(хребет Prelude), так что инструментарий CEDescent применим к
обучению псевдоправдоподобию по построению, без новой теории CE.

* `conditionalLogit` — локальные логиты `z_ia = −H(y^{i←a})` (знак CRAM:
   низкая энергия = ВЫСОКИЙ логит).
* `conditionalDist` — локальное условное Гиббса
   `q_i(a) = softDef z_i ∝ exp(−H(y^{i←a}))`.
* `pseudolikelihoodObjective` — `J = (1/|ι|) Σ_i −log q_i(y_i)`,
   записанное через `Hagi.Core.ceOneHot` (слагаемое `-log q_i(y_i)` — ЭТО
   `ceOneHot (y i) z_i`, так как `-log q_i(y_i) = lse z_i − z_i(y i)`).
* `pseudolikelihood_eq_conditional_ce` — `J` равно среднему
   по `i` величин `Hagi.Prelude.ceDef (Pi.single (y i) 1) (Hagi.Prelude.softDef z_i)`:
   псевдоправдоподобие — локальная условная перекрёстная энтропия на
   хребте CE Prelude (`Hagi.Core.ceOneHot_eq_ceDef_pi_single`, почленно).
* `pseudolikelihood_nonneg` — `0 ≤ J` (каждое локальное слагаемое CE
   неотрицательно; деление на положительное число переменных).

## Предупреждение о знаковом адаптере (CRAM против классического Хопфилда)

Логиты следуют соглашению CRAM `z = −H`, условные распределения
`q ∝ exp(−H)` (низкая энергия = высокая вероятность). Классический файл
Хопфилда `Hagi/StatMech/Hopfield/Model.lean` использует `Z = Σ exp(β·E)` с
`H = −E` — ПРОТИВОПОЛОЖНЫЙ знак. Любой мост к классическому Хопфилду ОБЯЗАН быть
явным знаковым адаптером; здесь такой мост не утверждается.

## Честные границы

Псевдоправдоподобие — НЕ полное правдоподобие: это лишь точная локальная
условная целевая функция. Здесь ничего не утверждается о спуске в `θ`
(CertTrain) или спуске свободной энергии в `p` (CertReason) — это отдельные
сертификаты.
-/

namespace Hagi.Model.EnergyReasoning

open Hagi.Energy (pairwiseEnergy)
open Hagi.Core (ceOneHot)
open Hagi.Prelude (softDef ceDef)

section Conditional

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Локальные условные логиты `z_ia = −H(y^{i←a})`, где `y^{i←a}`
заменяет координату `i` наблюдаемой конфигурации значением `a`
(соглашение о знаке CRAM: низкая энергия = высокий логит; см. предупреждение
о знаковом адаптере в докстринге модуля). -/
noncomputable def conditionalLogit (B : ι → α → ℝ) (K : ι → ι → α → α → ℝ)
    (y : ι → α) (i : ι) : α → ℝ :=
  fun a => -pairwiseEnergy B K (Function.update y i a)

/-- Локальное условное Гиббса `q_i(a) = softDef z_i(a) ∝ exp(−H(y^{i←a}))`
на каноническом хребте softmax Prelude. -/
noncomputable def conditionalDist (B : ι → α → ℝ) (K : ι → ι → α → α → ℝ)
    (y : ι → α) (i : ι) : α → ℝ :=
  softDef (conditionalLogit B K y i)

/-- Целевая функция псевдоправдоподобия
`J = (1/|ι|) Σ_i −log q_i(y_i) = (1/|ι|) Σ_i ceOneHot (y i) z_i`
(каждое слагаемое `-log q_i(y_i)` — это `ceOneHot (y i) z_i`, так как
`-log q_i(y_i) = lse z_i − z_i (y i)` на хребте `softDef`/`lse`). -/
noncomputable def pseudolikelihoodObjective (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ) (y : ι → α) : ℝ :=
  (∑ i, ceOneHot (y i) (conditionalLogit B K y i)) / (Fintype.card ι : ℝ)

end Conditional

section Identities

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Целевая функция псевдоправдоподобия равна СРЕДНЕМУ локальных
условных перекрёстных энтропий на каноническом хребте CE Prelude:
`J = (1/|ι|) Σ_i ceDef (δ_{y i}) (softDef z_i)` с one-hot целями
`δ_{y i} = Pi.single (y i) 1` и логитами `z_i = conditionalLogit`.
Следствие: обучение псевдоправдоподобию — это обучение перекрёстной энтропии
против локальных условных распределений Гиббса — существующий аппарат
CEDescent / CEGradient применим по построению, без новой теории CE. -/
theorem pseudolikelihood_eq_conditional_ce [Nonempty α]
    (B : ι → α → ℝ) (K : ι → ι → α → α → ℝ) (y : ι → α) :
    pseudolikelihoodObjective B K y
      = (∑ i, ceDef (Pi.single (y i) 1) (softDef (conditionalLogit B K y i)))
        / (Fintype.card ι : ℝ) := by
  unfold pseudolikelihoodObjective
  exact congrArg (· / (Fintype.card ι : ℝ))
    (Finset.sum_congr rfl fun i _ =>
      Hagi.Core.ceOneHot_eq_ceDef_pi_single (y i)
        (conditionalLogit B K y i))

omit [DecidableEq α] in
/-- Псевдоправдоподобие неотрицательно: каждый локальный член
`ceOneHot (y i) z_i = lse z_i − z_i (y i) ≥ 0` (экспонента цели —
одно слагаемое нормировки log-sum-exp), число переменных
положительно при непустом `ι`. -/
theorem pseudolikelihood_nonneg [Nonempty ι] [Nonempty α] (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ) (y : ι → α) :
    0 ≤ pseudolikelihoodObjective B K y := by
  have hcard : (0 : ℝ) < Fintype.card ι := by
    exact_mod_cast Fintype.card_pos
  refine div_nonneg ?_ hcard.le
  refine Finset.sum_nonneg fun i _ => ?_
  have hpos : (0 : ℝ) < ∑ v, Real.exp (conditionalLogit B K y i v) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hterm : Real.exp (conditionalLogit B K y i (y i))
      ≤ ∑ v, Real.exp (conditionalLogit B K y i v) :=
    Finset.single_le_sum (fun v _ => (Real.exp_pos _).le)
      (Finset.mem_univ (y i))
  have hlog := Real.log_le_log (Real.exp_pos _) hterm
  rw [Real.log_exp] at hlog
  unfold ceOneHot Hagi.Core.lse
  unfold conditionalLogit at hlog ⊢
  linarith

end Identities

end Hagi.Model.EnergyReasoning


/-!
# Латентное энергетическое поле: строгая выпуклость, ℓ∞-сжатие, двухфазный протокол

CRAM / Maze-Hard: ЛАТЕНТНАЯ
квадратичная энергия на конечном графовом носителе,

   `latentEnergy N m G z = (m/2)·Σ z i^2 − (1/2)·Σ i, z i * Σ j ∈ N i, z j − z G`,

с симметричной смежностью `j ∈ N i ↔ i ∈ N j` и оценкой степени
`(N i).card ≤ Δ`, `m > Δ`. СОГЛАШЕНИЕ (фиксированное, числово заякорено на
фикстуре пути-графа ниже): перекрёстный член СУММЫ ПО СОСЕДЯМ с `1/2` снаружи —
при симметричной смежности это равно рёберной форме `(m/2)·Σz^2 −
Σ_{каждое ребро один раз} z_i·z_j − z_G`, так как каждое ребро входит дважды в
двойную сумму по соседям и `1/2` схлопывает дубликат.

Основные результаты:

* `latent_hessian_diag_dominant` — симметризованная квадратичная форма подчиняется
   `((m−Δ)/2)·Σ w^2 ≤ Q(w)`: диагональ `m` строго доминирует
   над строчной суммой недиагонального `Δ` (честный вывод через `|w_i|·|w_j| ≤
   (w_i^2 + w_j^2)/2`, причём СТОЛБЦОВАЯ часть двойной суммы ограничена
   `Δ` только через посылку симметрии — симметрия графа здесь
   несущая, а не декоративная).
* `latent_quad_pos`, `latent_strict_convex`, `latent_unique_min` —
   положительная определённость при `w ≠ 0`, строгая выпуклость вдоль хорд и
   единственность глобального минимизатора (аргумент хорды середины).
* `latent_fixed_iff_grad` — уравнение неподвижной точки
   `z* i = (Σ_{j ∈ N i} z* j + 1[i = G])/m` ⟺ нулевой градиент.
* `latent_update_contraction` — дискретное обновление ЯВЛЯЕТСЯ отображением
   неподвижной точки и есть `Δ/m`-сжатие в норме ℓ∞ (Pi sup), `Δ/m < 1`.
* `latent_update_fixed_exists` — неподвижная точка Банаха (существование
   минимизатора, сцеплено с `latent_min_of_grad_zero`).
* `latent_iterate_err_bound` — геометрическая оценка итерат
   `‖z^k − z*‖ ≤ (Δ/m)^k·‖z^0 − z*‖`, ПОВТОРНО использует
   `Hagi.Math.Foundations.InexactContraction.inexact_contraction_bound` при `ε = 0` (геометрическое
   убывание здесь не дублируется); форма с допуском `latent_settle_tolerance`.
* `visible_descent_frozen_z` — композиция ДВУХФАЗНОГО протокола: после
  успокоения `z` и ЗАМОРАЖИВАНИЯ его в константное смещение
  `visibleBiasWithZ B zc` видимый жадный спуск по одной ячейке
  (`Hagi.Energy.greedy_single_cell_nonincreasing`) применим дословно.

## Двухфазный протокол

Фаза 1: итерировать `latentUpdate`, пока `‖z^k − z*‖ < ε_z`
(`latent_settle_tolerance` даёт горизонт). Фаза 2: ЗАМОРОЗИТЬ латентный
вклад `zc` (константный по видимому состоянию `y`) и запустить видимый
спуск CRAM со смещением `visibleBiasWithZ B zc`. СОВМЕСТНЫЕ обновления `(z, p)`
ЗАПРЕЩЕНЫ этой теорией: z-шаг меняет смещение
`B' i a = B i a + zc i` посреди спуска, так что тождество дельты одной ячейки
больше не ограничивает полное изменение энергии и аргумент Ляпунова
рушится. Посылка замороженного z структурна: `zc : ι → ℝ` — не
функция от `y`. Теоремы спуска для совместного обновления здесь нет.

## Честные границы

* Вырожденный случай `Δ = 0`: `latent_iterate_err_bound` и
   `latent_settle_tolerance` несут посылку `0 < Δ`, так как повторно используемый
   `inexact_contraction_bound` требует коэффициент сжатия из `(0,1)`
   (при `Δ = 0` обновление постоянно и итерата точна после одного
   шага; этот случай вне области действия следствия, а не скрыт).
* Свидетели ниже при `m ≤ Δ` показывают, что зазор степени НЕОБХОДИМ: при `m = Δ`
   форма лишь полуопределена на графе с двойным циклом, при `m < Δ`
   она принимает отрицательные значения — ни выпуклости, ни коэффициента сжатия < 1.
* Спуск энергии (видимый или латентный) — НЕ сертификат корректности;
   сертификаты корректности остаются отдельными (`EnergyStop`, `ValidityCertificate`).
-/

namespace Hagi.Model.EnergyReasoning

open Hagi.Energy (localField pairwiseEnergy greedy_single_cell_nonincreasing)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Carrier -/
section Defs

/-- **`latentQuadraticForm`** — квадратичная часть латентной энергии:
`(m/2)·Σ w i^2 − (1/2)·Σ i, w i * Σ j ∈ N i, w j` (соглашение о сумме
по соседям; равно рёберной форме при симметричной смежности). -/
noncomputable def latentQuadraticForm (N : ι → Finset ι) (m : ℝ) (w : ι → ℝ) : ℝ :=
  ∑ i, (m / 2 * w i ^ 2 - (1 / 2) * w i * ∑ j ∈ N i, w j)

/-- **`latentEnergy`** — латентная энергия Maze-Hard: квадратичная форма минус
индикатор цели `- z G`. -/
noncomputable def latentEnergy (N : ι → Finset ι) (m : ℝ) (G : ι) (z : ι → ℝ) : ℝ :=
  latentQuadraticForm N m z - z G

/-- **`latentGradient`** — координатный градиент `latentEnergy`:
`m * z i - Σ j ∈ N i, z j - 1[i = G]`. -/
noncomputable def latentGradient (N : ι → Finset ι) (m : ℝ) (G : ι) (z : ι → ℝ) (i : ι) : ℝ :=
  m * z i - ∑ j ∈ N i, z j - (if i = G then (1 : ℝ) else 0)

/-- **`latentUpdate`** — дискретное латентное обновление (отображение неподвижной точки):
`(Σ j ∈ N i, z j + 1[i = G]) / m`. -/
noncomputable def latentUpdate (N : ι → Finset ι) (m : ℝ) (G : ι) (z : ι → ℝ) (i : ι) : ℝ :=
  (∑ j ∈ N i, z j + (if i = G then (1 : ℝ) else 0)) / m

/-- **`visibleBiasWithZ`** — видимое смещение CRAM `B`, сдвинутое на
ЗАМОРОЖЕННЫЙ латентный вклад `zc` (константный по видимому состоянию по
построению — двухфазная посылка). -/
noncomputable def visibleBiasWithZ {α : Type*} (B : ι → α → ℝ) (zc : ι → ℝ) :
    ι → α → ℝ := fun i a => B i a + zc i

end Defs

/-! ## Лемма обмена (симметричная смежность) -/
section Exchange

/-- **`sum_exchange`** — при симметричной смежности билинейная перекрёстная сумма
симметрична: `Σ i, a i * Σ j ∈ N i, b j = Σ i, b i * Σ j ∈ N i, a j`. -/
theorem sum_exchange (N : ι → Finset ι)
    (hNsymm : ∀ i j, j ∈ N i ↔ i ∈ N j) (a b : ι → ℝ) :
    ∑ i, a i * ∑ j ∈ N i, b j = ∑ i, b i * ∑ j ∈ N i, a j := by
  have key : ∀ (S : Finset ι) (f : ι → ℝ),
      ∑ j ∈ S, f j = ∑ j ∈ Finset.univ, if j ∈ S then f j else 0 := by
    intro S f
    rw [← Finset.sum_filter (p := (· ∈ S)) (s := Finset.univ) (f := f)]
    congr 1
    ext x
    simp
  have step : ∀ i, a i * ∑ j ∈ N i, b j
      = ∑ j ∈ Finset.univ, if j ∈ N i then a i * b j else 0 := by
    intro i
    rw [key (N i) (fun j => b j), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      by_cases h : j ∈ N i <;> simp [h]
  simp only [step]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [key (N i) (fun j => a j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j ∈ N i
  · have h' : i ∈ N j := (hNsymm i j).mp h
    simp [h, h']; ring
  · have h' : i ∉ N j := fun hc => h ((hNsymm j i).mp hc)
    simp [h, h']

end Exchange

/-! ## Diagonal dominance -/
section Dominance

/-- **`abs_le_half_sq`** — оценка двух квадратов `|x| * |y| ≤
((1/2)) * (x^2 + y^2)`. -/
theorem abs_le_half_sq (x y : ℝ) : |x| * |y| ≤ ((1:ℝ)/2) * (x ^ 2 + y ^ 2) := by
  have h := sq_nonneg (|x| - |y|)
  have hx : |x| ^ 2 = x ^ 2 := sq_abs x
  have hy : |y| ^ 2 = y ^ 2 := sq_abs y
  nlinarith

/-- **`latent_cross_le`** — перекрёстный член подчиняется
`Σ i, w i * Σ j ∈ N i, w j ≤ Δ * Σ w i ^2`: строчная часть использует
`(N i).card ≤ Δ`, столбцовая часть использует ТУ ЖЕ оценку только через
посылку симметрии (`{i | j ∈ N i} = N j`). -/
theorem latent_cross_le (N : ι → Finset ι)
    (hNsymm : ∀ i j, j ∈ N i ↔ i ∈ N j)
    {Δ : ℕ} (hΔ : ∀ i, (N i).card ≤ Δ) (w : ι → ℝ) :
    ∑ i, w i * ∑ j ∈ N i, w j ≤ (Δ : ℝ) * ∑ i, w i ^ 2 := by
  have habs : ∀ i, w i * ∑ j ∈ N i, w j
      ≤ ∑ j ∈ N i, ((1:ℝ)/2) * (w i ^ 2 + w j ^ 2) := by
    intro i
    have e1 : |w i * ∑ j ∈ N i, w j| = |w i| * |∑ j ∈ N i, w j| := abs_mul _ _
    have e2 : |∑ j ∈ N i, w j| ≤ ∑ j ∈ N i, |w j| := Finset.abs_sum_le_sum_abs _ _
    calc w i * ∑ j ∈ N i, w j ≤ |w i * ∑ j ∈ N i, w j| := le_abs_self _
      _ = |w i| * |∑ j ∈ N i, w j| := e1
      _ ≤ |w i| * ∑ j ∈ N i, |w j| := mul_le_mul_of_nonneg_left e2 (abs_nonneg _)
      _ = ∑ j ∈ N i, |w i| * |w j| := by rw [Finset.mul_sum]
      _ ≤ ∑ j ∈ N i, ((1:ℝ)/2) * (w i ^ 2 + w j ^ 2) :=
          Finset.sum_le_sum fun j _ => abs_le_half_sq _ _
  have hsplit : ∑ i, ∑ j ∈ N i, ((1:ℝ)/2) * (w i ^ 2 + w j ^ 2)
      = ((1:ℝ)/2) * (∑ i, ((N i).card : ℝ) * w i ^ 2 + ∑ i, ∑ j ∈ N i, w j ^ 2) := by
    have e1 : ∀ i, ∑ j ∈ N i, ((1:ℝ)/2) * (w i ^ 2 + w j ^ 2)
        = ((1:ℝ)/2) * (((N i).card : ℝ) * w i ^ 2 + ∑ j ∈ N i, w j ^ 2) := by
      intro i
      have step : ∀ j ∈ N i, ((1:ℝ)/2) * (w i ^ 2 + w j ^ 2)
          = ((1:ℝ)/2) * w i ^ 2 + ((1:ℝ)/2) * w j ^ 2 := fun j _ => by ring
      rw [Finset.sum_congr rfl step, Finset.sum_add_distrib, Finset.sum_const]
      have hs : ((1:ℝ)/2) * ∑ j ∈ N i, w j ^ 2
          = ∑ j ∈ N i, ((1:ℝ)/2) * w j ^ 2 := Finset.mul_sum _ _ _
      rw [← hs]
      simp
      ring
    rw [Finset.sum_congr rfl fun i _ => e1 i, ← Finset.mul_sum,
      Finset.sum_add_distrib]
  have hrow : ∑ i, ((N i).card : ℝ) * w i ^ 2 ≤ ∑ i, ((Δ:ℝ)) * w i ^ 2 :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right
        (by exact_mod_cast hΔ i : ((N i).card : ℝ) ≤ (Δ : ℝ)) (sq_nonneg _)
  have hrow' : ∑ i, ((Δ:ℝ)) * w i ^ 2 = (Δ : ℝ) * ∑ i, w i ^ 2 :=
    (Finset.mul_sum _ _ _).symm
  have hcol : ∑ i, ∑ j ∈ N i, w j ^ 2 ≤ (Δ : ℝ) * ∑ i, w i ^ 2 := by
    have key : ∀ (S : Finset ι) (f : ι → ℝ),
        ∑ j ∈ S, f j = ∑ j ∈ Finset.univ, if j ∈ S then f j else 0 := by
      intro S f
      rw [← Finset.sum_filter (p := (· ∈ S)) (s := Finset.univ) (f := f)]
      congr 1
      ext x
      simp
    rw [Finset.sum_congr rfl fun i _ => key _ _, Finset.sum_comm]
    have eswap : ∀ j, (∑ i ∈ Finset.univ, if j ∈ N i then w j ^ 2 else 0 : ℝ)
        = ∑ i ∈ N j, w j ^ 2 := by
      intro j
      have e : ∀ i ∈ Finset.univ, (if j ∈ N i then w j ^ 2 else 0)
          = if i ∈ N j then w j ^ 2 else 0 := by
        intro i _
        by_cases h : j ∈ N i
        · have h' : i ∈ N j := (hNsymm i j).mp h
          simp [h, h']
        · have h' : i ∉ N j := fun hc => h ((hNsymm i j).mpr hc)
          simp [h, h']
      exact (Finset.sum_congr rfl e).trans (key (N j) (fun _ => w j ^ 2)).symm
    have esum : ∀ j, ∑ i ∈ N j, w j ^ 2 = ((N j).card : ℝ) * w j ^ 2 := by
      intro j
      rw [Finset.sum_const]
      simp
    rw [Finset.sum_congr rfl fun j _ => eswap j]
    rw [Finset.sum_congr rfl fun j _ => esum j]
    have hfin : ∑ j, ((N j).card : ℝ) * w j ^ 2 ≤ ∑ j, ((Δ:ℝ)) * w j ^ 2 :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast hΔ j : ((N j).card : ℝ) ≤ (Δ : ℝ)) (sq_nonneg _)
    have hfin' : ∑ j, ((Δ:ℝ)) * w j ^ 2 = (Δ : ℝ) * ∑ j, w j ^ 2 :=
      (Finset.mul_sum _ _ _).symm
    rw [← hfin']
    exact hfin
  calc ∑ i, w i * ∑ j ∈ N i, w j
      ≤ ∑ i, ∑ j ∈ N i, ((1:ℝ)/2) * (w i ^ 2 + w j ^ 2) :=
        Finset.sum_le_sum fun i _ => habs i
    _ = ((1:ℝ)/2) * (∑ i, ((N i).card : ℝ) * w i ^ 2 + ∑ i, ∑ j ∈ N i, w j ^ 2) :=
        hsplit
    _ ≤ ((1:ℝ)/2) * ((Δ:ℝ) * ∑ i, w i ^ 2 + (Δ:ℝ) * ∑ i, w i ^ 2) := by
        have h1 : ∑ i, ((N i).card : ℝ) * w i ^ 2 ≤ (Δ:ℝ) * ∑ i, w i ^ 2 :=
          hrow.trans_eq hrow'
        exact mul_le_mul_of_nonneg_left (add_le_add h1 hcol) (by norm_num)
    _ = (Δ:ℝ) * ∑ i, w i ^ 2 := by rw [Finset.mul_sum]; ring

/-- **`latent_hessian_diag_dominant`** — симметризованная квадратичная форма
диагонально доминирует с зазором `m − Δ`:
`((m − Δ)/2) * Σ w i ^ 2 ≤ latentQuadraticForm N m w`. -/
theorem latent_hessian_diag_dominant (N : ι → Finset ι) (m : ℝ)
    (hNsymm : ∀ i j, j ∈ N i ↔ i ∈ N j)
    {Δ : ℕ} (hΔ : ∀ i, (N i).card ≤ Δ) (w : ι → ℝ) :
    (m - (Δ : ℝ)) / 2 * ∑ i, w i ^ 2 ≤ latentQuadraticForm N m w := by
  have hc := latent_cross_le N hNsymm hΔ w
  have hS : (0:ℝ) ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  unfold latentQuadraticForm
  have e1 : ∑ i, (m / 2 * w i ^ 2 - (1 / 2) * w i * ∑ j ∈ N i, w j)
      = (m / 2) * ∑ i, w i ^ 2 - (1 / 2) * ∑ i, w i * ∑ j ∈ N i, w j := by
    have hL : ∑ i, (m / 2 * w i ^ 2) = (m / 2) * ∑ i, w i ^ 2 := by
      rw [Finset.mul_sum]
    have key2 : ∀ i, ((1:ℝ)/2) * w i * ∑ j ∈ N i, w j
        = (1/2) * (w i * ∑ j ∈ N i, w j) := fun i => by ring
    have hR : ∑ i, ((1 / 2) * w i * ∑ j ∈ N i, w j)
        = (1 / 2) * ∑ i, w i * ∑ j ∈ N i, w j := by
      rw [Finset.sum_congr rfl (fun i _ => key2 i), Finset.mul_sum]
    rw [Finset.sum_sub_distrib, hL, hR]
  rw [e1]
  have hkey : (m / 2) * ∑ i, w i ^ 2 - (1 / 2) * ∑ i, w i * ∑ j ∈ N i, w j
      - (m - (Δ : ℝ)) / 2 * ∑ i, w i ^ 2
      = ((1:ℝ)/2) * ((Δ:ℝ) * ∑ i, w i ^ 2
          - ∑ i, w i * ∑ j ∈ N i, w j) := by ring
  linarith

end Dominance

/-! ## Положительность, тождество хорд, строгая выпуклость -/
section Positivity

omit [DecidableEq ι] in
/-- **`latent_quad_sum_pos`** — ненулевая функция имеет положительную
квадратичную `1`-сумму. -/
theorem latent_quad_sum_pos (w : ι → ℝ) (hw : w ≠ 0) : 0 < ∑ i, w i ^ 2 := by
  by_contra hcon
  have hz : ∑ i, w i ^ 2 = 0 :=
    le_antisymm (le_of_not_gt hcon) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have h0 := Finset.sum_eq_zero_iff_of_nonneg
    (f := fun i => w i ^ 2) (fun i _ => sq_nonneg _) |>.mp hz
  apply hw
  funext i
  have h2 := h0 i (Finset.mem_univ i)
  exact (pow_eq_zero_iff two_ne_zero).mp h2

/-- **`latent_quad_pos`** — при `m > Δ` и `w ≠ 0` квадратичная форма строго
положительна (положительная определённость симметризованного гессиана). -/
theorem latent_quad_pos (N : ι → Finset ι) (m : ℝ)
    (hNsymm : ∀ i j, j ∈ N i ↔ i ∈ N j)
    {Δ : ℕ} (hΔ : ∀ i, (N i).card ≤ Δ) (hm : (Δ : ℝ) < m)
    (w : ι → ℝ) (hw : w ≠ 0) : 0 < latentQuadraticForm N m w := by
  have hdom := latent_hessian_diag_dominant N m hNsymm hΔ w
  have hpos := latent_quad_sum_pos w hw
  have hcoeff : 0 < (m - (Δ : ℝ)) / 2 := by
    have : 0 < m - (Δ : ℝ) := by linarith
    exact div_pos this (by norm_num)
  have := mul_pos hcoeff hpos
  linarith

end Positivity

/-! ## Сложение с остатком, однородность, хорда -/
section Chord

omit [DecidableEq ι] in
/-- **`cross_expand`** — перекрёстная двойная сумма линейной комбинации
раскрывается билинейно: `Cross(c·u + d·v) = c²·Cross(u) +
c·d·(X(u,v) + X(v,u)) + d²·Cross(v)`. -/
theorem cross_expand (N : ι → Finset ι)
    (u v : ι → ℝ) (c d : ℝ) :
    ∑ i, (c * u i + d * v i) * ∑ j ∈ N i, (c * u j + d * v j)
      = c * c * (∑ i, u i * ∑ j ∈ N i, u j)
        + c * d * (∑ i, u i * ∑ j ∈ N i, v j + ∑ i, v i * ∑ j ∈ N i, u j)
        + d * d * (∑ i, v i * ∑ j ∈ N i, v j) := by
  have mulc : ∀ (c : ℝ) (s : Finset ι) (f : ι → ℝ),
      ∑ j ∈ s, c * f j = c * ∑ j ∈ s, f j := fun c s f => by rw [Finset.mul_sum]
  have inner : ∀ i, ∑ j ∈ N i, (c * u j + d * v j)
      = c * ∑ j ∈ N i, u j + d * ∑ j ∈ N i, v j := by
    intro i
    rw [Finset.sum_add_distrib, mulc c (N i) _, mulc d (N i) _]
  have step : ∀ i, (c * u i + d * v i) * ∑ j ∈ N i, (c * u j + d * v j)
      = c * c * (u i * ∑ j ∈ N i, u j)
        + c * d * (u i * ∑ j ∈ N i, v j + v i * ∑ j ∈ N i, u j)
        + d * d * (v i * ∑ j ∈ N i, v j) := by
    intro i; rw [inner i]; ring
  rw [Finset.sum_congr rfl (fun i _ => step i), Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  rw [mulc (c*c) _ _, mulc (c*d) _ _, mulc (d*d) _ _]
  rw [Finset.sum_add_distrib]

omit [DecidableEq ι] in
/-- **`cross_sub`** — перекрёстная двойная сумма разности:
`Cross(a − b) = Cross(a) − (X(a,b) + X(b,a)) + Cross(b)`. -/
theorem cross_sub (N : ι → Finset ι) (a b : ι → ℝ) :
    ∑ i, (a i - b i) * ∑ j ∈ N i, (a j - b j)
      = ∑ i, a i * ∑ j ∈ N i, a j
        - (∑ i, a i * ∑ j ∈ N i, b j + ∑ i, b i * ∑ j ∈ N i, a j)
        + ∑ i, b i * ∑ j ∈ N i, b j := by
  have inner : ∀ i, ∑ j ∈ N i, (a j - b j)
      = ∑ j ∈ N i, a j - ∑ j ∈ N i, b j := fun i => by rw [Finset.sum_sub_distrib]
  have step : ∀ i, (a i - b i) * ∑ j ∈ N i, (a j - b j)
      = (a i * ∑ j ∈ N i, a j + b i * ∑ j ∈ N i, b j)
        - (a i * ∑ j ∈ N i, b j + b i * ∑ j ∈ N i, a j) := by
    intro i; rw [inner i]; ring
  rw [Finset.sum_congr rfl (fun i _ => step i), Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

omit [DecidableEq ι] in
/-- **`latent_quad_split`** — вспомогательная форма разбиения: квадратичная форма как
`(m/2)·Σ w^2 − (1/2)·Cross(w)`. -/
theorem latent_quad_split (N : ι → Finset ι) (m : ℝ) (w : ι → ℝ) :
    latentQuadraticForm N m w
      = (m / 2) * ∑ i, w i ^ 2
        - (1 / 2) * ∑ i, w i * ∑ j ∈ N i, w j := by
  unfold latentQuadraticForm
  have mulc : ∀ (c : ℝ) (f : ι → ℝ), ∑ i, c * f i = c * ∑ i, f i :=
    fun c f => by rw [Finset.mul_sum]
  have hA : ∑ i, m / 2 * w i ^ 2 = (m / 2) * ∑ i, w i ^ 2 :=
    mulc (m / 2) (fun i => w i ^ 2)
  have hB : ∑ i, (1 / 2) * w i * ∑ j ∈ N i, w j
      = (1 / 2) * ∑ i, w i * ∑ j ∈ N i, w j := by
    have key : ∀ i, (1 / 2) * w i * ∑ j ∈ N i, w j
        = (1 / 2) * (w i * ∑ j ∈ N i, w j) := fun i => by ring
    rw [Finset.sum_congr rfl (fun i _ => key i), mulc (1 / 2) _]
  rw [Finset.sum_sub_distrib]
  linarith

/-- **`latent_quad_chord`** — тождество хорды Брегмана для квадратичной
формы (БЕЗ посылок о графе): форма в выпуклой комбинации равна комбинации
минус `t·(1−t)`, умноженному на форму разности. -/
theorem latent_quad_chord (N : ι → Finset ι) (m : ℝ)
    (hNsymm : ∀ i j, j ∈ N i ↔ i ∈ N j) (a b : ι → ℝ) (t : ℝ) :
    latentQuadraticForm N m (fun i => t * a i + (1 - t) * b i)
      = t * latentQuadraticForm N m a + (1 - t) * latentQuadraticForm N m b
        - t * (1 - t) * latentQuadraticForm N m (fun i => a i - b i) := by
  have hex : ∑ i, a i * ∑ j ∈ N i, b j = ∑ i, b i * ∑ j ∈ N i, a j :=
    sum_exchange N hNsymm a b
  have hc := cross_expand N a b t (1 - t)
  have hcs := cross_sub N a b
  have mulc : ∀ (c : ℝ) (f : ι → ℝ), ∑ i, c * f i = c * ∑ i, f i :=
    fun c f => by rw [Finset.mul_sum]
  have step : ∀ i, (t * a i + (1 - t) * b i) ^ 2
      = t * a i ^ 2 + (1 - t) * b i ^ 2 - t * (1 - t) * (a i - b i) ^ 2 :=
    fun i => by ring
  have hd : ∑ i, (t * a i + (1 - t) * b i) ^ 2
      = t * ∑ i, a i ^ 2 + (1 - t) * ∑ i, b i ^ 2
        - t * (1 - t) * ∑ i, (a i - b i) ^ 2 := by
    rw [Finset.sum_congr rfl (fun i _ => step i), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, mulc t _, mulc (1 - t) _, mulc (t * (1 - t)) _]
  rw [latent_quad_split, latent_quad_split, latent_quad_split, latent_quad_split,
    hd, hc, hcs]
  rw [hex]
  ring

omit [DecidableEq ι] in
/-- **`latent_quad_smul`** — однородность степени `2`:
`Q(c • w) = c^2 * Q(w)`. -/
theorem latent_quad_smul (N : ι → Finset ι) (m : ℝ) (c : ℝ) (w : ι → ℝ) :
    latentQuadraticForm N m (fun i => c * w i)
      = c * c * latentQuadraticForm N m w := by
  have mulc : ∀ (cc : ℝ) (s : Finset ι) (f : ι → ℝ),
      ∑ j ∈ s, cc * f j = cc * ∑ j ∈ s, f j := fun cc s f => by rw [Finset.mul_sum]
  have step : ∀ i, m / 2 * (c * w i) ^ 2 - (1 / 2) * (c * w i) * ∑ j ∈ N i, (c * w j)
      = c * c * (m / 2 * w i ^ 2 - (1 / 2) * w i * ∑ j ∈ N i, w j) := by
    intro i
    rw [mulc c (N i) _]
    ring
  unfold latentQuadraticForm
  rw [Finset.sum_congr rfl (fun i _ => step i)]
  have mulc2 : ∀ (cc : ℝ) (f : ι → ℝ), ∑ i, cc * f i = cc * ∑ i, f i :=
    fun cc f => by rw [Finset.mul_sum]
  rw [mulc2 (c * c) _]

end Chord

/-! ## Строгая выпуклость и тождество «энергия = слагаемое + остаток» -/
section Convex

/-- **`latent_energy_add`** — тождество сложения с остатком:
`E(z + w) = E(z) + ⟨grad E(z), w⟩ + Q(w)` (остаток второго порядка —
в точности квадратичная форма). -/
theorem latent_energy_add (N : ι → Finset ι) (m : ℝ) (G : ι)
    (hNsymm : ∀ i j, j ∈ N i ↔ i ∈ N j) (z w : ι → ℝ) :
    latentEnergy N m G (fun i => z i + w i)
      = latentEnergy N m G z + ∑ i, w i * latentGradient N m G z i
        + latentQuadraticForm N m w := by
  have mulc : ∀ (c : ℝ) (f : ι → ℝ), ∑ i, c * f i = c * ∑ i, f i :=
    fun c f => by rw [Finset.mul_sum]
  have stepd : ∀ i, (z i + w i) ^ 2 = z i ^ 2 + 2 * (z i * w i) + w i ^ 2 :=
    fun i => by ring
  have hd : ∑ i, (z i + w i) ^ 2
      = ∑ i, z i ^ 2 + 2 * ∑ i, z i * w i + ∑ i, w i ^ 2 := by
    rw [Finset.sum_congr rfl (fun i _ => stepd i), Finset.sum_add_distrib,
      Finset.sum_add_distrib, mulc 2 _]
  have hex : ∑ i, z i * ∑ j ∈ N i, w j = ∑ i, w i * ∑ j ∈ N i, z j :=
    sum_exchange N hNsymm z w
  -- -- cross_add инлайн (вспомогательная функция того же слоя ниже не используется: прямое раскрытие)
  have hcross : ∑ i, (z i + w i) * ∑ j ∈ N i, (z j + w j)
      = ∑ i, z i * ∑ j ∈ N i, z j
        + (∑ i, z i * ∑ j ∈ N i, w j + ∑ i, w i * ∑ j ∈ N i, z j)
        + ∑ i, w i * ∑ j ∈ N i, w j := by
    have h := cross_expand N z w 1 1
    simp only [one_mul] at h
    exact h
  have hgrad : ∑ i, w i * latentGradient N m G z i
      = m * ∑ i, z i * w i - ∑ i, w i * ∑ j ∈ N i, z j - w G := by
    have e : ∀ i, w i * latentGradient N m G z i
        = m * (z i * w i) - w i * ∑ j ∈ N i, z j
          - w i * (if i = G then (1:ℝ) else 0) := fun i => by
      rw [latentGradient]; ring
    have eind : ∑ i, w i * (if i = G then (1:ℝ) else 0) = w G := by
      simp
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, mulc m _, ← eind]
  have hlin : (fun i => z i + w i) G = z G + w G := by ring
  unfold latentEnergy
  rw [latent_quad_split, latent_quad_split, latent_quad_split]
  rw [hd, hcross, hlin, hgrad]
  rw [hex]
  ring

/-- **`latent_strict_convex`** — при `m > Δ` для различных точек и
`0 < t < 1` энергия строго ниже хорды. -/
theorem latent_strict_convex (N : ι → Finset ι) (m : ℝ) (G : ι)
    (hNsymm : ∀ i j, j ∈ N i ↔ i ∈ N j)
    {Δ : ℕ} (hΔ : ∀ i, (N i).card ≤ Δ) (hm : (Δ : ℝ) < m)
    (a b : ι → ℝ) (hab : a ≠ b) (t : ℝ)
    (ht0 : 0 < t) (ht1 : t < 1) :
    latentEnergy N m G (fun i => t * a i + (1 - t) * b i)
      < t * latentEnergy N m G a + (1 - t) * latentEnergy N m G b := by
  have hq := latent_quad_chord N m hNsymm a b t
  have hlin : (fun i => t * a i + (1 - t) * b i) G
      = t * a G + (1 - t) * b G := by ring
  have hqd : 0 < t * (1 - t) * latentQuadraticForm N m (fun i => a i - b i) := by
    have hne : (fun i => a i - b i) ≠ 0 := by
      intro h
      apply hab
      funext i
      have h0 : a i - b i = 0 := by simpa using congrFun h i
      linarith
    have hpos := latent_quad_pos N m hNsymm hΔ hm _ hne
    have hts : 0 < t * (1 - t) := by nlinarith
    exact mul_pos hts hpos
  unfold latentEnergy
  rw [hlin]
  nlinarith [hq, hqd]

end Convex

/-! ## Неподвижные точки, минимизаторы, сжатие -/
section Fix

/-- **`latent_quad_nonneg`** — при `Δ ≤ m` квадратичная форма
неотрицательна (полуопределённый режим). -/
theorem latent_quad_nonneg (N : ι → Finset ι) (m : ℝ)
    (hNsymm : ∀ i j, j ∈ N i ↔ i ∈ N j)
    {Δ : ℕ} (hΔ : ∀ i, (N i).card ≤ Δ) (hm : (Δ : ℝ) ≤ m) (w : ι → ℝ) :
    0 ≤ latentQuadraticForm N m w := by
  have hdom := latent_hessian_diag_dominant N m hNsymm hΔ w
  have hS : (0:ℝ) ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hc : (0:ℝ) ≤ (m - (Δ : ℝ)) / 2 := by
    have : (0:ℝ) ≤ m - (Δ : ℝ) := by linarith
    exact div_nonneg this (by norm_num)
  have := mul_nonneg hc hS
  linarith

omit [Fintype ι] in
/-- **`latent_fixed_iff_grad`** — уравнение неподвижной точки
`latentUpdate` ⟺ нулевой `latentGradient` (нужно `m ≠ 0`). -/
theorem latent_fixed_iff_grad (N : ι → Finset ι) (m : ℝ) (G : ι)
    (hm : m ≠ 0) (z : ι → ℝ) :
    latentUpdate N m G z = z ↔ ∀ i, latentGradient N m G z i = 0 := by
  constructor
  · intro h i
    have hi : (∑ j ∈ N i, z j + (if i = G then (1:ℝ) else 0)) / m = z i :=
      congrFun h i
    unfold latentGradient
    rw [div_eq_iff hm] at hi
    linarith
  · intro h
    funext i
    have hi := h i
    unfold latentUpdate at hi ⊢
    unfold latentGradient at hi
    rw [sub_eq_zero] at hi
    rw [div_eq_iff hm]
    linarith [hi]

/-- **`latent_min_of_grad_zero`** — нулевой градиент ⟹ глобальный минимизатор
(тождество сложения с остатком при неотрицательном остатке). -/
theorem latent_min_of_grad_zero (N : ι → Finset ι) (m : ℝ) (G : ι)
    (hNsymm : ∀ i j, j ∈ N i ↔ i ∈ N j)
    {Δ : ℕ} (hΔ : ∀ i, (N i).card ≤ Δ) (hm : (Δ : ℝ) ≤ m)
    (zstar : ι → ℝ) (hg : ∀ i, latentGradient N m G zstar i = 0) :
    ∀ z, latentEnergy N m G zstar ≤ latentEnergy N m G z := by
  intro z
  have hrep : z = fun i => zstar i + (z i - zstar i) := by funext i; ring
  have h1 := latent_energy_add N m G hNsymm zstar (fun i => z i - zstar i)
  have hq := latent_quad_nonneg N m hNsymm hΔ hm (fun i => z i - zstar i)
  have hgrad : ∑ i, (z i - zstar i) * latentGradient N m G zstar i = 0 := by
    have e : ∀ i, (z i - zstar i) * latentGradient N m G zstar i
        = (z i - zstar i) * 0 := fun i => by rw [hg i]
    rw [Finset.sum_congr rfl (fun i _ => e i)]
    simp
  rw [hrep]
  rw [h1, hgrad]
  linarith

/-- **`latent_grad_zero_of_min`** — глобальный минимизатор имеет нулевой градиент
(обратное направление; проверка по одной координате с кривизной
диагонального элемента). -/
theorem latent_grad_zero_of_min (N : ι → Finset ι) (m : ℝ) (G : ι)
    (hNsymm : ∀ i j, j ∈ N i ↔ i ∈ N j)
    {Δ : ℕ} (hΔ : ∀ i, (N i).card ≤ Δ) (hm : (Δ : ℝ) < m)
    (zstar : ι → ℝ) (hmin : ∀ z, latentEnergy N m G zstar ≤ latentEnergy N m G z) :
    ∀ i, latentGradient N m G zstar i = 0 := by
  intro i
  by_contra hg
  set e : ι → ℝ := fun j => if j = i then (1:ℝ) else 0 with he
  have hene : e ≠ 0 := by
    intro h
    apply hg
    have h0 : e i = (0 : ι → ℝ) i := congrFun h i
    rw [he] at h0
    simp at h0
  have hq : 0 < latentQuadraticForm N m e := latent_quad_pos N m hNsymm hΔ hm e hene
  set q := latentQuadraticForm N m e with hqdef
  set g := latentGradient N m G zstar i with hgdef
  set t := -g / (2 * q) with ht
  have h1 := latent_energy_add N m G hNsymm zstar (fun j => t * e j)
  have h2 : latentQuadraticForm N m (fun j => t * e j) = t * t * q :=
    latent_quad_smul N m t e
  have h3 : ∑ j, (t * e j) * latentGradient N m G zstar j = t * g := by
    have hterm : ∀ j, (t * e j) * latentGradient N m G zstar j
        = t * (if j = i then latentGradient N m G zstar j else 0) := by
      intro j
      by_cases hj : j = i
      · simp [he, hj]
      · simp [he, hj]
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_eq_single i]
    · rw [hgdef]
      simp
    · intro j _ hj
      simp [hj]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [h2, h3] at h1
  have hmin' := hmin (fun j => zstar j + t * e j)
  have hneg : t * g + t * t * q < 0 := by
    have h4q : (0:ℝ) < 4 * q := by nlinarith
    have hgg : (0:ℝ) < g * g := mul_self_pos.mpr hg
    have hev : t * g + t * t * q = -((g * g) / (4 * q)) := by
      rw [ht]
      field_simp
      ring
    rw [hev]
    have hpos : (0:ℝ) < (g * g) / (4 * q) := div_pos hgg h4q
    linarith
  rw [h1] at hmin'
  nlinarith [hneg]

/-- **`latent_unique_min`** — единственность глобального минимизатора
(аргумент хорды середины; `m > Δ`). -/
theorem latent_unique_min (N : ι → Finset ι) (m : ℝ) (G : ι)
    (hNsymm : ∀ i j, j ∈ N i ↔ i ∈ N j)
    {Δ : ℕ} (hΔ : ∀ i, (N i).card ≤ Δ) (hm : (Δ : ℝ) < m)
    (a b : ι → ℝ)
    (ha : ∀ z, latentEnergy N m G a ≤ latentEnergy N m G z)
    (hb : ∀ z, latentEnergy N m G b ≤ latentEnergy N m G z) : a = b := by
  by_contra hne
  have hconv := latent_strict_convex N m G hNsymm hΔ hm a b hne (1/2) (by norm_num)
    (by norm_num)
  have hmid : (fun i => (1/2) * a i + (1 - 1/2) * b i)
      = fun i => (a i + b i) / 2 := by
    funext i; ring
  have h1 : latentEnergy N m G a = latentEnergy N m G b :=
    le_antisymm (ha b) (hb a)
  have h2 := ha (fun i => (a i + b i) / 2)
  rw [hmid] at hconv
  have h3 : (1/2) * latentEnergy N m G a + (1 - 1/2) * latentEnergy N m G b
      = latentEnergy N m G a := by
    rw [h1]; ring
  rw [h3] at hconv
  exact absurd hconv (not_lt.2 h2)

end Fix

/-! ## ℓ∞-сжатие отображения обновления -/
section Contr

/-- **`latent_update_contraction`** — отображение дискретного обновления есть
`Δ/m`-сжатие в норме ℓ∞ (Pi sup), `Δ/m < 1`. -/
theorem latent_update_contraction (N : ι → Finset ι) (m : ℝ) (G : ι)
    {Δ : ℕ} (hΔ : ∀ i, (N i).card ≤ Δ) (hm : (Δ : ℝ) < m)
    (z z' : ι → ℝ) :
    ‖latentUpdate N m G z - latentUpdate N m G z'‖
      ≤ ((Δ : ℝ) / m) * ‖z - z'‖ := by
  have hm0 : 0 < m := by
    have : (0:ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg _
    linarith
  have hnn : (0:ℝ) ≤ ((Δ : ℝ) / m) * ‖z - z'‖ := by
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hm0))
      (norm_nonneg _)
  refine (pi_norm_le_iff_of_nonneg hnn).mpr fun i => ?_
  have hnum : ‖∑ j ∈ N i, (z j - z' j)‖ ≤ ((N i).card : ℝ) * ‖z - z'‖ := by
    calc ‖∑ j ∈ N i, (z j - z' j)‖ ≤ ∑ j ∈ N i, ‖z j - z' j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ N i, ‖z - z'‖ := Finset.sum_le_sum fun j _ => norm_le_pi_norm (z - z') j
      _ = ((N i).card : ℝ) * ‖z - z'‖ := by rw [Finset.sum_const]; simp
  have hsplit : (∑ j ∈ N i, z j + (if i = G then (1:ℝ) else 0))
        - (∑ j ∈ N i, z' j + (if i = G then (1:ℝ) else 0))
      = ∑ j ∈ N i, (z j - z' j) := by
    have h1 : (∑ j ∈ N i, z j + (if i = G then (1:ℝ) else 0))
        - (∑ j ∈ N i, z' j + (if i = G then (1:ℝ) else 0))
        = (∑ j ∈ N i, z j) - (∑ j ∈ N i, z' j) := by ring
    rw [h1, Finset.sum_sub_distrib]
  unfold latentUpdate
  simp only [Pi.sub_apply]
  rw [div_sub_div_same, hsplit, norm_div,
    show ‖(m:ℝ)‖ = m from abs_of_pos hm0]
  have hcard : ((N i).card : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ i
  have h1 : ((N i).card : ℝ) * ‖z - z'‖ / m ≤ ((Δ : ℝ) / m) * ‖z - z'‖ := by
    rw [div_le_iff₀ hm0]
    have hrw : (((Δ : ℝ) / m) * ‖z - z'‖) * m = (Δ : ℝ) * ‖z - z'‖ := by
      field_simp
    rw [hrw]
    exact mul_le_mul_of_nonneg_right hcard (norm_nonneg _)
  calc ‖∑ j ∈ N i, (z j - z' j)‖ / m
      ≤ (((N i).card : ℝ) * ‖z - z'‖) / m :=
        (div_le_div_iff_of_pos_right hm0).mpr hnum
    _ ≤ ((Δ : ℝ) / m) * ‖z - z'‖ := h1

end Contr

/-! ## Существование по Банаху и оценка ошибки итерат -/
section Banach

/-- **`latent_update_fixed_exists`** — существование латентного минимизатора:
неподвижная точка Банаха для сжатия, сцепленная с
`latent_min_of_grad_zero` (неподвижная точка — единственный глобальный минимизатор
по `latent_unique_min`). -/
theorem latent_update_fixed_exists [Nonempty ι] (N : ι → Finset ι) (m : ℝ) (G : ι)
    (hNsymm : ∀ i j, j ∈ N i ↔ i ∈ N j)
    {Δ : ℕ} (hΔ : ∀ i, (N i).card ≤ Δ) (hm : (Δ : ℝ) < m) :
    ∃ zstar, latentUpdate N m G zstar = zstar ∧
      ∀ z, latentEnergy N m G zstar ≤ latentEnergy N m G z := by
  have hm0 : 0 < m := by
    have : (0:ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg _
    linarith
  have hnndiv : (0:ℝ) ≤ (Δ : ℝ) / m :=
    div_nonneg (Nat.cast_nonneg _) (le_of_lt hm0)
  have hx1 : (Δ : ℝ) / m < 1 := by
    rw [div_lt_iff₀ hm0]
    linarith
  have hKlt : (Δ : ℝ) / m < ((Δ : ℝ) / m + 1) / 2 := by
    field_simp
    linarith
  have hK1 : ((Δ : ℝ) / m + 1) / 2 < 1 := by
    field_simp
    linarith
  have hval : (0:ℝ) ≤ ((Δ : ℝ) / m + 1) / 2 :=
    div_nonneg (by linarith) (by norm_num)
  have hlip : LipschitzWith (⟨((Δ : ℝ) / m + 1) / 2, hval⟩ : NNReal)
      (latentUpdate N m G) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      have h1 := latent_update_contraction N m G hΔ hm x y
      rw [dist_eq_norm, dist_eq_norm]
      calc ‖latentUpdate N m G x - latentUpdate N m G y‖
          ≤ ((Δ : ℝ) / m) * ‖x - y‖ := h1
        _ ≤ (((Δ : ℝ) / m + 1) / 2) * ‖x - y‖ :=
            mul_le_mul_of_nonneg_right hKlt.le (norm_nonneg _)
  have hc : ContractingWith (⟨((Δ : ℝ) / m + 1) / 2, hval⟩ : NNReal)
      (latentUpdate N m G) := ⟨hK1, hlip⟩
  obtain ⟨zstar, hfix, -⟩ := hc.exists_fixedPoint (fun _ => 0)
    (edist_ne_top _ _)
  refine ⟨zstar, hfix, ?_⟩
  have hgrad : ∀ i, latentGradient N m G zstar i = 0 := by
    intro i
    exact (latent_fixed_iff_grad N m G (ne_of_gt hm0) zstar).mp hfix i
  exact latent_min_of_grad_zero N m G hNsymm hΔ (by linarith) zstar hgrad

/-- **`latent_iterate_err_bound`** — геометрическая оценка ошибки итерат
`‖z^k − z*‖ ≤ (Δ/m)^k * ‖z^0 − z*‖` для любой неподвижной точки `z*`
обновления, ПОВТОРНО использует `Hagi.Math.Foundations.InexactContraction.inexact_contraction_bound` при `ε = 0`
(посылка `0 < Δ`: повторно используемая лемма требует коэффициент из `(0,1)`; вырожденный
случай `Δ = 0` вне области действия, см. докстринг модуля). -/
theorem latent_iterate_err_bound (N : ι → Finset ι) (m : ℝ) (G : ι)
    {Δ : ℕ} (hΔ : ∀ i, (N i).card ≤ Δ) (hΔ0 : 0 < Δ) (hm : (Δ : ℝ) < m)
    (zstar : ι → ℝ) (hz : latentUpdate N m G zstar = zstar)
    (z : ℕ → ι → ℝ) (hstep : ∀ k, z (k+1) = latentUpdate N m G (z k)) (k : ℕ) :
    ‖z k - zstar‖ ≤ ((Δ : ℝ) / m) ^ k * ‖z 0 - zstar‖ := by
  have hm0 : 0 < m := by
    have : (0:ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg _
    linarith
  have hq0 : (0:ℝ) < (Δ : ℝ) / m := by
    have : (0:ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ0
    exact div_pos this hm0
  have hq1 : (Δ : ℝ) / m < 1 := by
    rw [div_lt_iff₀ hm0]
    linarith
  have hrec : ∀ j, ‖z (j+1) - zstar‖ ≤ ((Δ : ℝ) / m) * ‖z j - zstar‖ + 0 := by
    intro j
    have h1 := latent_update_contraction N m G hΔ hm (z j) zstar
    rw [hstep j]
    nth_rewrite 1 [← hz]
    linarith [h1]
  have hmain := Hagi.Math.Foundations.InexactContraction.inexact_contraction_bound
    (fun j => ‖z j - zstar‖) ((Δ : ℝ) / m) 0 hq0 hq1 (le_refl 0) hrec k
  have hz0 : (0:ℝ) * (1 - ((Δ : ℝ) / m) ^ k) / (1 - (Δ : ℝ) / m) = 0 := by
    rw [zero_mul, zero_div]
  rw [hz0, add_zero] at hmain
  exact hmain

/-- **`latent_settle_tolerance`** — форма с допуском: если геометрическое затухание
начальной ошибки ниже латентного допуска `ε_z`, итерата `k`
успокоилась до допуска. -/
theorem latent_settle_tolerance (N : ι → Finset ι) (m : ℝ) (G : ι)
    {Δ : ℕ} (hΔ : ∀ i, (N i).card ≤ Δ) (hΔ0 : 0 < Δ) (hm : (Δ : ℝ) < m)
    (zstar : ι → ℝ) (hz : latentUpdate N m G zstar = zstar)
    (z : ℕ → ι → ℝ) (hstep : ∀ k, z (k+1) = latentUpdate N m G (z k))
    (k : ℕ) (εz : ℝ)
    (hε : ((Δ : ℝ) / m) ^ k * ‖z 0 - zstar‖ < εz) :
    ‖z k - zstar‖ < εz := by
  have h := latent_iterate_err_bound N m G hΔ hΔ0 hm zstar hz z hstep k
  linarith

end Banach

/-! ## Двухфазный протокол: видимый спуск при замороженном z -/
section TwoPhase

/-- **`visible_descent_frozen_z`** — (тонкая по замыслу)
композиция двух фаз: после успокоения `z` и ЗАМОРАЖИВАНИЯ его в
константное смещение `visibleBiasWithZ B zc` (константное по видимому состоянию `y`
ПО ПОСТРОЕНИЮ — `zc` не является функцией от `y`), жадный видимый спуск
по одной ячейке применим дословно: энергия
`pairwiseEnergy (visibleBiasWithZ B zc) K` не возрастает при переходе
к минимизатору локального поля.

СОВМЕСТНЫЕ обновления `(z, p)` ломают аргумент Ляпунова: z-шаг меняет
смещение посреди спуска, тождество дельты одной ячейки больше не ограничивает
полное изменение энергии, и теорема спуска для совместного обновления НЕ утверждается. -/
theorem visible_descent_frozen_z {α : Type*} (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ) (hK : ∀ i j a b, K i j a b = K j i b a)
    (zc : ι → ℝ) (y : ι → α) (i : ι) (a : α)
    (hmin : ∀ a', localField (visibleBiasWithZ B zc) K y i a
      ≤ localField (visibleBiasWithZ B zc) K y i a') :
    pairwiseEnergy (visibleBiasWithZ B zc) K (Function.update y i a)
      ≤ pairwiseEnergy (visibleBiasWithZ B zc) K y :=
  greedy_single_cell_nonincreasing _ K hK y i a hmin

end TwoPhase

/-! ## Фикстуры и свидетели -/
section Fixture

/-- **`pathN`** — цепь на `Fin 4` (фикстура с maxDegree `Δ = 2`). -/
def pathN : Fin 4 → Finset (Fin 4) := ![({1} : Finset _), {0, 2}, {1, 3}, {2}]

/-- Смежность `pathN` симметрична. -/
example : ∀ i j, j ∈ pathN i ↔ i ∈ pathN j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [pathN]

/-- Оценка степени `pathN`: каждая окрестность содержит не более `2` элементов. -/
example : ∀ i, (pathN i).card ≤ 2 := by
  intro i
  fin_cases i <;> simp [pathN]

/-- **`zstar4`** — единственная неподвижная точка обновления на графе-пути при
`m = 3`, `G = 0`: `z* = ![21/55, 8/55, 3/55, 1/55]`. -/
noncomputable def zstar4 : Fin 4 → ℝ := ![21/55, 8/55, 3/55, 1/55]

/-- Числовой якорь: `zstar4` точно решает уравнение неподвижной точки
`z* i = (Σ_{j ∈ N i} z* j + 1[i = 0]) / 3`. -/
example : latentUpdate pathN 3 0 zstar4 = zstar4 := by
  funext i
  fin_cases i <;> simp [latentUpdate, pathN, zstar4] <;> norm_num

/-- **`loopN2`** — граф с двойным циклом на `Fin 2` (фикстура степени `Δ = 2`
для свидетелей `m ≤ Δ`). -/
def loopN2 : Fin 2 → Finset (Fin 2) := fun _ => Finset.univ

/-- Свидетель: при `m = Δ` зазор степени исчезает и квадратичная форма
лишь полуопределена (`Q 1 = 0` на `loopN2`), так что строгое доминирование не выполняется. -/
example : ¬ (0 < latentQuadraticForm loopN2 2 (fun _ => (1:ℝ))) := by
  unfold latentQuadraticForm loopN2
  simp

/-- Свидетель: при `m < Δ` форма даже не положительно полуопределена
(`Q 1 < 0` на `loopN2`) — ни выпуклости, ни коэффициента сжатия ниже `1`. -/
example : latentQuadraticForm loopN2 1 (fun _ => (1:ℝ)) < 0 := by
  unfold latentQuadraticForm loopN2
  simp

end Fixture

end Hagi.Model.EnergyReasoning
