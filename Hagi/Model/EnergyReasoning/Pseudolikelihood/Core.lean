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

set_option linter.style.header false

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

set_option linter.style.header false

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
   `Hagi.Optimization.inexact_contraction_bound` при `ε = 0` (геометрическое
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
обновления, ПОВТОРНО использует `Hagi.Optimization.inexact_contraction_bound` при `ε = 0`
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
  have hmain := Hagi.Optimization.inexact_contraction_bound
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

set_option linter.style.header false

/-!
# Ядро heat-bath, стационарность сфокусированной смеси

CRAM (arXiv:2611.17309): переходное ядро гиббсовского
поиска как ЯВНАЯ политика — одноячеечное ядро heat-bath,
его детальный баланс и стационарность относительно больцмановской
плотности, а также сфокусированная (зависящая от состояния) смесь.

* `heatbathWeight` — вес heat-bath значения `a` в ячейке `i`:
   `softDef (fun c => −L_i(c)/T) a`, softmax ОТРИЦАТЕЛЬНОГО локального поля
   по температуре (ПОВТОРНОЕ использование `Hagi.Prelude.softDef`; нового softmax нет).
* `heatbathKernel` — одноячеечное ядро `Q_i(y, z)`: `heatbathWeight` в
   `z i`, когда `z` совпадает с `y` вне ячейки `i` (одноячеечный ход), `0`
   иначе. Ядро НЕ ОГРАНИЧЕНО клампами; сохранение клампов — теорема с
   посылкой о свободных ячейках, а не конструкция.
* `heatbath_detailed_balance` — при симметричном `K` и `T ≠ 0`
   ядро обратимо относительно ненормированной больцмановской плотности
   `π(y) = exp(−E(y)/T)`. Доказательство ТОЧНО сводится к тождеству
   `single_cell_move_energy_delta_symm` плюс инвариантности localField вне ячейки;
   нормировка softmax сокращается (оба веса вычисляются в
   полях одного и того же состояния).
* `heatbath_stationary` — обратимо + строко-стохастично ⇒ стационарно
   (`reversible_stationary`), через `heatbathKernel_rowsum` (отображение
   `a ↦ y^{i←a}` переиндексирует строку-носитель: `Finset.sum_bij`).
* `mixture_reversible` / `focused_mixture_stationary` — сфокусированный
   выбор `Q = Σ_i w(y)_i · Q_i` обратим/стационарен при ДВУХ
   явных несущих посылках: НОСИТЕЛЬ (каждое `Q_i` двигает только ячейку `i`)
   и ИНВАРИАНТНОСТЬ (`w(y^{i←a})_i = w(y)_i` — вес выбора ячейки `i`
   инвариантен относительно ходов ячейки `i`; зависимость от состояния через ДРУГИЕ ячейки,
   замороженные латенты, данные или фиксированное расписание допустима).
* `focused_heatbath_mixture_stationary` — следствие сфокусированного Гиббса: семейство
   heat-bath структурно удовлетворяет НОСИТЕЛЮ, так что остаются только `hK`, `T ≠ 0`,
   ИНВАРИАНТНОСТЬ и `Σ_i w(y)_i = 1`.
* `focused_mixture_preserves_givens` — клампы сохраняются (в форме посылки): если
   веса выбора обращаются в ноль на заданных ячейках (`∀ y, w y i = 0` для данных
   `i`), результат смеси ТОЧНО сохраняет каждое заданное значение.

## Честные границы

* СТАЦИОНАРНОСТЬ ≠ МОНОТОННОСТЬ: при `T > 0` энергия может ВОЗРАСТАТЬ — вес
   heat-bath значения с БОЛЬШЕЙ энергией строго положителен (свидетель-фикстура
   ниже: вес `exp(−3)/(1 + exp(−3)) > 0` для худшего значения). Утверждения о
   спуске для ядра или смеси не делается.
* Фраза «зависящая от состояния смесь сохраняет стационарность»
   ЛОЖНА как безусловное утверждение (контрпример на двух состояниях:
   «переключить-или-остаться»); посылка ИНВАРИАНТНОСТИ здесь — в точности то, что нарушает контрпример,
   и она задокументирована как несущая.
* Утверждения стационарности относятся к ненормированной плотности на
   КОНЕЧНОМ пространстве конфигураций; никакой теоретико-мерной упаковки, никакого утверждения
  о времени смешивания или скорости сходимости.
-/

namespace Hagi.Model.EnergyReasoning

open Hagi.Energy Hagi.Prelude

section Definitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- Условие на строки ядра (приватное): `z` совпадает с `y` вне ячейки `i`,
т.е. `z` — одноячеечный ход `y^{i←(z i)}`. -/
private def heatbathOffCellCond (y : ι → α) (i : ι) (z : ι → α) : Prop :=
  ∀ j, j ≠ i → z j = y j

/-- Вес heat-bath значения `a` в ячейке `i` из состояния `y`:
softmax (повторное использование `softDef`) ОТРИЦАТЕЛЬНОГО локального поля по температуре,
`exp(−L_i(a)/T) / Σ_c exp(−L_i(c)/T)` с `L_i` = `localField`. -/
noncomputable def heatbathWeight (B : ι → α → ℝ) (K : ι → ι → α → α → ℝ)
    (T : ℝ) (y : ι → α) (i : ι) (a : α) : ℝ :=
  softDef (fun c => -(localField B K y i c) / T) a

open Classical in
/-- Одноячеечное ядро heat-bath `Q_i(y, z)`: `heatbathWeight` в `z i`,
когда `z` — одноячеечный ход `y` в ячейке `i`, иначе `0`
(носительная строка — в точности `{y^{i←a} : a ∈ α}`). -/
noncomputable def heatbathKernel (B : ι → α → ℝ) (K : ι → ι → α → α → ℝ)
    (T : ℝ) (i : ι) (y z : ι → α) : ℝ :=
  if heatbathOffCellCond y i z then heatbathWeight B K T y i (z i) else 0

/-- Обратимость (детальный баланс) ядра `Q` относительно плотности `π`
на конечном пространстве конфигураций. -/
def kernelReversible (π : (ι → α) → ℝ) (Q : (ι → α) → (ι → α) → ℝ) : Prop :=
  ∀ y z, π y * Q y z = π z * Q z y

/-- Стационарность ядра `Q` относительно плотности `π`:
`Σ_y π y * Q y z = π z` для каждого `z`. -/
def kernelStationary (π : (ι → α) → ℝ) (Q : (ι → α) → (ι → α) → ℝ) : Prop :=
  ∀ z, ∑ y, π y * Q y z = π z

/-- Ненормированная больцмановская плотность `π(y) = exp(−E(y)/T)` от
 `pairwiseEnergy`. -/
noncomputable def boltzmannDensity (B : ι → α → ℝ) (K : ι → ι → α → α → ℝ)
    (T : ℝ) (y : ι → α) : ℝ :=
  Real.exp (-(pairwiseEnergy B K y) / T)

/-- Ядро сфокусированной (зависящей от состояния) смеси
`Q(y, z) = Σ_i w(y)_i * Q_i(y, z)` — политика сфокусированного поиска. -/
noncomputable def focusedMixture (w : (ι → α) → ι → ℝ)
    (Q : ι → (ι → α) → (ι → α) → ℝ) (y z : ι → α) : ℝ :=
  ∑ i, w y i * Q i y z

end Definitions

section Weight

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

omit [Fintype α] [DecidableEq α] [Nonempty α] in
/-- Локальное поле зависит только от состояния вне двигаемой ячейки: если `z`
совпадает с `y` всюду, кроме (возможно) `i`, то `L^z_i = L^y_i`
(связи вне ячейки `K i j · (y j)` не затрагиваются ходом по `i`). -/
theorem localField_kcond (B : ι → α → ℝ) (K : ι → ι → α → α → ℝ)
    (y z : ι → α) (i : ι) (a : α)
    (h : ∀ j, j ≠ i → z j = y j) :
    localField B K z i a = localField B K y i a := by
  simp only [localField]
  refine congrArg (B i a + ·) ?_
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (by simpa using hj)]

omit [DecidableEq α] in
/-- Веса heat-bath строго положительны (положительность softmax). -/
theorem heatbathWeight_pos (B : ι → α → ℝ) (K : ι → ι → α → α → ℝ)
    (T : ℝ) (y : ι → α) (i : ι) (a : α) :
    0 < heatbathWeight B K T y i a :=
  softDef_pos _ a

omit [DecidableEq α] in
/-- Веса heat-bath нормируются: `Σ_a w_i(a) = 1` (нормировка softmax). -/
theorem heatbathWeight_sum_one (B : ι → α → ℝ) (K : ι → ι → α → α → ℝ)
    (T : ℝ) (y : ι → α) (i : ι) :
    ∑ a, heatbathWeight B K T y i a = 1 :=
  softDef_sum_one _

end Weight

section Rows

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

omit [DecidableEq α] in
/-- Ядро неотрицательно: `0 ≤ Q_i(y, z)` (вероятностный вес или
ноль). -/
theorem heatbathKernel_nonneg (B : ι → α → ℝ) (K : ι → ι → α → α → ℝ)
    (T : ℝ) (i : ι) (y z : ι → α) : 0 ≤ heatbathKernel B K T i y z := by
  classical
  unfold heatbathKernel
  split
  · exact le_of_lt (heatbathWeight_pos B K T y i (z i))
  · norm_num

omit [DecidableEq α] in
omit [DecidableEq α] [Nonempty α] in
/-- Носитель ядра (в форме посылки о клампах): ненулевой переход `Q_i(y, z) ≠ 0`
заставляет `z` быть одноячеечным ходом `y^{i←(z i)}` — каждая ДРУГАЯ ячейка `j ≠ i`
сохраняется ТОЧНО. Это структурная посылка НОСИТЕЛЯ, потребляемая
`mixture_reversible`. -/
theorem heatbathKernel_supported (B : ι → α → ℝ) (K : ι → ι → α → α → ℝ)
    (T : ℝ) (i : ι) (y z : ι → α) (h : heatbathKernel B K T i y z ≠ 0) :
    z = Function.update y i (z i) := by
  classical
  by_cases hcond : heatbathOffCellCond y i z
  · unfold heatbathKernel at h
    simp only [hcond, ite_true] at h
    funext j
    by_cases hji : j = i
    · subst hji; simp [Function.update_self]
    · rw [Function.update_of_ne hji]; exact hcond j hji
  · unfold heatbathKernel at h
    simp only [hcond, ite_false] at h
    exact absurd rfl h

omit [DecidableEq α] in
/-- Каждая строка ядра суммируется в ЕДИНИЦУ БЕЗ посылок: отображение
`a ↦ y^{i←a}` — биекция из `α` на строку-носитель, а
веса нормируются (`heatbathWeight_sum_one`). -/
theorem heatbathKernel_rowsum (B : ι → α → ℝ) (K : ι → ι → α → α → ℝ)
    (T : ℝ) (i : ι) (y : ι → α) :
    ∑ z, heatbathKernel B K T i y z = 1 := by
  classical
  have h1 : ∑ z, heatbathKernel B K T i y z
      = ∑ z ∈ Finset.univ.filter (fun z => heatbathOffCellCond y i z),
          heatbathWeight B K T y i (z i) := by
    simp only [heatbathKernel]
    rw [Finset.sum_filter]
  rw [h1]
  refine (Finset.sum_bij (fun z _ => z i)
    (fun z _ => Finset.mem_univ _)
    (fun z₁ h₁ z₂ h₂ heq => by
      funext j
      by_cases hji : j = i
      · subst hji; simpa using heq
      · rw [(Finset.mem_filter.mp h₁).2 j hji,
          (Finset.mem_filter.mp h₂).2 j hji])
    (fun a _ => ⟨Function.update y i a,
      Finset.mem_filter.mpr ⟨Finset.mem_univ (Function.update y i a),
        fun j hj => Function.update_of_ne hj a y⟩,
      Function.update_self i a y⟩)
    (fun z _ => rfl)).trans (heatbathWeight_sum_one B K T y i)

end Rows

section DetailedBalance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

omit [DecidableEq α] [Nonempty α] in
/-- Детальный баланс heat-bath: при симметричном `K`
(`K_ij(a,b) = K_ji(b,a)`, CRAM `W = sym(K)`) и `T ≠ 0` одноячеечное
ядро ОБРАТИМО относительно ненормированной больцмановской плотности
`π(y) = exp(−E(y)/T)`. Доказательство — в точности тождество дельты
`E(y^{i←a}) − E(y) = L_i(a) − L_i(y_i)` (все не-`i` члены разбиения сокращаются)
плюс инвариантность localField вне ячейки; нормировка softmax сокращается,
потому что оба веса вычисляются в полях ТОГО ЖЕ состояния. `T ≠ 0` —
единственная посылка о температуре. -/
theorem heatbath_detailed_balance (B : ι → α → ℝ) (K : ι → ι → α → α → ℝ)
    (hK : ∀ i j a b, K i j a b = K j i b a) (hT : T ≠ 0)
    (i : ι) (y z : ι → α) :
    boltzmannDensity B K T y * heatbathKernel B K T i y z
      = boltzmannDensity B K T z * heatbathKernel B K T i z y := by
  classical
  by_cases hc : heatbathOffCellCond y i z
  · simp only [heatbathKernel, hc, ite_true]
    have hc' : heatbathOffCellCond z i y :=
      fun j hj => (hc j hj).symm
    simp only [hc', ite_true]
    have hzu : z = Function.update y i (z i) := by
      funext j
      by_cases hji : j = i
      · subst hji; simp [Function.update_self]
      · rw [Function.update_of_ne hji]; exact hc j hji
    have hLz : ∀ c, localField B K z i c = localField B K y i c :=
      fun c => localField_kcond B K y z i c hc
    have hd := single_cell_move_energy_delta_symm B K hK y i (z i)
    have hEz : pairwiseEnergy B K z
        = pairwiseEnergy B K (Function.update y i (z i)) :=
      congrArg (pairwiseEnergy B K) hzu
    have hw : heatbathWeight B K T z i (y i)
        = heatbathWeight B K T y i (y i) := by
      simp only [heatbathWeight, hLz]
    rw [hw]
    simp only [heatbathWeight, softDef, boltzmannDensity]
    have key2 :
        Real.exp (-(pairwiseEnergy B K y) / T)
            * Real.exp (-(localField B K y i (z i)) / T)
        = Real.exp (-(pairwiseEnergy B K z) / T)
            * Real.exp (-(localField B K y i (y i)) / T) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp
      linarith
    rw [mul_div_assoc', mul_div_assoc', key2]
  · simp only [heatbathKernel, hc, ite_false]
    obtain ⟨j, hj⟩ := not_forall.mp hc
    have hji : j ≠ i := fun he => hj (fun hne => absurd he hne)
    have hjz : z j ≠ y j := fun heq => hj (fun _ => heq)
    have hne : ¬ heatbathOffCellCond z i y := fun h => hjz (h j hji).symm
    simp only [hne, ite_false]
    ring

omit [DecidableEq α] [Nonempty α] in
/-- Обратимо + строко-стохастично ⇒ стационарно: `Σ_y π y * Q y z`
`= Σ_y π z * Q z y = π z · 1`. -/
theorem reversible_stationary (π : (ι → α) → ℝ)
    (Q : (ι → α) → (ι → α) → ℝ) (hQ : kernelReversible π Q)
    (hrow : ∀ y, ∑ z, Q y z = 1) : kernelStationary π Q := by
  intro z
  calc ∑ y, π y * Q y z = ∑ y, π z * Q z y :=
        Finset.sum_congr rfl fun y _ => hQ y z
    _ = π z * ∑ y, Q z y :=
        (Finset.mul_sum Finset.univ (fun y => Q z y) (π z)).symm
    _ = π z * 1 := by rw [hrow z]
    _ = π z := by ring

omit [DecidableEq α] in
/-- Стационарность heat-bath: одноячеечное ядро heat-bath
сохраняет больцмановскую плотность — детальный баланс (`heatbath_detailed_balance`)
плюс строко-стохастичность (`heatbathKernel_rowsum`) через
`reversible_stationary`. СТАЦИОНАРНОСТЬ ≠ МОНОТОННОСТЬ: при `T > 0` ядро
приписывает строго положительный вес значениям с БОЛЬШЕЙ энергией (свидетель-фикстура
ниже); утверждения о спуске не делается. -/
theorem heatbath_stationary (B : ι → α → ℝ) (K : ι → ι → α → α → ℝ)
    (hK : ∀ i j a b, K i j a b = K j i b a) (hT : T ≠ 0) (i : ι) :
    kernelStationary (boltzmannDensity B K T) (heatbathKernel B K T i) :=
  reversible_stationary _ _
    (fun y z => heatbath_detailed_balance B K hK hT i y z)
    (fun y => heatbathKernel_rowsum B K T i y)

end DetailedBalance

section Mixture

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

omit [Fintype α] [DecidableEq α] [Nonempty α] in
/-- (часть a) Сфокусированная смесь обратимых ОДНОЯЧЕЕЧНЫХ ядер
обратима при посылке НОСИТЕЛЯ (`Q_i(y,z) ≠ 0 ⇒ z = y^{i←(z i)}`:
каждое ядро двигает только свою ячейку) и посылке ИНВАРИАНТНОСТИ
(`w(y^{i←a})_i = w(y)_i`: вес выбора ячейки `i` инвариантен относительно
ходов ячейки `i`). Обе посылки НЕСУЩИЕ: без ИНВАРИАНТНОСТИ утверждение
дополнения «зависящая от состояния смесь сохраняет стационарность» ЛОЖНО
(контрпример на двух состояниях: «переключить-или-остаться»), а без НОСИТЕЛЯ посылке
инвариантности пришлось бы пробегать произвольные ходы. -/
theorem mixture_reversible (w : (ι → α) → ι → ℝ)
    (Q : ι → (ι → α) → (ι → α) → ℝ) (π : (ι → α) → ℝ)
    (hQsupp : ∀ (i : ι) (y z : ι → α), Q i y z ≠ 0 →
      z = Function.update y i (z i))
    (hwinv : ∀ (i : ι) (y : ι → α) (a : α),
      w (Function.update y i a) i = w y i)
    (hQrev : ∀ i, kernelReversible π (Q i)) :
    kernelReversible π (focusedMixture w Q) := by
  intro y z
  simp only [focusedMixture, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hz : Q i z y = 0
  · have h0 : π y * Q i y z = 0 := by
      rw [hQrev i y z, hz, mul_zero]
    rw [mul_left_comm (π y), h0, mul_zero, mul_left_comm (π z), hz,
      mul_zero, mul_zero]
  · have hy : y = Function.update z i (y i) := hQsupp i z y hz
    have hw : w y i = w z i := by rw [hy]; exact hwinv i z (y i)
    rw [hw, mul_left_comm (π y), hQrev i y z]
    ring

omit [DecidableEq α] [Nonempty α] in
/-- Строки смеси суммируются в единицу: `Σ_i w(y)_i = 1` плюс
строко-стохастичность каждого ядра. -/
theorem mixture_rowsum (w : (ι → α) → ι → ℝ)
    (Q : ι → (ι → α) → (ι → α) → ℝ) (y : ι → α)
    (hw : ∀ y', ∑ i, w y' i = 1) (hrow : ∀ i y', ∑ z, Q i y' z = 1) :
    ∑ z, focusedMixture w Q y z = 1 := by
  calc ∑ z, focusedMixture w Q y z
      = ∑ z, ∑ i, w y i * Q i y z := Finset.sum_congr rfl fun z _ => rfl
    _ = ∑ i, ∑ z, w y i * Q i y z := Finset.sum_comm
    _ = ∑ i, w y i * ∑ z, Q i y z :=
        Finset.sum_congr rfl fun i _ =>
          (Finset.mul_sum Finset.univ (fun z => Q i y z) (w y i)).symm
    _ = ∑ i, w y i * 1 :=
        Finset.sum_congr rfl fun i _ => by rw [hrow i y]
    _ = ∑ i, w y i := Finset.sum_congr rfl fun i _ => mul_one _
    _ = 1 := hw y

omit [DecidableEq α] [Nonempty α] in
/-- Стационарность сфокусированной смеси: `Q = Σ_i w(y)_i · Q_i` с
нормировкой без условия `w ≥ 0` `Σ_i w(y)_i = 1` сохраняет `π` при посылках НОСИТЕЛЯ,
ИНВАРИАНТНОСТИ, обратимости и сумм строк (см. `mixture_reversible`
о том, почему посылки несущие). СТАЦИОНАРНОСТЬ ≠ МОНОТОННОСТЬ:
смесь может ПОВЫСИТЬ энергию при `T > 0` — утверждения о спуске не делается. -/
theorem focused_mixture_stationary (w : (ι → α) → ι → ℝ)
    (Q : ι → (ι → α) → (ι → α) → ℝ) (π : (ι → α) → ℝ)
    (hQsupp : ∀ (i : ι) (y z : ι → α), Q i y z ≠ 0 →
      z = Function.update y i (z i))
    (hwinv : ∀ (i : ι) (y : ι → α) (a : α),
      w (Function.update y i a) i = w y i)
    (hQrev : ∀ i, kernelReversible π (Q i))
    (hrow : ∀ i y', ∑ z, Q i y' z = 1)
    (hw : ∀ y', ∑ i, w y' i = 1) :
    kernelStationary π (focusedMixture w Q) :=
  reversible_stationary π _
    (mixture_reversible w Q π hQsupp hwinv hQrev)
    (fun y => mixture_rowsum w Q y hw hrow)

omit [DecidableEq α] in
/-- (следствие) Политика СФОКУСИРОВАННОГО ПОИСКА ГИББСА — зависящая от состояния
смесь одноячеечных ядер heat-bath — сохраняет больцмановскую плотность.
Семейство heat-bath структурно удовлетворяет НОСИТЕЛЮ
(`heatbathKernel_supported`), так что остаются только посылки `hK`, `T ≠ 0`, ИНВАРИАНТНОСТЬ
весов выбора и `Σ_i w(y)_i = 1`. -/
theorem focused_heatbath_mixture_stationary (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ) (hK : ∀ i j a b, K i j a b = K j i b a)
    (hT : T ≠ 0) (w : (ι → α) → ι → ℝ)
    (hwinv : ∀ (i : ι) (y : ι → α) (a : α),
      w (Function.update y i a) i = w y i)
    (hw : ∀ y', ∑ i, w y' i = 1) :
    kernelStationary (boltzmannDensity B K T)
      (focusedMixture w (fun i => heatbathKernel B K T i)) :=
  focused_mixture_stationary w _ _
    (fun i y z h => heatbathKernel_supported B K T i y z h)
    hwinv
    (fun i y z => heatbath_detailed_balance B K hK hT i y z)
    (fun i y => heatbathKernel_rowsum B K T i y)
    hw

omit [Fintype α] [DecidableEq α] [Nonempty α] in
/-- Клампы сохраняются (в форме посылки): если веса выбора ОБРАЩАЮТСЯ В НОЛЬ на
заданных ячейках (`hFree` — посылка «только свободные ячейки») и ядра —
одноячеечные ядра, то НЕНУЛЕВОЙ переход смеси `z` из `y`
ТОЧНО сохраняет каждое заданное значение ячейки (`z i = y i` для `givens i = some
a`). Посылка — честная форма утверждения «сэмплер никогда не трогает подсказки»;
она не встроена в ядро. -/
theorem focused_mixture_preserves_givens (w : (ι → α) → ι → ℝ)
    (Q : ι → (ι → α) → (ι → α) → ℝ) (givens : ι → Option α)
    (hQsupp : ∀ (i : ι) (y z : ι → α), Q i y z ≠ 0 →
      z = Function.update y i (z i))
    (hFree : ∀ (i : ι) (a : α) (y : ι → α),
      givens i = some a → w y i = 0)
    (y z : ι → α) (hQ : focusedMixture w Q y z ≠ 0)
    (i : ι) (a : α) (hg : givens i = some a) :
    z i = y i := by
  classical
  by_contra hne
  unfold focusedMixture at hQ
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hQ
  have hwj : w y j ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hj; exact hj rfl
  have hzne : Q j y z ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hj; exact hj rfl
  have hnone : ∀ b : α, givens j ≠ some b :=
    fun b hgb => hwj (hFree j b y hgb)
  have hij : i ≠ j := by
    intro he
    rw [he] at hg
    exact hnone a hg
  have hzj : z = Function.update y j (z j) := hQsupp j y z hzne
  apply hne
  rw [hzj, Function.update_of_ne hij]

end Mixture

section Fixture
/-! ## Фикстура Fin 2 × Bool (носители Bex/Kex/xtt) -/

open Hagi.Energy

private theorem Kex_symm :
    ∀ (i j : Fin 2) (a b : Bool), Kex i j a b = Kex j i b a := by
  intro i j a b
  simp only [Kex, Bool.and_comm]
  split_ifs <;> ring

/-- Числовой якорь: `L_0(f) = 0`, `L_0(t) = 3` при `xtt = (t,t)` (
якоря `E(t,t) = 5`, `E(f,t) = 2`, так что тождество дельты даёт
`2 − 5 = 0 − 3`), поэтому вес heat-bath хода ячейки `0` в `f` при
`T = 1` равен `1/(1 + exp(−3))`. -/
example : heatbathKernel Bex Kex 1 0 xtt (Function.update xtt 0 false)
      = 1 / (1 + Real.exp (-(3 : ℝ))) := by
  classical
  simp only [heatbathKernel, heatbathOffCellCond, heatbathWeight, softDef]
  have hLt : localField Bex Kex xtt 0 true = 3 := by
    simp only [localField, xtt, Bex, Kex]
    norm_num
  have hLf : localField Bex Kex xtt 0 false = 0 := by
    simp only [localField, xtt, Bex, Kex]
    norm_num
  have hL : ∀ c : Bool, localField Bex Kex xtt 0 c
      = (if c then (3 : ℝ) else 0) := by
    intro c
    cases c
    · exact hLf
    · exact hLt
  simp only [hL]
  norm_num
  linarith [Real.exp_pos (-(3 : ℝ))]

/-- Свидетель СТАЦИОНАРНОСТЬ ≠ МОНОТОННОСТЬ: при `T = 1` вес heat-bath
значения с БОЛЬШЕЙ энергией `t` (локальное поле `3` против `0`) строго положителен —
ядро может ПОВЫСИТЬ энергию, и утверждения о спуске не делается. -/
example : 0 < heatbathWeight Bex Kex 1 xtt 0 true := by
  exact heatbathWeight_pos Bex Kex 1 xtt 0 true

/-- Детальный баланс на фикстуре по общей теореме (Fin 2 × Bool,
`T = 1`, каждая пара конфигураций). -/
example (y z : Fin 2 → Bool) :
    boltzmannDensity Bex Kex 1 y * heatbathKernel Bex Kex 1 0 y z
      = boltzmannDensity Bex Kex 1 z * heatbathKernel Bex Kex 1 0 z y :=
  heatbath_detailed_balance Bex Kex Kex_symm one_ne_zero 0 y z

/-- Суммы строк на фикстуре: ядро из `(t,t)` в ячейке `0`, `T = 1`,
— вероятностная строка. -/
example : ∑ z, heatbathKernel Bex Kex 1 0 xtt z = 1 :=
  heatbathKernel_rowsum Bex Kex 1 0 xtt

end Fixture

end Hagi.Model.EnergyReasoning

set_option linter.style.header false

/-!
# Сертифицированная остановка: порог энергии против сертификата корректности

Сторона ОСТАНОВКИ гиббсовского
поиска — два РАЗНЫХ сертификата, которые никогда не смешиваются:

* `EnergyStop` — событие ЭФФЕКТИВНОСТИ: конфигурация `y` с
   `pairwiseEnergy B K y ≤ τ`. Порог энергии — эвристика
   эффективности поиска, НИКОГДА не утверждение корректности.
* `ValidityCertificate` — сертификат ПРОДУКЦИИ: конфигурация `y`,
   которая сохраняет каждое заданное значение (`preserves_givens`) и удовлетворяет каждому
   ограничению на ячейку (`satisfies_constraints`) — форма AcceptedSolution
   (preserves_givens + satisfies_constraints).
* `stopping_sound_of_separation` — перенос РАЗДЕЛЕНИЯ: при
   посылке разделения «каждая конфигурация с `E ≤ τ` корректна»
  (∀ y', E(y') ≤ τ → givens preserved ∧ constraints satisfied) `EnergyStop`
   порождает `ValidityCertificate`. Посылка разделения делает
  ВСЮ работу — та же форма сертифицированного гейта, что у теорем о зазоре
  сертифицированного argmax (`Hagi.Cert.certified_selection_slack`): без
   посылки перенос пуст, а свидетель-фикстура ниже поставляет
  неудачу (НЕКОРРЕКТНАЯ доска с НУЛЕВОЙ энергией).

## Честные границы

* Без посылки разделения между двумя сертификатами нет никакой импликации:
   энергия ничего не говорит об ограничениях (свидетель: некорректная доска
  с нулевой энергией), а корректность ничего не говорит об энергии (свидетель: корректная
   доска со сколь угодно большим полем).
* Обе структуры имеют тип Type (носитель `y` — данные), поэтому перенос —
   это `def` (производитель сертификатов); содержание Prop — сама посылка
  разделения, проверяемая внешним верификатором для каждого экземпляра.
-/

namespace Hagi.Model.EnergyReasoning

open Hagi.Energy

section Stopping

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Сертификат энергетической остановки: конфигурация `y`, у которой
`pairwiseEnergy B K y` не выше порога `τ`. Это событие
ЭФФЕКТИВНОСТИ поиска — порог энергии есть эвристика, а не
утверждение корректности (см. `ValidityCertificate` насчёт сертификата
продукции). -/
structure EnergyStop (B : ι → α → ℝ) (K : ι → ι → α → α → ℝ) (τ : ℝ) where
  /-- Конфигурация, на которой произошла остановка. -/
  y : ι → α
  /-- Оценка энергии, вызвавшая остановку. -/
  energy_bound : pairwiseEnergy B K y ≤ τ

/-- Сертификат корректности: конфигурация `y`, которая (1) сохраняет каждое
заданное значение (`givens i = some a → y i = a` — клампы целы) и (2)
удовлетворяет каждому ограничению на ячейку `C i (y i)`. Это сертификат
ПРОДУКЦИИ (`CRAMAcceptedSolution` в `CRAM.lean`); он ничего
не говорит об энергии. -/
structure ValidityCertificate (givens : ι → Option α)
    (C : ι → α → Prop) where
  /-- Сертифицированная конфигурация. -/
  y : ι → α
  /-- Клампы сохранены: каждое заданное значение осталось нетронутым. -/
  preserves_givens : ∀ i a, givens i = some a → y i = a
  /-- Ограничения выполнены в каждой ячейке. -/
  satisfies_constraints : ∀ i, C i (y i)

/-- Сертифицированная остановка, корректность условия разделения:
если каждая конфигурация с энергией `≤ τ` корректна (посылка РАЗДЕЛЕНИЯ —
именно её внешний верификатор должен сертифицировать для экземпляра), то
`EnergyStop` с порогом `τ` ПОРОЖДАЕТ `ValidityCertificate`. Посылка
несёт всё содержание; без неё перенос пуст (свидетель ниже:
некорректная доска с нулевой энергией). -/
def stopping_sound_of_separation (B : ι → α → ℝ)
    (K : ι → ι → α → α → ℝ) (τ : ℝ) (givens : ι → Option α)
    (C : ι → α → Prop)
    (hsep : ∀ y' : ι → α, pairwiseEnergy B K y' ≤ τ →
      (∀ i a, givens i = some a → y' i = a) ∧ ∀ i, C i (y' i))
    (s : EnergyStop B K τ) : ValidityCertificate givens C where
  y := s.y
  preserves_givens := (hsep s.y s.energy_bound).1
  satisfies_constraints := (hsep s.y s.energy_bound).2

end Stopping

section Fixture
/-! ## Фикстура Fin 2 × Bool: два направления неудачи при смешении
сертификатов (энергия ↛ корректность, корректность ↛ энергия). -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype ι] [DecidableEq ι] in
private theorem zero_energy_zero_field (y : Fin 2 → Bool) :
    pairwiseEnergy (fun _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ)) y = 0 := by
  simp [pairwiseEnergy, pairwiseInteractionSum]

/-- Свидетель энергия ↛ корректность: при нулевых полях `B = K = 0` каждая доска имеет
энергию `0 ≤ τ = 0`, так что `y = const true` — это `EnergyStop`, но при
ограничении `C i a = (a = false)` она НЕКОРРЕКТНА: один порог энергии
не сертифицирует НИЧЕГО (посылку разделения должен поставить настоящий верификатор;
без неё `stopping_sound_of_separation` пуст). -/
example : ∃ (s : EnergyStop (fun (_ : Fin 2) (_ : Bool) => (0 : ℝ))
      (fun (_ : Fin 2) (_ : Fin 2) (_ : Bool) (_ : Bool) => (0 : ℝ)) (0 : ℝ)),
    ¬ (∀ i : Fin 2, s.y i = false) := by
  refine ⟨{ y := (fun _ => true),
             energy_bound := le_of_eq (zero_energy_zero_field (fun _ => true)) }, ?_⟩
  intro h
  have h0 := h 0
  simp at h0

end Fixture

end Hagi.Model.EnergyReasoning

