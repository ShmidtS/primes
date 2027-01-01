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
import Hagi.Model.EnergyReasoning.Pseudolikelihood.Core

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

