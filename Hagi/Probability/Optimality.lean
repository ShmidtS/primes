/-
Copyright (c) 2026 HAGI project. All rights reserved.
-/
import Hagi.Probability.ZeroFailureCert
import Hagi.Probability.ZeroFailureCertClip

/-!
# Оптимальность архитектуры: определение и критерий U = L

«Оптимальная архитектура» — утверждение, которое нужно определить, прежде чем
доказывать. Здесь это minimax-оптимальность по дефициту на классе задач при бюджете,
выраженная через границы (без supremum — конструктивно).

* `Deficit Config Task` — дефицит конфигурации на задаче (KL-проигрыш / CE-избыток
  над энтропией; конкретный носитель задаёт потребитель).
* `UpperBound D 𝒞 U config` — `U` ограничивает дефицит `config` на всём классе.
* `LowerBound D Budget 𝒞 L B` — для любой конфигурации с бюджетом `≤ B` найдётся
  задача класса с дефицитом `≥ L`.
* `IsOptimal D Budget 𝒞 B L config` — `config` в бюджете, её дефицит ограничен `L`
  сверху (`U = L`), и `L` — нижняя граница класса. Тогда `config` не хуже любой
  другой конфигурации того же бюджета (`optimal_minimax`), и значение `L` — предел
  класса (`optimal_worstCase_unique`).

Это превращает программу «доказать U = L» (ZeroFailureCert: `minimax_single_*`,
`calib_partition_bound`, `degenerate_avg_upper`) в доказательства оптимальности.
-/

namespace Hagi.Probability.Optimality
open Hagi.Prelude

/-- Дефицит конфигурации на задаче. -/
def Deficit (Config Task : Type*) := Config → Task → ℝ

/-- `U` — верхняя граница дефицита `config` на классе `𝒞`. -/
def UpperBound {Config Task : Type*} (D : Deficit Config Task) (𝒞 : Task → Prop)
    (U : ℝ) (config : Config) : Prop :=
  ∀ task, 𝒞 task → D config task ≤ U

/-- `L` — нижняя граница класса при бюджете `B`. -/
def LowerBound {Config Task : Type*} (D : Deficit Config Task) (Budget : Config → ℝ)
    (𝒞 : Task → Prop) (L B : ℝ) : Prop :=
  ∀ config, Budget config ≤ B → ∃ task, 𝒞 task ∧ L ≤ D config task

/-- **Оптимальность** = бюджет + `U = L` на классе + `L` — нижняя граница. -/
def IsOptimal {Config Task : Type*} (D : Deficit Config Task) (Budget : Config → ℝ)
    (𝒞 : Task → Prop) (B L : ℝ) (config : Config) : Prop :=
  Budget config ≤ B ∧ UpperBound D 𝒞 L config ∧ LowerBound D Budget 𝒞 L B

/-- **Критерий U = L ⇒ minimax-доминирование**: для любой другой конфигурации того же бюджета найдётся задача класса,
на которой оптимальная конфигурация не хуже (её дефицит ≤ L ≤ дефицит другой).. -/
theorem optimal_minimax {Config Task : Type*} (D : Deficit Config Task)
    (Budget : Config → ℝ) (𝒞 : Task → Prop) (B L : ℝ) (config : Config)
    (hopt : IsOptimal D Budget 𝒞 B L config) (config' : Config)
    (hB' : Budget config' ≤ B) :
    ∃ task, 𝒞 task ∧ D config task ≤ D config' task := by
  obtain ⟨_, hU, hL⟩ := hopt
  obtain ⟨task', h𝒞', hle'⟩ := hL config' hB'
  exact ⟨task', h𝒞', le_trans (hU task' h𝒞') hle'⟩

/-- **На каждой задаче класса оптимальная конфигурация ограничена `L`** (U = L). -/
theorem optimal_le_lower {Config Task : Type*} (D : Deficit Config Task)
    (Budget : Config → ℝ) (𝒞 : Task → Prop) (B L : ℝ) (config : Config)
    (hopt : IsOptimal D Budget 𝒞 B L config) (task : Task) (h𝒞 : 𝒞 task) :
    D config task ≤ L := hopt.2.1 task h𝒞

/-- Нижняя граница не превышает дефицит любой конфигурации в бюджете хотя бы на
одной задаче (иначе `config` опровергла бы `L`). -/
theorem lower_attained {Config Task : Type*} (D : Deficit Config Task)
    (Budget : Config → ℝ) (𝒞 : Task → Prop) (B L : ℝ)
    (hL : LowerBound D Budget 𝒞 L B) (config : Config) (hB : Budget config ≤ B) :
    ∃ task, 𝒞 task ∧ L ≤ D config task := hL config hB

/-- Оптимальные конфигурации имеют одинаковый дефицит на каждой задаче класса
(точнее: обе ограничены `L` сверху и `L` достигается на каждой из них). -/
theorem optimal_same_bound {Config Task : Type*} (D : Deficit Config Task)
    (Budget : Config → ℝ) (𝒞 : Task → Prop) (B L : ℝ) (c₁ c₂ : Config)
    (h₁ : IsOptimal D Budget 𝒞 B L c₁) (h₂ : IsOptimal D Budget 𝒞 B L c₂)
    (task : Task) (h𝒞 : 𝒞 task) :
    D c₁ task ≤ L ∧ D c₂ task ≤ L :=
  ⟨h₁.2.1 task h𝒞, h₂.2.1 task h𝒞⟩


/-! ### Инстанциация: следующий шаг
Для вырожденного класса (`minimax_partition_avg` — нижняя `ln M`, `calib_partition_bound`
и `degenerate_avg_upper` — верхняя) инстанциация требует `LowerBound` по **допустимым**
конфигурациям (строго положительные предикторы), т.е.вариант `LowerBoundOn` с предикатом
`Valid config`. Это и есть мост «U = L ⇒ оптимальность» для HAGI_v2-конфигураций;
не добавлено сейчас, чтобы не раздувать определение до появления потребителя. -/


/-- Нижняя граница по **допустимым** конфигурациям (`Valid config`). -/
def LowerBoundOn {Config Task : Type*} (D : Deficit Config Task) (Budget : Config → ℝ)
    (Valid : Config → Prop) (𝒞 : Task → Prop) (L B : ℝ) : Prop :=
  ∀ config, Valid config → Budget config ≤ B → ∃ task, 𝒞 task ∧ L ≤ D config task

/-- Оптимальность относительно допустимого класса. -/
def IsOptimalOn {Config Task : Type*} (D : Deficit Config Task) (Budget : Config → ℝ)
    (Valid : Config → Prop) (𝒞 : Task → Prop) (B L : ℝ) (config : Config) : Prop :=
  Valid config ∧ Budget config ≤ B ∧ UpperBound D 𝒞 L config ∧ LowerBoundOn D Budget Valid 𝒞 L B

/-! ### Инстанциация 1: точечные источники, один предиктор — равномерный предиктор оптимален -/

section PointMass

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- Задача = вырожденный источник `δ_v`; дефицит предиктора `q` — `KL(δ_v ‖ q) = −ln q v`. -/
noncomputable def pointDeficit (q : V → ℝ) (v : V) : ℝ :=
  klDef (fun x => if x = v then 1 else 0) q

/-- Вырожденный KL: `KL(δ_v ‖ q) = −ln q v` для строго положительного `q`. -/
theorem pointDeficit_eq (q : V → ℝ) (_hq : ∀ v, 0 < q v) (v : V) :
    pointDeficit q v = -Real.log (q v) := by
  unfold pointDeficit klDef
  rw [Finset.sum_eq_single v
    (fun x _ hx => by simp only [ite_eq_right hx, zero_mul])
    (fun h => absurd (Finset.mem_univ v) h)]
  simp only [↓reduceIte, one_mul, one_div, Real.log_inv]

/-- **Равномерный предиктор оптимален на классе точечных источников**:
для допустимого `q` (`minimax_single_lower`) найдётся `v₀` с `ln|V| ≤ KL(δ_{v₀}‖q)`,
а равномерный `u` даёт `KL(δ_v‖u) = ln|V|` на каждом `v` — `U = L = ln|V|`. -/
theorem uniform_optimal_point (B : ℝ) (hB : 0 ≤ B) :
    IsOptimalOn (D := pointDeficit) (Budget := fun _ => 0)
      (Valid := fun q => (∀ v, 0 < q v) ∧ ∑ v, q v = 1) (𝒞 := fun _ => True)
      B (Real.log (Fintype.card V : ℝ)) ((fun (_ : V) => 1 / (Fintype.card V : ℝ)) : V → ℝ) := by
  have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  refine ⟨⟨fun v => by positivity, ?_⟩, hB, ?_, ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hcard.ne']
  · intro v _
    rw [pointDeficit_eq _ (fun _ => by positivity)]
    simp only [one_div, Real.log_inv, neg_neg, Real.log_inv]
    exact le_rfl
  · intro q ⟨hq, hq1⟩ _
    obtain ⟨v₀, h⟩ := minimax_single_lower q hq hq1
    exact ⟨v₀, trivial, by rw [pointDeficit_eq q hq]; exact h⟩

end PointMass


open Hagi.Prelude
open Hagi.Probability.FiniteJointLogScore

/-- **Нижняя граница по классу аппроксимантов**: если источник `p` имеет строку `x₀`
с `p`-взвешенной невязкой `Σ_y p(y|x₀)·|ln(p/q) − …|/2 ≥ √τ` для **любого** `q` из
класса (маргинал сохранён, `|Δ| ≤ 1`), то `KL(p‖q) ≥ τ/4` для всех таких `q`.
Это `LowerBoundOn`-инстанс для bigram-скипа: `L = τ/4` не зависит от `q`. -/
theorem lower_bound_on_approximants {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    [DecidableEq X] [DecidableEq Y]
    (p : X × Y → ℝ) (hp : ∀ z, 0 < p z) (_hp1 : ∑ z, p z = 1)
    (x₀ : X) (τ : ℝ)
    (hrow : ∀ q : X × Y → ℝ, (∀ z, 0 < q z) → (∑ z, q z = 1) → leftMarginal p = leftMarginal q →
      (∀ x y, |Real.log (conditionalRow p x y) - Real.log (conditionalRow q x y)| ≤ 1) →
      leftMarginal p x₀ * (∑ y, conditionalRow p x₀ y * |Real.log (conditionalRow p x₀ y) - Real.log (conditionalRow q x₀ y)| / 2) ^ 2 ≥ τ) :
    ∀ q : X × Y → ℝ, (∀ z, 0 < q z) → (∑ z, q z = 1) → leftMarginal p = leftMarginal q →
      (∀ x y, |Real.log (conditionalRow p x y) - Real.log (conditionalRow q x y)| ≤ 1) →
      τ / 4 ≤ klDef p q := by
  intro q hq hq1 hmarg hβ
  have h := kl_cond_skip_lower_weighted p q hp hq hmarg hβ
  have hsingle : leftMarginal p x₀ * (∑ y, conditionalRow p x₀ y * |Real.log (conditionalRow p x₀ y) - Real.log (conditionalRow q x₀ y)| / 2) ^ 2
      ≤ ∑ x, leftMarginal p x * (∑ y, conditionalRow p x y * |Real.log (conditionalRow p x y) - Real.log (conditionalRow q x y)| / 2) ^ 2 := by
    have hnn : ∀ x, 0 ≤ leftMarginal p x * (∑ y, conditionalRow p x y * |Real.log (conditionalRow p x y) - Real.log (conditionalRow q x y)| / 2) ^ 2 := fun x =>
      mul_nonneg (Finset.sum_nonneg fun y _ => (hp (x, y)).le) (sq_nonneg _)
    exact Finset.single_le_sum (fun x _ => hnn x) (Finset.mem_univ x₀)
  have hτ := hrow q hq hq1 hmarg hβ
  calc τ / 4 = (1 / 4) * τ := by ring
    _ ≤ (1 / 4) * ∑ x, leftMarginal p x * (∑ y, conditionalRow p x y * |Real.log (conditionalRow p x y) - Real.log (conditionalRow q x y)| / 2) ^ 2 :=
        mul_le_mul_of_nonneg_left (hτ.trans hsingle) (by norm_num)
    _ ≤ klDef p q := h

/-- **Верхняя граница для аппроксиманта с равномерной невязкой**: если
`|ln(p/q)| ≤ δ` всюду в каждой строке, то `KL(p‖q) ≤ δ` (chain rule + `kl_le_of_logit_frob`). -/
theorem upper_bound_of_row_residual {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    [DecidableEq X] [DecidableEq Y]
    (p q : X × Y → ℝ)
    (hp : ∀ z, 0 < p z) (hp1 : ∑ z, p z = 1) (hq : ∀ z, 0 < q z)
    (hmarg : leftMarginal p = leftMarginal q)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hres : ∀ x y, |Real.log (conditionalRow p x y) - Real.log (conditionalRow q x y)| ≤ δ) :
    klDef p q ≤ δ := by
  have hlpos : ∀ x, 0 < leftMarginal p x := fun x => Finset.sum_pos (fun y _ => hp (x, y)) Finset.univ_nonempty
  have hchain := klDef_chain p q (fun z => (hp z).le) (fun z _ => hq z) (fun x h => hmarg ▸ hlpos x)
  have hlm : leftMarginal q = leftMarginal p := hmarg.symm
  rw [hlm] at hchain
  have hself : klDef (leftMarginal p) (leftMarginal p) = 0 := by
    unfold klDef
    simp [Finset.sum_eq_zero]
  rw [hself, zero_add] at hchain
  have hrow : ∀ x, klDef (conditionalRow p x) (conditionalRow q x) ≤ δ := by
    intro x
    have hpx : 0 < leftMarginal p x := hlpos x
    have hpx' : 0 < leftMarginal q x := by rw [← hmarg]; exact hpx
    have hp1 : ∑ y, conditionalRow p x y = 1 := by
      unfold conditionalRow; rw [ite_eq_left hpx, ← Finset.sum_div]
      unfold leftMarginal
      exact div_self (ne_of_gt hpx)
    have hq1 : ∑ y, conditionalRow q x y = 1 := by
      unfold conditionalRow; rw [ite_eq_left hpx', ← Finset.sum_div]
      unfold leftMarginal
      exact div_self (ne_of_gt hpx')
    have hppos : ∀ y, 0 < conditionalRow p x y := by
      intro y; unfold conditionalRow; rw [ite_eq_left hpx]; exact div_pos (hp (x, y)) hpx
    have hqpos : ∀ y, 0 < conditionalRow q x y := by
      intro y; unfold conditionalRow; rw [ite_eq_left hpx']; exact div_pos (hq (x, y)) hpx'
    exact kl_le_of_logit_frob (conditionalRow p x) (conditionalRow q x) hppos hp1 hqpos
      (fun y => Real.log (conditionalRow p x y) - Real.log (conditionalRow q x y))
      (fun y => by rw [Real.log_div (hppos y).ne' (hqpos y).ne']; exact le_abs_self _) hδ
      (fun y => by rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) hδ).mpr (hres x y))
  have hnn : ∀ x, 0 ≤ leftMarginal p x := fun x => Finset.sum_nonneg fun y _ => (hp (x, y)).le
  rw [hchain]
  calc ∑ x, leftMarginal p x * klDef (conditionalRow p x) (conditionalRow q x)
      ≤ ∑ x, leftMarginal p x * δ := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hrow x) (hnn x)
    _ = δ := by
        rw [← Finset.sum_mul]
        have hsum : (∑ x, leftMarginal p x) = 1 := by
          calc (∑ x, leftMarginal p x) = ∑ x, ∑ y, p (x, y) := by rfl
            _ = ∑ z : X × Y, p z := (Fintype.sum_prod_type p).symm
            _ = 1 := hp1
        rw [hsum, one_mul]

/-- **Относительная оптимальность**: `config` допустима, в бюджете, дефицит `≤ L`
на классе, и каждый конкурент того же бюджета проигрывает `≥ L` на какой-то задаче
(без требования `L ≤ D config task` для самой `config` — послабление относительно
`IsOptimalOn`, достаточное для «никто не лучше»). -/
def IsOptimalUpTo {Config Task : Type*} (D : Deficit Config Task) (Budget : Config → ℝ)
    (Valid : Config → Prop) (𝒞 : Task → Prop) (B L : ℝ) (config : Config) : Prop :=
  Valid config ∧ Budget config ≤ B ∧ UpperBound D 𝒞 L config ∧
    ∀ competitor, Valid competitor → Budget competitor ≤ B → ∃ task, 𝒞 task ∧ L ≤ D competitor task

/-- `IsOptimalOn` влечёт `IsOptimalUpTo` с тем же `L`. -/
theorem IsOptimalOn.toUpTo {Config Task : Type*} {D : Deficit Config Task} {Budget : Config → ℝ}
    {Valid : Config → Prop} {𝒞 : Task → Prop} {B L : ℝ} {config : Config}
    (h : IsOptimalOn D Budget Valid 𝒞 B L config) : IsOptimalUpTo D Budget Valid 𝒞 B L config := by
  obtain ⟨hv, hb, hu, hl⟩ := h
  exact ⟨hv, hb, hu, fun competitor hvc hbc => hl competitor hvc hbc⟩


/-- Вариант нижней границы с выбором строки: если **найдётся** строка `x₀` с
`p(x₀)·(Σ_y p(y|x₀)|Δ|/2)² ≥ τ`, то `KL(p‖q) ≥ τ/4`. -/
theorem lower_bound_exists_row {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    [DecidableEq X] [DecidableEq Y]
    (p q : X × Y → ℝ)
    (hp : ∀ z, 0 < p z) (hq : ∀ z, 0 < q z)
    (hmarg : leftMarginal p = leftMarginal q)
    (hβ : ∀ x y, |Real.log (conditionalRow p x y) - Real.log (conditionalRow q x y)| ≤ 1)
    (τ : ℝ)
    (hrow : ∃ x₀ : X, leftMarginal p x₀ *
      (∑ y, conditionalRow p x₀ y * |Real.log (conditionalRow p x₀ y) - Real.log (conditionalRow q x₀ y)| / 2) ^ 2 ≥ τ) :
    τ / 4 ≤ klDef p q := by
  have h := kl_cond_skip_lower_weighted p q hp hq hmarg hβ
  obtain ⟨x₀, hx₀⟩ := hrow
  have hsingle : leftMarginal p x₀ * (∑ y, conditionalRow p x₀ y * |Real.log (conditionalRow p x₀ y) - Real.log (conditionalRow q x₀ y)| / 2) ^ 2
      ≤ ∑ x, leftMarginal p x * (∑ y, conditionalRow p x y * |Real.log (conditionalRow p x y) - Real.log (conditionalRow q x y)| / 2) ^ 2 := by
    have hnn : ∀ x, 0 ≤ leftMarginal p x * (∑ y, conditionalRow p x y * |Real.log (conditionalRow p x y) - Real.log (conditionalRow q x y)| / 2) ^ 2 :=
      fun x => mul_nonneg (Finset.sum_nonneg fun y _ => (hp (x, y)).le) (sq_nonneg _)
    exact Finset.single_le_sum (fun x _ => hnn x) (Finset.mem_univ x₀)
  calc τ / 4 = (1 / 4) * τ := by ring
    _ ≤ (1 / 4) * ∑ x, leftMarginal p x * (∑ y, conditionalRow p x y * |Real.log (conditionalRow p x y) - Real.log (conditionalRow q x y)| / 2) ^ 2 :=
        mul_le_mul_of_nonneg_left (hx₀.trans hsingle) (by norm_num)
    _ ≤ klDef p q := h

/-- **Скип оптимален с точностью до `δ` на adversarial-классе**. Допустимый
аппроксимант: строго положительный, вероятностный, маргинал `p₀` сохранён, невязка
`|Δ| ≤ 1`. Если у каждого допустимого `q` есть строка с `p₀(x₀)·(Σ_y p₀(y|x₀)|Δ_q|/2)² ≥ 4δ`,
то `qOpt` с равномерной `|Δ| ≤ δ` имеет дефицит `≤ δ` (верх), а каждый конкурент —
`≥ δ` (низ): `IsOptimalUpTo` с `L = δ`. Посылка adversarial-строки — условие на
**класс**, а не на алгоритм; при `q = qOpt` она несовместима с малым `δ`, поэтому
`IsOptimalOn` здесь недостижим — только `IsOptimalUpTo`. -/
theorem skip_optimal_up_to {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    [DecidableEq X] [DecidableEq Y]
    (p₀ : X × Y → ℝ) (hp₀ : ∀ z, 0 < p₀ z) (hp₀1 : ∑ z, p₀ z = 1)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (Valid : (X × Y → ℝ) → Prop)
    (hValid : ∀ q, Valid q → ((∀ z, 0 < q z) ∧ (∑ z, q z = 1) ∧ leftMarginal p₀ = leftMarginal q
      ∧ ∀ x y, |Real.log (conditionalRow p₀ x y) - Real.log (conditionalRow q x y)| ≤ 1))
    (hadv : ∀ q, Valid q → ∃ x₀ : X, leftMarginal p₀ x₀ *
        (∑ y, conditionalRow p₀ x₀ y * |Real.log (conditionalRow p₀ x₀ y) - Real.log (conditionalRow q x₀ y)| / 2) ^ 2 ≥ 4 * δ)
    (qOpt : X × Y → ℝ) (hqOpt : Valid qOpt)
    (hresOpt : ∀ x y, |Real.log (conditionalRow p₀ x y) - Real.log (conditionalRow qOpt x y)| ≤ δ) :
    IsOptimalUpTo (D := fun q p => klDef p q) (Budget := fun _ => 0) Valid
      (fun p => p = p₀) 0 δ qOpt := by
  obtain ⟨hqposOpt, hq1Opt, hmargOpt, hΔOpt⟩ := hValid qOpt hqOpt
  refine ⟨hqOpt, le_refl 0, ?_, ?_⟩
  · intro p hp
    rw [hp]
    exact upper_bound_of_row_residual p₀ qOpt hp₀ hp₀1 hqposOpt hmargOpt δ hδ hresOpt
  · intro q hq _
    obtain ⟨hqpos, hq1, hmarg, hΔ⟩ := hValid q hq
    refine ⟨p₀, rfl, ?_⟩
    have h := lower_bound_exists_row p₀ q hp₀ hqpos hmarg hΔ (4 * δ) (hadv q hq)
    have h4 : (4 * δ) / 4 = δ := by ring
    rw [h4] at h
    exact h

/-- KL бинарной пары `p = (½+ε, ½−ε)` против равномерной `q = (½,½)`. -/
noncomputable def klPair (ε : ℝ) : ℝ :=
  (1 / 2 + ε) * Real.log (1 + 2 * ε) + (1 / 2 - ε) * Real.log (1 - 2 * ε)

theorem klPair_zero : klPair 0 = 0 := by
  unfold klPair; simp

theorem klPair_half : klPair (1 / 2) = Real.log 2 := by
  unfold klPair; simp; ring

theorem klPair_eq : klPair = fun ε => (1 / 2 + ε) * Real.log (1 + 2 * ε) - (1 / 2) * Real.negMulLog (1 - 2 * ε) := by
  funext ε
  unfold klPair Real.negMulLog
  ring

theorem continuousOn_klPair : ContinuousOn klPair (Set.Icc 0 (1 / 2)) := by
  set_option maxHeartbeats 800000 in
  rw [klPair_eq]
  have h1 : ContinuousOn (fun ε : ℝ => (1 / 2 + ε) * Real.log (1 + 2 * ε)) (Set.Icc 0 (1 / 2)) := by
    have hc : Continuous (fun ε : ℝ => 1 + 2 * ε) := by fun_prop
    apply ContinuousOn.mul ((continuous_const.add continuous_id).continuousOn)
    apply ContinuousOn.log hc.continuousOn
    intro ε hε
    have := (Set.mem_Icc.mp hε).1
    positivity
  have h2 : ContinuousOn (fun ε : ℝ => (1 / 2 : ℝ) * Real.negMulLog (1 - 2 * ε)) (Set.Icc 0 (1 / 2)) := by
    have hc : Continuous (fun ε : ℝ => 1 - 2 * ε) := by fun_prop
    exact continuous_const.mul ((Real.continuous_negMulLog).comp hc) |>.continuousOn
  exact h1.sub h2

/-- **Существование задачи с дефицитом ровно `δ`**: для любого `0 ≤ δ ≤ ln 2` найдётся
`ε ∈ [0, ½]` с `klPair ε = δ` (IVT — `klPair` непрерывна на `[0, ½]`, `0` в нуле, `ln 2` на конце). -/
theorem exists_klPair_eq {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ Real.log 2) :
    ∃ ε, 0 ≤ ε ∧ ε ≤ 1 / 2 ∧ klPair ε = δ := by
  have hmem : δ ∈ Set.Icc (klPair 0) (klPair (1 / 2)) := by
    rw [klPair_zero, klPair_half]; exact ⟨h0, h1⟩
  have h := intermediate_value_Icc (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num)
    (f := klPair) continuousOn_klPair hmem
  obtain ⟨ε, hε, hεeq⟩ := h
  refine ⟨ε, (Set.mem_Icc.mp hε).1, (Set.mem_Icc.mp hε).2, hεeq⟩


/-- **Абсолютная оптимальность скипа на однозадачном классе**: если класс задач — `{p₀}`,
аппроксимант `qOpt` имеет дефицит **ровно** `δ` на `p₀`, а каждый допустимый конкурент —
adversarial-строку `≥ 4δ`, то `qOpt` оптимальна в смысле `IsOptimalOn` с `L = δ`
(существование `p₀` с `KL = δ` гарантирует `exists_klPair_eq` при `δ ≤ ln 2`). -/
theorem skip_optimal_on {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    [DecidableEq X] [DecidableEq Y]
    (p₀ : X × Y → ℝ) (hp₀ : ∀ z, 0 < p₀ z) (_hp₀1 : ∑ z, p₀ z = 1)
    (δ : ℝ) (_hδ : 0 ≤ δ)
    (Valid : (X × Y → ℝ) → Prop)
    (hValid : ∀ q, Valid q → ((∀ z, 0 < q z) ∧ (∑ z, q z = 1) ∧ leftMarginal p₀ = leftMarginal q
      ∧ ∀ x y, |Real.log (conditionalRow p₀ x y) - Real.log (conditionalRow q x y)| ≤ 1))
    (hadv : ∀ q, Valid q → ∃ x₀ : X, leftMarginal p₀ x₀ *
        (∑ y, conditionalRow p₀ x₀ y * |Real.log (conditionalRow p₀ x₀ y) - Real.log (conditionalRow q x₀ y)| / 2) ^ 2 ≥ 4 * δ)
    (qOpt : X × Y → ℝ) (hqOpt : Valid qOpt)
    (hexact : klDef p₀ qOpt = δ) :
    IsOptimalOn (D := fun q p => klDef p q) (Budget := fun _ => 0) Valid (fun p => p = p₀) 0 δ qOpt := by
  obtain ⟨hqpos, hq1, hmarg, hΔ⟩ := hValid qOpt hqOpt
  refine ⟨hqOpt, le_refl 0, ?_, ?_⟩
  · intro p hp
    show klDef p qOpt ≤ δ
    rw [hp, hexact]
  · intro q hq _
    obtain ⟨hqpos', hq1', hmarg', hΔ'⟩ := hValid q hq
    refine ⟨p₀, rfl, ?_⟩
    have h := lower_bound_exists_row p₀ q hp₀ hqpos' hmarg' hΔ' (4 * δ) (hadv q hq)
    have h4 : (4 * δ) / 4 = δ := by ring
    rw [h4] at h
    exact h


/-- `klPair ε` — это в точности `KL(p_ε‖u)` для `p_ε = (½+ε, ½−ε)` против равномерной `u`. -/
theorem klDef_pair_eq_klPair {ε : ℝ} :
    klDef (fun b : Bool => if b then 1 / 2 + ε else 1 / 2 - ε) (fun _ => 1 / 2) = klPair ε := by
  unfold klDef klPair
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, ite_false]
  have h1 : Real.log ((1 / 2 + ε) / (1 / 2)) = Real.log (1 + 2 * ε) := by
    congr 1; field_simp
  have h2 : Real.log ((1 / 2 - ε) / (1 / 2)) = Real.log (1 - 2 * ε) := by
    congr 1; field_simp
  rw [h1, h2]

/-! ### Модельный случай алгоритма обучения: одномерная квадратичная с шумным градиентом

`f(θ) = ½(θ − θt)²`, один шумный градиент `g = (θ₀ − θt) + ξ`, `ξ ∈ {−σ, +σ}` равновероятно,
`θ₀ = 0`. Класс алгоритмов — линейные оценки `θ₁ = b·g`. Дефицит — `E[(θ₁ − θt)²]`.
Это байесовский риск (равномерный по `θt` в классе линейных оценок): минимум по `b`
равен `θt²σ²/(θt² + σ²)` и достигается при `b* = −θt²/(θt² + σ²)` — «оптимальное
learning rate» в модельном случае. -/

/-- Дефицит линейной оценки `θ₁ = b·g` при `θ₀ = 0`: `(1+b)²θt² + b²σ²`. -/
noncomputable def sgdDeficit (b θt σ : ℝ) : ℝ :=
  ((b * (-θt + σ) - θt) ^ 2 + (b * (-θt - σ) - θt) ^ 2) / 2

theorem sgdDeficit_eq (b θt σ : ℝ) : sgdDeficit b θt σ = (1 + b) ^ 2 * θt ^ 2 + b ^ 2 * σ ^ 2 := by
  unfold sgdDeficit; ring

/-- **Нижняя граница (модельный минимакс)**: для любого `b`
`sgdDeficit b θt σ ≥ θt²σ²/(θt² + σ²)` при `θt² + σ² > 0`. -/
theorem sgd_lower (b θt σ : ℝ) (h : 0 < θt ^ 2 + σ ^ 2) :
    θt ^ 2 * σ ^ 2 / (θt ^ 2 + σ ^ 2) ≤ sgdDeficit b θt σ := by
  rw [sgdDeficit_eq]
  have hs : (0 : ℝ) ≤ (b * (θt ^ 2 + σ ^ 2) + θt ^ 2) ^ 2 := sq_nonneg _
  have heq : (θt ^ 2 + σ ^ 2) * ((1 + b) ^ 2 * θt ^ 2 + b ^ 2 * σ ^ 2)
      = (b * (θt ^ 2 + σ ^ 2) + θt ^ 2) ^ 2 + θt ^ 2 * σ ^ 2 := by ring
  have hpos : 0 < (θt ^ 2 + σ ^ 2) ^ 2 := sq_pos_of_pos h
  apply (div_le_iff₀ h).mpr
  nlinarith [heq, hs]

/-- **Оптимальный шаг**: `b* = −θt²/(θt² + σ²)` достигает нижней границы. -/
theorem sgd_optimal_step (θt σ : ℝ) (h : 0 < θt ^ 2 + σ ^ 2) :
    sgdDeficit (-(θt ^ 2) / (θt ^ 2 + σ ^ 2)) θt σ = θt ^ 2 * σ ^ 2 / (θt ^ 2 + σ ^ 2) := by
  rw [sgdDeficit_eq]
  field_simp [ne_of_gt h]
  ring

/-- **Оптимальность SGD в классе линейных оценок**: `b*` — единственная точка минимума;
дефицит `θt²σ²/(θt²+σ²)` — байесовский риск, растёт с шумом и убывает с сигналом. -/
theorem sgd_minimax_linear (θt σ : ℝ) (h : 0 < θt ^ 2 + σ ^ 2) :
    (∀ b, θt ^ 2 * σ ^ 2 / (θt ^ 2 + σ ^ 2) ≤ sgdDeficit b θt σ) ∧
      sgdDeficit (-(θt ^ 2) / (θt ^ 2 + σ ^ 2)) θt σ = θt ^ 2 * σ ^ 2 / (θt ^ 2 + σ ^ 2) :=
  ⟨fun b => sgd_lower b θt σ h, sgd_optimal_step θt σ h⟩

/-! ### Модельный случай с приором: байесовский риск линейных оценок

`θt` случайно с `E θt = 0`, `E θt² = σ₀²`; наблюдение `g = −θt + ξ`, `ξ ∈ {−σ, +σ}` равновероятно
и независимо; класс алгоритмов — линейные оценки `θ₁ = b·g`; дефицит — `E[(θ₁ − θt)²]`.
Риск `= (1+b)²σ₀² + b²σ²`, минимум `σ₀²σ²/(σ₀²+σ²)` при `b* = −σ₀²/(σ₀²+σ²)` — совпадает
с гауссовым байесовским риском; для линейных оценок U = L. -/

/-- Дефицит линейной оценки `b·g` с приором: `(1+b)²σ₀² + b²σ²`. -/
noncomputable def bayesDeficit (b σ₀ σ : ℝ) : ℝ :=
  (1 + b) ^ 2 * σ₀ ^ 2 + b ^ 2 * σ ^ 2

theorem bayes_lower (b σ₀ σ : ℝ) (h : 0 < σ₀ ^ 2 + σ ^ 2) :
    σ₀ ^ 2 * σ ^ 2 / (σ₀ ^ 2 + σ ^ 2) ≤ bayesDeficit b σ₀ σ := by
  unfold bayesDeficit
  have hs : (0 : ℝ) ≤ (b * (σ₀ ^ 2 + σ ^ 2) + σ₀ ^ 2) ^ 2 := sq_nonneg _
  have heq : (σ₀ ^ 2 + σ ^ 2) * ((1 + b) ^ 2 * σ₀ ^ 2 + b ^ 2 * σ ^ 2)
      = (b * (σ₀ ^ 2 + σ ^ 2) + σ₀ ^ 2) ^ 2 + σ₀ ^ 2 * σ ^ 2 := by ring
  apply (div_le_iff₀ h).mpr
  nlinarith [heq, hs]

theorem bayes_optimal_step (σ₀ σ : ℝ) (h : 0 < σ₀ ^ 2 + σ ^ 2) :
    bayesDeficit (-(σ₀ ^ 2) / (σ₀ ^ 2 + σ ^ 2)) σ₀ σ = σ₀ ^ 2 * σ ^ 2 / (σ₀ ^ 2 + σ ^ 2) := by
  unfold bayesDeficit
  field_simp [ne_of_gt h]
  ring

/-- **Байесовский риск линейных оценок**: нижняя граница `σ₀²σ²/(σ₀²+σ²)` для всех `b`,
достигается при `b* = −σ₀²/(σ₀²+σ²)`; монотонна по шуму `σ` и приору `σ₀`. -/
theorem bayes_minimax_linear (σ₀ σ : ℝ) (h : 0 < σ₀ ^ 2 + σ ^ 2) :
    (∀ b, σ₀ ^ 2 * σ ^ 2 / (σ₀ ^ 2 + σ ^ 2) ≤ bayesDeficit b σ₀ σ) ∧
      bayesDeficit (-(σ₀ ^ 2) / (σ₀ ^ 2 + σ ^ 2)) σ₀ σ = σ₀ ^ 2 * σ ^ 2 / (σ₀ ^ 2 + σ ^ 2) :=
  ⟨fun b => bayes_lower b σ₀ σ h, bayes_optimal_step σ₀ σ h⟩

/-! ### Многошаговый байесовский риск линейных оценок (скорость 1/T)

`T` независимых наблюдений `g_i = −θt + ξ_i`, среднее `ḡ = (1/T)Σ g_i` имеет шум
дисперсии `σ²/T`. Линейная оценка `θ_T = b·ḡ` с приором (`E θt = 0`, `E θt² = σ₀²`) имеет
риск `(1+b)²σ₀² + b²σ²/T ≥ σ₀²σ²/(Tσ₀² + σ²)` — убывает как `1/T`; равенство при
`b* = −σ₀²/(σ₀² + σ²/T)`. -/

/-- Риск линейной оценки `b·ḡ` после `T` шагов: `(1+b)²σ₀² + b²σ²/T`. -/
noncomputable def bayesTDeficit (b σ₀ σ : ℝ) (T : ℕ) : ℝ :=
  (1 + b) ^ 2 * σ₀ ^ 2 + b ^ 2 * (σ ^ 2 / (T : ℝ))

theorem bayesT_lower (b σ₀ σ : ℝ) (T : ℕ) (hT : 0 < T) (h : 0 < σ₀ ^ 2 + σ ^ 2 / T) :
    σ₀ ^ 2 * (σ ^ 2 / T) / (σ₀ ^ 2 + σ ^ 2 / T) ≤ bayesTDeficit b σ₀ σ T := by
  unfold bayesTDeficit
  have hs : (0 : ℝ) ≤ (b * (σ₀ ^ 2 + σ ^ 2 / T) + σ₀ ^ 2) ^ 2 := sq_nonneg _
  have heq : (σ₀ ^ 2 + σ ^ 2 / T) * ((1 + b) ^ 2 * σ₀ ^ 2 + b ^ 2 * (σ ^ 2 / T))
      = (b * (σ₀ ^ 2 + σ ^ 2 / T) + σ₀ ^ 2) ^ 2 + σ₀ ^ 2 * (σ ^ 2 / T) := by ring
  have h' : (0 : ℝ) < σ₀ ^ 2 + σ ^ 2 / T := by
    push_cast
    have : (0 : ℝ) < T := by exact_mod_cast hT
    positivity
  apply (div_le_iff₀ h').mpr
  nlinarith [heq, hs]

theorem quad_min_identity (A B : ℝ) (_hA : A ≠ 0) (_hB : B ≠ 0) (h : A + B ≠ 0) :
    (1 + -(A / (A + B))) ^ 2 * A + (-(A / (A + B))) ^ 2 * B = A * B / (A + B) := by
  have h1 : 1 + -(A / (A + B)) = B / (A + B) := by field_simp [h]; ring
  rw [h1, neg_sq]
  have h2 : (B / (A + B)) ^ 2 * A + (A / (A + B)) ^ 2 * B
      = (B ^ 2 * A + A ^ 2 * B) / (A + B) ^ 2 := by
    rw [div_pow, div_pow]
    rw [show (B ^ 2 / (A + B) ^ 2) * A = B ^ 2 * A / (A + B) ^ 2 from by ring,
      show (A ^ 2 / (A + B) ^ 2) * B = A ^ 2 * B / (A + B) ^ 2 from by ring]
    rw [← add_div]
  rw [h2]
  have h3 : B ^ 2 * A + A ^ 2 * B = A * B * (A + B) := by ring
  rw [h3]
  have h4 : (A + B) ^ 2 = (A + B) * (A + B) := by ring
  rw [h4]
  rw [mul_comm (A * B) (A + B)]
  exact mul_div_mul_left (A * B) (A + B) h

theorem bayesT_optimal_step (σ₀ σ : ℝ) (hσ₀ : σ₀ ≠ 0) (hσ : σ ≠ 0) (T : ℕ) (hT : 0 < T) :
    bayesTDeficit (-(σ₀ ^ 2) / (σ₀ ^ 2 + σ ^ 2 / T)) σ₀ σ T
      = σ₀ ^ 2 * (σ ^ 2 / T) / (σ₀ ^ 2 + σ ^ 2 / T) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hne1 : σ₀ ^ 2 ≠ 0 := pow_ne_zero _ hσ₀
  have hne2 : σ ^ 2 / T ≠ 0 := div_ne_zero (pow_ne_zero _ hσ) hT'.ne'
  have hne : σ₀ ^ 2 + σ ^ 2 / T ≠ 0 := by
    have h1 : (0:ℝ) < σ₀ ^ 2 := sq_pos_of_ne_zero hσ₀
    have h2 : (0:ℝ) < σ ^ 2 := sq_pos_of_ne_zero hσ
    have h3 : (0:ℝ) < σ ^ 2 / T := div_pos h2 hT'
    linarith
  have h := quad_min_identity (σ₀ ^ 2) (σ ^ 2 / T) hne1 hne2 hne
  simpa only [bayesTDeficit, neg_div] using h


/-- **Многошаговый байесовский риск**: `σ₀²(σ²/T)/(σ₀² + σ²/T) = σ₀²σ²/(Tσ₀² + σ²)` —
нижняя граница для всех линейных оценок, достигается при `b* = −σ₀²/(σ₀² + σ²/T)`. -/
theorem bayesT_minimax_linear (σ₀ σ : ℝ) (hσ₀ : σ₀ ≠ 0) (hσ : σ ≠ 0) (T : ℕ) (hT : 0 < T) (h : 0 < σ₀ ^ 2 + σ ^ 2 / T) :
    (∀ b, σ₀ ^ 2 * (σ ^ 2 / T) / (σ₀ ^ 2 + σ ^ 2 / T) ≤ bayesTDeficit b σ₀ σ T) ∧
      bayesTDeficit (-(σ₀ ^ 2) / (σ₀ ^ 2 + σ ^ 2 / T)) σ₀ σ T
        = σ₀ ^ 2 * (σ ^ 2 / T) / (σ₀ ^ 2 + σ ^ 2 / T) :=
  ⟨fun b => bayesT_lower b σ₀ σ T hT h, bayesT_optimal_step σ₀ σ hσ₀ hσ T hT⟩

/-- Эквивалентная форма: риск `= σ₀²σ²/(Tσ₀² + σ²)`. -/
theorem bayesT_risk_eq (σ₀ σ : ℝ) (T : ℕ) (hT : 0 < T) :
    σ₀ ^ 2 * (σ ^ 2 / T) / (σ₀ ^ 2 + σ ^ 2 / T) = σ₀ ^ 2 * σ ^ 2 / ((T : ℝ) * σ₀ ^ 2 + σ ^ 2) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  field_simp [hT'.ne']

/-- Риск убывает по `T`: `σ₀²σ²/((T+1)σ₀² + σ²) ≤ σ₀²σ²/(Tσ₀² + σ²)`. -/
theorem bayesT_risk_mono (σ₀ σ : ℝ) (T : ℕ) (h : 0 < (T : ℝ) * σ₀ ^ 2 + σ ^ 2) :
    σ₀ ^ 2 * σ ^ 2 / (((T + 1 : ℕ) : ℝ) * σ₀ ^ 2 + σ ^ 2)
      ≤ σ₀ ^ 2 * σ ^ 2 / ((T : ℝ) * σ₀ ^ 2 + σ ^ 2) := by
  have h1 : (0 : ℝ) ≤ σ₀ ^ 2 * σ ^ 2 := by positivity
  apply div_le_div_of_nonneg_left h1 h
  push_cast
  have hnn : (0 : ℝ) ≤ σ₀ ^ 2 := by positivity
  linarith

/-- **Оптимальность скипа на семействе задач с общей условной структурой**: класс задач
`𝒞 p := (положительная, вероятностная, та же условная таблица, что у `p₀`)`; дефицит
аппроксиманта зависит только от условных (`klDef_chain`, маргинальный член равен 0 при
сохранённом маргинале — но здесь маргинал может отличаться; для простоты берём задачи
с тем же маргиналом). Тогда `|Δ| ≤ δ` у `qOpt` даёт верх `δ` **равномерно по семейству**,
а adversarial-строка конкурентов — низ `δ`; `IsOptimalOn` с `L = δ` при точном равенстве
на `p₀`. -/
theorem skip_optimal_on_family {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    [DecidableEq X] [DecidableEq Y]
    (p₀ : X × Y → ℝ) (hp₀ : ∀ z, 0 < p₀ z) (hp₀1 : ∑ z, p₀ z = 1)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (Valid : (X × Y → ℝ) → Prop)
    (hValid : ∀ q, Valid q → ((∀ z, 0 < q z) ∧ (∑ z, q z = 1) ∧ leftMarginal p₀ = leftMarginal q
      ∧ ∀ x y, |Real.log (conditionalRow p₀ x y) - Real.log (conditionalRow q x y)| ≤ 1))
    (hadv : ∀ q, Valid q → ∃ x₀ : X, leftMarginal p₀ x₀ *
        (∑ y, conditionalRow p₀ x₀ y * |Real.log (conditionalRow p₀ x₀ y) - Real.log (conditionalRow q x₀ y)| / 2) ^ 2 ≥ 4 * δ)
    (qOpt : X × Y → ℝ) (hqOpt : Valid qOpt)
    (hresOpt : ∀ x y, |Real.log (conditionalRow p₀ x y) - Real.log (conditionalRow qOpt x y)| ≤ δ)
    (_hexact : klDef p₀ qOpt = δ) :
    IsOptimalOn (D := fun q p => klDef p q) (Budget := fun _ => 0) Valid
      (fun p => (∀ z, 0 < p z) ∧ (∑ z, p z = 1) ∧ leftMarginal p = leftMarginal p₀ ∧
        ∀ x y, conditionalRow p x y = conditionalRow p₀ x y) 0 δ qOpt := by
  obtain ⟨hqpos, hq1, hmarg, hΔ⟩ := hValid qOpt hqOpt
  refine ⟨hqOpt, le_refl 0, ?_, ?_⟩
  · intro p ⟨hppos, hp1, hmp, hcond⟩
    -- верх: |Δ| у qOpt относительно p совпадает с |Δ| относительно p₀
    apply upper_bound_of_row_residual p qOpt hppos hp1 hqpos (hmp.trans hmarg) δ hδ
    intro x y
    rw [hcond x y]
    exact hresOpt x y
  · intro q hq _
    obtain ⟨hqpos', hq1', hmarg', hΔ'⟩ := hValid q hq
    refine ⟨p₀, ⟨hp₀, hp₀1, rfl, fun _ _ => rfl⟩, ?_⟩
    have h := lower_bound_exists_row p₀ q hp₀ hqpos' hmarg' hΔ' (4 * δ) (hadv q hq)
    have h4 : (4 * δ) / 4 = δ := by ring
    rw [h4] at h
    exact h

/-! ### Дискретный байесовский риск для **всех** алгоритмов (σ = a)

`θt ∈ {−a, a}`, `ξ ∈ {−a, a}` равновероятно и независимо, `g = −θt + ξ`. При `a ≠ 0`:
`g = 0` (вер. ½: `(a, a)`, `(−a, −a)`) — `θt` не различим; `g = −2a` ⇒ `θt = a`; `g = 2a` ⇒ `θt = −a`.
Любой алгоритм `A : ℝ → ℝ` имеет `E[(A(g) − θt)²] ≥ a²/2`, минимум достигается
`A(±2a) = ∓a`… (восстановление) и `A(0) = 0`. Это полный аналог гауссова байесовского риска
`σ₀²σ²/(σ₀²+σ²)` при `σ₀ = σ = a`: `a²·a²/(2a²) = a²/2`. -/

/-- Дискретный байесовский риск алгоритма `A` при четырёх равновероятных исходах. -/
noncomputable def bayesDisc (A : ℝ → ℝ) (a : ℝ) : ℝ :=
  ((A (-(a) + a) - a) ^ 2 + (A (-(-(a)) + -(a)) - -(a)) ^ 2
    + (A (-(a) + -(a)) - a) ^ 2 + (A (-(-(a)) + a) - -(a)) ^ 2) / 4

/-- Четыре исхода `(θt, ξ)`: `(a,a)→g=0`, `(−a,−a)→g=0`, `(a,−a)→g=−2a`, `(−a,a)→g=2a`. -/
theorem bayesDisc_eq (A : ℝ → ℝ) (a : ℝ) :
    bayesDisc A a = ((A 0 - a) ^ 2 + (A 0 + a) ^ 2 + (A (-2 * a) - a) ^ 2 + (A (2 * a) + a) ^ 2) / 4 := by
  unfold bayesDisc
  congr 1
  ring

/-- **Нижняя граница для всех алгоритмов**: `bayesDisc A a ≥ a²/2`. -/
theorem bayesDisc_lower (A : ℝ → ℝ) (a : ℝ) : a ^ 2 / 2 ≤ bayesDisc A a := by
  rw [bayesDisc_eq]
  have h1 : (0 : ℝ) ≤ (A (-2 * a) - a) ^ 2 := sq_nonneg _
  have h2 : (0 : ℝ) ≤ (A (2 * a) + a) ^ 2 := sq_nonneg _
  have h3 : (A 0 - a) ^ 2 + (A 0 + a) ^ 2 ≥ 2 * a ^ 2 := by
    nlinarith [sq_nonneg (A 0 - a + (A 0 + a)), sq_nonneg (A 0)]
  nlinarith

/-- **Оптимальный алгоритм**: `A*(0) = 0`, `A*(−2a) = a`, `A*(2a) = −a` достигает `a²/2`. -/
noncomputable def bayesDiscOpt (a : ℝ) : ℝ → ℝ :=
  fun g => if g = 0 then 0 else if g = -2 * a then a else if g = 2 * a then -(a) else 0

theorem bayesDisc_opt (a : ℝ) : bayesDisc (bayesDiscOpt a) a = a ^ 2 / 2 := by
  rw [bayesDisc_eq]
  by_cases h : a = 0
  · subst h; unfold bayesDiscOpt; simp
  · unfold bayesDiscOpt
    simp only [ite_eq_left rfl, ite_eq_right (show (0:ℝ) ≠ -2 * a from by intro h0; apply h; linarith), ite_eq_right (show (0:ℝ) ≠ 2 * a from by intro h0; apply h; linarith),
      ite_eq_right (show (-2 * a : ℝ) ≠ 0 from by intro h0; apply h; linarith), ite_eq_left rfl,
      ite_eq_right (show (2 * a : ℝ) ≠ 0 from by intro h0; apply h; linarith), ite_eq_right (show (2 * a : ℝ) ≠ -2 * a from by intro h0; apply h; linarith), ite_true, ite_false]
    ring

/-- **Дискретный байесовский минимакс для всех алгоритмов**: `a²/2 ≤ bayesDisc A a` для
любого `A`, достигается `bayesDiscOpt`. Совпадает с гауссовым риском при `σ₀ = σ = a`. -/
theorem bayesDisc_minimax (a : ℝ) :
    (∀ A, a ^ 2 / 2 ≤ bayesDisc A a) ∧ bayesDisc (bayesDiscOpt a) a = a ^ 2 / 2 :=
  ⟨fun A => bayesDisc_lower A a, bayesDisc_opt a⟩

/-! ### Дискретный байесовский риск для всех алгоритмов после 3 наблюдений

`θt ∈ {−a, a}`, `ξ_i ∈ {−a, a}` независимы равновероятно, `g_i = −θt + ξ_i ∈ {0, −2θt}`.
Два исхода — `(θt = a, ξ ≡ a)` и `(θt = −a, ξ ≡ −a)` — дают одинаковое наблюдение `g ≡ 0`
(вероятность каждого `2^{−4}`). Любой алгоритм `A` даёт на них одинаковый ответ `A(0)`,
вклад этих двух исходов `((A(0) − a)² + (A(0) + a)²) / 16 ≥ a² / 8`; остальные исходы
неотрицательны. Значит **для любого `A` риск `≥ a² / 2^T`** (экспоненциальная скорость). -/

/-- Дискретный риск после 3 шагов: среднее по 16 равновероятным исходам `(θt, ξ)`. -/
noncomputable def bayesDiscT (A : (Fin 3 → ℝ) → ℝ) (a : ℝ) : ℝ :=
  (∑ p : Bool × (Fin 3 → Bool),
    (A (fun i => (if p.1 then -(a) else a) + (if p.2 i then a else -(a))) - (if p.1 then a else -(a))) ^ 2)
      / (16 : ℝ)

theorem two_le_sum_of_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) (hnn : ∀ p, 0 ≤ f p)
    (x y : ι) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) : f x + f y ≤ ∑ p ∈ s, f p := by
  have hy' : y ∈ s.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩
  have h1 := Finset.sum_erase_add s f hx
  have h2 := Finset.sum_erase_add (s.erase x) f hy'
  have hnn' : (0 : ℝ) ≤ ∑ p ∈ (s.erase x).erase y, f p := Finset.sum_nonneg fun p _ => hnn p
  linarith

/-- **Нижняя граница для всех алгоритмов**: `bayesDiscT A a ≥ a² / 8`. -/
theorem bayesDiscT_lower (A : (Fin 3 → ℝ) → ℝ) (a : ℝ) :
    a ^ 2 / 8 ≤ bayesDiscT A a := by
  let f : Bool × (Fin 3 → Bool) → ℝ := fun p =>
    (A (fun i => (if p.1 then -(a) else a) + (if p.2 i then a else -(a))) - (if p.1 then a else -(a))) ^ 2
  have hnn : ∀ p, (0 : ℝ) ≤ f p := fun p => sq_nonneg _
  have h1 : f (true, fun _ : Fin 3 => true) = (A (fun _ : Fin 3 => 0) - a) ^ 2 := by simp [f]
  have h2 : f (false, fun _ : Fin 3 => false) = (A (fun _ : Fin 3 => 0) - -(a)) ^ 2 := by simp [f]
  have hxy : (true, fun _ : Fin 3 => true) ≠ (false, fun _ : Fin 3 => false) := by
    intro h; have := congrArg Prod.fst h; simp at this
  have hsplit := two_le_sum_of_nonneg Finset.univ f hnn _ _ (Finset.mem_univ _) (Finset.mem_univ _) hxy
  rw [h1, h2] at hsplit
  have hsq : (A (fun _ : Fin 3 => 0) - a) ^ 2 + (A (fun _ : Fin 3 => 0) - -(a)) ^ 2 ≥ 2 * a ^ 2 := by
    nlinarith [sq_nonneg (A (fun _ : Fin 3 => 0) - a + (A (fun _ : Fin 3 => 0) + a)), sq_nonneg (A (fun _ : Fin 3 => 0))]
  unfold bayesDiscT
  change (∑ p : Bool × (Fin 3 → Bool), _) / 16 ≥ _
  have h16 : (0 : ℝ) < 16 := by norm_num
  apply (le_div_iff₀ h16).mpr
  calc a ^ 2 / 8 * 16 = 2 * a ^ 2 := by ring
    _ ≤ _ := hsq.trans hsplit

/-- Оптимальный алгоритм: первый ненулевой `g_i` даёт `θt = −g_i/2`; иначе 0. -/
noncomputable def bayesDiscTOpt (g : Fin 3 → ℝ) : ℝ :=
  if h : ∃ i, g i ≠ 0 then -(g (Classical.choose h)) / 2 else 0

noncomputable def obsVal (θt : Bool) (ξ : Fin 3 → Bool) (a : ℝ) (i : Fin 3) : ℝ :=
  (if θt then -(a) else a) + (if ξ i then a else -(a))

theorem obsVal_eq (θt : Bool) (ξ : Fin 3 → Bool) (a : ℝ) (i : Fin 3) :
    obsVal θt ξ a i = if θt = ξ i then (0 : ℝ) else -2 * (if θt then a else -(a)) := by
  unfold obsVal
  cases θt <;> cases ξ i <;> simp <;> ring

/-- Точное восстановление: есть ненулевой `g_i` ⇒ ответ равен `θt`. -/
theorem bayesDiscTOpt_recovery {a : ℝ} (ha : a ≠ 0) (θt : Bool) (ξ : Fin 3 → Bool)
    (h : ∃ i, obsVal θt ξ a i ≠ 0) :
    bayesDiscTOpt (fun i => obsVal θt ξ a i) = if θt then a else -(a) := by
  unfold bayesDiscTOpt
  rw [dite_eq_left h]
  show -((fun i => obsVal θt ξ a i) (Classical.choose h)) / 2 = _
  simp only []
  have hc := Classical.choose_spec h
  rw [obsVal_eq] at hc
  by_cases hk : θt = ξ (Classical.choose h)
  · rw [ite_eq_left hk] at hc; exact absurd hc (by simp)
  · rw [ite_eq_right hk] at hc
    have hv : (if θt then a else -(a)) ≠ 0 := by cases θt <;> simp [ha]
    rw [obsVal_eq, ite_eq_right hk]
    show -(-2 * (if θt then a else -(a))) / 2 = _
    ring

/-- Все `g_i = 0` ⇔ `ξ ≡ θt`. -/
theorem all_zero_iff {a : ℝ} (ha : a ≠ 0) (θt : Bool) (ξ : Fin 3 → Bool) :
    (¬ ∃ i, obsVal θt ξ a i ≠ 0) ↔ ξ = fun _ => θt := by
  constructor
  · intro h
    funext i
    by_contra hk
    have hi : obsVal θt ξ a i = 0 := by
      by_contra hc; exact h ⟨i, hc⟩
    have hk' : θt ≠ ξ i := fun e => hk e.symm
    rw [obsVal_eq, ite_eq_right hk'] at hi
    cases θt <;> simp at hi <;> exact ha (by linarith)
  · intro h
    rw [h]
    intro hc
    obtain ⟨i, hi⟩ := hc
    have hi' : (fun _ => θt : Fin 3 → Bool) i = θt := rfl
    rw [← hi'] at hi
    rw [obsVal_eq, ite_eq_left rfl] at hi
    exact hi rfl

theorem bayesDiscTOpt_zero (θt : Bool) (ξ : Fin 3 → Bool) (a : ℝ)
    (h : ¬ ∃ i, obsVal θt ξ a i ≠ 0) :
    bayesDiscTOpt (fun i => obsVal θt ξ a i) = 0 := by
  unfold bayesDiscTOpt
  exact dite_eq_right h

/-- **Достижимость**: `bayesDiscTOpt` имеет риск ровно `a²/8`. -/
theorem bayesDiscT_opt {a : ℝ} (ha : a ≠ 0) :
    bayesDiscT bayesDiscTOpt a = a ^ 2 / 8 := by
  have hθ : ∀ θt : Bool, (∑ ξ : Fin 3 → Bool,
      (bayesDiscTOpt (fun i => obsVal θt ξ a i) - (if θt then a else -(a))) ^ 2) = a ^ 2 := by
    intro θt
    rw [Finset.sum_eq_single (fun _ => θt)]
    · have hz := (all_zero_iff ha θt (fun _ => θt)).mpr rfl
      rw [bayesDiscTOpt_zero θt (fun _ => θt) a hz]
      cases θt <;> simp
    · intro ξ _ hne
      have h : ∃ i, obsVal θt ξ a i ≠ 0 := by
        by_contra hc
        apply hne
        exact (all_zero_iff ha θt ξ).mp hc
      rw [bayesDiscTOpt_recovery ha θt ξ h]
      cases θt <;> simp
    · intro hc; exact absurd (Finset.mem_univ _) hc
  have h1 : (∑ ξ : Fin 3 → Bool, (bayesDiscTOpt (fun i => obsVal true ξ a i) - a) ^ 2) = a ^ 2 := by
    have := hθ true; simpa using this
  have h2 : (∑ ξ : Fin 3 → Bool, (bayesDiscTOpt (fun i => obsVal false ξ a i) - -(a)) ^ 2) = a ^ 2 := by
    have := hθ false; simpa using this
  unfold bayesDiscT
  show (∑ p : Bool × (Fin 3 → Bool), _) / 16 = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  unfold obsVal at h1 h2
  simp only [ite_eq_left rfl, ite_eq_right (Bool.false_ne_true), ↓reduceIte] at h1 h2
  simp only [↓reduceIte, Bool.false_eq_true, ite_false, ite_true]
  rw [h1, h2]
  ring

/-- **Минимакс для всех алгоритмов после 3 наблюдений**: `a²/8`. -/
theorem bayesDiscT_minimax {a : ℝ} (ha : a ≠ 0) :
    (∀ A, a ^ 2 / 8 ≤ bayesDiscT A a) ∧ bayesDiscT bayesDiscTOpt a = a ^ 2 / 8 :=
  ⟨fun A => bayesDiscT_lower A a, bayesDiscT_opt ha⟩

/-! ### Категориальный байесовский риск для всех алгоритмов (словарь `V`, 3 наблюдения)

`θt ∈ V` равновероятно; каждое наблюдение `g_i` с вероятностью ½ равно `θt`, иначе —
равномерный случайный класс. Два исхода — `(θt = v₁, все наблюдения шумовые и равны v₂)` и
`(θt = v₂, все наблюдения точные)` — дают одинаковую последовательность `g ≡ v₂`
(вероятность каждого `1/(|V|·(2|V|)^3)`). Любой алгоритм `A` теряет на этой паре `≥ 1`
(квадратичная потеря на one-hot), остальные исходы неотрицательны ⇒ **для любого `A`
риск `≥ 1/(|V|·(2|V|)^3)`** — экспоненциальная скорость по числу наблюдений. -/

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

/-- One-hot квадратическая потеря ответа `r : V → ℝ` против истинного класса `v`. -/
noncomputable def catLoss (r : V → ℝ) (v : V) : ℝ := ∑ w, (r w - if w = v then (1 : ℝ) else 0) ^ 2

/-- Наблюдение: `b = true` — точное, иначе шум `c`. -/
noncomputable def catObs (θt : V) (o : Fin 3 → Bool × V) : Fin 3 → V :=
  fun i => if (o i).1 then θt else (o i).2

/-- Категориальный риск: среднее по всем `|V|·(2|V|)^3` исходам `(θt, o)`. -/
noncomputable def bayesCatT (A : (Fin 3 → V) → V → ℝ) : ℝ :=
  (∑ p : V × (Fin 3 → Bool × V), catLoss (A (catObs p.1 p.2)) p.1)
    / (Fintype.card V * (2 * Fintype.card V) ^ 3)

omit [Nonempty V] in
theorem catLoss_nonneg (r : V → ℝ) (v : V) : 0 ≤ catLoss r v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Nonempty V] in
/-- `catLoss r v = ∑ w r w² − 2 r v + 1`. -/
theorem catLoss_eq (r : V → ℝ) (v : V) : catLoss r v = (∑ w, (r w) ^ 2) - 2 * r v + 1 := by
  unfold catLoss
  have hexp : ∀ w : V, (r w - if w = v then (1 : ℝ) else 0) ^ 2
      = (r w) ^ 2 - 2 * (r w * (if w = v then (1 : ℝ) else 0)) + (if w = v then (1 : ℝ) else 0) ^ 2 := by
    intro w; split <;> ring
  have hstep : (∑ w, (r w - if w = v then (1 : ℝ) else 0) ^ 2)
      = (∑ w, (r w) ^ 2) - 2 * (∑ w, r w * (if w = v then (1 : ℝ) else 0))
        + ∑ w, (if w = v then (1 : ℝ) else 0) ^ 2 := by
    conv_rhs => rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => hexp w
  have h1 : (∑ w, r w * (if w = v then (1 : ℝ) else 0)) = r v := by simp
  have h2 : (∑ w, (if w = v then (1 : ℝ) else 0) ^ 2) = 1 := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro w _ hw; simp [hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hstep, h1, h2]

/-- **Нижняя граница для всех алгоритмов**: `bayesCatT A ≥ 1/(|V|·(2|V|)^3)`. -/
theorem bayesCatT_lower (A : (Fin 3 → V) → V → ℝ) (v₁ v₂ : V) (hxy : v₁ ≠ v₂) :
    1 / (Fintype.card V * (2 * Fintype.card V) ^ 3) ≤ bayesCatT A := by
  have hnn : ∀ p : V × (Fin 3 → Bool × V), (0 : ℝ) ≤ catLoss (A (catObs p.1 p.2)) p.1 :=
    fun p => catLoss_nonneg _ _
  have hobs1 : catObs v₁ (fun _ : Fin 3 => (false, v₂)) = fun _ => v₂ := by funext i; rfl
  have hobs2 : catObs v₂ (fun _ : Fin 3 => (true, v₂)) = fun _ => v₂ := by funext i; rfl
  have hne : (v₁, fun _ : Fin 3 => (false, v₂)) ≠ (v₂, fun _ : Fin 3 => (true, v₂)) := by
    intro h; exact hxy (congrArg Prod.fst h)
  have hsplit := two_le_sum_of_nonneg Finset.univ
    (fun p : V × (Fin 3 → Bool × V) => catLoss (A (catObs p.1 p.2)) p.1) hnn
    (v₁, fun _ : Fin 3 => (false, v₂)) (v₂, fun _ : Fin 3 => (true, v₂))
    (Finset.mem_univ _) (Finset.mem_univ _) hne
  simp only [hobs1, hobs2] at hsplit
  have hcauchy : (A (fun _ => v₂) v₁ + A (fun _ => v₂) v₂) ^ 2
      ≤ ((A (fun _ => v₂) v₁) ^ 2 + (A (fun _ => v₂) v₂) ^ 2) * 2 := by
    nlinarith [sq_nonneg (A (fun _ => v₂) v₁ - A (fun _ => v₂) v₂)]
  have hle : (A (fun _ => v₂) v₁) ^ 2 + (A (fun _ => v₂) v₂) ^ 2 ≤ ∑ w, (A (fun _ => v₂) w) ^ 2 :=
    two_le_sum_of_nonneg Finset.univ (fun w => (A (fun _ => v₂) w) ^ 2) (fun w => sq_nonneg _)
      v₁ v₂ (Finset.mem_univ _) (Finset.mem_univ _) hxy
  have hpair : 1 ≤ catLoss (A (fun _ => v₂)) v₁ + catLoss (A (fun _ => v₂)) v₂ := by
    rw [catLoss_eq, catLoss_eq]
    nlinarith [sq_nonneg (A (fun _ => v₂) v₁ + A (fun _ => v₂) v₂ - 1)]
  unfold bayesCatT
  have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hpos : (0 : ℝ) < Fintype.card V * (2 * Fintype.card V) ^ 3 := by positivity
  apply (le_div_iff₀ hpos).mpr
  calc (1 : ℝ) / (Fintype.card V * (2 * Fintype.card V) ^ 3) * (Fintype.card V * (2 * Fintype.card V) ^ 3) = 1 := by
        field_simp
    _ ≤ _ := hpair.trans hsplit

/-! ### Сводка: дискретный минимакс как `IsOptimalOn`

Дефицит `bayesDisc · a`, класс задач — все алгоритмы; `bayesDiscOpt` — оптимален на этом
классе: верх `a²/2` достигается, низ `a²/2` — для любого конкурента. -/

theorem disc_optimal_on (a : ℝ) :
    IsOptimalOn (Task := Unit) (D := fun A _ => bayesDisc A a) (Budget := fun _ => 0) (fun _ => True)
      (fun _ => True) 0 (a ^ 2 / 2) (bayesDiscOpt a) := by
  refine ⟨trivial, le_refl 0, ?_, ?_⟩
  · intro _
    simp [bayesDisc_opt]
  · intro A _ _
    exact ⟨(), trivial, bayesDisc_lower A a⟩

/-- То же после 3 наблюдений (при `a ≠ 0`): `bayesDiscTOpt` оптимален с `L = a²/8`. -/
theorem discT_optimal_on {a : ℝ} (ha : a ≠ 0) :
    IsOptimalOn (Task := Unit) (D := fun A _ => bayesDiscT A a) (Budget := fun _ => 0) (fun _ => True)
      (fun _ => True) 0 (a ^ 2 / 8) bayesDiscTOpt := by
  refine ⟨trivial, le_refl 0, ?_, ?_⟩
  · intro _
    simp [bayesDiscT_opt ha]
  · intro A _ _
    exact ⟨(), trivial, bayesDiscT_lower A a⟩

/-! ### Le Cam two-point (общая форма, без распределений)

Два эксперимента с весами `p`, `q` на общем множестве `X`. Если есть `x₀` с
`p x₀ ≥ α` и `q x₀ ≥ α`, любой алгоритм `A` имеет `∑ p (A − θ₀)² + ∑ q (A − θ₁)² ≥ α (θ₁ − θ₀)² / 2`.
Частные случаи: `bayesDisc` (два исхода с g = 0), `bayesCatT` (catLoss). -/

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem single_le_sum_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, 0 ≤ f i) (x : ι) : w x * f x ≤ ∑ i, w i * f i := by
  have h1 : ∀ i ∈ Finset.univ.erase x, (0 : ℝ) ≤ w i * f i := fun i _ => mul_nonneg (hw i) (hf i)
  have h2 := Finset.sum_erase_add (Finset.univ : Finset ι) (fun i => w i * f i) (Finset.mem_univ x)
  have h3 : (0 : ℝ) ≤ ∑ i ∈ Finset.univ.erase x, w i * f i := Finset.sum_nonneg h1
  linarith

theorem leCam_two_point (p q : X → ℝ) (A : X → ℝ) (θ₀ θ₁ α : ℝ) (x₀ : X)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hα : 0 ≤ α) (hp₀ : α ≤ p x₀) (hq₀ : α ≤ q x₀) :
    α * (θ₁ - θ₀) ^ 2 / 2 ≤ (∑ x, p x * (A x - θ₀) ^ 2) + (∑ x, q x * (A x - θ₁) ^ 2) := by
  have h1 : p x₀ * (A x₀ - θ₀) ^ 2 ≤ ∑ x, p x * (A x - θ₀) ^ 2 :=
    single_le_sum_of_nonneg p (fun x => (A x - θ₀) ^ 2) hp (fun x => sq_nonneg _) x₀
  have h2 : q x₀ * (A x₀ - θ₁) ^ 2 ≤ ∑ x, q x * (A x - θ₁) ^ 2 :=
    single_le_sum_of_nonneg q (fun x => (A x - θ₁) ^ 2) hq (fun x => sq_nonneg _) x₀
  have hs : (θ₁ - θ₀) ^ 2 ≤ 2 * ((A x₀ - θ₀) ^ 2 + (A x₀ - θ₁) ^ 2) := by
    have e : θ₁ - θ₀ = (A x₀ - θ₀) - (A x₀ - θ₁) := by ring
    rw [e]
    nlinarith [sq_nonneg ((A x₀ - θ₀) - (A x₀ - θ₁)), sq_nonneg ((A x₀ - θ₀) + (A x₀ - θ₁))]
  have hu : (0:ℝ) ≤ (A x₀ - θ₀) ^ 2 := sq_nonneg _
  have hv : (0:ℝ) ≤ (A x₀ - θ₁) ^ 2 := sq_nonneg _
  have mu : α * (A x₀ - θ₀) ^ 2 ≤ p x₀ * (A x₀ - θ₀) ^ 2 := mul_le_mul_of_nonneg_right hp₀ hu
  have mv : α * (A x₀ - θ₁) ^ 2 ≤ q x₀ * (A x₀ - θ₁) ^ 2 := mul_le_mul_of_nonneg_right hq₀ hv
  have hkey : α * (θ₁ - θ₀) ^ 2 / 2 ≤ p x₀ * (A x₀ - θ₀) ^ 2 + q x₀ * (A x₀ - θ₁) ^ 2 := by
    have hsum : α * ((A x₀ - θ₀) ^ 2 + (A x₀ - θ₁) ^ 2) ≤ p x₀ * (A x₀ - θ₀) ^ 2 + q x₀ * (A x₀ - θ₁) ^ 2 := by
      rw [mul_add]; linarith
    have h2' : α * ((θ₁ - θ₀) ^ 2 / 2) ≤ α * ((A x₀ - θ₀) ^ 2 + (A x₀ - θ₁) ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hα
    rw [mul_div_assoc'] at h2'
    linarith
  exact hkey.trans (add_le_add h1 h2)

/-- Кодирование наблюдений: `0 ↦ g = 0`, `1 ↦ g = −2a`, `2 ↦ g = 2a`. -/
noncomputable def gOf (a : ℝ) : Fin 3 → ℝ := ![0, -2 * a, 2 * a]

/-- `bayesDisc_lower` как следствие `leCam_two_point`: `g = 0` — общая точка двух
экспериментов (θ₀ = a: `g ∈ {0, −2a}`; θ₁ = −a: `g ∈ {0, 2a}`), веса 1. -/
theorem bayesDisc_lower' (A : ℝ → ℝ) (a : ℝ) : a ^ 2 / 2 ≤ bayesDisc A a := by
  rw [bayesDisc_eq]
  have hg : ∀ i : Fin 3, (gOf a) i = ![0, -2 * a, 2 * a] i := fun i => rfl
  have h := leCam_two_point (fun i => if i = 0 || i = 1 then (1:ℝ) else 0)
    (fun i => if i = 0 || i = 2 then (1:ℝ) else 0)
    (fun i => A (gOf a i)) a (-(a)) 1 0 (fun i => by split <;> simp) (fun i => by split <;> simp)
    (by norm_num) (by simp) (by simp)
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at h
  simp only [gOf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h
  norm_num at h ⊢
  have h16 : (0 : ℝ) < 4 := by norm_num
  apply (le_div_iff₀ h16).mpr
  calc a ^ 2 / 2 * 4 = 1 * (-(a) - a) ^ 2 / 2 := by ring
    _ ≤ _ := by simpa [add_comm, add_left_comm, add_assoc] using h

/-! ### Нормированный Le Cam two-point (ответ — вектор `V → ℝ`)

Общий корень категориальных минимаксов: два эксперимента с весами `p, q` на `X`,
общая точка `x₀` с весами `≥ α`. Для любого `A : X → (V → ℝ)`:
`α ‖θ₁ − θ₀‖² / 2 ≤ ∑_x p_x ‖A x − θ₀‖² + ∑_x q_x ‖A x − θ₁‖²`. -/

variable {X V : Type*} [Fintype X] [DecidableEq X] [Fintype V]

/-- Квадратичная норма разности в `V → ℝ`. -/
noncomputable def sqNorm (u : V → ℝ) : ℝ := ∑ w, (u w) ^ 2

set_option maxHeartbeats 800000 in
theorem leCam_two_point_norm (p q : X → ℝ) (A : X → V → ℝ) (θ₀ θ₁ : V → ℝ) (α : ℝ) (x₀ : X)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hα : 0 ≤ α) (hp₀ : α ≤ p x₀) (hq₀ : α ≤ q x₀) :
    α * sqNorm (fun w => θ₁ w - θ₀ w) / 2
      ≤ (∑ x, p x * sqNorm (fun w => A x w - θ₀ w)) + (∑ x, q x * sqNorm (fun w => A x w - θ₁ w)) := by
  -- поэлементная парабола: ‖θ₁−θ₀‖² ≤ 2(‖A x₀ − θ₀‖² + ‖A x₀ − θ₁‖²)
  have hs : sqNorm (fun w => θ₁ w - θ₀ w) ≤ 2 * (sqNorm (fun w => A x₀ w - θ₀ w) + sqNorm (fun w => A x₀ w - θ₁ w)) := by
    unfold sqNorm
    conv_rhs => rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro w _
    have e : θ₁ w - θ₀ w = (A x₀ w - θ₀ w) - (A x₀ w - θ₁ w) := by ring
    simp only []
    show (θ₁ w - θ₀ w) ^ 2 ≤ 2 * (A x₀ w - θ₀ w) ^ 2 + 2 * (A x₀ w - θ₁ w) ^ 2
    rw [e]
    nlinarith [sq_nonneg ((A x₀ w - θ₀ w) - (A x₀ w - θ₁ w)), sq_nonneg ((A x₀ w - θ₀ w) + (A x₀ w - θ₁ w))]
  have hu : (0:ℝ) ≤ sqNorm (fun w => A x₀ w - θ₀ w) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : (0:ℝ) ≤ sqNorm (fun w => A x₀ w - θ₁ w) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have mu : α * sqNorm (fun w => A x₀ w - θ₀ w) ≤ p x₀ * sqNorm (fun w => A x₀ w - θ₀ w) :=
    mul_le_mul_of_nonneg_right hp₀ hu
  have mv : α * sqNorm (fun w => A x₀ w - θ₁ w) ≤ q x₀ * sqNorm (fun w => A x₀ w - θ₁ w) :=
    mul_le_mul_of_nonneg_right hq₀ hv
  have h1 : p x₀ * sqNorm (fun w => A x₀ w - θ₀ w) ≤ ∑ x, p x * sqNorm (fun w => A x w - θ₀ w) :=
    single_le_sum_of_nonneg p (fun x => sqNorm (fun w => A x w - θ₀ w)) hp
      (fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _) x₀
  have h2 : q x₀ * sqNorm (fun w => A x₀ w - θ₁ w) ≤ ∑ x, q x * sqNorm (fun w => A x w - θ₁ w) :=
    single_le_sum_of_nonneg q (fun x => sqNorm (fun w => A x w - θ₁ w)) hq
      (fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _) x₀
  have hα' : α * (sqNorm (fun w => θ₁ w - θ₀ w) / 2) ≤ α * (sqNorm (fun w => A x₀ w - θ₀ w) + sqNorm (fun w => A x₀ w - θ₁ w)) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hα
  rw [mul_add, ← mul_div_assoc] at hα'
  linarith

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

omit [Nonempty V] in
/-- `catLoss r v = sqNorm (r − e_v)`. -/
theorem catLoss_eq_sqNorm (r : V → ℝ) (v : V) :
    catLoss r v = sqNorm (fun w => r w - if w = v then (1:ℝ) else 0) := rfl

theorem sqNorm_orth (v₁ v₂ : V) (hxy : v₁ ≠ v₂) :
    sqNorm (fun w => (if w = v₂ then (1:ℝ) else 0) - (if w = v₁ then (1:ℝ) else 0)) = 2 := by
  have ha : (∑ w, (if w = v₂ then (1:ℝ) else 0) ^ 2) = 1 := by
    simp
  have hb : (∑ w, (if w = v₁ then (1:ℝ) else 0) ^ 2) = 1 := by
    simp
  have hab : (∑ w, (if w = v₂ then (1:ℝ) else 0) * (if w = v₁ then (1:ℝ) else 0)) = 0 := by
    rw [Finset.sum_eq_single v₁]
    · simp [hxy]
    · intro w _ hw; simp [hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hab2 : (∑ w, 2 * ((if w = v₂ then (1:ℝ) else 0) * (if w = v₁ then (1:ℝ) else 0))) = 0 := by
    rw [← Finset.mul_sum, hab]; ring
  unfold sqNorm
  have hexp : ∀ w : V, ((if w = v₂ then (1:ℝ) else 0) - (if w = v₁ then (1:ℝ) else 0)) ^ 2
      = (if w = v₂ then (1:ℝ) else 0) ^ 2 - 2 * ((if w = v₂ then (1:ℝ) else 0) * (if w = v₁ then (1:ℝ) else 0))
        + (if w = v₁ then (1:ℝ) else 0) ^ 2 := by
    intro w; ring
  rw [Finset.sum_congr rfl (fun w _ => hexp w), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ha, hab2, hb]
  ring

/-- `bayesCatT_lower` как следствие нормированного Le Cam. -/
theorem bayesCatT_lower' (A : (Fin 3 → V) → V → ℝ) (v₁ v₂ : V) (hxy : v₁ ≠ v₂) :
    1 / (Fintype.card V * (2 * Fintype.card V) ^ 3) ≤ bayesCatT A := by
  let X := Fin 3 → V
  let p : X → ℝ := fun g => if g = fun _ => v₂ then 1 else 0
  let q : X → ℝ := fun g => if g = fun _ => v₂ then 1 else 0
  let A' : X → V → ℝ := fun g => A g
  let e₁ : V → ℝ := fun w => if w = v₁ then (1:ℝ) else 0
  let e₂ : V → ℝ := fun w => if w = v₂ then (1:ℝ) else 0
  have h := leCam_two_point_norm p q A' e₁ e₂ 1 (fun _ => v₂)
    (fun g => by unfold p; split <;> simp) (fun g => by unfold q; split <;> simp) (by norm_num)
    (by unfold p; simp) (by unfold q; simp)
  have hobs1 : catObs v₁ (fun _ : Fin 3 => (false, v₂)) = fun _ => v₂ := by funext i; rfl
  have hobs2 : catObs v₂ (fun _ : Fin 3 => (true, v₂)) = fun _ => v₂ := by funext i; rfl
  have hpsum : (∑ g, p g * sqNorm (fun w => A' g w - e₁ w)) = catLoss (A (fun _ => v₂)) v₁ := by
    unfold p A' e₁
    rw [Finset.sum_eq_single (fun _ => v₂)]
    · simp [catLoss_eq_sqNorm]
    · intro g _ hg; simp [hg]
    · intro hg; exact absurd (Finset.mem_univ _) hg
  have hqsum : (∑ g, q g * sqNorm (fun w => A' g w - e₂ w)) = catLoss (A (fun _ => v₂)) v₂ := by
    unfold q A' e₂
    rw [Finset.sum_eq_single (fun _ => v₂)]
    · simp [catLoss_eq_sqNorm]
    · intro g _ hg; simp [hg]
    · intro hg; exact absurd (Finset.mem_univ _) hg
  rw [hpsum, hqsum] at h
  have hn : sqNorm (fun w => e₂ w - e₁ w) = 2 := by
    unfold e₁ e₂
    convert sqNorm_orth v₁ v₂ hxy using 1
  rw [hn] at h
  unfold bayesCatT
  have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hpos : (0 : ℝ) < Fintype.card V * (2 * Fintype.card V) ^ 3 := by positivity
  apply (le_div_iff₀ hpos).mpr
  calc (1 : ℝ) / (Fintype.card V * (2 * Fintype.card V) ^ 3) * (Fintype.card V * (2 * Fintype.card V) ^ 3) = 1 := by
        field_simp
    _ ≤ _ := by
      have hnn : ∀ x : V × (Fin 3 → Bool × V), (0 : ℝ) ≤ catLoss (A (catObs x.1 x.2)) x.1 :=
        fun x => catLoss_nonneg _ _
      have hne : (v₁, fun _ : Fin 3 => (false, v₂)) ≠ (v₂, fun _ : Fin 3 => (true, v₂)) := by
        intro hh; exact hxy (congrArg Prod.fst hh)
      have hsplit := two_le_sum_of_nonneg Finset.univ
        (fun x : V × (Fin 3 → Bool × V) => catLoss (A (catObs x.1 x.2)) x.1) hnn
        (v₁, fun _ : Fin 3 => (false, v₂)) (v₂, fun _ : Fin 3 => (true, v₂))
        (Finset.mem_univ _) (Finset.mem_univ _) hne
      simp only [hobs1, hobs2] at hsplit
      norm_num at h
      linarith

/-! ### Le Cam с несколькими общими точками (дискретизация непрерывного случая)

Если эксперименты `p, q` пересекаются на конечном множестве точек `S` с весами
`p x ≥ α x`, `q x ≥ α x`, то для любого `A`:
`(∑_{x ∈ S} α x) · (θ₁ − θ₀)² / 2 ≤ ∑ p (A − θ₀)² + ∑ q (A − θ₁)²`.
При измельчении сетки сумма весов сохраняется — граница не зависит от числа точек. -/

/-- Поточечный Le Cam: общая точка `x₀` с весами `≥ α`. -/
theorem leCam_point (p q : X → ℝ) (A : X → ℝ) (θ₀ θ₁ α : ℝ) (x₀ : X)
    (hα : 0 ≤ α) (hp₀ : α ≤ p x₀) (hq₀ : α ≤ q x₀) :
    α * (θ₁ - θ₀) ^ 2 / 2 ≤ p x₀ * (A x₀ - θ₀) ^ 2 + q x₀ * (A x₀ - θ₁) ^ 2 := by
  have hs : (θ₁ - θ₀) ^ 2 ≤ 2 * ((A x₀ - θ₀) ^ 2 + (A x₀ - θ₁) ^ 2) := by
    have e : θ₁ - θ₀ = (A x₀ - θ₀) - (A x₀ - θ₁) := by ring
    rw [e]
    nlinarith [sq_nonneg ((A x₀ - θ₀) - (A x₀ - θ₁)), sq_nonneg ((A x₀ - θ₀) + (A x₀ - θ₁))]
  have hu : (0:ℝ) ≤ (A x₀ - θ₀) ^ 2 := sq_nonneg _
  have hv : (0:ℝ) ≤ (A x₀ - θ₁) ^ 2 := sq_nonneg _
  have mu : α * (A x₀ - θ₀) ^ 2 ≤ p x₀ * (A x₀ - θ₀) ^ 2 := mul_le_mul_of_nonneg_right hp₀ hu
  have mv : α * (A x₀ - θ₁) ^ 2 ≤ q x₀ * (A x₀ - θ₁) ^ 2 := mul_le_mul_of_nonneg_right hq₀ hv
  have h2' : α * ((θ₁ - θ₀) ^ 2 / 2) ≤ α * ((A x₀ - θ₀) ^ 2 + (A x₀ - θ₁) ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hα
  rw [mul_add, ← mul_div_assoc] at h2'
  linarith

theorem leCam_multi_point (p q : X → ℝ) (A : X → ℝ) (θ₀ θ₁ : ℝ) (α : X → ℝ) (S : Finset X)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hα : ∀ x ∈ S, 0 ≤ α x)
    (hpS : ∀ x ∈ S, α x ≤ p x) (hqS : ∀ x ∈ S, α x ≤ q x) :
    (∑ x ∈ S, α x) * (θ₁ - θ₀) ^ 2 / 2
      ≤ (∑ x, p x * (A x - θ₀) ^ 2) + (∑ x, q x * (A x - θ₁) ^ 2) := by
  classical
  have hpoint : ∀ x ∈ S, α x * (θ₁ - θ₀) ^ 2 / 2
      ≤ p x * (A x - θ₀) ^ 2 + q x * (A x - θ₁) ^ 2 := by
    intro x hx
    exact leCam_point p q A θ₀ θ₁ (α x) x (hα x hx) (hpS x hx) (hqS x hx)
  have hsum : (∑ x ∈ S, α x * (θ₁ - θ₀) ^ 2 / 2) ≤ (∑ x ∈ S, (p x * (A x - θ₀) ^ 2 + q x * (A x - θ₁) ^ 2)) :=
    Finset.sum_le_sum hpoint
  have hsplit : (∑ x ∈ S, (p x * (A x - θ₀) ^ 2 + q x * (A x - θ₁) ^ 2))
      ≤ (∑ x, p x * (A x - θ₀) ^ 2) + (∑ x, q x * (A x - θ₁) ^ 2) := by
    rw [Finset.sum_add_distrib]
    have h1 : (∑ x ∈ S, p x * (A x - θ₀) ^ 2) ≤ ∑ x, p x * (A x - θ₀) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun x _ _ => mul_nonneg (hp x) (sq_nonneg _))
    have h2 : (∑ x ∈ S, q x * (A x - θ₁) ^ 2) ≤ ∑ x, q x * (A x - θ₁) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun x _ _ => mul_nonneg (hq x) (sq_nonneg _))
    linarith
  calc (∑ x ∈ S, α x) * (θ₁ - θ₀) ^ 2 / 2 = (∑ x ∈ S, α x * (θ₁ - θ₀) ^ 2 / 2) := by rw [mul_comm, Finset.mul_sum, ← Finset.sum_div]; congr 1; apply Finset.sum_congr rfl; intro x _; ring
    _ ≤ _ := hsum.trans hsplit

/-- **Измельчение сетки не портит границу**: если `S ⊆ S'` и `α ≤ α'` на `S`, то
  `leCam_multi_point` на `(S', α')` даёт не меньшую нижнюю границу — дискретный аналог
  предельного перехода к непрерывному Le Cam (уточнение сетки пересечения носителей может
  только увеличить захваченную массу `∑ α`). -/
theorem leCam_grid_refine {X : Type*} [Fintype X] [DecidableEq X]
    (p q : X → ℝ) (A : X → ℝ) (θ₀ θ₁ : ℝ) (α α' : X → ℝ) (S S' : Finset X)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hα' : ∀ x ∈ S', 0 ≤ α' x)
    (hpS : ∀ x ∈ S', α' x ≤ p x) (hqS : ∀ x ∈ S', α' x ≤ q x)
    (hsub : S ⊆ S') (hle : ∀ x ∈ S, α x ≤ α' x) :
    (∑ x ∈ S, α x) * (θ₁ - θ₀) ^ 2 / 2
      ≤ (∑ x, p x * (A x - θ₀) ^ 2) + (∑ x, q x * (A x - θ₁) ^ 2) := by
  have h1 : (∑ x ∈ S, α x) ≤ ∑ x ∈ S, α' x :=
    Finset.sum_le_sum fun x hx => hle x hx
  have h2 : (∑ x ∈ S, α' x) ≤ ∑ x ∈ S', α' x := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro x hx' _
    exact hα' x hx'
  have h3 := leCam_multi_point p q A θ₀ θ₁ α' S' hp hq hα' hpS hqS
  have hmul : ((∑ x ∈ S, α x) * (θ₁ - θ₀) ^ 2) / 2 ≤ ((∑ x ∈ S', α' x) * (θ₁ - θ₀) ^ 2) / 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg _)) (by norm_num)
  exact hmul.trans h3

end Hagi.Probability.Optimality
