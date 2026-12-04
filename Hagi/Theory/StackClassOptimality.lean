import Mathlib.Tactic
import Hagi.Probability.Optimality
import Hagi.Theory.StackDepthCond

/-!
# StackClassOptimality — `IsOptimalOn` для класса стеков с ограниченным полем

Первый экземпляр `LowerBoundOn` на **классе архитектур** (TO-CODE 57): конфигурации —
условные предикторы `q : A → B → Y → ℝ`, допустимые — `a`-только (`SeesOnlyA`, поле
обрезано до `a`), валидные (`q > 0`, `Σ_y q = 1`); задачи — источники `p` с положительной
условной взаимной информацией `I(b;Y|a) = condGap p > 0`; дефицит — `deficitA`.

Теорема `stack_lower_bound`: для любой такой задачи `p₀` и любого `L ≤ condGap p₀`
выполнено `LowerBoundOn D (fun _ => 0) Valid 𝒞 L 0` — никакой `a`-только стек не
опускается ниже `I(b;Y|a)`; значит `IsOptimalOn` на этом классе с `L = 0` **ложно**
(`no_isOptimal_zero`), т.е. поле обязано расти до порядка зависимости.
-/

namespace Hagi.Theory.StackClassOptimality

open Finset
set_option autoImplicit false

variable {A B Y : Type*} [Fintype A] [Fintype B] [Fintype Y] [Nonempty A] [Nonempty B] [Nonempty Y]

/-- Класс конфигураций: условные предикторы. -/
abbrev Config (A B Y : Type*) := A → B → Y → ℝ

/-- Задачи: источники на `A × B × Y`. -/
abbrev Task (A B Y : Type*) := A × B × Y → ℝ

/-- Дефицит — `deficitA` из `StackDepthCond`. -/
noncomputable def D : Hagi.Probability.Optimality.Deficit (Config A B Y) (Task A B Y) :=
  fun q p => Hagi.Theory.StackDepthCond.deficitA p q

/-- Допустимость: `a`-только предиктор (стек с полем, обрезанным до `a`). -/
def Valid (q : Config A B Y) : Prop := Hagi.Theory.StackDepthCond.SeesOnlyA q

/-- Класс задач: положительные источники с `I(b;Y|a) > 0`. -/
def 𝒞 (p : Task A B Y) : Prop := (∀ z, 0 < p z) ∧ 0 < Hagi.Theory.StackDepthCond.condGap p

/-- Валидность предиктора (нужна для KL-неотрицательности). -/
def VQ (q : Config A B Y) : Prop := (∀ a b y, 0 < q a b y) ∧ ∀ a b, ∑ y, q a b y = 1

/-- **Нижняя граница на классе стеков**: для любой задачи `p₀ ∈ 𝒞` и любого
`L ≤ I(b;Y|a)(p₀)` каждый валидный `a`-только предиктор имеет дефицит `≥ L` на `p₀`. -/
theorem stack_lower_bound (p₀ : Task A B Y) (h𝒞 : 𝒞 p₀) (L : ℝ) (hL : L ≤ Hagi.Theory.StackDepthCond.condGap p₀) :
    Hagi.Probability.Optimality.LowerBoundOn D (fun _ : Config A B Y => (0:ℝ))
      (fun q => Valid q ∧ VQ q) 𝒞 L 0 := by
  intro q hq _
  exact ⟨p₀, h𝒞, le_trans hL (Hagi.Theory.StackDepthCond.deficitA_ge_condGap p₀ q h𝒞.1 hq.2.1 hq.2.2 hq.1)⟩

/-- **`IsOptimalOn` с `L = 0` ложен на этом классе**: верхняя граница `deficitA ≤ 0`
на `𝒞` противоречит `deficitA ≥ I(b;Y|a) > 0` (для валидного `q`). -/
theorem no_isOptimal_zero (p₀ : Task A B Y) (h𝒞 : 𝒞 p₀) (q : Config A B Y)
    (hv : Valid q) (hq : VQ q) :
    ¬ Hagi.Probability.Optimality.IsOptimalOn D (fun _ : Config A B Y => (0:ℝ))
      (fun q => Valid q ∧ VQ q) 𝒞 0 0 q := by
  intro h
  have hup : Hagi.Theory.StackDepthCond.deficitA p₀ q ≤ 0 := h.2.2.1 p₀ h𝒞
  have hge := Hagi.Theory.StackDepthCond.deficitA_ge_condGap p₀ q h𝒞.1 hq.1 hq.2 hv
  linarith [h𝒞.2]

/-- **На классе `𝒞` любой валидный `a`-только стек имеет дефицит `≥ I(b;Y|a) > 0`** —
нижняя граница `L := ⨅_{p ∈ 𝒞} I(b;Y|a)(p)` (если положительна) не достижима. -/
theorem stack_deficit_pos (p : Task A B Y) (h𝒞 : 𝒞 p) (q : Config A B Y)
    (hv : Valid q) (hq : VQ q) : 0 < D q p :=
  lt_of_lt_of_le h𝒞.2 (Hagi.Theory.StackDepthCond.deficitA_ge_condGap p q h𝒞.1 hq.1 hq.2 hv)


end Hagi.Theory.StackClassOptimality
