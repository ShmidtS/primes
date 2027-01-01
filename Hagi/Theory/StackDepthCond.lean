import Mathlib.Tactic
import Hagi.Probability.ZeroFailureCert
import Hagi.Probability.ZeroFailureCertClip

/-!
# Условная глубина стека: предиктор, видящий только `a`, не оптимален

Распределение `p` на `A × B × Y` (действие `a`, контекст `b`, результат `y`).
Предиктор `q` **видит только `a`** (`SeesOnlyA`: `q a b y = q a b' y`).

* `condGap_eq_sum_kl`: `condHA − condHAB = Σ_a Σ_b p_ab·KL(p_{Y|ab} ‖ p_{Y|a})` —
  выигрыш от знания `b` равен сумме условных расхождений;
* `deficitA_eq_condGap_add_kl`: дефицит `a`-только предиктора равен `condGap p`
  плюс `Σ_a p_a·KL(p_{Y|a} ‖ q_a)`;
* `deficitA_ge_condGap`: `condGap p ≤ deficitA p q`;
* **`no_optimal_a_only`**: если `0 < condGap p` (контекст `b` несёт информацию об `y`),
  то `0 < deficitA p q` — никакой `a`-только предиктор не оптимален.
-/

namespace Hagi.Theory.StackDepthCond

open Finset
open Hagi.Probability.FiniteLogScore Hagi.Prelude
set_option autoImplicit false

variable {A B Y : Type*} [Fintype A] [Fintype B] [Fintype Y] [Nonempty A] [Nonempty B] [Nonempty Y]

noncomputable def pAB (p : A × B × Y → ℝ) (a : A) (b : B) : ℝ := ∑ y, p (a, b, y)
noncomputable def pA (p : A × B × Y → ℝ) (a : A) : ℝ := ∑ b, pAB p a b
noncomputable def pYab (p : A × B × Y → ℝ) (a : A) (b : B) (y : Y) : ℝ := p (a, b, y) / pAB p a b
noncomputable def pYa (p : A × B × Y → ℝ) (a : A) (y : Y) : ℝ := (∑ b, p (a, b, y)) / pA p a

theorem hpAB (p : A × B × Y → ℝ) (hp : ∀ z, 0 < p z) (a : A) (b : B) : 0 < pAB p a b :=
  Finset.sum_pos (fun _y _ => hp _) Finset.univ_nonempty
theorem hpA (p : A × B × Y → ℝ) (hp : ∀ z, 0 < p z) (a : A) : 0 < pA p a :=
  Finset.sum_pos (fun b _ => hpAB p hp a b) Finset.univ_nonempty
theorem hpYa (p : A × B × Y → ℝ) (hp : ∀ z, 0 < p z) (a : A) (y : Y) : 0 < pYa p a y := by
  unfold pYa
  have h1 : 0 < ∑ b, p (a, b, y) := Finset.sum_pos (fun b _ => hp _) Finset.univ_nonempty
  exact div_pos h1 (hpA p hp a)
theorem pYa_sum (p : A × B × Y → ℝ) (hp : ∀ z, 0 < p z) (a : A) : ∑ y, pYa p a y = 1 := by
  unfold pYa
  rw [← Finset.sum_div, Finset.sum_comm]
  exact div_self (hpA p hp a).ne'
theorem pYab_sum (p : A × B × Y → ℝ) (hp : ∀ z, 0 < p z) (a : A) (b : B) : ∑ y, pYab p a b y = 1 := by
  unfold pYab; rw [← Finset.sum_div]; exact div_self (hpAB p hp a b).ne'

/-- Линейность: `Σ_b p_ab · CE(p_ab, q) = p_a · CE(p_a, q)` для любого `q`. -/
theorem sum_ce_linear (p : A × B × Y → ℝ) (hp : ∀ z, 0 < p z) (a : A) (q : Y → ℝ) :
    ∑ b, pAB p a b * ceDef (pYab p a b) q = pA p a * ceDef (pYa p a) q := by
  classical
  -- обе стороны = -(Σ_b Σ_y p(a,b,y)·log q)
  have hL : ∀ b, pAB p a b * ceDef (pYab p a b) q = -(∑ y, p (a, b, y) * Real.log (q y)) := by
    intro b
    have hb := hpAB p hp a b
    unfold ceDef
    have hms := Finset.mul_sum Finset.univ (fun v => pYab p a b v * Real.log (q v)) (pAB p a b)
    rw [mul_neg (pAB p a b) (∑ v, pYab p a b v * Real.log (q v)), hms]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold pYab
    rw [← mul_assoc, mul_comm (pAB p a b) (p (a, b, y) / pAB p a b), div_mul_cancel₀ _ hb.ne']
  have hR : pA p a * ceDef (pYa p a) q = -(∑ y, (∑ b, p (a, b, y)) * Real.log (q y)) := by
    have ha := hpA p hp a
    unfold ceDef
    have hms := Finset.mul_sum Finset.univ (fun v => pYa p a v * Real.log (q v)) (pA p a)
    rw [mul_neg (pA p a) (∑ v, pYa p a v * Real.log (q v)), hms]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold pYa
    rw [← mul_assoc, mul_comm (pA p a) ((∑ b, p (a, b, y)) / pA p a), div_mul_cancel₀ _ ha.ne']
  rw [Finset.sum_congr rfl fun b _ => hL b, hR]
  simp only [Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul]

/-- **Ключевая лемма**: `condHA − condHAB = Σ_a Σ_b p_ab KL(p_{Y|ab} ‖ p_{Y|a})`. -/
theorem condGap_eq_sum_kl (p : A × B × Y → ℝ) (hp : ∀ z, 0 < p z) :
    Hagi.Probability.condHA p - Hagi.Probability.condHAB p
      = ∑ a, ∑ b, pAB p a b * klDef (pYab p a b) (pYa p a) := by
  classical
  have hkl : ∀ a b, pAB p a b * klDef (pYab p a b) (pYa p a)
      = pAB p a b * ceDef (pYab p a b) (pYa p a) - pAB p a b * ceDef (pYab p a b) (pYab p a b) := by
    intro a b
    rw [klDef_eq_ceDef_sub _ _ (fun y => (hpYa p hp a y).ne')]
    ring
  have hHA : Hagi.Probability.condHA p = ∑ a, pA p a * ceDef (pYa p a) (pYa p a) := rfl
  have hHAB : Hagi.Probability.condHAB p = ∑ a, ∑ b, pAB p a b * ceDef (pYab p a b) (pYab p a b) := rfl
  rw [hHA, hHAB, Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hkl a b]
  simp only [Finset.sum_sub_distrib]
  rw [← Finset.sum_congr rfl fun a _ => sum_ce_linear p hp a (pYa p a)]


/-- Предиктор, зависящий от контекста только через `a`. -/
def SeesOnlyA (q : A → B → Y → ℝ) : Prop := ∀ a b b' y, q a b y = q a b' y

/-- Дефицит `a`-только предиктора: `KL(p ‖ p_{AB} ⊗ q)` как сумма по строкам. -/
noncomputable def deficitA (p : A × B × Y → ℝ) (q : A → B → Y → ℝ) : ℝ :=
  ∑ a, ∑ b, pAB p a b * klDef (pYab p a b) (q a b)

/-- Условная взаимная информация `I(b;Y|a)`. -/
noncomputable def condGap (p : A × B × Y → ℝ) : ℝ :=
  Hagi.Probability.condHA p - Hagi.Probability.condHAB p

theorem condGap_eq (p : A × B × Y → ℝ) (hp : ∀ z, 0 < p z) :
    condGap p = ∑ a, ∑ b, pAB p a b * klDef (pYab p a b) (pYa p a) := condGap_eq_sum_kl p hp

theorem condGap_nonneg (p : A × B × Y → ℝ) (hp : ∀ z, 0 < p z) : 0 ≤ condGap p := by
  unfold condGap; exact sub_nonneg.2 (Hagi.Probability.condHAB_le_condHA p hp)

/-- Построчная цепочка: `KL(p_ab ‖ q_a) = KL(p_ab ‖ p_a) + Σ_y p_ab(y)·log(p_a(y)/q_a(y))`. -/
theorem kl_row_chain (p : A × B × Y → ℝ) (hp : ∀ z, 0 < p z) (a : A) (b : B) (r : Y → ℝ)
    (hr : ∀ y, 0 < r y) :
    pAB p a b * klDef (pYab p a b) r
      = pAB p a b * klDef (pYab p a b) (pYa p a)
        + ∑ y, p (a, b, y) * Real.log (pYa p a y / r y) := by
  classical
  unfold klDef
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hb := hpAB p hp a b
  have hy := hpYa p hp a y
  have hpY : pYab p a b y = p (a, b, y) / pAB p a b := rfl
  rw [hpY, Real.log_div (div_pos (hp _) hb).ne' (hr y).ne']
  have hpab : pAB p a b * pYab p a b y = p (a, b, y) := by
    have hb := hpAB p hp a b
    unfold pYab
    rw [mul_comm]
    exact div_mul_cancel₀ _ hb.ne'
  have hl : Real.log (pYa p a y) - Real.log (r y) = Real.log (pYa p a y / r y) :=
    (Real.log_div hy.ne' (hr y).ne').symm
  rw [← hpY]
  have hpab' : pAB p a b * pYab p a b y = p (a, b, y) := hpab
  calc pAB p a b * (pYab p a b y * (Real.log (pYab p a b y) - Real.log (r y)))
      = (pAB p a b * pYab p a b y) * (Real.log (pYab p a b y) - Real.log (r y)) := by ring
    _ = p (a, b, y) * (Real.log (pYab p a b y) - Real.log (r y)) := by rw [hpab']
    _ = p (a, b, y) * ((Real.log (pYab p a b y) - Real.log (pYa p a y)) + Real.log (pYa p a y / r y)) := by
          rw [← hl]
          congr 1
          ring
    _ = (pAB p a b * pYab p a b y) * ((Real.log (pYab p a b y) - Real.log (pYa p a y)) + Real.log (pYa p a y / r y)) := by
          rw [hpab']
    _ = pAB p a b * (pYab p a b y * (Real.log (pYab p a b y) - Real.log (pYa p a y)))
        + p (a, b, y) * Real.log (pYa p a y / r y) := by
          rw [mul_add]
          congr 1
          · rw [mul_assoc]
          · rw [hpab']
    _ = pAB p a b * (pYab p a b y * Real.log (pYab p a b y / pYa p a y))
        + p (a, b, y) * Real.log (pYa p a y / r y) := by
          rw [show Real.log (pYab p a b y / pYa p a y)
            = Real.log (pYab p a b y) - Real.log (pYa p a y) from by
              unfold pYab
              exact Real.log_div (div_pos (hp _) hb).ne' hy.ne']

theorem sum_log_linear (p : A × B × Y → ℝ) (hp : ∀ z, 0 < p z) (a : A) (r : Y → ℝ) :
    ∑ b, ∑ y, p (a, b, y) * Real.log (pYa p a y / r y)
      = pA p a * ∑ y, pYa p a y * Real.log (pYa p a y / r y) := by
  classical
  have ha := hpA p hp a
  -- RHS → Σ_y (Σ_b p(a,b,y)) · L(y)
  have hR : pA p a * ∑ y, pYa p a y * Real.log (pYa p a y / r y)
      = ∑ y, (∑ b, p (a, b, y)) * Real.log (pYa p a y / r y) := by
    unfold pA pYa
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hpab : (∑ b, ∑ y', p (a, b, y')) * ((∑ b, p (a, b, y)) / (∑ b, ∑ y', p (a, b, y')))
        = (∑ b, p (a, b, y)) := by
      rw [mul_comm]
      exact div_mul_cancel₀ (∑ b, p (a, b, y)) ha.ne'
    calc (∑ b, ∑ y', p (a, b, y')) * ((∑ b, p (a, b, y)) / (∑ b, ∑ y', p (a, b, y')) * Real.log (pYa p a y / r y))
        = ((∑ b, ∑ y', p (a, b, y')) * ((∑ b, p (a, b, y)) / (∑ b, ∑ y', p (a, b, y')))) * Real.log (pYa p a y / r y) := by
          rw [← mul_assoc]
      _ = (∑ b, p (a, b, y)) * Real.log (pYa p a y / r y) := by rw [hpab]
  -- Левая часть: меняем порядок сумм, затем выносим множитель,
  -- зависящий только от y, из Σ_b
  rw [hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact (Finset.sum_mul _ _ _).symm

/-- **Общая теорема**: `deficitA p q = condGap p + Σ_a p_a·KL(p_{Y|a}‖q_a)` для
любого валидного `a`-только предиктора `q`. -/
theorem deficitA_eq_condGap_add_kl (p : A × B × Y → ℝ) (q : A → B → Y → ℝ)
    (hp : ∀ z, 0 < p z) (hq : ∀ a b y, 0 < q a b y) (hsees : SeesOnlyA q) :
    deficitA p q = condGap p
      + ∑ a, pA p a * klDef (pYa p a) (fun y => q a (Classical.arbitrary B) y) := by
  classical
  unfold deficitA
  have hqfix : ∀ a b, q a b = q a (Classical.arbitrary B) := fun a b => funext fun y => hsees a b _ y
  simp only [hqfix]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    kl_row_chain p hp a b (fun y => q a (Classical.arbitrary B) y) (fun y => hq a _ y)]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun a _ => sum_log_linear p hp a (fun y => q a (Classical.arbitrary B) y)]
  rw [← condGap_eq p hp]
  unfold klDef
  rfl

/-- Дефицит `a`-только предиктора ≥ `I(b;Y|a)`. -/
theorem deficitA_ge_condGap (p : A × B × Y → ℝ) (q : A → B → Y → ℝ)
    (hp : ∀ z, 0 < p z) (hq : ∀ a b y, 0 < q a b y) (hq1 : ∀ a b, ∑ y, q a b y = 1)
    (hsees : SeesOnlyA q) : condGap p ≤ deficitA p q := by
  classical
  rw [deficitA_eq_condGap_add_kl p q hp hq hsees]
  have hk : ∀ a, 0 ≤ klDef (pYa p a) (fun y => q a (Classical.arbitrary B) y) := by
    intro a
    exact Hagi.Probability.FiniteLogScore.klDef_nonneg_of_support (pYa p a) _ (fun y => (hpYa p hp a y).le)
      (fun y => (hq a _ y).le) (pYa_sum p hp a) (hq1 a (Classical.arbitrary B))
      (fun y _ => hq a _ y)
  have : 0 ≤ ∑ a, pA p a * klDef (pYa p a) (fun y => q a (Classical.arbitrary B) y) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hpA p hp a).le (hk a)
  linarith

/-- **Никакой `a`-только стек не достигает `L = 0`**, если `I(b;Y|a) > 0`. -/
theorem no_optimal_a_only (p : A × B × Y → ℝ) (q : A → B → Y → ℝ)
    (hp : ∀ z, 0 < p z) (hq : ∀ a b y, 0 < q a b y) (hq1 : ∀ a b, ∑ y, q a b y = 1)
    (hsees : SeesOnlyA q) (hgap : 0 < condGap p) :
    0 < deficitA p q :=
  lt_of_lt_of_le hgap (deficitA_ge_condGap p q hp hq hq1 hsees)


end Hagi.Theory.StackDepthCond
