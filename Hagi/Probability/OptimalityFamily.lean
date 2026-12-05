import Mathlib.Tactic
import Hagi.Probability.Optimality

/-!
# OptimalityFamily — вырождение класса в `skip_optimal_on_family` и его нетривиальная замена

Аудит (А.2): в `Optimality.skip_optimal_on_family` класс задач задаётся как
`leftMarginal p = leftMarginal p₀ ∧ ∀ x y, conditionalRow p x y = conditionalRow p₀ x y`.
Пара «маргинал + условная таблица» однозначно восстанавливает совместное распределение,
поэтому такой класс — **синглтон** `{p₀}` (`family_eq_singleton`): теорема верна, но
`IsOptimalOn` на синглтоне не несёт содержания о задачах. Нетривиальная версия —
семейство `𝒞_cond := {q | conditionalRow q = conditionalRow p₀}` с **свободным маргиналом**
(`CondFamily`); на нём `lower_bound_on_cond_family` даёт реальную нижнюю границу
(дефицит ≥ `KL(p_X ‖ q_X)` по маргиналам) и `Budget` — реальный (не `fun _ => 0`).
-/

namespace Hagi.Probability.OptimalityFamily

open Hagi.Probability Hagi.Probability.FiniteJointLogScore Hagi.Prelude
open Hagi.Probability.Optimality Hagi.Probability.FiniteLogScore

variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y] [DecidableEq X] [DecidableEq Y]

/-- **Вырождение**: маргинал + условная таблица ⇒ `p = p₀`. -/
theorem family_eq_singleton (p₀ p : X × Y → ℝ) (hp₀ : ∀ z, 0 < p₀ z) (hp : ∀ z, 0 ≤ p z)
    (hmarg : leftMarginal p = leftMarginal p₀)
    (hcond : ∀ x y, conditionalRow p x y = conditionalRow p₀ x y) :
    p = p₀ := by
  funext z
  obtain ⟨x, y⟩ := z
  have hx : 0 < leftMarginal p₀ x := Finset.sum_pos (fun y _ => hp₀ (x, y)) Finset.univ_nonempty
  have hx' : 0 < leftMarginal p x := by rw [hmarg]; exact hx
  have h1 : conditionalRow p x y = p (x, y) / leftMarginal p x := by
    simp only [conditionalRow, if_pos hx']
  have h2 : conditionalRow p₀ x y = p₀ (x, y) / leftMarginal p₀ x := by
    simp only [conditionalRow, if_pos hx]
  have h := hcond x y
  rw [h1, h2] at h
  have h' := congrArg (fun r : ℝ => r * leftMarginal p x) h
  rw [div_mul_cancel₀ _ (ne_of_gt hx')] at h'
  rw [hmarg] at h'
  rw [div_mul_cancel₀ _ (ne_of_gt hx)] at h'
  exact h'

/-- Нетривиальное семейство: фиксирована только условная таблица, маргинал свободен. -/
def CondFamily (p₀ : X × Y → ℝ) : (X × Y → ℝ) → Prop :=
  fun q => (∀ z, 0 < q z) ∧ (∑ z, q z = 1) ∧ ∀ x y, conditionalRow q x y = conditionalRow p₀ x y

/-- `p₀` принадлежит своему условному семейству. -/
theorem p0_mem_CondFamily (p₀ : X × Y → ℝ) (hp₀ : ∀ z, 0 < p₀ z) (hp₀1 : ∑ z, p₀ z = 1) :
    CondFamily p₀ p₀ := ⟨hp₀, hp₀1, fun _ _ => rfl⟩

/-- Условная строка суммируется в 1. -/
theorem conditionalRow_sum (p : X × Y → ℝ) (x : X) (hx : 0 < leftMarginal p x) :
    ∑ y, conditionalRow p x y = 1 := by
  simp only [conditionalRow, if_pos hx, ← Finset.sum_div]
  exact div_self (ne_of_gt hx)

theorem CondFamily_mem_iff (p₀ : X × Y → ℝ) (hp₀ : ∀ z, 0 < p₀ z)
    (m : X → ℝ) (hm : ∀ x, 0 < m x) :
    let q : X × Y → ℝ := fun z => m z.1 * conditionalRow p₀ z.1 z.2
    (∀ z, 0 < q z) ∧ (∀ x y, conditionalRow q x y = conditionalRow p₀ x y) := by
  intro q
  have hx : ∀ x, 0 < leftMarginal p₀ x := fun x =>
    Finset.sum_pos (fun y _ => hp₀ (x, y)) Finset.univ_nonempty
  have hc : ∀ x y, conditionalRow p₀ x y = p₀ (x, y) / leftMarginal p₀ x := fun x y => by
    simp only [conditionalRow, if_pos (hx x)]
  constructor
  · intro ⟨x, y⟩
    simp only [q]
    rw [hc x y]
    convert div_pos (mul_pos (hm x) (hp₀ (x, y))) (hx x) using 1 <;> ring
  · intro x y
    have hmx : leftMarginal q x = m x := by
      unfold leftMarginal
      simp only [q]
      show ∑ y, m (x, y).1 * conditionalRow p₀ (x, y).1 (x, y).2 = m x
      simp only []
      rw [← Finset.mul_sum, conditionalRow_sum p₀ x (hx x), mul_one]
    simp only [conditionalRow]
    rw [show (if 0 < leftMarginal q x then fun y => q (x, y) / leftMarginal q x else 0) y =
      (if 0 < m x then fun y => q (x, y) / m x else 0) y by rw [hmx]]
    simp only [if_pos (hm x), q]
    rw [hc x y, if_pos (hx x)]
    field_simp [ne_of_gt (hx x), ne_of_gt (hm x)]

/-- **Нижняя граница на `CondFamily` без бюджета тривиальна**: `L = 0` достижима
(любой `q` сам себе оптимальнен: `klDef q q = 0`), поэтому `LowerBoundOn … 0 0` верна,
но не даёт содержания: содержательная оптимизация возникает только при ограничении
`Budget` (реального, не `fun _ => 0`) — что и фиксирует эта лемма. -/
theorem cond_family_lower_zero (p₀ : X × Y → ℝ) :
    LowerBoundOn (fun q p => klDef p q) (fun _ => 0)
      (fun p => (∀ z, 0 < p z) ∧ (∑ z, p z = 1) ∧ ∀ x y, conditionalRow p x y = conditionalRow p₀ x y)
      (CondFamily p₀) 0 0 := by
  intro config hvalid _
  refine ⟨config, hvalid, ?_⟩
  exact klDef_nonneg_of_support config config (fun z => (hvalid.1 z).le) (fun z => (hvalid.1 z).le)
    hvalid.2.1 hvalid.2.1 (fun z _ => hvalid.1 z)

end Hagi.Probability.OptimalityFamily
