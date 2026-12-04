/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Hagi.Probability.TotalCorrelationGap
import Hagi.Probability.Optimality

/-!
# StackDepthLower — нижняя граница по рецептивному полю (бинарный контекст)

`IsOptimalOn` инстанцирован для униграмм/скипа/линейного класса, но не для
**архитектурного класса** «стек с ограниченным рецептивным полем». Здесь класс задаётся
напрямую для бинарного контекста `X = Bool`: конфигурация — условный предиктор
`q : Bool → Y → ℝ`, не различающий контексты (`FieldZero`: `q x = q x'`) — стек с полем
нуль. Задача — источник `p(x,y)` с взаимной информацией `I(X;Y) > 0`.

Теорема `field_lower_const`: для любого `FieldZero`-предиктора `q x y = r y` дефицит
`CE(p,q) − H(p) = I(X;Y) + KL(p_Y‖r) ≥ I(X;Y)`.
Следствие `no_optimal_field_zero`: при `I(X;Y) > 0` никакой стек с нулевым полем не
достигает `L = 0` — поле обязано расти до порядка зависимости. Это `LowerBoundOn` для
класса стеков (бинарный случай; общий конечный `X` требует конечной индукции Jensen).
-/

namespace Hagi.Theory.StackDepthLower

open Finset
open Hagi.Probability.FiniteJointLogScore Hagi.Probability.FiniteLogScore
open Hagi.Probability.TotalCorrelationGap Hagi.Prelude
set_option autoImplicit false

variable {Y : Type*} [Fintype Y] [Nonempty Y]

/-- Условный предиктор, не различающий контексты. -/
def FieldZero (q : Bool → Y → ℝ) : Prop := ∀ x x' y, q x y = q x' y

/-- Дефицит условного предиктора относительно источника: `KL(p ‖ p_X ⊗ q)`,
т.е. `Σ_x Σ_y p log(p(x,y) / (p_X(x) q(x,y)))`.
-/
noncomputable def deficit (p : Bool × Y → ℝ) (q : Bool → Y → ℝ) : ℝ :=
  ∑ x, ∑ y, p (x, y) * Real.log (p (x, y) / (leftMarginal p x * q x y))

/-- Взаимная информация `I(X;Y)` как зазор независимой дистилляции. -/
noncomputable def mutInfo (p : Bool × Y → ℝ) : ℝ :=
  ceDef p (indepProd p) - ceDef p p

/-- `FieldZero` ⇔ существует `r` с `q x y = r y`. -/
theorem fieldZero_iff (q : Bool → Y → ℝ) :
    FieldZero q ↔ ∃ r : Y → ℝ, ∀ x y, q x y = r y :=
  ⟨fun h => ⟨q false, fun x y => h x false y⟩,
   fun ⟨r, hr⟩ x x' y => by rw [hr x y, hr x' y]⟩

/-- **Нижняя граница по нулевому полю**: для `q x y = r y`
`deficit p q = I(X;Y) + KL(p_Y‖r)`. -/
theorem deficit_eq_info_add_kl (p : Bool × Y → ℝ) (r : Y → ℝ)
    (hp : JointPMF p) (hr : ∀ y, 0 < r y) :
    deficit p (fun _ y => r y)
      = mutInfo p + ∑ y, rightMarginal p y * Real.log (rightMarginal p y / r y) := by
  classical
  -- I(X;Y) как сумма по парам
  have hne2 : ∀ z, indepProd p z ≠ 0 :=
    fun z => mul_ne_zero (lM_pos p hp z.1).ne' (rM_pos p hp z.2).ne'
  have hI : mutInfo p
      = ∑ x, ∑ y, p (x, y) * Real.log (p (x, y) / indepProd p (x, y)) := by
    rw [mutInfo, ← Hagi.Prelude.klDef_eq_ceDef_sub p (indepProd p) hne2]
    show Hagi.Prelude.klDef p (indepProd p) = _
    rw [Hagi.Prelude.klDef, Fintype.sum_prod_type
      (fun z : Bool × Y => p z * Real.log (p z / indepProd p z))]
  -- поточечное разбиение: p/(pX r) = (p/(pX pY)) · (pY/r)
  have h1 : ∀ x y, p (x, y) * Real.log (p (x, y) / (leftMarginal p x * r y))
      = p (x, y) * Real.log (p (x, y) / indepProd p (x, y))
        + p (x, y) * Real.log (rightMarginal p y / r y) := by
    intro x y
    have hl : Real.log (p (x, y) / indepProd p (x, y))
        = Real.log (p (x, y)) - Real.log (leftMarginal p x) - Real.log (rightMarginal p y) := by
      show Real.log (p (x, y) / (leftMarginal p x * rightMarginal p y)) = _
      rw [Real.log_div (hp.1 _).ne' (mul_ne_zero (lM_pos p hp x).ne' (rM_pos p hp y).ne'),
        Real.log_mul (lM_pos p hp x).ne' (rM_pos p hp y).ne']
      ring
    have hl' : Real.log (p (x, y) / (leftMarginal p x * r y))
        = Real.log (p (x, y)) - Real.log (leftMarginal p x) - Real.log (r y) := by
      rw [Real.log_div (hp.1 _).ne' (mul_ne_zero (lM_pos p hp x).ne' (hr y).ne'),
        Real.log_mul (lM_pos p hp x).ne' (hr y).ne']
      ring
    have hr' : Real.log (rightMarginal p y / r y) = Real.log (rightMarginal p y) - Real.log (r y) :=
      Real.log_div (rM_pos p hp y).ne' (hr y).ne'
    rw [hl', hr', hl]
    ring
  -- группировка второго слагаемого по y
  have hlast : ∑ x, ∑ y, p (x, y) * Real.log (rightMarginal p y / r y)
      = ∑ y, rightMarginal p y * Real.log (rightMarginal p y / r y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hry : rightMarginal p y = ∑ x, p (x, y) := rfl
    calc ∑ x, p (x, y) * Real.log (rightMarginal p y / r y)
        = ∑ x, Real.log (rightMarginal p y / r y) * p (x, y) :=
          Finset.sum_congr rfl fun x _ => by rw [mul_comm]
      _ = Real.log (rightMarginal p y / r y) * ∑ x, p (x, y) := by
        rw [Finset.mul_sum]
      _ = rightMarginal p y * Real.log (rightMarginal p y / r y) := by rw [hry, mul_comm]
  -- сборка
  unfold deficit
  have h2 : ∀ x, ∑ y, p (x, y) * Real.log (p (x, y) / (leftMarginal p x * r y))
      = ∑ y, (p (x, y) * Real.log (p (x, y) / indepProd p (x, y))
        + p (x, y) * Real.log (rightMarginal p y / r y)) :=
    fun x => Finset.sum_congr rfl fun y _ => h1 x y
  simp only [h2, Finset.sum_add_distrib]
  rw [hI, hlast]

/-- Дефицит любого `FieldZero`-предиктора не ниже `I(X;Y)`. -/
theorem field_lower_const (p : Bool × Y → ℝ) (r : Y → ℝ)
    (hp : JointPMF p) (hr : ∀ y, 0 < r y) (hrsum : ∑ y, r y = 1) :
    mutInfo p ≤ deficit p (fun _ y => r y) := by
  classical
  rw [deficit_eq_info_add_kl p r hp hr]
  have hkl : 0 ≤ ∑ y, rightMarginal p y * Real.log (rightMarginal p y / r y) :=
    klDef_nonneg_of_support (rightMarginal p) r (fun y => (rM_pos p hp y).le)
      (fun y => (hr y).le) (rM_sum p hp) hrsum (fun y _ => hr y)
  linarith

/-- **Следствие**: при `I(X;Y) > 0` никакой стек с нулевым полем (валидный условный
предиктор) не достигает `L = 0`. -/
theorem no_optimal_field_zero (p : Bool × Y → ℝ) (hp : JointPMF p)
    (hI : 0 < mutInfo p) (q : Bool → Y → ℝ)
    (hq : ∀ x y, 0 < q x y) (hqsum : ∀ x, ∑ y, q x y = 1) (hq0 : FieldZero q) :
    0 < deficit p q := by
  obtain ⟨r, hr⟩ := fieldZero_iff q |>.1 hq0
  have hrpos : ∀ y, 0 < r y := fun y => by
    have := hq false y; rw [hr false y] at this; exact this
  have hrsum : ∑ y, r y = 1 := by simpa [hr false] using hqsum false
  have h := field_lower_const p r hp hrpos hrsum
  have hqeq : deficit p q = deficit p (fun _ y => r y) := by
    unfold deficit
    exact Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y _ => by rw [hr x y]
  have hq : q = (fun _ y => r y) := funext fun x => funext fun y => hr x y
  have h' : mutInfo p ≤ deficit p (fun _ y => r y) := hq ▸ h
  linarith

end Hagi.Theory.StackDepthLower
