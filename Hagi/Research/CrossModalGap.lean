/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Data.DField
import Hagi.Math.Info.InfoCore

/-!
Карантин (происхождение): архивный исследовательский код, вне основной сборки; не живой код.
# CrossModalGap — межмодальный информационный выигрыш

Для положительного нормированного совместного закона `p` на `X × Y` разрыв
`crossModalGap p = H(margX p) + H(margY p) − H(p)` — это взаимная
информация. Результаты: разрыв равен KL-расхождению `p` относительно
произведения его маргиналов
(`crossModalGap_eq_kl`), неотрицателен (`crossModalGap_nonneg`),
и равен нулю в точности при независимости
(`crossModalGap_zero_iff_indep`).
-/

namespace Hagi.Omni

open Finset

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
variable {Y : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y]

/-- Маргинал совместного распределения по первой компоненте. -/
def margX (p : X × Y → ℝ) : X → ℝ := fun x => ∑ y, p (x, y)

/-- Маргинал по второй компоненте. -/
def margY (p : X × Y → ℝ) : Y → ℝ := fun y => ∑ x, p (x, y)

/-- Межмодальный разрыв в энтропийной форме: H(X) + H(Y) − H(X,Y). -/
noncomputable def crossModalGap (p : X × Y → ℝ) : ℝ :=
  Hagi.Prelude.entDef (margX p) + Hagi.Prelude.entDef (margY p) - Hagi.Prelude.entDef p

/-! ### Энтропийная форма — это и есть KL-форма -/

/-- Для положительного нормированного `p`: `crossModalGap p =
Hagi.Prelude.klDef p (margX p · * margY p ·)`. -/
theorem crossModalGap_eq_kl (p : X × Y → ℝ)
    (hp : ∀ z : X × Y, 0 < p z)
    (_hsum : ∑ z : X × Y, p z = 1) :
    crossModalGap p
      = Hagi.Prelude.klDef p (fun z => margX p z.1 * margY p z.2) := by
  -- маргиналы строго положительны и нормированы
  have hmx : ∀ x, 0 < margX p x := by
    intro x
    unfold margX
    exact Finset.sum_pos (fun y _ => hp (x, y))
      Finset.univ_nonempty
  have hmy : ∀ y, 0 < margY p y := by
    intro y
    unfold margY
    exact Finset.sum_pos (fun x _ => hp (x, y))
      Finset.univ_nonempty
  -- перекрёстные переассоциации
  have hA : (∑ z : X × Y, p z * Real.log (margX p z.1))
      = ∑ x, margX p x * Real.log (margX p x) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    have hpair : ∀ y : Y, (x, y).1 = x := fun _ => rfl
    rw [Finset.sum_congr rfl (fun y _ => by rw [hpair y]), ← Finset.sum_mul, margX]
  have hB : (∑ z : X × Y, p z * Real.log (margY p z.2))
      = ∑ y, margY p y * Real.log (margY p y) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    have hpair : ∀ x : X, (x, y).2 = y := fun _ => rfl
    rw [Finset.sum_congr rfl (fun x _ => by rw [hpair x]), ← Finset.sum_mul, margY]
  -- раскрываем обе части и сопоставляем
  unfold crossModalGap Hagi.Prelude.entDef Hagi.Prelude.klDef
  -- разбиваем логарифм отношения
  have hsplit : ∀ z : X × Y,
      Real.log (p z / (margX p z.1 * margY p z.2))
        = Real.log (p z) - Real.log (margX p z.1)
            - Real.log (margY p z.2) := by
    intro z
    rw [Real.log_div (ne_of_gt (hp z))
        (ne_of_gt (mul_pos (hmx z.1) (hmy z.2))),
      Real.log_mul (ne_of_gt (hmx z.1)) (ne_of_gt (hmy z.2))]
    ring
  have hKL : (∑ z : X × Y, p z * Real.log (p z
        / (margX p z.1 * margY p z.2)))
      = (∑ z, p z * Real.log (p z))
        - (∑ z, p z * Real.log (margX p z.1))
        - (∑ z, p z * Real.log (margY p z.2)) := by
    have hterm : ∀ z : X × Y,
        p z * Real.log (p z / (margX p z.1 * margY p z.2))
          = p z * Real.log (p z) - p z * Real.log (margX p z.1)
              - p z * Real.log (margY p z.2) := by
      intro z
      rw [hsplit z]
      ring
    rw [Finset.sum_congr rfl (fun z _ => hterm z),
      Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  rw [hKL, hA, hB]
  ring

/-- Маргиналы положительного совместного распределения суммируются в единицу. -/
theorem margX_sum_one (p : X × Y → ℝ)
    (hsum : ∑ z, p z = 1) : ∑ x, margX p x = 1 := by
  unfold margX
  rw [← Fintype.sum_prod_type]
  exact hsum

theorem margY_sum_one (p : X × Y → ℝ)
    (hsum : ∑ z, p z = 1) : ∑ y, margY p y = 1 := by
  unfold margY
  rw [Finset.sum_comm, ← Fintype.sum_prod_type]
  exact hsum

/-- Маргиналы строго положительного совместного распределения строго
положительны (нужна непустота обеих модальностей). -/
theorem margX_pos (p : X × Y → ℝ) (hp : ∀ z, 0 < p z) :
    ∀ x, 0 < margX p x := by
  intro x
  unfold margX
  exact Finset.sum_pos (fun y _ => hp (x, y)) Finset.univ_nonempty

theorem margY_pos (p : X × Y → ℝ) (hp : ∀ z, 0 < p z) :
    ∀ y, 0 < margY p y := by
  intro y
  unfold margY
  exact Finset.sum_pos (fun x _ => hp (x, y)) Finset.univ_nonempty

/-- Произведение маргиналов суммируется в единицу и строго
положительно. -/
theorem prodMarg_sum_one (p : X × Y → ℝ) (_hp : ∀ z, 0 < p z)
    (hsum : ∑ z, p z = 1) :
    ∑ z : X × Y, margX p z.1 * margY p z.2 = 1 := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ x : X,
      (∑ y : Y, margX p x * margY p y)
        = margX p x * ∑ y : Y, margY p y := by
    intro x
    rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun x _ => hinner x), ← Finset.sum_mul]
  rw [margX_sum_one p hsum, one_mul]
  exact margY_sum_one p hsum

/-- Для положительного нормированного `p`: `0 ≤ crossModalGap p`. -/
theorem crossModalGap_nonneg (p : X × Y → ℝ)
    (hp : ∀ z, 0 < p z) (hsum : ∑ z, p z = 1) :
    0 ≤ crossModalGap p := by
  rw [crossModalGap_eq_kl p hp hsum]
  exact Hagi.kl_nonneg p (fun z => margX p z.1 * margY p z.2)
    hp (fun z => mul_pos (margX_pos p hp z.1) (margY_pos p hp z.2))
    hsum (prodMarg_sum_one p hp hsum)

/-- Для положительного нормированного `p`: `crossModalGap p = 0` тогда и только
тогда, когда `p (x, y) = margX p x * margY p y` для всех `x, y`. -/
theorem crossModalGap_zero_iff_indep (p : X × Y → ℝ)
    (hp : ∀ z, 0 < p z) (hsum : ∑ z, p z = 1) :
    crossModalGap p = 0
      ↔ ∀ x y, p (x, y) = margX p x * margY p y := by
  constructor
  · intro h0
    have hkl : Hagi.Prelude.klDef p (fun z => margX p z.1 * margY p z.2) = 0 := by
      rw [← crossModalGap_eq_kl p hp hsum, h0]
    have hall := Hagi.kl_zero_iff_eq p (fun z => margX p z.1 * margY p z.2)
      hp (fun z => mul_pos (margX_pos p hp z.1) (margY_pos p hp z.2))
      hsum (prodMarg_sum_one p hp hsum) hkl
    intro x y
    exact hall (x, y)
  · intro h
    have hkl : Hagi.Prelude.klDef p (fun z => margX p z.1 * margY p z.2) = 0 := by
      unfold Hagi.Prelude.klDef
      apply Finset.sum_eq_zero
      intro z _
      rw [h z.1 z.2]
      have hdiv : (margX p z.1 * margY p z.2)
          / (margX p z.1 * margY p z.2) = 1 :=
        div_self (ne_of_gt (mul_pos (margX_pos p hp z.1) (margY_pos p hp z.2)))
      rw [hdiv, Real.log_one, mul_zero]
    rw [crossModalGap_eq_kl p hp hsum, hkl]

end Hagi.Omni
