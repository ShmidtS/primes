/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Tactic


set_option linter.style.header false

/-!
# Тернарный подъём, сохраняющий родителя

Подъём — это поворот

```
    ⎡ 2/3  -1/3   2/3 ⎤
Q = ⎢ 2/3   2/3  -1/3 ⎥,
    ⎣-1/3   2/3   2/3 ⎦
```

применяемый поканально к трём родительским ветвям (`Qentry`,
`parentPreservingQ`).

* `parentPreservingQ_mul_transpose` — `Q * Qᵀ = 1` (ортогонален).
* `parentPreservingQ_diag` — `Q *ᵥ (x, x, x) = (x, x, x)`: подъём
  трёх одинаковых копий родителя есть тождественное преобразование.
* `parentPreservingQ_leafSub` — листовое подпространство
  `{v | v 0 + v 1 + v 2 = 0}` инвариантно относительно `Q`.
* `diagonalAdd_preserves_equality` — если три листа равны
  и добавленные вклады равны, суммы остаются равными.
* `parentPreservingQ_root_fixed` — корневой проектор коммутирует
  с `Q`.
* `parentPreservingQ_trace`, `parentPreservingQ_cos_angle`,
  `parentPreservingQ_theta` — след равен `2`, то есть геометрический
  угол поворота вокруг корневой оси равен `π/3`.
* `mixerQ`, `mixerQ_orthogonal`, `mixerQ_root_fixed` — однопараметрический
  миксер (2D-поворот плоскости контраста плюс тождественное
  преобразование на корневой оси), ортогональный и фиксирующий корень при
  каждом `θ`.
-/

open scoped Matrix

namespace Hagi.Core

/-- Таблица элементов подъёма `Q`, индексируемая первыми тремя
натуральными числами. -/
noncomputable def Qentry : ℕ → ℕ → ℝ
  | 0, 0 => (2 : ℝ) / 3
  | 0, 1 => -1 / 3
  | 0, 2 => 2 / 3
  | 1, 0 => 2 / 3
  | 1, 1 => 2 / 3
  | 1, 2 => -1 / 3
  | 2, 0 => -1 / 3
  | 2, 1 => 2 / 3
  | 2, 2 => 2 / 3
  | _, _ => 0

noncomputable def parentPreservingQ : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => Qentry (i : ℕ) (j : ℕ)

/-- Подъём ортогонален: `parentPreservingQ * parentPreservingQᵀ = 1`. -/
theorem parentPreservingQ_mul_transpose :
    parentPreservingQ * parentPreservingQᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      parentPreservingQ, Matrix.of_apply, Qentry] <;>
    norm_num

/-- Подъём поточечно фиксирует диагональ:
`parentPreservingQ *ᵥ (fun _ => x) = fun _ => x` для каждого `x`. -/
theorem parentPreservingQ_diag (x : ℝ) :
    parentPreservingQ *ᵥ (fun _ => x) = fun _ => x := by
  ext i
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      parentPreservingQ, Matrix.of_apply, Qentry] <;>
    norm_num <;> field_simp <;> ring

/-- Листовое подпространство `{v | v 0 + v 1 + v 2 = 0}` инвариантно
относительно подъёма. -/
theorem parentPreservingQ_leafSub (v : Fin 3 → ℝ)
    (hv : v 0 + v 1 + v 2 = 0) :
    (parentPreservingQ *ᵥ v) 0 + (parentPreservingQ *ᵥ v) 1
      + (parentPreservingQ *ᵥ v) 2 = 0 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    parentPreservingQ, Matrix.of_apply, Qentry]
  norm_num
  linarith

/-- Если три листа равны (`h`) и добавленные вклады равны (`hc`),
то `leaves i + add i =
leaves 0 + add 0` for every `i`. -/
theorem diagonalAdd_preserves_equality {V : Type*} [AddCommGroup V]
    (leaves add : Fin 3 → V) (h : ∀ i, leaves i = leaves 0)
    (hc : ∀ i, add i = add 0) (i : Fin 3) :
    leaves i + add i = leaves 0 + add 0 := by
  rw [h i, hc i]

/-- Корневой проектор: среднее трёх ветвей, разнесённое
обратно по диагонали. -/
noncomputable def rootProj (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun _ => (v 0 + v 1 + v 2) / 3

theorem rootProj_is_mean (v : Fin 3 → ℝ) (i : Fin 3) :
    rootProj v i = (v 0 + v 1 + v 2) / 3 := rfl

/-- Корневой проектор коммутирует с подъёмом:
`Q *ᵥ rootProj v = rootProj v` and `rootProj (Q *ᵥ v) = rootProj v`. -/
theorem parentPreservingQ_root_fixed (v : Fin 3 → ℝ) :
    parentPreservingQ *ᵥ rootProj v = rootProj v ∧
      rootProj (parentPreservingQ *ᵥ v) = rootProj v := by
  constructor
  · ext i
    have hdiag := parentPreservingQ_diag ((v 0 + v 1 + v 2) / 3)
    exact congrFun hdiag i
  · -- root of Qv: use leafSub on v - rootProj v
    ext i
    fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, rootProj,
        parentPreservingQ, Matrix.of_apply, Qentry] <;>
      norm_num <;>
      ring

/-! ## Однопараметрический миксер: корень + поворот контраста -/

section MixerParam

/-!
Семейство однопараметрического миксера: 2D-поворот плоскости контраста
плюс тождественное преобразование на корневой оси; ортогональный и
фиксирующий корень при каждом `θ`.
-/

/-- Однопараметрический миксер в явном базисе (e₁, e₂, корень):
2D-поворот на θ в плоскости контраста и тождественное преобразование
на корневой оси. -/
noncomputable def mixerQ (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0;
     Real.sin θ, Real.cos θ, 0;
     0, 0, 1]

/-- `mixerQ θ * (mixerQ θ)ᵀ = 1` для каждого `θ`. -/
theorem mixerQ_orthogonal (θ : ℝ) :
    mixerQ θ * (mixerQ θ)ᵀ = 1 := by
  have key : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := by
    rw [Real.sin_sq_add_cos_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mixerQ, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.sum_univ_three]
  all_goals linarith [key]

/-- `mixerQ θ *ᵥ ![0, 0, 1] = ![0, 0, 1]` для каждого `θ`:
миксер фиксирует корневую ось. -/
theorem mixerQ_root_fixed (θ : ℝ) :
    mixerQ θ *ᵥ ![0, 0, 1] = ![0, 0, 1] := by
  ext i
  fin_cases i
  · simp [mixerQ, Matrix.mulVec, dotProduct,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.sum_univ_three]
  · simp [mixerQ, Matrix.mulVec, dotProduct,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.sum_univ_three]
  · simp [mixerQ, Matrix.mulVec, dotProduct,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.sum_univ_three]

end MixerParam


/-- След подъёма равен `2`. -/
theorem parentPreservingQ_trace :
    ∑ i, parentPreservingQ i i = 2 := by
  simp [parentPreservingQ, Qentry, Fin.sum_univ_three]
  norm_num

/-- `((∑ i, parentPreservingQ i i) - 1) / 2 = 1/2`; в сочетании
с `tr R = 1 + 2 cos θ` для 3D-поворота геометрический угол поворота
равен `π/3`. -/
theorem parentPreservingQ_cos_angle :
    ((∑ i, parentPreservingQ i i) - 1) / 2 = 1/2 := by
  rw [parentPreservingQ_trace]
  norm_num

/-- След равен `1 + 2 * Real.cos (Real.pi / 3)`: геометрический
угол поворота равен `π/3`. -/
theorem parentPreservingQ_theta :
    ∑ i, parentPreservingQ i i = 1 + 2 * Real.cos (Real.pi / 3) := by
  rw [parentPreservingQ_trace]
  norm_num

end Hagi.Core

