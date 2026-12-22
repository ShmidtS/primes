/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib

/-!
# Полярная лемма — контрпример

Утверждение `⟨g, O(m)⟩ ≥ ⟨g, m⟩/σ_max(m)` (ортогонализация момента не теряет
выравнивания с градиентом), на которое опиралась идея STORM-шага вдоль
полярного множителя момента, в общей формулировке ложно. Здесь явный
численный контрпример `2×2`.

* `polar_counter_decomp` — `diag(2,1) = 1 · diag(2,1)`: полярное разложение
  с ортогональным множителем `O = 1`.
* `polar_lemma_counterexample` — для `g = diag(0, −1)`: `⟨g, O⟩ = −1`,
  `⟨g, m⟩/σ_max = −1/2`, неравенство нарушено.

Следствие: посылка `hd : 0 ≤ ⟨g, d⟩` в `storm_step_dir` не выводится из
ортогональности и должна проверяться явно по измеренному `⟨g, d⟩`.
-/

namespace Hagi.Optimization

open Matrix

/-- Полярный множитель `m = diag(2,1)` — тождественная матрица, `m = O·S`
с ортогональной `O = 1` и симметричной положительно определённой `S = m`;
`σ_max(m) = 2`. -/
theorem polar_counter_decomp :
    (Matrix.diagonal (fun _ : Fin 2 => (1 : ℝ))) *
      Matrix.diagonal (fun i : Fin 2 => if i = 0 then 2 else 1)
      = Matrix.diagonal (fun i : Fin 2 => if i = 0 then 2 else 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply, Matrix.mul_apply, Matrix.one_apply]

/-- **Полярная лемма ложна в общей формулировке.** Утверждение
`⟨g, O(m)⟩ ≥ ⟨g, m⟩/σ_max(m)` не выполняется для всех `g`: для
`m = diag(2, 1)`, `O(m) = 1`, `σ_max = 2` и `g = diag(0, −1)` левая часть
равна `−1`, правая `−1/2`. Ортогонализация момента не гарантирует
неотрицательного выравнивания шага с градиентом; в коде необходимо явная
проверка `⟨g, d⟩ ≥ 0` (посылка `hd` теорем `storm_step_dir`), а не вывод
её из ортогональности. -/
theorem polar_lemma_counterexample :
    let m : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i : Fin 2 => if i = 0 then 2 else 1)
    let O : Matrix (Fin 2) (Fin 2) ℝ := 1
    let g : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i : Fin 2 => if i = 1 then -1 else 0)
    (∑ i, ∑ j, g i j * O i j) = -1
    ∧ (∑ i, ∑ j, g i j * m i j) / 2 = -(1 / 2)
    ∧ ((∑ i, ∑ j, g i j * m i j) / 2) > (∑ i, ∑ j, g i j * O i j) := by
  simp only [Matrix.diagonal_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue]
  ring_nf
  norm_num

/-- **Сильный контрпример (аудит 1.1.2).** Даже при **положительном** выравнивании
сырого момента с градиентом ортогонализация меняет знак шага: `m = diag(2, 1)`,
`O(m) = 1`, `g = diag(1, −3/2)`: `⟨g, m⟩ = 1/2 > 0` (и `⟨g, m⟩/σ_max = 1/4 > 0`),
но `⟨g, O⟩ = −1/2 < 0`. Значит посылку `hd : 0 ≤ ⟨g, d⟩` нельзя выводить ни из
`⟨g, m⟩ ≥ 0`, ни из ортогональности `O`; годится только ядерная оценка
`nuclear_pullback_pos` (при `‖g − m‖_* < ‖m‖_*`). -/
theorem polar_lemma_counterexample_pos_aligned :
    let m : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i : Fin 2 => if i = 0 then 2 else 1)
    let O : Matrix (Fin 2) (Fin 2) ℝ := 1
    let g : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.diagonal (fun i : Fin 2 => if i = 0 then 1 else -(3 / 2 : ℝ))
    (∑ i, ∑ j, g i j * m i j) = 1 / 2
    ∧ (∑ i, ∑ j, g i j * m i j) / 2 = 1 / 4
    ∧ (∑ i, ∑ j, g i j * O i j) = -(1 / 2)
    ∧ 0 < ∑ i, ∑ j, g i j * m i j ∧ ∑ i, ∑ j, g i j * O i j < 0 := by
  simp only [Matrix.diagonal_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue]
  ring_nf
  norm_num
end Hagi.Optimization
