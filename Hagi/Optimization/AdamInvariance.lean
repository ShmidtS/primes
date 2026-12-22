/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Optimization.NatGPM
open scoped BigOperators

namespace Hagi.Optimization.AdamInvariance
/-!
# Инвариантность Adam к покоординатному предобуславливателю

Живой эксперимент (`C → EN → RU → DE`, HAGI v26): `PreAdam Fisher` (покоординатная маска на
сыром градиенте до Adam) побайтно совпала с Adam (`4.492` vs `4.491`) — нормировка
`m̂/√v̂` сокращает любой постоянный покоординатный множитель. `PostAdam Fisher` (маска
после нормировки) сохраняет эффект: `−1.38..−1.66 nats/B` к Adam, `12.3×` меньше забывание.
-/

/-- Шаг Adam по координате (без `ε`): `(m, v) ↦ (β₁·m + (1−β₁)·g, β₂·v + (1−β₂)·g²)`. -/
noncomputable def adamStep (β₁ β₂ : ℝ) (g : ℝ) (mv : ℝ × ℝ) : ℝ × ℝ :=
  (β₁ * mv.1 + (1 - β₁) * g, β₂ * mv.2 + (1 - β₂) * g ^ 2)

/-- Локальный шаг: если `m' = d·m`, `v' = d²·v`, то после шага с `d·g` против `g`
соотношение сохраняется. -/
theorem adam_step_scaled (β₁ β₂ d g m v m' v' : ℝ)
    (hm : m' = d * m) (hv : v' = d ^ 2 * v) :
    (adamStep β₁ β₂ (d * g) (m', v')).1 = d * (adamStep β₁ β₂ g (m, v)).1 ∧
      (adamStep β₁ β₂ (d * g) (m', v')).2 = d ^ 2 * (adamStep β₁ β₂ g (m, v)).2 := by
  have e1 : β₁ * m' + (1 - β₁) * (d * g) = d * (β₁ * m + (1 - β₁) * g) := by rw [hm]; ring
  have e2 : β₂ * v' + (1 - β₂) * (d * g) ^ 2 = d ^ 2 * (β₂ * v + (1 - β₂) * g ^ 2) := by
    rw [hv]; ring
  show β₁ * m' + (1 - β₁) * (d * g) = d * (β₁ * m + (1 - β₁) * g) ∧
    β₂ * v' + (1 - β₂) * (d * g) ^ 2 = d ^ 2 * (β₂ * v + (1 - β₂) * g ^ 2)
  exact ⟨e1, e2⟩

/-- **Инвариантность Adam к масштабу градиента (общий старт).** Для любой истории `gs`,
любого старта `(m₀, v₀)` и любого `d`: траектория с градиентами `d·g` из `(d·m₀, d²·v₀)`
и траектория с `g` из `(m₀, v₀)` связаны соотношением `m' = d·m`, `v' = d²·v` на каждом шаге. -/
theorem adam_scaled_traj (β₁ β₂ : ℝ) (gs : List ℝ) (d : ℝ) (init : ℝ × ℝ) :
    (List.foldl (fun mv g => adamStep β₁ β₂ (d * g) mv) (d * init.1, d ^ 2 * init.2) gs).1
        = d * (List.foldl (fun mv g => adamStep β₁ β₂ g mv) init gs).1 ∧
      (List.foldl (fun mv g => adamStep β₁ β₂ (d * g) mv) (d * init.1, d ^ 2 * init.2) gs).2
        = d ^ 2 * (List.foldl (fun mv g => adamStep β₁ β₂ g mv) init gs).2 := by
  induction gs generalizing init with
  | nil => simp
  | cons g gs ih =>
      show ((List.foldl (fun mv g => adamStep β₁ β₂ (d * g) mv)
          (adamStep β₁ β₂ (d * g) (d * init.1, d ^ 2 * init.2)) gs).1
          = d * (List.foldl (fun mv g => adamStep β₁ β₂ g mv)
            (adamStep β₁ β₂ g init) gs).1 ∧
        (List.foldl (fun mv g => adamStep β₁ β₂ (d * g) mv)
          (adamStep β₁ β₂ (d * g) (d * init.1, d ^ 2 * init.2)) gs).2
          = d ^ 2 * (List.foldl (fun mv g => adamStep β₁ β₂ g mv)
            (adamStep β₁ β₂ g init) gs).2)
      have h := ih (adamStep β₁ β₂ g init)
      obtain ⟨h1, h2⟩ := adam_step_scaled β₁ β₂ d g init.1 init.2 (d * init.1) (d ^ 2 * init.2)
        rfl rfl
      have hp : adamStep β₁ β₂ (d * g) (d * init.1, d ^ 2 * init.2)
          = (d * (adamStep β₁ β₂ g init).1, d ^ 2 * (adamStep β₁ β₂ g init).2) := by
        exact Prod.ext_iff.2 ⟨h1, h2⟩
      rw [hp]
      simpa using h

/-- **PreAdam-маска вырождается.** Из `(0,0)`: `m_d = d·m`, `v_d = d²·v`; нормированное
обновление `m̂_d/√v̂_d = m̂/√v̂` при `d > 0` (bias-correction `1/(1−β^t)` также сокращается) —
покоординатный множитель `d` на сыром градиенте до Adam не меняет ни одного шага весов. -/
theorem adam_precond_invariance (β₁ β₂ : ℝ) (gs : List ℝ) (d : ℝ) :
    (List.foldl (fun mv g => adamStep β₁ β₂ (d * g) mv) (0, 0) gs).1
        = d * (List.foldl (fun mv g => adamStep β₁ β₂ g mv) (0, 0) gs).1 ∧
      (List.foldl (fun mv g => adamStep β₁ β₂ (d * g) mv) (0, 0) gs).2
        = d ^ 2 * (List.foldl (fun mv g => adamStep β₁ β₂ g mv) (0, 0) gs).2 := by
  have h := adam_scaled_traj β₁ β₂ gs d (0, 0)
  simpa using h

/-- **Нормировка не зависит от `d` (при `d > 0`).** `m_d/√v_d = m/√v`. -/
theorem adam_update_invariant (β₁ β₂ : ℝ) (gs : List ℝ) (d : ℝ) (hd : 0 < d)
    (hv : 0 < (List.foldl (fun mv g => adamStep β₁ β₂ g mv) (0, 0) gs).2) :
    (List.foldl (fun mv g => adamStep β₁ β₂ (d * g) mv) (0, 0) gs).1
        / Real.sqrt ((List.foldl (fun mv g => adamStep β₁ β₂ (d * g) mv) (0, 0) gs).2)
      = (List.foldl (fun mv g => adamStep β₁ β₂ g mv) (0, 0) gs).1
        / Real.sqrt ((List.foldl (fun mv g => adamStep β₁ β₂ g mv) (0, 0) gs).2) := by
  obtain ⟨h1, h2⟩ := adam_precond_invariance β₁ β₂ gs d
  rw [h1, h2, Real.sqrt_mul (pow_nonneg hd.le 2), Real.sqrt_sq hd.le]
  field_simp

end Hagi.Optimization.AdamInvariance
