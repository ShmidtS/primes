/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic

/-!
# Net2Net — точное расширение ширины

Chen, Goodfellow, Shlens, «Net2Net: Accelerating learning via knowledge
transfer» (2015). HAGI_v2 grow_width (optimal_lm.py, hnet_lm.py): старые
координаты на местах, новые — 0, масштабы нормировки умножаются на `√(d0/d1)`,
`eps` — на `d0/d1`; логиты не меняются. Здесь — ядро: энергия вложения нулями
сохраняется, выход RMSNorm инвариантен. Остальные блоки линейны с нулевыми
столбцами, поэтому инвариантность распространяется на всю сеть.
-/

namespace Hagi.Training.Net2Widen
open Finset
/-- Вложение нулями `ℝ^{d0} → ℝ^{d1}` (Net2Net, Chen–Goodfellow–Shlens 2015;
HAGI_v2 grow_width: старые координаты на местах, новые — 0). -/
noncomputable def embed0 {d0 : ℕ} (x : Fin d0 → ℝ) (k : ℕ) : ℝ :=
  if h : k < d0 then x ⟨k, h⟩ else 0
/-- Энергия сохраняется: новые координаты нулевые. -/
theorem embed0_sq_sum (d0 d1 : ℕ) (h : d0 ≤ d1) (x : Fin d0 → ℝ) :
    ∑ k ∈ range d1, (embed0 x k) ^ 2 = ∑ k ∈ range d0, (embed0 x k) ^ 2 := by
  have : d1 = d0 + (d1 - d0) := by omega
  rw [this, Finset.sum_range_add]
  rw [Finset.sum_eq_zero (f := fun k => (embed0 x (d0 + k)) ^ 2) (fun k _ => by
    have hn : ¬ (d0 + k < d0) := by omega
    rw [embed0, dif_neg hn]; simp)]
  simp
/-- Выход RMSNorm (HAGI_v2 rms_norm: `x / sqrt(mean(x²) + eps) · g`) не меняется при
расширении: `eps' = eps·d0/d1`, `g' = g·√(d0/d1)` — правила переноса grow_width. -/
theorem rms_widen (d0 d1 : ℕ) (hd0 : 0 < d0) (h : d0 ≤ d1) (x : Fin d0 → ℝ) (g eps : ℝ) (he : 0 ≤ eps)
    (S : ℝ) (hS : S = ∑ k ∈ range d0, (embed0 x k) ^ 2) :
    (1 / Real.sqrt ((∑ k ∈ range d1, (embed0 x k) ^ 2) / d1 + eps * d0 / d1)) * (g * Real.sqrt ((d0 : ℝ) / d1))
      = (1 / Real.sqrt (S / d0 + eps)) * g := by
  have hd1 : (0:ℝ) < d1 := by exact_mod_cast Nat.pos_of_ne_zero (fun e => by omega)
  have hd0' : (0:ℝ) < (d0 : ℝ) := by exact_mod_cast hd0
  have hS0 : (0:ℝ) ≤ S := by rw [hS]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [embed0_sq_sum d0 d1 h x, ← hS]
  have e1 : S / (d1 : ℝ) + eps * d0 / d1 = (S / d0 + eps) * (d0 / d1) := by
    field_simp
  rw [e1, Real.sqrt_mul (show (0:ℝ) ≤ S / (d0 : ℝ) + eps by positivity)]
  rw [show (1 / (Real.sqrt (S / d0 + eps) * Real.sqrt ((d0 : ℝ) / d1))) * (g * Real.sqrt ((d0 : ℝ) / d1))
      = (1 / Real.sqrt (S / d0 + eps)) * g from by field_simp]
end Hagi.Training.Net2Widen
