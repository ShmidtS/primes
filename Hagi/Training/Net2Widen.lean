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
/-- Без масштабирования `eps` инвариантность нарушается, когда энергия канала сравнима с
`eps` (контрпример: `d0 = 1`, `d1 = 2`, `x = 1`, `eps = 1`, `eps' = eps`): выход
меняется с `g/√2` на `g/√3·√2`. HAGI_v2: измерено — rms_eps масштабируется в
grow_width, но вызовы rms_norm в forward берут `eps = 1e-6` по умолчанию; логиты
после роста отличаются на 8.4e-4 (на скрытых уровня GDN — до 4.3), с масштабированным
`eps` — 9.5e-7 (`scripts/ab_net2net_gdn.py`). -/
theorem rms_widen_needs_eps (g : ℝ) (hg : g ≠ 0) :
    ((1 / Real.sqrt ((1 : ℝ) / 2 + 1)) * (g * Real.sqrt ((1 : ℝ) / 2))) ^ 2
      ≠ (1 / Real.sqrt ((1 : ℝ) + 1) * g) ^ 2 := by
  have hs2 : Real.sqrt ((1:ℝ) / 2) = 1 / Real.sqrt 2 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, one_div]
  have h1 : Real.sqrt ((1:ℝ) / 2 + 1) = Real.sqrt 3 / Real.sqrt 2 := by
    rw [show (1:ℝ) / 2 + 1 = 3 / 2 by norm_num, Real.sqrt_div (by norm_num)]
  rw [show (1:ℝ) + 1 = 2 by norm_num, h1, hs2]
  have s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have eL : (1 / (Real.sqrt 3 / Real.sqrt 2) * (g * (1 / Real.sqrt 2))) ^ 2 = g ^ 2 / 3 := by
    field_simp; nlinarith [s2, s3]
  have eR : (1 / Real.sqrt 2 * g) ^ 2 = g ^ 2 / 2 := by
    field_simp; nlinarith [s2]
  rw [eL, eR]
  exact ne_of_lt ((div_lt_div_iff_of_pos_left (sq_pos_of_ne_zero hg) (by norm_num) (by norm_num : (0:ℝ) < 2)).mpr (by norm_num))
end Hagi.Training.Net2Widen
