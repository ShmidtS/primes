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
Измерено (`scripts/ab_net2net.py`): hnet_lm — Δlogit 8.3e-7; optimal_lm — 8.4e-4
(скрытые GDN до 4.3), с масштабированным eps — 9.5e-7: 11 вызовов rms_norm в
forward берут default eps (BUG 49). -/

namespace Hagi.Training.Net2Widen
open Finset
/-- Вложение нулями `ℝ^{d0} → ℝ^{d1}`: старые координаты на местах, новые — 0. -/
noncomputable def embed0 {d0 : ℕ} (x : Fin d0 → ℝ) (k : ℕ) : ℝ :=
  if h : k < d0 then x ⟨k, h⟩ else 0
/-- Энергия сохраняется: новые координаты нулевые. -/
theorem embed0_sq_sum (d0 d1 : ℕ) (h : d0 ≤ d1) (x : Fin d0 → ℝ) :
    ∑ k ∈ range d1, (embed0 x k) ^ 2 = ∑ k ∈ range d0, (embed0 x k) ^ 2 := by
  have : d1 = d0 + (d1 - d0) := by omega
  rw [this, Finset.sum_range_add]
  rw [Finset.sum_eq_zero (f := fun k => (embed0 x (d0 + k)) ^ 2) (fun k _ => by
    have hn : ¬ (d0 + k < d0) := by omega
    rw [embed0, dite_eq_right hn]; simp)]
  simp
/-- Выход RMSNorm (HAGI_v2 rms_norm: `x / sqrt(mean(x²) + eps) · g`) не меняется при
расширении: `eps' = eps·d0/d1`, `g' = g·√(d0/d1)` — правила переноса grow_width. -/
theorem rms_widen (d0 d1 : ℕ) (hd0 : 0 < d0) (h : d0 ≤ d1) (x : Fin d0 → ℝ) (g eps : ℝ) (he : 0 ≤ eps)
    (S : ℝ) (hS : S = ∑ k ∈ range d0, (embed0 x k) ^ 2) :
    (1 / Real.sqrt ((∑ k ∈ range d1, (embed0 x k) ^ 2) / d1 + eps * d0 / d1)) * (g * Real.sqrt ((d0 : ℝ) / d1))
      = (1 / Real.sqrt (S / d0 + eps)) * g := by
  have hd1 : (0:ℝ) < d1 := by exact_mod_cast Nat.pos_of_ne_zero (fun e => by omega)
  have hS0 : (0:ℝ) ≤ S := by rw [hS]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [embed0_sq_sum d0 d1 h x, ← hS]
  have e1 : S / (d1 : ℝ) + eps * d0 / d1 = (S / d0 + eps) * (d0 / d1) := by
    field_simp
  rw [e1, Real.sqrt_mul (show (0:ℝ) ≤ S / (d0 : ℝ) + eps by positivity)]
  rw [show (1 / (Real.sqrt (S / d0 + eps) * Real.sqrt ((d0 : ℝ) / d1))) * (g * Real.sqrt ((d0 : ℝ) / d1))
      = (1 / Real.sqrt (S / d0 + eps)) * g from by field_simp]
/-- Без масштабирования `eps` инвариантность нарушается, когда энергия канала сравнима с
`eps` (контрпример: d0 = 1, d1 = 2, x = 1, eps = 1, eps' = eps): квадрат выхода
меняется с `g²/2` на `g²/3`. -/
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
/-- Линейный слой с нулевым расширением столбцов: `W' i = embed0 (W i)`, `x' = embed0 x`
(вход расширен нулями) ⇒ выход совпадает покоординатно. С этим инвариантность
RMSNorm (`rms_widen`) распространяется на линейные блоки grow_width. -/
theorem matmul_widen (m d0 d1 : ℕ) (h : d0 ≤ d1) (W : Fin m → Fin d0 → ℝ) (x : Fin d0 → ℝ)
    (i : Fin m) :
    ∑ k ∈ range d1, embed0 (W i) k * embed0 x k = ∑ j, W i j * x j := by
  have hmul : ∀ k, embed0 (W i) k * embed0 x k = embed0 (fun j => W i j * x j) k := by
    intro k; unfold embed0; by_cases hk : k < d0 <;> simp [hk]
  rw [Finset.sum_congr rfl (fun k _ => hmul k)]
  -- теперь ∑_{<d1} embed0 g k = ∑_{<d0} embed0 g k (члены ≥ d0 нулевые), а ∑_{<d0} = ∑ g
  have hz : ∀ k ∈ range d1, k ∉ range d0 → embed0 (fun j => W i j * x j) k = 0 := by
    intro k _ hk; unfold embed0; rw [dite_eq_right (fun hc => hk (Finset.mem_range.mpr hc))]
  rw [← Finset.sum_subset (fun k hk => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) h)) hz]
  have e3 := Fin.sum_univ_eq_sum_range (n := d0)
    (f := fun k => if h' : k < d0 then W i ⟨k, h'⟩ * x ⟨k, h'⟩ else 0)
  have e4 : (∑ j, W i j * x j)
      = ∑ j : Fin d0, (fun k => if h' : k < d0 then W i ⟨k, h'⟩ * x ⟨k, h'⟩ else 0) ↑j := by
    apply Finset.sum_congr rfl; intro j _; simp
  rw [e4, e3]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 : k < d0 := Finset.mem_range.mp hk
  simp only [embed0, dite_eq_left hk0, dite_eq_left hk0]

section ParentalBuffer

/-! **Родительский буфер: рост, шаг в новых координатах и откат.**
Расширение `embed0` (нули в новых координатах) сохраняет выход (`matmul_widen`).
После шага оптимизатора новые координаты получают веса `δ`; если гейт шага
отклоняет изменение, достаточно обнулить **только новые координаты** — выход
совпадает с исходной моделью. Размерность при этом не возвращается: память
возвращает только полный откат к снимку (нулевые координаты дают нулевой вклад
в выход, но занимают место). -/

/-- Шаг оптимизатора после роста: старые координаты сохраняются, новые получают `δ`. -/
noncomputable def steppedEmbed0 {m d0 k : ℕ} (W : Fin m → Fin d0 → ℝ) (δ : Fin m → Fin k → ℝ)
    (i : Fin m) : Fin (d0 + k) → ℝ := fun j =>
  if h : j.val < d0 then W i ⟨j.val, h⟩ else δ i ⟨j.val - d0, by omega⟩

/-- **Частичный откат** (обнуление только новых координат) возвращает исходный выход. -/
theorem partial_rollback_restores_output {m d0 k : ℕ} (W : Fin m → Fin d0 → ℝ)
    (δ : Fin m → Fin k → ℝ) (x : Fin d0 → ℝ) (i : Fin m) :
    ∑ j, (if j.val < d0 then steppedEmbed0 W δ i j else 0) * embed0 x j.val
      = ∑ j, W i j * x j := by
  rw [Fin.sum_univ_add]
  have h2 : ∀ l : Fin k, (if (Fin.natAdd d0 l).val < d0 then steppedEmbed0 W δ i (Fin.natAdd d0 l) else 0)
      * embed0 x (Fin.natAdd d0 l).val = 0 := by
    intro l; simp
  rw [Finset.sum_eq_zero (fun l _ => h2 l), add_zero]
  simp [steppedEmbed0, embed0]

/-- **Размерность не возвращается частичным откатом**: новая размерность строго больше. -/
theorem partial_rollback_keeps_dimension (d0 k : ℕ) (hk : 0 < k) : d0 < d0 + k := lt_add_of_pos_right d0 hk

end ParentalBuffer

end Hagi.Training.Net2Widen
