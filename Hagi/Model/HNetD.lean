/-
Copyright (c) 2026 HAGI project. All rights reserved.
-/
import Hagi.Model.HNet2

/-!
# D-уровневая иерархия: экспоненциальное сжатие позиций при линейной памяти узлов

Обобщение `Hagi.Model.HNet2.hier2Positions` (`T / r1 / r2`) на произвольную глубину
`D` (по мотивам arXiv:2603.20396 §3.6: в MathLib обёрнутая длина на узел почти
постоянна по глубинам 0–300, а развёрнутая растёт экспоненциально).

* `hierDPositions T r = T / Π_{ℓ < D} r ℓ` — позиции главной сети после `D` стадий.
* `hierD_positions_le` — при `r ℓ ≥ r_min ≥ 1` позиции `≤ T / r_min^D`: сжатие
  экспоненциально по глубине.
* `hierD_memory_le` — суммарное число узлов всех уровней `Σ_{d ≤ D} T / Π_{ℓ < d} r ℓ`
  ограничено `T · (1 + 1/r_min + …)`; при `r_min > 1` — `≤ T · r_min / (r_min − 1)`:
  память словаря/узлов линейна по `T` и **не растёт с `D`**.
-/

namespace Hagi.Model.HNetD

/-- Позиции главной сети после `D` стадий с коэффициентами `r : ℕ → ℝ`. -/
noncomputable def hierDPositions (T : ℝ) (r : ℕ → ℝ) (D : ℕ) : ℝ :=
  T / ∏ ℓ ∈ Finset.range D, r ℓ

/-- Число узлов уровня `d` (до сжатия на уровне `d`): `T / Π_{ℓ < d} r ℓ`. -/
noncomputable def levelNodes (T : ℝ) (r : ℕ → ℝ) (d : ℕ) : ℝ :=
  T / ∏ ℓ ∈ Finset.range d, r ℓ

/-- Суммарная память узлов всех уровней `0..D`. -/
noncomputable def hierDMemory (T : ℝ) (r : ℕ → ℝ) (D : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (D + 1), levelNodes T r d

theorem prod_ge (r : ℕ → ℝ) (rmin : ℝ) (hr : ∀ ℓ, rmin ≤ r ℓ) (hrmin : 1 ≤ rmin) (D : ℕ) :
    rmin ^ D ≤ ∏ ℓ ∈ Finset.range D, r ℓ := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.prod_range_succ, pow_succ]
    exact mul_le_mul ih (hr D) (by linarith [hrmin, hr D]) (Finset.prod_nonneg (fun ℓ _ => by linarith [hrmin, hr ℓ]))

/-- **Экспоненциальное сжатие по глубине**: при `r ℓ ≥ r_min ≥ 1` позиции главной
сети `≤ T / r_min^D`. -/
theorem hierD_positions_le (T : ℝ) (r : ℕ → ℝ) (rmin : ℝ)
    (hT : 0 ≤ T) (hr : ∀ ℓ, rmin ≤ r ℓ) (hrmin : 1 ≤ rmin) (D : ℕ) :
    hierDPositions T r D ≤ T / rmin ^ D := by
  unfold hierDPositions
  have hpos : (0 : ℝ) < ∏ ℓ ∈ Finset.range D, r ℓ :=
    Finset.prod_pos (fun ℓ _ => lt_of_lt_of_le (by linarith) (hr ℓ))
  rw [div_le_div_iff₀ hpos (pow_pos (by linarith) D)]
  exact mul_le_mul_of_nonneg_left (prod_ge r rmin hr hrmin D) hT

/-- Каждое слагаемое памяти уровня `d` ограничено `T / rmin^d`. -/
theorem levelNodes_le (T : ℝ) (r : ℕ → ℝ) (rmin : ℝ)
    (hT : 0 ≤ T) (hr : ∀ ℓ, rmin ≤ r ℓ) (hrmin : 1 ≤ rmin) (d : ℕ) :
    levelNodes T r d ≤ T / rmin ^ d := by
  unfold levelNodes
  have hpos : (0 : ℝ) < ∏ ℓ ∈ Finset.range d, r ℓ :=
    Finset.prod_pos (fun ℓ _ => lt_of_lt_of_le (by linarith) (hr ℓ))
  rw [div_le_div_iff₀ hpos (pow_pos (by linarith) d)]
  exact mul_le_mul_of_nonneg_left (prod_ge r rmin hr hrmin d) hT

/-- **Линейная память по `T`, не зависящая от глубины**: при `r_min > 1`
`Σ_{d ≤ D} T / rmin^d ≤ T · rmin / (rmin − 1)` (сумма геометрической прогрессии). -/
theorem hierD_memory_le (T : ℝ) (r : ℕ → ℝ) (rmin : ℝ)
    (hT : 0 ≤ T) (hr : ∀ ℓ, rmin ≤ r ℓ) (hrmin : 1 < rmin) (D : ℕ) :
    hierDMemory T r D ≤ T * rmin / (rmin - 1) := by
  have hr0 : rmin ≠ (0 : ℝ) := by positivity
  have hpos : (0 : ℝ) < rmin - 1 := by linarith
  have hlt : (1 / rmin : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hle : (1 / rmin : ℝ) ^ (D + 1) ≤ 1 := pow_le_one₀ (by positivity) hlt.le
  have hne : (1 / rmin : ℝ) ≠ 1 := by
    intro h
    have h2 : (1 : ℝ) = rmin := (div_eq_one_iff_eq hr0).mp h
    linarith
  have hsum : (∑ d ∈ Finset.range (D + 1), (1 / rmin : ℝ) ^ d) ≤ rmin / (rmin - 1) := by
    rw [geom_sum_eq hne]
    have hsign : ((1 / rmin : ℝ) ^ (D + 1) - 1) / (1 / rmin - 1)
        = (1 - (1 / rmin : ℝ) ^ (D + 1)) / (1 - 1 / rmin) := by
      rw [div_eq_div_iff (by intro h; exact hne (sub_eq_zero.mp h))
        (by intro h; exact hne (sub_eq_zero.mp h).symm)]
      ring
    rw [hsign, div_le_div_iff₀ (by linarith) hpos]
    have hbound : (1 - (1 / rmin : ℝ) ^ (D + 1)) * (rmin - 1) ≤ (rmin - 1) :=
      calc (1 - (1 / rmin : ℝ) ^ (D + 1)) * (rmin - 1) ≤ 1 * (rmin - 1) :=
            mul_le_mul_of_nonneg_right (sub_le_self 1 (pow_nonneg (by positivity) _)) hpos.le
        _ = rmin - 1 := one_mul _
    have hkey2 : (rmin - 1) ≤ rmin * (1 - 1 / rmin) := by
      have hrm : rmin * (1 - 1 / rmin) = rmin - 1 := by
        rw [mul_sub, mul_one, div_eq_mul_inv, one_mul, mul_inv_cancel₀ hr0]
      rw [hrm]
    exact le_trans hbound hkey2
  have hterm : ∀ d ∈ Finset.range (D + 1), T / rmin ^ d = T * (1 / rmin : ℝ) ^ d := by
    intro d _
    rw [one_div_pow, one_div, div_eq_mul_inv]
  unfold hierDMemory
  calc (∑ d ∈ Finset.range (D + 1), levelNodes T r d)
      ≤ (∑ d ∈ Finset.range (D + 1), T / rmin ^ d) :=
        Finset.sum_le_sum (fun d _ => levelNodes_le T r rmin hT hr (le_of_lt hrmin) d)
    _ = T * ∑ d ∈ Finset.range (D + 1), (1 / rmin : ℝ) ^ d := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun d hd => hterm d hd)
    _ ≤ T * rmin / (rmin - 1) := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hsum hT

section TwoStageFlops

/-- **FLOPs стадии ℓ**: узлы уровня ℓ × stride ℓ (одна свёртка на узел со ядром rℓ). -/
noncomputable def hierDFlops (T : ℝ) (r : ℕ → ℝ) (D : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.range D, levelNodes T r ℓ * r ℓ

/-- **Двухступенчатое сжатие дешевле одного шага с тем же receptive field (HNet2-FFT
r₁ = 4, r₂ = 4 ⇒ T/16).** Для `r = r₁·r₂`, `r₁, r₂ ≥ 2`:
`r₁ + r₂/r₁ ≤ r₁·r₂` — стоимость двух стадий `T·(r₁ + r₂/r₁)` против `T·r₁r₂` для одной.
При r₁ = r₂ = 4: `5T` против `16T` (3.2×); равенство только при r₁ = r₂ = 2. -/
theorem two_stage_cheaper (r₁ r₂ : ℝ) (h1 : 2 ≤ r₁) (h2 : 2 ≤ r₂) :
    r₁ + r₂ / r₁ ≤ r₁ * r₂ := by
  have h1' : 0 < r₁ := lt_of_lt_of_le zero_lt_two h1
  have hnum : r₁ ^ 2 + r₂ ≤ r₁ ^ 2 * r₂ := by
    have h1sq : 1 ≤ r₁ ^ 2 := by nlinarith [sq_nonneg (r₁ - 1)]
    have : r₁ ^ 2 * r₂ - r₂ = (r₁ ^ 2 - 1) * r₂ := by ring
    nlinarith [mul_nonneg (sub_nonneg.2 h1sq) (show 0 ≤ r₂ by linarith)]
  have hlhs : (r₁ + r₂ / r₁) * r₁ = r₁ ^ 2 + r₂ := by field_simp [ne_of_gt h1']
  have h2' : (0:ℝ) ≤ r₂ := by linarith
  have hmul : (r₁ + r₂ / r₁) * r₁ ≤ r₁ * r₂ * r₁ := by
    rw [hlhs]
    nlinarith [hnum, mul_nonneg h1'.le (mul_nonneg h1'.le h2')]
  exact le_of_mul_le_mul_right hmul h1'

/-- **Двухступенчатая стоимость = T·(r₁ + r₂/r₁).** -/
theorem hierDFlops_two_stage (T r₁ r₂ : ℝ) :
    hierDFlops T (fun ℓ => if ℓ = 0 then r₁ else r₂) 2 = T * r₁ + (T / r₁) * r₂ := by
  unfold hierDFlops levelNodes
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [Finset.prod_range_zero, Finset.prod_range_one, div_one, ↓reduceIte, ite_eq_right one_ne_zero]
  ring

end TwoStageFlops


section SparseGate

/-! **C⁰-гейт для разреженного L2.** Жёсткий порог `1[p ≥ 0.5]` разрывен в `p = 0.5`:
бесконечно малое изменение `p_bnd` скачком меняет `rho_sup` (O(1)-скачок, режет `η*` в 12×).
Непрерывная замена `g p = max 0 (2 (p − 1/2))` — Липшиц-2, совпадает по знаку с порогом
(`g p > 0 ⇔ p > 1/2`) и монотонна. -/

/-- Непрерывный гейт разреженности. -/
noncomputable def gateSp (p : ℝ) : ℝ := max 0 (2 * (p - 1 / 2))

/-- **Липшиц-2:** `|g p₁ − g p₂| ≤ 2|p₁ − p₂|`. -/
theorem gateSp_lipschitz (p₁ p₂ : ℝ) : |gateSp p₁ - gateSp p₂| ≤ 2 * |p₁ - p₂| := by
  have hid : ∀ p, gateSp p = |p - 1/2| + (p - 1/2) := by
    intro p; unfold gateSp
    by_cases h : 0 ≤ 2 * (p - 1/2)
    · rw [max_eq_right h, abs_of_nonneg (by linarith)]; ring
    · rw [max_eq_left (by linarith), abs_of_neg (by linarith)]; ring
  rw [hid p₁, hid p₂]
  have hsub : |p₁ - 1/2| - |p₂ - 1/2| ≤ |p₁ - p₂| := by
    have h := abs_sub_abs_le_abs_sub (p₁ - 1/2) (p₂ - 1/2)
    have : |p₁ - 1/2 - (p₂ - 1/2)| = |p₁ - p₂| := by congr 1; ring
    rw [this] at h; exact h
  have hneg : -(|p₁ - p₂|) ≤ |p₁ - 1/2| - |p₂ - 1/2| := by
    have h := abs_sub_abs_le_abs_sub (p₂ - 1/2) (p₁ - 1/2)
    have : |p₂ - 1/2 - (p₁ - 1/2)| = |p₁ - p₂| := by rw [abs_sub_comm]; congr 1; ring
    rw [this] at h; linarith
  have hneg : -(|p₁ - p₂|) ≤ |p₁ - 1/2| - |p₂ - 1/2| := by
    have h := abs_sub_abs_le_abs_sub (p₂ - 1/2) (p₁ - 1/2)
    have : |p₂ - 1/2 - (p₁ - 1/2)| = |p₁ - p₂| := by rw [abs_sub_comm]; congr 1; ring
    rw [this] at h; linarith
  have hp : p₁ - 1/2 - (p₂ - 1/2) = p₁ - p₂ := by ring
  rw [abs_le]
  have htri := abs_add_le (p₁ - p₂) (|p₁ - 1/2| - |p₂ - 1/2|)
  have hmod : |(|p₁ - 1/2| - |p₂ - 1/2|)| ≤ |p₁ - p₂| := abs_le.2 ⟨hneg, hsub⟩
  have hmod' : |p₁ - p₂| + |(|p₁ - 1/2| - |p₂ - 1/2|)| ≤ 2 * |p₁ - p₂| := by linarith
  have htri' := le_trans htri hmod'
  have habsle : |p₁ - p₂ + (|p₁ - 1/2| - |p₂ - 1/2|)| ≤ 2 * |p₁ - p₂| := htri'
  have heq : (|p₁ - 1/2| + (p₁ - 1/2)) - (|p₂ - 1/2| + (p₂ - 1/2)) = (p₁ - p₂) + (|p₁ - 1/2| - |p₂ - 1/2|) := by ring
  constructor
  · rw [heq]; linarith [neg_abs_le (p₁ - p₂), hsub]
  · rw [heq]; exact le_trans (le_abs_self _) habsle

/-- **Знак совпадает с порогом:** `g p > 0 ⇔ p > 1/2`. -/
theorem gateSp_pos_iff (p : ℝ) : 0 < gateSp p ↔ 1 / 2 < p := by
  unfold gateSp
  by_cases h : 2 * (p - 1/2) ≤ 0
  · rw [max_eq_left h]
    constructor <;> intro hh <;> linarith
  · rw [max_eq_right (by linarith)]
    constructor <;> intro hh <;> linarith

/-- **Монотонность.** -/
theorem gateSp_mono (p₁ p₂ : ℝ) (h : p₁ ≤ p₂) : gateSp p₁ ≤ gateSp p₂ := by
  unfold gateSp
  exact max_le_max (le_refl 0) (mul_le_mul_of_nonneg_left (sub_le_sub_right h _) (by norm_num))

/-- **Жёсткий порог разрывен в `1/2`:** нет `δ > 0`, при котором `|p − 1/2| < δ` влечёт
`|f p − f (1/2)| < 1/2` — слева от порога `f = 0`, справа (и в точке) `f = 1`: O(1)-скачок. -/
theorem hard_gate_not_continuousAt :
    ¬ ContinuousAt (fun p : ℝ => if 1 / 2 ≤ p then (1:ℝ) else 0) (1 / 2) := by
  rw [Metric.continuousAt_iff]
  intro h
  obtain ⟨δ, hδ, hδ'⟩ := h (1/2) (by norm_num)
  have hp : dist ((1/2 : ℝ) - δ / 2) (1/2) < δ := by
    rw [Real.dist_eq]
    have hd : ((1/2 : ℝ) - δ / 2) - (1/2) = -(δ / 2) := by ring
    rw [hd, abs_neg, abs_of_pos (by positivity : 0 < δ / 2)]
    linarith
  have hval : (if 1 / 2 ≤ (1/2 : ℝ) - δ / 2 then (1:ℝ) else 0) = 0 := by
    rw [ite_eq_right (by linarith)]
  have hpt : (if 1 / 2 ≤ (1/2 : ℝ) then (1:ℝ) else 0) = 1 := by rw [ite_eq_left le_rfl]
  have := hδ' hp
  rw [hval, hpt, Real.dist_eq] at this
  norm_num at this

end SparseGate

end Hagi.Model.HNetD
