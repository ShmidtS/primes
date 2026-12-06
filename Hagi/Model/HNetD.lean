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

end Hagi.Model.HNetD
