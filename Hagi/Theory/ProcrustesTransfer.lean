import Hagi.Theory.AutoTransferGate

/-!
# ProcrustesTransfer — перенос ключей через Procrustes-выравнивание (Plato's Key)

Перенос вектора ключей `z_A` из домена A в домен B:
`ẑ_B = μ_B + s·R(z_A − μ_A)`, `R` — линейная изометрия (Procrustes), `s` — масштаб.
Формализованы ядра без эмпирических посылок (в `EuclideanSpace ℝ n`,
сдвиги центров — аффинная часть — убираются переходом `u = z_A − μ_A`,
`v = z_B − μ_B`):
* `lsScale` — масштаб наименьших квадратов `s* = ⟪u, v⟫/‖u‖²`;
* `ls_scale_min` — `s*` — единственный минимизатор `s ↦ ‖v − s•u‖²`;
* `ls_residual_nonneg` — минимальная невязка `‖v‖² − ⟪u,v⟫²/‖u‖² ≥ 0` (Бессель);
* `ls_scale_norm_le` — `|s*| ≤ ‖v‖/‖u‖` (Коши–Буняковский): масштаб
  не раздувает норму сильнее отношения норм;
* `procrustes_exact` — если `v = c•u`, то `s* = c` и остаток `0` (идеальный ключ);
* `keySwap_gate_invariant` — гейт `autoGate` (граница `2⟪θ, t⟫ > ‖θ‖²`)
  инвариантен при изометрии: выравнивание ключей изометрией не меняет вердикт;
* `chain_zero_drift` — перенос через hub: при `f_AB = f_HB ∘ f_AH` норма
  невязки через hub равна невязке прямого переноса (нулевой цикл-дрейф).
-/

set_option relaxedAutoImplicit false
set_option linter.style.header false

namespace Hagi.Theory.ProcrustesTransfer

open scoped InnerProductSpace
open Hagi.Theory.AutoTransferGate

variable {n : Type*} [Fintype n]

/-- Масштаб наименьших квадратов `s* = ⟪u, v⟫/‖u‖²`. -/
noncomputable def lsScale (u v : EuclideanSpace ℝ n) : ℝ :=
  ⟪u, v⟫_ℝ / ‖u‖ ^ 2

/-- Невязка переноса при масштабе `s`. -/
noncomputable def lsResidual (u v : EuclideanSpace ℝ n) (s : ℝ) : ℝ :=
  ‖v - s • u‖ ^ 2

theorem norm_sq_pos {u : EuclideanSpace ℝ n} (hu : u ≠ 0) : (0 : ℝ) < ‖u‖ ^ 2 :=
  sq_pos_of_pos ((norm_pos_iff).mpr hu)

theorem residual_expand (u v : EuclideanSpace ℝ n) (s : ℝ) :
    lsResidual u v s = ‖v‖ ^ 2 - 2 * s * ⟪u, v⟫_ℝ + s ^ 2 * ‖u‖ ^ 2 := by
  unfold lsResidual
  rw [← real_inner_self_eq_norm_sq (v - s • u)]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, conj_trivial]
  rw [real_inner_comm v u]
  ring

theorem residual_min_value (u v : EuclideanSpace ℝ n) (hu : u ≠ 0) :
    lsResidual u v (lsScale u v) = ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 / ‖u‖ ^ 2 := by
  have h := norm_sq_pos hu
  rw [residual_expand]
  unfold lsScale
  field_simp [h.ne']
  ring

/-- **`s*` — единственный минимизатор**. -/
theorem ls_scale_min (u v : EuclideanSpace ℝ n) (hu : u ≠ 0) (s : ℝ) :
    lsResidual u v (lsScale u v) ≤ lsResidual u v s
      ∧ (lsResidual u v (lsScale u v) = lsResidual u v s ↔ s = lsScale u v) := by
  have h := norm_sq_pos hu
  have hdiff : lsResidual u v s - lsResidual u v (lsScale u v)
      = (s - lsScale u v) ^ 2 * ‖u‖ ^ 2 := by
    rw [residual_expand, residual_min_value u v hu]
    unfold lsScale
    field_simp [h.ne']
    ring
  constructor
  · have hsq : (0 : ℝ) ≤ (s - lsScale u v) ^ 2 * ‖u‖ ^ 2 :=
      mul_nonneg (sq_nonneg _) h.le
    linarith
  · constructor
    · intro heq
      have hz : (s - lsScale u v) ^ 2 * ‖u‖ ^ 2 = 0 := by linarith
      have hz' : (s - lsScale u v) ^ 2 = 0 := (mul_eq_zero.mp hz).resolve_right h.ne'
      linarith [sq_eq_zero_iff.mp hz']
    · rintro rfl; rfl

/-- **Минимальная невязка `≥ 0`** (Бессель). -/
theorem ls_residual_nonneg (u v : EuclideanSpace ℝ n) :
    (0 : ℝ) ≤ ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 / ‖u‖ ^ 2 := by
  rcases eq_or_ne u 0 with h | h
  · subst h; simp
  · have hnorm := norm_sq_pos h
    have hcauchy := abs_real_inner_le_norm u v
    have hsq : ⟪u, v⟫_ℝ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
      have ha : ⟪u, v⟫_ℝ ^ 2 = |⟪u, v⟫_ℝ| ^ 2 := (sq_abs _).symm
      rw [ha]
      exact (sq_le_sq₀ (by positivity : (0:ℝ) ≤ |⟪u, v⟫_ℝ|) (by positivity : (0:ℝ) ≤ ‖u‖ * ‖v‖)).mpr hcauchy
    have hprod : (‖u‖ * ‖v‖) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by ring
    rw [hprod] at hsq
    have := div_le_div_of_nonneg_right hsq hnorm.le
    rw [mul_div_cancel_left₀ _ hnorm.ne'] at this
    linarith

/-- **`|s*| ≤ ‖v‖/‖u‖`**: масштаб не раздувает норму сильнее отношения норм. -/
theorem ls_scale_norm_le (u v : EuclideanSpace ℝ n) (hu : u ≠ 0) :
    |lsScale u v| ≤ ‖v‖ / ‖u‖ := by
  have hun' : (0 : ℝ) < ‖u‖ := (norm_pos_iff).mpr hu
  have hn2 : (0 : ℝ) < ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖u‖]
  have hn : ‖u‖ ^ 2 = ‖u‖ * ‖u‖ := by ring
  have hcauchy := abs_real_inner_le_norm u v
  have hc := abs_le.mp hcauchy
  have hc1 : -(‖u‖ * ‖v‖) ≤ ⟪u, v⟫_ℝ := hc.1
  have hc2 : ⟪u, v⟫_ℝ ≤ ‖u‖ * ‖v‖ := hc.2
  have hdiv : ⟪u, v⟫_ℝ / ‖u‖ ^ 2 * ‖u‖ = ⟪u, v⟫_ℝ / ‖u‖ := by
    field_simp [hun'.ne']
  have hn0 : (0 : ℝ) ≤ ‖u‖ * (‖v‖ * ‖u‖) := by positivity
  have h1 : ⟪u, v⟫_ℝ / ‖u‖ ^ 2 ≤ ‖v‖ / ‖u‖ := by
    have h' : ⟪u, v⟫_ℝ * ‖u‖ ≤ (‖u‖ * ‖v‖) * ‖u‖ :=
      mul_le_mul_of_nonneg_right hc2 (norm_nonneg u)
    rw [le_div_iff₀ hun']
    calc ⟪u, v⟫_ℝ / ‖u‖ ^ 2 * ‖u‖ = ⟪u, v⟫_ℝ / ‖u‖ := hdiv
      _ ≤ ‖v‖ := by
          rw [div_le_iff₀ hun']
          have : (0:ℝ) ≤ ‖u‖ * (‖v‖ * ‖u‖) := hn0
          nlinarith
  have h2 : -(‖v‖ / ‖u‖) ≤ ⟪u, v⟫_ℝ / ‖u‖ ^ 2 := by
    have h' : -(‖u‖ * ‖v‖) * ‖u‖ ≤ ⟪u, v⟫_ℝ * ‖u‖ :=
      mul_le_mul_of_nonneg_right hc1 (norm_nonneg u)
    have he : -(‖v‖ / ‖u‖) = (-(‖v‖)) / ‖u‖ := (neg_div _ _).symm
    rw [he, hn]
    apply (le_div_iff₀ (by positivity : (0:ℝ) < ‖u‖ * ‖u‖)).mpr
    have hn0' : (0:ℝ) ≤ ‖u‖ * (‖v‖ * ‖u‖) := hn0
    have h' : -(‖u‖ * ‖v‖) * ‖u‖ ≤ ⟪u, v⟫_ℝ * ‖u‖ :=
      mul_le_mul_of_nonneg_right hc1 (norm_nonneg u)
    field_simp [hun'.ne']
    nlinarith
  unfold lsScale
  exact abs_le.mpr ⟨h2, h1⟩

/-- **Идеальный ключ**: если `v = c•u`, то `s* = c` и невязка `0`. -/
theorem procrustes_exact (u : EuclideanSpace ℝ n) (hu : u ≠ 0) (c : ℝ) :
    lsScale u (c • u) = c ∧ lsResidual u (c • u) (lsScale u (c • u)) = 0 := by
  have hn2 : ‖u‖ ^ 2 ≠ 0 := (norm_sq_pos hu).ne'
  have hn : ‖u‖ ^ 2 = ⟪u, u⟫_ℝ := (real_inner_self_eq_norm_sq u).symm
  have hi : ⟪u, c • u⟫_ℝ = c * ⟪u, u⟫_ℝ := by rw [real_inner_smul_right]
  have hcn : ‖c • u‖ ^ 2 = c ^ 2 * ⟪u, u⟫_ℝ := by
    rw [norm_smul, Real.norm_eq_abs, ← hn]
    have := sq_abs c
    nlinarith
  constructor
  · unfold lsScale
    rw [hi, hn]
    field_simp [hn2]
  · rw [residual_min_value u (c • u) hu, hi, hcn, hn]
    field_simp [hn2]
    ring

set_option maxHeartbeats 1000000 in
/-- **Гейт инвариантен при изометрии**. -/
theorem keySwap_gate_invariant (η : ℝ) (hη : |1 - 2 * η| > 0) (k : ℕ)
    (f : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n)
    (θ t : EuclideanSpace ℝ n) :
    autoGate η k (f t) (f θ) = autoGate η k t θ := by
  have hkey : 2 * ⟪f θ, f t⟫_ℝ > ‖f θ‖ ^ 2 ↔ 2 * ⟪θ, t⟫_ℝ > ‖θ‖ ^ 2 := by
    rw [f.inner_map_map, f.norm_map]
  have hw : autoGate η k (f t) (f θ) = TransferChoice.warm ↔
      2 * ⟪θ, t⟫_ℝ > ‖θ‖ ^ 2 := by
    rw [gate_char η hη k (f t) (f θ), hkey]
  cases h1 : autoGate η k t θ with
  | warm =>
      have := (gate_char η hη k t θ).mp h1
      rw [hw.mpr this]
  | cold =>
      have hn : ¬ (2 * ⟪θ, t⟫_ℝ > ‖θ‖ ^ 2) := fun hc =>
        absurd ((gate_char η hη k t θ).mpr hc) (by rw [h1]; simp)
      cases h2 : autoGate η k (f t) (f θ) with
      | warm => exact absurd (hw.mp h2) hn
      | cold => rfl

/-- **Нулевой цикл-дрейф через hub**: если `f_AB = f_HB ∘ f_AH`, то невязка переноса
`z_B − f_AB z_A` равна невязке через hub `z_B − f_HB (f_AH z_A)`. -/
theorem chain_zero_drift (fAB fHB fAH : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n)
    (hcomp : ∀ z, fAB z = fHB (fAH z)) (zA zB : EuclideanSpace ℝ n) :
    ‖zB - fAB zA‖ = ‖zB - fHB (fAH zA)‖ := by
  rw [hcomp zA]

end Hagi.Theory.ProcrustesTransfer
