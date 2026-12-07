import Hagi.Theory.AutoTransferGate
import Mathlib.LinearAlgebra.Matrix.Permutation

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


section PermCommute

open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **Перестановка коммутирует с любой поэлементной нелинейностью**: для матрицы
перестановки `P = Equiv.Perm.permMatrix ℝ σ` и `f : ℝ → ℝ` (применяемой покоординатно):
`(P · (f ∘ x)) = f ∘ (P · x)`. Поэтому венгерский Re-Basin (`P ∈ S_h`) — единственный вид
выравнивания, который переносит нелинейный FFN (SiLU) **точно**. -/
theorem perm_commutes_pointwise (σ : Equiv.Perm n) (f : ℝ → ℝ) (x : n → ℝ) :
    (Equiv.Perm.permMatrix ℝ σ) *ᵥ (fun i => f (x i)) = fun i => f ((Equiv.Perm.permMatrix ℝ σ *ᵥ x) i) := by
  funext i
  simp [Matrix.mulVec, dotProduct]

/-- **Критерий**: если для матрицы `R` поэлементный квадрат коммутирует с `R` для всех `x`
(`(R x)_i² = (R (x²))_i`), то каждый элемент `R_ij` идемпотентен (`R_ij² = R_ij`,
т.е. `R_ij ∈ {0, 1}`); вместе с ортогональностью это делает `R` матрицей перестановки.
Поэтому плотная ортогональная калибровка `R ∈ O(h)` (Procrustes) **не может** переносить
нелинейный FFN точно — только `P ∈ S_h`. -/
theorem commute_sq_iff_idempotent_entries (R : Matrix n n ℝ)
    (h : ∀ x : n → ℝ, ∀ i, ((R *ᵥ x) i) ^ 2 = (R *ᵥ (fun j => (x j) ^ 2)) i) (i j : n) :
    R i j ^ 2 = R i j := by
  classical
  have h1 := h (Pi.single j (1 : ℝ)) i
  have hs : (R *ᵥ (Pi.single j (1 : ℝ))) i = R i j := by
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hnj
      exact absurd (Finset.mem_univ j) hnj
  have hs2 : (R *ᵥ (fun k => ((Pi.single j (1 : ℝ) : n → ℝ) k) ^ 2)) i = R i j := by
    have : (fun k => ((Pi.single j (1 : ℝ) : n → ℝ) k) ^ 2) = Pi.single j (1 : ℝ) := by
      funext k
      simp [Pi.single_apply]
    rw [this, hs]
  rw [hs, hs2] at h1
  exact h1

/-- **Ортогональная матрица с идемпотентными элементами — перестановка**: если
`R Rᵀ = 1` и `∀ i j, R i j ^ 2 = R i j`, то `R = Equiv.Perm.permMatrix ℝ σ` для некоторой `σ`
(каждая строка содержит ровно одну единицу — сумма квадратов по строке равна 1;
инъективность `σ` — из ортогональности столбцов). -/
theorem orthogonal_idempotent_is_perm (R : Matrix n n ℝ) (hR : R * Rᵀ = 1)
    (hid : ∀ i j, R i j ^ 2 = R i j) :
    ∃ σ : Equiv.Perm n, R = Equiv.Perm.permMatrix ℝ σ := by
  classical
  have h01 : ∀ i j, R i j = 0 ∨ R i j = 1 := by
    intro i j
    have h := hid i j
    have h' : R i j * (R i j - 1) = 0 := by
      calc R i j * (R i j - 1) = R i j * R i j - R i j := by ring
        _ = 0 := by rw [← sq, h]; ring
    rcases mul_eq_zero.1 h' with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  have hdiag : ∀ i, ∑ j, R i j * R i j = 1 := by
    intro i
    have h : (R * Rᵀ) i i = (1 : Matrix n n ℝ) i i := by rw [hR]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
    simpa using h
  have hrow : ∀ i, ∃! j, R i j = 1 := by
    intro i
    have hsum : ∑ j, (if R i j = 1 then (1:ℝ) else 0) = 1 := by
      calc ∑ j, (if R i j = 1 then (1:ℝ) else 0) = ∑ j, R i j * R i j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rcases h01 i j with h | h
            · rw [h]; simp
            · rw [h]; simp
        _ = 1 := hdiag i
    have hex : ∃ j, R i j = 1 := by
      by_contra hnone
      push_neg at hnone
      have h0 : ∑ j, (if R i j = 1 then (1:ℝ) else 0) = 0 :=
        Finset.sum_eq_zero (fun j _ => by simp [hnone j])
      rw [hsum] at h0
      exact absurd h0 (by norm_num)
    obtain ⟨j₀, hj₀⟩ := hex
    refine ⟨j₀, hj₀, fun j hj => ?_⟩
    by_contra hne
    have hnn : ∀ k ∈ Finset.univ, 0 ≤ (if R i k = 1 then (1:ℝ) else 0) := fun k _ => by split <;> simp
    have h2 : (2:ℝ) ≤ ∑ k ∈ ({j₀, j} : Finset n), (if R i k = 1 then (1:ℝ) else 0) := by
      rw [Finset.sum_insert (by simp [Ne.symm hne]), Finset.sum_singleton, if_pos hj₀, if_pos hj]
      norm_num
    have hle : ∑ k ∈ ({j₀, j} : Finset n), (if R i k = 1 then (1:ℝ) else 0) ≤
        ∑ k, (if R i k = 1 then (1:ℝ) else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun k _ => Finset.mem_univ k) (fun k _ _ => by split <;> simp)
    rw [hsum] at hle
    linarith
  choose! σ hσ using hrow
  have hσinv : Function.Injective σ := by
    intro i₁ i₂ h
    by_contra hne
    have h1 : R i₁ (σ i₁) = 1 := (hσ i₁).1
    have h2 : R i₂ (σ i₁) = 1 := by
      have hh := (hσ i₂).1
      rw [← h] at hh
      exact hh
    have hRT : Rᵀ * R = 1 := (Matrix.mul_eq_one_comm_of_card_eq n n ℝ rfl).1 hR
    have hcol : (∑ i, R i (σ i₁) * R i (σ i₁)) = 1 := by
      have hc : (Rᵀ * R) (σ i₁) (σ i₁) = (1 : Matrix n n ℝ) (σ i₁) (σ i₁) := by rw [hRT]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hc
      simpa using hc
    have hnonneg : ∀ i, 0 ≤ R i (σ i₁) * R i (σ i₁) := fun i => mul_self_nonneg _
    have h2' : (2:ℝ) ≤ ∑ i ∈ ({i₁, i₂} : Finset n), R i (σ i₁) * R i (σ i₁) := by
      rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton, h1, h2]
      norm_num
    have hle : ∑ i ∈ ({i₁, i₂} : Finset n), R i (σ i₁) * R i (σ i₁) ≤
        ∑ i, R i (σ i₁) * R i (σ i₁) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun i _ => Finset.mem_univ i) (fun i _ _ => hnonneg i)
    rw [hcol] at hle
    linarith
  have hsurj : Function.Surjective σ := (Finite.surjective_of_injective hσinv)
  refine ⟨Equiv.ofBijective σ ⟨hσinv, hsurj⟩, ?_⟩
  ext i j
  by_cases hje : j = σ i
  · have h1 : R i j = 1 := by rw [hje]; exact (hσ i).1
    rw [h1]
    simp [Equiv.Perm.permMatrix, Equiv.toPEquiv, hje]
    exact Equiv.ofBijective_apply σ _ i
  · have h0 : R i j = 0 := by
      rcases h01 i j with h | h
      · exact h
      · exact absurd ((hσ i).2 j h) hje
    rw [h0]
    simp [Equiv.Perm.permMatrix, Equiv.toPEquiv, hje]
    exact Ne.symm hje

end PermCommute

section MergeAligned

/-- **Merger двух FFN-веток после permutation-выравнивания — точный.** FFN
`f(x) = W2 · φ(W1 x)` с покомпонентной φ. Если ветка b выровнена перестановкой σ:
`Wb1 = P σ · Wa1` и `Wb2 = Wa2 · (P σ)ᵀ`, то `f_a = f_b` точно, и усреднение весов
`(Wa + Wb)/2` (после обратного выравнивания) даёт ту же функцию — ошибка слияния 0.
Без выравнивания (`orthogonal_idempotent_is_perm`) плотная ортогональная калибровка
не переносит нелинейность — merger допустим только через `P ∈ S_h` (Hungarian). -/
theorem merge_perm_aligned_exact {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (φ : ℝ → ℝ) (Wa1 : Matrix β α ℝ) (Wa2 : Matrix α β ℝ) (σ : Equiv.Perm β)
    (Wb1 : Matrix β α ℝ) (Wb2 : Matrix α β ℝ)
    (h1 : Wb1 = (Equiv.Perm.permMatrix ℝ σ) * Wa1)
    (h2 : Wb2 = Wa2 * Matrix.transpose (Equiv.Perm.permMatrix ℝ σ))
    (x : α → ℝ) :
    Matrix.mulVec Wb2 (fun j => φ (Matrix.mulVec Wb1 x j))
      = Matrix.mulVec Wa2 (fun j => φ (Matrix.mulVec Wa1 x j)) := by
  have hPap (i j : β) : (Equiv.Perm.permMatrix ℝ σ) i j = if σ i = j then 1 else 0 := by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  have hPT : Matrix.transpose (Equiv.Perm.permMatrix ℝ σ) * (Equiv.Perm.permMatrix ℝ σ) = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hPap, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single (Equiv.symm σ i)]
      · simp
      · intro b _ hb
        rw [if_neg (fun h => hb (Equiv.symm_apply_apply σ b ▸ congrArg (Equiv.symm σ) h))]
        ring
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hz : ∀ x, (if σ x = j then (if σ x = i then (1:ℝ) else 0) else 0) = 0 := by
        intro x; by_cases hx : σ x = j
        · by_cases hx2 : σ x = i
          · exact absurd (hx.symm.trans hx2).symm hij
          · simp [hx2]
        · simp [hx]
      simp [hz]
      exact hij
  rw [h1, h2]
  have hcomm := perm_commutes_pointwise σ φ (Matrix.mulVec Wa1 x)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hcomm, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, hPT, Matrix.mul_one]

end MergeAligned

end Hagi.Theory.ProcrustesTransfer
