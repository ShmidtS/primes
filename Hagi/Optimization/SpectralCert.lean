/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Hagi.Core.FrobOuter

/-!
# SpectralCert — сертифицированная граница спектральной нормы (`s_cert`, hagi_opt v3.3)

`σ_max(X) ≤ s_cert(X) = ‖XXᵀ‖_F^{1/2}` — оценка сверху, бесплатная из уже посчитанной
`A = XXᵀ` (v3.3: `Min(1, √(‖X‖₁‖X‖∞), ‖XXᵀ‖_F^{1/2})`; здесь формализована XXᵀ-часть).
- `frob_sq_XtX`: `‖XᵀX‖_F = ‖XXᵀ‖_F` (trace-цикличность).
- `l2_apply_le_frobXXt`: `‖X v‖² ≤ ‖XXᵀ‖_F · ‖v‖²` (Коши–Шварц на парах `(j,k)`).
- `sCert_bound`: `‖Xv‖² ≤ s_cert²·‖v‖²`, `sCert = √‖XXᵀ‖_F`.
- `frobXXt_le_frobSq`: `‖XXᵀ‖_F ≤ ‖X‖_F²` ⇒ `s_cert ≤ ‖X‖_F` — XXᵀ-граница не слабее
  фробениусовой (`frobSubord`), и строго уточняет её при `‖X‖_F > 1`.
-/

open Matrix Finset

namespace Hagi.Optimization.SpectralCert

variable {m n : ℕ}

/-- Квадрат нормы Фробениуса матрицы `XXᵀ`: `Σ_ij ((X·Xᵀ)_{ij})²`. -/
noncomputable def normSqXXt (X : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, (X * Xᵀ) i j ^ 2

/-- `‖XXᵀ‖_F = √(Σ (XXᵀ)²)` — норма Фробениуса матрицы `XXᵀ`. -/
noncomputable def frobXXt (X : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt (normSqXXt X)

/-- `s_cert = ‖XXᵀ‖_F^{1/2}` — сертифицированная верхняя граница `σ_max(X)` (hagi_opt v3.3). -/
noncomputable def sCert (X : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt (frobXXt X)

lemma normSqXXt_nonneg (X : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ normSqXXt X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `‖Xv‖² = Σ_{jk} (XᵀX)_{jk} v_j v_k` — квадратичная форма от `XᵀX`. -/
lemma dot_mulVec_eq (X : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    (X *ᵥ v) ⬝ᵥ (X *ᵥ v) = ∑ j, ∑ k, (Xᵀ * X) j k * v j * v k := by
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
  -- теперь обе части — тройные суммы; переставим
  have h1 : ∀ i : Fin m,
      (∑ j, X i j * v j) * (∑ k, X i k * v k)
        = ∑ j, ∑ k, (X i j * v j) * (X i k * v k) := by
    intro i
    rw [Finset.sum_mul_sum]
  simp only [h1]
  -- Σ_i Σ_j Σ_k ... = Σ_j Σ_k Σ_i ...
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => by ring)


/-- Норма Фробениуса `XᵀX` равна норме Фробениуса `XXᵀ` (trace-цикличность). -/
lemma frob_sq_XtX (X : Matrix (Fin m) (Fin n) ℝ) :
    (∑ j, ∑ k, (Xᵀ * X) j k ^ 2) = normSqXXt X := by
  have htr : ∀ (A : Matrix (Fin n) (Fin n) ℝ),
      (Aᵀ * A).trace = ∑ j, ∑ k, A j k ^ 2 := by
    intro A
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ =>
      Finset.sum_congr rfl (fun k _ => by ring))
  have htr2 : ∀ (B : Matrix (Fin m) (Fin m) ℝ), Bᵀ = B →
      (B * B).trace = ∑ i, ∑ l, B i l ^ 2 := by
    intro B hB
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_congr rfl (fun l _ => ?_)
    have hsymm : B l i = B i l := by
      have h2 := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M l i) hB
      simpa using h2.symm
    rw [hsymm]
    ring
  rw [← htr (Xᵀ * X)]
  have hs : (Xᵀ * X)ᵀ * (Xᵀ * X) = Xᵀ * (X * Xᵀ) * X := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hs]
  have hcyc := Matrix.trace_mul_cycle (Xᵀ) (X * Xᵀ) (X)
  -- trace (Xᵀ * B * X) = trace (X * Xᵀ * B)
  rw [show Xᵀ * (X * Xᵀ) * X = Xᵀ * (X * Xᵀ) * X from rfl] at *
  have : (Xᵀ * (X * Xᵀ) * X).trace = ((X * Xᵀ) * (X * Xᵀ)).trace := by
    have hcyc2 := Matrix.trace_mul_cycle (Xᵀ) (X * Xᵀ) (X)
    simpa only [Matrix.mul_assoc] using hcyc2
  rw [this]
  have hBsymm : (X * Xᵀ)ᵀ = X * Xᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  exact htr2 (X * Xᵀ) hBsymm


/-- **s_cert-граница (hagi_opt v3.3)**: `‖X v‖² ≤ ‖XXᵀ‖_F · ‖v‖²`, где
    `‖XXᵀ‖_F = √(Σ (XXᵀ)²)`. Доказано через `⟨XᵀX, v vᵀ⟩_F ≤ ‖XᵀX‖_F ‖v vᵀ‖_F`
    (Коши–Шварц на парах `(j,k)`) и `frob_sq_XtX`. -/
theorem l2_apply_le_frobXXt (X : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    (X *ᵥ v) ⬝ᵥ (X *ᵥ v) ≤ frobXXt X * (v ⬝ᵥ v) := by
  have hPnonneg : 0 ≤ (X *ᵥ v) ⬝ᵥ (X *ᵥ v) := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hvv : 0 ≤ v ⬝ᵥ v := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
  rw [dot_mulVec_eq]
  have hprod : ∑ j, ∑ k, (Xᵀ * X) j k * v j * v k
      = ∑ p : Fin n × Fin n, (Xᵀ * X) p.1 p.2 * (v p.1 * v p.2) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))
  rw [hprod]
  set P : ℝ := ∑ p : Fin n × Fin n, (Xᵀ * X) p.1 p.2 * (v p.1 * v p.2) with hPdef
  have hPnn : 0 ≤ P := by
    rw [← hprod, ← dot_mulVec_eq]
    exact hPnonneg
  have hcs := sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
    (fun p : Fin n × Fin n => (Xᵀ * X) p.1 p.2) (fun p => v p.1 * v p.2)
  have hsumf : ∑ p : Fin n × Fin n, ((Xᵀ * X) p.1 p.2) ^ 2 = normSqXXt X := by
    rw [Fintype.sum_prod_type]
    exact frob_sq_XtX X
  have hsumg : ∑ p : Fin n × Fin n, (v p.1 * v p.2) ^ 2 = (v ⬝ᵥ v) ^ 2 := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ j : Fin n, ∑ k : Fin n, (v j * v k) ^ 2
        = v j ^ 2 * ∑ k : Fin n, v k ^ 2 := by
      intro j
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    simp only [h1, ← Finset.sum_mul]
    rw [show v ⬝ᵥ v = ∑ j, v j ^ 2 from by
      simp only [dotProduct]
      exact Finset.sum_congr rfl (fun j _ => by ring)]
    ring
  have hle : P ^ 2 ≤ normSqXXt X * (v ⬝ᵥ v) ^ 2 := by
    rw [← hsumf, ← hsumg]
    have hP : P = ∑ p : Fin n × Fin n, (Xᵀ * X) p.1 p.2 * (v p.1 * v p.2) := hPdef
    rw [hP]
    exact hcs
  rw [show frobXXt X * (v ⬝ᵥ v) = Real.sqrt (normSqXXt X) * (v ⬝ᵥ v) from rfl]
  have hsq : Real.sqrt (normSqXXt X) * (v ⬝ᵥ v)
      = Real.sqrt (normSqXXt X * (v ⬝ᵥ v) ^ 2) := by
    rw [Real.sqrt_mul (normSqXXt_nonneg X), Real.sqrt_sq hvv]
  rw [hsq, ← Real.sqrt_sq hPnn]
  apply Real.sqrt_le_sqrt
  exact hle

/-- **s_cert — сертифицированная граница**: `‖Xv‖² ≤ s_cert²·‖v‖²` при
    `s_cert = ‖XXᵀ‖_F^{1/2}` (`sCert`). -/
theorem sCert_bound (X : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    (X *ᵥ v) ⬝ᵥ (X *ᵥ v) ≤ (sCert X) ^ 2 * (v ⬝ᵥ v) := by
  have h2 : (sCert X) ^ 2 = frobXXt X := by
    unfold sCert frobXXt
    rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
  rw [h2]
  exact l2_apply_le_frobXXt X v


/-- **`s_cert ≤ ‖X‖_F`**: `‖XXᵀ‖_F ≤ ‖X‖_F²` (Коши–Шварц по парам `(i,l)`), откуда
    `frobXXt X ≤ frobSq X`, т.е. `s_cert ≤ √‖X‖_F² = ‖X‖_F` — XXᵀ-граница не слабее
    обычной фробениусовой (и строго её уточняет при `‖X‖_F > 1`). -/
theorem frobXXt_le_frobSq (X : Matrix (Fin m) (Fin n) ℝ) :
    frobXXt X ≤ Hagi.Core.frobSq X := by
  have hCS : ∀ i l : Fin m,
      ((X * Xᵀ) i l) ^ 2
        ≤ (∑ j : Fin n, X i j ^ 2) * (∑ j : Fin n, X l j ^ 2) := by
    intro i l
    have h := sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun j => X i j) (fun j => X l j)
    have hmul : (X * Xᵀ) i l = ∑ j : Fin n, X i j * X l j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [hmul]
    exact h
  have hsum : normSqXXt X ≤ (Hagi.Core.frobSq X) ^ 2 := by
    have h1 : normSqXXt X ≤ ∑ i : Fin m, ∑ l : Fin m,
        (∑ j : Fin n, X i j ^ 2) * (∑ j : Fin n, X l j ^ 2) := by
      unfold normSqXXt
      exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun l _ => hCS i l))
    have h2 : ∑ i : Fin m, ∑ l : Fin m,
        (∑ j : Fin n, X i j ^ 2) * (∑ j : Fin n, X l j ^ 2)
          = (∑ i : Fin m, ∑ j : Fin n, X i j ^ 2)
            * (∑ i : Fin m, ∑ j : Fin n, X i j ^ 2) := by
      have inner : ∀ i : Fin m, ∑ l : Fin m, (∑ j, X i j ^ 2) * (∑ j, X l j ^ 2)
          = (∑ j, X i j ^ 2) * (∑ l : Fin m, ∑ j, X l j ^ 2) := by
        intro i
        rw [Finset.mul_sum]
      simp only [inner]
      rw [← Finset.sum_mul]
    rw [h2] at h1
    simpa [sq, Hagi.Core.frobSq] using h1
  have h0 : 0 ≤ normSqXXt X := normSqXXt_nonneg X
  have hfs : 0 ≤ Hagi.Core.frobSq X := Hagi.Core.frobSq_nonneg X
  rw [frobXXt, ← Real.sqrt_sq hfs]
  exact Real.sqrt_le_sqrt hsum


/-- **Взвешенное Коши–Шварц**: `(Σ a_j |v_j|)² ≤ (Σ a_j)(Σ a_j v_j²)` при `a_j ≥ 0`. -/
lemma weighted_cs (a : Fin n → ℝ) (v : Fin n → ℝ) (ha : ∀ j, 0 ≤ a j) :
    (∑ j, a j * |v j|) ^ 2 ≤ (∑ j, a j) * (∑ j, a j * v j ^ 2) := by
  have h := sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun j => Real.sqrt (a j)) (fun j => Real.sqrt (a j) * |v j|)
  have h1 : ∀ j, Real.sqrt (a j) * (Real.sqrt (a j) * |v j|) = a j * |v j| := by
    intro j
    rw [← mul_assoc, Real.mul_self_sqrt (ha j)]
  have h2 : ∀ j, (Real.sqrt (a j) * |v j|) ^ 2 = a j * v j ^ 2 := by
    intro j
    rw [mul_pow, Real.sq_sqrt (ha j), sq_abs]
  have h3 : ∀ j, (Real.sqrt (a j)) ^ 2 = a j := fun j => Real.sq_sqrt (ha j)
  simp only [h1, h2, h3] at h
  exact h

/-- **Гёльдер-граница (‖X‖₁‖X‖∞)**: если суммы модулей по строкам ≤ `r` и по столбцам ≤ `c`,
    то `‖Xv‖² ≤ r·c·‖v‖²`. Это вторая ветка `s_cert = min(1, √(‖X‖₁‖X‖∞), ‖XXᵀ‖_F^{1/2})`. -/
theorem l2_apply_le_holder (X : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ)
    (r c : ℝ) (hr0 : 0 ≤ r) (_hc0 : 0 ≤ c)
    (hr : ∀ i, ∑ j, |X i j| ≤ r) (hc : ∀ j, ∑ i, |X i j| ≤ c) :
    (X *ᵥ v) ⬝ᵥ (X *ᵥ v) ≤ r * c * (v ⬝ᵥ v) := by
  have hstep : ∀ i : Fin m,
      ((X *ᵥ v) i) ^ 2 ≤ (∑ j, |X i j|) * (∑ j, |X i j| * v j ^ 2) := by
    intro i
    have h1 : |(X *ᵥ v) i| ≤ ∑ j, |X i j| * |v j| := by
      have : (X *ᵥ v) i = ∑ j, X i j * v j := by
        simp only [Matrix.mulVec, dotProduct]
      rw [this]
      calc |∑ j, X i j * v j| ≤ ∑ j, |X i j * v j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |X i j| * |v j| := by
            exact Finset.sum_congr rfl (fun j _ => abs_mul _ _)
    have h2 : (∑ j, |X i j| * |v j|) ^ 2 ≤ (∑ j, |X i j|) * (∑ j, |X i j| * v j ^ 2) :=
      weighted_cs (fun j => |X i j|) v (fun j => abs_nonneg _)
    have h3 : 0 ≤ ∑ j, |X i j| * |v j| :=
      Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    calc ((X *ᵥ v) i) ^ 2 = |(X *ᵥ v) i| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ j, |X i j| * |v j|) ^ 2 := by
          apply sq_le_sq' (by have hnn := abs_nonneg ((X *ᵥ v) i); linarith) h1
      _ ≤ _ := h2
  -- суммируем по i
  have hsum : (X *ᵥ v) ⬝ᵥ (X *ᵥ v)
      = ∑ i, ((X *ᵥ v) i) ^ 2 := by
    simp only [dotProduct]
    exact Finset.sum_congr rfl (fun i _ => by rw [sq])
  rw [hsum]
  calc ∑ i, ((X *ᵥ v) i) ^ 2
      ≤ ∑ i, (∑ j, |X i j|) * (∑ j, |X i j| * v j ^ 2) :=
        Finset.sum_le_sum fun i _ => hstep i
    _ ≤ ∑ i, r * (∑ j, |X i j| * v j ^ 2) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        apply mul_le_mul_of_nonneg_right (hr i)
        exact Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
    _ = r * ∑ j, (∑ i, |X i j|) * v j ^ 2 := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.sum_mul]
    _ ≤ r * ∑ j, c * v j ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hr0
        refine Finset.sum_le_sum (fun j _ => ?_)
        exact mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)
    _ = r * c * ∑ j, v j ^ 2 := by rw [← Finset.mul_sum, mul_assoc]
    _ = r * c * (v ⬝ᵥ v) := by
        congr 1
        simp only [dotProduct]
        exact Finset.sum_congr rfl (fun j _ => by rw [sq])


/-- **Сводная `s_cert`-граница (v3.3)**: `σ_max(X)² ≤ min(1, ‖X‖₁‖X‖∞, s_cert²)` —
    при гипотезе нормировки `hone : ‖X v‖² ≤ ‖v‖²` (i.e. `σ_max ≤ 1`). -/
theorem sCertMin_bound (X : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ)
    (r c : ℝ) (hr0 : 0 ≤ r) (hc0 : 0 ≤ c)
    (hr : ∀ i, ∑ j, |X i j| ≤ r) (hc : ∀ j, ∑ i, |X i j| ≤ c)
    (hone : (X *ᵥ v) ⬝ᵥ (X *ᵥ v) ≤ 1 * (v ⬝ᵥ v)) :
    (X *ᵥ v) ⬝ᵥ (X *ᵥ v)
      ≤ min (min 1 (r * c)) ((sCert X) ^ 2) * (v ⬝ᵥ v) := by
  have hvv : 0 ≤ v ⬝ᵥ v := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hhold := l2_apply_le_holder X v r c hr0 hc0 hr hc
  have hsc := sCert_bound X v
  have h1 : min (min 1 (r * c)) ((sCert X) ^ 2) ≤ min 1 (r * c) := min_le_left _ _
  have h2 : min (min 1 (r * c)) ((sCert X) ^ 2) ≤ (sCert X) ^ 2 := min_le_right _ _
  have hrc : 0 ≤ r * c := mul_nonneg hr0 hc0
  have hs2 : 0 ≤ (sCert X) ^ 2 := sq_nonneg _
  rcases le_total (min 1 (r * c)) ((sCert X) ^ 2) with hlt | hlt
  · rw [min_eq_left hlt]
    rcases le_total (1 : ℝ) (r * c) with h1c | h1c
    · rw [min_eq_left h1c]; exact hone
    · rw [min_eq_right h1c]; exact hhold
  · rw [min_eq_right hlt]; exact hsc

end Hagi.Optimization.SpectralCert