/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Probability.RademacherQuadratic
import Hagi.Probability.NoiseTemperature

/-!
# TraceEstimateCert — стохастический сертификат оценки кривизны (синтез V13, C.2)

Оценка следа гессиана по Радемахеру: `Ĥ_b = (1/b)·Σᵢ vᵢᵀHvᵢ`,
`vᵢ ~ Rademacher{±1}^k` независимо. Из `RademacherQuadratic`:

* `popVar_expand` — разложение дисперсии `Var = E[Q²] − E[Q]²`;
* `quadForm_popMean` — несмещённость: `E[vᵀHv] = tr H = Σᵢ h_ii`;
* `quadForm_popVar_le` — дисперсия одной пробы: `Var(vᵀHv) ≤ 2·ΣᵢΣⱼ h_ij²`
  (= `2·tr(HᵀH)`);
* `trace_est_chebyshev` — **концентрация**: `P(|Ĥ_b − tr H| ≥ t) ≤ 2‖H‖²_F/(b·t²)`.

Следствие для шага: чтобы оценить кривизну с точностью `t` при доверии
`1−α`, достаточно `b ≥ 2‖H‖²_F/(α·t²)` проб; размерность `k` входит только
через `‖H‖²_F`.

-/

open scoped BigOperators
open Finset

namespace Hagi.Probability

/-- Кардинальность пространства Радемахера. -/
theorem card_rademacher {k : ℕ} : (Fintype.card (Fin k → ZMod 2) : ℝ) = (2 : ℝ) ^ k := by
  simp

/-- **Разложение дисперсии:** `Var = E[Q²] − E[Q]²`. -/
theorem popVar_expand {V : Type} [Fintype V] [Nonempty V] (g : V → ℝ) :
    popVar g = (∑ v, g v * g v) / (Fintype.card V : ℝ)
      - (∑ v, g v) / (Fintype.card V : ℝ) * ((∑ v, g v) / (Fintype.card V : ℝ)) := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold popVar popMean
  have hsplit : ∀ v, (g v - (∑ w, g w) / (Fintype.card V : ℝ)) ^ 2
      = g v * g v - 2 * ((∑ w, g w) / (Fintype.card V : ℝ)) * g v
        + ((∑ w, g w) / (Fintype.card V : ℝ)) * ((∑ w, g w) / (Fintype.card V : ℝ)) := by
    intro v; ring
  rw [Finset.sum_congr rfl (fun v _ => hsplit v)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- **Несмещённость:** `E[vᵀHv] = tr H`. -/
theorem quadForm_popMean {k : ℕ} (h : Fin k → Fin k → ℝ) :
    popMean (quadForm h) = ∑ i, h i i := by
  unfold popMean
  rw [card_rademacher]
  exact quadForm_mean h

/-- **Дисперсия одной радемахеровской пробы кривизны.** -/
theorem quadForm_popVar_le {k : ℕ} (hk : k ≠ 0) (h : Fin k → Fin k → ℝ) :
    popVar (quadForm h) ≤ 2 * ∑ i, ∑ j, h i j * h i j := by
  rw [popVar_expand, card_rademacher]
  have hm : (∑ v, quadForm h v) / (2 : ℝ) ^ k = ∑ i, h i i := quadForm_mean h
  rw [hm]
  exact quadForm_var_le hk h

/-- **Концентрация оценки следа (Чебышёв).** Для `b` независимых проб
`Ĥ_b = batchMean`: `P(|Ĥ_b − tr H| ≥ t) ≤ 2‖H‖²_F/(b·t²)`. -/
theorem trace_est_chebyshev {k : ℕ} (hk : k ≠ 0) (h : Fin k → Fin k → ℝ)
    {b : ℕ} [Nonempty (Fin b)] {t : ℝ} (ht : 0 < t) :
    prodPq (uniP b)
        (fun ω => t ≤ |batchMean (quadForm h) ω - ∑ i, h i i|)
      ≤ 2 * (∑ i, ∑ j, h i j * h i j) / ((b : ℝ) * t ^ 2) := by
  classical
  have hmean : popMean (quadForm h) = ∑ i, h i i := quadForm_popMean h
  have hb : (0 : ℝ) < b := by exact_mod_cast Fin.pos_iff_nonempty.mpr ‹_›
  have hv : prodE (uniP b) (fun ω => (batchMean (quadForm h) ω - ∑ i, h i i) ^ 2)
      ≤ (2 * ∑ i, ∑ j, h i j * h i j) / (b : ℝ) := by
    have h0 := batch_variance_eq (V := Fin k → ZMod 2) (g := quadForm h) (b := b)
    rw [hmean] at h0
    rw [h0, div_le_iff₀ hb, div_mul_cancel₀ _ hb.ne']
    exact quadForm_popVar_le hk h
  have hmark := markov_ge (uniP b) (uniP_isProb b)
    (fun ω => (batchMean (quadForm h) ω - ∑ i, h i i) ^ 2)
    (fun ω => sq_nonneg _) (t ^ 2)
    (fun ω => t ≤ |batchMean (quadForm h) ω - ∑ i, h i i|)
    (fun ω hω => by
      have ha := sq_abs (batchMean (quadForm h) ω - ∑ i, h i i)
      nlinarith [sq_nonneg t])
  have htpos : (0 : ℝ) < t ^ 2 := sq_pos_of_pos ht
  have hP : 0 ≤ prodPq (uniP b)
      (fun ω => t ≤ |batchMean (quadForm h) ω - ∑ i, h i i|) := by
    unfold prodPq
    exact Finset.sum_nonneg fun ω _ => mul_nonneg (prodDens_nonneg (uniP_isProb b) ω) (by positivity)
  apply (le_div_iff₀ (mul_pos hb htpos)).2
  calc prodPq (uniP b) (fun ω => t ≤ |batchMean (quadForm h) ω - ∑ i, h i i|) * (b * t ^ 2)
      = (t ^ 2 * prodPq (uniP b)
        (fun ω => t ≤ |batchMean (quadForm h) ω - ∑ i, h i i|)) * b := by ring
    _ ≤ 2 * ∑ i, ∑ j, h i j * h i j := by
      have h2 : t ^ 2 * prodPq (uniP b)
          (fun ω => t ≤ |batchMean (quadForm h) ω - ∑ i, h i i|)
          ≤ prodE (uniP b) (fun ω => (batchMean (quadForm h) ω - ∑ i, h i i) ^ 2) := hmark
      have h3 : (prodE (uniP b) (fun ω => (batchMean (quadForm h) ω - ∑ i, h i i) ^ 2)) * b
          ≤ ((2 * ∑ i, ∑ j, h i j * h i j) / (b : ℝ)) * b :=
        mul_le_mul_of_nonneg_right hv hb.le
      calc (t ^ 2 * prodPq (uniP b)
          (fun ω => t ≤ |batchMean (quadForm h) ω - ∑ i, h i i|)) * b
          ≤ (prodE (uniP b) (fun ω => (batchMean (quadForm h) ω - ∑ i, h i i) ^ 2)) * b :=
            mul_le_mul_of_nonneg_right h2 hb.le
        _ ≤ ((2 * ∑ i, ∑ j, h i j * h i j) / (b : ℝ)) * b := h3
        _ = 2 * ∑ i, ∑ j, h i j * h i j := by field_simp

end Hagi.Probability
