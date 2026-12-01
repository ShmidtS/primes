import Mathlib.Tactic

/-!
# LastIterateConvex — last-iterate выпуклого SGD: член дисперсии расписания и 1/√T

Из `arXiv:2611.35517v1` (convex dominance): для негладкого выпуклого SGD с шагами `η_τ`
и ограниченным субградиентом последняя итерата `w_{T−1}` удовлетворяет
`f(w_{T−1}) − f(z) ≤ ‖w_0 − z‖²/(2·S_0) + G²·varTerm η T`, где `S_k = Σ_{τ∈[k,T)} η_τ`,
`varTerm η T = ½·Σ_{τ<T−1} η_τ²/S_{τ+1} + η_{T−1}/2`.
Формализованы только безусловные алгебраические части:
* `sufSum_succ`, `sufSum_inv_split` — суффиксные суммы и суммирование по частям;
* `timescale_invariant_sqrt` — `λ(T)·η(T)·T = λ_ref·η_ref` при `λ, η ∝ 1/√T`;
* `last_iterate_T1_half_counterex` — коэффициент `½` при `η_{T−1}` верен для `w_{T−1}`,
  но не для последней точки w_T при `T = 1` (Map ≠ Territory);
* `linear_decay_term_bound`, `linear_decay_varTerm_le` — линейное затухание `s_τ = (T−τ)/T`:
  каждый член `s_τ²/S_{τ+1} ≤ 4/T` и `varTerm ≤ 2` при `T ≥ 1` (чистое `O(1/√T)`);
* `positive_floor_varTerm_ge` — любой пол `c_min ≤ s_τ ≤ 1`: `Σ_{τ<T−1} c_min²/(T−1−τ) ≤ 2·varTerm`
  (проигрыш `Ω(ln T / √T)`) — снимает «ложную тревогу» DERIVED-CONFIG §3.1 об `eta_min = 0`.
-/

set_option relaxedAutoImplicit false

namespace Hagi.Optimization.LastIterateConvex

/-- Суффиксная сумма шагов `S_k = Σ_{τ ∈ [k, T)} η_τ`. -/
def sufSum (η : ℕ → ℝ) (k T : ℕ) : ℝ := ∑ τ ∈ Finset.range (T - k), η (k + τ)

/-- Член дисперсии/хвоста из Eq. (1.5): `½·Σ_{τ<T−1} η_τ²/S_{τ+1} + η_{T−1}/2`. -/
noncomputable def varTerm (η : ℕ → ℝ) (T : ℕ) : ℝ :=
  (∑ τ ∈ Finset.range (T - 1), (η τ) ^ 2 / sufSum η (τ + 1) T) / 2 + η (T - 1) / 2

theorem sufSum_succ (η : ℕ → ℝ) (k T : ℕ) (hk : k + 1 ≤ T) :
    sufSum η k T = η k + sufSum η (k + 1) T := by
  unfold sufSum
  rw [show T - k = (T - (k + 1)) + 1 by omega]
  rw [Finset.sum_range_succ']
  have h : (∑ x ∈ Finset.range (T - (k + 1)), η (k + (x + 1)))
      = ∑ x ∈ Finset.range (T - (k + 1)), η (k + 1 + x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    omega
  rw [h]
  simp only [Nat.add_zero]
  exact add_comm _ _

/-- `1/S_k = 1/S_{k+1} − η_k/(S_k·S_{k+1})` — суммирование по частям для суффиксных сумм. -/
theorem sufSum_inv_split (η : ℕ → ℝ) (k T : ℕ) (hk : k < T)
    (hS : sufSum η k T ≠ 0) (hS1 : sufSum η (k + 1) T ≠ 0) :
    1 / sufSum η k T = 1 / sufSum η (k + 1) T
      - η k / (sufSum η k T * sufSum η (k + 1) T) := by
  have hne : η k + sufSum η (k + 1) T ≠ 0 := by
    intro h; apply hS; rw [sufSum_succ η k T (by omega)]; exact h
  rw [sufSum_succ η k T (by omega)]
  unfold sufSum at hne hS1 ⊢
  field_simp [hne, hS1]
  ring

/-- **Инвариантность масштаба времени**: при `η(T) = η_ref/√T` и `λ(T) = λ_ref/√T`
произведение `λ(T)·η(T)·T` не зависит от `T > 0` — второе уравнение к `WeightDecayLeak.decay_lambda_ge`,
замыкающее `HONEST-GAP` DERIVED-CONFIG §4 по переносу `(λ, T)`. -/
theorem timescale_invariant_sqrt (etaRef lamRef : ℝ) (T : ℕ) (hT : 0 < T) :
    (lamRef / Real.sqrt T) * (etaRef / Real.sqrt T) * (T : ℝ) = lamRef * etaRef := by
  have hTp : (0 : ℝ) < T := by exact_mod_cast hT
  have hsq : Real.sqrt T * Real.sqrt T = (T : ℝ) := Real.mul_self_sqrt hTp.le
  have hne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.2 hTp).ne'
  have h2 : Real.sqrt T ^ 2 = (T : ℝ) := Real.sq_sqrt hTp.le
  field_simp [hne]
  rw [h2]
  ring

/-- **Граница честности (Map ≠ Territory)**: при `T = 1` и одном шаге `w_1 = w_0 − η_0 g_0`
для `f(x) = |x|`, `w_0 = 0`, `g_0 = 1` разрыв `f(w_1) − f(0) = η_0` строго больше
`‖w_0‖²/(2η_0) + η_0/2 = η_0/2` — коэффициент `½` при `η_{T−1}` верен для `w_{T−1}`,
но не для точки w_T после шага с `η_{T−1} > 0`. -/
theorem last_iterate_T1_half_counterex (η₀ : ℝ) (hη : 0 < η₀) :
    (0 : ℝ) < |(0 : ℝ) - η₀ * 1| - |(0 : ℝ)| - (‖(0 : ℝ) - 0‖ ^ 2 / (2 * η₀) + 1 ^ 2 * (η₀ / 2)) := by
  have h1 : |(0 : ℝ) - η₀ * 1| = η₀ := by
    rw [mul_one, zero_sub, abs_neg, abs_of_pos hη]
  have h2 : ‖(0 : ℝ) - 0‖ ^ 2 = 0 := by simp
  rw [h1, h2]
  simp only [zero_div, zero_add, one_pow, one_mul]
  linarith

/-- Линейное затухание `s T t = (T − t)/T` для `t < T`, иначе `0`. -/
noncomputable def linSched (T t : ℕ) : ℝ := if t < T then ((T - t : ℕ) : ℝ) / T else 0

/-- Гаусс: `Σ_{x<m} (m − x) = m(m+1)/2`. -/
theorem sum_cast_sub (m : ℕ) : (∑ x ∈ Finset.range m, ((m - x : ℕ) : ℝ)) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  rcases m with _ | m
  · simp
  · have hsplit : (∑ x ∈ Finset.range (m + 1), (((m + 1) - x : ℕ) : ℝ))
        = (∑ x ∈ Finset.range (m + 1), ((m + 1 : ℕ) : ℝ)) - (∑ x ∈ Finset.range (m + 1), (x : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x hx => Nat.cast_sub (le_of_lt (Finset.mem_range.1 hx))
    rw [hsplit, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h0 : (((∑ x ∈ Finset.range (m + 1), x) * 2 : ℕ) : ℝ) = (((m + 1) * m : ℕ) : ℝ) := by
      rw [Finset.sum_range_id_mul_two]
      simp only [Nat.cast_mul]
      push_cast
      ring
    simp only [Nat.cast_mul, Nat.cast_sum] at h0
    push_cast at h0 ⊢
    have hS : (∑ x ∈ Finset.range (m + 1), ((x : ℕ) : ℝ)) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
      apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
      rw [mul_comm]
      linarith
    rw [hS]
    field_simp
    nlinarith [sq_nonneg (m : ℝ)]

/-- Суффиксная сумма линейного затухания: `S_{τ+1} = m(m+1)/(2T)`, `m = T−1−τ`. -/
theorem sufSum_linSched (T τ : ℕ) (hτ : τ < T) :
    sufSum (linSched T) (τ + 1) T = ((T - 1 - τ : ℕ) : ℝ) * (((T - 1 - τ : ℕ) : ℝ) + 1) / (2 * (T : ℝ)) := by
  classical
  have hrange : T - (τ + 1) = T - 1 - τ := by omega
  unfold sufSum linSched
  have hrw : (∑ x ∈ Finset.range (T - (τ + 1)), (if τ + 1 + x < T then ((T - (τ + 1 + x) : ℕ) : ℝ) / T else 0))
      = (∑ x ∈ Finset.range (T - 1 - τ), (((T - 1 - τ - x : ℕ) : ℝ))) / T := by
    rw [hrange, Finset.sum_div]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hlt : τ + 1 + x < T := by
      have := Finset.mem_range.mp hx
      omega
    simp only [hlt, ↓reduceIte]
    have hE : T - (τ + 1 + x) = T - 1 - τ - x := by omega
    rw [hE]
  rw [hrw, sum_cast_sub]
  ring

/-- **Линейное затухание: каждый член `≤ 4/T`**: `s_τ²/S_{τ+1} = 2(m+1)/(mT) ≤ 4/T` при `m = T−1−τ ≥ 1`. -/
theorem linear_decay_term_bound (T τ : ℕ) (hτ : τ < T - 1) :
    (linSched T τ) ^ 2 / sufSum (linSched T) (τ + 1) T ≤ 4 / T := by
  have hlt : τ < T := by omega
  have hq' : T - τ = (T - 1 - τ) + 1 := by omega
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.zero_lt_of_lt hlt)
  have hm : (1 : ℝ) ≤ ((T - 1 - τ : ℕ) : ℝ) := by
    have hp : 0 < T - 1 - τ := Nat.sub_pos_iff_lt.mpr hτ
    exact Nat.one_le_cast.mpr hp
  rw [sufSum_linSched (T := T) (τ := τ) hlt]
  show (linSched T τ) ^ 2 / _ ≤ (4 : ℝ) / T
  unfold linSched
  simp only [hlt, ↓reduceIte, div_pow]
  have hq : ((T - τ : ℕ) : ℝ) = ((T - 1 - τ : ℕ) : ℝ) + 1 := by
    rw [hq']; push_cast; ring
  have hden : 0 < ((T - 1 - τ : ℕ) : ℝ) * (((T - 1 - τ : ℕ) : ℝ) + 1) / (2 * (T : ℝ)) := by positivity
  rw [div_le_iff₀ hden, hq]
  have hm0 : (0 : ℝ) < ((T - 1 - τ : ℕ) : ℝ) := by linarith
  field_simp
  have hnn : (0 : ℝ) ≤ ((T - 1 - τ : ℕ) : ℝ) - 1 := by linarith
  nlinarith [mul_nonneg hnn hm0.le]

/-- **Линейное затухание без `ln T`**: `varTerm (linSched T) T ≤ 2` при `T ≥ 1`:
`varTerm ≤ ½·(T−1)·4/T + 1/(2T) = 2 − 3/(2T) ≤ 2` — константа, не зависящая от `T`. -/
theorem linear_decay_varTerm_le (T : ℕ) (hT : 1 ≤ T) :
    varTerm (linSched T) T ≤ 2 := by
  have hlast : linSched T (T - 1) = 1 / T := by
    unfold linSched
    simp only [Nat.sub_lt hT Nat.zero_lt_one, ↓reduceIte]
    rw [show T - (T - 1) = 1 from Nat.sub_sub_self hT]
    norm_num
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hT)
  unfold varTerm
  have hsum : (∑ τ ∈ Finset.range (T - 1), (linSched T τ) ^ 2 / sufSum (linSched T) (τ + 1) T)
      ≤ ((T - 1 : ℕ) : ℝ) * (4 / T) := by
    calc _ ≤ ∑ _τ ∈ Finset.range (T - 1), (4 : ℝ) / T :=
          Finset.sum_le_sum fun τ hτ => linear_decay_term_bound T τ (Finset.mem_range.mp hτ)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hlast]
  have hcast : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by
    have h : (((T - 1 : ℕ) : ℝ)) = ((T : ℕ) : ℝ) - ((1 : ℕ) : ℝ) := Nat.cast_sub hT
    simpa using h
  calc (∑ τ ∈ Finset.range (T - 1), (linSched T τ) ^ 2 / sufSum (linSched T) (τ + 1) T) / 2 + (1 / T) / 2
      ≤ (((T - 1 : ℕ) : ℝ) * (4 / T)) / 2 + (1 / T) / 2 :=
        add_le_add (div_le_div_of_nonneg_right hsum (by norm_num)) le_rfl
    _ ≤ 2 := by
        have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
        have hT0 : (T : ℝ) ≠ 0 := hTpos.ne'
        have h1 : (1 : ℝ) / T = (T : ℝ)⁻¹ := by rw [one_div]
        have h2 : (4 : ℝ) / T = 4 * (T : ℝ)⁻¹ := by ring
        rw [hcast, h1, h2]
        have hinv : (0 : ℝ) < (T : ℝ)⁻¹ := inv_pos.2 hTpos
        have hinv0 : (0 : ℝ) ≤ (T : ℝ)⁻¹ := (inv_pos.2 hTpos).le
        have hmul : (T : ℝ)⁻¹ * (T : ℝ) = 1 := inv_mul_cancel₀ hT0
        have hinv1 : (T : ℝ)⁻¹ * 1 ≤ (T : ℝ)⁻¹ * (T : ℝ) := mul_le_mul_of_nonneg_left hT1 hinv0
        nlinarith

/-- **Анти-квалификация положительного пола**: если `c_min ≤ s_t ≤ 1` для `t ≤ T`, то
`Σ_{τ<T−1} c_min²/(T−1−τ) ≤ 2·varTerm s T` — это гармонический ряд `H_{T−1}` (после
перенумерации `m = T−1−τ`), т.е. расписание с ненулевым полом проигрывает `ln T`-фактором
(`constant`, `NadyaOptimal.cosineSched` с полом `3/20`). -/
theorem positive_floor_varTerm_ge (s : ℕ → ℝ) (cMin : ℝ) (T : ℕ)
    (hc : 0 < cMin) (hlo : ∀ t ≤ T, cMin ≤ s t) (hhi : ∀ t ≤ T, s t ≤ 1) :
    (∑ τ ∈ Finset.range (T - 1), cMin ^ 2 / ((T - 1 - τ : ℕ) : ℝ)) / 2 ≤ varTerm s T := by
  classical
  rcases Nat.eq_zero_or_pos T with hT0 | hTpos
  · subst hT0
    have h0 : (0 : ℝ) ≤ s 0 := le_trans hc.le (hlo 0 (by norm_num))
    unfold varTerm
    rw [Nat.zero_sub]
    simp only [Finset.range_zero, Finset.sum_empty, zero_div, zero_add]
    exact div_nonneg h0 (by norm_num)
  unfold varTerm
  have hterm : ∀ τ ∈ Finset.range (T - 1),
      cMin ^ 2 / ((T - 1 - τ : ℕ) : ℝ) ≤ (s τ) ^ 2 / sufSum s (τ + 1) T := by
    intro τ hτ
    simp only [Finset.mem_range] at hτ
    have hlt : τ < T := lt_of_lt_of_le hτ (Nat.sub_le T 1)
    have hmn : (0 : ℝ) < ((T - 1 - τ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < T - 1 - τ)
    have hSpos : 0 < sufSum s (τ + 1) T := by
      unfold sufSum
      refine Finset.sum_pos (fun x hx => lt_of_lt_of_le hc (hlo _ (by
        have := Finset.mem_range.mp hx; omega))) ⟨0, by simp; omega⟩
    have hSle : sufSum s (τ + 1) T ≤ ((T - 1 - τ : ℕ) : ℝ) := by
      unfold sufSum
      calc _ ≤ ∑ _x ∈ Finset.range (T - (τ + 1)), (1 : ℝ) :=
            Finset.sum_le_sum fun x hx => hhi _ (by have := Finset.mem_range.mp hx; omega)
        _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hE : T - (τ + 1) = T - 1 - τ := by rw [Nat.sub_sub, Nat.add_comm]
          rw [hE, mul_one]
    have hnum : cMin ^ 2 ≤ (s τ) ^ 2 := by
      have hlo' := sub_nonneg.mpr (hlo τ hlt.le)
      have hadd : (0 : ℝ) ≤ cMin + s τ := add_nonneg hc.le (le_trans hc.le (hlo τ hlt.le))
      nlinarith [mul_nonneg hlo' hadd]
    rw [div_le_div_iff₀ hmn hSpos]
    nlinarith [hSle, hnum, mul_pos hSpos hmn]
  have hlast : T - 1 < T := Nat.sub_lt hTpos Nat.one_pos
  have htail : (0 : ℝ) ≤ s (T - 1) / 2 :=
    div_nonneg (le_trans hc.le (hlo (T - 1) (Nat.sub_le T 1))) (by norm_num)
  exact (div_le_div_of_nonneg_right (Finset.sum_le_sum hterm) (by norm_num)).trans
    (le_add_of_nonneg_right htail)

end Hagi.Optimization.LastIterateConvex
