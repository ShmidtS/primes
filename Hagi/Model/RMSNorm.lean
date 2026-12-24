import Mathlib.Tactic

/-!
# RMSNorm: масштабная инвариантность и сохранение RMS (источник №25)

Источник №25: Zhang & Sennrich, "Root Mean Square Layer
Normalization" (arXiv 1912.11247). RMSNorm — упрощение
LayerNorm: без вычитания среднего, только масштабная
нормировка x / RMS(x) — стандарт современных LLM
(LLaMA, Mistral). В отличие от LN (№21), RMS не центрирует,
но так же инвариантен к масштабу и даёт единичный RMS
выхода; вычислительно дешевле (нет mean-subtraction).

Формализованное ядро (строгое):
- rn_scale_invariant: RMSNorm(c·x) = RMSNorm(x), c > 0 —
  как LN, выделяет направление, отбрасывая длину;
- rn_unit_rms: выход имеет единичный RMS
  (∑ (rn x i)^2 = n) при x ≠ 0.
-/

namespace Hagi.Model.RMSNorm

open Real

variable {n : ℕ}

/-- Средний квадрат по слою. -/
noncomputable def ms (x : Fin n → ℝ) : ℝ := (∑ i, (x i) ^ 2) / n

/-- RMSNorm-вектор: деление на root-mean-square. -/
noncomputable def rnVec (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => x i / sqrt (ms x)

/-- Средний квадрат однороден степени 2. -/
theorem ms_smul (x : Fin n → ℝ) (c : ℝ) :
    ms (c • x) = c ^ 2 * ms x := by
  unfold ms
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  field_simp
  rw [Finset.mul_sum]

/-- Масштабная инвариантность RMSNorm (ядро №25): направление
сохраняется, длина отбрасывается. -/
theorem rn_scale_invariant (x : Fin n → ℝ) (c : ℝ) (hc : 0 < c) :
    rnVec (c • x) = rnVec x := by
  have hms : 0 ≤ ms x := by
    unfold ms
    apply div_nonneg
    · apply Finset.sum_nonneg; intro i _; positivity
    · positivity
  have hsqrt : sqrt (c ^ 2 * ms x) = c * sqrt (ms x) := by
    have hl : 0 ≤ Real.sqrt (c ^ 2 * ms x) := Real.sqrt_nonneg _
    have hr : 0 ≤ c * Real.sqrt (ms x) := by positivity
    have hsl : (Real.sqrt (c ^ 2 * ms x)) ^ 2 = c ^ 2 * ms x :=
      Real.sq_sqrt (by positivity)
    have hsr : (c * Real.sqrt (ms x)) ^ 2 = c ^ 2 * ms x := by
      rw [mul_pow, Real.sq_sqrt hms]
    nlinarith [hsl, hsr, hl, hr]
  funext i
  simp only [rnVec, Pi.smul_apply, smul_eq_mul, ms_smul,
    hsqrt, mul_div_mul_left _ _ hc.ne']

/-- Единичный RMS выхода: ∑ (rn x i)^2 = n при x ≠ 0. -/
theorem rn_unit_rms (x : Fin n → ℝ) (hx : ms x ≠ 0) :
    ∑ i, (rnVec x i) ^ 2 = n := by
  have hms : 0 < ms x := lt_of_le_of_ne (div_nonneg
    (Finset.sum_nonneg (fun i _ => sq_nonneg (x i)))
    (by positivity)) (Ne.symm hx)
  have hs : sqrt (ms x) ^ 2 = ms x := Real.sq_sqrt hms.le
  simp only [rnVec, div_pow, ← Finset.sum_div, hs]
  have hmsdef : ms x = (∑ i, (x i) ^ 2) / n := rfl
  rw [hmsdef, div_div_eq_mul_div]
  have hS : (∑ i, (x i) ^ 2) ≠ 0 := by
    intro hc
    apply hx
    rw [hmsdef, hc]
    simp
  exact mul_div_cancel_left₀ (n:ℝ) hS

/-- КОНТРАСТ №25: RMSNorm НЕ центрирует — на константном
векторе выход имеет сумму n ≠ 0 (LayerNorm (№21)
центрирует: ln_sum_zero). Экономия RMSNorm (без
mean-subtraction) имеет цену: постоянная компонента
проходит насквозь. -/
theorem rms_not_centered (hn : 1 ≤ n) :
    ∑ i, (rnVec (n := n) (fun _ => (1:ℝ)) i) = (n : ℝ) := by
  have hnpos : (n : ℝ) ≠ 0 := by
    have h : n ≠ 0 := by omega
    exact_mod_cast h
  have hsum1 : (∑ _i ∈ (Finset.univ : Finset (Fin n)), (1:ℝ))
      = (n : ℝ) := by
    simp
  unfold rnVec ms
  simp only [one_pow]
  rw [hsum1, div_self hnpos, Real.sqrt_one, div_one]
  exact hsum1

section Widen

/-- Лемма о сумме: zero-pad не меняет сумму (индукция по числу добавленных нулей). -/
theorem sum_padWiden_aux {d0 : ℕ} (f : Fin d0 → ℝ) (k : ℕ) :
    (∑ i : Fin (d0 + k), (if hi : (i:ℕ) < d0 then f ⟨i, hi⟩ else 0))
      = ∑ i : Fin d0, f i := by
  induction k with
  | zero =>
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [i.2]
  | succ k ih =>
    rw [Nat.add_succ, Fin.sum_univ_castSucc]
    have hcs : (∑ i : Fin (d0 + k), (if hi : ((i.castSucc : Fin (d0 + k + 1)):ℕ) < d0 then f ⟨(i.castSucc : Fin (d0 + k + 1)), hi⟩ else 0))
        = ∑ i : Fin (d0 + k), (if hi : (i:ℕ) < d0 then f ⟨i, hi⟩ else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.coe_castSucc]
    rw [hcs, ih]
    have hlast : ¬ (Fin.last (d0 + k) : ℕ) < d0 := by
      simp only [Fin.last]
      omega
    rw [dite_eq_right hlast]
    exact add_zero _

/-- Расширение нулевой дополнкой `d₀ → d₁` (`d₀ ≤ d₁`). -/
def padWiden {d0 d1 : ℕ} (_h : d0 ≤ d1) (x : Fin d0 → ℝ) : Fin d1 → ℝ :=
  fun i => if hi : (i : ℕ) < d0 then x ⟨i, hi⟩ else 0

/-- RMSNorm с ε-полом. -/
noncomputable def rnEpsVec (ε : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => x i / sqrt (ms x + ε)

/-- **Средний квадрат при zero-pad.** `ms (padWiden x) = (d₀/d₁)·ms x` при `d₀ ≤ d₁`, `d₁ > 0`. -/
theorem ms_padWiden {d0 d1 : ℕ} (h : d0 ≤ d1) (hd1 : 0 < d1) (x : Fin d0 → ℝ) :
    ms (padWiden h x) = (d0 / d1) * ms x := by
  have hite : ∀ j : Fin d1, ((if hi : (j:ℕ) < d0 then x ⟨j, hi⟩ else 0)) ^ 2
      = (if hi : (j:ℕ) < d0 then (x ⟨j, hi⟩) ^ 2 else 0) := by
    intro j
    by_cases hj : (j:ℕ) < d0 <;> simp [hj]
  have hsplit : ∑ i : Fin d1, (if hi : (i:ℕ) < d0 then (x ⟨i, hi⟩) ^ 2 else 0)
      = ∑ i : Fin d0, (x i) ^ 2 := by
    obtain ⟨k, hk⟩ : ∃ k, d1 = d0 + k := ⟨d1 - d0, by omega⟩
    subst hk
    exact sum_padWiden_aux (fun i => (x i) ^ 2) k
  unfold ms padWiden
  simp only [hite]
  rw [hsplit]
  field_simp
  rcases Nat.eq_zero_or_pos d0 with hd0' | hd0'
  · subst hd0'
    simp
  · have hd0'' : (d0:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.1 hd0')
    exact (mul_div_cancel_right₀ _ hd0'').symm

/-- **RMSNorm с ε-полом инвариантен при widen, если `ε' = ε·d₀/d₁` и гейн
`g' = g·sqrt(d₀/d₁)`.** Тогда `g'·rnEpsVec ε' (padWiden x) (castLE i) = g i · rnEpsVec ε x i`:
функция слоя сохраняется точно (OmniHAGI v2 `rms_eps *= d0/d1`, измеренный сдвиг
логитов `1.78e-15`). Без масштабирования `ε` логиты сдвигаются на `sqrt(d₁/d₀)`.
Правая часть от `d₁` не зависит: выход слоя **не зависит от новой ширины**
(в том числе при `ε ≠ 0`). -/
theorem rnEps_padWiden_invariant {d0 d1 : ℕ} (h : d0 ≤ d1) (hd0 : 0 < d0) (hd1 : 0 < d1)
    (x : Fin d0 → ℝ) (ε : ℝ) (hpos : 0 < ms x + ε) (g : Fin d0 → ℝ) (i : Fin d0) :
    (sqrt (d0 / d1) * g i) * rnEpsVec (ε * (d0 / d1)) (padWiden h x) (Fin.castLE h i)
      = g i * rnEpsVec ε x i := by
  have hpad : padWiden h x (Fin.castLE h i) = x i := by
    simp [padWiden, i.2]
  have hsum : ms (padWiden h x) + ε * (d0 / d1) = (d0 / d1) * (ms x + ε) := by
    rw [ms_padWiden h hd1]
    ring
  simp only [rnEpsVec, hpad, hsum]
  rw [Real.sqrt_mul (show 0 ≤ (d0:ℝ) / d1 by positivity)]
  have hsqrt : 0 < sqrt (ms x + ε) := Real.sqrt_pos.2 hpos
  have hs0 : 0 < sqrt ((d0:ℝ) / d1) := by positivity
  field_simp [ne_of_gt hs0, ne_of_gt hsqrt]

end Widen

end Hagi.Model.RMSNorm
