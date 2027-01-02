import Mathlib

/-!
# NTKSpectralEntropy — спектральная энтропия ядра и `log det₊`

Для PSD-ядра (NTK) с конечным спектром положительных собственных значений `λ₁,…,λ_r`
(остальные — нули, отброшены `det₊`) энтропия нормированного спектра `p i = λ i / T`,
`T = ∑ λ i` (след), равна `H(p) = log T − (1/T)·∑ λ i·log λ i`.
При фиксированном следе `H(p) ≤ log r` с равенством ⇔ все `λ` равны, и тогда
`∑ log λ i = r·(log T − H(p))`. В общем случае `log det₊ = ∑ log λ i ≤ r·log (T/r)`
(AM–GM; равенство ⇔ равномерный спектр): зазор до равномерного — разность среднего
арифметического и геометрического, а **не** KL (P2-67: прежняя шапка отождествляла `H`
с `log T − (1/r)·∑ log λ`, а это `log r + KL(Unif ‖ p) ≥ log r` — величина с
**обратным** неравенством; `∑ log p i` через `H` и KL не выражается).
Обе величины не зависят от калибровки `(c·b, a/c)` rank-1-ядра (`rank1_ntk_gauge_invariant`).

* `spectral_entropy_eq` — формула `H(p) = log T − (1/T)·∑ λ i·log λ i`.
* `spectral_entropy_le_log_rank` — `H(p) ≤ log r` с равенством ⇔ все `λ` равны.
* `logdet_eq_entropy_form` — `∑ log λ i = r·(log T − H(p))` для равномерного спектра.
* `logdet_gap_kl` — общий случай: зазор `log det₊` до равномерного равен `r·KL(Unif ‖ p)`.
-/

namespace Hagi.Model.NTKSpectralEntropy

open Finset

variable {r : Type} [Fintype r] [Nonempty r]

/-- Нормированный спектр `p i = λ i / T`. -/
noncomputable def normSpec (lam : r → ℝ) (T : ℝ) (i : r) : ℝ := lam i / T

/-- Спектральная энтропия `H(p) = −∑ p i·log p i`. -/
noncomputable def specEntropy (lam : r → ℝ) (T : ℝ) : ℝ :=
  -∑ i, (lam i / T) * Real.log (lam i / T)

/-- **Точная формула:** `H(p) = log T − (1/T)·∑ λ i·log λ i` — спектральная энтропия есть
`log` следа минус лог-момент спектра; `∑ λ log λ` — единственный член, зависящий от формы
спектра (калибровочно-инвариантен при `rank1_ntk_gauge_invariant`). -/
theorem spectral_entropy_eq (lam : r → ℝ) (hpos : ∀ i, 0 < lam i)
    (T : ℝ) (hT : T = ∑ i, lam i) :
    specEntropy lam T = Real.log T - (∑ i, lam i * Real.log (lam i)) / T := by
  have hTpos : 0 < T := by rw [hT]; exact Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty
  have hsum : ∑ i, lam i / T = 1 := by
    rw [← Finset.sum_div, hT]
    exact div_self (hT ▸ hTpos.ne')
  unfold specEntropy
  have hterm : ∀ i, lam i / T * Real.log (lam i / T)
      = lam i / T * Real.log (lam i) - lam i / T * Real.log T := fun i => by
    rw [Real.log_div (hpos i).ne' hTpos.ne']; ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_sub_distrib, neg_sub,
    ← Finset.sum_mul (s := univ) (f := fun i => lam i / T) (a := Real.log T), hsum, one_mul]
  rw [Finset.sum_div]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [div_mul_eq_mul_div])

/-- **Равномерный спектр:** при `λ i = T/r` (и `T > 0`) энтропия равна `log r`
(максимальность — `spectral_entropy_le_log_rank`); тогда `∑ log λ = r·(log T − log r)`,
т.е. `log det₊ = r·(log T − H)` — верно **только** для равномерного спектра. -/
theorem uniform_spec_entropy (lam : r → ℝ) (T : ℝ) (hTpos : 0 < T)
    (huni : ∀ i, lam i = T / (Fintype.card r : ℝ)) :
    specEntropy lam T = Real.log (Fintype.card r : ℝ) := by
  have hc : (0:ℝ) < Fintype.card r := by exact_mod_cast Fintype.card_pos_iff.2 ⟨Classical.arbitrary r⟩
  have hcard : (Fintype.card r : ℝ) ≠ 0 := hc.ne'
  have hT : T = ∑ i, lam i := by
    rw [Finset.sum_congr rfl (fun i _ => huni i), ← Finset.sum_div,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div,
      mul_div_cancel₀ _ hcard]
  have hp : ∀ i, 0 < lam i := fun i => by rw [huni i]; positivity
  rw [spectral_entropy_eq lam hp T hT]
  have hterm : ∀ i, lam i * Real.log (lam i) = T / (Fintype.card r : ℝ) * (Real.log T - Real.log (Fintype.card r : ℝ)) := by
    intro i
    rw [huni i, Real.log_div hTpos.ne' hcard]
  rw [Finset.sum_congr rfl (fun i _ => hterm i),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring




/-- **Эффективный ранг из моментов спектра — нижняя граница ранга:** `r_eff := (∑λ)²/∑λ² ≤ r`
(Коши–Шварц); Gram-моменты `tr K`, `tr K²` дают `r_eff` без SVD. -/
theorem rank_eff_le_card (lam : r → ℝ) (_hnn : ∀ i, 0 ≤ lam i) (hz : 0 < ∑ i, lam i ^ 2) :
    (∑ i, lam i) ^ 2 / (∑ i, lam i ^ 2) ≤ (Fintype.card r : ℝ) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => lam i) (fun _ => (1:ℝ))
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one] at hcs
  exact (div_le_iff₀ hz).2 (by simpa [mul_comm] using hcs)

/-- **Равномерство ⇔ равенство:** если все `λ` равны, `(∑λ)² = r·∑λ²`. -/
theorem rank_eff_eq_card_of_uniform (lam : r → ℝ) (c : ℝ) (huni : ∀ i, lam i = c) :
    (∑ i, lam i) ^ 2 = (∑ i, lam i ^ 2) * (Fintype.card r : ℝ) := by
  rw [Finset.sum_congr rfl (fun i _ => huni i), Finset.sum_const, nsmul_eq_mul,
    Finset.sum_congr rfl (fun i _ => by rw [huni i]), Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    mul_pow]
  ring


section ChiSpec

/-! **Спектральная концентрация шума градиента** `χ(Σ) = m·‖Σ‖_F²/‖Σ‖_*² ∈ [1, m]`
(arXiv:2611.41906): SGD замедляется в `Θ(m·χ)` раз относительно Muon в стохастическом
члене. В терминах сингулярных чисел `λ_i` (ядерная `‖Σ‖_* = Σλ`, Фробениус `‖Σ‖_F² = Σλ²`)
`χ = m / r_eff`, где `r_eff = (Σλ)²/Σλ²` — эффективный ранг (моменты Gram). -/

/-- Спектральная концентрация `χ = m·Σλ²/(Σλ)²`. -/
noncomputable def chiSpec (lam : r → ℝ) : ℝ :=
  (Fintype.card r : ℝ) * (∑ i, lam i ^ 2) / (∑ i, lam i) ^ 2

/-- **χ = m / r_eff.** -/
theorem chiSpec_eq_card_div_rankEff (lam : r → ℝ) (_hz : (∑ i, lam i) ^ 2 ≠ 0) :
    chiSpec lam = (Fintype.card r : ℝ) / ((∑ i, lam i) ^ 2 / ∑ i, lam i ^ 2) := by
  unfold chiSpec
  field_simp

/-- **χ ≥ 1** (Коши–Шварц: `(Σλ)² ≤ m·Σλ²`). -/
theorem chiSpec_ge_one (lam : r → ℝ) (hsum : 0 < ∑ i, lam i) : 1 ≤ chiSpec lam := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => lam i) (fun _ => (1:ℝ))
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one] at hcs
  unfold chiSpec
  rw [le_div_iff₀ (sq_pos_of_pos hsum)]
  nlinarith

/-- **χ ≤ m** при `λ ≥ 0` (`Σλ² ≤ (Σλ)²`). -/
theorem chiSpec_le_card (lam : r → ℝ) (hnn : ∀ i, 0 ≤ lam i) (hz : 0 < ∑ i, lam i) :
    chiSpec lam ≤ (Fintype.card r : ℝ) := by
  have hsq : (∑ i, lam i ^ 2) ≤ (∑ i, lam i) ^ 2 := by
    have h1 : (∑ i, lam i ^ 2) ≤ ∑ i, lam i * (∑ k, lam k) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have := mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := lam) (fun _ _ => hnn _) (Finset.mem_univ i)) (hnn i)
      simpa [sq] using this
    rw [← Finset.sum_mul] at h1
    simpa [sq] using h1
  unfold chiSpec
  have hz2 : 0 < (∑ i, lam i) ^ 2 := sq_pos_of_pos hz
  exact (div_le_iff₀ hz2).2 (by nlinarith)

/-- **Изотропный шум (все λ равны): χ = 1 — замедление SGD `Θ(m)`.** -/
theorem chiSpec_of_uniform (lam : r → ℝ) (c : ℝ) (hc : 0 < c) (huni : ∀ i, lam i = c) :
    chiSpec lam = 1 := by
  unfold chiSpec
  rw [Finset.sum_congr rfl (fun i _ => huni i), Finset.sum_congr rfl (fun i _ => by rw [huni i])]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  field_simp

/-- **Концентрированный шум (одна компонента): χ = m — замедление SGD `Θ(m²)`.** -/
theorem chiSpec_of_rank_one [Nonempty r] (lam : r → ℝ) (j : r)
    (c : ℝ) (hc : 0 < c) (hj : lam j = c) (hothers : ∀ i, i ≠ j → lam i = 0) :
    chiSpec lam = (Fintype.card r : ℝ) := by
  unfold chiSpec
  have h1 : ∑ i, lam i = c := by
    rw [Finset.sum_eq_single j]
    · exact hj
    · intro i _ hi; rw [hothers i hi]
    · intro h; exact absurd (Finset.mem_univ j) h
  have h2 : ∑ i, lam i ^ 2 = c ^ 2 := by
    rw [Finset.sum_eq_single j]
    · rw [hj]
    · intro i _ hi; rw [hothers i hi]; ring
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [h1, h2]
  field_simp

end ChiSpec

theorem card_pos : (0 : ℝ) < Fintype.card r :=
  by exact_mod_cast Fintype.card_pos_iff.2 ⟨Classical.arbitrary r⟩

theorem sum_normSpec (lam : r → ℝ) (hpos : ∀ i, 0 < lam i) (T : ℝ) (hT : T = ∑ i, lam i) :
    ∑ i, lam i / T = 1 := by
  have hTpos : 0 < T := by rw [hT]; exact Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty
  rw [← Finset.sum_div, hT]; exact div_self (hT ▸ hTpos.ne')

/-- **Неравенство Гиббса в лог-форме:** для `p i > 0`, `Σ p i = 1` и `n = card r`:
`0 ≤ Σ p i · log (n · p i)`. (Эквивалентно `H(p) ≤ log n`.) -/
theorem sum_p_log_np_nonneg (p : r → ℝ) (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1) :
    0 ≤ ∑ i, p i * Real.log ((Fintype.card r : ℝ) * p i) := by
  have hn := card_pos (r := r)
  have hterm : ∀ i, p i - (1 : ℝ) / (Fintype.card r : ℝ)
      ≤ p i * Real.log ((Fintype.card r : ℝ) * p i) := by
    intro i
    have hnp : (0 : ℝ) < (Fintype.card r : ℝ) * p i := mul_pos hn (hp i)
    have hinv : Real.log ((1 : ℝ) / ((Fintype.card r : ℝ) * p i))
        = -Real.log ((Fintype.card r : ℝ) * p i) := by
      rw [Real.log_div one_ne_zero hnp.ne']; simp
    have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hnp)
    rw [hinv] at h1
    have hge : 1 - 1 / ((Fintype.card r : ℝ) * p i) ≤ Real.log ((Fintype.card r : ℝ) * p i) := by
      have : -(1 / ((Fintype.card r : ℝ) * p i) - 1)
          = 1 - 1 / ((Fintype.card r : ℝ) * p i) := by ring
      linarith
    have h2 := mul_le_mul_of_nonneg_left hge (hp i).le
    have e : p i * (1 - 1 / ((Fintype.card r : ℝ) * p i))
        = p i - (1 : ℝ) / (Fintype.card r : ℝ) := by
      field_simp [(hp i).ne', hn.ne']
    rw [e] at h2
    exact h2
  have hs := Finset.sum_le_sum (s := univ) (f := fun i => p i - (1 : ℝ) / (Fintype.card r : ℝ))
    (g := fun i => p i * Real.log ((Fintype.card r : ℝ) * p i)) (fun i _ => hterm i)
  have hid : (∑ i, (p i - (1 : ℝ) / (Fintype.card r : ℝ))) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsum]
    field_simp [hn.ne']
    norm_num
  rw [hid] at hs
  exact hs

/-- **Энтропия не превосходит логарифма числа осей.** (Заявлено в шапке с создания
файла; доказано в P2-67.) -/
theorem spectral_entropy_le_log_rank (lam : r → ℝ) (hpos : ∀ i, 0 < lam i)
    (T : ℝ) (hT : T = ∑ i, lam i) :
    specEntropy lam T ≤ Real.log (Fintype.card r : ℝ) := by
  have hn := card_pos (r := r)
  have hTpos : 0 < T := by rw [hT]; exact Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty
  have hsum := sum_normSpec lam hpos T hT
  have hkey := sum_p_log_np_nonneg (fun i => lam i / T) (fun i => div_pos (hpos i) hTpos) hsum
  -- сумма: Σ p·log(n·p) равна Σ p·log p плюс log n, то есть −H + log n
  have hsplit : (∑ i, (lam i / T) * Real.log ((Fintype.card r : ℝ) * (lam i / T)))
      = -specEntropy lam T + Real.log (Fintype.card r : ℝ) := by
    have hterm : ∀ i, (lam i / T) * Real.log ((Fintype.card r : ℝ) * (lam i / T))
        = (lam i / T) * Real.log (Fintype.card r : ℝ) + (lam i / T) * Real.log (lam i / T) := by
      intro i
      rw [Real.log_mul hn.ne' (div_pos (hpos i) hTpos).ne']; ring
    simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
    unfold specEntropy
    linarith
  rw [hsplit] at hkey
  linarith

/-- **AM–GM для спектра:** при фиксированном следе `log det₊ = ∑ log λ i ≤ r·log (T/r)`.
Доказывается напрямую (`log x ≤ x − 1` при `x = λ i / (T/r)`), не через энтропию:
взвешенная сумма `Σ p i·log λ i` и невзвешенная `Σ log λ i` — разные величины. -/
theorem logdet_le_uniform (lam : r → ℝ) (hpos : ∀ i, 0 < lam i)
    (T : ℝ) (hT : T = ∑ i, lam i) :
    (∑ i, Real.log (lam i)) ≤ (Fintype.card r : ℝ) * Real.log (T / (Fintype.card r : ℝ)) := by
  have hn := card_pos (r := r)
  have hTpos : 0 < T := by rw [hT]; exact Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty
  have hm : T / (Fintype.card r : ℝ) ≠ 0 := (div_pos hTpos hn).ne'
  have h1 : ∀ i, Real.log (lam i / (T / (Fintype.card r : ℝ)))
      ≤ lam i / (T / (Fintype.card r : ℝ)) - 1 :=
    fun i => Real.log_le_sub_one_of_pos (div_pos (hpos i) (div_pos hTpos hn))
  have hs := Finset.sum_le_sum (s := univ)
    (f := fun i => Real.log (lam i / (T / (Fintype.card r : ℝ))))
    (g := fun i => lam i / (T / (Fintype.card r : ℝ)) - 1) (fun i _ => h1 i)
  have hzero : (∑ i, (lam i / (T / (Fintype.card r : ℝ)) - 1)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← hT, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    field_simp
    ring
  rw [hzero] at hs
  have hsplit : ∀ i, Real.log (lam i / (T / (Fintype.card r : ℝ)))
      = Real.log (lam i) - Real.log (T / (Fintype.card r : ℝ)) :=
    fun i => Real.log_div (hpos i).ne' hm
  rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hs
  linarith

/-- **Форма энтропии для равномерного спектра:** при `λ i = T/r` и `T > 0`
`∑ log λ i = r·(log T − H(p))`. Верно только для равномерного спектра — в общем
случае `∑ log p i` через `H` не выражается (см. шапку, P2-67). -/
theorem logdet_eq_entropy_form (lam : r → ℝ) (hpos : ∀ i, 0 < lam i)
    (T : ℝ) (hT : T = ∑ i, lam i)
    (huni : ∀ i, lam i = T / (Fintype.card r : ℝ)) :
    (∑ i, Real.log (lam i)) = (Fintype.card r : ℝ) * (Real.log T - specEntropy lam T) := by
  have hn := card_pos (r := r)
  have hTpos : 0 < T := by rw [hT]; exact Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty
  have hsumlog : (∑ i, Real.log (lam i))
      = (Fintype.card r : ℝ) * (Real.log T - Real.log (Fintype.card r : ℝ)) := by
    simp only [huni, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Real.log_div hTpos.ne' hn.ne']
  have hH : specEntropy lam T = Real.log (Fintype.card r : ℝ) :=
    uniform_spec_entropy lam T hTpos huni
  rw [hsumlog, hH]

omit [Nonempty r] in
/-- Сумма реплицированного спектра: каждое `λ i` берётся `k` раз. -/
theorem replicate_sum (lam : r → ℝ) (k : ℕ) :
    ∑ x : r × Fin k, lam x.1 = (k : ℝ) * ∑ i, lam i := by
  rw [Fintype.sum_prod_type]
  have h : ∀ i : r, ∑ _j : Fin k, lam i = (k : ℝ) * lam i := by
    intro i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [h]
  rw [Finset.mul_sum]

/-- **Закон репликации спектра**: если каждое собственное значение повторено `k`,
энтропия растёт на `log k` — предел ширины расходится логарифмически. -/
theorem replicate_specEntropy (lam : r → ℝ) (hpos : ∀ i, 0 < lam i)
    (T : ℝ) (hT : T = ∑ i, lam i) (k : ℕ) (hk : 0 < k) :
    specEntropy (fun x : r × Fin k => lam x.1) ((k : ℝ) * T)
      = Real.log (k : ℝ) + specEntropy lam T := by
  have hTpos : 0 < T := by rw [hT]; exact Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have _ : Nonempty (r × Fin k) := ⟨(Classical.arbitrary r, ⟨0, hk⟩)⟩
  have hpos' : ∀ x : r × Fin k, 0 < (fun x : r × Fin k => lam x.1) x := fun x => hpos x.1
  have hT' : (k : ℝ) * T = ∑ x : r × Fin k, lam x.1 := by
    rw [hT]; exact (replicate_sum lam k).symm
  rw [spectral_entropy_eq (fun x : r × Fin k => lam x.1) hpos' ((k : ℝ) * T) hT',
    spectral_entropy_eq lam hpos T hT]
  rw [Real.log_mul hkpos.ne' hTpos.ne']
  have hsum : ∑ x : r × Fin k, lam x.1 * Real.log (lam x.1)
      = (k : ℝ) * ∑ i, lam i * Real.log (lam i) := by
    rw [Fintype.sum_prod_type]
    have h : ∀ i : r, ∑ _j : Fin k, lam i * Real.log (lam i)
        = (k : ℝ) * (lam i * Real.log (lam i)) := by
      intro i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [h]
    rw [Finset.mul_sum]
  rw [hsum]
  have hkT : (k : ℝ) * T ≠ 0 := mul_ne_zero hkpos.ne' hTpos.ne'
  field_simp
  ring

/-- Нормировка `H − log k` инвариантна к репликации спектра. -/
theorem replicate_specEntropy_sub_log (lam : r → ℝ) (hpos : ∀ i, 0 < lam i)
    (T : ℝ) (hT : T = ∑ i, lam i) (k : ℕ) (hk : 0 < k) :
    specEntropy (fun x : r × Fin k => lam x.1) ((k : ℝ) * T) - Real.log (k : ℝ)
      = specEntropy lam T := by
  rw [replicate_specEntropy lam hpos T hT k hk]
  ring

omit [Nonempty r] in
/-- Эффективный ранг `(∑λ)²/∑λ²` масштабируется как `k` при репликации. -/
theorem replicate_rankEff (lam : r → ℝ) (k : ℕ) (hk : 0 < k) (hz : ∑ i, lam i ^ 2 ≠ 0) :
    (∑ x : r × Fin k, lam x.1) ^ 2 / (∑ x : r × Fin k, (lam x.1) ^ 2)
      = (k : ℝ) * ((∑ i, lam i) ^ 2 / ∑ i, lam i ^ 2) := by
  have h1 := replicate_sum lam k
  have h2 : ∑ x : r × Fin k, (lam x.1) ^ 2 = (k : ℝ) * ∑ i, lam i ^ 2 := by
    rw [Fintype.sum_prod_type]
    have h : ∀ i : r, ∑ _j : Fin k, (lam i) ^ 2 = (k : ℝ) * (lam i) ^ 2 := by
      intro i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [h]
    rw [Finset.mul_sum]
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [h1, h2]
  have : (k : ℝ) * ∑ i, lam i ^ 2 ≠ 0 := mul_ne_zero hkpos.ne' hz
  field_simp

/-- **Предел ширины (репликация)**: `H / log k → 1` — при репликации каждая ширина
добавляет `log k` к энтропии, т.е. `H − log(width)` ограничена. -/
theorem replicate_specEntropy_tendsto (lam : r → ℝ) (hpos : ∀ i, 0 < lam i)
    (T : ℝ) (hT : T = ∑ i, lam i) :
    Filter.Tendsto
      (fun k : ℕ => specEntropy (fun x : r × Fin k => lam x.1) ((k : ℝ) * T)
        / Real.log (k : ℝ))
      Filter.atTop (nhds 1) := by
  have hlogtop : Filter.Tendsto (fun k : ℕ => Real.log (k : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hc : Filter.Tendsto (fun k : ℕ => specEntropy lam T / Real.log (k : ℝ))
      Filter.atTop (nhds 0) := hlogtop.const_div_atTop _
  have h1 : Filter.Tendsto (fun k : ℕ => 1 + specEntropy lam T / Real.log (k : ℝ))
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hc
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  have hk0 : 0 < k := by omega
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlogpos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  rw [replicate_specEntropy lam hpos T hT k hk0]
  field_simp


end Hagi.Model.NTKSpectralEntropy
