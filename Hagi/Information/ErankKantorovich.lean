import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Нижняя граница эффективного ранга (Канторович) для регуляризатора CM-SADL

Эффективный ранг ковариации `C` с собственными значениями `s_i`:
`erank = (∑ s_i)² / ∑ s_i²`. Для изотропного спектра `erank = d`, для ранг-1 — `1`.

**Теорема (Канторович).** Если `m ≤ s_i ≤ M` (`m > 0`), `κ = M/m`, то

`erank ≥ d · 4κ/(1 + κ)² = d · 4Mm/(M + m)²`.

Равенство — на двухточечном спектре `{m, M}` с равными весами. Это нижняя оценка,
которую CM-SADL (`−λ log det(C + εI)`) гарантирует стационарной точке:
`s_i + ε = λ/(μ/2 + a_i)` ограничивает отношение `κ = (s_max+ε)/(s_min+ε)`
сверху через разброс штрафов `a_i`, а Канторович превращает `κ` в `erank`.
Без регуляризатора `κ → ∞` и `erank → 1` (коллапс, O78).

Доказательство: `Q := ∑ s² ≤ (M+m) S − d·M m` (сумма `(M − s_i)(s_i − m) ≥ 0`),
затем `S² (M+m)² − 4Mm·d·Q ≥ S²(M+m)² − 4Mm·d·((M+m)S − dMm) = ((M+m)S − 2dMm)² ≥ 0`.
-/

namespace Hagi.Information.ErankKantorovich

variable {d : ℕ} (s : Fin d → ℝ) (m M : ℝ)

/-- Сумма квадратов ограничена через сумму и крайние значения:
`∑ s² ≤ (M + m) ∑ s − d·M·m`. -/
theorem sum_sq_le_of_mem_Icc (hm : ∀ i, m ≤ s i) (hM : ∀ i, s i ≤ M) :
    (∑ i, (s i) ^ 2) ≤ (M + m) * (∑ i, s i) - d * (M * m) := by
  have h : ∀ i, (M - s i) * (s i - m) ≥ 0 := by
    intro i; nlinarith [hm i, hM i]
  have hs : (∑ i, (M - s i) * (s i - m)) ≥ 0 := Finset.sum_nonneg fun i _ => h i
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, sq] at hs
  have hs2 : ∑ x, (s x) ^ 2 = ∑ x, s x * s x := Finset.sum_congr rfl fun x _ => (sq (s x))
  rw [hs2]
  nlinarith

/-- **Канторович для эффективного ранга.** При `0 < m ≤ s_i ≤ M`:
`(∑ s)² / ∑ s² ≥ d · 4Mm/(M+m)²`. -/
theorem erank_ge_kantorovich (hm : 0 < m) (hM : m ≤ M) (hmi : ∀ i, m ≤ s i)
    (hMi : ∀ i, s i ≤ M) :
    (∑ i, s i) ^ 2 * (M + m) ^ 2 ≥ (d * 4 * M * m) * ∑ i, (s i) ^ 2 := by
  have hQ := sum_sq_le_of_mem_Icc s m M hmi hMi
  have hMm : 0 ≤ M * m := mul_nonneg (le_trans hm.le hM) hm.le
  have hS : 0 ≤ ∑ i, s i := Finset.sum_nonneg fun i _ => (le_trans hm.le (hmi i))
  have hsq : 0 ≤ ((M + m) * (∑ i, s i) - 2 * (d * (M * m))) ^ 2 := sq_nonneg _
  have hpos : 0 ≤ d * 4 * (M * m) := by positivity
  calc (∑ i, s i) ^ 2 * (M + m) ^ 2
      = ((M + m) * (∑ i, s i)) ^ 2 := by ring
    _ ≥ 4 * (M * m) * (d * ((M + m) * (∑ i, s i) - d * (M * m))) := by nlinarith
    _ ≥ (d * 4 * M * m) * ∑ i, (s i) ^ 2 := by
        have : (d:ℝ) * ((M + m) * (∑ i, s i) - d * (M * m))
            ≥ (d:ℝ) * (∑ i, (s i) ^ 2) := by nlinarith [hQ]
        nlinarith [this, hpos]

/-- Частный случай `κ = 1` (изотропный спектр `s_i = m = M`): граница даёт `erank ≥ d`. -/
theorem erank_ge_kappa_one (hm : 0 < m) (hmi : ∀ i, m ≤ s i) (hMi : ∀ i, s i ≤ m) :
    (∑ i, s i) ^ 2 = (d * 4 * m * m / (m + m) ^ 2) * ∑ i, (s i) ^ 2 := by
  have hs : s = fun _ => m := funext fun i => le_antisymm (hMi i) (hmi i)
  subst s
  simp [Finset.sum_const, nsmul_eq_mul]
  have hm0 : m ≠ 0 := ne_of_gt hm
  field_simp
  ring

/-- `log x − log y ≤ (x − y)/y` при `0 < x`, `0 < y`. -/
theorem log_sub_log_le (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Real.log x - Real.log y ≤ (x - y) / y := by
  calc Real.log x - Real.log y = Real.log (x / y) := by rw [Real.log_div (ne_of_gt hx) (ne_of_gt hy)]
    _ ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx hy)
    _ = (x - y) / y := by field_simp
/-- Одномерная ККТ-лемма CM-SADL: `f(s) = c·s − λ·log(s + ε)` на `s ≥ 0` (`c, λ, ε > 0`)
минимизируется в `s* = max(0, λ/c − ε)` (нулевой порог: при `λ ≤ cε` оптимум на границе). -/
theorem cmsadl_coord_min (c lam ε : ℝ) (hc : 0 < c) (hlam : 0 < lam) (hε : 0 < ε) (s : ℝ)
    (hs : 0 ≤ s) :
    c * max 0 (lam / c - ε) - lam * Real.log (max 0 (lam / c - ε) + ε)
      ≤ c * s - lam * Real.log (s + ε) := by
  classical
  -- общий шаг: для t ≥ 0, lam*(log(s+ε) − log(t+ε)) ≤ (lam/(t+ε))·(s − t)
  have hstep : ∀ t : ℝ, 0 ≤ t →
      lam * (Real.log (s + ε) - Real.log (t + ε)) ≤ (lam / (t + ε)) * (s - t) := by
    intro t ht
    have hpos : 0 < t + ε := by linarith
    have hlog := log_sub_log_le (s + ε) (t + ε) (by linarith) hpos
    have h2 : ((s + ε) - (t + ε)) / (t + ε) = (s - t) / (t + ε) := by ring
    rw [h2] at hlog
    have h3 : lam * ((s - t) / (t + ε)) = (lam / (t + ε)) * (s - t) := by field_simp
    have h1 := mul_le_mul_of_nonneg_left hlog hlam.le
    rw [h3] at h1
    exact h1
  by_cases h : lam / c - ε ≤ 0
  · rw [max_eq_left h]
    have hce : lam / ε ≤ c := by
      rw [div_le_iff₀ hε]
      calc lam = c * (lam / c) := by field_simp
        _ ≤ c * ε := mul_le_mul_of_nonneg_left (by linarith) hc.le
    have hX : (lam / (0 + ε)) * (s - 0) ≤ c * (s - 0) := by
      have : lam / (0 + ε) = lam / ε := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_left hce hs
      nlinarith
    have h1 := hstep 0 (by norm_num)
    simp only [zero_add, sub_zero] at h1 hX ⊢
    nlinarith [h1, hX]
  · rw [max_eq_right (le_of_not_ge h)]
    have hsc : lam / c - ε + ε = lam / c := by ring
    have hstar : lam / (lam / c - ε + ε) = c := by rw [hsc]; field_simp
    have hX : (lam / (lam / c - ε + ε)) * (s - (lam / c - ε))
        = c * (s - (lam / c - ε)) := by rw [hstar]
    have h1 := hstep (lam / c - ε) (by linarith [le_of_not_ge h])
    rw [hX] at h1
    nlinarith


/-- Многомерная ККТ для CM-SADL: сепарабельная цель
`Σ_i [c_i·s_i − λ·log(s_i + ε)]` на `s ≥ 0` минимизируется покоординатно:
`s_i* = max(0, λ/c_i − ε)`. -/
theorem cmsadl_kkt_min {ι : Type} [Fintype ι] (c : ι → ℝ) (lam ε : ℝ)
    (hc : ∀ i, 0 < c i) (hlam : 0 < lam) (hε : 0 < ε) (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) :
    (∑ i, (c i * max 0 (lam / c i - ε) - lam * Real.log (max 0 (lam / c i - ε) + ε)))
      ≤ ∑ i, (c i * s i - lam * Real.log (s i + ε)) := by
  exact Finset.sum_le_sum fun i _ => cmsadl_coord_min (c i) lam ε (hc i) hlam hε (s i) (hs i)


/-- Нижняя граница эффективного ранга через носитель: если на `T` (размера `k`)
выполнено `a ≤ s i ≤ b` (`0 < a ≤ b`), то `(Σ s)² / Σ s² ≥ k·a²/b²`. -/
theorem erank_lower_of_support {ι : Type} [Fintype ι] (T : Finset ι) (s : ι → ℝ)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hT : T.Nonempty)
    (hs : ∀ i ∈ T, a ≤ s i ∧ s i ≤ b) :
    (∑ i ∈ T, s i) ^ 2 / (∑ i ∈ T, s i ^ 2) ≥ (T.card : ℝ) * a ^ 2 / b ^ 2 := by
  classical
  have hcard : (0 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast Nat.zero_le _
  have h1 : (T.card : ℝ) * a ≤ ∑ i ∈ T, s i := by
    calc (T.card : ℝ) * a = ∑ i ∈ T, a := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ T, s i := Finset.sum_le_sum fun i hi => (hs i hi).1
  have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
  have hb : 0 ≤ b := le_trans ha.le hab
  have h2 : (∑ i ∈ T, s i ^ 2) ≤ (T.card : ℝ) * b ^ 2 := by
    calc (∑ i ∈ T, s i ^ 2) ≤ ∑ i ∈ T, b ^ 2 :=
        Finset.sum_le_sum fun i hi => (sq_le_sq₀ (le_trans ha.le (hs i hi).1) hb).mpr (hs i hi).2
      _ = (T.card : ℝ) * b ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsnn : 0 ≤ ∑ i ∈ T, s i := Finset.sum_nonneg fun i hi => le_trans ha.le (hs i hi).1
  have hs2nn : 0 ≤ ∑ i ∈ T, s i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨i, hi⟩ := hT
  have hsi : 0 < s i ^ 2 := sq_pos_of_pos (lt_of_lt_of_le ha (hs i hi).1)
  have hs2pos : 0 < ∑ i ∈ T, s i ^ 2 :=
    lt_of_lt_of_le hsi (Finset.single_le_sum (fun j _ => sq_nonneg _) hi)
  have h1sq : ((T.card : ℝ) * a) ^ 2 ≤ (∑ i ∈ T, s i) ^ 2 := by
    exact (sq_le_sq₀ (mul_nonneg hcard ha.le) hsnn).mpr h1
  have hca : 0 ≤ (T.card : ℝ) * a ^ 2 := mul_nonneg hcard (sq_nonneg a)
  rw [ge_iff_le, div_le_div_iff₀ (sq_pos_of_pos (lt_of_lt_of_le ha hab)) hs2pos]
  calc ((T.card : ℝ) * a ^ 2) * (∑ i ∈ T, s i ^ 2)
      ≤ ((T.card : ℝ) * a ^ 2) * ((T.card : ℝ) * b ^ 2) := mul_le_mul_of_nonneg_left h2 hca
    _ = ((T.card : ℝ) * a) ^ 2 * b ^ 2 := by ring
    _ ≤ (∑ i ∈ T, s i) ^ 2 * b ^ 2 := mul_le_mul_of_nonneg_right h1sq hb2


/-- Эффективный ранг KKT-решения CM-SADL: на носителе `T` (где `ε < λ/c_i`,
так что `s_i* = λ/c_i − ε > 0`) при `cmin ≤ c_i ≤ cmax` выполнено
`erank(s*) ≥ |T|·((λ/cmax − ε)/(λ/cmin − ε))²`. -/
theorem erank_cmsadl_minimizer_lower {n : Type} [Fintype n]
    (c : n → ℝ) (lam ε : ℝ) (hc : ∀ i, 0 < c i) (hlam : 0 < lam) (hε : 0 < ε)
    (cmin cmax : ℝ) (hcmin : ∀ i, cmin ≤ c i) (hcmax : ∀ i, c i ≤ cmax)
    (hcminpos : 0 < cmin) (T : Finset n)
    (hεmax : ε < lam / cmax)
    (hTmem : ∀ i, i ∈ T ↔ ε < lam / c i) (hT : T.Nonempty) :
    (∑ i ∈ T, max 0 (lam / c i - ε)) ^ 2 /
      (∑ i ∈ T, (max 0 (lam / c i - ε)) ^ 2) ≥
      (T.card : ℝ) * (lam / cmax - ε) ^ 2 / (lam / cmin - ε) ^ 2 := by
  classical
  have hcmaxpos : 0 < cmax := by
    obtain ⟨i, hi⟩ := hT
    exact lt_of_lt_of_le hcminpos (hcmin i) |>.trans_le (hcmax i)
  have hlo : ∀ i, lam / cmax ≤ lam / c i := fun i =>
    (div_le_div_iff₀ hcmaxpos (hc i)).mpr (mul_le_mul_of_nonneg_left (hcmax i) hlam.le)
  have hhi : ∀ i, lam / c i ≤ lam / cmin := fun i =>
    (div_le_div_iff₀ (hc i) hcminpos).mpr (mul_le_mul_of_nonneg_left (hcmin i) hlam.le)
  have hmem : ∀ i ∈ T, 0 < lam / c i - ε := by
    intro i hi
    have h : ε < lam / c i := (hTmem i).mp hi
    exact sub_pos.mpr h
  have hapos : 0 < lam / cmax - ε := sub_pos.mpr hεmax
  have hs : ∀ i ∈ T, lam / cmax - ε ≤ max 0 (lam / c i - ε) ∧
      max 0 (lam / c i - ε) ≤ lam / cmin - ε := by
    intro i hi
    rw [max_eq_right (hmem i hi).le]
    exact ⟨sub_le_sub_right (hlo i) ε, sub_le_sub_right (hhi i) ε⟩
  have hab : lam / cmax - ε ≤ lam / cmin - ε := by
    obtain ⟨i, hi⟩ := hT
    exact sub_le_sub_right (le_trans (hlo i) (hhi i)) ε
  exact erank_lower_of_support T (fun i => max 0 (lam / c i - ε)) _ _ hapos hab hT hs


/-- Канторович на произвольном носителе: при `0 < m ≤ s_i ≤ M` (на `t`)
`(∑_{i∈t} s_i)²·(M+m)² ≥ |t|·4Mm·∑_{i∈t} s_i²`. -/
theorem sum_sq_kantorovich_finset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℝ) (m M : ℝ) (t : Finset ι) (hm : 0 < m) (hM : m ≤ M)
    (hmi : ∀ i ∈ t, m ≤ s i) (hMi : ∀ i ∈ t, s i ≤ M) :
    (∑ i ∈ t, s i) ^ 2 * (M + m) ^ 2 ≥
      ((t.card : ℝ) * 4 * M * m) * ∑ i ∈ t, (s i) ^ 2 := by
  classical
  have h : ∀ i ∈ t, (M - s i) * (s i - m) ≥ 0 := by
    intro i hi; nlinarith [hmi i hi, hMi i hi]
  have hs : (∑ i ∈ t, (M - s i) * (s i - m)) ≥ 0 := Finset.sum_nonneg fun i hi => h i hi
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul] at hs
  have hs2 : ∑ i ∈ t, (s i) ^ 2 = ∑ i ∈ t, s i * s i :=
    Finset.sum_congr rfl fun i _ => (sq (s i))
  have hQ : (∑ i ∈ t, s i * s i) ≤ (M + m) * (∑ i ∈ t, s i) - (t.card : ℝ) * (M * m) := by
    nlinarith
  have hMm : 0 ≤ M * m := mul_nonneg (le_trans hm.le hM) hm.le
  have hc0 : (0 : ℝ) ≤ (t.card : ℝ) := Nat.cast_nonneg _
  have hsq : 0 ≤ ((M + m) * (∑ i ∈ t, s i) - 2 * ((t.card : ℝ) * (M * m))) ^ 2 := sq_nonneg _
  have hstep2 : ((t.card : ℝ) *
      ((M + m) * (∑ i ∈ t, s i) - (t.card : ℝ) * (M * m)))
      ≥ (t.card : ℝ) * (∑ i ∈ t, s i * s i) := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hstep2 (show 0 ≤ 4 * (M * m) by nlinarith [hMm])
  rw [hs2]
  nlinarith [hmul, mul_nonneg hc0 hMm]
/-- Эффективный ранг KKT-решения CM-SADL на носителе `T` — канторовичская форма:
`erank(s*) ≥ |T|·4ab/(a+b)²`, `a = λ/cmax − ε`, `b = λ/cmin − ε` (при контрасте
`κ = b/a` это `|T|·4κ/(1+κ)²` против `|T|/κ²` в `erank_cmsadl_minimizer_lower`). -/
theorem erank_cmsadl_minimizer_lower_kantorovich {n : Type} [Fintype n]
    (c : n → ℝ) (lam ε : ℝ) (hc : ∀ i, 0 < c i) (hlam : 0 < lam) (hε : 0 < ε)
    (cmin cmax : ℝ) (hcmin : ∀ i, cmin ≤ c i) (hcmax : ∀ i, c i ≤ cmax)
    (hcminpos : 0 < cmin) (T : Finset n)
    (hεmax : ε < lam / cmax)
    (hTmem : ∀ i, i ∈ T ↔ ε < lam / c i) (hT : T.Nonempty) :
    (∑ i ∈ T, max 0 (lam / c i - ε)) ^ 2 /
      (∑ i ∈ T, (max 0 (lam / c i - ε)) ^ 2) ≥
      (T.card : ℝ) * 4 * (lam / cmax - ε) * (lam / cmin - ε) /
        ((lam / cmin - ε) + (lam / cmax - ε)) ^ 2 := by
  classical
  have hcmaxpos : 0 < cmax := by
    obtain ⟨i, hi⟩ := hT
    exact lt_of_lt_of_le hcminpos (hcmin i) |>.trans_le (hcmax i)
  have hlo : ∀ i, lam / cmax ≤ lam / c i := fun i =>
    (div_le_div_iff₀ hcmaxpos (hc i)).mpr (mul_le_mul_of_nonneg_left (hcmax i) hlam.le)
  have hhi : ∀ i, lam / c i ≤ lam / cmin := fun i =>
    (div_le_div_iff₀ (hc i) hcminpos).mpr (mul_le_mul_of_nonneg_left (hcmin i) hlam.le)
  have hmem : ∀ i ∈ T, max 0 (lam / c i - ε) = lam / c i - ε := by
    intro i hi
    have h := (hTmem i).mp hi
    exact max_eq_right (by linarith)
  have hapos : 0 < lam / cmax - ε := by linarith
  have hba : lam / cmax - ε ≤ lam / cmin - ε := by
    obtain ⟨i, hi⟩ := hT
    linarith [hlo i, hhi i]
  have hmi : ∀ i ∈ T, lam / cmax - ε ≤ max 0 (lam / c i - ε) := by
    intro i hi; rw [hmem i hi]; linarith [hlo i]
  have hMi : ∀ i ∈ T, max 0 (lam / c i - ε) ≤ lam / cmin - ε := by
    intro i hi; rw [hmem i hi]; linarith [hhi i]
  have hk := sum_sq_kantorovich_finset (fun i => max 0 (lam / c i - ε))
    (lam / cmax - ε) (lam / cmin - ε) T hapos hba hmi hMi
  have hsumpos : 0 < ∑ i ∈ T, max 0 (lam / c i - ε) := by
    apply Finset.sum_pos
    · intro j hj; rw [hmem j hj]; have := (hTmem j).mp hj; linarith
    · exact hT
  have hbpos : 0 < lam / cmin - ε := lt_of_lt_of_le hapos hba
  have hQ2 : 0 < ∑ i ∈ T, (max 0 (lam / c i - ε)) ^ 2 := by
    obtain ⟨i, hi⟩ := hT
    have h1 : 0 < max 0 (lam / c i - ε) := by
      apply lt_of_lt_of_le _ (le_max_right _ _)
      have := (hTmem i).mp hi; linarith
    exact Finset.sum_pos
      (fun j hj => sq_pos_of_pos
        (lt_of_lt_of_le (by have := (hTmem j).mp hj; linarith) (le_max_right _ _))) ⟨i, hi⟩
  have hsumpos : 0 < ∑ i ∈ T, max 0 (lam / c i - ε) := by
    obtain ⟨i, hi⟩ := hT
    have h1 : 0 < max 0 (lam / c i - ε) := by
      apply lt_of_lt_of_le _ (le_max_right _ _)
      have := (hTmem i).mp hi; linarith
    exact Finset.sum_pos (fun j hj => by rw [hmem j hj]; have := (hTmem j).mp hj; linarith) ⟨i, hi⟩
  have hden : 0 < ((lam / cmin - ε) + (lam / cmax - ε)) ^ 2 :=
    sq_pos_of_pos (by linarith)
  have hknn : 0 ≤ (T.card : ℝ) * 4 * (lam / cmax - ε) * (lam / cmin - ε) := by
    positivity
  apply (div_le_div_iff₀ hden hQ2).2
  nlinarith [hk, mul_nonneg hden.le hknn]

/-- **Нижняя граница ранга из штрафа `−λ·log det`.** Если среднее геометрическое спектра не
меньше `m` (эквивалент `log det(C) ≥ 2d·log m`; AM-GM задан посылкой `d·m ≤ Σ s`) и `s ≤ M`,
то `erank = (Σ s)²/Σ s² ≥ d·(m/M)²`: штраф за `log det` не даёт спектру схлопнуться. -/
theorem erank_ge_of_logdet_bound {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → ℝ) (d m M : ℝ)
    (hd : d = Fintype.card ι) (hd0 : 0 ≤ d) (hm : 0 ≤ m) (hM : 0 < M)
    (ham : d * m ≤ ∑ i, s i) (hsM : ∀ i, s i ≤ M) (hs0 : ∀ i, 0 ≤ s i) :
    d * (m / M) ^ 2 * (∑ i, (s i) ^ 2) ≤ (∑ i, s i) ^ 2 := by
  have hsum : (∑ i, s i ^ 2) ≤ d * M ^ 2 := by
    rw [hd]
    calc (∑ i, s i ^ 2) ≤ ∑ i, M ^ 2 := Finset.sum_le_sum fun i _ =>
          (sq_le_sq₀ (hs0 i) hM.le).2 (hsM i)
      _ = (Fintype.card ι : ℝ) * M ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hS : d * m ≤ ∑ i, s i := ham
  have hnn : 0 ≤ ∑ i, s i := Finset.sum_nonneg fun i _ => hs0 i
  have hsq : (d * m) ^ 2 ≤ (∑ i, s i) ^ 2 := (sq_le_sq₀ (mul_nonneg hd0 hm) hnn).2 hS
  have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
  calc d * (m / M) ^ 2 * (∑ i, (s i) ^ 2)
      ≤ d * (m / M) ^ 2 * (d * M ^ 2) := mul_le_mul_of_nonneg_left hsum
        (mul_nonneg hd0 (sq_nonneg _))
    _ = (d * m) ^ 2 := by field_simp
    _ ≤ (∑ i, s i) ^ 2 := hsq
end Hagi.Information.ErankKantorovich
