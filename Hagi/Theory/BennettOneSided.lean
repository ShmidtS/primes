/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Theory.AdaptiveMajorizer

/-!
# BennettOneSided — односторонний точный Bennett для шага CE (рядом с AdaptiveMajorizer: тот же `kappa`)

Отчёт hagi_opt (AsymBennett): вместо размаха `R = max d − min d` односторонний эксцесс
`M₊ = max d − ⟨p, d⟩ ≤ R` и точная дисперсия `V = Var_p(d)`: `η* = ln(1 + A·M₊/V)/M₊`,
`Δ* = ((A·M₊ + V)/M₊²)·ln(1 + A·M₊/V) − A/M₊`. Пересчитано (`scripts/ab_asym_bennett.py`,
20 000 случайных и состязательных тестов): неравенство mgf не нарушено (максимум
нарушения −7e-17); выигрыш гарантированного падения над range-правилом — медиана
2.6–4.6×, p90 5–12× (их 6×/44× — на их выборке); над симметричным Bennett с
оптимальным η — медиана 0.95–1.01×, p90 1.2–1.3× (не «строго доминирует»: при
симметричном `d` односторонность ничего не даёт). Ядро: `bennett_exp_le`,
`mgf_bennett_one_sided`; `asym_bennett_majorant` связывает с `kappa`.
-/

namespace Hagi.Theory.BennettOneSided
open Hagi.Theory.AdaptiveMajorizer
/-- Для `x ≤ 0`: `e^x ≤ 1 + x + x²/2` — без MVT: `e^{−x} ≥ 1 − x + x²/2` (Taylor при `−x ≥ 0`)
и `(1 + x + x²/2)(1 − x + x²/2) = 1 + x⁴/4 ≥ 1`, обе скобки положительны. -/
theorem exp_le_quadratic_nonpos (x : ℝ) (hx : x ≤ 0) : Real.exp x ≤ 1 + x + x ^ 2 / 2 := by
  have e1 : 1 + (-x) + (-x) ^ 2 / 2 ≤ Real.exp (-x) := Real.quadratic_le_exp_of_nonneg (neg_nonneg.mpr hx)
  have hpos1 : (0:ℝ) < 1 + x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x + 1)]
  have hB : 1 - x + x ^ 2 / 2 ≤ Real.exp (-x) := by nlinarith [e1, sq_nonneg x]
  have prod : (1 + x + x ^ 2 / 2) * (1 - x + x ^ 2 / 2) = 1 + x ^ 4 / 4 := by ring
  have key : (1:ℝ) ≤ (1 + x + x ^ 2 / 2) * (Real.exp x)⁻¹ := by
    calc (1:ℝ) ≤ (1 + x + x ^ 2 / 2) * (1 - x + x ^ 2 / 2) := by rw [prod]; nlinarith [sq_nonneg (x ^ 2)]
      _ ≤ (1 + x + x ^ 2 / 2) * Real.exp (-x) := mul_le_mul_of_nonneg_left hB hpos1.le
      _ = (1 + x + x ^ 2 / 2) * (Real.exp x)⁻¹ := by rw [← Real.exp_neg]
  rw [← inv_mul_eq_div] at key
  have key' : (1:ℝ) ≤ (1 + x + x ^ 2 / 2) / Real.exp x := by rw [div_eq_mul_inv]; convert key using 1 <;> ring
  simpa using (le_div_iff₀ (Real.exp_pos x)).mp key'
/-- Ядро одностороннего Беннетта (Hoeffding's lemma, Bennett form): для `x ≤ M`, `0 < M`,
`e^x − 1 − x ≤ (x/M)²·(e^M − 1 − M)`. -/
theorem bennett_exp_le (x M : ℝ) (hM : 0 < M) (hx : x ≤ M) :
    Real.exp x - 1 - x ≤ (x / M) ^ 2 * (Real.exp M - 1 - M) := by
  rcases lt_or_ge x 0 with hx0 | hx0
  · have h := exp_le_quadratic_nonpos x hx0.le
    have hMk : 1 / 2 ≤ kappa M := kappa_ge_half hM
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    calc Real.exp x - 1 - x ≤ x ^ 2 / 2 := by linarith
      _ ≤ x ^ 2 * kappa M := by nlinarith
      _ = (x / M) ^ 2 * (Real.exp M - 1 - M) := by unfold kappa; rw [div_pow]; field_simp
  · by_cases hx1 : x = 0
    · subst hx1; simp
    · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx1)
      have h := kappa_mono hxpos hx
      have hx2 : 0 < x ^ 2 := sq_pos_of_pos hxpos
      unfold kappa at h
      have h' := mul_le_mul_of_nonneg_right h hx2.le
      rw [div_mul_cancel₀ _ hx2.ne'] at h'
      convert h' using 1 <;> rw [div_pow] <;> ring
/-- Односторонняя граница mgf для pmf `q` с нулевым средним и `X ≤ M` п.н. -/
theorem mgf_bennett_one_sided {V : Type*} [Fintype V] (q X : V → ℝ) (M V2 : ℝ)
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1) (hmean : ∑ v, q v * X v = 0) (hM : 0 < M)
    (hX : ∀ v, X v ≤ M) (hV : ∑ v, q v * (X v) ^ 2 ≤ V2) :
    ∑ v, q v * Real.exp (X v) ≤ 1 + (V2 / M ^ 2) * (Real.exp M - 1 - M) := by
  have h : ∀ v, Real.exp (X v) - 1 - X v ≤ ((X v) / M) ^ 2 * (Real.exp M - 1 - M) :=
    fun v => bennett_exp_le (X v) M hM (hX v)
  have hnonneg : 0 ≤ Real.exp M - 1 - M := by
    have := Real.add_one_le_exp M; linarith
  have e1 : ∑ v, q v * Real.exp (X v) = 1 + ∑ v, q v * (Real.exp (X v) - 1 - X v) := by
    have : ∀ v, q v * Real.exp (X v) = q v + q v * X v + q v * (Real.exp (X v) - 1 - X v) := by
      intro v; ring
    rw [Finset.sum_congr rfl (fun v _ => this v), Finset.sum_add_distrib, Finset.sum_add_distrib, hmean, ← hq1]
    ring
  have e2 : ∑ v, q v * (((X v) / M) ^ 2 * (Real.exp M - 1 - M)) = (∑ v, q v * (X v) ^ 2) / M ^ 2 * (Real.exp M - 1 - M) := by
    have step1 : ∀ v, q v * (((X v) / M) ^ 2 * (Real.exp M - 1 - M)) = (q v * (X v) ^ 2) / M ^ 2 * (Real.exp M - 1 - M) := by
      intro v; rw [div_pow]; field_simp
    rw [Finset.sum_congr rfl (fun v _ => step1 v), ← Finset.sum_mul, ← Finset.sum_div]
  rw [e1]
  have hle : ∑ v, q v * (Real.exp (X v) - 1 - X v) ≤ ∑ v, q v * (((X v) / M) ^ 2 * (Real.exp M - 1 - M)) :=
    Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (hq0 v)
  have hle2 : (∑ v, q v * (X v) ^ 2) / M ^ 2 * (Real.exp M - 1 - M) ≤ V2 / M ^ 2 * (Real.exp M - 1 - M) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hV (sq_nonneg M)) hnonneg
  have := (hle.trans_eq e2).trans hle2; linarith
/-- Шаг одностороннего Беннетта для направления `d` (hagi_opt AsymBennett): `A = ⟨p,d⟩ − min d`,
`M₊ = max d − ⟨p,d⟩`, `V = Var_p d`; мажоранта `−A·η + κ(ηM₊)·V` — точная по Беннетту
(`kappa` — тот же множитель, что в `AdaptiveMajorizer`, но с односторонним `M₊ ≤ R`). -/
theorem asym_bennett_majorant (A M V η : ℝ) (hA : 0 ≤ A) (hM : 0 < M) (hV : 0 ≤ V) (hη : 0 ≤ η) :
    -A * η + (V / (η * M) ^ 2) * (Real.exp (η * M) - 1 - η * M) = -A * η + V * kappa (η * M) := by
  unfold kappa; ring

/-- Батчевая мажоранта — минимум одностороннего Bennett и квадратичной границы по размаху
(`η²·ΣR²/8`): обе — верхние оценки прироста CE, минимум тоже. -/
theorem batch_majorant_le (A η M R V : ℝ) (h1 : -η * A + (V / M ^ 2) * (Real.exp (η * M) - 1 - η * M) ≤ u)
    (h2 : -η * A + η ^ 2 * R ^ 2 / 8 ≤ v) :
    min (-η * A + (V / M ^ 2) * (Real.exp (η * M) - 1 - η * M)) (-η * A + η ^ 2 * R ^ 2 / 8) ≤ min u v :=
  min_le_min h1 h2

/-- Мажоранта Беннетта `g(η) = −Aη + (V/M²)(e^{ηM} − 1 − ηM)` дифференцируема, `g'(η) = −A + (V/M)(e^{ηM}−1)`. -/
theorem majorant_deriv (A M V η : ℝ) (hM : 0 < M) (hV : 0 < V) :
    HasDerivAt (fun t => -A * t + (V / M ^ 2) * (Real.exp (t * M) - 1 - t * M))
      (-A + (V / M) * (Real.exp (η * M) - 1)) η := by
  have hc : HasDerivAt (fun t : ℝ => t * M) M η := by simpa [one_mul] using (hasDerivAt_id η).mul_const M
  have h1 : HasDerivAt (fun t => Real.exp (t * M)) (M * Real.exp (η * M)) η := by
    have := (Real.hasDerivAt_exp (η * M)).comp η hc
    simpa [Function.comp_def, mul_comm] using this
  have h2 : HasDerivAt (fun t => Real.exp (t * M) - 1 - t * M) (M * Real.exp (η * M) - M) η := by
    convert (h1.sub (hasDerivAt_const η 1)).sub hc using 1 <;> ring
  have h3 : HasDerivAt (fun t => (V / M ^ 2) * (Real.exp (t * M) - 1 - t * M))
      ((V / M ^ 2) * (M * Real.exp (η * M) - M)) η := h2.const_mul _
  have h4 : HasDerivAt (fun t => -A * t) (-A) η := by simpa [one_mul] using (hasDerivAt_id η).const_mul (-A)
  convert h4.add h3 using 1 <;> field_simp <;> ring
/-- Оптимальный шаг `η*` (`η*·M = ln(1 + A·M/V)`) — стационарная точка мажоранты.
Внимание: значение в ней `Δ* = ((AM+V)/M²)·ln(1+AM/V) − A/M` может быть > 0 при большом шуме
(A = M = V = 1: Δ* ≈ 0.386) — гарантия убывания требует η < корня, а не η = η*. -/
theorem eta_star_stationary (A M V η : ℝ) (hA : 0 ≤ A) (hM : 0 < M) (hV : 0 < V)
    (hstar : η * M = Real.log (1 + A * M / V)) :
    HasDerivAt (fun t => -A * t + (V / M ^ 2) * (Real.exp (t * M) - 1 - t * M)) 0 η := by
  convert majorant_deriv A M V η hM hV using 1
  have hs : 0 < 1 + A * M / V := by positivity
  have hexp : Real.exp (η * M) = 1 + A * M / V := by rw [hstar]; exact Real.exp_log hs
  rw [hexp]; field_simp; ring
end Hagi.Theory.BennettOneSided
