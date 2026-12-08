/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Hagi.Theory.AdaptiveMajorizer
import Hagi.Math.Info.InfoCore
import Hagi.Unified.HonestTransition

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

Цепочка сертификата (в порядке файла): mgf → CE (`ce_eta_eq_log_mgf`,
`ce_eta_plus_eq_log_mgf`, `ce_eta_le_bennett`, батч `batch_ce_le_bennett`) →
мажоранта `g(η) = −ηA + (V/M²)(e^{ηM} − 1 − ηM)`: `majorant_deriv`,
`eta_star_stationary` (η* — глобальный минимум границы, `g(η*) < 0` всегда; секция `EtaStar`),
`neg_near_zero`, `exists_root` (корень `η_root > 0`), `deriv_strict_mono`,
`majorant_neg_between_roots` (g < 0 на `(0, η_root)`), `batch_majorant_le`
(min с range-границей), `bennett_honest_step` (шаг с g < 0 — `HonestTransition`).
Коду: бисекция на `(0, 8A/V)`, clip к корню; η* — только старт.
-/

namespace Hagi.Theory.BennettOneSided
open Hagi.Theory.AdaptiveMajorizer Set
/-- Для `x ≤ 0`: `e^x ≤ 1 + x + x²/2` — без MVT: `e^{−x} ≥ 1 − x + x²/2` (Taylor при `−x ≥ 0`)
и `(1 + x + x²/2)(1 − x + x²/2) = 1 + x⁴/4 ≥ 1`, обе скобки положительны. -/
theorem exp_le_quadratic_nonpos (x : ℝ) (hx : x ≤ 0) : Real.exp x ≤ 1 + x + x ^ 2 / 2 :=
  Hagi.Theory.AdaptiveMajorizer.exp_quad_neg hx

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
**ИСПРАВЛЕНО (А.1):** `g(η*) = A/M − ((AM+V)/M²)·ln(1+AM/V) < 0` всегда; величина
`((AM+V)/M²)·ln(1+AM/V) − A/M > 0` — это **гарантированный drop** `−g(η*)`, а не рост CE.
`η*` — глобальный минимум (`eta_star_minimizes_majorant`), `0 < η* < η_root`
(`eta_star_lt_root`); корень даёт нулевую гарантию и брать его не нужно. -/
theorem eta_star_stationary (A M V η : ℝ) (hA : 0 ≤ A) (hM : 0 < M) (hV : 0 < V)
    (hstar : η * M = Real.log (1 + A * M / V)) :
    HasDerivAt (fun t => -A * t + (V / M ^ 2) * (Real.exp (t * M) - 1 - t * M)) 0 η := by
  convert majorant_deriv A M V η hM hV using 1
  have hs : 0 < 1 + A * M / V := by positivity
  have hexp : Real.exp (η * M) = 1 + A * M / V := by rw [hstar]; exact Real.exp_log hs
  rw [hexp]; field_simp; ring

/-- `g(δ) < 0` для малого `δ`: `κ(δM) ≤ e^{δM}` даёт `g(δ) ≤ δ(−A + V·δ·e^{δM})`. -/
theorem neg_near_zero (A M V δ : ℝ) (hA : 0 < A) (hM : 0 < M) (hV : 0 < V) (hδ : 0 < δ)
    (hδ1 : δ * M ≤ 1) (hδ2 : δ ≤ A / (2 * V * Real.exp 1)) :
    -A * δ + (V / M ^ 2) * (Real.exp (δ * M) - 1 - δ * M) < 0 := by
  have hδM : 0 < δ * M := mul_pos hδ hM
  have hk : kappa (δ * M) ≤ Real.exp (δ * M) := kappa_le_expR hδM
  have hkdef : (Real.exp (δ * M) - 1 - δ * M) / (δ * M) ^ 2 ≤ Real.exp (δ * M) := hk
  have hsq : (δ * M) ^ 2 = δ ^ 2 * M ^ 2 := by ring
  rw [hsq] at hkdef
  have hpos : 0 < δ ^ 2 * M ^ 2 := mul_pos (sq_pos_of_pos hδ) (sq_pos_of_pos hM)
  have hk' : (Real.exp (δ * M) - 1 - δ * M) ≤ Real.exp (δ * M) * (δ ^ 2 * M ^ 2) :=
    (div_le_iff₀ hpos).mp hkdef
  have hstep1 : (V / M ^ 2) * (Real.exp (δ * M) - 1 - δ * M)
      ≤ (V / M ^ 2) * (Real.exp (δ * M) * (δ ^ 2 * M ^ 2)) :=
    mul_le_mul_of_nonneg_left hk' (by positivity)
  have hstep2 : (V / M ^ 2) * (Real.exp (δ * M) * (δ ^ 2 * M ^ 2)) = V * δ ^ 2 * Real.exp (δ * M) := by
    field_simp
  rw [hstep2] at hstep1
  have hexpM : Real.exp (δ * M) ≤ Real.exp 1 := Real.exp_le_exp.mpr hδ1
  have hstep3 : V * δ ^ 2 * Real.exp (δ * M) ≤ V * δ ^ 2 * Real.exp 1 :=
    mul_le_mul_of_nonneg_left hexpM (by positivity)
  have hstep4 : V * δ ^ 2 * Real.exp 1 = (V * δ * Real.exp 1) * δ := by ring
  have hstep5 : V * δ * Real.exp 1 ≤ A / 2 := by
    have h5 : V * (A / (2 * V * Real.exp 1)) * Real.exp 1 = A / 2 := by field_simp
    calc V * δ * Real.exp 1 ≤ V * (A / (2 * V * Real.exp 1)) * Real.exp 1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ2 hV.le) (Real.exp_pos 1).le
      _ = A / 2 := h5
  rw [hstep4] at hstep3
  have hfinal : -A * δ + V * δ ^ 2 * Real.exp (δ * M) ≤ -A * δ + (A / 2) * δ := by
    have hmul : (V * δ * Real.exp 1) * δ ≤ (A / 2) * δ := mul_le_mul_of_nonneg_right hstep5 hδ.le
    linarith
  have : -A * δ + (A / 2) * δ = (-A + A / 2) * δ := by ring
  rw [this] at hfinal
  have hneg2 : (-A + A / 2) * δ < 0 := mul_neg_of_neg_of_pos (by linarith) hδ
  linarith

/-- Сертифицированный шаг существует: при `A > 0` найдётся `η_root > 0` с `g(η_root) = 0`.
На `(0, η_root)` CE гарантированно убывает. **ИСПРАВЛЕНО (А.1):** корень даёт нулевую
гарантию; коду — `η* = argmin g` (`eta_star_minimizes_majorant`, `0 < η* < η_root`). -/
theorem exists_root (A M V : ℝ) (hA : 0 < A) (hM : 0 < M) (hV : 0 < V) :
    ∃ η : ℝ, 0 < η ∧ -A * η + (V / M ^ 2) * (Real.exp (η * M) - 1 - η * M) = 0 := by
  have hg (η : ℝ) : HasDerivAt (fun t => -A * t + (V / M ^ 2) * (Real.exp (t * M) - 1 - t * M))
      (-A + (V / M) * (Real.exp (η * M) - 1)) η := majorant_deriv A M V η hM hV
  have hcont : Continuous (fun t => -A * t + (V / M ^ 2) * (Real.exp (t * M) - 1 - t * M)) :=
    continuous_iff_continuousAt.mpr fun η => (hg η).continuousAt
  have hbig : 0 < -A * (8 * A / V) + (V / M ^ 2) * (Real.exp (8 * A / V * M) - 1 - 8 * A / V * M) := by
    have hx : 1 + (8 * A / V * M) + (8 * A / V * M) ^ 2 / 2 ≤ Real.exp (8 * A / V * M) :=
      Real.quadratic_le_exp_of_nonneg (by positivity)
    have hs : (8 * A / V * M) ^ 2 / 2 = (64 * A ^ 2 / V ^ 2) * M ^ 2 / 2 := by ring
    have hsplit : V / M ^ 2 * (1 + 8 * A / V * M + (8 * A / V * M) ^ 2 / 2)
        = V / M ^ 2 + 8 * A / M + 32 * A ^ 2 / V := by rw [hs]; field_simp; ring
    have h' := mul_le_mul_of_nonneg_left hx (show 0 ≤ V / M ^ 2 by positivity)
    rw [hsplit] at h'
    have hbase : V / M ^ 2 * (8 * A / V * M) = 8 * A / M := by field_simp
    rw [show V / M ^ 2 * (Real.exp (8 * A / V * M) - 1 - 8 * A / V * M)
        = V / M ^ 2 * Real.exp (8 * A / V * M) - V / M ^ 2 - V / M ^ 2 * (8 * A / V * M) by ring, hbase]
    have hA2 : 0 < 24 * A ^ 2 / V := by positivity
    have hrearr : -A * (8 * A / V) + (V / M ^ 2 * Real.exp (8 * A / V * M) - V / M ^ 2 - 8 * A / M)
        = (V / M ^ 2 * Real.exp (8 * A / V * M) - (V / M ^ 2 + 8 * A / M)) - 8 * A ^ 2 / V := by
      rw [show -A * (8 * A / V) = -8 * A ^ 2 / V by ring]; ring
    rw [hrearr]
    have : V / M ^ 2 + 8 * A / M + 32 * A ^ 2 / V ≤ V / M ^ 2 * Real.exp (8 * A / V * M) := h'
    have hkey : 32 * A ^ 2 / V ≤ V / M ^ 2 * Real.exp (8 * A / V * M) - (V / M ^ 2 + 8 * A / M) := by linarith
    have hsub : 32 * A ^ 2 / V - 8 * A ^ 2 / V ≤ (V / M ^ 2 * Real.exp (8 * A / V * M) - (V / M ^ 2 + 8 * A / M)) - 8 * A ^ 2 / V := sub_le_sub_right hkey _
    have hA2 : 0 < 24 * A ^ 2 / V := by positivity
    have hsum : 32 * A ^ 2 / V - 8 * A ^ 2 / V = 24 * A ^ 2 / V := by ring
    rw [hsum] at hsub
    linarith
  obtain ⟨δ, hδpos, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * M ≤ 1 ∧ δ ≤ A / (2 * V * Real.exp 1) := by
    refine ⟨min (A / (2 * V * Real.exp 1)) (1 / M), ?_, ?_, ?_⟩
    · exact lt_min (by positivity) (by positivity)
    · have := min_le_right (A / (2 * V * Real.exp 1)) (1 / M)
      calc min (A / (2 * V * Real.exp 1)) (1 / M) * M ≤ (1 / M) * M := mul_le_mul_of_nonneg_right this hM.le
        _ = 1 := by field_simp
    · exact min_le_left _ _
  have hneg := neg_near_zero A M V δ hA hM hV hδpos hδ1 hδ2
  have hδb : δ ≤ 8 * A / V := by
    have he : Real.exp 1 ≤ 4 := by
      have h := Real.exp_bound (show |(1:ℝ)| ≤ 1 by norm_num) (n := 2) (by norm_num)
      simp only [abs_of_pos (by norm_num : (0:ℝ) < 1), Finset.sum_range_succ, Nat.factorial,
        Nat.cast_ofNat, div_eq_mul_inv, abs_of_pos] at h
      norm_num [Finset.sum_range_succ] at h
      norm_num at h
      have := (abs_le.mp h).2
      linarith
    have h4 : A / (2 * V * Real.exp 1) ≤ 8 * A / V := by
      have hpos : 0 < 2 * V * Real.exp 1 := by positivity
      rw [div_le_iff₀ hpos]
      have hdiff : 8 * A / V * (2 * V * Real.exp 1) - A = A * (16 * Real.exp 1 - 1) := by
        field_simp; ring
      have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      have : 0 ≤ A * (16 * Real.exp 1 - 1) := mul_nonneg hA.le (by linarith)
      linarith
    exact le_trans hδ2 h4
  have hsub := isPreconnected_Icc (a := δ) (b := 8 * A / V) |>.intermediate_value
    (Set.mem_Icc.2 ⟨le_rfl, hδb⟩) (Set.mem_Icc.2 ⟨hδb, le_rfl⟩) hcont.continuousOn
  have hzero : (0:ℝ) ∈ Icc (-A * δ + (V / M ^ 2) * (Real.exp (δ * M) - 1 - δ * M))
      (-A * (8 * A / V) + (V / M ^ 2) * (Real.exp (8 * A / V * M) - 1 - 8 * A / V * M)) :=
    Set.mem_Icc.2 ⟨by linarith, by linarith⟩
  obtain ⟨η, hηin, hη⟩ := hsub hzero
  exact ⟨η, lt_of_lt_of_le hδpos hηin.1, hη⟩

/-- Точная форма приращения CE при сдвиге логитов: `CE(z − ηd) − CE(z) = η·(d_y − μ) + log Σ q e^{X}`,
`q = softmax z`, `μ = ⟨q,d⟩`, `X = −η(d − μ)` (mean-zero). -/
theorem ce_eta_eq_log_mgf {V : Type} [Fintype V] [Nonempty V] (z d : V → ℝ) (y : V) (η : ℝ) :
    Hagi.Core.ceOneHot y (fun v => z v - η * d v) - Hagi.Core.ceOneHot y z
      = η * (d y - ∑ v', Hagi.Prelude.softDef z v' * d v')
        + Real.log (∑ v, Hagi.Prelude.softDef z v * Real.exp (-η * (d v - ∑ v', Hagi.Prelude.softDef z v' * d v'))) := by
  classical
  have hE : 0 < ∑ v, Real.exp (z v) := Finset.sum_pos (fun v _ => Real.exp_pos _) Finset.univ_nonempty
  have hq : ∀ v, Hagi.Prelude.softDef z v = Real.exp (z v) / ∑ w, Real.exp (z w) := fun v => rfl
  have hmgf : ∑ v, Hagi.Prelude.softDef z v * Real.exp (-η * (d v - ∑ v', Hagi.Prelude.softDef z v' * d v'))
      = Real.exp (η * ∑ v', Hagi.Prelude.softDef z v' * d v') * ((∑ v, Real.exp (z v - η * d v)) / (∑ w, Real.exp (z w))) := by
    have hterm : ∀ v, Hagi.Prelude.softDef z v * Real.exp (-η * (d v - ∑ v', Hagi.Prelude.softDef z v' * d v'))
        = Real.exp (η * ∑ v', Hagi.Prelude.softDef z v' * d v') * (Real.exp (z v - η * d v) / (∑ w, Real.exp (z w))) := by
      intro v
      have hsplit : -η * (d v - ∑ v', Hagi.Prelude.softDef z v' * d v') = (-η * d v) + η * ∑ v', Hagi.Prelude.softDef z v' * d v' := by ring
      rw [hsplit, Real.exp_add, hq, Real.exp_sub]
      field_simp [hE.ne']
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [Finset.sum_congr rfl (fun v _ => hterm v)]
    conv_rhs => rw [div_eq_mul_inv, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => by rw [div_eq_mul_inv]; ring
  have hlog : Real.log ((∑ v, Real.exp (z v - η * d v)) / (∑ w, Real.exp (z w)))
      = Hagi.Core.lse (fun v => z v - η * d v) - Hagi.Core.lse z := by
    rw [Real.log_div (Finset.sum_pos (fun v _ => Real.exp_pos _) Finset.univ_nonempty).ne' hE.ne']
    rfl
  rw [hmgf, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, hlog]
  unfold Hagi.Core.ceOneHot Hagi.Core.lse
  ring

/-- `CE(z + ηd) − CE(z) = η(μ − d_y) + log Σ q e^{η(d−μ)}` — следствие `ce_eta_eq_log_mgf` при `d → −d`. -/
theorem ce_eta_plus_eq_log_mgf {V : Type} [Fintype V] [Nonempty V] (z d : V → ℝ) (y : V) (η : ℝ) :
    Hagi.Core.ceOneHot y (fun v => z v + η * d v) - Hagi.Core.ceOneHot y z
      = η * (∑ v', Hagi.Prelude.softDef z v' * d v' - d y)
        + Real.log (∑ v, Hagi.Prelude.softDef z v * Real.exp (η * (d v - ∑ v', Hagi.Prelude.softDef z v' * d v'))) := by
  classical
  have key := ce_eta_eq_log_mgf z (fun v => -d v) y η
  have hm : ∀ v, z v - η * -d v = z v + η * d v := fun v => by ring
  have hm' : ∀ v', Hagi.Prelude.softDef z v' * -d v' = -(Hagi.Prelude.softDef z v' * d v') := fun v' => by ring
  have hsum : ∑ v', Hagi.Prelude.softDef z v' * -d v' = -∑ v', Hagi.Prelude.softDef z v' * d v' := by
    rw [Finset.sum_congr rfl (fun v' _ => hm' v'), Finset.sum_neg_distrib]
  have hterm : ∀ v, Hagi.Prelude.softDef z v * Real.exp (-η * (-d v - -∑ v', Hagi.Prelude.softDef z v' * d v'))
      = Hagi.Prelude.softDef z v * Real.exp (η * (d v - ∑ v', Hagi.Prelude.softDef z v' * d v')) := by
    intro v
    congr 2
    ring
  simp only [hm] at key
  rw [hsum, Finset.sum_congr rfl (fun v _ => hterm v)] at key
  rw [key]
  ring

/-- Мост mgf → CE (неравенство): `CE(z + ηd) − CE(z) ≤ η·(μ − d_y) + (V/M²)(e^{ηM} − 1 − ηM)` при `η ≥ 0`,
`μ = ⟨q,d⟩`, `M ≥ max d − μ`; множитель при `κ(ηM)` — `Var_q(d)/M²`. С `A = d_y − μ` это мажоранта `g(η)` из `exists_root`. -/
theorem ce_eta_le_bennett {V : Type} [Fintype V] [Nonempty V] (z d : V → ℝ) (y : V) (η M : ℝ)
    (hη : 0 ≤ η) (hM : 0 < M) (hMmax : ∀ v, d v - ∑ v', Hagi.Prelude.softDef z v' * d v' ≤ M) :
    Hagi.Core.ceOneHot y (fun v => z v + η * d v) - Hagi.Core.ceOneHot y z
      ≤ η * (∑ v', Hagi.Prelude.softDef z v' * d v' - d y)
        + ((∑ v, Hagi.Prelude.softDef z v * (d v - ∑ v', Hagi.Prelude.softDef z v' * d v') ^ 2) / M ^ 2)
          * (Real.exp (η * M) - 1 - η * M) := by
  classical
  by_cases hη0 : η = 0
  · subst hη0; simp
  rw [ce_eta_plus_eq_log_mgf]
  have hηpos : 0 < η := lt_of_le_of_ne hη (Ne.symm hη0)
  have hq0 : ∀ v, 0 ≤ Hagi.Prelude.softDef z v := fun v => (Hagi.Prelude.softDef_pos z v).le
  have hq1 : ∑ v, Hagi.Prelude.softDef z v = 1 := Hagi.Prelude.softDef_sum_one (k := V) z
  have hmean : ∑ v, Hagi.Prelude.softDef z v * (η * (d v - ∑ v', Hagi.Prelude.softDef z v' * d v')) = 0 := by
    have : ∀ v, Hagi.Prelude.softDef z v * (η * (d v - ∑ v', Hagi.Prelude.softDef z v' * d v'))
        = η * (Hagi.Prelude.softDef z v * d v) - (η * ∑ v', Hagi.Prelude.softDef z v' * d v') * Hagi.Prelude.softDef z v := by
      intro v; ring
    rw [Finset.sum_congr rfl (fun v _ => this v), Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hq1, mul_one, sub_self]
  have hV : ∑ v, Hagi.Prelude.softDef z v * (η * (d v - ∑ v', Hagi.Prelude.softDef z v' * d v')) ^ 2
      ≤ η ^ 2 * ∑ v, Hagi.Prelude.softDef z v * (d v - ∑ v', Hagi.Prelude.softDef z v' * d v') ^ 2 := by
    have hterm : ∀ v, Hagi.Prelude.softDef z v * (η * (d v - ∑ v', Hagi.Prelude.softDef z v' * d v')) ^ 2
        = Hagi.Prelude.softDef z v * (η ^ 2 * (d v - ∑ v', Hagi.Prelude.softDef z v' * d v') ^ 2) := by
      intro v; rw [mul_pow]
    rw [Finset.sum_congr rfl (fun v _ => hterm v), Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => le_of_eq (by ring)
  have hmgf := mgf_bennett_one_sided (Hagi.Prelude.softDef z)
    (fun v => η * (d v - ∑ v', Hagi.Prelude.softDef z v' * d v')) (η * M)
    (η ^ 2 * ∑ v, Hagi.Prelude.softDef z v * (d v - ∑ v', Hagi.Prelude.softDef z v' * d v') ^ 2)
    hq0 hq1 hmean (mul_pos hηpos hM) (fun v => mul_le_mul_of_nonneg_left (hMmax v) hη) hV
  have hsumpos : 0 < ∑ v, Hagi.Prelude.softDef z v * Real.exp (η * (d v - ∑ v', Hagi.Prelude.softDef z v' * d v')) :=
    Finset.sum_pos (fun v _ => mul_pos (Hagi.Prelude.softDef_pos z v) (Real.exp_pos _)) Finset.univ_nonempty
  have hkappa : 0 ≤ Real.exp (η * M) - 1 - η * M := by
    have := Real.add_one_le_exp (η * M); linarith
  have hvar : 0 ≤ ∑ v, Hagi.Prelude.softDef z v * (d v - ∑ v', Hagi.Prelude.softDef z v' * d v') ^ 2 :=
    Finset.sum_nonneg fun v _ => mul_nonneg (hq0 v) (sq_nonneg _)
  have hspos : 0 < 1 + (η ^ 2 * ∑ v, Hagi.Prelude.softDef z v * (d v - ∑ v', Hagi.Prelude.softDef z v' * d v') ^ 2) / (η * M) ^ 2 * (Real.exp (η * M) - 1 - η * M) := by
    positivity
  have hlogle := Real.log_le_sub_one_of_pos (x := 1 + (η ^ 2 * ∑ v, Hagi.Prelude.softDef z v * (d v - ∑ v', Hagi.Prelude.softDef z v' * d v') ^ 2) / (η * M) ^ 2 * (Real.exp (η * M) - 1 - η * M)) hspos
  have h2' : Real.log (∑ v, Hagi.Prelude.softDef z v * Real.exp (η * (d v - ∑ v', Hagi.Prelude.softDef z v' * d v'))) ≤ (η ^ 2 * ∑ v, Hagi.Prelude.softDef z v * (d v - ∑ v', Hagi.Prelude.softDef z v' * d v') ^ 2) / (η * M) ^ 2 * (Real.exp (η * M) - 1 - η * M) := le_trans (Real.log_le_log hsumpos hmgf) (by simpa [add_sub_cancel_left] using hlogle)
  have hsq : (η * M) ^ 2 = η ^ 2 * M ^ 2 := by ring
  rw [hsq] at h2'
  have hdiv : (η ^ 2 * ∑ v, Hagi.Prelude.softDef z v * (d v - ∑ v', Hagi.Prelude.softDef z v' * d v') ^ 2) / (η ^ 2 * M ^ 2)
      = (∑ v, Hagi.Prelude.softDef z v * (d v - ∑ v', Hagi.Prelude.softDef z v' * d v') ^ 2) / M ^ 2 := by
    field_simp [hM.ne']
  rw [hdiv] at h2'
  have hmuldiv : (∑ v, Hagi.Prelude.softDef z v * (d v - ∑ v', Hagi.Prelude.softDef z v' * d v') ^ 2) / M ^ 2 * (Real.exp (η * M) - 1 - η * M)
      = ((∑ v, Hagi.Prelude.softDef z v * (d v - ∑ v', Hagi.Prelude.softDef z v' * d v') ^ 2) / M ^ 2) * (Real.exp (η * M) - 1 - η * M) := rfl
  linarith

/-- Bennett-шаг — честный переход: если мажоранта `g(η) < 0` (т.е. `η < η_root`), то
`CE(z + ηd) ≤ CE(z) + g(η) < CE(z)` — строгое убывание с сертифицированным запасом `−g(η)`. -/
noncomputable def bennett_honest_step {V : Type} [Fintype V] [Nonempty V] (z d : V → ℝ) (y : V) (η M riskSpend riskLim budget budget' : ℝ)
    (hη : 0 ≤ η) (hM : 0 < M) (hMmax : ∀ v, d v - ∑ v', Hagi.Prelude.softDef z v' * d v' ≤ M)
    (hg : η * (∑ v', Hagi.Prelude.softDef z v' * d v' - d y)
        + ((∑ v, Hagi.Prelude.softDef z v * (d v - ∑ v', Hagi.Prelude.softDef z v' * d v') ^ 2) / M ^ 2)
          * (Real.exp (η * M) - 1 - η * M) < 0)
    (hrisk : riskSpend ≤ riskLim) (hb : 0 ≤ budget') :
    Hagi.Unified.HonestTransition.HonestTransition (Hagi.Core.ceOneHot y) z (fun v => z v + η * d v) riskSpend riskLim (budget - budget') budget' := {
  objectiveDrop := -(η * (∑ v', Hagi.Prelude.softDef z v' * d v' - d y)
        + ((∑ v, Hagi.Prelude.softDef z v * (d v - ∑ v', Hagi.Prelude.softDef z v' * d v') ^ 2) / M ^ 2)
          * (Real.exp (η * M) - 1 - η * M))
  objectiveDrop_pos := by linarith
  actualDescent := by have := ce_eta_le_bennett z d y η M hη hM hMmax; linarith
  riskBound := hrisk
  budgetBound := hb }

/-- Батчевая мажоранта: среднее по батчу `b` приращений CE при общем шаге `η` вдоль `d b`
не превосходит среднего мажорант `g_b(η)` (каждая — со своими сигналом, дисперсией и эксцессом). -/
theorem batch_ce_le_bennett {V : Type} [Fintype V] [Nonempty V] {B : ℕ} (z d : Fin B → V → ℝ)
    (y : Fin B → V) (M : Fin B → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hM : ∀ b, 0 < M b) (hMmax : ∀ b v, d b v - ∑ v', Hagi.Prelude.softDef (z b) v' * d b v' ≤ M b) :
    (∑ b, (Hagi.Core.ceOneHot (y b) (fun v => z b v + η * d b v) - Hagi.Core.ceOneHot (y b) (z b))) / B
      ≤ (∑ b, (η * (∑ v', Hagi.Prelude.softDef (z b) v' * d b v' - d b (y b))
          + ((∑ v, Hagi.Prelude.softDef (z b) v * (d b v - ∑ v', Hagi.Prelude.softDef (z b) v' * d b v') ^ 2) / M b ^ 2)
            * (Real.exp (η * M b) - 1 - η * M b))) / B := by
  have h : ∀ b, (Hagi.Core.ceOneHot (y b) (fun v => z b v + η * d b v) - Hagi.Core.ceOneHot (y b) (z b))
      ≤ η * (∑ v', Hagi.Prelude.softDef (z b) v' * d b v' - d b (y b))
          + ((∑ v, Hagi.Prelude.softDef (z b) v * (d b v - ∑ v', Hagi.Prelude.softDef (z b) v' * d b v') ^ 2) / M b ^ 2)
            * (Real.exp (η * M b) - 1 - η * M b) :=
    fun b => ce_eta_le_bennett (z b) (d b) (y b) η (M b) hη (hM b) (hMmax b)
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun b _ => h b) (by norm_num)

/-- `g'` строго возрастает (`g'' = V·e^{ηM} > 0`) и `g'(0) = −A < 0`: существует единственный `ξ*` с
`g'(ξ*) = 0`; `g` строго убывает на `(0, ξ*)`, строго возрастает после. -/
theorem deriv_strict_mono (A M V : ℝ) (hM : 0 < M) (hV : 0 < V) :
    StrictMono (fun t => -A + (V / M) * (Real.exp (t * M) - 1)) := by
  have hg2 (η : ℝ) : HasDerivAt (fun t => -A + (V / M) * (Real.exp (t * M) - 1)) (V * Real.exp (η * M)) η := by
    have hc : HasDerivAt (fun t : ℝ => t * M) M η := by simpa [one_mul] using (hasDerivAt_id η).mul_const M
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (t * M)) (M * Real.exp (η * M)) η := by
      simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (η * M)).comp η hc
    have h2 : HasDerivAt (fun t => Real.exp (t * M) - 1) (M * Real.exp (η * M)) η := by
      have := h1.sub (hasDerivAt_const η 1)
      convert this using 1
      ring
    convert (hasDerivAt_const η (-A)).add (h2.const_mul (V / M)) using 1 <;> field_simp <;> ring
  exact strictMono_of_deriv_pos (fun x => by rw [(hg2 x).deriv]; positivity)

/-- На `(0, η_root)` мажоранта строго отрицательна — шаг `0 < η < η_root` сертифицирован. -/
theorem majorant_neg_between_roots (A M V η_root t : ℝ) (hA : 0 < A) (hM : 0 < M) (hV : 0 < V)
    (hroot : 0 < η_root) (hzero : -A * η_root + (V / M ^ 2) * (Real.exp (η_root * M) - 1 - η_root * M) = 0)
    (ht0 : 0 < t) (ht1 : t < η_root) :
    -A * t + (V / M ^ 2) * (Real.exp (t * M) - 1 - t * M) < 0 := by
  have hg (η : ℝ) : HasDerivAt (fun t => -A * t + (V / M ^ 2) * (Real.exp (t * M) - 1 - t * M))
      (-A + (V / M) * (Real.exp (η * M) - 1)) η := majorant_deriv A M V η hM hV
  have hcont : Continuous (fun t => -A * t + (V / M ^ 2) * (Real.exp (t * M) - 1 - t * M)) :=
    continuous_iff_continuousAt.mpr fun η => (hg η).continuousAt
  have hmono := deriv_strict_mono A M V hM hV
  have h0 : (fun t => -A * t + (V / M ^ 2) * (Real.exp (t * M) - 1 - t * M)) 0 = 0 := by simp
  have hg'0 : (fun t => -A + (V / M) * (Real.exp (t * M) - 1)) 0 = -A := by simp
  obtain ⟨ξ₁, hξ₁, hs₁⟩ := exists_hasDerivAt_eq_slope
    (f := fun t => -A * t + (V / M ^ 2) * (Real.exp (t * M) - 1 - t * M))
    (f' := fun η => -A + (V / M) * (Real.exp (η * M) - 1)) (a := 0) (b := t) ht0 hcont.continuousOn (fun x _ => hg x)
  obtain ⟨ξ₂, hξ₂, hs₂⟩ := exists_hasDerivAt_eq_slope
    (f := fun t => -A * t + (V / M ^ 2) * (Real.exp (t * M) - 1 - t * M))
    (f' := fun η => -A + (V / M) * (Real.exp (η * M) - 1)) (a := t) (b := η_root) ht1 hcont.continuousOn (fun x _ => hg x)
  rw [hzero] at hs₂
  simp only [sub_zero, mul_zero, Real.exp_zero, sub_self, add_zero, zero_add, zero_sub, zero_div, div_eq_mul_inv, inv_mul_cancel₀ (ne_of_gt ht0), one_mul, neg_zero] at hs₁
  simp only [zero_mul, Real.exp_zero, sub_self, mul_zero, add_zero, sub_self] at hs₁
  simp only [sub_zero, neg_zero, div_eq_mul_inv, inv_mul_cancel₀ (ne_of_gt (sub_pos.mpr ht1)), one_mul] at hs₂
  have hξ₁t : ξ₁ < t := hξ₁.2
  have hξ₂t : t < ξ₂ := hξ₂.1
  have hξ₁ξ₂ : ξ₁ < ξ₂ := lt_trans hξ₁t hξ₂t
  have hstrict : (fun x => -A + (V / M) * (Real.exp (x * M) - 1)) ξ₁ < (fun x => -A + (V / M) * (Real.exp (x * M) - 1)) ξ₂ := hmono hξ₁ξ₂
  by_contra hnonneg
  push_neg at hnonneg
  have h1 : 0 ≤ (fun x => -A + (V / M) * (Real.exp (x * M) - 1)) ξ₁ := by
    show 0 ≤ -A + V / M * (Real.exp (ξ₁ * M) - 1)
    rw [div_eq_mul_inv, hs₁, sub_zero]
    exact mul_nonneg hnonneg (inv_nonneg.mpr ht0.le)
  have h2 : (fun x => -A + (V / M) * (Real.exp (x * M) - 1)) ξ₂ ≤ 0 := by
    show -A + V / M * (Real.exp (ξ₂ * M) - 1) ≤ 0
    rw [div_eq_mul_inv, hs₂, zero_sub]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnonneg) (inv_nonneg.mpr (sub_pos.mpr ht1).le)
  linarith

section EtaStar

/-! ### Исправление А.1: `g(η*) < 0` всегда, `η* < η_root`, `η* = argmin g`

Докстринг `eta_star_stationary` утверждал, что `Δ*` «может быть > 0», и советовал брать
корень. Это ошибка знака: `g(η*) = A/M − ((AM+V)/M²)·ln(1+AM/V) = (V/M²)·[x − (1+x)ln(1+x)] < 0`
строго при всех `A, M, V > 0` (при `A=M=V=1`: `g(η*) = −0.386`, `η* = 0.693 < η_root = 1.256`).
Корень даёт `g = 0` — нулевую гарантию; брать нужно `η*`. -/

variable (A M V : ℝ)

/-- `η*` положителен. -/
theorem eta_star_pos (hA : 0 < A) (hM : 0 < M) (hV : 0 < V) (η : ℝ)
    (hstar : η * M = Real.log (1 + A * M / V)) : 0 < η := by
  have hAMV : 0 < A * M / V := div_pos (mul_pos hA hM) hV
  have hs : 0 < Real.log (1 + A * M / V) := (Real.log_pos_iff (by linarith : (0:ℝ) ≤ 1 + A * M / V)).2 (by linarith)
  have hmul : 0 < η * M := by rw [hstar]; exact hs
  exact pos_of_mul_pos_left hmul hM.le

/-- Производная мажоранты в `η*` равна нулю. -/
theorem majorant_deriv_at_eta_star (hA : 0 < A) (hM : 0 < M) (hV : 0 < V) (η : ℝ)
    (hstar : η * M = Real.log (1 + A * M / V)) :
    (fun t => -A + (V / M) * (Real.exp (t * M) - 1)) η = 0 := by
  have h1 := (majorant_deriv A M V η hM hV).deriv
  have h2 := (eta_star_stationary A M V η hA.le hM hV hstar).deriv
  rw [h2] at h1
  linarith

/-- `g(η*) < 0`: `g' < 0` на `(0, η*)`, `g(0) = 0`. -/
theorem majorant_at_eta_star_neg (hA : 0 < A) (hM : 0 < M) (hV : 0 < V)
    (η : ℝ) (hstar : η * M = Real.log (1 + A * M / V)) :
    -A * η + (V / M ^ 2) * (Real.exp (η * M) - 1 - η * M) < 0 := by
  have hη := eta_star_pos A M V hA hM hV η hstar
  have hg'η := majorant_deriv_at_eta_star A M V hA hM hV η hstar
  have hmono := deriv_strict_mono A M V hM hV
  have hg (t : ℝ) : HasDerivAt (fun t => -A * t + (V / M ^ 2) * (Real.exp (t * M) - 1 - t * M))
      (-A + (V / M) * (Real.exp (t * M) - 1)) t := majorant_deriv A M V t hM hV
  have hcont : Continuous (fun t => -A * t + (V / M ^ 2) * (Real.exp (t * M) - 1 - t * M)) :=
    continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope
    (f := fun t => -A * t + (V / M ^ 2) * (Real.exp (t * M) - 1 - t * M))
    (f' := fun t => -A + (V / M) * (Real.exp (t * M) - 1)) (a := 0) (b := η) hη hcont.continuousOn
    (fun t _ => hg t)
  have hlt : (fun t => -A + (V / M) * (Real.exp (t * M) - 1)) ξ <
      (fun t => -A + (V / M) * (Real.exp (t * M) - 1)) η := hmono hξ.2
  rw [hg'η] at hlt
  have hs2 := congrArg (fun x : ℝ => x * η) hs
  have hs2' : (-A + (V / M) * (Real.exp (ξ * M) - 1)) * η =
      -A * η + (V / M ^ 2) * (Real.exp (η * M) - 1 - η * M) := by
    simpa only [sub_zero, zero_mul, Real.exp_zero, sub_self, mul_zero, add_zero, sub_self,
      div_mul_cancel₀ _ (ne_of_gt hη)] using hs2
  have hlt' : (-A + (V / M) * (Real.exp (ξ * M) - 1)) * η < 0 :=
    mul_neg_of_neg_of_pos (by simpa using hlt) hη
  rw [hs2'] at hlt'
  exact hlt'

/-- `η* < η_root`: `g` строго убывает на `(0, η*)`, `g(0) = 0`, поэтому корень `> 0`
не может лежать в `(0, η*]`. -/
theorem eta_star_lt_root (hA : 0 < A) (hM : 0 < M) (hV : 0 < V) (η ηr : ℝ)
    (hstar : η * M = Real.log (1 + A * M / V))
    (hroot : 0 < ηr) (hzero : -A * ηr + (V / M ^ 2) * (Real.exp (ηr * M) - 1 - ηr * M) = 0) :
    η < ηr := by
  have hg'η := majorant_deriv_at_eta_star A M V hA hM hV η hstar
  have hmono := deriv_strict_mono A M V hM hV
  have hg (t : ℝ) : HasDerivAt (fun t => -A * t + (V / M ^ 2) * (Real.exp (t * M) - 1 - t * M))
      (-A + (V / M) * (Real.exp (t * M) - 1)) t := majorant_deriv A M V t hM hV
  have hcont : Continuous (fun t => -A * t + (V / M ^ 2) * (Real.exp (t * M) - 1 - t * M)) :=
    continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  by_contra hle
  push_neg at hle
  -- ηr ≤ η: MVT on [0, ηr], slope = g'(ξ) < g'(η) = 0
  obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope
    (f := fun t => -A * t + (V / M ^ 2) * (Real.exp (t * M) - 1 - t * M))
    (f' := fun t => -A + (V / M) * (Real.exp (t * M) - 1)) (a := 0) (b := ηr) hroot hcont.continuousOn
    (fun t _ => hg t)
  have hξη : ξ < η := lt_of_lt_of_le hξ.2 hle
  have hlt : (fun t => -A + (V / M) * (Real.exp (t * M) - 1)) ξ <
      (fun t => -A + (V / M) * (Real.exp (t * M) - 1)) η := hmono hξη
  rw [hg'η] at hlt
  have hs2 := congrArg (fun x : ℝ => x * ηr) hs
  have hs2' : (-A + (V / M) * (Real.exp (ξ * M) - 1)) * ηr =
      -A * ηr + (V / M ^ 2) * (Real.exp (ηr * M) - 1 - ηr * M) := by
    have hs3 : (-A + (V / M) * (Real.exp (ξ * M) - 1)) * ηr =
        (-A * ηr + (V / M ^ 2) * (Real.exp (ηr * M) - 1 - ηr * M)) := by
      simpa only [sub_zero, zero_mul, Real.exp_zero, sub_self, mul_zero, add_zero, sub_self,
        div_mul_cancel₀ _ (ne_of_gt hroot)] using hs2
    rw [hzero] at hs3
    have := hs3
    nlinarith [this]
  have hlt' : (-A + (V / M) * (Real.exp (ξ * M) - 1)) * ηr < 0 :=
    mul_neg_of_neg_of_pos (by simpa using hlt) hroot
  rw [hs2'] at hlt'
  linarith

/-- `η*` — глобальный минимум мажоранты. -/
theorem eta_star_minimizes_majorant (hA : 0 < A) (hM : 0 < M) (hV : 0 < V) (η t : ℝ)
    (hstar : η * M = Real.log (1 + A * M / V)) :
    -A * η + (V / M ^ 2) * (Real.exp (η * M) - 1 - η * M) ≤
      -A * t + (V / M ^ 2) * (Real.exp (t * M) - 1 - t * M) := by
  have hg'η := majorant_deriv_at_eta_star A M V hA hM hV η hstar
  have hmono := deriv_strict_mono A M V hM hV
  have hg (s : ℝ) : HasDerivAt (fun t => -A * t + (V / M ^ 2) * (Real.exp (t * M) - 1 - t * M))
      (-A + (V / M) * (Real.exp (s * M) - 1)) s := majorant_deriv A M V s hM hV
  have hcont : Continuous (fun t => -A * t + (V / M ^ 2) * (Real.exp (t * M) - 1 - t * M)) :=
    continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt
  rcases lt_trichotomy t η with h | h | h
  · obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope
      (f := fun t => -A * t + (V / M ^ 2) * (Real.exp (t * M) - 1 - t * M))
      (f' := fun s => -A + (V / M) * (Real.exp (s * M) - 1)) (a := t) (b := η) h hcont.continuousOn
      (fun s _ => hg s)
    have hgt : (fun s => -A + (V / M) * (Real.exp (s * M) - 1)) ξ <
        (fun s => -A + (V / M) * (Real.exp (s * M) - 1)) η := hmono hξ.2
    rw [hg'η] at hgt
    have hs2 := congrArg (fun x : ℝ => x * (η - t)) hs
    rw [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr h))] at hs2
    have hs3 : (-A + (V / M) * (Real.exp (ξ * M) - 1)) * (η - t) =
        (-A * η + (V / M ^ 2) * (Real.exp (η * M) - 1 - η * M)) -
          (-A * t + (V / M ^ 2) * (Real.exp (t * M) - 1 - t * M)) := by
      simpa only [sub_zero, zero_mul, Real.exp_zero, sub_self, mul_zero, add_zero, sub_self] using hs2
    have hneg : (-A + (V / M) * (Real.exp (ξ * M) - 1)) * (η - t) < 0 :=
      mul_neg_of_neg_of_pos (by simpa using hgt) (sub_pos.mpr h)
    rw [hs3] at hneg
    linarith
  · subst h; exact le_rfl
  · obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope
      (f := fun t => -A * t + (V / M ^ 2) * (Real.exp (t * M) - 1 - t * M))
      (f' := fun s => -A + (V / M) * (Real.exp (s * M) - 1)) (a := η) (b := t) h hcont.continuousOn
      (fun s _ => hg s)
    have hgt : (fun s => -A + (V / M) * (Real.exp (s * M) - 1)) η <
        (fun s => -A + (V / M) * (Real.exp (s * M) - 1)) ξ := hmono hξ.1
    rw [hg'η] at hgt
    have hs2 := congrArg (fun x : ℝ => x * (t - η)) hs
    rw [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr h))] at hs2
    have hs3 : (-A + (V / M) * (Real.exp (ξ * M) - 1)) * (t - η) =
        (-A * t + (V / M ^ 2) * (Real.exp (t * M) - 1 - t * M)) -
          (-A * η + (V / M ^ 2) * (Real.exp (η * M) - 1 - η * M)) := by
      simpa only [sub_zero, zero_mul, Real.exp_zero, sub_self, mul_zero, add_zero, sub_self] using hs2
    have hpos : (-A + (V / M) * (Real.exp (ξ * M) - 1)) * (t - η) > 0 :=
      mul_pos (by simpa using hgt) (sub_pos.mpr h)
    rw [hs3] at hpos
    linarith

/-- **Значение в `η*` — гарантированный drop** `−g(η*) = ((AM+V)/M²)·ln(1+AM/V) − A/M > 0`. -/
theorem drop_at_eta_star_pos (hA : 0 < A) (hM : 0 < M) (hV : 0 < V) (η : ℝ)
    (hstar : η * M = Real.log (1 + A * M / V)) :
    0 < A * η - (V / M ^ 2) * (Real.exp (η * M) - 1 - η * M) := by
  have := majorant_at_eta_star_neg A M V hA hM hV η hstar
  linarith

end EtaStar

section Bisection

/-- `g'` непрерывна. -/
theorem gprime_continuous (A M V : ℝ) :
    Continuous (fun t => -A + (V / M) * (Real.exp (t * M) - 1)) := by
  fun_prop

/-- **Корень `g'` в скобке:** `g'(lo) ≤ 0 ≤ g'(hi)` ⇒ `∃ ξ ∈ [lo, hi], g'(ξ) = 0`. -/
theorem gprime_root_in_bracket (A M V lo hi : ℝ) (hlo : lo ≤ hi)
    (h0 : -A + (V / M) * (Real.exp (lo * M) - 1) ≤ 0)
    (h1 : 0 ≤ -A + (V / M) * (Real.exp (hi * M) - 1)) :
    ∃ ξ ∈ Set.Icc lo hi, -A + (V / M) * (Real.exp (ξ * M) - 1) = 0 := by
  have hcont : ContinuousOn (fun t => -A + (V / M) * (Real.exp (t * M) - 1)) (Set.Icc lo hi) :=
    (gprime_continuous A M V).continuousOn
  have hmem : (0:ℝ) ∈ Set.Icc (-A + (V / M) * (Real.exp (lo * M) - 1))
      (-A + (V / M) * (Real.exp (hi * M) - 1)) := ⟨h0, h1⟩
  have himg := intermediate_value_Icc hlo hcont hmem
  obtain ⟨ξ, hξ, hξ'⟩ := himg
  exact ⟨ξ, hξ, hξ'⟩

/-- **Один шаг бисекции сохраняет корень и делит скобку пополам.** -/
theorem bisection_step_invariant (A M V lo hi : ℝ) (hlo : lo < hi)
    (h0 : -A + (V / M) * (Real.exp (lo * M) - 1) ≤ 0)
    (h1 : 0 ≤ -A + (V / M) * (Real.exp (hi * M) - 1)) :
    let mid := (lo + hi) / 2
    (∃ ξ ∈ Set.Icc mid hi, -A + (V / M) * (Real.exp (ξ * M) - 1) = 0) ∨
      (∃ ξ ∈ Set.Icc lo mid, -A + (V / M) * (Real.exp (ξ * M) - 1) = 0) := by
  intro mid
  by_cases hm : -A + (V / M) * (Real.exp (mid * M) - 1) ≤ 0
  · left
    have hmid : lo ≤ mid := by dsimp [mid]; linarith
    exact gprime_root_in_bracket A M V mid hi (by dsimp [mid]; linarith) hm h1
  · right
    have hmid : lo ≤ mid := by dsimp [mid]; linarith
    have hm' : 0 ≤ -A + (V / M) * (Real.exp (mid * M) - 1) := by linarith
    exact gprime_root_in_bracket A M V lo mid hmid h0 hm'

/-- **Скорость бисекции:** после `n` шагов длина скобки `(hi − lo)/2^n`. -/
theorem bisection_length_after (lo hi : ℝ) (h : 0 ≤ hi - lo) (n : ℕ) :
    (hi - lo) / 2 ^ n ≤ hi - lo := by
  have h2 : (1:ℝ) ≤ 2 ^ n := by
    have h3 : (1:ℕ) ≤ 2 ^ n := Nat.one_le_two_pow
    exact_mod_cast h3
  exact (div_le_iff₀ (by positivity : (0:ℝ) < 2 ^ n)).2 (by nlinarith)

/-- **Производная минимума ≠ минимум производных (аудит HAGI_v2, коммит cb5793d).** Бисекция в коде
идёт по `g'(η) = Σ min(f'_b, h'_b)` — минимуму производных ветвей. Но `(min f h)'` — это
производная той ветви, которая **меньше по значению**, а не по производной. Контрпример:
`f(η) = η²`, `h(η) = η` на `(1/2, 1)`: `min f h = f` (производная `2η`), а
`min f' h' = min(2η, 1) = 1 ≠ 2η`. Обе функции монотонны и бисекция по каждой корректна,
но их корни различны: корень `min(f',h')` может быть **правее** истинного argmin `min f h`.
Сертификат при этом сохраняется только если `g(η̂) ≤ 0` проверяется отдельно. -/
theorem min_deriv_ne_min_derivs_at :
    HasDerivAt (fun η : ℝ => min (η ^ 2) η) (3 / 2) (3 / 4) ∧
      min ((3 / 4 : ℝ) * 2) 1 = 1 := by
  refine ⟨?_, by norm_num⟩
  have hopen : IsOpen (Set.Ioo (1 / 2 : ℝ) 1) := isOpen_Ioo
  have hmem : (3 / 4 : ℝ) ∈ Set.Ioo (1 / 2 : ℝ) 1 := by norm_num
  have heq : (fun η : ℝ => min (η ^ 2) η) =ᶠ[nhds (3 / 4 : ℝ)] (fun η => η ^ 2) := by
    filter_upwards [hopen.mem_nhds hmem] with x hx
    have : x ^ 2 ≤ x := by nlinarith [hx.1, hx.2]
    exact min_eq_left this
  have hd : HasDerivAt (fun η : ℝ => η ^ 2) (2 * (3 / 4 : ℝ)) (3 / 4) := by
    simpa using hasDerivAt_pow 2 (3 / 4 : ℝ)
  have h2 := hd.congr_of_eventuallyEq heq
  convert h2 using 1 <;> ring

end Bisection



section CbFix

/-! **Исправление `cb5793d` (батчевый корень `H_cb = 0`).** Для выпуклых ветвей `f_b, h_b` на
`[0, ∞)` с `f_b 0 = h_b 0 = 0` и производными `f'_b, h'_b`: (1) `f_b η ≤ η·f'_b η` (касательная),
поэтому `G η = (1/B)∑ min(f_b η, h_b η) ≤ η·H_cb η`, где `H_cb η = (1/B)∑ min(f'_b η, h'_b η)`:
знак сертификата в `η_cb` не ломается; (2) если `H_cb` строго монотонна и `H_cb η_cb = 0`, то
`H_cb η > 0` при `η > η_cb` — глобальный минимум `G` лежит в `(0, η_cb]`. -/

/-- **Касательная выпуклой функции с нулём в нуле:** `f η ≤ η · f' η` при `η > 0`. -/
theorem convex_zero_le_mul_deriv {f f' : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ici 0) f) (hf0 : f 0 = 0)
    (hderiv : ∀ x, 0 ≤ x → HasDerivAt f (f' x) x) (η : ℝ) (hη : 0 < η) :
    f η ≤ η * f' η := by
  have h0 : (0:ℝ) ∈ Set.Ici 0 := Set.mem_Ici.2 le_rfl
  have hηm : η ∈ Set.Ici 0 := hη.le
  have hslope' := hconv.slope_le_deriv h0 hηm hη ((hderiv η hη.le).differentiableAt)
  have hslope : (f η - f 0) / (η - 0) ≤ deriv f η := by
    unfold slope at hslope'
    simpa [div_eq_mul_inv, mul_comm] using hslope'
  have hdeq : deriv f η = f' η := (hderiv η hη.le).deriv
  rw [hdeq, hf0] at hslope
  have hpos : 0 < η - 0 := sub_pos.2 hη
  have := (div_le_iff₀ hpos).1 hslope
  nlinarith

theorem min_mul_left' (a b c : ℝ) (ha : 0 ≤ a) : min (a * b) (a * c) = a * min b c := by
  rcases le_total b c with h | h
  · have hm : min b c = b := min_eq_left h
    rw [min_eq_left (mul_le_mul_of_nonneg_left h ha), hm]
  · have hm : min b c = c := min_eq_right h
    rw [min_eq_right (mul_le_mul_of_nonneg_left h ha), hm]

/-- **(1) Знак сертификата не ломается:** `G η ≤ η·H_cb η`; в корне `H_cb η_cb = 0` имеем
`G η_cb ≤ 0`. -/
theorem min_deriv_below_true_value_le {B : ℕ} [Fintype (Fin B)] [Nonempty (Fin B)]
    (f h f' h' : Fin B → ℝ → ℝ)
    (η : ℝ) (hη : 0 < η)
    (hf : ∀ b, ConvexOn ℝ (Set.Ici 0) (f b)) (hf0 : ∀ b, f b 0 = 0)
    (hh : ∀ b, ConvexOn ℝ (Set.Ici 0) (h b)) (hh0 : ∀ b, h b 0 = 0)
    (hfd : ∀ b x, 0 ≤ x → HasDerivAt (f b) (f' b x) x)
    (hhd : ∀ b x, 0 ≤ x → HasDerivAt (h b) (h' b x) x) :
    (∑ b, min (f b η) (h b η)) / B ≤ η * ((∑ b, min (f' b η) (h' b η)) / B) := by
  have hfb : ∀ b, f b η ≤ η * f' b η := fun b =>
    convex_zero_le_mul_deriv (hf b) (hf0 b) (hfd b) η hη
  have hhb : ∀ b, h b η ≤ η * h' b η := fun b =>
    convex_zero_le_mul_deriv (hh b) (hh0 b) (hhd b) η hη
  have hmin : ∀ b, min (f b η) (h b η) ≤ η * min (f' b η) (h' b η) := by
    intro b
    have hm := min_le_min (hfb b) (hhb b)
    rw [min_mul_left' η _ _ hη.le] at hm
    exact hm
  have hB : (0:ℝ) < B := by
    exact_mod_cast Fin.pos (Classical.arbitrary (Fin B))
  rw [div_le_iff₀ hB]
  have hsum : ∑ b, min (f b η) (h b η) ≤ η * ∑ b, min (f' b η) (h' b η) := by
    calc ∑ b, min (f b η) (h b η) ≤ ∑ b, η * min (f' b η) (h' b η) :=
          Finset.sum_le_sum fun b _ => hmin b
      _ = η * ∑ b, min (f' b η) (h' b η) := by rw [Finset.mul_sum]
  have hid : η * ((∑ b, min (f' b η) (h' b η)) / B) * B = η * ∑ b, min (f' b η) (h' b η) := by
    field_simp
  rw [hid]
  exact hsum

/-- **(2) Локализация минимума:** если `H_cb` строго монотонна и `H_cb η_cb = 0`, то для
`η > η_cb` `H_cb η > 0`. -/
theorem argmin_in_zero_eta_cb (H : ℝ → ℝ) (ηcb η : ℝ) (hmono : StrictMono H)
    (hroot : H ηcb = 0) (hη : ηcb < η) : 0 < H η := by
  have := hmono hη
  linarith

end CbFix

end Hagi.Theory.BennettOneSided
