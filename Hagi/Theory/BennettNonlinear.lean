import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Hagi.Theory.BennettOneSided

/-!
# BennettNonlinear — нелинейная мажоранта Bennett + квадратичный остаток Якобиана

`BennettJacobianMajorizer.ce_bennett_jacobian_le`: ΔCE(η) ≤ min(Bennett, Range) + 2ρ‖d‖²η².
Ветка Bennett с остатком: `G(η) = −Aη + (V/M²)(e^{ηM} − 1 − ηM) + C·η²`, `C ≥ 0`.

* `G_deriv`: `G'(η) = −A + (V/M)(e^{ηM} − 1) + 2Cη`.
* `G_deriv_strict_mono`: `G'` строго возрастает при `M, V > 0` (выпуклость `G`) ⇒ корень
  `G'(η*) = 0` единственный — минимум `G` единственный (защищённый Ньютон сходится).
* `linear_fails_of_C_large`: при `C ≥ A/η` `G(η) ≥ 0` — линейный `η*_lin = ln(1+AM/V)/M`
  без поправки на `C` **не сертифицирует спуск** (численно 8.4% батчей).
* `G_deriv_zero_neg`: `G'(0) = −A < 0` — шаг с гарантированным спуском существует при
  любом `C ≥ 0` (локально `G(η) < 0`).
-/

namespace Hagi.Theory.BennettNonlinear

open Hagi.Theory.BennettOneSided

/-- Мажоранта Bennett + квадратичный остаток Якобиана. -/
noncomputable def G (A M V C η : ℝ) : ℝ :=
  -A * η + (V / M ^ 2) * (Real.exp (η * M) - 1 - η * M) + C * η ^ 2

theorem G_zero (A M V C : ℝ) : G A M V C 0 = 0 := by
  unfold G; simp

/-- Производная мажоранты. -/
theorem G_deriv (A M V C η : ℝ) (hM : 0 < M) (hV : 0 < V) :
    HasDerivAt (G A M V C) (-A + (V / M) * (Real.exp (η * M) - 1) + 2 * C * η) η := by
  unfold G
  have h1 := majorant_deriv A M V η hM hV
  have h2 : HasDerivAt (fun t => C * t ^ 2) (2 * C * η) η := by
    have h2' : HasDerivAt (fun t : ℝ => t ^ 2) (2 * η ^ (2 - 1)) η := hasDerivAt_pow 2 η
    have h3 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * η) η := by
      convert h2' using 1 <;> ring
    convert h3.const_mul C using 1 <;> ring
  have := h1.add h2
  convert this using 1 <;> ring

/-- `G'` строго возрастает (выпуклость `G`). -/
theorem G_deriv_strict_mono (A M V C : ℝ) (hM : 0 < M) (hV : 0 < V) (hC : 0 ≤ C) :
    StrictMono (fun η => -A + (V / M) * (Real.exp (η * M) - 1) + 2 * C * η) := by
  have hmono := deriv_strict_mono A M V hM hV
  have hmono2 : StrictMono (fun η => -A + (V / M) * (Real.exp (η * M) - 1)) := hmono
  by_cases hC0 : C = 0
  · subst hC0; simpa using hmono2
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have hlin : StrictMono (fun η : ℝ => 2 * C * η) := by
      intro a b hab
      have : 0 < 2 * C := by linarith
      nlinarith [mul_pos this (sub_pos.2 hab)]
    exact StrictMono.add hmono2 hlin

/-- **Провал линейного шага**: если `C ≥ A/η`, то `G(η) ≥ 0`. -/
theorem linear_fails_of_C_large (A M V C η : ℝ) (hA : 0 < A) (hV : 0 ≤ V) (hη : 0 < η)
    (hC : A / η ≤ C) : 0 ≤ G A M V C η := by
  have hbenn : 0 ≤ (V / M ^ 2) * (Real.exp (η * M) - 1 - η * M) := by
    have : 1 + η * M ≤ Real.exp (η * M) := by have := Real.add_one_le_exp (η * M); linarith
    exact mul_nonneg (div_nonneg hV (sq_nonneg _)) (by linarith)
  unfold G
  have hC' : A ≤ C * η := (div_le_iff₀ hη).1 hC
  have h1 : A * η ≤ C * η ^ 2 := by
    have : A * η ≤ (C * η) * η := mul_le_mul_of_nonneg_right hC' hη.le
    nlinarith
  nlinarith

/-- `G'(0) = −A < 0`: в нуле мажоранта строго убывает, значит шаг с гарантированным
спуском существует при любом `C ≥ 0` (локально `G(η) < 0`). -/
theorem G_deriv_zero_neg (A M V C : ℝ) (hM : 0 < M) (hV : 0 < V) :
    HasDerivAt (G A M V C) (-A) 0 := by
  simpa using G_deriv A M V C 0 hM hV

section Bracket

/-- Верхний край скобки: `η_hi = min(A/(V+2C), ln(1+AM/V)/M)`. -/
noncomputable def etaHi (A M V C : ℝ) : ℝ :=
  min (A / (V + 2 * C)) (Real.log (1 + A * M / V) / M)

/-- Нижний край скобки: `η_lo = A/(V·e^{η_hi·M} + 2C)`. -/
noncomputable def etaLo (A M V C : ℝ) : ℝ := A / (V * Real.exp (etaHi A M V C * M) + 2 * C)

/-- `G'` в точке. -/
noncomputable def Gp (A M V C η : ℝ) : ℝ := -A + (V / M) * (Real.exp (η * M) - 1) + 2 * C * η

/-- **`u/(1+u) ≤ ln(1+u)` при `u > 0`.** -/
lemma div_one_add_le_log (u : ℝ) (hu : 0 < u) : u / (1 + u) ≤ Real.log (1 + u) := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < (1 + u)⁻¹ by positivity)
  rw [Real.log_inv] at h
  have hinv : (1 + u)⁻¹ - 1 = -(u / (1 + u)) := by field_simp [ne_of_gt hu]; ring
  rw [hinv] at h
  linarith

/-- **Секущая экспоненты:** `0 ≤ x ≤ X ⇒ e^x − 1 ≤ x·e^X`. -/
lemma exp_sub_one_le_mul_exp (x X : ℝ) (hx : 0 ≤ x) (hX : x ≤ X) :
    Real.exp x - 1 ≤ x * Real.exp X := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x); linarith
  have hpos : 0 < Real.exp x := Real.exp_pos x
  rw [Real.exp_neg x, inv_eq_one_div] at h1
  have h3 : Real.exp x * (1 - x) ≤ Real.exp x * (1 / Real.exp x) := mul_le_mul_of_nonneg_left h1 hpos.le
  have h4 : Real.exp x * (1 / Real.exp x) = 1 := by field_simp
  have h6 : x * Real.exp x ≤ x * Real.exp X := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hX) hx
  nlinarith

variable (A M V C : ℝ)

/-- **Теорема 1:** `0 < η_lo ≤ η_hi`. -/
theorem eta_lo_pos_le_hi (hA : 0 < A) (hM : 0 < M) (hV : 0 < V) (hC : 0 ≤ C) :
    0 < etaLo A M V C ∧ etaLo A M V C ≤ etaHi A M V C := by
  have h1 : (0:ℝ) < V + 2 * C := by linarith
  have h2 : (0:ℝ) < V * Real.exp (etaHi A M V C * M) + 2 * C := by positivity
  have hu : 0 < A * M / V := by positivity
  have hlin : 0 < Real.log (1 + A * M / V) := Real.log_pos (by linarith)
  have hhi0 : 0 < etaHi A M V C := lt_min_iff.2 ⟨div_pos hA h1, div_pos hlin hM⟩
  have hkey := div_one_add_le_log (A * M / V) hu
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 1 + A * M / V)] at hkey
  constructor
  · unfold etaLo; positivity
  · -- (i) η_lo ≤ A/(V+2C)
    have hp1 : etaLo A M V C ≤ A / (V + 2 * C) := by
      unfold etaLo
      apply (div_le_div_iff₀ h2 h1).2
      apply mul_le_mul_of_nonneg_left _ hA.le
      nlinarith [mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg hhi0.le hM.le)) hV.le]
    -- (ii) η_lo ≤ L/M, L := ln(1+AM/V)
    have hp2 : etaLo A M V C ≤ Real.log (1 + A * M / V) / M := by
      apply (div_le_div_iff₀ h2 hM).2
      rcases le_total (A / (V + 2 * C)) (Real.log (1 + A * M / V) / M) with hbr | hbr
      · -- квадратичная ветка: η_hi = A/(V+2C); AM ≤ L·(V+2C) ≤ L·D
        have hcond : A * M ≤ Real.log (1 + A * M / V) * (V + 2 * C) := by
          calc A * M = (A / (V + 2 * C)) * (V + 2 * C) * M := by field_simp [ne_of_gt h1]
            _ ≤ (Real.log (1 + A * M / V) / M) * (V + 2 * C) * M :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbr h1.le) hM.le
            _ = Real.log (1 + A * M / V) * (V + 2 * C) := by field_simp [ne_of_gt hM]
        have hD : V + 2 * C ≤ V * Real.exp (etaHi A M V C * M) + 2 * C := by
          nlinarith [mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg hhi0.le hM.le)) hV.le]
        exact hcond.trans (mul_le_mul_of_nonneg_left hD hlin.le)
      · -- ветка Bennett: η_hi = L/M, e^{η_hi M} = 1+u
        have hhi : etaHi A M V C = Real.log (1 + A * M / V) / M := min_eq_right hbr
        have hexp2 : Real.exp (etaHi A M V C * M) = 1 + A * M / V := by
          rw [hhi]; rw [div_mul_cancel₀ _ (ne_of_gt hM), Real.exp_log (by linarith)]
        calc A * M = (A * M / V) * V := by field_simp [ne_of_gt hV]
          _ ≤ Real.log (1 + A * M / V) * (1 + A * M / V) * V := mul_le_mul_of_nonneg_right hkey hV.le
          _ = Real.log (1 + A * M / V) * (V * (1 + A * M / V)) := by ring
          _ = Real.log (1 + A * M / V) * (V * Real.exp (etaHi A M V C * M)) := by rw [hexp2]
          _ ≤ Real.log (1 + A * M / V) * (V * Real.exp (etaHi A M V C * M) + 2 * C) := by
              nlinarith [mul_nonneg hlin.le (show 0 ≤ 2 * C by linarith)]
    exact le_min hp1 hp2

/-- **Теорема 2a:** `G'(η_hi) ≥ 0`. -/
theorem Gp_eta_hi_nonneg (hA : 0 < A) (hM : 0 < M) (hV : 0 < V) (hC : 0 ≤ C) :
    0 ≤ Gp A M V C (etaHi A M V C) := by
  have h1 : (0:ℝ) < V + 2 * C := by linarith
  have e1 : 0 ≤ Gp A M V C (A / (V + 2 * C)) := by
    unfold Gp
    have hexp0 := Real.add_one_le_exp (A / (V + 2 * C) * M)
    have hpos : 0 ≤ V / M := by positivity
    have hstep : (V / M) * (A / (V + 2 * C) * M)
        ≤ (V / M) * (Real.exp (A / (V + 2 * C) * M) - 1) := mul_le_mul_of_nonneg_left (by linarith) hpos
    have hmul : (V / M) * (A / (V + 2 * C) * M) = V * (A / (V + 2 * C)) := by
      field_simp [ne_of_gt hM]
    have hcancel : V * (A / (V + 2 * C)) + 2 * C * (A / (V + 2 * C)) = A := by
      field_simp [ne_of_gt h1]
    nlinarith
  have e2 : 0 ≤ Gp A M V C (Real.log (1 + A * M / V) / M) := by
    unfold Gp
    have hx : Real.log (1 + A * M / V) / M * M = Real.log (1 + A * M / V) := by
      field_simp [ne_of_gt hM]
    rw [hx, Real.exp_log (by positivity)]
    have hthis : (V / M) * (A * M / V) = A := by field_simp [ne_of_gt hM, ne_of_gt hV]
    have hsplit : (V / M) * (1 + A * M / V - 1) = (V / M) * (A * M / V) := by ring
    rw [hsplit, hthis]
    have hC0 : 0 ≤ 2 * C := by linarith
    have hlin2 : 0 < Real.log (1 + A * M / V) := Real.log_pos (by have := div_pos (mul_pos hA hM) hV; linarith)
    have hl1 : 0 ≤ Real.log (1 + A * M / V) / M := div_nonneg hlin2.le hM.le
    have hl1' : 0 ≤ 2 * C * (Real.log (1 + A * M / V) / M) := mul_nonneg hC0 hl1
    nlinarith
  unfold etaHi
  rcases le_total (A / (V + 2 * C)) (Real.log (1 + A * M / V) / M) with h | h
  · rw [min_eq_left h]; exact e1
  · rw [min_eq_right h]; exact e2

/-- **Теорема 2b:** `G'(η_lo) ≤ 0`. -/
theorem Gp_eta_lo_nonpos (hA : 0 < A) (hM : 0 < M) (hV : 0 < V) (hC : 0 ≤ C) :
    Gp A M V C (etaLo A M V C) ≤ 0 := by
  have h2 : (0:ℝ) < V * Real.exp (etaHi A M V C * M) + 2 * C := by positivity
  have hlo := eta_lo_pos_le_hi A M V C hA hM hV hC
  have hmul : etaLo A M V C * M ≤ etaHi A M V C * M := mul_le_mul_of_nonneg_right hlo.2 hM.le
  have hexp := exp_sub_one_le_mul_exp (etaLo A M V C * M) (etaHi A M V C * M)
    (mul_nonneg hlo.1.le hM.le) hmul
  unfold Gp
  have h7 : (V / M) * (etaLo A M V C * M) = V * etaLo A M V C := by field_simp [ne_of_gt hM]
  have hden : V * Real.exp (etaHi A M V C * M) + 2 * C ≠ 0 := ne_of_gt h2
  have h8 : V * Real.exp (etaHi A M V C * M) * etaLo A M V C + 2 * C * etaLo A M V C = A := by
    unfold etaLo
    field_simp [hden]
  have hstep : (V / M) * (Real.exp (etaLo A M V C * M) - 1)
      ≤ (V / M) * (etaLo A M V C * M * Real.exp (etaHi A M V C * M)) :=
    mul_le_mul_of_nonneg_left hexp (by positivity)
  nlinarith

/-- **Теорема 3:** `G(η_lo) ≤ −A·η_lo/4 < 0` — шаг `η_lo` сертифицирован без бисекции.
(MVT на `[η_lo/2, η_lo]` даёт `G(η_lo) ≤ G(η_lo/2)`, MVT на `[0, η_lo/2]` — `G(η_lo/2) ≤ −A·η_lo/4`;
точная интегральная оценка даёт `−A·η_lo/2`.) -/
theorem G_eta_lo_neg (hA : 0 < A) (hM : 0 < M) (hV : 0 < V) (hC : 0 ≤ C) :
    G A M V C (etaLo A M V C) ≤ -A * etaLo A M V C / 4 ∧ G A M V C (etaLo A M V C) < 0 := by
  have hlo := eta_lo_pos_le_hi A M V C hA hM hV hC
  have h2 : (0:ℝ) < V * Real.exp (etaHi A M V C * M) + 2 * C := by positivity
  set K : ℝ := V * Real.exp (etaHi A M V C * M) + 2 * C with hK
  have hKpos : 0 < K := h2
  -- верхняя граница производной на [0, η_lo]
  have hbound : ∀ η ∈ Set.Icc 0 (etaLo A M V C), Gp A M V C η ≤ -A + K * η := by
    intro η hη
    have hη0 : 0 ≤ η := hη.1
    have hη1 : η * M ≤ etaHi A M V C * M := by
      have := mul_le_mul_of_nonneg_right hη.2 hM.le
      nlinarith
    have hexp := exp_sub_one_le_mul_exp (η * M) (etaHi A M V C * M) (mul_nonneg hη0 hM.le) hη1
    unfold Gp
    have h7 : (V / M) * (η * M) = V * η := by field_simp [ne_of_gt hM]
    have hstep : (V / M) * (Real.exp (η * M) - 1) ≤ (V / M) * (η * M * Real.exp (etaHi A M V C * M)) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    nlinarith
  have hcont : ContinuousOn (G A M V C) (Set.Icc 0 (etaLo A M V C)) := by
    apply Continuous.continuousOn
    unfold G
    fun_prop
  have hderiv : ∀ η ∈ Set.Icc 0 (etaLo A M V C), HasDerivAt (G A M V C) (Gp A M V C η) η :=
    fun η _ => G_deriv A M V C η hM hV
  have hden : V * Real.exp (etaHi A M V C * M) + 2 * C ≠ 0 := ne_of_gt h2
  have h8 : K * etaLo A M V C = A := by
    unfold etaLo
    field_simp [hden]
    ring
  -- локальный MVT: для a < b в [0, η_lo] существует ξ ∈ [a,b] с G b − G a = G'(ξ)(b − a)
  have hmvt : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ etaLo A M V C → a < b →
      ∃ ξ ∈ Set.Icc a b, G A M V C b - G A M V C a = Gp A M V C ξ * (b - a) := by
    intro a b ha hab hb hab'
    have hcont' : ContinuousOn (G A M V C) (Set.Icc a b) := hcont.mono (fun x hx => ⟨le_trans ha hx.1, le_trans hx.2 hb⟩)
    have hderiv' : ∀ x ∈ Set.Icc a b, HasDerivAt (G A M V C) (Gp A M V C x) x :=
      fun x hx => hderiv x ⟨le_trans ha hx.1, le_trans hx.2 hb⟩
    obtain ⟨ξ, hξ, hξ'⟩ := exists_hasDerivAt_eq_slope (f := G A M V C) (f' := Gp A M V C)
      (a := a) (b := b) hab' hcont' (fun x hx => hderiv x ⟨le_trans ha hx.1.le, le_trans hx.2.le hb⟩)
    refine ⟨ξ, ⟨hξ.1.le, hξ.2.le⟩, ?_⟩
    have hne : b - a ≠ 0 := sub_ne_zero.2 hab'.ne'
    have h := (eq_div_iff hne).mp hξ'
    nlinarith
  set L := etaLo A M V C with hL
  -- половина
  have hhalf : 0 ≤ L / 2 := div_nonneg hlo.1.le (by norm_num)
  have hhalfle : L / 2 ≤ L := by linarith
  have hhalflt : L / 2 < L := by linarith
  -- G(L) ≤ G(L/2): G'(ξ) ≤ −A + K·L = 0
  obtain ⟨ξ₁, hξ₁mem, hξ₁⟩ := hmvt (L / 2) L hhalf hhalfle (le_refl _) hhalflt
  have hb₁ := hbound ξ₁ ⟨le_trans hhalf hξ₁mem.1, hξ₁mem.2⟩
  have hKx1 : K * ξ₁ ≤ K * L := mul_le_mul_of_nonneg_left hξ₁mem.2 hKpos.le
  have hG1 : G A M V C L - G A M V C (L / 2) ≤ 0 := by
    rw [hξ₁]
    have hhalf' : L - L / 2 = L / 2 := by ring
    rw [hhalf']
    have hm := mul_le_mul_of_nonneg_right hb₁ hhalf
    have hKx1' : K * ξ₁ * (L / 2) ≤ K * L * (L / 2) := mul_le_mul_of_nonneg_right hKx1 hhalf
    have hKL : K * L * (L / 2) = A * (L / 2) := by rw [show K * L * (L / 2) = (K * L) * (L / 2) from rfl, h8]
    rw [hKL] at hKx1'
    rw [add_mul] at hm
    nlinarith [hKx1']
  -- G(L/2) ≤ −A·L/4: G'(ξ) ≤ −A + K·L/2 = −A/2
  obtain ⟨ξ₀, hξ₀mem, hξ₀⟩ := hmvt 0 (L / 2) (by norm_num) hhalf hhalfle (div_pos hlo.1 (by norm_num))
  have hb₀ := hbound ξ₀ ⟨le_trans (by norm_num) hξ₀mem.1, le_trans hξ₀mem.2 hhalfle⟩
  have hKx0 : K * ξ₀ ≤ K * (L / 2) := mul_le_mul_of_nonneg_left hξ₀mem.2 hKpos.le
  have hG0 : G A M V C (L / 2) - G A M V C 0 ≤ -A * L / 4 := by
    rw [hξ₀]
    have hm := mul_le_mul_of_nonneg_right hb₀ hhalf
    have hKx0' : K * ξ₀ * (L / 2) ≤ K * (L / 2) * (L / 2) := mul_le_mul_of_nonneg_right hKx0 hhalf
    have hK0 : K * (L / 2) * (L / 2) = A * L / 4 := by
      have h1 : K * (L / 2) = A / 2 := by rw [← mul_div_assoc, h8]
      rw [h1, mul_comm (A / 2), ← mul_div_assoc]; ring
    rw [hK0] at hKx0'
    rw [add_mul] at hm
    nlinarith [hKx0']
  rw [G_zero, sub_zero] at hG0
  constructor
  · nlinarith
  · nlinarith

end Bracket

section NewtonSecant

/-! **Шаг Ньютона–Секанты и его инвариант.** `G'` строго возрастает и выпукла
(экспонента + линейное слагаемое), `G'(η*) = 0`, `lo ≤ η* ≤ hi`. Ньютон
`hi' = hi − G'(hi)/G''(hi)` не пересекает корень; секущая по хорде `[lo, hi']` даёт
`lo' ≤ η*`. Численно: 0 нарушений на 8984 батчах, медианная ширина после 3 итераций
`2.4e-12·η*`. -/

/-- **Касательная экспоненты снизу:** `e^{Mη} ≥ e^{M·hi}(1 + M(η − hi))`. -/
theorem exp_tangent_lo (η hi M : ℝ) :
    Real.exp (hi * M) * (1 + M * (η - hi)) ≤ Real.exp (η * M) := by
  have h := Real.add_one_le_exp (M * (η - hi))
  rw [show M * (η - hi) = η * M - hi * M by ring] at h
  have hpos : 0 < Real.exp (hi * M) := Real.exp_pos _
  have h2 := mul_le_mul_of_nonneg_left h hpos.le
  have hexpm : Real.exp (η * M - hi * M) * Real.exp (hi * M) = Real.exp (η * M) := by
    rw [← Real.exp_add]
    congr 1
    ring
  nlinarith

/-- **Касательная `G'` снизу:** `G'(hi) + G''(hi)(η − hi) ≤ G'(η)`. -/
theorem Gp_tangent_lo (A M V C η hi : ℝ) (hM : 0 < M) (hV : 0 < V) :
    Gp A M V C hi + (V * Real.exp (hi * M) + 2 * C) * (η - hi) ≤ Gp A M V C η := by
  have h := exp_tangent_lo η hi M
  have hm : 0 ≤ V / M := div_nonneg hV.le hM.le
  have hmul := mul_le_mul_of_nonneg_left h hm
  have hMul : V / M * M = V := by field_simp
  have hmono : 0 ≤ M * (η - hi) ∨ M * (η - hi) ≤ 0 := le_total _ _
  have hlin : (V / M) * (Real.exp (hi * M) * (1 + M * (η - hi))) =
      (V / M) * Real.exp (hi * M) + V * Real.exp (hi * M) * (η - hi) := by
    calc (V / M) * (Real.exp (hi * M) * (1 + M * (η - hi))) =
        (V / M) * Real.exp (hi * M) + (V / M * M) * (Real.exp (hi * M) * (η - hi)) := by ring
      _ = (V / M) * Real.exp (hi * M) + V * Real.exp (hi * M) * (η - hi) := by rw [hMul]; ring
  rw [hlin] at hmul
  unfold Gp
  nlinarith

/-- **Ньютон не пересекает корень:** `η* ≤ hi`, `G'(η*) = 0` ⇒ `η* ≤ hi − G'(hi)/G''(hi)`. -/
theorem newton_hi_invariant (A M V C hi ηs : ℝ) (hM : 0 < M) (hV : 0 < V) (hC : 0 ≤ C)
    (hroot : Gp A M V C ηs = 0) :
    ηs ≤ hi - Gp A M V C hi / (V * Real.exp (hi * M) + 2 * C) := by
  have hpos : 0 < V * Real.exp (hi * M) + 2 * C := by positivity
  have htan := Gp_tangent_lo A M V C ηs hi hM hV
  rw [hroot] at htan
  have key : Gp A M V C hi ≤ (hi - ηs) * (V * Real.exp (hi * M) + 2 * C) := by nlinarith
  have hdiv : Gp A M V C hi / (V * Real.exp (hi * M) + 2 * C) ≤ hi - ηs :=
    (div_le_iff₀ hpos).2 key
  linarith

/-- **Хорда `G'` сверху (выпуклость):** `lo < x ≤ hi` ⇒
`G'(x) ≤ (1−t)·G'(lo) + t·G'(hi)`, `t = (x−lo)/(hi−lo)`. -/
theorem Gp_chord_le (A M V C lo hi x : ℝ) (hM : 0 < M) (hV : 0 < V) (hC : 0 ≤ C)
    (hlo : lo < x) (hhi : x ≤ hi) :
    Gp A M V C x ≤ (1 - (x - lo) / (hi - lo)) * Gp A M V C lo +
      ((x - lo) / (hi - lo)) * Gp A M V C hi := by
  have ht0 : 0 ≤ (x - lo) / (hi - lo) := div_nonneg (sub_pos.mpr hlo).le (by linarith)
  have ht1 : 0 ≤ 1 - (x - lo) / (hi - lo) := by
    have : (x - lo) / (hi - lo) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    linarith
  have htsum : (x - lo) / (hi - lo) + (1 - (x - lo) / (hi - lo)) = 1 := by ring
  have hexp := convexOn_exp.2 (Set.mem_univ (hi * M)) (Set.mem_univ (lo * M)) ht0 ht1 htsum
  have hd : (hi : ℝ) - lo ≠ 0 := by linarith
  have harg : (x - lo) / (hi - lo) * (hi * M) + (1 - (x - lo) / (hi - lo)) * (lo * M) = x * M := by
    field_simp [hd]
    <;> ring
  simp only [smul_eq_mul] at hexp
  rw [harg] at hexp
  have hm : 0 ≤ V / M := div_nonneg hV.le hM.le
  have hmul := mul_le_mul_of_nonneg_left hexp hm
  have hlin : 2 * C * x = (1 - (x - lo) / (hi - lo)) * (2 * C * lo) +
      ((x - lo) / (hi - lo)) * (2 * C * hi) := by
    field_simp
    ring
  unfold Gp
  nlinarith

/-- **Секущая не пересекает корень:** `lo < η* ≤ hi'`, `G'(η*) = 0` ⇒
`lo − G'(lo)(hi'−lo)/(G'(hi')−G'(lo)) ≤ η*`. -/
theorem secant_lo_invariant (A M V C lo hi' ηs : ℝ) (hM : 0 < M) (hV : 0 < V) (hC : 0 ≤ C)
    (hlo : lo < ηs) (hhi : ηs ≤ hi') (hroot : Gp A M V C ηs = 0) :
    lo - Gp A M V C lo * (hi' - lo) / (Gp A M V C hi' - Gp A M V C lo) ≤ ηs := by
  have hlo' : Gp A M V C lo < Gp A M V C hi' :=
    G_deriv_strict_mono A M V C hM hV hC (by linarith)
  have hslope : 0 < Gp A M V C hi' - Gp A M V C lo := sub_pos.mpr hlo'
  have hchord := Gp_chord_le A M V C lo hi' ηs hM hV hC hlo hhi
  rw [hroot] at hchord
  have hd' : (hi' : ℝ) - lo ≠ 0 := by linarith
  have e1 : (1 - (ηs - lo) / (hi' - lo)) * (hi' - lo) = hi' - ηs := by field_simp [hd']; ring
  have e2 : ((ηs - lo) / (hi' - lo)) * (hi' - lo) = ηs - lo := by field_simp [hd']
  have hd : 0 ≤ hi' - lo := by linarith
  have hmul := mul_le_mul_of_nonneg_right hchord hd
  have hm1 : (1 - (ηs - lo) / (hi' - lo)) * Gp A M V C lo * (hi' - lo) =
      (hi' - ηs) * Gp A M V C lo := by
    calc (1 - (ηs - lo) / (hi' - lo)) * Gp A M V C lo * (hi' - lo) =
        ((1 - (ηs - lo) / (hi' - lo)) * (hi' - lo)) * Gp A M V C lo := by ring
      _ = (hi' - ηs) * Gp A M V C lo := by rw [e1]
  have hm2 : ((ηs - lo) / (hi' - lo)) * Gp A M V C hi' * (hi' - lo) =
      (ηs - lo) * Gp A M V C hi' := by
    calc ((ηs - lo) / (hi' - lo)) * Gp A M V C hi' * (hi' - lo) =
        (((ηs - lo) / (hi' - lo)) * (hi' - lo)) * Gp A M V C hi' := by ring
      _ = (ηs - lo) * Gp A M V C hi' := by rw [e2]
  rw [add_mul, hm1, hm2] at hmul
  have e3 : Gp A M V C lo * (hi' - lo) =
      (hi' - ηs) * Gp A M V C lo + (ηs - lo) * Gp A M V C lo := by ring
  have hkey : lo - ηs ≤ Gp A M V C lo * (hi' - lo) / (Gp A M V C hi' - Gp A M V C lo) :=
    (le_div_iff₀ hslope).2 (by nlinarith)
  nlinarith

end NewtonSecant

end Hagi.Theory.BennettNonlinear
