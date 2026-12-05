import Mathlib.Tactic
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

end Hagi.Theory.BennettNonlinear
