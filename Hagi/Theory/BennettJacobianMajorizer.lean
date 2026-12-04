/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Hagi.Theory.BennettOneSided
import Hagi.Model.CEJacobianMajorizer

/-!
# BennettJacobianMajorizer — минимум Bennett и Jacobian-мажорант

`ce_eta_le_bennett` даёт для линейного смещения логитов `z + η d` оценку
`CE ≤ CE0 + η(⟨q,d⟩ − d_y) + (Var_q(d)/M²)(e^{ηM} − 1 − ηM)`.
`ceOneHot_local_line_majorize_of_jacobian_remainder` даёт для нелинейного ствола
`CE(f(θ+ηd)) ≤ CE0 − ηA + η²(R²/8 + 2ρ‖d‖²)`.
Здесь они соединяются: нелинейный остаток входит как возмущение `+2ρ‖d‖²η²` в обе
ветки, а квадратичный член — **минимум** Bennett-экспоненты и `R²/8`.
Это снимает ограничение `η ≤ 1` из `AdaptiveMajorizer` и сохраняет применимость
к произвольному нелинейному стволу.
-/

namespace Hagi.Theory.BennettJacobianMajorizer

open Hagi.Core Hagi.Prelude

/-- Возмущение: нелинейный остаток `e = f(θ+ηd) − fθ − ηJd` с `‖e‖ ≤ ρ η²‖d‖²`
даёт `CE(f(θ+ηd)) ≤ CE(fθ + ηJd) + 2ρ η²‖d‖²`. -/
theorem ce_remainder_perturb {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype V] [Nonempty V]
    (f : E → V → ℝ) (J : E →L[ℝ] (V → ℝ)) (θ d : E) (y : V) (r ρ η : ℝ)
    (hrem : ∀ w ∈ Metric.closedBall θ r, ‖f w - f θ - J (w - θ)‖ ≤ ρ * ‖w - θ‖ ^ 2)
    (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hcap : η * ‖d‖ ≤ r) :
    Hagi.ceOneHot y (f (θ + η • d)) ≤
      Hagi.ceOneHot y (fun v => f θ v + η * J d v) + 2 * ρ * η ^ 2 * ‖d‖ ^ 2 := by
  classical
  let q : V → ℝ := η • J d
  let e : V → ℝ := f (θ + η • d) - f θ - q
  have hw : θ + η • d ∈ Metric.closedBall θ r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    simpa only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη] using hcap
  have he_norm : ‖e‖ ≤ ρ * η ^ 2 * ‖d‖ ^ 2 := by
    have h := hrem (θ + η • d) hw
    simpa only [e, q, add_sub_cancel_left, map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hη, mul_pow, mul_assoc] using h
  have he_abs (v : V) : |e v| ≤ ρ * η ^ 2 * ‖d‖ ^ 2 := by
    calc
      |e v| = ‖e v‖ := (Real.norm_eq_abs (e v)).symm
      _ ≤ ‖e‖ := norm_le_pi_norm e v
      _ ≤ ρ * η ^ 2 * ‖d‖ ^ 2 := he_norm
  have h := Hagi.Model.CEQuantized.ceOneHot_le_of_abs_sub_le y (f (θ + η • d))
    (fun v => f θ v + q v) (ρ * η ^ 2 * ‖d‖ ^ 2)
  have hdiff : ∀ v, f (θ + η • d) v - (f θ v + q v) = e v := by
    intro v; simp only [e, q, Pi.sub_apply]; ring
  have h' : Hagi.ceOneHot y (f (θ + η • d)) ≤
      Hagi.ceOneHot y (fun v => f θ v + q v) + 2 * (ρ * η ^ 2 * ‖d‖ ^ 2) := by
    refine h ?_
    intro v
    rw [hdiff v]
    exact he_abs v
  have hq : (fun v => f θ v + q v) = (fun v => f θ v + η * J d v) := by
    funext v; simp [q]
  rw [hq, show 2 * (ρ * η ^ 2 * ‖d‖ ^ 2) = 2 * ρ * η ^ 2 * ‖d‖ ^ 2 by ring] at h'
  exact h'

/-- `min (K + a + c) (K + b + c) = K + min a b + c`. -/
theorem min_add_add_right' (K a b c : ℝ) : min (K + a + c) (K + b + c) = K + min a b + c := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]
  · rw [min_eq_right h, min_eq_right (by linarith)]

/-- **Bennett + Jacobian**: минимум двух доказанных мажорант плюс остаток. -/
theorem ce_bennett_jacobian_le {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype V] [Nonempty V]
    (f : E → V → ℝ) (J : E →L[ℝ] (V → ℝ)) (θ d : E) (y : V)
    (r ρ A η M R : ℝ)
    (hf : HasFDerivAt f J θ)
    (hA : A = -(fderiv ℝ (fun w => Hagi.ceOneHot y (f w)) θ d))
    (hM : 0 < M) (hMmax : ∀ v, J d v - ∑ v', softDef (f θ) v' * J d v' ≤ M)
    (hR : ∀ u v, J d u - J d v ≤ R)
    (hrem : ∀ w ∈ Metric.closedBall θ r, ‖f w - f θ - J (w - θ)‖ ≤ ρ * ‖w - θ‖ ^ 2)
    (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hcap : η * ‖d‖ ≤ r) :
    Hagi.ceOneHot y (f (θ + η • d)) ≤
      Hagi.ceOneHot y (f θ) + min
        (η * (∑ v', softDef (f θ) v' * J d v' - J d y) +
          ((∑ v, softDef (f θ) v * (J d v - ∑ v', softDef (f θ) v' * J d v') ^ 2) / M ^ 2) *
            (Real.exp (η * M) - 1 - η * M))
        (-η * A + η ^ 2 * (R ^ 2 / 8)) +
      2 * ρ * η ^ 2 * ‖d‖ ^ 2 := by
  classical
  have hperturb := ce_remainder_perturb f J θ d y r ρ η hrem hρ hη hcap
  have hb := Hagi.Theory.BennettOneSided.ce_eta_le_bennett
    (f θ) (J d) y η M hη hM hMmax
  -- ветка Bennett
  have hb' : Hagi.ceOneHot y (f (θ + η • d)) ≤
      Hagi.ceOneHot y (f θ) +
        (η * (∑ v', softDef (f θ) v' * J d v' - J d y) +
          ((∑ v, softDef (f θ) v * (J d v - ∑ v', softDef (f θ) v' * J d v') ^ 2) / M ^ 2) *
            (Real.exp (η * M) - 1 - η * M)) + 2 * ρ * η ^ 2 * ‖d‖ ^ 2 := by
    linarith
  -- ветка Jacobian
  have hj := Hagi.Model.CEJacobianMajorizer.ceOneHot_local_line_majorize_of_jacobian_remainder
    f J θ d y r R ρ A η hf hA hR hrem hη hcap
  have hj' : Hagi.ceOneHot y (f (θ + η • d)) ≤
      Hagi.ceOneHot y (f θ) + (-η * A + η ^ 2 * (R ^ 2 / 8)) + 2 * ρ * η ^ 2 * ‖d‖ ^ 2 := by
    linarith
  have hm : Hagi.ceOneHot y (f (θ + η • d)) ≤ min (Hagi.ceOneHot y (f θ) + (η * (∑ v', softDef (f θ) v' * J d v' - J d y) + ((∑ v, softDef (f θ) v * (J d v - ∑ v', softDef (f θ) v' * J d v') ^ 2) / M ^ 2) * (Real.exp (η * M) - 1 - η * M)) + 2 * ρ * η ^ 2 * ‖d‖ ^ 2) (Hagi.ceOneHot y (f θ) + (-η * A + η ^ 2 * (R ^ 2 / 8)) + 2 * ρ * η ^ 2 * ‖d‖ ^ 2) := le_min hb' hj'
  have e : min (Hagi.ceOneHot y (f θ) + (η * (∑ v', softDef (f θ) v' * J d v' - J d y) + ((∑ v, softDef (f θ) v * (J d v - ∑ v', softDef (f θ) v' * J d v') ^ 2) / M ^ 2) * (Real.exp (η * M) - 1 - η * M)) + 2 * ρ * η ^ 2 * ‖d‖ ^ 2) (Hagi.ceOneHot y (f θ) + (-η * A + η ^ 2 * (R ^ 2 / 8)) + 2 * ρ * η ^ 2 * ‖d‖ ^ 2) = Hagi.ceOneHot y (f θ) + min (η * (∑ v', softDef (f θ) v' * J d v' - J d y) + ((∑ v, softDef (f θ) v * (J d v - ∑ v', softDef (f θ) v' * J d v') ^ 2) / M ^ 2) * (Real.exp (η * M) - 1 - η * M)) (-η * A + η ^ 2 * (R ^ 2 / 8)) + 2 * ρ * η ^ 2 * ‖d‖ ^ 2 := by
    exact min_add_add_right' _ _ _ _
  exact hm.trans_eq e

end Hagi.Theory.BennettJacobianMajorizer
