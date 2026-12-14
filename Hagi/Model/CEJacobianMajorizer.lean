/-
Copyright (c) 2026 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/
import Hagi.Model.CEQuantized

/-!
# Локальный мажорант перекрёстной энтропии из остатка якобиана

Этот модуль объединяет доказанную оценку возмущения перекрёстной энтропии
в конечной sup-норме с точным мажорантом log-sum-exp на конечном диапазоне и
точным цепным правилом перекрёстной энтропии. Конец отрезка ограничен внутри
явного локального шара остатка. Используется только диапазон
линеаризованного сдвига логитов; оценка диапазона полного нелинейного приращения не предполагается.
-/

set_option relaxedAutoImplicit false

open scoped Matrix

namespace Hagi.Model.CEJacobianMajorizer

/-- Локальный мажорант второго порядка вдоль прямой для перекрёстной энтропии one-hot.

Линейный член имеет знак `A = -D(CE ∘ f)[d]`. Квадратичный член использует
диапазон `J d` и конечную sup-норму нелинейного остатка в
`θ + η • d`; `η` ограничен заданным локальным шаром. -/
theorem ceOneHot_local_line_majorize_of_jacobian_remainder
    {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype V] [Nonempty V]
    (f : E → V → ℝ) (J : E →L[ℝ] (V → ℝ)) (θ d : E) (y : V)
    (r R ρ A η : ℝ)
    (hf : HasFDerivAt f J θ)
    (hA : A = -(fderiv ℝ (fun w => Hagi.ceOneHot y (f w)) θ d))
    (hR : ∀ u v, (J d) u - (J d) v ≤ R)
    (hrem : ∀ w ∈ Metric.closedBall θ r,
      ‖f w - f θ - J (w - θ)‖ ≤ ρ * ‖w - θ‖ ^ 2)
    (hη : 0 ≤ η) (hcap : η * ‖d‖ ≤ r) :
    Hagi.ceOneHot y (f (θ + η • d)) ≤
      Hagi.ceOneHot y (f θ) - η * A +
        η ^ 2 * (R ^ 2 / 8 + 2 * ρ * ‖d‖ ^ 2) := by
  classical
  let q : V → ℝ := η • J d
  let e : V → ℝ := f (θ + η • d) - f θ - q
  have hw : θ + η • d ∈ Metric.closedBall θ r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    simpa only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hη] using hcap
  have he_norm : ‖e‖ ≤ ρ * η ^ 2 * ‖d‖ ^ 2 := by
    have h := hrem (θ + η • d) hw
    simpa only [e, q, add_sub_cancel_left, map_smul, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hη, mul_pow, mul_assoc] using h
  have he_abs (v : V) : |e v| ≤ ρ * η ^ 2 * ‖d‖ ^ 2 := by
    calc
      |e v| = ‖e v‖ := (Real.norm_eq_abs (e v)).symm
      _ ≤ ‖e‖ := norm_le_pi_norm e v
      _ ≤ ρ * η ^ 2 * ‖d‖ ^ 2 := he_norm
  have hperturb :
      Hagi.ceOneHot y (f (θ + η • d)) ≤
        Hagi.ceOneHot y (fun v => f θ v + q v) +
          2 * (ρ * η ^ 2 * ‖d‖ ^ 2) := by
    apply CEQuantized.ceOneHot_le_of_abs_sub_le y
      (f (θ + η • d)) (fun v => f θ v + q v)
      (ρ * η ^ 2 * ‖d‖ ^ 2)
    intro v
    have hdiff : f (θ + η • d) v - (f θ v + q v) = e v := by
      simp only [e, Pi.sub_apply]
      ring
    rw [hdiff]
    exact he_abs v
  have hrange : ∀ u v,
      ((f θ u + q u) - f θ u) - ((f θ v + q v) - f θ v) ≤ η * R := by
    intro u v
    calc
      ((f θ u + q u) - f θ u) - ((f θ v + q v) - f θ v) =
          η * ((J d) u - (J d) v) := by
        simp only [q, Pi.smul_apply, smul_eq_mul]
        ring
      _ ≤ η * R := mul_le_mul_of_nonneg_left (hR u v) hη
  have hlse := Hagi.Energy.lse_shift_upper (f θ)
    (fun v => f θ v + q v) (η * R) hrange
  have hmid :
      Hagi.ceOneHot y (fun v => f θ v + q v) ≤
        Hagi.ceOneHot y (f θ) +
          (∑ v, (Hagi.Prelude.softDef (f θ) v -
            if v = y then 1 else 0) * q v) + (η * R) ^ 2 / 8 := by
    have hone : (∑ v, (if v = y then (1 : ℝ) else 0) * q v) = q y := by
      simp
    simp only [Hagi.ceOneHot, Hagi.Core.ceOneHot, Hagi.Core.lse,
      sub_mul, Finset.sum_sub_distrib, hone]
    change Real.log (∑ v, Real.exp (f θ v + q v)) ≤ _ at hlse
    rw [Hagi.Energy.smax_eq_softDef (f θ)] at hlse
    simp only [add_sub_cancel_left] at hlse
    linarith
  have hlinear :
      (∑ v, (Hagi.Prelude.softDef (f θ) v -
        if v = y then 1 else 0) * q v) = -η * A := by
    calc
      (∑ v, (Hagi.Prelude.softDef (f θ) v -
          if v = y then 1 else 0) * q v) =
          η * ∑ v, (Hagi.Prelude.softDef (f θ) v -
            if v = y then 1 else 0) * (J d) v := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _hv
        simp only [q, Pi.smul_apply, smul_eq_mul]
        ring
      _ = η * fderiv ℝ (fun w => Hagi.ceOneHot y (f w)) θ d := by
        rw [CEGradient.fderiv_ceOneHot_comp_apply f J θ d y hf]
      _ = -η * A := by
        rw [hA]
        ring
  calc
    Hagi.ceOneHot y (f (θ + η • d)) ≤
        Hagi.ceOneHot y (fun v => f θ v + q v) +
          2 * (ρ * η ^ 2 * ‖d‖ ^ 2) := hperturb
    _ ≤ (Hagi.ceOneHot y (f θ) +
          (∑ v, (Hagi.Prelude.softDef (f θ) v -
            if v = y then 1 else 0) * q v) + (η * R) ^ 2 / 8) +
          2 * (ρ * η ^ 2 * ‖d‖ ^ 2) :=
      add_le_add hmid (le_refl _)
    _ = Hagi.ceOneHot y (f θ) - η * A +
          η ^ 2 * (R ^ 2 / 8 + 2 * ρ * ‖d‖ ^ 2) := by
      rw [hlinear]
      ring

/-- Мажорант вдоль прямой, где остаток измерен ТОЛЬКО в конце `θ + η • d`
(вдоль луча), а не на всём шаре: этого достаточно для нелинейного ствола, где `ρ`
оценивается двумя прямыми проходами (`f(θ+ηd) − f(θ) − η·Jd`), а не глобально. -/
theorem ceOneHot_line_majorize_of_remainder_at_endpoint
    {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype V] [Nonempty V]
    (f : E → V → ℝ) (J : E →L[ℝ] (V → ℝ)) (θ d : E) (y : V)
    (R ρ A η : ℝ)
    (hf : HasFDerivAt f J θ)
    (hA : A = -(fderiv ℝ (fun w => Hagi.ceOneHot y (f w)) θ d))
    (hR : ∀ u v, (J d) u - (J d) v ≤ R)
    (hrem : ‖f (θ + η • d) - f θ - η • J d‖ ≤ ρ * (η * ‖d‖) ^ 2)
    (hη : 0 ≤ η) :
    Hagi.ceOneHot y (f (θ + η • d)) ≤
      Hagi.ceOneHot y (f θ) - η * A +
        η ^ 2 * (R ^ 2 / 8 + 2 * ρ * ‖d‖ ^ 2) := by
  classical
  let q : V → ℝ := η • J d
  have he_abs (v : V) :
      |f (θ + η • d) v - f θ v - q v| ≤ ρ * η ^ 2 * ‖d‖ ^ 2 := by
    calc
      |f (θ + η • d) v - f θ v - q v|
          = ‖f (θ + η • d) v - f θ v - q v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖f (θ + η • d) - f θ - q‖ := norm_le_pi_norm _ v
      _ = ‖f (θ + η • d) - f θ - η • J d‖ := by
          simpa only [q, map_smul, smul_eq_mul]
      _ ≤ ρ * (η * ‖d‖) ^ 2 := hrem
      _ = ρ * η ^ 2 * ‖d‖ ^ 2 := by rw [mul_pow]; ring
  have hperturb :
      Hagi.ceOneHot y (f (θ + η • d)) ≤
        Hagi.ceOneHot y (fun v => f θ v + q v) +
          2 * (ρ * η ^ 2 * ‖d‖ ^ 2) := by
    apply CEQuantized.ceOneHot_le_of_abs_sub_le y
      (f (θ + η • d)) (fun v => f θ v + q v)
      (ρ * η ^ 2 * ‖d‖ ^ 2)
    intro v
    have hdiff : f (θ + η • d) v - (f θ v + q v)
        = f (θ + η • d) v - f θ v - q v := by ring
    rw [hdiff]
    exact he_abs v
  have hrange : ∀ u v,
      ((f θ u + q u) - f θ u) - ((f θ v + q v) - f θ v) ≤ η * R := by
    intro u v
    calc
      ((f θ u + q u) - f θ u) - ((f θ v + q v) - f θ v) =
          η * ((J d) u - (J d) v) := by
        simp only [q, Pi.smul_apply, smul_eq_mul]
        ring
      _ ≤ η * R := mul_le_mul_of_nonneg_left (hR u v) hη
  have hlse := Hagi.Energy.lse_shift_upper (f θ)
    (fun v => f θ v + q v) (η * R) hrange
  have hmid :
      Hagi.ceOneHot y (fun v => f θ v + q v) ≤
        Hagi.ceOneHot y (f θ) +
          (∑ v, (Hagi.Prelude.softDef (f θ) v -
            if v = y then 1 else 0) * q v) + (η * R) ^ 2 / 8 := by
    have hone : (∑ v, (if v = y then (1 : ℝ) else 0) * q v) = q y := by
      simp
    simp only [Hagi.ceOneHot, Hagi.Core.ceOneHot, Hagi.Core.lse,
      sub_mul, Finset.sum_sub_distrib, hone]
    change Real.log (∑ v, Real.exp (f θ v + q v)) ≤ _ at hlse
    rw [Hagi.Energy.smax_eq_softDef (f θ)] at hlse
    simp only [add_sub_cancel_left] at hlse
    linarith
  have hlinear :
      (∑ v, (Hagi.Prelude.softDef (f θ) v -
        if v = y then 1 else 0) * q v) = -η * A := by
    calc
      (∑ v, (Hagi.Prelude.softDef (f θ) v -
          if v = y then 1 else 0) * q v) =
          η * ∑ v, (Hagi.Prelude.softDef (f θ) v -
            if v = y then 1 else 0) * (J d) v := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _hv
        simp only [q, Pi.smul_apply, smul_eq_mul]
        ring
      _ = η * fderiv ℝ (fun w => Hagi.ceOneHot y (f w)) θ d := by
        rw [CEGradient.fderiv_ceOneHot_comp_apply f J θ d y hf]
      _ = -η * A := by rw [hA]; ring
  linarith

/-- Пакетная версия (certified_step HAGI_v2): одна сеть `f : E → (b, v) ↦ логит`,
общий остаток в sup-норме `‖f(θ+ηd) − fθ − ηJd‖∞ ≤ ρ·(η‖d‖)²`, общий размах `R`
линейного сдвига по всем примерам. Тогда Σ_b CE_b(θ+ηd) ≤ Σ_b CE_b(θ) − η·A +
η²·(B·R²/8 + 2B·ρ·‖d‖²), где A = −Σ_b dCE_b[ d ]. -/
theorem batch_line_majorize_remainder_endpoint
    {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype V] [Nonempty V] {B : ℕ}
    (f : E → Fin B → V → ℝ) (J : E →L[ℝ] (Fin B → V → ℝ)) (θ d : E) (y : Fin B → V)
    (R ρ A η : ℝ)
    (hf : HasFDerivAt f J θ)
    (hA : A = -(∑ b, fderiv ℝ (fun w => Hagi.ceOneHot (y b) (f w b)) θ d))
    (hR : ∀ b u v, (J d b) u - (J d b) v ≤ R)
    (hrem : ∀ b v, |f (θ + η • d) b v - f θ b v - η • J d b v| ≤ ρ * (η * ‖d‖) ^ 2)
    (hη : 0 ≤ η) :
    (∑ b, Hagi.ceOneHot (y b) (f (θ + η • d) b)) ≤
      (∑ b, Hagi.ceOneHot (y b) (f θ b)) - η * A +
        η ^ 2 * ((B : ℝ) * R ^ 2 / 8 + 2 * (B : ℝ) * ρ * ‖d‖ ^ 2) := by
  classical
  by_cases hB : B = 0
  · simp [hB, hA]
  · have iB : Nonempty (Fin B) := ⟨⟨0, by omega⟩⟩
    have h0 : 0 ≤ ρ * (η * ‖d‖) ^ 2 :=
      le_trans (abs_nonneg _) (hrem (Classical.arbitrary (Fin B)) (Classical.arbitrary V))
    have hb : ∀ b, Hagi.ceOneHot (y b) (f (θ + η • d) b) ≤
        Hagi.ceOneHot (y b) (f θ b)
          - η * (-(fderiv ℝ (fun w => Hagi.ceOneHot (y b) (f w b)) θ d))
          + η ^ 2 * (R ^ 2 / 8 + 2 * ρ * ‖d‖ ^ 2) := by
      intro b
      let pb : (Fin B → V → ℝ) →L[ℝ] (V → ℝ) := ContinuousLinearMap.proj b
      have hfb : (fun w => f w b) = (fun w => pb (f w)) := by funext w; rfl
      have hf' : HasFDerivAt (fun w => f w b) (pb.comp J) θ := by
        rw [hfb]; exact pb.hasFDerivAt.comp θ hf
      exact ceOneHot_line_majorize_of_remainder_at_endpoint
        (fun w => f w b) (pb.comp J) θ d (y b) R ρ _ η hf' rfl
        (hR b) (by
          apply (pi_norm_le_iff_of_nonneg h0).mpr
          intro v; simpa [pb, map_smul, Real.norm_eq_abs] using hrem b v) hη
    calc (∑ b, Hagi.ceOneHot (y b) (f (θ + η • d) b))
        ≤ ∑ b, (Hagi.ceOneHot (y b) (f θ b)
            - η * (-(fderiv ℝ (fun w => Hagi.ceOneHot (y b) (f w b)) θ d))
            + η ^ 2 * (R ^ 2 / 8 + 2 * ρ * ‖d‖ ^ 2)) := Finset.sum_le_sum fun b _ => hb b
      _ = (∑ b, Hagi.ceOneHot (y b) (f θ b)) - η * A
            + η ^ 2 * ((B : ℝ) * R ^ 2 / 8 + 2 * (B : ℝ) * ρ * ‖d‖ ^ 2) := by
          rw [hA]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
          ring

/-- **Поточечная версия батчевого шага** (внешний аудит, A4): вместо единых по батчу
максимумов `R = max_b R_b`, `ρ = max_b ρ_b` — по каждому примеру свои `R b`, `ρ b`.
Остаток: `Σ_b R_b²/8 + 2·Σ_b ρ_b·‖d‖²` вместо `B·R_max²/8 + 2B·ρ_max·‖d‖²`; так как
`Σ_b R_b² ≤ B·R_max²` и `Σ_b ρ_b ≤ B·ρ_max`, поточечная мажоранта не слабее (строго сильнее,
когда примеры неоднородны). Потребитель — `certified_step`: `C = Σ_b R_b²/8 + 2Σ_b ρ_b‖d‖²`. -/
theorem batch_line_majorize_remainder_endpoint_pointwise
    {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype V] [Nonempty V] {B : ℕ}
    (f : E → Fin B → V → ℝ) (J : E →L[ℝ] (Fin B → V → ℝ)) (θ d : E) (y : Fin B → V)
    (R ρ : Fin B → ℝ) (A η : ℝ)
    (hf : HasFDerivAt f J θ)
    (hA : A = -(∑ b, fderiv ℝ (fun w => Hagi.ceOneHot (y b) (f w b)) θ d))
    (hR : ∀ b u v, (J d b) u - (J d b) v ≤ R b)
    (hρ : ∀ b, 0 ≤ ρ b)
    (hrem : ∀ b v, |f (θ + η • d) b v - f θ b v - η • J d b v| ≤ ρ b * (η * ‖d‖) ^ 2)
    (hη : 0 ≤ η) :
    (∑ b, Hagi.ceOneHot (y b) (f (θ + η • d) b)) ≤
      (∑ b, Hagi.ceOneHot (y b) (f θ b)) - η * A +
        η ^ 2 * (∑ b, R b ^ 2 / 8 + 2 * (∑ b, ρ b) * ‖d‖ ^ 2) := by
  classical
  by_cases hB : B = 0
  · simp [hB, hA]
  · have hb : ∀ b, Hagi.ceOneHot (y b) (f (θ + η • d) b) ≤
        Hagi.ceOneHot (y b) (f θ b)
          - η * (-(fderiv ℝ (fun w => Hagi.ceOneHot (y b) (f w b)) θ d))
          + η ^ 2 * (R b ^ 2 / 8 + 2 * ρ b * ‖d‖ ^ 2) := by
      intro b
      let pb : (Fin B → V → ℝ) →L[ℝ] (V → ℝ) := ContinuousLinearMap.proj b
      have hfb : (fun w => f w b) = (fun w => pb (f w)) := by funext w; rfl
      have hf' : HasFDerivAt (fun w => f w b) (pb.comp J) θ := by
        rw [hfb]; exact pb.hasFDerivAt.comp θ hf
      have h0 : 0 ≤ ρ b * (η * ‖d‖) ^ 2 := mul_nonneg (hρ b) (sq_nonneg _)
      exact ceOneHot_line_majorize_of_remainder_at_endpoint
        (fun w => f w b) (pb.comp J) θ d (y b) (R b) (ρ b) _ η hf' rfl
        (hR b) (by
          apply (pi_norm_le_iff_of_nonneg h0).mpr
          intro v; simpa [pb, map_smul, Real.norm_eq_abs] using hrem b v) hη
    calc (∑ b, Hagi.ceOneHot (y b) (f (θ + η • d) b))
        ≤ ∑ b, (Hagi.ceOneHot (y b) (f θ b)
            - η * (-(fderiv ℝ (fun w => Hagi.ceOneHot (y b) (f w b)) θ d))
            + η ^ 2 * (R b ^ 2 / 8 + 2 * ρ b * ‖d‖ ^ 2)) := Finset.sum_le_sum fun b _ => hb b
      _ = (∑ b, Hagi.ceOneHot (y b) (f θ b)) - η * A
            + η ^ 2 * (∑ b, R b ^ 2 / 8 + 2 * (∑ b, ρ b) * ‖d‖ ^ 2) := by
          rw [hA]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

end Hagi.Model.CEJacobianMajorizer
