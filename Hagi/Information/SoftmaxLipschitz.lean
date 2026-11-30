import Hagi.Math.Info.InfoCore

/-!
# SoftmaxLipschitz — L₁-Lipschitz softmax по разбросу скоров

Разряжает посылку «softmax Lipschitz» (FastArch3 P1, Mixing) на ограниченном множестве
скоров. Если `|a i − b i| ≤ d` для всех `i`, то `‖softmax a − softmax b‖₁ ≤ 2·(e^{2d} − 1)`;
для `d ≤ ½` это `≤ 2(e − 1)·2d ≈ 3.44·d`. Ядро: `softDef_sumRatio_le` (нормирующие суммы
отличаются не больше чем на `e^d`), `softDef_ratio_le` (по-координатно `p i ≤ e^{2d} q i`),
`sum_abs_eq_two_sum_nonneg` (для единичных сумм `Σ|p − q| = 2·Σ_{q ≤ p}(p − q)`).
В Mathlib готового нет (проверено 2026-11-30).
-/

set_option relaxedAutoImplicit false

open Hagi.Prelude
namespace Hagi.Information.SoftmaxLipschitz

/-- Отношение нормирующих сумм ограничено разбросом скоров. -/
theorem softDef_sumRatio_le (k : Type*) [Fintype k] [Nonempty k] (a b : k → ℝ) (d : ℝ)
    (hd : ∀ i, |a i - b i| ≤ d) :
    (∑ x, Real.exp (b x)) ≤ Real.exp d * ∑ x, Real.exp (a x) := by
  calc ∑ x, Real.exp (b x) = ∑ x, Real.exp (a x) * Real.exp (b x - a x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ ∑ x, Real.exp (a x) * Real.exp d := by
        refine Finset.sum_le_sum fun x _ => ?_
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        rw [Real.exp_le_exp]
        have := (abs_le.mp (hd x)).1
        linarith
    _ = Real.exp d * ∑ x, Real.exp (a x) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => mul_comm _ _
/-- По-координатно: `p i ≤ e^{2d} * q i` при `a i − b i ≤ d`. -/
theorem softDef_ratio_le (k : Type*) [Fintype k] [Nonempty k] (a b : k → ℝ) (d : ℝ)
    (hd : ∀ i, |a i - b i| ≤ d) (i : k) :
    softDef a i ≤ Real.exp (2*d) * softDef b i := by
  have hZa : 0 < ∑ x, Real.exp (a x) := Finset.sum_pos (fun x _ => Real.exp_pos _) Finset.univ_nonempty
  have hZb : 0 < ∑ x, Real.exp (b x) := Finset.sum_pos (fun x _ => Real.exp_pos _) Finset.univ_nonempty
  have hZ := softDef_sumRatio_le k a b d hd
  unfold softDef
  have hEd : 0 < Real.exp d := Real.exp_pos d
  have hi : Real.exp (a i) ≤ Real.exp d * Real.exp (b i) := by
    have h1 : Real.exp (a i - b i) ≤ Real.exp d := Real.exp_le_exp.mpr ((abs_le.mp (hd i)).2)
    have h2 : Real.exp (b i) * Real.exp (a i - b i) = Real.exp (a i) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (a i) = Real.exp (b i) * Real.exp (a i - b i) := h2.symm
      _ ≤ Real.exp (b i) * Real.exp d := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp d * Real.exp (b i) := mul_comm _ _
  have hZa' : Real.exp (-d) * ∑ x, Real.exp (b x) ≤ ∑ x, Real.exp (a x) := by
    have h0 := mul_le_mul_of_nonneg_left hZ (Real.exp_pos (-d)).le
    have h1 : Real.exp (-d) * (Real.exp d * ∑ x, Real.exp (a x)) = ∑ x, Real.exp (a x) := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    rw [h1] at h0
    exact h0
  have hratio : Real.exp (-d) ≤ (∑ x, Real.exp (a x)) / ∑ x, Real.exp (b x) := by
    rw [le_div_iff₀ hZb]
    exact hZa'
  have hpos : 0 < Real.exp d * Real.exp (b i) := by positivity
  calc Real.exp (a i) / ∑ x, Real.exp (a x)
      ≤ (Real.exp d * Real.exp (b i)) / ∑ x, Real.exp (a x) := div_le_div_of_nonneg_right hi hZa.le
    _ ≤ Real.exp (2*d) * (Real.exp (b i) / ∑ x, Real.exp (b x)) := by
        rw [← mul_div_assoc, div_le_div_iff₀ hZa hZb]
        calc Real.exp d * Real.exp (b i) * ∑ x, Real.exp (b x)
            = (Real.exp d * Real.exp (b i)) * ∑ x, Real.exp (b x) := rfl
          _ ≤ (Real.exp d * Real.exp (b i)) * (Real.exp d * ∑ x, Real.exp (a x)) :=
              mul_le_mul_of_nonneg_left hZ (by positivity)
          _ = Real.exp (2*d) * (Real.exp (b i) * ∑ x, Real.exp (a x)) := by
              rw [two_mul, Real.exp_add]; ring
          _ = Real.exp (2*d) * Real.exp (b i) * ∑ x, Real.exp (a x) := by ring
/-- Разбиение разности двух единичных сумм. -/
theorem sum_abs_eq_two_sum_nonneg {k : Type*} [Fintype k] (p q : k → ℝ)
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) :
    ∑ i, |p i - q i| = 2 * ∑ i ∈ Finset.univ.filter (fun i => q i ≤ p i), (p i - q i) := by
  have hsplit : ∑ i, |p i - q i|
      = (∑ i ∈ Finset.univ.filter (fun i => q i ≤ p i), |p i - q i|)
        + (∑ i ∈ Finset.univ.filter (fun i => ¬ q i ≤ p i), |p i - q i|) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => q i ≤ p i)
      (fun i => |p i - q i|)).symm
  rw [hsplit]
  have hP : ∀ i ∈ Finset.univ.filter (fun i => q i ≤ p i), |p i - q i| = p i - q i := by
    intro i hi; exact abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hi).2)
  have hN : ∀ i ∈ Finset.univ.filter (fun i => ¬ q i ≤ p i), |p i - q i| = q i - p i := by
    intro i hi
    rw [abs_of_neg (sub_neg.mpr (not_le.mp (Finset.mem_filter.mp hi).2)), neg_sub]
  rw [Finset.sum_congr rfl hP, Finset.sum_congr rfl hN]
  have hzero : ∑ i, (p i - q i) = 0 := by rw [Finset.sum_sub_distrib, hp, hq, sub_self]
  have hsplit2 : ∑ i, (p i - q i)
      = (∑ i ∈ Finset.univ.filter (fun i => q i ≤ p i), (p i - q i))
        + (∑ i ∈ Finset.univ.filter (fun i => ¬ q i ≤ p i), (p i - q i)) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => q i ≤ p i)
      (fun i => p i - q i)).symm
  rw [hsplit2] at hzero
  have hneg : ∑ i ∈ Finset.univ.filter (fun i => ¬ q i ≤ p i), (q i - p i)
      = ∑ i ∈ Finset.univ.filter (fun i => q i ≤ p i), (p i - q i) := by
    have h1 : ∀ i ∈ Finset.univ.filter (fun i => ¬ q i ≤ p i), -(p i - q i) = (q i - p i) :=
      fun i _ => (neg_sub (p i) (q i))
    rw [← Finset.sum_congr rfl h1, Finset.sum_neg_distrib]
    linarith
  rw [hneg]; ring
/-- L₁-Lipschitz softmax по score-разбросу: если `|a i − b i| ≤ d` для всех `i`, то
    `‖softmax a − softmax b‖₁ ≤ 2·(e^{2d} − 1)`; для `d ≤ ½` это `≤ 2(e − 1)·2d ≈ 3.44·d`.
    Разряжает посылку «softmax Lipschitz» (FastArch3 P1, Mixing) на ограниченном множестве скоров. -/
theorem softDef_l1_lipschitz {k : Type*} [Fintype k] [Nonempty k] (a b : k → ℝ) (d : ℝ)
    (hd : ∀ i, |a i - b i| ≤ d) :
    ∑ i, |softDef a i - softDef b i| ≤ 2 * (Real.exp (2*d) - 1) := by
  have h1 := softDef_sum_one (k := k) a
  have h2 := softDef_sum_one (k := k) b
  have hd0 : 0 ≤ d := le_trans (abs_nonneg _) (hd (Classical.arbitrary k))
  rw [sum_abs_eq_two_sum_nonneg _ _ h1 h2]
  have hq : ∀ i ∈ Finset.univ.filter (fun i => softDef b i ≤ softDef a i),
      0 ≤ softDef b i := fun i _ => softDef_nonneg b i
  have hratio : ∀ i ∈ Finset.univ.filter (fun i => softDef b i ≤ softDef a i),
      softDef a i - softDef b i ≤ (Real.exp (2*d) - 1) * softDef b i := by
    intro i _
    have := softDef_ratio_le k a b d hd i
    have hnn : 0 ≤ softDef b i := softDef_nonneg b i
    have he : 1 ≤ Real.exp (2*d) := Real.one_le_exp (mul_nonneg (by norm_num) hd0)
    linarith
  calc 2 * ∑ i ∈ Finset.univ.filter (fun i => softDef b i ≤ softDef a i), (softDef a i - softDef b i)
      ≤ 2 * ∑ i ∈ Finset.univ.filter (fun i => softDef b i ≤ softDef a i),
          (Real.exp (2*d) - 1) * softDef b i := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
        exact Finset.sum_le_sum hratio
    _ = 2 * ((Real.exp (2*d) - 1) * ∑ i ∈ Finset.univ.filter (fun i => softDef b i ≤ softDef a i), softDef b i) := by
        exact (congrArg (fun x => 2 * x) (Finset.mul_sum (s := Finset.univ.filter (fun i => softDef b i ≤ softDef a i)) (f := fun i => softDef b i) (Real.exp (2*d) - 1))).symm
    _ ≤ 2 * ((Real.exp (2*d) - 1) * 1) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
        have hle : (∑ i ∈ Finset.univ.filter (fun i => softDef b i ≤ softDef a i), softDef b i) ≤ ∑ i, softDef b i :=
          le_trans (le_of_eq (Finset.sum_filter (s := Finset.univ) (p := fun i => softDef b i ≤ softDef a i) (f := fun i => softDef b i)))
            (Finset.sum_le_sum (fun i _ => by
              by_cases h : softDef b i ≤ softDef a i
              · simp only [h, ite_true]; exact le_refl _
              · simp only [h, ite_false]; exact softDef_nonneg b i))
        rw [h2] at hle
        exact mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (by norm_num) hd0)))
    _ = 2 * (Real.exp (2*d) - 1) := by ring

/-- Σ x_i² ≤ (Σ |x_i|)²: сумма квадратов не больше квадрата суммы модулей. -/
theorem sum_sq_le_sum_abs_sq {k : Type*} [Fintype k] (x : k → ℝ) :
    (∑ i, x i ^ 2) ≤ (∑ i, |x i|) ^ 2 := by
  have hsq : (∑ i, |x i|) ^ 2 = ∑ i, ∑ j, |x i| * |x j| := by
    rw [sq, Finset.sum_mul_sum]
  calc (∑ i, x i ^ 2) = ∑ i, |x i| * |x i| := Finset.sum_congr rfl fun i _ => by rw [sq, abs_mul_abs_self]
    _ ≤ ∑ i, ∑ j, |x i| * |x j| := Finset.sum_le_sum fun i _ =>
        Finset.single_le_sum (s := Finset.univ) (f := fun j => |x i| * |x j|)
          (fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
    _ = (∑ i, |x i|) ^ 2 := hsq.symm

/-- ℓ₂-следствие: ‖softmax a − softmax b‖₂ ≤ 2·(e^{2·‖a − b‖₂} − 1). -/
theorem softDef_l2_lipschitz {k : Type*} [Fintype k] [Nonempty k] (a b : k → ℝ) :
    Real.sqrt (∑ i, (softDef a i - softDef b i) ^ 2)
      ≤ 2 * (Real.exp (2 * Real.sqrt (∑ i, (a i - b i) ^ 2)) - 1) := by
  set d : ℝ := Real.sqrt (∑ i, (a i - b i) ^ 2) with hd
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hcoord : ∀ i, |a i - b i| ≤ d := by
    intro i
    have h1 : (a i - b i) ^ 2 ≤ ∑ j, (a j - b j) ^ 2 :=
      Finset.single_le_sum (s := Finset.univ) (f := fun j => (a j - b j) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have hS : 0 ≤ ∑ j, (a j - b j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have h2 : |a i - b i| ^ 2 ≤ ∑ j, (a j - b j) ^ 2 := by rw [sq_abs]; exact h1
    have h3 : |a i - b i| ^ 2 ≤ d ^ 2 := by rw [hd, Real.sq_sqrt hS]; exact h2
    exact sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _) |>.mp h3
  have h1 := softDef_l1_lipschitz a b d hcoord
  have hsq : 0 ≤ ∑ i, (softDef a i - softDef b i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hR : 0 ≤ 2 * (Real.exp (2 * d) - 1) := by
    have : 1 ≤ Real.exp (2 * d) := Real.one_le_exp (mul_nonneg (by norm_num) hd0)
    linarith
  refine (Real.sqrt_le_iff).2 ⟨hR, ?_⟩
  calc (∑ i, (softDef a i - softDef b i) ^ 2)
      ≤ (∑ i, |softDef a i - softDef b i|) ^ 2 := sum_sq_le_sum_abs_sq _
    _ ≤ (2 * (Real.exp (2 * d) - 1)) ^ 2 :=
        sq_le_sq₀ (Finset.sum_nonneg fun i _ => abs_nonneg _) hR |>.mpr h1
end Hagi.Information.SoftmaxLipschitz
