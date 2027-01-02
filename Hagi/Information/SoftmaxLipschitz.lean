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

/-- ℓ₂-следствие из ℓ₁-границы: ‖softmax a − softmax b‖₂ ≤ 2·(e^{2·‖a − b‖₂} − 1).
Оценка не точна: точная ℓ₂-константа — ½ (`softDef_lipschitz_fintype` в
`Hagi/Optimization/SoftmaxJac.lean`). -/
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

variable {d : ℕ}

/-- Дисперсия `Var_p(u) = Σ p u² − (Σ p u)²` ≤ `(M−m)²/4` при `m ≤ u i ≤ M`, `Σ p = 1`. -/
theorem var_le_range_sq (p u : Fin d → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1)
    (M m : ℝ) (hm : ∀ i, m ≤ u i) (hM : ∀ i, u i ≤ M) :
    (∑ i, p i * u i ^ 2) - (∑ i, p i * u i) ^ 2 ≤ (M - m) ^ 2 / 4 := by
  have hex : ∃ i : Fin d, 0 < p i := by
    by_contra h
    push_neg at h
    have : ∑ i, p i ≤ 0 := Finset.sum_nonpos fun i _ => h i
    linarith
  obtain ⟨i0, hi0⟩ := hex
  set c := ∑ i, p i * u i with hc
  set t := (M + m) / 2 with ht
  set r := (M - m) / 2 with hr
  have hr0 : 0 ≤ r := by
    have hle : m ≤ M := le_trans (hm i0) (hM i0)
    rw [hr]; linarith
  have h1 : ∀ i, (u i - t) ^ 2 ≤ r ^ 2 := by
    intro i
    have hlo : t - r ≤ u i := by
      have : t - r = m := by rw [ht, hr]; ring
      rw [this]; exact hm i
    have hhi : u i ≤ t + r := by
      have : t + r = M := by rw [ht, hr]; ring
      rw [this]; exact hM i
    have ha : |u i - t| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
    have ha2 := pow_le_pow_left₀ (abs_nonneg (u i - t)) ha 2
    rwa [sq_abs] at ha2
  have hsum_bd : ∑ i, p i * (u i - t) ^ 2 ≤ r ^ 2 := by
    calc ∑ i, p i * (u i - t) ^ 2 ≤ ∑ i, p i * r ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h1 i) (hp0 i)
      _ = (∑ i, p i) * r ^ 2 := by rw [← Finset.sum_mul]
      _ = r ^ 2 := by rw [hpsum, one_mul]
  -- тождество: Var = Σ p (u−t)² − (c−t)²
  have hid : (∑ i, p i * u i ^ 2) - c ^ 2
      = ∑ i, p i * (u i - t) ^ 2 - (c - t) ^ 2 := by
    have h1' : ∑ i, p i * (u i - t) ^ 2
        = ∑ i, p i * u i ^ 2 - 2 * t * c + t ^ 2 := by
      have : ∀ i, p i * (u i - t) ^ 2 = p i * u i ^ 2 - 2 * t * (p i * u i) + t ^ 2 * p i := by
        intro i; ring
      calc ∑ i, p i * (u i - t) ^ 2
          = ∑ i, (p i * u i ^ 2 - 2 * t * (p i * u i) + t ^ 2 * p i) :=
            Finset.sum_congr rfl fun i _ => this i
        _ = ∑ i, p i * u i ^ 2 - ∑ i, 2 * t * (p i * u i) + ∑ i, t ^ 2 * p i := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = ∑ i, p i * u i ^ 2 - 2 * t * c + t ^ 2 := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, hc, hpsum, mul_one]
    rw [h1']
    ring
  rw [hid]
  rw [show (M - m) ^ 2 / 4 = r ^ 2 by rw [hr]; ring]
  linarith [hsum_bd, sq_nonneg (c - t)]

/-- Диапазон значений `u` ограничен `√(2‖u‖²)`: при достижимых `M ≥ u i ≥ m` —
`(M − m)² ≤ 2·Σ u²`. -/
theorem sq_range_le_two_sum (u : Fin d → ℝ) (M m : ℝ)
    (hM : ∀ i, u i ≤ M) (hm : ∀ i, m ≤ u i)
    (hMmem : ∃ i, u i = M) (hmmem : ∃ i, u i = m) :
    (M - m) ^ 2 ≤ 2 * ∑ i, u i ^ 2 := by
  obtain ⟨i, hi⟩ := hMmem
  obtain ⟨j, hj⟩ := hmmem
  have hM2 : M ^ 2 ≤ ∑ k, u k ^ 2 := by
    rw [← hi]; exact Finset.single_le_sum (fun k _ => sq_nonneg (u k)) (Finset.mem_univ i)
  have hm2 : m ^ 2 ≤ ∑ k, u k ^ 2 := by
    rw [← hj]; exact Finset.single_le_sum (fun k _ => sq_nonneg (u k)) (Finset.mem_univ j)
  have hord : m ≤ M := le_trans (hm i) (hM i)
  by_cases hm0 : 0 ≤ m
  · have h1 : M - m ≤ M := by linarith
    have h2 : 0 ≤ M - m := by linarith
    nlinarith [hM2, h1, h2, sq_nonneg (M - m)]
  · by_cases hM0 : M ≤ 0
    · have h1 : M - m ≤ -m := by linarith
      have h2 : 0 ≤ M - m := by linarith
      have h3 : (-m) ^ 2 = m ^ 2 := by ring
      nlinarith [hm2, h1, h2, sq_nonneg (M - m)]
    · push_neg at hm0 hM0
      by_cases hij : i = j
      · subst hij
        have hEq : M = m := hi.symm.trans hj
        rw [hEq, sub_self]
        have hnn : 0 ≤ ∑ k, u k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg (u k)
        nlinarith [hnn]
      · have hsum2 : M ^ 2 + m ^ 2 ≤ ∑ k, u k ^ 2 := by
          have hsub : ({i, j} : Finset (Fin d)) ⊆ Finset.univ := by simp
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun k _ _ => sq_nonneg (u k))
          rw [Finset.sum_pair hij] at hle
          rw [← hi, ← hj]
          exact hle
        nlinarith [hsum2, sq_nonneg (M + m), sq_nonneg (M - m)]

/-- **Ключевое неравенство ℓ₂-константы softmax**: `Var_p(u) ≤ ½‖u‖²`
для вероятностного `p`. Вместе с симметрией якобиана `diag p − p pᵀ` даёт `‖J‖ ≤ ½`. -/
theorem var_le_half_norm_sq (p u : Fin d → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hpsum : ∑ i, p i = 1) :
    (∑ i, p i * u i ^ 2) - (∑ i, p i * u i) ^ 2 ≤ (1 / 2) * ∑ i, u i ^ 2 := by
  have hex : ∃ i : Fin d, 0 < p i := by
    by_contra h
    push_neg at h
    have : ∑ i, p i ≤ 0 := Finset.sum_nonpos fun i _ => h i
    linarith
  obtain ⟨i0, hi0⟩ := hex
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨i0, Finset.mem_univ _⟩
  obtain ⟨iM, -, hiM⟩ := Finset.exists_max_image Finset.univ u hne
  obtain ⟨im, -, him⟩ := Finset.exists_min_image Finset.univ u hne
  have hb : (∑ i, p i * u i ^ 2) - (∑ i, p i * u i) ^ 2 ≤ (u iM - u im) ^ 2 / 4 :=
    var_le_range_sq p u hp0 hpsum (u iM) (u im)
      (fun i => him i (Finset.mem_univ _)) (fun i => hiM i (Finset.mem_univ _))
  have hrange := sq_range_le_two_sum u (u iM) (u im)
    (fun i => hiM i (Finset.mem_univ _)) (fun i => him i (Finset.mem_univ _))
    ⟨iM, rfl⟩ ⟨im, rfl⟩
  linarith [hb, hrange]

/-- **Королларий для softmax**: для `p = softDef z` (вероятность) —
`Var_p(u) ≤ ½‖u‖²`. Вместе с «якобиан softmax = diag p − p pᵀ» это ядро ℓ₂-константы. -/
theorem softDef_var_le {d : ℕ} [Nonempty (Fin d)] (z u : Fin d → ℝ) :
    (∑ i, Hagi.Prelude.softDef z i * u i ^ 2)
      - (∑ i, Hagi.Prelude.softDef z i * u i) ^ 2 ≤ (1 / 2) * ∑ i, u i ^ 2 :=
  var_le_half_norm_sq (Hagi.Prelude.softDef z) u
    (fun i => Hagi.Prelude.softDef_nonneg z i) (Hagi.Prelude.softDef_sum_one z)

end Hagi.Information.SoftmaxLipschitz
