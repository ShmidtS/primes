/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Hagi.Probability.GibbsCore
import Hagi.Probability.GibbsCooling
import Hagi.Probability.EntropyConvexity
import Hagi.Probability.FannesPinsker
import Hagi.Probability.ChernoffCGF
import Hagi.Probability.MomentBounds
import Hagi.Probability.Freedman
import Hagi.Probability.MirrorHedgeGibbs
import Hagi.Math.FreedmanMarkov
import Hagi.Probability.MirrorHedgeMWU
import Hagi.Probability.GibbsThermo

/-!
# MirrorHedgeMWUExtra — выбранный градиент и сертификаты MWU (P2-402)

Вторая половина `Hagi/Probability/MirrorHedgeMWU.lean` (было 1706 строк):
блоки `MirrorHedgeMWUSelectedGradient` и `MirrorHedgeCertificates`.
-/

open Hagi.Math



/-!
# MirrorHedgeMWUSelectedGradient

Selected-gradient семейство: selectedGradientMSE/selectedMeanGradientMSE (включая приватные леммы trace и optimalPropensity_value), оценки через upper-bound propensity.
-/

namespace Hagi.Probability

open Finset Real

open scoped Classical

/-- Ожидаемая квадратичная евклидова ошибка одного выбранного с обратной
propensity вектора для фиксированной цели «полная сумма». Это цель
вида суммы, а не утверждение о среднем арифметическом или ковариационной матрице. -/
noncomputable def selectedGradientMSE {B I : Type*} [Fintype B] [Fintype I]
    (p : PMF B) (g : B → EuclideanSpace ℝ I) : ℝ :=
  pmfMean p (fun b => ‖(p b).toReal⁻¹ • g b - ∑ a, g a‖ ^ 2)

/-- Покоординатное разложение следа квадратичной ошибки выбранного вектора. -/
private theorem selectedGradientMSE_trace {B I : Type*}
    [Fintype B] [Fintype I] (p : PMF B) (m : B → EuclideanSpace ℝ I)
    (v : EuclideanSpace ℝ I) :
    pmfMean p (fun b => ‖(p b).toReal⁻¹ • m b - v‖ ^ 2) =
      ∑ i, pmfMean p (fun b =>
        ((p b).toReal⁻¹ * m b i - v i) ^ 2) := by
  unfold pmfMean
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  calc
    (∑ b, (p b).toReal *
        ∑ i, (((p b).toReal⁻¹ • m b - v) i) ^ 2) =
        ∑ b, ∑ i, (p b).toReal *
          ((p b).toReal⁻¹ * m b i - v i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul]
    _ = ∑ i, ∑ b, (p b).toReal *
          ((p b).toReal⁻¹ * m b i - v i) ^ 2 := Finset.sum_comm

/-- Точная MSE выбранного градиента при носителе по целям. Нулевые
градиенты могут иметь нулевую propensity; без носителя такой замкнутой формы нет. -/
theorem selectedGradientMSE_eq_sum {B I : Type*} [Fintype B] [Fintype I]
    (p : PMF B) (g : B → EuclideanSpace ℝ I)
    (h_support : ∀ b, p b ≠ 0 ∨ g b = 0) :
    selectedGradientMSE p g =
      (∑ b, ‖g b‖ ^ 2 / (p b).toReal) - ‖∑ a, g a‖ ^ 2 := by
  have hmean (i : I) :
      pmfMean p (fun b => (p b).toReal⁻¹ * g b i) = (∑ a, g a) i := by
    unfold pmfMean
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : p b = 0
    · have hzero : g b = 0 := (h_support b).elim (fun hne => (hne hb).elim) (fun hzero => hzero)
      simp [hb, hzero]
    · have hbReal : (p b).toReal ≠ 0 :=
        ENNReal.toReal_ne_zero.mpr ⟨hb, p.apply_ne_top b⟩
      field_simp
  have hmoment (i : I) :
      pmfMean p (fun b => ((p b).toReal⁻¹ * g b i) ^ 2) =
        ∑ b, (g b i) ^ 2 / (p b).toReal := by
    unfold pmfMean
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : p b = 0
    · have hzero : g b = 0 := (h_support b).elim (fun hne => (hne hb).elim) (fun hzero => hzero)
      simp [hb, hzero]
    · have hbReal : (p b).toReal ≠ 0 :=
        ENNReal.toReal_ne_zero.mpr ⟨hb, p.apply_ne_top b⟩
      field_simp
  have hcomponent (i : I) :
      pmfMean p (fun b => ((p b).toReal⁻¹ * g b i - (∑ a, g a) i) ^ 2) =
        (∑ b, (g b i) ^ 2 / (p b).toReal) - ((∑ a, g a) i) ^ 2 := by
    rw [pmfMean_sq_sub, hmean, hmoment]
    ring
  unfold selectedGradientMSE
  rw [selectedGradientMSE_trace p g (∑ a, g a)]
  simp_rw [hcomponent]
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  congr 1
  · calc
      (∑ b, ∑ i, (g b i) ^ 2 / (p b).toReal) =
          ∑ b, (∑ i, (g b i) ^ 2) / (p b).toReal := by
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.sum_div]
      _ = ∑ b, ‖g b‖ ^ 2 / (p b).toReal := by
        apply Finset.sum_congr rfl
        intro b _
        rw [EuclideanSpace.real_norm_sq_eq]
  · rw [EuclideanSpace.real_norm_sq_eq]

/-- Точная MSE, достигаемая пропорциональной норме propensity выбранного градиента. -/
private theorem selectedGradientMSE_optimalPropensity_value {B I : Type*}
    [Fintype B] [Fintype I] (g : B → EuclideanSpace ℝ I)
    (hL : 0 < ∑ b, ‖g b‖) :
    selectedGradientMSE
        (selectedLoss_optimalPropensity (fun b => ‖g b‖)
        (by simpa only [abs_norm] using hL)) g =
      (∑ b, ‖g b‖) ^ 2 - ‖∑ a, g a‖ ^ 2 := by
  have h_support : ∀ b,
      selectedLoss_optimalPropensity (fun b => ‖g b‖)
        (by simpa only [abs_norm] using hL) b ≠ 0 ∨ g b = 0 := by
    simpa only [abs_norm, norm_eq_zero] using
      selectedLoss_optimalPropensity_support (fun b => ‖g b‖)
        (by simpa only [abs_norm] using hL)
  rw [selectedGradientMSE_eq_sum _ _ h_support]
  have hsecond : ∑ b, ‖g b‖ ^ 2 /
      (selectedLoss_optimalPropensity (fun b => ‖g b‖)
        (by simpa only [abs_norm] using hL) b).toReal =
        ∑ b, ‖g b‖ * ∑ a, ‖g a‖ := by
    apply Finset.sum_congr rfl
    intro b _
    rw [selectedLoss_optimalPropensity_apply]
    simp only [abs_norm]
    by_cases hzero : g b = 0
    · simp [hzero]
    · field_simp [norm_eq_zero, hL.ne', hzero]
  rw [hsecond, ← Finset.sum_mul]
  ring

/-- Предложение, пропорциональное норме, минимизирует MSE выбранного
градиента среди всех конечных PMF с носителем по целям. -/
theorem selectedGradientMSE_optimalPropensity_le {B I : Type*}
    [Fintype B] [Fintype I] (g : B → EuclideanSpace ℝ I)
    (hL : 0 < ∑ b, ‖g b‖) (q : PMF B)
    (h_support : ∀ b, q b ≠ 0 ∨ g b = 0) :
    selectedGradientMSE
        (selectedLoss_optimalPropensity (fun b => ‖g b‖)
        (by simpa only [abs_norm] using hL)) g ≤
      selectedGradientMSE q g := by
  have scalar_support : ∀ b, q b ≠ 0 ∨ ‖g b‖ = 0 := by
    simpa only [norm_eq_zero] using h_support
  rw [selectedGradientMSE_optimalPropensity_value g hL,
    selectedGradientMSE_eq_sum q g h_support]
  have scalar_le := selectedLoss_optimalPropensity_mse_le
    (fun b => ‖g b‖) (by simpa only [abs_norm] using hL) q scalar_support
  simp only [selectedLoss_optimalPropensity_mse,
    selectedLossMSE_eq_sum q (fun b => ‖g b‖) scalar_support,
    abs_norm] at scalar_le
  linarith

/-- Пропорциональный норме выбор строго улучшает нормированный
равномерный выбор ровно тогда, когда у некоторых градиентов батча разные евклидовы нормы. -/
theorem selectedGradientMSE_optimalPropensity_lt_uniform_iff {B I : Type*}
    [Fintype B] [Fintype I] (g : B → EuclideanSpace ℝ I)
    (hL : 0 < ∑ b, ‖g b‖) (q : PMF B)
    (h_unit : ∀ b, (q b).toReal = 1 / (Fintype.card B : ℝ)) :
    selectedGradientMSE
        (selectedLoss_optimalPropensity (fun b => ‖g b‖)
        (by simpa only [abs_norm] using hL)) g <
      selectedGradientMSE q g ↔ ¬ (∀ i j, ‖g i‖ = ‖g j‖) := by
  obtain ⟨o, _, ho⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (s := Finset.univ) (f := fun b => ‖g b‖) hL.ne'
  have hcard : (0 : ℝ) < (Fintype.card B : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨o⟩)
  have support_q : ∀ b, q b ≠ 0 ∨ g b = 0 := by
    intro b
    apply Or.inl
    apply (ENNReal.toReal_ne_zero.mp ?_).1
    rw [h_unit]
    exact one_div_ne_zero hcard.ne'
  have scalar_support : ∀ b, q b ≠ 0 ∨ ‖g b‖ = 0 := by
    simpa only [norm_eq_zero] using support_q
  calc
    selectedGradientMSE
          (selectedLoss_optimalPropensity (fun b => ‖g b‖)
        (by simpa only [abs_norm] using hL)) g <
        selectedGradientMSE q g ↔
        selectedLossMSE
          (selectedLoss_optimalPropensity (fun b => ‖g b‖)
        (by simpa only [abs_norm] using hL))
          (fun b => ‖g b‖) < selectedLossMSE q (fun b => ‖g b‖) := by
      rw [selectedGradientMSE_optimalPropensity_value g hL,
        selectedGradientMSE_eq_sum q g support_q,
        selectedLoss_optimalPropensity_mse,
        selectedLossMSE_eq_sum q (fun b => ‖g b‖) scalar_support]
      simp only [abs_norm]
      constructor <;> intro h <;> linarith
    _ ↔ ¬ (∀ i j, |‖g i‖| = |‖g j‖|) :=
      selectedLoss_optimalPropensity_mse_lt_uniform_iff
        (fun b => ‖g b‖) (by simpa only [abs_norm] using hL) q h_unit
    _ ↔ ¬ (∀ i j, ‖g i‖ = ‖g j‖) := by simp only [abs_norm]


/-- Ожидаемая квадратичная евклидова ошибка оценщика среднего
арифметического, полученного из одного выбранного с обратной propensity градиента батча. -/
noncomputable def selectedMeanGradientMSE {B I : Type*} [Fintype B] [Fintype I]
    (p : PMF B) (g : B → EuclideanSpace ℝ I) : ℝ :=
  (Fintype.card B : ℝ)⁻¹ ^ 2 * selectedGradientMSE p g

/-- На непустом конечном батче MSE масштабированной суммы градиентов —
в точности ожидаемая квадратичная ошибка для оценщика `(n*q)⁻¹ • g` и цели `n⁻¹ • G`.
Гипотеза о носителе не нужна: это алгебра, включая нулевые массы. -/
theorem selectedMeanGradientMSE_eq_sum {B I : Type*} [Fintype B] [Fintype I]
    (p : PMF B) (g : B → EuclideanSpace ℝ I)
    (h_card : 0 < Fintype.card B) :
    selectedMeanGradientMSE p g =
      pmfMean p (fun b =>
        ‖((Fintype.card B : ℝ) * (p b).toReal)⁻¹ • g b -
          (Fintype.card B : ℝ)⁻¹ • ∑ a, g a‖ ^ 2) := by
  have h_card_real : (0 : ℝ) < (Fintype.card B : ℝ) :=
    Nat.cast_pos.mpr h_card
  have h_scale (b : B) :
      ‖((Fintype.card B : ℝ) * (p b).toReal)⁻¹ • g b -
          (Fintype.card B : ℝ)⁻¹ • ∑ a, g a‖ ^ 2 =
        (Fintype.card B : ℝ)⁻¹ ^ 2 *
          ‖(p b).toReal⁻¹ • g b - ∑ a, g a‖ ^ 2 := by
    have hvector :
        ((Fintype.card B : ℝ) * (p b).toReal)⁻¹ • g b -
            (Fintype.card B : ℝ)⁻¹ • ∑ a, g a =
          (Fintype.card B : ℝ)⁻¹ •
            ((p b).toReal⁻¹ • g b - ∑ a, g a) := by
      simp only [smul_sub, smul_smul]
      rw [mul_inv_rev, mul_comm ((p b).toReal⁻¹) ((Fintype.card B : ℝ)⁻¹)]
    rw [hvector, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos h_card_real]
    ring
  unfold selectedMeanGradientMSE selectedGradientMSE
  rw [← pmfMean_const_mul]
  apply congrArg (pmfMean p)
  funext b
  exact (h_scale b).symm

/-- Пропорциональный норме выбор минимизирует MSE выбранного градиента
для среднего арифметического среди всех конечных конкурентов с носителем по целям. -/
theorem selectedMeanGradientMSE_optimalPropensity_le {B I : Type*}
    [Fintype B] [Fintype I] (g : B → EuclideanSpace ℝ I)
    (hL : 0 < ∑ b, ‖g b‖) (q : PMF B)
    (h_support : ∀ b, q b ≠ 0 ∨ g b = 0) :
    selectedMeanGradientMSE
        (selectedLoss_optimalPropensity (fun b => ‖g b‖)
          (by simpa only [abs_norm] using hL)) g ≤
      selectedMeanGradientMSE q g := by
  unfold selectedMeanGradientMSE
  exact mul_le_mul_of_nonneg_left
    (selectedGradientMSE_optimalPropensity_le g hL q h_support) (sq_nonneg _)

/-- Выбор со средним арифметическим строго улучшает нормированный
равномерный выбор ровно тогда, когда евклидовы нормы градиентов батча не все равны. -/
theorem selectedMeanGradientMSE_optimalPropensity_lt_uniform_iff
    {B I : Type*} [Fintype B] [Fintype I] (g : B → EuclideanSpace ℝ I)
    (hL : 0 < ∑ b, ‖g b‖) (q : PMF B)
    (h_unit : ∀ b, (q b).toReal = 1 / (Fintype.card B : ℝ)) :
    selectedMeanGradientMSE
        (selectedLoss_optimalPropensity (fun b => ‖g b‖)
          (by simpa only [abs_norm] using hL)) g <
      selectedMeanGradientMSE q g ↔ ¬ (∀ i j, ‖g i‖ = ‖g j‖) := by
  obtain ⟨o, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (s := Finset.univ) (f := fun b => ‖g b‖) hL.ne'
  have h_card : (0 : ℝ) < (Fintype.card B : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨o⟩)
  have hfactor : (0 : ℝ) < (Fintype.card B : ℝ)⁻¹ ^ 2 :=
    sq_pos_of_pos (inv_pos_of_pos h_card)
  unfold selectedMeanGradientMSE
  constructor
  · intro h
    apply (selectedGradientMSE_optimalPropensity_lt_uniform_iff
      g hL q h_unit).mp
    exact lt_of_mul_lt_mul_left h hfactor.le
  · intro h
    exact mul_lt_mul_of_pos_left
      ((selectedGradientMSE_optimalPropensity_lt_uniform_iff
        g hL q h_unit).mpr h) hfactor


open scoped Classical BigOperators
open Real

/-- Любая верхняя оценка нормы даёт неотрицательный вес распределения, и
нулевой вес вынуждает соответствующий градиент обратиться в нуль. Для
индуцированной propensity след выбранного градиента не превосходит
квадрата оценки полной нормы минус квадрат нормы суммы целевых градиентов. -/
theorem selectedGradientMSE_upperBoundPropensity_le {B I : Type*}
    [Fintype B] [Fintype I] (g : B → EuclideanSpace ℝ I)
    (a : B → ℝ) (hA : 0 < ∑ b, |a b|) (h_bound : ∀ b, ‖g b‖ ≤ a b) :
    selectedGradientMSE (selectedLoss_optimalPropensity a hA) g ≤
      (∑ b, |a b|) ^ 2 - ‖∑ b, g b‖ ^ 2 := by
  let p := selectedLoss_optimalPropensity a hA
  have h_zero (b : B) (hb : |a b| = 0) : g b = 0 := by
    have ha : a b = 0 := abs_eq_zero.mp hb
    have hn : ‖g b‖ ≤ 0 := by simpa only [ha] using h_bound b
    exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
  have h_support : ∀ b, p b ≠ 0 ∨ g b = 0 := by
    intro b
    by_cases hb : |a b| = 0
    · exact Or.inr (h_zero b hb)
    · apply Or.inl
      apply (ENNReal.toReal_ne_zero.mp ?_).1
      dsimp only [p]
      rw [selectedLoss_optimalPropensity_apply]
      exact div_ne_zero hb hA.ne'
  have hpoint (b : B) :
      ‖g b‖ ^ 2 / (p b).toReal ≤ (∑ c, |a c|) * |a b| := by
    dsimp only [p]
    rw [selectedLoss_optimalPropensity_apply]
    by_cases hb : |a b| = 0
    · simp [h_zero b hb, hb]
    · have hbpos : 0 < |a b| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hb)
      have hsquare : ‖g b‖ ^ 2 ≤ |a b| ^ 2 := by
        nlinarith [norm_nonneg (g b), h_bound b, sq_abs (a b)]
      rw [div_div_eq_mul_div]
      apply (div_le_iff₀ hbpos).2
      calc
        ‖g b‖ ^ 2 * (∑ c, |a c|) ≤ |a b| ^ 2 * (∑ c, |a c|) :=
          mul_le_mul_of_nonneg_right hsquare hA.le
        _ = (∑ c, |a c|) * |a b| * |a b| := by ring
  have hsum : (∑ b, ‖g b‖ ^ 2 / (p b).toReal) ≤ (∑ b, |a b|) ^ 2 := by
    calc
      (∑ b, ‖g b‖ ^ 2 / (p b).toReal) ≤ ∑ b, (∑ c, |a c|) * |a b| :=
        Finset.sum_le_sum (fun b _ => hpoint b)
      _ = (∑ c, |a c|) * ∑ b, |a b| := (Finset.mul_sum _ _ _).symm
      _ = (∑ b, |a b|) ^ 2 := by ring
  change selectedGradientMSE p g ≤ (∑ b, |a b|) ^ 2 - ‖∑ b, g b‖ ^ 2
  rw [selectedGradientMSE_eq_sum p g h_support]
  exact sub_le_sub_right hsum _

/-- Ошибка среднего арифметического наследует верхнюю оценку propensity
с точным масштабом — квадратом обратного числа элементов, без отдельной
посылки положительности числа элементов. -/
theorem selectedMeanGradientMSE_upperBoundPropensity_le {B I : Type*}
    [Fintype B] [Fintype I] (g : B → EuclideanSpace ℝ I)
    (a : B → ℝ) (hA : 0 < ∑ b, |a b|) (h_bound : ∀ b, ‖g b‖ ≤ a b) :
    selectedMeanGradientMSE (selectedLoss_optimalPropensity a hA) g ≤
      (Fintype.card B : ℝ)⁻¹ ^ 2 *
        ((∑ b, |a b|) ^ 2 - ‖∑ b, g b‖ ^ 2) := by
  unfold selectedMeanGradientMSE
  exact mul_le_mul_of_nonneg_left
    (selectedGradientMSE_upperBoundPropensity_le g a hA h_bound) (sq_nonneg _)


end Hagi.Probability


/-!
# MirrorHedgeCertificates

Суррогатные сертификаты Гиббса : сохранение сертификата при нижней оценке энтропии, bridge-тождество, декомпозиция зазора, compounding-оценки, mutual information и amortized policy bound.
-/

namespace Hagi.Probability

open Finset Real Filter

open Finset Real

open Finset Real in
/-- **Безопасность суррогата с нижней оценкой энтропии **:
если оценка энтропии Ĥ никогда не превышает истинную h,
то суррогатная свободная энергия E − Ĥ мажорирует
истинную E − h, и сертификат неожиданности s ≤ E − h
сохраняется по построению. -/
theorem proxy_cert_preserved (E h hhat s : ℝ)
    (hlow : hhat ≤ h) (hcert : s ≤ E - h) :
    s ≤ E - hhat := by
  linarith

/-- **Потеря сертификата для суррогата с верхней оценкой
энтропии **: если суррогат строго превышает
истинную энтропию и истинная свободная энергия в точности
отвечает сертификату, суррогатная свободная энергия
оказывается строго ниже него — граница AIF не
гарантируется (arXiv 2607.13612, Prop 2(ii)). -/
theorem proxy_cert_lost (E h hhat s : ℝ)
    (hup : h < hhat) (hexact : E - h = s) :
    E - hhat < s := by
  linarith

/-- **Мост сертификатов Гиббса **: на
равновесии Гиббса сертификат неожиданности
s ≤ F = −T·ln Z (тождество `gibbs_free_energy_identity`) сохраняется любым
суррогатом с нижней оценкой энтропии Ĥ ≤ T·S_γ. -/
theorem gibbs_cert_bridge {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (E : V → ℝ) (T : ℝ)
    (hT : 0 < T) (hhat s : ℝ)
    (hlow : hhat ≤ T * (-(∑ v : V, (Real.exp (-(E v)/T)
      / ∑ v : V, Real.exp (-(E v)/T))
      * Real.log (Real.exp (-(E v)/T)
        / ∑ v : V, Real.exp (-(E v)/T)))))
    (hcert : s ≤ -T * Real.log (∑ v : V,
      Real.exp (-(E v)/T))) :
    s ≤ (∑ v : V, (Real.exp (-(E v)/T)
        / ∑ v : V, Real.exp (-(E v)/T)) * E v) - hhat := by
  have hid := gibbs_free_energy_identity E T hT
  linarith

open Real in
/-- **Разложение зазора на три источника **:
зазор между суррогатной и истинной свободной энергией точно
разлагается на ошибку калибровки априорного распределения, смещение
оценщика и запас оптимизации (arXiv 2607.13612, Prop 1). -/
theorem gap_decomposition (F Fhat g1 g2 g3 : ℝ)
    (hgap : Fhat - F = g1 + g2 + g3) :
    abs (Fhat - F) = abs (g1 + g2 + g3) := by
  rw [hgap]

/-- **Смещение оценщика неположительно для суррогата с нижней
оценкой энтропии **: Gap II = Ĥ − h ≤ 0 всякий раз, когда
суррогат занижает энтропию. -/
theorem gapII_nonpos (h hhat : ℝ) (hlow : hhat ≤ h) :
    hhat - h ≤ 0 := by
  linarith

/-- **Плавная деградация, линейный запас **:
если источники зазора удовлетворяют |g1| ≤ c1, |g2| ≤ c2,
|g3| ≤ c3, то зазор между суррогатом и истиной подчиняется
оценке треугольника (arXiv 2607.13612, Cor 2(i)). -/
theorem gap_graceful (F Fhat g1 g2 g3 c1 c2 c3 : ℝ)
    (hgap : Fhat - F = g1 + g2 + g3)
    (h1 : abs g1 ≤ c1) (h2 : abs g2 ≤ c2)
    (h3 : abs g3 ≤ c3) :
    abs (Fhat - F) ≤ c1 + c2 + c3 := by
  rw [hgap, add_assoc]
  calc abs (g1 + (g2 + g3))
      ≤ abs g1 + abs (g2 + g3) :=
        abs_add_le g1 (g2 + g3)
    _ ≤ abs g1 + (abs g2 + abs g3) := by
        have := abs_add_le g2 g3
        linarith
    _ ≤ c1 + c2 + c3 := by
        linarith [h1, h2, h3]

open Real in
/-- **Накопление ошибки авторегрессии **:
если предиктор L-липшицев и каждый шаг отображает
e_t ↦ e_{t+1} ≤ L·e_t, исполненная ошибка за H шагов
растёт геометрически (arXiv 2607.13612, Thm 2(ii),
структура L^{2H} в квадратичной метрике). -/
theorem compounding_bound (L : ℝ) (hL : 0 ≤ L)
    (e : ℕ → ℝ) (he : ∀ t, e (t+1) ≤ L * e t)
    (n : ℕ) : e n ≤ L^n * e 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h1 := he n
      calc e (n+1) ≤ L * e n := h1
        _ ≤ L * (L^n * e 0) := by
            exact mul_le_mul_of_nonneg_left ih hL
        _ = L^(n+1) * e 0 := by
            rw [pow_succ]; ring

/-- **Накопление в квадратичной метрике есть L^(2H) **:
в квадратичной метрике та же рекурсия шага даёт
e_H^2 ≤ (L^2)^H·e_0^2 — член O(L^(2H)) из
arXiv 2607.13612, Thm 2(ii). -/
theorem compounding_sq (L : ℝ) (hL : 0 ≤ L)
    (e : ℕ → ℝ) (he : ∀ t, 0 ≤ e t)
    (hsq : ∀ t, e (t+1)^2 ≤ (L^2) * e t^2)
    (n : ℕ) : e n^2 ≤ (L^2)^n * e 0^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h1 := hsq n
      have hL2 : (0:ℝ) ≤ L^2 := by nlinarith [hL]
      calc e (n+1)^2 ≤ L^2 * e n^2 := h1
        _ ≤ L^2 * ((L^2)^n * e 0^2) := by
            exact mul_le_mul_of_nonneg_left ih hL2
        _ = (L^2)^(n+1) * e 0^2 := by
            rw [pow_succ]; ring

open Finset Real in
/-- **Взаимная информация неотрицательна **:
I(X;Y) = KL(ρ ‖ μ₁×μ₂) ≥ 0 — информация, которую совместное
распределение несёт о зависимости своих маргиналов,
никогда не опускается ниже нуля
(прямое применение `finite_kl_nonneg`; эквивалентно `entropy_subadditive`). -/
theorem mutual_info_nonneg {V W : Type*} [Fintype V]
    [Fintype W] [Nonempty V] [Nonempty W]
    [DecidableEq V] [DecidableEq W]
    (ρ : V × W → ℝ)
    (hρ : ∀ p, 0 < ρ p) (hρ1 : ∑ p : V × W, ρ p = 1) :
    (0:ℝ) ≤ ∑ p : V × W, ρ p * Real.log
      (ρ p / ((∑ w : W, ρ (p.1, w))
        * (∑ v : V, ρ (v, p.2)))) := by
  set μ₁ : V → ℝ := fun v => ∑ w : W, ρ (v, w) with hμ₁
  set μ₂ : W → ℝ := fun w => ∑ v : V, ρ (v, w) with hμ₂
  have hμ₁pos : ∀ v, 0 < μ₁ v := by
    intro v
    have := Finset.sum_pos (fun w _ => hρ (v, w))
      ⟨Classical.arbitrary W, Finset.mem_univ _⟩
    rw [hμ₁]; exact this
  have hμ₂pos : ∀ w, 0 < μ₂ w := by
    intro w
    have := Finset.sum_pos (fun v _ => hρ (v, w))
      ⟨Classical.arbitrary V, Finset.mem_univ _⟩
    rw [hμ₂]; exact this
  set γ : V × W → ℝ := fun p => μ₁ p.1 * μ₂ p.2 with hγ
  have hγpos : ∀ p, 0 < γ p := fun p => by
    rw [hγ]; exact mul_pos (hμ₁pos p.1) (hμ₂pos p.2)
  have hμ₁s : ∑ v : V, μ₁ v = 1 := by
    rw [hμ₁, ← Fintype.sum_prod_type]; exact hρ1
  have hμ₂s : ∑ w : W, μ₂ w = 1 := by
    rw [hμ₂, Finset.sum_comm, ← Fintype.sum_prod_type]; exact hρ1
  have hγ1 : ∑ p : V × W, γ p = 1 := by
    show ∑ p : V × W, μ₁ p.1 * μ₂ p.2 = 1
    rw [Fintype.sum_prod_type]
    have hrow : ∀ v : V,
        ∑ w : W, μ₁ (v, w).1 * μ₂ (v, w).2 = μ₁ v := by
      intro v
      simp only []
      rw [← Finset.mul_sum, hμ₂s, mul_one]
    rw [Finset.sum_congr rfl (fun v _ => hrow v)]
    exact hμ₁s
  -- KL-выражение по определению совпадает с выражением в
  have hKL := finite_kl_nonneg ρ γ hρ hρ1 hγpos hγ1
  exact hKL

/-- **Потолок EFE **: ожидаемая свободная энергия
разлагается как G = P − I с прагматической ценностью P и
эпистемической (информационной) частью I ≥ 0; следовательно, EFE
никогда не превышает прагматическую ценность —
зазор состояние–эпистемика в точности равен взаимной
информации (структура Prop 6 из arXiv 2607.13612). -/
theorem efe_ceiling (G P I : ℝ)
    (hdecomp : G = P - I) (hI : 0 ≤ I) :
    G ≤ P := by
  linarith

open Real in
/-- **Гарантия политики для амортизированной EFE **: если
обученный суррогат Ĝ равномерно приближает истинную
ожидаемую свободную энергию с запасом c, политика,
минимизирующая Ĝ, исполняется в пределах 2c от оптимума
(структура Prop 7 из arXiv 2607.13612). -/
theorem amortized_policy_bound {Pol : Type*}
    (Ghat G : Pol → ℝ) (pih pis : Pol) (c : ℝ)
    (happrox : ∀ pi, abs (Ghat pi - G pi) ≤ c)
    (hmin : ∀ pi, Ghat pih ≤ Ghat pi) :
    G pih ≤ G pis + 2 * c := by
  have hA : ∀ pi : Pol, Ghat pi - G pi ≤ c :=
    fun pi => (abs_le.mp (happrox pi)).2
  have hB : ∀ pi : Pol, G pi - Ghat pi ≤ c :=
    fun pi => by
      have h := abs_le.mp (happrox pi)
      linarith
  have h3 := hmin pis
  linarith [hA pih, hA pis, hB pih]
/-- Достаточное условие посылки `η·ℓ ≤ 1/2` через клип потерь: ℓ(v) ≤ L и η ≤ 1/(2L)
дают её для всех v (HAGI_v2: клип 10, η = 0.05 — ровно граница). -/
theorem mwu_small_of_clip {V : Type*} [Fintype V] (ℓ : V → ℝ) (η L : ℝ) (hL : 0 < L)
    (hclip : ∀ v, ℓ v ≤ L) (hη : 0 ≤ η) (hηL : η ≤ 1 / (2 * L)) : ∀ v, η * ℓ v ≤ 1/2 := by
  intro v
  have : η * ℓ v ≤ η * L := mul_le_mul_of_nonneg_left (hclip v) hη
  have h2 : η * L ≤ (1 / (2 * L)) * L := mul_le_mul_of_nonneg_right hηL (le_of_lt hL)
  have h3 : (1 / (2 * L)) * L = 1 / 2 := by field_simp
  rw [h3] at h2
  linarith

/-- **Цена пятого эксперта в regret-границе MWU.** Граница `mwu_sqrt_bound` зависит
от числа экспертов только через `√(η·L̄·ln N)`. Добавление одного точного эксперта
(N = 4 → 5) увеличивает границу не более чем на `√(η·L̄)`: корень субаддитивен,
а `ln(5/4) ≤ 1/4`. Если новый эксперт точен (его потери равны 0, как у словарного
эксперта на обучающем потоке), regret относительно него ограничен этой величиной. -/
theorem mwu_sqrt_bound_add_expert {η L : ℝ} (hη : 0 < η) (hL : 0 ≤ L) :
    2 * Real.sqrt (η * L * Real.log 5)
      ≤ 2 * Real.sqrt (η * L * Real.log 4) + Real.sqrt (η * L) := by
  have hprod : 0 ≤ η * L := mul_nonneg hη.le hL
  have hlog : Real.log 5 = Real.log 4 + Real.log (5 / 4) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; congr 1; field_simp
  have hsmall : Real.log (5 / 4 : ℝ) ≤ 1 / 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
    rw [show (5 / 4 : ℝ) - 1 = 1 / 4 by norm_num] at this
    exact this
  have hlogpos : (0 : ℝ) ≤ Real.log (5 / 4) := Real.log_nonneg (by norm_num)
  have h4 : (0 : ℝ) ≤ Real.log 4 := by positivity
  have hadd : η * L * Real.log 5 = η * L * Real.log 4 + η * L * Real.log (5 / 4) := by
    rw [hlog]; ring
  have hsq1 := Real.sq_sqrt (mul_nonneg hprod h4)
  have hsq2 := Real.sq_sqrt (mul_nonneg hprod hlogpos)
  have hle : η * L * Real.log 4 + η * L * Real.log (5 / 4)
      ≤ (Real.sqrt (η * L * Real.log 4) + Real.sqrt (η * L * Real.log (5 / 4))) ^ 2 := by
    have hsquare : (Real.sqrt (η * L * Real.log 4) + Real.sqrt (η * L * Real.log (5 / 4))) ^ 2
        = (Real.sqrt (η * L * Real.log 4)) ^ 2
          + (Real.sqrt (η * L * Real.log (5 / 4))) ^ 2
          + 2 * Real.sqrt (η * L * Real.log 4) * Real.sqrt (η * L * Real.log (5 / 4)) := by ring
    rw [hsquare, hsq1, hsq2]
    have hn : 0 ≤ 2 * Real.sqrt (η * L * Real.log 4) * Real.sqrt (η * L * Real.log (5 / 4)) :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    linarith
  have hs1 : Real.sqrt (η * L * Real.log 5)
      ≤ Real.sqrt (η * L * Real.log 4) + Real.sqrt (η * L * Real.log (5 / 4)) := by
    rw [hadd]
    exact (Real.sqrt_le_sqrt hle).trans
      (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).le
  have hs2 : Real.sqrt (η * L * Real.log (5 / 4)) ≤ Real.sqrt (η * L) / 2 := by
    have := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsmall hprod)
    have hsplit : η * L * (1 / 4) = (Real.sqrt (η * L) / 2) ^ 2 := by
      have := Real.sq_sqrt hprod; nlinarith
    rw [hsplit, Real.sqrt_sq (by positivity)] at this
    exact this
  linarith

/-- **Сертифицируемый шаг Mirror-Hedge.** Граница `mwu_sqrt_bound` требует `η·L ≤ 1/2`
  (`hsmall`). Автотюнер code-agent выбрал `η = 0.25` при `L = 8` ради `−4 B`: `η·L = 2`,
  шаг **вне сертификата** (граница регрета не применима). Сертифицированный максимум
  при `L = 8` — `η = 1/16`. -/
theorem hedge_eta_certified_spec (L : ℝ) (hL : 0 < L) (η : ℝ) :
    η * L ≤ 1/2 ↔ η ≤ 1/2 / L := by
  constructor
  · intro h; rw [le_div_iff₀ hL]; linarith
  · intro h; rw [le_div_iff₀ hL] at h; linarith

/-- `(0.25, 8)` не сертифицирован: `0.25·8 = 2 > 1/2`. -/
theorem hedge_eta_025_L8_not_certified : ¬ ((0.25 : ℝ) * 8 ≤ 1/2) := by norm_num

/-- `(1/16, 8)` сертифицирован (граница достигается). -/
theorem hedge_eta_1_16_L8_certified : ((1/16 : ℝ) * 8 ≤ 1/2) ∧
    ∀ η : ℝ, 1/2 / 8 < η → ¬ (η * 8 ≤ 1/2) := by
  refine ⟨by norm_num, fun η hη => ?_⟩
  have h8 : (1/16 : ℝ) * 8 = 1/2 := by norm_num
  have hη' : (1/16 : ℝ) < η := by
    rw [show (1/16 : ℝ) = 1/2/8 by norm_num]; exact hη
  intro hcontra
  linarith

end Hagi.Probability
