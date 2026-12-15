import Mathlib.Tactic
import Hagi.Probability.FannesPinsker

/-!
# PmiPinskerLower — построчная Pinsker-нижняя граница для низкорангового скипа PMI

Аудит §4.5: для `SVD_r(PMI)` глобальная оценка через спектральный хвост тривиальна.
Содержательная граница — построчная: `KL(p‖q) = Σ_x p(x)·KL(p(·|x)‖q(·|x))` (chain rule,
равные маргиналы по `x`), и по Pinsker на каждой строке `KL_row ≥ 2·TV_x²`
(`pinsker_sqrt_kl`: `(1/2)‖p−q‖₁ ≤ √KL`; неотрицательность KL — из
`one_minus_bc_le_half_kl` + `bhattacharyya_cauchy`). Итог:
`kl_ge_weighted_row_tv`: `KL(p‖q) ≥ (1/2)·Σ_x p(x)·TV_x²` —
**взвешенная построчная TV-невязка**, а не σ_{r+1}/√(mn).
-/

namespace Hagi.Probability.PmiPinskerLower

open Finset

variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

/-- KL между совместными распределениями (нат). -/
noncomputable def klJoint (p q : X × Y → ℝ) : ℝ := ∑ z, p z * Real.log (p z / q z)

/-- Строчная условная вероятность. -/
noncomputable def condRow (p : X × Y → ℝ) (x : X) : Y → ℝ :=
  fun y => p (x, y) / ∑ y', p (x, y')

/-- Построчная TV-невязка: `(1/2)‖p(·|x) − q(·|x)‖₁`. -/
noncomputable def rowTV (p q : X × Y → ℝ) (x : X) : ℝ :=
  (1 / 2) * ∑ y, |condRow p x y - condRow q x y|

/-- **Разложение KL по строкам** (chain rule) при равных маргиналах по `x`. -/
theorem kl_row_decomp (p q : X × Y → ℝ)
    (hp : ∀ z, 0 < p z) (hq : ∀ z, 0 < q z)
    (_hp1 : ∑ z, p z = 1) (_hq1 : ∑ z, q z = 1)
    (hmarg : ∀ x, ∑ y, p (x, y) = ∑ y, q (x, y)) :
    klJoint p q = ∑ x, (∑ y, p (x, y)) *
      (∑ y, condRow p x y * Real.log (condRow p x y / condRow q x y)) := by
  have hp0 : ∀ x, (0:ℝ) < ∑ y, p (x, y) := fun x =>
    sum_pos (fun y _ => hp (x, y)) univ_nonempty
  have hq0 : ∀ x, (0:ℝ) < ∑ y, q (x, y) := fun x =>
    sum_pos (fun y _ => hq (x, y)) univ_nonempty
  -- log(p(x,y)/q(x,y)) = log(p(x)/q(x)) + log(p(y|x)/q(y|x))
  have hlog : ∀ x y, Real.log (p (x, y) / q (x, y))
      = Real.log ((∑ y', p (x, y')) / (∑ y', q (x, y')))
        + Real.log ((p (x, y) / (∑ y', p (x, y'))) / (q (x, y) / (∑ y', q (x, y')))) := by
    intro x y
    have harg : p (x, y) / q (x, y)
        = ((∑ y', p (x, y')) / (∑ y', q (x, y')))
          * ((p (x, y) / (∑ y', p (x, y'))) / (q (x, y) / (∑ y', q (x, y')))) := by
      field_simp [ne_of_gt (hp0 x), ne_of_gt (hq0 x), ne_of_gt (hp (x, y)), ne_of_gt (hq (x, y))]
    rw [harg, Real.log_mul (div_pos (hp0 x) (hq0 x)).ne' (div_pos (div_pos (hp (x, y)) (hp0 x)) (div_pos (hq (x, y)) (hq0 x))).ne']

  unfold klJoint
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  -- разбиваем log(p/q) = log(Σp/Σq) + log(cond/cond')
  have hsplit : ∀ y, p (x, y) * Real.log (p (x, y) / q (x, y))
      = p (x, y) * Real.log ((∑ y', p (x, y')) / (∑ y', q (x, y')))
        + p (x, y) * Real.log (condRow p x y / condRow q x y) := by
    intro y
    rw [hlog x y, mul_add]
    rfl
  rw [Finset.sum_congr rfl fun y _ => hsplit y, Finset.sum_add_distrib]
  -- маргинальный член: log(Σp/Σq) = 0 при равных маргиналах
  have hm : (∑ y', p (x, y')) / (∑ y', q (x, y')) = 1 := by
    rw [hmarg x, div_self (ne_of_gt (hq0 x))]
  simp only [hm, Real.log_one, mul_zero, Finset.sum_const_zero, zero_add]
  -- осталось: Σ p·log(cond/cond') = (Σp)·Σ cond·log(cond/cond')
  rw [Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  unfold condRow
  rw [Real.log_div (div_pos (hp (x, y)) (hp0 x)).ne' (div_pos (hq (x, y)) (hq0 x)).ne']
  field_simp [ne_of_gt (hp0 x), ne_of_gt (hq0 x), ne_of_gt (hp (x, y)), ne_of_gt (hq (x, y))]

/-- **Построчная нижняя граница**: `KL(p‖q) ≥ (1/2)·Σ_x p(x)·TV_x²`. -/
theorem kl_ge_weighted_row_tv (p q : X × Y → ℝ)
    (hp : ∀ z, 0 < p z) (hq : ∀ z, 0 < q z)
    (hp1 : ∑ z, p z = 1) (hq1 : ∑ z, q z = 1)
    (hmarg : ∀ x, ∑ y, p (x, y) = ∑ y, q (x, y)) :
    (1 / 2) * ∑ x, (∑ y, p (x, y)) * (rowTV p q x) ^ 2 ≤ klJoint p q := by
  rw [kl_row_decomp p q hp hq hp1 hq1 hmarg]
  unfold rowTV
  -- (1/2)·Σ w_x TV² ≤ Σ w_x·(TV²) = Σ (w_x/2)·TV²; докажем почленно
  have hstep : ∀ x, (1 / 2) * (∑ y, p (x, y)) * ((1 / 2) * ∑ y, |condRow p x y - condRow q x y|) ^ 2
      ≤ (∑ y, p (x, y)) *
        ∑ y, condRow p x y * Real.log (condRow p x y / condRow q x y) := by
    intro x
    have hp0 : (0:ℝ) < ∑ y, p (x, y) := sum_pos (fun y _ => hp (x, y)) univ_nonempty
    have hq0 : (0:ℝ) < ∑ y, q (x, y) := sum_pos (fun y _ => hq (x, y)) univ_nonempty
    have hc1 : ∑ y, condRow p x y = 1 := by
      unfold condRow; rw [← sum_div]; exact div_self (ne_of_gt hp0)
    have hc2 : ∑ y, condRow q x y = 1 := by
      unfold condRow; rw [← sum_div]; exact div_self (ne_of_gt hq0)
    have hp' : ∀ y, 0 < condRow p x y := fun y => div_pos (hp (x, y)) hp0
    have hq' : ∀ y, 0 < condRow q x y := fun y => div_pos (hq (x, y)) hq0
    have hpin := pinsker_sqrt_kl (condRow p x) (condRow q x) hp' hc1 hq' hc2
    have hbc := bhattacharyya_cauchy (condRow p x) (condRow q x)
      (fun y => (hp' y).le) (fun y => (hq' y).le) hc1 hc2
    have hkl : 1 - ∑ y, Real.sqrt (condRow p x y) * Real.sqrt (condRow q x y)
        ≤ (1 / 2) * ∑ y, condRow p x y * Real.log (condRow p x y / condRow q x y) :=
      one_minus_bc_le_half_kl (condRow p x) (condRow q x) hp' hc1 hq' hc2
    have hKL0 : 0 ≤ ∑ y, condRow p x y * Real.log (condRow p x y / condRow q x y) := by
      nlinarith
    have hTV0 : 0 ≤ (1 / 2) * ∑ y, |condRow p x y - condRow q x y| := by positivity
    have hsq : ((1 / 2) * ∑ y, |condRow p x y - condRow q x y|) ^ 2
        ≤ ∑ y, condRow p x y * Real.log (condRow p x y / condRow q x y) := by
      nlinarith [Real.sq_sqrt hKL0]
    nlinarith [sq_nonneg (1 / 2 : ℝ)]
  rw [Finset.mul_sum]
  exact sum_le_sum fun x _ => by
    have h1 := hstep x
    nlinarith


set_option maxHeartbeats 1000000 in
/-- **Тяжёлые ряды хорошо приближены:** если `p(x) ≥ w > 0`, то `TV_x ≤ √(2·KL/w)`. -/
theorem heavy_row_tv_le (p q : X × Y → ℝ)
    (hp : ∀ z, 0 < p z) (hq : ∀ z, 0 < q z)
    (hp1 : ∑ z, p z = 1) (hq1 : ∑ z, q z = 1)
    (hmarg : ∀ x, ∑ y, p (x, y) = ∑ y, q (x, y))
    (x : X) (w : ℝ) (hw0 : 0 < w) (hw : w ≤ ∑ y, p (x, y)) (hK : klJoint p q ≤ K) :
    rowTV p q x ≤ Real.sqrt (2 * K / w) := by
  have hpin := kl_ge_weighted_row_tv p q hp hq hp1 hq1 hmarg
  rw [Finset.mul_sum] at hpin
  have htv0 : 0 ≤ rowTV p q x :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun y _ => abs_nonneg _)
  have h : (1 / 2) * ((∑ y, p (x, y)) * (rowTV p q x) ^ 2)
      ≤ ∑ x', (1 / 2) * ((∑ y, p (x', y)) * (rowTV p q x') ^ 2) :=
    Finset.single_le_sum (fun x' _ => mul_nonneg (by norm_num)
      (mul_nonneg (Finset.sum_nonneg fun y _ => (hp (x', y)).le) (sq_nonneg _)))
      (Finset.mem_univ x)
  have hterm : (1 / 2) * ((∑ y, p (x, y)) * (rowTV p q x) ^ 2) ≤ K := le_trans (h.trans hpin) hK
  have h3 : (rowTV p q x) ^ 2 ≤ 2 * K / w := by
    rw [le_div_iff₀ hw0]
    nlinarith
  calc rowTV p q x ≤ Real.sqrt ((rowTV p q x) ^ 2) := le_of_eq (Real.sqrt_sq htv0).symm
    _ ≤ Real.sqrt (2 * K / w) := Real.sqrt_le_sqrt h3

/-- **Масса «плохих» рядов мала:** если `TV_x ≥ τ > 0` для всех `x ∈ S`, то `p(S) ≤ 2K/τ²`. -/
theorem bad_rows_mass_le (p q : X × Y → ℝ)
    (hp : ∀ z, 0 < p z) (hq : ∀ z, 0 < q z)
    (hp1 : ∑ z, p z = 1) (hq1 : ∑ z, q z = 1)
    (hmarg : ∀ x, ∑ y, p (x, y) = ∑ y, q (x, y))
    (S : Finset X) (tau : ℝ) (htau : 0 < tau)
    (hbad : ∀ x ∈ S, tau ≤ rowTV p q x) (hK : klJoint p q ≤ K) :
    ∑ x ∈ S, ∑ y, p (x, y) ≤ 2 * K / tau ^ 2 := by
  classical
  have hpin := kl_ge_weighted_row_tv p q hp hq hp1 hq1 hmarg
  have hsub : ∑ x ∈ S, (∑ y, p (x, y)) * (rowTV p q x) ^ 2
      ≤ ∑ x, (∑ y, p (x, y)) * (rowTV p q x) ^ 2 := by
    have hsd := Finset.sum_sdiff (Finset.subset_univ S)
      (f := fun x => (∑ y, p (x, y)) * (rowTV p q x) ^ 2)
    have hnn : 0 ≤ ∑ x ∈ univ \ S, (∑ y, p (x, y)) * (rowTV p q x) ^ 2 :=
      Finset.sum_nonneg fun x _ =>
        mul_nonneg (Finset.sum_nonneg fun y _ => (hp (x, y)).le) (sq_nonneg _)
    linarith
  have hsum : (1 / 2) * ((∑ x ∈ S, ∑ y, p (x, y)) * tau ^ 2) ≤ K := by
    calc (1 / 2) * ((∑ x ∈ S, ∑ y, p (x, y)) * tau ^ 2)
        = (1 / 2) * ∑ x ∈ S, (∑ y, p (x, y)) * tau ^ 2 := by
          rw [Finset.sum_mul]
      _ ≤ (1 / 2) * ∑ x ∈ S, (∑ y, p (x, y)) * (rowTV p q x) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx => ?_) (by norm_num)
        have htvx : 0 ≤ rowTV p q x :=
          mul_nonneg (by norm_num) (Finset.sum_nonneg fun y _ => abs_nonneg _)
        exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ htau.le htvx).2 (hbad x hx))
          (Finset.sum_nonneg fun y _ => (hp (x, y)).le)
      _ ≤ (1 / 2) * ∑ x, (∑ y, p (x, y)) * (rowTV p q x) ^ 2 :=
        mul_le_mul_of_nonneg_left hsub (by norm_num)
      _ ≤ klJoint p q := hpin
      _ ≤ K := hK
  exact (le_div_iff₀ (sq_pos_of_pos htau)).2 (by nlinarith)

end Hagi.Probability.PmiPinskerLower
