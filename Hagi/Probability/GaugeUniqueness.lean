/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Probability.FisherRowScore

/-!
# GaugeUniqueness — единственность оптимума калибра Коши–Шварца

Синтез V12/V13 (B.5, II.4): калибровочная диагональ `D` перед поворотом
Адамара минимизирует `J(D) = (Σ x_j/d_j²)(Σ w_j d_j²)`; в `FisherRowScore`
доказаны нижняя граница и существование оптимума `d_j² = √(x_j/w_j)`.
Здесь — условия равенства.

* `gauge_gap_decomp` — тождество Лагранжа:
  `J(D) − (Σ √(x_j w_j))² = ½ ΣᵢΣⱼ (u_ij − u_ji)²`,
  `u_ij = √(xᵢwⱼ)·dⱼ/dᵢ`; зазор есть сумма неотрицательных членов;
* `gauge_opt_unique` — если `J(D) = (Σ √(x_j w_j))²`, то
  `d_j² = c·√(x_j/w_j)` для всех `j` с общим множителем
  `c = d_k²·√(w_k/x_k)`: оптимум единственен с точностью до масштаба
  (масштаб `D → tD` компенсируется `D⁻¹` и логит-инвариантностью).

Тем самым `gauge_opt_exists` усиливается до characterize: калибр Коши–Шварца
не просто «один из оптимальных», а единственный (по направлению).
-/

set_option relaxedAutoImplicit false

open scoped BigOperators
open Finset

namespace Hagi.Probability.FisherRowScore

/-- Квадрат слагаемого Лагранжа: `(√(xᵢwⱼ)·dⱼ/dᵢ)² = xᵢwⱼdⱼ²/dᵢ²`. -/
theorem gauge_term_sq {xi wj di dj : ℝ} (hxi : 0 < xi) (hwj : 0 < wj) (_hdi : 0 < di) (_hdj : 0 < dj) :
    (Real.sqrt (xi * wj) * dj / di) ^ 2 = xi * wj * dj ^ 2 / di ^ 2 := by
  have e : Real.sqrt (xi * wj) * dj / di = Real.sqrt (xi * wj) * (dj / di) := by ring
  rw [e, mul_pow, div_pow, Real.sq_sqrt (mul_nonneg hxi.le hwj.le)]
  ring
/-- Произведение встречных слагаемых: `u_ij·u_ji = √(xᵢwᵢ)·√(xⱼwⱼ)`. -/
theorem gauge_term_mul {xi wi xj wj di dj : ℝ} (hxi : 0 < xi) (hwi : 0 < wi) (_hxj : 0 < xj)
    (hwj : 0 < wj) (hdi : 0 < di) (hdj : 0 < dj) :
    (Real.sqrt (xi * wj) * dj / di) * (Real.sqrt (xj * wi) * di / dj)
      = Real.sqrt (xi * wi) * Real.sqrt (xj * wj) := by
  have h1 : Real.sqrt (xi * wj) * Real.sqrt (xj * wi) = Real.sqrt (xi * wi) * Real.sqrt (xj * wj) := by
    rw [← Real.sqrt_mul (mul_nonneg hxi.le hwj.le), ← Real.sqrt_mul (mul_nonneg hxi.le hwi.le)]
    congr 1
    ring
  have e1 : Real.sqrt (xi * wj) * dj / di = (Real.sqrt (xi * wj)) * (dj / di) := by ring
  have e2 : Real.sqrt (xj * wi) * di / dj = (Real.sqrt (xj * wi)) * (di / dj) := by ring
  rw [e1, e2]
  have hdj : dj ≠ 0 := ne_of_gt hdj
  have hdi : di ≠ 0 := ne_of_gt hdi
  field_simp [hdj, hdi]
  rw [h1]
  ring
/-- **Разложение зазора калибра (тождество Лагранжа):**
`A·B − S² = ½ ΣᵢΣⱼ (u_ij − u_ji)²`, где `A = Σ xᵢ/dᵢ²`, `B = Σ wᵢdᵢ²`,
`S = Σ √(xᵢwᵢ)`, `u_ij = √(xᵢwⱼ)·dⱼ/dᵢ`. -/
theorem gauge_gap_decomp {n : Type*} [Fintype n] (x w d : n → ℝ)
    (hx : ∀ j, 0 < x j) (hw : ∀ j, 0 < w j) (hd : ∀ j, 0 < d j) :
    (∑ i, x i / d i ^ 2) * (∑ i, w i * d i ^ 2) - (∑ i, Real.sqrt (x i * w i)) ^ 2
      = ∑ i, ∑ j, ((Real.sqrt (x i * w j) * d j / d i
          - Real.sqrt (x j * w i) * d i / d j) ^ 2) / 2 := by
  have hu : ∀ i j : n, (Real.sqrt (x i * w j) * d j / d i) ^ 2 = x i * w j * d j ^ 2 / d i ^ 2 :=
    fun i j => gauge_term_sq (hx i) (hw j) (hd i) (hd j)
  have hum : ∀ i j : n, (Real.sqrt (x i * w j) * d j / d i) * (Real.sqrt (x j * w i) * d i / d j)
      = Real.sqrt (x i * w i) * Real.sqrt (x j * w j) :=
    fun i j => gauge_term_mul (hx i) (hw i) (hx j) (hw j) (hd i) (hd j)
  have hpair : ∀ i j : n, ((Real.sqrt (x i * w j) * d j / d i
        - Real.sqrt (x j * w i) * d i / d j) ^ 2) / 2
      = (x i * w j * d j ^ 2 / d i ^ 2 + x j * w i * d i ^ 2 / d j ^ 2) / 2
        - Real.sqrt (x i * w i) * Real.sqrt (x j * w j) := by
    intro i j
    rw [sub_sq, mul_assoc, hum i j, hu i j, hu j i]
    ring
  have eA : ∀ i j : n, x i * w j * d j ^ 2 / d i ^ 2 = (x i / d i ^ 2) * (w j * d j ^ 2) := by
    intro i j; field_simp
  have eB : ∀ i j : n, x j * w i * d i ^ 2 / d j ^ 2 = (w i * d i ^ 2) * (x j / d j ^ 2) := by
    intro i j; field_simp
  have e1 : (∑ i, ∑ j, (x i / d i ^ 2) * (w j * d j ^ 2))
      = (∑ i, x i / d i ^ 2) * (∑ i, w i * d i ^ 2) := (Finset.sum_mul_sum univ univ _ _).symm
  have e1' : (∑ i, ∑ j, (w i * d i ^ 2) * (x j / d j ^ 2))
      = (∑ i, x i / d i ^ 2) * (∑ i, w i * d i ^ 2) := by
    rw [Finset.sum_comm]
    calc (∑ i, ∑ j, (w j * d j ^ 2) * (x i / d i ^ 2))
        = ∑ i, ∑ j, (x i / d i ^ 2) * (w j * d j ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = _ := e1
  have e2 : (∑ i, ∑ j, Real.sqrt (x i * w i) * Real.sqrt (x j * w j))
      = (∑ i, Real.sqrt (x i * w i)) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  have e1' : (∑ i, ∑ j, (x j / d j ^ 2) * (w i * d i ^ 2))
      = (∑ i, x i / d i ^ 2) * (∑ i, w i * d i ^ 2) := by
    rw [Finset.sum_comm]
    exact (Finset.sum_mul_sum univ univ _ _).symm
  simp only [hpair, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
    add_div, eA, eB, e1, e2]
  rw [e1']
  ring
/-- **Единственность оптимума калибра с точностью до масштаба:** если `J(d) = (Σ√(xᵢwᵢ))²`,
то `d_j² = c·√(x_j/w_j)` для общего множителя `c = d_k²·√(w_k/x_k)`. -/
theorem gauge_opt_unique {n : Type*} [Fintype n] (x w d : n → ℝ)
    (hx : ∀ j, 0 < x j) (hw : ∀ j, 0 < w j) (hd : ∀ j, 0 < d j)
    (hJ : (∑ i, x i / d i ^ 2) * (∑ i, w i * d i ^ 2) = (∑ i, Real.sqrt (x i * w i)) ^ 2)
    (k j : n) :
    d j ^ 2 = (d k ^ 2 * Real.sqrt (w k) / Real.sqrt (x k)) * Real.sqrt (x j) / Real.sqrt (w j) := by
  have hdecomp := gauge_gap_decomp x w d hx hw hd
  rw [hJ, sub_self] at hdecomp
  have hnonneg : ∀ i l : n, 0 ≤ ((Real.sqrt (x i * w l) * d l / d i
      - Real.sqrt (x l * w i) * d i / d l) ^ 2) / 2 := fun i l => by positivity
  have hterm0 : ∀ i l : n, ((Real.sqrt (x i * w l) * d l / d i
      - Real.sqrt (x l * w i) * d i / d l) ^ 2) / 2 = 0 := by
    intro i l
    have hout : ∑ i, ∑ l, ((Real.sqrt (x i * w l) * d l / d i
        - Real.sqrt (x l * w i) * d i / d l) ^ 2) / 2 = 0 := hdecomp.symm
    have hnonneg' : ∀ i : n, 0 ≤ ∑ l, ((Real.sqrt (x i * w l) * d l / d i
        - Real.sqrt (x l * w i) * d i / d l) ^ 2) / 2 := fun i =>
      Finset.sum_nonneg (fun l _ => hnonneg i l)
    have hin := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun i _ => hnonneg' i)).mp hout i (Finset.mem_univ i)
    have hinn : ∀ l : n, 0 ≤ ((Real.sqrt (x i * w l) * d l / d i
        - Real.sqrt (x l * w i) * d i / d l) ^ 2) / 2 := fun l => hnonneg i l
    exact (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun l _ => hinn l)).mp hin l (Finset.mem_univ l)
  have hkl := hterm0 k j
  have hsq : (Real.sqrt (x k * w j) * d j / d k
      - Real.sqrt (x j * w k) * d k / d j) ^ 2 = 0 := by linarith [hkl]
  have hdiff : Real.sqrt (x k * w j) * d j / d k = Real.sqrt (x j * w k) * d k / d j :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hdk : d k ≠ 0 := ne_of_gt (hd k)
  have hdj : d j ≠ 0 := ne_of_gt (hd j)
  have hsk : Real.sqrt (x k) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hx k))
  have hsj : Real.sqrt (x j) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hx j))
  have hwk : Real.sqrt (w k) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hw k))
  have hwj : Real.sqrt (w j) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hw j))
  have e1 : Real.sqrt (x k * w j) = Real.sqrt (x k) * Real.sqrt (w j) :=
    Real.sqrt_mul (hx k).le (w j)
  have e2 : Real.sqrt (x j * w k) = Real.sqrt (x j) * Real.sqrt (w k) :=
    Real.sqrt_mul (hx j).le (w k)
  rw [e1, e2] at hdiff
  field_simp [hdk, hdj, hsk, hsj, hwk, hwj] at hdiff ⊢
  nlinarith [sq_nonneg (Real.sqrt (w j)), sq_nonneg (Real.sqrt (x k)),
    sq_nonneg (Real.sqrt (w k)), sq_nonneg (Real.sqrt (x j)),
    Real.sq_sqrt (hx k).le, Real.sq_sqrt (hx j).le, Real.sq_sqrt (hw k).le, Real.sq_sqrt (hw j).le]

end Hagi.Probability.FisherRowScore
