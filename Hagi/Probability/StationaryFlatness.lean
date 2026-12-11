/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Tactic


set_option linter.style.header false

/-!
# StationaryFlatness: субквадратичные хвосты ограничивают момент плоскости

Последний модуль термодинамического слоя. Источник arXiv:2607.16384:
для SGD с постоянным шагом СТАЦИОНАРНАЯ МЕРА имеет субквадратичные
хвосты около плоских минимумов — измеримая замена предания
«плоские минимумы обобщают». Этот модуль доказывает конечное ядро этого
утверждения: натурозначный функционал плоскости с оценкой степенного
хвоста имеет конечное среднее, управляемое константой хвоста.

**Результаты.**

* `tail_sum_identity` — ТОЖДЕСТВО СУММЫ ХВОСТОВ: для
  натурнозначного функционала `X ≤ M` на конечном вероятностном
  пространстве `E[X] = Σ_{k=1}^{M} P[X ≥ k]` (математическое ожидание как
  сумма вероятностей хвоста — дискретное разложение
  слоёного пирога).

* `sum_pow2_inv_le` — оценка хвостового ряда при p = 2:
  `Σ_{k=1}^{N} k^(−2) ≤ 2 − 1/N`, путём телескопического
  сравнения `k^(−2) ≤ (k−1)^(−1) − k^(−1)`
  для `k ≥ 2`.

* `flatness_moment_bound` — ЯДРО СТАЦИОНАРНОЙ ПЛОСКОСТИ:
  если хвост функционала плоскости подчиняется `P[X ≥ k] ≤ C/k²`
  (субквадратичное прочтение 2607.16384), то
  `E[X] ≤ 2C` — средняя плоскость управляется константой хвоста и
  не зависит от горизонта.
  превращается в: момент плоскости стационарной меры конечен
  и измерим по хвосту.

**Честная граница.** Здесь ни одно утверждение не связывает оценку с
ОБОБЩЕНИЕМ (эта связь — территория PAC-Bayes); происхождение
гипотезы хвоста из SGD с постоянным шагом —
интерпретация времени выполнения;
теоремой является только исчисление «от хвоста к моменту».
-/

namespace Hagi.Probability

open Finset

variable {Ω : Type} [Fintype Ω]

/-- Математическое ожидание натурнозначного функционала относительно
вектора вероятностей `q`. -/
noncomputable def expectNat (q : Ω → ℝ) (X : Ω → ℕ) : ℝ :=
  ∑ ω, q ω * (X ω)

/-- Вероятность хвоста `P[X ≥ k]` относительно `q`. -/
noncomputable def probGe (q : Ω → ℝ) (X : Ω → ℕ) (k : ℕ) : ℝ :=
  ∑ ω ∈ Finset.univ.filter (fun ω => k ≤ X ω), q ω

/-- **Тождество суммы хвостов** (дискретный слоёный пирог): для
натурнозначного функционала, ограниченного величиной `M`, математическое
ожидание равно сумме вероятностей его хвостов. -/
theorem tail_sum_identity (q : Ω → ℝ) (X : Ω → ℕ) (M : ℕ)
    (hX : ∀ ω, X ω ≤ M) :
    expectNat q X = ∑ k ∈ Finset.range M, probGe q X (k + 1) := by
  classical
  unfold expectNat probGe
  have key : ∀ ω : Ω, ∑ k ∈ Finset.range M,
      (if k + 1 ≤ X ω then q ω else 0) = q ω * (X ω) := by
    intro ω
    have hM : X ω ≤ M := hX ω
    rw [← Finset.sum_filter]
    have hcard : (Finset.range M).filter (fun k => k + 1 ≤ X ω)
        = Finset.range (X ω) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hcard, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_comm _ _
  calc ∑ ω, q ω * (X ω)
      = ∑ ω, ∑ k ∈ Finset.range M, (if k + 1 ≤ X ω then q ω else 0) :=
        Finset.sum_congr rfl fun ω _ => (key ω).symm
    _ = ∑ k ∈ Finset.range M, ∑ ω : Ω, (if k + 1 ≤ X ω then q ω else 0) :=
        Finset.sum_comm
    _ = ∑ k ∈ Finset.range M,
          ∑ ω ∈ Finset.univ.filter (fun ω => k + 1 ≤ X ω), q ω := by
        exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_filter]

/-- Телескопическое сравнение: для `k ≥ 2`
`k^(−2) ≤ (k−1)^(−1) − k^(−1)`. -/
theorem inv_sq_le_sub_inv {k : ℕ} (hk : 2 ≤ k) :
    ((k : ℕ) : ℝ) ⁻¹ ^ 2 ≤ (((k : ℕ) : ℝ) - 1)⁻¹ - (((k : ℕ) : ℝ))⁻¹ := by
  have h1 : (0:ℝ) < ((k : ℕ) : ℝ) := by positivity
  have h2 : (0:ℝ) < (((k : ℕ) : ℝ)) - 1 := by
    have hle : (2:ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast hk
    linarith
  have hsub : (((k : ℕ) : ℝ) - 1)⁻¹ - (((k : ℕ) : ℝ))⁻¹
      = 1 / ((((k : ℕ) : ℝ) - 1) * ((k : ℕ) : ℝ)) := by
    rw [inv_sub_inv (by linarith) (by linarith), div_eq_inv_mul, inv_mul_eq_div]
    field_simp
    ring
  rw [hsub, inv_pow]
  field_simp
  nlinarith [h1, h2]

/-- **Оценка хвостового ряда при p = 2**: `Σ_{k=1}^{N} k^(−2) ≤
2 − 1/N` for `N ≥ 1` — суммированное телескопическое сравнение
(первый член `1` плюс схлопнувшийся хвост `1 − 1/N`). -/
theorem sum_pow2_inv_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ⁻¹ ^ 2
      ≤ 2 - ((N : ℕ) : ℝ)⁻¹ := by
  induction N with
  | zero => omega
  | succ N ih =>
      cases Nat.eq_zero_or_pos N with
      | inl h0 =>
          subst h0
          norm_num
      | inr hpos =>
          have hterm := inv_sq_le_sub_inv (k := N + 1) (by omega)
          have hprev : ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ⁻¹ ^ 2
              ≤ 2 - ((N : ℕ) : ℝ)⁻¹ := ih hpos
          rw [Finset.sum_range_succ]
          have hnew : (((N + 1 : ℕ) : ℝ) ⁻¹ ^ 2)
              ≤ ((N : ℕ) : ℝ)⁻¹ - ((N + 1 : ℕ) : ℝ)⁻¹ := by
            simpa using hterm
          have hposN : (0:ℝ) < ((N : ℕ) : ℝ)⁻¹ := by positivity
          have hposN1 : (0:ℝ) < ((N + 1 : ℕ) : ℝ)⁻¹ := by positivity
          linarith

/-- **Ядро стационарной плоскости**: натурнозначный функционал
плоскости `X ≤ M`, чей хвост подчиняется
`P[X ≥ k] ≤ C/k²` (субквадратичное прочтение
2607.16384), имеет `E[X] ≤ 2C` — средняя плоскость управляется
константой хвоста и не зависит от горизонта `M`.
«Плоские минимумы обобщают» превращается в: момент плоскости
конечен и измерим по хвосту. -/
theorem flatness_moment_bound (q : Ω → ℝ) (X : Ω → ℕ) (M : ℕ)
    (hX : ∀ ω, X ω ≤ M) (C : ℝ) (hC : 0 ≤ C)
    (htail : ∀ k ∈ Finset.range M,
      probGe q X (k + 1) ≤ C * (((k + 1 : ℕ) : ℝ) ⁻¹ ^ 2)) :
    expectNat q X ≤ 2 * C := by
  rw [tail_sum_identity q X M hX]
  cases Nat.eq_zero_or_pos M with
  | inl h0 =>
      subst h0
      have : ∀ ω, X ω = 0 := fun ω => Nat.le_zero.mp (hX ω)
      simp [expectNat, this]
      linarith
  | inr hpos =>
      have hsum := sum_pow2_inv_le M hpos
      have hbound : ∑ k ∈ Finset.range M, probGe q X (k + 1)
          ≤ C * ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) ⁻¹ ^ 2 := by
        calc ∑ k ∈ Finset.range M, probGe q X (k + 1)
            ≤ ∑ k ∈ Finset.range M, C * ((k + 1 : ℕ) : ℝ) ⁻¹ ^ 2 :=
              Finset.sum_le_sum fun k hk => htail k hk
          _ = C * ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) ⁻¹ ^ 2 := by
              rw [← Finset.mul_sum]
      have hfinal : C * ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) ⁻¹ ^ 2 ≤ 2 * C := by
        calc C * ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) ⁻¹ ^ 2
            ≤ C * (2 - ((M : ℕ) : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_left hsum hC
          _ ≤ 2 * C := by
              have hminv : (0:ℝ) < ((M : ℕ) : ℝ)⁻¹ := by positivity
              nlinarith
      linarith

end Hagi.Probability
