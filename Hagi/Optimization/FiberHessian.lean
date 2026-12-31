/-
  `Hagi/Optimization/FiberHessian.lean` — сертификация P0-фикса волоконного Ньютона.

  Код (`HAGI_v2/hagi/models/optimal_lm.py::_fiber_joint_newton`) считал гессиан
  CE по масштабам компонент как `diag(S) − S Sᵀ` где `S = Σ_t p_t` (внешнее
  произведение **сумм** по позициям). Корректный гессиан — **сумма** попозиционных
  ковариационных форм `Σ_t (diag(p_t) − p_t p_tᵀ)`.

  Здесь: (1) попозиционная форма неотрицательна (`fisher_quad_nonneg` — взвешенная
  дисперсия, Коши–Буняковская), (2) **тождество** `корректный = баговый + кросс-члены`
  (`corrForm_eq_bugForm_add`), (3) корректный PSD (`corrForm_nonneg`), (4) «баговый»
  НЕ PSD — контрпример `bugForm_neg_witness` (`−36/25`), и (5) размер бага при
  одинаковых строках — завышение в `T = card τ` раз (`bugForm_identical_rows`).
-/
import Mathlib.Tactic
import Hagi.Core.Attention

open scoped BigOperators

namespace Hagi.Optimization.FiberHessian

variable {n τ : Type*} [Fintype n] [Fintype τ]

/-- **Попозиционная фишерова форма неотрицательна**: при `Σ_i p_i = 1` и `p ≥ 0`
    `Σ_i p_i u_i² − (Σ_i p_i u_i)² ≥ 0` (взвешенная дисперсия; Коши–Буняковская
    `Hagi.Core.weighted_cs`). Это кирпич PSD-ности корректного гессиана. -/
theorem fisher_quad_nonneg (p u : n → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    0 ≤ (∑ i, p i * (u i) ^ 2) - (∑ i, p i * u i) ^ 2 := by
  have h := Hagi.Core.weighted_cs p u hp
  rw [hp1, one_mul] at h
  linarith

/-- Корректный гессиан CE по масштабам компонент: **сумма** попозиционных
    ковариационных форм `Σ_t (Σ_i p_t i u_i² − (Σ_i p_t i u_i)²)`. -/
noncomputable def corrForm (p : τ → n → ℝ) (u : n → ℝ) : ℝ :=
  ∑ t, ((∑ i, p t i * (u i) ^ 2) - (∑ i, p t i * u i) ^ 2)

/-- «Баговый» гессиан `ger(Ez,Ez)`: внешнее произведение **сумм** по позициям
    (`S_i = Σ_t p_t i`), а не сумма внешних произведений. -/
noncomputable def bugForm (p : τ → n → ℝ) (u : n → ℝ) : ℝ :=
  (∑ i, (∑ t, p t i) * (u i) ^ 2) - (∑ i, (∑ t, p t i) * u i) ^ 2

/-- Кросс-члены по позициям: `(Σ_t c_t)² − Σ_t c_t²`, где `c_t = Σ_i p_t i u_i`. -/
noncomputable def crossForm (p : τ → n → ℝ) (u : n → ℝ) : ℝ :=
  (∑ t, (∑ i, p t i * u i)) ^ 2 - ∑ t, (∑ i, p t i * u i) ^ 2

/-- **Тождество P0**: корректный гессиан = баговый + кросс-члены по позициям. -/
theorem corrForm_eq_bugForm_add (p : τ → n → ℝ) (u : n → ℝ) :
    corrForm p u = bugForm p u + crossForm p u := by
  have hA : corrForm p u
      = (∑ t, ∑ i, p t i * (u i) ^ 2) - ∑ t, (∑ i, p t i * u i) ^ 2 := by
    simp only [corrForm]
    rw [Finset.sum_sub_distrib]
  have hB : bugForm p u
      = (∑ t, ∑ i, p t i * (u i) ^ 2) - (∑ t, (∑ i, p t i * u i)) ^ 2 := by
    have hSi : ∀ i, (∑ t, p t i) * (u i) ^ 2 = ∑ t, p t i * (u i) ^ 2 := by
      intro i; rw [Finset.sum_mul]
    have hSi2 : ∀ i, (∑ t, p t i) * u i = ∑ t, p t i * u i := by
      intro i; rw [Finset.sum_mul]
    simp only [bugForm, hSi, hSi2]
    rw [Finset.sum_comm (f := fun t i => p t i * (u i) ^ 2),
      Finset.sum_comm (f := fun t i => p t i * u i)]
  have hC : crossForm p u
      = (∑ t, (∑ i, p t i * u i)) ^ 2 - ∑ t, (∑ i, p t i * u i) ^ 2 := rfl
  rw [hA, hB, hC]
  ring

/-- **Корректный гессиан PSD**: сумма попозиционных форм неотрицательна. -/
theorem corrForm_nonneg (p : τ → n → ℝ) (u : n → ℝ)
    (hp : ∀ t i, 0 ≤ p t i) (hp1 : ∀ t, ∑ i, p t i = 1) :
    0 ≤ corrForm p u := by
  refine Finset.sum_nonneg fun t _ => ?_
  exact fisher_quad_nonneg (p t) u (hp t) (hp1 t)

/-- **«Баговый» гессиан не PSD** — контрпример: две одинаковые строки `p = (9/10, 1/10)`,
    `u = e_0`. `bugForm = 1.8 − 3.24 = −1.44 < 0`. -/
theorem bugForm_neg_witness :
    bugForm (fun (_ : Fin 2) (i : Fin 2) => if i = 0 then (9 / 10 : ℝ) else 1 / 10)
      (fun (i : Fin 2) => if i = 0 then 1 else 0) = -36 / 25 := by
  simp only [bugForm, Fin.sum_univ_two]
  norm_num

/-- **Размер бага при одинаковых строках**: если все строки равны `p`, то баговое
    вычитаемое `(Σ_i S_i u_i)²` завышено **в `T = card τ` раз** против корректного:
    `bugForm = T·Σ p u² − T²·(Σ p u)²`. -/
theorem bugForm_identical_rows (p : n → ℝ) (u : n → ℝ) :
    bugForm (fun (_ : τ) (i : n) => p i) u
      = (Fintype.card τ : ℝ) * (∑ i, p i * (u i) ^ 2)
        - (Fintype.card τ : ℝ) ^ 2 * (∑ i, p i * u i) ^ 2 := by
  have hS : ∀ i, (∑ t : τ, p i) = (Fintype.card τ : ℝ) * p i := by
    intro i; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 : (∑ i, (∑ t : τ, p i) * (u i) ^ 2)
      = (Fintype.card τ : ℝ) * ∑ i, p i * (u i) ^ 2 := by
    simp only [hS, mul_assoc, ← Finset.mul_sum]
  have h2 : (∑ i, (∑ t : τ, p i) * u i) = (Fintype.card τ : ℝ) * ∑ i, p i * u i := by
    simp only [hS]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [bugForm, h1, h2]; ring

end Hagi.Optimization.FiberHessian
