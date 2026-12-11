/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Hagi.Step.Muon


/-! # Ньютон–полярная итерация, скалярное ядро

Скалярный механизм итерации ньютоновской полярной факторизации (квадратичная сходимость по Higham
1986; двухуровневая структура Muon — точное O_t = UVᵀ против приближения NS с явной ошибкой):

  x ↦ (x + x⁻¹)/2, x_{k+1} − 1 = (x_k − 1)² / (2 x_k).

Рекурсия ошибки В ТОЧНОСТИ квадратичная — механизм, стоящий за анализом сходимости Higham; шаг
масштабирования (Byers–Xu) лишь удерживает x на монотонной ветви x ≥ 1, где |newtonStep x − 1| ≤ |x
− 1|²/2.




-/

open Real

namespace Hagi.Step

noncomputable def newtonStep (x : ℝ) : ℝ := (x + x⁻¹) / 2

theorem newton_polar_scalar_error (x : ℝ) (hx : 0 < x) :
    newtonStep x - 1 = (x - 1)^2 / (2 * x) := by
  unfold newtonStep
  field_simp
  ring

theorem newton_error_ratio (x : ℝ) (hx : 1 ≤ x) :
    abs (newtonStep x - 1) ≤ (x - 1)^2 / 2 := by
  have hx0 : 0 < x := by linarith
  rw [newton_polar_scalar_error x hx0, abs_of_nonneg (by positivity)]
  refine (div_le_div_iff₀ (by linarith : (0:ℝ) < 2 * x)
    (by norm_num : (0:ℝ) < 2)).mpr ?_
  nlinarith [sq_nonneg (x - 1)]

/-! ### Квадратичная сходимость за T шагов

Композиция скалярной рекурсии ошибки по `T` шагам Ньютона: показатель ошибки УДВАИВАЕТСЯ на каждом
шаге —

  |newtonIter x₀ T − 1| ≤ 2·((x₀ − 1)/2)^{2^T}

— формальная скорость квадратичной сходимости ньютоновской полярной итерации (Higham 1986), с
инвариантом ветви `newtonStep x ≥ 1` (AM–GM), поддерживаемым масштабированием Byers–Xu.

 -/
theorem newtonStep_ge_one (x : ℝ) (hx : 0 < x) :
    1 ≤ Hagi.Step.newtonStep x := by
  unfold Hagi.Step.newtonStep
  have hxinv : x * x⁻¹ = 1 := mul_inv_cancel₀ (by linarith : (x:ℝ) ≠ 0)
  nlinarith [sq_nonneg (x - 1)]

noncomputable def newtonIter (x₀ : ℝ) : ℕ → ℝ :=
  fun T => (Hagi.Step.newtonStep^[T]) x₀

theorem newton_polar_convergence (x₀ : ℝ) (hx₀ : 1 ≤ x₀) (T : ℕ) :
    abs (newtonIter x₀ T - 1) ≤ 2 * ((x₀ - 1)/2) ^ (2 ^ T) := by
  induction T generalizing x₀ with
  | zero =>
      unfold newtonIter
      simp only [Function.iterate_zero_apply]
      rw [abs_of_nonneg (by linarith), pow_zero, pow_one]
      field_simp
      exact le_rfl
  | succ T ih =>
      have hx0 : (0:ℝ) < x₀ := by linarith
      have hge1 : 1 ≤ Hagi.Step.newtonStep x₀ := newtonStep_ge_one x₀ hx0
      have hstep := Hagi.Step.newton_error_ratio x₀ hx₀
      -- iterate shift
      have hiter : newtonIter x₀ (T+1) = newtonIter (Hagi.Step.newtonStep x₀) T := by
        unfold newtonIter
        rw [Function.iterate_succ_apply]
      rw [hiter]
      have hnext := ih (Hagi.Step.newtonStep x₀) hge1
      -- |e| bound chain
      have hpos : (0:ℝ) ≤ newtonStep x₀ - 1 := by
        have := newtonStep_ge_one x₀ hx0
        linarith
      rw [abs_of_nonneg hpos] at hstep
      have hsq : (newtonStep x₀ - 1) / 2 ≤ ((x₀ - 1) / 2) ^ 2 := by
        rw [div_pow]
        norm_num
        rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 2) (by norm_num : (0:ℝ) < 4)]
        rw [show Hagi.Step.newtonStep x₀ - 1 = (x₀ - 1) ^ 2 / (2 * x₀) from
          Hagi.Step.newton_polar_scalar_error x₀ hx0]
        field_simp
        nlinarith [sq_nonneg (x₀ - 1), sq_nonneg (x₀ + 1)]
      -- final pow composition
      have hnn : (0:ℝ) ≤ (newtonStep x₀ - 1) / 2 := by
        have := newtonStep_ge_one x₀ hx0
        positivity
      have hmono : ((newtonStep x₀ - 1) / 2) ^ (2 ^ T)
          ≤ (((x₀ - 1) / 2) ^ 2) ^ (2 ^ T) :=
        pow_le_pow_left₀ hnn hsq (2 ^ T)
      have hcomb : 2 * ((newtonStep x₀ - 1) / 2) ^ (2 ^ T)
          ≤ 2 * ((x₀ - 1) / 2) ^ (2 ^ (T + 1)) := by
        have hexp : 2 ^ (T + 1) = 2 * 2 ^ T := by rw [pow_succ]; ring
        rw [hexp, pow_mul]
        exact mul_le_mul_of_nonneg_left hmono (by norm_num)
      calc abs (newtonIter (Hagi.Step.newtonStep x₀) T - 1)
          ≤ 2 * ((newtonStep x₀ - 1) / 2) ^ (2 ^ T) := hnext
        _ ≤ 2 * ((x₀ - 1) / 2) ^ (2 ^ (T + 1)) := hcomb

/-! ### Сходимость

Превращение скорости в настоящий предел: при `1 ≤ x₀ < 3` итерации сходятся к полярному множителю 1.

  newtonIter x₀ T ⟶ 1 (T → ∞)

Доказательство: мажоранта `2·r^{2^T}` с `r = (x₀−1)/2 < 1` зажата соотношением `r^{2^T} ≤ r^T`
(`T ≤ 2^T`, доказано индукцией) и `tendsto_pow_atTop_nhds_zero_of_lt_one`.


 -/
open Filter in
theorem newton_polar_tendsto_one (x₀ : ℝ) (hx₀ : 1 ≤ x₀)
    (hx₃ : x₀ < 3) :
    Tendsto (fun T => newtonIter x₀ T) atTop (nhds 1) := by
  have hr0 : (0:ℝ) ≤ (x₀ - 1) / 2 := by positivity
  have hr1 : (x₀ - 1) / 2 < 1 := by linarith
  have hbdd : ∀ T, |newtonIter x₀ T - 1|
      ≤ 2 * ((x₀ - 1) / 2) ^ ((2:ℕ) ^ T) :=
    fun T => newton_polar_convergence x₀ hx₀ T
  have hmono : ∀ T, ((x₀ - 1) / 2) ^ ((2:ℕ) ^ T)
      ≤ ((x₀ - 1) / 2) ^ T := by
    intro T
    have h2 : T ≤ (2:ℕ) ^ T := by
      induction T with
      | zero => norm_num
      | succ n ih =>
        have hexp : (2:ℕ)^(n+1) = (2:ℕ)^n + (2:ℕ)^n := by
          rw [pow_succ]; ring
        have hpos : 0 < (2:ℕ)^n := pow_pos (by norm_num : (1:ℕ) ≤ 2) n
        omega
    exact pow_le_pow_of_le_one hr0 (le_of_lt hr1) h2
  have hle : ∀ T, |newtonIter x₀ T - 1|
      ≤ 2 * ((x₀ - 1) / 2) ^ T := fun T =>
    (hbdd T).trans (by
      exact mul_le_mul_of_nonneg_left (hmono T) (by norm_num : (0:ℝ) ≤ 2))
  have hlim : Tendsto (fun T => 2 * ((x₀ - 1) / 2) ^ T)
      atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul 2
  -- two-sided squeeze: -g T <= e T <= g T
  have hkey : Tendsto (fun T => newtonIter x₀ T - 1)
      atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun T => -(2 * ((x₀ - 1) / 2) ^ T))
      (f := fun T => newtonIter x₀ T - 1)
      (h := fun T => 2 * ((x₀ - 1) / 2) ^ T)
      (by simpa using hlim.neg) hlim (fun T => (abs_le.mp (hle T)).1)
      (fun T => (abs_le.mp (hle T)).2)
  have hgo : Tendsto (fun T => (1:ℝ) + (newtonIter x₀ T - 1))
      atTop (nhds (1 + 0)) := hkey.const_add 1
  simpa [add_sub_cancel] using hgo

end Hagi.Step
namespace Hagi.Step

/-- **Монотонный спуск полярного Ньютона**: при x ≥ 1
newtonStep x ≤ x, при x > 1 строго. С квадратичной скоростью и
сходимостью траектория монотонно спускается к 1. -/
theorem newton_step_descent (x : ℝ) (hx : 1 ≤ x) :
    newtonStep x ≤ x := by
  have herr := newton_polar_scalar_error x (by linarith)
  have h5 : (x - 1)^2 / (2 * x) ≤ x - 1 := by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < 2 * x)]
    nlinarith
  linarith

theorem newton_step_descent_lt (x : ℝ) (hx : 1 < x) :
    newtonStep x < x := by
  have herr := newton_polar_scalar_error x (by linarith)
  have h5 : (x - 1)^2 / (2 * x) < x - 1 := by
    rw [div_lt_iff₀ (by linarith : (0:ℝ) < 2 * x)]
    nlinarith
  linarith


/-- **Скобка траектории полярного Ньютона**:
1 ≤ newtonIter x₀ T ≤ x₀ при x₀ ≥ 1 (индукция: спуск +
инвариант ≥ 1). -/
theorem newton_iter_bracket (x₀ : ℝ) (hx₀ : 1 ≤ x₀) (T : ℕ) :
    1 ≤ newtonIter x₀ T ∧ newtonIter x₀ T ≤ x₀ := by
  induction T with
  | zero =>
    unfold newtonIter
    exact ⟨hx₀, le_refl _⟩
  | succ t ih =>
    have hstep : newtonIter x₀ (t+1) = newtonStep (newtonIter x₀ t) := by
      unfold newtonIter
      exact Function.iterate_succ_apply' Hagi.Step.newtonStep t x₀
    rw [hstep]
    obtain ⟨h1, h2⟩ := ih
    refine ⟨newtonStep_ge_one _ (by linarith), ?_⟩
    exact le_trans (newton_step_descent _ h1) h2

end Hagi.Step

/-! ### Итерация Ньютона–Шульца — скалярный сертификат

Тело Muon средней скорости ортогонализируется полиномом Ньютона–Шульца; на сингулярном спектре в (0,
√3) каждое сингулярное число движется под скалярным отображением `φ(t) = t(3 − t²)/2`. Этот раздел
строго сертифицирует СКАЛЯРНУЮ лемму; матричное утверждение (нерасширение матричного отображения NS
по операторной норме ℓ∞/ℓ2) остаётся документированной гипотезой `hP : ‖P‖ ≤ 1` из `Hagi.Step.Muon`
— связь Muon/Newton-Schulz здесь только скалярная, честно.



-/

namespace Hagi.Step

section NewtonSchulzScalar

/-- Скалярное отображение Ньютона–Шульца `φ(t) = t (3 − t²) / 2`. -/
noncomputable def nsStep (t : ℝ) : ℝ := t * (3 - t ^ 2) / 2

/-- ТОЧНОЕ тождество: `1 − φ(t) = (1 − t)² (t + 2) / 2` — на этом полиномиальном тождестве держится
вся скалярная теория (через `ring`). -/
theorem one_sub_nsStep (t : ℝ) :
    1 - nsStep t = (1 - t) ^ 2 * (t + 2) / 2 := by
  unfold nsStep
  ring

/-- `φ` переводит `[0, √3]` в неотрицательные вещественные числа. -/
theorem nsStep_nonneg (t : ℝ) (ht0 : 0 ≤ t) (_ht3 : t ^ 2 ≤ 3) :
    0 ≤ nsStep t := by
  have h3 : 0 ≤ 3 - t ^ 2 := by linarith
  unfold nsStep
  positivity

/-- `φ` переводит `[0, √3]` в `[0, 1]`: дефицит — в точности `(1 − t)² (t + 2) / 2 ≥ 0`.
 -/
theorem nsStep_le_one (t : ℝ) (ht0 : 0 ≤ t) (_ht3 : t ^ 2 ≤ 3) :
    nsStep t ≤ 1 := by
  have h := one_sub_nsStep t
  have hp : 0 ≤ (1 - t) ^ 2 * (t + 2) / 2 := by
    have h2 : 0 ≤ t + 2 := by linarith
    positivity
  unfold nsStep at h ⊢
  linarith

/-- На `[0, 1]` отображение возрастает: `t ≤ φ(t) ≤ 1` (половина с возрастанием; верхняя половина —
`nsStep_le_one`). -/
theorem le_nsStep_of_le_one (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ≤ nsStep t := by
  have h : nsStep t - t = t * (1 - t ^ 2) / 2 := by
    unfold nsStep
    ring
  have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith
  have h2 : 0 ≤ t * (1 - t ^ 2) / 2 := by positivity
  linarith

/-- Квадратичное сжатие расстояния на `[0, 1]`: `1 − φ(t) ≤ (3/2) (1 − t)²` (константа точна при
`t = 1`). -/
theorem nsStep_dist_sq (t : ℝ) (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - nsStep t ≤ 3 / 2 * (1 - t) ^ 2 := by
  have h := one_sub_nsStep t
  have h2 : (t + 2) / 2 ≤ 3 / 2 := by linarith
  have hp : 0 ≤ (1 - t) ^ 2 := sq_nonneg _
  have hm := mul_le_mul_of_nonneg_right h2 hp
  linarith

/-- Скалярная траектория NS: `nsIter t₀ k = φ^(k)(t₀)`. -/
noncomputable def nsIter (t₀ : ℝ) : ℕ → ℝ := fun k => Nat.iterate nsStep k t₀

theorem nsIter_succ (t₀ : ℝ) (k : ℕ) :
    nsIter t₀ (k + 1) = nsStep (nsIter t₀ k) := by
  unfold nsIter nsStep
  exact Function.iterate_succ_apply' _ _ _

/-- Инвариантность: траектория из `[0, 1]` остаётся в `[0, 1]`. -/
theorem nsIter_mem (t₀ : ℝ) (ht0 : 0 ≤ t₀) (ht1 : t₀ ≤ 1) :
    ∀ k, 0 ≤ nsIter t₀ k ∧ nsIter t₀ k ≤ 1 := by
  intro k
  induction k with
  | zero => exact ⟨ht0, ht1⟩
  | succ k ih =>
      obtain ⟨h0, h1⟩ := ih
      rw [nsIter_succ]
      exact ⟨nsStep_nonneg _ h0 (by nlinarith), nsStep_le_one _ h0 (by nlinarith)⟩

/-- Монотонное возрастание вдоль траектории. -/
theorem nsIter_mono (t₀ : ℝ) (ht0 : 0 ≤ t₀) (ht1 : t₀ ≤ 1) :
    ∀ k, nsIter t₀ k ≤ nsIter t₀ (k + 1) := by
  intro k
  have hmem := nsIter_mem t₀ ht0 ht1 k
  obtain ⟨h0, h1⟩ := hmem
  rw [nsIter_succ]
  exact le_nsStep_of_le_one _ h0 h1

/-- Итерированное квадратичное сжатие расстояния: дефицит до 1 на каждом шаге ВОЗВОДИТСЯ В КВАДРАТ
(с точностью до точной константы 3/2) — количественное содержание скалярной сходимости
Ньютона–Шульца. -/
theorem nsIter_dist_sq (t₀ : ℝ) (ht0 : 0 ≤ t₀) (ht1 : t₀ ≤ 1) (k : ℕ) :
    1 - nsIter t₀ (k + 1) ≤ 3 / 2 * (1 - nsIter t₀ k) ^ 2 := by
  have hmem := nsIter_mem t₀ ht0 ht1 k
  obtain ⟨h0, h1⟩ := hmem
  rw [nsIter_succ]
  exact nsStep_dist_sq _ h0 h1

end NewtonSchulzScalar

end Hagi.Step

/-! # Итерация Ньютона–Шульца для матриц — сжатие на диагонали

Матричная полярная итерация Ньютона–Шульца `X ← X(3I − XᵀX)/2` Скалярный сертификат —
`Hagi.Step.nsStep`; этот модуль поднимает его до матриц на ДИАГОНАЛЬНОМ подпространстве и доказывает
ортогональную эквивариантность итерации:

  * `nsMatrixStep_diagonal` — на диагональном входе итерация диагональна с элементами, равными
  скалярному отображению NS от элементов входа (честное вычисление матричного умножения, без
  функционального исчисления);

  * `nsMatrixStep_diagonal_contraction` — для элементов входа в скалярной скобке `[0, 1]` итерация
  действует как сжатие на `(n → ℝ)` с sup-нормой: гипотеза `hP` оценок Muon снята в диагональном
  случае;

  * `nsMatrixStep_orth` — итерация перестановочна с ортогональными левыми/правыми множителями
  (`UᵀU = VᵀV = 1`), транспортный ингредиент общего спектрального маршрута (см. заметку о дизайне:
  полному утверждению о спектральной норме нужен API спектральной нормы Matrix, отсутствующий в
  Mathlib здесь; НЕ утверждается);

  * `muon_step_bound_ns_diagonal` — следствие для потребителя: `muon_step_bound` с `P` — итерацией
  NS ограниченного диагонального входа, `hP` снята.

Честная граница: сжатие сформулировано для sup-нормы на `n → ℝ` (операторная норма диагональной
матрицы там равна максимуму модулей её элементов). Утверждение о спектральной норме, используемое
настоящим анализатором Muon, остаётся документированным продолжением.





-/

open Matrix

namespace Hagi.Step

/-- Матричная полярная итерация Ньютона–Шульца `X ← X(3I − XᵀX)/2` в почленно сокращённой форме
(defeq к форме со скалярным множителем, см. `nsMatrixStep_eq_smul`).
 -/
noncomputable def nsMatrixStep {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j => (A * ((3 : ℝ) • (1 : Matrix n n ℝ) - Aᵀ * A)) i j / 2

/-- Мост к форме итерации со скалярным множителем. -/
theorem nsMatrixStep_eq_smul {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    nsMatrixStep A
      = (1 / 2 : ℝ) • (A * ((3 : ℝ) • (1 : Matrix n n ℝ) - Aᵀ * A)) := by
  ext i j
  simp [nsMatrixStep, Matrix.smul_apply, div_eq_mul_inv]
  ring

/-- ДЕЙСТВИЕ НА ДИАГОНАЛИ: на диагональном входе итерация NS диагональна с элементами, равными
скалярному отображению `Hagi.Step.nsStep` от диагональных элементов — подъём скаляр→матрица как
вычисление матричного умножения.
 -/
theorem nsMatrixStep_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) :
    nsMatrixStep (Matrix.diagonal d)
      = Matrix.diagonal (fun i => Hagi.Step.nsStep (d i)) := by
  ext i j
  simp only [nsMatrixStep, Matrix.of_apply, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite]
  by_cases h : i = j
  · subst h
    simp only [ite_true]
    simp [Hagi.Step.nsStep, pow_two]
  · simp [h, Ne.symm h]

/-- СЖАТИЕ НА ДИАГОНАЛИ: для диагонального входа с элементами в скалярной скобке `[0, 1]` итерация
NS является сжатием на `(n → ℝ)` с sup-нормой — гипотеза `hP` оценок Muon, снятая для диагонального
случая NS.
 -/
theorem nsMatrixStep_diagonal_contraction {n : Type*} [Fintype n]
    [DecidableEq n] (d : n → ℝ) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1)
    (z : n → ℝ) :
    ‖nsMatrixStep (Matrix.diagonal d) *ᵥ z‖ ≤ ‖z‖ := by
  have hentries : ∀ i, 0 ≤ Hagi.Step.nsStep (d i)
      ∧ Hagi.Step.nsStep (d i) ≤ 1 :=
    fun i =>
      ⟨Hagi.Step.nsStep_nonneg _ (hd i).1 (by nlinarith [(hd i).1, (hd i).2]),
       Hagi.Step.nsStep_le_one _ (hd i).1
         (by nlinarith [(hd i).1, (hd i).2])⟩
  rw [nsMatrixStep_diagonal]
  have hvec : (Matrix.diagonal (fun i => Hagi.Step.nsStep (d i)) *ᵥ z)
      = fun i => Hagi.Step.nsStep (d i) * z i := by
    funext i
    exact Matrix.mulVec_diagonal _ _ i
  rw [hvec]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr ?_
  intro i
  have habs : |Hagi.Step.nsStep (d i) * z i| ≤ |z i| := by
    have h0 : 0 ≤ Hagi.Step.nsStep (d i) := (hentries i).1
    have h1 : Hagi.Step.nsStep (d i) ≤ 1 := (hentries i).2
    have hmulle : |Hagi.Step.nsStep (d i)| * |z i| ≤ 1 * |z i| := by
      apply mul_le_mul_of_nonneg_right
      · rw [abs_of_nonneg h0]; exact h1
      · exact abs_nonneg _
    calc |Hagi.Step.nsStep (d i) * z i|
        ≤ |Hagi.Step.nsStep (d i)| * |z i| :=
          le_of_eq (abs_mul _ _)
      _ ≤ 1 * |z i| := hmulle
      _ = |z i| := by rw [one_mul]
  exact habs.trans (norm_le_pi_norm z i)

/-- ОРТОГОНАЛЬНАЯ ЭКВИВАРИАНТНОСТЬ: итерация NS перестановочна с ортогональными левыми/правыми
множителями — итерация `U A Vᵀ` есть `U (iterate A) Vᵀ`. Чистая кольцевая бухгалтерия (произведение
с транспонированием сворачивается к `V (AᵀA) Vᵀ`; скалярная единичная матрица проходит через
ортогональную `V`). Транспортный ингредиент общего спектрального маршрута; никаких утверждений о
существовании здесь нет.
 -/
theorem nsMatrixStep_orth {n : Type*} [Fintype n] [DecidableEq n]
    (A U V : Matrix n n ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    nsMatrixStep (U * A * Vᵀ) = U * nsMatrixStep A * Vᵀ := by
  have hVV : V * Vᵀ = 1 := by
    have hdet : IsUnit V.det := Matrix.isUnit_det_of_left_inverse hV
    rw [← Matrix.inv_eq_left_inv hV]
    exact Matrix.mul_nonsing_inv V hdet
  have hT : (U * A * Vᵀ)ᵀ * (U * A * Vᵀ) = V * (Aᵀ * A) * Vᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U (A * Vᵀ), hU, one_mul]
  have h3 : (3 : ℝ) • (1 : Matrix n n ℝ) - V * (Aᵀ * A) * Vᵀ
      = V * ((3 : ℝ) • (1 : Matrix n n ℝ) - Aᵀ * A) * Vᵀ := by
    have hV1 : V * ((3 : ℝ) • (1 : Matrix n n ℝ)) * Vᵀ
        = (3 : ℝ) • (1 : Matrix n n ℝ) := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hVV]
    rw [Matrix.mul_sub, Matrix.sub_mul, hV1]
  rw [nsMatrixStep_eq_smul, nsMatrixStep_eq_smul, hT, h3]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᵀ V
      (((3 : ℝ) • (1 : Matrix n n ℝ) - Aᵀ * A) * Vᵀ),
    hV, one_mul, Matrix.smul_mul, Matrix.mul_smul]
  simp only [Matrix.mul_assoc]

/-- ПОТРЕБИТЕЛЬ: оценка шага Muon с `P` — итерацией NS диагонального входа с элементами в скалярной
скобке `[0, 1]` — гипотеза `hP` снята леммой `nsMatrixStep_diagonal_contraction` (утверждение в
sup-норме).
 -/
theorem muon_step_bound_ns_diagonal {n : Type} [Fintype n]
    [DecidableEq n] (d : n → ℝ) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1)
    (g : n → ℝ) :
    ‖muonDir (fun z => nsMatrixStep (Matrix.diagonal d) *ᵥ z) g‖
      ≤ ‖g‖ :=
  muon_step_bound _ g (fun z => nsMatrixStep_diagonal_contraction d hd z)

end Hagi.Step

/-! # Транспорт SVD для спектральной нормы Ньютона–Шульца

Маршрут: закреплённая Mathlib даёт API спектральной нормы Matrix — норма `Matrix.Norms.L2Operator` в
области видимости, перенесённая из операторных норм `EuclideanSpace`
(`Mathlib/Analysis/CStarAlgebra/
Matrix.lean`, a `CStarRing`: `‖Aᴴ * A‖ = ‖A‖²`).

  * `nsOrthogonal_mul_star_self` — спутник `V Vᵀ = 1` для ортогональной `VᵀV = 1` (маршрут через
  определитель/единицу);

  * `nsSpectralNorm_orth_inv` — НЕДОСТАЮЩИЙ кусок: операторная (спектральная) норма L2 инвариантна
  относительно умножения на ортогональные слева/справа множители, `‖U A Vᵀ‖₂ = ‖A‖₂` при
  `UᵀU = VᵀV = 1`;

  * `ns_contraction_svd` — транспорт по посылке SVD: для `A = U Σ Vᵀ` с сингулярными числами в
  скалярной скобке `[0,1]` итерация NS имеет спектральную норму ≤ 1 (эквивариантность +
  инвариантность + диагональный случай);

  * `muon_step_bound_ns_svd` — ПОТРЕБИТЕЛЬ: оценка шага Muon на `EuclideanSpace ℝ n` со снятой `hP`
  при посылке SVD.

Честная граница: SVD — ПОСЫЛКА (существование вещественного SVD здесь не формализовано); только один
шаг NS (подъём до итераций — механическая индукция по `nsMatrixStep_orth`, не утверждается); норма —
экземпляр `Matrix.Norms.L2Operator` в области видимости (обычная стандартная матричная норма в
остальном Hagi не затронута).
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Hagi.Step

variable {n : Type} [Fintype n] [DecidableEq n]

/-- ОРТОГОНАЛЬНЫЙ СПУТНИК: `Vᵀ V = 1` влечёт `V Vᵀ = 1` (учёт через определитель/единицу, маршрут
`nsMatrixStep_orth`).
 -/
theorem nsOrthogonal_mul_star_self (V : Matrix n n ℝ) (hV : Vᵀ * V = 1) :
    V * Vᵀ = 1 := by
  have hdet : IsUnit V.det := Matrix.isUnit_det_of_left_inverse hV
  rw [← Matrix.inv_eq_left_inv hV]
  exact Matrix.mul_nonsing_inv V hdet

/-- ОРТОГОНАЛЬНАЯ ИНВАРИАНТНОСТЬ (недостающий кусок): спектральная (операторная L2) норма
инвариантна относительно ортогональных левых и правых множителей — `‖U A Vᵀ‖₂ = ‖A‖₂` при
`UᵀU = VᵀV = 1`. Маршрут: C*-тождество `‖XᴴX‖ = ‖X‖²` (снятие левого множителя, сокращение квадрата)
+ симметрия сопряжения `‖Aᴴ‖ = ‖A‖` (снятие правого множителя).

 -/
theorem nsSpectralNorm_orth_inv (A U V : Matrix n n ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    ‖U * A * Vᵀ‖ = ‖A‖ := by
  have hU' : Uᴴ * U = 1 := by rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact hU
  have hleft : ∀ Y X : Matrix n n ℝ, Yᴴ * Y = 1 → ‖Y * X‖ = ‖X‖ := by
    intro Y X hY
    have hkey : ‖Y * X‖ * ‖Y * X‖ = ‖X‖ * ‖X‖ := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self,
        ← Matrix.l2_opNorm_conjTranspose_mul_self]
      have hstep : (Y * X)ᴴ * (Y * X) = Xᴴ * X := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Xᴴ Yᴴ (Y * X),
          ← Matrix.mul_assoc Yᴴ Y X, hY, Matrix.one_mul]
      rw [hstep]
    have h1 : 0 ≤ ‖Y * X‖ := norm_nonneg _
    have h2 : 0 ≤ ‖X‖ := norm_nonneg _
    nlinarith [h1, h2, sq_nonneg (‖Y * X‖ - ‖X‖), hkey]
  -- right peeling: ‖X * W‖ = ‖X‖ from W * Wᴴ = 1
  have hright : ∀ X W : Matrix n n ℝ, W * Wᴴ = 1 → ‖X * W‖ = ‖X‖ := by
    intro X W hW
    rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_mul,
      hleft Wᴴ Xᴴ (by rw [Matrix.conjTranspose_conjTranspose]; exact hW),
      Matrix.l2_opNorm_conjTranspose]
  -- the right factor here is Vᵀ, whose companion is VᵀV = 1 itself
  have hW : Vᵀ * (Vᵀ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    exact hV
  exact (hright (U * A) Vᵀ hW).trans (hleft U A hU')

/-- ТРАНСПОРТ СЖАТИЯ ЧЕРЕЗ SVD: для входа с SVD `A = U Σ Vᵀ` в форме посылки (`UᵀU = VᵀV = 1`, Σ
диагональна с элементами в скалярной скобке `[0,1]`) итерация NS имеет спектральную норму ≤ 1.
Композиция: сначала эквивариантность `nsMatrixStep_orth`, затем снятие `Vᵀ` (справа), затем снятие
`U` (слева), затем свёртка через `nsMatrixStep_diagonal` + `l2_opNorm_diagonal` (правая часть в
sup-норме) + скалярная скобка.

 -/
theorem ns_contraction_svd (A U V : Matrix n n ℝ) (σ : n → ℝ)
    (hσ : ∀ i, 0 ≤ σ i ∧ σ i ≤ 1)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hA : A = U * Matrix.diagonal σ * Vᵀ) :
    ‖nsMatrixStep A‖ ≤ 1 := by
  rw [hA, nsMatrixStep_orth (Matrix.diagonal σ) U V hU hV,
    nsSpectralNorm_orth_inv (nsMatrixStep (Matrix.diagonal σ)) U V hU hV,
    nsMatrixStep_diagonal, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  have hnn : 0 ≤ nsStep (σ i) := nsStep_nonneg _ (hσ i).1
    (by nlinarith [(hσ i).1, (hσ i).2])
  have hle : nsStep (σ i) ≤ 1 := nsStep_le_one _ (hσ i).1
    (by nlinarith [(hσ i).1, (hσ i).2])
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hle

/-- ПОТРЕБИТЕЛЬ: оценка шага Muon на `EuclideanSpace ℝ n` со СНЯТОЙ `hP` при посылке SVD — честная
спектральная оценка Muon. `P` — итерация NS как непрерывное линейное отображение; сжатие следует из
оценки операторной нормы `ns_contraction_svd` (один шаг; общие утверждения Muon с `hP` как явной
гипотезой не затронуты).

 -/
theorem muon_step_bound_ns_svd (A U V : Matrix n n ℝ) (σ : n → ℝ)
    (hσ : ∀ i, 0 ≤ σ i ∧ σ i ≤ 1)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hA : A = U * Matrix.diagonal σ * Vᵀ)
    (g : EuclideanSpace ℝ n) :
    ‖muonDir
      (fun z => (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)
        (nsMatrixStep A)) z) g‖
      ≤ ‖g‖ := by
  refine muon_step_bound _ g fun z => ?_
  have h1 := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)
    (nsMatrixStep A)).le_opNorm z
  have h2 : ‖nsMatrixStep A‖ * ‖z‖ ≤ ‖z‖ :=
    mul_le_of_le_one_left (norm_nonneg z) (ns_contraction_svd A U V σ hσ hU hV hA)
  exact h1.trans h2

end Hagi.Step
