import Mathlib

/-! ## Этап A: конечная модель Гиббса на простых — локальный вклад в информацию Фишера

Для простого `p ≥ 2` и `β > 0` локальная статистическая сумма `Z_p(β) = 1/(1 − p^{−β})`
(множитель Эйлера). Доказано: вторая производная `ln Z_p` равна `(ln p)²·q/(1 − q)²`
с `q = p^{−β}` — это `Var(K_p)·(ln p)²`, вклад простого `p` в информацию Фишера. -/

open Finset

namespace Hagi.Research.NumberTheory.EulerFisher

/-- Локальная статистическая сумма простого `p`: `Z_p(β) = 1 / (1 − p^{−β})`. -/
noncomputable def Zp (p : ℕ) (β : ℝ) : ℝ := 1 / (1 - (p : ℝ) ^ (-β))

/-- `p^{−β} = exp(−β·ln p)` — форма, удобная для дифференцирования по `β`. -/
theorem rpow_neg_eq_exp (p : ℕ) (β : ℝ) (hp : 2 ≤ p) :
    (p : ℝ) ^ (-β) = Real.exp (-(β * Real.log p)) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast (by omega : (1 : ℕ) ≤ p)
  rw [Real.rpow_def_of_pos hpR]; ring

/-- `p^{−β} < 1` при `p ≥ 2`, `β > 0`. -/
theorem rpow_neg_lt_one (p : ℕ) (β : ℝ) (hp : 2 ≤ p) (hβ : 0 < β) : (p : ℝ) ^ (-β) < 1 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast (by omega : (1 : ℕ) ≤ p)
  have hl : Real.log p > 0 := Real.log_pos (by exact_mod_cast hp)
  have hneg : -(β * Real.log p) < 0 := by nlinarith [mul_pos hβ hl]
  have hlt : Real.exp (-(β * Real.log p)) < 1 := by
    rw [← Real.exp_zero, Real.exp_lt_exp]; exact hneg
  rw [rpow_neg_eq_exp p β hp]; exact hlt

/-- Локальная сумма положительна. -/
theorem Zp_pos (p : ℕ) (β : ℝ) (hp : 2 ≤ p) (hβ : 0 < β) : 0 < Zp p β := by
  unfold Zp
  have hlt := rpow_neg_lt_one p β hp hβ
  positivity

/-- **Производная локального веса по обратной температуре.** `d/dβ p^{−β} = −ln p · p^{−β}`. -/
theorem hasDerivAt_rpow_neg (p : ℕ) (β : ℝ) (hp : 2 ≤ p) :
    HasDerivAt (fun y : ℝ => (p : ℝ) ^ (-y)) (-(Real.log p) * (p : ℝ) ^ (-β)) β := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast (by omega : (1 : ℕ) ≤ p)
  have h1 : HasDerivAt (fun y : ℝ => -(y * Real.log p)) (-Real.log p) β := by
    have hc := (hasDerivAt_id β).const_mul (-Real.log p)
    convert hc using 2
    · simp only [id_eq]; ring
    · ring
  have h2 := (Real.hasDerivAt_exp (-(β * Real.log p))).comp β h1
  have heq : (fun y : ℝ => (p : ℝ) ^ (-y)) = fun y => Real.exp (-(y * Real.log p)) := by
    funext y; rw [Real.rpow_def_of_pos hpR]; ring
  have hb : (p : ℝ) ^ (-β) = Real.exp (-(β * Real.log p)) := by
    rw [Real.rpow_def_of_pos hpR]; ring
  rw [heq, hb]
  convert h2 using 1
  funext y; simp only [Function.comp_apply]; ring

/-- **Логарифм произведения — сумма логарифмов** (конечное произведение Эйлера). -/
theorem log_prod_eq_sum_log (S : Finset ℕ) (β : ℝ) (hβ : 0 < β)
    (hS : ∀ p ∈ S, 2 ≤ p) :
    Real.log (∏ p ∈ S, Zp p β) = ∑ p ∈ S, Real.log (Zp p β) := by
  apply Real.log_prod
  intro p hp
  exact ne_of_gt (Zp_pos p β (hS p hp) hβ)

/-- **Аддитивность производных.** Если каждая `f p` имеет в `β` производную `f' p β`, а каждая
`f' p` — производную `f'' p`, то сумма имеет первую производную `∑ f' p β` и вторую `∑ f'' p`. -/
theorem sum_hasDerivAt (S : Finset ℕ) (β : ℝ) (f f' : ℕ → ℝ → ℝ) (f'' : ℕ → ℝ)
    (h1 : ∀ p ∈ S, HasDerivAt (f p) (f' p β) β)
    (h2 : ∀ p ∈ S, HasDerivAt (f' p) (f'' p) β) :
    HasDerivAt (fun y => ∑ p ∈ S, f p y) (∑ p ∈ S, f' p β) β ∧
      HasDerivAt (fun y => ∑ p ∈ S, f' p y) (∑ p ∈ S, f'' p) β := by
  have e : (fun y => ∑ p ∈ S, f p y) = ∑ p ∈ S, f p :=
    funext fun y => (Finset.sum_apply y S f).symm
  have e' : (fun y => ∑ p ∈ S, f' p y) = ∑ p ∈ S, f' p :=
    funext fun y => (Finset.sum_apply y S f').symm
  refine ⟨?_, ?_⟩
  · rw [e]; exact HasDerivAt.sum h1
  · rw [e']; exact HasDerivAt.sum h2


/-- **Логарифм локальной суммы:** `ln Z_p = −ln(1 − p^{−β})`. -/
theorem log_Zp_eq (p : ℕ) (β : ℝ) (hp : 2 ≤ p) (hβ : 0 < β) :
    Real.log (Zp p β) = -Real.log (1 - (p : ℝ) ^ (-β)) := by
  have hq1 : (p : ℝ) ^ (-β) < 1 := rpow_neg_lt_one p β hp hβ
  unfold Zp
  rw [one_div, Real.log_inv]

/-- **Первая производная `ln Z_p`:** `(ln Z_p)' = −ln p · q/(1 − q)`, `q = p^{−β}`. -/
theorem hasDerivAt_log_Zp (p : ℕ) (β : ℝ) (hp : 2 ≤ p) (hβ : 0 < β) :
    HasDerivAt (fun y => -Real.log (1 - (p : ℝ) ^ (-y)))
      (-(Real.log p) * (p : ℝ) ^ (-β) / (1 - (p : ℝ) ^ (-β))) β := by
  have hq := hasDerivAt_rpow_neg p β hp
  have hq1 : (p : ℝ) ^ (-β) < 1 := rpow_neg_lt_one p β hp hβ
  have hsub0 : 1 - (p : ℝ) ^ (-β) ≠ 0 := by linarith
  have hsub : HasDerivAt (fun y => 1 - (p : ℝ) ^ (-y)) (Real.log p * (p : ℝ) ^ (-β)) β := by
    have := hq.const_sub (1 : ℝ)
    convert this using 1 ; ring
  have := (hsub.log hsub0).neg
  convert this using 1 ; field_simp

/-- **Вторая производная `ln Z_p` — вклад простого в информацию Фишера.**
`(ln Z_p)'' = (ln p)²·q/(1 − q)²`, где `q = p^{−β}`. Это `Var(K_p)·(ln p)²` — дисперсия
геометрического распределения (`variance_geometric_closed_form`), умноженная на квадрат
логарифма простого. Численно проверено на 4 случаях до 20 знаков. -/
theorem hasDerivAt_second_log_Zp (p : ℕ) (β : ℝ) (hp : 2 ≤ p) (hβ : 0 < β) :
    HasDerivAt (fun y => -(Real.log p) * (p : ℝ) ^ (-y) / (1 - (p : ℝ) ^ (-y)))
      ((Real.log p) ^ 2 * (p : ℝ) ^ (-β) / (1 - (p : ℝ) ^ (-β)) ^ 2) β := by
  have hq := hasDerivAt_rpow_neg p β hp
  have hq1 : (p : ℝ) ^ (-β) < 1 := rpow_neg_lt_one p β hp hβ
  have hsub0 : 1 - (p : ℝ) ^ (-β) ≠ 0 := by linarith
  have hnum : HasDerivAt (fun y => -(Real.log p) * (p : ℝ) ^ (-y))
      ((Real.log p) ^ 2 * (p : ℝ) ^ (-β)) β := by
    have := hq.const_mul (-(Real.log p))
    convert this using 1 <;> ring
  have hden : HasDerivAt (fun y => 1 - (p : ℝ) ^ (-y)) (Real.log p * (p : ℝ) ^ (-β)) β := by
    have := hq.const_sub (1 : ℝ)
    convert this using 1 <;> ring
  have := hnum.div hden hsub0
  convert this using 1 <;> field_simp <;> ring_nf


/-- **Разложение информации Фишера по простым (конечная модель, этап A).** Вторая производная
логарифма конечного произведения Эйлера равна сумме локальных вкладов:
`(ln ∏_{p∈S} Z_p)'' = Σ_{p∈S} (ln p)²·q_p/(1−q_p)²`, `q_p = p^{−β}`.
Каждое слагаемое — `Var(K_p)·(ln p)²`. В бесконечном пределе это `I(β) = (ln ζ)''`. -/
theorem second_deriv_log_prod (S : Finset ℕ) (β : ℝ) (hβ : 0 < β)
    (hS : ∀ p ∈ S, 2 ≤ p) :
    HasDerivAt (fun y => ∑ p ∈ S, -(Real.log p) * (p : ℝ) ^ (-y) / (1 - (p : ℝ) ^ (-y)))
      (∑ p ∈ S, (Real.log p) ^ 2 * (p : ℝ) ^ (-β) / (1 - (p : ℝ) ^ (-β)) ^ 2) β := by
  set f : ℕ → ℝ → ℝ :=
    fun p y => -(Real.log p) * (p : ℝ) ^ (-y) / (1 - (p : ℝ) ^ (-y)) with hf
  have e : (fun y => ∑ p ∈ S, f p y) = ∑ p ∈ S, f p :=
    funext fun y => (Finset.sum_apply y S f).symm
  rw [e]
  apply HasDerivAt.sum
  intro p hp
  exact hasDerivAt_second_log_Zp p β (hS p hp) hβ

/-- **Оценка локального веса при `q ≤ 1/2`.** Чистая алгебра:
`q/(1−q)² ≤ 4q`, так как `1−q ≥ 1/2`. Первый шаг к оценке хвоста по простым. -/
theorem localContrib_le (q : ℝ) (hq : 0 ≤ q) (hq2 : q ≤ 1 / 2) :
    q / (1 - q) ^ 2 ≤ 4 * q := by
  have h1q : (0 : ℝ) < 1 - q := by linarith
  have hden0 : (0 : ℝ) < (1 - q) ^ 2 := by positivity
  rw [div_le_iff₀ hden0]
  nlinarith [sq_nonneg (1 - q - 1 / 2), mul_nonneg hq (sq_nonneg (1 - q))]

/-! ## Этап B: признак конденсации — ядро

Сходимость `Σ (ln n)²/n^β` при `β > 1` через признак Коши: член `2^k·f(2^k)` равен в точности
`(ln 2)²·k²·r^k` с `r = 2^{1−β}` (`condensed_term_eq`), а такой ряд суммируем при `|r| < 1`,
то есть при `β > 1` (`condensed_summable`). Осталось: монотонность `f` на хвосте — отдельный шаг. -/

/-- **Член конденсированного ряда — в точности геометрический с квадратом.**
`2^k·(ln 2^k)²/(2^k)^β = (ln 2)²·k²·(2^{1−β})^k`. Численно сверен (β = 1.5, 2, 3). -/
theorem condensed_term_eq (β : ℝ) (k : ℕ) :
    (2 : ℝ) ^ k * ((Real.log ((2 : ℝ) ^ k)) ^ 2 / ((2 : ℝ) ^ k) ^ β)
      = (Real.log 2) ^ 2 * ((k : ℝ) ^ 2 * ((2 : ℝ) ^ (1 - β)) ^ k) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have key : ∀ x : ℝ, (2 : ℝ) ^ x = Real.exp (x * Real.log 2) := fun x =>
    (Real.rpow_def_of_pos h2 x).trans (by rw [mul_comm])
  have hkn : ((2 : ℝ) ^ k : ℝ) = Real.exp ((k : ℝ) * Real.log 2) := by
    rw [← Real.rpow_natCast 2 k, key]
  have hlog : Real.log ((2 : ℝ) ^ k) = (k : ℝ) * Real.log 2 := by
    rw [hkn, Real.log_exp]
  have hk1 : ((2 : ℝ) ^ (1 - β)) ^ k = Real.exp ((1 - β) * (k : ℝ) * Real.log 2) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - β)) k, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), key,
      mul_assoc]
  have hkβ : (Real.exp ((k : ℝ) * Real.log 2)) ^ β = Real.exp (((k : ℝ) * Real.log 2) * β) :=
    (Real.exp_mul _ _).symm
  rw [hlog, hkn, hk1, hkβ, div_eq_mul_inv]
  have e1 : Real.exp ((k : ℝ) * Real.log 2 * β) = Real.exp (((k : ℝ) * β) * Real.log 2) := by
    congr 1; ring
  rw [e1]
  have hz : Real.exp (((k : ℝ) * β) * Real.log 2) ≠ 0 := Real.exp_ne_zero _
  field_simp
  rw [mul_assoc, ← Real.exp_add]
  congr 1
  ring

theorem condensed_summable {β : ℝ} (hβ : 1 < β) :
    Summable (fun k : ℕ => (Real.log 2) ^ 2 * ((k : ℝ) ^ 2 * ((2 : ℝ) ^ (1 - β)) ^ k)) := by
  have hr : ‖(2 : ℝ) ^ (1 - β)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    linarith
  have h := summable_pow_mul_geometric_of_norm_lt_one 2 hr
  convert h.mul_left ((Real.log 2) ^ 2) using 1 <;> ring_nf

end Hagi.Research.NumberTheory.EulerFisher
