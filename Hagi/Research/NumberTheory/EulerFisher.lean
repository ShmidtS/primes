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

/-- **Производная `(ln x)²/x^β`** при `x > 0`:
`(2·ln x / x · x^β − (ln x)²·β·x^{β−1}) / x^{2β}`. Численно сверена (3 случая, 15 знаков). -/
theorem hasDerivAt_log_sq_div_rpow (β x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (Real.log y) ^ 2 / y ^ β)
      ((2 * Real.log x / x * x ^ β - Real.log x ^ 2 * (β * x ^ (β - 1))) / (x ^ β) ^ 2) x := by
  have hlog := Real.hasDerivAt_log (ne_of_gt hx)
  have hnum : HasDerivAt (fun y : ℝ => Real.log y ^ 2) (2 * Real.log x / x) x := by
    have := hlog.pow (2 : ℕ)
    convert this using 1 <;> simp [sq] <;> ring
  have hden : HasDerivAt (fun y : ℝ => y ^ β) (β * x ^ (β - 1)) x := by
    have := HasDerivAt.rpow (hasDerivAt_id x) (hasDerivAt_const x β) hx
    simpa using this
  exact hnum.div hden (Real.rpow_pos_of_pos hx β).ne'

/-- `ln 8 > 2`: через `ln 8 = 3·ln 2` и `ln 2 > 0.6931471803`. Порог монотонности `f` — `x ≥ 8` для любого `β > 1`. -/
theorem log_eight_gt_two : 2 < Real.log 8 := by
  have h := Real.log_two_gt_d9
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    conv => lhs; rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num]
    rw [Real.log_pow]
    norm_num
  rw [h8]
  linarith

/-- При `x ≥ 8` имеем `ln x ≥ 2`. -/
theorem two_le_log_of_eight_le {x : ℝ} (hx : 8 ≤ x) : 2 ≤ Real.log x := by
  have h8 : (0 : ℝ) < 8 := by norm_num
  have hx0 : (0 : ℝ) < x := by linarith
  exact le_trans log_eight_gt_two.le (Real.strictMonoOn_log.monotoneOn (Set.mem_Ioi.mpr h8) (Set.mem_Ioi.mpr hx0) hx)

/-- **Знак производной.** При `x ≥ 8` и `β > 1` производная `(ln x)²/x^β` неположительна:
`f' = x^{−β−1}·ln x·(2 − β·ln x)`, и `ln x ≥ 2 > 2/β`. -/
theorem deriv_log_sq_div_rpow_nonpos (β x : ℝ) (hx : 8 ≤ x) (hβ : 1 < β) :
    deriv (fun y : ℝ => Real.log y ^ 2 / y ^ β) x ≤ 0 := by
  have hpos : 0 < x := by linarith
  have hd : HasDerivAt (fun y : ℝ => Real.log y ^ 2 / y ^ β)
      ((2 * Real.log x / x * x ^ β - Real.log x ^ 2 * (β * x ^ (β - 1))) / (x ^ β) ^ 2) x :=
    hasDerivAt_log_sq_div_rpow β x hpos
  rw [hd.deriv]
  have hlx : 2 ≤ Real.log x := two_le_log_of_eight_le hx
  have hlx0 : 0 < Real.log x := by linarith
  have hxβ : 0 < x ^ β := Real.rpow_pos_of_pos hpos β
  have hxβ1 : 0 < x ^ (β - 1) := Real.rpow_pos_of_pos hpos _
  rw [div_eq_mul_inv]
  have hc : (2 * Real.log x / x * x ^ β - Real.log x ^ 2 * (β * x ^ (β - 1))) * ((x ^ β) ^ 2)⁻¹
      = ((x ^ β) ^ 2)⁻¹ * (2 * Real.log x / x * x ^ β - Real.log x ^ 2 * (β * x ^ (β - 1))) := mul_comm _ _
  rw [hc]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ ((x ^ β) ^ 2)⁻¹)
  have hlx2 : 0 ≤ Real.log x ^ 2 := sq_nonneg _
  have hexp : x ^ (β - 1) * x = x ^ β := by
    calc x ^ (β - 1) * x = x ^ (β - 1) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ ((β - 1) + 1) := (Real.rpow_add hpos _ _).symm
      _ = x ^ β := by congr 1; ring
  have hnx : 0 ≤ x ^ (β - 1) := hxβ1.le
  -- числитель = ln x · x^{β−1} · (2 − β·ln x); каждая скобка имеет нужный знак
  have hsplit : 2 * Real.log x / x * x ^ β - Real.log x ^ 2 * (β * x ^ (β - 1))
      = (Real.log x * x ^ (β - 1)) * (2 - β * Real.log x) := by
    rw [← hexp]
    field_simp [ne_of_gt hpos]
  rw [hsplit]
  have hprod : 0 ≤ Real.log x * x ^ (β - 1) := mul_nonneg hlx0.le hnx
  have hneg : 2 - β * Real.log x ≤ 0 := by nlinarith
  have hnum : (Real.log x * x ^ (β - 1)) * (2 - β * Real.log x) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hprod hneg
  exact hnum

/-- **Итог этапа B:** ряд `Σ (ln n)²/n^β` суммируем при `β > 1`. Признак конденсации Коши: `f` убывает при `n ≥ 8`, а `Σ 2^k·f(2^k) = (ln 2)²·Σ k²·(2^{1−β})^k` сходится (`condensed_term_eq`, `condensed_summable`). Мажоранта для суммы локальных вкладов по простым. -/
theorem summable_log_sq_div_rpow {β : ℝ} (hβ : 1 < β) :
    Summable (fun n : ℕ => Real.log (n : ℝ) ^ 2 / (n : ℝ) ^ β) := by
  set F : ℝ → ℝ := fun x => Real.log x ^ 2 / x ^ β with hF
  -- дифференцируемость на Ioi 8 => непрерывность и не positivity производной
  have hx8 : ∀ x : ℝ, x ∈ Set.Ici 8 → 0 < x := fun x hx => lt_of_lt_of_le (by norm_num) hx
  have hd : DifferentiableOn ℝ F (Set.Ici 8) := by
    intro x hx
    exact (hasDerivAt_log_sq_div_rpow β x (hx8 x hx)).differentiableAt.differentiableWithinAt
  have hcont : ContinuousOn F (Set.Ici 8) := hd.continuousOn
  have hanti : AntitoneOn F (Set.Ici 8) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 8) hcont (hd.mono interior_subset)
      (fun x hx => deriv_log_sq_div_rpow_nonpos β x (interior_subset hx) hβ)
  -- соседи по натуральным
  have hmono : ∀ᶠ n : ℕ in Filter.atTop, (fun n : ℕ => F (n : ℝ)) (n + 1) ≤ (fun n : ℕ => F (n : ℝ)) n := by
    filter_upwards [Filter.eventually_ge_atTop (8 : ℕ)] with n hn
    have h8n : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h8n1 : (8 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast le_trans hn (Nat.le_succ n)
    have hn1 : ((n : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    exact hanti h8n h8n1 hn1
  have hnonneg : 0 ≤ᶠ[Filter.atTop] (fun n : ℕ => F n) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    exact div_nonneg (sq_nonneg _) (Real.rpow_pos_of_pos hn0 β).le
  have hcond : Summable (fun k : ℕ => (2 : ℝ) ^ k * F ((2 : ℝ) ^ k)) := by
    have h := condensed_summable hβ
    refine h.congr fun k => ?_
    rw [condensed_term_eq]
  have key : Summable (fun k : ℕ => (2 : ℝ) ^ k * F ((2 : ℝ) ^ k)) := hcond
  have key' : Summable (fun k : ℕ => (2 : ℝ) ^ k * F ((2 ^ k : ℕ) : ℝ)) := by
    refine key.congr fun k => ?_
    push_cast
    rfl
  have hsum : Summable (fun n : ℕ => Real.log (n : ℝ) ^ 2 / (n : ℝ) ^ β) :=
    (summable_condensed_iff_of_eventually_nonneg (f := fun n : ℕ => Real.log (n : ℝ) ^ 2 / (n : ℝ) ^ β)
      hnonneg hmono).1 key'
  exact hsum

end Hagi.Research.NumberTheory.EulerFisher
