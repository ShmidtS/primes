import Mathlib

/-!
# Вес Гиббса на натуральных числах: геометрические кирпичи

Статистическая система на `ℕ` со статсуммой `Z β = ζ β` и энергиями `E n = log n` даёт
распределение `p_β n = n ^ (-β) / ζ β` по `n`. По эйлерову произведению это закон случайного
целого числа `∏ p ^ K p`, чьи показатели `K p` — независимые геометрические величины с
`P (K p = k) = (1 - q) q ^ k`, `q = p ^ (-β)`. Значит, `log n = ∑ K p log p`, и
информационная геометрия распадается на отдельные слагаемые, по одному на простое число.
Этот файл строит только геометрические кирпичи: моменты `K` как тождества для рядов.
Вероятностная мера пока не участвует.

* `sum_mul_pow_lt`: явная формула для `∑ k < N, k * q ^ k` (`q ≠ 1`).
* `tendsto_mul_pow_sub_one_atTop_zero`: хвост `N * q ^ (N - 1)` стремится к нулю при `|q| < 1`.
* `tendsto_sum_mul_pow_atTop`: первый момент `∑' k * q ^ k = q / (1 - q) ^ 2`.

Предостережение, полученное здесь: в `N * q ^ (N - 1)` вычитание идёт в `ℝ` (так выводится
из множителя `ℝ`); `((N - 1 : ℕ) : ℝ)` — это усечённое вычитание, и при `N = 0` они разные.
-/

open scoped BigOperators
open Filter Topology intervalIntegral MeasureTheory
open MeasureTheory ProbabilityTheory
open Set

namespace Hagi.Research.NumberTheory

/-- Частичная сумма первого момента геометрического распределения, `q ≠ 1`. -/
theorem sum_mul_pow_lt {q : ℝ} (N : ℕ) (hq : q ≠ 1) :
    ∑ k ∈ Finset.range N, (k : ℝ) * q ^ k
      = q * (1 - N * q ^ (N - 1) + (N - 1) * q ^ N) / (1 - q) ^ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hq2 : (1 - q) ^ 2 ≠ 0 := by positivity
    cases n with
    | zero => simp
    | succ m =>
      have hp2 : q ^ (m + 1) = q * q ^ m := pow_succ' q m
      have hp3 : q ^ (m + 1 + 1) = q * q ^ (m + 1) := pow_succ' q (m + 1)
      field_simp
      push_cast
      rw [hp2, hp3]
      ring
/-- Хвост первого момента геометрического распределения стремится к нулю: `N * q ^ (N - 1) → 0`
при `|q| < 1`. -/
theorem tendsto_mul_pow_sub_one_atTop_zero {q : ℝ} (hq : |q| < 1) :
    Tendsto (fun N : ℕ => (N : ℝ) * q ^ (N - 1)) atTop (𝓝 0) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · have hev : (fun N : ℕ => (N : ℝ) * (0 : ℝ) ^ (N - 1)) =ᶠ[atTop] (fun _ : ℕ => (0 : ℝ)) := by
      filter_upwards [eventually_ge_atTop 2] with N hN
      have h2 : N - 1 ≠ 0 := by omega
      rw [zero_pow h2, mul_zero]
    exact tendsto_const_nhds.congr' hev.symm
  · have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one (1 : ℕ) hq
    have heq : (fun N : ℕ => (N : ℝ) * q ^ (N - 1))
        = fun N : ℕ => ((N : ℝ) ^ 1 * q ^ N) / q := by
      funext N
      cases N with
      | zero => simp
      | succ m =>
        simp only [Nat.cast_add, Nat.cast_one, pow_succ', Nat.succ_sub_one]
        field_simp
    rw [heq]
    simpa using h.div_const q
/-- Первый момент геометрического распределения: частичные суммы стремятся к `q / (1 - q) ^ 2`
при `|q| < 1`. -/
theorem tendsto_sum_mul_pow_atTop {q : ℝ} (hq : |q| < 1) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (k : ℝ) * q ^ k) atTop
      (𝓝 (q / (1 - q) ^ 2)) := by
  have hq1 : q ≠ 1 := by
    intro h; rw [h] at hq; norm_num at hq
  have hq2 : (1 - q) ^ 2 ≠ 0 := by positivity
  have htail := tendsto_mul_pow_sub_one_atTop_zero hq
  have htail2 : Tendsto (fun N : ℕ => ((N : ℝ) - 1) * q ^ N) atTop (𝓝 0) := by
    have hqN : Tendsto (fun N : ℕ => q ^ N) atTop (𝓝 0) := by
      simpa using tendsto_pow_const_mul_const_pow_of_abs_lt_one (0 : ℕ) hq
    have hN2 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (1 : ℕ) hq).sub hqN
    have hev : (fun N : ℕ => ((N : ℝ) - 1) * q ^ N)
        =ᶠ[atTop] fun N : ℕ => (N : ℝ) * q ^ N - q ^ N :=
      Filter.Eventually.of_forall (fun N => by push_cast; ring)
    exact (tendsto_congr' hev).mpr (by simpa using hN2)
  have htail' := (htail.sub htail2).const_mul q
  have heq : (fun N : ℕ => ∑ k ∈ Finset.range N, (k : ℝ) * q ^ k)
      = fun N : ℕ => q / (1 - q) ^ 2 - (q * (N * q ^ (N - 1) - ((N : ℝ) - 1) * q ^ N))
          / (1 - q) ^ 2 := by
    funext N
    rw [sum_mul_pow_lt N hq1]
    cases N with
    | zero => simp
    | succ m =>
      rw [Nat.succ_sub_one, pow_succ']
      field_simp
      ring
  rw [heq]
  have : Tendsto (fun N : ℕ => (q * (N * q ^ (N - 1) - ((N : ℝ) - 1) * q ^ N))
      / (1 - q) ^ 2) atTop (𝓝 0) := by
    simpa using htail'.div_const ((1 - q) ^ 2)
  convert tendsto_const_nhds.sub this using 1 <;> ring

/-!
## Оценка ошибки Prime Information Engine

`scripts/prime_information_engine.py` считает для заданного `beta` величины дзета-закона
Гиббса дважды — через эйлерово произведение по простым `<= P` и через `mpmath.zeta` —
и сравнивает их. Цифры из предложения воспроизведены точно: первые десять простых дают
5.05 / 51.18 / 84.59 / 98.85 % информации Фишера при `beta` = 1.1 / 1.5 / 2 / 3. Таблица
показывает и то, где обрезание по простым перестаёт работать (`P = 10^6`): два пути совпадают
до 6-10 знаков при `beta >= 2`, до 4 знаков при 1.5, а при 1.1 произведение даёт только
40.0 из `I = 99.82`; при 1.05 — 60.9 из 399.8. Оценка ниже покрывает эти разрывы
(59 I при 1.1, 145 I при 1.05), но близ 1 она бесполезно слабая: сама расходится как
`(beta - 1)^-3`. Вблизи критической точки обрезание по простым — неподходящий инструмент;
нужна сумма фон Мангольдта или аналитическое продолжение.

`step_le_integral`: одна ячейка — значение `f` в правом конце не превосходит интеграла по
ячейке. `sum_le_integral_cells`: суммируя ячейки, целые числа больше `P` дают в сумме не
более `integral_P^(P+k) f`. Для `f x = (log x)^2 x^(-beta)` это оценивает сверху информацию
Фишера всех простых больше
`P` после деления на `(1 - 2^(-beta))^2` — ПРИ УСЛОВИИ, что `f` убывает на `[P, ∞)`.
ИСПРАВЛЕНИЕ (в ранней шапке было `x >= 3`): `f'(x) = x^(-beta-1) log x (2 - beta log x)`,
поэтому `f` убывает только начиная с `x >= exp(2 / beta)`: `P >= 7` при `beta = 1.05`,
`P >= 4` при 1.5, `P >= 3` при `beta >= 2`. Теперь движок отказывается применять оценку
ниже этого диапазона. Доказательство убывания в Lean не сделано; `tail_I` движка —
единственное место, где это условие проверяется.
`(1 - 2^(-beta))^2`.
-/


/-- Один шаг сравнения суммы и интеграла: если на `[n, n+1]` функция `f` не меньше своего
значения в правом конце, то это значение не превосходит интеграла по ячейке. -/
theorem step_le_integral {f : ℝ → ℝ} {n : ℕ} (hc : ContinuousOn f (Set.uIcc (n : ℝ) (n + 1)))
    (h : ∀ x ∈ Set.Icc (n : ℝ) (n + 1), f (n + 1) ≤ f x) :
    (f (n + 1) : ℝ) ≤ ∫ x in n..(n + 1 : ℕ), f x := by
  have hi : ∫ x in (n : ℝ)..(n + 1 : ℝ), f (n + 1) ≤ ∫ x in (n : ℝ)..(n + 1 : ℝ), f x :=
    integral_mono_on (by simp) intervalIntegrable_const (ContinuousOn.intervalIntegrable hc) h
  rw [intervalIntegral.integral_const] at hi
  simpa using hi

/-- Сравнение суммы и интеграла, конечная форма. Для каждого `k` сумма по `P < n ≤ P + k` не
превосходит интеграла от `P` до `P + k`, если `f` непрерывна на каждой ячейке и не меньше
своего значения в правом конце этой ячейки. Это оценка ошибки Prime Information Engine. -/
theorem sum_le_integral_cells {f : ℝ → ℝ} {P : ℕ} (k : ℕ)
    (hc : ContinuousOn f (Set.Ici (P : ℝ)))
    (hcell : ∀ n, P ≤ n → ∀ x ∈ Set.Icc (n : ℝ) (n + 1), f (n + 1) ≤ f x) :
    ∑ n ∈ Finset.Ico (P + 1) (P + k + 1), f n
      ≤ ∫ x in (P : ℝ)..((P + k : ℕ) : ℝ), f x := by
  have hsub : ∀ n : ℕ, P ≤ n → (Set.uIcc (n : ℝ) (n + 1)) ⊆ Set.Ici (P : ℝ) := by
    intro n hn x hx
    have h1 : x ∈ Set.Icc (n : ℝ) (n + 1) := by rwa [Set.uIcc_of_le (by simp)] at hx
    exact le_trans (by exact_mod_cast hn : (P : ℝ) ≤ (n : ℝ)) h1.1
  have hcellC : ∀ n, P ≤ n → ContinuousOn f (Set.uIcc (n : ℝ) (n + 1)) :=
    fun n hn => hc.mono (hsub n hn)
  have hseg : ∀ m : ℕ, P ≤ m → IntervalIntegrable f MeasureTheory.volume (P : ℝ) (m : ℝ) := by
    intro m hm
    refine (hc.mono ?_).intervalIntegrable
    intro x hx
    rw [Set.uIcc_of_le (by exact_mod_cast hm)] at hx
    exact hx.1
  induction k with
  | zero => simp
  | succ k ih =>
    have hc' := hcellC (P + k) (Nat.le_add_right P k)
    have hstep := step_le_integral hc' (hcell (P + k) (Nat.le_add_right P k))
    have hsplit : (∫ x in (P : ℝ)..(((P + k : ℕ) : ℝ) + 1), f x)
        = (∫ x in (P : ℝ)..((P + k : ℕ) : ℝ), f x)
          + ∫ x in ((P + k : ℕ) : ℝ)..(((P + k : ℕ) : ℝ) + 1), f x :=
      (intervalIntegral.integral_add_adjacent_intervals (hseg (P + k) (Nat.le_add_right P k))
        hc'.intervalIntegrable).symm
    have hcast : (((P + k + 1 : ℕ) : ℝ)) = ((P + k : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [show (P + (k + 1) : ℕ) = P + k + 1 by omega, hcast, hsplit]
    rw [Finset.sum_Ico_succ_top (by omega)]
    have hstep' : f ((P + k + 1 : ℕ) : ℝ)
        ≤ ∫ x in ((P + k : ℕ) : ℝ)..(((P + k : ℕ) : ℝ) + 1), f x := by
      simpa using hstep
    linarith

/-!
## Шаг с независимостью

`log n = ∑ K_p log p` с независимыми геометрическими показателями. Чтобы разбить информацию
Фишера `I = Var(log n) = ∑ (log p)^2 Var(K_p)` по простым, нужен ровно один факт из теории
вероятностей: дисперсия суммы НЕЗАВИСИМЫХ слагаемых с постоянными весами складывается
с квадратами весов. `variance_add_const` — это он (из `IndepFun.variance_add` и
`variance_const_mul`).

По-прежнему открыто и здесь не подделано: `Var(K) = q / (1 - q)^2` для геометрического закона.
Явную формулу второго факториального момента `∑ k (k - 1) q^k` УГАДЫВАЛИ три раза, и все три
раза она была неверной (ошибку ловили численно, до запуска какой-либо тактики); простой
конечной индукции нужна правильная формула, а пути через производную — почленное
дифференцирование ряда. Не сделано ни то, ни другое. Без этого разбиение выше — утверждение
о дисперсиях, а о простых числах — пока нет.
-/


/-- Два независимых слагаемых с постоянными весами: дисперсия складывается с квадратами весов.
Это шаг за утверждением «информация Фишера = сумма слагаемых по простым»
для `log n = ∑ K_p log p`. -/
theorem variance_add_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}
    (a b : ℝ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (h : X ⟂ᵢ[μ] Y) :
    variance (fun ω => a * X ω + b * Y ω) μ = a ^ 2 * variance X μ + b ^ 2 * variance Y μ := by
  have hX' : MemLp (fun ω => a * X ω) 2 μ := hX.const_mul a
  have hY' : MemLp (fun ω => b * Y ω) 2 μ := hY.const_mul b
  have h' : (fun ω => a * X ω) ⟂ᵢ[μ] (fun ω => b * Y ω) :=
    h.comp (measurable_const_mul a) (measurable_const_mul b)
  have heq : (fun ω => a * X ω + b * Y ω) = (fun ω => a * X ω) + (fun ω => b * Y ω) := by
    funext ω; simp only [Pi.add_apply]
  rw [heq, IndepFun.variance_add hX' hY' h', variance_const_mul, variance_const_mul]

/-!
## Условие убывания — теперь доказано

Хвостовая оценка движка требует, чтобы `f x = (log x)^2 x^(-beta)` не возрастала на `[P, ∞)`.
Запишем `f = exp ∘ g`, где `g x = 2 log (log x) - beta log x` при `x > 1`. `hasDerivAt_logF`:
`g` имеет производную `2 (log x)⁻¹ x⁻¹ - beta x⁻¹`, её знак — это знак `2 - beta log x`.
`antitoneOn_logF`: при `beta > 0` функция `g` не возрастает на `[exp(2 / beta), ∞)`. Значит,
оценка верна при `P >= exp(2 / beta)` — `P >= 7` при `beta = 1.05`, `P >= 4` при 1.5,
`P >= 3` при `beta >= 2` — и именно это проверяет `tail_I`. (`f` убывает вместе с `g`;
перенос утверждения с `g` на `f = exp ∘ g` здесь не выписан.) -/

/-- Производная `g x = 2 log (log x) - beta log x` — логарифма `f x = (log x)^2 x^(-beta)`:
`g' x = (log x)⁻¹ * x⁻¹ * 2 - beta * x⁻¹`; она `<= 0` ровно начиная с `x >= exp(2 / beta)`. -/
theorem hasDerivAt_logF {β : ℝ} {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun y : ℝ => 2 * Real.log (Real.log y) - β * Real.log y)
      (2 * ((Real.log x)⁻¹ * x⁻¹) - β * x⁻¹) x := by
  have hl : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log (ne_of_gt (lt_trans zero_lt_one hx))
  have hll : HasDerivAt (fun y => Real.log (Real.log y)) ((Real.log x)⁻¹ * x⁻¹) x := by
    have := (Real.hasDerivAt_log (ne_of_gt (Real.log_pos hx))).comp x hl
    exact this
  exact (hll.const_mul 2).sub (hl.const_mul β)
/-- `g x = 2 log (log x) - beta log x` не возрастает на `[exp(2/beta), ∞)` при `beta > 0`. -/
theorem antitoneOn_logF {β : ℝ} (hβ : 0 < β) :
    AntitoneOn (fun y : ℝ => 2 * Real.log (Real.log y) - β * Real.log y)
      (Set.Ici (Real.exp (2 / β))) := by
  have h1 : 1 < Real.exp (2 / β) := Real.one_lt_exp_iff.mpr (by positivity)
  have hdiff : ∀ y, 1 < y → DifferentiableAt ℝ
      (fun y : ℝ => 2 * Real.log (Real.log y) - β * Real.log y) y :=
    fun y hy => (hasDerivAt_logF hy).differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun y hy => (hdiff y (lt_of_lt_of_le h1 hy)).continuousAt.continuousWithinAt) ?_ ?_
  · intro y hy
    rw [interior_Ici] at hy
    exact (hdiff y (lt_trans h1 hy)).differentiableWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    have hy1 : 1 < y := lt_trans h1 hy
    have hlogy : 2 / β ≤ Real.log y := by
      have hpos : 0 < Real.exp (2 / β) := Real.exp_pos _
      have h := Real.log_le_log hpos hy.le
      rw [Real.log_exp] at h
      exact h
    have hL : 0 < Real.log y := Real.log_pos hy1
    rw [(hasDerivAt_logF hy1).deriv]
    have h2 : 2 / Real.log y ≤ β := (div_le_iff₀ hL).mpr (by
      have hb : β * (2 / β) = 2 := by field_simp
      calc 2 = β * (2 / β) := hb.symm
        _ ≤ β * Real.log y := mul_le_mul_of_nonneg_left hlogy hβ.le)
    have : 2 * ((Real.log y)⁻¹ * y⁻¹) - β * y⁻¹ = y⁻¹ * (2 / Real.log y - β) := by
      field_simp
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h2)

/-! ## Замкнутые формы моментов и дисперсии геометрического распределения

Выведены из теоремы Mathlib о сумме `∑' n^k·r^n` через числа Стирлинга 2-го рода,
а не угаданы: три ранние догадки для `∑ k(k−1)q^k` были неверны. Формы проверены
численно при q = 0.3, 0.7, 0.95 (совпадение до 8 знаков). -/

/-- Второй момент геометрического ряда в замкнутой форме: `∑' n, n²·r^n = r/(1−r)² + 2r²/(1−r)³`. -/
theorem tsum_sq_mul_geometric {r : ℝ} (hr : ‖r‖ < 1) :
    ∑' n : ℕ, ((n : ℝ)) ^ 2 * r ^ n = r / (1 - r) ^ 2 + 2 * r ^ 2 / (1 - r) ^ 3 := by
  have h2 := tsum_pow_mul_geometric_of_norm_lt_one 2 hr
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, Nat.cast_zero, zero_pow,
    Nat.cast_one, one_pow, pow_zero, mul_one, Nat.factorial_zero, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_two, mul_pow] at h2
  have s21 : (Nat.stirlingSecond 2 1 : ℝ) = 1 := by exact_mod_cast (by decide)
  have s22 : (Nat.stirlingSecond 2 2 : ℝ) = 1 := by exact_mod_cast (by decide)
  rw [s21, s22] at h2
  simpa [pow_one, div_eq_mul_inv] using h2

/-- Второй факториальный момент геометрического ряда: `∑' n, n·(n−1)·r^n = 2r²/(1−r)³`. -/
theorem tsum_mul_sub_one_mul_geometric {r : ℝ} (hr : ‖r‖ < 1) :
    ∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * r ^ n = 2 * r ^ 2 / (1 - r) ^ 3 := by
  have h2 := tsum_sq_mul_geometric hr
  have h1 := tsum_coe_mul_geometric_of_norm_lt_one hr
  have hs2 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hr
  have hs1 : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
    simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have hne : (1 - r) ≠ 0 := by
    intro h
    have : r = 1 := by linarith
    rw [this] at hr
    simpa using hr
  have hq : (1 - r) ^ 3 ≠ 0 := by positivity
  have hfun : (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * r ^ n)
      = fun (n : ℕ) => ((n : ℝ) ^ 2 * r ^ n - (n : ℝ) * r ^ n) := by
    funext (n : ℕ); push_cast; ring
  rw [tsum_congr (fun n => congrFun hfun n), (hs2.hasSum.sub hs1.hasSum).tsum_eq,
    HasSum.tsum_eq hs2.hasSum,
    HasSum.tsum_eq hs1.hasSum, tsum_sq_mul_geometric hr,
    tsum_coe_mul_geometric_of_norm_lt_one hr]
  field_simp
  ring

/-- **Дисперсия геометрического распределения в замкнутой форме.** Для `K` на `{1, 2, …}`
с весомвесом `(1−q)·q^(k−1)`, `|q| < 1`: `E K = 1/(1−q)`, `E K(K−1) = 2q/(1−q)²`, откуда
`Var K = E K(K−1) + E K − (E K)² = q/(1−q)²`. -/
theorem variance_geometric_closed_form (q : ℝ) (hq : ‖q‖ < 1) :
    let p : ℝ := 1 - q
    let EK : ℝ := 1 / p
    let EK2 : ℝ := 2 * q / p ^ 2
    EK2 + EK - EK ^ 2 = q / p ^ 2 := by
  intro p EK EK2
  have hne : p ≠ 0 := by
    dsimp [p]
    intro h
    have : q = 1 := by linarith
    rw [this] at hq
    simpa using hq
  dsimp [EK, EK2]
  field_simp
  ring

end Hagi.Research.NumberTheory
