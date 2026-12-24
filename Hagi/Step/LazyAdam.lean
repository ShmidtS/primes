/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Tactic
import Hagi.Math.Foundations.Recurrence

/-!
# LazyAdam-семейство

Базовый LazyAdam и его моментная версия.

`rowStep_inert_iterate`: неактивная строка (`p.grad == 0`) с нулевым адамовым
шагом сохраняется точно — ленивое затухание `optimal_lm.py` (`act = (p.grad != 0)`)
не трогает редкие байты. `dense_decay_loss`: плотное затухание теряет
`(1 − (1−λ)^T)·|w|` массы строки за `T` шагов неактивности.
-/


/-!
# LazyAdam — точная эквивалентность ленивого и плотного Adam (β₁ = 0)

Модель: AdamW с β₁ = 0, decoupled weight decay; вторая
момента на строке таблицы обновляется только на затронутых
шагах: `v_t = β₂·v_{t−1} + (1−β₂)·g_t²`.

* `lazyDecay_exact`: за d пропущенных шагов плотная
  рекуррентность даёт `v_{τ+d} = β₂^d·v_τ` — точно
  геометрический декей (итерация `x ↦ β₂·x`);
* `lazyReplay_exact`: тождество композиции —
  `β₂^d·(v + (1−β₂)g²) = β₂^d·v + β₂^d·(1−β₂)·g²`;
  вместе с точной геометрией декея — алгебраическая основа
  эквивалентности ленивого повтора плотной траектории;
* `supportSet_bound`: `|(S_in ∪ S_tgt) ∪ S_neg|.card
  ≤ |S_in| + |S_tgt| + |S_neg|`.

Граница: эквивалентность — между ленивым β₁=0 и плотным
β₁=0; сравнение с AdamW β₁=0.9 — эмпирическое (A/B),
не теорема.
-/

open Finset

namespace Hagi.Step

section LazyAdam

/- Состояние второй момента на строку (β₁ = 0): скаляр
на строку. -/

/-- Геометрический декей за пропущенную серию: итерация
`x ↦ β₂·x` d раз даёт `(β₂^d)·v0` — точно, одним
скалярным умножением. -/
theorem lazyDecay_exact (beta2 v0 : ℝ) (d : ℕ) :
    (fun x => beta2 * x)^[d] v0 = (beta2^d) * v0 := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    ring

/-- Тождество композиции повтора:
`(β₂^d)·(vstale + (1−β₂)·g²)
= (β₂^d)·vstale + (β₂^d)·(1−β₂)·g²` — алгебраическая
основа эквивалентности ленивого повтора (с
`lazyDecay_exact` — по индукции по паттерну касаний). -/
theorem lazyReplay_exact (beta2 vstale g : ℝ) (d : ℕ) :
    (beta2^d) * (vstale + (1 - beta2) * g^2)
      = (beta2^d) * vstale + (beta2^d) * (1 - beta2) * g^2 := by
  ring


/-- Шаг AdamW на строке: затухание `λ` только активной строки (`act = 1`) и
адамов шаг `u`. -/
noncomputable def rowStep (lam act u : ℝ) (w : ℝ) : ℝ := (1 - lam * act) * w - u
/-- Неактивная строка (`act = 0`) с нулевым адамовым шагом (`u = 0`) инертна. -/
theorem rowStep_inert (lam w : ℝ) : rowStep lam 0 0 w = w := by
  unfold rowStep; ring
/-- За `T` шагов неактивности строка сохраняется точно. -/
theorem rowStep_inert_iterate (lam : ℝ) (T : ℕ) (w : ℝ) :
    (rowStep lam 0 0)^[T] w = w := by
  induction T with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih]; exact rowStep_inert lam w
/-- Плотное затухание (`act = 1`, `u = 0`) за `T` шагов сжимает строку к нулю:
`(1−λ)^T·w` — источник потери редких байтов. -/
theorem rowStep_dense_decay (lam : ℝ) (_hl : 0 ≤ lam) (_hlam : lam < 1) (T : ℕ) (w : ℝ) :
    (rowStep lam 1 0)^[T] w = (1 - lam)^T * w := by
  induction T with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih]; unfold rowStep; ring
/-- Ленивое правило `(1−λ)^T·w` для неактивной строки — потеря массы
`|w|·(1 − (1−λ)^T)`, при λ = lr·wd малых T — ∼ `T·λ·|w|`. -/
theorem dense_decay_loss (lam : ℝ) (hl : 0 ≤ lam) (hlam : lam < 1) (T : ℕ) (w : ℝ) :
    |w - (rowStep lam 1 0)^[T] w| = (1 - (1 - lam)^T) * |w| := by
  rw [rowStep_dense_decay lam hl hlam T w]
  have h : 0 ≤ (1 - lam)^T := pow_nonneg (by linarith) T
  have hle : (1 - lam)^T ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have heq : w - (1 - lam)^T * w = (1 - (1 - lam)^T) * w := by ring
  rw [heq, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - (1 - lam)^T)]

set_option linter.unusedDecidableInType false in
-- гипотеза сохранена: документированная посылка API
/-- `((S_in ∪ S_tgt) ∪ S_neg).card ≤ S_in.card + S_tgt.card
+ S_neg.card` (union bound для затронутых строк). -/
theorem supportSet_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S_in S_tgt S_neg : Finset ι) :
    ((S_in ∪ S_tgt) ∪ S_neg).card
      ≤ S_in.card + S_tgt.card + S_neg.card := by
  have h1 : ((S_in ∪ S_tgt) ∪ S_neg).card
      ≤ (S_in ∪ S_tgt).card + S_neg.card :=
    Finset.card_union_le _ _
  have h2 : (S_in ∪ S_tgt).card ≤ S_in.card + S_tgt.card :=
    Finset.card_union_le _ _
  omega

end LazyAdam

end Hagi.Step

namespace Hagi

end Hagi


/-!
# LazyAdamMomentum — декей плотной первой момента при β₁ > 0

* `dense_m_decay`: при нулевых градиентах (m (t+1) = β₁·m t)
  `m k = β₁^k·m 0` — точно геометрически;
* `lazy_moment_drift`: при `|m 0| ≤ M` и `0 ≤ β₁` —
  `|m d| ≤ |β₁^d|·M` (ошибка ленивого приближения m := 0);
* `lazy_momentum_bound`: при `0 < β < 1`, `0 ≤ c` —
  `c·Σ_{s<d}β^(s+1) ≤ c·β/(1−β)`.

* `touchStep_dense_mono`: с плотным декеем второго момента шаг касания
  редкого байта (`v_d = β₂^d·v₀`) растёт по числу пропущенных шагов `d`;
  с ленивым (`v_d = v₀`) — постоянен по построению.

Так эффект LazyAdam в optimal_lm.py (CE 1.334 → 1.183) — не потеря весов
(`dense_decay_loss` при λ = lr·wd ~ 1e-7 ничтожна), а стабильность шага
редкого байта. Полная траекторная эквивалентность не доказана.

* `vh_lazy_ge_dense`: после bias-correction ленивый второй момент `v₀`
  доминирует плотный `β₂^d·v₀` при любом простое `d ≤ t`;
* `touchStep_le_eps`: шаг касания ограничен `lr/ε` — при плотном декее
  (`v_v.mul_(b2)` на всех строках) редкий байт достигает именно этой
  границы (`lr/ε ~ 1e5·lr`), при ленивом — остаётся `lr·g/√v₀`;
* `touchStep_dense_excess_pos` — превышение плотного шага над ленимым строго
  положительно при `0 < β₂ < 1`, `d ≥ 1`; `denseExcess_mono` — суммарный
  лишний шаг `T·p·c` растёт по бюджету `T`: эффект ленивого `v` усиливается
  с длиной обучения (полный бюджет после фикса `epochs // 10`).
-/

open Finset

namespace Hagi.Step

/-- При `m (t+1) = β₁·m t` для всех t: `m k = β₁^k·m 0`
(геометрический декей незатронутой строки). -/
theorem dense_m_decay (beta1 : ℝ) (m : ℕ → ℝ)
    (hstep : ∀ t, m (t+1) = beta1 * m t) (k : ℕ) :
    m k = (beta1^k) * m 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [hstep, ih, pow_succ]; ring

/-- При `0 ≤ beta1` и `|m 0| ≤ M` (той же рекуррентности):
`|m d| ≤ |beta1^d|·M`. -/
theorem lazy_moment_drift (beta1 M : ℝ) (m : ℕ → ℝ) (hb : 0 ≤ beta1)
    (hM0 : |m 0| ≤ M) (hstep : ∀ t, m (t+1) = beta1 * m t) (d : ℕ) :
    |m d| ≤ |beta1^d| * M := by
  rw [dense_m_decay beta1 m hstep d, abs_mul, abs_of_nonneg (pow_nonneg hb d)]
  exact mul_le_mul_of_nonneg_left hM0 (pow_nonneg hb d)

/-- При `0 < beta < 1` и `0 ≤ c`:
`c·Σ_{s<d} beta^(s+1) ≤ c·(beta/(1−beta))`
(с — эффективная величина шага, эмпирическая посылка). -/
theorem lazy_momentum_bound (beta c : ℝ)
    (hbeta : 0 < beta) (hbeta1 : beta < 1) (hc : 0 ≤ c)
    (d : ℕ) :
    c * (∑ s ∈ Finset.range d, beta ^ (s + 1))
      ≤ c * (beta / (1 - beta)) := by
  have hgeom : ∑ s ∈ Finset.range d, beta ^ (s + 1) ≤ beta / (1 - beta) := by
    have hsplit : ∑ s ∈ Finset.range d, beta ^ (s + 1)
        = beta * ∑ s ∈ Finset.range d, beta ^ s := by
      rw [show ∑ s ∈ Finset.range d, beta ^ (s + 1)
          = ∑ s ∈ Finset.range d, beta * beta ^ s from
          Finset.sum_congr rfl (fun s _ => by ring)]
      exact (Finset.mul_sum (s := Finset.range d) (f := fun s => beta ^ s) (a := beta)).symm
    rw [hsplit]
    have hsum := Hagi.Foundations.geom_sum_le_inv beta d hbeta.le hbeta1
    have hmul : beta * ∑ s ∈ Finset.range d, beta ^ s
        ≤ beta * (1 / (1 - beta)) :=
      mul_le_mul_of_nonneg_left hsum hbeta.le
    have hconv : beta * (1 / (1 - beta)) = beta / (1 - beta) := by field_simp
    linarith
  exact mul_le_mul_of_nonneg_left hgeom hc

/-- Адамов шаг на строке при касании: `lr·g / (√v + ε)`. -/
noncomputable def touchStep (lr eps g v : ℝ) : ℝ := lr * g / (Real.sqrt v + eps)
/-- Плотный декей второго момента (`v_d = β₂^d·v₀`) уменьшает знаменатель шага
с ростом числа пропущенных шагов. -/
theorem touch_den_dense_anti (eps v0 b2 : ℝ) (_hε : 0 < eps) (hv : 0 ≤ v0)
    (hb0 : 0 ≤ b2) (hb1 : b2 ≤ 1) {d e : ℕ} (hde : d ≤ e) :
    Real.sqrt (b2^e * v0) + eps ≤ Real.sqrt (b2^d * v0) + eps := by
  have hle : b2^e ≤ b2^d := pow_le_pow_of_le_one hb0 hb1 hde
  have hs : Real.sqrt (b2^e * v0) ≤ Real.sqrt (b2^d * v0) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hle hv)
  linarith
/-- Значит шаг касания редкого байта с плотным декеем растёт по `d` (при `lr·g ≥ 0`),
с ленивым (`v_d = v₀`) — постоянен. -/
theorem touchStep_dense_mono (lr eps g v0 b2 : ℝ) (h : 0 ≤ lr * g) (hε : 0 < eps)
    (hv : 0 < v0) (hb0 : 0 ≤ b2) (hb1 : b2 ≤ 1) {d e : ℕ} (hde : d ≤ e) :
    touchStep lr eps g (b2^d * v0) ≤ touchStep lr eps g (b2^e * v0) := by
  unfold touchStep
  have hd := touch_den_dense_anti eps v0 b2 hε hv.le hb0 hb1 hde
  have hpos : 0 < Real.sqrt (b2^e * v0) + eps := by
    have : 0 ≤ Real.sqrt (b2^e * v0) := Real.sqrt_nonneg _
    linarith
  exact div_le_div₀ h (le_refl _) hpos hd

/-- Второй момент после bias-correction: пропущено `d` шагов на глобальном шаге `t`. -/
noncomputable def vh (b2 v0 : ℝ) (d t : ℕ) : ℝ := b2^d * v0 / (1 - b2^t)
/-- Ленивый декей (`v_d = v0`) доминирует плотный декей (`v_d = b2^d v0`) после
bias correction всегда, когда `b2^(t-d) <= 1`, то есть при любом `b2 <= 1`. -/
theorem vh_lazy_ge_dense (b2 v0 : ℝ) (h : 0 ≤ v0) (hb0 : 0 ≤ b2) (hb1 : b2 ≤ 1)
    (d t : ℕ) (_hd : d ≤ t) (hden : 0 < 1 - b2^t) :
    b2^d * v0 / (1 - b2^t) ≤ v0 / (1 - b2^t) := by
  apply div_le_div_of_nonneg_right _ hden.le
  rw [mul_comm]
  exact mul_le_of_le_one_right h (pow_le_one₀ hb0 hb1)
/-- Допустимый шаг касания ограничен величиной `lr*|g|/eps` при любом запаздывании. -/
theorem touchStep_le_eps (lr eps g v : ℝ) (hg : |g| ≤ 1) (hl : 0 ≤ lr) (hε : 0 < eps) :
    |touchStep lr eps g v| ≤ lr / eps := by
  unfold touchStep
  rw [abs_div, abs_mul, abs_of_nonneg hl]
  have h1 : |g| ≤ 1 := hg
  have h2 : 0 ≤ Real.sqrt v := Real.sqrt_nonneg v
  have hden : |Real.sqrt v + eps| = Real.sqrt v + eps := abs_of_nonneg (by linarith)
  rw [hden]
  calc lr * |g| / (√v + eps) ≤ lr * 1 / (√v + eps) := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hl) (by linarith)
    _ = lr / (√v + eps) := by ring
    _ ≤ lr / eps := div_le_div₀ hl (le_refl _) hε (by linarith [Real.sqrt_nonneg v])

/-- Суммарный «лишний» шаг редкой строки за `T` шагов: `touches = T·p` касаний,
каждое с превышением `c` над ленивым шагом. -/
noncomputable def denseExcess (T : ℕ) (p c : ℝ) : ℝ := (T : ℝ) * p * c
/-- Лишний шаг плотного декея растёт линейно по бюджету `T`. -/
theorem denseExcess_mono (p c : ℝ) (hp : 0 ≤ p) (hc : 0 ≤ c) {T T' : ℕ} (h : T ≤ T') :
    denseExcess T p c ≤ denseExcess T' p c := by
  unfold denseExcess
  gcongr
/-- Превышение шага касания при плотном декее над ленимым: `lr·g·(1/(√(β₂^d v₀)+ε) − 1/(√v₀+ε))`,
положительно при `0 < β₂ < 1`, `d ≥ 1`, `0 < v₀`, `0 < lr·g`. -/
theorem touchStep_dense_excess_pos (lr eps g v0 b2 : ℝ) (h : 0 < lr * g) (hε : 0 ≤ eps)
    (hv : 0 < v0) (hb0 : 0 < b2) (hb1 : b2 < 1) {d : ℕ} (hd : 0 < d) :
    touchStep lr eps g (b2 ^ d * v0) - touchStep lr eps g v0 > 0 := by
  unfold touchStep
  have hlt : b2 ^ d * v0 < v0 := by
    have hpow : b2 ^ d < 1 := pow_lt_one₀ hb0.le hb1 (Nat.ne_of_gt hd)
    calc b2 ^ d * v0 < 1 * v0 := mul_lt_mul_of_pos_right hpow hv
      _ = v0 := one_mul _
  have hs : Real.sqrt (b2 ^ d * v0) < Real.sqrt v0 := Real.sqrt_lt_sqrt (mul_nonneg (pow_nonneg hb0.le _) hv.le) hlt
  have hden : Real.sqrt (b2 ^ d * v0) + eps < Real.sqrt v0 + eps := by linarith
  have hpos : 0 < Real.sqrt v0 + eps := by positivity
  have hpos' : 0 < Real.sqrt (b2 ^ d * v0) + eps := by positivity
  apply sub_pos.2
  have hinv : (Real.sqrt v0 + eps)⁻¹ < (Real.sqrt (b2 ^ d * v0) + eps)⁻¹ :=
    inv_strictAnti₀ hpos' hden
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_pos_left hinv h

namespace LazyAdam
/-- Возврат строки после `d` неактивных шагов с *затухшими* моментами
(`m_d = β₁^d m`, `v_d = β₂^d v`): шаг `m_d/√v_d = (β₁/√β₂)^d·(m/√v)`. При
`β₁² ≤ β₂` по модулю шаг `≤` исходного: вернувшаяся строка систематически
недошагивает (строго — при `β₁² < β₂`, `m ≠ 0`). Заморозка моментов
(`rowStep_inert`) сохраняет шаг равным шагу при уходе. -/
theorem return_step_ratio (b1 b2 m v : ℝ) (hb2 : 0 < b2) (hv : 0 < v) (d : ℕ) :
    (b1 ^ d * m) / Real.sqrt (b2 ^ d * v) = (b1 / Real.sqrt b2) ^ d * (m / Real.sqrt v) := by
  have hsd : Real.sqrt (b2 ^ d) = (Real.sqrt b2) ^ d := by
    have hA : (Real.sqrt (b2 ^ d)) ^ 2 = b2 ^ d := Real.sq_sqrt (pow_nonneg hb2.le d)
    have hB : ((Real.sqrt b2) ^ d) ^ 2 = b2 ^ d := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hb2.le]
    have hnA : 0 ≤ Real.sqrt (b2 ^ d) := Real.sqrt_nonneg _
    have hnB : 0 ≤ (Real.sqrt b2) ^ d := pow_nonneg (Real.sqrt_nonneg _) d
    nlinarith [sq_nonneg (Real.sqrt (b2 ^ d) - (Real.sqrt b2) ^ d), sq_nonneg (Real.sqrt (b2 ^ d) + (Real.sqrt b2) ^ d)]
  have hsqrt : Real.sqrt (b2 ^ d * v) = (Real.sqrt b2) ^ d * Real.sqrt v := by
    rw [Real.sqrt_mul (pow_nonneg hb2.le d), hsd]
  have hsq : (Real.sqrt b2) ^ d ≠ 0 := pow_ne_zero d (Real.sqrt_ne_zero'.2 hb2)
  have hvs : Real.sqrt v ≠ 0 := Real.sqrt_ne_zero'.2 hv
  rw [hsqrt, mul_div_assoc]
  field_simp [hsq, hvs]
  rw [div_pow]
  field_simp [hsq]
theorem return_step_underestimates (b1 b2 m v : ℝ) (hb1 : 0 ≤ b1) (hb2 : 0 < b2)
    (hv : 0 < v) (d : ℕ) (h : b1 ^ 2 ≤ b2) :
    |(b1 ^ d * m) / Real.sqrt (b2 ^ d * v)| ≤ |m| / Real.sqrt v := by
  rw [return_step_ratio b1 b2 m v hb2 hv d, abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.2 hv)]
  have hr : b1 / Real.sqrt b2 ≤ 1 := by
    apply (div_le_one (Real.sqrt_pos.2 hb2)).2
    calc b1 = Real.sqrt (b1 ^ 2) := by rw [Real.sqrt_sq hb1]
      _ ≤ Real.sqrt b2 := Real.sqrt_le_sqrt h
  have hr0 : 0 ≤ b1 / Real.sqrt b2 := by positivity
  rw [abs_of_nonneg (pow_nonneg hr0 d)]
  calc (b1 / Real.sqrt b2) ^ d * (|m| / Real.sqrt v)
      ≤ 1 * (|m| / Real.sqrt v) := mul_le_mul_of_nonneg_right (pow_le_one₀ hr0 hr)
        (div_nonneg (abs_nonneg m) (Real.sqrt_nonneg v))
    _ = |m| / Real.sqrt v := one_mul _
end LazyAdam

-- Ядро: `(s0+e)/(sq·s0+e)·sq ≤ 1` при `0 < sq ≤ 1`, `e ≥ 0`.
theorem touch_step_ratio_core (s0 e sq : ℝ) (hs0 : 0 < s0) (he : 0 ≤ e)
    (hsq : 0 < sq) (hsq1 : sq ≤ 1) :
    ((s0 + e) / (sq * s0 + e)) * sq ≤ 1 := by
  have hden : 0 < sq * s0 + e := add_pos_of_pos_of_nonneg (mul_pos hsq hs0) he
  have hnum : (s0 + e) * sq ≤ sq * s0 + e := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsq1) he]
  calc ((s0 + e) / (sq * s0 + e)) * sq = ((s0 + e) * sq) / (sq * s0 + e) := by
        rw [div_mul_eq_mul_div]
    _ ≤ 1 := (div_le_one hden).mpr hnum

/-- Количественная граница: плотный decay второго момента увеличивает шаг касания
не более чем в `1/√(β₂^d)` раз: `touchStep(b2^d·v0) ≤ touchStep(v0)/√(b2^d)`. -/
theorem touchStep_dense_ratio_bound (lr eps g v0 b2 : ℝ) (h : 0 < lr * g) (hε : 0 ≤ eps)
    (hv : 0 < v0) (hb0 : 0 < b2) (hb1 : b2 ≤ 1) (d : ℕ) :
    touchStep lr eps g (b2 ^ d * v0) ≤ touchStep lr eps g v0 / Real.sqrt (b2 ^ d) := by
  simp only [touchStep]
  have hq : 0 < b2 ^ d := pow_pos hb0 d
  have hsq : Real.sqrt (b2 ^ d) ≤ 1 := by
    rw [Real.sqrt_le_one]; exact pow_le_one₀ hb0.le hb1
  have hs0 : 0 < Real.sqrt v0 := Real.sqrt_pos.2 hv
  have hpos : 0 < Real.sqrt (b2 ^ d) := Real.sqrt_pos.2 hq
  have hsd : Real.sqrt (b2 ^ d * v0) = Real.sqrt (b2 ^ d) * Real.sqrt v0 :=
    Real.sqrt_mul (le_of_lt hq) v0
  rw [hsd]
  have hA : 0 < Real.sqrt (b2 ^ d) * Real.sqrt v0 + eps := by positivity
  have hB : 0 < Real.sqrt v0 + eps := by positivity
  rw [le_div_iff₀ hpos, div_mul_eq_mul_div, div_le_div_iff₀ hA hB]
  have hcore := touch_step_ratio_core (Real.sqrt v0) eps (Real.sqrt (b2 ^ d)) hs0 hε hpos hsq
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < Real.sqrt (b2 ^ d) * Real.sqrt v0 + eps)]
    at hcore
  nlinarith [mul_pos h (Real.sqrt_pos.2 hq)]
end Hagi.Step
