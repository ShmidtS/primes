import Hagi.State.StormStep
import Mathlib.Algebra.Field.GeomSum

/-!
# Истинный STORM (Cutkosky–Orabona 2019) vs вырожденная рекурсия

`recursiveMomentum` в `Hagi.State.StormStep` определена как
`m (t+1) = g (t+1) + (1−β)(m t − g t)`, где `g t` — градиент шага `t`
(другой батч). По `recursive_gap_decay` она телескопируется:
`m t = g t + (1−β)^t (m₀ − g 0)` — сырой градиент плюс затухающая копия
стартового сдвига; ни инерции, ни снижения дисперсии шума.

Истинный STORM оценивает на шаге `t+1` **оба** градиента на **одном** батче
`ξ (t+1)`: `gNew (t+1) = ∇f(w (t+1); ξ (t+1))`, `gOld (t+1) = ∇f(w t; ξ (t+1))`:

`d (t+1) = gNew (t+1) + (1−β) (d t − gOld (t+1))`.

Тогда ошибка `d t − ∇F(w t)` рекурсивно выражается через разности
`(gNew − gOld)` и `(∇F(w t) − ∇F(w t−1))` — стохастичность входит только
через разности, дисперсия которых `≤ L² ‖w t − w (t−1)‖²` убывает при
сходимости. Для вырожденной рекурсии шум входит сырым `g t`.
-/

open Hagi.State.StormStep
open Hagi.State.DotP

namespace Hagi.State.TrueStorm

variable {n : ℕ}

/-- Истинный момент STORM: `d (t+1) = gNew (t+1) + (1−β)(d t − gOld (t+1))`,
оба потока — один и тот же батч `ξ (t+1)`. -/
def trueStorm (gNew gOld : ℕ → Fin n → ℝ) (β : ℝ) (d₀ : Fin n → ℝ) :
    ℕ → Fin n → ℝ
  | 0 => d₀
  | t + 1 => gNew (t + 1) + (1 - β) • (trueStorm gNew gOld β d₀ t - gOld (t + 1))

/-- **Декомпозиция Cutkosky–Orabona.** Ошибка момента относительно истинного
градиента `F t := ∇F(w t)` на шаге `t+1` равна
`(1−β)(d t − F t) + (gNew (t+1) − gOld (t+1)) + β·gOld (t+1) + (1−β)·F t − F (t+1)`
— стохастичность входит только через разности `gNew − gOld` (один батч) и через
сдвиг истинного градиента `F (t+1) − F t`. -/
theorem trueStorm_err_decomp (gNew gOld F : ℕ → Fin n → ℝ) (β : ℝ) (d₀ : Fin n → ℝ)
    (t : ℕ) : trueStorm gNew gOld β d₀ (t + 1) - F (t + 1) =
      (1 - β) • (trueStorm gNew gOld β d₀ t - F t)
        + ((gNew (t + 1) - gOld (t + 1)) + β • gOld (t + 1)
            + (1 - β) • F t - F (t + 1)) := by
  rw [trueStorm]
  module

/-- **Чистая форма разностей (детерминированная посылка).** При `gOld (t+1) = F t`
в точности (а не по условному ожиданию — шум выборки здесь нулевой) ошибка момента
удовлетворяет `e (t+1) = (1−β) e t + (gNew (t+1) − gOld (t+1)) − (F (t+1) − F t)`.
Стохастическая версия Cutkosky–Orabona (`E‖e‖²`-рекурсия с `σ²` и дрейфом `β·D`)
формализована на истории батчей: `Hagi.Probability.stormHist_bound_noise_drift`.
Скорость `O(T^{-1/3})` для last-iterate — следующий шаг (спуск + descent-лемма). -/
theorem trueStorm_err_rec (gNew gOld F : ℕ → Fin n → ℝ) (β : ℝ) (d₀ : Fin n → ℝ)
    (hOld : ∀ t, gOld t = F (t - 1)) (t : ℕ) :
    trueStorm gNew gOld β d₀ (t + 1) - F (t + 1) =
      (1 - β) • (trueStorm gNew gOld β d₀ t - F t)
        + (gNew (t + 1) - gOld (t + 1)) - (F (t + 1) - F t) := by
  rw [trueStorm_err_decomp]
  have h : gOld (t + 1) = F t := by rw [hOld]; simp
  rw [h]
  module

/-- **Контраст: вырожденная рекурсия не накапливает разности.** Для
`recursiveMomentum` при `m₀ = 0` момент равен `g t − (1−β)^t • g 0`: поправка —
затухающая копия стартового градиента (сырой шум), а не сумма разностей. -/
theorem recursive_momentum_zero_init (g : ℕ → Fin n → ℝ) (β : ℝ) (t : ℕ) :
    recursiveMomentum g β 0 t = g t - ((1 - β) ^ t) • g 0 := by
  have h := recursive_gap_decay n g β 0 t
  funext i
  have hi := congrFun h i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
  linarith

/-- **Различитель.** Если поток градиентов стационарен (`g t = g 0` для `t ≤ T`),
при постоянном потоке (`F t = F 0`, `gNew = gOld = F`) истинный момент,
стартовавший из `F 0`, остаётся равным `F 0` без затухающих слагаемых, а
вырожденная рекурсия при `m₀ = 0` даёт `g t − (1−β)^t • g 0 ≠ g t`. -/
theorem trueStorm_exact_on_consistent (F : ℕ → Fin n → ℝ) (β : ℝ) (hF : ∀ t, F t = F 0) :
    trueStorm F F β (F 0) t = F 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [trueStorm, ih, hF, sub_self, smul_zero, add_zero]

/-- Норма шага momentum: `‖(1−β)•a + z‖ ≤ (1−β)‖a‖ + σ` при `β ≤ 1`, `‖z‖ ≤ σ`. -/
theorem norm_step_bound {n : ℕ} (β σ : ℝ) (a z : Fin n → ℝ) (hβ : β ≤ 1) (hz : ‖z‖ ≤ σ) :
    ‖(1 - β) • a + z‖ ≤ (1 - β) * ‖a‖ + σ := by
  have h : 0 ≤ 1 - β := by linarith
  calc ‖(1 - β) • a + z‖ ≤ ‖(1 - β) • a‖ + ‖z‖ := norm_add_le _ _
    _ = ‖(1 - β : ℝ)‖ * ‖a‖ + ‖z‖ := by rw [norm_smul]
    _ = (1 - β) * ‖a‖ + ‖z‖ := by rw [Real.norm_eq_abs, abs_of_nonneg h]
    _ ≤ (1 - β) * ‖a‖ + σ := add_le_add_right hz _

/-- Сдвиг геометрической суммы с аффинным членом: `r·(r^T·c + σ·Σ_{k<T} r^k) + σ
= r^(T+1)·c + σ·Σ_{k<T+1} r^k` (включая `r = 1`). -/
theorem geom_shift_affine (r σ c : ℝ) (T : ℕ) :
    r * (r ^ T * c + σ * ∑ k ∈ Finset.range T, r ^ k) + σ =
      r ^ (T + 1) * c + σ * ∑ k ∈ Finset.range (T + 1), r ^ k := by
  rcases eq_or_ne r 1 with hr | hr
  · subst hr
    have hT : (∑ k ∈ Finset.range T, (1 : ℝ) ^ k) = T := by simp
    have hT1 : (∑ k ∈ Finset.range (T + 1), (1 : ℝ) ^ k) = T + 1 := by simp
    rw [hT, hT1]
    simp
    ring
  · rw [geom_sum_eq hr, geom_sum_eq hr]
    have hd : r - 1 ≠ 0 := sub_ne_zero.mpr hr
    field_simp
    ring

/-- Детерминированная скорость истинного STORM: если разность
`(gNew − gOld)(t+1) − (F(t+1) − F t)` ограничена по норме величиной `σ` (шум батча),
то ошибка момента убывает как геометрическая прогрессия с знаменателем `1−β`
плюс накопленный шум: `‖e T‖ ≤ (1−β)^T‖e 0‖ + σ·Σ_{k<T} (1−β)^k`
(при `β ≤ 1`, `σ ≥ 0`). -/
theorem trueStorm_rate_bound (gNew gOld F : ℕ → Fin n → ℝ) (β σ : ℝ) (d₀ : Fin n → ℝ)
    (hβ : β ≤ 1) (hσ : 0 ≤ σ) (hOld : ∀ t, gOld t = F (t - 1))
    (hnoise : ∀ t, ‖(gNew (t + 1) - gOld (t + 1)) - (F (t + 1) - F t)‖ ≤ σ) :
    ∀ T,
    ‖trueStorm gNew gOld β d₀ T - F T‖ ≤
      (1 - β) ^ T * ‖d₀ - F 0‖ + σ * ∑ k ∈ Finset.range T, (1 - β) ^ k := by
  intro T
  induction T with
  | zero => simp [trueStorm]
  | succ T ih =>
      rw [trueStorm_err_rec gNew gOld F β d₀ hOld T]
      generalize he : trueStorm gNew gOld β d₀ T - F T = e at ih ⊢
      have hz : ‖gNew (T + 1) - gOld (T + 1) - (F (T + 1) - F T)‖ ≤ σ := hnoise T
      have hstep : ‖(1 - β) • e + (gNew (T + 1) - gOld (T + 1)) - (F (T + 1) - F T)‖
          ≤ (1 - β) * ‖e‖ + σ := by
        have := norm_step_bound (n := n) β σ e
          (gNew (T + 1) - gOld (T + 1) - (F (T + 1) - F T)) hβ hz
        convert this using 1 <;> ring
      have h1 : (1 - β) * ‖e‖
          ≤ (1 - β) * ((1 - β) ^ T * ‖d₀ - F 0‖ + σ * ∑ k ∈ Finset.range T, (1 - β) ^ k) :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      show ‖(1 - β) • e + (gNew (T + 1) - gOld (T + 1)) - (F (T + 1) - F T)‖ ≤ _
      linarith [geom_shift_affine (1 - β) σ ‖d₀ - F 0‖ T]

open Finset in
/-- **Потолок накопленного шума при постоянном `β`.** В `trueStorm_rate_bound` ошибка
момента ограничена геометрическим членом `(1−β)^T‖e₀‖` и накопленным шумом
`σ·Σ_{k<T}(1−β)^k`; для `0 < β ≤ 1` шум не превышает `σ/β` — стационарный уровень, от
которого постоянный `β` не избавляет (числа: `β = 0.9, σ = 0.1` → средняя `‖e_T‖ ≈ 0.28`
не убывается). Значит для сходимости при пакетном шуме нужно `β_T → 1`
(Cutkosky–Orabona) или однобатчевая пара с малым `σ`. -/
theorem geom_noise_le (σ β : ℝ) (hσ : 0 ≤ σ) (hβ : 0 < β) (hβ1 : β ≤ 1) (T : ℕ) :
    σ * ∑ k ∈ range T, (1 - β) ^ k ≤ σ / β := by
  rcases eq_or_ne β 1 with h | h
  · subst h
    have h0 : ∀ k : ℕ, ((1 : ℝ) - 1) ^ k = if k = 0 then 1 else 0 := by
      intro k; cases k <;> simp
    rw [sum_congr rfl (fun k _ => h0 k)]
    cases T <;> simp [hσ]
  · have hlt : (1 : ℝ) - β < 1 := by linarith
    have hnn : 0 ≤ 1 - β := by linarith
    have hsum : ∑ k ∈ range T, (1 - β) ^ k = (1 - (1 - β) ^ T) / β := by
      rw [(geom_sum_eq (x := (1 : ℝ) - β) (ne_of_lt hlt)) T]
      have h1 : (1 : ℝ) - β - 1 = -β := by ring
      rw [h1]
      field_simp
      ring
    rw [hsum]
    have hpow : 0 ≤ (1 - β) ^ T := pow_nonneg hnn T
    have hnum : 1 - (1 - β) ^ T ≤ 1 := by linarith
    calc σ * ((1 - (1 - β) ^ T) / β) = (σ / β) * (1 - (1 - β) ^ T) := by
          field_simp
      _ ≤ (σ / β) * 1 := mul_le_mul_of_nonneg_left hnum (div_nonneg hσ hβ.le)
      _ = σ / β := mul_one _

end Hagi.State.TrueStorm
