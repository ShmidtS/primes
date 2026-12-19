import Hagi.State.StormStep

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
Стохастическая версия Cutkosky–Orabona (`E‖e‖²`-рекурсия с `σ²` и `L²‖Δw‖²`,
скорость `O(T^{-1/3})`) требует вероятностного носителя и остаётся отдельной задачей. -/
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

end Hagi.State.TrueStorm
