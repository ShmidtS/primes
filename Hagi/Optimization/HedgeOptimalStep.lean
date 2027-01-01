import Mathlib.Tactic
import Hagi.Optimization.MirrorHedge
import Hagi.Optimization.MirrorHedgeWealth

/-!
# HedgeOptimalStep: оптимальный шаг Hedge и закон его масштабирования

`hedge_causal_regret` даёт причинную границу

`R ≤ T · KL(ρ‖ρ₀) + n · (M − m)² / (8T)`

где `T` — обратный шаг (`η = 1/T`). В такой форме `T` входит в два слагаемых с
противоположными знаками: первое растёт по `T`, второе убывает. Граница верна, но
**выбор шага** из неё не следует — а шаг как раз и задают в коде.

Здесь выводится недостающее:

* `two_term_min` — бюджет любого шага не меньше `2√(A·B)`: `A·T + B/T ≥ 2√(A·B)`.
  Значит оптимум — нижняя граница, дешевле шага не бывает.
* `two_term_eq_at_optimum` — в точке `T* = √(B/A)` бюджет **равен** `2√(A·B)`, то есть
  нижняя граница достижима, а не только нестрога.
* `hedge_regret_at_optimal_step` — подстановка `T*` в причинную границу даёт
  `2√(KL·B)` при `B = n(M−m)²/8`: регрет растёт как `√n`, а не как `n`.
* `hedge_optimal_step_form` — сам оптимальный шаг: `η* = √(KL/B)`.
* `hedge_step_quarter_horizon_halves` — **закон масштабирования**: `η* ∝ 1/√n`,
  поэтому горизонт ×4 даёт шаг ÷2.

Подстановка чисел требует аккуратности в двух местах, и оба уже приводили к ошибке (P2-126):
`M − m` — это диапазон **потерь** (при клипе потерь в `[0, 1]` он равен `1`, а не потолку
логитов), и `n` — число **шагов обновления**, а не `1`. При `KL ≈ ln 7` и `M − m = 1` формула
даёт `η* = 3.9455/√n`, то есть для книги в десятки тысяч шагов `0.012…0.019` — именно в этой
области лежит измеренный минимум `0.015`. Полезна здесь не константа, а **закон** `η* ∝ 1/√n`:
он и переносится между горизонтами, тогда как число — нет.

Следствие для кода: постоянный шаг (скажем `0.05`) верен лишь для одного горизонта.
При неизменном шаге в границе доминирует `n·(M−m)²/(8T)`, растущее линейно по `n`;
при `η*` рост только `√n`. Шаг обязан убывать как `1/√n`.
-/

namespace Hagi.Optimization.HedgeOptimalStep

open Hagi.Optimization Hagi.Optimization.HedgeRegret

/-- **Бюджет любого шага не меньше `2√(A·B)`.** Тождество
`(A·T + B/T)² = 4·A·B + (A·T − B/T)²` показывает, что разность бюджета и границы есть
точный квадрат, поэтому нижняя граница не зависит от выбора шага. -/
theorem two_term_min {A B T : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 < T) :
    2 * Real.sqrt (A * B) ≤ A * T + B / T := by
  have hAT : (0 : ℝ) ≤ A * T := mul_nonneg hA hT.le
  have hBT : (0 : ℝ) ≤ B / T := div_nonneg hB hT.le
  have hsum : (0 : ℝ) ≤ A * T + B / T := by linarith
  have hAB : (0 : ℝ) ≤ A * B := mul_nonneg hA hB
  have hident : (A * T + B / T) ^ 2 = 4 * (A * B) + (A * T - B / T) ^ 2 := by
    field_simp
    ring
  have hsq : 4 * (A * B) ≤ (A * T + B / T) ^ 2 := by
    nlinarith [sq_nonneg (A * T - B / T), hident]
  have hfour : Real.sqrt (4 * (A * B)) = 2 * Real.sqrt (A * B) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  calc 2 * Real.sqrt (A * B) = Real.sqrt (4 * (A * B)) := hfour.symm
    _ ≤ Real.sqrt ((A * T + B / T) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = A * T + B / T := Real.sqrt_sq hsum

/-- **В оптимуме нижняя граница достигается.** При `T* = √(B/A)` оба слагаемых равны
`√(A·B)`, поэтому бюджет в точности `2√(A·B)`: `T*` — настоящий минимум, а не одна из
точек. -/
theorem two_term_eq_at_optimum {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    A * Real.sqrt (B / A) + B / Real.sqrt (B / A) = 2 * Real.sqrt (A * B) := by
  have hBd : (0 : ℝ) < B / A := div_pos hB hA
  have hspos : (0 : ℝ) < Real.sqrt (B / A) := Real.sqrt_pos.mpr hBd
  have hAB : (0 : ℝ) < A * B := mul_pos hA hB
  -- первое слагаемое равно `√(A·B)`
  have h1nn : (0 : ℝ) ≤ A * Real.sqrt (B / A) := by positivity
  have h1sq : (A * Real.sqrt (B / A)) ^ 2 = A * B := by
    rw [mul_pow, Real.sq_sqrt hBd.le]
    field_simp
  have h1 : A * Real.sqrt (B / A) = Real.sqrt (A * B) := by
    calc A * Real.sqrt (B / A) = Real.sqrt ((A * Real.sqrt (B / A)) ^ 2) :=
          (Real.sqrt_sq h1nn).symm
      _ = Real.sqrt (A * B) := by rw [h1sq]
  -- второе слагаемое тоже равно `√(A·B)`
  have h2nn : (0 : ℝ) ≤ B / Real.sqrt (B / A) := by positivity
  have h2sq : (B / Real.sqrt (B / A)) ^ 2 = A * B := by
    rw [div_pow, Real.sq_sqrt hBd.le]
    field_simp
  have h2 : B / Real.sqrt (B / A) = Real.sqrt (A * B) := by
    calc B / Real.sqrt (B / A) = Real.sqrt ((B / Real.sqrt (B / A)) ^ 2) :=
          (Real.sqrt_sq h2nn).symm
      _ = Real.sqrt (A * B) := by rw [h2sq]
  rw [h1, h2]
  ring

/-- **Граница регрета при оптимальном шаге.** Подстановка `T* = √(B/KL)` в причинную
границу `hedge_causal_regret` вместе с равенством в оптимуме даёт `2√(KL·B)` при
`B = n(M−m)²/8`, то есть рост `√n` вместо `n`. Такой формы в готовой границе нет — там
`T` свободен. -/
theorem hedge_regret_at_optimal_step {V : Type} [Fintype V] [Nonempty V]
    (ρ₀ : V → ℝ) (ℓs : ℕ → V → ℝ) (m M : ℝ)
    (hρ₀ : ∀ v, 0 < ρ₀ v) (hρ₀1 : ∑ v, ρ₀ v = 1)
    (hlo : ∀ k v, m ≤ ℓs k v) (hhi : ∀ k v, ℓs k v ≤ M)
    (ρ : V → ℝ) (hρ : ∀ v, 0 < ρ v) (hρ1 : ∑ v, ρ v = 1) (n : ℕ)
    (hKL : 0 < ∑ v, ρ v * Real.log (ρ v / ρ₀ v))
    (hB : 0 < (n : ℝ) * ((M - m) ^ 2 / 8)) :
    ∑ k ∈ Finset.range n,
        ((∑ v, Hagi.Optimization.mirrorIterate ρ₀ ℓs
            (Real.sqrt (((n : ℝ) * ((M - m) ^ 2 / 8))
              / (∑ v, ρ v * Real.log (ρ v / ρ₀ v)))) k v * ℓs k v)
          - (∑ v, ρ v * ℓs k v))
      ≤ 2 * Real.sqrt ((∑ v, ρ v * Real.log (ρ v / ρ₀ v)) * ((n : ℝ) * ((M - m) ^ 2 / 8))) := by
  set KL := ∑ v, ρ v * Real.log (ρ v / ρ₀ v) with hKLdef
  set B := (n : ℝ) * ((M - m) ^ 2 / 8) with hBdef
  set T := Real.sqrt (B / KL) with hTdef
  have hKLpos : 0 < KL := hKLdef ▸ hKL
  have hBpos : 0 < B := hBdef ▸ hB
  have hBd : (0 : ℝ) < B / KL := div_pos hBpos hKLpos
  have hT : 0 < T := by
    rw [hTdef]
    exact Real.sqrt_pos.mpr hBd
  have hmain := hedge_causal_regret ρ₀ ℓs T m M hT hρ₀ hρ₀1 hlo hhi ρ hρ hρ1 n
  have heq := two_term_eq_at_optimum (A := KL) (B := B) hKLpos hBpos
  -- мост: `n·((M−m)²/(8T))` из границы равен `B/T`
  have hbr : (n : ℝ) * ((M - m) ^ 2 / (8 * T)) = B / T := by
    rw [hBdef]
    field_simp
  have hbr1 : T * KL = KL * T := mul_comm _ _
  linarith [hmain, heq, hbr, hbr1]

/-- **Форма оптимального шага.** `η* = 1/T* = √(KL/B)`: шаг обратен оптимуму и убывает с
ростом бюджета потерь `B`. Доказано через равенство квадратов: обе стороны
неотрицательны и имеют один квадрат. -/
theorem hedge_optimal_step_form {KL B : ℝ} (hKL : 0 < KL) (hB : 0 < B) :
    1 / Real.sqrt (B / KL) = Real.sqrt (KL / B) := by
  have hBd : (0 : ℝ) < B / KL := div_pos hB hKL
  have hspos : (0 : ℝ) < Real.sqrt (B / KL) := Real.sqrt_pos.mpr hBd
  have hnn : (0 : ℝ) ≤ 1 / Real.sqrt (B / KL) := by positivity
  have hsq : (1 / Real.sqrt (B / KL)) ^ 2 = KL / B := by
    rw [div_pow, Real.sq_sqrt hBd.le, one_pow]
    field_simp
  calc 1 / Real.sqrt (B / KL) = Real.sqrt ((1 / Real.sqrt (B / KL)) ^ 2) :=
        (Real.sqrt_sq hnn).symm
    _ = Real.sqrt (KL / B) := by rw [hsq]

/-- **Закон масштабирования: горизонт ×4 — шаг ÷2.** Так как `η* = √(KL/B)`, а
`B = n(M−m)²/8` линейно по горизонту, увеличение `n` вчетверо уменьшает шаг ровно
вдвое: `√(KL/(4d)) = √(KL/d)/2`. Постоянный шаг этому закону не удовлетворяет ни при
каком горизонте, кроме одного. -/
theorem hedge_step_quarter_horizon_halves {KL d : ℝ} (hKL : 0 < KL) (hd : 0 < d) :
    Real.sqrt (KL / (4 * d)) = Real.sqrt (KL / d) / 2 := by
  have hdKL : (0 : ℝ) ≤ KL / d := (div_pos hKL hd).le
  have hsplit : KL / (4 * d) = (KL / d) / 4 := by
    field_simp
  rw [hsplit, Real.sqrt_div hdKL 4]
  norm_num

end Hagi.Optimization.HedgeOptimalStep
