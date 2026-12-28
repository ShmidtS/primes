/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib
open scoped BigOperators
namespace Hagi.Probability.ExactLawGate
/-!
# Гейт промоушена закона: он принимает только точные законы

Промоушен закона требует `n_need` успехов при **нуле** отказов
(`law_critique.py`: `pm["f"] == 0 and pm["n"] >= n_need`, где
`n_need = ⌈ln(1/δ)/τ⌉ = 2996` при `δ = 0.05`, `τ = 1e-3`). Порог статистически
корректен: при нуле наблюдённых отказов верхняя `(1−δ)`-граница вероятности отказа
есть `≈ ln(1/δ)/n`, то есть `n ≈ 2996` подтверждает `q ≤ 1e-3`.

Но критерий «ноль отказов» — это критерий **абсолютной точности**. Здесь доказано,
что он устроен как «всё или ничего»:

* `exact_law_certified` — точный закон (`q = 0`) проходит гейт наверняка;
* `inexact_law_decreasing` — для неточного закона вероятность нуля отказов строго
  **убывает** с числом испытаний, то есть чем больше доказательств, тем менее
  вероятен промоушен;
* `noFailureProb_bound` — гиперболическая граница `(1−q)^n ≤ 1/(1+q·n)`;
* `trials_ceiling` — отсюда потолок: при вероятности нуля отказов не ниже `δ`
  выполнено `δ·q·n ≤ 1 − δ`, то есть `n ≤ (1−δ)/(δ·q)`.

Следствие для живого банка (P2-94): у лучшего закона точность `0.332` (`q = 0.668`),
поэтому при `δ = 0.05` потолок равен `⌊0.95/(0.05·0.668)⌋ = 28` испытаниям, а гейт
требует `2996` — в 107 раз больше, чем допускает потолок. У медианного закона
(`q = 0.863`) потолок равен `22`. Промежуток между потолком и требованием нельзя
закрыть накоплением данных: при `q > 0` отказы растут линейно вместе с успехами.
-/

/-- Вероятность не наблюдать ни одного отказа за `n` испытаний при вероятности отказа `q`. -/
def noFailureProb (q : ℝ) (n : ℕ) : ℝ := (1 - q) ^ n

/-- **Точный закон проходит гейт наверняка.** При `q = 0` отказов не бывает,
поэтому условие «ноль отказов» выполняется с вероятностью `1` при любом `n`. -/
theorem exact_law_certified (n : ℕ) : noFailureProb 0 n = 1 := by
  simp [noFailureProb]

/-- **Для неточного закона вероятность нуля отказов строго убывает.** При `0 < q < 1`
добавление испытания умножает шанс успеха на `(1−q) < 1`. Это означает, что
накопление доказательств делает промоушен не более вероятным, а строго менее
вероятным — обратное к интуиции «больше данных — надёжнее». -/
theorem inexact_law_decreasing (q : ℝ) (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    noFailureProb q (n + 1) < noFailureProb q n := by
  unfold noFailureProb
  rw [pow_succ]
  have h1 : (0 : ℝ) < 1 - q := by linarith
  have hpow : (0 : ℝ) < (1 - q) ^ n := pow_pos h1 n
  nlinarith

/-- **Гиперболическая граница.** При `0 ≤ q < 1` вероятность нуля отказов не
превосходит `1/(1+q·n)`. Доказательство — индукция: шаг сводится к
`(1−q)(1+q(n+1)) ≤ 1+qn`, то есть к `q²(n+1) ≥ 0`. -/
theorem noFailureProb_bound (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    noFailureProb q n ≤ 1 / (1 + q * n) := by
  unfold noFailureProb
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have hpos1 : (0 : ℝ) < 1 + q * (k : ℝ) := by positivity
    have hsub : (0 : ℝ) ≤ 1 - q := by linarith
    have hstep : (1 - q) ^ k * (1 - q) ≤ (1 - q) / (1 + q * (k : ℝ)) := by
      calc (1 - q) ^ k * (1 - q)
          ≤ (1 / (1 + q * (k : ℝ))) * (1 - q) := mul_le_mul_of_nonneg_right ih hsub
        _ = (1 - q) / (1 + q * (k : ℝ)) := by ring
    refine le_trans hstep ?_
    push_cast
    have hpos2 : (0 : ℝ) < 1 + q * ((k : ℝ) + 1) := by positivity
    rw [div_le_div_iff₀ hpos1 hpos2]
    have hq2 : (0 : ℝ) ≤ q ^ 2 * ((k : ℝ) + 1) := by positivity
    nlinarith

/-- **Потолок испытаний.** Если вероятность нуля отказов не ниже `δ`, то
`δ·q·n ≤ 1 − δ`, то есть `n ≤ (1−δ)/(δ·q)`. Именно этот потолок объясняет
недостижимость промоушена: для закона с `q = 0.668` и `δ = 0.05` он равен `28`,
тогда как `n_need = 2996`. -/
theorem trials_ceiling (q : ℝ) (hq : 0 < q) (hq1 : q < 1) (δ : ℝ)
    (n : ℕ) (h : δ ≤ noFailureProb q n) : δ * (q * n) ≤ 1 - δ := by
  have hb := noFailureProb_bound q hq.le hq1 n
  have hchain : δ ≤ 1 / (1 + q * n) := le_trans h hb
  have hpos : (0 : ℝ) < 1 + q * n := by positivity
  have hmul : δ * (1 + q * n) ≤ 1 := by
    have hh := (le_div_iff₀ hpos).mp hchain
    linarith
  nlinarith

end Hagi.Probability.ExactLawGate
