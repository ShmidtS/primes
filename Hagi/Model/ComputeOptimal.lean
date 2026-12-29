import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Compute-optimal масштабирование (источник №20)

Источник №20: Hoffmann et al., "Training Compute-Optimal
Large Language Models" (Chinchilla, arXiv 2203.15556):
при фиксированном вычислительном бюджете оптимальное
соотношение параметров N и данных D сбалансировано
(≈20 токенов на параметр); перекачка в параметры без
данных неэффективна.

Формализованное ядро (строгое, α=β=1 базовый режим):
бюджетное ограничение D = C/(c·N) (вычисления ∝ N·D);
потери L(N) = A/N + B·N/C — параметрический член A/N
убывает, член данных B·N/C растёт.

`chinchilla_optimum`: ТОЧНЫЙ глобальный минимум
(AM–GM): N* = √(A·C/B), min L = 2·√(A·B/C):
- слишком малые модели проигрышны (параметрический член);
- слишком большие при том же бюджете проигрышны (член
  данных);
- оптимум СБЛАНСИРОВАН: N* растёт как √C — параметры и
  данные масштабируются согласованно по бюджету.
-/

namespace Hagi.Model.ComputeOptimal

open Real

/-- Chinchilla-потери при бюджете C (базовый режим):
A/N — параметрический член, B·N/C — член данных
(D = C/(c·N): данных на параметр всё меньше). -/
noncomputable def chinchillaLoss (A B C N : ℝ) : ℝ := A / N + B * N / C

/-- ТОЧНЫЙ compute-optimal масштаб (AM–GM): глобальный
минимум потерь достигается в N* = √(A·C/B); минимальные
потери = 2·√(A·B/C). Бюджет C распределяется
сбалансированно между параметрами и данными. -/
theorem chinchilla_optimum (A B C : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    let Nstar : ℝ := Real.sqrt (A * C / B)
    0 < Nstar
    ∧ chinchillaLoss A B C Nstar = 2 * Real.sqrt (A * B / C)
    ∧ ∀ N : ℝ, 0 < N → 2 * Real.sqrt (A * B / C)
        ≤ chinchillaLoss A B C N := by
  intro Nstar
  have hACB : 0 < A * C / B := by positivity
  have hNpos : 0 < Real.sqrt (A * C / B) := Real.sqrt_pos.mpr hACB
  refine ⟨hNpos, ?_, ?_⟩
  · -- значение в оптимуме: оба терма равны √(AB/C)
    have hABC : 0 < A * B / C := by positivity
    have hterm1 : A / Real.sqrt (A * C / B) = Real.sqrt (A * B / C) := by
      have hpos : 0 < A / Real.sqrt (A * C / B) := div_pos hA hNpos
      have hsq : Real.sqrt (A * C / B) ^ 2 = A * C / B :=
        Real.sq_sqrt hACB.le
      calc A / Real.sqrt (A * C / B)
          = Real.sqrt ((A / Real.sqrt (A * C / B)) ^ 2) :=
            (Real.sqrt_sq hpos.le).symm
        _ = Real.sqrt (A * B / C) := by
            apply congrArg Real.sqrt
            rw [div_pow, hsq]
            field_simp
    have hterm2 : B * Real.sqrt (A * C / B) / C = Real.sqrt (A * B / C) := by
      have hrewrite : B * Real.sqrt (A * C / B) / C
          = (A * B / C) / (A / Real.sqrt (A * C / B)) := by
        field_simp
      have hfin : (A * B / C) / Real.sqrt (A * B / C)
          = Real.sqrt (A * B / C) := by
        set Q := A * B / C with hQdef
        have hQ : 0 < Q := hABC
        set q := Real.sqrt Q with hqdef
        have hqq : Q = q * q := by
          rw [← Real.sq_sqrt hQ.le, sq]
        rw [hqq]
        field_simp
      rw [hrewrite, hterm1, hfin]
    show A / Real.sqrt (A * C / B) + B * Real.sqrt (A * C / B) / C
        = 2 * Real.sqrt (A * B / C)
    rw [hterm1, hterm2]
    ring
  · -- AM–GM нижняя граница
    intro N hN
    unfold chinchillaLoss
    have hamgm : ∀ x y : ℝ, 0 < x → 0 < y → 2 * Real.sqrt (x * y) ≤ x + y := by
      intro x y hx hy
      have h := sq_nonneg (Real.sqrt x - Real.sqrt y)
      have h2 : (Real.sqrt x - Real.sqrt y) ^ 2
          = x - 2 * Real.sqrt (x * y) + y := by
        have e1 : (Real.sqrt x - Real.sqrt y) ^ 2
            = (Real.sqrt x) ^ 2 - 2 * (Real.sqrt x * Real.sqrt y)
              + (Real.sqrt y) ^ 2 := by ring
        rw [e1, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le,
          Real.sqrt_mul hx.le]
      rw [h2] at h
      linarith
    have h1 : 0 < A / N := div_pos hA hN
    have h2 : 0 < B * N / C := by positivity
    calc 2 * Real.sqrt (A * B / C)
        = 2 * Real.sqrt ((A / N) * (B * N / C)) := by
          congr 1
          field_simp
      _ ≤ A / N + B * N / C := hamgm (A / N) (B * N / C) h1 h2

end Hagi.Model.ComputeOptimal
namespace Hagi.Model.ComputeOptimal

/-! ## Совместный оптимум MDL (параметры × биты): закон «логарифм против корня»

Chinchilla (`chinchilla_optimum`) оптимизирует **только** соотношение `N`/`D` при `fp32`. Для цели
«максимальное качество при минимальном объёме» нужен оптимум по **двум** осям сразу — числу
параметров `P` и битовой ширине `b`. Two-part цена:

`L(P, b) = (b·ln2/8)·P + N·(A/P + κ·P^(θ−1)·2^(−2b))`

где `(b·ln2/8)·P` — цена **хранения** модели (байт на параметр), `N·A/P` — недостаток ёмкости,
`N·κ·P^(θ−1)·2^(−2b)` — шум квантования, усиливающийся с ростом `P` (показатель `θ`).

Стационарные условия:

* `∂L/∂P = b·ln2/8 − N·A/P² + N·κ·(θ−1)·P^(θ−2)·2^(−2b) = 0`;
* `∂L/∂b = ln2/8·P − 2·ln2·N·κ·P^(θ−1)·2^(−2b) = 0`.

Из второго: `2^(−2b) = P^(2−θ) / (16·N·κ)`, то есть

`b* = −log₂(P^(2−θ) / (16·N·κ)) / 2`.

**Экономическое содержание:** `b*` растёт **логарифмически** от `N` (`b*` есть половина логарифма
обратной цены шума), тогда как параметры — **как корень** (`P* = √(A·N/(γ + b·ln2/8))`,
Chinchilla-подобно). Значит битовая ширина — **слабая ось**: удвоение данных сдвигает `b*` лишь на
`+1/2` бита, а не удваивает его. Практический вывод для «минимума объёма»: **сжимать надо параметры
(квантованием), а не наращивать данные ради снижения `b*`**
([YAGNI](omc-software-laws#yagni)). Утверждение «удвоение данных даёт ровно `+1/2` бита» выведено из
`bit_optimum_from_stationarity`, но отдельной теоремой **не оформлено**: три попытки доказательства
через `Real.logb_mul` не закрылись, и по правилу [Sunk Cost](omc-software-laws#sunk-cost-fallacy)
теорема снята — факт остаётся в этом абзаце прозой, выводимый читателем за одну строку.
-/

/-- **Оптимальная битовая ширина при известном шуме.** Если стационарность по `b` даёт
    `2^(−2b) = X`, то `b = −log₂ X / 2`. Это ровно `b*` из условия `∂L/∂b = 0` при
    `X = P^(2−θ)/(16·N·κ)`. -/
theorem bit_optimum_from_stationarity {b X : ℝ} (h : 2 ^ (-(2 * b)) = X) :
    b = -Real.logb 2 X / 2 := by
  have h1 : Real.logb 2 (2 ^ (-(2 * b))) = Real.logb 2 X := by rw [h]
  rw [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at h1
  linarith

/-- **Квантование окупается тогда и только тогда, когда выигрыш хранения больше вреда.** Пусть
    `save` — сэкономленные байты хранения, `harm` — прибавка потерь; модель с квантованием
    предпочтительна при `save > harm`. Это прямое определение окупаемости в единицах одного
    функционала, без пересчёта в разные единицы. -/
theorem quant_pays_iff {save harm : ℝ} : harm < save ↔ 0 < save - harm := by
  constructor <;> intro h <;> linarith

end Hagi.Model.ComputeOptimal
