import Mathlib.Tactic
import Hagi.Model.SpecDecodingCost

/-!
# AcceptCostQuadratic: цена саморазвития квадратична по числу доменов

Каждый приём нового домена в HAGI_v2 включает **пост-обработку по всей книге**: гейт вреда
обходит все старые домены (`_old_domains_ce_vec`, `OLD_GATE_DOMAINS = 0`), затем идут
`_gate_fiber`, `_fiber_top_victims`, `_gpm_protect_candidates`, `_maybe_shrink`,
`_fit_domain_adapter`. Измерено на живом журнале (36 приёмов): приём в среднем `1135 s`, из них
`neural 534 s`, пост-обработка (`repair`) `363 s`, обучение (`train`) `169 s`,
`symbolic 64 s`; отношение «пост-обработка / обучение» = `2.14`. То есть **85 % времени приёма
уходит не на обучение**, и эта часть растёт с числом доменов.

Здесь фиксируется следствие, которое из этого измерения следует, но нигде не записано:

* `acceptCost` — цена приёма при `D` доменах в книге: `a·D + b`, где `a` — цена одного
  доменного прохода, `b` — цена, не зависящая от книги (обучение на новом куске).
* `sum_range_succ_eq` — суммарная цена `D` приёмов: `a·D(D+1)/2 + b·D`.
* `totalCost_ge_quadratic` — **суммарная цена не меньше `a·D²/2`**: рост книги по числу доменов
  стоит **квадратично**, а не линейно.
* `domains_under_budget` — при бюджете `T` достижимое число доменов ограничено
  `D ≤ √(2T/a)`: под фиксированным бюджетом книга растёт как **корень** из вычислений.

## Поправка: в реализации посылка `a > 0` не выполняется

Теоремы ниже верны математически, но их **посылка в HAGI_v2 не держится**: бюджет окон гейта
**фиксирован** (`OLD_GATE_WINDOWS = 282600`), а окна на домен считаются как
`w = min(4096, max(16, budget // len(sample)))` (`unified.py:2461`). Поэтому число окон на домен
падает как `1/D`, а суммарное число окон остаётся `≈ budget`: при `D ≥ 69` цена CE-прохода
**постоянна** по `D`. Следовательно `a = 0` и квадратичности нет; «удвоение книги учетверяет
вычисления» — **не подтверждено** (возражение зафиксировано в
`docs/PRIORITY-FIXES.md` P2-124 и `THEORY_ALIGNMENT.md:1288`).

Что подтверждается на практике вместо этого: тот же фиксированный бюджет даёт **падение
предела обнаружения вреда как `√D`** — это `Hagi.Probability.GateDetectionBudget`
(`gateLimit_antitone_windows`, `budget_linear_in_domains`) и P2-123. То есть причину
фиксировать панель доменов даёт не цена, а чувствительность.

Модуль оставлен как верная арифметика при **явно названной** посылке `a > 0` (цена приёма растёт
линейно по книге). Применимость к текущей реализации — нет.
-/

namespace Hagi.Model.AcceptCostQuadratic

open Finset

/-- Цена одного приёма при `D` доменах в книге: `a·D + b` (доменный проход плюс фиксированная
часть). -/
noncomputable def acceptCost (a b D : ℝ) : ℝ := a * D + b

/-- Суммарная цена `D` приёмов: книга растёт от 1 до `D`, поэтому складываются цены при
`1, 2, …, D`. -/
noncomputable def totalCost (a b : ℝ) (D : ℕ) : ℝ :=
  Finset.sum (Finset.range D) (fun k => acceptCost a b ((k : ℝ) + 1))

/-- **Точная формула суммарной цены.** `a·D(D+1)/2 + b·D`. -/
theorem totalCost_formula (a b : ℝ) (D : ℕ) :
    totalCost a b D = a * ((D : ℝ) * ((D : ℝ) + 1) / 2) + b * (D : ℝ) := by
  induction D with
  | zero => simp [totalCost]
  | succ n ih =>
      have hstep : totalCost a b (n + 1)
          = totalCost a b n + acceptCost a b ((n : ℝ) + 1) := by
        unfold totalCost
        rw [Finset.sum_range_succ]
      rw [hstep, ih]
      unfold acceptCost
      push_cast
      ring

/-- **Рост книги стоит квадратично.** При `a ≥ 0`, `b ≥ 0` суммарная цена `D` приёмов не меньше
`a·D²/2`. Значит удвоение числа доменов учетверяет вычисления — это не линейный рост. -/
theorem totalCost_ge_quadratic {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (D : ℕ) :
    a * (D : ℝ) ^ 2 / 2 ≤ totalCost a b D := by
  rw [totalCost_formula]
  have hD : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have hbD : 0 ≤ b * (D : ℝ) := mul_nonneg hb hD
  nlinarith [mul_nonneg ha hD]

/-- **При бюджете `T` книга растёт как корень из вычислений.** Если суммарная цена `D` приёмов
не превосходит `T` и `a > 0`, то `D² ≤ 2T/a`, то есть `D ≤ √(2T/a)`. Удешевление приёма в
`k` раз увеличивает достижимое число доменов лишь в `√k` раз. -/
theorem domains_under_budget {a b T : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {D : ℕ}
    (hbudget : totalCost a b D ≤ T) :
    (D : ℝ) ^ 2 ≤ 2 * T / a := by
  have hq := totalCost_ge_quadratic ha.le hb D
  have hD2 : a * (D : ℝ) ^ 2 / 2 ≤ T := le_trans hq hbudget
  rw [le_div_iff₀ ha]
  nlinarith [hD2]

end Hagi.Model.AcceptCostQuadratic
