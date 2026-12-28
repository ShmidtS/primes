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

Практическое следствие: пока пост-обработка идёт по всей книге на каждом приёме, «растущая»
модель имеет цену `Θ(D²)`, и удвоение книги учетверяет суммарные вычисления. Убрать
квадратичность можно только сделав цену приёма **постоянной** (`a = 0` в пределе), то есть
фиксированной панелью доменов (см. `Hagi.Probability.GateDetectionBudget`), — тогда суммарная
цена становится линейной, а вместе с тем фиксируется и предел обнаружения вреда.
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
