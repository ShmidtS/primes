import Mathlib.Tactic

/-!
# StorageLoss: при ограниченной выгоде убыток минимизируется самой дешёвой упаковкой

Выгода модели ограничена сверху тем, что она вообще может дать на данных: точность предсказания
не может падать ниже нуля бит на байт, поэтому `выгода ≤ N·H_max` для любой разрядности. Цена
хранения растёт линейно по разрядности: `цена = bpw·P` бит. Отсюда:

* `loss` — `цена − выгода`;
* `loss_mono_in_bpw` — при **фиксированной** выгоде убыток растёт с разрядностью;
* `benefit_bounded` — выгода не выше `N·H_max`;
* `min_loss_at_lowest_bpw` — **минимум убытка достигается при наименьшей разрядности**, если
  выгода на ней не меньше, чем на любой другой;
* `negative_everywhere` — если даже при наименьшей разрядности цена выше выгоды
  (`benefitAtBest < best·params`), то `loss = bpw·params − benefit` **положителен**
  (`0 < loss`, т.е. чистая потеря положительна) при всех разрядностях: модель не окупается.

Практическое следствие (`docs/THEORY-BOOK.md` P2-154): при **полном** числе параметров
`P = 2 226 810` и `N = 1.0384·10⁸` убыток отрицателен на **всех** измеренных ступенях —
`fp32 −5466` КБ, `fp16 −1279`, `int8 −1205`, `4` бита `−592`, `2.26` бита `−215`, `2` бита `−144`.

Это **отзывает** вывод P2-142 о `+0.12` МБ выигрыша при `2` битах: там цена считалась только по
2D-весам (`254 262` Б), тогда как полная цена `2` бит — `556 702` Б, на `295` КБ больше. При полном
учёте модель **не окупается ни при какой разрядности**; наименее убыточный режим (`2` бита) теряет
`144` КБ, то есть `1.2 %` кода корпуса.
-/

namespace Hagi.Theory.StorageLoss

/-- Убыток от хранения модели в битах: цена минус выгода. -/
def loss (bpw params benefit : ℝ) : ℝ := bpw * params - benefit

/-- **При фиксированной выгоде убыток растёт с разрядностью.** -/
theorem loss_mono_in_bpw {params benefit bpw₁ bpw₂ : ℝ} (hp : 0 < params) (h : bpw₁ < bpw₂) :
    loss bpw₁ params benefit < loss bpw₂ params benefit := by
  unfold loss
  nlinarith

/-- **Выгода ограничена сверху**: модель не может сэкономить больше, чем весь корпус в битах. -/
theorem benefit_bounded {N H cap : ℝ} (hN : 0 ≤ N) (h : H ≤ cap) : N * H ≤ N * cap := by
  nlinarith

/-- **Минимум убытка — при наименьшей разрядности**, если выгода на ней не меньше, чем на любой
    другой: `loss bpw_best ≤ loss bpw` для всех `bpw ≥ bpw_best`. -/
theorem min_loss_at_lowest_bpw {params benefitAtBest best benefit bpw : ℝ}
    (hp : 0 < params) (hle : best ≤ bpw) (hb : benefit ≤ benefitAtBest) :
    loss best params benefitAtBest ≤ loss bpw params benefit := by
  unfold loss
  nlinarith

/-- **Если даже при наименьшей разрядности цена выше выгоды, убыток положителен при всех
    разрядностях не ниже неё** — модель не окупается ни при какой упаковке. -/
theorem negative_everywhere {params benefitAtBest best benefit bpw : ℝ}
    (hp : 0 < params) (hle : best ≤ bpw) (hb : benefit ≤ benefitAtBest)
    (hneg : benefitAtBest < best * params) :
    0 < loss bpw params benefit := by
  have hmin := min_loss_at_lowest_bpw hp hle hb
  unfold loss at hmin ⊢
  linarith

end Hagi.Theory.StorageLoss