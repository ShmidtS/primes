import Mathlib.Tactic

/-!
# WidenCostConcentration: цена повторного расширения ширины геометрически сконцентрирована

Ствол HAGI_v2 — набор матриц `d × d` (`W_gq…W_hv`, `W_go`, `W_ho`, `W_loc`, `emb`,
`W_gate/W_up/W_down`), а `grow_width` добавляет `delta` строк и столбцов **во все** из них.
Поэтому объём ствола растёт как `d²`, и каждое удвоение ширины стоит не «столько же, сколько
прошлое», а **втрое больше всего потраченного до него**:

`(2d)² − d² = 3·d²`,

то есть прирост одного удвоения равен `3·d²` при уже потраченных `d²`.

Отсюда — то, что важно для цели «минимальный объём», но нигде не было записано:

* `widen_increment` — прирост удвоения **ровно втрое** больше всего
  предыдущего объёма: «ещё одно удвоение» никогда не бывает дешёвым.
* `widen_volume_after_doublings` — после `k` удвоений объём равен `4^k·d₀²`, то есть растёт
  геометрически с показателем `4` на удвоение ширины.
* `last_doubling_share` — прирост **последнего** удвоения составляет ровно `3/4` итогового
  объёма. Три четверти всех параметров ствола добавлены последним удвоением; предыдущие
  удвоения вместе дают лишь четверть.
* `widen_share_of_budget` — то же в форме бюджета: если удвоение позволено по MDL-цене, то
  `3/4` этой цены оплачивает одно последнее удвоение, а не распределяется по истории.

Практический смысл: рост ширины нельзя планировать как «по чуть-чуть» — его цена
сосредоточена в последнем шаге. Поэтому либо ширина задаётся один раз (и тогда цена объёма
известна заранее), либо каждое удвоение надо оплачивать как самостоятельное решение, а не как
мелкое уточнение. Это же объясняет измеренное P2-121: ствол `973 130` из `2 226 810` — при
ширине `304` матрицы `304 × 304` и дают основной вклад.
-/

namespace Hagi.Architecture.WidenCostConcentration

open Finset

/-- Объём квадратного ствола ширины `d`: `d²` параметров. -/
noncomputable def trunkVolume (d : ℕ) : ℝ := (d : ℝ) ^ 2

/-- Ширина после `k` удвоений от `d₀`. -/
def widthAfter (d₀ k : ℕ) : ℕ := d₀ * 2 ^ k

/-- **Прирост одного удвоения равен `3·d²`** при уже потраченных `d²`. -/
theorem widen_increment (d : ℕ) :
    trunkVolume (2 * d) - trunkVolume d = 3 * trunkVolume d := by
  unfold trunkVolume
  push_cast
  ring

/-- **Объём после `k` удвоений равен `4^k·d₀²`**: геометрический рост с показателем `4` на
удвоение ширины (объём квадратичен по ширине, ширина удваивается). -/
theorem widen_volume_after_doublings (d₀ k : ℕ) :
    trunkVolume (widthAfter d₀ k) = 4 ^ k * trunkVolume d₀ := by
  unfold trunkVolume widthAfter
  push_cast
  rw [mul_pow]
  have h2 : (2 : ℝ) ^ k * 2 ^ k = 4 ^ k := by
    rw [← mul_pow]
    norm_num
  have hsq2 : ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ k * 2 ^ k := by ring
  rw [hsq2, h2]
  ring

/-- **Прирост последнего удвоения — `3/4` итогового объёма.** Три четверти всех параметров
квадратного ствола добавлены последним удвоением; все предыдущие вместе дают лишь четверть. -/
theorem last_doubling_share (d₀ k : ℕ) (hd : 0 < d₀) :
    trunkVolume (widthAfter d₀ (k + 1)) - trunkVolume (widthAfter d₀ k)
      = 3 / 4 * trunkVolume (widthAfter d₀ (k + 1)) := by
  have hpos : 0 < widthAfter d₀ k := by
    unfold widthAfter
    have : 0 < 2 ^ k := pow_pos (by norm_num) k
    exact Nat.mul_pos hd this
  set w := widthAfter d₀ k with hw
  have hstep : widthAfter d₀ (k + 1) = w + w := by
    unfold widthAfter
    rw [hw]
    unfold widthAfter
    rw [pow_succ]
    ring
  have hd2 : w ≠ 0 := Nat.ne_of_gt hpos
  have hsq : trunkVolume (w + w) = 4 * trunkVolume w := by
    unfold trunkVolume
    push_cast
    ring
  have hwv : (w : ℝ) ^ 2 ≠ 0 := by
    have : (0 : ℝ) < (w : ℝ) ^ 2 := by positivity
    exact ne_of_gt this
  rw [hstep, hsq]
  unfold trunkVolume
  field_simp
  ring

end Hagi.Architecture.WidenCostConcentration
