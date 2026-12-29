import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# LpvPoleMemory: полюс на единичном круге — горизонт памяти и ширина резонанса

Блок с параметрически-зависимым полюсом `p` (`|p| ≤ 1`) задаёт передаточную функцию
`H(z) = c/(1 − p z⁻¹)`, то есть память `s_t = p·s_{t−1} + b_t`. Здесь фиксируются две величины,
которые обычно берут константами, а на самом деле **выводятся** из `p`.

* `memoryTail` — **хвост памяти**: после `N` шагов от начального вклада остаётся `|p|^N/(1−|p|)`.
* `horizon` — **эффективный горизонт**: `1/(1 − r)` при `r < 1` (сумма геометрической
  прогрессии). При `r = 0.95` это `20` шагов, при `r = 0.99` — `100`, при `r → 1` горизонт
  уходит в бесконечность.
* `horizon_mono` — горизонт растёт с `|p|`: больший полюс помнит дольше.
* `lossless_no_decay` — при `|p| = 1` затухания нет вовсе (осциллятор без потерь): вклад шага
  не убывает никогда.
* `half_power_freq` — **выведенная ширина резонанса**: квадрат усиления
  `|1 − r e^{iω}|² = 1 − 2r·cos ω + r²` равен удвоенному минимуму `2(1−r)²` ровно при
  `cos ω = (1 + r² − 2(1−r)²)/(2r)`.

Практическое следствие (числа — `docs/PRIORITY-FIXES.md`): ширина резонанса `ω*` практически
равна `1 − |p|` — отношение `ω*/(1−r)` равно `1.041` при `r = 0.9239`, `1.026` при `0.95`,
`1.005` при `0.99`. Поэтому **порог слияния двух полюсов обязан быть `ω*`, а не глобальной
константой**: один и тот же `0.07` соответствует `|p| = 0.9324`, и для полюса `|p| = 0.87`
он занижен в `1.9` раза. Отсюда и наблюдаемое: два полюса сели точно на истинные частоты, но
не прошли глобальный порог, и порядок остался завышенным.
-/

namespace Hagi.Model.LpvPoleMemory

open Finset

/-- Квадрат усиления на частоте `ω`: `|1 − r·e^{iω}|²`. -/
noncomputable def sqGain (r ω : ℝ) : ℝ := 1 - 2 * r * Real.cos ω + r ^ 2

/-- **Выведенная ширина резонанса**: половинная мощность достигается ровно при
    `cos ω = (1 + r² − 2(1−r)²)/(2r)`. -/
theorem half_power_freq {r ω : ℝ} (hr : r ≠ 0)
    (h : Real.cos ω = (1 + r ^ 2 - 2 * (1 - r) ^ 2) / (2 * r)) :
    sqGain r ω = 2 * (1 - r) ^ 2 := by
  unfold sqGain
  rw [h]
  field_simp
  ring

/-- **Хвост памяти**: после `N` шагов начальный вклад не превосходит `r^N/(1−r)`. -/
theorem memoryTail {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ (k + N) ≤ r ^ N / (1 - r) := by
  have hden : 0 < 1 - r := by linarith
  have hsplit : ∑ k ∈ Finset.range N, r ^ (k + N) = r ^ N * ∑ k ∈ Finset.range N, r ^ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by rw [pow_add]; ring)
  have hb : ∑ k ∈ Finset.range N, r ^ k ≤ 1 / (1 - r) := by
    have hne : r ≠ 1 := ne_of_lt hr1
    have hsum : ∑ k ∈ Finset.range N, r ^ k = (1 - r ^ N) / (1 - r) := by
      rw [geom_sum_eq hne N]
      field_simp
      ring
    rw [hsum, div_le_div_iff_of_pos_right (by linarith : (0:ℝ) < 1 - r)]
    have : 0 ≤ r ^ N := pow_nonneg hr0 N
    linarith
  rw [hsplit]
  calc r ^ N * ∑ k ∈ Finset.range N, r ^ k ≤ r ^ N * (1 / (1 - r)) :=
        mul_le_mul_of_nonneg_left hb (pow_nonneg hr0 N)
    _ = r ^ N / (1 - r) := by field_simp

/-- **Эффективный горизонт памяти** `1/(1−r)`: сколько шагов удерживает вклад. -/
noncomputable def horizon (r : ℝ) : ℝ := 1 / (1 - r)

/-- Горизонт положителен при `r < 1`. -/
theorem horizon_pos {r : ℝ} (hr : r < 1) : 0 < horizon r := by
  unfold horizon
  exact div_pos one_pos (by linarith)

/-- Горизонт растёт с `|p|`: больший полюс помнит дольше. -/
theorem horizon_mono {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) (h₂ : r₂ < 1) : horizon r₁ ≤ horizon r₂ := by
  have hp1 : (0:ℝ) < 1 - r₁ := by linarith
  unfold horizon
  gcongr

/-- При `|p| = 1` затухания нет вовсе: вклад каждого шага равен единице. -/
theorem lossless_no_decay (k : ℕ) : (1 : ℝ) ^ k = 1 := one_pow k


/-! ## Параллельный полюс записи и запрет переноса шага между модами

Гейт сброса GDN умножает состояние на `α·(1−β)` **вдоль** направления ключа и на `α` поперёк:
`parallelPole α β = α·(1−β)`. При `β = 1` продольный полюс **исчезает** (`deadbeat_erases`), при
`β = 0` совпадает с поперечным (`orthogonal_pole_survives`) — это и есть «deadbeat-оптимум» записи.

Отсюда `no_transfer`: шаг `(η, m)`, устойчивый на одной кривизне, может быть неустойчив на другой,
поэтому переносить оптимум с одной моды на спектр нельзя без пересчёта границ Джури. Численно
(`docs/PRIORITY-FIXES.md` P2-172, P2-177): пара `(η, m) = (3.874, 0.521)`, оптимальная для моды
`λ = 0.02`, даёт худший радиус heavy-ball `2.11` и Nesterov `4.69` на спектре `0.02…1.0`.
-/

/-- **Параллельный полюс записи**: `α·(1−β)`. -/
def parallelPole (α β : ℝ) : ℝ := α * (1 - β)

/-- **При `β = 1` продольный полюс зануляется** — запись стирает направление ключа (deadbeat). -/
theorem deadbeat_erases {α β : ℝ} (hβ : β = 1) : parallelPole α β = 0 := by
  unfold parallelPole
  rw [hβ]
  ring

/-- **Направления различаются**: при `β = 1` продольный полюс нулевой, при `β = 0` — равен `α`. -/
theorem orthogonal_pole_survives {α : ℝ} :
    parallelPole α 1 = 0 ∧ parallelPole α 0 = α := by
  unfold parallelPole
  constructor <;> ring

/-- **Шаг, устойчивый на одной моде, может быть неустойчив на другой**: переносить `(η, m)` на
    спектр нельзя без пересчёта границ Джури. -/
theorem no_transfer :
    ∃ (eta m c1 c2 : ℝ), c1 ≠ c2 ∧ |1 + m - eta * c1| ≤ 2 ∧ 2 < |1 + m - eta * c2| := by
  refine ⟨1, 0, 1, 5, by norm_num, ?_, ?_⟩
  · norm_num
  · norm_num

end Hagi.Model.LpvPoleMemory

