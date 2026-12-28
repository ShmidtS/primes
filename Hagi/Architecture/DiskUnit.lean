import Mathlib.Tactic

/-!
# DiskUnit: единичный круг `|1 − c| ≤ 1` — ТОЧНОЕ условие нерасширения, и `c = 1` — точный сброс

Оператор памяти ранга один: `R(k, c)·s = s − c·(k·s)·k`. В коде HAGI это уровень GDN: `c`
соответствует `β`, и от него зависит, затухает память или переполняется. Известное достаточное
условие (`Hagi.Model.GDNMultikey.rank1_nonexpansive_of_le_two`, `0 ≤ β‖k‖² ≤ 2`) здесь
**замыкается до точного**: на собственном векторе `k` оператор действует умножением на `1 − c`,
поэтому

* `diskStep_on_k` — на направлении `k` при `‖k‖² = 1` оператор равен умножению на `1 − c`;
* `disk_reset_at_one` — при `c = 1` направление `k` **уничтожается точно**: перезапись
  ассоциативной памяти без утечки;
* `disk_exact_threshold` — норма образа `k` равна `(1 − c)²`, то есть при `|1 − c| > 1` вектор
  **расширяется**: условие `|1 − c| ≤ 1` не достаточное, а необходимое;
* `disk_outside_interval` — для вещественного `c` это ровно выход за отрезок `[0, 2]`.

Практическое следствие: допустимая область параметра памяти — **точный** отрезок `[0, 2]` для
вещественного `c`; выход за него есть гарантированный рост нормы состояния на собственном
направлении `k` с коэффициентом `|1 − c|`, а не «нежелательный режим». Для комплексного `c` это
круг радиуса 1 с центром в 1, и он объединяет затухание (`0 < c < 2`), отражение (`c = 2`,
`1 − c = −1`) и тождество (`c = 0`) в одном семействе.
-/

namespace Hagi.Architecture.DiskUnit

open Finset
open scoped BigOperators

variable {n : Type*} [Fintype n]

/-- Действие оператора памяти: `s − c·(k·s)·k`. -/
noncomputable def diskStep (k s : n → ℝ) (c : ℝ) : n → ℝ :=
  fun i => s i - c * (∑ j, k j * s j) * k i

/-- Норма в квадрате. -/
noncomputable def sqNorm (v : n → ℝ) : ℝ := ∑ i, v i ^ 2

/-- Масштабирование вектора умножает квадрат нормы на квадрат коэффициента. -/
theorem sqNorm_scale (v : n → ℝ) (a : ℝ) : sqNorm (fun i => a * v i) = a ^ 2 * sqNorm v := by
  unfold sqNorm
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- На собственном направлении `k` при `‖k‖² = 1` оператор равен умножению на `1 − c`. -/
theorem diskStep_on_k (k : n → ℝ) (c : ℝ) (hk : sqNorm k = 1) :
    diskStep k k c = fun i => (1 - c) * k i := by
  have hsum : (∑ j, k j * k j) = 1 := by
    have heq : (∑ j, k j * k j) = sqNorm k := by
      unfold sqNorm
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [heq, hk]
  funext i
  change k i - c * (∑ j, k j * k j) * k i = (1 - c) * k i
  rw [hsum]
  ring

/-- **Точный сброс**: при `c = 1` направление `k` уничтожается полностью. -/
theorem disk_reset_at_one (k : n → ℝ) (hk : sqNorm k = 1) :
    diskStep k k 1 = fun _ => 0 := by
  rw [diskStep_on_k k 1 hk]
  funext i
  ring

/-- **Условие точное**: квадрат нормы образа `k` равен `(1 − c)²`. -/
theorem disk_exact_threshold (k : n → ℝ) (c : ℝ) (hk : sqNorm k = 1) :
    sqNorm (diskStep k k c) = (1 - c) ^ 2 := by
  rw [diskStep_on_k k c hk, sqNorm_scale, hk]
  ring

/-- При `|1 − c| > 1` норма образа `k` больше нормы `k`: нерасширение невозможно. -/
theorem disk_expands_outside (k : n → ℝ) (c : ℝ) (hk : sqNorm k = 1) (h : 1 < |1 - c|) :
    1 < sqNorm (diskStep k k c) := by
  rw [disk_exact_threshold k c hk]
  have hA : (0 : ℝ) ≤ |1 - c| := abs_nonneg _
  have hsq : |1 - c| * |1 - c| = (1 - c) * (1 - c) := abs_mul_abs_self _
  nlinarith [hA]

/-- Для вещественного `c` условие `|1 − c| > 1` есть выход за отрезок `[0, 2]`. -/
theorem disk_outside_interval (c : ℝ) (h : 1 < |1 - c|) : c < 0 ∨ 2 < c := by
  by_cases hpos : 0 ≤ 1 - c
  · rw [abs_of_nonneg hpos] at h
    left; linarith
  · have hneg : 1 - c < 0 := by linarith
    rw [abs_of_neg hneg] at h
    right; linarith

end Hagi.Architecture.DiskUnit

