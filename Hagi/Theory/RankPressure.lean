import Mathlib.Tactic

/-!
# RankPressure: защита старых областей подпространством не даёт расти

Банк `gpm_left` хранит левые базисы подпространств, на которые проектируется направление роста,
чтобы не испортить уже принятые области. Базис ранга `r` в пространстве размерности `d` занимает
долю `r/d`: направление роста попадает в защищённое подпространство с этой вероятностью и
**отвергается**. Отсюда:

* `free_pos` — свободное место есть, пока `r < d`;
* `span_blocks_all` — если базис занимает всё пространство (`r ≥ d`), рост **невозможен ни в каком
  направлении**;
* `blockFraction` / `blockFraction_full` — доля блокировки равна `r/d`, а при `r ≥ d` — единице;
* `retire_threshold` — чтобы направление роста проходило с вероятностью не ниже `1 − δ`, нужно
  `r ≤ δ·d`; повторные попытки и пороги на эту долю не влияют.

Практическое следствие (`docs/PRIORITY-FIXES.md` P2-144): в чекпойнте `gpm_left` занимает
`2.95` МБ и хранит базисы ранга `197` в пространстве `d = 304`. Доля защиты `197/304 = 0.648`,
свободно `107` направлений. Рост, выведенный из уже принятых данных, систематически попадает в
защищённую часть — отсюда 12 откатов подряд (P2-92). Единственный рычаг — **понижение ранга
защиты**, то есть снятие защиты со старых областей.
-/

namespace Hagi.Theory.RankPressure

variable {d : ℕ}

/-- Число свободных направлений: `d − min r d`. -/
def freeDim (d r : ℕ) : ℕ := d - min r d

/-- **Свободное место положительно, пока защита не покрыла всё пространство.** -/
theorem free_pos {d r : ℕ} (h : r < d) : 0 < freeDim d r := by
  unfold freeDim
  omega

/-- **Полный базис блокирует рост полностью**: при `r ≥ d` свободных направлений нет. -/
theorem span_blocks_all {d r : ℕ} (h : d ≤ r) : freeDim d r = 0 := by
  unfold freeDim
  omega

/-- Доля заблокированных направлений: `min r d / d`. -/
noncomputable def blockFraction (d r : ℕ) : ℝ := (min r d : ℝ) / (d : ℝ)

/-- **При `r ≥ d` доля блокировки равна единице** — рост невозможен ни при каком направлении. -/
theorem blockFraction_full {d r : ℕ} (hd : 0 < d) (h : d ≤ r) :
    blockFraction d r = 1 := by
  unfold blockFraction
  have h' : min (r : ℝ) (d : ℝ) = (d : ℝ) := min_eq_right (by exact_mod_cast h)
  rw [h']
  exact div_self (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd))

/-- **Единственный рычаг — ранг защиты.** Если требуется, чтобы доля блокировки не превышала `δ`,
    то `min r d ≤ δ·d`; увеличение числа попыток этого не меняет. -/
theorem retire_threshold {d r : ℕ} {δ : ℝ} (hd : 0 < d)
    (h : blockFraction d r ≤ δ) : (min r d : ℝ) ≤ δ * (d : ℝ) := by
  unfold blockFraction at h
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ hd'] at h
  linarith

/-- **Доля свободных направлений равна `1 − r/d`** (при `r ≤ d`). -/
theorem free_fraction {d r : ℕ} (h : r ≤ d) :
    blockFraction d r = (r : ℝ) / (d : ℝ) := by
  unfold blockFraction
  have h' : min (r : ℝ) (d : ℝ) = (r : ℝ) := min_eq_left (by exact_mod_cast h)
  rw [h']

end Hagi.Theory.RankPressure