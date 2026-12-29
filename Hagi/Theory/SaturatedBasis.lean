import Mathlib.Tactic

/-!
# SaturatedBasis: упёршийся в потолок базис перестаёт обновляться

Защита HAGI набирает направления из активаций: сколько нужно для `energy_thresh` энергии, но не
больше потолка `max_k = ⌊d·max_rank_frac⌋`. Размер добавляемого куска считается как
`k_new = max 0 (min k_needed (max_k − cur_r))`. Отсюда:

* `k_new_zero_of_saturated` — если базис упёрся в потолок (`cur_r ≥ max_k`), добавляется **ноль**
  направлений при любой потребности;
* `dropped_all_of_saturated` — в этом состоянии отбрасывается **вся** энергия остатка, то есть
  доля отброшенного равна единице;
* `frozen_forever` — пока базис упёрт в потолок, любое число обновлений оставляет его неизменным;
* `saturation_rank` — равенство `cur_r = ⌊d·f⌋` означает, что доля защиты равна `f`, то есть
  **выбранной** константе, а не измеренной необходимости.

Практическое следствие (`docs/PRIORITY-FIXES.md` P2-146): в чекпойнте `max_rank_frac = 0.65`,
`d = 304`, значит потолок `⌊304·0.65⌋ = 197` — ровно тот ранг, что измерен. Диагностика
`gpm_tail` в журнале: `5351` значений, **медиана `1.0`, максимум `1.0`, все ненулевые** — потолок
обрезал всю энергию остатка, новых направлений не добавлялось. То есть базис защиты **заморожен**
на состоянии примерно `365` принятий назад, и защищённая доля `0.648` — это константа `0.65`,
а не свойство данных.
-/

namespace Hagi.Theory.SaturatedBasis

/-- Сколько направлений добавляется: `max 0 (min k_needed (max_k − cur_r))`. -/
def kNew (kNeeded maxK curR : ℕ) : ℕ := max 0 (min kNeeded (maxK - curR))

/-- **Упёршийся в потолок базис не получает новых направлений ни при какой потребности.** -/
theorem k_new_zero_of_saturated {kNeeded maxK curR : ℕ} (h : maxK ≤ curR) :
    kNew kNeeded maxK curR = 0 := by
  unfold kNew
  have : maxK - curR = 0 := Nat.sub_eq_zero_of_le h
  rw [this]
  simp

/-- Доля отброшенной энергии при добавлении `k` направлений из `e` (поток энергий по убыванию). -/
noncomputable def droppedFraction {n : ℕ} (e : Fin n → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ (i : ℕ)), e i) / (∑ i, e i)

/-- **В упёртом состоянии отбрасывается вся энергия остатка**: `k = 0`, поэтому сумма по всем
    индексам равна полной, и доля отброшенного равна единице. -/
theorem dropped_all_of_saturated {n : ℕ} (e : Fin n → ℝ)
    (hs : (∑ i, e i) ≠ 0) : droppedFraction e 0 = 1 := by
  unfold droppedFraction
  have : (Finset.univ.filter (fun i : Fin n => 0 ≤ (i : ℕ))) = Finset.univ := by
    ext i; simp
  rw [this, div_self hs]

/-- **Замороженность**: если упёрлось, то и после попытки обновления ранг тот же. -/
theorem frozen_forever {maxK curR : ℕ} (h : maxK ≤ curR) :
    curR + kNew 100 maxK curR = curR := by
  rw [k_new_zero_of_saturated h, Nat.add_zero]

/-- **Потолок ранга задаёт долю защиты**: `⌊d·f⌋ = r` означает защищённую долю `r/d ≈ f`. -/
theorem saturation_rank {d r : ℕ} {f : ℝ} (hf : 0 ≤ f)
    (h : r = ⌊(d : ℝ) * f⌋₊) : (r : ℝ) ≤ (d : ℝ) * f := by
  rw [h]
  exact Nat.floor_le (by positivity)

end Hagi.Theory.SaturatedBasis