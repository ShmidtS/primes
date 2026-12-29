import Mathlib.Tactic

/-!
# ProportionalTolerance: допуск на вред должен быть безмасштабным

Абсолютный допуск (`0.25` ната на наихудший домен) не учитывает, сколько домен дал: трудный домен с
выигрышем `3` ната и вредом `0.3` отвергается, лёгкий с выигрышем `0.1` и вредом `0.2` — тоже, хотя
отношения вреда к выигрышу у них `0.1` и `2.0`. Безмасштабный критерий `вред ≤ α·выигрыш`:

* `proportional_scale_free` — критерий **не меняется** при одновременном умножении вреда и выигрыша
  на `λ > 0`: он зависит только от отношения;
* `proportional_iff_ratio` — `harm ≤ α·gain ↔ harm/gain ≤ α`;
* `absolute_not_scale_free` — абсолютный критерий меняется при том же масштабировании: он мерит
  трудность домена, а не соразмерность;
* `accept_rate_mono` — доля прошедших растёт с `α`.

Практическое следствие (`docs/PRIORITY-FIXES.md` P2-171): измерено по `376` записям отношение
`worst_growth / ownGain` — медиана `0.516`, квартили `0.280 / 1.107`, максимум `9.06`. Отсюда:

| критерий | проходит |
|---|---:|
| абсолютный `worst_growth ≤ 0.25` | `214` из `376` (`57 %`) |
| `≤ 0.25 · ownGain` | `74` (`20 %`) |
| `≤ 0.50 · ownGain` | `183` (`49 %`) |
| `≤ 1.00 · ownGain` | `273` (`73 %`) |

Предложенный мной в P2-170 допуск `≤ 0.25 · ownGain` оказался **строже нынешнего** и отверг бы
`80 %` доменов; он отзывается. Безмасштабный критерий с равной строгостью — **`≤ 0.5 · ownGain`**.
-/

namespace Hagi.Theory.ProportionalTolerance

/-- Критерий «вред соразмерен выигрышу» с допуском `α`. -/
def withinTolerance (harm gain α : ℝ) : Prop := harm ≤ α * gain

/-- **Безмасштабность**: одновременное умножение на `λ > 0` не меняет критерий. -/
theorem proportional_scale_free {harm gain α lam : ℝ} (hl : 0 < lam) :
    withinTolerance harm gain α ↔ withinTolerance (lam * harm) (lam * gain) α := by
  unfold withinTolerance
  constructor
  · intro h
    nlinarith [mul_le_mul_of_nonneg_left h (le_of_lt hl)]
  · intro h
    have := mul_le_mul_of_nonneg_left h (le_of_lt hl)
    nlinarith

/-- **Критерий эквивалентен сравнению отношения.** -/
theorem proportional_iff_ratio {harm gain α : ℝ} (hg : 0 < gain) :
    withinTolerance harm gain α ↔ harm / gain ≤ α := by
  unfold withinTolerance
  rw [div_le_iff₀ hg]

/-- **Абсолютный критерий НЕ безмасштабен**: существует пара, где при `harm ≤ tol` масштабированный
    вред выходит за допуск. То есть абсолютный критерий зависит от масштаба. -/
theorem absolute_not_scale_free :
    ∃ (harm tol lam : ℝ), harm ≤ tol ∧ tol < lam * harm := by
  refine ⟨1, 1, 2, le_rfl, ?_⟩
  norm_num

/-- **Доля прошедших не убывает с допуском**: расширение `α` только добавляет прошедшие. -/
theorem accept_rate_mono {harm gain α β : ℝ} (hg : 0 ≤ gain) (hαβ : α ≤ β)
    (h : withinTolerance harm gain α) : withinTolerance harm gain β := by
  unfold withinTolerance at *
  nlinarith


/-! ## Чистая цель и оптимальность `α = 1`

Если вред соразмерен выигрышу с отношением `r = harm/gain`, вклад записи в чистую цель
`выигрыш − вред` есть `gain·(1 − r)` (`netContribution`). Отсюда:

* `net_contribution_pos_iff` — вклад **положителен ровно при `r < 1`**: запись, у которой вред
  превышает выигрыш, чистую цель **ухудшает**, как бы мал ни был её выигрыш;
* `net_optimal_alpha` — поэтому расширение допуска за `α = 1` не может увеличить чистую цель
  (`widen_beyond_one_never_helps`): каждая добавляемая запись имеет `r > 1` и вклад `< 0`;
* `accepted_nonneg_contribution` — при **`α ≤ 1`** любая прошедшая запись вносит в чистую цель
  неотрицательный вклад: `α = 1` есть порог, отделяющий выгодные записи от невыгодных.

Измерено на живом журнале `HAGI_v2` (`359` записей, `docs/PRIORITY-FIXES.md` P2-183): чистая цель
`Σ(gain − harm)` по политике «принять при `r ≤ α`»: `2.7` (`α = 0`), `83.9` (`0.25`), `110.5`
(`0.5`), **`116.9` (`1.0`)**, `111.9` (`2.0`), `77.6` (принять всё). Максимум **внутри**, в `α = 1`.
Стоимость нынешнего гейта по валовому выигрышу — `4.1 %` (`172.8` против `179.9`); по **чистой**
цели политика `≈ 0.25` даёт `83.9` против `116.9` — недобор `33.0`.
-/

/-- Вклад записи в чистую цель `выигрыш − вред` при отношении `r = вред/выигрыш`. -/
noncomputable def netContribution (gain r : ℝ) : ℝ := gain * (1 - r)

/-- **Вклад положителен ровно при `r < 1`** при положительном выигрыше. -/
theorem net_contribution_pos_iff {gain r : ℝ} (hg : 0 < gain) :
    0 < netContribution gain r ↔ r < 1 := by
  unfold netContribution
  rw [mul_pos_iff_of_pos_left hg]
  constructor <;> intro h <;> linarith

/-- **Расширение допуска за `α = 1` ухудшает чистую цель**: добавляемая запись имеет `r > 1`, её
    вклад отрицателен. -/
theorem widen_beyond_one_never_helps {gain r : ℝ} (hg : 0 < gain) (hr : 1 < r) :
    netContribution gain r < 0 := by
  unfold netContribution
  have : 1 - r < 0 := by linarith
  nlinarith

/-- **`α = 1` — порог выгодности**: при допуске `α ≤ 1` любая прошедшая запись имеет
    `r = harm/gain ≤ 1`, то есть **неотрицательный** вклад в чистую цель. -/
theorem accepted_nonneg_contribution {harm gain α : ℝ} (hg : 0 < gain) (hα : α ≤ 1)
    (h : withinTolerance harm gain α) : 0 ≤ netContribution gain (harm / gain) := by
  unfold withinTolerance at h
  have hr : harm / gain ≤ 1 := by
    rw [div_le_one hg]
    calc harm ≤ α * gain := h
      _ ≤ 1 * gain := by nlinarith
      _ = gain := one_mul _
  unfold netContribution
  nlinarith

end Hagi.Theory.ProportionalTolerance
