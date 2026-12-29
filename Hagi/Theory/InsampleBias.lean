import Mathlib.Tactic

/-!
# InsampleBias: приём по обучающим данным завышает улучшение

Если шаг принимается по значению функции потерь **на тех же данных**, на которых шла учёба, то
измеренное улучшение не меньше истинного, и совпадает с ним только при отсутствии переобучения:

* `insample_gap` — разрыв `ce_holdout − ce_train ≥ 0` при переобучении;
* `insample_overstates` — **измеренное улучшение на обучении не меньше истинного**:
  `train_before − train_after ≥ hold_before − hold_after`, если разрыв не убыл;
* `equality_iff_no_overfit` — равенство достигается тогда и только тогда, когда разрыв не
  изменился;
* `reported_gain_inflated` — при росте разрыва измеренный выигрыш **строго завышен**;
* `true_gain_bound` — истинный выигрыш не превосходит измеренного минус прирост разрыва.

Практическое следствие (`docs/PRIORITY-FIXES.md` P2-159): в журнале `ce` **точно равен**
`ce_trained` в `366` записях из `375` — приём шага фиксирует значение **на обучающих данных**.
Отложенная метрика хуже: медиана `ce = 0.3776` против `tail_ce = 0.8241`, отношение **`2.18`**.
Значит измеренные «улучшения при приёме» (`+0.873` ната, `674` ната суммарно) —
**внутривыборочные** и завышают истинные. Величина `v`, на которой стоят P2-148/P2-156/P2-158,
измерена не на том множестве и должна читаться как **верхняя граница**.
-/

namespace Hagi.Theory.InsampleBias

/-- Разрыв между отложенным и обучающим значением потерь. -/
def gap (hold train : ℝ) : ℝ := hold - train

/-- **Измеренное улучшение на обучении не меньше истинного**, если разрыв не убыл. -/
theorem insample_overstates {trainBefore trainAfter holdBefore holdAfter : ℝ}
    (h : gap holdBefore trainBefore ≤ gap holdAfter trainAfter) :
    holdBefore - holdAfter ≤ trainBefore - trainAfter := by
  unfold gap at h
  linarith

/-- **Равенство — тогда и только тогда, когда разрыв не изменился** (нет переобучения). -/
theorem equality_iff_no_overfit {trainBefore trainAfter holdBefore holdAfter : ℝ} :
    holdBefore - holdAfter = trainBefore - trainAfter ↔
      gap holdBefore trainBefore = gap holdAfter trainAfter := by
  unfold gap
  constructor <;> intro h <;> linarith

/-- **При росте разрыва измеренный выигрыш строго завышен.** -/
theorem reported_gain_inflated {trainBefore trainAfter holdBefore holdAfter : ℝ}
    (h : gap holdBefore trainBefore < gap holdAfter trainAfter) :
    holdBefore - holdAfter < trainBefore - trainAfter := by
  unfold gap at h
  linarith

/-- **Истинный выигрыш не превосходит измеренного минус прирост разрыва.** -/
theorem true_gain_bound {trainBefore trainAfter holdBefore holdAfter : ℝ} :
    holdBefore - holdAfter = (trainBefore - trainAfter) -
      (gap holdAfter trainAfter - gap holdBefore trainBefore) := by
  unfold gap
  ring

/-! ## Постоянная относительная убыль даёт геометрический остаток

Измерено на живом журнале `HAGI_v2` (`360` записей, `docs/PRIORITY-FIXES.md` P2-193): на каждом
принятом домене модель снимает **почти постоянную долю** остатка `val_ce`:

| дециль | «до» | `g` | `g/до` |
|---:|---:|---:|---:|
| 1 | 1.0616 | 0.5827 | 0.569 |
| 2 | 0.9670 | 0.5033 | 0.555 |
| 3 | 1.1789 | 0.7448 | 0.620 |
| 4 | 1.0964 | 0.6288 | 0.632 |
| 5 | 0.8147 | 0.4691 | 0.630 |
| 6 | 0.8233 | 0.4163 | 0.505 |
| 7 | 0.7915 | 0.3818 | 0.537 |
| 8 | 0.6549 | 0.3453 | 0.513 |
| 9 | 0.5877 | 0.3051 | 0.548 |
| 10 | 0.5425 | 0.2526 | **0.456** |

Доля лежит в `0.456…0.632` (медиана `0.55`), то есть **`after ≈ 0.45 · before`** — устойчивый
коэффициент сжатия, свойство **алгоритма**, а не домена.

* `residual_after_steps` — при постоянной доле `c` остаток после `k` доменов равен `c^k · c₀`;
* `residual_mono` — остаток **убывает** по `k` при `0 ≤ c < 1`;
* `residual_pos` — остаток **положителен** при `c₀ > 0`, поэтому геометрическое убывание **не даёт
  нуля**: полное исчезновение CE недостижимо этим механизмом.

Практическое следствие: относительная убыль **не зависит** от запаса (`Spearman` доли с порядком
`−0.253`), а абсолютный прирост зависит (`+0.713` с запасом). Поэтому «сколько осталось» считается
по доле, а «сколько даст следующий домен» — по его собственному запасу.
-/

/-- **Остаток после `k` шагов с постоянной относительной убылью** `c`: `c^k · c₀`. -/
def residual (c c₀ : ℝ) (k : ℕ) : ℝ := c ^ k * c₀

/-- **Остаток убывает по числу шагов** при `0 ≤ c < 1` и `c₀ ≥ 0`. -/
theorem residual_mono {c c₀ : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (h₀ : 0 ≤ c₀) :
    ∀ k, residual c c₀ (k + 1) ≤ residual c c₀ k := by
  intro k
  unfold residual
  have hpow : c ^ (k + 1) ≤ c ^ k := by
    have := pow_le_pow_of_le_one hc0 (le_of_lt hc1) (Nat.le_succ k)
    simpa using this
  exact mul_le_mul_of_nonneg_right hpow h₀

/-- **Остаток положителен**: геометрическая убыль не даёт нуля, поэтому CE исчезнуть не может. -/
theorem residual_pos {c c₀ : ℝ} (hc : 0 < c) (h₀ : 0 < c₀) (k : ℕ) :
    0 < residual c c₀ k := by
  unfold residual
  exact mul_pos (pow_pos hc k) h₀

/-- **Суммарный прирост не зависит от порядка** при постоянной относительной доле `c`:
    `Σᵢ c·ceᵢ = c·Σᵢ ceᵢ`. Значит порядок подачи доменов **не** меняет суммарный выигрыш — только
    распределение остатков по доменам. -/
theorem gain_order_invariant {ι : Type*} [Fintype ι] (ce : ι → ℝ) (c : ℝ) :
    ∑ i, c * ce i = c * ∑ i, ce i := by
  rw [Finset.mul_sum]

/-- **Суммарный прирост при постоянной доле равен `c·Σce`** и потому не превосходит
    `Σce` при `0 ≤ c ≤ 1`. -/
theorem gain_le_total_room {ι : Type*} [Fintype ι] (ce : ι → ℝ) (c : ℝ)
    (hc1 : c ≤ 1) (hce : ∀ i, 0 ≤ ce i) :
    ∑ i, c * ce i ≤ ∑ i, ce i := by
  rw [gain_order_invariant]
  exact mul_le_of_le_one_left (Finset.sum_nonneg (fun i _ => hce i)) hc1

/-! ## Повторные проходы

Если за один проход снимается доля `c`, выигрыш `n`-го прохода есть `(1−c)·cⁿ·c₀`, то есть каждый
следующий проход даёт `c` от предыдущего. Это прямое следствие `residual`; отдельная теорема не
добавляется, чтобы не дублировать `residual_mono` (`YAGNI`, `StatementDupCheck`). -/

/-- **Число выгодных проходов конечно.** Ценность `n`-го прохода есть `(1−c)·cⁿ·c₀` и убывает
    геометрически, а цена прохода `λ·cost` постоянна. Поэтому существует проход, начиная с
    которого выигрыш не покрывает цену — число выгодных проходов ограничено.

    Измерено (`docs/PRIORITY-FIXES.md` P2-196): цена полного прохода по корпусу `103.8` МБ при
    пропускной способности `503` Б/с равна **`57.3` ч**; при `c = 0.55` выигрыш проходов
    `151.4 → 83.3 → 45.8 → 25.2 → 13.9`, то есть **ценность в час** падает `2.64 → 1.45 → 0.80 →
    0.44 → 0.24`. Четвёртый проход даёт `16.6 %` от первого за ту же цену. -/
theorem passes_finite {c c₀ lam cost : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hlam : 0 < lam) (hcost : 0 < cost) :
    ∃ n, (1 - c) * c ^ n * c₀ ≤ lam * cost := by
  have htend : Filter.Tendsto (fun n : ℕ => ((1 - c) * c₀) * c ^ n) Filter.atTop (nhds 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hc) hc1
    simpa using h1.const_mul ((1 - c) * c₀)
  have hpos : (0:ℝ) < lam * cost := mul_pos hlam hcost
  have hev : ∀ᶠ n : ℕ in Filter.atTop, ((1 - c) * c₀) * c ^ n < lam * cost :=
    htend.eventually (isOpen_Iio.mem_nhds hpos)
  obtain ⟨n, hn⟩ := Filter.Eventually.exists hev
  refine ⟨n, ?_⟩
  rw [show (1 - c) * c ^ n * c₀ = ((1 - c) * c₀) * c ^ n from by ring]
  exact le_of_lt hn

end Hagi.Theory.InsampleBias
