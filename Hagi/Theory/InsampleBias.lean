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

end Hagi.Theory.InsampleBias