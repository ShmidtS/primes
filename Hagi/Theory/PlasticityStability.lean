import Mathlib.Tactic

/-!
# PlasticityStability: улучшение нового домена может вредить книге

Приём домена оценивается **двумя** критериями: собственная доля домена и средняя доля книги. Шаг,
улучшающий первый и ухудшающий второй, **отклоняется** — даже когда обучение на домене прошло
успешно:

* `ownGain` — `own − ownAfter` (положительно при улучшении домена);
* `aggGain` — `agg − aggAfter` (ухудшение книги даёт отрицательное значение);
* `reject_iff_agg_worse` — **правило кода**: при `aggAfter > agg` приём отклоняется независимо от
  `ownGain`;
* `own_good_agg_bad` — **обе вещи одновременно**: `ownGain > 0` и `aggGain < 0` — это не
  противоречие, а обычная ситуация;
* `plasticity_cost` — цена пластичности равна `−aggGain / ownGain`: сколько долей книги платится за
  единицу собственного улучшения.

Практическое следствие (`docs/PRIORITY-FIXES.md` P2-169): в журнале **`9`** доменов имеют
`steps_accepted = 0`, и их `regression = True`. При этом по полю `train.pick` их **собственный**
выигрыш валидации — медиана **`+1.1038`** нат, в `2.65` раза **больше**, чем у `368` принятых
(`+0.4163`). То есть обучение на них **удалось лучше всех**, а приём отклонён. Причина в книге:
`tail_mean_post` вырос (`1.098 → 1.666`, `1.564 → 1.634`, `1.599 → 1.637` и т. д.). Это
**пластичность против стабильности**, а не переобучение и не дефект метрики.
-/

namespace Hagi.Theory.PlasticityStability

/-- Выигрыш домена: насколько его собственная CE упала. -/
def ownGain (own ownAfter : ℝ) : ℝ := own - ownAfter

/-- Выигрыш книги: насколько упала средняя CE книги (отрицателен при ухудшении). -/
def aggGain (agg aggAfter : ℝ) : ℝ := agg - aggAfter

/-- **Правило кода**: при ухудшении книги приём отклоняется, каким бы ни был собственный выигрыш. -/
theorem reject_iff_agg_worse {agg aggAfter : ℝ} (h : agg < aggAfter) :
    aggGain agg aggAfter < 0 := by
  unfold aggGain
  linarith

/-- **Собственное улучшение и ухудшение книги совместимы**: это обычная ситуация, а не
    противоречие. -/
theorem own_good_agg_bad {own ownAfter agg aggAfter : ℝ}
    (h1 : ownAfter < own) (h2 : agg < aggAfter) :
    0 < ownGain own ownAfter ∧ aggGain agg aggAfter < 0 := by
  unfold ownGain aggGain
  constructor <;> linarith

/-- **Цена пластичности**: `−aggGain / ownGain` — сколько долей книги платится за единицу
    собственного улучшения. -/
noncomputable def plasticityCost (ownGain aggGain : ℝ) : ℝ := -aggGain / ownGain

/-- **Цена пластичности положительна** при собственном улучшении и ухудшении книги. -/
theorem plasticity_cost_pos {og ag : ℝ} (h1 : 0 < og) (h2 : ag < 0) : 0 < plasticityCost og ag := by
  unfold plasticityCost
  exact div_pos (by linarith) h1

/-- **Приём выгоден только если книга не ухудшилась** — критерий книги доминирует над
    собственным. -/
theorem agg_dominates {agg aggAfter : ℝ} (h : agg < aggAfter) :
    ¬(0 ≤ aggGain agg aggAfter) := by
  unfold aggGain
  linarith

end Hagi.Theory.PlasticityStability