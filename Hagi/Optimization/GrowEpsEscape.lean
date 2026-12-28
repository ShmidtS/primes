import Mathlib.Tactic

/-!
# GrowEpsEscape: ε-старт новых размерностей и время выхода из него

`grow_width` даёт новым размерностям единственный вход — ε-шум в новых столбцах `W_loc`:
`_wl[:, d0:] = randn * (GROW_EPS / √d0)` (`optimal_lm.py:1660`). Нормировка на `√d0` сделана
затем, чтобы невязка входа не росла с шириной, — это верный инстинкт, но у него есть обратная
сторона: **сам ε-сигнал убывает как `1/√d`**.

По `Hagi.Optimization.ZeroAbsorbingGrowth.dead_forever` шаг веса пропорционален
сигналу на входе. Значит при неподвижном
сигнале масштаб новой размерности растёт **линейно по числу шагов** с приращением `a·ε`, и чтобы
выйти из ε-области до целевого масштаба `U`, нужно порядка `U/(a·ε)` шагов. Отсюда:

* `escapeSteps` — необходимое число шагов `U/(a·ε)`.
* `escapeSteps_doubles_on_quadruple_width` — **главное**: так как `ε = ε₀/√d`, увеличение ширины
  вчетверо удваивает необходимое число шагов. Время выхода растёт как `√d`.
* `not_functional_below_steps` — если бюджета шагов меньше `escapeSteps`, новая размерность
  **не достигает** масштаба `U`: она остаётся мёртвой не из-за нуля (как в
  `Hagi.Optimization.ZeroAbsorbingGrowth.dead_forever`), а из-за нехватки горизонта.

Численно при `GROW_EPS = 1e-3`: `ε(d=304) = 5.735·10⁻⁵`, `ε(608) = 4.056·10⁻⁵`,
`ε(1216) = 2.868·10⁻⁵`, `ε(2432) = 2.028·10⁻⁵`. Необходимые шаги при `a = 1, U = 0.1`:
`1744, 2466, 3487, 4932`. При бюджете приёма порядка `6748` шагов запас падает с `3.9×` до
`1.37×` по мере роста ширины.

Практический вывод: `GROW_EPS = 1e-3` не «просто малая константа»; вместе с делением на `√d0`
она задаёт **зависимое от ширины** время выхода. Если ширину наращивать дальше, ε-путь надо
масштабировать не как `1/√d`, а так, чтобы `U/(a·ε)` оставалось внутри бюджета шагов, — иначе
расширение платит объём (P2-125) за размерности, которые не успевают стать функциональными.
-/

namespace Hagi.Optimization.GrowEpsEscape

/-- Необходимое число шагов, чтобы при приращении `a·ε` за шаг дойти от нуля до масштаба `U`.
Непрерывная версия (без округления вверх): `U/(a·ε)`. -/
noncomputable def escapeSteps (a U ε : ℝ) : ℝ := U / (a * ε)

/-- **Время выхода растёт как `√d`.** При `ε = ε₀/√d` увеличение ширины вчетверо удваивает
необходимое число шагов: `escapeSteps (ε₀/√(4d)) = 2 · escapeSteps (ε₀/√d)`. То есть чем шире
модель, тем дольше её новые размерности остаются нефункциональными. -/
theorem escapeSteps_doubles_on_quadruple_width {a U ε₀ d : ℝ} (ha : 0 < a) (hU : 0 < U)
    (hε : 0 < ε₀) (hd : 0 < d) :
    escapeSteps a U (ε₀ / Real.sqrt (4 * d))
      = 2 * escapeSteps a U (ε₀ / Real.sqrt d) := by
  unfold escapeSteps
  have hs4 : (0 : ℝ) < Real.sqrt (4 * d) := Real.sqrt_pos.mpr (by positivity)
  have hs1 : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hsqrt : Real.sqrt (4 * d) = 2 * Real.sqrt d := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  rw [hsqrt]
  have hden : a * (ε₀ / (2 * Real.sqrt d)) ≠ 0 := by
    have : (0 : ℝ) < a * (ε₀ / (2 * Real.sqrt d)) := by positivity
    exact ne_of_gt this
  have hden1 : a * (ε₀ / Real.sqrt d) ≠ 0 := by
    have : (0 : ℝ) < a * (ε₀ / Real.sqrt d) := by positivity
    exact ne_of_gt this
  field_simp

/-- **Нехватка горизонта оставляет размерность мёртвой.** Если бюджета шагов `N` меньше
`U/(a·ε)`, то к концу горизонта масштаб новой размерности не достигает `U`. Это второй механизм
мертвизны: не поглощающий ноль (`Hagi.Optimization.ZeroAbsorbingGrowth.dead_forever`), а слишком короткий
горизонт при слишком малом `ε`. -/
theorem not_functional_below_steps {a U ε N : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hshort : N < escapeSteps a U ε) :
    N * (a * ε) < U := by
  unfold escapeSteps at hshort
  have hden : (0 : ℝ) < a * ε := by positivity
  rw [lt_div_iff₀ hden] at hshort
  nlinarith [hshort]

/-- **Порог на `ε` при заданном бюджете.** Чтобы за `N` шагов дойти до `U`, необходимо
`ε ≥ U/(a·N)`. Отсюда видно, что `ε` нельзя уменьшать безнаказанно: порог растёт как `1/N`. -/
theorem eps_threshold {a U ε N : ℝ} (ha : 0 < a) (hε : 0 < ε) (hN : 0 < N)
    (henough : escapeSteps a U ε ≤ N) :
    U / (a * N) ≤ ε := by
  unfold escapeSteps at henough
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < a * N)]
  have hden : (0 : ℝ) < a * ε := by positivity
  rw [div_le_iff₀ hden] at henough
  nlinarith [henough]

end Hagi.Optimization.GrowEpsEscape
