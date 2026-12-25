/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib

/-!
# InverseDynamics — почему обратная задача сохраняет информацию о действии

Признак `Y` следующего состояния реагирует на остаток действия `U` (вариативность `q > 0`):
`Y − E[Y|G] = α·U + ε`, шум `ε` с дисперсией `σ²`. Линейный предсказатель `U` по `Y` имеет
минимальную ошибку `q·(1 − ρ²)`, где `ρ² = α²q/(α²q + σ²)` — доля объяснённой дисперсии.
Без признака `Y` лучший предсказатель — константа, ошибка `q`. Удаление `Y` увеличивает
минимальную ошибку не меньше чем на `q·ρ² = α²q²/(α²q + σ²)` (A²-JEPA, Proposition 3.2).
Отсюда: вспомогательная задача обратной динамики штрафует энкодер за потерю признаков,
реагирующих на действия. Формализация — алгебра линейной регрессии с одним признаком.
-/

namespace Hagi.Causality.InverseDynamics

/-- Доля дисперсии `U`, объясняемой признаком `Y` в линейной модели: `ρ² = α²q/(α²q + σ²)`. -/
noncomputable def rSquared (α q σ2 : ℝ) : ℝ := (α ^ 2 * q) / (α ^ 2 * q + σ2)

/-- Минимальная ошибка линейного предсказателя `U` по `Y`: `q·(1 − ρ²)` — остаточная дисперсия. -/
noncomputable def residError (α q σ2 : ℝ) : ℝ := q * (1 - rSquared α q σ2)

/-- **Остаточная ошибка в явном виде:** `q·σ²/(α²q + σ²)`. -/
theorem residError_eq (α q σ2 : ℝ) (hq : 0 < q) (hσ : 0 < σ2) :
    residError α q σ2 = q * σ2 / (α ^ 2 * q + σ2) := by
  unfold residError rSquared
  have hd : (0 : ℝ) < α ^ 2 * q + σ2 := by positivity
  have h : (1 : ℝ) - (α ^ 2 * q) / (α ^ 2 * q + σ2) = σ2 / (α ^ 2 * q + σ2) := by
    rw [eq_div_iff (ne_of_gt hd)]
    field_simp [ne_of_gt hd]
    ring
  rw [h]
  ring

/-- **Proposition 3.2 — нижняя граница потери при удалении признака.** При `q > 0`, `σ² > 0`
разница минимальных ошибок (без `Y` минус с `Y`) равна в точности
`α²q²/(α²q + σ²)`, что не меньше `0` и стремится к `q` при `σ² → 0`. -/
theorem removal_gain_eq (α q σ2 : ℝ) (hq : 0 < q) (hσ : 0 < σ2) :
    q - residError α q σ2 = α ^ 2 * q ^ 2 / (α ^ 2 * q + σ2) := by
  rw [residError_eq α q σ2 hq hσ]
  have hd : (0 : ℝ) < α ^ 2 * q + σ2 := by positivity
  field_simp [ne_of_gt hd]
  ring

/-- **Потеря неотрицательна и не превосходит `q`.** Удаление признака не уменьшает ошибку
и не может увеличить её больше чем на всю дисперсию `U`. -/
theorem removal_gain_bounds (α q σ2 : ℝ) (hq : 0 < q) (hσ : 0 < σ2) :
    0 ≤ α ^ 2 * q ^ 2 / (α ^ 2 * q + σ2) ∧ α ^ 2 * q ^ 2 / (α ^ 2 * q + σ2) ≤ q := by
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity : (0:ℝ) < α ^ 2 * q + σ2)]
    nlinarith [sq_nonneg (α * q)]

end Hagi.Causality.InverseDynamics
