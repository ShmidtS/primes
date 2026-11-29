/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic

/-!
# Температура соседей SemCache — свободная константа

HAGI_v2 _sem_probs: `w ∝ exp(sim / T)`, `T = 0.02`. Для двух соседей с
зазором `g` вес лучшего `1/(1 + e^{−g/T})` зажат между `1 − e^{−g/T}` и `1`,
монотонен по `g/T`: при `g/T ≥ 3` голос уже почти top-1, при `g/T → 0` — почти
равномерный. Замер на суррогате (`scripts/ab_semcache_temp.py`):
CE 0.160…0.178 для `T ∈ [0.002, 1]`.
-/

namespace Hagi.Information.SoftmaxTemp
/-- Вес лучшего из двух соседей с зазором `g`: `1 − e^{−g/T} < w < 1`. -/
theorem top_weight_bounds (g T : ℝ) (hg : 0 < g) (hT : 0 < T) :
    let w := 1 / (1 + Real.exp (-(g / T)))
    1 - Real.exp (-(g / T)) < w ∧ w < 1 := by
  intro w
  have e : 0 < Real.exp (-(g / T)) := Real.exp_pos _
  have e1 : Real.exp (-(g / T)) < 1 := by
    apply Real.exp_lt_one_iff.mpr; apply neg_lt.mpr; exact div_pos hg hT
  constructor
  · rw [lt_div_iff₀ (by linarith : (0:ℝ) < 1 + Real.exp (-(g / T)))]
    nlinarith [e, e1]
  · rw [div_lt_one (by linarith : (0:ℝ) < 1 + Real.exp (-(g / T)))]
    nlinarith [e1]
end Hagi.Information.SoftmaxTemp
