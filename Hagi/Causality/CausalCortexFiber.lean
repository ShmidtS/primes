import Mathlib.Tactic

/-!
# CausalCortexFiber — MDL-разреженный причинный граф (отчёт №2, блок 1)

Причинный граф над `d` узлами (SCM): кодирование причинного порядка стоит `d·ln d` нат,
каждое ребро — `ln d` нат (родитель среди `d`). Общая MDL-стоимость структуры с `k` рёбрами:
`C(d, k) = (d + k)·ln d`. Для полного DAG `k = d(d−1)/2` стоимость `O(d² ln d)`; MDL-выбор
`k` минимизирует `CE(k) + λ·k·ln d` — ребро добавляется ⇔ его вклад в CE больше `λ·ln d`.
Это разреживающее правило: CausalCortexFiber хранит только рёбра с `ΔCE > λ·ln d`.
-/

namespace Hagi.Causality.CausalCortexFiber

/-- MDL-стоимость структуры причинного графа: порядок (`d·ln d`) + `k` рёбер (`k·ln d`). -/
noncomputable def mdlCost (d k : ℕ) : ℝ := (d + k : ℝ) * Real.log d

/-- **Плотный DAG:** `k = d(d−1)/2` рёбер стоит `(d + d(d−1)/2)·ln d = d(d+1)/2·ln d` нат. -/
theorem mdlCost_dense (d : ℕ) :
    mdlCost d (d * (d - 1) / 2) = ((d + d * (d - 1) / 2 : ℕ) : ℝ) * Real.log d := by
  unfold mdlCost; push_cast; ring

/-- **Выигрыш разреженности:**фибр с `k ≤ d(d−1)/2` рёбрами экономит
`(d(d−1)/2 − k)·ln d` нат относительно плотного графа (≥ 0 при `d ≥ 1`). -/
theorem fiber_saving_nonneg (d k : ℕ) (hk : k ≤ d * (d - 1) / 2) (hd : 1 ≤ d) :
    mdlCost d (d * (d - 1) / 2) - mdlCost d k = ((d * (d - 1) / 2 - k : ℕ) : ℝ) * Real.log d ∧
      0 ≤ mdlCost d (d * (d - 1) / 2) - mdlCost d k := by
  unfold mdlCost
  have h : ((d * (d - 1) / 2 - k : ℕ) : ℝ) = ((d * (d - 1) / 2 : ℕ) : ℝ) - k :=
    Nat.cast_sub hk
  constructor
  · rw [h]; ring
  · have h0 : (0:ℝ) ≤ (d * (d - 1) / 2 - k : ℕ) := Nat.cast_nonneg _
    have hl : (0:ℝ) ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
    have heq : (↑d + ↑(d * (d - 1) / 2)) * Real.log ↑d - (↑d + ↑k) * Real.log ↑d
        = ((d * (d - 1) / 2 - k : ℕ) : ℝ) * Real.log d := by rw [h]; ring
    rw [heq]
    exact mul_nonneg h0 hl

/-- **MDL-правило добавления ребра:** ребро `e` с вкладом в CE `ΔCE = CE(k) − CE(k+1) > 0`
добавляется ⇔ `ΔCE ≥ λ·ln d` (стоимость кодирования родителя). Эквивалентно: MDL-цель
`CE(k) + λ·C(d,k)` не возрастает. -/
theorem mdl_edge_rule (CE : ℕ → ℝ) (lam d k : ℕ) (hd : 1 ≤ d)
    (_hdec : CE (k + 1) ≤ CE k) :
    CE k + lam * mdlCost d k - (CE (k + 1) + lam * mdlCost d (k + 1))
      = (CE k - CE (k + 1)) - lam * Real.log d := by
  unfold mdlCost
  push_cast
  have hl : (0:ℝ) ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  ring

end Hagi.Causality.CausalCortexFiber
