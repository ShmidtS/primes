import Mathlib.Tactic
namespace Hagi.Model.DeadAxes
open Function

/-- Шаг расширенной нулями сети: старые координаты преобразуются как `G`, новые
(полученные grow_width нулями) обнуляются на каждом шаге. -/
def step (G : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (G p.1, 0)

/-- **Мёртвые оси остаются мёртвыми.** Если ширина расширена нулями (новые столбцы
W_loc — нули), то новая координата `p.2` равна нулю после каждого шага (`t ≥ 1`), и
выход зависит только от старой координаты. Причина коллапса скрытого состояния
O77 / 21zz-R (`erank 2.62 / 344`, мёртвых осей `6366` в 49 параметрах): ось,
рождённая нулём, не получает ни сигнала, ни градиента. Правка кода (GROW_EPS-шум
`ε/√d₀` в новых столбцах) выводит ось из этой фиксированной точки. -/
theorem dead_iter (G : ℝ → ℝ) : ∀ (t : ℕ) (x : ℝ), (step G)^[t] (x, 0) = (G^[t] x, 0) := by
  intro t
  induction t with
  | zero => intro x; rfl
  | succ t ih =>
      intro x
      rw [iterate_succ_apply]
      have hs : step G (x, 0) = (G x, 0) := rfl
      rw [hs, ih]
      rfl

theorem dead_axes_stay_dead (G : ℝ → ℝ) (a b : ℝ) (t : ℕ) :
    (step G)^[t + 1] (a, b) = (G^[t + 1] a, 0) := by
  rw [iterate_succ_apply]
  have hs : step G (a, b) = (G a, 0) := rfl
  rw [hs, dead_iter]
  rfl

end Hagi.Model.DeadAxes
