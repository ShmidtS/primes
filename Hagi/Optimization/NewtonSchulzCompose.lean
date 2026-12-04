/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Hagi.Optimization.PolarExpressCert

/-!
# NewtonSchulzCompose — параметрическая композиция шагов Newton–Schulz

`PolarExpressCert` сертифицирует 3 шага с фиксированными коэффициентами
(`polar_express_cycle_cert`). Для переноса на любое расписание из `K` шагов
(например 10-шаговое с `σ ∈ [10⁻⁵, 1]`) достаточно пошаговых интервалов:
если каждый шаг `fₖ` переводит `[loₖ, hiₖ]` в `[loₖ₊₁, hiₖ₊₁]`, то композиция переводит
`[lo₀, hi₀]` в `[lo_K, hi_K]`. Это делает сертификацию любого расписания механической.
-/

namespace Hagi.Optimization.NewtonSchulzCompose

/-- Последовательность шагов с пошаговыми сертификатами. -/
structure Chain (α : Type*) [LE α] where
  f : ℕ → α → α
  lo : ℕ → α
  hi : ℕ → α
  step : ∀ k x, lo k ≤ x → x ≤ hi k → lo (k + 1) ≤ f k x ∧ f k x ≤ hi (k + 1)

/-- Итерация по `k` шагам. -/
def iter {α : Type*} [LE α] (C : Chain α) : ℕ → α → α
  | 0, x => x
  | k + 1, x => C.f k (iter C k x)

/-- **Композиция сертификатов**: `K` шагов переводят `[lo 0, hi 0]` в `[lo K, hi K]`. -/
theorem compose_cert {α : Type*} [LE α] (C : Chain α) : ∀ K x, C.lo 0 ≤ x → x ≤ C.hi 0 →
    C.lo K ≤ iter C K x ∧ iter C K x ≤ C.hi K := by
  intro K
  induction K with
  | zero => intro x h1 h2; exact ⟨h1, h2⟩
  | succ K ih =>
      intro x h1 h2
      obtain ⟨a, b⟩ := ih x h1 h2
      exact C.step K (iter C K x) a b

/-- Для расписания Newton–Schulz: шаги — `p5 a b c`, интервалы — подайте сертификаты
каждого шага (например из `polar_express_step_bound_up` или `polar_express_step_bound_down_end` с коэффициентами
расписания) — и `compose_cert` даёт итоговый интервал. -/
def nsChain (coef : ℕ → ℝ × ℝ × ℝ) (lo hi : ℕ → ℝ)
    (step : ∀ k x, lo k ≤ x → x ≤ hi k →
      lo (k + 1) ≤ Hagi.Optimization.p5 (coef k).1 (coef k).2.1 (coef k).2.2 x ∧
        Hagi.Optimization.p5 (coef k).1 (coef k).2.1 (coef k).2.2 x ≤ hi (k + 1)) :
    (Chain ℝ) where
  f k x := Hagi.Optimization.p5 (coef k).1 (coef k).2.1 (coef k).2.2 x
  lo := lo
  hi := hi
  step := step

/-- **Перенос на произвольное расписание**: 10 шагов (или любое `K`) с пошаговыми
сертификатами дают `σ ∈ [lo 0, hi 0] ↦ [lo K, hi K]`. -/
theorem ns_schedule_cert (coef : ℕ → ℝ × ℝ × ℝ) (lo hi : ℕ → ℝ) (K : ℕ)
    (step : ∀ k x, lo k ≤ x → x ≤ hi k →
      lo (k + 1) ≤ Hagi.Optimization.p5 (coef k).1 (coef k).2.1 (coef k).2.2 x ∧
        Hagi.Optimization.p5 (coef k).1 (coef k).2.1 (coef k).2.2 x ≤ hi (k + 1))
    (x : ℝ) (hx1 : lo 0 ≤ x) (hx2 : x ≤ hi 0) :
    lo K ≤ iter (nsChain coef lo hi step) K x ∧ iter (nsChain coef lo hi step) K x ≤ hi K :=
  compose_cert _ K x hx1 hx2

end Hagi.Optimization.NewtonSchulzCompose
