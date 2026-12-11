/-
Copyright (c) 2026 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/
import Hagi.Research.SchellingPercolation
import Hagi.Unified.ParetoExecution

/-!
Карантин (происхождение): архивный исследовательский код вне сборки по умолчанию; не живой код.

# Ограниченный структурный допуск конечных кандидатов-контроллеров

Ограниченный взгляд сохраняет качество, преемника, объявленные ресурсы
и модельную безопасность заданного контроллера и дополнительно требует
локальной совместимости графа и пути из каждой верхней вершины в какую-либо нижнюю.
Осуществимость и ограждённый выбор ресурсов остаются таковыми у существующих
конечных провайдеров. Предикаты графа — конечные структурные условия,
а не утверждения о физической безопасности, качестве задачи или вероятности перколяции.
-/

namespace Hagi.Contracts.SchellingCandidateSelection

open Hagi.Optimization.Schelling Hagi.Unified.ParetoExecution

universe u

open Classical in
/-- Каждая вершина выполняет локальную квоту совместимых соседей, и каждая
верхняя вершина достигает какой-либо нижней в том же заданном конечном графе. -/
def structuralConstraint {V : Type u} [Fintype V] (G : SimpleGraph V)
    (compatibility : V → V → ℝ) (k : ℕ) (top bottom : V → Prop) : Prop :=
  (∀ v, locallySatisfied G compatibility k v) ∧
    ∀ s, top s → ∃ t, bottom t ∧ G.Reachable s t

open Classical in
/-- Ограничить существующий контроллер зависящим от действия графом,
сохраняя его значение, шаг, память, операции и исходную модельную безопасность. -/
def withStructuralConstraint {A : Type} {Γ V : Type*} [Fintype V]
    (p : ControllerProblem A Γ) (graphOf : A → SimpleGraph V)
    (compatibility : V → V → ℝ) (k : ℕ) (top bottom : V → Prop) :
    ControllerProblem A Γ where
  value := p.value
  step := p.step
  memory := p.memory
  operations := p.operations
  safe := fun a => p.safe a ∧
    structuralConstraint (graphOf a) compatibility k top bottom

open Classical in
/-- Структурный допуск — это в точности исходная осуществимость вместе с
собственным ограничением графа кандидата; структурный предикат не ослабляет
и не скрывает ни исходную безопасность, ни какой-либо из пределов. -/
theorem mem_feasible_withStructuralConstraint
    {A : Type} {Γ V : Type*} [Fintype V] [Fintype A]
    (p : ControllerProblem A Γ) [DecidablePred p.safe]
    (graphOf : A → SimpleGraph V) (compatibility : V → V → ℝ) (k : ℕ)
    (top bottom : V → Prop) (M C : ℕ) (a : A) :
    a ∈ feasible (withStructuralConstraint p graphOf compatibility k top bottom) M C ↔
      a ∈ feasible p M C ∧
        structuralConstraint (graphOf a) compatibility k top bottom := by
  rw [mem_feasible, mem_feasible]
  constructor
  · rintro ⟨⟨hsafe, hstructural⟩, hmemory, hoperations⟩
    exact ⟨⟨hsafe, hmemory, hoperations⟩, hstructural⟩
  · rintro ⟨⟨hsafe, hmemory, hoperations⟩, hstructural⟩
    exact ⟨⟨hsafe, hstructural⟩, hmemory, hoperations⟩

end Hagi.Contracts.SchellingCandidateSelection
