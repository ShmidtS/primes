/-
Copyright (c) 2026 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/
import Hagi.Research.SchellingPercolation
import Hagi.Probability.MarkovPathSupport

/-!
Карантин (происхождение): архивный исследовательский код вне сборки по умолчанию; не живой код.

# Положительная поддержка обходов графа при марковской маршрутизации

Этот изолированный кандидат адаптирует `SimpleGraph.Walk.getVert` из Mathlib к
существующему конечному `historyLaw`. Заданный обход даёт точную историю вершин
положительной массы, а не утверждение о попадании в концевую вершину или об общем горизонте.
Экзистенциальный `Hagi.Percolation.crossing` используется только на заданной паре;
универсальные старты сверху требуют отдельной явной посылки достижимости.

Нормированное ядро соседей использует PMF-значный `uniformOfFinset` из Hagi, а не
одноимённую мерозначную конструкцию из Mathlib.
-/

set_option relaxedAutoImplicit false

namespace Hagi.Optimization.MarkovPercolation

open Hagi.Percolation Hagi.Probability
open Hagi.Probability.MarkovPathSupport

universe u

variable {V : Type u}

/-- Нормированное ядро маршрутизации имеет поддержку ровно на рёбрах графа. -/
def supportedRoutingKernel (G : SimpleGraph V) (K : V → PMF V) : Prop :=
  ∀ a b, b ∈ (K a).support ↔ G.Adj a b

/-- Конечная история вершин заданного обхода графа. -/
def walkHistory {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    History V w.length := fun i => w.getVert i.val

@[simp] theorem walkHistory_zero {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    walkHistory w (historyIndex w.length 0) = u := by
  simp [walkHistory, historyIndex]

@[simp] theorem walkHistory_last {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    walkHistory w (historyIndex w.length w.length) = v := by
  simp [walkHistory, historyIndex]

/-- Каждое реальное ребро является поддерживаемым переходом ядра. Обратное
намеренно не утверждается: одностороннее ядро может класть массу на не-рёбра. -/
def adjSupportedRoutingKernel (G : SimpleGraph V) (K : V → PMF V) : Prop :=
  ∀ a b, G.Adj a b → b ∈ (K a).support

/-- Поддержка-равенство даёт прямое направление, нужное односторонней поддержке. -/
theorem adjSupportedRoutingKernel_of_supportedRoutingKernel
    (G : SimpleGraph V) (K : V → PMF V)
    (hK : supportedRoutingKernel G K) : adjSupportedRoutingKernel G K :=
  fun a b hab => (hK a b).mpr hab

/-- Требуются только переходы, реально встречающиеся до концевой вершины обхода.
Это адаптер к существующей теореме о полной истории, а не ещё одна индукция. -/
theorem historyLaw_walk_support_of_steps (G : SimpleGraph V) (K : ℕ → V → PMF V)
    {u v : V} (w : G.Walk u v) {initial : PMF V}
    (hu : u ∈ initial.support)
    (hsteps : ∀ j < w.length,
      w.getVert (j + 1) ∈ (K j (w.getVert j)).support) :
    walkHistory w ∈
      (historyLaw initial K w.length w.length).support := by
  apply historyLaw_full_support
  · simpa [walkHistory, historyIndex] using hu
  · intro j hj
    simpa only [walkHistory, historyIndex_val, Nat.min_eq_left hj.le,
      Nat.min_eq_left (by omega : j + 1 ≤ w.length)] using hsteps j hj

/-- Любой заданный обход графа поддерживается однородным односторонним ядром. -/
theorem historyLaw_walk_support_of_adjSupported
    (G : SimpleGraph V) (K : V → PMF V)
    (hK : adjSupportedRoutingKernel G K) {u v : V} (w : G.Walk u v)
    {initial : PMF V} (hu : u ∈ initial.support) :
    walkHistory w ∈
      (historyLaw initial (fun _ => K) w.length w.length).support := by
  apply historyLaw_walk_support_of_steps G (fun _ => K) w hu
  intro j hj
  exact hK _ _ (w.adj_getVert_succ hj)

/-- Любой обход графа является поддерживаемой полной историей для однородного
поддерживаемого ядра маршрутизации и любого начального закона с поддержкой первой вершины. -/
theorem historyLaw_walk_support (G : SimpleGraph V) (K : V → PMF V)
    (hK : supportedRoutingKernel G K) {u v : V} (w : G.Walk u v)
    {initial : PMF V} (hu : u ∈ initial.support) :
    walkHistory w ∈
      (historyLaw initial (fun _ => K) w.length w.length).support := by
  exact historyLaw_walk_support_of_adjSupported G K
    (adjSupportedRoutingKernel_of_supportedRoutingKernel G K hK) w hu

/-- Форма положительной точечной массы для `historyLaw_walk_support`. -/
theorem historyLaw_walk_apply_pos (G : SimpleGraph V) (K : V → PMF V)
    (hK : supportedRoutingKernel G K) {u v : V} (w : G.Walk u v)
    {initial : PMF V} (hu : u ∈ initial.support) :
    0 < historyLaw initial (fun _ => K) w.length w.length (walkHistory w) :=
  (PMF.apply_pos_iff _ _).mpr (historyLaw_walk_support G K hK w hu)

/-- Существующий экзистенциальный кроссинг даёт пару и обход, точная история
которого поддержана с чистого старта при более слабой односторонней посылке. -/
theorem exists_walk_history_support_of_crossing_of_adjSupported {L M : ℕ}
    {top bottom : Hagi.Percolation.V L → Prop} {qv : ℕ} {ω : Hagi.Percolation.V L → Fin M}
    {K : Hagi.Percolation.V L → PMF (Hagi.Percolation.V L)}
    (hK : adjSupportedRoutingKernel (openGraph (openAt qv ω)) K)
    (hcross : crossing top bottom qv ω) :
    ∃ (a b : Hagi.Percolation.V L) (w : (openGraph (openAt qv ω)).Walk a b),
      top a ∧ bottom b ∧
        walkHistory w ∈
          (historyLaw (PMF.pure a) (fun _ => K) w.length w.length).support := by
  obtain ⟨a, b, ha, hb, ⟨w⟩⟩ := hcross
  exact ⟨a, b, w, ha, hb, historyLaw_walk_support_of_adjSupported _ _ hK w (by simp)⟩

/-- Существующий экзистенциальный кроссинг даёт пару и обход, точная история
которого поддержана с чистого старта. -/
theorem exists_walk_history_support_of_crossing {L M : ℕ}
    {top bottom : Hagi.Percolation.V L → Prop} {qv : ℕ} {ω : Hagi.Percolation.V L → Fin M}
    {K : Hagi.Percolation.V L → PMF (Hagi.Percolation.V L)}
    (hK : supportedRoutingKernel (openGraph (openAt qv ω)) K)
    (hcross : crossing top bottom qv ω) :
    ∃ (a b : Hagi.Percolation.V L) (w : (openGraph (openAt qv ω)).Walk a b),
      top a ∧ bottom b ∧
        walkHistory w ∈
          (historyLaw (PMF.pure a) (fun _ => K) w.length w.length).support := by
  exact exists_walk_history_support_of_crossing_of_adjSupported
    (adjSupportedRoutingKernel_of_supportedRoutingKernel _ _ hK) hcross

/-- Универсальные старты сверху доступны только из явной универсальной посылки
достижимости. Разные обходы сохраняют свои независимые горизонты. -/
theorem exists_walk_history_support_of_forall_top {L M : ℕ}
    {top bottom : Hagi.Percolation.V L → Prop} {qv : ℕ} {ω : Hagi.Percolation.V L → Fin M}
    {K : Hagi.Percolation.V L → PMF (Hagi.Percolation.V L)}
    (hK : supportedRoutingKernel (openGraph (openAt qv ω)) K)
    (hreach : ∀ a, top a →
      ∃ b, bottom b ∧ (openGraph (openAt qv ω)).Reachable a b) :
    ∀ a, top a →
      ∃ (b : Hagi.Percolation.V L) (w : (openGraph (openAt qv ω)).Walk a b), bottom b ∧
        walkHistory w ∈
          (historyLaw (PMF.pure a) (fun _ => K) w.length w.length).support := by
  intro a ha
  obtain ⟨b, hb, ⟨w⟩⟩ := hreach a ha
  exact ⟨b, w, hb, historyLaw_walk_support _ _ hK w (by simp)⟩

open Classical in
/-- Равномерная нормированная маршрутизация на заданном непустом finset соседей. -/
noncomputable def uniformNeighborKernel [Fintype V] (G : SimpleGraph V)
    [SimpleGraph.LocallyFinite G]
    (hne : ∀ v, (G.neighborFinset v).Nonempty) : V → PMF V := by
  classical
  exact fun v => Hagi.Probability.PMF.uniformOfFinset (G.neighborFinset v) (hne v)

/-- Равномерная маршрутизация с непустыми соседями имеет в качестве поддержки ровно
рёбра графа; в частности, пары с собой и прочие не-рёбра исключены. -/
theorem uniformNeighborKernel_support [Fintype V] (G : SimpleGraph V)
    [SimpleGraph.LocallyFinite G]
    (hne : ∀ v, (G.neighborFinset v).Nonempty) :
    supportedRoutingKernel G (uniformNeighborKernel G hne) := by
  classical
  intro a b
  constructor
  · intro hb
    have hmem : b ∈ G.neighborFinset a := by
      by_contra hnot
      rw [PMF.mem_support_iff, uniformNeighborKernel,
        Hagi.Probability.PMF.uniformOfFinset_apply, ite_eq_right hnot] at hb
      exact hb rfl
    exact (G.mem_neighborFinset a b).mp hmem
  · intro hab
    have hmem : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hab
    rw [PMF.mem_support_iff, uniformNeighborKernel,
      Hagi.Probability.PMF.uniformOfFinset_apply, ite_eq_left hmem]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- Равномерная маршрутизация в неизолированных вершинах и чистая строка в
изолированных. Последнее — это тотализация строки, а не ребро графа в себя,
остановка по временному terminus или запасной вариант `Option.none`. -/
noncomputable def neighborOrStayKernel [Fintype V] (G : SimpleGraph V)
    [SimpleGraph.LocallyFinite G] : V → PMF V := by
  classical
  exact fun v => if hv : (G.neighborFinset v).Nonempty then
    Hagi.Probability.PMF.uniformOfFinset (G.neighborFinset v) hv
  else PMF.pure v

/-- Смежности достаточно для поддержки в полном ядре «сосед или остаться». -/
theorem neighborOrStayKernel_adjSupported [Fintype V]
    (G : SimpleGraph V) [SimpleGraph.LocallyFinite G] :
    adjSupportedRoutingKernel G (neighborOrStayKernel G) := by
  classical
  intro a b hab
  have hmem : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hab
  have hne : (G.neighborFinset a).Nonempty := ⟨b, hmem⟩
  rw [PMF.mem_support_iff, neighborOrStayKernel, dite_eq_left hne,
    Hagi.Probability.PMF.uniformOfFinset_apply, ite_eq_left hmem]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- В изолированной вершине реальная строка PMF является чистым PMF. -/
theorem neighborOrStayKernel_isolated [Fintype V]
    (G : SimpleGraph V) [SimpleGraph.LocallyFinite G] {a : V}
    (ha : G.IsIsolated a) : neighborOrStayKernel G a = PMF.pure a := by
  classical
  have hne : ¬ (G.neighborFinset a).Nonempty := by
    rintro ⟨b, hb⟩
    exact ha b ((G.mem_neighborFinset a b).mp hb)
  simp [neighborOrStayKernel, hne]

open Hagi.Optimization.Schelling

open Classical in
/-- qv=1: поддержка-равенство невозможна в изолированной замкнутой ячейке, тогда как
полное одностороннее ядро, его реальная чистая строка и нулевая история имеются.
Последняя конъюнкция отдельно потребляет свидетельство отсутствия кроссинга. -/
example :
    ¬ (∃ K, supportedRoutingKernel (openGraph (openAt 1 paritySeed)) K) ∧
    adjSupportedRoutingKernel (openGraph (openAt 1 paritySeed))
      (neighborOrStayKernel (openGraph (openAt 1 paritySeed))) ∧
    neighborOrStayKernel (openGraph (openAt 1 paritySeed)) ((0, 1) : Hagi.Percolation.V 2) =
      PMF.pure ((0, 1) : Hagi.Percolation.V 2) ∧
    (∃ w : (openGraph (openAt 1 paritySeed)).Walk ((0, 1) : Hagi.Percolation.V 2)
        ((0, 1) : Hagi.Percolation.V 2),
      walkHistory w ∈
        (historyLaw (PMF.pure ((0, 1) : Hagi.Percolation.V 2))
          (fun _ => neighborOrStayKernel (openGraph (openAt 1 paritySeed)))
          w.length w.length).support) ∧
    ¬ crossing rowTop rowBot 1 paritySeed := by
  have hclosed : ¬ openAt 1 paritySeed ((0, 1) : Hagi.Percolation.V 2) := by
    norm_num [openAt, paritySeed, Percolation.seedParity]
  have hisolated :
      (openGraph (openAt 1 paritySeed)).IsIsolated ((0, 1) : Hagi.Percolation.V 2) := by
    intro b hab
    exact hclosed hab.2.1
  refine ⟨?_, neighborOrStayKernel_adjSupported _,
    neighborOrStayKernel_isolated _ hisolated, ?_, parity_not_crossing1⟩
  · rintro ⟨K, hK⟩
    obtain ⟨b, hb⟩ := (K ((0, 1) : Hagi.Percolation.V 2)).support_nonempty
    exact hisolated b ((hK _ b).mp hb)
  · refine ⟨SimpleGraph.Walk.nil, ?_⟩
    exact historyLaw_walk_support_of_adjSupported _ _
      (neighborOrStayKernel_adjSupported _) SimpleGraph.Walk.nil (by simp)

open Classical in
/-- qv=2: в явном конечном полностью открытом графе 2×2 есть непустые finset
соседей, ядро с поддержкой-равенством и поддерживаемая история кроссинга. -/
example : ∃ K : Hagi.Percolation.V 2 → PMF (Hagi.Percolation.V 2),
    supportedRoutingKernel (openGraph (openAt 2 paritySeed)) K ∧
    ∃ (a b : Hagi.Percolation.V 2) (w : (openGraph (openAt 2 paritySeed)).Walk a b),
      rowTop a ∧ rowBot b ∧
        walkHistory w ∈
          (historyLaw (PMF.pure a) (fun _ => K) w.length w.length).support := by
  have hne : ∀ c, ((openGraph (openAt 2 paritySeed)).neighborFinset c).Nonempty := by
    intro c
    fin_cases c
    · exact ⟨(0, 1), by
        norm_num [SimpleGraph.mem_neighborFinset, openGraph, openAt,
          paritySeed, seedParity, cellAdj, step]⟩
    · exact ⟨(0, 0), by
        norm_num [SimpleGraph.mem_neighborFinset, openGraph, openAt,
          paritySeed, seedParity, cellAdj, step]⟩
    · exact ⟨(1, 1), by
        norm_num [SimpleGraph.mem_neighborFinset, openGraph, openAt,
          paritySeed, seedParity, cellAdj, step]⟩
    · exact ⟨(1, 0), by
        norm_num [SimpleGraph.mem_neighborFinset, openGraph, openAt,
          paritySeed, seedParity, cellAdj, step]⟩
  let K := uniformNeighborKernel (openGraph (openAt 2 paritySeed)) hne
  have hK : supportedRoutingKernel (openGraph (openAt 2 paritySeed)) K :=
    uniformNeighborKernel_support _ _
  exact ⟨K, hK, exists_walk_history_support_of_crossing hK parity_crossing2⟩

open scoped BigOperators

universe v

variable {W : Type v}

/-- Обнуляет поле весов вне реального отношения соседства в графе. -/
noncomputable def maskedNeighborWeights (G : SimpleGraph W) (w : W → W → ENNReal) :
    W → W → ENNReal := fun a => (G.neighborSet a).indicator (w a)

/-- Нормирует маскированное поле весов только там, где каждая строка имеет
ненулевую конечную массу; при нарушении этих посылок чистая строка по умолчанию не даётся. -/
noncomputable def weightedNeighborKernel (G : SimpleGraph W) (w : W → W → ENNReal)
    (h0 : ∀ a, (∑' b, maskedNeighborWeights G w a b) ≠ 0)
    (htop : ∀ a, (∑' b, maskedNeighborWeights G w a b) ≠ ⊤) : W → PMF W :=
  fun a => PMF.normalize (maskedNeighborWeights G w a) (h0 a) (htop a)

/-- Точечная масса при явном маскированном нормировании. -/
theorem weightedNeighborKernel_apply (G : SimpleGraph W) (w : W → W → ENNReal)
    (h0 : ∀ a, (∑' b, maskedNeighborWeights G w a b) ≠ 0)
    (htop : ∀ a, (∑' b, maskedNeighborWeights G w a b) ≠ ⊤) (a b : W) :
    weightedNeighborKernel G w h0 htop a b =
      maskedNeighborWeights G w a b * (∑' c, maskedNeighborWeights G w a c)⁻¹ := by
  exact PMF.normalize_apply (h0 a) (htop a) b

/-- Поддержка — это смежность в графе с ненулевым исходным весом. -/
theorem mem_weightedNeighborKernel_support_iff (G : SimpleGraph W)
    (w : W → W → ENNReal)
    (h0 : ∀ a, (∑' b, maskedNeighborWeights G w a b) ≠ 0)
    (htop : ∀ a, (∑' b, maskedNeighborWeights G w a b) ≠ ⊤) (a b : W) :
    b ∈ (weightedNeighborKernel G w h0 htop a).support ↔
      G.Adj a b ∧ w a b ≠ 0 := by
  classical
  rw [weightedNeighborKernel, PMF.mem_support_normalize_iff]
  by_cases hab : G.Adj a b <;> simp [maskedNeighborWeights, hab]

/-- Точная поддержка требует положительности на каждом реальном ребре графа. -/
theorem weightedNeighborKernel_support (G : SimpleGraph W)
    (w : W → W → ENNReal)
    (h0 : ∀ a, (∑' b, maskedNeighborWeights G w a b) ≠ 0)
    (htop : ∀ a, (∑' b, maskedNeighborWeights G w a b) ≠ ⊤)
    (hpos : ∀ a b, G.Adj a b → w a b ≠ 0) :
    supportedRoutingKernel G (weightedNeighborKernel G w h0 htop) := by
  intro a b
  rw [mem_weightedNeighborKernel_support_iff G w h0 htop]
  exact ⟨fun h => h.1, fun hab => ⟨hab, hpos a b hab⟩⟩

end Hagi.Optimization.MarkovPercolation
