/-
Copyright (c) 2026 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/
import Hagi.Probability.RankedStopRouting

/-!
# Маршрутизация с рангованной остановкой по кратчайшей дистанции

Для конечного графа, в котором из каждой вершины есть путь до фиксированной цели,
равномерная нормированная маршрутизация по соседям со строго меньшей дистанцией даёт
строгий прогресс ранга. Каноническая теорема рангованной остановки тогда даёт
единичную массу попадания в цель к общему срезу по числу вершин. Каждый
поддерживаемый нетерминальный шаг уменьшает на единицу точную дистанцию в графе.

Строка цели — чистая временная остановка, а не петля графа. Недостижимые
нецелевые вершины не имеют строки маршрутизации по умолчанию; всеобщая
достижимость — явная посылка тотального ядра.
-/

set_option relaxedAutoImplicit false

namespace Hagi.Optimization.GraphDistanceRouting

open Hagi.Probability
open Hagi.Probability.RankedStopRouting

universe u

variable {V : Type u}

open Classical in
noncomputable def shorterNeighborFinset [Fintype V] (G : SimpleGraph V)
    (target v : V) : Finset V :=
  (G.neighborFinset v).filter fun b => G.dist b target < G.dist v target

@[simp] theorem mem_shorterNeighborFinset [Fintype V]
    (G : SimpleGraph V) (target v b : V) :
    b ∈ shorterNeighborFinset G target v ↔
      G.Adj v b ∧ G.dist b target < G.dist v target := by
  classical
  simp [shorterNeighborFinset, SimpleGraph.mem_neighborFinset]

theorem exists_adj_dist_add_one_le {G : SimpleGraph V} {v target : V}
    (hr : G.Reachable v target) (hv : v ≠ target) :
    ∃ b, G.Adj v b ∧ G.dist b target + 1 ≤ G.dist v target := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  cases p with
  | nil => exact (hv rfl).elim
  | cons hadj q =>
      refine ⟨_, hadj, ?_⟩
      have hq := G.dist_le q
      simp only [SimpleGraph.Walk.length_cons] at hp
      omega

theorem dist_lt_card [Fintype V] (G : SimpleGraph V)
    {v target : V} (hr : G.Reachable v target) :
    G.dist v target < Fintype.card V := by
  obtain ⟨p, hp, hlen⟩ := hr.exists_path_of_dist
  rw [← hlen]
  exact hp.length_lt

open Classical in
theorem shorterNeighborFinset_nonempty [Fintype V]
    (G : SimpleGraph V) (target : V)
    (hreach : ∀ v, G.Reachable v target) {v : V} (hv : v ≠ target) :
    (shorterNeighborFinset G target v).Nonempty := by
  obtain ⟨b, hadj, hd⟩ := exists_adj_dist_add_one_le (hreach v) hv
  exact ⟨b, (mem_shorterNeighborFinset G target v b).mpr ⟨hadj, by omega⟩⟩

open Classical in
theorem shorterNeighborFinset_eq_empty_of_not_reachable [Fintype V]
    (G : SimpleGraph V) {target v : V} (hr : ¬ G.Reachable v target) :
    shorterNeighborFinset G target v = ∅ := by
  simp [shorterNeighborFinset, SimpleGraph.dist_eq_zero_of_not_reachable hr]

noncomputable def targetRank [Fintype V] (G : SimpleGraph V)
    (target v : V) : ℕ :=
  Fintype.card V - G.dist v target

open Classical in
noncomputable def shortestToTargetKernel [Fintype V]
    (G : SimpleGraph V) (target : V)
    (hreach : ∀ v, G.Reachable v target) : ℕ → V → PMF V :=
  fun _ v => if hv : v = target then PMF.pure target else
    Hagi.Probability.PMF.uniformOfFinset (shorterNeighborFinset G target v)
      (shorterNeighborFinset_nonempty G target hreach hv)

@[simp] theorem shortestToTargetKernel_target [Fintype V]
    (G : SimpleGraph V) (target : V)
    (hreach : ∀ v, G.Reachable v target) (t : ℕ) :
    shortestToTargetKernel G target hreach t target = PMF.pure target := by
  simp [shortestToTargetKernel]

theorem mem_shortestToTargetKernel_support [Fintype V]
    (G : SimpleGraph V) (target : V)
    (hreach : ∀ v, G.Reachable v target) {v : V} (hv : v ≠ target)
    (t : ℕ) (b : V) :
    b ∈ (shortestToTargetKernel G target hreach t v).support ↔
      b ∈ shorterNeighborFinset G target v := by
  classical
  rw [shortestToTargetKernel, dite_eq_right hv]
  constructor
  · intro hb
    by_contra hnot
    rw [PMF.mem_support_iff, Hagi.Probability.PMF.uniformOfFinset_apply,
      ite_eq_right hnot] at hb
    exact hb rfl
  · intro hb
    rw [PMF.mem_support_iff, Hagi.Probability.PMF.uniformOfFinset_apply,
      ite_eq_left hb]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

theorem targetRank_strictMono [Fintype V] (G : SimpleGraph V)
    {target v b : V} (hr : G.Reachable v target)
    (hd : G.dist b target < G.dist v target) :
    targetRank G target v < targetRank G target b := by
  have hcard := dist_lt_card G hr
  simp only [targetRank]
  omega

@[simp] theorem targetRank_target [Fintype V] (G : SimpleGraph V) (target : V) :
    targetRank G target target = Fintype.card V := by
  simp [targetRank]

theorem eq_target_of_targetRank_eq_card [Fintype V]
    (G : SimpleGraph V) (target : V)
    (hreach : ∀ v, G.Reachable v target) {v : V}
    (hv : targetRank G target v = Fintype.card V) : v = target := by
  by_contra hne
  have hpos := (hreach v).pos_dist_of_ne hne
  have hcard := dist_lt_card G (hreach v)
  simp only [targetRank] at hv
  omega

theorem dist_add_one_eq_of_mem_support [Fintype V]
    (G : SimpleGraph V) (target : V)
    (hreach : ∀ v, G.Reachable v target) {v : V} (hv : v ≠ target)
    {t : ℕ} {b : V}
    (hb : b ∈ (shortestToTargetKernel G target hreach t v).support) :
    G.dist b target + 1 = G.dist v target := by
  have hmem := (mem_shortestToTargetKernel_support G target hreach hv t b).mp hb
  obtain ⟨hadj, hd⟩ := (mem_shorterNeighborFinset G target v b).mp hmem
  have htri := hadj.reachable.dist_triangle_left target
  have hone : G.dist v b = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  omega

theorem historyLaw_shortestToTarget_hitBy_card_eq_one [Fintype V]
    (G : SimpleGraph V) (target : V)
    (hreach : ∀ v, G.Reachable v target) (initial : PMF V)
    {T : ℕ} (hT : Fintype.card V ≤ T) :
    (historyLaw initial (shortestToTargetKernel G target hreach) T T).toOuterMeasure
      {ω | ∃ j ≤ Fintype.card V, ω (historyIndex T j) = target} = 1 := by
  apply historyLaw_ranked_hitBy_eq_one initial
    (shortestToTargetKernel G target hreach) G.Adj (fun v => v = target)
    (targetRank G target) (Fintype.card V) T hT
  · intro v
    exact Nat.sub_le _ _
  · intro t v hv
    subst v
    exact shortestToTargetKernel_target G target hreach t
  · intro t v hv b hb
    have hmem := (mem_shortestToTargetKernel_support G target hreach hv t b).mp hb
    obtain ⟨hadj, hd⟩ := (mem_shorterNeighborFinset G target v b).mp hmem
    exact ⟨hadj, targetRank_strictMono G (hreach v) hd⟩

/-- Каждая поддерживаемая полная история впервые достигает цели ровно через свою
начальную дистанцию кратчайшего пути, если горизонт покрывает эту дистанцию. -/
theorem first_target_at_initial_dist_of_historyLaw_support
    [Fintype V] (G : SimpleGraph V) (target : V)
    (hreach : ∀ v, G.Reachable v target) (initial : PMF V)
    {T : ℕ} (hT : ∀ v ∈ initial.support, G.dist v target ≤ T)
    (ω : History V T)
    (hω : ω ∈ (historyLaw initial
      (shortestToTargetKernel G target hreach) T T).support) :
    let D := G.dist (ω (historyIndex T 0)) target
    ω (historyIndex T D) = target ∧
      ∀ j < D, ω (historyIndex T j) ≠ target := by
  dsimp only
  obtain ⟨hstart, hsteps⟩ := start_and_steps_of_historyLaw_support
    initial (shortestToTargetKernel G target hreach) le_rfl ω hω
  have hDT : G.dist (ω (historyIndex T 0)) target ≤ T := hT _ hstart
  have hclock : ∀ j ≤ G.dist (ω (historyIndex T 0)) target,
      G.dist (ω (historyIndex T j)) target + j =
          G.dist (ω (historyIndex T 0)) target ∧
        (j < G.dist (ω (historyIndex T 0)) target →
          ω (historyIndex T j) ≠ target) := by
    intro j
    induction j with
    | zero =>
        intro _
        constructor
        · simp
        · intro hD htarget
          simp [htarget] at hD
    | succ j ih =>
        intro hjD
        have hjlt : j < G.dist (ω (historyIndex T 0)) target := by omega
        have hjT : j < T := by omega
        obtain ⟨hprev, hnone⟩ := ih (by omega)
        have hcur : ω (historyIndex T j) ≠ target := hnone hjlt
        have hnext := hsteps j hjT
        have hdist := dist_add_one_eq_of_mem_support G target hreach hcur hnext
        constructor
        · omega
        · intro _ htarget
          simp only [htarget, SimpleGraph.dist_self] at hdist
          omega
  have hDclock := (hclock _ le_rfl).1
  have hzero : G.dist
      (ω (historyIndex T (G.dist (ω (historyIndex T 0)) target))) target = 0 := by
    omega
  exact ⟨(hreach _).dist_eq_zero_iff.mp hzero,
    fun j hj => (hclock j (by omega)).2 hj⟩

/-- Событие точного первого попадания из чистого старта имеет внешнюю массу,
равную единице, при любом горизонте, покрывающем кратчайшую дистанцию этого старта. -/
theorem historyLaw_shortestToTarget_firstHit_dist_eq_one
    [Fintype V] (G : SimpleGraph V) (target : V)
    (hreach : ∀ v, G.Reachable v target) (s : V)
    {T : ℕ} (hT : G.dist s target ≤ T) :
    (historyLaw (PMF.pure s)
      (shortestToTargetKernel G target hreach) T T).toOuterMeasure
      {ω | ω (historyIndex T (G.dist s target)) = target ∧
        ∀ j < G.dist s target,
          ω (historyIndex T j) ≠ target} = 1 := by
  apply (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr
  intro ω hω
  obtain ⟨hstart, _⟩ := start_and_steps_of_historyLaw_support
    (PMF.pure s) (shortestToTargetKernel G target hreach) le_rfl ω hω
  rw [PMF.mem_support_pure_iff] at hstart
  have hT' : ∀ v ∈ (PMF.pure s).support, G.dist v target ≤ T := by
    intro v hv
    rw [PMF.mem_support_pure_iff] at hv
    subst v
    exact hT
  have hfirst := first_target_at_initial_dist_of_historyLaw_support
    G target hreach (PMF.pure s) hT' ω hω
  dsimp only at hfirst
  change ω (historyIndex T (G.dist s target)) = target ∧
    ∀ j < G.dist s target, ω (historyIndex T j) ≠ target
  simpa only [hstart] using hfirst

abbrev targetComponent (G : SimpleGraph V) (target : V) : G.ConnectedComponent :=
  G.connectedComponentMk target

def targetPoint (G : SimpleGraph V) (target : V) : targetComponent G target :=
  ⟨target, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩

theorem mem_targetComponent_iff (G : SimpleGraph V) (target v : V) :
    v ∈ targetComponent G target ↔ G.Reachable v target := by
  change G.connectedComponentMk v = G.connectedComponentMk target ↔ _
  exact SimpleGraph.ConnectedComponent.eq

theorem reachable_targetPoint (G : SimpleGraph V) (target : V)
    (v : targetComponent G target) :
    (targetComponent G target).toSimpleGraph.Reachable v (targetPoint G target) := by
  exact (targetComponent G target).reachable_toSimpleGraph v.property
    SimpleGraph.ConnectedComponent.connectedComponentMk_mem

open Classical in
noncomputable def partialShortestToTargetRows [Fintype V]
    (G : SimpleGraph V) (target : V) : ℕ → V → Option (PMF V) :=
  fun t v =>
    if hv : v ∈ targetComponent G target then
      some ((shortestToTargetKernel
        (targetComponent G target).toSimpleGraph (targetPoint G target)
        (reachable_targetPoint G target) t ⟨v, hv⟩).map Subtype.val)
    else none

private theorem walk_support_mem_targetComponent {G : SimpleGraph V}
    {target u v : V} (p : G.Walk u v) :
    u ∈ targetComponent G target →
      ∀ x ∈ p.support, x ∈ targetComponent G target := by
  induction p with
  | nil =>
      intro hu x hx
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      subst x
      exact hu
  | @cons u w v hadj p ih =>
      intro hu x hx
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hu
      · exact ih ((targetComponent G target).mem_supp_of_adj_mem_supp hu hadj) x hx

theorem dist_targetComponent_eq (G : SimpleGraph V) (target : V)
    (u v : targetComponent G target) :
    (targetComponent G target).toSimpleGraph.dist u v = G.dist u v := by
  apply Nat.le_antisymm
  · obtain ⟨p, hp⟩ := ((targetComponent G target).reachable_of_mem_supp
      u.property v.property).exists_walk_length_eq_dist
    let hw := walk_support_mem_targetComponent (target := target) p u.property
    calc
      (targetComponent G target).toSimpleGraph.dist u v ≤
          (p.induce (targetComponent G target).supp hw).length :=
        SimpleGraph.dist_le _
      _ = p.length := by
        rw [← SimpleGraph.Walk.length_map
          (SimpleGraph.Embedding.induce (targetComponent G target).supp).toHom
          (p.induce (targetComponent G target).supp hw),
          SimpleGraph.Walk.map_induce]
        rfl
      _ = G.dist u v := hp
  · obtain ⟨q, hq⟩ := (targetComponent G target).connected_toSimpleGraph
      |>.exists_walk_length_eq_dist u v
    calc
      G.dist u v ≤ (q.map (targetComponent G target).toSimpleGraph_hom).length :=
        SimpleGraph.dist_le _
      _ = q.length := SimpleGraph.Walk.length_map _ _
      _ = (targetComponent G target).toSimpleGraph.dist u v := hq

open Classical in
theorem partialShortestToTargetRows_eq_some [Fintype V]
    (G : SimpleGraph V) (target : V) {v : V}
    (hv : v ∈ targetComponent G target) (t : ℕ) :
    partialShortestToTargetRows G target t v =
      some ((shortestToTargetKernel (targetComponent G target).toSimpleGraph
        (targetPoint G target) (reachable_targetPoint G target)
        t ⟨v, hv⟩).map Subtype.val) := by
  simp only [partialShortestToTargetRows, dite_eq_left hv]

open Classical in
theorem partialShortestToTargetRows_eq_none [Fintype V]
    (G : SimpleGraph V) (target : V) {v : V}
    (hv : v ∉ targetComponent G target) (t : ℕ) :
    partialShortestToTargetRows G target t v = none := by
  simp only [partialShortestToTargetRows, dite_eq_right hv]

open Classical in
theorem partialShortestToTargetRows_target [Fintype V]
    (G : SimpleGraph V) (target : V) (t : ℕ) :
    partialShortestToTargetRows G target t target = some (PMF.pure target) := by
  rw [partialShortestToTargetRows_eq_some G target
    SimpleGraph.ConnectedComponent.connectedComponentMk_mem t]
  change some ((shortestToTargetKernel (targetComponent G target).toSimpleGraph
    (targetPoint G target) (reachable_targetPoint G target)
    t (targetPoint G target)).map Subtype.val) = some (PMF.pure target)
  rw [shortestToTargetKernel_target, PMF.pure_map]
  rfl

open Classical in
theorem rowReady_partialShortestToTargetRows_iff [Fintype V]
    (G : SimpleGraph V) (target : V) (t : ℕ) (v : V) :
    RowReady (partialShortestToTargetRows G target) G.Adj (fun v => v = target)
      (targetRank G target) t v ↔ v ∈ targetComponent G target := by
  constructor
  · rintro (rfl | ⟨p, hrows, _⟩)
    · exact SimpleGraph.ConnectedComponent.connectedComponentMk_mem
    · by_contra hv
      rw [partialShortestToTargetRows_eq_none G target hv t] at hrows
      simp at hrows
  · intro hv
    by_cases hvt : v = target
    · exact Or.inl hvt
    · refine Or.inr ⟨(shortestToTargetKernel
          (targetComponent G target).toSimpleGraph (targetPoint G target)
          (reachable_targetPoint G target) t ⟨v, hv⟩).map Subtype.val,
        partialShortestToTargetRows_eq_some G target hv t, ?_⟩
      intro b hb
      obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
      have hv' : (⟨v, hv⟩ : targetComponent G target) ≠ targetPoint G target := by
        intro h
        exact hvt (congrArg Subtype.val h)
      have hc' := (mem_shortestToTargetKernel_support
        (targetComponent G target).toSimpleGraph (targetPoint G target)
        (reachable_targetPoint G target) hv' t c).mp hc
      obtain ⟨hadj, hd⟩ := (mem_shorterNeighborFinset
        (targetComponent G target).toSimpleGraph (targetPoint G target)
        ⟨v, hv⟩ c).mp hc'
      refine ⟨SimpleGraph.induce_adj.mp hadj, ?_⟩
      apply targetRank_strictMono G ((mem_targetComponent_iff G target v).mp hv)
      rw [dist_targetComponent_eq, dist_targetComponent_eq] at hd
      change G.dist (c : V) target < G.dist v target at hd
      exact hd

open Classical in
theorem historyLaw_targetComponent_firstHit_dist_eq_one [Fintype V]
    (G : SimpleGraph V) (target : V) (s : targetComponent G target) {T : ℕ}
    (hT : G.dist s target ≤ T) :
    (historyLaw (PMF.pure s) (shortestToTargetKernel
      (targetComponent G target).toSimpleGraph (targetPoint G target)
      (reachable_targetPoint G target)) T T).toOuterMeasure
      {ω | ω (historyIndex T (G.dist s target)) = targetPoint G target ∧
        ∀ j < G.dist s target, ω (historyIndex T j) ≠ targetPoint G target} = 1 := by
  have hdist : (targetComponent G target).toSimpleGraph.dist s
      (targetPoint G target) = G.dist s target :=
    dist_targetComponent_eq G target s (targetPoint G target)
  rw [← hdist] at hT ⊢
  exact historyLaw_shortestToTarget_firstHit_dist_eq_one
    (targetComponent G target).toSimpleGraph (targetPoint G target)
    (reachable_targetPoint G target) s hT

/-- Вложить историю на компоненте цели, проецируя каждую точку. -/
def embedTargetComponentHistory (G : SimpleGraph V) (target : V) {T : ℕ}
    (ω : History (targetComponent G target) T) : History V T :=
  fun i => (ω i).val

open Classical in
/-- Один поддерживаемый переход компоненты — допустимый шаг объёмлющего исходного
классификатора. В цели это терминальная ветка чистой строки, а не ребро. -/
theorem stepOKAt_partialShortestToTargetRows_of_mem_shortestToTargetKernel_support
    [Fintype V] (G : SimpleGraph V) (target : V) {t : ℕ}
    (x y : targetComponent G target)
    (hy : y ∈ (shortestToTargetKernel
      (targetComponent G target).toSimpleGraph (targetPoint G target)
      (reachable_targetPoint G target) t x).support) :
    StepOKAt (partialShortestToTargetRows G target) G.Adj
      (fun v => v = target) (targetRank G target) t (x : V) (y : V) := by
  by_cases hx : x = targetPoint G target
  · subst x
    rw [shortestToTargetKernel_target, PMF.mem_support_pure_iff] at hy
    subst y
    exact Or.inl ⟨rfl, rfl, partialShortestToTargetRows_target G target t⟩
  · have hxval : (x : V) ≠ target := by
      intro h
      apply hx
      apply Subtype.ext
      exact h
    have hy' := (mem_shortestToTargetKernel_support
      (targetComponent G target).toSimpleGraph (targetPoint G target)
      (reachable_targetPoint G target) hx t y).mp hy
    obtain ⟨hadj, hd⟩ := (mem_shorterNeighborFinset
      (targetComponent G target).toSimpleGraph (targetPoint G target)
      x y).mp hy'
    refine Or.inr ⟨hxval, (shortestToTargetKernel
      (targetComponent G target).toSimpleGraph (targetPoint G target)
      (reachable_targetPoint G target) t x).map Subtype.val,
      partialShortestToTargetRows_eq_some G target x.property t, ?_,
      SimpleGraph.induce_adj.mp hadj, ?_⟩
    · exact (PMF.mem_support_map_iff _ _ _).mpr ⟨y, hy, rfl⟩
    · apply targetRank_strictMono G ((mem_targetComponent_iff G target (x : V)).mp x.property)
      rw [dist_targetComponent_eq, dist_targetComponent_eq] at hd
      exact hd

open Classical in
/-- Событие первого попадания в компоненту с массой один верно в каждой поддерживаемой истории. -/
private theorem firstHit_targetPoint_of_historyLaw_support
    [Fintype V] (G : SimpleGraph V) (target : V)
    (s : targetComponent G target) {T : ℕ} (hT : G.dist s target ≤ T)
    (ω : History (targetComponent G target) T)
    (hω : ω ∈ (historyLaw (PMF.pure s) (shortestToTargetKernel
      (targetComponent G target).toSimpleGraph (targetPoint G target)
      (reachable_targetPoint G target)) T T).support) :
    ω (historyIndex T (G.dist s target)) = targetPoint G target ∧
      ∀ j < G.dist s target, ω (historyIndex T j) ≠ targetPoint G target := by
  exact (PMF.toOuterMeasure_apply_eq_one_iff _ _).mp
    (historyLaw_targetComponent_firstHit_dist_eq_one G target s hT) hω

open Classical in
/-- Поддерживаемая история компоненты остаётся в своей цели после точного первого
попадания, включая каждую координату, полученную ограничением (clamping) произвольного запроса. -/
theorem targetPoint_at_historyIndex_of_historyLaw_support
    [Fintype V] (G : SimpleGraph V) (target : V)
    (s : targetComponent G target) {T : ℕ} (hT : G.dist s target ≤ T)
    (ω : History (targetComponent G target) T)
    (hω : ω ∈ (historyLaw (PMF.pure s) (shortestToTargetKernel
      (targetComponent G target).toSimpleGraph (targetPoint G target)
      (reachable_targetPoint G target)) T T).support)
    {k : ℕ} (hk : G.dist s target ≤ k) :
    ω (historyIndex T k) = targetPoint G target := by
  obtain ⟨_, hsteps⟩ := start_and_steps_of_historyLaw_support
    (PMF.pure s) (shortestToTargetKernel
      (targetComponent G target).toSimpleGraph (targetPoint G target)
      (reachable_targetPoint G target)) le_rfl ω hω
  have hbounded : ∀ n, G.dist s target ≤ n → n ≤ T →
      ω (historyIndex T n) = targetPoint G target := by
    intro n hDn
    induction n, hDn using Nat.le_induction with
    | base =>
        intro _
        exact (firstHit_targetPoint_of_historyLaw_support G target s hT ω hω).1
    | succ n hDn ih =>
        intro hnT
        have hnext := hsteps n (by omega)
        rw [ih (by omega), shortestToTargetKernel_target,
          PMF.mem_support_pure_iff] at hnext
        exact hnext
  have hindex : historyIndex T k = historyIndex T (min k T) := by
    apply Fin.ext
    simp only [historyIndex_val, Nat.min_assoc, Nat.min_self]
  rw [hindex]
  exact hbounded (min k T) ((Nat.le_min).mpr ⟨hk, hT⟩) (Nat.min_le_right _ _)

open Classical in
/-- Каждый исходный префикс спроецированной поддерживаемой истории допустим. За
записанным горизонтом оба ограниченных конца — одна и та же чистая терминальная цель. -/
theorem prefixOKAt_embedTargetComponentHistory_of_historyLaw_support
    [Fintype V] (G : SimpleGraph V) (target : V)
    (s : targetComponent G target) {T : ℕ} (hT : G.dist s target ≤ T)
    (ω : History (targetComponent G target) T)
    (hω : ω ∈ (historyLaw (PMF.pure s) (shortestToTargetKernel
      (targetComponent G target).toSimpleGraph (targetPoint G target)
      (reachable_targetPoint G target)) T T).support) (k : ℕ) :
    PrefixOKAt (partialShortestToTargetRows G target) G.Adj
      (fun v => v = target) (targetRank G target) T k
      (embedTargetComponentHistory G target ω) := by
  obtain ⟨_, hsteps⟩ := start_and_steps_of_historyLaw_support
    (PMF.pure s) (shortestToTargetKernel
      (targetComponent G target).toSimpleGraph (targetPoint G target)
      (reachable_targetPoint G target)) le_rfl ω hω
  intro j hj
  change StepOKAt (partialShortestToTargetRows G target) G.Adj
    (fun v => v = target) (targetRank G target) j
    (ω (historyIndex T j) : V) (ω (historyIndex T (j + 1)) : V)
  by_cases hjT : j < T
  · exact stepOKAt_partialShortestToTargetRows_of_mem_shortestToTargetKernel_support
      G target _ _ (hsteps j hjT)
  · have hDj : G.dist s target ≤ j := hT.trans (Nat.le_of_not_lt hjT)
    have hDnext : G.dist s target ≤ j + 1 := hDj.trans (Nat.le_succ j)
    have hcur := targetPoint_at_historyIndex_of_historyLaw_support
      G target s hT ω hω hDj
    have hnext := targetPoint_at_historyIndex_of_historyLaw_support
      G target s hT ω hω hDnext
    rw [hcur, hnext]
    exact Or.inl ⟨rfl, rfl, partialShortestToTargetRows_target G target j⟩

open Classical in
/-- До точного первого попадания объёмлющий исходный классификатор выполняется. -/
theorem classifyRouting_embedTargetComponentHistory_eq_hold_of_historyLaw_support
    [Fintype V] (G : SimpleGraph V) (target : V)
    (s : targetComponent G target) {T : ℕ} (hT : G.dist s target ≤ T)
    (ω : History (targetComponent G target) T)
    (hω : ω ∈ (historyLaw (PMF.pure s) (shortestToTargetKernel
      (targetComponent G target).toSimpleGraph (targetPoint G target)
      (reachable_targetPoint G target)) T T).support)
    {k : ℕ} (hk : k < G.dist s target) :
    classifyRouting (partialShortestToTargetRows G target) G.Adj
      (fun v => v = target) (targetRank G target) T k
      (embedTargetComponentHistory G target ω) = .Hold := by
  apply classifyRouting_eq_hold _ _ _ _ _ _ _ (by omega)
    (prefixOKAt_embedTargetComponentHistory_of_historyLaw_support
      G target s hT ω hω k)
  · exact (rowReady_partialShortestToTargetRows_iff G target k _).mpr
      (ω (historyIndex T k)).property
  · change (ω (historyIndex T k) : V) ≠ target
    intro hval
    have hcur : ω (historyIndex T k) = targetPoint G target := by
      apply Subtype.ext
      exact hval
    exact (firstHit_targetPoint_of_historyLaw_support G target s hT ω hω).2 k hk hcur

open Classical in
/-- В момент точного первого попадания или после него объёмлющий исходный
сообщает фактическую цель, включая все избыточные запросы по той же ограниченной истории. -/
theorem classifyRouting_embedTargetComponentHistory_eq_arrived_of_historyLaw_support
    [Fintype V] (G : SimpleGraph V) (target : V)
    (s : targetComponent G target) {T : ℕ} (hT : G.dist s target ≤ T)
    (ω : History (targetComponent G target) T)
    (hω : ω ∈ (historyLaw (PMF.pure s) (shortestToTargetKernel
      (targetComponent G target).toSimpleGraph (targetPoint G target)
      (reachable_targetPoint G target)) T T).support)
    {k : ℕ} (hk : G.dist s target ≤ k) :
    classifyRouting (partialShortestToTargetRows G target) G.Adj
      (fun v => v = target) (targetRank G target) T k
      (embedTargetComponentHistory G target ω) = .Arrived target := by
  have hcur := targetPoint_at_historyIndex_of_historyLaw_support
    G target s hT ω hω hk
  have hcurval : embedTargetComponentHistory G target ω (historyIndex T k) = target :=
    congrArg Subtype.val hcur
  have hclass := classifyRouting_eq_arrived _ _ _ _ _ _ _
    (prefixOKAt_embedTargetComponentHistory_of_historyLaw_support
      G target s hT ω hω k) hcurval
  rw [hcurval] at hclass
  exact hclass

end Hagi.Optimization.GraphDistanceRouting
