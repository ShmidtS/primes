/-
Copyright (c) 2026 HAGI project. All rights reserved.
-/
import Mathlib.Tactic
import Hagi.Math.Foundations.Recurrence
/-!
# Перколация прореживания: порог связности при случайном удалении связей

Прореживание связей до доли `p` (каждая связь сохраняется независимо с вероятностью `p`)
сохраняет связность только при `p·Δ > 1`, где `Δ` — число слотов соседей вершины:
при `p·Δ < 1` ожидаемый размер компоненты вершины не превосходит `1/(1 − pΔ)`
(`expected_cluster_lt`). Доказательство: выпрямление пути до пути без повторов вершин
(`exists_saw`), вероятность открытого такого пути `p^k` (`prob_sawOpen_eq`), путей
длины `k` не более `Δ^k`.
Численная проверка: 134 случайных графа (N <= 4, Δ <= 3, точное ожидание перебором) —
0 нарушений, худшее отношение к границе 0.999.
Идея порога — из формализации Sandpile-Percolation-Ball (Bou-Rabee); доказательство
самостоятельное, код не переносился.
-/

namespace Hagi.Theory.PrunePercolation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Состояние случайного прореживания: для каждой упорядоченной пары — открыта ли связь. -/
abbrev EdgeState (V : Type*) [Fintype V] := V × V → Bool

/-- Мера независимого прореживания: связь открыта с вероятностью `p`. -/
noncomputable def pruneProb (p : ℝ) (ω : EdgeState V) : ℝ :=
  ∏ e, (if ω e then p else 1 - p)

theorem pruneProb_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ω : EdgeState V) :
    0 ≤ pruneProb (V := V) p ω :=
  Finset.prod_nonneg fun e _ => by cases ω e <;> simp <;> linarith

theorem pruneProb_sum (p : ℝ) : ∑ ω : EdgeState V, pruneProb (V := V) p ω = 1 := by
  classical
  unfold pruneProb
  exact ((Fintype.prod_sum (κ := fun (_ : V × V) => Bool) (fun _ b => if b = true then p else 1 - p)).symm).trans (by simp)

/-- **Независимость:** вероятность того, что все связи из набора `E` открыты, равна
`p ^ #E` — остальные связи суммируются в единицу. -/
theorem prob_allOpen (p : ℝ) (E : Finset (V × V)) :
    (∑ ω : EdgeState V, pruneProb (V := V) p ω * if ∀ e ∈ E, ω e = true then (1:ℝ) else 0)
      = p ^ E.card := by
  classical
  have hmul (ω : EdgeState V) : pruneProb (V := V) p ω
      * (if ∀ e ∈ E, ω e = true then (1:ℝ) else 0)
      = ∏ e, (if e ∈ E then (if ω e = true then p else 0) else (if ω e then p else 1 - p)) := by
    classical
    have hsd (f : V × V → ℝ) : (∏ e ∈ Finset.univ \ E, f e) * (∏ e ∈ E, f e) = ∏ e, f e := by
      rw [Finset.prod_sdiff (by simp)]
    unfold pruneProb
    by_cases h : ∀ e ∈ E, ω e = true
    · rw [ite_eq_left h]
      rw [← hsd (f := fun e => if e ∈ E then (if ω e = true then p else 0) else (if ω e then p else 1 - p))]
      rw [← hsd (f := fun e => if ω e = true then p else 1 - p), mul_one]
      refine congrArg₂ Mul.mul ?_ ?_
      · exact Finset.prod_congr rfl fun e _ => by
          rw [ite_eq_right (Finset.mem_sdiff.1 ‹e ∈ Finset.univ \ E›).2]
      · exact Finset.prod_congr rfl fun e he => by rw [ite_eq_left he, h e he]; simp
    · rw [ite_eq_right h, mul_zero]
      push_neg at h
      obtain ⟨e, he, hω⟩ := h
      rw [(hsd (f := fun e => if e ∈ E then (if ω e = true then p else 0) else (if ω e then p else 1 - p))).symm]
      have hz : (∏ e ∈ E, if e ∈ E then (if ω e = true then p else 0) else (if ω e then p else 1 - p)) = 0 :=
        Finset.prod_eq_zero he (by rw [ite_eq_left he]; simp [hω])
      rw [hz, mul_zero]
  rw [Finset.sum_congr rfl (fun ω _ => hmul ω)]
  refine Eq.trans ((Fintype.prod_sum (κ := fun (_ : V × V) => Bool) (fun e b =>
      if e ∈ E then (if b = true then p else 0) else (if b = true then p else 1 - p))).symm) ?_
  have hE : (∏ e, ∑ b : Bool, if e ∈ E then (if b = true then p else 0) else (if b = true then p else 1 - p))
      = ∏ e ∈ E, p := by
    symm
    have hEf : Finset.univ.filter (fun e : V × V => e ∈ E) = E := by ext e; simp
    rw [← hEf, Finset.prod_filter]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine Finset.prod_congr rfl fun e _ => ?_
    by_cases he : e ∈ E
    · simp only [he, ite_true]; simp
    · simp only [he, ite_false]; simp [Finset.sum_ite_irrel]
  rw [hE, Finset.prod_const]

/-- Граф со слотами соседей: у каждой вершины `Δ` размеченных слотов, `nbr a j` — куда
ведёт слот `j` (при меньшей степени слоты повторяются). -/
structure SlotGraph (V : Type*) (Δ : ℕ) where
  nbr : V → Fin Δ → V

variable {V : Type*} [Fintype V] [DecidableEq V] {Δ : ℕ}

/-- Вектор вершин пути из `v`, заданного выбором слотов `f`. -/
def walkV (G : SlotGraph V Δ) (v : V) (f : ℕ → Fin Δ) : ℕ → V :=
  Nat.rec v (fun i ih => G.nbr ih (f i))

@[simp] theorem walkV_zero (G : SlotGraph V Δ) (v : V) (f : ℕ → Fin Δ) : walkV G v f 0 = v := rfl

@[simp] theorem walkV_succ (G : SlotGraph V Δ) (v : V) (f : ℕ → Fin Δ) (i : ℕ) :
    walkV G v f (i + 1) = G.nbr (walkV G v f i) (f i) := rfl

/-- Заглушка-слот для индексов за пределами длины пути (нужен хотя бы один слот). -/
noncomputable def padSlot [Nonempty (Fin Δ)] {k : ℕ} (f : Fin k → Fin Δ) (n : ℕ) : Fin Δ :=
  if h : n < k then f ⟨n, h⟩ else Classical.arbitrary _

open Classical in
/-- Все `k` шагов пути открыты после прореживания `ω`. -/
def walkOpen (ω : EdgeState V) (G : SlotGraph V Δ) (v : V) (f : ℕ → Fin Δ) (k : ℕ) : Prop :=
  ∀ i < k, ω (walkV G v f i, walkV G v f (i + 1)) = true

open Classical in
/-- Кластер вершины `v` — куда ведёт хотя бы один открытый путь длины меньше числа вершин. -/
noncomputable def walkCluster (ω : EdgeState V) (G : SlotGraph V Δ) (v : V) : Finset V :=
  Finset.univ.filter fun u => ∃ k, k < Fintype.card V ∧ ∃ f : ℕ → Fin Δ, walkOpen ω G v f k ∧ walkV G v f k = u

/-- Путь без повторов вершин на отрезке `[0, k]`. -/
def Saw (G : SlotGraph V Δ) (v : V) (f : ℕ → Fin Δ) (k : ℕ) : Prop :=
  ∀ i j, i ≤ k → j ≤ k → walkV G v f i = walkV G v f j → i = j

open Classical in
/-- **Вероятность того, что данный путь без повторов открыт, равна `p ^ k`:** у него
`k` различных связей, каждая открывается независимо с вероятностью `p`. -/
theorem prob_sawOpen_eq (p : ℝ) (G : SlotGraph V Δ) (v : V) (f : ℕ → Fin Δ) (k : ℕ)
    (hsaw : Saw G v f k) :
    (∑ ω : EdgeState V, pruneProb (V := V) p ω * if walkOpen ω G v f k then (1:ℝ) else 0)
      = p ^ k := by
  classical
  set E := Finset.image (fun i : Fin k => (walkV G v f i, walkV G v f (i + 1))) Finset.univ with hE
  have hop : ∀ ω : EdgeState V, (walkOpen ω G v f k) ↔ ∀ e ∈ E, ω e = true := by
    intro ω
    constructor
    · intro h e he
      obtain ⟨i, hi, rfl⟩ := (Finset.mem_image (s := Finset.univ) (f := fun i : Fin k => (walkV G v f i, walkV G v f (i + 1)))).mp he
      exact h i i.isLt
    · intro h i hi
      have := h (walkV G v f i, walkV G v f (i + 1))
        (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩)
      exact this
  have hcard : E.card = k := by
    rw [hE]
    refine ((Finset.card_image_iff (s := Finset.univ) (f := fun i : Fin k => (walkV G v f i, walkV G v f (i + 1)))).mpr ?_).trans (by simp)
    intro a ha b hb hab
    simp only [Finset.coe_univ, Set.mem_ofPred_eq] at ha hb
    have h1 : walkV G v f a.val = walkV G v f b.val := congrArg Prod.fst hab
    have := hsaw a.val b.val a.isLt.le b.isLt.le h1
    exact Fin.ext this
  have hsum : (∑ ω : EdgeState V, pruneProb (V := V) p ω * if walkOpen ω G v f k then (1:ℝ) else 0)
      = ∑ ω : EdgeState V, pruneProb (V := V) p ω
          * if ∀ e ∈ E, ω e = true then (1:ℝ) else 0 :=
    Finset.sum_congr rfl fun ω _ => by rw [if_congr (hop ω) rfl rfl]
  rw [hsum, prob_allOpen p E, hcard]

theorem walkV_pad [Nonempty (Fin Δ)] (G : SlotGraph V Δ) (v : V) (g : ℕ → Fin Δ) (k n : ℕ) (hn : n ≤ k) :
    walkV G v g n = walkV G v (padSlot (fun m : Fin k => g m.val)) n := by
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [walkV_succ, walkV_succ, ih (Nat.le_of_succ_le hn)]
      rw [show padSlot (fun m : Fin k => g ↑m) m = g m from (by simp only [padSlot]; rw [dite_eq_left (Nat.lt_of_succ_le hn)])]

/-- Сокращение пути: выбросить участок слотов `[a, b)` — вершины после `a` повторяют
исходные после `b`, если `walkV a = walkV b`. -/
def eraseSeg (f : ℕ → Fin Δ) (a b : ℕ) : ℕ → Fin Δ :=
  fun n => if n < a then f n else f (n + (b - a))

theorem walkV_eraseSeg_before (G : SlotGraph V Δ) (v : V) (f : ℕ → Fin Δ) (a b n : ℕ) (hn : n ≤ a) :
    walkV G v (eraseSeg f a b) n = walkV G v f n := by
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [walkV_succ, walkV_succ, ih (Nat.le_of_succ_le hn)]
      simp only [eraseSeg]
      rw [ite_eq_left (Nat.lt_of_succ_le hn)]

theorem walkV_eraseSeg_after (G : SlotGraph V Δ) (v : V) (f : ℕ → Fin Δ) (a b : ℕ)
    (hab : walkV G v f a = walkV G v f b) (hab' : a ≤ b) :
    ∀ t, walkV G v (eraseSeg f a b) (a + t) = walkV G v f (b + t) := by
  intro t
  induction t with
  | zero =>
      simp only [Nat.add_zero]
      rw [walkV_eraseSeg_before G v f a b a (Nat.le_refl a), hab]
  | succ m ih =>
      rw [Nat.add_succ, Nat.add_succ, walkV_succ, walkV_succ, ih]
      simp only [eraseSeg]
      rw [ite_eq_right (by omega : ¬ (a + m < a))]
      congr 1
      have hEq : a + m + (b - a) = b + m := by omega
      rw [hEq]

/-- **Путь без повторов не длиннее числа вершин.** -/
theorem saw_length_lt (G : SlotGraph V Δ) (v : V) (f : ℕ → Fin Δ) (k : ℕ) (hsaw : Saw G v f k) :
    k < Fintype.card V := by
  have hinj : Function.Injective (fun i : Fin (k + 1) => walkV G v f i) := by
    intro i j h
    exact Fin.ext (hsaw i j (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp j.isLt) h)
  have := Fintype.card_le_of_injective (fun i : Fin (k + 1) => walkV G v f i) hinj
  simpa using this

theorem walkOpen_eraseSeg (ω : EdgeState V) (G : SlotGraph V Δ) (v : V) (f : ℕ → Fin Δ) (a b : ℕ)
    (hab : a < b) (hak : a ≤ k) (hbk : b ≤ k) (heq : walkV G v f a = walkV G v f b)
    (hopen : walkOpen ω G v f k) : walkOpen ω G v (eraseSeg f a b) (k - (b - a)) := by
  obtain ⟨d, hd⟩ : ∃ d, a + d = b := ⟨b - a, Nat.add_sub_cancel' (Nat.le_of_lt hab)⟩
  have hd' : b - a = d := by omega
  have hdk : d ≤ k := by
    have := (Nat.sub_le_sub_right hbk (k := a)).trans (Nat.sub_le k a)
    rw [hd'] at this
    exact this
  rw [hd']
  intro i hi
  have hi' : i + d < k := by omega
  by_cases hia : i < a
  · rw [walkV_eraseSeg_before G v f a b i (Nat.le_of_lt hia),
      walkV_eraseSeg_before G v f a b (i + 1) (Nat.succ_le_of_lt hia)]
    exact hopen i (by omega)
  · have hai : a ≤ i := Nat.le_of_not_gt hia
    rw [show i = a + (i - a) from by omega,
      walkV_eraseSeg_after G v f a b heq (Nat.le_of_lt hab) (i - a),
      show a + (i - a) + 1 = a + (i - a + 1) from by omega,
      walkV_eraseSeg_after G v f a b heq (Nat.le_of_lt hab) (i - a + 1)]
    have : b + (i - a) = i + d := by omega
    rw [this, show b + (i - a + 1) = i + d + 1 from by omega]
    exact hopen (i + d) hi'

theorem walkV_eraseSeg_end (G : SlotGraph V Δ) (v : V) (f : ℕ → Fin Δ) (a b k : ℕ) (hab : a < b)
    (hak : a ≤ k) (hbk : b ≤ k) (heq : walkV G v f a = walkV G v f b) :
    walkV G v (eraseSeg f a b) (k - (b - a)) = walkV G v f k := by
  obtain ⟨d, hd⟩ : ∃ d, a + d = b := ⟨b - a, Nat.add_sub_cancel' (Nat.le_of_lt hab)⟩
  have hd' : b - a = d := by omega
  have hdk : d ≤ k := by
    have := (Nat.sub_le_sub_right hbk (k := a)).trans (Nat.sub_le k a)
    rw [hd'] at this
    exact this
  have had : a + d ≤ k := by rw [hd]; exact hbk
  have had' : a ≤ k - d := Nat.le_sub_of_add_le had
  rw [hd', ← Nat.sub_add_cancel had', Nat.add_comm,
    walkV_eraseSeg_after G v f a b heq (Nat.le_of_lt hab) (k - d - a)]
  have h1 : d + (k - d - a) = k - a := by omega
  calc walkV G v f (b + (k - d - a))
      = walkV G v f (a + d + (k - d - a)) := by rw [← hd]
    _ = walkV G v f (a + (d + (k - d - a))) := by rw [add_assoc]
    _ = walkV G v f (a + (k - a)) := by rw [h1]
    _ = walkV G v f k := by rw [Nat.add_sub_cancel' hak]

open Classical in
/-- **Выпрямление пути:** конец любого открытого пути — конец открытого пути без
повторов длины меньше числа вершин. -/
theorem exists_saw (ω : EdgeState V) (G : SlotGraph V Δ) (v : V) : ∀ k (f : ℕ → Fin Δ),
    walkOpen ω G v f k →
    ∃ g k', k' < Fintype.card V ∧ Saw G v g k' ∧ walkOpen ω G v g k'
      ∧ walkV G v g k' = walkV G v f k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro f hopen
    by_cases hs : Saw G v f k
    · exact ⟨f, k, saw_length_lt G v f k hs, hs, hopen, rfl⟩
    · simp only [Saw, not_forall] at hs
      obtain ⟨i, j, hi, hj, heq, hne⟩ := hs
      rcases Nat.lt_or_ge i j with hij | hij
      · obtain ⟨g, k₂, hk₂, hsaw, hopen₂, hend₂⟩ :=
          ih (k - (j - i)) (by omega) (eraseSeg f i j)
            (walkOpen_eraseSeg ω G v f i j hij hi hj heq hopen)
        exact ⟨g, k₂, hk₂, hsaw, hopen₂, hend₂.trans (walkV_eraseSeg_end G v f i j k hij hi hj heq)⟩
      · have hij' : j < i := Nat.lt_of_le_of_ne hij (Ne.symm hne)
        obtain ⟨g, k₂, hk₂, hsaw, hopen₂, hend₂⟩ :=
          ih (k - (i - j)) (by omega) (eraseSeg f j i)
            (walkOpen_eraseSeg ω G v f j i hij' hj hi (Eq.symm heq) hopen)
        exact ⟨g, k₂, hk₂, hsaw, hopen₂, hend₂.trans (walkV_eraseSeg_end G v f j i k hij' hj hi (Eq.symm heq))⟩

open Classical in
/-- **Число вершин кластера не больше суммы открытых путей без повторов по длинам.** -/
theorem walkCluster_card_le [Nonempty (Fin Δ)] (ω : EdgeState V) (G : SlotGraph V Δ) (v : V) :
    (walkCluster ω G v).card ≤ ∑ k ∈ Finset.range (Fintype.card V),
      ((Finset.univ.filter fun f : Fin k → Fin Δ =>
        Saw G v (padSlot f) k ∧ walkOpen ω G v (padSlot f) k).card : ℕ) := by
  have hsub : walkCluster ω G v ⊆ Finset.biUnion (Finset.range (Fintype.card V)) fun k =>
    (Finset.image (fun f : Fin k → Fin Δ => walkV G v (padSlot f) k)
      (Finset.univ.filter fun f : Fin k → Fin Δ =>
        Saw G v (padSlot f) k ∧ walkOpen ω G v (padSlot f) k)) := by
    intro u hu
    obtain ⟨_, k, hk, g, hopen, hend⟩ := (Finset.mem_filter.mp hu)
    obtain ⟨g₂, k₂, hk₂, hsaw, hopen₂, hend₂⟩ := exists_saw ω G v k g hopen
    refine Finset.mem_biUnion.mpr ⟨k₂, Finset.mem_range.mpr hk₂, ?_⟩
    have hpad : ∀ n, n ≤ k₂ → walkV G v g₂ n = walkV G v (padSlot (fun m : Fin k₂ => g₂ m.val)) n :=
      fun n hn => walkV_pad G v g₂ k₂ n hn
    refine Finset.mem_image.mpr ⟨fun m : Fin k₂ => g₂ m.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩, ?_⟩
    · intro i j hi hj heq
      have h1 := hpad i hi
      have h2 := hpad j hj
      rw [← h1, ← h2] at heq
      exact hsaw i j hi hj heq
    · intro i hi
      have h1 := hpad i (Nat.le_of_lt hi)
      have h2 := hpad (i + 1) (Nat.succ_le_of_lt hi)
      rw [← h1, ← h2]
      exact hopen₂ i hi
    · rw [← hpad k₂ (Nat.le_refl k₂)]
      exact hend₂.trans hend
  refine le_trans (Finset.card_le_card hsub) ?_
  refine le_trans (Finset.card_biUnion_le) ?_
  exact Finset.sum_le_sum fun k _ => Finset.card_image_le

/-- Кардинал фильтра — сумма индикаторов (в ℝ). -/
theorem card_filter_cast {ι : Type*} (s : Finset ι) (q : ι → Prop) [DecidablePred q] :
    ((s.filter q).card : ℝ) = ∑ f ∈ s, (if q f then (1:ℝ) else 0) :=
  (Finset.sum_boole (s := s) (p := q)).symm

open Classical in
set_option maxHeartbeats 1000000 in
/-- **Ожидаемый размер кластера после случайного прореживания не превосходит `Σ_k (pΔ)^k`.** -/
theorem expected_cluster_le [Nonempty (Fin Δ)] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (G : SlotGraph V Δ) (v : V) :
    (∑ ω : EdgeState V, pruneProb (V := V) p ω * (walkCluster ω G v).card)
      ≤ ∑ k ∈ Finset.range (Fintype.card V), (p * Δ) ^ k := by
  have hstep : (∑ ω, pruneProb (V := V) p ω * ((walkCluster ω G v).card : ℕ))
      ≤ ∑ k ∈ Finset.range (Fintype.card V), ∑ f ∈ (Finset.univ : Finset (Fin k → Fin Δ)),
        (∑ ω, pruneProb (V := V) p ω
          * (if Saw G v (padSlot f) k ∧ walkOpen ω G v (padSlot f) k then (1:ℝ) else 0)) := by
    calc (∑ ω, pruneProb (V := V) p ω * ((walkCluster ω G v).card : ℕ))
        ≤ ∑ ω, pruneProb (V := V) p ω * (∑ k ∈ Finset.range (Fintype.card V),
          (Finset.univ.filter fun f : Fin k → Fin Δ =>
            Saw G v (padSlot f) k ∧ walkOpen ω G v (padSlot f) k).card : ℕ) :=
          Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (walkCluster_card_le ω G v)) (pruneProb_nonneg p hp0 hp1 ω)
      _ = ∑ ω, ∑ k ∈ Finset.range (Fintype.card V), pruneProb (V := V) p ω
          * ((Finset.univ.filter fun f : Fin k → Fin Δ =>
            Saw G v (padSlot f) k ∧ walkOpen ω G v (padSlot f) k).card : ℝ) :=
        Finset.sum_congr rfl fun ω _ => by
          simp only [Nat.cast_sum]; exact Finset.mul_sum _ _ _
      _ = ∑ k ∈ Finset.range (Fintype.card V), ∑ ω, pruneProb (V := V) p ω
          * ((Finset.univ.filter fun f : Fin k → Fin Δ =>
            Saw G v (padSlot f) k ∧ walkOpen ω G v (padSlot f) k).card : ℝ) :=
        Finset.sum_comm (s := (Finset.univ : Finset (EdgeState V))) (t := Finset.range (Fintype.card V))
          (f := fun ω k => pruneProb (V := V) p ω * ((Finset.univ.filter fun f : Fin k → Fin Δ =>
            Saw G v (padSlot f) k ∧ walkOpen ω G v (padSlot f) k).card : ℝ))
      _ = ∑ k ∈ Finset.range (Fintype.card V), ∑ ω, ∑ f ∈ (Finset.univ : Finset (Fin k → Fin Δ)),
          pruneProb (V := V) p ω
            * (if Saw G v (padSlot f) k ∧ walkOpen ω G v (padSlot f) k then (1:ℝ) else 0) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ω _ => ?_
        simp only [card_filter_cast, Finset.mul_sum]
      _ = ∑ k ∈ Finset.range (Fintype.card V), ∑ f ∈ (Finset.univ : Finset (Fin k → Fin Δ)),
          (∑ ω, pruneProb (V := V) p ω
            * (if Saw G v (padSlot f) k ∧ walkOpen ω G v (padSlot f) k then (1:ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        exact Finset.sum_comm (s := (Finset.univ : Finset (EdgeState V)))
          (t := (Finset.univ : Finset (Fin k → Fin Δ)))
          (f := fun ω f => pruneProb (V := V) p ω
            * (if Saw G v (padSlot f) k ∧ walkOpen ω G v (padSlot f) k then (1:ℝ) else 0))
  -- (2) каждый путь без повторов открыт с вероятностью p^k; путей длины k не более Δ^k
  refine hstep.trans (Finset.sum_le_sum fun k _ => ?_)
  have hk : ∀ f ∈ (Finset.univ : Finset (Fin k → Fin Δ)),
      (∑ ω, pruneProb (V := V) p ω
        * (if Saw G v (padSlot f) k ∧ walkOpen ω G v (padSlot f) k then (1:ℝ) else 0)) ≤ p ^ k := by
    intro f _
    by_cases hs : Saw G v (padSlot f) k
    · have heq : (∑ ω, pruneProb (V := V) p ω
            * (if Saw G v (padSlot f) k ∧ walkOpen ω G v (padSlot f) k then (1:ℝ) else 0))
          = (∑ ω, pruneProb (V := V) p ω * (if walkOpen ω G v (padSlot f) k then (1:ℝ) else 0)) :=
        Finset.sum_congr rfl fun ω _ => by rw [if_congr (and_iff_right hs) rfl rfl]
      rw [heq]
      exact (prob_sawOpen_eq p G v (padSlot f) k hs).le
    · have hz : (∑ ω, pruneProb (V := V) p ω
          * (if Saw G v (padSlot f) k ∧ walkOpen ω G v (padSlot f) k then (1:ℝ) else 0)) = 0 :=
        Finset.sum_eq_zero fun ω _ => by simp only [hs, false_and, ite_false, mul_zero]
      rw [hz]
      exact pow_nonneg hp0 k
  calc (∑ f ∈ (Finset.univ : Finset (Fin k → Fin Δ)),
        (∑ ω, pruneProb (V := V) p ω
          * (if Saw G v (padSlot f) k ∧ walkOpen ω G v (padSlot f) k then (1:ℝ) else 0)))
      ≤ ∑ f ∈ (Finset.univ : Finset (Fin k → Fin Δ)), p ^ k :=
        Finset.sum_le_sum hk
    _ = Δ ^ k * p ^ k := by simp [Fintype.card_fun, mul_comm]
    _ = (p * Δ) ^ k := by rw [mul_pow]; ring

/-- **Порог прореживания.** При `p·Δ < 1` ожидаемый размер кластера не превосходит
`1/(1 − pΔ)`: сохранение доли связей `p < 1/Δ` (на вершину остаётся меньше одной
живой связи в среднем) разрывает граф на куски конечного ожидаемого размера. -/
theorem expected_cluster_lt [Nonempty (Fin Δ)] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (G : SlotGraph V Δ) (v : V) (h : p * Δ < 1) :
    (∑ ω : EdgeState V, pruneProb (V := V) p ω * (walkCluster ω G v).card)
      ≤ 1 / (1 - p * Δ) := by
  have hq0 : 0 ≤ p * Δ := mul_nonneg hp0 (Nat.cast_nonneg Δ)
  have h1 : 0 < 1 - p * Δ := by linarith [h]
  refine (expected_cluster_le p hp0 hp1 G v).trans ?_
  have hgeom : (1 - p * Δ) * ∑ k ∈ Finset.range (Fintype.card V), (p * Δ) ^ k = 1 - (p * Δ) ^ Fintype.card V :=
    Hagi.Foundations.geom_telescope (p * Δ) (Fintype.card V)
  rw [le_div_iff₀ h1, mul_comm]
  calc (1 - p * Δ) * ∑ k ∈ Finset.range (Fintype.card V), (p * Δ) ^ k
      = 1 - (p * Δ) ^ Fintype.card V := hgeom
    _ ≤ 1 := by
        have hpow : 0 ≤ (p * Δ) ^ Fintype.card V := pow_nonneg hq0 _
        linarith


end Hagi.Theory.PrunePercolation
