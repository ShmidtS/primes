/-
Copyright (c) 2026 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/
import Hagi.Probability.MarkovPathSupport

/-!
# Ограниченное терминальное попадание для направленных ядер ранжированной остановки

Этот изолированный кандидат адаптирует каноническую индукцию по носителю `map`/`bind`
из `Hagi.Probability.MarkovPathSupport` в обратном направлении.  Обычное
направленное отношение, строгий рост ранга на каждой нетерминальной строке носителя
и явные чистые терминальные остановки влекут терминальность в координате бюджета ранга
каждой полной истории из носителя.  Посылка нулевого начального ранга не нужна.
-/

set_option relaxedAutoImplicit false

namespace Hagi.Probability.RankedStopRouting

open Hagi.Probability

universe u

variable {α : Type u}

/-- Носитель полного закона даёт состояние в носителе начального распределения и каждый
фактический переход вдоль записанного префикса. -/
theorem start_and_steps_of_historyLaw_support
    (initial : PMF α) (K : ℕ → α → PMF α)
    {T k : ℕ} (hk : k ≤ T) (ω : History α T)
    (hω : ω ∈ (historyLaw initial K T k).support) :
    ω (historyIndex T 0) ∈ initial.support ∧
      ∀ j < k,
        ω (historyIndex T (j + 1)) ∈
          (K j (ω (historyIndex T j))).support := by
  induction k generalizing ω with
  | zero =>
      change ω ∈ (historyInitial initial T).support at hω
      rw [historyInitial] at hω
      obtain ⟨a, ha, hωa⟩ := (PMF.mem_support_map_iff _ _ _).mp hω
      constructor
      · have h0 := congrFun hωa (historyIndex T 0)
        rw [← h0]
        exact ha
      · intro j hj
        omega
  | succ k ih =>
      have hkT : k < T := by omega
      change ω ∈
        ((historyLaw initial K T k).bind (historyKernel K T k)).support at hω
      obtain ⟨π, hπ, hkernel⟩ := (PMF.mem_support_bind_iff _ _ _).mp hω
      rw [historyKernel, ite_eq_left hkT] at hkernel
      obtain ⟨b, hb, hupdate⟩ := (PMF.mem_support_map_iff _ _ _).mp hkernel
      obtain ⟨hstart, hsteps⟩ := ih (by omega) π hπ
      constructor
      · rw [← hupdate,
          Function.update_of_ne (historyIndex_ne_succ (Nat.zero_le k) hkT)]
        exact hstart
      · intro j hj
        by_cases hjk : j < k
        · rw [← hupdate,
            Function.update_of_ne
              (historyIndex_ne_succ (by omega : j + 1 ≤ k) hkT),
            Function.update_of_ne (historyIndex_ne_succ hjk.le hkT)]
          exact hsteps j hjk
        · have hjk' : j = k := by omega
          subst j
          rw [← hupdate, Function.update_self,
            Function.update_of_ne (historyIndex_ne_succ le_rfl hkT)]
          exact hb

/-- Нормализация и строгий рост ранга на носителе исключают нетерминальное
состояние максимального ранга. -/
theorem nonterminal_rank_lt
    (K : ℕ → α → PMF α) (R : α → α → Prop)
    (terminal : α → Prop) (rank : α → ℕ) (B : ℕ)
    (hbound : ∀ a, rank a ≤ B)
    (hstep : ∀ t a, ¬ terminal a →
      ∀ b ∈ (K t a).support, R a b ∧ rank a < rank b)
    {a : α} (ha : ¬ terminal a) : rank a < B := by
  obtain ⟨b, hb⟩ := (K 0 a).support_nonempty
  have hrank := (hstep 0 a ha b hb).2
  have hb' := hbound b
  omega

/-- Каждый полный носитель истории терминален в своей координате бюджета ранга.
База индукции использует только `0 ≤ rank`, без посылки нулевого начального
ранга. -/
theorem terminal_at_rankBudget_of_historyLaw_support
    (initial : PMF α) (K : ℕ → α → PMF α)
    (R : α → α → Prop) (terminal : α → Prop) (rank : α → ℕ)
    (B T : ℕ) (hBT : B ≤ T)
    (hbound : ∀ a, rank a ≤ B)
    (hstop : ∀ t a, terminal a → K t a = PMF.pure a)
    (hstep : ∀ t a, ¬ terminal a →
      ∀ b ∈ (K t a).support, R a b ∧ rank a < rank b)
    (ω : History α T) (hω : ω ∈ (historyLaw initial K T T).support) :
    terminal (ω (historyIndex T B)) := by
  obtain ⟨_, hsteps⟩ := start_and_steps_of_historyLaw_support
    initial K le_rfl ω hω
  have hprogress : ∀ j < T, terminal (ω (historyIndex T j)) →
      terminal (ω (historyIndex T (j + 1))) := by
    intro j hj ht
    have hnext := hsteps j hj
    rw [hstop j _ ht, PMF.mem_support_pure_iff] at hnext
    rw [hnext]
    exact ht
  have hinvariant : ∀ j ≤ B,
      terminal (ω (historyIndex T j)) ∨ j ≤ rank (ω (historyIndex T j)) := by
    intro j
    induction j with
    | zero =>
        intro _
        exact Or.inr (Nat.zero_le _)
    | succ j ih =>
        intro hjB
        have hjT : j < T := by omega
        by_cases ht : terminal (ω (historyIndex T j))
        · exact Or.inl (hprogress j hjT ht)
        · have hnext := hsteps j hjT
          have hrank := (hstep j _ ht _ hnext).2
          rcases ih (by omega) with ht' | hr
          · exact (ht ht').elim
          · exact Or.inr (by omega)
  by_cases ht : terminal (ω (historyIndex T B))
  · exact ht
  · have hlt := nonterminal_rank_lt K R terminal rank B hbound hstep ht
    rcases hinvariant B le_rfl with ht' | hge
    · exact ht'
    · omega

/-- Экзистенциальная форма ограниченного попадания терминальности в координате бюджета. -/
theorem exists_terminal_le_of_historyLaw_support
    (initial : PMF α) (K : ℕ → α → PMF α)
    (R : α → α → Prop) (terminal : α → Prop) (rank : α → ℕ)
    (B T : ℕ) (hBT : B ≤ T)
    (hbound : ∀ a, rank a ≤ B)
    (hstop : ∀ t a, terminal a → K t a = PMF.pure a)
    (hstep : ∀ t a, ¬ terminal a →
      ∀ b ∈ (K t a).support, R a b ∧ rank a < rank b)
    (ω : History α T) (hω : ω ∈ (historyLaw initial K T T).support) :
    ∃ j ≤ B, terminal (ω (historyIndex T j)) :=
  ⟨B, le_rfl, terminal_at_rankBudget_of_historyLaw_support
    initial K R terminal rank B T hBT hbound hstop hstep ω hω⟩

/-- Больший записанный бюджет тоже терминален: ослабим ту же оценку ранга до
его более поздней координаты и применим теорему о бюджете ещё раз. -/
theorem terminal_at_later_budget_of_historyLaw_support
    (initial : PMF α) (K : ℕ → α → PMF α)
    (R : α → α → Prop) (terminal : α → Prop) (rank : α → ℕ)
    (L H T : ℕ) (hLH : L ≤ H) (hHT : H ≤ T)
    (hbound : ∀ a, rank a ≤ L)
    (hstop : ∀ t a, terminal a → K t a = PMF.pure a)
    (hstep : ∀ t a, ¬ terminal a →
      ∀ b ∈ (K t a).support, R a b ∧ rank a < rank b)
    (ω : History α T) (hω : ω ∈ (historyLaw initial K T T).support) :
    terminal (ω (historyIndex T H)) :=
  terminal_at_rankBudget_of_historyLaw_support initial K R terminal rank H T hHT
    (fun a => (hbound a).trans hLH) hstop hstep ω hω

/-- Точное событие ограниченного попадания имеет внешнюю меру один по включению носителей. -/
theorem historyLaw_ranked_hitBy_eq_one
    (initial : PMF α) (K : ℕ → α → PMF α)
    (R : α → α → Prop) (terminal : α → Prop) (rank : α → ℕ)
    (L T : ℕ) (hLT : L ≤ T)
    (hbound : ∀ a, rank a ≤ L)
    (hstop : ∀ t a, terminal a → K t a = PMF.pure a)
    (hstep : ∀ t a, ¬ terminal a →
      ∀ b ∈ (K t a).support, R a b ∧ rank a < rank b) :
    (historyLaw initial K T T).toOuterMeasure
      {ω | ∃ j ≤ L, terminal (ω (historyIndex T j))} = 1 := by
  apply (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr
  intro ω hω
  exact exists_terminal_le_of_historyLaw_support
    initial K R terminal rank L T hLT hbound hstop hstep ω hω

/-- Принимаемые исходы классификатора по сырым строкам. -/
inductive RoutingOutcome (α : Type u) where
  | Arrived (endpoint : α)
  | Hold
  | Unknown

/-- Сырой терминальный шаг явно чист; сырой нетерминальный шаг обязан происходить
из фактической строки и удовлетворять направленности и строгому росту ранга. -/
def StepOKAt (rows : ℕ → α → Option (PMF α)) (R : α → α → Prop)
    (terminal : α → Prop) (rank : α → ℕ) (t : ℕ) (a b : α) : Prop :=
  (terminal a ∧ b = a ∧ rows t a = some (PMF.pure a)) ∨
    (¬ terminal a ∧ ∃ p, rows t a = some p ∧ b ∈ p.support ∧
      R a b ∧ rank a < rank b)

/-- Корректность записанного сырого префикса вплоть до координаты `k`. -/
def PrefixOKAt (rows : ℕ → α → Option (PMF α)) (R : α → α → Prop)
    (terminal : α → Prop) (rank : α → ℕ) (T k : ℕ) (ω : History α T) : Prop :=
  ∀ j < k, StepOKAt rows R terminal rank j
    (ω (historyIndex T j)) (ω (historyIndex T (j + 1)))

/-- Текущий терминал не нуждается в исходящей строке.  Нетерминальная строка готова, только
если она присутствует и все её наследники из носителя удовлетворяют направленному гейту ранга. -/
def RowReady (rows : ℕ → α → Option (PMF α)) (R : α → α → Prop)
    (terminal : α → Prop) (rank : α → ℕ) (t : ℕ) (a : α) : Prop :=
  terminal a ∨ ∃ p, rows t a = some p ∧
    ∀ b ∈ p.support, R a b ∧ rank a < rank b

/-- Честный статус роутинга: корректный текущий терминал имеет приоритет над бюджетом;
корректное продолжение возможно только до бюджета с готовой текущей строкой. -/
noncomputable def classifyRouting (rows : ℕ → α → Option (PMF α))
    (R : α → α → Prop) (terminal : α → Prop) (rank : α → ℕ)
    (T k : ℕ) (ω : History α T) : RoutingOutcome α := by
  classical
  exact if terminal (ω (historyIndex T k)) ∧ PrefixOKAt rows R terminal rank T k ω then
    .Arrived (ω (historyIndex T k))
  else if k < T ∧ PrefixOKAt rows R terminal rank T k ω ∧
      RowReady rows R terminal rank k (ω (historyIndex T k)) then
    .Hold
  else
    .Unknown

/-- Корректный текущий терминал сообщает свой фактический конец. -/
theorem classifyRouting_eq_arrived
    (rows : ℕ → α → Option (PMF α)) (R : α → α → Prop)
    (terminal : α → Prop) (rank : α → ℕ) (T k : ℕ) (ω : History α T)
    (hprefix : PrefixOKAt rows R terminal rank T k ω)
    (ht : terminal (ω (historyIndex T k))) :
    classifyRouting rows R terminal rank T k ω =
      .Arrived (ω (historyIndex T k)) := by
  simp [classifyRouting, hprefix, ht]

/-- Корректный нетерминал с бюджетом и готовой строкой удерживается. -/
theorem classifyRouting_eq_hold
    (rows : ℕ → α → Option (PMF α)) (R : α → α → Prop)
    (terminal : α → Prop) (rank : α → ℕ) (T k : ℕ) (ω : History α T)
    (hk : k < T) (hprefix : PrefixOKAt rows R terminal rank T k ω)
    (hready : RowReady rows R terminal rank k (ω (historyIndex T k)))
    (ht : ¬ terminal (ω (historyIndex T k))) :
    classifyRouting rows R terminal rank T k ω = .Hold := by
  simp [classifyRouting, hk, hprefix, hready, ht]

/-- Исчерпанный бюджет никогда не удерживает нетерминал, даже если его строка готова. -/
theorem classifyRouting_eq_unknown_of_budget
    (rows : ℕ → α → Option (PMF α)) (R : α → α → Prop)
    (terminal : α → Prop) (rank : α → ℕ) (T k : ℕ) (ω : History α T)
    (hk : ¬ k < T) (ht : ¬ terminal (ω (historyIndex T k))) :
    classifyRouting rows R terminal rank T k ω = .Unknown := by
  simp [classifyRouting, hk, ht]

/-- Некорректный вход не чинится ни в положительный исход, ни в случайный
терминальный приход. -/
theorem classifyRouting_eq_unknown_of_not_prefixOK
    (rows : ℕ → α → Option (PMF α)) (R : α → α → Prop)
    (terminal : α → Prop) (rank : α → ℕ) (T k : ℕ) (ω : History α T)
    (hprefix : ¬ PrefixOKAt rows R terminal rank T k ω) :
    classifyRouting rows R terminal rank T k ω = .Unknown := by
  simp [classifyRouting, hprefix]

/-- Нетерминал с отсутствующей/некорректной текущей строкой не может продолжаться. -/
theorem classifyRouting_eq_unknown_of_not_rowReady
    (rows : ℕ → α → Option (PMF α)) (R : α → α → Prop)
    (terminal : α → Prop) (rank : α → ℕ) (T k : ℕ) (ω : History α T)
    (ht : ¬ terminal (ω (historyIndex T k)))
    (hready : ¬ RowReady rows R terminal rank k (ω (historyIndex T k))) :
    classifyRouting rows R terminal rank T k ω = .Unknown := by
  simp [classifyRouting, hready, ht]

/-- Каждый префикс полного носителя истории корректен для принятых
нормализованных строк. -/
theorem prefixOKAt_some_of_historyLaw_support
    (initial : PMF α) (K : ℕ → α → PMF α)
    (R : α → α → Prop) (terminal : α → Prop) (rank : α → ℕ)
    {T k : ℕ} (hk : k ≤ T)
    (hstop : ∀ t a, terminal a → K t a = PMF.pure a)
    (hstep : ∀ t a, ¬ terminal a →
      ∀ b ∈ (K t a).support, R a b ∧ rank a < rank b)
    (ω : History α T) (hω : ω ∈ (historyLaw initial K T T).support) :
    PrefixOKAt (fun t a => some (K t a)) R terminal rank T k ω := by
  obtain ⟨_, hsteps⟩ := start_and_steps_of_historyLaw_support
    initial K le_rfl ω hω
  intro j hj
  have hnext := hsteps j (by omega)
  by_cases ht : terminal (ω (historyIndex T j))
  · rw [hstop j _ ht, PMF.mem_support_pure_iff] at hnext
    exact Or.inl ⟨ht, hnext, congrArg some (hstop j _ ht)⟩
  · obtain ⟨hR, hrank⟩ := hstep j _ ht _ hnext
    exact Or.inr ⟨ht, K j (ω (historyIndex T j)), rfl, hnext, hR, hrank⟩

/-- Каждая текущая нормализованная строка готова; терминальные строки ветвятся, не
требуя исходящего ребра. -/
theorem rowReady_some
    (K : ℕ → α → PMF α) (R : α → α → Prop)
    (terminal : α → Prop) (rank : α → ℕ)
    (hstep : ∀ t a, ¬ terminal a →
      ∀ b ∈ (K t a).support, R a b ∧ rank a < rank b)
    (t : ℕ) (a : α) :
    RowReady (fun t a => some (K t a)) R terminal rank t a := by
  by_cases ht : terminal a
  · exact Or.inl ht
  · exact Or.inr ⟨K t a, rfl, hstep t a ht⟩

/-- Терминальная координата носителя нормализованной истории классифицируется как
её фактический терминальный конец. -/
theorem classifyRouting_some_eq_arrived
    (initial : PMF α) (K : ℕ → α → PMF α)
    (R : α → α → Prop) (terminal : α → Prop) (rank : α → ℕ)
    {T k : ℕ} (hk : k ≤ T)
    (hstop : ∀ t a, terminal a → K t a = PMF.pure a)
    (hstep : ∀ t a, ¬ terminal a →
      ∀ b ∈ (K t a).support, R a b ∧ rank a < rank b)
    (ω : History α T) (hω : ω ∈ (historyLaw initial K T T).support)
    (ht : terminal (ω (historyIndex T k))) :
    classifyRouting (fun t a => some (K t a)) R terminal rank T k ω =
      .Arrived (ω (historyIndex T k)) :=
  classifyRouting_eq_arrived _ _ _ _ _ _ _
    (prefixOKAt_some_of_historyLaw_support initial K R terminal rank hk hstop hstep ω hω) ht

/-- До бюджета нетерминальная координата носителя нормализованной истории
удерживается, а не обещает будущего прихода. -/
theorem classifyRouting_some_eq_hold
    (initial : PMF α) (K : ℕ → α → PMF α)
    (R : α → α → Prop) (terminal : α → Prop) (rank : α → ℕ)
    {T k : ℕ} (hk : k < T)
    (hstop : ∀ t a, terminal a → K t a = PMF.pure a)
    (hstep : ∀ t a, ¬ terminal a →
      ∀ b ∈ (K t a).support, R a b ∧ rank a < rank b)
    (ω : History α T) (hω : ω ∈ (historyLaw initial K T T).support)
    (ht : ¬ terminal (ω (historyIndex T k))) :
    classifyRouting (fun t a => some (K t a)) R terminal rank T k ω = .Hold :=
  classifyRouting_eq_hold _ _ _ _ _ _ _ hk
    (prefixOKAt_some_of_historyLaw_support initial K R terminal rank hk.le hstop hstep ω hω)
    (rowReady_some K R terminal rank hstep k _) ht

/-- При бюджете ранга носитель нормализованной истории классифицируется как пришедший. -/
theorem classifyRouting_some_ranked_arrived
    (initial : PMF α) (K : ℕ → α → PMF α)
    (R : α → α → Prop) (terminal : α → Prop) (rank : α → ℕ)
    (L T : ℕ) (hLT : L ≤ T)
    (hbound : ∀ a, rank a ≤ L)
    (hstop : ∀ t a, terminal a → K t a = PMF.pure a)
    (hstep : ∀ t a, ¬ terminal a →
      ∀ b ∈ (K t a).support, R a b ∧ rank a < rank b)
    (ω : History α T) (hω : ω ∈ (historyLaw initial K T T).support) :
    classifyRouting (fun t a => some (K t a)) R terminal rank T L ω =
      .Arrived (ω (historyIndex T L)) :=
  classifyRouting_some_eq_arrived initial K R terminal rank hLT hstop hstep ω hω
    (terminal_at_rankBudget_of_historyLaw_support
      initial K R terminal rank L T hLT hbound hstop hstep ω hω)

end Hagi.Probability.RankedStopRouting
