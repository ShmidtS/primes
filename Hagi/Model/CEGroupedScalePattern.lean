/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Tactic
import Hagi.Energy.Ternary

set_option linter.style.header false

/-!
# CEGroupedScalePattern — коллапс тернарных паттернов по шкале (support-цепь)

Для блока весов `w : Fin n → ℝ` и шкалы `s > 0` тернарный паттерн
`pattern w s i = roundTern (w i / s)` равен `sign (w i)`, пока `s < 2·|w i|`, и `0` после.
Опора `support w s = {i | s < 2|w i|}` антимонотонна по `s` (цепь), а паттерн определяется
опорой. В цепи подмножеств `Fin n` разные множества имеют разные мощности из `{0, …, n}`,
поэтому число различных паттернов на любом конечном множестве шкал ≤ `n + 1`
(для `n = 5` — ≤ 6 вместо 255; `X_block · u` считается ≤ 6 раз).
-/

namespace Hagi.Model.CEGroupedScale

/-- Тернарный паттерн блока при шкале `s` — `roundTern` от нормированного веса. -/
noncomputable def pattern {n : ℕ} (w : Fin n → ℝ) (s : ℝ) : Fin n → ℤ :=
  fun i => roundTern (w i / s)

/-- Характеризация: знак пока `s < 2·|w i|`, затем нуль. -/
theorem pattern_eq_if {n : ℕ} (w : Fin n → ℝ) (s : ℝ) (hs : 0 < s) (i : Fin n) :
    pattern w s i = if s < 2 * |w i| then if 0 < w i then 1 else -1 else 0 := by
  have hlt : 1 / 2 < w i / s ↔ 0 < w i ∧ s < 2 * |w i| := by
    rw [lt_div_iff₀ hs]
    constructor
    · intro h
      have hp : 0 < w i := lt_of_not_ge (fun hge => by nlinarith)
      exact ⟨hp, by rw [abs_of_pos hp]; nlinarith⟩
    · rintro ⟨hp, h'⟩
      rw [abs_of_pos hp] at h'; nlinarith
  have hgt : w i / s < -1 / 2 ↔ w i < 0 ∧ s < 2 * |w i| := by
    rw [div_lt_iff₀ hs]
    constructor
    · intro h
      have hn : w i < 0 := by nlinarith [hs]
      exact ⟨hn, by rw [abs_of_neg hn]; nlinarith⟩
    · rintro ⟨hn, h'⟩
      rw [abs_of_neg hn] at h'; nlinarith
  unfold pattern roundTern
  by_cases h1 : 1 / 2 < w i / s
  · rw [ite_eq_left h1, ite_eq_left (hlt.mp h1).2, ite_eq_left (hlt.mp h1).1]
  · rw [ite_eq_right h1]
    by_cases h2 : w i / s < -1 / 2
    · rw [ite_eq_left h2, ite_eq_left (hgt.mp h2).2, ite_eq_right (show ¬ 0 < w i from by nlinarith [(hgt.mp h2).1])]
    · rw [ite_eq_right h2]
      by_cases hs' : s < 2 * |w i|
      · exfalso
        by_cases hp : 0 < w i
        · exact h1 (hlt.mpr ⟨hp, hs'⟩)
        · have hn : w i < 0 := by
            have ha := abs_of_nonpos (le_of_not_gt hp)
            rw [ha] at hs'; nlinarith
          exact h2 (hgt.mpr ⟨hn, hs'⟩)
      · rw [ite_eq_right hs']

/-- Опора паттерна: координаты, ещё не обнулённые шкалой. -/
noncomputable def support {n : ℕ} (w : Fin n → ℝ) (s : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => s < 2 * |w i|

theorem mem_support_iff {n : ℕ} (w : Fin n → ℝ) (s : ℝ) (i : Fin n) :
    i ∈ support w s ↔ s < 2 * |w i| := by simp [support]

/-- Опора антимонотонна по шкале. -/
theorem support_anti {n : ℕ} (w : Fin n → ℝ) (s s' : ℝ) (h : s ≤ s') :
    support w s' ⊆ support w s := by
  intro i hi
  rw [mem_support_iff] at hi ⊢
  exact lt_of_le_of_lt h hi

/-- Паттерн определяется опорой (при положительных шкалах). -/
theorem pattern_eq_of_support {n : ℕ} (w : Fin n → ℝ) (s s' : ℝ) (hs : 0 < s) (hs' : 0 < s')
    (h : support w s = support w s') : pattern w s = pattern w s' := by
  funext i
  rw [pattern_eq_if w s hs i, pattern_eq_if w s' hs' i]
  have h1 : s < 2 * |w i| ↔ s' < 2 * |w i| := by
    rw [← mem_support_iff, ← mem_support_iff, h]
  by_cases hc : s < 2 * |w i|
  · rw [ite_eq_left hc, ite_eq_left (h1.mp hc)]
  · rw [ite_eq_right hc, ite_eq_right (fun hc' => hc (h1.mpr hc'))]

/-- Опора определяется паттерном: ненулевая координата ⇔ в опоре. -/
theorem support_eq_of_pattern {n : ℕ} (w : Fin n → ℝ) (s s' : ℝ) (hs : 0 < s) (hs' : 0 < s')
    (h : pattern w s = pattern w s') : support w s = support w s' := by
  ext i
  have hi := congrFun h i
  rw [pattern_eq_if w s hs i, pattern_eq_if w s' hs' i] at hi
  rw [mem_support_iff, mem_support_iff]
  by_cases hc : s < 2 * |w i|
  · rw [ite_eq_left hc] at hi
    by_cases hc' : s' < 2 * |w i|
    · exact ⟨fun _ => hc', fun _ => hc⟩
    · rw [ite_eq_right hc'] at hi
      exact absurd hi (by intro h; split at h <;> simp at h)
  · rw [ite_eq_right hc] at hi
    by_cases hc' : s' < 2 * |w i|
    · rw [ite_eq_left hc'] at hi
      exact absurd hi (by intro h; split at h <;> simp at h)
    · exact ⟨fun h' => absurd h' hc, fun h' => absurd h' hc'⟩

/-- В цепи по включению разные множества имеют разные мощности: если `A ⊂ B` строго, то
`card A < card B`. -/
theorem card_lt_of_ssubset {α : Type*} [Fintype α] [DecidableEq α] {A B : Finset α}
    (h1 : A ⊆ B) (h2 : A ≠ B) : A.card < B.card := by
  exact Finset.card_lt_card ⟨h1, fun hsub => h2 (Finset.Subset.antisymm h1 hsub)⟩

theorem support_chain {n : ℕ} (w : Fin n → ℝ) (s s' : ℝ) :
    support w s ⊆ support w s' ∨ support w s' ⊆ support w s := by
  rcases le_total s s' with h | h
  · exact Or.inr (support_anti w s s' h)
  · exact Or.inl (support_anti w s' s h)

theorem support_eq_of_card_eq {n : ℕ} (w : Fin n → ℝ) (s s' : ℝ)
    (h : (support w s).card = (support w s').card) : support w s = support w s' := by
  rcases support_chain w s s' with h1 | h1
  · exact Finset.eq_of_subset_of_card_le h1 (by rw [h])
  · exact (Finset.eq_of_subset_of_card_le h1 (by rw [h])).symm

/-- **Число различных паттернов на любом конечном множестве положительных шкал
не превосходит `n + 1`**: разные паттерны дают разные опоры, а опоры образуют цепь
по включению, в которой разные множества имеют разные мощности из `{0, …, n}`. -/
theorem pattern_card_le {n : ℕ} (w : Fin n → ℝ) (T : Finset ℝ) (hT : ∀ s ∈ T, 0 < s) :
    (T.image (pattern w)).card ≤ n + 1 := by
  classical
  have hrep : ∀ p ∈ T.image (pattern w), ∃ s ∈ T, pattern w s = p := by
    intro p hp
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨s, hs, rfl⟩
  choose s repr hrepr using hrep
  have hkey : ∀ p (hp : p ∈ T.image (pattern w)) q (hq : q ∈ T.image (pattern w)),
      (support w (s p hp)).card = (support w (s q hq)).card → p = q := by
    intro p hp q hq hc
    have hsup : support w (s p hp) = support w (s q hq) := support_eq_of_card_eq w _ _ hc
    have hpat : pattern w (s p hp) = pattern w (s q hq) :=
      pattern_eq_of_support w _ _ (hT _ (repr p hp)) (hT _ (repr q hq)) hsup
    rw [hrepr p hp, hrepr q hq] at hpat
    exact hpat
  let f : (Fin n → ℤ) → Fin (n + 1) := fun p =>
    if h : p ∈ T.image (pattern w) then
      Fin.mk ((support w (s p h)).card) (by
        have h1 : (support w (s p h)).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
        simp only [Fintype.card_fin] at h1
        exact Nat.lt_succ_of_le h1)
    else 0
  have hinj : (T.image (pattern w)).card ≤ (Finset.univ : Finset (Fin (n + 1))).card := by
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      exact Finset.mem_univ (f p)
    · intro p hp q hq h
      simp only [Finset.mem_coe] at hp hq
      simp only [f, dite_eq_left hp, dite_eq_left hq] at h
      have h' : (support w (s p hp)).card = (support w (s q hq)).card := Fin.mk.inj h
      exact hkey p hp q hq h'
  simpa [Finset.card_univ, Fintype.card_fin] using hinj

end Hagi.Model.CEGroupedScale
