/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic

/-!
# BellmanPlan — планирование по горизонту с мемоизацией эквивалентных состояний

Жадный 1-шаговый выбор (`SafeStep`, `CEChain`: `H = 1`) не оптимален для контроллера HAGI:
вставка тождественного блока `I(n)` (γ = 0) имеет drop = 0 и цену > 0, но открывает
дальнейший спуск. Слоистое ДП Беллмана на конечном горизонте:
`V_k(s) = min_a { c(s,a) + V_{k-1}(T(s,a)) }`, `V_0 = 0`.

- `bellmanV_le_rollout`: `V` — нижняя граница стоимости любого плана длины `k`;
- `exists_plan_eq`: оптимальный план длины `k` достигает `V` (принцип оптимальности);
- `greedy_not_optimal`: жадная политика строго хуже беллмановской (горизонт 2).
-/

namespace Hagi.Unified.BellmanPlan

variable {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [Nonempty A]

/-- Слой: стоимость и переход. -/
structure Layer (S A : Type) where
  c : S → A → ℝ
  T : S → A → S

/-- Беллмановское значение: `V_0 = 0`, `V_{k+1}(s) = min_a (c(s,a) + V_k(T(s,a)))`. -/
noncomputable def bellmanV (L : Layer S A) : ℕ → S → ℝ
  | 0, _ => 0
  | k + 1, s => (Finset.univ.image fun a => L.c s a + bellmanV L k (L.T s a)).min'
      (Classical.choice (show Nonempty A from inferInstance) |> fun a =>
        ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)

/-- Стоимость траектории по списку действий. -/
def rollout (L : Layer S A) : S → List A → ℝ
  | _, [] => 0
  | s, a :: as => L.c s a + rollout L (L.T s a) as

/-- `bellmanV` ≤ стоимости любого плана длины `k`. -/
theorem bellmanV_le_rollout (L : Layer S A) (k : ℕ) (s : S) (as : List A) (hlen : as.length = k) :
    bellmanV L k s ≤ rollout L s as := by
  induction k generalizing s as with
  | zero => cases as with | nil => simp [bellmanV, rollout] | cons a as' => simp at hlen
  | succ k ih =>
    cases as with
    | nil => simp at hlen
    | cons a as' =>
      simp only [List.length_cons] at hlen
      simp only [rollout]
      rw [bellmanV]
      have h1 : (Finset.univ.image fun a => L.c s a + bellmanV L k (L.T s a)).min' _ ≤
          L.c s a + bellmanV L k (L.T s a) :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      linarith [h1, ih (L.T s a) as' (by omega)]

/-- Оптимальный план длины `k` достигает `bellmanV` (принцип оптимальности). -/
theorem exists_plan_eq (L : Layer S A) (k : ℕ) (s : S) :
    ∃ as : List A, as.length = k ∧ rollout L s as = bellmanV L k s := by
  induction k generalizing s with
  | zero => exact ⟨[], rfl, by simp [rollout, bellmanV]⟩
  | succ k ih =>
    have hne : (Finset.univ.image fun a => L.c s a + bellmanV L k (L.T s a)).Nonempty := by
      obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ a₀)⟩
    have hmin := Finset.min'_mem _ hne
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmin
    obtain ⟨as', hlen, heq⟩ := ih (L.T s a)
    refine ⟨a :: as', by simp [hlen], ?_⟩
    simp only [rollout]
    have h2 : L.c s a + rollout L (L.T s a) as' = L.c s a + bellmanV L k (L.T s a) := by
      rw [heq]
    rw [h2]
    show L.c s a + bellmanV L k (L.T s a) = bellmanV L (k + 1) s
    rw [bellmanV]
    exact ha

/-- ℕ-версия для decide-вычислимого контрпримера. -/
def bellmanVn (c : Bool → Bool → ℕ) (T : Bool → Bool → Bool) : ℕ → Bool → ℕ
  | 0, _ => 0
  | k + 1, s => min (c s true + bellmanVn c T k (T s true)) (c s false + bellmanVn c T k (T s false))

theorem greedy_not_optimal :
    ∃ (c : Bool → Bool → ℕ) (T : Bool → Bool → Bool) (s : Bool) (a₀ a₁ : Bool),
      a₀ ≠ a₁ ∧ (∀ a, c s a₀ ≤ c s a) ∧ a₁ ≠ a₀ ∧
      c s a₀ + bellmanVn c T 1 (T s a₀) > bellmanVn c T 2 s ∧
      bellmanVn c T 2 s = c s a₁ + bellmanVn c T 1 (T s a₁) := by
  refine ⟨fun s a => if s = true then (if a = true then 0 else 1) else 10,
    fun _ a => !a, true, true, false, by decide, ?_, by decide, ?_, ?_⟩
  · intro a; cases a <;> simp
  · norm_num [bellmanVn]
  · norm_num [bellmanVn]


omit [DecidableEq S] [Fintype S] in
/-- **Когда жадность достаточна**: если `V_k(T(s,a))` не зависит от `a` (действия не меняют
долгосрочный потенциал), жадный выбор `argmin c(s,a)` беллман-оптимален. Иначе гейт приёма
обязан включать `ΔV̂ = V_k(T(s,a)) − V_k(s)`: шаг с drop = 0 и ценой > 0 принимается, если
`ΔV̂ ≤ −c`. -/
theorem greedy_iff_const (L : Layer S A) (k : ℕ) (s : S)
    (hk : ∀ s₁ s₂ : S, bellmanV L k s₁ = bellmanV L k s₂) (a₀ : A)
    (hg : ∀ a, L.c s a₀ ≤ L.c s a) :
    bellmanV L (k + 1) s = L.c s a₀ + bellmanV L k s := by
  rw [bellmanV]
  apply le_antisymm
  · have h1 : (Finset.univ.image fun a => L.c s a + bellmanV L k (L.T s a)).min' _ ≤
        L.c s a₀ + bellmanV L k (L.T s a₀) :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ a₀))
    exact h1.trans_eq (by rw [hk (L.T s a₀) s])
  · have hne : (Finset.univ.image fun a => L.c s a + bellmanV L k (L.T s a)).Nonempty := by
      obtain ⟨a₁⟩ := (inferInstance : Nonempty A)
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ a₁)⟩
    have hmin := Finset.min'_mem _ hne
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmin
    rw [← ha, hk (L.T s a) s]
    linarith [hg a]

end Hagi.Unified.BellmanPlan
