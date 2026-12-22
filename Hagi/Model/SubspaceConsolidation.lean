import Hagi.External.MemT.GDN2Spectral

/-!
# SubspaceConsolidation — контракты консолидации подпространства памяти

`consolidate_subspace(X, U)`: остаток `res = X − (X U)Uᵀ`, SVD `res`, добавляются `k` правых
сингулярных векторов до доли энергии `θ` (`cum_k ≥ θ`), обрезка по `max_basis`.
Формализованные контракты:

* `cum_energy_tail` — энергия отброшенного хвоста `≤ (1−θ)·Σσ²` (Eckart–Young для
  усечённого SVD, в терминах монотонного `cum`).
* `consolidation_idempotent` — если `U y = 0` (нет новых направлений), повторная проекция
  сохраняет норму — базис не растёт.
-/

namespace Hagi.Model.SubspaceConsolidation

open scoped RealInnerProductSpace
open Matrix Finset

variable {d k : Type*} [Fintype d] [Fintype k] [DecidableEq d] [DecidableEq k]

/-- **Хвост энергии:** если `Σ_{i<m} σ_i² ≥ θ·Σ_{i<n} σ_i²`, то `Σ_{m≤i<n} σ_i² ≤ (1−θ)·Σ σ_i²`. -/
theorem cum_energy_tail {n : ℕ} (s : ℕ → ℝ) (theta : ℝ) (m : ℕ) (hm : m ≤ n)
    (hcum : theta * ∑ i ∈ range n, s i ^ 2 ≤ ∑ i ∈ range m, s i ^ 2) :
    ∑ i ∈ Ico m n, s i ^ 2 ≤ (1 - theta) * ∑ i ∈ range n, s i ^ 2 := by
  have hsplit : ∑ i ∈ range m, s i ^ 2 + ∑ i ∈ Ico m n, s i ^ 2
      = ∑ i ∈ range n, s i ^ 2 := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive (fun i => s i ^ 2) (Nat.zero_le m) hm]
  nlinarith

/-- **Без новых направлений энергия сохраняется:** если `y ⊥ span(U)` (`U y = 0`), проекция
`I − UᵀU` не меняет норму `y` — повторный вызов без новой информации ничего не захватывает
(в коде: `‖res‖ < 1e-10 ⇒ return U`). -/
theorem consolidation_idempotent (U : Matrix k d ℝ) (hU : U * Uᵀ = 1) (y : d → ℝ)
    (hres : (U *ᵥ y) ⬝ᵥ (U *ᵥ y) = 0) :
    (((1 : Matrix d d ℝ) - Uᵀ * U) *ᵥ y) ⬝ᵥ (((1 : Matrix d d ℝ) - Uᵀ * U) *ᵥ y) = y ⬝ᵥ y := by
  rw [Hagi.External.MemT.projector_dot_sq U hU y, hres]
  ring

section EckartYoung

/-! **Усечение базиса по бюджету `k` (Eckart–Young в скалярной форме).**
Сингулярные числа убывают; сумма топ-`k` максимальна среди любых `k` индексов
(`top_k_energy_max`), поэтому усечение по наименьшим `σ` минимизирует потерю
энергии хвоста — именно так режет `max_basis` в `consolidate_subspace`
(TO-CODE 17r). Если ненулевых `σ` больше `k`, потеря строго положительна. -/

/-- Строго возрастающее отображение из `Fin k` в `ℕ` не меньше тождественного. -/
theorem strictMono_nat_ge_self {k : ℕ} (f : Fin k → ℕ) (hf : StrictMono f) (t : Fin k) :
    (t : ℕ) ≤ f t := by
  have key : ∀ n : ℕ, ∀ h : n < k, n ≤ f ⟨n, h⟩ := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro h
      have hm : m < k := Nat.lt_of_succ_lt h
      have h1 := ih hm
      have h2 : f ⟨m, hm⟩ < f ⟨m + 1, h⟩ := hf (by rw [Fin.mk_lt_mk]; exact Nat.lt_succ_self m)
      have h2' : f ⟨m, hm⟩ < f ⟨m + 1, h⟩ := h2
      omega
  exact key t t.2

/-- **Топ-`k` энергия максимальна:** для убывающей `σ` и любого `J` мощности `k`
сумма по `J` не превосходит суммы первых `k`. -/
theorem top_k_energy_max {n : ℕ} (σ : Fin n → ℝ) (hσ : Antitone σ) (k : ℕ) (hk : k ≤ n)
    (J : Finset (Fin n)) (hJ : J.card = k) :
    ∑ j ∈ J, σ j ≤ ∑ t : Fin k, σ ⟨t, lt_of_lt_of_le t.2 hk⟩ := by
  classical
  set e := J.orderIsoOfFin hJ with he
  have hsum : ∑ j ∈ J, σ j = ∑ t : Fin k, σ (e t) := by
    rw [← Finset.sum_coe_sort J σ]
    exact (e.toEquiv.sum_comp _).symm
  rw [hsum]
  refine Finset.sum_le_sum fun t _ => ?_
  apply hσ
  rw [Fin.mk_le_mk]
  simpa using strictMono_nat_ge_self _ e.strictMono t

/-- **Бюджет `k` не режет ничего нового ⇔ хвостовая энергия нулевая.** Для
неотрицательных сингулярных чисел с точным числом ненулевых `r`: при `r ≤ k` вся энергия
в топ-`k`; при `k < r` хвост строго положителен — усечение до `k` теряет новое направление. -/
theorem tail_energy_zero_iff_rank_le {n : ℕ} (σ : ℕ → ℝ) (r k : ℕ) (hr : r ≤ n) (hk : k ≤ n)
    (hrank : ∀ i < n, (i < r ↔ σ i ≠ 0)) :
    (∑ i ∈ Finset.range n, σ i ^ 2 - ∑ i ∈ Finset.range k, σ i ^ 2 = 0 ↔ r ≤ k) := by
  obtain ⟨m, hm⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
  rw [hm, Finset.sum_range_add]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have hk' : k < n := lt_of_lt_of_le hc hr
    have hmpos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h1
      · rw [h0, add_zero] at hm
        exact absurd (hm ▸ hr) (not_le.2 hc)
      · exact h1
    have hne : σ k ≠ 0 := (hrank k hk').1 (by omega)
    have hkpos : 0 < σ k ^ 2 := sq_pos_of_ne_zero hne
    have hnonneg : 0 ≤ ∑ i ∈ Finset.range m, σ (k + i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hnonneg2 : 0 ≤ ∑ i ∈ Finset.range k, σ i ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have h1 : σ (k + 0) ^ 2 ≤ ∑ i ∈ Finset.range m, σ (k + i) ^ 2 :=
      Finset.single_le_sum (f := fun i => σ (k + i) ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_range.mpr hmpos)
    simp only [add_zero] at h1
    linarith
  · intro h
    have hz : ∀ i ∈ Finset.range m, σ (k + i) ^ 2 = 0 := by
      intro i hi
      have him : i < m := Finset.mem_range.mp hi
      have hkn : k + i < n := by omega
      have : σ (k + i) = 0 := by
        by_contra hc
        have := (hrank (k + i) hkn).2 hc
        omega
      rw [this]; ring
    rw [Finset.sum_eq_zero hz]
    ring

end EckartYoung

/-! ### Точный откат блока роста и инвариант синхронизации блоков с базисами -/

namespace BlockSlot
noncomputable def pushBlockSlot (a : α) (B : List β) (s : List α × List (List β)) :
    List α × List (List β) :=
  (s.1 ++ [a], s.2 ++ [B])

noncomputable def popBlockSlot (s : List α × List (List β)) : List α × List (List β) :=
  (s.1.dropLast, s.2.dropLast)

/-- **Точный откат роста блока**: снять только что добавленный блок — тождество. -/
theorem pop_push (a : α) (B : List β) (s : List α × List (List β)) :
    popBlockSlot (pushBlockSlot a B s) = s := by
  simp [pushBlockSlot, popBlockSlot, List.dropLast_append]

/-- Инвариант синхронизации: у каждого блока ровно один слот базиса. -/
def Synced (s : List α × List (List β)) : Prop := s.1.length = s.2.length

theorem synced_grow (a : α) (B : List β) {s : List α × List (List β)} (h : Synced s) :
    Synced (pushBlockSlot a B s) := by
  unfold Synced at h ⊢
  simp [pushBlockSlot, h]

theorem synced_drop {s : List α × List (List β)} (h : Synced s) : Synced (popBlockSlot s) := by
  unfold Synced at h ⊢
  simp [popBlockSlot, h]

/-- **Модель бага 21zw**: снять базисы, не сняв блок, — синхронизация ломается
(при непустом списке блоков). -/
theorem desync_pop_basis_only {s : List α × List (List β)} (h : Synced s) :
    Synced (s.1, s.2.dropLast) ↔ s.1 = [] := by
  unfold Synced at h ⊢
  rw [List.length_dropLast]
  constructor
  · intro he
    cases hs : s.1 with
    | nil => rfl
    | cons x xs =>
        exfalso
        rw [hs] at he
        simp only [List.length_cons] at he
        rw [hs, List.length_cons] at h
        omega
  · intro he
    rw [he] at h
    simp only [List.length_nil] at h
    show s.1.length = s.2.length - 1
    rw [he]
    simp only [List.length_nil]
    omega
end BlockSlot
end Hagi.Model.SubspaceConsolidation
