import Mathlib

/-!
# Отзыв волокна: серия против одиночного замера
-/

namespace Hagi.Learning.RevokeStreak

section RevokeStreak

open MeasureTheory ProbabilityTheory Set

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

omit [MeasurableSpace Ω] in
/-- **Правило «вред доказан дважды подряд» — подмножество правила «один раз».**
`proven t` — событие «замер t показал доказанный вред (нижняя граница > 0)».
Отзыв по серии (`streak ≥ 2`) влечёт отзыв по одиночному замеру, поэтому не может
отзывать *чаще*. Обратное неверно: одиночный замер без предыдущего серию не образует.
Код: `unified.py:3019` — отзыв с **одного** замера (_prune_fiber_bank);
`:3035–3038` — отзыв после `ADAPTER_REVOKE = 2` подряд (_fiber_harm_check).
Прогон: 7 отзывов первым путём, 2 — вторым; множества не пересекаются. -/
theorem streak_revoke_subset_single {proven : ℕ → Set Ω} {T : ℕ} :
    (⋃ t ∈ Icc 1 T, proven t ∩ proven (t - 1)) ⊆ ⋃ t ∈ Icc 0 T, proven t := by
  intro x hx
  simp only [mem_iUnion, exists_prop] at hx ⊢
  obtain ⟨t, ht, hxt⟩ := hx
  rw [Set.mem_Icc] at ht
  exact ⟨t, ⟨Nat.zero_le _, ht.2⟩, hxt.1⟩

/-- **В худшем случае серия не добавляет уверенности.** Серия фильтрует преходящий вред, а не статистическую ошибку:
два замера одного хвоста коррелированы — тогда серия-2 даёт ровно δ, а не δ².
  Вероятность ложного отзыва одиночным замером ограничена (T+1)·δ; для серии —
  та же граница (по вложению). -/
theorem single_revoke_bound {proven : ℕ → Set Ω} {T : ℕ} (δ : ENNReal)
    (hδ : ∀ t ∈ Icc 0 T, μ (proven t) ≤ δ) :
    μ (⋃ t ∈ Icc 0 T, proven t) ≤ (T + 1) • δ := by
  classical
  have h1 : μ (⋃ t ∈ Icc 0 T, proven t) ≤ μ (⋃ t ∈ Finset.range (T + 1), proven t) := by
    apply measure_mono
    intro x hx
    simp only [mem_iUnion, exists_prop] at hx ⊢
    obtain ⟨t, ht, hxt⟩ := hx
    rw [Set.mem_Icc] at ht
    exact ⟨t, Finset.mem_range.mpr (Nat.lt_succ_of_le ht.2), hxt⟩
  have h2 : μ (⋃ t ∈ Finset.range (T + 1), proven t) ≤ ∑ t ∈ Finset.range (T + 1), μ (proven t) :=
    measure_biUnion_finset_le _ _
  have h3 : ∑ t ∈ Finset.range (T + 1), μ (proven t) ≤ ∑ _t ∈ Finset.range (T + 1), δ :=
    Finset.sum_le_sum (fun t ht => hδ t (Set.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_of_lt_succ (Finset.mem_range.mp ht)⟩))
  have h4 : ∑ _t ∈ Finset.range (T + 1), δ = (T + 1) • δ := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact h1.trans (h2.trans (h3.trans h4.le))

/-- **При независимых замерах серия-2 даёт δ².** Если два замера независимы
(`IndepSet`) и каждый ложен с вероятностью ≤ δ, то ложный отзыв по серии
имеет вероятность ≤ δ·δ — квадратичное усиление против линейного у одиночного
замера. Условие существенно: независимости нет (один хвост, одна модель) —
усиления нет (граница остаётся δ). Численно: δ = 0.05, 10 замеров, независимо —
одиночный 0.400, серия-2 0.021; при полной корреляции — 0.050 и 0.050. -/
theorem streak_revoke_indep {proven : ℕ → Set Ω} {s t : ℕ} {δ : ENNReal}
    (hindep : IndepSet (proven s) (proven t) μ)
    (hδs : μ (proven s) ≤ δ) (hδt : μ (proven t) ≤ δ)
    [IsProbabilityMeasure μ] :
    μ (proven s ∩ proven t) ≤ δ * δ := by
  rw [hindep.measure_inter_eq_mul]
  exact mul_le_mul hδs hδt (by positivity) (by positivity)

end RevokeStreak

end Hagi.Learning.RevokeStreak
