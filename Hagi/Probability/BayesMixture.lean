/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Probability.MirrorHedgeMWU
open scoped BigOperators

namespace Hagi.Probability.BayesMixture
/-!
# Точный регрет байесовской смеси

Смесь `K` экспертов с байесовскими весами: нормировка телескопируется точно,
поэтому лог-потеря смеси не превосходит лог-потерю любого эксперта плюс `ln K` —
без условий вида `η·L ≤ 1/2`.
-/

variable {K : ℕ} [NeZero K]

/-- Нормировка смеси после истории `h`: `Z(h) = (1/K)·Σ_k Π_{s∈h} p_k(s)`. -/
noncomputable def mixZ (p : Fin K → ℝ → ℝ) (h : List ℝ) : ℝ :=
  (∑ k : Fin K, (h.map (p k)).prod) / (K : ℝ)

theorem cast_K_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)

omit [NeZero K] in
theorem prod_pos_of (p : Fin K → ℝ → ℝ) (hp : ∀ k s, 0 < p k s) (k : Fin K) (h : List ℝ) :
    0 < (h.map (p k)).prod := (h.map (p k)).prod_pos (List.forall_mem_map.mpr fun s _ => hp k s)

theorem mixZ_pos (p : Fin K → ℝ → ℝ) (hp : ∀ k s, 0 < p k s) (h : List ℝ) :
    0 < mixZ p h := by
  unfold mixZ
  exact div_pos (Finset.sum_pos (fun j _ => prod_pos_of p hp j h) Finset.univ_nonempty)
    (cast_K_pos (K := K))

/-- **Точное телескопирование.** `Z(h ++ [x]) = Z(h)·Σ_k w_k(h)·p_k(x)`, где
`w_k(h) = Π_h p_k / Σ_j Π_h p_j` — байесовские веса после истории `h`. -/
theorem mixZ_step (p : Fin K → ℝ → ℝ) (hp : ∀ k s, 0 < p k s) (h : List ℝ) (x : ℝ) :
    mixZ p (h ++ [x])
      = mixZ p h * (∑ k : Fin K, ((h.map (p k)).prod
          / (∑ j : Fin K, (h.map (p j)).prod)) * p k x) := by
  have hprod := prod_pos_of p hp
  have hZ : 0 < ∑ j : Fin K, (h.map (p j)).prod :=
    Finset.sum_pos (fun j _ => hprod j h) Finset.univ_nonempty
  have hK0 : (K : ℝ) ≠ 0 := ne_of_gt cast_K_pos
  have hmap : ∀ k : Fin K, ((h ++ [x]).map (p k)).prod
      = (h.map (p k)).prod * p k x := by
    intro k
    rw [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one]
  unfold mixZ
  rw [Finset.sum_congr rfl fun k _ => hmap k]
  have e : ∀ k : Fin K, (h.map (p k)).prod * p k x
      = (((∑ j : Fin K, (h.map (p j)).prod) / (K : ℝ)) * (K : ℝ))
        * (((h.map (p k)).prod / (∑ j : Fin K, (h.map (p j)).prod)) * p k x) := by
    intro k
    have hk : (h.map (p k)).prod ≠ 0 := ne_of_gt (hprod k h)
    have hZ0 : (∑ j : Fin K, (h.map (p j)).prod) ≠ 0 := ne_of_gt hZ
    field_simp
  rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.mul_sum, Finset.sum_div]
  field_simp

/-- **Регрет `≤ ln K` без условий.** `K·Z(h) = Σ_k Π_h p_k ≥ Π_h p_{k*}` для любого
эксперта `k*` (при `p ≥ 0`): лог-потеря смеси (телескопирование `mixZ_step`) не превосходит
лог-потерю любого эксперта плюс `ln K`. -/
theorem mixZ_ge_expert (p : Fin K → ℝ → ℝ) (hp : ∀ k s, 0 ≤ p k s)
    (kstar : Fin K) (h : List ℝ) :
    (h.map (p kstar)).prod ≤ mixZ p h * (K : ℝ) := by
  unfold mixZ
  have hsum := Finset.single_le_sum (s := Finset.univ) (f := fun k => (h.map (p k)).prod)
    (fun k _ => List.prod_nonneg (List.forall_mem_map.mpr fun s _ => hp k s))
    (Finset.mem_univ kstar)
  calc (h.map (p kstar)).prod ≤ ∑ k : Fin K, (h.map (p k)).prod := hsum
    _ = ((∑ k : Fin K, (h.map (p k)).prod) / (K : ℝ)) * (K : ℝ) := by
      symm
      exact div_mul_cancel₀ _ (ne_of_gt (cast_K_pos (K := K)))

/-- Произведение вероятностей смеси по истории (список в обратном порядке: голова —
последний наблюдённый символ, `h` — предшествующая история; веса — байесовские после `h`). -/
noncomputable def mixProd {K : ℕ} [NeZero K] (p : Fin K → ℝ → ℝ) : List ℝ → ℝ
  | [] => 1
  | x :: h => mixProd p h * (∑ k : Fin K,
      ((h.reverse.map (p k)).prod / (∑ j : Fin K, (h.reverse.map (p j)).prod)) * p k x)

/-- **Телескопирование:** `mixProd p h = Z(h.reverse)` — произведение вероятностей смеси
равно нормировке `Z`. -/
theorem mixProd_eq {K : ℕ} [NeZero K] (p : Fin K → ℝ → ℝ) (hp : ∀ k s, 0 < p k s) :
    ∀ h : List ℝ, mixProd p h = mixZ p (h.reverse) := by
  intro h
  induction h with
  | nil => simp [mixProd, mixZ]
  | cons x h ih =>
      rw [mixProd, ih, List.reverse_cons, mixZ_step p hp h.reverse x]

/-- **Регрет бакетной смеси ≤ 2·ln K.** Две независимые байесовские смеси на `h₁`, `h₂`
(напр., бакеты `ord < 4` и `ord ≥ 4`) дают произведение вероятностей не меньше, чем
`(1/K²)·(лучший эксперт на h₁)·(лучший эксперт на h₂)` — доминирует глобальную смесь
(один эксперт на обеих частях, `1/K`), когда в бакетах выигрывают разные эксперты. -/
theorem bucket_mix_regret {K : ℕ} [NeZero K] (p : Fin K → ℝ → ℝ) (hp : ∀ k s, 0 < p k s)
    (h₁ h₂ : List ℝ) (k₁ k₂ : Fin K) :
    (h₁.reverse.map (p k₁)).prod * (h₂.reverse.map (p k₂)).prod
      ≤ mixProd p h₁ * mixProd p h₂ * ((K : ℝ) ^ 2) := by
  rw [mixProd_eq p hp h₁, mixProd_eq p hp h₂]
  have e1 := mixZ_ge_expert p (fun k s => (hp k s).le) k₁ h₁.reverse
  have e2 := mixZ_ge_expert p (fun k s => (hp k s).le) k₂ h₂.reverse
  have hn2 : 0 ≤ (h₂.reverse.map (p k₂)).prod :=
    List.prod_nonneg (List.forall_mem_map.mpr fun s _ => (hp k₂ s).le)
  have hZ1 : 0 ≤ mixZ p h₁.reverse * (K : ℝ) :=
    mul_nonneg (mixZ_pos p hp _).le (cast_K_pos (K := K)).le
  calc (h₁.reverse.map (p k₁)).prod * (h₂.reverse.map (p k₂)).prod
      ≤ (mixZ p h₁.reverse * (K : ℝ)) * (mixZ p h₂.reverse * (K : ℝ)) :=
        mul_le_mul e1 e2 hn2 hZ1
    _ = mixZ p h₁.reverse * mixZ p h₂.reverse * ((K : ℝ) ^ 2) := by ring
theorem mixProd_nonneg {K : ℕ} [NeZero K] (p : Fin K → ℝ → ℝ) (hp : ∀ k s, 0 < p k s) :
    ∀ h : List ℝ, 0 ≤ mixProd p h := by
  intro h
  induction h with
  | nil => simp [mixProd]
  | cons x t ih =>
      rw [mixProd]
      exact mul_nonneg ih (Finset.sum_nonneg fun k _ => mul_nonneg (div_nonneg
        (List.prod_nonneg (List.forall_mem_map.mpr fun s _ => (hp k s).le))
        (Finset.sum_nonneg fun j _ =>
          List.prod_nonneg (List.forall_mem_map.mpr fun s _ => (hp j s).le))) (hp k x).le)

/-- **Регрет `B` независимых бакетных смесей ≤ B·ln K.** Для списков бакетов `hs` и лучших
экспертов `ks` (одинаковой длины `B`): произведение лучших экспертов по бакетам
≤ (Π_b mixProd_b)·K^B. -/
theorem bucket_mix_regret_B {K : ℕ} [NeZero K] (p : Fin K → ℝ → ℝ) (hp : ∀ k s, 0 < p k s) :
    ∀ (hs : List (List ℝ)) (ks : List (Fin K)), hs.length = ks.length →
      ((hs.zip ks).map (fun q => (q.1.reverse.map (p q.2)).prod)).prod
        ≤ (hs.map (mixProd p)).prod * ((K : ℝ) ^ hs.length) := by
  intro hs
  induction hs with
  | nil => intro ks hlen; cases ks with
    | cons k kt => simp at hlen
    | nil => simp
  | cons h t ih =>
      intro ks hlen
      cases ks with
      | nil => simp at hlen
      | cons k kt =>
          simp only [List.length_cons] at hlen
          simp only [List.zip_cons_cons, List.map_cons, List.prod_cons, List.length_cons, pow_succ]
          have e1 : (h.reverse.map (p k)).prod ≤ mixProd p h * (K : ℝ) := by
            rw [mixProd_eq p hp h]; exact mixZ_ge_expert p (fun j s => (hp j s).le) k h.reverse
          have e2 := ih kt (by omega)
          have hn3 : 0 ≤ ((t.zip kt).map (fun q => (q.1.reverse.map (p q.2)).prod)).prod :=
            List.prod_nonneg (List.forall_mem_map.mpr fun q _ =>
              List.prod_nonneg (List.forall_mem_map.mpr fun s _ => (hp q.2 s).le))
          calc (h.reverse.map (p k)).prod
                * ((t.zip kt).map (fun q => (q.1.reverse.map (p q.2)).prod)).prod
              ≤ (mixProd p h * (K : ℝ))
                * ((t.zip kt).map (fun q => (q.1.reverse.map (p q.2)).prod)).prod :=
                mul_le_mul_of_nonneg_right e1 hn3
            _ ≤ (mixProd p h * (K : ℝ)) * ((t.map (mixProd p)).prod * (K : ℝ) ^ t.length) :=
                mul_le_mul_of_nonneg_left e2
                  (mul_nonneg (mixProd_nonneg p hp h) (cast_K_pos (K := K)).le)
            _ = _ := by ring
theorem mixProd_pos {K : ℕ} [NeZero K] (p : Fin K → ℝ → ℝ) (hp : ∀ k s, 0 < p k s) :
    ∀ h : List ℝ, 0 < mixProd p h := by
  intro h
  induction h with
  | nil => simp [mixProd]
  | cons x t ih =>
      rw [mixProd]
      exact mul_pos ih (Finset.sum_pos (fun k _ => mul_pos (div_pos
        (List.prod_pos (List.forall_mem_map.mpr fun s _ => hp k s))
        (Finset.sum_pos (fun j _ => List.prod_pos (List.forall_mem_map.mpr fun s _ => hp j s))
          Finset.univ_nonempty)) (hp k x)) Finset.univ_nonempty)

theorem log_prod_list {l : List ℝ} (hl : ∀ x ∈ l, 0 < x) :
    Real.log l.prod = (l.map Real.log).sum := by
  induction l with
  | nil => simp
  | cons x t ih =>
      rw [List.prod_cons, Real.log_mul (hl x List.mem_cons_self).ne'
        (List.prod_pos (fun (y : ℝ) hy => hl y (List.mem_cons_of_mem x hy))).ne', ih
        (fun (y : ℝ) hy => hl y (List.mem_cons_of_mem x hy)), List.map_cons, List.sum_cons]

/-- **Лог-доменная форма:** `Σ_b ln best_b ≤ Σ_b ln mixProd_b + B·ln K`. -/
theorem bucket_mix_regret_B_log {K : ℕ} [NeZero K] (p : Fin K → ℝ → ℝ) (hp : ∀ k s, 0 < p k s)
    (hs : List (List ℝ)) (ks : List (Fin K)) (hlen : hs.length = ks.length) :
    (((hs.zip ks).map (fun q => Real.log ((q.1.reverse.map (p q.2)).prod))).sum)
      ≤ ((hs.map (fun h => Real.log (mixProd p h))).sum)
        + (hs.length : ℝ) * Real.log (K : ℝ) := by
  have hbp : ∀ q ∈ (hs.zip ks).map (fun q => (q.1.reverse.map (p q.2)).prod), 0 < q :=
    List.forall_mem_map.mpr fun q _ =>
      List.prod_pos (List.forall_mem_map.mpr fun s _ => hp q.2 s)
  have hmp : ∀ m ∈ hs.map (mixProd p), 0 < m :=
    List.forall_mem_map.mpr fun h _ => mixProd_pos p hp h
  have hK : (0 : ℝ) < K := cast_K_pos
  have g := Real.log_le_log (List.prod_pos hbp) (bucket_mix_regret_B p hp hs ks hlen)
  rw [Real.log_mul (List.prod_pos hmp).ne'
    (pow_ne_zero _ hK.ne'), Real.log_pow, log_prod_list hbp, log_prod_list hmp] at g
  simpa only [List.map_map, Function.comp_def] using g
/-- **Диагональ ≤ произведение сумм.** Для неотрицательных `a`, `b`. -/
theorem diag_le {ι : Type} [Fintype ι] (a b : ι → ℝ) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) :
    (∑ k, a k * b k) ≤ (∑ k, a k) * (∑ k, b k) := by
  have key : ∀ k : ι, a k * b k ≤ ∑ j, a k * b j := by
    intro k
    exact Finset.single_le_sum (fun j _ => mul_nonneg (ha k) (hb j)) (Finset.mem_univ k)
  calc (∑ k, a k * b k) ≤ ∑ k, ∑ j, a k * b j := Finset.sum_le_sum fun k _ => key k
    _ = (∑ k, a k) * (∑ k, b k) := by simp only [← Finset.mul_sum, Finset.sum_mul]

/-- **Точная связь глобальной и бакетной смесей (два бакета).** `K·Z(h₁ ++ h₂)` — это сумма
диагональных произведений `Σ_k Π_k(h₁)·Π_k(h₂)`, а `K²·Z(h₁)·Z(h₂)` — произведение сумм.
Отсюда `Z(h₁ ++ h₂) ≤ K·Z(h₁)·Z(h₂)`: глобальная смесь проигрывает произведению двух
независимых бакетных смесей не более чем в `K` раз. Это оценка сверху, а не доминирование. -/
theorem global_le_bucket_K {K : ℕ} [NeZero K] (p : Fin K → ℝ → ℝ) (hp : ∀ k s, 0 < p k s)
    (h₁ h₂ : List ℝ) :
    (K : ℝ) * mixZ p (h₁ ++ h₂) ≤ ((K : ℝ) ^ 2) * mixZ p h₁ * mixZ p h₂ := by
  have hK : (K : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne K
  have hn1 : ∀ k : Fin K, 0 ≤ (h₁.map (p k)).prod :=
    fun k => List.prod_nonneg (List.forall_mem_map.mpr fun s _ => (hp k s).le)
  have hn2 : ∀ k : Fin K, 0 ≤ (h₂.map (p k)).prod :=
    fun k => List.prod_nonneg (List.forall_mem_map.mpr fun s _ => (hp k s).le)
  have eL : (K : ℝ) * mixZ p (h₁ ++ h₂) = ∑ k, (h₁.map (p k)).prod * (h₂.map (p k)).prod := by
    unfold mixZ
    rw [Finset.sum_div]
    simp only [List.map_append, List.prod_append]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact mul_div_cancel₀ _ hK
  have eR : ((K : ℝ) ^ 2) * mixZ p h₁ * mixZ p h₂
      = (∑ k, (h₁.map (p k)).prod) * (∑ k, (h₂.map (p k)).prod) := by
    unfold mixZ
    field_simp
  rw [eL, eR]
  exact diag_le (fun k => (h₁.map (p k)).prod) (fun k => (h₂.map (p k)).prod) hn1 hn2
/-- `K·Z(h₁ ++ h₂)` — сумма диагональных произведений. -/
theorem mixZ_append_mul {K : ℕ} [NeZero K] (p : Fin K → ℝ → ℝ) (h₁ h₂ : List ℝ) :
    (K : ℝ) * mixZ p (h₁ ++ h₂) = ∑ k, (h₁.map (p k)).prod * (h₂.map (p k)).prod := by
  have hK : (K : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne K
  unfold mixZ
  rw [Finset.sum_div]
  simp only [List.map_append, List.prod_append]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact mul_div_cancel₀ _ hK

/-- `K²·Z(h₁)·Z(h₂)` — произведение сумм. -/
theorem mixZ_two_mul {K : ℕ} [NeZero K] (p : Fin K → ℝ → ℝ) (h₁ h₂ : List ℝ) :
    ((K : ℝ) ^ 2) * mixZ p h₁ * mixZ p h₂
      = (∑ k, (h₁.map (p k)).prod) * (∑ k, (h₂.map (p k)).prod) := by
  have e2 : (K : ℝ) * mixZ p h₁ = ∑ k, (h₁.map (p k)).prod := by
    simpa using mixZ_append_mul p h₁ []
  have e3 : (K : ℝ) * mixZ p h₂ = ∑ k, (h₂.map (p k)).prod := by
    simpa using mixZ_append_mul p h₂ []
  calc ((K : ℝ) ^ 2) * mixZ p h₁ * mixZ p h₂
      = ((K : ℝ) * mixZ p h₁) * ((K : ℝ) * mixZ p h₂) := by ring
    _ = (∑ k, (h₁.map (p k)).prod) * (∑ k, (h₂.map (p k)).prod) := by rw [e2, e3]

/-- **Достаточное условие строгого доминирования бакетов.** Если произведение сумм
превосходит `K`-кратную сумму диагональных произведений, то произведение двух независимых
бакетных смесей строго лучше глобальной смеси: `Z(h₁ ++ h₂) < Z(h₁)·Z(h₂)`. -/
theorem bucket_dominates_global_of_cond {K : ℕ} [NeZero K] (p : Fin K → ℝ → ℝ)
    (hp : ∀ k s, 0 < p k s) (h₁ h₂ : List ℝ)
    (hcond : (K : ℝ) * (∑ k, (h₁.map (p k)).prod * (h₂.map (p k)).prod)
      < (∑ k, (h₁.map (p k)).prod) * (∑ k, (h₂.map (p k)).prod)) :
    mixZ p (h₁ ++ h₂) < mixZ p h₁ * mixZ p h₂ := by
  have hK : (0 : ℝ) < K := cast_K_pos
  have h1 : 0 < mixZ p h₁ := mixZ_pos p hp h₁
  have h2 : 0 < mixZ p h₂ := mixZ_pos p hp h₂
  have hK2 : (K : ℝ) ^ 2 = (K : ℝ) * (K : ℝ) := by ring
  have e1 := mixZ_append_mul p h₁ h₂
  have e2 := mixZ_two_mul p h₁ h₂
  rw [← e1] at hcond
  rw [← e2, hK2, mul_assoc, mul_assoc] at hcond
  exact (mul_lt_mul_iff_of_pos_left hK).mp ((mul_lt_mul_iff_of_pos_left hK).mp hcond)
end Hagi.Probability.BayesMixture
