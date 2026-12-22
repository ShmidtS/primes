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

end Hagi.Probability.BayesMixture
