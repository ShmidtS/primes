/-
Copyright (c) 2026 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/
import Hagi.Model.CEHeldout
import Hagi.Probability.Freedman
import Hagi.Probability.FreedmanFamilyConfidence
import Hagi.Probability.FreedmanHistory
import Hagi.Probability.FreedmanMarkov

/-!
# Марковская доверительная оценка для конечного банка нормированных CE loss

Текущий банк задаёт код каждой модели, а следующее состояние задаёт
категориальную метку.  Это одна специализация при фиксированном терминале
теоремы Фридмана для конечного семейства, а не об обучении и адаптивности.
-/

set_option relaxedAutoImplicit false

namespace Hagi.Model.CEMarkovConfidence

open Hagi.Model.CEHeldout
open Hagi.Probability
open Hagi.Probability.FreedmanFamilyConfidence

/-- Одновременная доверительная оценка при фиксированном терминале для каждого
элемента кодированного банка моделей на заданном марковском законе истории «банк–метка». -/
theorem normalized_bank_freedman_confidence
    {G m : ℕ} {Label : Type} [Fintype Label] [Nonempty Label]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix Label (Fin (5 * G)) ℝ)
    (initial : PMF ((Fin m → JointCode G) × Label))
    (K : ℕ → ((Fin m → JointCode G) × Label) →
      PMF ((Fin m → JointCode G) × Label))
    (T : ℕ) (r V : ℝ) (hr : 0 < r) (hV : 0 ≤ V) :
    1 - 2 * (m : ℝ) * Real.exp (-r ^ 2 / (4 * (V + r))) ≤
      pmfMean (historyLaw initial K T T)
        (fun ω => if ∀ i : Fin m,
          historyCounter (fun k a => pmfMean (K k a)
            (fun (next : (Fin m → JointCode G) × Label) =>
            (normalizedCE (G := G) (V := Label) e X (a.1 i) next.2 -
              pmfMean (K k a)
                (fun (next : (Fin m → JointCode G) × Label) =>
                  normalizedCE (G := G) (V := Label) e X (a.1 i) next.2)) ^ 2)) T T ω ≤ V →
            |historyAdditive (fun k a next =>
              normalizedCE (G := G) (V := Label) e X (a.1 i) next.2 -
                pmfMean (K k a)
                  (fun (next : (Fin m → JointCode G) × Label) =>
                    normalizedCE (G := G) (V := Label) e X (a.1 i) next.2)) T T ω| < r
          then 1 else 0) := by
  classical
  let F : Fin m → ℕ → ((Fin m → JointCode G) × Label) →
      ((Fin m → JointCode G) × Label) → ℝ :=
    fun i _ a next => normalizedCE (G := G) (V := Label) e X (a.1 i) next.2
  let μ : Fin m → ℕ → ((Fin m → JointCode G) × Label) → ℝ :=
    fun i k a => pmfMean (K k a) (F i k a)
  let g : Fin m → ℕ → ((Fin m → JointCode G) × Label) →
      ((Fin m → JointCode G) × Label) → ℝ :=
    fun i k a next => F i k a next - μ i k a
  let v : Fin m → ℕ → ((Fin m → JointCode G) × Label) → ℝ :=
    fun i k a => pmfMean (K k a)
      (fun (next : (Fin m → JointCode G) × Label) =>
        (F i k a next - μ i k a) ^ 2)
  have hμ (i : Fin m) (k : ℕ) (a : (Fin m → JointCode G) × Label) :
      0 ≤ μ i k a ∧ μ i k a ≤ 1 := by
    constructor
    · apply pmfMean_nonneg
      intro next _
      exact (normalizedCE_mem_unit e X (a.1 i) next.2).1
    · calc
        μ i k a ≤ pmfMean (K k a) (fun _ => 1) := by
          apply pmfMean_mono
          intro next _
          exact (normalizedCE_mem_unit e X (a.1 i) next.2).2
        _ = 1 := pmfMean_const _ _
  have hg (i : Fin m) (k : ℕ) (a next : (Fin m → JointCode G) × Label) :
      |g i k a next| ≤ 1 := by
    have hF := normalizedCE_mem_unit e X (a.1 i) next.2
    have hmean := hμ i k a
    rw [abs_le]
    dsimp only [g, F]
    constructor <;> linarith [hF.1, hF.2, hmean.1, hmean.2]
  have hmean (i : Fin m) (k : ℕ) (a : (Fin m → JointCode G) × Label) :
      pmfMean (K k a) (g i k a) = 0 := by
    dsimp only [g]
    rw [pmfMean_sub, pmfMean_const, sub_self]
  have hconf := finite_family_freedman_confidence initial K T
    (Finset.univ : Finset (Fin m)) g v 1 r V (by norm_num) hr hV
    (fun i _ k _ a _ next _ => hg i k a next)
    (fun i _ k _ a _ => hmean i k a)
    (fun _ _ _ _ _ _ => le_rfl)
  simpa only [Finset.card_univ, Fintype.card_fin, one_mul, v, g, μ, F,
    Finset.mem_univ, forall_const] using hconf

/-- Одновременная доверительная оценка при фиксированном терминале для сырого CE
каждого элемента кодированного банка моделей на заданной истории «банк–метка». -/
theorem raw_bank_freedman_confidence
    {G m : ℕ} {Label : Type} [Fintype Label] [Nonempty Label]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix Label (Fin (5 * G)) ℝ)
    (initial : PMF ((Fin m → JointCode G) × Label))
    (K : ℕ → ((Fin m → JointCode G) × Label) →
      PMF ((Fin m → JointCode G) × Label))
    (T : ℕ) (r V : ℝ) (hr : 0 < r) (hV : 0 ≤ V) :
    1 - 2 * (m : ℝ) * Real.exp (-r ^ 2 / (4 * (V + ceBound X * r))) ≤
      pmfMean (historyLaw initial K T T)
        (fun ω => if ∀ i : Fin m,
          historyCounter (fun k a => pmfMean (K k a)
            (fun (next : (Fin m → JointCode G) × Label) =>
            (Hagi.ceOneHot next.2 (ceLogits X (decodeJoint e (a.1 i))) -
              pmfMean (K k a)
                (fun (next : (Fin m → JointCode G) × Label) =>
                  Hagi.ceOneHot next.2 (ceLogits X (decodeJoint e (a.1 i))))) ^ 2)) T T ω ≤ V →
            |historyAdditive (fun k a next =>
              Hagi.ceOneHot next.2 (ceLogits X (decodeJoint e (a.1 i))) -
                pmfMean (K k a)
                  (fun (next : (Fin m → JointCode G) × Label) =>
                    Hagi.ceOneHot next.2 (ceLogits X (decodeJoint e (a.1 i))))) T T ω| < r
          then 1 else 0) := by
  classical
  let B := ceBound X
  have hB : 0 < B := ceBound_pos X
  let F : Fin m → ℕ → ((Fin m → JointCode G) × Label) →
      ((Fin m → JointCode G) × Label) → ℝ :=
    fun i _ a next => Hagi.ceOneHot next.2 (ceLogits X (decodeJoint e (a.1 i)))
  let FN : Fin m → ℕ → ((Fin m → JointCode G) × Label) →
      ((Fin m → JointCode G) × Label) → ℝ :=
    fun i _ a next => normalizedCE (G := G) (V := Label) e X (a.1 i) next.2
  let μ : Fin m → ℕ → ((Fin m → JointCode G) × Label) → ℝ :=
    fun i k a => pmfMean (K k a) (F i k a)
  let μN : Fin m → ℕ → ((Fin m → JointCode G) × Label) → ℝ :=
    fun i k a => pmfMean (K k a) (FN i k a)
  let g : Fin m → ℕ → ((Fin m → JointCode G) × Label) →
      ((Fin m → JointCode G) × Label) → ℝ :=
    fun i k a next => F i k a next - μ i k a
  let gN : Fin m → ℕ → ((Fin m → JointCode G) × Label) →
      ((Fin m → JointCode G) × Label) → ℝ :=
    fun i k a next => FN i k a next - μN i k a
  let v : Fin m → ℕ → ((Fin m → JointCode G) × Label) → ℝ :=
    fun i k a => pmfMean (K k a) (fun next => (g i k a next) ^ 2)
  let vN : Fin m → ℕ → ((Fin m → JointCode G) × Label) → ℝ :=
    fun i k a => pmfMean (K k a) (fun next => (gN i k a next) ^ 2)
  have hF (i : Fin m) (k : ℕ) (a next : (Fin m → JointCode G) × Label) :
      F i k a next = B * FN i k a next := by
    dsimp only [F, FN, B, normalizedCE]
    exact (mul_div_cancel₀ _ hB.ne').symm
  have hμ (i : Fin m) (k : ℕ) (a : (Fin m → JointCode G) × Label) :
      μ i k a = B * μN i k a := by
    dsimp only [μ, μN]
    calc
      pmfMean (K k a) (F i k a) =
          pmfMean (K k a) (fun next => B * FN i k a next) :=
        pmfMean_congr _ (fun next _ => hF i k a next)
      _ = B * pmfMean (K k a) (FN i k a) := pmfMean_const_mul _ _ _
  have hg (i : Fin m) (k : ℕ) (a next : (Fin m → JointCode G) × Label) :
      g i k a next = B * gN i k a next := by
    dsimp only [g, gN]
    rw [hF i k a next, hμ i k a]
    ring
  have hv (i : Fin m) (k : ℕ) (a : (Fin m → JointCode G) × Label) :
      v i k a = B ^ 2 * vN i k a := by
    dsimp only [v, vN]
    calc
      pmfMean (K k a) (fun next => (g i k a next) ^ 2) =
          pmfMean (K k a) (fun next => B ^ 2 * (gN i k a next) ^ 2) :=
        pmfMean_congr _ (fun next _ => by rw [hg]; ring)
      _ = B ^ 2 * pmfMean (K k a) (fun next => (gN i k a next) ^ 2) :=
        pmfMean_const_mul _ _ _
  have hcounter (i : Fin m) (ω : History ((Fin m → JointCode G) × Label) T) :
      historyCounter (v i) T T ω = B ^ 2 * historyCounter (vN i) T T ω := by
    unfold historyCounter
    simp_rw [hv]
    rw [Finset.mul_sum]
  have hadditive (i : Fin m) (ω : History ((Fin m → JointCode G) × Label) T) :
      historyAdditive (g i) T T ω = B * historyAdditive (gN i) T T ω := by
    unfold historyAdditive
    simp_rw [hg]
    rw [Finset.mul_sum]
  have hguard (i : Fin m) (ω : History ((Fin m → JointCode G) × Label) T) :
      historyCounter (v i) T T ω ≤ V ↔ historyCounter (vN i) T T ω ≤ V / B ^ 2 := by
    rw [hcounter, le_div_iff₀ (sq_pos_of_pos hB)]
    constructor <;> intro h <;> simpa only [mul_comm] using h
  have herror (i : Fin m) (ω : History ((Fin m → JointCode G) × Label) T) :
      |historyAdditive (g i) T T ω| < r ↔
        |historyAdditive (gN i) T T ω| < r / B := by
    rw [hadditive, abs_mul, abs_of_pos hB, lt_div_iff₀ hB]
    simp only [mul_comm]
  have hgood (ω : History ((Fin m → JointCode G) × Label) T) :
      (∀ i : Fin m, historyCounter (v i) T T ω ≤ V →
        |historyAdditive (g i) T T ω| < r) ↔
      (∀ i : Fin m, historyCounter (vN i) T T ω ≤ V / B ^ 2 →
        |historyAdditive (gN i) T T ω| < r / B) := by
    constructor
    · intro h i hi
      exact (herror i ω).mp (h i ((hguard i ω).mpr hi))
    · intro h i hi
      exact (herror i ω).mpr (h i ((hguard i ω).mp hi))
  have hconf := normalized_bank_freedman_confidence (G := G) (m := m) e X initial K T
    (r / B) (V / B ^ 2) (div_pos hr hB) (div_nonneg hV (sq_nonneg B))
  change 1 - 2 * (m : ℝ) * Real.exp (-(r / B) ^ 2 / (4 * (V / B ^ 2 + r / B))) ≤
    pmfMean (historyLaw initial K T T)
      (fun ω => if ∀ i : Fin m, historyCounter (vN i) T T ω ≤ V / B ^ 2 →
        |historyAdditive (gN i) T T ω| < r / B then 1 else 0) at hconf
  have hexponent : -(r / B) ^ 2 / (4 * (V / B ^ 2 + r / B)) =
      -r ^ 2 / (4 * (V + B * r)) := by
    field_simp [hB.ne']
  rw [hexponent] at hconf
  have hraw : 1 - 2 * (m : ℝ) * Real.exp (-r ^ 2 / (4 * (V + B * r))) ≤
      pmfMean (historyLaw initial K T T)
        (fun ω => if ∀ i : Fin m, historyCounter (v i) T T ω ≤ V →
          |historyAdditive (g i) T T ω| < r then 1 else 0) := by
    refine hconf.trans_eq ?_
    apply congrArg (pmfMean (historyLaw initial K T T))
    funext ω
    exact if_congr (hgood ω).symm rfl rfl
  simpa only [v, g, μ, F, B] using hraw


/-- На охраняемом одновременном событии Good строго наблюдаемый разрыв
сырого CE «базовая минус выбранная» даёт строго положительный разрыв
условных средних сырого CE для реального конечного кодированного банка моделей. -/
theorem raw_bank_selected_conditional_ce_gap_pos_of_good
    {G m : ℕ} {Label : Type} [Fintype Label] [Nonempty Label]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix Label (Fin (5 * G)) ℝ)
    (K : ℕ → ((Fin m → JointCode G) × Label) →
      PMF ((Fin m → JointCode G) × Label))
    (T : ℕ) (b : Fin m)
    (σ : History ((Fin m → JointCode G) × Label) T → Fin m)
    (r V : ℝ) (ω : History ((Fin m → JointCode G) × Label) T)
    (hGood : ∀ i : Fin m,
      historyCounter (fun k a => pmfMean (K k a)
        (fun next => (Hagi.ceOneHot next.2
          (ceLogits X (decodeJoint e (a.1 i))) -
            pmfMean (K k a) (fun next => Hagi.ceOneHot next.2
              (ceLogits X (decodeJoint e (a.1 i))))) ^ 2)) T T ω ≤ V →
        |historyAdditive (fun k a next =>
          Hagi.ceOneHot next.2 (ceLogits X (decodeJoint e (a.1 i))) -
            pmfMean (K k a) (fun next => Hagi.ceOneHot next.2
              (ceLogits X (decodeJoint e (a.1 i))))) T T ω| < r)
    (hbv : historyCounter (fun k a => pmfMean (K k a)
      (fun next => (Hagi.ceOneHot next.2
        (ceLogits X (decodeJoint e (a.1 b))) -
          pmfMean (K k a) (fun next => Hagi.ceOneHot next.2
            (ceLogits X (decodeJoint e (a.1 b))))) ^ 2)) T T ω ≤ V)
    (hσv : historyCounter (fun k a => pmfMean (K k a)
      (fun next => (Hagi.ceOneHot next.2
        (ceLogits X (decodeJoint e (a.1 (σ ω)))) -
          pmfMean (K k a) (fun next => Hagi.ceOneHot next.2
            (ceLogits X (decodeJoint e (a.1 (σ ω)))))) ^ 2)) T T ω ≤ V)
    (hobs : 2 * r <
      historyAdditive (fun _k a next => Hagi.ceOneHot next.2
        (ceLogits X (decodeJoint e (a.1 b)))) T T ω -
      historyAdditive (fun _k a next => Hagi.ceOneHot next.2
        (ceLogits X (decodeJoint e (a.1 (σ ω))))) T T ω) :
    0 < historyAdditive (fun k a _ => pmfMean (K k a)
      (fun next => Hagi.ceOneHot next.2
        (ceLogits X (decodeJoint e (a.1 b))))) T T ω -
      historyAdditive (fun k a _ => pmfMean (K k a)
        (fun next => Hagi.ceOneHot next.2
          (ceLogits X (decodeJoint e (a.1 (σ ω)))))) T T ω := by
  let F : Fin m → ℕ → ((Fin m → JointCode G) × Label) →
      ((Fin m → JointCode G) × Label) → ℝ :=
    fun i _ a next => Hagi.ceOneHot next.2 (ceLogits X (decodeJoint e (a.1 i)))
  let μ : Fin m → ℕ → ((Fin m → JointCode G) × Label) → ℝ :=
    fun i k a => pmfMean (K k a) (F i k a)
  let g : Fin m → ℕ → ((Fin m → JointCode G) × Label) →
      ((Fin m → JointCode G) × Label) → ℝ :=
    fun i k a next => F i k a next - μ i k a
  let v : Fin m → ℕ → ((Fin m → JointCode G) × Label) → ℝ :=
    fun i k a => pmfMean (K k a)
      (fun next => (F i k a next - μ i k a) ^ 2)
  have hgood : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      historyCounter (v i) T T ω ≤ V →
        |historyAdditive (fun k a next =>
          F i (k + 1) a next - pmfMean (K k a)
            (fun next => F i (k + 1) a next)) T T ω| < r := by
    intro i _ hi
    have hraw : |historyAdditive (g i) T T ω| < r := by
      exact hGood i (by simpa only [v, μ, F] using hi)
    simpa only [g, μ, F] using hraw
  have hgap := finite_family_selected_conditional_gap_pos_of_good
    K T (Finset.univ : Finset (Fin m)) F v b σ r V ω
    (Finset.mem_univ b) (Finset.mem_univ (σ ω)) hgood
    (by simpa only [v, μ, F] using hbv)
    (by simpa only [v, μ, F] using hσv)
    (by simpa only [F] using hobs)
  simpa only [F] using hgap

end Hagi.Model.CEMarkovConfidence

/-!
# Доверительная оценка Фридмана для сырого банка на конечных префиксах

Конечное объединение точных приращений CE с условными моментами на одном
ограниченном законе истории. Это статистическая уверенность, а не прогресс обучения.
-/

set_option relaxedAutoImplicit false

namespace Hagi.Model.CEMarkovMaximalConfidence

open Hagi.Model.CEHeldout
open Hagi.Probability
open scoped BigOperators

/-- Одновременная по префиксам доверительная оценка: конечный банк, горизонт;
центрированные приращения сырой декодированной перекрёстной энтропии на заданном законе истории. -/
theorem raw_bank_freedman_maximal_confidence
    {G m : ℕ} {Label : Type} [Fintype Label] [Nonempty Label]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix Label (Fin (5 * G)) ℝ)
    (initial : PMF ((Fin m → JointCode G) × Label))
    (K : ℕ → ((Fin m → JointCode G) × Label) →
      PMF ((Fin m → JointCode G) × Label))
    (T : ℕ) (r V : ℝ) (hr : 0 < r) (hV : 0 ≤ V) :
    1 - 2 * (m : ℝ) * ((T : ℝ) + 1) * Real.exp (-r ^ 2 / (4 * (V + ceBound X * r))) ≤
      pmfMean (historyLaw initial K T T)
        (fun ω => if ∀ i : Fin m, ∀ j ≤ T,
          historyCounter (fun k a => pmfMean (K k a)
            (fun (next : (Fin m → JointCode G) × Label) =>
            (Hagi.ceOneHot next.2 (ceLogits X (decodeJoint e (a.1 i))) -
              pmfMean (K k a)
                (fun (next : (Fin m → JointCode G) × Label) =>
                  Hagi.ceOneHot next.2 (ceLogits X (decodeJoint e (a.1 i))))) ^ 2)) T j ω ≤ V →
            |historyAdditive (fun k a next =>
              Hagi.ceOneHot next.2 (ceLogits X (decodeJoint e (a.1 i))) -
                pmfMean (K k a)
                  (fun (next : (Fin m → JointCode G) × Label) =>
                    Hagi.ceOneHot next.2 (ceLogits X (decodeJoint e (a.1 i))))) T j ω| < r
          then 1 else 0) := by
  classical
  let F : Fin m → ℕ → ((Fin m → JointCode G) × Label) →
      ((Fin m → JointCode G) × Label) → ℝ :=
    fun i _ a next => Hagi.ceOneHot next.2 (ceLogits X (decodeJoint e (a.1 i)))
  let μ : Fin m → ℕ → ((Fin m → JointCode G) × Label) → ℝ :=
    fun i k a => pmfMean (K k a) (F i k a)
  let g : Fin m → ℕ → ((Fin m → JointCode G) × Label) →
      ((Fin m → JointCode G) × Label) → ℝ :=
    fun i k a next => F i k a next - μ i k a
  let v : Fin m → ℕ → ((Fin m → JointCode G) × Label) → ℝ :=
    fun i k a => pmfMean (K k a) (fun next => (g i k a next) ^ 2)
  have hF_nonneg (i : Fin m) (k : ℕ) (a next : (Fin m → JointCode G) × Label) :
      0 ≤ F i k a next := by
    dsimp only [F]
    exact ceOneHot_nonneg _ _
  have hF_upper (i : Fin m) (k : ℕ) (a next : (Fin m → JointCode G) × Label) :
      F i k a next ≤ ceBound X := by
    dsimp only [F]
    exact ceOneHot_decodeJoint_le_ceBound e X next.2 (a.1 i)
  have hμ (i : Fin m) (k : ℕ) (a : (Fin m → JointCode G) × Label) :
      0 ≤ μ i k a ∧ μ i k a ≤ ceBound X := by
    constructor
    · apply pmfMean_nonneg
      intro next _
      exact hF_nonneg i k a next
    · calc
        μ i k a ≤ pmfMean (K k a) (fun _ => ceBound X) := by
          apply pmfMean_mono
          intro next _
          exact hF_upper i k a next
        _ = ceBound X := pmfMean_const _ _
  have hc : 0 < ceBound X := ceBound_pos X
  have hg (i : Fin m) (k : ℕ) (a next : (Fin m → JointCode G) × Label) :
      |g i k a next| ≤ ceBound X := by
    have hFlo := hF_nonneg i k a next
    have hFhi := hF_upper i k a next
    have hmean := hμ i k a
    rw [abs_le]
    dsimp only [g]
    constructor <;> linarith [hFlo, hFhi, hmean.1, hmean.2, hc.le]
  have hmean (i : Fin m) (k : ℕ) (a : (Fin m → JointCode G) × Label) :
      pmfMean (K k a) (g i k a) = 0 := by
    dsimp only [g]
    rw [pmfMean_sub, pmfMean_const, sub_self]
  have htail (i : Fin m) :
      pmfMean (historyLaw initial K T T)
        (fun ω => if ∃ j ≤ T, r ≤ |historyAdditive (g i) T j ω| ∧
          historyCounter (v i) T j ω ≤ V then 1 else 0) ≤
        2 * ((T : ℝ) + 1) * Real.exp (-r ^ 2 / (4 * (V + ceBound X * r))) := by
    exact history_additive_freedman_two_sided initial K (g i) (v i) T
      (ceBound X) hc
      (fun k _ a _ next _ => hg i k a next)
      (fun k _ a _ => hmean i k a)
      (fun _ _ _ _ => le_rfl) r V hr hV
  have hunion := pmfMean_event_union (historyLaw initial K T T)
    (Finset.univ : Finset (Fin m))
    (fun i ω => ∃ j ≤ T, r ≤ |historyAdditive (g i) T j ω| ∧
      historyCounter (v i) T j ω ≤ V)
  have hsum : (∑ i ∈ (Finset.univ : Finset (Fin m)),
      pmfMean (historyLaw initial K T T)
        (fun ω => if ∃ j ≤ T, r ≤ |historyAdditive (g i) T j ω| ∧
          historyCounter (v i) T j ω ≤ V then 1 else 0)) ≤
      2 * (m : ℝ) * ((T : ℝ) + 1) * Real.exp (-r ^ 2 / (4 * (V + ceBound X * r))) := by
    calc
      _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin m)),
          2 * ((T : ℝ) + 1) * Real.exp (-r ^ 2 / (4 * (V + ceBound X * r))) :=
        Finset.sum_le_sum (fun i hi => htail i)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hbad : pmfMean (historyLaw initial K T T)
      (fun ω => if ∃ i : Fin m, ∃ j ≤ T, r ≤ |historyAdditive (g i) T j ω| ∧
        historyCounter (v i) T j ω ≤ V then 1 else 0) ≤
      2 * (m : ℝ) * ((T : ℝ) + 1) * Real.exp (-r ^ 2 / (4 * (V + ceBound X * r))) := by
    apply le_trans ?_ hsum
    convert hunion using 1
    · apply congrArg (pmfMean (historyLaw initial K T T))
      funext ω
      simp only [Finset.mem_univ, true_and]
    · apply Finset.sum_congr rfl
      intro i _
      apply congrArg (pmfMean (historyLaw initial K T T))
      funext ω
      split_ifs <;> rfl
  have hcompl (ω : History ((Fin m → JointCode G) × Label) T) :
      (∀ i : Fin m, ∀ j ≤ T, historyCounter (v i) T j ω ≤ V →
        |historyAdditive (g i) T j ω| < r) ↔
      ¬(∃ i : Fin m, ∃ j ≤ T, r ≤ |historyAdditive (g i) T j ω| ∧
        historyCounter (v i) T j ω ≤ V) := by
    constructor
    · intro hgood ⟨i, j, hj, hradius, hcounter⟩
      exact (not_lt_of_ge hradius) (hgood i j hj hcounter)
    · intro hgood i j hj hcounter
      by_contra hradius
      exact hgood ⟨i, j, hj, le_of_not_gt hradius, hcounter⟩
  have hgoodMean : pmfMean (historyLaw initial K T T)
      (fun ω => if ∀ i : Fin m, ∀ j ≤ T, historyCounter (v i) T j ω ≤ V →
        |historyAdditive (g i) T j ω| < r then 1 else 0) =
      1 - pmfMean (historyLaw initial K T T)
        (fun ω => if ∃ i : Fin m, ∃ j ≤ T, r ≤ |historyAdditive (g i) T j ω| ∧
          historyCounter (v i) T j ω ≤ V then 1 else 0) := by
    calc
      _ = pmfMean (historyLaw initial K T T)
          (fun ω => (1 : ℝ) - (if ∃ i : Fin m, ∃ j ≤ T,
            r ≤ |historyAdditive (g i) T j ω| ∧
              historyCounter (v i) T j ω ≤ V then 1 else 0)) := by
        apply pmfMean_congr
        intro ω _
        by_cases hB : ∃ i : Fin m, ∃ j ≤ T, r ≤ |historyAdditive (g i) T j ω| ∧
          historyCounter (v i) T j ω ≤ V
        · have hG : ¬(∀ i : Fin m, ∀ j ≤ T, historyCounter (v i) T j ω ≤ V →
            |historyAdditive (g i) T j ω| < r) := fun h => (hcompl ω).mp h hB
          rw [ite_eq_right hG, ite_eq_left hB]
          norm_num
        · have hG : (∀ i : Fin m, ∀ j ≤ T, historyCounter (v i) T j ω ≤ V →
            |historyAdditive (g i) T j ω| < r) := (hcompl ω).mpr hB
          rw [ite_eq_left hG, ite_eq_right hB]
          norm_num
      _ = pmfMean (historyLaw initial K T T) (fun _ => (1 : ℝ)) -
          pmfMean (historyLaw initial K T T)
            (fun ω => if ∃ i : Fin m, ∃ j ≤ T, r ≤ |historyAdditive (g i) T j ω| ∧
              historyCounter (v i) T j ω ≤ V then 1 else 0) :=
        pmfMean_sub _ _ _
      _ = _ := by rw [pmfMean_const]
  have hfinal : 1 - 2 * (m : ℝ) * ((T : ℝ) + 1) *
      Real.exp (-r ^ 2 / (4 * (V + ceBound X * r))) ≤
      pmfMean (historyLaw initial K T T)
        (fun ω => if ∀ i : Fin m, ∀ j ≤ T, historyCounter (v i) T j ω ≤ V →
          |historyAdditive (g i) T j ω| < r then 1 else 0) := by
    rw [hgoodMean]
    linarith
  simpa only [v, g, μ, F] using hfinal

end Hagi.Model.CEMarkovMaximalConfidence

/-! Прямая алгебра конечных префиксов для ограниченного разрыва сырого CE. -/

set_option relaxedAutoImplicit false

namespace Hagi.Model.CEMarkovSelectedPrefix

open Hagi.Model.CEHeldout
open Hagi.Probability

/-- На охраняемом событии префикса строгий наблюдаемый сырой разрыв даёт
строгий разрыв условных средних для явно выбранного ограниченного префикса. -/
theorem raw_bank_selected_prefix_conditional_ce_gap_pos_of_good
    {G m : ℕ} {Label : Type} [Fintype Label] [Nonempty Label]
    (e : (Fin G × Fin 5) ≃ Fin (5 * G))
    (X : Matrix Label (Fin (5 * G)) ℝ)
    (K : ℕ → ((Fin m → JointCode G) × Label) →
      PMF ((Fin m → JointCode G) × Label))
    (T : ℕ) (b : Fin m)
    (σ : History ((Fin m → JointCode G) × Label) T → Fin m)
    (τ : History ((Fin m → JointCode G) × Label) T → ℕ)
    (r V : ℝ) (ω : History ((Fin m → JointCode G) × Label) T)
    (hGood : ∀ i : Fin m, ∀ j ≤ T,
      historyCounter (fun k a => pmfMean (K k a)
        (fun next => (Hagi.ceOneHot next.2
          (ceLogits X (decodeJoint e (a.1 i))) -
            pmfMean (K k a) (fun next => Hagi.ceOneHot next.2
              (ceLogits X (decodeJoint e (a.1 i))))) ^ 2))
          T j ω ≤ V →
        |historyAdditive (fun k a next =>
          Hagi.ceOneHot next.2 (ceLogits X (decodeJoint e (a.1 i))) -
            pmfMean (K k a) (fun next => Hagi.ceOneHot next.2
              (ceLogits X (decodeJoint e (a.1 i))))) T j ω| < r)
    (hτ : ∀ ω, τ ω ≤ T)
    (hbv : historyCounter (fun k a => pmfMean (K k a)
      (fun next => (Hagi.ceOneHot next.2
        (ceLogits X (decodeJoint e (a.1 b))) -
          pmfMean (K k a) (fun next => Hagi.ceOneHot next.2
            (ceLogits X (decodeJoint e (a.1 b))))) ^ 2))
        T (τ ω) ω ≤ V)
    (hσv : historyCounter (fun k a => pmfMean (K k a)
      (fun next => (Hagi.ceOneHot next.2
        (ceLogits X (decodeJoint e (a.1 (σ ω)))) -
          pmfMean (K k a) (fun next => Hagi.ceOneHot next.2
            (ceLogits X (decodeJoint e (a.1 (σ ω)))))) ^ 2))
        T (τ ω) ω ≤ V)
    (hobs : 2 * r <
      historyAdditive (fun _k a next => Hagi.ceOneHot next.2
        (ceLogits X (decodeJoint e (a.1 b)))) T (τ ω) ω -
      historyAdditive (fun _k a next => Hagi.ceOneHot next.2
        (ceLogits X (decodeJoint e (a.1 (σ ω))))) T (τ ω) ω) :
    0 < historyAdditive (fun k a _ => pmfMean (K k a)
      (fun next => Hagi.ceOneHot next.2
        (ceLogits X (decodeJoint e (a.1 b))))) T (τ ω) ω -
      historyAdditive (fun k a _ => pmfMean (K k a)
        (fun next => Hagi.ceOneHot next.2
          (ceLogits X (decodeJoint e (a.1 (σ ω)))))) T (τ ω) ω := by
  classical
  let F : Fin m → ℕ → ((Fin m → JointCode G) × Label) →
      ((Fin m → JointCode G) × Label) → ℝ :=
    fun i _ a next => Hagi.ceOneHot next.2 (ceLogits X (decodeJoint e (a.1 i)))
  let μ : Fin m → ℕ → ((Fin m → JointCode G) × Label) → ℝ :=
    fun i k a => pmfMean (K k a) (F i k a)
  let g : Fin m → ℕ → ((Fin m → JointCode G) × Label) →
      ((Fin m → JointCode G) × Label) → ℝ :=
    fun i k a next => F i k a next - μ i k a
  let v : Fin m → ℕ → ((Fin m → JointCode G) × Label) → ℝ :=
    fun i k a => pmfMean (K k a) (fun next => (g i k a next) ^ 2)
  have hgood (i : Fin m) :
      historyCounter (v i) T (τ ω) ω ≤ V →
        |historyAdditive (g i) T (τ ω) ω| < r := by
    intro hi
    exact hGood i (τ ω) (hτ ω) (by simpa only [v, g, μ, F] using hi)
  have hbv' : historyCounter (v b) T (τ ω) ω ≤ V := by
    simpa only [v, g, μ, F] using hbv
  have hσv' : historyCounter (v (σ ω)) T (τ ω) ω ≤ V := by
    simpa only [v, g, μ, F] using hσv
  have hbc := abs_lt.mp (hgood b hbv')
  have hσc := abs_lt.mp (hgood (σ ω) hσv')
  have hsplit (i : Fin m) :
      historyAdditive (fun k a next => F i (k + 1) a next) T (τ ω) ω =
        historyAdditive (g i) T (τ ω) ω +
          historyAdditive (fun k a _ => μ i k a) T (τ ω) ω := by
    unfold historyAdditive
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    dsimp only [g, F]
    ring
  have hobs' : 2 * r <
      historyAdditive (fun k a next => F b (k + 1) a next) T (τ ω) ω -
        historyAdditive (fun k a next => F (σ ω) (k + 1) a next) T (τ ω) ω := by
    simpa only [F] using hobs
  change 0 < historyAdditive (fun k a _ => μ b k a) T (τ ω) ω -
    historyAdditive (fun k a _ => μ (σ ω) k a) T (τ ω) ω
  rw [hsplit b, hsplit (σ ω)] at hobs'
  linarith

end Hagi.Model.CEMarkovSelectedPrefix
