import Hagi.Probability.Azuma
import Hagi.Probability.CertifiedEstimator

/-!
# DiscreteVille — Ville/Doob для произведения iid в конечном носителе

Без Measure/Filtration: процесс L_t(ω) = ∏_{i<t} e^{X(ω_i)} на `Fin t → V`,
E_q e^X ≤ 1. Остановленный процесс S_t (заморозка при первом L_t ≥ a) —
супермартингал: E[S_{t+1}] ≤ E[S_t]; отсюда P[∃ t ≤ n, L_t ≥ a] ≤ 1/a
(Doob max / Ville) — anytime-граница без log T (в отличие от union bound).
Остановленный процесс с явным флагом — супермартингал (E[S_{t+1}] ≤ E[S_t]),
отсюда Ville: P[∃t ≤ n: L_t ≥ a] ≤ 1/a. Потребитель: AnytimeHoldoutStop.
-/

set_option relaxedAutoImplicit false

namespace Hagi.Probability.DiscreteVille

open Hagi.Probability
open scoped Classical

variable {V : Type} [Fintype V] [Nonempty V]

/-- Произведение экспонент: L_0 = 1, L_{t+1}(ω) = L_t(префикс)·e^{X(последний)}. -/
noncomputable def L (X : V → ℝ) : ∀ t : ℕ, (Fin t → V) → ℝ
  | 0, _ => 1
  | (t + 1), ω => L X t (fun j => ω j.castSucc) * Real.exp (X (ω (Fin.last t)))

/-- Процесс L неотрицателен. -/
theorem L_nonneg (X : V → ℝ) : ∀ (t : ℕ) (ω : Fin t → V), 0 ≤ L X t ω := by
  intro t ω
  induction t with
  | zero => simp [L]
  | succ t ih => simp only [L]; exact mul_nonneg (ih _) (Real.exp_pos _).le

/-! ### Явный флаг остановки (чистая конструкция) -/

/-- Остановленный процесс с явным флагом: значение замораживается, как только
флаг поднят или L_t достигла a. -/
noncomputable def stopped (X : V → ℝ) (a : ℝ) : ∀ t : ℕ, (Fin t → V) → ℝ × Bool
  | 0, _ => (1, false)
  | (t + 1), ω =>
      if (stopped X a t (fun j => ω j.castSucc)).2 ∨ a ≤ L X t (fun j => ω j.castSucc)
      then ((stopped X a t (fun j => ω j.castSucc)).1, true)
      else (L X (t + 1) ω, false)

/-- Событие «порог достигнут»: поднялся флаг. -/
def hit (X : V → ℝ) (a : ℝ) (t : ℕ) (ω : Fin t → V) : Prop := (stopped X a t ω).2 = true

/-- Поднявшись, флаг не опускается, и значение с этого момента ≥ a и постоянно. -/
theorem stopped_flag_monotone (X : V → ℝ) (a : ℝ) :
    ∀ (t : ℕ) (ω : Fin (t + 1) → V),
      (stopped X a t (fun j => ω j.castSucc)).2 = true →
        stopped X a (t + 1) ω = ((stopped X a t (fun j => ω j.castSucc)).1, true) := by
  intro t ω h
  simp only [stopped, if_pos (Or.inl h)]

/-- Флаг опущен ⇔ процесс ещё не останавливался: значение равно L_t. -/
theorem stopped_unstopped_eq_L (X : V → ℝ) (a : ℝ) :
    ∀ (t : ℕ) (ω : Fin t → V), (stopped X a t ω).2 = false → stopped X a t ω = (L X t ω, false) := by
  intro t
  induction t with
  | zero => intro _ _; rfl
  | succ t ih =>
      intro ω h
      simp only [hit, stopped] at h
      by_cases hd : (stopped X a t (fun j => ω j.castSucc)).2 ∨ a ≤ L X t (fun j => ω j.castSucc)
      · rw [if_pos hd] at h; simp at h
      · simp only [stopped, if_neg hd] at h ⊢

/-- Как только флаг поднят, значение ≥ a (индукция по моменту поднятия). -/
theorem stopped_val_ge (X : V → ℝ) (a : ℝ) :
    ∀ (t : ℕ) (ω : Fin t → V), hit X a t ω → a ≤ (stopped X a t ω).1 := by
  intro t
  induction t with
  | zero => intro ω h; simp [hit, stopped] at h
  | succ t ih =>
      intro ω h
      simp only [hit, stopped] at h
      by_cases hd : (stopped X a t (fun j => ω j.castSucc)).2 ∨ a ≤ L X t (fun j => ω j.castSucc)
      · simp only [stopped, if_pos hd]
        by_cases hp : (stopped X a t (fun j => ω j.castSucc)).2 = true
        · exact ih _ hp
        · have hL : a ≤ L X t (fun j => ω j.castSucc) := hd.resolve_left hp
          have hSL : stopped X a t (fun j => ω j.castSucc) = (L X t (fun j => ω j.castSucc), false) :=
            stopped_unstopped_eq_L X a t _ (Bool.not_eq_true _ |>.mp hp)
          rw [hSL]; exact hL
      · simp only [stopped, if_neg hd] at h ⊢
        exact absurd h (by simp)

/-- Супермартингальный шаг для значения остановленного процесса. -/
theorem stopped_exp_nonincreasing (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (X : V → ℝ) (a : ℝ) (hX : ∑ v, q v * Real.exp (X v) ≤ 1) (t : ℕ) :
    prodE (fun _ : Fin (t + 1) => q) (fun ω => (stopped X a (t + 1) ω).1)
      ≤ prodE (fun _ : Fin t => q) (fun ω => (stopped X a t ω).1) := by
  classical
  have hsnoc := prodE_snoc (fun _ : Fin (t + 1) => q) (fun ω => (stopped X a (t + 1) ω).1)
  rw [hsnoc]
  have hLnn : ∀ (t : ℕ) (ω : Fin t → V), 0 ≤ L X t ω := by
    intro t ω; induction t with
    | zero => simp [L]
    | succ t ih => simp only [L]; exact mul_nonneg (ih _) (Real.exp_pos _).le
  have hSnn : ∀ (t : ℕ) (ω : Fin t → V), 0 ≤ (stopped X a t ω).1 := by
    intro t
    induction t with
    | zero => intro _; simp [stopped]
    | succ t ih =>
        intro ω; simp only [stopped]; split
        · exact ih _
        · exact hLnn _ _
  have hstep : ∀ ω : Fin t → V,
      (∑ x, q x * (stopped X a (t + 1) (Fin.snoc (α := fun _ => V) ω x)).1)
        ≤ (stopped X a t ω).1 := by
    intro ω
    by_cases h : (stopped X a t ω).2 ∨ a ≤ L X t ω
    · have e : ∀ x, (stopped X a (t + 1) (Fin.snoc (α := fun _ => V) ω x)).1 = (stopped X a t ω).1 := by
        intro x
        have hpref : (fun j : Fin t => Fin.snoc (α := fun _ => V) ω x j.castSucc) = ω := by funext j; simp
        simp only [stopped, Fin.snoc_castSucc, hpref]; rw [if_pos h]
      simp only [e, ← Finset.sum_mul, hq1, one_mul, le_refl]
    · have hS : stopped X a t ω = (L X t ω, false) :=
        stopped_unstopped_eq_L X a t ω (Bool.not_eq_true _ |>.mp (not_or.mp h).1)
      have e : ∀ x, (stopped X a (t + 1) (Fin.snoc (α := fun _ => V) ω x)).1 = L X t ω * Real.exp (X x) := by
        intro x
        have hpref : (fun j : Fin t => Fin.snoc (α := fun _ => V) ω x j.castSucc) = ω := by funext j; simp
        simp only [stopped, Fin.snoc_castSucc, hpref]
        rw [if_neg h, L, Fin.snoc_last, hpref]
      have e2 : ∑ x, q x * (L X t ω * Real.exp (X x)) = L X t ω * ∑ x, q x * Real.exp (X x) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      rw [Finset.sum_congr rfl (fun x _ => by rw [e x]), e2, hS]
      calc L X t ω * ∑ x, q x * Real.exp (X x) ≤ L X t ω * 1 := mul_le_mul_of_nonneg_left hX (hLnn t ω)
        _ = L X t ω := mul_one _
  calc (∑ pref : Fin t → V, (∏ i, q (pref i)) * ∑ x, q x * (stopped X a (t + 1) (Fin.snoc (α := fun _ => V) pref x)).1)
      ≤ ∑ pref : Fin t → V, (∏ i, q (pref i)) * (stopped X a t pref).1 :=
        Finset.sum_le_sum fun pref _ => mul_le_mul_of_nonneg_left (hstep pref)
          (Finset.prod_nonneg fun i _ => hq0 _)
    _ = prodE (fun _ : Fin t => q) (fun ω => (stopped X a t ω).1) := rfl

/-- Ville/Doob: P[флаг поднят к n] ≤ 1/a при a > 0 — anytime-граница без log n. -/
theorem ville_stopped (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (X : V → ℝ) (hX : ∑ v, q v * Real.exp (X v) ≤ 1) (a : ℝ) (ha : 0 < a) (n : ℕ) :
    prodPq (fun _ : Fin n => q) (fun ω => hit X a n ω) ≤ 1 / a := by
  classical
  have hE : prodE (fun _ : Fin n => q) (fun ω => (stopped X a n ω).1) ≤ 1 := by
    induction n with
    | zero => simp [prodE, prodDens, stopped]
    | succ n ih => exact (stopped_exp_nonincreasing q hq0 hq1 X a hX n).trans ih
  have hval_nn : ∀ (n : ℕ) (ω : Fin n → V), 0 ≤ (stopped X a n ω).1 := by
    intro n
    induction n with
    | zero => intro _; simp [stopped]
    | succ n ih =>
        intro ω
        simp only [stopped]; split
        · exact ih _
        · exact L_nonneg X (n + 1) ω
  have hind : ∀ ω : Fin n → V, (if hit X a n ω then (1:ℝ) else 0) ≤ (stopped X a n ω).1 / a := by
    intro ω
    rw [le_div_iff₀ ha]; split
    · simpa using stopped_val_ge X a n ω ‹_›
    · simpa using hval_nn n ω
  unfold prodPq prodE prodDens at *
  simp only
  have hsum : (∑ ω, (∏ i, q (ω i)) * ((stopped X a n ω).1 / a))
      = (∑ ω, (∏ i, q (ω i)) * (stopped X a n ω).1) / a := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun ω _ => by rw [mul_div_assoc']
  calc (∑ ω, (∏ i, q (ω i)) * if hit X a n ω then 1 else 0)
      ≤ ∑ ω, (∏ i, q (ω i)) * ((stopped X a n ω).1 / a) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hind ω)
          (Finset.prod_nonneg fun i _ => hq0 _)
    _ = (∑ ω, (∏ i, q (ω i)) * (stopped X a n ω).1) / a := hsum
    _ ≤ 1 / a := div_le_div_of_nonneg_right hE ha.le
end Hagi.Probability.DiscreteVille
