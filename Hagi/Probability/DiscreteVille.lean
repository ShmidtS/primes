import Hagi.Probability.Azuma
import Hagi.Probability.CertifiedEstimator
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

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

variable {V : Type} [Fintype V] [Nonempty V]

/-- Остановленный процесс с явным флагом: пока флаг опущен, значение = L_t; при
первом пересечении (L_{t+1} ≥ a) значение замораживается и флаг поднимается. -/
noncomputable def stopped (X : V → ℝ) (a : ℝ) : ∀ t : ℕ, (Fin t → V) → ℝ × Bool
  | 0, _ => (1, false)
  | (t + 1), ω =>
      if (stopped X a t (fun j => ω j.castSucc)).2 then (stopped X a t (fun j => ω j.castSucc))
      else if a ≤ L X (t + 1) ω then (L X (t + 1) ω, true)
      else (L X (t + 1) ω, false)

/-- Попадание: флаг поднят к моменту n. -/
def hit (X : V → ℝ) (a : ℝ) (n : ℕ) (ω : Fin n → V) : Prop := (stopped X a n ω).2 = true

/-- Флаг поднят ⇒ a ≤ значение. -/
theorem stopped_val_ge (X : V → ℝ) (a : ℝ) :
    ∀ (t : ℕ) (ω : Fin t → V), hit X a t ω → a ≤ (stopped X a t ω).1 := by
  intro t
  induction t with
  | zero => intro ω h; simp [hit, stopped] at h
  | succ t ih =>
      intro ω h
      unfold hit at h; rw [stopped] at h ⊢
      by_cases hp : (stopped X a t (fun j => ω j.castSucc)).2 = true
      · rw [ite_eq_left hp] at h ⊢; simpa using ih _ hp
      · rw [ite_eq_right hp] at h ⊢; split at h <;> simp_all

/-- Флаг опущен ⇒ значение равно L. -/
theorem stopped_unstopped_eq_L (X : V → ℝ) (a : ℝ) :
    ∀ (t : ℕ) (ω : Fin t → V), (stopped X a t ω).2 = false → stopped X a t ω = (L X t ω, false) := by
  intro t
  induction t with
  | zero => intro ω h; rfl
  | succ t ih =>
      intro ω h
      rw [stopped] at h ⊢
      by_cases hp : (stopped X a t (fun j => ω j.castSucc)).2 = true
      · rw [ite_eq_left hp] at h; rw [h] at hp; simp at hp
      · rw [ite_eq_right hp] at h ⊢; split at h <;> simp_all

/-- Обратное (глубина ≥ 1): a ≤ L_{t+1} ⇒ флаг поднят к t+1. -/
theorem hit_of_ge (X : V → ℝ) (a : ℝ) (t : ℕ) (ω : Fin (t + 1) → V) :
    a ≤ L X (t + 1) ω → hit X a (t + 1) ω := by
  intro h
  unfold hit; rw [stopped]
  by_cases hp : (stopped X a t (fun j => ω j.castSucc)).2 = true
  · rw [ite_eq_left hp]; exact hp
  · rw [ite_eq_right hp, ite_eq_left h]

/-- Супермартингальный шаг для остановленного значения: E[S_{t+1}] ≤ E[S_t]. -/
theorem stopped_exp_nonincreasing (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (X : V → ℝ) (a : ℝ) (hX : ∑ v, q v * Real.exp (X v) ≤ 1) (t : ℕ) :
    prodE (fun _ : Fin (t + 1) => q) (fun ω => (stopped X a (t + 1) ω).1)
      ≤ prodE (fun _ : Fin t => q) (fun ω => (stopped X a t ω).1) := by
  classical
  have hsnoc := prodE_snoc (fun _ : Fin (t + 1) => q) (fun ω => (stopped X a (t + 1) ω).1)
  rw [hsnoc]
  have hpref : ∀ (ω : Fin t → V) (x : V),
      (fun j : Fin t => Fin.snoc (α := fun _ => V) ω x j.castSucc) = ω := by
    intro ω x; funext j; simp
  have hstep : ∀ ω : Fin t → V,
      (∑ x, q x * (stopped X a (t + 1) (Fin.snoc (α := fun _ => V) ω x)).1)
        ≤ (stopped X a t ω).1 := by
    intro ω
    by_cases hp : (stopped X a t ω).2 = true
    · have e : ∀ x, (stopped X a (t + 1) (Fin.snoc (α := fun _ => V) ω x)).1 = (stopped X a t ω).1 := by
        intro x
        simp only [stopped, Fin.snoc_castSucc, hpref, ite_eq_left hp]
      simp only [e, ← Finset.sum_mul, hq1, one_mul, le_refl]
    · have hS : stopped X a t ω = (L X t ω, false) :=
        stopped_unstopped_eq_L X a t ω (Bool.not_eq_true _ |>.mp hp)
      have e : ∀ x, (stopped X a (t + 1) (Fin.snoc (α := fun _ => V) ω x)).1 = L X (t + 1) (Fin.snoc (α := fun _ => V) ω x) := by
        intro x
        simp only [stopped, Fin.snoc_castSucc, hpref, ite_eq_right hp]
        split <;> rfl
      have eL : ∀ x, L X (t + 1) (Fin.snoc (α := fun _ => V) ω x) = L X t ω * Real.exp (X x) := by
        intro x
        simp only [L, Fin.snoc_castSucc, hpref, Fin.snoc_last]
      have e2 : ∑ x, q x * (L X t ω * Real.exp (X x)) = L X t ω * ∑ x, q x * Real.exp (X x) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      calc (∑ x, q x * (stopped X a (t + 1) (Fin.snoc (α := fun _ => V) ω x)).1)
          = ∑ x, q x * (L X t ω * Real.exp (X x)) := by
            refine Finset.sum_congr rfl fun x _ => ?_; rw [e x, eL x]
        _ = L X t ω * ∑ x, q x * Real.exp (X x) := e2
        _ ≤ L X t ω * 1 := mul_le_mul_of_nonneg_left hX (L_nonneg X t ω)
        _ = (stopped X a t ω).1 := by rw [hS]; ring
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
        simp only [stopped]; split <;> [exact ih _; skip]
        split <;> exact L_nonneg X (n + 1) ω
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

/-- Префикс длины t ≤ n. -/
def pref {n : ℕ} (ω : Fin n → V) (t : ℕ) (ht : t ≤ n) : Fin t → V :=
  fun i => ω (Fin.castLE ht i)

/-- L_t — экспонента суммы: L_t ω = exp(Σ_{i<t} X(ω i)). -/
theorem L_eq_exp_sum (X : V → ℝ) : ∀ (t : ℕ) (ω : Fin t → V), L X t ω = Real.exp (∑ i, X (ω i)) := by
  intro t
  induction t with
  | zero => intro ω; simp [L]
  | succ t ih =>
      intro ω
      simp [L, ih (fun j => ω j.castSucc), Fin.sum_univ_castSucc, Fin.snoc_last, ← Real.exp_add]

/-- Флаг «липкий»: поднят на префиксе t ≤ n ⇒ поднят к n. -/
theorem hit_mono (X : V → ℝ) (a : ℝ) :
    ∀ (t n : ℕ) (h : t ≤ n), ∀ ω : Fin n → V, hit X a t (pref ω t h) → hit X a n ω := by
  intro t n h
  induction n, h using Nat.le_induction with
  | base => intro ω hh; exact hh
  | succ n hn ih =>
      intro ω hh
      unfold hit at hh ⊢; rw [stopped]
      have hpref : (fun j : Fin n => ω j.castSucc) = pref ω n (by simpa using hn) := rfl
      have hh' : hit X a t (pref (fun j : Fin n => ω j.castSucc) t hn) := by
        simp only [hit, pref, Fin.castSucc_castLE]
        congr 1
      have hhit := ih _ hh'
      unfold hit at hhit
      rw [ite_eq_left hhit]; exact hhit

/-- Anytime-стоп для iid holdout (форма stop-rule кода): если E_q e^{X} ≤ 1, то
P[∃ t ≤ n: Σ_{i<t} X(ω_i) ≥ ln(1/δ)] ≤ δ. -/
theorem anytime_stop_iid (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (X : V → ℝ) (hX : ∑ v, q v * Real.exp (X v) ≤ 1) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (n : ℕ) :
    prodPq (fun _ : Fin n => q)
      (fun ω => ∃ t : ℕ, ∃ ht : t ≤ n, Real.log (δ⁻¹) ≤ ∑ i, X (pref ω t ht i)) ≤ δ := by
  classical
  have h : prodPq (fun _ : Fin n => q) (fun ω => hit X δ⁻¹ n ω) ≤ δ :=
    by simpa [one_div_div] using ville_stopped q hq0 hq1 X hX δ⁻¹ (by positivity) n
  refine le_trans (prodPq_mono _ (fun i => ⟨fun v => hq0 v, hq1⟩)
    (fun ω : Fin n → V => ∃ t : ℕ, ∃ ht : t ≤ n, Real.log (δ⁻¹) ≤ ∑ i, X (pref ω t ht i))
    (fun ω => hit X δ⁻¹ n ω) ?_) h
  intro ω ⟨t, ht, hsum⟩
  rcases t with _ | t
  · exfalso; simp [pref] at hsum
    have h1 : (1:ℝ) < δ⁻¹ := by
      exact one_lt_inv_iff₀.mpr ⟨hδ, hδ1⟩
    have := Real.log_pos h1
    have := Real.log_pos h1
    have h2 : Real.log δ⁻¹ ≤ 0 := by simpa using hsum
    linarith
  have ht1 : t + 1 ≤ n := ht
  have e : L X (t + 1) (pref ω (t + 1) ht1) = Real.exp (∑ i, X (pref ω (t + 1) ht1 i)) :=
    L_eq_exp_sum X (t + 1) _
  have hge : δ⁻¹ ≤ L X (t + 1) (pref ω (t + 1) ht1) := by
    rw [e, ← Real.exp_log (show (0:ℝ) < δ⁻¹ by positivity), Real.exp_le_exp]; exact hsum
  exact hit_mono X δ⁻¹ (t + 1) n ht1 ω (hit_of_ge X δ⁻¹ t _ hge)


/-- Ville-union по конечной сетке процессов: для семейства X_k с E_q e^{X_k} ≤ 1,
порогов a_k > 0 и Σ_{k∈S} 1/a_k ≤ δ: P[∃k ∈ S: процесс k пересёк a_k к n] ≤ δ.
Снимает запрет «адаптивный выбор λ»: годится любая конечная сетка λ_k с
Σ_k 1/a_k ≤ δ (например a_k = |S|/δ — loss лишь ln|S|). -/
theorem ville_finset_union {ι : Type} (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (X : ι → V → ℝ) (hX : ∀ k, ∑ v, q v * Real.exp (X k v) ≤ 1)
    (a : ι → ℝ) (ha : ∀ k, 0 < a k) (n : ℕ) (S : Finset ι) (δ : ℝ)
    (hδ : ∑ k ∈ S, 1 / a k ≤ δ) :
    prodPq (fun _ : Fin n => q) (fun ω => ∃ k ∈ S, hit (X k) (a k) n ω) ≤ δ := by
  classical
  refine le_trans (prodPq_union_finset _ (fun i => ⟨fun v => hq0 v, hq1⟩) _ _) ?_
  calc ∑ k ∈ S, prodPq (fun _ : Fin n => q) (fun ω => hit (X k) (a k) n ω)
      ≤ ∑ k ∈ S, 1 / a k :=
        Finset.sum_le_sum fun k _ => ville_stopped q hq0 hq1 (X k) (hX k) (a k) (ha k) n
    _ ≤ δ := hδ

/-- Anytime-стоп со сдвигом (форма для Bennett-κ): если E_q e^{Y} ≤ e^{κ} и процесс
X = Y − κ (тогда E_q e^X ≤ 1), то P[∃ t ≤ n: Σ Y_i ≥ t·κ + ln(1/δ)] ≤ δ.
Порог обязан содержать t·κ — без него (κ = 0 при ψ > 0) граница δ недействительна. -/
theorem anytime_stop_shifted (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (Y : V → ℝ) (κ : ℝ) (hY : ∑ v, q v * Real.exp (Y v) ≤ Real.exp κ)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (n : ℕ) :
    prodPq (fun _ : Fin n => q)
      (fun ω => ∃ t : ℕ, ∃ ht : t ≤ n,
        (t : ℝ) * κ + Real.log (δ⁻¹) ≤ ∑ i, Y (pref ω t ht i)) ≤ δ := by
  classical
  have hX : ∑ v, q v * Real.exp (Y v - κ) ≤ 1 := by
    have h1 : ∑ v, q v * Real.exp (Y v - κ) = Real.exp (-κ) * ∑ v, q v * Real.exp (Y v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [show Y v - κ = -κ + Y v by ring, Real.exp_add]
      ring
    rw [h1]
    calc Real.exp (-κ) * ∑ v, q v * Real.exp (Y v) ≤ Real.exp (-κ) * Real.exp κ :=
          mul_le_mul_of_nonneg_left hY (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have h := anytime_stop_iid q hq0 hq1 (fun v => Y v - κ) hX δ hδ hδ1 n
  refine le_trans (prodPq_mono _ (fun i => ⟨fun v => hq0 v, hq1⟩)
    (fun ω : Fin n → V => ∃ t : ℕ, ∃ ht : t ≤ n,
      (t : ℝ) * κ + Real.log (δ⁻¹) ≤ ∑ i, Y (pref ω t ht i))
    (fun ω => ∃ t : ℕ, ∃ ht : t ≤ n,
      Real.log (δ⁻¹) ≤ ∑ i, (Y (pref ω t ht i) - κ)) ?_) h
  intro ω ⟨t, ht, hle⟩
  refine ⟨t, ht, ?_⟩
  have hs : ∑ i, (Y (pref ω t ht i) - κ) = (∑ i, Y (pref ω t ht i)) - (t : ℝ) * κ := by
    rw [Finset.sum_sub_distrib]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [hs]
  linarith
/-- Любая мажоранта E_q e^{Y} ≤ 1 + κ (κ ≥ 0), в частности Bennett
1 + (σ²/M²)·(e^M − 1 − M) или ψ-Бернстайна 1 + σ²/M²·M²/(2(1−M/3)), годится как
посылка сдвинутого anytime-стопа с этим κ. -/
theorem anytime_stop_of_mgf_le (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (Y : V → ℝ) (κ : ℝ) (_hκ : 0 ≤ κ) (hY : ∑ v, q v * Real.exp (Y v) ≤ 1 + κ)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (n : ℕ) :
    prodPq (fun _ : Fin n => q)
      (fun ω => ∃ t : ℕ, ∃ ht : t ≤ n,
        (t : ℝ) * κ + Real.log (δ⁻¹) ≤ ∑ i, Y (pref ω t ht i)) ≤ δ :=
  anytime_stop_shifted q hq0 hq1 Y κ (hY.trans (by linarith [Real.add_one_le_exp κ])) δ hδ hδ1 n
/-! ### Ville на детерминированной подпоследовательности (разреженный каденс) -/

/-- Проверка супермартингала только в точках `τ j ≤ n` (например `τ j = j⁴`): событие
  «на какой-то сеточной точке `L ≥ a`». -/
def hitGrid (X : V → ℝ) (a : ℝ) (τ : ℕ → ℕ) (m n : ℕ) (hτ : ∀ j, j < m → τ j ≤ n)
    (ω : Fin n → V) : Prop :=
  ∃ j : ℕ, ∃ hj : j < m, a ≤ L X (τ j) (pref ω (τ j) (hτ j hj))

/-- **Гарантия на сетке**: `P[∃ j < m: L_{τ j} ≥ a] ≤ 1/a` — та же константа, что и у
  пошагового Ville (без union-штрафа за число проверок `m`): флаг `stopped` липкий
  (`hit_mono`), поэтому попадание на сетке есть попадание на полном горизонте. -/
theorem ville_grid (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (X : V → ℝ) (hX : ∑ v, q v * Real.exp (X v) ≤ 1) (a : ℝ) (ha : 0 < a)
    (τ : ℕ → ℕ) (m n : ℕ) (hτ : ∀ j, j < m → τ j ≤ n) :
    prodPq (fun _ : Fin n => q) (fun ω => hitGrid X a τ m n hτ ω) ≤ 1 / a := by
  classical
  by_cases ha1 : a ≤ 1
  · have h1 : prodPq (fun _ : Fin n => q) (fun ω => hitGrid X a τ m n hτ ω) ≤ 1 :=
      prodPq_le_one (fun _ => q) (fun _ => ⟨hq0, hq1⟩) _
    exact h1.trans ((one_le_div ha).2 ha1)
  have hrec : ∀ t : ℕ, ∀ ω' : Fin t → V, a ≤ L X t ω' → hit X a t ω' := by
    intro t
    induction t with
    | zero => intro ω' h; simp [L] at h; linarith
    | succ t ih =>
        intro ω' h
        unfold hit
        rw [stopped]
        by_cases hp : (stopped X a t (fun j => ω' j.castSucc)).2 = true
        · rw [ite_eq_left hp]; exact hp
        · rw [ite_eq_right hp, ite_eq_left h]
  have hsub : ∀ ω : Fin n → V, hitGrid X a τ m n hτ ω → hit X a n ω := by
    intro ω ⟨j, hj, hge⟩
    exact hit_mono X a (τ j) n (hτ j hj) ω (hrec _ _ hge)
  have hle : prodPq (fun _ : Fin n => q) (fun ω => hitGrid X a τ m n hτ ω)
      ≤ prodPq (fun _ : Fin n => q) (fun ω => hit X a n ω) := by
    unfold prodPq
    apply Finset.sum_le_sum
    intro ω _
    simp only []
    by_cases h : hitGrid X a τ m n hτ ω
    · rw [ite_eq_left h, ite_eq_left (hsub ω h)]
    · have hn : (0:ℝ) ≤ prodDens (fun _ : Fin n => q) ω := prodDens_nonneg (fun _ => ⟨hq0, hq1⟩) ω
      have hi : (0:ℝ) ≤ (if hit X a n ω then (1:ℝ) else 0) := by split <;> norm_num
      rw [ite_eq_right h, mul_zero]
      exact mul_nonneg hn hi
  exact hle.trans (ville_stopped q hq0 hq1 X hX a ha n)


/-- **Anytime-стоп на сетке** (форма stop-rule кода с разреженным каденсом):
  `P[∃ j < m: Σ_{i < τ j} X(ω_i) ≥ log(1/δ)] ≤ δ`. -/
theorem anytime_stop_grid (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (X : V → ℝ) (hX : ∑ v, q v * Real.exp (X v) ≤ 1) (δ : ℝ) (hδ : 0 < δ) (_hδ1 : δ < 1)
    (τ : ℕ → ℕ) (m n : ℕ) (hτ : ∀ j, j < m → τ j ≤ n) :
    prodPq (fun _ : Fin n => q)
      (fun ω => ∃ j : ℕ, ∃ hj : j < m, Real.log (δ⁻¹) ≤ ∑ i, X (pref ω (τ j) (hτ j hj) i)) ≤ δ := by
  classical
  have hinv : (0:ℝ) < δ⁻¹ := by positivity
  have hsub : ∀ ω : Fin n → V,
      (∃ j : ℕ, ∃ hj : j < m, Real.log (δ⁻¹) ≤ ∑ i, X (pref ω (τ j) (hτ j hj) i)) →
      hitGrid X (δ⁻¹) τ m n hτ ω := by
    intro ω ⟨j, hj, hge⟩
    refine ⟨j, hj, ?_⟩
    rw [L_eq_exp_sum, ← Real.exp_log hinv, Real.exp_le_exp]
    exact hge
  have hle : prodPq (fun _ : Fin n => q)
        (fun ω => ∃ j : ℕ, ∃ hj : j < m, Real.log (δ⁻¹) ≤ ∑ i, X (pref ω (τ j) (hτ j hj) i))
      ≤ prodPq (fun _ : Fin n => q) (fun ω => hitGrid X (δ⁻¹) τ m n hτ ω) := by
    unfold prodPq
    apply Finset.sum_le_sum
    intro ω _
    simp only []
    by_cases h : ∃ j : ℕ, ∃ hj : j < m, Real.log (δ⁻¹) ≤ ∑ i, X (pref ω (τ j) (hτ j hj) i)
    · rw [ite_eq_left h, ite_eq_left (hsub ω h)]
    · have hn : (0:ℝ) ≤ prodDens (fun _ : Fin n => q) ω := prodDens_nonneg (fun _ => ⟨hq0, hq1⟩) ω
      have hi : (0:ℝ) ≤ (if hitGrid X (δ⁻¹) τ m n hτ ω then (1:ℝ) else 0) := by
        split <;> norm_num
      rw [ite_eq_right h, mul_zero]
      exact mul_nonneg hn hi
  have hfinal := ville_grid q hq0 hq1 X hX (δ⁻¹) hinv τ m n hτ
  rw [one_div, inv_inv] at hfinal
  exact hle.trans hfinal



/-! ### Анти-пример: единицы anytime-стопа (TO-CODE 13g, `optimal_lm.py` `anytime.units`)
Если `κ = ψ(λc)/4` рассчитан для **одного окна** (среднее по `m` элементам), а `Y` суммируется
по элементам (`Y_w = λ Σ_j d_j`, `t += m`), то супермартингальный сдвиг `Y_w − κ` нарушается:
`E e^{Y_w − κ} = cosh(λc)^m / e^{κ} → ∞`. Формально — на окне из `m` радемахеровских элементов. -/

/-- `cosh x > 1` при `x > 0` (через `cosh² = 1 + sinh²` и `sinh x > 0`). -/
theorem cosh_gt_one_of_pos {x : ℝ} (hx : 0 < x) : 1 < Real.cosh x := by
  have h := Real.sinh_sq x
  have hs : 0 < Real.sinh x := by
    have h1 : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
    have h2 : Real.sinh x = (Real.exp x - Real.exp (-x)) / 2 := Real.sinh_eq x
    rw [h2]
    linarith
  nlinarith [sq_pos_of_pos hs, Real.cosh_pos x]

/-- Сумма `e^{λ Σ d_j}` по всем окнам `ω : Fin m → Bool` (d = ±c) равна `(e^{λc} + e^{−λc})^m`. -/
theorem exp_sum_rademacher (m : ℕ) (lam c : ℝ) :
    (∑ ω : Fin m → Bool, Real.exp (lam * ∑ j, (if ω j then c else -c))) =
      ((Real.exp (lam * c) + Real.exp (-(lam * c))) : ℝ) ^ m := by
  classical
  have h1 : ∀ ω : Fin m → Bool, Real.exp (lam * ∑ j, (if ω j then c else -c)) =
      ∏ j, Real.exp (lam * (if ω j then c else -c)) := by
    intro ω
    rw [Finset.mul_sum, ← Real.exp_sum]
  simp only [h1]
  calc ∑ ω : Fin m → Bool, ∏ j, Real.exp (lam * (if ω j then c else -c))
      = ∏ j : Fin m, ∑ b : Bool, Real.exp (lam * (if b then c else -c)) := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ = (Real.exp (lam * c) + Real.exp (-(lam * c))) ^ m := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        simp

/-- **Супермартингальный сдвиг нарушен при суммировании по элементам** (TO-CODE 13g): для окна
из `m ≥ 1` радемахеровских элементов с `λc > 0` и бюджетом `κ = ψ/4` для **одного окна**
(`e^{ψ} = cosh(λc)` — среднее `e^{λd}` по одному элементу), среднее `e^{Y_w}` по окну равно
`cosh(λc)^m` и `E e^{Y_w − κ} = cosh(λc)^m / e^{κ} > 1`: процесс `e^{Y − κ}` — не супермартингал,
anytime-граница `t·κ + ln(1/δ)` недействительна (FPR → 1 при `m → ∞`).
Корректные единицы: `Y_w` — среднее по окну (`ANYTIME_MODE = "mean"`), `t` — число окон. -/
theorem anytime_sum_units_fails (m : ℕ) (hm : 1 ≤ m) (lam c : ℝ) (hlc : 0 < lam * c) :
    let ψ := Real.log (Real.cosh (lam * c))
    let κ := ψ / 4
    ((Real.cosh (lam * c)) ^ m) / Real.exp κ > 1 := by
  intro ψ κ
  have hcosh : 1 < Real.cosh (lam * c) := cosh_gt_one_of_pos hlc
  have hcosh0 : 0 < Real.cosh (lam * c) := lt_trans zero_lt_one hcosh
  have hψ : 0 < ψ := Real.log_pos hcosh
  have hA : (Real.cosh (lam * c)) ^ m = Real.exp (m * ψ) := by
    rw [Real.exp_nat_mul, Real.exp_log hcosh0]
  rw [hA, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]
  refine (Real.one_lt_exp_iff).2 ?_
  have hconv : m * ψ + -κ = m * ψ - κ := by ring
  rw [hconv]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  dsimp [κ]
  rw [div_eq_mul_inv]
  have hm0 : (0:ℝ) ≤ m := by exact_mod_cast Nat.zero_le m
  have h : (0:ℝ) < m * ψ - ψ * (1 / 4) := by nlinarith [mul_nonneg hm0 hψ.le, mul_le_mul_of_nonneg_right hm' hψ.le]
  convert h using 1 <;> ring

section CoshBound

/-- **Хордовое неравенство для экспоненты на [−c, c].** Для `|x| ≤ c`:
`e^{λx} ≤ cosh(λc) + (x/c)·sinh(λc)` — график `e^{λ·}` выпуклый вниз, значит лежит
не выше хорды между `(−c, e^{−λc})` и `(c, e^{λc})`; хорда алгебраически равна
`cosh(λc) + (x/c)·sinh(λc)`. -/
theorem exp_le_chord (lam c x : ℝ) (hc : 0 < c) (hx : -c ≤ x) (hx2 : x ≤ c) :
    Real.exp (lam * x) ≤ Real.cosh (lam * c) + (x / c) * Real.sinh (lam * c) := by
  have h2c : (0:ℝ) < 2 * c := by linarith
  set a : ℝ := (c - x) / (2 * c) with ha
  set b : ℝ := (x + c) / (2 * c) with hb
  have ha0 : 0 ≤ a := div_nonneg (by linarith) h2c.le
  have hb0 : 0 ≤ b := div_nonneg (by linarith) h2c.le
  have hab : a + b = 1 := by rw [ha, hb]; field_simp [ne_of_gt hc]; ring
  have hmix : a • (-(lam * c):ℝ) + b • (lam * c) = lam * x := by
    simp only [smul_eq_mul, ha, hb]
    field_simp [ne_of_gt hc]; ring
  have hconv := convexOn_exp.2 (Set.mem_univ (-(lam * c):ℝ)) (Set.mem_univ (lam * c:ℝ)) ha0 hb0 hab
  rw [hmix] at hconv
  have hcosh : (Real.exp (lam * c) + Real.exp (-(lam * c))) / 2 = Real.cosh (lam * c) :=
    (Real.cosh_eq (lam * c)).symm
  have hsinh : (Real.exp (lam * c) - Real.exp (-(lam * c))) / 2 = Real.sinh (lam * c) :=
    (Real.sinh_eq (lam * c)).symm
  rw [← hcosh, ← hsinh]
  simp only [smul_eq_mul, ha, hb] at hconv
  field_simp [ne_of_gt hc] at hconv ⊢
  nlinarith [hconv]

/-- **Безусловная верхняя граница κ для ограниченного дрейфа с E[d] ≤ 0.** Для любого
распределения `p` на `d_i ∈ [−c, c]` с `Σ p_i d_i ≤ 0`: `E[e^{λd}] ≤ cosh(λc)`, т.е.
`κ_max = ln cosh(λc) ≈ (λc)²/2` — худший случай симметричный `±c` (Popoviciu:
размах `2c`, σ² ≤ c²). Это исправляет антиконсервативную ошибку
`(e^{λc} − 1 − λc)/4` (OmniHAGI v2 §А.2): при `λc = 0.15` она занижает κ в 3.8 раза. -/
theorem cosh_dominate_bounded (n : ℕ) (p : Fin n → ℝ) (d : Fin n → ℝ) (lam c : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hps : ∑ i, p i = 1) (hd : ∀ i, -c ≤ d i ∧ d i ≤ c)
    (hmean : ∑ i, p i * d i ≤ 0) (hc : 0 < c) (hlam : 0 ≤ lam) :
    (∑ i, p i * Real.exp (lam * d i)) ≤ Real.cosh (lam * c) := by
  have hterm : ∀ i, p i * Real.exp (lam * d i)
      ≤ p i * (Real.cosh (lam * c) + (d i / c) * Real.sinh (lam * c)) :=
    fun i => mul_le_mul_of_nonneg_left (exp_le_chord lam c (d i) hc (hd i).1 (hd i).2) (hp i)
  have hsum : (∑ i, p i * (Real.cosh (lam * c) + (d i / c) * Real.sinh (lam * c)))
      = Real.cosh (lam * c) + (∑ i, p i * d i) * (Real.sinh (lam * c) / c) := by
    rw [Finset.sum_congr rfl (fun i _ => mul_add (p i) _ _), Finset.sum_add_distrib]
    have h1 : (∑ i, p i * Real.cosh (lam * c)) = Real.cosh (lam * c) := by
      rw [← Finset.sum_mul, hps, one_mul]
    have h2 : (∑ i, p i * ((d i / c) * Real.sinh (lam * c))) = (∑ i, p i * d i) * (Real.sinh (lam * c) / c) := by
      have heq : ∀ i, p i * ((d i / c) * Real.sinh (lam * c)) = (p i * d i) * (Real.sinh (lam * c) / c) := by
        intro i
        rw [div_eq_mul_inv]
        ring
      rw [Finset.sum_congr rfl (fun i _ => heq i), ← Finset.sum_mul]
    rw [h1, h2]
  calc (∑ i, p i * Real.exp (lam * d i))
      ≤ ∑ i, p i * (Real.cosh (lam * c) + (d i / c) * Real.sinh (lam * c)) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = Real.cosh (lam * c) + (∑ i, p i * d i) * (Real.sinh (lam * c) / c) := hsum
    _ ≤ Real.cosh (lam * c) := by
      have hsin : 0 ≤ Real.sinh (lam * c) / c :=
        div_nonneg (Real.sinh_nonneg_iff.2 (mul_nonneg hlam hc.le)) hc.le
      have hprod : (∑ i, p i * d i) * (Real.sinh (lam * c) / c) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hmean hsin
      linarith

-- Числовая проверка для m = 0.15 (λ = 0.05, c = 3): (e^m − 1 − m)/4 = 0.002959 < 0.011208 = ln cosh m — в коде.

end CoshBound
section PositiveDrift

/-- **Положительный дрейф ≠ нулевой супермартингал (OmniHAGI v2 §А.4).** Если X имеет
положительное среднее `Σ q·X > 0` и `λ > 0`, то `Σ q·e^{λX} > 1`: процесс
`E_t = exp(λ·Σ_{i≤t} X_i)` растёт в среднем и **не может** быть супермартингалом с началом 1.
Поэтому в StitchingEProcess нельзя подавать улучшение train-loss
(`gain_train = −dE_train > 0` под градиентным спуском): условие Вилля нарушается на первом
шаге. Допустимы только мартингальные лог-факторы валидационного дрейфа
(holdout_drift, forgetting_excess, quant_excess) с нулевым средним под H₀. -/
theorem positive_drift_mgf_gt_one {V : Type*} [Fintype V] (q : V → ℝ) (X : V → ℝ) (lam : ℝ)
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1) (hlam : 0 < lam) (hmean : 0 < ∑ v, q v * X v) :
    1 < ∑ v, q v * Real.exp (lam * X v) := by
  have hJ : Real.exp (lam * ∑ v, q v * X v) ≤ ∑ v, q v * Real.exp (lam * X v) := by
    have hJ := convexOn_exp.map_sum_le (t := Finset.univ) (w := q) (p := fun v => lam * X v)
      (fun v _ => hq0 v) hq1 (fun v _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hJ
    have hlam : ∑ x, q x * (lam * X x) = lam * ∑ v, q v * X v := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [hlam] at hJ
    exact hJ
  have hpos : 0 < lam * ∑ v, q v * X v := mul_pos hlam hmean
  have h2 : 1 < Real.exp (lam * ∑ v, q v * X v) := Real.one_lt_exp_iff.2 hpos
  exact lt_of_lt_of_le h2 hJ

end PositiveDrift

section MeanUnits

/-- **13g: mean-режим anytime корректен.** Для окна из `m ≥ 1` элементов `d_j ∈ [−c, c]`
среднее `d̄ = (1/m)Σ d_j` лежит в `[−c, c]` — тот же bound `c`, что и у элементов, поэтому
`κ_w = ln cosh(λc)` применима к `λ·d̄` без множителя `m` (sum-режим требовал бы `λ·c·m < 3`
и размах `2cm`; `anytime_sum_units_fails`). HAGI_v2: `ANYTIME_MODE = "mean"`,
`_y_w = λ·d_i` (`d_i = mean_j`), `κ_w = ln cosh(λc)` (13i). -/
theorem mean_window_bound {m : ℕ} (hm : 0 < m) (d : Fin m → ℝ) (c : ℝ)
    (hd : ∀ j, -c ≤ d j ∧ d j ≤ c) :
    -c ≤ (∑ j, d j) / (m:ℝ) ∧ (∑ j, d j) / (m:ℝ) ≤ c := by
  have hlo : -c ≤ (∑ j, d j) / (m:ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hm : (0:ℝ) < m)]
    calc -c * (m:ℝ) = ∑ j : Fin m, -c := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ j, d j := Finset.sum_le_sum fun j _ => (hd j).1
  have hhi : (∑ j, d j) / (m:ℝ) ≤ c := by
    rw [div_le_iff₀ (by exact_mod_cast hm : (0:ℝ) < m)]
    calc ∑ j, d j ≤ ∑ j, c := Finset.sum_le_sum fun j _ => (hd j).2
      _ = c * (m:ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  constructor <;> linarith

/-- **κ_w = ln cosh(λc) валидна для среднего по окну** (следствие `cosh_dominate_bounded`
с равномерными весами `1/m` и `E[d̄] ≤ 0`). -/
theorem cosh_dominate_mean_window {m : ℕ} (hm : 0 < m) (d : Fin m → ℝ) (c lam : ℝ)
    (hd : ∀ j, -c ≤ d j ∧ d j ≤ c) (hc : 0 < c) (hlam : 0 ≤ lam)
    (hmean : (∑ j, d j) / (m:ℝ) ≤ 0) :
    (∑ j, (1 / (m:ℝ)) * Real.exp (lam * d j)) ≤ Real.cosh (lam * c) := by
  have hq0 : ∀ j : Fin m, (0:ℝ) ≤ 1 / (m:ℝ) := fun _ => (one_div_pos.mpr (by exact_mod_cast hm)).le
  have hq1 : (∑ j : Fin m, (1 / (m:ℝ))) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    simp only [Fintype.card_fin, Nat.cast_ofNat, one_div]
    exact mul_inv_cancel₀ hm'
  have h2 : (1 / (m:ℝ)) * (∑ j, d j) = (∑ j, d j) / (m:ℝ) := by ring
  have hmw : (∑ j : Fin m, (1 / (m:ℝ)) * d j) ≤ 0 := by
    rw [← Finset.mul_sum, h2]
    exact hmean
  exact cosh_dominate_bounded m (fun _ => 1 / (m:ℝ)) d lam c hq0 hq1 hd hmw hc hlam

end MeanUnits

end Hagi.Probability.DiscreteVille
