import Hagi.Probability.DiscreteVille
import Hagi.Probability.Azuma
import Hagi.Probability.WsrKernelPointwise

/-!
# DiscreteVilleConditional — anytime-стоп с приращениями, зависящими от истории

Обобщение `DiscreteVille.lean`: приращение X_t(ω_{<t}, v) зависит от прошлого
(λ_t по выборочной σ̂², data-зависимый шаг). Процесс
L_{t+1} = L_t · e^{X_t(ω_{<t}, ω_t)} — супермартингал при условной посылке
∀ t ω, Σ_v q(v)·e^{X_t(ω, v)} ≤ 1; Ville даёт P[∃t ≤ n: L_t ≥ a] ≤ 1/a.
Делает законным адаптивный выбор λ по прошлым наблюдениям (TO-CODE 13e).
-/


namespace Hagi.Probability.DiscreteVilleConditional

open Hagi.Probability

variable {V : Type} [Fintype V] [Nonempty V]

/-- Процесс с условными приращениями: L_0 = 1, L_{t+1}(ω) = L_t(ω_{<t})·e^{X_t(ω_{<t}, ω_t)}. -/
noncomputable def LC (X : ∀ t : ℕ, (Fin t → V) → V → ℝ) : ∀ t : ℕ, (Fin t → V) → ℝ
  | 0, _ => 1
  | (t + 1), ω => LC X t (fun j => ω j.castSucc) * Real.exp (X t (fun j => ω j.castSucc) (ω (Fin.last t)))

theorem LC_nonneg (X : ∀ t : ℕ, (Fin t → V) → V → ℝ) : ∀ (t : ℕ) (ω : Fin t → V), 0 ≤ LC X t ω := by
  intro t ω
  induction t with
  | zero => simp [LC]
  | succ t ih => simp only [LC]; exact mul_nonneg (ih _) (Real.exp_pos _).le

/-- Остановленный процесс: пока флаг опущен, значение = L_t; при первом пересечении
L_{t+1} ≥ a значение замораживается и флаг поднимается. -/
noncomputable def stoppedC (X : ∀ t : ℕ, (Fin t → V) → V → ℝ) (a : ℝ) : ∀ t : ℕ, (Fin t → V) → ℝ × Bool
  | 0, _ => (1, false)
  | (t + 1), ω =>
      if (stoppedC X a t (fun j => ω j.castSucc)).2 then (stoppedC X a t (fun j => ω j.castSucc))
      else if a ≤ LC X (t + 1) ω then (LC X (t + 1) ω, true)
      else (LC X (t + 1) ω, false)

/-- Попадание: флаг поднят к моменту n. -/
def hitC (X : ∀ t : ℕ, (Fin t → V) → V → ℝ) (a : ℝ) (n : ℕ) (ω : Fin n → V) : Prop :=
  (stoppedC X a n ω).2 = true

/-- Флаг поднят ⇒ a ≤ значение. -/
theorem stoppedC_val_ge (X : ∀ t : ℕ, (Fin t → V) → V → ℝ) (a : ℝ) :
    ∀ (t : ℕ) (ω : Fin t → V), hitC X a t ω → a ≤ (stoppedC X a t ω).1 := by
  intro t
  induction t with
  | zero => intro ω h; simp [hitC, stoppedC] at h
  | succ t ih =>
      intro ω h
      unfold hitC at h; rw [stoppedC] at h ⊢
      by_cases hp : (stoppedC X a t (fun j => ω j.castSucc)).2 = true
      · rw [ite_eq_left hp] at h ⊢; exact ih _ hp
      · rw [ite_eq_right hp] at h ⊢
        by_cases hc : a ≤ LC X (t + 1) ω
        · rw [ite_eq_left hc] at h ⊢; exact hc
        · rw [ite_eq_right hc] at h; simp at h

/-- Флаг опущен ⇒ значение = L. -/
theorem stoppedC_unstopped_eq_L (X : ∀ t : ℕ, (Fin t → V) → V → ℝ) (a : ℝ) :
    ∀ (t : ℕ) (ω : Fin t → V), (stoppedC X a t ω).2 = false →
      stoppedC X a t ω = (LC X t ω, false) := by
  intro t
  induction t with
  | zero => intro ω h; rfl
  | succ t ih =>
      intro ω h
      rw [stoppedC] at h ⊢
      by_cases hp : (stoppedC X a t (fun j => ω j.castSucc)).2 = true
      · rw [ite_eq_left hp] at h; rw [h] at hp; simp at hp
      · rw [ite_eq_right hp] at h ⊢
        by_cases hc : a ≤ LC X (t + 1) ω
        · rw [ite_eq_left hc] at h ⊢; exact absurd h (by simp)
        · rw [ite_eq_right hc] at h ⊢

/-- a ≤ L_t ⇒ флаг поднят (глубина ≥ 1). -/
theorem hitC_of_ge (X : ∀ t : ℕ, (Fin t → V) → V → ℝ) (a : ℝ) (t : ℕ) (ω : Fin (t + 1) → V) :
    a ≤ LC X (t + 1) ω → hitC X a (t + 1) ω := by
  intro h
  unfold hitC; rw [stoppedC]
  by_cases hp : (stoppedC X a t (fun j => ω j.castSucc)).2 = true
  · rw [ite_eq_left hp]; exact hp
  · rw [ite_eq_right hp, ite_eq_left h]

/-- Супермартингальный шаг: Σ_v q(v)·S_{t+1}(ω·v) ≤ S_t(ω). -/
theorem stoppedC_step_le (X : ∀ t : ℕ, (Fin t → V) → V → ℝ) (q : V → ℝ) (a : ℝ) (hq1 : ∑ v, q v = 1)
    (hX : ∀ (t : ℕ) (ω : Fin t → V), ∑ v, q v * Real.exp (X t ω v) ≤ 1) (ω : Fin t → V) :
    (∑ v, q v * (stoppedC X a (t + 1) (Fin.snoc (α := fun _ => V) ω v)).1)
      ≤ (stoppedC X a t ω).1 := by
  classical
  have hpref : ∀ v : V, (fun j : Fin t => Fin.snoc (α := fun _ => V) ω v j.castSucc) = ω := by
    intro v; funext j; simp
  by_cases hp : (stoppedC X a t ω).2 = true
  · have e : ∀ v, (stoppedC X a (t + 1) (Fin.snoc (α := fun _ => V) ω v)).1 = (stoppedC X a t ω).1 := by
      intro v; simp only [stoppedC, Fin.snoc_castSucc, hpref v, ite_eq_left hp]
    simp only [e, ← Finset.sum_mul, hq1, one_mul, le_refl]
  · have hS : stoppedC X a t ω = (LC X t ω, false) :=
      stoppedC_unstopped_eq_L X a t ω (Bool.not_eq_true _ |>.mp hp)
    have e : ∀ v, (stoppedC X a (t + 1) (Fin.snoc (α := fun _ => V) ω v)).1 = LC X (t + 1) (Fin.snoc (α := fun _ => V) ω v) := by
      intro v; simp only [stoppedC, Fin.snoc_castSucc, hpref v, ite_eq_right hp]; split <;> rfl
    have eL : ∀ v, LC X (t + 1) (Fin.snoc (α := fun _ => V) ω v) = LC X t ω * Real.exp (X t ω v) := by
      intro v; simp only [LC, Fin.snoc_castSucc, hpref v, Fin.snoc_last]
    rw [hS]
    calc (∑ v, q v * (stoppedC X a (t + 1) (Fin.snoc (α := fun _ => V) ω v)).1)
        = ∑ v, q v * (LC X t ω * Real.exp (X t ω v)) := by
          refine Finset.sum_congr rfl fun v _ => ?_; rw [e v, eL v]
      _ = LC X t ω * ∑ v, q v * Real.exp (X t ω v) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
      _ ≤ LC X t ω * 1 := mul_le_mul_of_nonneg_left (hX t ω) (LC_nonneg X t ω)
      _ = (LC X t ω, false).1 := by simp

/-- Флаг «липкий»: поднят на префиксе t ≤ n ⇒ поднят к n. -/
theorem hitC_mono (X : ∀ t : ℕ, (Fin t → V) → V → ℝ) (a : ℝ) :
    ∀ (t n : ℕ) (h : t ≤ n), ∀ ω : Fin n → V,
      hitC X a t (Hagi.Probability.DiscreteVille.pref ω t h) → hitC X a n ω := by
  intro t n h
  induction n, h using Nat.le_induction with
  | base => intro ω hh; exact hh
  | succ n hn ih =>
      intro ω hh
      unfold hitC at hh ⊢; rw [stoppedC]
      have hh' : hitC X a t (Hagi.Probability.DiscreteVille.pref (fun j : Fin n => ω j.castSucc) t hn) := by
        simp only [hitC, Hagi.Probability.DiscreteVille.pref]
        congr 1
      have hhit := ih _ hh'
      unfold hitC at hhit
      rw [ite_eq_left hhit]; exact hhit

/-- Условный Ville: P[∃ t ≤ n: L_t ≥ a] ≤ 1/a для a > 0. -/
theorem ville_conditional (X : ∀ t : ℕ, (Fin t → V) → V → ℝ) (q : V → ℝ)
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (hX : ∀ (t : ℕ) (ω : Fin t → V), ∑ v, q v * Real.exp (X t ω v) ≤ 1)
    (a : ℝ) (ha : 1 < a) (n : ℕ) :
    prodPq (fun _ : Fin n => q)
      (fun ω => ∃ t : ℕ, ∃ ht : t ≤ n, a ≤ LC X t (Hagi.Probability.DiscreteVille.pref ω t ht)) ≤ 1 / a := by
  classical
  -- E[S_n] ≤ 1
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hE : prodE (fun _ : Fin n => q) (fun ω => (stoppedC X a n ω).1) ≤ 1 := by
    induction n with
    | zero => simp [prodE, prodDens, stoppedC]
    | succ n ih =>
        have hsnoc := prodE_snoc (fun _ : Fin (n + 1) => q) (fun ω => (stoppedC X a (n + 1) ω).1)
        rw [hsnoc]
        calc (∑ ω : Fin n → V, (∏ i, q (ω i)) * ∑ v, q v * (stoppedC X a (n + 1) (Fin.snoc (α := fun _ => V) ω v)).1)
            ≤ ∑ ω : Fin n → V, (∏ i, q (ω i)) * (stoppedC X a n ω).1 :=
              Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (stoppedC_step_le X q a hq1 hX ω)
                (Finset.prod_nonneg fun i _ => hq0 _)
          _ = prodE (fun _ : Fin n => q) (fun ω => (stoppedC X a n ω).1) := rfl
          _ ≤ 1 := ih
  have hval_nn : ∀ (m : ℕ) (ω : Fin m → V), 0 ≤ (stoppedC X a m ω).1 := by
    intro m
    induction m with
    | zero => intro _; simp [stoppedC]
    | succ m ih =>
        intro ω
        simp only [stoppedC]; split
        · exact ih _
        · split <;> exact LC_nonneg X (m + 1) ω
  have hind : ∀ ω : Fin n → V, (if hitC X a n ω then (1:ℝ) else 0) ≤ (stoppedC X a n ω).1 / a := by
    intro ω
    rw [le_div_iff₀ ha0]; split
    · simpa using stoppedC_val_ge X a n ω ‹_›
    · simpa using hval_nn n ω
  unfold prodPq prodE prodDens at *
  simp only
  have hsum : (∑ ω, (∏ i, q (ω i)) * ((stoppedC X a n ω).1 / a))
      = (∑ ω, (∏ i, q (ω i)) * (stoppedC X a n ω).1) / a := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun ω _ => by rw [mul_div_assoc']
  -- событие ∃t ≤ n: a ≤ L_t влечёт hitC: a ≤ L_t на префиксе t ⇒ флаг к t+1; липкость до n
  have hmono : ∀ ω : Fin n → V, (∃ t : ℕ, ∃ ht : t ≤ n, a ≤ LC X t (Hagi.Probability.DiscreteVille.pref ω t ht)) → hitC X a n ω := by
    intro ω ⟨t, ht, hle⟩
    rcases t with _ | t
    · exfalso; have h1 : LC X 0 (Hagi.Probability.DiscreteVille.pref ω 0 ht) = 1 := rfl; rw [h1] at hle; linarith
    have ht1 : t + 1 ≤ n := ht
    have h1 : hitC X a (t + 1) (Hagi.Probability.DiscreteVille.pref ω (t + 1) ht1) :=
      hitC_of_ge X a t _ hle
    exact hitC_mono X a (t + 1) n ht1 ω h1
  calc (∑ ω, (∏ i, q (ω i)) * if (∃ t : ℕ, ∃ ht : t ≤ n, a ≤ LC X t (Hagi.Probability.DiscreteVille.pref ω t ht)) then 1 else 0)
      ≤ ∑ ω, (∏ i, q (ω i)) * ((stoppedC X a n ω).1 / a) :=
        Finset.sum_le_sum fun ω _ => by
          refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => hq0 _)
          split
          · rename_i hev
            have h := hind ω
            rw [ite_eq_left (hmono ω hev)] at h
            exact h
          · exact div_nonneg (hval_nn n ω) ha0.le
    _ = (∑ ω, (∏ i, q (ω i)) * (stoppedC X a n ω).1) / a := hsum
    _ ≤ 1 / a := div_le_div_of_nonneg_right hE ha0.le

/-- Проверка условного супермартингала только в точках `τ j ≤ n`. -/
def hitGridC (X : ∀ t : ℕ, (Fin t → V) → V → ℝ) (a : ℝ) (τ : ℕ → ℕ) (m n : ℕ)
    (hτ : ∀ j, j < m → τ j ≤ n) (ω : Fin n → V) : Prop :=
  ∃ j : ℕ, ∃ hj : j < m, a ≤ LC X (τ j) (Hagi.Probability.DiscreteVille.pref ω (τ j) (hτ j hj))
open Classical in
/-- **Ville на сетке, условная версия**: `P[∃ j < m: L_{τ j} ≥ a] ≤ 1/a` без union-штрафа за `m`
  (событие на сетке вложено в `∃ t ≤ n`). -/
theorem ville_grid_conditional (X : ∀ t : ℕ, (Fin t → V) → V → ℝ) (q : V → ℝ)
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (hX : ∀ (t : ℕ) (ω : Fin t → V), ∑ v, q v * Real.exp (X t ω v) ≤ 1)
    (a : ℝ) (ha : 1 < a) (τ : ℕ → ℕ) (m n : ℕ) (hτ : ∀ j, j < m → τ j ≤ n) :
    prodPq (fun _ : Fin n => q) (fun ω => hitGridC X a τ m n hτ ω) ≤ 1 / a := by
  have hsub : ∀ ω : Fin n → V, hitGridC X a τ m n hτ ω →
      ∃ t : ℕ, ∃ ht : t ≤ n, a ≤ LC X t (Hagi.Probability.DiscreteVille.pref ω t ht) :=
    fun ω ⟨j, hj, hge⟩ => ⟨τ j, hτ j hj, hge⟩
  have hle : prodPq (fun _ : Fin n => q) (fun ω => hitGridC X a τ m n hτ ω)
      ≤ prodPq (fun _ : Fin n => q)
        (fun ω => ∃ t : ℕ, ∃ ht : t ≤ n, a ≤ LC X t (Hagi.Probability.DiscreteVille.pref ω t ht)) := by
    unfold prodPq
    apply Finset.sum_le_sum
    intro ω _
    simp only []
    by_cases h : hitGridC X a τ m n hτ ω
    · rw [ite_eq_left h, ite_eq_left (hsub ω h)]
    · have hn : (0:ℝ) ≤ prodDens (fun _ : Fin n => q) ω := prodDens_nonneg (fun _ => ⟨hq0, hq1⟩) ω
      have hi : (0:ℝ) ≤ (if (∃ t : ℕ, ∃ ht : t ≤ n, a ≤ LC X t (Hagi.Probability.DiscreteVille.pref ω t ht)) then (1:ℝ) else 0) := by
        split <;> norm_num
      simp only [h, ite_false, mul_zero]
      exact mul_nonneg hn hi
  exact hle.trans (ville_conditional X q hq0 hq1 hX a ha n)

set_option maxHeartbeats 1000000 in
/-- **Условный супермартингал с логарифмическими приращениями** (шаг Thm 4.1,
Martinez-Taboada, Ramdas 2025): если на каждом прошлом `ω` шаговой множитель имеет среднее
не выше единицы (`Σ v, q v · e^{X t ω v} ≤ 1`), то `E[L_n] ≤ 1` для всех `n`.
Нормировка весов не нужна. -/
theorem LC_prodE_le_one (X : ∀ t : ℕ, (Fin t → V) → V → ℝ) (q : V → ℝ)
    (hq0 : ∀ v, 0 ≤ q v)
    (hX : ∀ (t : ℕ) (ω : Fin t → V), ∑ v, q v * Real.exp (X t ω v) ≤ 1) :
    ∀ (n : ℕ), prodE (fun _ : Fin n => q) (LC X n) ≤ 1 := by
  intro n
  induction n with
  | zero =>
      have : (LC X 0) = (fun _ : Fin 0 → V => (1:ℝ)) := by funext ω; rfl
      rw [this]
      exact le_of_eq (prodE_zero _ 1)
  | succ n ih =>
      have hsnoc := prodE_snoc (fun _ : Fin (n + 1) => q) (LC X (n + 1))
      rw [hsnoc]
      calc (∑ ω : Fin n → V, (∏ i, q (ω i))
              * ∑ v, q v * LC X (n + 1) (Fin.snoc (α := fun _ => V) ω v))
          ≤ ∑ ω : Fin n → V, (∏ i, q (ω i)) * LC X n ω := by
            refine Finset.sum_le_sum fun ω _ =>
              mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => hq0 _)
            simp only [LC, Fin.snoc_castSucc, Fin.snoc_last]
            have hid : (fun j : Fin n => ω j) = ω := rfl
            rw [hid]
            have hterm : ∀ x, q x * (LC X n ω * Real.exp (X n ω x))
                = LC X n ω * (q x * Real.exp (X n ω x)) := fun x => by ring
            rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.mul_sum]
            refine le_trans (mul_le_mul_of_nonneg_left (hX n ω) (LC_nonneg X n ω)) ?_
            rw [mul_one]
        _ = prodE (fun _ : Fin n => q) (LC X n) := rfl
        _ ≤ 1 := ih

open Hagi.Probability.WsrKernel Hagi.Probability.WsrKernelPointwise in
/-- **Thm 4.1 + Ville** (Martinez-Taboada, Ramdas 2025). На шаге `t` по прошлому `ω` заданы
предсказуемые `lam`, `del` и величина `Y t ω v` (зависит от нового наблюдения `v`), причём
`Y` центрирована (`Σ q Y = 0`) и `Y − del ≥ −1`. Тогда для логарифма шагового множителя
`X t ω v = lam·Y − ψ_E(lam)·(Y − del)²` выполнено `P[∃ t ≤ n: a ≤ L_t] ≤ 1/a`. -/
theorem mr_ville {Y : ∀ t : ℕ, (Fin t → V) → V → ℝ}
    (lam del : ∀ t : ℕ, (Fin t → V) → ℝ) (q : V → ℝ)
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (hmean : ∀ (t : ℕ) (ω : Fin t → V), ∑ v, q v * Y t ω v = 0)
    (hZ : ∀ (t : ℕ) (ω : Fin t → V) (v : V), -1 ≤ Y t ω v - del t ω)
    (hlam : ∀ (t : ℕ) (ω : Fin t → V), 0 < lam t ω) (hlam1 : ∀ (t : ℕ) (ω : Fin t → V), lam t ω < 1)
    (a : ℝ) (ha : 1 < a) (n : ℕ) :
    prodPq (fun _ : Fin n => q)
        (fun ω => ∃ t : ℕ, ∃ ht : t ≤ n, a ≤
          LC (fun t ω v => lam t ω * Y t ω v - psiE (lam t ω) * (Y t ω v - del t ω) ^ 2) t
            (Hagi.Probability.DiscreteVille.pref ω t ht))
      ≤ 1 / a := by
  refine ville_conditional _ q hq0 hq1 ?_ a ha n
  intro t ω
  exact mr_step_full q (Y t ω) (lam t ω) (del t ω) hq0 hq1 (hmean t ω) (hZ t ω)
    (hlam t ω) (hlam1 t ω)

/-- **Логарифм процесса:** `L_t = exp(Σ_{i<t} X_i(ω_{<i}, ω_i))`. -/
def Lsum (X : ∀ t : ℕ, (Fin t → V) → V → ℝ) : (t : ℕ) → (Fin t → V) → ℝ
  | 0, _ => 0
  | (t + 1), ω => Lsum X t (fun j => ω j.castSucc) + X t (fun j => ω j.castSucc) (ω (Fin.last t))

omit [Fintype V] [Nonempty V] in
theorem LC_eq_exp_Lsum (X : ∀ t : ℕ, (Fin t → V) → V → ℝ) :
    ∀ (t : ℕ) (ω : Fin t → V), LC X t ω = Real.exp (Lsum X t ω) := by
  intro t
  induction t with
  | zero => intro ω; simp [LC, Lsum]
  | succ t ih =>
      intro ω
      simp only [LC, Lsum]
      rw [ih (fun j => ω j.castSucc), Real.exp_add]


open Hagi.Probability in
/-- **Ville в форме логарифма:** `P[∃ t ≤ n: ln a ≤ Σ_{i<t} X_i] ≤ 1/a`. -/
theorem ville_conditional_log (X : ∀ t : ℕ, (Fin t → V) → V → ℝ) (q : V → ℝ)
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (hX : ∀ (t : ℕ) (ω : Fin t → V), ∑ v, q v * Real.exp (X t ω v) ≤ 1) (a : ℝ) (ha : 1 < a)
    (n : ℕ) :
    prodPq (fun _ : Fin n => q)
      (fun ω => ∃ t : ℕ, ∃ ht : t ≤ n,
        Real.log a ≤ Lsum X t (Hagi.Probability.DiscreteVille.pref ω t ht)) ≤ 1 / a := by
  refine le_trans ?_ (ville_conditional X q hq0 hq1 hX a ha n)
  exact prodPq_mono (fun _ : Fin n => q) (fun i => ⟨hq0, hq1⟩) _ _ (fun ω h => by
    obtain ⟨t, ht, hle⟩ := h
    refine ⟨t, ht, ?_⟩
    have : a ≤ LC X t (Hagi.Probability.DiscreteVille.pref ω t ht) := by
      rw [LC_eq_exp_Lsum]
      exact (Real.log_le_iff_le_exp (lt_trans zero_lt_one ha)).mp hle
    exact this)

open Hagi.Probability in
/-- **Разложение взвешенной суммы остатков (Cor 4.3).** Для наблюдений `x i ∈ [0,1]`,
предсказуемых точек `mh i`, весов `w i` и констант `μ, σ²`:
`Σ w i·[(x i − mh i)² − σ² − (mh i − μ)²] = W·(D − E − σ²)`, где `W = Σ w`,
`D = Σw(x−mh)²/W`, `E = Σw(mh−μ)²/W`. -/
theorem mr_sum_decomp {n : ℕ} (x mh w : Fin n → ℝ) (μ σ2 : ℝ) (hW : 0 < ∑ i, w i) :
    (∑ i, w i * ((x i - mh i) ^ 2 - σ2 - (mh i - μ) ^ 2))
      = (∑ i, w i) * ((∑ i, w i * (x i - mh i) ^ 2) / (∑ i, w i)
          - (∑ i, w i * (mh i - μ) ^ 2) / (∑ i, w i) - σ2) := by
  have hW0 : (∑ i, w i) ≠ 0 := ne_of_gt hW
  have hsq : ∀ i, w i * ((x i - mh i) ^ 2 - σ2 - (mh i - μ) ^ 2)
      = w i * (x i - mh i) ^ 2 - w i * (mh i - μ) ^ 2 - w i * σ2 := by intro i; ring
  rw [Finset.sum_congr rfl (fun i _ => hsq i), Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have hconst : (∑ i, w i * σ2) = (∑ i, w i) * σ2 := by rw [Finset.sum_mul]
  rw [hconst]
  field_simp

open Hagi.Probability Hagi.Probability.WsrKernel in
/-- **Cor 4.3 — верхняя anytime-граница для дисперсии** (Martinez-Taboada, Ramdas 2025).
Наблюдение `X t ω v ∈ [0,1]` (границы входят в посылки через `Y`), `mh`, `lam`, `del`
предсказуемы; на каждом прошлом остаток `Y = (X − mh)² − σ² − (mh − μ)²` центрирован и
`Y − del ≥ −1`. Тогда `P[∃t ≤ n: ln(1/α) ≤ Σ_{i<t}(λY − ψ_E(λ)(Y − δ)²)] ≤ α`; на
дополнении по `mr_sum_decomp` выполнено `σ² < D_t − E_t + R_t ≤ D_t + R_t`. -/
theorem mr_upper_cs {X : ∀ t : ℕ, (Fin t → V) → V → ℝ}
    (mh lam del : ∀ t : ℕ, (Fin t → V) → ℝ) (μ σ2 : ℝ) (q : V → ℝ)
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (hmean : ∀ (t : ℕ) (ω : Fin t → V),
      ∑ v, q v * ((X t ω v - mh t ω) ^ 2 - σ2 - (mh t ω - μ) ^ 2) = 0)
    (hZ : ∀ (t : ℕ) (ω : Fin t → V) (v : V),
      -1 ≤ (X t ω v - mh t ω) ^ 2 - σ2 - (mh t ω - μ) ^ 2 - del t ω)
    (hlam : ∀ (t : ℕ) (ω : Fin t → V), 0 < lam t ω)
    (hlam1 : ∀ (t : ℕ) (ω : Fin t → V), lam t ω < 1)
    (α : ℝ) (hα : 0 < α) (hα1 : α < 1) (n : ℕ) :
    prodPq (fun _ : Fin n => q)
        (fun ω => ∃ t : ℕ, ∃ ht : t ≤ n,
          Real.log (1 / α) ≤ Lsum (fun t ω v =>
            lam t ω * ((X t ω v - mh t ω) ^ 2 - σ2 - (mh t ω - μ) ^ 2)
              - psiE (lam t ω) * ((X t ω v - mh t ω) ^ 2 - σ2 - (mh t ω - μ) ^ 2
                - del t ω) ^ 2) t (Hagi.Probability.DiscreteVille.pref ω t ht))
      ≤ α := by
  have ha : 1 < 1 / α := by
    rw [one_div, one_lt_inv_iff₀]
    exact ⟨hα, hα1⟩
  set_option maxHeartbeats 1000000 in
  have hstep : ∀ (t : ℕ) (ω : Fin t → V), ∑ v, q v * Real.exp
      (lam t ω * ((X t ω v - mh t ω) ^ 2 - σ2 - (mh t ω - μ) ^ 2)
        - psiE (lam t ω) * ((X t ω v - mh t ω) ^ 2 - σ2 - (mh t ω - μ) ^ 2 - del t ω) ^ 2) ≤ 1 := by
    intro t ω
    exact Hagi.Probability.WsrKernelPointwise.mr_step_full q
      (fun v => (X t ω v - mh t ω) ^ 2 - σ2 - (mh t ω - μ) ^ 2) (lam t ω) (del t ω)
      hq0 hq1 (hmean t ω) (hZ t ω) (hlam t ω) (hlam1 t ω)
  have h := ville_conditional_log (fun t ω v =>
    lam t ω * ((X t ω v - mh t ω) ^ 2 - σ2 - (mh t ω - μ) ^ 2)
      - psiE (lam t ω) * ((X t ω v - mh t ω) ^ 2 - σ2 - (mh t ω - μ) ^ 2 - del t ω) ^ 2)
    q hq0 hq1 hstep (1 / α) ha n
  refine le_trans h ?_
  rw [one_div_div, div_one]

omit [Fintype V] [Nonempty V] in
/-- `Lsum` для процесса, не зависящего от прошлого, — сумма по координатам. -/
theorem Lsum_eq_sum_of_const (g : V → ℝ) :
    ∀ (t : ℕ) (ω : Fin t → V),
      Lsum (fun _ _ v => g v) t ω = ∑ i, g (ω i) := by
  intro t
  induction t with
  | zero => intro ω; simp [Lsum]
  | succ t ih =>
      intro ω
      simp only [Lsum]
      rw [ih (fun j => ω j.castSucc), Fin.sum_univ_castSucc]

open Hagi.Probability.WsrKernel in
omit [Fintype V] [Nonempty V] in
/-- Разложение `Lsum` для шага `X v = λ(f v − μ) − ψ_E(λ)(f v − μ)²`. -/
theorem Lsum_mp_decomp (f : V → ℝ) (μ lam : ℝ) :
    ∀ (t : ℕ) (ω : Fin t → V),
      Lsum (fun _ _ v => lam * (f v - μ) - psiE lam * (f v - μ) ^ 2) t ω
        = lam * (∑ i, (f (ω i) - μ)) - psiE lam * (∑ i, (f (ω i) - μ) ^ 2) := by
  intro t ω
  rw [Lsum_eq_sum_of_const (fun v => lam * (f v - μ) - psiE lam * (f v - μ) ^ 2) t ω]
  have hterm : ∀ i, lam * (f (ω i) - μ) - psiE lam * (f (ω i) - μ) ^ 2
      = lam * (f (ω i) - μ) - psiE lam * ((f (ω i) - μ) ^ 2) := fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]

open scoped Classical in
-- разрешимые инстансы по путям + два развёртывания prodPq превышают бюджет по умолчанию
set_option maxHeartbeats 1000000 in
/-- **Anytime-стоп с эмпирическим κ: разделение δ.** Пусть процесс остановки `X`
(напр. `λ·d − κ_t`, где `κ_t` — по эмпирической дисперсии прошлых окон) на событии
`G` («все прошлые оценки дисперсии консервативны») совпадает с процессом `X'`,
удовлетворяющим условной посылке Вилье. Тогда вероятность остановки
`≤ 1/a + P(Gᶜ)`: уровень `δ` обязан быть разделён между порогом и оценкой
дисперсии. Без этого разделения anytime-стоп с эмпирической `κ_t` не валиден. -/
theorem ville_stop_on_good {V : Type} [Fintype V] [Nonempty V]
    (X X' : ∀ t : ℕ, (Fin t → V) → V → ℝ) (q : V → ℝ)
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (hX' : ∀ (t : ℕ) (ω : Fin t → V), ∑ v, q v * Real.exp (X' t ω v) ≤ 1)
    (n : ℕ) (G : (Fin n → V) → Prop)
    (hG : ∀ (ω : Fin n → V), G ω → ∀ (t : ℕ) (ht : t ≤ n),
      Lsum X t (Hagi.Probability.DiscreteVille.pref ω t ht)
        = Lsum X' t (Hagi.Probability.DiscreteVille.pref ω t ht))
    (a : ℝ) (ha : 1 < a) :
    prodPq (fun _ : Fin n => q)
      (fun ω => ∃ t : ℕ, ∃ ht : t ≤ n,
        Real.log a ≤ Lsum X t (Hagi.Probability.DiscreteVille.pref ω t ht))
      ≤ 1 / a + prodPq (fun _ : Fin n => q) (fun ω => ¬ G ω) := by
  classical
  have hsub : ∀ ω : Fin n → V, (∃ t : ℕ, ∃ ht : t ≤ n,
        Real.log a ≤ Lsum X t (DiscreteVille.pref ω t ht)) →
      (∃ t : ℕ, ∃ ht : t ≤ n, Real.log a ≤ Lsum X' t (DiscreteVille.pref ω t ht)) ∨ ¬ G ω := by
    intro ω hS
    by_cases hGω : G ω
    · left
      obtain ⟨t, ht, hle⟩ := hS
      exact ⟨t, ht, by rw [← hG ω hGω t ht]; exact hle⟩
    · right; exact hGω
  have hv : prodPq (fun _ : Fin n => q) (fun ω => ∃ t : ℕ, ∃ ht : t ≤ n,
      Real.log a ≤ Lsum X' t (DiscreteVille.pref ω t ht)) ≤ 1 / a :=
    ville_conditional_log X' q hq0 hq1 hX' a ha n
  have hU : prodPq (fun _ : Fin n => q) (fun ω => ∃ t : ℕ, ∃ ht : t ≤ n,
        Real.log a ≤ Lsum X t (DiscreteVille.pref ω t ht))
      ≤ prodPq (fun _ : Fin n => q) (fun ω =>
          (∃ t : ℕ, ∃ ht : t ≤ n, Real.log a ≤ Lsum X' t (DiscreteVille.pref ω t ht)) ∨ ¬ G ω) :=
    prodPq_mono (fun _ : Fin n => q) (fun i => ⟨fun v => hq0 v, hq1⟩) _ _ hsub
  calc prodPq (fun _ : Fin n => q) (fun ω => ∃ t : ℕ, ∃ ht : t ≤ n,
        Real.log a ≤ Lsum X t (DiscreteVille.pref ω t ht))
      ≤ prodPq (fun _ : Fin n => q) (fun ω =>
          (∃ t : ℕ, ∃ ht : t ≤ n, Real.log a ≤ Lsum X' t (DiscreteVille.pref ω t ht)) ∨ ¬ G ω) := hU
    _ ≤ prodPq (fun _ : Fin n => q) (fun ω => ∃ t : ℕ, ∃ ht : t ≤ n,
          Real.log a ≤ Lsum X' t (DiscreteVille.pref ω t ht))
        + prodPq (fun _ : Fin n => q) (fun ω => ¬ G ω) :=
      prodPq_union_le _ (fun i => ⟨fun v => hq0 v, hq1⟩) _ _
    _ ≤ 1 / a + prodPq (fun _ : Fin n => q) (fun ω => ¬ G ω) := add_le_add hv (le_refl _)



/-- Сумма по `Bool` для симметричного `±c` равна `cosh(λc)`. -/
theorem bool_sym_sum_eq (c lam : ℝ) :
    (∑ v : Bool, (1 / 2 : ℝ) * Real.exp (lam * (if v then c else -c)))
      = Real.cosh (lam * c) := by
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [show lam * -c = -(lam * c) by ring, Real.cosh_eq]
  ring

/-- **Отрицательный результат: plug-in эмпирическая дисперсия без пола нарушает
    посылку Вилье.** Пустая история даёт `σ̂² = 0` ⇒ `κ = 0`, а на симметричном `±c`
    условное `E[e^{λd−κ}] = cosh(λc) > 1`. То есть running sample variance сама по себе
    не даёт условного `E[e^{λd−κ}] ≤ 1` ни для какой истории. -/
theorem plugin_empvar_zero_fails (c lam : ℝ) (hc : 0 < c) (hlam : 0 < lam) :
    1 < (∑ v : Bool, (1 / 2 : ℝ) * Real.exp (lam * (if v then c else -c) - 0)) := by
  rw [show (∑ v : Bool, (1 / 2 : ℝ) * Real.exp (lam * (if v then c else -c) - 0))
      = Real.cosh (lam * c) by
    have h : ∀ v : Bool, (1 / 2 : ℝ) * Real.exp (lam * (if v then c else -c) - 0)
        = (1 / 2 : ℝ) * Real.exp (lam * (if v then c else -c)) := fun v => by ring_nf
    rw [Finset.sum_congr rfl fun v _ => h v, bool_sym_sum_eq]]
  have hpos : 0 < lam * c := mul_pos hlam hc
  have h1 : 1 < Real.exp (lam * c) := Real.one_lt_exp_iff.mpr hpos
  have hne : Real.exp (lam * c) ≠ 1 := by linarith
  have hsq : 0 < (Real.exp (lam * c) - 1) ^ 2 := by positivity
  have hkey : 0 < Real.exp (lam * c) - 2 + Real.exp (-(lam * c)) := by
    have he : (Real.exp (lam * c) - 1) ^ 2 / Real.exp (lam * c)
        = Real.exp (lam * c) - 2 + Real.exp (-(lam * c)) := by
      rw [Real.exp_neg]; field_simp; ring
    rw [← he]; positivity
  rw [Real.cosh_eq]
  linarith

/-- **Дуальная форма: у plug-in есть обязательный пол.** Если при `κ` условное
    `E[e^{λd−κ}] ≤ 1` выполняется на худшем случае `±c`, то `κ ≥ ln cosh(λc)`.
    Иной эмпирический `κ` без такого пола невалиден. -/
theorem plugin_needs_floor (c lam κ : ℝ)
    (h : (∑ v : Bool, (1 / 2 : ℝ) * Real.exp (lam * (if v then c else -c) - κ)) ≤ 1) :
    Real.log (Real.cosh (lam * c)) ≤ κ := by
  have hsum : (∑ v : Bool, (1 / 2 : ℝ) * Real.exp (lam * (if v then c else -c) - κ))
      = Real.cosh (lam * c) * Real.exp (-κ) := by
    have hstep : ∀ v : Bool, (1 / 2 : ℝ) * Real.exp (lam * (if v then c else -c) - κ)
        = Real.exp (-κ) * ((1 / 2 : ℝ) * Real.exp (lam * (if v then c else -c))) := by
      intro v; rw [mul_left_comm, ← Real.exp_add]; ring_nf
    rw [Finset.sum_congr rfl fun v _ => hstep v, ← Finset.mul_sum, bool_sym_sum_eq, mul_comm]
  rw [hsum] at h
  have hcosh : 0 < Real.cosh (lam * c) := Real.cosh_pos _
  have hexp : 0 < Real.exp (-κ) := Real.exp_pos _
  have h2 : Real.cosh (lam * c) ≤ Real.exp κ := by
    have hdiv : Real.cosh (lam * c) * Real.exp (-κ) / Real.exp (-κ) ≤ 1 / Real.exp (-κ) :=
      div_le_div_of_nonneg_right h hexp.le
    rw [mul_div_assoc, div_self hexp.ne', mul_one] at hdiv
    have e : 1 / Real.exp (-κ) = Real.exp κ := by
      rw [Real.exp_neg]; field_simp
    rwa [e] at hdiv
  calc Real.log (Real.cosh (lam * c)) ≤ Real.log (Real.exp κ) :=
        Real.log_le_log hcosh h2
    _ = κ := Real.log_exp κ


/-- **Выпуклая линейная мажоранта экспоненты на отрезке.** При `|x| ≤ c`, `c > 0`:
    `exp(λx) ≤ cosh(λc) + (x/c)·sinh(λc)`.
    Доказательство: выпуклость `Real.exp` на хорде между `λc` и `−λc`
    (веса `t = (x/c+1)/2`, `1−t`); знак слагаемого `x` переворачивает хорду в нужную сторону. -/
lemma exp_mul_le_affine {c lam x : ℝ} (hc : 0 < c) (hx : |x| ≤ c) :
    Real.exp (lam * x) ≤ Real.cosh (lam * c) + (x / c) * Real.sinh (lam * c) := by
  have ht0 : 0 ≤ (x / c + 1) / 2 := by
    have h1 : -1 ≤ x / c := by
      rw [le_div_iff₀ hc]
      have := (abs_le.mp hx).1
      linarith
    linarith
  have ht1 : 0 ≤ 1 - (x / c + 1) / 2 := by
    have h2 : x / c ≤ 1 := by
      rw [div_le_iff₀ hc]
      have := (abs_le.mp hx).2
      linarith
    linarith
  have hconv := convexOn_exp
  have := hconv.2 (Set.mem_univ (lam * c)) (Set.mem_univ (-(lam * c)))
    ht0 ht1 (by ring)
  have hpt : ((x / c + 1) / 2) • (lam * c) + ((1 - (x / c + 1) / 2)) • (-(lam * c))
      = lam * x := by
    simp only [smul_eq_mul]
    have hcne : c ≠ 0 := by positivity
    field_simp
    ring
  rw [hpt] at this
  simp only [smul_eq_mul] at this
  have hR : ((x / c + 1) / 2) * Real.exp (lam * c)
      + (1 - (x / c + 1) / 2) * Real.exp (-(lam * c))
      = Real.cosh (lam * c) + (x / c) * Real.sinh (lam * c) := by
    rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]; ring
  rwa [hR] at this

/-- **Достаточное направление пола: любое ограниченное распределение с нулевым средним
    укладывается в `cosh(λc)`.** `Σ_v q(v)·e^{λX(v)} ≤ cosh(λc)` при `|X| ≤ c`,
    `q ≥ 0`, `Σq = 1`, `Σ q·X = 0`. Доказательство: линейная мажоранта
    `exp_mul_le_affine` усредняется, слагаемое с `sinh` гибнет из-за нулевого среднего. -/
theorem mean_zero_exp_le_cosh {V : Type} [Fintype V] (q : V → ℝ) (X : V → ℝ)
    (c lam : ℝ) (hc : 0 < c) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (hX : ∀ v, |X v| ≤ c) (hmean : ∑ v, q v * X v = 0) :
    ∑ v, q v * Real.exp (lam * X v) ≤ Real.cosh (lam * c) := by
  have hcne : c ≠ 0 := by positivity
  have hstep : ∀ v, q v * Real.exp (lam * X v)
      ≤ q v * (Real.cosh (lam * c) + (X v / c) * Real.sinh (lam * c)) :=
    fun v => mul_le_mul_of_nonneg_left (exp_mul_le_affine hc (hX v)) (hq0 v)
  calc ∑ v, q v * Real.exp (lam * X v)
      ≤ ∑ v, q v * (Real.cosh (lam * c) + (X v / c) * Real.sinh (lam * c)) :=
        Finset.sum_le_sum fun v _ => hstep v
    _ = Real.cosh (lam * c) * ∑ v, q v
        + (Real.sinh (lam * c) / c) * ∑ v, q v * X v := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro v _
        field_simp
    _ = Real.cosh (lam * c) := by
        rw [hq1, hmean]
        ring

/-- **Пол `κ = ln cosh(λc)` достаточен для условной посылки Вилье** при нулевом
    условном среднем и `|d| ≤ c`: `Σ_v q(v)·e^{λd(v) − ln cosh(λc)} ≤ 1`.
    Вместе с `plugin_needs_floor` (необходимость) даёт точный критерий. -/
theorem plugin_floor_sufficient {V : Type} [Fintype V] (q : V → ℝ) (X : V → ℝ)
    (c lam : ℝ) (hc : 0 < c) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (hX : ∀ v, |X v| ≤ c) (hmean : ∑ v, q v * X v = 0) :
    (∑ v, q v * Real.exp (lam * X v - Real.log (Real.cosh (lam * c)))) ≤ 1 := by
  have hcosh : 0 < Real.cosh (lam * c) := Real.cosh_pos _
  have hfac : Real.exp (-Real.log (Real.cosh (lam * c))) = (Real.cosh (lam * c))⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hcosh]
  have hsplit : (∑ v, q v * Real.exp (lam * X v - Real.log (Real.cosh (lam * c))))
      = Real.exp (-Real.log (Real.cosh (lam * c)))
        * ∑ v, q v * Real.exp (lam * X v) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    have hev : Real.exp (lam * X v - Real.log (Real.cosh (lam * c)))
        = Real.exp (-Real.log (Real.cosh (lam * c))) * Real.exp (lam * X v) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hev]
    ring
  rw [hsplit, hfac]
  have hsum := mean_zero_exp_le_cosh q X c lam hc hq0 hq1 hX hmean
  calc (Real.cosh (lam * c))⁻¹ * ∑ v, q v * Real.exp (lam * X v)
      ≤ (Real.cosh (lam * c))⁻¹ * Real.cosh (lam * c) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := by field_simp

/-- **Пол `κ` — необходимое и достаточное условие** для всех ограниченных
    распределений с нулевым средним: условная посылка Вилье
    `Σ_v q(v)·e^{λd − κ} ≤ 1` верна для всех таких законов ⟺ `ln cosh(λc) ≤ κ`.
    (⇒) — худший случай `±c` (`plugin_needs_floor`), (⇐) — `plugin_floor_sufficient`
    и монотонность `e^{−κ}`. Это закрывает правило anytime-стопа с plug-in дисперсией. -/
theorem plugin_floor_iff (c lam κ : ℝ) (hc : 0 < c) :
    (∀ (V : Type) [Fintype V] (q X : V → ℝ), (∀ v, 0 ≤ q v) → (∑ v, q v = 1) →
      (∀ v, |X v| ≤ c) → (∑ v, q v * X v = 0) →
      (∑ v, q v * Real.exp (lam * X v - κ)) ≤ 1)
    ↔ Real.log (Real.cosh (lam * c)) ≤ κ := by
  constructor
  · intro hall
    have h := hall Bool (fun _ => (1 / 2 : ℝ)) (fun v => if v then c else -c)
      (fun _ => by norm_num) (by simp)
      (fun v => by cases v <;> simp [abs_of_pos hc, abs_neg])
      (by simp)
    exact plugin_needs_floor c lam κ h
  · intro hκ V _ q X hq0 hq1 hX hmean
    have hcosh : 0 < Real.cosh (lam * c) := Real.cosh_pos _
    have hfac : Real.exp (-Real.log (Real.cosh (lam * c))) = (Real.cosh (lam * c))⁻¹ := by
      rw [Real.exp_neg, Real.exp_log hcosh]
    have hsplit : (∑ v, q v * Real.exp (lam * X v - κ))
        = Real.exp (-κ) * ∑ v, q v * Real.exp (lam * X v) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      have hev : Real.exp (lam * X v - κ) = Real.exp (-κ) * Real.exp (lam * X v) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hev]; ring
    rw [hsplit]
    have hle : Real.exp (-κ) ≤ (Real.cosh (lam * c))⁻¹ := by
      rw [← hfac]
      exact Real.exp_le_exp.mpr (by linarith)
    have hsum := mean_zero_exp_le_cosh q X c lam hc hq0 hq1 hX hmean
    calc Real.exp (-κ) * ∑ v, q v * Real.exp (lam * X v)
        ≤ (Real.cosh (lam * c))⁻¹ * Real.cosh (lam * c) :=
          mul_le_mul hle hsum (Finset.sum_nonneg fun v _ =>
            mul_nonneg (hq0 v) (Real.exp_pos _).le) (by positivity)
      _ = 1 := by field_simp


end Hagi.Probability.DiscreteVilleConditional
