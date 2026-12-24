/-
Copyright (c) 2026 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/
import Hagi.Math.Foundations.Hoeffding
import Hagi.Probability.ChernoffCGF

/-!
# CertifiedEstimator — h_emp_* → confidence-certified

Посылки `h_emp_*` — измеренные
эмпирические константы, входящие в теоремы как гипотезы. Этот
модуль строит первый механизм их сертификации: классический
Hoeffding bound на КОНЕЧНОМ произведении пространств, целиком в
стиле репозитория (Fintype-суммы, события — Finset-фильтры,
без MeasureTheory).

**Что доказано:**

* prodPf_univ — нормальность (факторизация `Finset.prod_univ_sum`).
* `prodE_exp_sum` — независимость в mgf-форме: E[e^{Σ gᵢ(ωᵢ)}]
  факторизуется в произведение пер-координатных ожиданий.
* `markov_ge` — конечный Markov: c·P(A) ≤ E[f] при f ≥ c на A.
* `coord_mgf_bound` — пер-координатная chord-лемма (из
  `mgf_hoeffding_ab` PoEBound): для X ∈ [0,1] E[e^{λ(X−μ)}] ≤ e^{λ²/8}.
* `hoeffding_chernoff` — P(ΣXᵢ − Σμᵢ ≥ t) ≤ exp(−λt + nλ²/8).
* `hoeffding_tail` — оптимум λ = 4t/n: P(ΣXᵢ − Σμᵢ ≥ t) ≤ e^{−2t²/n}.
* `hoeffding_mean_tail`, `hoeffding_mean_tail_low`,
  `hoeffding_two_sided` — для среднего (t = nε):
  P(μ̂ − μ ≥ ε) ≤ e^{−2nε²}; двусторонняя ≤ 2e^{−2nε²}.
* `cert_upper`, `cert_lower` — односторонние доверительные границы.
* `certified_premise` — МОСТ: измеренный margin
  ΣÂ + 2nε ≤ ΣB̂ (парные выборки) сертифицирует истинность
  μ_A ≤ μ_B с вероятностью ≥ 1 − 2e^{−2nε²} — форма, в которую
  переводятся посылки `h_emp_` (γ, ρ, β, пороги) из GainRenewal /
  FrontierScaling / SafeQPRobust.

**Честная граница**: репрезентативность выборки (координатные
распределения = распределения измерений) остаётся на стороне
измерения; модуль сертифицирует СТАТИСТИЧЕСКУЮ часть моста
(концентрация + union bound).
-/

open Finset Real

namespace Hagi.Probability
open Hagi.Foundations

variable {V : Type} [Fintype V] [Nonempty V]

/-! ## Конечное произведение пространств -/

/-- Плотность произведения независимых координатных распределений. -/
def prodDens {n : ℕ} (p : Fin n → V → ℝ) (ω : Fin n → V) : ℝ := ∏ i, p i (ω i)

/-- Математическое ожидание на произведении (конечная сумма). -/
def prodE {n : ℕ} (p : Fin n → V → ℝ) (f : (Fin n → V) → ℝ) : ℝ :=
  ∑ ω, prodDens p ω * f ω

/-- Вероятность события-предиката. -/
def prodPq {n : ℕ} (p : Fin n → V → ℝ) (q : (Fin n → V) → Prop)
    [DecidablePred q] : ℝ :=
  prodE p (fun ω => if q ω then (1:ℝ) else 0)

/-- Предикат «координатные веса — вероятностные векторы». -/
def IsProbSys {n : ℕ} (p : Fin n → V → ℝ) : Prop :=
  ∀ i, (∀ v, 0 ≤ p i v) ∧ ∑ v, p i v = 1

theorem prodDens_nonneg {n : ℕ} {p : Fin n → V → ℝ} (hp : IsProbSys p)
    (ω : Fin n → V) : 0 ≤ prodDens p ω :=
  Finset.prod_nonneg fun i _ => (hp i).1 (ω i)

/-- Факторизация суммы по пространству функций (независимость). -/
theorem sum_prod_factor {n : ℕ} (f : ∀ _i : Fin n, V → ℝ) :
    ∑ ω : Fin n → V, ∏ i, f i (ω i) = ∏ i, ∑ v, f i v := by
  classical
  have h := Finset.prod_univ_sum (t := fun _ => (Finset.univ : Finset V)) f
  rw [Fintype.piFinset_univ] at h
  exact h.symm

/-- Нормальность: полная масса произведения равна 1. -/
theorem prodE_one {n : ℕ} (p : Fin n → V → ℝ) (hp : IsProbSys p) :
    prodE p (fun _ => (1:ℝ)) = 1 := by
  unfold prodE prodDens
  simp only [mul_one]
  rw [sum_prod_factor]
  exact Finset.prod_eq_one fun i _ => (hp i).2

/-- Верхняя граница вероятности: P(q) ≤ 1. -/
theorem prodPq_le_one {n : ℕ} (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (q : (Fin n → V) → Prop) [DecidablePred q] : prodPq p q ≤ 1 := by
  have h1 : prodPq p q ≤ prodE p (fun _ => (1:ℝ)) := by
    unfold prodPq prodE
    refine Finset.sum_le_sum fun ω _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (prodDens_nonneg hp ω)
    by_cases h : q ω <;> simp [h]
  rw [prodE_one p hp] at h1
  exact h1

/-- Дополнение: P(¬q) = 1 − P(q). -/
theorem prodPq_compl {n : ℕ} (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (q : (Fin n → V) → Prop) [DecidablePred q] :
    prodPq p (fun ω => ¬ q ω) = 1 - prodPq p q := by
  classical
  have hsplit : prodPq p q + prodPq p (fun ω => ¬ q ω)
      = prodE p (fun _ => (1:ℝ)) := by
    unfold prodPq prodE
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← mul_add]
    congr 1
    by_cases h : q ω <;> simp [h]
  rw [prodE_one p hp] at hsplit
  linarith

/-- Монотонность вероятности. -/
theorem prodPq_mono {n : ℕ} (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (q r : (Fin n → V) → Prop) [DecidablePred q] [DecidablePred r]
    (hqr : ∀ ω, q ω → r ω) :
    prodPq p q ≤ prodPq p r := by
  classical
  unfold prodPq prodE
  refine Finset.sum_le_sum fun ω _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (prodDens_nonneg hp ω)
  rcases em (q ω) with h | h
  · rcases em (r ω) with h' | h'
    · simp [h, h']
    · exact absurd (hqr ω h) h'
  · rcases em (r ω) with h' | h'
    · simp [h, h']
    · simp [h, h']

/-- Union bound: P(q ∨ r) ≤ P(q) + P(r). -/
theorem prodPq_union_le {n : ℕ} (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (q r : (Fin n → V) → Prop) [DecidablePred q] [DecidablePred r] :
    prodPq p (fun ω => q ω ∨ r ω) ≤ prodPq p q + prodPq p r := by
  classical
  unfold prodPq prodE
  beta_reduce
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hdens : 0 ≤ prodDens p ω := prodDens_nonneg hp ω
  rcases em (q ω) with h | h <;> rcases em (r ω) with h' | h' <;>
    simp [h, h'] ; nlinarith [hdens]

/-! ## Независимость в mgf-форме -/

/-- MGF суммы факторизуется (независимость координат). -/
theorem prodE_exp_sum {n : ℕ} (p : Fin n → V → ℝ)
    (g : Fin n → V → ℝ) :
    prodE p (fun ω => Real.exp (∑ i, g i (ω i)))
      = ∏ i, ∑ v, p i v * Real.exp (g i v) := by
  unfold prodE prodDens
  have h : ∀ ω : Fin n → V,
      (∏ i, p i (ω i)) * Real.exp (∑ i, g i (ω i))
        = ∏ i, (p i (ω i) * Real.exp (g i (ω i))) := by
    intro ω
    rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  simp only [h]
  exact sum_prod_factor (fun i v => p i v * Real.exp (g i v))

/-! ## Конечный Markov -/

/-- Конечный Markov/Chernoff-шаг: если f ≥ c на событии q и
f ≥ 0 всюду, то c·P(q) ≤ E[f]. -/
theorem markov_ge {n : ℕ} (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (f : (Fin n → V) → ℝ) (hf : ∀ ω, 0 ≤ f ω) (c : ℝ)
    (q : (Fin n → V) → Prop) [DecidablePred q]
    (hA : ∀ ω, q ω → c ≤ f ω) :
    c * prodPq p q ≤ prodE p f := by
  classical
  have hfinal : prodE p (fun ω => if q ω then c else 0) = c * prodPq p q := by
    unfold prodPq prodE
    beta_reduce
    have hpoint : (fun ω => prodDens p ω * (if q ω then c else 0))
        = fun ω => c * (prodDens p ω * (if q ω then (1:ℝ) else 0)) := by
      funext ω
      by_cases h : q ω <;> simp [h] ; ring
    rw [hpoint, Finset.mul_sum]
  have hmid : prodE p (fun ω => if q ω then c else 0)
      ≤ prodE p (fun ω => if q ω then f ω else 0) := by
    unfold prodE
    refine Finset.sum_le_sum fun ω _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (prodDens_nonneg hp ω)
    rcases em (q ω) with h | h
    · simp only [ite_eq_left h]
      exact hA ω h
    · simp [h]
  have hlast : prodE p (fun ω => if q ω then f ω else 0) ≤ prodE p f := by
    unfold prodE
    refine Finset.sum_le_sum fun ω _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (prodDens_nonneg hp ω)
    rcases em (q ω) with h | h
    · simp [h]
    · simp [h, hf ω]
  calc c * prodPq p q = prodE p (fun ω => if q ω then c else 0) := hfinal.symm
    _ ≤ prodE p (fun ω => if q ω then f ω else 0) := hmid
    _ ≤ prodE p f := hlast

/-! ## Мультипликативная монотонность (для ℝ; MulLeftMono-инстанс
недоступен в текущем Mathlib module-изоляции) -/

theorem prod_le_prod_real {n : ℕ} (F G : Fin n → ℝ)
    (hF : ∀ i, 0 ≤ F i) (hFG : ∀ i, F i ≤ G i) :
    ∏ i, F i ≤ ∏ i, G i := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      have hGnn : ∀ i, 0 ≤ G i := fun i => le_trans (hF i) (hFG i)
      have hstep1 : (∏ i : Fin m, F (Fin.castSucc i)) * F (Fin.last m)
          ≤ (∏ i : Fin m, G (Fin.castSucc i)) * F (Fin.last m) :=
        mul_le_mul_of_nonneg_right
          (ih (fun i => F (Fin.castSucc i)) (fun i => G (Fin.castSucc i))
            (fun i => hF (Fin.castSucc i))
            (fun i => hFG (Fin.castSucc i)))
          (hF (Fin.last m))
      have hstep2 : (∏ i : Fin m, G (Fin.castSucc i)) * F (Fin.last m)
          ≤ (∏ i : Fin m, G (Fin.castSucc i)) * G (Fin.last m) :=
        mul_le_mul_of_nonneg_left (hFG (Fin.last m))
          (Finset.prod_nonneg fun i _ => hGnn (Fin.castSucc i))
      exact le_trans hstep1 hstep2

/-! ## Hoeffding -/

/-- Координатное среднее μᵢ = Σ_v pᵢ(v)·Xᵢ(v). -/
def coordMean {n : ℕ} (p : Fin n → V → ℝ) (X : Fin n → V → ℝ) (i : Fin n) : ℝ :=
  ∑ v, p i v * X i v

/-- Центрированная сумма ΣXᵢ(ωᵢ) − Σμᵢ. -/
def centeredSum {n : ℕ} (p : Fin n → V → ℝ) (X : Fin n → V → ℝ)
    (ω : Fin n → V) : ℝ := ∑ i, X i (ω i) - ∑ i, coordMean p X i

/-- Линейный член MGF центрирования равен нулю:
Σ_v p·λ(X−μ) = 0. -/
theorem coord_center_zero {n : ℕ} (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (X : Fin n → V → ℝ) (lam : ℝ) (i : Fin n) :
    ∑ v, p i v * (lam * (X i v - coordMean p X i)) = 0 := by
  set μ := coordMean p X i with hmu
  have h1 : ∑ v, p i v * (lam * (X i v - μ))
      = lam * (∑ v, p i v * X i v - ∑ v, p i v * μ) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hsum1 : ∑ v, p i v * X i v = μ := rfl
  have hsum2 : ∑ v, p i v * μ = μ := by
    rw [← Finset.sum_mul, (hp i).2, one_mul]
  rw [h1, hsum1, hsum2, sub_self, mul_zero]

/-- Пер-координатная chord-лемма (следствие `mgf_hoeffding_ab`):
для X ∈ [0,1] со средним μ E[e^{λ(X−μ)}] ≤ e^{λ²/8}. -/
theorem coord_mgf_bound {n : ℕ} (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (X : Fin n → V → ℝ) (hX : ∀ i v, 0 ≤ X i v ∧ X i v ≤ 1)
    (lam : ℝ) (hlam : 0 ≤ lam) (i : Fin n) :
    ∑ v, p i v * Real.exp (lam * (X i v - coordMean p X i))
      ≤ Real.exp (lam ^ 2 / 8) := by
  set μ : ℝ := coordMean p X i with hmu
  have hq := (hp i).1
  have hq1 := (hp i).2
  have hchord := Hagi.Foundations.mgf_hoeffding_ab (p i) (fun v => lam * (X i v - μ))
    hq hq1 (lam * (0 - μ)) (lam * (1 - μ))
    (fun v => by
      apply mul_le_mul_of_nonneg_left _ hlam
      have hx := hX i v
      linarith [hx.1, hx.2])
    (fun v => by
      apply mul_le_mul_of_nonneg_left _ hlam
      have hx := hX i v
      linarith [hx.1, hx.2])
  have hlin := coord_center_zero p hp X lam i
  have hrange : lam * (1 - μ) - lam * (0 - μ) = lam := by ring
  rw [hrange, hlin] at hchord
  simp only [zero_add] at hchord
  have hpos : 0 < ∑ v, p i v * Real.exp (lam * (X i v - μ)) := by
    obtain ⟨v0, _, hv0ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by
      rw [hq1]; exact one_ne_zero)
    have hv0pos : 0 < p i v0 :=
      lt_of_le_of_ne (hq v0) (fun hc => hv0ne hc.symm)
    exact Finset.sum_pos' (fun v _ =>
      mul_nonneg (hq v) (Real.exp_pos _).le)
      ⟨v0, Finset.mem_univ v0, mul_pos hv0pos (Real.exp_pos _)⟩
  rw [← Real.exp_log hpos]
  exact Real.exp_le_exp.mpr hchord
/-- MGF центрированной суммы: E[e^{λ·(ΣX−Σμ)}] ≤ e^{nλ²/8}. -/
theorem sum_mgf_bound {n : ℕ} (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (X : Fin n → V → ℝ) (hX : ∀ i v, 0 ≤ X i v ∧ X i v ≤ 1)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    prodE p (fun ω => Real.exp (lam * centeredSum p X ω))
      ≤ Real.exp ((n : ℝ) * lam ^ 2 / 8) := by
  have hfactor := prodE_exp_sum p
    (fun i v => lam * (X i v - coordMean p X i))
  have hinside : (fun ω : Fin n → V => Real.exp (∑ i, lam *
        (X i (ω i) - coordMean p X i)))
      = fun ω => Real.exp (lam * centeredSum p X ω) := by
    funext ω
    unfold centeredSum
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
  rw [hinside] at hfactor
  rw [hfactor]
  calc ∏ i, ∑ v, p i v * Real.exp (lam * (X i v - coordMean p X i))
      ≤ ∏ i, Real.exp (lam ^ 2 / 8) :=
        prod_le_prod_real _ _
          (fun i => Finset.sum_nonneg fun v _ =>
            mul_nonneg ((hp i).1 _) (Real.exp_pos _).le)
          (fun i => coord_mgf_bound p hp X hX lam hlam i)
    _ = Real.exp ((n : ℝ) * lam ^ 2 / 8) := by
        rw [Finset.prod_const]
        simp only [Finset.card_univ, Fintype.card_fin]
        rw [mul_div_assoc, Real.exp_nat_mul]

/-- Верхний хвост (Chernoff): P(ΣX−Σμ ≥ t) ≤ exp(−λt + nλ²/8). -/
theorem hoeffding_chernoff {n : ℕ} (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (X : Fin n → V → ℝ) (hX : ∀ i v, 0 ≤ X i v ∧ X i v ≤ 1)
    (lam t : ℝ) (hlam : 0 < lam) :
    prodPq p (fun ω => t ≤ centeredSum p X ω)
      ≤ Real.exp (- lam * t + (n : ℝ) * lam ^ 2 / 8) := by
  classical
  have hfexp : ∀ ω : Fin n → V, 0 ≤ Real.exp (lam * centeredSum p X ω) :=
    fun ω => (Real.exp_pos _).le
  have hmarkov := markov_ge p hp
    (fun ω => Real.exp (lam * centeredSum p X ω)) hfexp
    (Real.exp (lam * t)) (fun ω => t ≤ centeredSum p X ω)
    (fun ω hω => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hω hlam.le))
  have hmgf := sum_mgf_bound p hp X hX lam hlam.le
  have hexp : 0 < Real.exp (lam * t) := Real.exp_pos _
  have hle : Real.exp (lam * t) * prodPq p (fun ω => t ≤ centeredSum p X ω)
      ≤ Real.exp ((n : ℝ) * lam ^ 2 / 8) := le_trans hmarkov hmgf
  have hdiv : prodPq p (fun ω => t ≤ centeredSum p X ω)
      ≤ Real.exp ((n : ℝ) * lam ^ 2 / 8) / Real.exp (lam * t) :=
    (le_div_iff₀' hexp).mpr hle
  rw [← Real.exp_sub] at hdiv
  have hring : - lam * t + (n : ℝ) * lam ^ 2 / 8
      = (n : ℝ) * lam ^ 2 / 8 - lam * t := by ring
  rw [hring]
  exact hdiv

/-- Оптимум λ = 4t/n: P(ΣX−Σμ ≥ t) ≤ exp(−2t²/n). -/
theorem hoeffding_tail {n : ℕ} (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (X : Fin n → V → ℝ) (hX : ∀ i v, 0 ≤ X i v ∧ X i v ≤ 1)
    (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    prodPq p (fun ω => t ≤ centeredSum p X ω)
      ≤ Real.exp (- 2 * t ^ 2 / (n : ℝ)) := by
  have h := hoeffding_chernoff p hp X hX (4 * t / (n : ℝ)) t
    (div_pos (mul_pos (by norm_num) ht) (Nat.cast_pos.mpr hn))
  have hexpon : - (4 * t / (n : ℝ)) * t + (n : ℝ) * (4 * t / (n : ℝ)) ^ 2 / 8
      = - 2 * t ^ 2 / (n : ℝ) := by
    field_simp
    ring
  rw [hexpon] at h
  exact h

/-- Верхний хвост среднего (t = nε): P(μ̂ − μ ≥ ε) ≤ e^{−2nε²}. -/
theorem hoeffding_mean_tail {n : ℕ} (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (X : Fin n → V → ℝ) (hX : ∀ i v, 0 ≤ X i v ∧ X i v ≤ 1)
    (hn : 0 < n) (eps : ℝ) (heps : 0 < eps) :
    prodPq p (fun ω => (n : ℝ) * eps ≤ centeredSum p X ω)
      ≤ Real.exp (- 2 * (n : ℝ) * eps ^ 2) := by
  have h := hoeffding_tail p hp X hX hn ((n : ℝ) * eps)
    (mul_pos (Nat.cast_pos.mpr hn) heps)
  have hexpon : - 2 * ((n : ℝ) * eps) ^ 2 / (n : ℝ)
      = - 2 * (n : ℝ) * eps ^ 2 := by
    have hn' : ((n : ℕ) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hn)
    field_simp
    try ring
  rw [hexpon] at h
  exact h

/-- Нижний хвост: P(μ − μ̂ ≥ ε) ≤ e^{−2nε²} (замена X ↦ 1−X). -/
theorem hoeffding_mean_tail_low {n : ℕ} (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (X : Fin n → V → ℝ) (hX : ∀ i v, 0 ≤ X i v ∧ X i v ≤ 1)
    (hn : 0 < n) (eps : ℝ) (heps : 0 < eps) :
    prodPq p (fun ω => centeredSum p X ω ≤ - (n : ℝ) * eps)
      ≤ Real.exp (- 2 * (n : ℝ) * eps ^ 2) := by
  classical
  have hYb : ∀ i v, 0 ≤ (1 - X i v) ∧ (1 - X i v) ≤ 1 := by
    intro i v; have hx := hX i v
    constructor <;> linarith [hx.1, hx.2]
  have hflip : ∀ ω : Fin n → V,
      centeredSum p (fun i v => 1 - X i v) ω = - centeredSum p X ω := by
    intro ω
    unfold centeredSum
    have hA : ∑ i : Fin n, (1 - X i (ω i) : ℝ)
        = (n : ℝ) - ∑ i : Fin n, X i (ω i) := by
      rw [Finset.sum_sub_distrib]
      have hone : ∑ i : Fin n, (1:ℝ) = (n : ℝ) := by simp
      rw [hone]
    have hB : ∑ i : Fin n, coordMean p (fun i v => 1 - X i v) i
        = (n : ℝ) - ∑ i : Fin n, coordMean p X i := by
      have hpt : ∀ i : Fin n,
          coordMean p (fun i v => 1 - X i v) i
            = (∑ v, p i v) - coordMean p X i := by
        intro i
        unfold coordMean
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [mul_sub, mul_one]
      rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_sub_distrib]
      have h4 : ∀ i : Fin n, ∑ v, p i v = 1 := fun i => (hp i).2
      simp only [h4] at *
      have hone : ∑ i : Fin n, (1:ℝ) = (n : ℝ) := by simp
      rw [hone]
    rw [hA, hB]
    ring
  have hmono : prodPq p (fun ω => centeredSum p X ω ≤ - (n : ℝ) * eps)
      ≤ prodPq p (fun ω => (n : ℝ) * eps
        ≤ centeredSum p (fun i v => 1 - X i v) ω) :=
    prodPq_mono p hp _ _ (fun ω hω => by rw [hflip]; linarith)
  exact le_trans hmono
    (hoeffding_mean_tail p hp (fun i v => 1 - X i v) hYb hn eps heps)

/-- Двусторонний хвост: P(|μ̂ − μ| ≥ ε) ≤ 2e^{−2nε²}. -/
theorem hoeffding_two_sided {n : ℕ} (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (X : Fin n → V → ℝ) (hX : ∀ i v, 0 ≤ X i v ∧ X i v ≤ 1)
    (hn : 0 < n) (eps : ℝ) (heps : 0 < eps) :
    prodPq p (fun ω => (n : ℝ) * eps ≤ centeredSum p X ω
        ∨ centeredSum p X ω ≤ - (n : ℝ) * eps)
      ≤ 2 * Real.exp (- 2 * (n : ℝ) * eps ^ 2) := by
  classical
  have h1 := hoeffding_mean_tail p hp X hX hn eps heps
  have h2 := hoeffding_mean_tail_low p hp X hX hn eps heps
  have hu := prodPq_union_le p hp
    (fun ω => (n : ℝ) * eps ≤ centeredSum p X ω)
    (fun ω => centeredSum p X ω ≤ - (n : ℝ) * eps)
  exact le_trans hu (by linarith)

/-! ## Мост: сертификация h_emp-посылок -/

/-- Односторонняя верхняя граница: истинная сумма средних Σμ не
превышает измеренной ΣX более чем на nε с вероятностью
≥ 1 − e^{−2nε²} (верхний хвост + дополнение). -/
theorem cert_upper {n : ℕ} (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (X : Fin n → V → ℝ) (hX : ∀ i v, 0 ≤ X i v ∧ X i v ≤ 1)
    (hn : 0 < n) (eps : ℝ) (heps : 0 < eps) :
    1 - Real.exp (- 2 * (n : ℝ) * eps ^ 2)
      ≤ prodPq p (fun ω => centeredSum p X ω ≤ (n : ℝ) * eps) := by
  classical
  have htail := hoeffding_mean_tail p hp X hX hn eps heps
  have hcompl := prodPq_compl p hp
    (fun ω => (n : ℝ) * eps ≤ centeredSum p X ω)
  have hmono : prodPq p (fun ω => ¬((n : ℝ) * eps ≤ centeredSum p X ω))
      ≤ prodPq p (fun ω => centeredSum p X ω ≤ (n : ℝ) * eps) :=
    prodPq_mono p hp _ _ (fun ω h => by
      push Not at h
      exact le_of_lt h)
  rw [hcompl] at hmono
  linarith

/-- Односторонняя нижняя граница: измеренная ΣX не ниже истинной
Σμ более чем на nε с вероятностью ≥ 1 − e^{−2nε²}. -/
theorem cert_lower {n : ℕ} (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (X : Fin n → V → ℝ) (hX : ∀ i v, 0 ≤ X i v ∧ X i v ≤ 1)
    (hn : 0 < n) (eps : ℝ) (heps : 0 < eps) :
    1 - Real.exp (- 2 * (n : ℝ) * eps ^ 2)
      ≤ prodPq p (fun ω => - (n : ℝ) * eps ≤ centeredSum p X ω) := by
  classical
  have htail := hoeffding_mean_tail_low p hp X hX hn eps heps
  have hcompl := prodPq_compl p hp
    (fun ω => centeredSum p X ω ≤ - (n : ℝ) * eps)
  have hmono : prodPq p (fun ω => ¬(centeredSum p X ω ≤ - (n : ℝ) * eps))
      ≤ prodPq p (fun ω => - (n : ℝ) * eps ≤ centeredSum p X ω) :=
    prodPq_mono p hp _ _ (fun ω h => by
      push Not at h
      exact le_of_lt h)
  rw [hcompl] at hmono
  linarith

/-- **МОСТ II**: измеренный margin сертифицирует посылку
`h_emp_`-типа «A ≤ B». X измеряет величину A, Y — величину B
(парные выборки). Если на исходе ω выполнен измеренный margin
ΣX(ω) + 2nε ≤ ΣY(ω), то истинные средние удовлетворяют
μ_A ≤ μ_B — с вероятностью ≥ 1 − 2e^{−2nε²}: измерительное
событие вложено в объединение двух хвостов, каждый ≤ e^{−2nε²}. -/
theorem certified_premise {n : ℕ} (p : Fin n → V → ℝ) (hp : IsProbSys p)
    (X Y : Fin n → V → ℝ) (hX : ∀ i v, 0 ≤ X i v ∧ X i v ≤ 1)
    (hY : ∀ i v, 0 ≤ Y i v ∧ Y i v ≤ 1)
    (hn : 0 < n) (eps : ℝ) (heps : 0 < eps) :
    1 - 2 * Real.exp (- 2 * (n : ℝ) * eps ^ 2)
      ≤ prodPq p (fun ω =>
        ∑ i, X i (ω i) + 2 * (n : ℝ) * eps ≤ ∑ i, Y i (ω i)
          → ∑ i, coordMean p X i ≤ ∑ i, coordMean p Y i) := by
  classical
  set μA := ∑ i, coordMean p X i with hAdef
  set μB := ∑ i, coordMean p Y i with hBdef
  set E1 : (Fin n → V) → Prop :=
    fun ω => (n : ℝ) * eps < μA - ∑ i, X i (ω i) with hE1def
  set E2 : (Fin n → V) → Prop :=
    fun ω => (n : ℝ) * eps < ∑ i, Y i (ω i) - μB with hE2def
  -- E1 ⊆ нижний хвост X, E2 ⊆ верхний хвост Y
  have hE1le : prodPq p E1
      ≤ prodPq p (fun ω => centeredSum p X ω ≤ - (n : ℝ) * eps) :=
    prodPq_mono p hp _ _ (fun ω hω => by
      have h1' : (n : ℝ) * eps < μA - ∑ i, X i (ω i) := hω
      simp only [centeredSum]
      linarith [h1'])
  have hE2le : prodPq p E2
      ≤ prodPq p (fun ω => (n : ℝ) * eps ≤ centeredSum p Y ω) :=
    prodPq_mono p hp _ _ (fun ω hω => by
      have h2' : (n : ℝ) * eps < ∑ i, Y i (ω i) - μB := hω
      simp only [centeredSum]
      linarith [h2'])
  have h1 := hoeffding_mean_tail_low p hp X hX hn eps heps
  have h2 := hoeffding_mean_tail p hp Y hY hn eps heps
  have hu := prodPq_union_le p hp E1 E2
  have hbad : prodPq p E1 + prodPq p E2
      ≤ 2 * Real.exp (- 2 * (n : ℝ) * eps ^ 2) := by
    linarith [le_trans hE1le h1, le_trans hE2le h2]
  -- отрицание импликации ⊆ E1 ∪ E2
  set q : (Fin n → V) → Prop :=
    fun ω => ∑ i, X i (ω i) + 2 * (n : ℝ) * eps ≤ ∑ i, Y i (ω i)
      ∧ μB < μA with hqdef
  have hsub : prodPq p q ≤ prodPq p (fun ω => E1 ω ∨ E2 ω) :=
    prodPq_mono p hp _ _ (by
      rintro ω ⟨hM, hAB⟩
      by_contra hcon
      push Not at hcon
      obtain ⟨hn1, hn2⟩ := hcon
      have h1' : μA - ∑ i, X i (ω i) ≤ (n : ℝ) * eps :=
        not_lt.mp hn1
      have h2' : ∑ i, Y i (ω i) - μB ≤ (n : ℝ) * eps :=
        not_lt.mp hn2
      have : μA ≤ μB := by linarith
      linarith)
  have hqle : prodPq p q ≤ 2 * Real.exp (- 2 * (n : ℝ) * eps ^ 2) := by
    refine le_trans hsub ?_
    exact le_trans hu hbad
  -- P(импликация) ≥ 1 − P(q): дополнение + монотонность
  have hcompl := prodPq_compl p hp q
  have hmono : prodPq p (fun ω => ¬ q ω)
      ≤ prodPq p (fun ω =>
          ∑ i, X i (ω i) + 2 * (n : ℝ) * eps ≤ ∑ i, Y i (ω i)
            → ∑ i, coordMean p X i ≤ ∑ i, coordMean p Y i) :=
    prodPq_mono p hp _ _ (by
      intro ω h hM
      by_contra hcon
      exact h ⟨hM, not_le.mp hcon⟩)
  rw [hcompl] at hmono
  linarith

omit [Nonempty V] in
/-- КОНГРУЭНТНОСТЬ prodPq по поточечно эквивалентным
предикатам (P ↔ Q всюду ⟹ P[P] = P[Q]). -/
theorem prodPq_iff {n : ℕ} (p : Fin n → V → ℝ)
    (P Q : (Fin n → V) → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ ω, P ω ↔ Q ω) :
    prodPq p P = prodPq p Q := by
  classical
  unfold prodPq prodE
  refine Finset.sum_congr rfl fun ω _ => ?_
  show prodDens p ω * (if P ω then 1 else 0)
    = prodDens p ω * (if Q ω then 1 else 0)
  by_cases hP : P ω
  · have hQ : Q ω := (h ω).mp hP
    simp only [hP, hQ]
  · have hQ : ¬ Q ω := fun hQ => hP ((h ω).mpr hQ)
    simp only [hP, hQ]

/-- ОБЩИЙ UNION BOUND: вероятность дизъюнкции событий по
конечному индексному множеству ≤ сумме вероятностей. -/
theorem prodPq_union_finset {n : ℕ} {ι : Type} (p : Fin n → V → ℝ)
    (hp : IsProbSys p) (S : Finset ι)
    (A : ι → (Fin n → V) → Prop) [∀ i, DecidablePred (A i)] :
    prodPq p (fun ω => ∃ i ∈ S, A i ω)
      ≤ ∑ i ∈ S, prodPq p (A i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hz : prodPq p (fun ω => ∃ i ∈ (∅ : Finset ι), A i ω) = 0 := by
      simp [prodPq, prodE]
    rw [hz]
    simp
  | insert a s ha ih =>
    have hsplit := prodPq_iff p
      (fun ω => ∃ i ∈ insert a s, A i ω)
      (fun ω => (A a ω ∨ ∃ i ∈ s, A i ω))
      (fun ω => by
        constructor
        · rintro ⟨i, hi1, hi2⟩
          rcases Finset.mem_insert.mp hi1 with h | h
          · exact Or.inl (h ▸ hi2)
          · exact Or.inr ⟨i, h, hi2⟩
        · rintro (h | ⟨i, hi1, hi2⟩)
          · exact ⟨a, Finset.mem_insert.mpr (Or.inl rfl), h⟩
          · exact ⟨i, Finset.mem_insert.mpr (Or.inr hi1), hi2⟩)
    have hpred := prodPq_union_le p hp
      (fun ω => A a ω) (fun ω => ∃ i ∈ s, A i ω)
    have hih : prodPq p (fun ω => ∃ i ∈ s, A i ω)
        ≤ ∑ i ∈ s, prodPq p (A i) := ih
    rw [hsplit, Finset.sum_insert ha]
    calc prodPq p (fun ω => A a ω ∨ ∃ i ∈ s, A i ω)
        ≤ prodPq p (fun ω => A a ω)
            + prodPq p (fun ω => ∃ i ∈ s, A i ω) := hpred
      _ ≤ prodPq p (A a) + ∑ i ∈ s, prodPq p (A i) :=
            add_le_add (le_refl _) hih

/-- СЛЕДСТВИЕ: если каждая из посылок по конечному множеству
индексов выполняется с вероятностью ≥ 1−δ (δ ≥ 0 не нужен:
гарантия монотонна), то все они
одновременно — с вероятностью ≥ 1 − |S|·δ (union bound для
h_emp-блока эмпирических посылок). -/
theorem premises_union_confidence {n : ℕ} {ι : Type}
    (p : Fin n → V → ℝ) (hp : IsProbSys p) (S : Finset ι)
    (A : ι → (Fin n → V) → Prop) [∀ i, DecidablePred (A i)]
    (δ : ℝ)
    (hA : ∀ i ∈ S, 1 - δ ≤ prodPq p (A i)) :
    1 - (S.card : ℝ) * δ
      ≤ prodPq p (fun ω => ∀ i ∈ S, A i ω) := by
  classical
  have hfail : prodPq p (fun ω => ¬ ∀ i ∈ S, A i ω)
      ≤ (S.card : ℝ) * δ := by
    have hsplit2 := prodPq_iff p
      (fun ω => ¬ ∀ i ∈ S, A i ω)
      (fun ω => ∃ i ∈ S, ¬ A i ω)
      (fun ω => by
        constructor
        · intro hn
          by_contra hc
          refine hn (fun i hi => ?_)
          by_contra hai
          exact hc ⟨i, hi, hai⟩
        · rintro ⟨i, hi1, hi2⟩ hall
          exact hi2 (hall i hi1))
    rw [hsplit2]
    have hu := prodPq_union_finset p hp S (fun i ω => ¬ A i ω)
    have hcomp : ∀ i ∈ S,
        prodPq p (fun ω => ¬ A i ω) = 1 - prodPq p (A i) :=
      fun i _ => prodPq_compl p hp (A i)
    have heq : ∑ i ∈ S, prodPq p (fun ω => ¬ A i ω)
        = ∑ i ∈ S, (1 - prodPq p (A i)) :=
      Finset.sum_congr rfl (fun i hi => hcomp i hi)
    rw [heq] at hu
    have hle : ∑ i ∈ S, ((1 : ℝ) - prodPq p (A i))
        ≤ ∑ i ∈ S, δ :=
      Finset.sum_le_sum (fun i hi => by
        have := hA i hi
        linarith)
    have hsumd : ∑ i ∈ S, (δ : ℝ) = (S.card : ℝ) * δ := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsumd] at hle
    linarith
  have hsplit3 := prodPq_compl p hp (fun ω => ∀ i ∈ S, A i ω)
  have hfinal : prodPq p (fun ω => ∀ i ∈ S, A i ω)
      = 1 - prodPq p (fun ω => ¬ ∀ i ∈ S, A i ω) :=
    by linear_combination hsplit3
  rw [hfinal]
  linarith

/-- ВЕРОЯТНОСТНАЯ КОМПОЗИЦИЯ: если детерминированная
импликация «все посылки ⟹ итоговое свойство Q» (например,
конусный блок ⟹ экспоненциальный takeoff) выполняется
потраекторно, то Q выполняется с вероятностью ≥ 1 − |S|·δ —
финальное звено эпистемической цепочки: выборка → посылки
(union-bound) → детерминированная теорема → итог. -/
theorem probable_conclusion {n : ℕ} (p : Fin n → V → ℝ)
    (hp : IsProbSys p) {ι : Type} (S : Finset ι)
    (A : ι → (Fin n → V) → Prop)
    [∀ i, DecidablePred (A i)]
    (Q : (Fin n → V) → Prop) [DecidablePred Q]
    (δ : ℝ)
    (hA : ∀ i ∈ S, 1 - δ ≤ prodPq p (A i))
    (himp : ∀ ω, (∀ i ∈ S, A i ω) → Q ω) :
    1 - (S.card : ℝ) * δ ≤ prodPq p Q := by
  have h1 := premises_union_confidence p hp S A δ hA
  have h2 := prodPq_mono p hp _ _
    (fun ω hall => himp ω hall)
  exact le_trans h1 h2


/-- **Хвост Хёффдинга для среднего по классу функций (равномерная сходимость на конечном
классе).** Для класса `S` из `K` правил с ошибкой `err k ∈ [0, 1]` на каждом наблюдении:
вероятность того, что у хотя бы одного правила выборочная ошибка превышает истинную
на `ε`, не больше `K·exp(−2·N·ε²)`. Это форма для сжатых законов (TO-CODE 21zq):
класс полиномов Жегалкина степени ≤ d на n переменных — `2^m` функций. -/
theorem hoeffding_class_tail {V : Type} [Fintype V] [Nonempty V] {n : ℕ}
    (p : Fin n → V → ℝ) (hp : IsProbSys p)
    {ι : Type} (S : Finset ι) (err : ι → Fin n → V → ℝ)
    (herr : ∀ k i v, 0 ≤ err k i v ∧ err k i v ≤ 1)
    (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    prodPq p (fun ω => ∃ k ∈ S, (n : ℝ) * ε
        ≤ (∑ i, err k i (ω i)) - ∑ i, coordMean p (err k) i)
      ≤ (S.card : ℝ) * Real.exp (- 2 * (n : ℝ) * ε ^ 2) := by
  classical
  have h1 := prodPq_union_finset p hp S
    (fun k (ω : Fin n → V) => (n : ℝ) * ε ≤ centeredSum p (err k) ω)
  have heq : prodPq p (fun ω => ∃ k ∈ S, (n : ℝ) * ε
      ≤ (∑ i, err k i (ω i)) - ∑ i, coordMean p (err k) i)
      = prodPq p (fun ω => ∃ k ∈ S, (n : ℝ) * ε ≤ centeredSum p (err k) ω) := by
    refine prodPq_iff p _ _ fun ω => ?_
    simp only [centeredSum]
  rw [heq]
  refine h1.trans ?_
  calc (∑ k ∈ S, prodPq p (fun ω => (n : ℝ) * ε ≤ centeredSum p (err k) ω))
      ≤ ∑ k ∈ S, Real.exp (- 2 * (n : ℝ) * ε ^ 2) :=
        Finset.sum_le_sum fun k _ => hoeffding_mean_tail p hp (err k) (herr k) hn ε hε
    _ = (S.card : ℝ) * Real.exp (- 2 * (n : ℝ) * ε ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]

end Hagi.Probability
namespace Hagi
export Hagi.Probability (prodDens prodE prodPq IsProbSys prodDens_nonneg sum_prod_factor prodE_one prodPq_le_one prodPq_compl prodPq_mono prodPq_union_le prodE_exp_sum markov_ge coordMean centeredSum coord_center_zero coord_mgf_bound sum_mgf_bound hoeffding_chernoff hoeffding_tail hoeffding_mean_tail hoeffding_class_tail hoeffding_mean_tail_low hoeffding_two_sided cert_upper cert_lower certified_premise)
end Hagi

/-- Конечный union-bound: событие {∃ t < T, S t v} под-мерой q
не превосходит суммы мер {S t v} по t < T. -/
theorem union_bound_finite {V : Type*} [Fintype V]
    (q : V → ℝ) (hq : ∀ v, 0 < q v) (_hq1 : ∑ v : V, q v = 1)
    (S : ℕ → (V → Prop)) [∀ t, DecidablePred (S t)] (T : ℕ) :
    ∑ v ∈ Finset.filter (fun v => ∃ t < T, S t v) Finset.univ, q v
      ≤ ∑ t ∈ Finset.range T, ∑ v ∈ Finset.filter (S t) Finset.univ, q v := by
  classical
  -- поточечное неравенство индикаторов
  have hpoint : ∀ v : V,
      (if ∃ t < T, S t v then (1:ℝ) else 0)
        ≤ ∑ t ∈ Finset.range T, (if S t v then (1:ℝ) else 0) := by
    intro v
    by_cases hE : ∃ t < T, S t v
    · obtain ⟨t, ht, hSt⟩ := hE
      rw [ite_eq_left (by exact ⟨t, ht, hSt⟩)]
      have hmem : t ∈ Finset.range T := Finset.mem_range.mpr ht
      have hs := Finset.single_le_sum (f := fun t' : ℕ =>
        (if S t' v then (1:ℝ) else 0))
        (fun x _ => by split <;> simp) hmem
      have h1 : (if S t v then (1:ℝ) else 0) = 1 := ite_eq_left hSt
      rwa [h1] at hs
    · rw [ite_eq_right hE]
      positivity
  -- левая часть = сумма по v из (if exists then q(1) else 0)
  have hLHS : ∑ v ∈ Finset.filter (fun v => ∃ t < T, S t v) Finset.univ, q v
      = ∑ v : V, (if ∃ t < T, S t v then q v else 0) := by
    rw [Finset.sum_filter]
  have hRHS : ∑ t ∈ Finset.range T, ∑ v ∈ Finset.filter (S t) Finset.univ, q v
      = ∑ t ∈ Finset.range T, ∑ v : V, (if S t v then q v else 0) := by
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Finset.sum_filter]
  -- после перестановки: sum_v sum_t (if S t v then q v) = sum_v (q v * count)
-- сравнить с вариантом, взвешенным через hpoint
  have hstep : ∀ v : V,
      (if ∃ t < T, S t v then q v else 0)
        ≤ q v * ∑ t ∈ Finset.range T, (if S t v then (1:ℝ) else 0) := by
    intro v
    by_cases hE : ∃ t < T, S t v
    · obtain ⟨t, ht, hSt⟩ := hE
      have hq1' : (if ∃ t < T, S t v then q v else 0) = q v := ite_eq_left (by exact ⟨t, by have : t < T := ht; exact this, hSt⟩)
      have hcnt : (1:ℝ) ≤ ∑ t' ∈ Finset.range T, (if S t' v then (1:ℝ) else 0) := by
        have hmem : t ∈ Finset.range T := Finset.mem_range.mpr ht
        have hs := Finset.single_le_sum (f := fun t' : ℕ =>
          (if S t' v then (1:ℝ) else 0))
          (fun x _ => by split <;> simp) hmem
        have h2 : (if S t v then (1:ℝ) else 0) = 1 := ite_eq_left hSt
        rwa [h2] at hs
      rw [hq1']
      calc q v ≤ q v * 1 := (mul_one _).symm.le
        _ ≤ q v * ∑ t' ∈ Finset.range T, (if S t' v then (1:ℝ) else 0) :=
            mul_le_mul_of_nonneg_left hcnt (le_of_lt (hq v))
    · rw [ite_eq_right hE]
      exact mul_nonneg (le_of_lt (hq v))
        (Finset.sum_nonneg (fun t _ => by split <;> simp))
  -- swap sums on RHS
  have hswap : ∑ t ∈ Finset.range T, ∑ v : V, (if S t v then q v else 0)
      = ∑ v : V, q v * ∑ t ∈ Finset.range T, (if S t v then (1:ℝ) else 0) := by
    rw [← Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [show ∑ t ∈ Finset.range T, (if S t v then q v else 0)
        = q v * ∑ t ∈ Finset.range T, (if S t v then (1:ℝ) else 0) from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun t _ => by
        by_cases hSt : S t v
        · simp [hSt]
        · simp [hSt])]
  -- final assembly
  rw [hLHS, hRHS, hswap]
  exact le_trans (Finset.sum_le_sum (fun v _ => hstep v))
    (le_refl _)

/-! ## Anytime-лестница max-связки через union bound

`max_bound_union`: P(max_{t<T} g_t >= u) <= sum_t P(g_t >= u)
— прямое применение union_bound_finite к хвостовым событиям;
`max_bound_chernoff_sum` — суммарно-экспоненциальная форма с
per-t членами e t.  PS2020 (Howard–Ramdas) шаги 1–2 лестницы.

-/

/-- Anytime-кирпич: P(max_{t<T} g_t >= u) <= sum_t P(g_t >= u)
— прямое применение union_bound_finite к хвостовым событиям. -/
theorem max_bound_union {V : Type*} [Fintype V]
    (q : V → ℝ) (hq : ∀ v, 0 < q v) (hq1 : ∑ v : V, q v = 1)
    (g : ℕ → V → ℝ) (u : ℝ) (T : ℕ) :
    ∑ v ∈ Finset.filter (fun v => ∃ t < T, u ≤ g t v) Finset.univ, q v
      ≤ ∑ t ∈ Finset.range T, ∑ v ∈ Finset.filter
          (fun v => u ≤ g t v) Finset.univ, q v :=
  union_bound_finite q hq hq1 (fun t v => u ≤ g t v) T

/-- Anytime-Чернов: P(max_{t<T} g_t >= u) <= sum_t exp(hl_t*(mu_t-u))-форма
— каждый xвост ограничен exp-через chernoff_event при CGF-без-подсчёта:
просто экспоненциальная сумма по выбору hl_t = u/2 (Hoeffding-стиль).
Пока - алгебраическая компоновка: max_bound + per-t члены-e-границы. -/
theorem max_bound_chernoff_sum {V : Type*} [Fintype V]
    (q : V → ℝ) (hq : ∀ v, 0 < q v) (hq1 : ∑ v : V, q v = 1)
    (g : ℕ → V → ℝ) (u : ℝ) (T : ℕ)
    (e : ℕ → ℝ)
    (he : ∀ t : ℕ, t < T →
      ∑ v ∈ Finset.filter (fun v => u ≤ g t v) Finset.univ, q v ≤ e t) :
    ∑ v ∈ Finset.filter (fun v => ∃ t < T, u ≤ g t v) Finset.univ, q v
      ≤ ∑ t ∈ Finset.range T, e t := by
  calc ∑ v ∈ Finset.filter (fun v => ∃ t < T, u ≤ g t v) Finset.univ, q v
      ≤ ∑ t ∈ Finset.range T, ∑ v ∈ Finset.filter
          (fun v => u ≤ g t v) Finset.univ, q v :=
        max_bound_union q hq hq1 g u T
    _ ≤ ∑ t ∈ Finset.range T, e t := by
        exact Finset.sum_le_sum (fun t ht => he t (Finset.mem_range.mp ht))
/-- Двусторонний anytime-хвост: P(max_{t<T} |g_t - mu_t| >= u)
<= sum_t (P(g_t - mu_t >= u) + P(mu_t - g_t >= u)). -/
theorem max_bound_abs_union {V : Type*} [Fintype V]
    (q : V → ℝ) (hq : ∀ v, 0 < q v) (_hq1 : ∑ v : V, q v = 1)
    (g : ℕ → V → ℝ) (mu : ℕ → ℝ) (u : ℝ) (T : ℕ) :
    ∑ v ∈ Finset.filter (fun v => ∃ t < T,
        u ≤ |g t v - mu t|) Finset.univ, q v
      ≤ (∑ t ∈ Finset.range T, ∑ v ∈ Finset.filter
          (fun v => u ≤ g t v - mu t) Finset.univ, q v)
        + (∑ t ∈ Finset.range T, ∑ v ∈ Finset.filter
          (fun v => u ≤ mu t - g t v) Finset.univ, q v) := by
  classical
  -- поточечное неравенство для 1-формы
  have hpoint1 : ∀ v : V,
      (if ∃ t < T, u ≤ |g t v - mu t| then (1:ℝ) else 0)
        ≤ (∑ t ∈ Finset.range T, (if u ≤ g t v - mu t then (1:ℝ) else 0))
          + (∑ t ∈ Finset.range T, (if u ≤ mu t - g t v then (1:ℝ) else 0)) := by
    intro v
    by_cases hE : ∃ t < T, u ≤ |g t v - mu t|
    · rw [ite_eq_left hE]
      obtain ⟨t, ht, hSt⟩ := hE
      have hmem : t ∈ Finset.range T := Finset.mem_range.mpr ht
      have hcases : u ≤ g t v - mu t ∨ u ≤ mu t - g t v := by
        rcases le_abs'.mp hSt with hx | hx
        · exact Or.inr (by linarith)
        · exact Or.inl hx
      rcases hcases with hc | hc
      · -- ветка g: первая сумма >= 1
        have hs := Finset.single_le_sum (f := fun t' : ℕ =>
            (if u ≤ g t' v - mu t' then (1:ℝ) else 0))
            (fun x _ => by split <;> norm_num) hmem
        have h2 : (if u ≤ g t v - mu t then (1:ℝ) else 0) = 1 := ite_eq_left hc
        rw [h2] at hs
        have hz : (0:ℝ) ≤ ∑ t' ∈ Finset.range T,
            (if u ≤ mu t' - g t' v then (1:ℝ) else 0) :=
          Finset.sum_nonneg (fun t' _ => by split <;> simp)
        exact le_trans hs (le_add_of_nonneg_right hz)
      · -- ветка mu: вторая сумма >= 1
        have hs := Finset.single_le_sum (f := fun t' : ℕ =>
            (if u ≤ mu t' - g t' v then (1:ℝ) else 0))
            (fun x _ => by split <;> norm_num) hmem
        have h2 : (if u ≤ mu t - g t v then (1:ℝ) else 0) = 1 := ite_eq_left hc
        rw [h2] at hs
        have hzero : (0:ℝ) ≤ ∑ t' ∈ Finset.range T,
            (if u ≤ g t' v - mu t' then (1:ℝ) else 0) :=
          Finset.sum_nonneg (fun t' _ => by
            by_cases hh : u ≤ g t' v - mu t'
            · rw [ite_eq_left hh]; norm_num
            · rw [ite_eq_right hh])
        exact le_trans hs (le_add_of_nonneg_left hzero)
    · rw [ite_eq_right hE]
      refine add_nonneg ?_ ?_
      · exact Finset.sum_nonneg (fun t _ => by split <;> norm_num)
      · exact Finset.sum_nonneg (fun t _ => by split <;> norm_num)
  -- взвешенное поточечное неравенство через масштабирование
  have hqpos : ∀ v : V, (0:ℝ) ≤ q v := fun v => le_of_lt (hq v)
  have hpointw : ∀ v : V,
      (if ∃ t < T, u ≤ |g t v - mu t| then q v else 0)
        ≤ q v * (∑ t ∈ Finset.range T, (if u ≤ g t v - mu t then (1:ℝ) else 0))
          + q v * (∑ t ∈ Finset.range T, (if u ≤ mu t - g t v then (1:ℝ) else 0)) := by
    intro v
    by_cases hE : ∃ t < T, u ≤ |g t v - mu t|
    · rw [ite_eq_left hE]
      have h2 := mul_le_mul_of_nonneg_left (hpoint1 v) (hqpos v)
      rw [ite_eq_left hE, mul_one, mul_add] at h2
      exact h2
    · rw [ite_eq_right hE]
      exact add_nonneg
        (mul_nonneg (hqpos v) (Finset.sum_nonneg fun t _ => by split <;> norm_num))
        (mul_nonneg (hqpos v) (Finset.sum_nonneg fun t _ => by split <;> norm_num))
  -- LHS unfolding
  have hLHS : ∑ v ∈ Finset.filter (fun v => ∃ t < T,
      u ≤ |g t v - mu t|) Finset.univ, q v
      = ∑ v : V, (if ∃ t < T, u ≤ |g t v - mu t| then q v else 0) := by
    rw [Finset.sum_filter]
  -- раскрытие правой части (взвешенная форма индикатора)
  have hR1 : ∀ t : ℕ, ∑ v ∈ Finset.filter (fun v => u ≤ g t v - mu t)
      Finset.univ, q v
      = ∑ v : V, q v * (if u ≤ g t v - mu t then (1:ℝ) else 0) := by
    intro t
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun v _ => by rw [mul_ite, mul_one, mul_zero])
  have hR2 : ∀ t : ℕ, ∑ v ∈ Finset.filter (fun v => u ≤ mu t - g t v)
      Finset.univ, q v
      = ∑ v : V, q v * (if u ≤ mu t - g t v then (1:ℝ) else 0) := by
    intro t
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun v _ => by rw [mul_ite, mul_one, mul_zero])
  -- внутренняя перестановка для каждого v: q·(Σ1) + q·(Σ2) = Σ_t (q·if1 + q·if2)
  have hinner : ∀ v : V,
      (q v * (∑ t ∈ Finset.range T, (if u ≤ g t v - mu t then (1:ℝ) else 0))
        + q v * (∑ t ∈ Finset.range T, (if u ≤ mu t - g t v then (1:ℝ) else 0)))
      = ∑ t ∈ Finset.range T,
          (q v * (if u ≤ g t v - mu t then (1:ℝ) else 0)
            + q v * (if u ≤ mu t - g t v then (1:ℝ) else 0)) := by
    intro v
    have e1 : q v * (∑ t ∈ Finset.range T, (if u ≤ g t v - mu t then (1:ℝ) else 0))
        = ∑ t ∈ Finset.range T, q v * (if u ≤ g t v - mu t then (1:ℝ) else 0) :=
      Finset.mul_sum _ _ _
    have e2 : q v * (∑ t ∈ Finset.range T, (if u ≤ mu t - g t v then (1:ℝ) else 0))
        = ∑ t ∈ Finset.range T, q v * (if u ≤ mu t - g t v then (1:ℝ) else 0) :=
      Finset.mul_sum _ _ _
    rw [e1, e2, Finset.sum_add_distrib]
  calc ∑ v ∈ Finset.filter (fun v => ∃ t < T,
      u ≤ |g t v - mu t|) Finset.univ, q v
      = ∑ v : V, (if ∃ t < T, u ≤ |g t v - mu t| then q v else 0) := hLHS
    _ ≤ ∑ v : V, (q v * (∑ t ∈ Finset.range T,
          (if u ≤ g t v - mu t then (1:ℝ) else 0))
          + q v * (∑ t ∈ Finset.range T,
          (if u ≤ mu t - g t v then (1:ℝ) else 0))) :=
      Finset.sum_le_sum (fun v _ => hpointw v)
    _ = ∑ v : V, ∑ t ∈ Finset.range T,
          (q v * (if u ≤ g t v - mu t then (1:ℝ) else 0)
            + q v * (if u ≤ mu t - g t v then (1:ℝ) else 0)) :=
      Finset.sum_congr rfl (fun v _ => hinner v)
    _ = ∑ t ∈ Finset.range T, ∑ v : V,
          (q v * (if u ≤ g t v - mu t then (1:ℝ) else 0)
            + q v * (if u ≤ mu t - g t v then (1:ℝ) else 0)) := Finset.sum_comm
    _ = (∑ t ∈ Finset.range T, ∑ v ∈ Finset.filter
          (fun v => u ≤ g t v - mu t) Finset.univ, q v)
        + (∑ t ∈ Finset.range T, ∑ v ∈ Finset.filter
          (fun v => u ≤ mu t - g t v) Finset.univ, q v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [Finset.sum_add_distrib, ← hR1 t, ← hR2 t]

/-- **Anytime-лестница, шаг 3**: явные экспоненциальные члены.
Временное семейство (μ_t, σ²_t) с субгауссовым CGF на каждом шаге:
P(∃ t < T: μ_t + u_t ≤ g_t(ω)) ≤ Σ_t exp(−u_t²/(2σ²_t)).
Композиция union_bound_finite (шаг 1) + chernoff_subgauss_tail
(per-t exp-хвосты). -/
theorem anytime_subgauss_exp {V : Type*} [Fintype V] [Nonempty V]
    (q g : V → ℝ) (μ σ2 u : ℕ → ℝ) (T : ℕ)
    (hq : ∀ v, 0 < q v) (hq1 : ∑ v : V, q v = 1)
    (hs2 : ∀ t, 0 < σ2 t) (hu : ∀ t, 0 < u t)
    (hcgf : ∀ t : ℕ, ∀ c : ℝ, 0 < c →
      Real.log (∑ v : V, q v * Real.exp (c * (g v - μ t)))
        ≤ c ^ 2 * σ2 t / 2) :
    ∑ v ∈ Finset.filter (fun v => ∃ t < T, μ t + u t ≤ g v) Finset.univ, q v
      ≤ ∑ t ∈ Finset.range T, Real.exp (-(u t ^ 2) / (2 * σ2 t)) := by
  classical
  refine le_trans (union_bound_finite q hq hq1
    (fun t v => μ t + u t ≤ g v) T) ?_
  refine Finset.sum_le_sum (fun t ht => ?_)
  exact chernoff_subgauss_tail q g (μ t) (σ2 t) (u t) hq (hs2 t) (hu t) (hcgf t)

theorem anytime_subgauss_const {V : Type*} [Fintype V] [Nonempty V]
    (q g : V → ℝ) (μ σ2 u : ℝ) (T : ℕ)
    (hq : ∀ v, 0 < q v) (hq1 : ∑ v : V, q v = 1)
    (hs2 : 0 < σ2) (hu : 0 < u)
    (hcgf : ∀ _t : ℕ, ∀ c : ℝ, 0 < c →
      Real.log (∑ v : V, q v * Real.exp (c * (g v - μ)))
        ≤ c ^ 2 * σ2 / 2) :
    ∑ v ∈ Finset.filter (fun v => ∃ t < T, μ + u ≤ g v) Finset.univ, q v
      ≤ (T :ℝ) * Real.exp (-(u ^ 2) / (2 * σ2)) := by
  have h := anytime_subgauss_exp q g (fun _ => μ) (fun _ => σ2) (fun _ => u) T
    hq hq1 (fun _ => hs2) (fun _ => hu) (fun t c hc => hcgf t c hc)
  refine le_trans h ?_
  rw [Finset.sum_const]
  simp

theorem anytime_safe_threshold {V : Type*} [Fintype V] [Nonempty V]
    (q g : V → ℝ) (μ σ2 α : ℝ) (T : ℕ)
    (hT : 0 < T) (hq : ∀ v, 0 < q v) (hq1 : ∑ v : V, q v = 1)
    (hs2 : 0 < σ2) (hα : 0 < α) (hα1 : α < 1)
    (hcgf : ∀ _t : ℕ, ∀ c : ℝ, 0 < c →
      Real.log (∑ v : V, q v * Real.exp (c * (g v - μ)))
        ≤ c ^ 2 * σ2 / 2) :
    ∑ v ∈ Finset.filter (fun v =>
        ∃ t < T, μ + Real.sqrt (2 * σ2 * Real.log ((T:ℝ) / α)) ≤ g v)
      Finset.univ, q v ≤ α := by
  have hT1 : (1:ℝ) ≤ (T:ℝ) :=
    Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (ne_of_gt hT))
  have hTα : (1:ℝ) < (T:ℝ) / α := by
    rw [one_lt_div hα]
    linarith
  have hlog : 0 < Real.log ((T:ℝ) / α) := Real.log_pos hTα
  have hu : 0 < Real.sqrt (2 * σ2 * Real.log ((T:ℝ) / α)) := by
    apply Real.sqrt_pos.mpr
    positivity
  have hstep := anytime_subgauss_const q g μ σ2
    (Real.sqrt (2 * σ2 * Real.log ((T:ℝ) / α))) T
    hq hq1 hs2 hu hcgf
  -- hexp: exp(−u²/(2σ²)) = exp(−ln(T/α)) = α/T
  have hexp : Real.exp (-(Real.sqrt (2 * σ2 * Real.log ((T:ℝ) / α)) ^ 2)
      / (2 * σ2)) = α / (T:ℝ) := by
    have hsq : (Real.sqrt (2 * σ2 * Real.log ((T:ℝ) / α))) ^ 2
        = 2 * σ2 * Real.log ((T:ℝ) / α) := Real.sq_sqrt (by positivity)
    rw [hsq]
    have hdel : -((2:ℝ) * σ2 * Real.log ((T:ℝ)/α)) / (2 * σ2)
        = -Real.log ((T:ℝ)/α) := by field_simp
    rw [hdel]
    have hposx : (0:ℝ) < (T:ℝ)/α := div_pos (by linarith) hα
    have hE : Real.exp (Real.log ((T:ℝ)/α)) = (T:ℝ)/α := Real.exp_log hposx
    rw [show Real.exp (-(Real.log ((T:ℝ)/α))) = α / (T:ℝ) from by
      rw [Real.exp_neg, hE]
      field_simp]
  calc ∑ v ∈ Finset.filter (fun v => ∃ t < T,
      μ + Real.sqrt (2 * σ2 * Real.log ((T:ℝ) / α)) ≤ g v) Finset.univ, q v
      ≤ (T:ℝ) * Real.exp (-(Real.sqrt (2 * σ2 * Real.log ((T:ℝ) / α)) ^ 2)
          / (2 * σ2)) := hstep
    _ = (T:ℝ) * (α / (T:ℝ)) := by rw [hexp]
    _ = α := mul_div_cancel₀ α (by linarith [hT1])

namespace Hagi.Probability

variable {V : Type} [Fintype V] [Nonempty V]

/-! ## Маргинал и мост в weighted-слой Hoeffding -/

/-- МАРГИНАЛ: ожидание однокоординатной функции под
произведением — координатное среднее. Конечный Fubini
через `sum_prod_factor`. -/
theorem marginal_prodE {n : ℕ} (p : Fin n → V → ℝ)
    (hp : IsProbSys p) (i₀ : Fin n) (f : V → ℝ) :
    prodE p (fun ω => f (ω i₀)) = ∑ v, p i₀ v * f v := by
  unfold prodE prodDens
  set F : ∀ i : Fin n, V → ℝ := fun i v =>
    if i = i₀ then p i v * f v else p i v with hF
  have hsplit : ∀ ω : Fin n → V,
      (∏ i, p i (ω i)) * f (ω i₀) = ∏ i, F i (ω i) := by
    intro ω
    have hF2 : ∀ i : Fin n, F i (ω i)
        = p i (ω i) * (if i = i₀ then f (ω i) else 1) := by
      intro i
      by_cases h : i = i₀ <;> simp [hF, h]
    rw [Finset.prod_congr rfl (fun i _ => hF2 i),
      Finset.prod_mul_distrib]
    have hite : ∏ i, (if i = i₀ then f (ω i) else 1)
        = f (ω i₀) := by
      simp [Finset.prod_ite_eq]
    rw [hite]
  rw [Finset.sum_congr rfl (fun ω _ => hsplit ω)]
  rw [sum_prod_factor F]
  have hsum : ∀ i : Fin n, ∑ v, F i v
      = if i = i₀ then ∑ v, p i₀ v * f v else 1 := by
    intro i
    by_cases h : i = i₀
    · simp only [hF]
      rw [ite_eq_left h, h]
      simp
    · have hc : ∑ v, F i v = ∑ v, p i v :=
        Finset.sum_congr rfl fun v _ => by simp [hF, h]
      rw [hc, (hp i).2, ite_eq_right h]
  have hprod : ∏ i, (if i = i₀ then ∑ v, p i₀ v * f v else 1)
      = ∑ v, p i₀ v * f v := by
    simp [Finset.prod_ite_eq]
  rw [Finset.prod_congr rfl (fun i _ => hsum i), hprod]

/-- Среднее центрированной суммы под произведением —
нуль (независимость съедает центрирующие константы). -/
theorem centeredSum_mean_zero {n : ℕ} (p : Fin n → V → ℝ)
    (hp : IsProbSys p) (X : Fin n → V → ℝ) :
    prodE p (fun ω => centeredSum p X ω) = 0 := by
  have hnorm : ∑ ω, prodDens p ω = 1 := by
    have := prodE_one p hp
    unfold prodE at this
    simpa using this
  show ∑ ω, prodDens p ω
      * (∑ i, X i (ω i) - ∑ i, coordMean p X i) = 0
  simp only [mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ ω, prodDens p ω * ∑ i, X i (ω i)
      = ∑ i, coordMean p X i := by
    have hexpand : ∀ ω : Fin n → V,
        prodDens p ω * ∑ i, X i (ω i)
          = ∑ i, prodDens p ω * X i (ω i) := fun ω => by
      simp only [mul_sum]
    rw [Finset.sum_congr rfl (fun ω _ => hexpand ω),
      Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by
      have := marginal_prodE p hp i (X i)
      unfold prodE at this
      exact this
  have h2 : ∑ ω, prodDens p ω * ∑ i, coordMean p X i
      = ∑ i, coordMean p X i := by
    rw [← Finset.sum_mul, hnorm, one_mul]
  rw [h1, h2, sub_self]

/-! ### Тензоризация CGF: суб-гауссовские координаты => CGF суммы по произведению -/
/-- Произведение `n` одинаковых экспонент. -/
theorem prod_exp_const (n : ℕ) (x : ℝ) : ∏ i : Fin n, Real.exp x = Real.exp ((n : ℝ) * x) := by
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nsmul, nsmul_eq_mul]

/-- **Тензоризация CGF.** Если каждая координата суб-гауссовская
(`Σ p v·e^{c·g v} ≤ e^{c²σ²/2}`), то MGF суммы по произведению ограничена `e^{n·c²σ²/2}`. -/
-- кирпич: поточечная граница на экспоненты => граница на произведение exp
theorem prod_exp_mono (n : ℕ) (x y : Fin n → ℝ) (h : ∀ i, x i ≤ y i) :
    ∏ i, Real.exp (x i) ≤ ∏ i, Real.exp (y i) := by
  rw [← Real.exp_sum, ← Real.exp_sum]
  exact Real.exp_le_exp.mpr (Finset.sum_le_sum (fun i _ => h i))

/-- **Тензоризация CGF.** Если каждая координата суб-гауссовская
(`Σ p v·e^{c·g v} ≤ e^{c²σ²/2}`), то MGF суммы по произведению ограничена `e^{n·c²σ²/2}`. -/
theorem subgauss_tensor {V : Type} [Fintype V] [Nonempty V] {n : ℕ} (p : Fin n → V → ℝ)
    (g : Fin n → V → ℝ) (sig2 c : ℝ) (hq : ∀ i v, 0 < p i v)
    (hcoord : ∀ i, ∑ v, p i v * Real.exp (c * g i v) ≤ Real.exp (c ^ 2 * sig2 / 2)) :
    prodE p (fun ω => Real.exp (∑ i, c * g i (ω i)))
      ≤ Real.exp ((n : ℝ) * (c ^ 2 * sig2 / 2)) := by
  have h := prodE_exp_sum p (fun i v => c * g i v)
  have heta : prodE p (fun ω => Real.exp (∑ i, c * g i (ω i)))
      = prodE p (fun ω => Real.exp (∑ i, (fun i v => c * g i v) i (ω i))) := rfl
  rw [heta, h]
  have hpos : ∀ i, 0 < ∑ v, p i v * Real.exp (c * g i v) :=
    fun i => Finset.sum_pos (fun v _ => mul_pos (hq i v) (Real.exp_pos _))
      ⟨Classical.arbitrary V, Finset.mem_univ _⟩
  have hb : 0 < Real.exp (c ^ 2 * sig2 / 2) := Real.exp_pos _
  have hA : 0 < ∏ i : Fin n, ∑ v, p i v * Real.exp (c * g i v) :=
    Finset.prod_pos (fun i _ => hpos i)
  have hprod : ∏ i : Fin n, Real.exp (c ^ 2 * sig2 / 2)
      = Real.exp ((n : ℝ) * (c ^ 2 * sig2 / 2)) := prod_exp_const n (c ^ 2 * sig2 / 2)
  have hprod : ∏ i : Fin n, Real.exp (c ^ 2 * sig2 / 2)
      = Real.exp ((n : ℝ) * (c ^ 2 * sig2 / 2)) := prod_exp_const n (c ^ 2 * sig2 / 2)
  have hlog : Real.log (∏ i : Fin n, ∑ v, p i v * Real.exp (c * g i v))
      ≤ Real.log (∏ i : Fin n, Real.exp (c ^ 2 * sig2 / 2)) := by
    rw [Real.log_prod (fun i _ => ne_of_gt (hpos i)), hprod, Real.log_exp]
    calc ∑ i : Fin n, Real.log (∑ v, p i v * Real.exp (c * g i v))
        ≤ ∑ i : Fin n, (c ^ 2 * sig2 / 2) :=
          Finset.sum_le_sum (fun i _ =>
            (Real.log_le_log (hpos i) (hcoord i)).trans_eq (Real.log_exp _))
      _ = (n : ℝ) * (c ^ 2 * sig2 / 2) := by simp
  calc ∏ i, ∑ v, p i v * Real.exp (c * g i v)
      = Real.exp (Real.log (∏ i, ∑ v, p i v * Real.exp (c * g i v))) :=
        (Real.exp_log hA).symm
    _ ≤ Real.exp (Real.log (∏ i, Real.exp (c ^ 2 * sig2 / 2))) := Real.exp_le_exp.mpr hlog
    _ = Real.exp ((n : ℝ) * (c ^ 2 * sig2 / 2)) := by
        rw [hprod, Real.log_exp]
/-- Ожидание функции одной координаты произведения — это ожидание по этой координате. -/
theorem prodE_coord {n : ℕ} (q : V → ℝ) (hq1 : ∑ v, q v = 1) (i : Fin n) (f : V → ℝ) :
    prodE (fun _ => q) (fun ω => f (ω i)) = ∑ v, q v * f v := by
  classical
  unfold prodE prodDens
  have key : (fun ω : Fin n → V => (∏ k, q (ω k)) * f (ω i))
      = fun ω => ∏ k, (fun v => q v * (if k = i then f v else 1)) (ω k) := by
    funext ω
    rw [← Finset.mul_prod_erase (Finset.univ) (fun k => q (ω k)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ)
        (fun k => (fun v => q v * (if k = i then f v else 1)) (ω k)) (Finset.mem_univ i)]
    have : (∏ x ∈ Finset.univ.erase i, (fun v => q v * (if x = i then f v else 1)) (ω x))
        = ∏ x ∈ Finset.univ.erase i, q (ω x) :=
      Finset.prod_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
    rw [this]; simp; ring
  rw [key]
  have hf := (sum_prod_factor (fun k : Fin n => fun v => q v * (if k = i then f v else 1))).symm
  have hcoord : ∀ k : Fin n, (∑ v, q v * (if k = i then f v else 1))
      = if k = i then ∑ v, q v * f v else 1 := by
    intro k
    by_cases hk : k = i
    · subst hk; simp
    · simp only [hk, ite_false, mul_one]; exact hq1
  calc (∑ ω : Fin n → V, ∏ k, (fun v => q v * (if k = i then f v else 1)) (ω k))
      = ∏ k, ∑ v, q v * (if k = i then f v else 1) := by simpa only using hf.symm
    _ = ∏ k, (if k = i then ∑ v, q v * f v else 1) := Finset.prod_congr rfl fun k _ => hcoord k
    _ = ∑ v, q v * f v := by rw [Finset.prod_ite_eq']; simp

/-- Ожидание произведения функций двух **разных** координат — произведение ожиданий
(независимость координат произведения). -/
theorem prodE_two_coords {n : ℕ} (q : V → ℝ) (hq1 : ∑ v, q v = 1) (i j : Fin n) (hij : i ≠ j)
    (f g : V → ℝ) :
    prodE (fun _ => q) (fun ω => f (ω i) * g (ω j))
      = (∑ v, q v * f v) * (∑ v, q v * g v) := by
  classical
  unfold prodE prodDens
  have hji : j ≠ i := Ne.symm hij
  have key : (fun ω : Fin n → V => (∏ k, q (ω k)) * (f (ω i) * g (ω j)))
      = fun ω => ∏ k, (fun v => q v * (if k = i then f v else 1)
          * (if k = j then g v else 1)) (ω k) := by
    funext ω
    rw [← Finset.mul_prod_erase (Finset.univ) (fun k => q (ω k)) (Finset.mem_univ i)]
    have hq2 : (∏ x ∈ Finset.univ.erase i, q (ω x))
        = q (ω j) * ∏ x ∈ (Finset.univ.erase i).erase j, q (ω x) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)).symm
    rw [hq2, ← Finset.mul_prod_erase (Finset.univ)
        (fun k => (fun v => q v * (if k = i then f v else 1) * (if k = j then g v else 1)) (ω k))
        (Finset.mem_univ i)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i)
        (fun k => (fun v => q v * (if k = i then f v else 1) * (if k = j then g v else 1)) (ω k))
        (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
    have hrest : (∏ x ∈ (Finset.univ.erase i).erase j,
          (fun v => q v * (if x = i then f v else 1) * (if x = j then g v else 1)) (ω x))
        = ∏ x ∈ (Finset.univ.erase i).erase j, q (ω x) :=
      Finset.prod_congr rfl fun x hx => by
        have h1 : x ≠ j := (Finset.mem_erase.mp hx).1
        have h2 : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [h1, h2]
    rw [hrest]; simp [hij, hji]; ring
  rw [key]
  have hf := (sum_prod_factor (fun k : Fin n => fun v => q v * (if k = i then f v else 1)
      * (if k = j then g v else 1))).symm
  have hcoord : ∀ k : Fin n, (∑ v, q v * (if k = i then f v else 1) * (if k = j then g v else 1))
      = if k = i then ∑ v, q v * f v else if k = j then ∑ v, q v * g v else 1 := by
    intro k
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hji]
      · simp only [hki, hkj, ite_false, mul_one]; exact hq1
  calc (∑ ω : Fin n → V, ∏ k, (fun v => q v * (if k = i then f v else 1)
        * (if k = j then g v else 1)) (ω k))
      = ∏ k, ∑ v, q v * (if k = i then f v else 1) * (if k = j then g v else 1) := by
        simpa only using hf.symm
    _ = ∏ k, (if k = i then ∑ v, q v * f v else if k = j then ∑ v, q v * g v else 1) :=
        Finset.prod_congr rfl fun k _ => hcoord k
    _ = (∑ v, q v * f v) * (∑ v, q v * g v) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase j) _ hi]
        have hrest : (∏ x ∈ (Finset.univ.erase j).erase i,
              (if x = i then ∑ v, q v * f v else if x = j then ∑ v, q v * g v else 1)) = 1 := by
          rw [Finset.prod_eq_one]
          intro x hx
          have h1 : x ≠ i := (Finset.mem_erase.mp hx).1
          have h2 : x ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [h1, h2]
        rw [hrest]
        simp [hji, mul_comm]

omit [Nonempty V] in
/-- Линейность ожидания по конечной сумме слагаемых. -/
theorem prodE_sum {n : ℕ} (q : V → ℝ) {ι : Type*} [Fintype ι] (f : ι → (Fin n → V) → ℝ) :
    prodE (fun _ => q) (fun ω => ∑ i, f i ω) = ∑ i, prodE (fun _ => q) (fun ω => f i ω) := by
  classical
  unfold prodE
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ω _ => by rw [Finset.mul_sum]
end Hagi.Probability
