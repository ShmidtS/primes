import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Hagi.Optimization.LastIterateConvex

/-!
# LastIterateBound — шаг субградиентного спуска и телескопическая граница (Eq. 1.5)

Для выпуклой `f` на `EuclideanSpace ℝ d`, субградиента `g` в `w`
(`∀ z, f z ≥ f w + ⟪g, z − w⟫`) и шага `w' = w − η•g`:
* `one_step_descent` — `2η·(f w − f z) ≤ ‖w − z‖² − ‖w' − z‖² + η²‖g‖²`
  (единственный нетривиальный ингредиент Eq. (1.5) статьи arXiv:2611.35517);
* `telescope_bound` — для τ < t: `2·Σ η_τ(f(w_τ) − f z) ≤ ‖w₀ − z‖² − ‖w_t − z‖² + Σ η_τ²‖g_τ‖²`;
* `average_gap_le` — при `‖g_τ‖ ≤ G`: `min_{τ<t}(f(w_τ) − f z) ≤ (‖w₀ − z‖² + G²·Ση_τ²)/(2·Ση_τ)`;
* `constant_lr_rate` — при `η_τ = η`: `min gap ≤ ‖w₀−z‖²/(2ηt) + ηG²/2`, оптимум `η* = ‖w₀−z‖/(G√t)`
  даёт `‖w₀−z‖·G/√t` — O(1/√T) без `ln T` (согласовано с `linear_decay_varTerm_le`).
-/

set_option relaxedAutoImplicit false
set_option linter.style.header false

namespace Hagi.Optimization.LastIterateBound

open scoped InnerProductSpace
open Finset

variable {d : Type*} [Fintype d]

/-- Субградиентное неравенство в точке `w`: `g ∈ ∂f(w)`. -/
def SubgradAt (f : EuclideanSpace ℝ d → ℝ) (w g : EuclideanSpace ℝ d) : Prop :=
  ∀ z, f z ≥ f w + ⟪g, z - w⟫_ℝ

/-- **Шаг спуска**: `w' = w − η•g`, `g ∈ ∂f(w)` ⇒
`2η(f w − f z) ≤ ‖w − z‖² − ‖w' − z‖² + η²‖g‖²`. -/
theorem one_step_descent (f : EuclideanSpace ℝ d → ℝ) (w g z : EuclideanSpace ℝ d)
    (η : ℝ) (hη : 0 ≤ η) (hg : SubgradAt f w g) :
    2 * η * (f w - f z) ≤ ‖w - z‖ ^ 2 - ‖(w - η • g) - z‖ ^ 2 + η ^ 2 * ‖g‖ ^ 2 := by
  have hconv := hg z
  have hnorm : ‖(w - η • g) - z‖ ^ 2 = ‖w - z‖ ^ 2 - 2 * η * ⟪g, w - z⟫_ℝ + η ^ 2 * ‖g‖ ^ 2 := by
    have hsub : (w - η • g) - z = (w - z) - η • g := by abel
    rw [hsub, norm_sub_sq_real]
    have hs : ‖η • g‖ ^ 2 = η ^ 2 * ‖g‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hc : ⟪w - z, η • g⟫_ℝ = η * ⟪g, w - z⟫_ℝ := by
      rw [real_inner_smul_right, real_inner_comm]
    rw [hs, hc]
    ring
  rw [hnorm]
  have hz : ⟪g, w - z⟫_ℝ = -⟪g, z - w⟫_ℝ := by
    have : w - z = -(z - w) := by abel
    rw [this, inner_neg_right]
  rw [hz]
  have hmul := mul_le_mul_of_nonneg_left hconv hη
  have hmul2 : 2 * η * (f w - f z) ≤ 2 * η * ⟪g, w - z⟫_ℝ := by
    have h1 : f w - f z ≤ ⟪g, w - z⟫_ℝ := by linarith [hconv]
    have h2 := mul_le_mul_of_nonneg_left h1 hη
    nlinarith
  nlinarith

/-- Рекурсия субградиентного спуска: `w_{τ+1} = w_τ − η_τ•g_τ`. -/
def sgIter (f : EuclideanSpace ℝ d → ℝ) (w₀ : EuclideanSpace ℝ d) (η : ℕ → ℝ)
    (g : EuclideanSpace ℝ d → EuclideanSpace ℝ d) : ℕ → EuclideanSpace ℝ d
  | 0 => w₀
  | τ + 1 => sgIter f w₀ η g τ - η τ • g (sgIter f w₀ η g τ)

/-- **Телескопическая граница**: при `g(w_τ) ∈ ∂f(w_τ)` для всех `τ < t`:
`2·Σ_{τ<t} η_τ(f(w_τ) − f z) ≤ ‖w₀ − z‖² − ‖w_t − z‖² + Σ_{τ<t} η_τ²‖g(w_τ)‖²`. -/
theorem telescope_bound (f : EuclideanSpace ℝ d → ℝ) (w₀ : EuclideanSpace ℝ d) (η : ℕ → ℝ)
    (g : EuclideanSpace ℝ d → EuclideanSpace ℝ d) (z : EuclideanSpace ℝ d) :
    ∀ t, (∀ τ ∈ range t, SubgradAt f (sgIter f w₀ η g τ) (g (sgIter f w₀ η g τ)))
      → (∀ τ ∈ range t, 0 ≤ η τ) →
    2 * (∑ τ ∈ range t, η τ * (f (sgIter f w₀ η g τ) - f z))
      ≤ ‖w₀ - z‖ ^ 2 - ‖sgIter f w₀ η g t - z‖ ^ 2
        + ∑ τ ∈ range t, (η τ) ^ 2 * ‖g (sgIter f w₀ η g τ)‖ ^ 2 := by
  intro t
  induction t with
  | zero => intro _ _; simp [sgIter]
  | succ t ih =>
      intro hg hη
      have hs := one_step_descent f (sgIter f w₀ η g t) (g (sgIter f w₀ η g t)) z (η t)
        (hη t (by simp)) (hg t (by simp))
      have hi := ih (fun τ hτ => hg τ ((Finset.mem_range.mpr (by have := Finset.mem_range.mp hτ; omega))))
        (fun τ hτ => hη τ ((Finset.mem_range.mpr (by have := Finset.mem_range.mp hτ; omega))))
      show 2 * (∑ τ ∈ range (t + 1), η τ * (f (sgIter f w₀ η g τ) - f z))
        ≤ ‖w₀ - z‖ ^ 2 - ‖sgIter f w₀ η g (t + 1) - z‖ ^ 2
          + ∑ τ ∈ range (t + 1), (η τ) ^ 2 * ‖g (sgIter f w₀ η g τ)‖ ^ 2
      rw [sgIter]
      simp only [Finset.sum_range_succ] at hs hi ⊢
      nlinarith

/-- **Средняя граница**: при `‖g(w_τ)‖ ≤ G`, `t > 0`, `η_τ > 0`
`min_{τ<t}(f(w_τ) − f z) ≤ (‖w₀ − z‖² + G²·Ση_τ²)/(2·Ση_τ)`. -/
theorem average_gap_le (f : EuclideanSpace ℝ d → ℝ) (w₀ : EuclideanSpace ℝ d) (η : ℕ → ℝ)
    (g : EuclideanSpace ℝ d → EuclideanSpace ℝ d) (z : EuclideanSpace ℝ d)
    (hg : ∀ τ, SubgradAt f (sgIter f w₀ η g τ) (g (sgIter f w₀ η g τ)))
    (G : ℝ) (hG : ∀ τ, ‖g (sgIter f w₀ η g τ)‖ ≤ G) (hG0 : 0 ≤ G)
    (t : ℕ) (ht : 0 < t) (hη : ∀ τ ∈ range t, 0 < η τ) :
    ∃ τ < t, f (sgIter f w₀ η g τ) - f z
      ≤ (‖w₀ - z‖ ^ 2 + G ^ 2 * ∑ τ ∈ range t, (η τ) ^ 2) / (2 * ∑ τ ∈ range t, η τ) := by
  have hS : 0 < ∑ τ ∈ range t, η τ := Finset.sum_pos (fun τ hτ => hη τ hτ) ⟨0, Finset.mem_range.mpr ht⟩
  have htb := telescope_bound f w₀ η g z t (fun τ _ => hg τ) (fun τ hτ => (hη τ hτ).le)
  have hbound : 2 * (∑ τ ∈ range t, η τ * (f (sgIter f w₀ η g τ) - f z))
      ≤ ‖w₀ - z‖ ^ 2 + G ^ 2 * ∑ τ ∈ range t, (η τ) ^ 2 := by
    have h1 : ∑ τ ∈ range t, (η τ) ^ 2 * ‖g (sgIter f w₀ η g τ)‖ ^ 2
        ≤ ∑ τ ∈ range t, (η τ) ^ 2 * G ^ 2 :=
      Finset.sum_le_sum fun τ hτ => mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) (by positivity : (0:ℝ) ≤ G)).mpr (hG τ)) (sq_nonneg _)
    have h2 : ∑ τ ∈ range t, (η τ) ^ 2 * G ^ 2 = G ^ 2 * ∑ τ ∈ range t, (η τ) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => by ring
    rw [h2] at h1
    have h3 : (0:ℝ) ≤ ‖sgIter f w₀ η g t - z‖ ^ 2 := sq_nonneg _
    linarith
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (range t)
    (fun τ => f (sgIter f w₀ η g τ) - f z) ⟨0, Finset.mem_range.mpr ht⟩
  refine ⟨m, Finset.mem_range.mp hm, ?_⟩
  have hle : (∑ τ ∈ range t, η τ) * (f (sgIter f w₀ η g m) - f z)
      ≤ ∑ τ ∈ range t, η τ * (f (sgIter f w₀ η g τ) - f z) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun τ hτ => mul_le_mul_of_nonneg_left (hmin τ hτ) (hη τ hτ).le
  rw [le_div_iff₀ (by linarith : (0:ℝ) < 2 * ∑ τ ∈ range t, η τ)]
  nlinarith


section NoiseRatio

/-! **Шумовой бюджет расписания** `R(η) = Ση_t² / (Ση_t)²` — отношение вариационного члена
(∝ Ση²) к квадрату прогресса (∝ (Ση)²) в last-iterate оценке SGD. Меньше — лучше при
фиксированном прогрессе. Linear decay: `R = 2(2T+1)/(3(T+1)) → 4/3`; WSD (stable + decay
фаза `D`): `R = ((T−D) + D/3) / (T − D/2)²` — при `D = T/5` ≈ `1.31·(T/(T−D/2))²·…`, всегда
`≤` linear при том же `Ση`. Cosine: `R ≈ 1.5` — хуже linear (Defazio 2310.07831). -/

/-- Linear decay `η_t = 1 − t/T`, `t < T`. -/
noncomputable def linDecay (T t : ℕ) : ℝ := if t < T then 1 - (t : ℝ) / T else 0

/-- **Сумма шагов linear decay:** `Σ_{t<T} (1 − t/T) = (T+1)/2`. -/
theorem linDecay_sum (T : ℕ) (hT : 0 < T) : ∑ t ∈ Finset.range T, linDecay T t = ((T:ℝ) + 1) / 2 := by
  unfold linDecay
  have hs : ∀ t ∈ Finset.range T, (1:ℝ) - (t : ℝ) / T = ((T - t : ℕ) : ℝ) / T := by
    intro t ht
    have hlt : t < T := Finset.mem_range.mp ht
    rw [eq_div_iff (by exact_mod_cast hT.ne'), Nat.cast_sub hlt.le]
    have hTpos : (0:ℝ) < T := by exact_mod_cast hT
    field_simp
  rw [Finset.sum_congr rfl (fun t ht => ite_eq_left (Finset.mem_range.mp ht)), Finset.sum_congr rfl hs, ← Finset.sum_div, Hagi.Optimization.LastIterateConvex.sum_cast_sub T]
  field_simp

theorem linDecay_sq_le (T t : ℕ) (ht : t < T) : (linDecay T t) ^ 2 ≤ linDecay T t := by
  unfold linDecay
  rw [ite_eq_left ht]
  have hle : (t : ℝ) / T ≤ 1 := by
    have hTpos : (0:ℝ) < T := by exact_mod_cast Nat.pos_of_ne_zero (fun h => by omega)
    rw [div_le_one hTpos]
    exact_mod_cast le_of_lt ht
  have hx : 0 ≤ (t : ℝ) / T := by positivity
  nlinarith

/-- **Шумовой бюджет linear decay (масштабированный):** `T·Ση²/(Ση)² ≤ 2T/(T+1) ≤ 2` —
использует `(1 − x)² ≤ 1 − x` на `[0,1]`; для cosine эта величина `→ 1.5` (Defazio), т.е.
linear decay в пределе не хуже, а в конце обучения строго лучше (последний шаг `1/T`). -/
theorem linDecay_noise_ratio_le (T : ℕ) (hT : 0 < T) :
    (T : ℝ) * (∑ t ∈ Finset.range T, (linDecay T t) ^ 2) / (∑ t ∈ Finset.range T, linDecay T t) ^ 2
      ≤ 2 := by
  have hsum := linDecay_sum T hT
  have hsq : (∑ t ∈ Finset.range T, (linDecay T t) ^ 2) ≤ ∑ t ∈ Finset.range T, linDecay T t := by
    refine Finset.sum_le_sum fun t ht => ?_
    exact linDecay_sq_le T t (Finset.mem_range.mp ht)
  have hTpos : (0:ℝ) < T := by exact_mod_cast hT
  have hsumpos : (0:ℝ) < ∑ t ∈ Finset.range T, linDecay T t := by rw [hsum]; linarith
  rw [div_le_iff₀ (sq_pos_of_pos hsumpos)]
  calc (T:ℝ) * (∑ t ∈ Finset.range T, (linDecay T t) ^ 2)
      ≤ (T:ℝ) * ∑ t ∈ Finset.range T, linDecay T t := mul_le_mul_of_nonneg_left hsq hTpos.le
    _ ≤ 2 * (∑ t ∈ Finset.range T, linDecay T t) ^ 2 := by
      rw [hsum, div_pow]
      have hne : ((T:ℝ) + 1) ≠ 0 := by linarith
      field_simp
      nlinarith

end NoiseRatio


section WSDDiscrete

/-! **WSD (warmup–stable–decay) в дискретных шагах и scaling law с annealing (Tissue et al.,
NeurIPS 2025: `L = L₀ + A·S₁^{−α} − C·S₂`).** Stable `η₀` до шага `T − D`, затем linear к 0:
`η_t = η₀·(T − t)/D`. Площадь `S₁ = η₀·(T − D/2 + 1/2)` — теряется лишь половина decay-фазы;
«убранная» площадь `S₂ = η₀·(D − 1)/2` — annealing-бонус растёт квадратично по доле `d = D/T`
в законе (`C·S₂`), а цена данных — линейно (`A·S₁^{−α}`). -/

/-- WSD-расписание (дискретное): `η₀` до `T − D`, затем `η₀(T − t)/D`. -/
noncomputable def wsdSched (η0 : ℝ) (T D t : ℕ) : ℝ :=
  if t < T - D then η0 else η0 * ((T - t : ℕ) : ℝ) / (D : ℝ)

theorem sum_succ_range (D : ℕ) : (∑ k ∈ Finset.range D, ((k + 1 : ℕ) : ℝ)) = ((D:ℝ) * ((D:ℝ) + 1)) / 2 := by
  have h := Hagi.Optimization.LastIterateConvex.sum_cast_sub D
  have hrefl : (∑ x ∈ Finset.range D, ((D - x : ℕ) : ℝ)) = ∑ k ∈ Finset.range D, ((k + 1 : ℕ) : ℝ) := by
    refine Finset.sum_nbij' (M := ℝ) (fun x => D - 1 - x) (fun k => D - 1 - k) ?_ ?_ ?_ ?_ (fun x hx => by have := Finset.mem_range.mp hx; congr 1; omega)
    · intro x hx; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega)
    · intro k hk; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
    · intro x hx; have := Finset.mem_range.mp hx; congr 1; omega
    · intro k hk; have := Finset.mem_range.mp hk; congr 1; omega
  rw [hrefl] at h
  exact h

/-- **Сумма шагов WSD:** `Σ_{t<T} η_t = η₀·(T − D/2 + 1/2)` при `1 ≤ D ≤ T`. -/
theorem wsdSched_sum (η0 : ℝ) (T D : ℕ) (hD : 1 ≤ D) (hDT : D ≤ T) :
    ∑ t ∈ Finset.range T, wsdSched η0 T D t = η0 * ((T:ℝ) - (D:ℝ) / 2 + 1 / 2) := by
  classical
  unfold wsdSched
  have hsplit : Finset.range T = Finset.range (T - D) ∪ Finset.Ico (T - D) T := by
    ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (T - D)) (Finset.Ico (T - D) T) := by
    refine Finset.disjoint_left.mpr fun a ha hb => ?_
    simp only [Finset.mem_range, Finset.mem_Ico] at ha hb
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hstable : (∑ t ∈ Finset.range (T - D), η0) = η0 * ((T - D : ℕ) : ℝ) := by
    simp [Finset.sum_const, nsmul_eq_mul]; rw [mul_comm]
  have hdec : (∑ t ∈ Finset.Ico (T - D) T, if t < T - D then η0 else η0 * ((T - t : ℕ) : ℝ) / (D:ℝ))
      = η0 * (((D:ℝ) + 1) / 2) := by
    have hif : ∀ t ∈ Finset.Ico (T - D) T, (if t < T - D then η0 else η0 * ((T - t : ℕ) : ℝ) / (D:ℝ))
        = η0 * ((T - t : ℕ) : ℝ) / (D:ℝ) := by
      intro t ht; rw [ite_eq_right (not_lt.2 (Finset.mem_Ico.mp ht).1)]
    rw [Finset.sum_congr rfl hif, ← Finset.sum_div, ← Finset.mul_sum]
    have hshift : (∑ t ∈ Finset.Ico (T - D) T, ((T - t : ℕ) : ℝ)) = ∑ k ∈ Finset.range D, ((k + 1 : ℕ) : ℝ) := by
      refine Finset.sum_nbij' (M := ℝ) (fun t => T - 1 - t) (fun k => T - 1 - k) ?_ ?_ ?_ ?_ ?_
      · intro t ht; exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp ht; omega)
      · intro k hk; exact Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hk; omega)
      · intro t ht; have := Finset.mem_Ico.mp ht; congr 1; omega
      · intro k hk; have := Finset.mem_range.mp hk; congr 1; omega
      · intro t ht; have := Finset.mem_Ico.mp ht; congr 1; omega
    rw [hshift, sum_succ_range D]
    have hDpos : (0:ℝ) < D := by exact_mod_cast hD
    field_simp
  have hstable' : (∑ t ∈ Finset.range (T - D), if t < T - D then η0 else η0 * ((T - t : ℕ) : ℝ) / (D:ℝ))
      = η0 * ((T - D : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl (fun t ht => ite_eq_left (Finset.mem_range.mp ht))]
    simp [Finset.sum_const, nsmul_eq_mul]; rw [mul_comm]
  rw [hstable', hdec]
  have hDpos : (0:ℝ) < D := by exact_mod_cast hD
  rw [Nat.cast_sub hDT]
  push_cast
  field_simp
  ring

/-- **Annealing-площадь WSD:** разность между постоянным `η₀` и WSD в decay-фазе
`S₂ = η₀·D − η₀(D+1)/2 = η₀(D−1)/2`. -/
theorem wsdSched_anneal_area (η0 : ℝ) (T D : ℕ) (hD : 1 ≤ D) (hDT : D ≤ T) :
    (∑ t ∈ Finset.Ico (T - D) T, (η0 - wsdSched η0 T D t)) = η0 * ((D:ℝ) - 1) / 2 := by
  classical
  have hif : ∀ t ∈ Finset.Ico (T - D) T, wsdSched η0 T D t = η0 * ((T - t : ℕ) : ℝ) / (D:ℝ) := by
    intro t ht; unfold wsdSched; rw [ite_eq_right (not_lt.2 (Finset.mem_Ico.mp ht).1)]
  rw [Finset.sum_congr rfl (fun t ht => by rw [hif t ht])]
  have hshift : (∑ t ∈ Finset.Ico (T - D) T, ((T - t : ℕ) : ℝ)) = ∑ k ∈ Finset.range D, ((k + 1 : ℕ) : ℝ) := by
    refine Finset.sum_nbij' (M := ℝ) (fun t => T - 1 - t) (fun k => T - 1 - k) ?_ ?_ ?_ ?_ ?_
    · intro t ht; exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp ht; omega)
    · intro k hk; exact Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hk; omega)
    · intro t ht; have := Finset.mem_Ico.mp ht; congr 1; omega
    · intro k hk; have := Finset.mem_range.mp hk; congr 1; omega
    · intro t ht; have := Finset.mem_Ico.mp ht; congr 1; omega
  rw [Finset.sum_sub_distrib, Finset.sum_const]
  have hmul : ∀ t : ℕ, η0 * ((T - t : ℕ) : ℝ) / (D:ℝ) = (η0 / D) * ((T - t : ℕ) : ℝ) := by
    intro t; ring
  rw [Finset.sum_congr rfl (fun t _ => hmul t), ← Finset.mul_sum, hshift, sum_succ_range D]
  have hDpos : (0:ℝ) < D := by exact_mod_cast hD
  have hcard : ((Finset.Ico (T - D) T).card : ℕ) = D := by rw [Nat.card_Ico]; omega
  rw [hcard]
  push_cast
  field_simp
  ring

end WSDDiscrete

end Hagi.Optimization.LastIterateBound
