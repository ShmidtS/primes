/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib
import Hagi.Math.Foundations.Ortho
import Hagi.Probability.Concentration
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Hagi.Probability.KLSBridge
import Hagi.Step.SafeQP

/-!
# SafeQPAdaptive — AdaptiveSafeQP, SubspaceSafeQP, метрический и KLS-SafeQP (P2-391)

Вторая половина распила `SafeQP` (было 1861 строк): концентрация для адаптивно
выбранного направления (`AdaptiveSafeQP`, ε-сеть, `adaptive_net_concentration`),
`SubspaceSafeQP`, метрический SafeQP и KLS-SafeQP.
-/



/-!
# AdaptiveSafeQP — концентрация для адаптивно выбранного направления d*(ω)

Концентрация минибатч-градиента (`StochasticSafeQP` — только
фиксированное направление d) обобщается на ω-зависимое
направление d*(ω) через явную решётчатую ε-сеть.

1. `latticeNet n D epsDir M` — конечная ε_dir-сеть шара
   `{‖x‖ ≤ D}` в `EuclideanSpace ℝ (Fin n)`: точки решётки с
   шагом `h = epsDir/√n`, нормы ≤ D + epsDir; покрывает шар
   (`latticeNet_covers`), размер ≤ `(2M+1)^n`
   (`latticeNet_card_le`) при `M ≥ D·√n/epsDir + 1`;
2. `adaptive_net_concentration` — равномерная по сети и всем
   доменам i концентрация с вероятностью ≥ 1−δ при пороге
   `ε_net = σ(D+epsDir)√(2 log(2|K|N_net/δ)/m)`;
3. `adaptive_direction_concentration` — перенос на любое
   `d* : Ω → X` с `‖d*ω‖ ≤ D` (без измеримости d*):
   `|(1/m)Σⱼ ⟪ξ_{i,j}, d*⟫| ≤ ε_net + σ·epsDir`;
4. `adaptive_safeQP_feasibility` — если стохастический QP
   сертифицировал d*(ω) по минибатч-градиентам с бюджетами
   `eps i`, то истинные градиенты удовлетворяют
   `⟪g i, d*⟫ ≥ −(eps i + ε_net + σ·epsDir)`.

Ограничения: конечномерность; статистические посылки требуются
на всём шаре `‖v‖ ≤ D + epsDir`; выбор оптимального epsDir и
бесконечномерный режим — открыто.
-/

open Finset Real MeasureTheory ProbabilityTheory InnerProductSpace
open scoped NNReal

namespace Hagi.Step

section AdaptiveSafeQP

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {K : Type*} [Fintype K] [Nonempty K]

/-! ### Явная ε-сеть на решётке -/

/-- Шаг решётки `h = epsDir/√n` — разрешение сети по каждой
из n координат. -/
noncomputable def latticeStep (n : ℕ) (epsDir : ℝ) : ℝ := epsDir / Real.sqrt n

open Classical in
/-- Явная целочисленно-решётчатая ε_dir-сеть шара `{‖x‖ ≤ D}` в
`EuclideanSpace ℝ (Fin n)`: точки `h • z` с шагом
`h = epsDir/√n`, отфильтрованные условием
`∑ (h·z_k)² ≤ (D + epsDir)²`. -/
noncomputable def latticeNet (n : ℕ) (D epsDir : ℝ) (M : ℕ) :
    Finset (EuclideanSpace ℝ (Fin n)) :=
  ((Fintype.piFinset fun _ : Fin n => Finset.Icc (-(M : ℤ)) M).filter
      fun z => ∑ k, (latticeStep n epsDir * (z k : ℝ)) ^ 2 ≤ (D + epsDir) ^ 2).image
    fun z => WithLp.toLp 2 fun k => latticeStep n epsDir * (z k : ℝ)

/-- Точки сети лежат в шаре радиуса `D + epsDir`
(при `0 ≤ D + epsDir`). -/
theorem latticeNet_norm_le {n : ℕ} {D epsDir : ℝ} (hDE : 0 ≤ D + epsDir) {M : ℕ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ latticeNet n D epsDir M) :
    ‖v‖ ≤ D + epsDir := by
  classical
  simp only [latticeNet] at hv
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨hpi, hsum⟩ := Finset.mem_filter.mp hz
  have hvk : ∀ k, (WithLp.toLp 2 (fun k => latticeStep n epsDir * (z k : ℝ)) :
      EuclideanSpace ℝ (Fin n)) k = latticeStep n epsDir * (z k : ℝ) := fun k => rfl
  have hs : ∑ k, (latticeStep n epsDir * (z k : ℝ)) ^ 2
      = ‖(WithLp.toLp 2 (fun k => latticeStep n epsDir * (z k : ℝ)) :
          EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  rw [hs] at hsum
  have habs := abs_le_of_sq_le_sq hsum hDE
  rwa [abs_of_nonneg (norm_nonneg _)] at habs

/-- Покрытие: при `0 < n`, `0 ≤ D`, `0 < epsDir` и
`M ≥ D·√n/epsDir + 1` каждая точка x шара `‖x‖ ≤ D` лежит
в epsDir-окрестности некоторой точки сети (покоординатное
округление вниз). -/
theorem latticeNet_covers {n : ℕ} (hn : 0 < n) {D epsDir : ℝ} (hD : 0 ≤ D)
    (hepsDir : 0 < epsDir) {M : ℕ} (hM : D * Real.sqrt n / epsDir + 1 ≤ (M : ℝ))
    (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ ≤ D) :
    ∃ v ∈ latticeNet n D epsDir M, ‖x - v‖ ≤ epsDir := by
  classical
  have hdef : latticeStep n epsDir = epsDir / Real.sqrt n := rfl
  have hnneg : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.le
  have hnne : ((n : ℝ)) ≠ 0 := by exact_mod_cast hn.ne'
  have hnpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hh : 0 < epsDir / Real.sqrt n := div_pos hepsDir hnpos
  have hsqn : (epsDir / Real.sqrt n) ^ 2 * (n : ℝ) = epsDir ^ 2 := by
    rw [div_pow, Real.sq_sqrt hnneg, div_mul_cancel₀ (epsDir ^ 2) hnne]
  -- оценка координаты: |x k| ≤ ‖x‖ ≤ D (евклидова норма мажорирует координаты)
  have hxk : ∀ k, |x k| ≤ D := by
    intro k
    have h1 : (x k) ^ 2 ≤ ∑ i, (x i) ^ 2 :=
      Finset.single_le_sum (f := fun i => (x i) ^ 2) (fun i _ => sq_nonneg _) (mem_univ k)
    rw [← EuclideanSpace.real_norm_sq_eq] at h1
    exact le_trans (abs_le_of_sq_le_sq h1 (norm_nonneg x)) hx
  -- округлённый решётчатый вектор
  set z : Fin n → ℤ := fun k => Int.floor (x k / (epsDir / Real.sqrt n)) with hzdef
  set v : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun k => (epsDir / Real.sqrt n) * (z k : ℝ) with hvdef
  have hvk : ∀ k, v k = (epsDir / Real.sqrt n) * (z k : ℝ) := fun k => rfl
  -- погрешность округления по координате лежит в [0, h]
  have hround : ∀ k, 0 ≤ x k - (epsDir / Real.sqrt n) * (z k : ℝ)
      ∧ x k - (epsDir / Real.sqrt n) * (z k : ℝ) ≤ epsDir / Real.sqrt n := by
    intro k
    have hfl : ((z k : ℤ) : ℝ) ≤ x k / (epsDir / Real.sqrt n) := Int.floor_le _
    have hfs : x k / (epsDir / Real.sqrt n) < ((z k : ℤ) : ℝ) + 1 :=
      Int.lt_floor_add_one _
    have hlow : (epsDir / Real.sqrt n) * ((z k : ℤ) : ℝ) ≤ x k := by
      have h1 := mul_le_mul_of_nonneg_right hfl hh.le
      rwa [mul_comm, div_mul_cancel₀ (x k) hh.ne'] at h1
    have hhigh : x k < (epsDir / Real.sqrt n) * ((z k : ℤ) : ℝ)
        + epsDir / Real.sqrt n := by
      have h2 := mul_lt_mul_of_pos_right hfs hh
      rw [div_mul_cancel₀ (x k) hh.ne'] at h2
      ring_nf at h2 ⊢
      linarith
    constructor <;> linarith
  -- ‖x - v‖ ≤ epsDir
  have hdist : ‖x - v‖ ≤ epsDir := by
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        (x k - v k) ^ 2 ≤ (epsDir / Real.sqrt n) ^ 2 := by
      intro k _
      have ⟨h0, h1⟩ := hround k
      rw [hvk k]
      nlinarith [hh.le]
    have hsumle : ∑ k, (x k - v k) ^ 2 ≤ epsDir ^ 2 := by
      calc ∑ k, (x k - v k) ^ 2 ≤ ∑ k, (epsDir / Real.sqrt n) ^ 2 :=
            Finset.sum_le_sum hterm
        _ = Finset.card (Finset.univ : Finset (Fin n)) * (epsDir / Real.sqrt n) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (n : ℝ) * (epsDir / Real.sqrt n) ^ 2 := by simp
        _ = epsDir ^ 2 := by rw [mul_comm]; exact hsqn
    have hsq : (‖x - v‖) ^ 2 ≤ epsDir ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact hsumle
    have habs := abs_le_of_sq_le_sq hsq hepsDir.le
    rwa [abs_of_nonneg (norm_nonneg _)] at habs
  -- ‖v‖ ≤ D + epsDir (неравенство треугольника)
  have hvnorm : ‖v‖ ≤ D + epsDir := by
    have hvx : ‖v‖ = ‖x - (x - v)‖ := by
      have : x - (x - v) = v := by abel
      rw [this]
    rw [hvx]
    have ht := norm_sub_le x (x - v)
    linarith [hx, hdist, ht]
  refine ⟨v, ?_, hdist⟩
  rw [latticeNet]
  refine Finset.mem_image.mpr ⟨z, ?_, rfl⟩
  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
  · -- z лежит в целочисленном параллелепипеде
    have hDh : D / (epsDir / Real.sqrt n) = D * Real.sqrt n / epsDir := by
      rw [div_eq_inv_mul, inv_div, mul_div_assoc, mul_comm]
    refine Fintype.mem_piFinset.mpr fun k => Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · -- -(M:ℤ) ≤ z k
      have hfu : x k / (epsDir / Real.sqrt n) - 1 < ((z k : ℤ) : ℝ) :=
        Int.sub_one_lt_floor _
      have hkabs : -(|x k| / (epsDir / Real.sqrt n)) ≤ x k / (epsDir / Real.sqrt n) := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right (neg_abs_le _) hh.le
      have hkD : |x k| / (epsDir / Real.sqrt n) ≤ D * Real.sqrt n / epsDir := by
        rw [← hDh]
        exact div_le_div_of_nonneg_right (hxk k) hh.le
      have hz : (-(M : ℤ) : ℝ) ≤ ((z k : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hz
    · -- z k ≤ M
      have hfl : ((z k : ℤ) : ℝ) ≤ x k / (epsDir / Real.sqrt n) :=
        Int.floor_le _
      have hkabs : x k / (epsDir / Real.sqrt n) ≤ |x k| / (epsDir / Real.sqrt n) :=
        div_le_div_of_nonneg_right (le_abs_self _) hh.le
      have hkD : |x k| / (epsDir / Real.sqrt n) ≤ D * Real.sqrt n / epsDir := by
        rw [← hDh]
        exact div_le_div_of_nonneg_right (hxk k) hh.le
      have hz : ((z k : ℤ) : ℝ) ≤ ((M : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hz
  · -- предикат фильтра: ∑ (h·z_k)² ≤ (D + epsDir)²
    have hvv : ∀ k, (epsDir / Real.sqrt n) * (z k : ℝ) = v k := fun k => (hvk k).symm
    have hcalc : ∑ k, ((epsDir / Real.sqrt n) * (z k : ℝ)) ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
    change ∑ k, ((epsDir / Real.sqrt n) * (z k : ℝ)) ^ 2 ≤ (D + epsDir) ^ 2
    rw [hcalc]
    exact sq_le_sq' (by linarith [norm_nonneg v]) hvnorm

/-- `(latticeNet n D epsDir M).card ≤ (2 * M + 1) ^ n`. -/
theorem latticeNet_card_le (n : ℕ) (D epsDir : ℝ) (M : ℕ) :
    (latticeNet n D epsDir M).card ≤ (2 * M + 1) ^ n := by
  classical
  have hbox : (Fintype.piFinset fun _ : Fin n => Finset.Icc (-(M : ℤ)) M).card
      = (2 * M + 1) ^ n := by
    rw [Fintype.piFinset, Finset.card_map, Finset.card_pi]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    have hnat0 : (((M : ℤ) + 1 - (-(M : ℤ))).toNat : ℤ) = ((2 * M + 1 : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (by omega)]
      push_cast
      omega
    have hnat : ((M : ℤ) + 1 - (-(M : ℤ))).toNat = 2 * M + 1 := by
      exact_mod_cast hnat0
    rw [hnat]
  calc (latticeNet n D epsDir M).card
      ≤ ((Fintype.piFinset fun _ : Fin n => Finset.Icc (-(M : ℤ)) M).filter
          fun z => ∑ k, (latticeStep n epsDir * (z k : ℝ)) ^ 2 ≤ (D + epsDir) ^ 2).card := by
        change Finset.card (Finset.image _ _) ≤ _
        exact Finset.card_image_le
    _ ≤ (Fintype.piFinset fun _ : Fin n => Finset.Icc (-(M : ℤ)) M).card := by
        show Finset.card (Finset.filter _ _) ≤ _
        exact Finset.card_filter_le _ _
    _ = (2 * M + 1) ^ n := hbox

/-! ### Равномерная концентрация по сети -/

/-- Явный сетевой шумовой порог
`ε_net = σ(D+epsDir)√(2·log(2|K|·(2M+1)^n/δ)/m)`. -/
noncomputable def adaptiveNoiseEps (K : Type*) [Fintype K] (n : ℕ) (D epsDir : ℝ) (M : ℕ)
    (sigma : ℝ) (m : ℕ) (delta : ℝ) : ℝ :=
  sigma * (D + epsDir) *
    Real.sqrt (2 * Real.log (2 * (Fintype.card K : ℝ) * ((2 * M + 1) ^ n : ℝ) / delta) / (m : ℝ))

/-- Равномерная по сети концентрация: при статистических
посылках на шаре `‖v‖ ≤ D + epsDir` (измеримость,
средние нулевые, независимость, `‖ξ‖ ≤ σ`) с вероятностью
`≥ 1 − δ` одновременно для всех i и всех точек сети v
выполнено `|(1/m)Σⱼ ⟪ξ_{i,j}, v⟫| ≤ adaptiveNoiseEps`.
Доказательство: пер-точечный Hoeffding (`minibatch_inner_tail`)
+ двусторонний union bound по |K| × |net| ≤ (2M+1)^n. -/
theorem adaptive_net_concentration {m : ℕ} (hm : 0 < m) {n : ℕ}
    (sigma : ℝ) (hsigma : 0 < sigma) (D : ℝ) (hD : 0 ≤ D) (epsDir : ℝ) (hepsDir : 0 < epsDir)
    {M : ℕ}
    (xi : K → Fin m → Ω → EuclideanSpace ℝ (Fin n))
    (h_emp_noise_meas : ∀ i j (v : EuclideanSpace ℝ (Fin n)), ‖v‖ ≤ D + epsDir →
      Measurable fun ω => ⟪xi i j ω, v⟫_ℝ)
    (h_emp_noise_zero : ∀ i j (v : EuclideanSpace ℝ (Fin n)), ‖v‖ ≤ D + epsDir →
      μ[fun ω => ⟪xi i j ω, v⟫_ℝ] = 0)
    (h_emp_noise_indep : ∀ i (v : EuclideanSpace ℝ (Fin n)), ‖v‖ ≤ D + epsDir →
      iIndepFun (fun j : Fin m => fun ω => ⟪xi i j ω, v⟫_ℝ) μ)
    (h_emp_noise_bound : ∀ i j ω, ‖xi i j ω‖ ≤ sigma)
    (delta : ℝ) (hdelta : delta ∈ Set.Ioo 0 1) :
    μ.real {ω | ∀ i, ∀ v ∈ latticeNet n D epsDir M,
      |(m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, v⟫_ℝ|
        ≤ adaptiveNoiseEps K n D epsDir M sigma m delta} ≥ 1 - delta := by
  classical
  obtain ⟨hd1, hd2⟩ := Set.mem_Ioo.mp hdelta
  set N := ((2 * M + 1) ^ n : ℝ) with hN
  set L := 2 * Real.log (2 * (Fintype.card K : ℝ) * N / delta) with hL
  set A := adaptiveNoiseEps K n D epsDir M sigma m delta with hA
  set Rmax := sigma * (D + epsDir) with hRmax
  have hcardK : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcardKne : (Fintype.card K : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
    linarith
  have hNpos : (1 : ℝ) ≤ N := by
    have h2 : (1 : ℕ) ≤ (2 * M + 1) ^ n := Nat.one_le_pow n (2 * M + 1) (by omega)
    have h3 : (1 : ℝ) ≤ ((2 * M + 1) ^ n : ℝ) := by exact_mod_cast h2
    exact h3
  have hNne : N ≠ 0 := by
    have : (0 : ℝ) < N := by linarith
    linarith
  have hDE : 0 ≤ D + epsDir := by linarith
  -- аргумент логарифма больше 1, логарифм положителен и A ≥ 0
  have harg : (1 : ℝ) < 2 * (Fintype.card K : ℝ) * N / delta := by
    rw [lt_div_iff₀ hd1]
    nlinarith [hcardK, hNpos]
  have hLpos : 0 < L := by
    have := Real.log_pos harg
    linarith
  have hmp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hAnn : 0 ≤ A := by
    rw [hA]
    exact mul_nonneg (mul_nonneg hsigma.le hDE) (Real.sqrt_nonneg _)
  -- определение раскрывается в σ(D+eps)·√(L/m)
  have hAdef : A = Rmax * Real.sqrt (L / (m : ℝ)) := rfl
  -- тождество показателя: m·A² = Rmax²·L
  have hsq : (m : ℝ) * A ^ 2 = Rmax ^ 2 * L := by
    rw [hAdef, hRmax, mul_pow, Real.sq_sqrt (div_nonneg hLpos.le hmp.le)]
    field_simp
  -- тождество экспоненты: exp(−m·A²/(2·Rmax²)) = δ/(2|K|N)
  have hRne : Rmax ≠ 0 := by
    rw [hRmax]
    positivity
  have hLdef : L = 2 * Real.log (2 * (Fintype.card K : ℝ) * N / delta) := rfl
  have h2ne : (2 * Rmax ^ 2) ≠ 0 := by positivity
  have hexp : Real.exp (- (m : ℝ) * A ^ 2 / (2 * Rmax ^ 2))
      = delta / (2 * (Fintype.card K : ℝ) * N) := by
    have hpos : (0 : ℝ) < 2 * (Fintype.card K : ℝ) * N / delta :=
      div_pos (by positivity) hd1
    have hstep : -(m : ℝ) * A ^ 2 / (2 * Rmax ^ 2) = -L / 2 := by
      have h1 : -(m : ℝ) * A ^ 2 = -(Rmax ^ 2 * L) := by
        rw [← hsq, neg_mul]
      rw [h1, div_eq_div_iff h2ne two_ne_zero]
      ring
    have hL2 : -L / 2 = -Real.log (2 * (Fintype.card K : ℝ) * N / delta) := by
      rw [hLdef]
      ring
    rw [hstep, hL2, Real.exp_neg, Real.exp_log hpos, inv_div]
  -- двусторонняя оценка хвоста для пары (i, v): ≤ δ/(|K|·N)
  have hpair : ∀ (i : K) (v : EuclideanSpace ℝ (Fin n)), v ∈ latticeNet n D epsDir M →
      μ.real {ω | A < |(m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, v⟫_ℝ|}
        ≤ delta / ((Fintype.card K : ℝ) * N) := by
    intro i v hv
    have hvnorm : ‖v‖ ≤ D + epsDir := latticeNet_norm_le hDE hv
    by_cases hv0 : v = 0
    · subst hv0
      have hset : {ω : Ω | A < |(m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, 0⟫_ℝ|} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, inner_zero_right,
          Finset.sum_const_zero, mul_zero, abs_zero]
        exact ⟨fun h => absurd h (not_lt.2 hAnn), fun h => h.elim⟩
      rw [hset, measureReal_empty]
      have hdenpos : (0 : ℝ) < (Fintype.card K : ℝ) * N := by
        have : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
        have hNp : (0 : ℝ) < N := by rw [hN]; positivity
        positivity
      exact div_nonneg hd1.le hdenpos.le
    · set Rv := sigma * ‖v‖ with hRv
      have hRvpos : 0 < Rv := by rw [hRv]; exact mul_pos hsigma (norm_pos_iff.mpr hv0)
      have hRvle : Rv ≤ Rmax := by
        rw [hRv, hRmax]
        exact mul_le_mul_of_nonneg_left hvnorm hsigma.le
      -- проекции ограничены величиной Rv = σ‖v‖ (Коши–Шварц)
      have hB : ∀ j ω, |⟪xi i j ω, v⟫_ℝ| ≤ Rv := by
        intro j ω
        calc |⟪xi i j ω, v⟫_ℝ| = ‖⟪xi i j ω, v⟫_ℝ‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖xi i j ω‖ * ‖v‖ := norm_inner_le_norm _ _
          _ ≤ Rv := by
              rw [hRv]
              exact mul_le_mul_of_nonneg_right (h_emp_noise_bound i j ω) (norm_nonneg v)
      -- оба односторонних хвоста Хёфдинга (`minibatch_inner_tail`)
      have htail_down := minibatch_inner_tail hm (fun j ω => ⟪xi i j ω, v⟫_ℝ) Rv hRvpos
        (fun j => h_emp_noise_meas i j v hvnorm) (h_emp_noise_indep i v hvnorm)
        (fun j => h_emp_noise_zero i j v hvnorm) hB hAnn
      have htail_up0 := minibatch_inner_tail hm (fun j ω => -(⟪xi i j ω, v⟫_ℝ)) Rv hRvpos
        (fun j => (h_emp_noise_meas i j v hvnorm).neg)
        ((h_emp_noise_indep i v hvnorm).comp _ (fun _ => measurable_id.neg))
        (fun j => by
          show ∫ (x : Ω), -(⟪xi i j x, v⟫_ℝ) ∂μ = 0
          rw [integral_neg, h_emp_noise_zero i j v hvnorm]
          ring)
        (fun j ω => by simpa using hB j ω) hAnn
      have htail_up : μ.real {ω : Ω | (m : ℝ) * A ≤ ∑ j, ⟪xi i j ω, v⟫_ℝ}
          ≤ Real.exp (- (m : ℝ) * A ^ 2 / (2 * Rv ^ 2)) := by
        have hseteq : {ω : Ω | (m : ℝ) * A ≤ ∑ j, -(-(⟪xi i j ω, v⟫_ℝ))}
            = {ω : Ω | (m : ℝ) * A ≤ ∑ j, ⟪xi i j ω, v⟫_ℝ} := by
          ext ω
          simp only [Set.mem_ofPred_eq, neg_neg]
        rw [← hseteq]
        exact htail_up0
      -- ослабляем показатель с Rv до Rmax (Rv ≤ Rmax)
      have hex : Real.exp (- (m : ℝ) * A ^ 2 / (2 * Rv ^ 2))
          ≤ delta / (2 * (Fintype.card K : ℝ) * N) := by
        have h2 : 2 * Rv ^ 2 ≤ 2 * Rmax ^ 2 := by nlinarith [hRvle, hRvpos.le]
        have hA2nn : (0 : ℝ) ≤ (m : ℝ) * A ^ 2 := by positivity
        have hfrac : (m : ℝ) * A ^ 2 / (2 * Rmax ^ 2) ≤ (m : ℝ) * A ^ 2 / (2 * Rv ^ 2) :=
          div_le_div_of_nonneg_left hA2nn (by positivity) h2
        refine le_trans (Real.exp_le_exp.mpr ?_) (le_of_eq hexp)
        have hnege : (-(m : ℝ)) * A ^ 2 = -((m : ℝ) * A ^ 2) := by ring
        rw [hnege, neg_div, neg_div]
        linarith [hfrac]
      -- событие отказа содержится в объединении двух хвостов
      have hsub : {ω : Ω | A < |(m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, v⟫_ℝ|}
          ⊆ {ω : Ω | (m : ℝ) * A ≤ ∑ j, ⟪xi i j ω, v⟫_ℝ}
            ∪ {ω : Ω | (m : ℝ) * A ≤ ∑ j, -(⟪xi i j ω, v⟫_ℝ)} := by
        rintro ω hω
        simp only [Set.mem_ofPred_eq] at hω
        have hmp2 : (m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, v⟫_ℝ ≠ 0 := by
          intro h0
          rw [h0, abs_zero] at hω
          exact absurd hω (not_lt.2 hAnn)
        rcases lt_or_gt_of_ne hmp2 with hneg | hpos
        · refine Or.inr ?_
          have h1 : A < -((m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, v⟫_ℝ) := by
            rwa [abs_of_neg hneg] at hω
          rw [inv_mul_eq_div, ← neg_div, lt_div_iff₀ hmp] at h1
          have hnegsum : ∑ j, -(⟪xi i j ω, v⟫_ℝ)
              = -∑ j, ⟪xi i j ω, v⟫_ℝ := by simp [Finset.sum_neg_distrib]
          rw [← hnegsum] at h1
          have h2 : (m : ℝ) * A < ∑ j, -(⟪xi i j ω, v⟫_ℝ) := by
            rw [mul_comm]; exact h1
          exact le_of_lt h2
        · refine Or.inl ?_
          have h1 : A < (m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, v⟫_ℝ := by
            rwa [abs_of_pos hpos] at hω
          rw [inv_mul_eq_div, lt_div_iff₀ hmp] at h1
          have h2 : (m : ℝ) * A < ∑ j, ⟪xi i j ω, v⟫_ℝ := by
            rw [mul_comm]; exact h1
          exact le_of_lt h2
      calc μ.real {ω : Ω | A < |(m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, v⟫_ℝ|}
          ≤ μ.real ({ω : Ω | (m : ℝ) * A ≤ ∑ j, ⟪xi i j ω, v⟫_ℝ}
            ∪ {ω : Ω | (m : ℝ) * A ≤ ∑ j, -(⟪xi i j ω, v⟫_ℝ)}) := measureReal_mono hsub
        _ ≤ μ.real {ω : Ω | (m : ℝ) * A ≤ ∑ j, ⟪xi i j ω, v⟫_ℝ}
            + μ.real {ω : Ω | (m : ℝ) * A ≤ ∑ j, -(⟪xi i j ω, v⟫_ℝ)} := measureReal_union_le _ _
        _ ≤ delta / ((Fintype.card K : ℝ) * N) := by
            have hsumle := add_le_add htail_up htail_down
            have hdivpos : (0 : ℝ) < delta / ((Fintype.card K : ℝ) * N) := by
              have hdenpos : (0 : ℝ) < (Fintype.card K : ℝ) * N := by
                have : (0 : ℝ) < (Fintype.card K : ℝ) := by
                  exact_mod_cast Fintype.card_pos
                have hNp : (0 : ℝ) < N := by rw [hN]; positivity
                positivity
              exact div_pos hd1 hdenpos
            have hEq : (2 : ℝ) * (delta / (2 * (Fintype.card K : ℝ) * N))
                = delta / ((Fintype.card K : ℝ) * N) := by ring
            nlinarith [hex, hsumle, hEq]
  -- плохое событие одного домена по сети
  have hBadNet : ∀ i, μ.real (⋃ v ∈ latticeNet n D epsDir M,
      {ω | A < |(m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, v⟫_ℝ|}) ≤ delta / ((Fintype.card K : ℝ)) := by
    intro i
    calc μ.real (⋃ v ∈ latticeNet n D epsDir M,
          {ω | A < |(m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, v⟫_ℝ|})
        ≤ ∑ v ∈ latticeNet n D epsDir M,
            μ.real {ω | A < |(m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, v⟫_ℝ|} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ v ∈ latticeNet n D epsDir M, delta / ((Fintype.card K : ℝ) * N) :=
          Finset.sum_le_sum fun v hv => hpair i v hv
      _ = (latticeNet n D epsDir M).card * (delta / ((Fintype.card K : ℝ) * N)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * (delta / ((Fintype.card K : ℝ) * N)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [hN]
          exact_mod_cast latticeNet_card_le n D epsDir M
      _ = delta / ((Fintype.card K : ℝ)) := by field_simp
  -- полное плохое событие по всем доменам
  have hBad : μ.real (⋃ i : K, ⋃ v ∈ latticeNet n D epsDir M,
      {ω | A < |(m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, v⟫_ℝ|}) ≤ delta := by
    calc μ.real (⋃ i : K, ⋃ v ∈ latticeNet n D epsDir M,
          {ω | A < |(m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, v⟫_ℝ|})
        ≤ ∑ i, μ.real (⋃ v ∈ latticeNet n D epsDir M,
            {ω | A < |(m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, v⟫_ℝ|}) :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ i, delta / ((Fintype.card K : ℝ)) := Finset.sum_le_sum fun i _ => hBadNet i
      _ = delta := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
          exact mul_div_cancel₀ delta hcardKne
  -- измеримость полного плохого события
  have hBadMeas : MeasurableSet (⋃ i : K, ⋃ v ∈ latticeNet n D epsDir M,
      {ω | A < |(m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, v⟫_ℝ|}) := by
    refine MeasurableSet.iUnion fun i => Finset.measurableSet_biUnion _ fun v hv => ?_
    have hvnorm : ‖v‖ ≤ D + epsDir := latticeNet_norm_le hDE hv
    have havg : Measurable fun ω => ∑ j, ⟪xi i j ω, v⟫_ℝ :=
      Finset.measurable_sum Finset.univ fun j _ => h_emp_noise_meas i j v hvnorm
    exact measurableSet_lt measurable_const
      (Measurable.abs (measurable_const.mul havg))
  -- хорошее событие: дополнение плохого, поточечное вложение
  have hcomp : 1 - delta
      ≤ μ.real (⋃ i : K, ⋃ v ∈ latticeNet n D epsDir M,
          {ω | A < |(m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, v⟫_ℝ|})ᶜ := by
    rw [measureReal_compl hBadMeas, probReal_univ]
    linarith
  refine le_trans hcomp (measureReal_mono ?_)
  intro ω hω i v hv
  have hnot : ¬ (A < |(m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, v⟫_ℝ|) := by
    have h1 : ω ∈ (⋃ i : K, ⋃ v ∈ latticeNet n D epsDir M,
      {ω | A < |(m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, v⟫_ℝ|})ᶜ := hω
    simp only [Set.mem_compl_iff, Set.mem_iUnion] at h1
    push Not at h1
    exact h1 i v hv
  simpa using not_lt.mp hnot

/-- Для любого `dstar : Ω → EuclideanSpace ℝ (Fin n)` с
`‖dstar ω‖ ≤ D` (измеримость не требуется): при статистических
посылках `adaptive_net_concentration` с вероятностью `≥ 1 − δ`
одновременно для всех i выполнено
`|(1/m)Σⱼ ⟪ξ_{i,j}(ω), dstar ω⟫| ≤ adaptiveNoiseEps + σ·epsDir`
(покрытие d* точкой сети + σ-липшицевость ⟪ξ_avg, ·⟫). -/
theorem adaptive_direction_concentration {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : 0 < n)
    (sigma : ℝ) (hsigma : 0 < sigma) (D : ℝ) (hD : 0 ≤ D) (epsDir : ℝ) (hepsDir : 0 < epsDir)
    {M : ℕ} (hM : D * Real.sqrt n / epsDir + 1 ≤ (M : ℝ))
    (xi : K → Fin m → Ω → EuclideanSpace ℝ (Fin n))
    (h_emp_noise_meas : ∀ i j (v : EuclideanSpace ℝ (Fin n)), ‖v‖ ≤ D + epsDir →
      Measurable fun ω => ⟪xi i j ω, v⟫_ℝ)
    (h_emp_noise_zero : ∀ i j (v : EuclideanSpace ℝ (Fin n)), ‖v‖ ≤ D + epsDir →
      μ[fun ω => ⟪xi i j ω, v⟫_ℝ] = 0)
    (h_emp_noise_indep : ∀ i (v : EuclideanSpace ℝ (Fin n)), ‖v‖ ≤ D + epsDir →
      iIndepFun (fun j : Fin m => fun ω => ⟪xi i j ω, v⟫_ℝ) μ)
    (h_emp_noise_bound : ∀ i j ω, ‖xi i j ω‖ ≤ sigma)
    (dstar : Ω → EuclideanSpace ℝ (Fin n)) (h_dstar_norm : ∀ ω, ‖dstar ω‖ ≤ D)
    (delta : ℝ) (hdelta : delta ∈ Set.Ioo 0 1) :
    μ.real {ω | ∀ i, |(m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, dstar ω⟫_ℝ|
        ≤ adaptiveNoiseEps K n D epsDir M sigma m delta + sigma * epsDir} ≥ 1 - delta := by
  classical
  have hDE : 0 ≤ D + epsDir := by linarith
  have hmp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  -- сетевое событие, с вероятностью ≥ 1 − δ
  have hE := adaptive_net_concentration (M := M) hm sigma hsigma D hD epsDir hepsDir xi
    h_emp_noise_meas h_emp_noise_zero h_emp_noise_indep h_emp_noise_bound delta hdelta
  -- поточечный перенос: равномерность по сети + липшицевость ⟪ξ_avg, ·⟫
  refine le_trans hE (measureReal_mono ?_)
  intro ω hω i
  -- покрываем d*(ω) точкой сети
  obtain ⟨v, hvnet, hdist⟩ :=
    latticeNet_covers hn hD hepsDir hM (dstar ω) (h_dstar_norm ω)
  -- сетевая оценка в точке v
  have hv := hω i v hvnet
  -- выделяем слагаемое переноса
  have hsplit : (m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, dstar ω⟫_ℝ
      = (m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, v⟫_ℝ
        + (m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, dstar ω - v⟫_ℝ := by
    have hterm : ∀ j, ⟪xi i j ω, dstar ω⟫_ℝ
        = ⟪xi i j ω, v⟫_ℝ + ⟪xi i j ω, dstar ω - v⟫_ℝ := by
      intro j
      have hvv : v + (dstar ω - v) = dstar ω := by abel
      rw [← inner_add_right, hvv]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hterm j]; ring
  -- |среднее слагаемых переноса| ≤ σ·epsDir (σ-липшицевость)
  have htransfer : |(m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, dstar ω - v⟫_ℝ| ≤ sigma * epsDir := by
    have hbound : ∀ j, |⟪xi i j ω, dstar ω - v⟫_ℝ| ≤ sigma * epsDir := by
      intro j
      calc |⟪xi i j ω, dstar ω - v⟫_ℝ|
            = ‖⟪xi i j ω, dstar ω - v⟫_ℝ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖xi i j ω‖ * ‖dstar ω - v‖ := norm_inner_le_norm _ _
        _ ≤ sigma * epsDir :=
            mul_le_mul (h_emp_noise_bound i j ω) hdist (norm_nonneg _) hsigma.le
    have hsumbound : ∑ j, |⟪xi i j ω, dstar ω - v⟫_ℝ| ≤ (m : ℝ) * (sigma * epsDir) := by
      have hle : ∑ j, |⟪xi i j ω, dstar ω - v⟫_ℝ| ≤ ∑ j, sigma * epsDir :=
        Finset.sum_le_sum fun j _ => hbound j
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hle
      exact hle
    calc |(m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, dstar ω - v⟫_ℝ|
        ≤ (m : ℝ)⁻¹ * ∑ j, |⟪xi i j ω, dstar ω - v⟫_ℝ| := by
          have h1 := Finset.abs_sum_le_sum_abs (fun j => ⟪xi i j ω, dstar ω - v⟫_ℝ)
            Finset.univ
          have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hmp.le)
          simpa [← Finset.mul_sum] using h2
      _ ≤ (m : ℝ)⁻¹ * ((m : ℝ) * (sigma * epsDir)) :=
          mul_le_mul_of_nonneg_left hsumbound (inv_nonneg.mpr hmp.le)
      _ = sigma * epsDir := by field_simp
  rw [hsplit]
  calc |(m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, v⟫_ℝ + (m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, dstar ω - v⟫_ℝ|
      ≤ |(m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, v⟫_ℝ|
          + |(m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, dstar ω - v⟫_ℝ| :=
        abs_add_le _ _
    _ ≤ adaptiveNoiseEps K n D epsDir M sigma m delta + sigma * epsDir := by linarith

/-- При посылках `adaptive_direction_concentration`:
с вероятностью `≥ 1 − δ`, если стохастические ограничения
сертифицировали d*(ω) по минибатч-градиентам
(`−eps i ≤ ⟪g i + (1/m)Σⱼ ξ_{i,j}, d*⟫` для всех i),
то `⟪g i, dstar ω⟫ ≥ −(eps i + adaptiveNoiseEps + σ·epsDir)`
для всех i. -/
theorem adaptive_safeQP_feasibility {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : 0 < n)
    (sigma : ℝ) (hsigma : 0 < sigma) (D : ℝ) (hD : 0 ≤ D) (epsDir : ℝ) (hepsDir : 0 < epsDir)
    {M : ℕ} (hM : D * Real.sqrt n / epsDir + 1 ≤ (M : ℝ))
    (g : K → EuclideanSpace ℝ (Fin n))
    (xi : K → Fin m → Ω → EuclideanSpace ℝ (Fin n))
    (h_emp_noise_meas : ∀ i j (v : EuclideanSpace ℝ (Fin n)), ‖v‖ ≤ D + epsDir →
      Measurable fun ω => ⟪xi i j ω, v⟫_ℝ)
    (h_emp_noise_zero : ∀ i j (v : EuclideanSpace ℝ (Fin n)), ‖v‖ ≤ D + epsDir →
      μ[fun ω => ⟪xi i j ω, v⟫_ℝ] = 0)
    (h_emp_noise_indep : ∀ i (v : EuclideanSpace ℝ (Fin n)), ‖v‖ ≤ D + epsDir →
      iIndepFun (fun j : Fin m => fun ω => ⟪xi i j ω, v⟫_ℝ) μ)
    (h_emp_noise_bound : ∀ i j ω, ‖xi i j ω‖ ≤ sigma)
    (dstar : Ω → EuclideanSpace ℝ (Fin n)) (h_dstar_norm : ∀ ω, ‖dstar ω‖ ≤ D)
    (delta : ℝ) (hdelta : delta ∈ Set.Ioo 0 1) (eps : K → ℝ) :
    μ.real {ω | (∀ i, -eps i ≤ ⟪g i + (m : ℝ)⁻¹ • ∑ j, xi i j ω, dstar ω⟫_ℝ)
        → (∀ i, -(eps i + adaptiveNoiseEps K n D epsDir M sigma m delta + sigma * epsDir)
            ≤ ⟪g i, dstar ω⟫_ℝ)} ≥ 1 - delta := by
  classical
  -- событие концентрации для адаптивного направления
  have hG := adaptive_direction_concentration hm hn sigma hsigma D hD epsDir hepsDir hM xi
    h_emp_noise_meas h_emp_noise_zero h_emp_noise_indep h_emp_noise_bound dstar h_dstar_norm
    delta hdelta
  refine le_trans hG (measureReal_mono ?_)
  rintro ω hω hcert i
  -- расщепляем стохастическое скалярное произведение
  have hinner : ⟪g i + (m : ℝ)⁻¹ • ∑ j, xi i j ω, dstar ω⟫_ℝ
      = ⟪g i, dstar ω⟫_ℝ + (m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, dstar ω⟫_ℝ := by
    rw [inner_add_left, inner_smul_left, sum_inner]
    simp
  have hnoise := hω i
  obtain ⟨hn1, hn2⟩ := abs_le.mp hnoise
  have hcerti := hcert i
  rw [hinner] at hcerti
  have hbound : -(adaptiveNoiseEps K n D epsDir M sigma m delta + sigma * epsDir)
      ≤ (m : ℝ)⁻¹ * ∑ j, ⟪xi i j ω, dstar ω⟫_ℝ := by
    linarith
  linarith

end AdaptiveSafeQP

end Hagi.Step



/-!
# SubspaceSafeQP — концентрация в подпространстве направлений

Размерностный взрыв `adaptiveNoiseEps` = σ(D+ε)·√(2log(2|K|(2M+1)ⁿ/δ)/m)
делает равномерную концентрацию по ε-сети неприменимой к реальным
моделям: log|N| = O(n log M) при n ~ 10⁷ требует m ≫ n.

Лечение: направление d* и защищённые
градиенты g₁..g_K лежат в r-мерном подпространстве
span{d₀, g₁,…,g_K}, r = K+1 ≪ n. Если ι : ℝ^r → ℝ^n —
линейная изометрия (сохраняет скалярные произведения), и весь
шум лежит в подпространстве (ξ = ιζ), то вся концентрация
переносится на r-мерную сеть: порог зависит от r = K+1,
а не от числа параметров n. Поскольку r ≤ n, подпространный
порог ≤ полноразмерного (`subspace_eps_le_full`).

Имплементационный вывод (докстринг, не теорема): численный
решатель SafeQP должен работать в базисе подпространства
(разложение Каргуена в span{d₀, gᵢ}) — полиномиальная
сложность O(poly(K, m)) вместо экспоненты по n.
-/

open Finset Real MeasureTheory ProbabilityTheory InnerProductSpace

namespace Hagi.Step.SubspaceSafeQP

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {K : Type*} [Fintype K] [Nonempty K]

/-- Монотонность сетевого порога по размерности: при r ≤ n
r-мерная сеть не больше n-мерной (2M+1 ≥ 1, степень монотонна).
Это формализует «концентрация в подпространстве дешевле». -/
theorem subspace_eps_le_full {r n : ℕ} (hrn : r ≤ n) (D epsDir : ℝ)
    (hD : 0 ≤ D) (hepsDir : 0 ≤ epsDir) (M : ℕ) (sigma : ℝ)
    (hsigma : 0 ≤ sigma) (m : ℕ) (hm : 0 < m) (delta : ℝ)
    (hdelta : (0:ℝ) < delta)
    (hdle : (delta:ℝ) ≤ 2 * (Fintype.card K : ℝ) * ((2 * M + 1) ^ r : ℝ)) :
    adaptiveNoiseEps K r D epsDir M sigma m delta
      ≤ adaptiveNoiseEps K n D epsDir M sigma m delta := by
  unfold adaptiveNoiseEps
  have hfac : 0 ≤ sigma * (D + epsDir) :=
    mul_nonneg hsigma (add_nonneg hD hepsDir)
  have hmpos : (0:ℝ) < (m : ℝ) := by exact_mod_cast hm
  refine mul_le_mul le_rfl (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) hfac
  have h1r : (1:ℝ) ≤ 2 * (Fintype.card K : ℝ) * ((2 * M + 1) ^ r : ℝ) / delta := by
    rw [le_div_iff₀ hdelta]
    linarith
  have hnum : 2 * Real.log (2 * (Fintype.card K : ℝ) * ((2 * M + 1) ^ r : ℝ) / delta)
      ≤ 2 * Real.log (2 * (Fintype.card K : ℝ) * ((2 * M + 1) ^ n : ℝ) / delta) := by
    have hrle : ((2 * M + 1) ^ r : ℝ) ≤ ((2 * M + 1) ^ n : ℝ) := by
      norm_cast
      exact Nat.pow_le_pow_right (Nat.succ_le_succ (Nat.zero_le (2 * M))) hrn
    have hbase : (0:ℝ) < ((2 * M + 1) ^ r : ℝ) := by
      positivity
    have hcard : 0 < Fintype.card K := Fintype.card_pos (α := K)
    have h1 : (0:ℝ) < 2 := by norm_num
    have h2 : (0:ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr hcard
    have h3 : (0:ℝ) < ((2 * M + 1) ^ r : ℝ) := hbase
    have hApos : 0 < 2 * (Fintype.card K : ℝ) * ((2 * M + 1) ^ r : ℝ) / delta :=
      div_pos (mul_pos (mul_pos h1 h2) h3) hdelta
    have hAn : 2 * (Fintype.card K : ℝ) * ((2 * M + 1) ^ r : ℝ) / delta
        ≤ 2 * (Fintype.card K : ℝ) * ((2 * M + 1) ^ n : ℝ) / delta := by
      have hc2 : (0:ℝ) ≤ 2 * (Fintype.card K : ℝ) := by
        have := mul_nonneg (le_of_lt h1) (le_of_lt h2)
        exact this
      rw [div_le_div_iff_of_pos_right hdelta]
      exact mul_le_mul_of_nonneg_left hrle hc2
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log hApos hAn) (by norm_num)
  rw [div_le_div_iff_of_pos_right hmpos]
  exact hnum

end SubspaceSafeQP

end Hagi.Step

/-!
# Варианты SafeQP: метрический SafeQP и KLS-SafeQP

Проекция кандидата d₀ на допустимое множество
`⟪g_i, d⟫ ≥ −ε_i` в метрике d ↦ ‖A d‖ (симметричная
положительно определённая M = AᵀA при самосопряжённом
положительном A).

Существование и единственность сводятся к евклидову SafeQP
заменой координат y = A d: M-проекция d* = A⁻¹ y*, где y* —
евклидова проекция A d₀ на transported-множество с
градиентами (A⁻¹)† g_i.

Утверждений о спуске для исходной цели здесь нет:
метрическая геометрия и геометрия цели независимы —
условие спуска остаётся явной посылкой.
-/

open Real Finset InnerProductSpace InnerProduct

namespace Hagi.Step

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X]
variable {K : Type*} [Fintype K]

/-- M-метрика, заданная невырожденным носителем A:
‖d − e‖_M := ‖A (d − e)‖. -/
def mDist (A : X ≃L[ℝ] X) (d e : X) : ℝ := ‖A (d - e)‖

/-- Транспортированные градиенты: (A⁻¹)† g_i. -/
noncomputable def transportedGrad (A : X ≃L[ℝ] X) (g : K → X) : K → X :=
  fun i => ((A.symm : X →L[ℝ] X)†) (g i)

/-- Ключевой транспорт: в координатах y = A d допустимость
задаётся транспонированными градиентами (A⁻¹)† g_i:
y ∈ safeSet(transportedGrad) ↔ A⁻¹ y ∈ safeSet g. -/
theorem inner_transport (A : X ≃L[ℝ] X) (g : K → X) (eps : K → ℝ)
    (y : X) :
    y ∈ Hagi.safeSet (transportedGrad A g) eps ↔
      A.symm y ∈ Hagi.safeSet g eps := by
  unfold transportedGrad Hagi.safeSet
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h i
    have h1 := h i
    have hid : ⟪((A.symm : X →L[ℝ] X)†) (g i), y⟫_ℝ
        = ⟪g i, A.symm y⟫_ℝ :=
      ContinuousLinearMap.adjoint_inner_left
        (A.symm : X →L[ℝ] X) y (g i)
    rwa [hid] at h1
  · intro h i
    have h1 := h i
    have hid : ⟪g i, A.symm y⟫_ℝ
        = ⟪((A.symm : X →L[ℝ] X)†) (g i), y⟫_ℝ :=
      (ContinuousLinearMap.adjoint_inner_left
        (A.symm : X →L[ℝ] X) y (g i)).symm
    rwa [hid] at h1

/-- mDist в координатах y = A d — евклидово расстояние. -/
theorem mDist_eq (A : X ≃L[ℝ] X) (e d0 : X) :
    mDist A e d0 = dist (A e) (A d0) := by
  unfold mDist
  have h1 : e - d0 = A.symm (A e) - A.symm (A d0) := by
    rw [A.symm_apply_apply, A.symm_apply_apply]
  rw [h1, A.map_sub]
  simp only [A.apply_symm_apply, A.apply_symm_apply]
  simp [dist_eq_norm]

/-- Существование и единственность M-проекции: при
неотрицательных ε и невырожденном A M-проекция
существует и единственна — сведение к евклидову SafeQP
в координатах y = A d. -/
theorem mProject_exists_unique (A : X ≃L[ℝ] X)
    (g : K → X) (eps : K → ℝ) (heps : ∀ i, 0 ≤ eps i) (d0 : X) :
    ∃! d : X, d ∈ Hagi.safeSet g eps ∧
      ∀ e ∈ Hagi.safeSet g eps,
        mDist A d d0 ≤ mDist A e d0 := by
  obtain ⟨y, ⟨hy, hymin⟩, hyuni⟩ :=
    Hagi.safeQP_exists_unique (transportedGrad A g) (A d0) eps heps
  have hdy : mDist A (A.symm y) d0 = dist y (A d0) := by
    rw [mDist_eq A (A.symm y) d0, A.apply_symm_apply]
  refine ⟨A.symm y, ⟨?_, ?_⟩, ?_⟩
  · exact (inner_transport A g eps y).mp hy
  · intro e he
    have hAe : A e ∈ Hagi.safeSet (transportedGrad A g) eps := by
      have := (inner_transport A g eps (A e)).mpr
        (show A.symm (A e) ∈ Hagi.safeSet g eps by
          rwa [A.symm_apply_apply])
      exact this
    have hmin := hymin (A e) hAe
    have hde : mDist A e d0 = dist (A e) (A d0) := mDist_eq A e d0
    rw [hdy, hde]
    exact hmin
  · intro d ⟨hd, hdmin⟩
    have hAd : A d ∈ Hagi.safeSet (transportedGrad A g) eps := by
      have := (inner_transport A g eps (A d)).mpr
        (show A.symm (A d) ∈ Hagi.safeSet g eps by
          rwa [A.symm_apply_apply])
      exact this
    have hAmin : ∀ z ∈ Hagi.safeSet (transportedGrad A g) eps,
        dist (A d) (A d0) ≤ dist z (A d0) := by
      intro z hz
      have hz' : A.symm z ∈ Hagi.safeSet g eps :=
        (inner_transport A g eps z).mp hz
      have hmin := hdmin (A.symm z) hz'
      have hz1 : mDist A (A.symm z) d0 = dist z (A d0) := by
        rw [mDist_eq A (A.symm z) d0, A.apply_symm_apply]
      have hd1 : mDist A d d0 = dist (A d) (A d0) := mDist_eq A d d0
      rw [hd1, hz1] at hmin
      exact hmin
    have heq : A d = y := hyuni (A d) ⟨hAd, hAmin⟩
    calc d = A.symm (A d) := (A.symm_apply_apply d).symm
      _ = A.symm y := by rw [heq]

end Hagi.Step


/-!
# KLSSafeQP — композиция KLS/Poincaré-шума с SafeQP-запасом

Цепочка: KLS/Poincaré ограничивает дисперсию проекции
минибатча `V = C·L²·‖a‖²/B`; Chebyshev даёт событие
q-вероятности ≥ 1 − V/t². Теорема `klsSafeQP_certified`:
при истинном запасе `ε + |gd|·t` и той же оценке V
зашумлённая проверка сертифицирует ε на событии
q-массы ≥ 1 − V/t².
-/

namespace Hagi.Step

open Finset

/-- При статистических посылках KLS (Poincaré,
чувствительность, некоррелированность батча), точной
девиации `estInner − trueInner` (hdev), `0 < t` и запасе
`ε + |gd|·t ≤ gd·trueInner x` для всех x —
множество `{x | ε ≤ gd·estInner x}` имеет q-массу
≥ 1 − (C·L²·‖a‖²/B)/t². -/
theorem klsSafeQP_certified {n : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (q : Ω → ℝ) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1)
    (C L : ℝ) (hC : 0 ≤ C)
    (sens : (Fin n → ℝ) → Ω → ℝ)
    (hpoincare : ∀ (g : Ω → Fin n → ℝ) (a : Fin n → ℝ),
      Probability.gradVar q g a ≤ C * Probability.expQ q (fun x => (sens a x) ^ 2))
    (hop : ∀ (a : Fin n → ℝ) (x : Ω), (sens a x) ^ 2 ≤ L ^ 2 * Probability.sqN a)
    {B : ℕ} (hB : 0 < B) (g : Fin B → Ω → Fin n → ℝ) (a : Fin n → ℝ)
    (huncorr : ∀ i j, i ≠ j →
      Probability.expQ q (fun x => (Probability.proj a (g i x)
          - Probability.expQ q (fun y => Probability.proj a (g i y)))
        * (Probability.proj a (g j x)
          - Probability.expQ q (fun y => Probability.proj a (g j y)))) = 0)
    (trueInner : Ω → ℝ) (estInner : Ω → ℝ)
    (hdev : ∀ x, estInner x - trueInner x
      = (∑ i, Probability.proj a (g i x) / B
          - (∑ i, Probability.expQ q (fun y => Probability.proj a (g i y))) / B))
    (gd : ℝ) (eps t : ℝ) (ht : 0 < t)
    (htrue : ∀ x, eps + |gd| * t ≤ gd * trueInner x) :
    (∑ x ∈ Finset.univ.filter (fun x => eps ≤ gd * estInner x), q x)
      ≥ 1 - (C * L ^ 2 * Probability.sqN a / B) / t ^ 2 := by
  -- поле девиации
  set dev : Ω → ℝ := fun x => ∑ i, Probability.proj a (g i x) / B
    - (∑ i, Probability.expQ q (fun y => Probability.proj a (g i y))) / B with hdevdef
  -- цепочка KLS ограничивает его второй момент
  set V := C * L ^ 2 * Probability.sqN a / B with hVdef
  have hnoise : Probability.expQ q (fun x => (dev x) ^ 2) ≤ V :=
    Probability.klsBatchNoise q hq0 hq1 C L hC sens hpoincare hop hB g a huncorr
  -- Чебышёв: плохое множество имеет q-массу не более V / t^2
  have hbad : (∑ x ∈ Finset.univ.filter (fun x => t ≤ |dev x|), q x)
      ≤ V / t ^ 2 :=
    Probability.klsChebyshev q hq0 V t ht dev hnoise
  -- сертифицированное множество содержит дополнение плохого множества
  have hmono : (Finset.univ.filter (fun x => ¬(t ≤ |dev x|)))
      ⊆ Finset.univ.filter (fun x => eps ≤ gd * estInner x) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ x, ?_⟩
    have hlt : |dev x| < t := by
      by_contra hcon
      exact absurd (le_of_not_gt hcon) hx.2
    have hest : estInner x = trueInner x + dev x := by
      have h1 := hdev x
      linarith [h1]
    -- |dev x| <= t (нестрогого неравенства достаточно при строгом запасе)
    have habsdev : |dev x| ≤ t := le_of_lt hlt
    -- |gd| * |dev x| <= |gd| * t
    have hbnd : |gd| * |dev x| ≤ |gd| * t :=
      mul_le_mul_of_nonneg_left habsdev (abs_nonneg gd)
    -- цепочка
    rw [hest]
    have htr := htrue x
    have hkey : |gd| * |dev x| ≤ |gd| * t := hbnd
    have hsplit : gd * dev x ≥ -(|gd| * t) := by
      have hEq : |gd * dev x| = |gd| * |dev x| := abs_mul gd (dev x)
      have h0 := neg_le_abs (gd * dev x)
      linarith [hkey, h0, hEq]
    nlinarith [htr, hsplit, abs_nonneg gd]
  -- два фильтра разбивают массу
  have hpart : (∑ x ∈ Finset.univ.filter (fun x => t ≤ |dev x|), q x)
      + (∑ x ∈ Finset.univ.filter (fun x => ¬(t ≤ |dev x|)), q x)
      = ∑ x, q x := by
    rw [Finset.sum_filter_add_sum_filter_not]
  -- сертифицированная масса мажорирует массу дополнения
  have hdom : (∑ x ∈ Finset.univ.filter (fun x => ¬(t ≤ |dev x|)), q x)
      ≤ (∑ x ∈ Finset.univ.filter (fun x => eps ≤ gd * estInner x), q x) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases h1 : ¬(t ≤ |dev x|)
    · have hmem : x ∈ Finset.univ.filter (fun x => ¬(t ≤ |dev x|)) := by
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ x, h1⟩
      have hgood := hmono hmem
      rw [Finset.mem_filter] at hgood
      rw [ite_eq_left h1, ite_eq_left hgood.2]
    · by_cases h2 : eps ≤ gd * estInner x
      · rw [ite_eq_right h1, ite_eq_left h2]
        exact hq0 x
      · rw [ite_eq_right h1, ite_eq_right h2]
  -- собираем воедино
  calc (∑ x ∈ Finset.univ.filter (fun x => eps ≤ gd * estInner x), q x)
      ≥ (∑ x ∈ Finset.univ.filter (fun x => ¬(t ≤ |dev x|)), q x) := hdom
    _ = 1 - (∑ x ∈ Finset.univ.filter (fun x => t ≤ |dev x|), q x) := by
        rw [hq1] at hpart
        linarith
    _ ≥ 1 - V / t ^ 2 := by
        linarith [hbad]
end Hagi.Step
