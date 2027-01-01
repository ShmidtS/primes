import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-!
# Законы смешивания данных (источник №13)

Источник №13: Ye et al., "Data Mixing Laws: Optimizing Data
Mixtures by Predicting Language Modeling Performance"
(arXiv 2403.16952, ICLR 2025).

Доменная функция потерь следует экспоненциальному закону от
линейной комбинации пропорций доменов смеси:
L(ρ) = K · exp(Σᵢ cᵢ·ρᵢ).

Формализовано ядро:
- mixingLoss (закон);
- exp_segment_le (взвешенная выпуклость exp);
- ВЫПУКЛОСТЬ закона смешивания по пропорциям — оптимизация
  смеси доменов есть выпуклая задача;
- Jensen-граница: смесь смесей не хуже худшего микса
  (потеря конкатенации смесей ≤ взвешенный микс потерь).
-/

namespace Hagi.Data.DataMixing

open Real

/-- Взвешенная выпуклость exp на ℝ. -/
theorem exp_segment_le (a b T : ℝ) (hT1 : 0 ≤ T) (hT2 : T ≤ 1) :
    exp (T * a + (1 - T) * b) ≤ T * exp a + (1 - T) * exp b := by
  have h := convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ b)
    hT1 (show (0:ℝ) ≤ 1 - T by linarith)
    (show T + (1 - T) = 1 by ring)
  simpa [smul_eq_mul] using h

variable {n : Type*} [Fintype n]

/-- Закон смешивания: потеря на смеси ρ — K·exp(Σ cᵢρᵢ)
(экспоненциальная по линейной форме, источник №13). -/
noncomputable def mixingLoss (K : ℝ) (c : n → ℝ) (rho : n → ℝ) : ℝ :=
  K * exp (∑ i, c i * rho i)

/-- ВЫПУКЛОСТЬ ЗАКОНА СМЕШИВАНИЯ (ядро источника №13):
потеря K·exp(Σ cᵢρᵢ) выпукла по пропорциям смеси —
оптимизация смеси доменов есть ВЫПУКЛАЯ задача. -/
theorem mixing_loss_convex (K : ℝ) (hK : 0 ≤ K) (c : n → ℝ) :
    ConvexOn ℝ (Set.univ : Set (n → ℝ))
      (fun rho => mixingLoss K c rho) := by
  constructor
  · exact convex_univ
  · intro x _ y _ a b ha hb hab
    have hlin : ∑ i, c i * ((a • x + b • y) i)
        = a * (∑ i, c i * x i) + b * (∑ i, c i * y i) := by
      rw [Finset.sum_congr rfl fun i _ => show c i * ((a • x + b • y) i)
        = a * (c i * x i) + b * (c i * y i) from by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    show mixingLoss K c (a • x + b • y)
      ≤ a • mixingLoss K c x + b • mixingLoss K c y
    rw [mixingLoss, mixingLoss, mixingLoss, hlin]
    have hseg := exp_segment_le (∑ i, c i * x i) (∑ i, c i * y i) a
      ha (show a ≤ 1 by linarith [ha, hb, hab])
    simp only [smul_eq_mul]
    have hb' : (1:ℝ) - a = b := by linarith
    rw [hb'] at hseg
    nlinarith [hseg, mul_nonneg hK (le_of_lt (exp_pos (∑ i, c i * x i))),
      mul_nonneg hK (le_of_lt (exp_pos (∑ i, c i * y i)))]


/-- Квадратичная форма интерференции: `Q_I(x) = Σ_i Σ_j I_ij x_i x_j`. -/
noncomputable def quadI (I : n → n → ℝ) (x : n → ℝ) : ℝ :=
  ∑ i, ∑ j, I i j * x i * x j

/-- Линейная комбинация `a•x + b•y`: разложение квадратичной формы. -/
lemma quadI_lincomb (I : n → n → ℝ) (hI : ∀ i j, I i j = I j i) (x y : n → ℝ) (a b : ℝ) :
    quadI I (a • x + b • y)
      = a ^ 2 * quadI I x + 2 * a * b * (∑ i, ∑ j, I i j * x i * y j)
        + b ^ 2 * quadI I y := by
  unfold quadI
  have hsym : (∑ i, ∑ j, I i j * y i * x j) = ∑ i, ∑ j, I i j * x i * y j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
      rw [hI i j]; ring))
  have hterm : ∀ i j, I i j * (a • x + b • y) i * (a • x + b • y) j
      = a ^ 2 * (I i j * x i * x j) + a * b * (I i j * x i * y j)
        + a * b * (I i j * y i * x j) + b ^ 2 * (I i j * y i * y j) := by
    intro i j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsym]
  ring

/-- **Выпуклость квадратичной формы** при симметрии и PSD (`Q ≥ 0` всюду). -/
lemma quadI_convexOn (I : n → n → ℝ) (hI : ∀ i j, I i j = I j i)
    (hpsd : ∀ x, 0 ≤ quadI I x) :
    ConvexOn ℝ (Set.univ : Set (n → ℝ)) (fun x => quadI I x) := by
  rw [convexOn_iff_forall_pos]
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  -- Q(a x + b y) = a Qx + b Qy − ab Q(x−y)
  have hlin := quadI_lincomb I hI x y a b
  have hlin' := quadI_lincomb I hI x y a b
  -- want: Q (a•x + b•y) ≤ a•Qx + b•Qy  (i.e. ≤ a Qx + b Qy for ℝ)
  rw [hlin]
  have hdiff := quadI_lincomb I hI x y a (-b)
  -- Q(x−y) = Q x + Q y − 2B
  have hxy : quadI I (x + (-1 : ℝ) • y) = quadI I x - 2 * (∑ i, ∑ j, I i j * x i * y j)
      + quadI I y := by
    have h := quadI_lincomb I hI x y 1 (-1)
    rw [one_smul] at h
    ring_nf at h
    linarith [h]
  have hQ : 0 ≤ quadI I (x + (-1 : ℝ) • y) := hpsd _
  have hB : 2 * (∑ i, ∑ j, I i j * x i * y j) ≤ quadI I x + quadI I y := by
    rw [hxy] at hQ; linarith
  have hQx : 0 ≤ quadI I x := hpsd x
  have hQy : 0 ≤ quadI I y := hpsd y
  -- a² ≤ a, b² ≤ b
  have ha1 : a < 1 := by linarith
  have hb1 : b < 1 := by linarith
  have ha2 : a ^ 2 ≤ a := by nlinarith [ha, ha1]
  have hb2 : b ^ 2 ≤ b := by nlinarith [hb, hb1]
  have hab' : 0 < a * b := mul_pos ha hb
  -- conclusion
  have hle : 2 * a * b * (∑ i, ∑ j, I i j * x i * y j)
      ≤ a * b * (quadI I x + quadI I y) := by
    have := mul_le_mul_of_nonneg_left hB (le_of_lt hab')
    linarith
  have : a ^ 2 * quadI I x ≤ a * quadI I x := by nlinarith
  have h2 : b ^ 2 * quadI I y ≤ b * quadI I y := by nlinarith
  simp only [smul_eq_mul]
  have h3 : a ^ 2 * quadI I x + a * b * quadI I x = a * quadI I x := by
    have : a ^ 2 + a * b = a := by nlinarith [hab]
    calc a ^ 2 * quadI I x + a * b * quadI I x = (a ^ 2 + a * b) * quadI I x := by ring
      _ = a * quadI I x := by rw [this]
  have h4 : b ^ 2 * quadI I y + a * b * quadI I y = b * quadI I y := by
    have : b ^ 2 + a * b = b := by nlinarith [hab]
    calc b ^ 2 * quadI I y + a * b * quadI I y = (b ^ 2 + a * b) * quadI I y := by ring
      _ = b * quadI I y := by rw [this]
  have hexp : a * b * (quadI I x + quadI I y) = a * b * quadI I x + a * b * quadI I y := by ring
  linarith [hle, hexp, h3, h4]


/-- **Закон смешивания с интерференцией (P1.4)**: `L(ρ) = K·exp(Σ c_iρ_i + Q_I(ρ))`,
    `Q_I(ρ) = Σ_i Σ_j I_ij ρ_i ρ_j` — билинейная интерференция доменов в экспоненте. -/
noncomputable def mixingLossI (K : ℝ) (c : n → ℝ) (I : n → n → ℝ) (rho : n → ℝ) : ℝ :=
  K * Real.exp (∑ i, c i * rho i + quadI I rho)

/-- **Выпуклость закона с интерференцией**: при симметрии `I`, PSD (`Q_I ≥ 0`)
    и `K ≥ 0` оптимизация смеси остаётся ВЫПУКЛОЙ задачей. -/
theorem mixingLossI_convex (K : ℝ) (hK : 0 ≤ K) (c : n → ℝ) (I : n → n → ℝ)
    (hI : ∀ i j, I i j = I j i) (hpsd : ∀ x, 0 ≤ quadI I x) :
    ConvexOn ℝ (Set.univ : Set (n → ℝ)) (fun rho => mixingLossI K c I rho) := by
  have hq : ConvexOn ℝ (Set.univ : Set (n → ℝ))
      (fun rho => ∑ i, c i * rho i + quadI I rho) := by
    have hlin : ConvexOn ℝ (Set.univ : Set (n → ℝ)) (fun rho => ∑ i, c i * rho i) := by
      refine ⟨convex_univ, ?_⟩
      intro x _ y _ a b ha hb hab
      simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply]
      have h1 : ∀ i, c i * (a * x i + b * y i)
          = a * (c i * x i) + b * (c i * y i) := fun i => by ring
      simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      exact le_refl _
    exact hlin.add (quadI_convexOn I hI hpsd)
  rw [convexOn_iff_forall_pos]
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hxq : x ∈ (Set.univ : Set (n → ℝ)) := Set.mem_univ x
  have hyq : y ∈ (Set.univ : Set (n → ℝ)) := Set.mem_univ y
  -- q(a•x+b•y) ≤ a q x + b q y
  have hqle := (convexOn_iff_forall_pos.1 hq).2 hxq hyq ha hb hab
  have hqx : 0 < Real.exp (∑ i, c i * x i + quadI I x) := Real.exp_pos _
  have eq1 : mixingLossI K c I (a • x + b • y)
      = K * Real.exp (∑ i, c i * (a • x + b • y) i + quadI I (a • x + b • y)) := rfl
  have hexp_le : Real.exp (∑ i, c i * (a • x + b • y) i + quadI I (a • x + b • y))
      ≤ Real.exp (a * (∑ i, c i * x i + quadI I x) + b * (∑ i, c i * y i + quadI I y)) := by
    apply Real.exp_le_exp.2
    have := hqle
    simpa [smul_eq_mul] using this
  have hconv := convexOn_exp.2
    (Set.mem_univ (∑ i, c i * x i + quadI I x))
    (Set.mem_univ (∑ i, c i * y i + quadI I y))
    (le_of_lt ha) (le_of_lt hb) hab
  have hconv' : Real.exp (a * (∑ i, c i * x i + quadI I x)
      + b * (∑ i, c i * y i + quadI I y))
      ≤ a * Real.exp (∑ i, c i * x i + quadI I x)
        + b * Real.exp (∑ i, c i * y i + quadI I y) := by
    simpa [smul_eq_mul] using hconv
  calc mixingLossI K c I (a • x + b • y)
      = K * Real.exp (∑ i, c i * (a • x + b • y) i + quadI I (a • x + b • y)) := rfl
    _ ≤ K * Real.exp (a * (∑ i, c i * x i + quadI I x)
          + b * (∑ i, c i * y i + quadI I y)) := mul_le_mul_of_nonneg_left hexp_le hK
    _ ≤ K * (a * Real.exp (∑ i, c i * x i + quadI I x)
          + b * Real.exp (∑ i, c i * y i + quadI I y)) := mul_le_mul_of_nonneg_left hconv' hK
    _ = a * mixingLossI K c I x + b * mixingLossI K c I y := by
        simp only [mixingLossI]; ring


/-- **Вырождение к закону смешивания**: при нулевой интерференции `I = 0` закон
    `mixingLossI` совпадает с `mixingLoss` (ядро источника №13). -/
theorem mixingLossI_zero_interf (K : ℝ) (c : n → ℝ) (rho : n → ℝ) (I0 : n → n → ℝ)
    (hI0 : ∀ i j, I0 i j = 0) :
    mixingLossI K c I0 rho = mixingLoss K c rho := by
  unfold mixingLossI mixingLoss quadI
  simp [hI0]

/-- **Теневая цена с интерференцией (производная по направлению)**: вдоль
    `ρ + t·u` производная при `t = 0` равна `K·exp(Σcρ + Qρ)·(Σ_i c_i u_i
    + 2·Σ_ij I_ij ρ_i u_j)` — интерференция входит в маргинальную цену
    слагаемым `2·I·ρ`. -/
theorem mixingLossI_line_deriv (K : ℝ) (c : n → ℝ) (I : n → n → ℝ)
    (hI : ∀ i j, I i j = I j i) (rho u : n → ℝ) :
    HasDerivAt (fun t : ℝ => mixingLossI K c I (rho + t • u))
      (K * Real.exp (∑ i, c i * rho i + quadI I rho)
        * (∑ i, c i * u i + 2 * ∑ i, ∑ j, I i j * rho i * u j)) 0 := by
  set E0 : ℝ := ∑ i, c i * rho i + quadI I rho with hE0
  set L : ℝ := ∑ i, c i * u i + 2 * ∑ i, ∑ j, I i j * rho i * u j with hL
  set Qu : ℝ := quadI I u with hQu
  have hfun : (fun t : ℝ => mixingLossI K c I (rho + t • u))
      = fun t : ℝ => K * Real.exp (E0 + t * L + t ^ 2 * Qu) := by
    funext t
    unfold mixingLossI
    congr 2
    -- Σ c(rho + t u) + Q(rho + t u) = E0 + t L + t² Qu
    have hlin := quadI_lincomb I hI rho u 1 t
    have hsum : (∑ i, c i * (rho + t • u) i)
        = (∑ i, c i * rho i) + t * (∑ i, c i * u i) := by
      have : ∀ i, c i * (rho + t • u) i = c i * rho i + t * (c i * u i) := by
        intro i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hlin' : quadI I (rho + t • u) = quadI I rho
        + t * (2 * ∑ i, ∑ j, I i j * rho i * u j) + t ^ 2 * quadI I u := by
      have h1 : (1 : ℝ) • rho + t • u = rho + t • u := by rw [one_smul]
      rw [← h1, hlin]
      simp only [one_pow, one_mul, mul_one]
      ring
    rw [hsum, hlin']
    simp only [hE0, hL, hQu]
    ring
  rw [hfun]
  have hd : HasDerivAt (fun t : ℝ => E0 + t * L + t ^ 2 * Qu) L 0 := by
    have h0 : HasDerivAt (fun _ : ℝ => E0) 0 0 := hasDerivAt_const 0 E0
    have h1 : HasDerivAt (fun t : ℝ => t * L) L 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const L
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * Qu) 0 0 := by
      have hbase : HasDerivAt (fun t : ℝ => t ^ 2) (2 * (0:ℝ) ^ 1) 0 := by
        simpa using hasDerivAt_pow 2 (0 : ℝ)
      have := hbase.mul_const Qu
      simpa using this
    have hadd := (h0.add h1).add h2
    have hfun2 : (((fun x : ℝ => E0) + fun t : ℝ => t * L) + fun t : ℝ => t ^ 2 * Qu)
        = fun t : ℝ => E0 + t * L + t ^ 2 * Qu := by
      funext t; simp [Pi.add_apply]
    rw [hfun2] at hadd
    have hval : (0 : ℝ) + L + 0 = L := by ring
    rw [hval] at hadd
    exact hadd
  have hexp := hd.exp
  have hmul := hexp.const_mul K
  simpa [mul_assoc] using hmul


end Hagi.Data.DataMixing

namespace Hagi.Data
open Finset

/-- ТОЧНОСТЬ суммирования по кускам: при T = n * w сумма
по T позициям равна сумме по n кускам ширины w. -/
theorem chunked_sum_exact (n w : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (n * w), f i
      = ∑ c ∈ Finset.range n, ∑ j ∈ Finset.range w,
          f (c * w + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hsplit : Finset.range ((n + 1) * w)
          = Finset.range (n * w)
            ∪ Finset.Ico (n * w) ((n + 1) * w) := by
        ext i
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico,
          Nat.add_mul]
        omega
      have hdisj : Disjoint (Finset.range (n * w))
          (Finset.Ico (n * w) ((n + 1) * w)) := by
        rw [Finset.disjoint_iff_ne]
        intro a ha b hb
        simp only [Finset.mem_range] at ha
        simp only [Finset.mem_Ico] at hb
        omega
      have hico : ∑ i ∈ Finset.Ico (n * w) ((n + 1) * w), f i
          = ∑ j ∈ Finset.range w, f (n * w + j) := by
        rw [Finset.sum_Ico_eq_sum_range f, Nat.add_mul,
          show n * w + 1 * w - n * w = w from by omega]
      rw [hsplit, Finset.sum_union hdisj, hico, ih,
        Finset.sum_range_succ]

/-- CE = H(априорного) + KL-поправка: кросс-энтропия q относительно
разложения без равномерного распределения. Для распределения p
(априорного) и q (модели): CE q p = entropy p + KL p q на
конечном типе. -/
theorem ce_prior_decomposition {V : Type} [Fintype V]
    (p q : V → ℝ) (hp : ∀ v, 0 < p v) (_hpsum : ∑ v, p v = 1)
    (hq : ∀ v, 0 < q v) (_hqsum : ∑ v, q v = 1) :
    ∑ v, p v * Real.log (q v)
      = ∑ v, p v * Real.log (p v)
        + ∑ v, p v * Real.log (q v / p v) := by
  have hterm : ∀ v, p v * Real.log (q v / p v)
      = p v * Real.log (q v) - p v * Real.log (p v) := by
    intro v
    rw [Real.log_div (ne_of_gt (hq v)) (ne_of_gt (hp v))]
    ring
  rw [Finset.sum_congr rfl (fun v _ => hterm v),
    Finset.sum_sub_distrib]
  ring

end Hagi.Data
