/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Tactic
import Hagi.Probability.ZeroFailureCert

/-!
# ZeroFailureCertClip — клип логитов, KL через log-ratio, fiber-оценки (P2-390)

Вторая половина распила `ZeroFailureCert` (был 1869 строк): клип логитов
(`clip_deriv_zero_*`, `clip_freezes_tail`), `kl_le_of_log_ratio`,
`entry_sq_le_frobSq`, `kl_le_of_logit_frob`, `fiber_le`, `kl_push_le_nonneg`,
`marg1/marg2/pushSnd`, а также секции `StreamSplit` и `TrunkCacheSplit`.
-/

open Finset Real Topology

namespace Hagi.Probability

section LowerBound

open Hagi.Prelude

/-! ### Клип логитов замораживает хвост (теория к HAGI_v2 4657eab) -/

/-- Клип `min (max y (−c)) c` справа от `c` — константа, производная `0`. -/
theorem clip_deriv_zero_right (c x : ℝ) (_hc : 0 ≤ c) (hx : c < x) :
    HasDerivAt (fun y => min (max y (-c)) c) 0 x := by
  have h1 : ∀ᶠ y in 𝓝 x, min (max y (-c)) c = (c:ℝ) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact min_eq_right (le_trans (le_of_lt hy) (le_max_left y (-c)))
  exact (hasDerivAt_const x c).congr_of_eventuallyEq (by filter_upwards [h1] with y hy; exact hy)

/-- Клип `min (max y (−c)) c` слева от `−c` — константа, производная `0`. -/
theorem clip_deriv_zero_left (c x : ℝ) (hc : 0 ≤ c) (hx : x < -c) :
    HasDerivAt (fun y => min (max y (-c)) c) 0 x := by
  have h1 : ∀ᶠ y in 𝓝 x, min (max y (-c)) c = (-c:ℝ) := by
    filter_upwards [gt_mem_nhds hx] with y hy
    rw [max_eq_right (le_of_lt hy), min_eq_left (by linarith : (-c:ℝ) ≤ c)]
  exact (hasDerivAt_const x (-c)).congr_of_eventuallyEq (by filter_upwards [h1] with y hy; exact hy)

/-- **Клип замораживает хвост**: если шаг обучения пропускает логит через клип
(производная клипа `0` вне `[−c, c]`), то на позициях с `|logit| > c` эффективный
спуск `δ` по логиту равен `0`; по `steps_lower_bound` (`T ≥ G/δ`) любое `G > 0`
на таких позициях требует `T = ∞` — они не исправляются обучением. Отсюда: клип
только на инференсе. -/
theorem clip_freezes_tail (c x g : ℝ) (hc : 0 ≤ c) (hx : c < |x|) :
    HasDerivAt (fun z => (min (max z (-c)) c) * g) 0 x := by
  have hd : HasDerivAt (fun z => min (max z (-c)) c) 0 x := by
    by_cases hxc : x < -c
    · exact clip_deriv_zero_left c x hc hxc
    · have : c < x := by
        have h1 : -c ≤ x := le_of_not_gt hxc
        by_contra hcon
        have h2 : x ≤ c := le_of_not_gt hcon
        have : |x| ≤ c := abs_le.mpr ⟨h1, h2⟩
        linarith
      exact clip_deriv_zero_right c x hc this
  convert hd.mul (hasDerivAt_const x g) using 1 <;> simp


/-! ### Верхняя граница KL через лог-отношение и мост к Eckart–Young -/

/-- **KL ≤ max лог-отношения**: если `∀ v, ln(p v / q v) ≤ ε`, то `KL(p‖q) ≤ ε`
(безусловно, достаточно односторонней границы). -/
theorem kl_le_of_log_ratio {V : Type*} [Fintype V] (p q : V → ℝ)
    (hp : ∀ v, 0 < p v) (hp1 : ∑ v, p v = 1) (_hq : ∀ v, 0 < q v)
    {ε : ℝ} (hε : ∀ v, Real.log (p v / q v) ≤ ε) :
    klDef p q ≤ ε := by
  unfold klDef
  have hterm : ∀ v, p v * Real.log (p v / q v) ≤ p v * ε :=
    fun v => mul_le_mul_of_nonneg_left (hε v) (hp v).le
  calc ∑ v, p v * Real.log (p v / q v) ≤ ∑ v, p v * ε := Finset.sum_le_sum fun v _ => hterm v
    _ = ε := by rw [← Finset.sum_mul, hp1, one_mul]

/-- **Квадрат элемента ≤ квадрата нормы Фробениуса** (для вещественной матрицы). -/
theorem entry_sq_le_frobSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    (A i j) ^ 2 ≤ ∑ i', ∑ j', (A i' j') ^ 2 := by
  have h1 : (A i j) ^ 2 ≤ ∑ j' ∈ (Finset.univ : Finset (Fin n)), (A i j') ^ 2 :=
    Finset.single_le_sum (fun j' _ => sq_nonneg (A i j')) (Finset.mem_univ j)
  have h2 : (∑ j' ∈ (Finset.univ : Finset (Fin n)), (A i j') ^ 2)
      ≤ ∑ i' ∈ (Finset.univ : Finset (Fin m)), ∑ j' ∈ (Finset.univ : Finset (Fin n)), (A i' j') ^ 2 :=
    Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => sq_nonneg (A i' j')) (Finset.mem_univ i)
  exact h1.trans h2

/-- **Мост к Eckart–Young**: если невязка логитов `Δ = log p − log q` построчно имеет
`|Δ v| ≤ δ` (где `δ² ≤ Σ Δ²` — норма Фробениуса), то `KL(p‖q) ≤ δ`. Для PMI-скипа
ранга `r` невязка аппроксимации даёт `δ = ‖ΔPMI‖` — верхняя граница дефицита через
`eckart_young_frobenius` (хвост сингулярных чисел). -/
theorem kl_le_of_logit_frob {V : Type*} [Fintype V] (p q : V → ℝ)
    (hp : ∀ v, 0 < p v) (hp1 : ∑ v, p v = 1) (hq : ∀ v, 0 < q v)
    (Δ : V → ℝ) (hΔ : ∀ v, Real.log (p v / q v) ≤ |Δ v|)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ v, (Δ v) ^ 2 ≤ δ ^ 2) :
    klDef p q ≤ δ := by
  apply kl_le_of_log_ratio p q hp hp1 hq
  intro v
  have h1 : (|Δ v|) ^ 2 ≤ |δ| ^ 2 := by simpa [sq_abs, abs_of_nonneg hδ0] using hδ v
  have h2 : |Δ v| ≤ δ := by
    have := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg δ) |>.mp h1)
    rwa [abs_of_nonneg hδ0] at this
  exact (hΔ v).trans h2


/-! ### DPI для неотрицательных распределений (закрывает парковку indep_gap_push_le (parked)) -/

/-- Волокно: неравенство лог-суммы на носителе `ρ` внутри одного волокна `T⁻¹(w)`. -/
theorem fiber_le {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (T : V → W) (ρ γ : V → ℝ) (hρ : ∀ v, 0 ≤ ρ v) (hγ : ∀ v, 0 ≤ γ v)
    (hsupp : ∀ v, 0 < ρ v → 0 < γ v) (w : W) :
    (∑ v ∈ Finset.filter (fun v => T v = w) Finset.univ, ρ v)
      * Real.log ((∑ v ∈ Finset.filter (fun v => T v = w) Finset.univ, ρ v)
        / (∑ v ∈ Finset.filter (fun v => T v = w) Finset.univ, γ v))
      ≤ ∑ v ∈ Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)), ρ v * Real.log (ρ v / γ v) := by
  by_cases hne : (Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v))).Nonempty
  · have hposγ : (0 : ℝ) < ∑ v ∈ Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)), γ v :=
      Finset.sum_pos (fun v hv => hsupp v (Finset.mem_filter.mp (Finset.filter_subset _ _ hv)).2) hne
    have hposρ : (0 : ℝ) < ∑ v ∈ Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)), ρ v :=
      Finset.sum_pos (fun v hv => (Finset.mem_filter.mp (Finset.filter_subset _ _ hv)).2) hne
    have hls := log_sum_ineq_on (Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v))) hne ρ γ
      (fun v hv => (Finset.mem_filter.mp (Finset.filter_subset _ _ hv)).2) (fun v hv => hsupp v (Finset.mem_filter.mp (Finset.filter_subset _ _ hv)).2)
    have hsub : Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)) ⊆ Finset.filter (fun v => T v = w) Finset.univ :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    have hγle : (∑ v ∈ Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)), γ v)
        ≤ ∑ v ∈ Finset.filter (fun v => T v = w) Finset.univ, γ v := by
      rw [← Finset.sum_sdiff hsub]
      have := Finset.sum_nonneg (s := Finset.filter (fun v => T v = w) Finset.univ \ Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v))) (fun v _ => hγ v)
      linarith
    have hB' : (0 : ℝ) < ∑ v ∈ Finset.filter (fun v => T v = w) Finset.univ, γ v := lt_of_lt_of_le hposγ hγle
    -- слева суммы ρ по волокнам по univ = по s (ρ = 0 вне s)
    have hLρ : (∑ v ∈ Finset.filter (fun v => T v = w) Finset.univ, ρ v)
        = ∑ v ∈ Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)), ρ v := by
      rw [← Finset.sum_sdiff hsub]
      have h0 : ∀ v ∈ Finset.filter (fun v => T v = w) Finset.univ \ Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)), ρ v = 0 := by
        intro v hv
        have h1 := (Finset.mem_sdiff.mp hv).1
        have h2 := (Finset.mem_sdiff.mp hv).2
        have h3 : ¬ (0 < ρ v) := fun hpos =>
          h2 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, hpos⟩, (Finset.mem_filter.mp h1).2⟩)
        rw [le_antisymm (not_lt.mp h3) (hρ v)]
      rw [Finset.sum_eq_zero h0, zero_add]
    rw [hLρ]
    have hlog : Real.log ((∑ v ∈ Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)), ρ v)
          / (∑ v ∈ Finset.filter (fun v => T v = w) Finset.univ, γ v))
        ≤ Real.log ((∑ v ∈ Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)), ρ v)
          / (∑ v ∈ Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)), γ v)) :=
      Real.log_le_log (div_pos hposρ hB') (by
        rw [div_le_div_iff₀ hB' hposγ]
        exact mul_le_mul_of_nonneg_left hγle hposρ.le)
    calc (∑ v ∈ Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)), ρ v)
          * Real.log ((∑ v ∈ Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)), ρ v)
            / (∑ v ∈ Finset.filter (fun v => T v = w) Finset.univ, γ v))
        ≤ (∑ v ∈ Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)), ρ v)
          * Real.log ((∑ v ∈ Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)), ρ v)
            / (∑ v ∈ Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)), γ v)) :=
          mul_le_mul_of_nonneg_left hlog hposρ.le
      _ ≤ _ := hls
  · have he : Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hne
    rw [he, Finset.sum_empty]
    have hzero : (∑ v ∈ Finset.filter (fun v => T v = w) Finset.univ, ρ v) = 0 := by
      have hsub : Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)) ⊆ Finset.filter (fun v => T v = w) Finset.univ :=
        Finset.filter_subset_filter _ (Finset.filter_subset _ _)
      rw [← Finset.sum_subset hsub (fun v hv hv' => by
        have h3 : ¬ (0 < ρ v) := fun hpos =>
          hv' (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, hpos⟩, (Finset.mem_filter.mp hv).2⟩)
        rw [le_antisymm (not_lt.mp h3) (hρ v)]), he, Finset.sum_empty]

    rw [hzero]
    simp



/-- **DPI без строгой положительности**: для `0 ≤ ρ, γ` с равными суммами и
`support ρ ⊆ support γ` pushforward вдоль `T` не увеличивает KL (равенство сумм не требуется). Строго
положительный случай — `kl_data_processing`; здесь нули `ρ` дают вклад `0` с обеих
сторон, а `γ = 0` вне носителя `ρ` не входит в отношение. Это снимает препятствие (1)
парковки indep_gap_push_le (parked) (строгая положительность `JointPMF` мешала pushFst). -/
theorem kl_push_le_nonneg {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [Nonempty V]
    (T : V → W) (ρ γ : V → ℝ)
    (hρ : ∀ v, 0 ≤ ρ v) (hγ : ∀ v, 0 ≤ γ v)
    (hsupp : ∀ v, 0 < ρ v → 0 < γ v) :
    (∑ w : W, (∑ v ∈ Finset.filter (fun v => T v = w) Finset.univ, ρ v)
        * Real.log ((∑ v ∈ Finset.filter (fun v => T v = w) Finset.univ, ρ v)
          / (∑ v ∈ Finset.filter (fun v => T v = w) Finset.univ, γ v)))
    ≤ ∑ v : V, ρ v * Real.log (ρ v / γ v) := by
  have hR : (∑ v : V, ρ v * Real.log (ρ v / γ v))
      = ∑ w : W, ∑ v ∈ Finset.filter (fun v => T v = w) (Finset.univ.filter (fun v => 0 < ρ v)), ρ v * Real.log (ρ v / γ v) := by
    rw [(Finset.sum_fiberwise Finset.univ T (fun v => ρ v * Real.log (ρ v / γ v))).symm]
    apply Finset.sum_congr rfl
    intro w _
    rw [← Finset.sum_subset (Finset.filter_subset_filter _ (Finset.filter_subset _ _)) (by
      intro v hv hv'
      have h3 : ¬ (0 < ρ v) := fun hpos =>
        hv' (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, hpos⟩, (Finset.mem_filter.mp hv).2⟩)
      rw [le_antisymm (not_lt.mp h3) (hρ v), zero_mul])]
  rw [hR]
  exact Finset.sum_le_sum (fun w _ => fiber_le T ρ γ hρ hγ hsupp w)


/-! ### Зазор независимого предиктора и DPI для него (закрывает парковку indep_gap_push_le) -/

variable {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W] [Nonempty X] [Nonempty Y]
  [DecidableEq X] [DecidableEq Y] [DecidableEq W]

noncomputable def marg1 (p : X × Y → ℝ) : X → ℝ := fun x => ∑ y, p (x, y)
noncomputable def marg2 (p : X × Y → ℝ) : Y → ℝ := fun y => ∑ x, p (x, y)
noncomputable def pushSnd (T : Y → W) (p : X × Y → ℝ) : X × W → ℝ :=
  fun z => ∑ y ∈ Finset.filter (fun y => T y = z.2) Finset.univ, p (z.1, y)

theorem marg1_pushSnd (T : Y → W) (p : X × Y → ℝ) : marg1 (pushSnd T p) = marg1 p := by
  funext x
  have h : (∑ y, p (x, y)) = ∑ w : W, ∑ y ∈ Finset.filter (fun y => T y = w) Finset.univ, p (x, y) :=
    (Finset.sum_fiberwise Finset.univ T (fun y => p (x, y))).symm
  unfold marg1 pushSnd
  simp only []
  exact h.symm

theorem marg2_pushSnd (T : Y → W) (p : X × Y → ℝ) : marg2 (pushSnd T p) = fun w => ∑ y ∈ Finset.filter (fun y => T y = w) Finset.univ, marg2 p y := by
  funext w
  unfold marg2 pushSnd
  simp only []
  rw [Finset.sum_comm]

theorem fiber_pushSnd (T : Y → W) (p : X × Y → ℝ) (x : X) (w : W) :
    (∑ z ∈ Finset.filter (fun z : X × Y => (z.1, T z.2) = (x, w)) Finset.univ, p z)
      = pushSnd T p (x, w) := by
  have hfib : Finset.filter (fun z : X × Y => (z.1, T z.2) = (x, w)) Finset.univ
      = (Finset.univ.filter (fun z : X × Y => z.1 = x)).filter (fun z => T z.2 = w) := by
    ext z
    simp [Prod.mk.injEq]
  rw [hfib]
  unfold pushSnd
  simp only []
  rw [Finset.sum_nbij (fun z : X × Y => z.2)]
  · intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
  · intro z1 hz1 z2 hz2 h
    have h1' := Finset.mem_filter.mp (Finset.mem_coe.mp hz1)
    have h2' := Finset.mem_filter.mp (Finset.mem_coe.mp hz2)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'
    have e1 := h1'.1
    have e2 := h2'.1
    exact Prod.ext (e1.trans e2.symm) h
  · intro y hy
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ((Finset.mem_filter.mp hy).2)⟩, rfl⟩
  · intro z hz
    have h' := Finset.mem_filter.mp hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h'
    have e1 : z.1 = x := h'.1
    exact congrArg p (Prod.ext e1 rfl)

noncomputable def mutualGap (p : X × Y → ℝ) : ℝ :=
  klDef p (fun z => marg1 p z.1 * marg2 p z.2)

theorem indepProd_pushSnd (T : Y → W) (p : X × Y → ℝ) :
    (fun z : X × W => marg1 (pushSnd T p) z.1 * marg2 (pushSnd T p) z.2)
      = fun z : X × W => ∑ y ∈ Finset.filter (fun y => T y = z.2) Finset.univ, marg1 p z.1 * marg2 p y := by
  funext z
  rw [marg1_pushSnd, marg2_pushSnd]
  simp only []
  rw [← Finset.mul_sum]

theorem mutual_gap_pushSnd_le (T : Y → W) (p : X × Y → ℝ)
    (hp : ∀ z, 0 ≤ p z) :
    mutualGap (pushSnd T p) ≤ mutualGap p := by
  unfold mutualGap
  rw [indepProd_pushSnd]
  have hγ : ∀ z : X × Y, 0 ≤ marg1 p z.1 * marg2 p z.2 :=
    fun z => mul_nonneg (Finset.sum_nonneg fun y _ => hp _) (Finset.sum_nonneg fun x _ => hp _)
  have hsupp : ∀ z : X × Y, 0 < p z → 0 < marg1 p z.1 * marg2 p z.2 := by
    intro z hz
    have h1 : p (z.1, z.2) ≤ ∑ y, p (z.1, y) := Finset.single_le_sum (fun y _ => hp (z.1, y)) (Finset.mem_univ z.2)
    have h2 : p (z.1, z.2) ≤ ∑ x, p (x, z.2) := Finset.single_le_sum (fun x _ => hp (x, z.2)) (Finset.mem_univ z.1)
    exact mul_pos (lt_of_lt_of_le hz h1) (lt_of_lt_of_le hz h2)
  have key := Hagi.Probability.kl_push_le_nonneg (V := X × Y) (W := X × W) (fun z => (z.1, T z.2)) p
    (fun z => marg1 p z.1 * marg2 p z.2) hp hγ hsupp
  have hR : ∀ z : X × W, (∑ v ∈ Finset.filter (fun v : X × Y => (v.1, T v.2) = z) Finset.univ, marg1 p v.1 * marg2 p v.2)
      = ∑ y ∈ Finset.filter (fun y => T y = z.2) Finset.univ, marg1 p z.1 * marg2 p y := by
    intro z
    rw [Finset.sum_nbij (fun v : X × Y => v.2)]
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Prod.ext_iff.mp (Finset.mem_filter.mp hv).2).2⟩
    · intro v1 hv1 v2 hv2 h
      have h1' := (Prod.ext_iff.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hv1)).2).1
      have h2' := (Prod.ext_iff.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hv2)).2).1
      exact Prod.ext (h1'.trans h2'.symm) h
    · intro y hy
      exact ⟨(z.1, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext_iff.mpr ⟨rfl, (Finset.mem_filter.mp hy).2⟩⟩, rfl⟩
    · intro v hv
      have h' := (Prod.ext_iff.mp (Finset.mem_filter.mp hv).2)
      exact congrArg (fun w => marg1 p w.1 * marg2 p v.2) (Prod.ext h'.1 h'.2)
  simp only [fiber_pushSnd, hR] at key
  exact key

/-- **Хвост нормы монотонен по рангу**: `tail r = sqrt(Σ_{r ≤ i ≤ R} σ i²)` не возрастает
по `r` — верхняя граница дефицита SVD_r по `kl_le_of_logit_frob`. -/
theorem tail_sqrt_mono (σ : ℕ → ℝ) (R r r' : ℕ) (h : r ≤ r') (_hR : r' ≤ R) :
    Real.sqrt (∑ i ∈ Finset.Icc r' R, (σ i) ^ 2) ≤ Real.sqrt (∑ i ∈ Finset.Icc r R, (σ i) ^ 2) := by
  apply Real.sqrt_le_sqrt
  have hsub : Finset.Icc r' R ⊆ Finset.Icc r R := Finset.Icc_subset_Icc h (le_refl _)
  have : (∑ i ∈ Finset.Icc r' R, (σ i) ^ 2) ≤ (∑ i ∈ Finset.Icc r R, (σ i) ^ 2) := by
    rw [← Finset.sum_sdiff hsub]
    have := Finset.sum_nonneg (s := Finset.Icc r R \ Finset.Icc r' R) (fun i _ => sq_nonneg (σ i))
    linarith
  exact this

/-- **Выбор ранга — DERIVED, не FREE**: если `tail rmax ≤ ε`, существует минимальный
`r ≤ rmax` с `tail r ≤ ε` (и для всех `r' < r` — `tail r' > ε`). Ранг скипа — функция
`ε_target` и спектра PMI (pmi_sigma_tail в HAGI_v2), а не константа 8. -/
theorem rank_select_exists (σ : ℕ → ℝ) (ε : ℝ) (R rmax : ℕ)
    (hmax : Real.sqrt (∑ i ∈ Finset.Icc rmax R, (σ i) ^ 2) ≤ ε) :
    ∃ r ≤ rmax, Real.sqrt (∑ i ∈ Finset.Icc r R, (σ i) ^ 2) ≤ ε ∧
      ∀ r' < r, ε < Real.sqrt (∑ i ∈ Finset.Icc r' R, (σ i) ^ 2) := by
  classical
  set S : Finset ℕ := (Finset.Icc 0 rmax).filter (fun r => Real.sqrt (∑ i ∈ Finset.Icc r R, (σ i) ^ 2) ≤ ε) with hS
  have hne : S.Nonempty := by
    refine ⟨rmax, ?_⟩
    rw [hS]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_refl _⟩, hmax⟩
  set r := S.min' hne with hr
  have hrS : r ∈ S := S.min'_mem hne
  have hrle : Real.sqrt (∑ i ∈ Finset.Icc r R, (σ i) ^ 2) ≤ ε := (Finset.mem_filter.mp hrS).2
  have hrmax : r ≤ rmax := (Finset.mem_Icc.mp (Finset.mem_filter.mp hrS).1).2
  refine ⟨r, hrmax, hrle, fun r' hr' => ?_⟩
  by_contra hcon
  push Not at hcon
  have hr'S : r' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_trans (le_of_lt hr') hrmax⟩, hcon⟩
  have := S.min'_le r' hr'S
  linarith


/-- **Обратная оценка**: для матрицы `A` найдётся элемент с `A i j² ≥ ‖A‖_F²/(m·n)`.
(Среднее по строкам, затем по столбцам; `exists_le_of_sum_le` с константой.) Это
нижняя граница max-невязки через норму Фробениса — кирпич для нижней KL-границы
низкоранговых аппроксимантов (Eckart–Young: `‖Δ‖_F ≥ σ_{r+1}`). -/
theorem entry_sq_ge_frob_div {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m) (hn : 0 < n) :
    ∃ i j, (∑ i, ∑ j, (A i j) ^ 2) / (m * n) ≤ (A i j) ^ 2 := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set S : ℝ := ∑ i, ∑ j, (A i j) ^ 2 with hS
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  -- средняя строка: ∃ i, S/m ≤ Σ_j A i j²
  have hrow : m * (S / m) ≤ ∑ i, ∑ j, (A i j) ^ 2 := by
    have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp [hm0]
    exact le_rfl
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) (f := fun _ : Fin m => S / m)
    (g := fun i => ∑ j, (A i j) ^ 2) Finset.univ_nonempty (by
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hrow)
  -- средний элемент строки: ∃ j, (S/m)/n ≤ A i j²
  have hcol : n * ((S / m) / n) ≤ ∑ j, (A i j) ^ 2 := by
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have heq : (n : ℝ) * ((S / m) / n) = S / m := by
      have hn0 : (n : ℝ) ≠ 0 := hnR.ne'
      field_simp
    rw [heq]
    exact hi

  obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) (f := fun _ : Fin n => (S / m) / n)
    (g := fun j => (A i j) ^ 2) Finset.univ_nonempty (by
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hcol)
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  exact ⟨i, j, by convert hj using 1 <;> field_simp [hm0, hn0]⟩


/-- **Точечный источник на плохой ячейке**: если невязка логитов `ln p − ln q` в
ячейке `(x₀, y₀)` не меньше `δ`, то вырожденный источник `δ_{(x₀,y₀)}` имеет
дефицит `KL(δ‖q) = −ln q(y₀|x₀) ≥ δ − ln p(y₀|x₀)` (и `≥ δ`, если `p ≤ 1`).
Это нижняя KL-граница для низкорангового аппроксиманта: `entry_sq_ge_frob_div`
даёт ячейку с `|Δ| ≥ ‖Δ‖_F/√(mn)`, Eckart–Young — `‖Δ‖_F ≥ σ_{r+1}`. -/
theorem kl_point_ge_of_residual {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Nonempty X] [Nonempty Y] (p q : X → Y → ℝ) (hp : ∀ x y, 0 < p x y) (hq : ∀ x y, 0 < q x y)
    (x₀ : X) (y₀ : Y) (δ : ℝ) (hδ : δ ≤ Real.log (p x₀ y₀) - Real.log (q x₀ y₀)) :
    δ - Real.log (p x₀ y₀) ≤ klDef (fun z : X × Y => if z = (x₀, y₀) then 1 else 0)
      (fun z => q z.1 z.2) := by
  have hkl : klDef (fun z : X × Y => if z = (x₀, y₀) then 1 else 0) (fun z => q z.1 z.2)
      = -Real.log (q x₀ y₀) := by
    unfold klDef
    rw [Finset.sum_eq_single (x₀, y₀)
      (fun z _ hz => by simp only [ite_eq_right hz, zero_mul])
      (fun h => absurd (Finset.mem_univ (x₀, y₀)) h)]
    simp only [↓reduceIte, one_mul, one_div, Real.log_inv]
  rw [hkl]
  have hlog : Real.log (p x₀ y₀) - Real.log (q x₀ y₀) = Real.log (p x₀ y₀ / q x₀ y₀) :=
    (Real.log_div (hp x₀ y₀).ne' (hq x₀ y₀).ne').symm
  linarith


/-- Обратная оценка на произвольных конечных типах: для `A : X → Y → ℝ` найдётся
`(x, y)` с `A x y² ≥ (Σ A²)/(card X · card Y)`. -/
theorem entry_sq_ge_frob_div' {X Y : Type*} [Fintype X] [Fintype Y]
    (A : X → Y → ℝ) (hm : 0 < Fintype.card X) (hn : 0 < Fintype.card Y) :
    ∃ x y, (∑ x, ∑ y, (A x y) ^ 2) / (Fintype.card X * Fintype.card Y) ≤ (A x y) ^ 2 := by
  haveI : Nonempty X := Fintype.card_pos_iff.mp hm
  haveI : Nonempty Y := Fintype.card_pos_iff.mp hn
  set S : ℝ := ∑ x, ∑ y, (A x y) ^ 2 with hS
  have hmR : (0 : ℝ) < Fintype.card X := by exact_mod_cast hm
  have hnR : (0 : ℝ) < Fintype.card Y := by exact_mod_cast hn
  obtain ⟨x, _, hx⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) (f := fun _ : X => S / Fintype.card X)
    (g := fun x => ∑ y, (A x y) ^ 2) Finset.univ_nonempty (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (Fintype.card X : ℝ) ≠ 0 := hmR.ne'
    field_simp [this]
    exact le_rfl)
  obtain ⟨y, _, hy⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) (f := fun _ : Y => (S / Fintype.card X) / Fintype.card Y)
    (g := fun y => (A x y) ^ 2) Finset.univ_nonempty (by
    have heq : (Fintype.card Y : ℝ) * ((S / Fintype.card X) / Fintype.card Y) = S / Fintype.card X := by
      have hn0 : (Fintype.card Y : ℝ) ≠ 0 := hnR.ne'
      field_simp
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, heq]
    exact hx)
  have hm0 : (Fintype.card X : ℝ) ≠ 0 := hmR.ne'
  have hn0 : (Fintype.card Y : ℝ) ≠ 0 := hnR.ne'
  exact ⟨x, y, by convert hy using 1 <;> field_simp [hm0, hn0]⟩


/-- **Структурная нижняя граница недооценивающего аппроксиманта**: если невязка
`Δ = ln p − ln q` неотрицательна всюду и `‖Δ‖_F ≥ σ`, то найдётся ячейка с
`Δ ≥ σ/√(mn)` (в ней `Δ² ≥ ‖Δ‖_F²/(mn)` и `Δ ≥ 0`), и точечный источник на ней
имеет дефицит `≥ σ/√(mn) − ln p`. Для `SVD_r(PMI)` в роли `σ` — хвост `σ_{r+1}`
(Eckart–Young). Ограничение: верно для аппроксимантов с `q ≤ p` (недооценка);
переоценивающие ячейки точечный тест не ловят. -/
theorem kl_lower_of_frob_residual' {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (p q : X → Y → ℝ) (hp : ∀ x y, 0 < p x y) (hq : ∀ x y, 0 < q x y)
    (hnn : ∀ x y, 0 ≤ Real.log (p x y) - Real.log (q x y))
    (hm : 0 < Fintype.card X) (hn : 0 < Fintype.card Y)
    (σ : ℝ) (hσ : σ ≤ Real.sqrt (∑ x, ∑ y, (Real.log (p x y) - Real.log (q x y)) ^ 2)) :
    ∃ x₀ y₀, σ / Real.sqrt ((Fintype.card X * Fintype.card Y : ℝ)) - Real.log (p x₀ y₀)
      ≤ klDef (fun z : X × Y => if z = (x₀, y₀) then 1 else 0) (fun z => q z.1 z.2) := by
  haveI : Nonempty X := Fintype.card_pos_iff.mp hm
  haveI : Nonempty Y := Fintype.card_pos_iff.mp hn
  obtain ⟨x₀, y₀, h⟩ := entry_sq_ge_frob_div'
    (fun x y => Real.log (p x y) - Real.log (q x y)) hm hn
  have hΔ : Real.log (p x₀ y₀) - Real.log (q x₀ y₀) ≥ 0 := hnn x₀ y₀
  have hsq : (Real.log (p x₀ y₀) - Real.log (q x₀ y₀)) ^ 2
      ≥ (∑ x, ∑ y, (Real.log (p x y) - Real.log (q x y)) ^ 2) / (Fintype.card X * Fintype.card Y) := h
  have hmn : (0 : ℝ) < Fintype.card X * Fintype.card Y := by positivity
  have hsqrt : Real.sqrt ((∑ x, ∑ y, (Real.log (p x y) - Real.log (q x y)) ^ 2) / (Fintype.card X * Fintype.card Y))
      ≤ Real.log (p x₀ y₀) - Real.log (q x₀ y₀) := by
    calc Real.sqrt ((∑ x, ∑ y, (Real.log (p x y) - Real.log (q x y)) ^ 2) / (Fintype.card X * Fintype.card Y))
        ≤ Real.sqrt ((Real.log (p x₀ y₀) - Real.log (q x₀ y₀)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.log (p x₀ y₀) - Real.log (q x₀ y₀) := Real.sqrt_sq hΔ
  have hsd : Real.sqrt (∑ x, ∑ y, (Real.log (p x y) - Real.log (q x y)) ^ 2)
      / Real.sqrt ((Fintype.card X * Fintype.card Y : ℝ))
      = Real.sqrt ((∑ x, ∑ y, (Real.log (p x y) - Real.log (q x y)) ^ 2) / (Fintype.card X * Fintype.card Y)) :=
    (Real.sqrt_div (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _) (Fintype.card X * Fintype.card Y : ℝ)).symm
  refine ⟨x₀, y₀, ?_⟩
  have h1 : σ / Real.sqrt ((Fintype.card X * Fintype.card Y : ℝ))
      ≤ Real.log (p x₀ y₀) - Real.log (q x₀ y₀) := by
    calc σ / Real.sqrt ((Fintype.card X * Fintype.card Y : ℝ))
        ≤ Real.sqrt (∑ x, ∑ y, (Real.log (p x y) - Real.log (q x y)) ^ 2) / Real.sqrt ((Fintype.card X * Fintype.card Y : ℝ)) :=
          div_le_div_of_nonneg_right hσ (Real.sqrt_nonneg _)
      _ = Real.sqrt ((∑ x, ∑ y, (Real.log (p x y) - Real.log (q x y)) ^ 2) / (Fintype.card X * Fintype.card Y)) := hsd
      _ ≤ Real.log (p x₀ y₀) - Real.log (q x₀ y₀) := hsqrt
  exact kl_point_ge_of_residual p q hp hq x₀ y₀
    (σ / Real.sqrt ((Fintype.card X * Fintype.card Y : ℝ))) h1

/-- **Пинскер в квадрате**: для распределений `p q` (`KL(p‖q) ≥ ¼·‖p−q‖₁²`).
Прямое возведение `pinsker_sqrt_kl` в квадрат. -/
theorem kl_ge_quarter_l1_sq {V : Type*} [Fintype V] (p q : V → ℝ)
    (hp : ∀ v, 0 < p v) (hp1 : ∑ v : V, p v = 1) (hq : ∀ v, 0 < q v) (hq1 : ∑ v : V, q v = 1) :
    (1 / 4) * (∑ v : V, |p v - q v|) ^ 2 ≤ klDef p q := by
  have h := pinsker_sqrt_kl p q hp hp1 hq hq1
  have hL : (0 : ℝ) ≤ (1/2) * ∑ v : V, |p v - q v| := by positivity
  have hsq : (Real.sqrt (klDef p q)) ^ 2 = klDef p q := Real.sq_sqrt (kl_nonneg p q hp hq hp1 hq1)
  have hsquare : ((1/2) * ∑ v : V, |p v - q v|) ^ 2 ≤ (Real.sqrt (klDef p q)) ^ 2 :=
    (sq_le_sq₀ hL (Real.sqrt_nonneg _)).mpr h
  rw [hsq] at hsquare
  nlinarith [hsquare]

/-- **Хорда экспоненты на `[0,1]`**: `1 − e^{−Δ} ≥ Δ·(1 − e^{−1}) ≥ Δ/2`
(выпуклость `e^{−x}`, `2 < e`). -/
theorem one_sub_exp_neg_ge_half (d : ℝ) (h0 : 0 ≤ d) (h1 : d ≤ 1) : d / 2 ≤ 1 - Real.exp (-d) := by
  have hc : Real.exp ((1 - d) * 0 + d * (-1)) ≤ (1 - d) * Real.exp 0 + d * Real.exp (-1) :=
    convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-1:ℝ)) (by linarith) h0 (by ring)
  have hl : (1 - d) * (0:ℝ) + d * (-1) = -d := by ring
  rw [hl, Real.exp_zero, mul_one] at hc
  have hhalf : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.exp_one_gt_two]
  have hd := mul_le_mul_of_nonneg_left hhalf h0
  linarith

/-- **Невязка масс через невязку логитов (при `|Δ| ≤ 1`)**:
`|p − q| ≥ p·|ln p − ln q|/2`. -/
theorem abs_sub_ge_half_log_ratio {V : Type*} [Fintype V] (p q : V → ℝ) (hp : ∀ v, 0 < p v)
    (hq : ∀ v, 0 < q v) (v : V) (hβ : |Real.log (p v) - Real.log (q v)| ≤ 1) :
    p v * |Real.log (p v) - Real.log (q v)| / 2 ≤ |p v - q v| := by
  have hq' : q v = p v * Real.exp (-(Real.log (p v) - Real.log (q v))) := by
    calc q v = Real.exp (Real.log (q v)) := (Real.exp_log (hq v)).symm
      _ = Real.exp (Real.log (p v) - (Real.log (p v) - Real.log (q v))) := by congr 1; ring
      _ = p v * Real.exp (-(Real.log (p v) - Real.log (q v))) := by
          rw [Real.exp_sub, Real.exp_log (hp v), Real.exp_neg]; ring
  have hp' : p v = q v * Real.exp (-(Real.log (q v) - Real.log (p v))) := by
    calc p v = Real.exp (Real.log (p v)) := (Real.exp_log (hp v)).symm
      _ = Real.exp (Real.log (q v) - (Real.log (q v) - Real.log (p v))) := by congr 1; ring
      _ = q v * Real.exp (-(Real.log (q v) - Real.log (p v))) := by
          rw [Real.exp_sub, Real.exp_log (hq v), Real.exp_neg]; ring
  obtain ⟨h1, h2⟩ := abs_le.mp hβ
  rcases le_total 0 (Real.log (p v) - Real.log (q v)) with h | h
  · have hd : (Real.log (p v) - Real.log (q v)) / 2 ≤ 1 - Real.exp (-(Real.log (p v) - Real.log (q v))) :=
      one_sub_exp_neg_ge_half _ h h2
    have hpq' : 0 ≤ p v - q v := by
      have : 0 ≤ p v * (1 - Real.exp (-(Real.log (p v) - Real.log (q v)))) := mul_nonneg (hp v).le (by linarith)
      linarith [hq', this]
    rw [abs_of_nonneg h, abs_of_nonneg hpq']
    have hm : p v * ((Real.log (p v) - Real.log (q v)) / 2)
        ≤ p v * (1 - Real.exp (-(Real.log (p v) - Real.log (q v)))) :=
      mul_le_mul_of_nonneg_left hd (hp v).le
    nlinarith [hq']
  · have hd := one_sub_exp_neg_ge_half (Real.log (q v) - Real.log (p v)) (by linarith) (by linarith)
    have hpq' : 0 ≤ q v - p v := by
      have : 0 ≤ q v * (1 - Real.exp (-(Real.log (q v) - Real.log (p v)))) := mul_nonneg (hq v).le (by linarith)
      linarith [hp', this]
    have hle : p v ≤ q v := by
      have := Real.exp_le_exp.mpr (neg_nonpos.mpr (show 0 ≤ Real.log (q v) - Real.log (p v) by linarith))
      rw [Real.exp_zero] at this
      nlinarith [hp']
    rw [abs_of_nonpos h, abs_sub_comm, abs_of_nonneg hpq']
    have hd' : Real.log (q v) - Real.log (p v) = -(Real.log (p v) - Real.log (q v)) := by ring
    have hm : q v * ((Real.log (q v) - Real.log (p v)) / 2)
        ≤ q v * (1 - Real.exp (-(Real.log (q v) - Real.log (p v)))) :=
      mul_le_mul_of_nonneg_left hd (hq v).le
    have hm' := mul_le_mul_of_nonneg_left hd (hp v).le
    rw [hd'] at hm'
    have hq'' : q v - p v = q v * (1 - Real.exp (-(Real.log (q v) - Real.log (p v)))) := by linarith [hp']
    rw [hq'']
    nlinarith [hle, hm']



/-! ### Взвешенная нижняя KL-граница условного скипа -/

/-- **Строчная нижняя граница**: в строке `x` с условными `p(·|x)`, `q(·|x)` и
невязкой логитов `Δ_y = ln p(y|x) − ln q(y|x)`, `|Δ_y| ≤ 1`:
`KL(p(·|x)‖q(·|x)) ≥ ¼·(Σ_y p(y|x)·|Δ_y|/2)²` — `p`-взвешенная невязка
(Пинскер в квадрате + `abs_sub_ge_half_log_ratio`). -/
theorem kl_row_lower_weighted {V : Type*} [Fintype V] (p q : V → ℝ)
    (hp : ∀ v, 0 < p v) (hp1 : ∑ v : V, p v = 1) (hq : ∀ v, 0 < q v) (hq1 : ∑ v : V, q v = 1)
    (hβ : ∀ v, |Real.log (p v) - Real.log (q v)| ≤ 1) :
    (1 / 4) * (∑ v : V, p v * |Real.log (p v) - Real.log (q v)| / 2) ^ 2 ≤ klDef p q := by
  have hrow : (∑ v : V, p v * |Real.log (p v) - Real.log (q v)| / 2) ≤ ∑ v : V, |p v - q v| :=
    Finset.sum_le_sum fun v _ => abs_sub_ge_half_log_ratio p q hp hq v (hβ v)
  have hL : (0 : ℝ) ≤ ∑ v : V, p v * |Real.log (p v) - Real.log (q v)| / 2 :=
    Finset.sum_nonneg fun v _ => div_nonneg (mul_nonneg (hp v).le (abs_nonneg _)) (by norm_num)
  have hL' : (0 : ℝ) ≤ ∑ v : V, |p v - q v| := Finset.sum_nonneg fun v _ => abs_nonneg _
  have hsq : (∑ v : V, p v * |Real.log (p v) - Real.log (q v)| / 2) ^ 2 ≤ (∑ v : V, |p v - q v|) ^ 2 :=
    (sq_le_sq₀ hL hL').mpr hrow
  have hk := kl_ge_quarter_l1_sq p q hp hp1 hq hq1
  nlinarith [hsq, hk]


/-- **Условный скип с сохранением маргинала — взвешенная нижняя граница**: если
левый маргинал не меняется, `KL(совм) = Σ_x p(x)·KL(строка)` (`klDef_chain`), и
каждая строка с `|Δ| ≤ 1` даёт `KL(совм) ≥ ¼·Σ_x p(x)·(Σ_y p(y|x)·|Δ_{xy}|/2)²`.
Это структурная нижняя граница для `SVD_r(PMI)`-скипа, взвешенная по массе
контекста: ловит редкие контексты с большим `p`-взвешенным хвостом, где
равномерная `kl_lower_of_frob_residual'` даёт `σ/√(mn)` ≈ 0. -/
theorem kl_cond_skip_lower_weighted {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y] (p q : X × Y → ℝ)
    (hp : ∀ z, 0 < p z) (hq : ∀ z, 0 < q z)
    (hmarg : Hagi.Probability.FiniteJointLogScore.leftMarginal p = Hagi.Probability.FiniteJointLogScore.leftMarginal q)
    (hβ : ∀ x y, |Real.log (Hagi.Probability.FiniteJointLogScore.conditionalRow p x y) - Real.log (Hagi.Probability.FiniteJointLogScore.conditionalRow q x y)| ≤ 1) :
    (1 / 4) * ∑ x, Hagi.Probability.FiniteJointLogScore.leftMarginal p x *
        (∑ y, Hagi.Probability.FiniteJointLogScore.conditionalRow p x y * |Real.log (Hagi.Probability.FiniteJointLogScore.conditionalRow p x y) - Real.log (Hagi.Probability.FiniteJointLogScore.conditionalRow q x y)| / 2) ^ 2
      ≤ klDef p q := by
  have hlpos : ∀ x, 0 < Hagi.Probability.FiniteJointLogScore.leftMarginal p x := fun x => Finset.sum_pos (fun y _ => hp (x, y)) Finset.univ_nonempty
  have hchain := Hagi.Probability.FiniteJointLogScore.klDef_chain p q (fun z => (hp z).le) (fun z _ => hq z) (fun x h => hmarg ▸ hlpos x)
  have hlm : Hagi.Probability.FiniteJointLogScore.leftMarginal q = Hagi.Probability.FiniteJointLogScore.leftMarginal p := hmarg.symm
  rw [hlm] at hchain
  have hself : klDef (Hagi.Probability.FiniteJointLogScore.leftMarginal p) (Hagi.Probability.FiniteJointLogScore.leftMarginal p) = 0 := by
    unfold klDef
    simp [Finset.sum_eq_zero]
  rw [hself, zero_add] at hchain
  rw [hchain]
  have hrow : ∀ x, (1 / 4) * (∑ y, Hagi.Probability.FiniteJointLogScore.conditionalRow p x y * |Real.log (Hagi.Probability.FiniteJointLogScore.conditionalRow p x y) - Real.log (Hagi.Probability.FiniteJointLogScore.conditionalRow q x y)| / 2) ^ 2
      ≤ klDef (Hagi.Probability.FiniteJointLogScore.conditionalRow p x) (Hagi.Probability.FiniteJointLogScore.conditionalRow q x) := by
    intro x
    have hpx : 0 < Hagi.Probability.FiniteJointLogScore.leftMarginal p x := hlpos x
    have hpx' : 0 < Hagi.Probability.FiniteJointLogScore.leftMarginal q x := by rw [← hmarg]; exact hpx
    have hp1 : ∑ y, Hagi.Probability.FiniteJointLogScore.conditionalRow p x y = 1 := by
      unfold Hagi.Probability.FiniteJointLogScore.conditionalRow; rw [ite_eq_left hpx]
      rw [← Finset.sum_div]
      unfold Hagi.Probability.FiniteJointLogScore.leftMarginal
      exact div_self (ne_of_gt hpx)
    have hq1 : ∑ y, Hagi.Probability.FiniteJointLogScore.conditionalRow q x y = 1 := by
      unfold Hagi.Probability.FiniteJointLogScore.conditionalRow; rw [ite_eq_left hpx']
      rw [← Finset.sum_div]
      unfold Hagi.Probability.FiniteJointLogScore.leftMarginal
      exact div_self (ne_of_gt hpx')
    have hppos : ∀ y, 0 < Hagi.Probability.FiniteJointLogScore.conditionalRow p x y := by
      intro y; unfold Hagi.Probability.FiniteJointLogScore.conditionalRow; rw [ite_eq_left hpx]; exact div_pos (hp (x, y)) hpx
    have hqpos : ∀ y, 0 < Hagi.Probability.FiniteJointLogScore.conditionalRow q x y := by
      intro y; unfold Hagi.Probability.FiniteJointLogScore.conditionalRow; rw [ite_eq_left hpx']; exact div_pos (hq (x, y)) hpx'
    exact Hagi.Probability.kl_row_lower_weighted (Hagi.Probability.FiniteJointLogScore.conditionalRow p x) (Hagi.Probability.FiniteJointLogScore.conditionalRow q x)
      hppos hp1 hqpos hq1 (hβ x)
  have hlmnn : ∀ x, 0 ≤ Hagi.Probability.FiniteJointLogScore.leftMarginal p x := fun x => (Finset.sum_nonneg fun y _ => (hp (x, y)).le)
  calc (1 / 4) * ∑ x, Hagi.Probability.FiniteJointLogScore.leftMarginal p x * (∑ y, Hagi.Probability.FiniteJointLogScore.conditionalRow p x y * |Real.log (Hagi.Probability.FiniteJointLogScore.conditionalRow p x y) - Real.log (Hagi.Probability.FiniteJointLogScore.conditionalRow q x y)| / 2) ^ 2
      = ∑ x, Hagi.Probability.FiniteJointLogScore.leftMarginal p x * ((1 / 4) * (∑ y, Hagi.Probability.FiniteJointLogScore.conditionalRow p x y * |Real.log (Hagi.Probability.FiniteJointLogScore.conditionalRow p x y) - Real.log (Hagi.Probability.FiniteJointLogScore.conditionalRow q x y)| / 2) ^ 2) := by
        rw [Finset.mul_sum]; congr 1; ext x; ring
    _ ≤ ∑ x, Hagi.Probability.FiniteJointLogScore.leftMarginal p x * klDef (Hagi.Probability.FiniteJointLogScore.conditionalRow p x) (Hagi.Probability.FiniteJointLogScore.conditionalRow q x) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hrow x) (hlmnn x)

end LowerBound




section StreamSplit

variable {V : Type*} [Fintype V]

open Hagi.Prelude Hagi.Probability.FiniteLogScore

/-! ### Разложение кросс-энтропии на потоке: фон − корреляция + дивергенция

Для потока `p`, фона `p₀` (маргинал/униграмма) и модели `q`:
`ceDef p q = (ceDef p p₀ − I_stream) + KL(p‖q)`, где `I_stream := ceDef p p₀ − ceDef p p`
— доступная корреляция потока (выигрыш идеальной предсказателя над фоном). Выигрыш модели
над фоном `ΔCE = I_stream − KL(p‖q)` зажат: `I_stream − χ² ≤ ΔCE ≤ I_stream`, а избыточная
CE над собственным пределом — `¼‖p−q‖₁² ≤ KL ≤ χ²`. Константа потока `ceDef p p` сокращается
в любых разностях — информационно-теоретический аналог «удаления `c_d`». -/

/-- χ²-дивергенция `∑ p (p/q − 1)`. -/
noncomputable def chiSqDef (p q : V → ℝ) : ℝ := ∑ v, p v * (p v / q v - 1)

/-- **Верхняя граница KL через χ²** (`log x ≤ x − 1`). -/
theorem kl_le_chiSq (p q : V → ℝ) (hp : ∀ v, 0 < p v) (_hp1 : ∑ v, p v = 1)
    (hq : ∀ v, 0 < q v) (_hq1 : ∑ v, q v = 1) : klDef p q ≤ chiSqDef p q := by
  unfold klDef chiSqDef
  apply Finset.sum_le_sum
  intro v _
  have hpos : 0 < p v / q v := div_pos (hp v) (hq v)
  have h := Real.log_le_sub_one_of_pos hpos
  exact mul_le_mul_of_nonneg_left h (hp v).le

/-- **Двусторонний сэндвич для избыточной CE над собственным пределом потока**. -/
theorem ce_stream_sandwich (p q : V → ℝ) (hp : ∀ v, 0 < p v) (hp1 : ∑ v, p v = 1)
    (hq : ∀ v, 0 < q v) (hq1 : ∑ v, q v = 1) :
    (1 / 4) * (∑ v, |p v - q v|) ^ 2 ≤ ceDef p q - ceDef p p ∧
      ceDef p q - ceDef p p ≤ chiSqDef p q := by
  have hkl : ceDef p q - ceDef p p = klDef p q := (klDef_eq_ceDef_sub_of_support p q (fun v => (hp v).le) (fun v _ => hq v)).symm
  rw [hkl]
  exact ⟨kl_ge_quarter_l1_sq p q hp hp1 hq hq1, kl_le_chiSq p q hp hp1 hq hq1⟩

/-- Доступная корреляция потока: выигрыш идеального предсказателя над фоном `p₀`. -/
noncomputable def IStream (p p₀ : V → ℝ) : ℝ := ceDef p p₀ - ceDef p p

/-- **Точное разложение**: `CE(p,q) = фон − I_stream + KL(p‖q)`. -/
theorem ce_stream_split (p p₀ q : V → ℝ) (hp : ∀ v, 0 < p v) (hq : ∀ v, 0 < q v) :
    ceDef p q = (ceDef p p₀ - IStream p p₀) + klDef p q := by
  have hkl : ceDef p q - ceDef p p = klDef p q := (klDef_eq_ceDef_sub_of_support p q (fun v => (hp v).le) (fun v _ => hq v)).symm
  unfold IStream
  linarith

/-- **Выигрыш модели над фоном**: `ΔCE = I_stream − KL(p‖q) ≤ I_stream` — корреляция
  потока есть потолок, дивергенция модели — потерянная часть. -/
theorem delta_ce_eq_IStream_sub_kl (p p₀ q : V → ℝ) (hp : ∀ v, 0 < p v) (hq : ∀ v, 0 < q v)
    (_hp0 : ∀ v, 0 < p₀ v) :
    ceDef p p₀ - ceDef p q = IStream p p₀ - klDef p q := by
  have h := ce_stream_split p p₀ q hp hq
  unfold IStream at h ⊢
  linarith

theorem delta_ce_le_IStream (p p₀ q : V → ℝ) (hp : ∀ v, 0 < p v) (hp1 : ∑ v, p v = 1)
    (hq : ∀ v, 0 < q v) (hq1 : ∑ v, q v = 1) (hp0 : ∀ v, 0 < p₀ v) :
    ceDef p p₀ - ceDef p q ≤ IStream p p₀ := by
  rw [delta_ce_eq_IStream_sub_kl p p₀ q hp hq hp0]
  have := klDef_nonneg_of_support p q (fun v => (hp v).le) (fun v => (hq v).le) hp1 hq1 (fun v _ => hq v)
  linarith

theorem delta_ce_ge_IStream_sub_chiSq (p p₀ q : V → ℝ) (hp : ∀ v, 0 < p v) (hp1 : ∑ v, p v = 1)
    (hq : ∀ v, 0 < q v) (hq1 : ∑ v, q v = 1) (hp0 : ∀ v, 0 < p₀ v) :
    IStream p p₀ - chiSqDef p q ≤ ceDef p p₀ - ceDef p q := by
  rw [delta_ce_eq_IStream_sub_kl p p₀ q hp hq hp0]
  have := kl_le_chiSq p q hp hp1 hq hq1
  linarith

/-- **Константа потока сокращается в разности**: сравнение двух моделей `q, q'` на одном
  потоке не зависит от `ceDef p p` (ни от `p₀`). -/
theorem ce_diff_cancel_stream (p q q' : V → ℝ) (hp : ∀ v, 0 < p v)
    (hq : ∀ v, 0 < q v) (hq' : ∀ v, 0 < q' v) :
    ceDef p q - ceDef p q' = klDef p q - klDef p q' := by
  have h1 := klDef_eq_ceDef_sub_of_support p q (fun v => (hp v).le) (fun v _ => hq v)
  have h2 := klDef_eq_ceDef_sub_of_support p q' (fun v => (hp v).le) (fun v _ => hq' v)
  linarith

/-- Содержательная форма: любая модель `q` с `KL(p‖q) ≥ I_stream` (включая `q = p₀`,
  где `KL = CE(p,p₀) − CE(p,p) = I_stream`) не проходит гейт `ΔCE ≥ τ` при `τ > 0`. -/
theorem gate_rejects_of_kl_ge_IStream (p p₀ q : V → ℝ) (hp : ∀ v, 0 < p v) (_hp1 : ∑ v, p v = 1)
    (hq : ∀ v, 0 < q v) (_hq1 : ∑ v, q v = 1) (hp0 : ∀ v, 0 < p₀ v) (_hp01 : ∑ v, p₀ v = 1)
    (τ : ℝ) (hτ : 0 < τ) (hkl : IStream p p₀ ≤ klDef p q) :
    ¬ (τ ≤ ceDef p p₀ - ceDef p q) := by
  rw [delta_ce_eq_IStream_sub_kl p p₀ q hp hq hp0]
  linarith

/-- Модель-фон `q = p₀` имеет `KL(p‖p₀) = I_stream` — предельный случай: не проходит гейт. -/
theorem kl_background_eq_IStream (p p₀ : V → ℝ) (hp : ∀ v, 0 < p v) (_hp1 : ∑ v, p v = 1)
    (hp0 : ∀ v, 0 < p₀ v) (_hp01 : ∑ v, p₀ v = 1) : klDef p p₀ = IStream p p₀ := by
  unfold IStream
  exact klDef_eq_ceDef_sub_of_support p p₀ (fun v => (hp v).le) (fun v _ => hp0 v)


/-- **Аудит выбеливания**: если остаток модели бел (`KL(p‖q) = 0`, т.е. `q = p`), модель
  извлекла из потока всю доступную корреляцию: `ΔCE = I_stream`. -/
theorem whitened_residual_full_extraction (p p₀ q : V → ℝ) (hp : ∀ v, 0 < p v) (_hq : ∀ v, 0 < q v)
    (_hp0 : ∀ v, 0 < p₀ v) (_hq : ∀ v, 0 < q v) (hq' : q = p) : ceDef p p₀ - ceDef p q = IStream p p₀ := by
  subst hq'
  unfold IStream
  ring

/-- Обратное: `ΔCE ≤ 0` на потоке со структурой (`I_stream > 0`) ⇒ `KL ≥ I_stream > 0` —
  модель не извлекла ничего; провал CE ниже фона **на дизъюнктном потоке** есть точный индикатор
  извлечённой корреляции (равен `I_stream − KL`). -/
theorem no_gain_implies_kl_ge_IStream (p p₀ q : V → ℝ) (hp : ∀ v, 0 < p v) (_hp1 : ∑ v, p v = 1)
    (hq : ∀ v, 0 < q v) (_hq1 : ∑ v, q v = 1) (hp0 : ∀ v, 0 < p₀ v)
    (h : ceDef p p₀ - ceDef p q ≤ 0) : IStream p p₀ ≤ klDef p q := by
  rw [delta_ce_eq_IStream_sub_kl p p₀ q hp hq hp0] at h
  linarith


/-- **Построчечный (условный) сэндвич**: для контекста `a` с фоном `p₀` и модели `q a`:
  `∑ w a · ΔCE_a ≤ ∑ w a · I_stream(p_a, p₀)` при неотрицательных весах. Это лаговая версия
  аудита: корреляция, доступная по контексту `a` (лагу `k`), — потолок выигрыша модели,
  видящей только `a`; остаток ниже фона на дизъюнктном потоке равен извлечённой части корреляции по лагу. -/
theorem cond_delta_ce_le {A : Type*} [Fintype A] (w : A → ℝ) (r q : A → V → ℝ) (p₀ : V → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hr : ∀ a v, 0 < r a v) (hr1 : ∀ a, ∑ v, r a v = 1)
    (hq : ∀ a v, 0 < q a v) (hq1 : ∀ a, ∑ v, q a v = 1) (hp0 : ∀ v, 0 < p₀ v) (_hp01 : ∑ v, p₀ v = 1) :
    (∑ a, w a * (ceDef (r a) p₀ - ceDef (r a) (q a)))
      ≤ ∑ a, w a * IStream (r a) p₀ := by
  apply Finset.sum_le_sum
  intro a _
  exact mul_le_mul_of_nonneg_left (delta_ce_le_IStream (r a) p₀ (q a) (hr a) (hr1 a) (hq a) (hq1 a) hp0) (hw a)


end StreamSplit

section TrunkCacheSplit

open Hagi.Prelude Hagi.Probability.FiniteLogScore

variable {A B X : Type*} [Fintype A] [Fintype B] [Fintype X] [Nonempty A] [Nonempty B] [Nonempty X]

omit [Fintype A] [Nonempty A] in
theorem ceDef_linear (r : B → X → ℝ) (w : B → ℝ) (q : X → ℝ) :
    ceDef (fun x => ∑ b, w b * r b x) q = ∑ b, w b * ceDef (r b) q := by
  unfold ceDef
  have h1 : ∀ x : X, (∑ b, w b * r b x) * Real.log (q x) = ∑ b, w b * (r b x * Real.log (q x)) := by
    intro x
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have h2 : ∀ b : B, w b * (-(∑ x, r b x * Real.log (q x))) = -∑ x, w b * (r b x * Real.log (q x)) := by
    intro b
    rw [show w b * -(∑ x, r b x * Real.log (q x)) = -(w b * ∑ x, r b x * Real.log (q x)) by ring,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_congr rfl (fun x _ => h1 x),
    Finset.sum_comm,
    Finset.sum_congr rfl (fun b _ => h2 b), ← Finset.sum_neg_distrib]

/-! ### Trunk vs cache: цепное правило корреляции

`I((a,b);X) = I(a;X) + I(b;X|a)`, `I(b;X|a) = H(X|a) − H(X|a,b) ≥ 0`: CE-гейт без отключённого
кэша `b` переоценивает качество ствола на величину условной корреляции кэша. -/

/-- Условная корреляция контекста `(a,b)` с символом `x`: разность условных энтропий. -/
noncomputable def condHAB (p : A × B × X → ℝ) : ℝ :=
  ∑ a, ∑ b, (∑ x, p (a, b, x)) * ceDef (fun x => p (a, b, x) / ∑ x, p (a, b, x)) (fun x => p (a, b, x) / ∑ x, p (a, b, x))
noncomputable def condHA (p : A × B × X → ℝ) : ℝ :=
  ∑ a, (∑ b, ∑ x, p (a, b, x)) * ceDef (fun x => (∑ b, p (a, b, x)) / ∑ b, ∑ x, p (a, b, x)) (fun x => (∑ b, p (a, b, x)) / ∑ b, ∑ x, p (a, b, x))

/-- **Условие уменьшает энтропию**: `H(X|a,b) ≤ H(X|a)`. -/
theorem condHAB_le_condHA (p : A × B × X → ℝ) (hp : ∀ z, 0 < p z) : condHAB p ≤ condHA p := by
  have hsum : ∀ a, (∑ b, ∑ x, p (a, b, x)) = (∑ b, ∑ x, p (a, b, x)) := fun a => rfl
  unfold condHA condHAB
  have hlin : ∀ a, (∑ b, ∑ x, p (a, b, x)) * ceDef (fun x => (∑ b, p (a, b, x)) / ∑ b, ∑ x, p (a, b, x)) (fun x => (∑ b, p (a, b, x)) / ∑ b, ∑ x, p (a, b, x))
      = ∑ b, (∑ x, p (a, b, x)) * ceDef (fun x => p (a, b, x) / ∑ x, p (a, b, x)) (fun x => (∑ b, p (a, b, x)) / ∑ b, ∑ x, p (a, b, x)) := by
    intro a
    have hA : (0:ℝ) < ∑ b, ∑ x, p (a, b, x) := Finset.sum_pos (fun b _ => Finset.sum_pos (fun x _ => hp _) Finset.univ_nonempty) Finset.univ_nonempty
    have hw : (fun x => (∑ b, p (a, b, x)) / ∑ b, ∑ x, p (a, b, x))
        = fun x => ∑ b, ((∑ x, p (a, b, x)) / ∑ b, ∑ x, p (a, b, x)) * (p (a, b, x) / ∑ x, p (a, b, x)) := by
      funext x
      have hb : ∀ b, (0:ℝ) < ∑ x, p (a, b, x) := fun b => Finset.sum_pos (fun x _ => hp _) Finset.univ_nonempty
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro b _
      field_simp
      exact (mul_div_cancel_right₀ _ (hb b).ne').symm
    rw [hw, ceDef_linear, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    have hb : (0:ℝ) < ∑ x, p (a, b, x) := Finset.sum_pos (fun x _ => hp _) Finset.univ_nonempty
    field_simp
  rw [Finset.sum_congr rfl (fun a _ => hlin a)]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  have hA : (0:ℝ) < ∑ b, ∑ x, p (a, b, x) := Finset.sum_pos (fun b _ => Finset.sum_pos (fun x _ => hp _) Finset.univ_nonempty) Finset.univ_nonempty
  have hb : (0:ℝ) < ∑ x, p (a, b, x) := Finset.sum_pos (fun x _ => hp _) Finset.univ_nonempty
  have hr : ∀ x, 0 < p (a, b, x) / ∑ x, p (a, b, x) := fun x => div_pos (hp _) hb
  have hrA : ∀ x, 0 < (∑ b, p (a, b, x)) / ∑ b, ∑ x, p (a, b, x) := fun x => div_pos (Finset.sum_pos (fun b _ => hp _) Finset.univ_nonempty) hA
  have hs1 : ∑ x, p (a, b, x) / ∑ x, p (a, b, x) = 1 := by rw [← Finset.sum_div]; exact div_self hb.ne'
  have hs2 : (∑ x, ((∑ b, p (a, b, x)) / ∑ b, ∑ x, p (a, b, x))) = 1 := by
    rw [← Finset.sum_div, Finset.sum_comm]
    exact div_self hA.ne'
  exact mul_le_mul_of_nonneg_left (ceDef_self_le_of_support _ _ (fun x => (hr x).le) (fun x => (hrA x).le) hs1 hs2 (fun x _ => hrA x)) (Finset.sum_nonneg fun _ _ => (hp _).le)

noncomputable def Ifull (p : A × B × X → ℝ) : ℝ := ceDef (fun x => ∑ a, ∑ b, p (a, b, x)) (fun x => ∑ a, ∑ b, p (a, b, x)) - condHAB p
noncomputable def IA (p : A × B × X → ℝ) : ℝ := ceDef (fun x => ∑ a, ∑ b, p (a, b, x)) (fun x => ∑ a, ∑ b, p (a, b, x)) - condHA p

theorem IA_le_Ifull (p : A × B × X → ℝ) (hp : ∀ z, 0 < p z) : IA p ≤ Ifull p := by
  unfold IA Ifull
  have := condHAB_le_condHA p hp
  linarith

omit [Nonempty A] [Nonempty B] [Nonempty X] in
/-- **Цепное правило**: `I((a,b);X) = I(a;X) + I(b;X|a)`, `I(b;X|a) := H(X|a) − H(X|a,b) ≥ 0`. -/
theorem mi_chain_rule (p : A × B × X → ℝ) : Ifull p = IA p + (condHA p - condHAB p) := by
  unfold Ifull IA; ring

theorem cond_mi_nonneg (p : A × B × X → ℝ) (hp : ∀ z, 0 < p z) : 0 ≤ condHA p - condHAB p := by
  have := condHAB_le_condHA p hp
  linarith

theorem condHA_eq_split (p : A × B × X → ℝ) (hp : ∀ z, 0 < p z) :
    condHA p = ∑ a, ∑ b, (∑ x, p (a, b, x)) * ceDef (fun x => p (a, b, x) / ∑ x, p (a, b, x))
      (fun x => (∑ b', p (a, b', x)) / ∑ b', ∑ x', p (a, b', x')) := by
  unfold condHA
  apply Finset.sum_congr rfl
  intro a _
  have hA : (0:ℝ) < ∑ b, ∑ x, p (a, b, x) := Finset.sum_pos (fun b _ => Finset.sum_pos (fun x _ => hp _) Finset.univ_nonempty) Finset.univ_nonempty
  have hb : ∀ b, (0:ℝ) < ∑ x, p (a, b, x) := fun b => Finset.sum_pos (fun x _ => hp _) Finset.univ_nonempty
  have hw : (fun x => (∑ b, p (a, b, x)) / ∑ b, ∑ x, p (a, b, x))
      = fun x => ∑ b, ((∑ x, p (a, b, x)) / ∑ b, ∑ x, p (a, b, x)) * (p (a, b, x) / ∑ x, p (a, b, x)) := by
    funext x
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b _
    field_simp
    exact (mul_div_cancel_right₀ _ (hb b).ne').symm
  rw [hw, ceDef_linear, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  field_simp

/-- **Дизъюнктный контекст**: `p_{X|a,b} = p_{X|a}` ⇒ `I(b;X|a) = 0`, `Ifull = IA`. -/
theorem disjoint_cache_Ifull_eq_IA (p : A × B × X → ℝ) (hp : ∀ z, 0 < p z)
    (hdisj : ∀ a b x, p (a, b, x) / ∑ x, p (a, b, x)
      = (∑ b', p (a, b', x)) / ∑ b', ∑ x', p (a, b', x')) : Ifull p = IA p := by
  have h : condHAB p = condHA p := by
    rw [condHA_eq_split p hp]
    unfold condHAB
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [funext (fun x => hdisj a b x)]
  rw [mi_chain_rule p, h]; ring

open Hagi.Prelude Hagi.Probability.FiniteLogScore in
theorem ceDef_uniform (V : Type*) [Fintype V] [Nonempty V] :
    ceDef (fun _ : V => (1 : ℝ) / Fintype.card V) (fun _ => (1 : ℝ) / Fintype.card V)
      = Real.log (Fintype.card V) := by
  unfold ceDef
  have hc : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hin : (1 : ℝ) / Fintype.card V = (Fintype.card V : ℝ)⁻¹ := one_div _
  have hin2 : (-(1 : ℝ) / Fintype.card V) = -(Fintype.card V : ℝ)⁻¹ := by rw [neg_div, hin]
  have h1 : ∀ _ : V, (1 : ℝ) / Fintype.card V * Real.log ((1 : ℝ) / Fintype.card V)
      = -(1 : ℝ) / Fintype.card V * Real.log (Fintype.card V) := by
    intro v
    rw [hin, Real.log_inv]
    rw [hin2, neg_mul, mul_neg]
  rw [Finset.sum_congr rfl (fun v _ => h1 v), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, hin2, mul_neg, mul_inv_cancel₀ hc.ne', neg_mul, one_mul, neg_neg]

end TrunkCacheSplit
/-- Произведение двух степеней чисел из `[0, 1]` не превосходит `1`. -/
theorem pow_mul_pow_le_one' {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (m n : ℕ) : a ^ m * b ^ n ≤ 1 := by
  have h1 : a ^ m ≤ 1 := by
    have := pow_le_pow_left₀ ha ha1 m
    simpa using this
  have h2 : b ^ n ≤ 1 := by
    have := pow_le_pow_left₀ hb hb1 n
    simpa using this
  calc a ^ m * b ^ n ≤ 1 * 1 := mul_le_mul h1 h2 (pow_nonneg hb _) zero_le_one
    _ = 1 := one_mul _

/-- Вероятность не более `k` отказов в `n` независимых испытаниях с вероятностью
отказа `q` — хвост биномиального распределения. -/
noncomputable def fewFailures (q : ℝ) (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) * q ^ j * (1 - q) ^ (n - j)

/-- **Хвост не больше `(1 − q)^{n − k}`, умноженного на сумму биномиальных
коэффициентов.** Каждый член `q^j(1 − q)^{n − j}` не превосходит `(1 − q)^{n − k}`
при `j ≤ k ≤ n`: оставшиеся `k − j` степеней вместе с `q^j` не превышают 1. -/
theorem fewFailures_le (q : ℝ) (n k : ℕ) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hk : k ≤ n) :
    fewFailures q n k ≤ (1 - q) ^ (n - k) * ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) := by
  classical
  unfold fewFailures
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
  have hsplit : n - j = (n - k) + (k - j) := by omega
  rw [hsplit, pow_add]
  have key : (n.choose j : ℝ) * (q ^ j * (1 - q) ^ (k - j)) ≤ (n.choose j : ℝ) := by
    have hkj : q ^ j * (1 - q) ^ (k - j) ≤ 1 :=
      pow_mul_pow_le_one' hq hq1 (sub_nonneg.mpr hq1) (sub_le_self (1 : ℝ) hq) _ _
    calc (n.choose j : ℝ) * (q ^ j * (1 - q) ^ (k - j))
        ≤ (n.choose j : ℝ) * 1 := mul_le_mul_of_nonneg_left hkj (Nat.cast_nonneg _)
      _ = (n.choose j : ℝ) := mul_one _
  calc (n.choose j : ℝ) * q ^ j * ((1 - q) ^ (n - k) * (1 - q) ^ (k - j))
      = ((n.choose j : ℝ) * (q ^ j * (1 - q) ^ (k - j))) * (1 - q) ^ (n - k) := by ring
    _ ≤ ((n.choose j : ℝ) * 1) * (1 - q) ^ (n - k) :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (sub_nonneg.mpr hq1) _)
    _ = (1 - q) ^ (n - k) * (n.choose j : ℝ) := by ring

/-- **Сумма биномиальных коэффициентов не больше `(k + 1)·n^k`.** Каждый коэффициент
не превосходит `n^j ≤ n^k`, слагаемых `k + 1`. -/
theorem sum_choose_le (n k : ℕ) (hn1 : 1 ≤ n) :
    ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ k := by
  have h1 : ∀ j ∈ Finset.range (k + 1), (n.choose j : ℝ) ≤ (n : ℝ) ^ k := by
    intro j hj
    have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
    calc ((n.choose j : ℕ) : ℝ) ≤ ((n ^ j : ℕ) : ℝ) := Nat.cast_le.2 (Nat.choose_le_pow n j)
      _ = (n : ℝ) ^ j := Nat.cast_pow n j
      _ ≤ (n : ℝ) ^ k := pow_le_pow_right₀ (by exact_mod_cast hn1) hjk
  calc ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ)
      ≤ ∑ _j ∈ Finset.range (k + 1), (n : ℝ) ^ k := Finset.sum_le_sum h1
    _ = ((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ k := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Правило счётчика при `k > 0`.** Если `ln((k+1)·n^k/δ)/τ ≤ n − k`, то
` (1 − τ)^{n − k}·(k+1)·n^k ≤ δ`: при истинной вероятности отказа `q ≥ τ` увидеть
не более `k` отказов можно с вероятностью не выше `δ`. Обобщение
`zero_failure_count` (там `k = 0`). -/
theorem few_failures_count (τ δ : ℝ) (n k : ℕ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hδ : 0 < δ) (hk : k < n)
    (hn : Real.log (((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ k / δ) / τ ≤ ((n : ℝ) - (k : ℝ))) :
    (1 - τ) ^ (n - k) * (((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ k) ≤ δ := by
  have hkn : k ≤ n := Nat.le_of_lt hk
  have hexp : (1 - τ) ^ (n - k) ≤ Real.exp (-τ * ((n : ℝ) - (k : ℝ))) := by
    have h := one_sub_pow_le_exp τ (n - k) hτ1
    rw [Nat.cast_sub hkn] at h
    exact h
  have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn0)
  have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ k := by
    exact mul_pos (by exact_mod_cast (Nat.succ_pos k)) (pow_pos (by exact_mod_cast hn0) k)
  have h1 : Real.log (((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ k / δ) ≤ ((n : ℝ) - (k : ℝ)) * τ :=
    (div_le_iff₀ hτ0).mp hn
  have hlog : Real.log (((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ k / δ)
      = Real.log (((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ k) - Real.log δ :=
    Real.log_div hpos.ne' hδ.ne'
  have h2 : -τ * ((n : ℝ) - (k : ℝ)) + Real.log (((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ k)
      ≤ Real.log δ := by
    rw [hlog] at h1
    nlinarith
  calc (1 - τ) ^ (n - k) * (((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ k)
      ≤ Real.exp (-τ * (n - k)) * (((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_right hexp hpos.le
    _ = Real.exp (-τ * (n - k) + Real.log (((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ k)) := by
        conv_lhs => rw [← Real.exp_log hpos]
        rw [← Real.exp_add]
    _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr h2
    _ = δ := Real.exp_log hδ

/-- **Сертификат при `k > 0`.** Если истинная вероятность отказа не меньше `τ`,
то увидеть не более `k` отказов можно с вероятностью не выше `δ` — при том же
пороге `ln((k+1)·n^k/δ)/τ ≤ n − k`. `k` отказов не опровергают `q ≥ τ`. -/
theorem few_failures_cert (τ δ q : ℝ) (n k : ℕ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hδ : 0 < δ) (hq : τ ≤ q) (hq1 : q ≤ 1) (hk : k < n)
    (hn : Real.log (((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ k / δ) / τ ≤ ((n : ℝ) - (k : ℝ))) :
    fewFailures q n k ≤ δ := by
  have hq0 : 0 ≤ q := hτ0.le.trans hq
  have hkn : k ≤ n := Nat.le_of_lt hk
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp
    (Nat.lt_of_le_of_lt (Nat.zero_le k) hk))
  calc fewFailures q n k
      ≤ (1 - q) ^ (n - k) * ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) :=
        fewFailures_le q n k hq0 hq1 hkn
    _ ≤ (1 - τ) ^ (n - k) * (((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ k) :=
        mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr hq1) (by linarith) _)
          (sum_choose_le n k hn1) (by positivity) (pow_nonneg (show (0 : ℝ) ≤ 1 - τ by linarith) _)
    _ ≤ δ := few_failures_count τ δ n k hτ0 hτ1 hδ hk hn


open Hagi.Prelude in
/-- Разложение взаимного зазора: `I = Σ p log p − Σ m1 log m1 − Σ m2 log m2`. -/
theorem mutualGap_decomp {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (p : X × Y → ℝ) (hp : ∀ z, 0 < p z) :
    mutualGap p
      = (∑ z, p z * Real.log (p z))
        - (∑ x, marg1 p x * Real.log (marg1 p x))
        - (∑ y, marg2 p y * Real.log (marg2 p y)) := by
  have hm1pos : ∀ x, 0 < marg1 p x := fun x =>
    Finset.sum_pos (fun y _ => hp (x, y)) ⟨Classical.arbitrary Y, Finset.mem_univ _⟩
  have hm2pos : ∀ y, 0 < marg2 p y := fun y =>
    Finset.sum_pos (fun x _ => hp (x, y)) ⟨Classical.arbitrary X, Finset.mem_univ _⟩
  have hterm : ∀ z : X × Y, p z * Real.log (p z / (marg1 p z.1 * marg2 p z.2))
      = p z * Real.log (p z) - p z * Real.log (marg1 p z.1) - p z * Real.log (marg2 p z.2) := by
    intro z
    have h1 : 0 < marg1 p z.1 * marg2 p z.2 := mul_pos (hm1pos z.1) (hm2pos z.2)
    rw [Real.log_div (hp z).ne' h1.ne', Real.log_mul (hm1pos z.1).ne' (hm2pos z.2).ne']
    ring
  have hA : (∑ z : X × Y, p z * Real.log (marg1 p z.1))
      = ∑ x, marg1 p x * Real.log (marg1 p x) := by
    rw [Fintype.sum_prod_type]
    simp only [marg1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
  have hB : (∑ z : X × Y, p z * Real.log (marg2 p z.2))
      = ∑ y, marg2 p y * Real.log (marg2 p y) := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp only [marg2]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
  unfold mutualGap
  simp only [klDef]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hA, hB]

/-- **Потолок выигрыша от контекста: `I(X;Y) ≤ H(Y) ≤ log card Y`.**
    Взаимный зазор (выигрыш над независимым предиктором) не превосходит энтропии
    цели и потому — логарифма числа значений. Мост между «сколько даёт контекст»
    и «сколько различимых ответов»: никакой предиктор не выигрывает больше `log|Y|`. -/
theorem mutualGap_le_log_card {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (p : X × Y → ℝ)
    (hp : ∀ z, 0 < p z) (hsum : ∑ z, p z = 1) :
    mutualGap p ≤ Real.log (Fintype.card Y) := by
  classical
  have hdec := mutualGap_decomp p hp
  have hj := joint_entropy_ge_marginal p hp hsum
  have hm2pos : ∀ y, 0 ≤ marg2 p y := fun y =>
    Finset.sum_nonneg fun x _ => (hp (x, y)).le
  have hm2sum : ∑ y, marg2 p y = 1 := by
    simp only [marg2]
    rw [Finset.sum_comm]
    simpa [Fintype.sum_prod_type] using hsum
  have hH := Hagi.Prelude.sum_negMulLog_le_log_card (marg2 p) hm2pos hm2sum
  have hneg : (∑ y, Real.negMulLog (marg2 p y)) = -∑ y, marg2 p y * Real.log (marg2 p y) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold Real.negMulLog
    ring
  have hj' : (∑ z : X × Y, p z * Real.log (p z))
      ≤ ∑ x, marg1 p x * Real.log (marg1 p x) := by
    simpa [marg1] using hj
  have h1 : mutualGap p ≤ -∑ y, marg2 p y * Real.log (marg2 p y) := by
    rw [hdec]; linarith
  rw [hneg] at hH
  linarith

/-- Симметрия: зазор не меняется при перестановке координат. -/
theorem mutualGap_swap {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (p : X × Y → ℝ) (hp : ∀ z, 0 < p z) :
    mutualGap (fun z : Y × X => p (z.2, z.1)) = mutualGap p := by
  have hp' : ∀ z : Y × X, 0 < (fun z : Y × X => p (z.2, z.1)) z := fun z => hp (z.2, z.1)
  rw [mutualGap_decomp _ hp', mutualGap_decomp p hp]
  have e1 : marg1 (fun z : Y × X => p (z.2, z.1)) = marg2 p := by
    funext y; rfl
  have e2 : marg2 (fun z : Y × X => p (z.2, z.1)) = marg1 p := by
    funext x; rfl
  have e3 : (∑ z : Y × X, (fun z : Y × X => p (z.2, z.1)) z
        * Real.log ((fun z : Y × X => p (z.2, z.1)) z))
      = ∑ z : X × Y, p z * Real.log (p z) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  rw [e1, e2, e3]
  ring

/-- **Тот же потолок с другой стороны: `I ≤ log|X|`.** -/
theorem mutualGap_le_log_card_left {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (p : X × Y → ℝ)
    (hp : ∀ z, 0 < p z) (hsum : ∑ z, p z = 1) :
    mutualGap p ≤ Real.log (Fintype.card X) := by
  classical
  have hsum' : ∑ z : Y × X, p (z.2, z.1) = 1 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, ← Fintype.sum_prod_type]
    exact hsum
  have h := mutualGap_le_log_card (fun z : Y × X => p (z.2, z.1))
    (fun z => hp (z.2, z.1)) hsum'
  rwa [mutualGap_swap p hp] at h

end Hagi.Probability
