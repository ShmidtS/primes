import Hagi.Probability.PiIndependence

/-!
# BernoulliWitness — процесс-свидетель на конечном кубе

Четыре вероятностные предпосылки `h_emp_01 / h_emp_meas / h_emp_p / h_emp_indep`
(`ConditionalSuccess.lean:199-204`, `GrowthBridge`, `MasterHAGI`) — условия на
произвольный процесс `S : ℕ → Ω → ℝ`. Свидетель — конкретный процесс, для которого
они доказаны: `bernProc n c t` — индикатор координаты `t` куба `Fin n → Bool` под
произведением мер `Ber(true, false, p)`, после `n` — константа `c`.

`success_count_witness`: для любого `p0 ≤ p` существует процесс со всеми четырьмя
свойствами (константа после `n` обязана быть `p`, раз предпосылка — `∀ t, p0 ≤ μ[S t]`).
Предпосылки теоремы `success_count_lower_p0` непротиворечивы (непустота).
Это НЕ снимает binder'ы из теорем: они остаются условиями на
произвольный процесс; свидетель лишь показывает, что условия не пусты.

Историческое замечание: этот свидетель построен на конечном кубе и вырожден после `n`.
Причина была не в Mathlib: произведение мер на счётном индексе есть (`Measure.infinitePi`),
и свидетель без вырождения построен в `Hagi.Probability.PiIndependence`
(`bernoulliProc`, `success_count_witness_nat`). Модуль сохранён как конечномерный вариант.
-/


namespace Hagi.Probability

open MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal

namespace Witness

variable {X : Type*}

/-! Step A (no measure): the process, membership in [0,1], measurability, and the
splitting identities for intersections and products over a filtered Finset. -/

/-- Indicators of the coordinates of the finite cube, indexed by all of ℕ; constant 0 past n. -/
def bernProc (n : ℕ) (c : ℝ) (t : ℕ) : (Fin n → Bool) → ℝ :=
  fun ω => if h : t < n then (if ω ⟨t, h⟩ then (1 : ℝ) else 0) else c

theorem bernProc_mem (n : ℕ) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) (ω : Fin n → Bool) :
    bernProc n c t ω ∈ Set.Icc (0 : ℝ) 1 := by
  unfold bernProc
  by_cases h : t < n
  · simp only [dite_eq_left h]; split <;> norm_num
  · simp only [dite_eq_right h]; exact hc

theorem bernProc_measurable (n : ℕ) (c : ℝ) (t : ℕ) : Measurable (bernProc n c t) :=
  Measurable.of_discrete

theorem bernProc_const (n : ℕ) (c : ℝ) {t : ℕ} (ht : ¬ t < n) (ω : Fin n → Bool) :
    bernProc n c t ω = c := by
  unfold bernProc; simp only [dite_eq_right ht]

theorem iInter_filter_split {ι : Type*} (T : Finset ι) (P : ι → Prop) [DecidablePred P]
    (f : ι → Set X) :
    ⋂ x ∈ T, f x = (⋂ x ∈ T.filter P, f x) ∩ ⋂ x ∈ T.filter (¬ P ·), f x := by
  ext a
  simp only [Set.mem_iInter, Set.mem_inter_iff, Finset.mem_filter]
  constructor
  · intro h; exact ⟨fun i hi => h i hi.1, fun i hi => h i hi.1⟩
  · rintro ⟨h1, h2⟩ i hi
    by_cases hP : P i
    · exact h1 i ⟨hi, hP⟩
    · exact h2 i ⟨hi, hP⟩

theorem prod_filter_split {ι : Type*} (T : Finset ι) (P : ι → Prop) [DecidablePred P]
    (a b : ι → ℝ) :
    ∏ x ∈ T, (if P x then a x else b x) =
      (∏ x ∈ T.filter P, a x) * ∏ x ∈ T.filter (¬ P ·), b x := by
  classical
  exact Finset.prod_apply_ite a b id

/-- Mean of a coordinate indicator on the cube equals p. -/
theorem cube_indicator_mean (n : ℕ) (p : unitInterval) (i : Fin n) :
    ∫ ω, (if ω i then (1 : ℝ) else 0) ∂(Measure.pi fun _ : Fin n => bernoulliMeasure true false p)
      = (p : ℝ) := by
  have key : ∫ ω, (if ω i then (1 : ℝ) else 0) ∂(Measure.pi fun _ : Fin n => bernoulliMeasure true
  false p)
      = ∫ b, (if b then (1:ℝ) else 0)
          ∂((Measure.pi fun _ : Fin n => bernoulliMeasure true false p).map (fun ω => ω i)) := by
    refine (integral_map (μ := Measure.pi fun _ : Fin n => bernoulliMeasure true false p)
      (φ := fun ω : Fin n → Bool => ω i) (f := fun b : Bool => if b then (1:ℝ) else 0)
      (measurable_pi_apply i).aemeasurable ?_).symm
    exact AEStronglyMeasurable.of_discrete
  rw [key, map_eval_pi _ i, bern_bool_mean]
/-- Mean of the witness process: p before n, 0 after. -/
theorem bernProc_mean (n : ℕ) (c : ℝ) (p : unitInterval) (t : ℕ) (ht : t < n) :
    ∫ ω, bernProc n c t ω ∂(Measure.pi fun _ : Fin n => bernoulliMeasure true false p)
      = (p : ℝ) := by
  have : bernProc n c t = fun ω => (if ω ⟨t, ht⟩ then (1 : ℝ) else 0) := by
    funext ω; simp only [bernProc, dif_pos ht]
  rw [this]; exact cube_indicator_mean n p ⟨t, ht⟩

variable (n : ℕ) (p : unitInterval)
/-- Coordinates through an injection, as indicators: independent. -/
theorem iIndepFun_coord_ind (n : ℕ) (p : unitInterval) {ι : Type*} (g : ι → Fin n)
    (hg : Function.Injective g) :
    iIndepFun (fun x : ι => fun ω : Fin n → Bool => if ω (g x) then (1 : ℝ) else 0)
      (Measure.pi fun _ : Fin n => bernoulliMeasure true false p) :=
  ((iIndepFun_eval_pi_fin (fun _ : Fin n => bernoulliMeasure true false p)).precomp hg).comp
    (fun _ => fun b : Bool => if b then (1 : ℝ) else 0) (fun x => Measurable.of_discrete)
/-- A finite-cylinder identity: for an independent family of coordinate indicators the
measure of an intersection of preimages is the product. -/
theorem coord_inter_preimage {ι : Type*} (g : ι → Fin n)
    (hg : Function.Injective g) (U : Finset ι) (A : ι → Set ℝ) (hA : ∀ x, MeasurableSet (A x)) :
    (Measure.pi fun _ : Fin n => bernoulliMeasure true false p)
        (⋂ x ∈ U, (fun ω : Fin n → Bool => if ω (g x) then (1 : ℝ) else 0) ⁻¹' A x)
      = ∏ x ∈ U, (Measure.pi fun _ : Fin n => bernoulliMeasure true false p)
          ((fun ω : Fin n → Bool => if ω (g x) then (1 : ℝ) else 0) ⁻¹' A x) :=
  (iIndepFun_coord_ind n p g hg).measure_inter_preimage_eq_mul U (fun x _ => hA x)

/-- Intersection over a Finset equals the intersection over its attached subtype. -/
theorem biInter_attach_eq {ι : Type*} (T : Finset ι) {X : Type*} (G : ι → Set X) :
    ⋂ t ∈ T, G t = ⋂ x ∈ T.attach, G x.val := by
  ext a
  simp only [Set.mem_iInter]
  constructor
  · intro h x _; exact h x.val x.property
  · intro h t ht; exact h ⟨t, ht⟩ (by simp)
/-- Intersection over the image of an injective map on a Finset, reindexed back. -/
theorem biInter_image_eq {ι κ : Type*} [DecidableEq κ] (T : Finset ι) (e : ι → κ)
    {X : Type*} (H : κ → Set X) :
    ⋂ y ∈ T.image e, H y = ⋂ t ∈ T, H (e t) := by
  ext a
  simp only [Set.mem_iInter, Finset.mem_image]
  constructor
  · intro h t ht; exact h (e t) ⟨t, ht, rfl⟩
  · intro h y hy
    obtain ⟨t, ht, rfl⟩ := hy
    exact h t ht

open Classical in
/-- The constant coordinate after n: its preimage is `univ` or `∅`. -/
theorem bernProc_const_preimage (n : ℕ) (c : ℝ) {t : ℕ} (ht : ¬ t < n) (A : Set ℝ) :
    bernProc n c t ⁻¹' A = if c ∈ A then univ else ∅ := by
  classical
  have hfun : bernProc n c t = fun _ => c := funext fun ω => bernProc_const n c ht ω
  rw [hfun]
  ext ω
  split
  · rename_i h; exact iff_of_true h (by simp)
  · rename_i h; exact iff_of_false h (by simp)

/-- The witness process on ℕ is independent: coordinates before n, constants after. -/
theorem bernProc_indep (n : ℕ) (c : ℝ) (p : unitInterval) :
    iIndepFun (bernProc n c) (Measure.pi fun _ : Fin n => bernoulliMeasure true false p) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro T sets hsets
  set μ := Measure.pi fun _ : Fin n => bernoulliMeasure true false p with hμ
  set T₁ := T.filter (· < n) with hT₁def
  set T₀ := T.filter (¬ · < n) with hT₀def
  set e : {t : ℕ // t < n} → Fin n := fun t => ⟨t.val, t.property⟩ with hedef
  have he : Function.Injective e := fun a b hab => Subtype.ext (congrArg Fin.val hab)
  set ind : Fin n → (Fin n → Bool) → ℝ :=
    fun i ω => if ω i then (1 : ℝ) else 0 with hind
  -- the cylinder before n
  have hT₁cyl : μ (⋂ t ∈ T₁, bernProc n c t ⁻¹' sets t)
      = ∏ t ∈ T₁, μ (bernProc n c t ⁻¹' sets t) := by
    set e' : T₁ → Fin n := fun y => ⟨y.val, (Finset.mem_filter.mp y.property).2⟩ with he'def
    have he' : Function.Injective e' := fun a b hab => Subtype.ext (congrArg Fin.val hab)
    -- the index type is ↥T₁; U = all of it
    have hkey := coord_inter_preimage n p e' he' Finset.univ (fun i => sets i.val)
      (fun i => hsets i.val (Finset.mem_filter.mp i.property).1)
    have hI : (⋂ x ∈ (Finset.univ : Finset ↥T₁), (ind (e' x)) ⁻¹' sets x.val)
        = ⋂ t ∈ T₁, bernProc n c t ⁻¹' sets t := by
      have hfun : ∀ y : ↥T₁, (ind (e' y)) ⁻¹' sets y.val = bernProc n c y.val ⁻¹' sets y.val := by
        intro y
        have hy' : y.val < n := (Finset.mem_filter.mp y.property).2
        congr 1
        ext ω
        simp only [ind, bernProc, dif_pos hy']
        rfl
      simp only [hfun]
      have hatt : T₁.attach = (Finset.univ : Finset ↥T₁) := by ext x; simp
      rw [← hatt]
      exact (biInter_attach_eq T₁ (fun t => bernProc n c t ⁻¹' sets t)).symm
    have hP : ∏ x : ↥T₁, μ ((ind (e' x)) ⁻¹' sets x.val)
        = ∏ t ∈ T₁, μ (bernProc n c t ⁻¹' sets t) := by
      rw [Finset.prod_subtype T₁ (fun _ => Iff.rfl) (fun t => μ (bernProc n c t ⁻¹' sets t))]
      refine Finset.prod_congr rfl fun y _ => ?_
      congr 1
      have hy' : y.val < n := (Finset.mem_filter.mp y.property).2
      congr 1
      ext ω
      simp only [ind, bernProc, dif_pos hy']
      rfl
    rw [← hP, ← hI]
    exact hkey
  -- split by the filter
  rw [iInter_filter_split T (· < n) (fun t => bernProc n c t ⁻¹' sets t),
    ← Finset.prod_filter_mul_prod_filter_not T (· < n) (fun t => μ (bernProc n c t ⁻¹' sets t))]
  by_cases h0 : ∀ t ∈ T₀, c ∈ sets t
  · -- all constants are univ: drop them
    have hT₀ : (⋂ t ∈ T₀, bernProc n c t ⁻¹' sets t) = univ := by
      refine Set.eq_univ_iff_forall.mpr fun ω => ?_
      simp only [Set.mem_iInter]
      intro t ht
      have ht' : ¬ t < n := (Finset.mem_filter.mp ht).2
      have := bernProc_const_preimage n c ht' (sets t)
      rw [this, if_pos (h0 t ht)]
      trivial
    have hprod₀ : ∏ t ∈ T₀, μ (bernProc n c t ⁻¹' sets t) = 1 := by
      refine Finset.prod_eq_one fun t ht => ?_
      have ht' : ¬ t < n := (Finset.mem_filter.mp ht).2
      rw [bernProc_const_preimage n c ht', if_pos (h0 t ht), measure_univ]
    rw [hT₀, Set.inter_univ, hprod₀, mul_one, hT₁cyl]
  · -- some constant is empty: both sides are 0
    push_neg at h0
    obtain ⟨t₀, ht₀, h0t⟩ := h0
    have ht₀T : t₀ ∈ T := (Finset.mem_filter.mp ht₀).1
    have ht₀' : ¬ t₀ < n := (Finset.mem_filter.mp ht₀).2
    have hz : μ (bernProc n c t₀ ⁻¹' sets t₀) = 0 := by
      rw [bernProc_const_preimage n c ht₀', if_neg h0t, measure_empty]
    have hempty : (⋂ t ∈ T, bernProc n c t ⁻¹' sets t) = ∅ := by
      have hsub : (⋂ t ∈ T, bernProc n c t ⁻¹' sets t) ⊆ bernProc n c t₀ ⁻¹' sets t₀ := by
        intro ω hω
        simp only [Set.mem_iInter] at hω
        exact hω t₀ ht₀T
      refine Set.eq_empty_of_subset_empty ?_
      rw [bernProc_const_preimage n c ht₀', if_neg h0t] at hsub
      exact hsub
    rw [← iInter_filter_split T (· < n) (fun t => bernProc n c t ⁻¹' sets t), hempty, measure_empty,
      Finset.prod_eq_zero ht₀ hz]
    ring


/-- The witness: every probabilistic premise of `success_count_lower_p0` holds for a
concrete process - coordinate indicators of the finite cube, the constant `p` past `n`
(the constant must be `p`: the premise is `∀ t, p0 ≤ μ[S t]`). Nonvacuity of the
theorem: the four h_emp binders are consistent. -/
theorem success_count_witness (n : ℕ) (hn : 0 < n) (p : unitInterval) (p0 : ℝ)
    (hp0 : p0 ≤ (p : ℝ)) :
    ∃ Sc : ℕ → (Fin n → Bool) → ℝ,
      (∀ t, Measurable (Sc t)) ∧ (∀ t ω, Sc t ω ∈ Set.Icc 0 1) ∧
      iIndepFun Sc (Measure.pi fun _ : Fin n => bernoulliMeasure true false p) ∧
      ∀ t, p0 ≤ ∫ ω, Sc t ω ∂(Measure.pi fun _ : Fin n => bernoulliMeasure true false p) := by
  refine ⟨bernProc n (p : ℝ), fun t => bernProc_measurable n _ _,
    fun t ω => bernProc_mem n ⟨p.property.1, p.property.2⟩ t ω, bernProc_indep n _ p, ?_⟩
  intro t
  by_cases ht : t < n
  · rw [bernProc_mean n _ p t ht]; exact hp0
  · have hconst : bernProc n (p : ℝ) t = fun _ => (p : ℝ) := by
      funext ω; exact bernProc_const n _ ht ω
    rw [hconst]
    simp
    exact hp0

end Witness
