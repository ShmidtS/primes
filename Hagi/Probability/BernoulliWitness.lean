import Hagi.Probability.PiIndependence

/-!
# BernoulliWitness — процесс-свидетель на конечном кубе: всё, кроме независимости

Четыре вероятностные предпосылки `h_emp_01 / h_emp_meas / h_emp_p / h_emp_indep`
(`ConditionalSuccess.lean:199-204`, `GrowthBridge`, `MasterHAGI`) — условия на
произвольный процесс `S : ℕ → Ω → ℝ`. Свидетель — конкретный процесс, для которого
они доказаны. Здесь: `bernProc n t` — индикатор координаты `t` куба `Fin n → Bool`
под произведением мер `Ber(true, false, p)`, и после `n` — константа `0`.

Доказано: `bernProc_mem` (значения в `[0,1]`), `bernProc_measurable`, `bernProc_mean`
(среднее `p` до `n`), `iIndepFun_coord_ind` (индикаторы координат через инъекцию
независимы — из `iIndepFun_eval_pi_fin` через `precomp` и `comp`), `coord_inter_preimage`
(мера пересечения прообразов = произведение мер). Два комбинаторных моста
`iInter_filter_split`, `biInter_attach_eq`, `biInter_image_eq`.

НЕ доказано: `iIndepFun (bernProc n) μ` для процесса на `ℕ` — сборка этих кирпичей
через подтип `{t // t < n}` не завершена (зависимые пары в переиндексации). Пока
свидетель не собран, ни один binder не снят.
-/

namespace Hagi.Probability

open MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal

namespace Witness

variable {X : Type*}

/-! Step A (no measure): the process, membership in [0,1], measurability, and the
splitting identities for intersections and products over a filtered Finset. -/

/-- Indicators of the coordinates of the finite cube, indexed by all of ℕ; constant 0 past n. -/
def bernProc (n : ℕ) (t : ℕ) : (Fin n → Bool) → ℝ :=
  fun ω => if h : t < n then (if ω ⟨t, h⟩ then (1 : ℝ) else 0) else 0

theorem bernProc_mem (n : ℕ) (t : ℕ) (ω : Fin n → Bool) : bernProc n t ω ∈ Set.Icc (0 : ℝ) 1 := by
  unfold bernProc
  by_cases h : t < n
  · simp only [dite_eq_left h]; split <;> norm_num
  · simp only [dite_eq_right h]; norm_num

theorem bernProc_measurable (n : ℕ) (t : ℕ) : Measurable (bernProc n t) :=
  Measurable.of_discrete

theorem bernProc_const (n : ℕ) {t : ℕ} (ht : ¬ t < n) (ω : Fin n → Bool) : bernProc n t ω = 0 := by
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
theorem bernProc_mean (n : ℕ) (p : unitInterval) (t : ℕ) (ht : t < n) :
    ∫ ω, bernProc n t ω ∂(Measure.pi fun _ : Fin n => bernoulliMeasure true false p) = (p : ℝ) := by
  have : bernProc n t = fun ω => (if ω ⟨t, ht⟩ then (1 : ℝ) else 0) := by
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
theorem coord_inter_preimage (p := p) {ι : Type*} (g : ι → Fin n)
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
end Witness

end Hagi.Probability
