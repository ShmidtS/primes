import Mathlib.Tactic

/-!
# BypassBoost — маржинальный буст логита точного словаря вместо константы

Код добавляет `BYPASS_BOOST = 8` к логитам точного словаря S (optimal_lm.py,
`HAGI_BYPASS_BOOST`) — константа без вывода (DERIVED-CONFIG §5, HONEST-GAP).
Здесь выведена формула: для логитов `ℓ : V → ℝ` и `S ⊆ V` после буста `ℓ + β·1_S`
масса softmax на S равна `Z_S·e^β / (Z_S·e^β + Z_{¬S})`, где `Z_S = Σ_{i∈S} e^{ℓ_i}`,
`Z_{¬S} = Σ_{i∉S} e^{ℓ_i}`. Поэтому:
* `prob_S_boost` — замкнутое выражение вероятности словаря после буста;
* `boost_for_target` — буст, дающий ровно `P(S) = 1 − ε`, —
  `β* = ln(ε·Z_{¬S} / ((1−ε)·Z_S))`, при `β = β*` ровно `P(S) = 1 − ε`;
* `boost_nonneg_iff` — `β* ≥ 0` ⇔ `ε·Z_S ≤ (1−ε)·Z_{¬S}`: буст нужен только когда
  масса вне словаря велика; при «хорошем» словаре `β* < 0` и буст вредит;
* `prob_S_strictMono` — `P(S)` строго возрастает по β (значит β* — минимальный буст под цель `≥ 1−ε`) при `Z_S > 0 ∧ Z_{¬S} > 0`.
-/

set_option relaxedAutoImplicit false
set_option linter.style.header false

namespace Hagi.Unified.BypassBoost

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Масса softmax на множестве `A` при логитах `ℓ`. -/
noncomputable def mass (ℓ : V → ℝ) (A : Finset V) : ℝ := ∑ i ∈ A, Real.exp (ℓ i)

/-- Вероятность словаря `S` после буста `β` на элементах `S`. -/
noncomputable def probS (ℓ : V → ℝ) (S : Finset V) (β : ℝ) : ℝ :=
  mass (fun i => ℓ i + if i ∈ S then β else 0) S
    / mass (fun i => ℓ i + if i ∈ S then β else 0) Finset.univ

omit [Fintype V] in
theorem mass_boost_split (ℓ : V → ℝ) (S : Finset V) (β : ℝ) :
    mass (fun i => ℓ i + if i ∈ S then β else 0) S = Real.exp β * mass ℓ S := by
  unfold mass
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  show Real.exp (ℓ i + if i ∈ S then β else 0) = Real.exp β * Real.exp (ℓ i)
  simp only [hi, ↓reduceIte, add_comm, Real.exp_add]

theorem mass_boost_compl (ℓ : V → ℝ) (S : Finset V) (β : ℝ) :
    mass (fun i => ℓ i + if i ∈ S then β else 0) Sᶜ = mass ℓ Sᶜ := by
  unfold mass
  refine Finset.sum_congr rfl fun i hi => ?_
  show Real.exp (ℓ i + if i ∈ S then β else 0) = Real.exp (ℓ i)
  have hi' : ¬ i ∈ S := Finset.mem_compl.mp hi
  simp only [hi', ↓reduceIte, add_zero]

theorem mass_univ_split (ℓ : V → ℝ) (S : Finset V) (β : ℝ) :
    mass (fun i => ℓ i + if i ∈ S then β else 0) Finset.univ
      = Real.exp β * mass ℓ S + mass ℓ Sᶜ := by
  have hd : Disjoint S Sᶜ := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb hab
    subst hab
    exact absurd ha (Finset.mem_compl.mp hb)
  have h : ∀ (f : V → ℝ), ∑ i ∈ S ∪ Sᶜ, f i = ∑ i ∈ S, f i + ∑ i ∈ Sᶜ, f i :=
    fun f => Finset.sum_union hd
  unfold mass
  rw [← Finset.union_compl S, h]
  change mass (fun i => ℓ i + if i ∈ S then β else 0) S
    + mass (fun i => ℓ i + if i ∈ S then β else 0) Sᶜ = _
  rw [mass_boost_split, mass_boost_compl]
  rfl

/-- **Замкнутая форма вероятности словаря после буста.** -/
theorem prob_S_boost (ℓ : V → ℝ) (S : Finset V) (β : ℝ) :
    probS ℓ S β = Real.exp β * mass ℓ S / (Real.exp β * mass ℓ S + mass ℓ Sᶜ) := by
  unfold probS
  rw [mass_univ_split, mass_boost_split]

/-- **Минимальный буст под цель `P(S) = 1 − ε`**: `β* = ln((1−ε)·Z_{¬S}/(ε·Z_S))`. -/
noncomputable def boostFor (ℓ : V → ℝ) (S : Finset V) (ε : ℝ) : ℝ :=
  Real.log ((1 - ε) * mass ℓ Sᶜ / (ε * mass ℓ S))

theorem boost_for_target (ℓ : V → ℝ) (S : Finset V) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1) (hS : 0 < mass ℓ S) (hC : 0 < mass ℓ Sᶜ) :
    probS ℓ S (boostFor ℓ S ε) = 1 - ε := by
  rw [prob_S_boost, boostFor, Real.exp_log (by positivity : (0:ℝ) < (1 - ε) * mass ℓ Sᶜ / (ε * mass ℓ S))]
  have hS0 : mass ℓ S ≠ 0 := hS.ne'
  have hC0 : mass ℓ Sᶜ ≠ 0 := hC.ne'
  have hε0 : (1 - ε) ≠ 0 := by linarith
  field_simp
  ring

/-- **Буст нужен только при большой массе вне словаря**: `β* ≥ 0 ⇔ ε·Z_S ≤ (1−ε)·Z_{¬S}`. -/
theorem boost_nonneg_iff (ℓ : V → ℝ) (S : Finset V) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1) (hS : 0 < mass ℓ S) (hC : 0 < mass ℓ Sᶜ) :
    0 ≤ boostFor ℓ S ε ↔ ε * mass ℓ S ≤ (1 - ε) * mass ℓ Sᶜ := by
  have hε' : (0 : ℝ) < ε * mass ℓ S := mul_pos hε hS
  have hpos : (0 : ℝ) < (1 - ε) * mass ℓ Sᶜ / (ε * mass ℓ S) := by positivity
  rw [boostFor, Real.log_nonneg_iff hpos, le_div_iff₀ hε']
  constructor <;> intro h <;> simpa using h

/-- **Монотонность**: при `Z_S > 0`, `Z_{¬S} > 0` вероятность словаря строго возрастает по β. -/
theorem prob_S_strictMono (ℓ : V → ℝ) (S : Finset V)
    (hS : 0 < mass ℓ S) (hC : 0 < mass ℓ Sᶜ) :
    StrictMono (probS ℓ S) := by
  intro a b hab
  rw [prob_S_boost ℓ S a, prob_S_boost ℓ S b]
  have hea : (0:ℝ) < Real.exp a := Real.exp_pos a
  have heb : (0:ℝ) < Real.exp b := Real.exp_pos b
  have hmono : Real.exp a < Real.exp b := Real.exp_strictMono hab
  have key : Real.exp a * mass ℓ S * mass ℓ Sᶜ < Real.exp b * mass ℓ S * mass ℓ Sᶜ := by
    have h1 : mass ℓ S * Real.exp a < mass ℓ S * Real.exp b := mul_lt_mul_of_pos_left hmono hS
    have h2 : Real.exp a * mass ℓ S < Real.exp b * mass ℓ S := by simpa [mul_comm] using h1
    exact mul_lt_mul_of_pos_right h2 hC
  have hsa : (0:ℝ) < Real.exp a * mass ℓ S + mass ℓ Sᶜ := by positivity
  have hsb : (0:ℝ) < Real.exp b * mass ℓ S + mass ℓ Sᶜ := by positivity
  rw [div_lt_div_iff₀ hsa hsb]
  nlinarith [key]

end Hagi.Unified.BypassBoost
