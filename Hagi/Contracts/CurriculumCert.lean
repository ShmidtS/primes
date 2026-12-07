/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Contracts.ComputeToQuality
import Mathlib.Tactic

set_option linter.style.header false

/-!
# Curriculum certificates: phase accounting and dependency chains

The training-curriculum beat: does data ORDERING
provably matter?  The honest answer has two halves, both landed as
theorems:

* ORDER-FREE (the negative result, stated precisely): within
  phase-rate accounting — a fixed two-phase schedule where each phase
  is an interval of certified steps with its OWN uniform drop
  (per-phase descent-rate premise on the carrier's interface,
  composed exactly `steps_to_quality` does per phase) — the
  total bound is the SYMMETRIC sum `n₁·d₁ + n₂·d₂` and the idealized
  total `curriculumTotal Δ₁ Δ₂ d₁ d₂ = Δ₁/d₁ + Δ₂/d₂` commutes
  (`curriculumTotal_comm`).  The certificate cannot distinguish the
  phase orders (`curriculum_phase_accounting_swap`): ordering per se
  is NOT certified to matter in the sum decomposition.

* DEPENDENCY-ORDERED (where order IS constitutive): the one honest
  mechanism is the warm-up premise — a later phase's rate may be
  certified only GIVEN an earlier phase's endpoint (e.g. margin
   conditions unlocked at quality `q₁`).  `curriculum_
  dependency_chain` carries phase 2's drop premise as a CONDITIONAL
  (`objective (t n₁) ≤ q₁ → d₂ ≤ drop`), the phase-1 certificate
  discharges it, and phase 2 telescopes from its OWN endpoint (gap
  premise at `t n₁`, not `t 0`).  The REVERSED order is not slower —
  it is UNCERTIFIED: the conditional premise has no discharged
  antecedent.  The certification, not optimality, is the content.

Carriers (all landed, CITED not re-proved)
`Hagi.Model.CEDescent` (the descent rate: at the safe step the
certified drop is exactly `2·A²/R²` per `ceOneHot_safeStep_le_
residual` — no constant is baked in here) `Hagi.Cert.CertStepGen`
(the drop field + `trajectory_telescope_gen`)
`Hagi.Contracts.ComputeToQuality` (`steps_to_quality`,
`budget_telescope_gen`).

Honest scope: fixed two-phase schedule (no adaptive curriculum
selection: the 2-phase form carries the whole content);
deterministic descent premises only (the interface); no claim
that certified ⇒ empirically better; numbers live in the numeric
`Anchor` lemmas only.
-/

set_option linter.style.header false

namespace Hagi.Contracts.CurriculumCert

variable {S TaskId : Type*}
variable (M : Hagi.Cert.SystemMetrics S TaskId) (obl : Hagi.Cert.StepObligations TaskId)

/-! ## The idealized two-phase total (order-free bookkeeping) -/

/-- **Curriculum total** — the idealized per-phase minimal-witness
bookkeeping functional: phase i contributes `Δᵢ/dᵢ` (its gap over its
uniform certified drop `totalComputeProduct` shape per
phase). -/
noncomputable def curriculumTotal (Δ₁ Δ₂ d₁ d₂ : ℝ) : ℝ := Δ₁ / d₁ + Δ₂ / d₂

/-- **The order-free negative result, exact form**: the idealized
two-phase total COMMUTES — `curriculumTotal Δ₁ Δ₂ d₁ d₂ =
curriculumTotal Δ₂ Δ₁ d₂ d₁`. Within the sum decomposition, nothing
distinguishes the phase order: the certificate value of a curriculum
schedule is symmetric (the honest limit of phase-rate accounting). -/
theorem curriculumTotal_comm (Δ₁ Δ₂ d₁ d₂ : ℝ) :
    curriculumTotal Δ₁ Δ₂ d₁ d₂ = curriculumTotal Δ₂ Δ₁ d₂ d₁ := by
  unfold curriculumTotal; ring

/-! ## MAIN 1: phase-rate accounting (order-free) -/

/-- **MAIN 1 — curriculum phase accounting**: a mixed two-phase
curriculum on ONE trajectory (phase 1 = certified steps [0, n₁) with
uniform drop `d₁`; phase 2 = steps [n₁, n₁+n₂) with uniform drop `d₂`)
closes the total gap in the SUM of the per-phase drops: with
`Δ₀ = objective (t 0) − ε ≤ n₁·d₁ + n₂·d₂`, the quality floor is met
after `n₁+n₂` steps. The bound is the symmetric sum — see
`curriculum_phase_accounting_swap` for what that does and does NOT
say about ordering. -/
theorem curriculum_phase_accounting (deltaLevel : S → ℝ)
    (ε d₁ d₂ : ℝ) (n₁ n₂ : ℕ) (t : ℕ → S)
    (steps : ∀ j : ℕ, Hagi.Cert.CertStepGen M obl deltaLevel (t j) (t (j + 1)))
    (hd1 : ∀ j ∈ Finset.range n₁, d₁ ≤ (steps j).drop)
    (hd2 : ∀ j ∈ Finset.range n₂, d₂ ≤ (steps (n₁ + j)).drop)
    (hgap : M.objective (t 0) - ε ≤ n₁ * d₁ + n₂ * d₂) :
    M.objective (t (n₁ + n₂)) ≤ ε := by
  have htel := Hagi.Cert.trajectory_telescope_gen M obl deltaLevel (n₁ + n₂) t steps
  rw [Finset.sum_range_add (fun j => (steps j).drop) n₁ n₂] at htel
  have h1 : n₁ * d₁ ≤ ∑ j ∈ Finset.range n₁, (steps j).drop := by
    calc n₁ * d₁ = ∑ _j ∈ Finset.range n₁, d₁ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range n₁, (steps j).drop := Finset.sum_le_sum hd1
  have h2 : n₂ * d₂ ≤ ∑ j ∈ Finset.range n₂, (steps (n₁ + j)).drop := by
    calc n₂ * d₂ = ∑ _j ∈ Finset.range n₂, d₂ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range n₂, (steps (n₁ + j)).drop := Finset.sum_le_sum hd2
  linarith

/-- **MAIN 1, swap corollary — the honest order-free statement**: the
SAME conclusion holds for the phase-swapped schedule (the `d₂`-steps
first, `n₂` of them, then `n₁` steps of `d₁`) under the swapped
interval premises. The certificate cannot distinguish the two orders:
phase-rate accounting is provably SYMMETRIC — ordering per se is NOT
certified to matter within the sum decomposition (the negative result
of this beat, stated as a theorem rather than hidden). -/
theorem curriculum_phase_accounting_swap (deltaLevel : S → ℝ)
    (ε d₁ d₂ : ℝ) (n₁ n₂ : ℕ) (t : ℕ → S)
    (steps : ∀ j : ℕ, Hagi.Cert.CertStepGen M obl deltaLevel (t j) (t (j + 1)))
    (hd2' : ∀ j ∈ Finset.range n₂, d₂ ≤ (steps j).drop)
    (hd1' : ∀ j ∈ Finset.range n₁, d₁ ≤ (steps (n₂ + j)).drop)
    (hgap : M.objective (t 0) - ε ≤ n₂ * d₂ + n₁ * d₁) :
    M.objective (t (n₂ + n₁)) ≤ ε :=
  curriculum_phase_accounting M obl deltaLevel ε d₂ d₁ n₂ n₁ t steps hd2' hd1' hgap

/-! ## MAIN 2: the dependency chain (where order IS constitutive) -/

/-- **MAIN 2 — curriculum dependency chain**: the dependency-ordered
two-phase certificate. Phase 1 has the UNCONDITIONAL rate `d₁` and
closes to the intermediate gate `q₁` (`objective (t 0) − q₁ ≤ n₁·d₁`
⟹ `objective (t n₁) ≤ q₁` `steps_to_quality`). Phase 2's
rate `d₂` is the phase-conditional value `d₂(q₁)` — its drop premise
is certified ONLY UNDER the phase-1 endpoint (`hd2` is a CONDITIONAL
premise: `objective (t n₁) ≤ q₁ → d₂ ≤ drop_j`; the warm-up reading:
e.g. margin conditions unlocked at quality q₁). The chain
closes by construction: the phase-1 certificate DISCHARGES the
condition, and phase 2 telescopes from its OWN endpoint (the gap
premise is `objective (t n₁) − ε ≤ n₂·d₂`, measured at the phase-1
output, not at `t 0` — the chain bookkeeping).

Honest scope: the REVERSED order is not slower — it is UNCERTIFIED:
with phases reversed the conditional premise has no discharged
antecedent (nothing certifies `objective ≤ q₁` at the new phase
boundary). The certification, not optimality, is the content; the
idealized dependency total `Δ₁/d₁ + Δ₂/d₂(q₁)` is NOT symmetric
against `curriculumTotal_comm`'s — the second term is evaluated at
the achieved quality. -/
theorem curriculum_dependency_chain (deltaLevel : S → ℝ)
    (ε q₁ d₁ d₂ : ℝ) (n₁ n₂ : ℕ) (t : ℕ → S)
    (steps : ∀ j : ℕ, Hagi.Cert.CertStepGen M obl deltaLevel (t j) (t (j + 1)))
    (hd1 : ∀ j ∈ Finset.range n₁, d₁ ≤ (steps j).drop)
    (hgap1 : M.objective (t 0) - q₁ ≤ n₁ * d₁)
    (hd2 : ∀ j ∈ Finset.range n₂,
      M.objective (t n₁) ≤ q₁ → d₂ ≤ (steps (n₁ + j)).drop)
    (hgap2 : M.objective (t n₁) - ε ≤ n₂ * d₂) :
    M.objective (t n₁) ≤ q₁ ∧ M.objective (t (n₁ + n₂)) ≤ ε := by
  refine ⟨Hagi.Contracts.ComputeToQuality.steps_to_quality M obl deltaLevel
    q₁ d₁ n₁ t steps hd1 hgap1, ?_⟩
  exact Hagi.Contracts.ComputeToQuality.steps_to_quality M obl deltaLevel
    ε d₂ n₂ (fun j => t (n₁ + j)) (fun j => steps (n₁ + j))
    (fun j hj => hd2 j hj
      (Hagi.Contracts.ComputeToQuality.steps_to_quality M obl deltaLevel
        q₁ d₁ n₁ t steps hd1 hgap1)) hgap2

/-! ## The packaging certificate -/

/-- **MAIN 3 — the curriculum certificate** (three books
`compute_budget_certificate` shape): the dependency-ordered schedule
simultaneously closes the INTERMEDIATE gate (`objective (t n₁) ≤ q₁`),
the FINAL floor (`objective (t (n₁+n₂)) ≤ ε`, the chain), and the
compute ledger exactly (`budget (t (n₁+n₂)) = budget (t 0) −
(n₁+n₂)·W` `budget_telescope_gen` over the concatenated
schedule). One certificate, three books. -/
theorem curriculum_certificate (deltaLevel : S → ℝ)
    (ε q₁ d₁ d₂ W : ℝ) (n₁ n₂ : ℕ) (t : ℕ → S)
    (steps : ∀ j : ℕ, Hagi.Cert.CertStepGen M obl deltaLevel (t j) (t (j + 1)))
    (hd1 : ∀ j ∈ Finset.range n₁, d₁ ≤ (steps j).drop)
    (hgap1 : M.objective (t 0) - q₁ ≤ n₁ * d₁)
    (hd2 : ∀ j ∈ Finset.range n₂,
      M.objective (t n₁) ≤ q₁ → d₂ ≤ (steps (n₁ + j)).drop)
    (hgap2 : M.objective (t n₁) - ε ≤ n₂ * d₂)
    (hW : ∀ j ∈ Finset.range (n₁ + n₂), (steps j).budgetSpend = W) :
    M.objective (t n₁) ≤ q₁
      ∧ M.objective (t (n₁ + n₂)) ≤ ε
      ∧ M.budget (t (n₁ + n₂)) = M.budget (t 0) - (n₁ + n₂) * W := by
  refine ⟨(curriculum_dependency_chain M obl deltaLevel ε q₁ d₁ d₂ n₁ n₂ t
    steps hd1 hgap1 hd2 hgap2).1, ?_, ?_⟩
  · exact (curriculum_dependency_chain M obl deltaLevel ε q₁ d₁ d₂ n₁ n₂ t
      steps hd1 hgap1 hd2 hgap2).2
  · have hbt := Hagi.Contracts.ComputeToQuality.budget_telescope_gen M obl
      deltaLevel (n₁ + n₂) t steps
    rw [Finset.sum_congr rfl (fun j hj => hW j hj),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add] at hbt
    exact hbt

/-! ## Numeric anchors: Δ₁ = Δ₂ = 1, d₁ = 0.1, d₂ = 0.05 after q₁ -/

namespace Anchor

/-- The anchor curriculum total: with phase-1 gap 1 at rate 1/10 and
phase-2 gap 1 at the warm-up rate 1/20 (= 0.05, certified only after
q₁), the idealized total is 10 + 20 = 30 certified steps (norm_num). -/
theorem anchor_total : curriculumTotal 1 1 ((1 : ℝ) / 10) ((1 : ℝ) / 20) = 30 := by
  unfold curriculumTotal; norm_num

/-- The anchor, SWAPPED: the order-free accounting gives the SAME
number 30 with the phases exchanged — the symmetry of
`curriculumTotal_comm` at anchor values (norm_num). Note this is the
ACCOUNTING reading only: it does NOT certify the swapped schedule
under the dependency premise `d₂(q₁)` (that certificate does not
transfer — MAIN 2's honesty point). -/
theorem anchor_total_swap :
    curriculumTotal 1 1 ((1 : ℝ) / 20) ((1 : ℝ) / 10) = 30 := by
  unfold curriculumTotal; norm_num

end Anchor

section CurriculumKKT

/-- **ККТ-оптимум распределения шагов по доменам (CurriculumScheduler).** Для
`F(d) = Σ_i Δ_i/d_i` (выигрыш на шаг) при `Σ d_i = D`, `d_i > 0`, `Δ_i > 0`: минимум
достигается при `d_i ∝ √Δ_i` и равен `(Σ √Δ_i)²/D`. Нижняя граница — Коши–Буняковский:
`(Σ √Δ_i)² = (Σ (√Δ_i/√d_i)·√d_i)² ≤ (Σ Δ_i/d_i)·D`. Это обосновывает доли OR-Tools
(`{'D0': 1, 'D1': 3, …}`): домен с бо́льшим Δ_i получает `√Δ_i`-пропорционально больше шагов. -/
theorem curriculum_steps_kkt_lower (n : ℕ) (Δ d : Fin n → ℝ) (D : ℝ)
    (hΔ : ∀ i, 0 < Δ i) (hd : ∀ i, 0 < d i) (hsum : (∑ i, d i) = D) :
    (∑ i, Real.sqrt (Δ i)) ^ 2 ≤ (∑ i, Δ i / d i) * D := by
  have hsq : ∀ i, 0 < Real.sqrt (Δ i) * Real.sqrt (d i) := fun i => mul_pos (Real.sqrt_pos.2 (hΔ i)) (Real.sqrt_pos.2 (hd i))
  -- Коши–Буняковский: (Σ a_i b_i)² ≤ (Σ a_i²)(Σ b_i²), a_i = √Δ_i/√d_i, b_i = √d_i
  have hC := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun i => Real.sqrt (Δ i) / Real.sqrt (d i)) (fun i => Real.sqrt (d i))
  have ha : ∀ i, (Real.sqrt (Δ i) / Real.sqrt (d i)) ^ 2 = Δ i / d i := by
    intro i
    rw [div_pow, Real.sq_sqrt (hΔ i).le, Real.sq_sqrt (hd i).le]
  have hb : ∀ i, (Real.sqrt (d i)) ^ 2 = d i := fun i => Real.sq_sqrt (hd i).le
  have hab : ∀ i, (Real.sqrt (Δ i) / Real.sqrt (d i)) * Real.sqrt (d i) = Real.sqrt (Δ i) := by
    intro i
    rw [div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.2 (hd i)))]
  simp only [ha, hb, hab, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
    Fintype.card_fin] at hC
  rw [← hsum]
  nlinarith [hC]

/-- **Оптимум достигается при `d_i = D·√Δ_i/Σ√Δ_j`.** Тогда `Σ Δ_i/d_i = (Σ√Δ_i)²/D`. -/
theorem curriculum_steps_kkt_attained (n : ℕ) (Δ : Fin n → ℝ) (D : ℝ)
    (hΔ : ∀ i, 0 < Δ i) (hD : 0 < D) (hS : 0 < ∑ j, Real.sqrt (Δ j)) :
    let d : Fin n → ℝ := fun i => D * Real.sqrt (Δ i) / (∑ j, Real.sqrt (Δ j))
    (∑ i, d i) = D ∧ (∑ i, Δ i / d i) = (∑ i, Real.sqrt (Δ i)) ^ 2 / D := by
  intro d
  constructor
  · unfold d
    rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_cancel_right₀ _ (ne_of_gt hS)]
  · have hdi : ∀ i, 0 < d i := fun i => div_pos (mul_pos hD (Real.sqrt_pos.2 (hΔ i))) hS
    have h1 : ∀ i, Δ i / d i = Real.sqrt (Δ i) * (∑ j, Real.sqrt (Δ j)) / D := by
      intro i
      unfold d
      have hs : Real.sqrt (Δ i) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hΔ i))
      field_simp [ne_of_gt hD, hs, ne_of_gt hS]
      rw [Real.sq_sqrt (hΔ i).le]
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_div, ← Finset.sum_mul, div_eq_mul_inv]
    ring

/-- **Forgetting-aware dual bound (ККТ с ограничением забывания).** Задача: min `Σ Δ_i/d_i`
при `Σ d_i = D`, `Σ w_i d_i ≤ W` (w_i = ρ_i — коэффициент забывания домена, W ≤ 0.10·D).
Лагранжиан `L = ΣΔ/d + λ(Σd − D) + μ(Σw d − W)`; стационарность: `d_i = √(Δ_i/(λ+μw_i))`.
Для любых λ ≥ 0, μ ≥ 0 с `λD + μW > 0` верна двойственная нижняя граница
`F(d) ≥ (Σ √(Δ_i(λ+μw_i)))²/(λD + μW)` — Коши с `a_i = √(Δ_i/d_i)`, `b_i = √(v_i d_i)`, `v = λ+μw`.
При μ = 0, λ = 1 — 14j. Максимум по (λ, μ) — точное значение (сильная двойственность,
F выпукла). Домен с большим забыванием w_i получает долю `∝ √(Δ_i/(λ+μw_i))` — меньше. -/
theorem curriculum_forget_dual_bound (n : ℕ) (Δ d w : Fin n → ℝ) (D W lam mu : ℝ)
    (hΔ : ∀ i, 0 < Δ i) (hd : ∀ i, 0 < d i) (hw : ∀ i, 0 ≤ w i)
    (hD : 0 < D) (hW : 0 ≤ W) (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hsum : (∑ i, d i) = D) (hforget : (∑ i, w i * d i) ≤ W) :
    (∑ i, Real.sqrt (Δ i * (lam + mu * w i))) ^ 2
      ≤ (∑ i, Δ i / d i) * (lam * D + mu * W) := by
  have hv : ∀ i, 0 ≤ lam + mu * w i := fun i => add_nonneg hlam (mul_nonneg hmu (hw i))
  have hC := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun i => Real.sqrt (Δ i / d i)) (fun i => Real.sqrt ((lam + mu * w i) * d i))
  have ha : ∀ i, Real.sqrt (Δ i / d i) ^ 2 = Δ i / d i := fun i => Real.sq_sqrt (div_pos (hΔ i) (hd i)).le
  have hb : ∀ i, Real.sqrt ((lam + mu * w i) * d i) ^ 2 = (lam + mu * w i) * d i :=
    fun i => Real.sq_sqrt (mul_nonneg (hv i) (hd i).le)
  have hab : ∀ i, Real.sqrt (Δ i / d i) * Real.sqrt ((lam + mu * w i) * d i)
      = Real.sqrt (Δ i * (lam + mu * w i)) := by
    intro i
    rw [← Real.sqrt_mul (div_pos (hΔ i) (hd i)).le]
    congr 1
    field_simp [ne_of_gt (hd i)]
  simp only [ha, hb, hab] at hC
  have hsumw : (∑ i, (lam + mu * w i) * d i) = lam * D + mu * (∑ i, w i * d i) := by
    have hterm : ∀ i, (lam + mu * w i) * d i = lam * d i + mu * (w i * d i) := fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, ← Finset.mul_sum, hsum,
      ← Finset.mul_sum]
  rw [hsumw] at hC
  have hF : 0 ≤ ∑ i, Δ i / d i := Finset.sum_nonneg fun i _ => (div_pos (hΔ i) (hd i)).le
  refine hC.trans (mul_le_mul_of_nonneg_left ?_ hF)
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hforget hmu)

/-- **Forgetting probe: шум измерения скорости забывания.** Для домена i CE до/после D чужих
шагов измеряется с ошибкой ≤ ε (probe-batch, Clopper–Pearson 14n). Истинная скорость
`w = (CE_after − CE_before)/D`, измеренная `ŵ = (ĈE_after − ĈE_before)/D`; тогда
`|ŵ − w| ≤ 2ε/D` — при D ≥ 2ε/δ_w шум ≤ δ_w. Для 14m (Σ w d ≤ W) это даёт робастность:
при W ≥ Σ d·ŵ + 2ε/D·Σd ограничение забывания выполнено и для истинных w. -/
theorem forget_rate_noise_bound (CEb CEa ĈEb ĈEa D ε : ℝ)
    (hD : 0 < D) (hε : 0 ≤ ε) (hb : |ĈEb - CEb| ≤ ε) (ha : |ĈEa - CEa| ≤ ε) :
    |(ĈEa - ĈEb) / D - (CEa - CEb) / D| ≤ 2 * ε / D := by
  have h1 : (ĈEa - ĈEb) - (CEa - CEb) = (ĈEa - CEa) - (ĈEb - CEb) := by ring
  rw [← sub_div, h1, abs_div, abs_of_pos hD]
  have h2 : |(ĈEa - CEa) - (ĈEb - CEb)| ≤ 2 * ε :=
    calc |(ĈEa - CEa) - (ĈEb - CEb)| ≤ |ĈEa - CEa| + |ĈEb - CEb| := abs_sub _ _
      _ ≤ ε + ε := add_le_add ha hb
      _ = 2 * ε := by ring
  exact (div_le_div_of_nonneg_right h2 hD.le)

end CurriculumKKT



end Hagi.Contracts.CurriculumCert
