import Mathlib.Tactic
import Hagi.State.CanonicalTrainState

/-!
# CeLedgerRel — CE-гейт не связан с бухгалтерским телескопом (отрицательный результат)

`UnifiedCapstone.ce_ledger_rel` по умолчанию `none`. Здесь доказано, что слот и
не может быть заполнен без дополнительных посылок: CE-гейт оперирует наблюдениями,
зависящими только от модели (`ce_obs s := s.core.model`), тогда как
`fullObjective = energy + bufferNorm` включает оптимизаторские буферы `(m, v)`.
Существует пара состояний с **равными** CE-наблюдениями, на которой
`fullObjective` строго растёт. Поэтому никакой предикат только на `ce_obs`
не имплицирует спуск `fullObjective`.
-/

namespace Hagi.State.CeLedgerRel

open Hagi.State

variable {n a e q r c k : ℕ}

/-- CE-наблюдение шага — только модель (веса/адаптеры/версия). -/
def ce_obs (s : CanonicalTrainState n a e q r c k) : ModelState n a := s.core.model

/-- Буферы оптимизатора не входят в CE-наблюдение. -/
theorem ce_obs_buffer_blind (s : CanonicalTrainState n a e q r c k) (m : Fin n → ℝ) :
    ce_obs { s with core.opt.m := m } = ce_obs s := rfl

/-- Рост модуля momentum-буфера не уменьшает `fullObjective`. -/
theorem fullObjective_buffer_up (s : CanonicalTrainState n a e q r c k) (m : Fin n → ℝ)
    (hm : ∀ i, |s.core.opt.m i| ≤ |m i|) :
    fullObjective s ≤ fullObjective { s with core.opt.m := m } := by
  unfold fullObjective bufferNorm
  have h1 : (∑ i, |s.core.opt.m i|) ≤ ∑ i, |m i| :=
    Finset.sum_le_sum fun i _ => hm i
  have he : energy { s with core.opt.m := m }.core = energy s.core := rfl
  have hv : (∑ i, |{ s with core.opt.m := m }.core.opt.v i|) = ∑ i, |s.core.opt.v i| := rfl
  rw [he, hv]
  linarith

/-- Нулевое состояние: все веса, буферы, ресурсы — нули. -/
def zeroState {n a e q r c k : ℕ} : CanonicalTrainState n a e q r c k :=
  { core :=
      { model := ⟨0, 0, 0⟩, opt := ⟨0, 0, 0⟩,
        mem := ⟨(0 : Matrix (Fin r) (Fin c) ℝ), 0, 0⟩,
        res := ⟨0, 0, 0, 0⟩, saf := ⟨0, 0, ∅⟩, qual := 0 },
    router := (fun _ => 0), quant := (fun _ => 0), trust := 0 }

theorem bufferNorm_zero : bufferNorm (zeroState : CanonicalTrainState n a e q r c k) = 0 := by
  simp [bufferNorm, zeroState]

theorem energy_zero : energy (zeroState : CanonicalTrainState n a e q r c k).core = 0 := by
  simp [energy, zeroState]

/-- **Отрицательный результат**: существует пара состояний с **равными**
CE-наблюдениями, на которой `fullObjective` строго растёт. -/
theorem ce_gate_no_ledger_implication (n : ℕ) (hn : 0 < n) :
    ∃ s s' : CanonicalTrainState n 0 0 0 0 0 0,
      ce_obs s' = ce_obs s ∧ fullObjective s < fullObjective s' := by
  let s : CanonicalTrainState n 0 0 0 0 0 0 := zeroState
  let s' := { s with core.opt.m := fun _ => (1 : ℝ) }
  refine ⟨s, s', rfl, ?_⟩
  have h1 : bufferNorm s = 0 := bufferNorm_zero
  have h2 : bufferNorm s' = (n : ℝ) := by
    simp [bufferNorm, s, s', zeroState]
  unfold fullObjective
  have he : energy s'.core = energy s.core := rfl
  rw [he, energy_zero, h1, h2]
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  linarith

/-- Следствие: для любого рефлексивного `G` на CE-наблюдениях найдётся контрпара. -/
theorem no_ce_predicate_implies_full_descent (n : ℕ) (hn : 0 < n)
    (G : ModelState n 0 → ModelState n 0 → Prop) (hG : ∀ x, G x x) :
    ¬ (∀ s s' : CanonicalTrainState n 0 0 0 0 0 0,
        G (ce_obs s) (ce_obs s') → fullObjective s' ≤ fullObjective s) := by
  intro h
  obtain ⟨s, s', hobs, hlt⟩ := ce_gate_no_ledger_implication n hn
  have := h s s' (hobs ▸ hG (ce_obs s))
  linarith


/-! ### Позитивное замыкание: `BennettLyapunovDualTrust`
Отрицательный результат выше говорит, что CE-гейт *сам по себе* не контролирует буфер.
`DualTrust` (AutoHAGI v4, `co_inventions.py`) добавляет замкнутый демпфер буфера
`β = min(1, √((‖m‖² + ΔE/(2λ))/‖m_raw‖²))` после каждого сертифицированного падения
энергии `ΔE ≥ 0` — тогда `Φ = E + λ‖m‖²` строго убывает **без зажима шага**. -/

/-- **DualTrust (L2)**: если энергия упала на `ΔE ≥ 0`, `λ > 0`, и буфер после шага
`m_raw` масштабируется в `m' = β·m_raw`, где `β = min(1, √((‖m‖² + ΔE/(2λ))/‖m_raw‖²))`
(при `‖m_raw‖² = 0` берём `β = 1`), то
`Φ' − Φ = (E' + λ‖m'‖²) − (E + λ‖m‖²) ≤ −ΔE/2 ≤ 0` при любом `‖m_raw‖` (любом
скачке градиента) и любом `η`. -/
theorem dual_trust_damp_l2 {n : ℕ} (E ΔE lam : ℝ) (_hΔ0 : 0 ≤ ΔE) (hlam : 0 < lam)
    (m mraw : Fin n → ℝ) (β : ℝ)
    (hβ : β ^ 2 * ∑ i, mraw i ^ 2 ≤ ∑ i, m i ^ 2 + ΔE / (2 * lam)) :
    (E - ΔE + lam * ∑ i, (β * mraw i) ^ 2) - (E + lam * ∑ i, m i ^ 2) ≤ -ΔE / 2 := by
  have hnorm : (∑ i, (β * mraw i) ^ 2) = β ^ 2 * ∑ i, mraw i ^ 2 := by
    simp only [mul_pow]
    rw [Finset.mul_sum]
  rw [hnorm]
  have h1 : lam * (β ^ 2 * ∑ i, mraw i ^ 2) ≤ lam * (∑ i, m i ^ 2 + ΔE / (2 * lam)) :=
    mul_le_mul_of_nonneg_left hβ hlam.le
  have h2 : lam * (∑ i, m i ^ 2 + ΔE / (2 * lam)) = lam * ∑ i, m i ^ 2 + ΔE / 2 := by
    field_simp
  linarith

/-- **Ключевое свойство демпфера**: `β = min(1, √((S_m + ΔE/(2λ))/S_raw))` удовлетворяет
посылке `dual_trust_damp_l2` — либо корень `≤ 1` и `β²·S_raw = S_m + ΔE/(2λ)` точно
(буфер угрожает — тормозим), либо `β = 1` и `S_raw ≤ S_m + ΔE/(2λ)` (буфер не угрожает). -/
theorem dual_trust_beta_bound (S_m S_raw ΔE lam : ℝ) (hSm : 0 ≤ S_m) (hS : 0 ≤ S_raw) (hΔ0 : 0 ≤ ΔE) (hlam : 0 < lam) :
    (min 1 (Real.sqrt ((S_m + ΔE / (2 * lam)) / S_raw))) ^ 2 * S_raw ≤ S_m + ΔE / (2 * lam) := by
  by_cases hz : S_raw = 0
  · simp [hz]
    positivity
  have hpos : 0 < S_raw := lt_of_le_of_ne hS (Ne.symm hz)
  have hsqrt0 : 0 ≤ Real.sqrt ((S_m + ΔE / (2 * lam)) / S_raw) := Real.sqrt_nonneg _
  have hq : 0 ≤ (S_m + ΔE / (2 * lam)) / S_raw := by positivity
  have hsqrt2 : Real.sqrt ((S_m + ΔE / (2 * lam)) / S_raw) ^ 2 = (S_m + ΔE / (2 * lam)) / S_raw :=
    Real.sq_sqrt hq
  rcases le_total (Real.sqrt ((S_m + ΔE / (2 * lam)) / S_raw)) 1 with hc | hc
  · rw [min_eq_right hc, hsqrt2]
    exact le_of_eq (div_mul_cancel₀ _ (ne_of_gt hpos))
  · rw [min_eq_left hc]
    simp only [one_pow, one_mul]
    have hq1 : 1 ≤ (S_m + ΔE / (2 * lam)) / S_raw := Real.one_le_sqrt.1 hc
    calc S_raw = S_raw * 1 := (mul_one _).symm
      _ ≤ S_raw * ((S_m + ΔE / (2 * lam)) / S_raw) := mul_le_mul_of_nonneg_left hq1 hpos.le
      _ = S_m + ΔE / (2 * lam) := by rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hpos)]







/-- **DualTrust для `CanonicalTrainState` (L1-норма буфера, λ = 1)**: если энергия
упала на `ΔE ≥ 0`, буфер `v` не изменился, и новый буфер момента — `m' = β·m_raw` с
`β = min(1, (‖m‖₁ + ΔE/2)/‖m_raw‖₁)` (при `‖m_raw‖₁ = 0` — `β = 1`), то
`fullObjective s' + ΔE/2 ≤ fullObjective (s с энергией E' + ΔE)` — убывание минимум на `ΔE/2`, **без зажима шага**. -/
theorem dual_trust_damp_l1 {n a e q r c k : ℕ} (s : CanonicalTrainState n a e q r c k)
    (ΔE : ℝ) (_hΔ0 : 0 ≤ ΔE)
    (mraw : Fin n → ℝ) (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ : β * ∑ i, |mraw i| ≤ ∑ i, |s.core.opt.m i| + ΔE / 2) :
    energy { s with core := { s.core with opt := { s.core.opt with m := fun i => β * mraw i } } }.core +
      ∑ i, |{ s with core := { s.core with opt := { s.core.opt with m := fun i => β * mraw i } } }.core.opt.m i| +
      ∑ i, |{ s with core := { s.core with opt := { s.core.opt with m := fun i => β * mraw i } } }.core.opt.v i| +
      ΔE / 2 ≤
      energy { s with core := { s.core with opt := { s.core.opt with m := fun i => β * mraw i } } }.core + ΔE +
      ∑ i, |s.core.opt.m i| + ∑ i, |s.core.opt.v i| := by
  have hnorm : (∑ i, |{ s with core := { s.core with opt := { s.core.opt with m := fun i => β * mraw i } } }.core.opt.m i|) =
      β * ∑ i, |mraw i| := by
    simp only [abs_mul, abs_of_nonneg hβ0]
    rw [Finset.mul_sum]
  have hv : (∑ i, |{ s with core := { s.core with opt := { s.core.opt with m := fun i => β * mraw i } } }.core.opt.v i|) =
      ∑ i, |s.core.opt.v i| := rfl
  rw [hnorm, hv]
  linarith

/-- **L1-демпфер удовлетворяет посылке `dual_trust_damp_l1`**: `β = min(1, (S_m + ΔE/2)/S_raw)`. -/
theorem dual_trust_beta_bound_l1 (S_m S_raw ΔE : ℝ) (hSm : 0 ≤ S_m) (hS : 0 ≤ S_raw) (hΔ0 : 0 ≤ ΔE) :
    min 1 ((S_m + ΔE / 2) / S_raw) * S_raw ≤ S_m + ΔE / 2 := by
  by_cases hz : S_raw = 0
  · simp [hz]
    linarith
  have hpos : 0 < S_raw := lt_of_le_of_ne hS (Ne.symm hz)
  rcases le_total ((S_m + ΔE / 2) / S_raw) 1 with hc | hc
  · rw [min_eq_right hc]
    exact le_of_eq (div_mul_cancel₀ _ (ne_of_gt hpos))
  · rw [min_eq_left hc]
    simp only [one_mul]
    calc S_raw = S_raw * 1 := (mul_one _).symm
      _ ≤ S_raw * ((S_m + ΔE / 2) / S_raw) := mul_le_mul_of_nonneg_left hc hpos.le
      _ = S_m + ΔE / 2 := by rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hpos)]

end Hagi.State.CeLedgerRel
