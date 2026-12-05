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

end Hagi.State.CeLedgerRel
