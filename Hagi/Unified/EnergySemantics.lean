import Hagi.State.StormTrajectory
import Hagi.Unified.PsiStorm
import Hagi.Unified.UnifiedCapstone

/-!
# Семантика `energy`: что именно спускают сертификаты спуска

`TrainState.energy` — сумма квадратов весов и адаптеров, **а не** ошибка на данных
(CE). Это значит: (1) теоремы, спускающие `fullObjective = energy + bufferNorm`,
говорят о норме весов и буферов, а не о качестве; (2) слот капстоуна
`UnifiedCapstone.dualTrustRel` меняет только буфер, веса не меняются, поэтому
`energy` на нём постоянна и любой сертификат с ним совместим лишь с нулевым спуском.

Положительная часть: STORM-результаты (`StormStep.storm_step_gen`, `PsiStorm`)
сформулированы над произвольной целевой функцией `E`, поэтому их законно
инстанцировать измеренным CE — там, где `fullObjective`-цепочка этого не позволяет.
-/

namespace Hagi.Unified.EnergySemantics

open Hagi.State
open Hagi.Unified

variable {n a e q r c k : ℕ}

/-- `energy` — норма весов и адаптеров, а не ошибка на данных. -/
theorem energy_eq_weight_norm (S : TrainState n a r c k) :
    energy S = (∑ i, S.model.weights i ^ 2) + (∑ i, S.model.adapters i ^ 2) := rfl

/-- `energy` не видит буферы оптимизатора, память, ресурсы и безопасность. -/
theorem energy_congr_model {S T : TrainState n a r c k} (h : S.model = T.model) :
    energy S = energy T := by rw [energy_eq_weight_norm, energy_eq_weight_norm, h]

/-- **Отношение DualTrust капстоуна меняет только буфер.** -/
theorem dualTrustRel_model_eq {s s' : CanonicalTrainState n a e q r c k}
    (h : UnifiedCapstone.dualTrustRel s s') : s'.core.model = s.core.model := by
  obtain ⟨ΔE, mraw, β, _, _, hs', _, _⟩ := h
  rw [hs']

/-- **Следствие: спуск по `dualTrustRel` равен нулю.** Любое использование
`ce_ledger_rel_dual_trust` с `energy s.core = energy s'.core + ΔE` и `0 ≤ ΔE`
вынуждает `ΔE = 0`: сертификат не описывает шаг обучения, меняющий веса. -/
theorem dualTrustRel_forces_zero_drop {s s' : CanonicalTrainState n a e q r c k}
    (ΔE : ℝ) (hΔ0 : 0 ≤ ΔE)
    (h : UnifiedCapstone.dualTrustRel s s')
    (hE : energy s.core = energy s'.core + ΔE) : ΔE = 0 := by
  have hm := dualTrustRel_model_eq h
  have heq := energy_congr_model (S := s.core) (T := s'.core) hm.symm
  linarith

end Hagi.Unified.EnergySemantics
