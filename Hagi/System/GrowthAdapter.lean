import Mathlib.Tactic
import Hagi.Cert.Core
import Hagi.System.GrowthState

set_option relaxedAutoImplicit false

/-!
# GrowthAdapter — подключение `GrowthState` к каноническому ядру `Hagi.Cert.Core`

§3.1: каждое ядро состояния имеет адаптер к `SystemMetrics` / `CertStep`.
Для `GrowthState X`: `objective := potential` (Φ = energy + protectedRisk),
`risk := protectedRisk`, `budget := budget`. Стадия `grow` даёт `CertStep`
с `drop = gainGrow − riskGrow`, если измеренная энергия убывает и бюджет
не уходит в минус. Риск при росте **накапливается** (`riskSpend = −growRisk`),
что разрешено ядром: `risk_next` — равенство, не неравенство.
-/

namespace Hagi.System.GrowthAdapter

open Hagi.Cert

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Метрики роста на языке ядра. -/
def growthMetrics : SystemMetrics (GrowthState X) Unit where
  objective := potential
  risk := GrowthState.protectedRisk
  budget := GrowthState.budget
  task := fun _ => ()

/-- Обязательства: floor задаётся извне (Φ — KL-подобная величина, `0 ≤ Φ` не
гарантируется структурой), поэтому floor-посылка — вход теоремы. -/
def unitObl (floor : ℝ) : StepObligations Unit where
  floor := fun _ => floor

/-- `grow` — сертифицированный шаг, если измеренный выигрыш положителен и бюджет не
уходит в минус. -/
def grow_cert (S : GrowthState X) (floor : ℝ)
    (h_emp : S.effects.growEnergy ≤ S.energy - gainGrow S)
    (hpos : 0 < gainGrow S - riskGrow S)
    (hb : 0 ≤ S.budget - S.effects.growCost)
    (hrisk : 0 ≤ S.protectedRisk + S.effects.growRisk)
    (hfloor : floor ≤ potential (grow S)) :
    Hagi.Cert.CertStep (M := growthMetrics) (obl := unitObl floor) S (grow S) := by
  have h := potential_grow S h_emp
  refine ⟨gainGrow S - riskGrow S, hpos, ?_, S.effects.growCost, ?_, hb, -S.effects.growRisk, ?_, hrisk,
    fun _ => hfloor⟩
  · dsimp [growthMetrics]
    linarith
  · rcases S with ⟨w, ws, p, e, en, pr, b, g, df, cap, vf, re, sd, gr, sp, ef⟩
    dsimp [grow, growthMetrics]
  · rcases S with ⟨w, ws, p, e, en, pr, b, g, df, cap, vf, re, sd, gr, sp, ef⟩
    dsimp [grow, growthMetrics]
    rw [sub_neg_eq_add]

end Hagi.System.GrowthAdapter
