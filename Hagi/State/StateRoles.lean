import Mathlib.Tactic
import Hagi.Cert.Core
import Hagi.State.CanonicalTrainState

/-!
# StateRoles — строгие роли носителей состояния (без слияния типов)

`TrainState n a r c k` (параметры, оптимизатор, память, ресурсы, безопасность,
качество) — параметро-уровневый фасад: он эквивалентен ядру
`StateWithOptimizer Core (OptimizerState n)`, где `Core` — всё, кроме `opt`.
`hold_keeps_optimizer`: HOLD на этом носителе сохраняет `(m, v, schedStep)`.
`CanonicalTrainState` — расширение не-ростового сегмента (`router`, `quant`,
`trust`) поверх `core`. `GrowthState` — носитель, меняющий форму (`weightDim`
переменный), в ядро не проектируется.
-/

namespace Hagi.State.StateRoles

/-- Не-оптимизаторская часть `TrainState`. -/
structure Core (n a r c k : ℕ) : Type where
  model : ModelState n a
  mem : MemoryState r c k
  res : ResourceState
  saf : SafetyState
  qual : QualityVector

/-- Расщепление носителя на ядро и оптимизатор. -/
def toKernel (s : TrainState n a r c k) : Hagi.Cert.StateWithOptimizer (Core n a r c k) (OptimizerState n) :=
  ⟨⟨s.model, s.mem, s.res, s.saf, s.qual⟩, s.opt⟩

/-- Обратное склеивание. -/
def ofKernel (x : Hagi.Cert.StateWithOptimizer (Core n a r c k) (OptimizerState n)) :
    TrainState n a r c k :=
  { model := x.core.model, opt := x.opt, mem := x.core.mem, res := x.core.res,
    saf := x.core.saf, qual := x.core.qual }

theorem toKernel_ofKernel (x : Hagi.Cert.StateWithOptimizer (Core n a r c k) (OptimizerState n)) :
    toKernel (ofKernel x) = x := by
  cases x with | mk core opt =>
  cases core with | mk model mem res saf qual => rfl

theorem ofKernel_toKernel (s : TrainState n a r c k) : ofKernel (toKernel s) = s := by
  cases s; rfl

/-- HOLD: состояние-носитель сохраняется целиком, значит `(m, v, schedStep)` тоже. -/
theorem hold_keeps_optimizer (s s' : TrainState n a r c k) (h : s' = s) :
    s'.opt = s.opt := by rw [h]

/-- HOLD в форме ядра: `opt`-компонента `StateWithOptimizer` неизменна. -/
theorem hold_kernel_opt (x : Hagi.Cert.StateWithOptimizer (Core n a r c k) (OptimizerState n))
    : (toKernel (ofKernel x)).opt = x.opt := by
  cases x with | mk core opt => rfl

end Hagi.State.StateRoles
