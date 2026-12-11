import Hagi.Contracts.ObjectiveTrajectory
import Hagi.Model.CEHeldout
import Hagi.Contracts.BatchCEBudgetGuard
import Hagi.Math.Foundations.Telescope
import Hagi.Unified.ParetoExecution
import Hagi.State.TrainState
import Hagi.State.Transition
import Hagi.Contracts.CEStepCertificate
import Hagi.Contracts.BatchCEStepCore
import Hagi.Contracts.BatchCETrajectory.Core
import Hagi.Contracts.BatchCETrajectory.Direction
import Hagi.Contracts.BatchCETrajectory.FixedBatch

/-!
# BatchCETrajectory — агрегатор импорта

Повторно экспортирует разбитые подмодули `Core` / `Direction` / `FixedBatch`
(переходы батчевого CE с общим повторяющимся направлением) под историческим
пространством имён `Hagi.Contracts.BatchCETrajectory`. Новых объявлений нет.
-/

namespace Hagi.Contracts.BatchCETrajectory
end Hagi.Contracts.BatchCETrajectory
