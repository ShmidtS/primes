import Hagi.Research.Legacy.RecursiveGrowth
import Hagi.Research.Legacy.AdvanceWitness
import Hagi.Research.Legacy.ArchitectureTheorem
import Hagi.Research.Legacy.Assumptions
import Hagi.Research.Legacy.CertifiedGrowth
import Hagi.Research.Legacy.CorePremisesDerived
import Hagi.Research.Legacy.GrandSynthesis
import Hagi.Research.Legacy.HAGICertWitness
import Hagi.Research.Legacy.LearningKernel
import Hagi.Research.Legacy.LinkedWitness
import Hagi.Research.Legacy.MasterChallenge
import Hagi.Research.Legacy.MasterHAGI
import Hagi.Research.Legacy.MasterHAGICoupled
import Hagi.Research.Legacy.MasterHAGITrunc
import Hagi.Research.Legacy.Nonvacuity
import Hagi.Research.Legacy.NonvacuityHorizon
import Hagi.Research.Legacy.QuadraticConcrete
import Hagi.Research.Legacy.StateTakeoff
import Hagi.Research.Legacy.TernaryGrad
import Hagi.Research.Legacy.TopLevel

/-!
Карантин (происхождение): архивный исследовательский код, вне сборки по
умолчанию; не живой код.

# Hagi.Research.Legacy — архивные устаревшие модули (карантин, перенос в архив)

Устаревшие модули пустого стека (карантин) физически архивированы
в `Hagi/Research/Legacy/` (A19.1, прецедент Growth→Research). Имена модулей
изменены `Hagi.Legacy.X` → `Hagi.Research.Legacy.X`; исходные пространства имён
(Hagi.Unified / Hagi.Examples / Hagi.Data / Hagi.Challenge / Hagi.Energy)
не изменились, поэтому все FQN сохранены. Модули остаются ВНЕ корневого
импорт-замыкания `Hagi`, собираемы и покрыты CI через lean_lib `Hagi.Research`.
Синтетические свидетели нетривиальности архивированы здесь (сохранены, а не
удалены).
-/
