import Hagi.Research.ConditionalInformation
import Hagi.Research.CrossModalGap
import Hagi.Research.OmniInvariant
import Hagi.Research.OmniState
import Hagi.Research.Site
import Hagi.Research.PPT
import Hagi.Research.PPTCanonical
import Hagi.Research.Schelling
import Hagi.Research.SchellingPercolation
import Hagi.Research.MarkovPercolation
import Hagi.Research.SchellingCandidateSelection
import Hagi.Research.SchellingMarkovRouting
import Hagi.Research.Ceilings
import Hagi.Research.ChainUnification
import Hagi.Research.RecursiveSelfDevelopment
import Hagi.Research.RoundViability
import Hagi.Research.RsiCriterion
import Hagi.Research.SeedOnly

/-!
# Hagi.Research — карантинные исследовательские модели

Модули исследовательских моделей (кросс-модальные инварианты Omni, пороги
Percolation site, маршрутизация/отбор Schelling, Discovery PPT). Они намеренно
ВНЕ корневого импорт-замыкания `Hagi` и образуют замкнутый кластер
потребителей (ни одна основная теорема в корневом замыкании их не цитирует).
-/
