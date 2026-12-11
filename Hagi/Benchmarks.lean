import Hagi.Benchmarks.TernaryProbe
import Hagi.Benchmarks.QuadLoopWitness
import Hagi.Benchmarks.QuarticWitness
import Hagi.Benchmarks.QuadraticEndToEnd

/-!
# Hagi.Benchmarks — карантинные toy-модули свидетельств

Toy-свидетельства (квадратичные/квартические/тернарные) для
капстоунов семейства `certified_loop`, нарочито ВНЕ импорт-замыкания
корневого `Hagi`. Несущие квадратичные модули (QuadMachine, DescentCoreQuad,
QuadEta, ToyTrajectory, LoopInstances) остаются в корневом замыкании.
-/
