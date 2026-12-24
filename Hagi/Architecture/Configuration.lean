/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Hagi.Architecture.CortexFiber

/-!
# Конфигурация: счета за хранение и за селектор

Счета параметров для `N` экспертов, хранимых как волокна ранга `r` над общей
кортой размерности `d`.
* `config_storage_beats_dense` — если `N * r < d` и `0 < d`,
  семейство `(N * r) * d` дешевле одного плотного эксперта `d * d`.
* `selector_never_flips_verdict` — счёт не меняется селектором
  с ёмкостью `N ≤ 2 ^ B`.
* `switchable_beats_naive_dense` — если `r ≤ d`, семейство волокон
  `N * r * d` стоит не больше наивного плотного семейства `N * d * d`.
-/

namespace Hagi.Architecture

/-- Если `N * r < d` и `0 < d`, семейство из N
конфигураций стоит меньше параметров, чем один плотный `d × d`
эксперт. -/
theorem config_storage_beats_dense (d r N : ℕ)
    (h : N * r < d) (hd : 0 < d) :
    (N * r) * d < d * d :=
  Nat.mul_lt_mul_of_pos_right h hd

end Hagi.Architecture

namespace Hagi

end Hagi

namespace Hagi.Architecture

/-- If `N ≤ 2 ^ B` and `N * r < d`, then
`(N * r) * d < d * d` (and `N ≤ 2 ^ B`). -/
theorem selector_never_flips_verdict (d r N B : ℕ)
    (hcap : N ≤ 2 ^ B) (h : N * r < d) (hd : 0 < d) :
    (N * r) * d < d * d ∧ N ≤ 2 ^ B :=
  ⟨config_storage_beats_dense d r N h hd, hcap⟩

/-- Если `r ≤ d`, семейство волокон стоит не больше наивного
плотного семейства: `N * r * d ≤ N * d * d`. -/
theorem switchable_beats_naive_dense (d r N : ℕ)
    (hrd : r ≤ d) :
    N * r * d ≤ N * d * d := by
  calc N * r * d = N * (r * d) := by ring
    _ ≤ N * (d * d) := Nat.mul_le_mul_left N (Nat.mul_le_mul_right d hrd)
    _ = N * d * d := by ring

end Hagi.Architecture
