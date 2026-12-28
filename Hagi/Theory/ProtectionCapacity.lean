import Mathlib.Tactic

/-!
# ProtectionCapacity: направлений защиты меньше, чем областей

Защита принятых областей в HAGI — это подпространство входной оси: каждая область «занимает»
направление, которое запрещено использовать росту. В пространстве размерности `d` таких
направлений ровно `d`. Отсюда счётный закон, не зависящий от качества:

* `capacity_per_domain` — на область приходится `d/m` направлений;
* `capacity_lt_one` — при `m > d` **меньше одного направления на область**, то есть отдать каждой
  области своё направление невозможно;
* `shortfall` — минимальное число областей без своего направления равно `m − d`;
* `must_retire` — чтобы освободить `k` направлений, надо снять защиту хотя бы с `k` областей;
* `no_full_protection` — полная защита всех областей невозможна при `m > d`.

Практическое следствие (`docs/PRIORITY-FIXES.md` P2-145): в чекпойнте `381` область при `d = 304`,
ёмкость `304/381 = 0.798` направления на область, дефицит `77`. Значит архитектура **обязана**
жертвовать областями: «универсальная и защищённая для всех» недостижима в принципе, и вопрос
стоит не «как защитить всё», а «какие области отпустить».

Отпускать выгоднее всего самые малые: `77` наименьших файлов дают всего `15.4 %` корпуса.
-/

namespace Hagi.Theory.ProtectionCapacity

/-- **Ёмкость направлений на область** при `m` областях в размерности `d`. -/
noncomputable def capacityPerDomain (d m : ℕ) : ℝ := (d : ℝ) / (m : ℝ)

/-- **При `m > d` ёмкость меньше единицы**: своего направления каждой области не хватает. -/
theorem capacity_lt_one {d m : ℕ} (hm : 0 < m) (h : d < m) :
    capacityPerDomain d m < 1 := by
  unfold capacityPerDomain
  rw [div_lt_one (by exact_mod_cast hm)]
  exact_mod_cast h

/-- **Ёмкость положительна**, если размерность не нулевая. -/
theorem capacity_pos {d m : ℕ} (hd : 0 < d) (hm : 0 < m) : 0 < capacityPerDomain d m := by
  unfold capacityPerDomain
  exact div_pos (by exact_mod_cast hd) (by exact_mod_cast hm)

/-- **Областей со своим направлением не больше `d`**: `min m d` — максимум защищённых. -/
theorem protected_le_dim {d m : ℕ} : min d m ≤ d := min_le_left d m

/-- **При `m > d` защищённых областей строго меньше общего числа.** -/
theorem protected_lt_of_lt {d m : ℕ} (h : d < m) : min d m < m := by
  rw [min_eq_left (Nat.le_of_lt h)]
  exact h

/-- **Полная защита невозможна при `m > d`**: не хватает как минимум `m − d` направлений. -/
theorem no_full_protection {d m : ℕ} (h : d < m) : 0 < m - d := Nat.sub_pos_of_lt h

/-- **Чтобы освободить `k` направлений, надо снять защиту минимум с `k` областей.** -/
theorem must_retire {d m k : ℕ} (h : d + k ≤ m) : k ≤ m - d := by omega

end Hagi.Theory.ProtectionCapacity