/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Hagi.Model.GDNBridge

/-!
# GDNContraction — открытый диапазон β ∈ (0,2): сжатие и сходимость записи

`GDNBridge.gdn_beta_iter` даёт точную формулу отклонения после `t` шагов:
`(1−β)^t • (S k − v)`. Отсюда положительная часть к `gdn_beta_two_no_contraction`:
при `β ∈ (0,2)` коэффициент `|1−β| < 1`, запись **строго сжимается** и сходится к `v`.
-/

namespace Hagi.Model.GDNContraction

/-- При `β ∈ (0,2)` ошибка записи затухает геометрически: `‖S_t k − v‖ = |1−β|^t ‖S k − v‖`. -/
theorem gdn_beta_contraction (S : Matrix (Fin m) (Fin n) ℝ) (k : Fin n → ℝ) (v : Fin m → ℝ)
    (β : ℝ) (hk : ∑ j, k j * k j = 1) (t : ℕ) :
    ‖((fun S => Hagi.Model.GDNBridge.gdnUpdate S k v 1 β)^[t] S).mulVec k - v‖
      = |1 - β| ^ t * ‖(S.mulVec k) - v‖ := by
  rw [Hagi.Model.GDNBridge.gdn_beta_iter S k v β hk t, norm_smul, Real.norm_eq_abs, abs_pow]

/-- **Сходимость**: при `β ∈ (0,2)` итерированная запись сходится к `v` (ошибка → 0). -/
theorem gdn_beta_converges (S : Matrix (Fin m) (Fin n) ℝ) (k : Fin n → ℝ) (v : Fin m → ℝ)
    (β : ℝ) (hk : ∑ j, k j * k j = 1) (hβ1 : 0 < β) (hβ2 : β < 2) :
    Filter.Tendsto
      (fun t : ℕ => ‖((fun S => Hagi.Model.GDNBridge.gdnUpdate S k v 1 β)^[t] S).mulVec k - v‖)
      Filter.atTop (nhds 0) := by
  have h0 : 0 ≤ |1 - β| := abs_nonneg _
  have hc : |1 - β| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (r := |1 - β|) h0 hc
  have hmul : Filter.Tendsto (fun t : ℕ => |1 - β| ^ t * ‖(S.mulVec k) - v‖)
      Filter.atTop (nhds (0 * ‖(S.mulVec k) - v‖)) := hpow.mul_const _
  simpa only [zero_mul] using
    hmul.congr' (Filter.Eventually.of_forall fun t => (gdn_beta_contraction S k v β hk t).symm)

end Hagi.Model.GDNContraction
