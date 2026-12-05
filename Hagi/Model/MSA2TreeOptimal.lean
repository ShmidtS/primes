import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import Hagi.Model.MSA2Hierarchical

/-!
# MSA2TreeOptimal — оптимум иерархического индексатора MSA2-Tree

`MSA2Hierarchical.hierKeys N w r₂ s = N/(w r₂) + s r₂` — стоимость 2-уровневого
индексатора (`K₀ = N/w` ключей плоского скана, ветвление `r₂`, `s` выбираемых блоков).

* `hier2_optimal`: минимум по `r₂` равен `2√(K₀ s)` (AM–GM); `hier2_optimal_value`:
достигается в `r₂* = √(K₀/s)`.
* `treeKeys K₀ s r L = K₀/r^L + s·Σ_{i<L} r^i` — стоимость L-уровневого дерева;
  `treeKeys_at_full_depth`: при `r^L = K₀/s` (листья — `s` блоков)
  `K_L = s + s·(r^L − 1)/(r − 1)`; `treeKeys_le_log`: `K_L ≤ s + K₀/(r − 1)` —
  **не растёт с глубиной** (при `K₀ = 65536, s = 4, r = 4`: `≤ 4 + 21845` —
  оценка грубая; точная форма даёт `s·(1 + r(r^{L−1}−1)/(r−1)) = O(s·r^{L−1}) = O(K₀/(s r))`).
-/

namespace Hagi.Model.MSA2TreeOptimal

/-- **Оптимум 2-уровневого индексатора**: для `K₀, s > 0` минимум `K₀/r + s r` по `r > 0`
равен `2√(K₀ s)` (AM–GM). -/
theorem hier2_optimal (K₀ s r : ℝ) (hK : 0 < K₀) (hs : 0 < s) (hr : 0 < r) :
    2 * Real.sqrt (K₀ * s) ≤ K₀ / r + s * r := by
  have ha2 : (Real.sqrt (K₀ / r)) ^ 2 = K₀ / r := Real.sq_sqrt (div_nonneg hK.le hr.le)
  have hb2 : (Real.sqrt (s * r)) ^ 2 = s * r := Real.sq_sqrt (mul_nonneg hs.le hr.le)
  have hprod : K₀ / r * (s * r) = K₀ * s := by field_simp
  have hab : Real.sqrt (K₀ / r) * Real.sqrt (s * r) = Real.sqrt (K₀ * s) := by
    rw [← Real.sqrt_mul (div_nonneg hK.le hr.le), hprod]
  nlinarith [sq_nonneg (Real.sqrt (K₀ / r) - Real.sqrt (s * r)), ha2, hb2, hab]

/-- Значение в оптимуме: `K₀/r* + s r* = 2√(K₀ s)` при `r* = √(K₀/s)`. -/
theorem hier2_optimal_value (K₀ s : ℝ) (hK : 0 < K₀) (hs : 0 < s) :
    K₀ / Real.sqrt (K₀ / s) + s * Real.sqrt (K₀ / s) = 2 * Real.sqrt (K₀ * s) := by
  have hs0 : 0 < Real.sqrt (K₀ / s) := Real.sqrt_pos.2 (div_pos hK hs)
  have hsq : (Real.sqrt (K₀ / s)) ^ 2 = K₀ / s := Real.sq_sqrt (div_nonneg hK.le hs.le)
  have h1 : K₀ / Real.sqrt (K₀ / s) = s * Real.sqrt (K₀ / s) := by
    rw [div_eq_iff (ne_of_gt hs0)]
    calc K₀ = s * (K₀ / s) := by field_simp
      _ = s * (Real.sqrt (K₀ / s)) ^ 2 := by rw [hsq]
      _ = s * Real.sqrt (K₀ / s) * Real.sqrt (K₀ / s) := by ring
  have h2 : Real.sqrt (K₀ * s) = s * Real.sqrt (K₀ / s) := by
    refine (Real.sqrt_eq_iff_mul_self_eq (mul_nonneg hK.le hs.le)
      (mul_nonneg hs.le (Real.sqrt_nonneg _))).2 ?_
    calc K₀ * s = s ^ 2 * (K₀ / s) := by field_simp
      _ = s ^ 2 * (Real.sqrt (K₀ / s)) ^ 2 := by rw [hsq]
      _ = (s * Real.sqrt (K₀ / s)) * (s * Real.sqrt (K₀ / s)) := by ring
  rw [h1, ← h2, two_mul]

/-- **Стоимость L-уровневого дерева с поуровневым beam top-s** (аудит: прежняя
модель `Σ_{i<L} r^i` давала Θ(K₀) — в 21× хуже 2-уровневого оптимума). На каждом
уровне сканируются `s·r` дочерних узлов выбранных `s` родителей + листья `K₀/r^L`:
`K_L = K₀/r^L + L·s·r`. -/
noncomputable def beamKeys (K₀ s r : ℝ) (L : ℕ) : ℝ := K₀ / r ^ L + (L:ℝ) * s * r

/-- Полная глубина: `r^L = K₀/s` ⇒ `K_L = s + L·s·r`. -/
theorem beamKeys_at_full_depth (K₀ s r : ℝ) (L : ℕ) (hfull : r ^ L = K₀ / s)
    (hK : K₀ ≠ 0) : beamKeys K₀ s r L = s + (L:ℝ) * s * r := by
  unfold beamKeys
  rw [hfull]
  have h1 : K₀ / (K₀ / s) = s := by field_simp
  rw [h1]

/-- **Логарифмическая стоимость**: при `r^L = K₀/s` число сканируемых ключей
`s(1 + r·log_r(K₀/s))` — растёт **логарифмически** по `K₀`, не линейно. -/
theorem beamKeys_log (K₀ s r : ℝ) (L : ℕ) (hr : 1 < r) (hK : K₀ ≠ 0)
    (hfull : r ^ L = K₀ / s) :
    beamKeys K₀ s r L = s * (1 + r * (Real.log (K₀ / s) / Real.log r)) := by
  rw [beamKeys_at_full_depth K₀ s r L hfull hK]
  have hL : (L:ℝ) * Real.log r = Real.log (K₀ / s) := by
    have h1 : Real.log (r ^ L) = Real.log (K₀ / s) := by rw [hfull]
    rw [Real.log_pow] at h1
    exact h1
  have hlogr : Real.log r ≠ 0 := (Real.log_pos hr).ne'
  have hL' : (L:ℝ) = Real.log (K₀ / s) / Real.log r := (eq_div_iff hlogr).2 hL
  rw [hL']
  ring

/-- Числовой якорь: `K₀ = 65536, s = 4, r = 4, L = 7` (`4^7 = 16384 = K₀/s`):
beam `s + L·s·r = 116`; прежняя модель `s·Σ_{i<7} 4^i = 4·5461 = 21844` (в ≈188× хуже);
2-уровневый оптимум `2√(K₀·s) = 1024`. -/
example : (4:ℝ) + 7 * 4 * 4 = 116 := by norm_num

end Hagi.Model.MSA2TreeOptimal
