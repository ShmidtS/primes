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

/-- **Стоимость L-уровневого дерева** с ветвлением `r`: `K_L = K₀/r^L + s·Σ_{i<L} r^i`. -/
noncomputable def treeKeys (K₀ s : ℝ) (r : ℝ) (L : ℕ) : ℝ :=
  K₀ / r ^ L + s * ∑ i ∈ Finset.range L, r ^ i

/-- **Полная глубина**: при `r^L = K₀/s` (листья — `s` блоков)
`K_L = s + s·(r^L − 1)/(r − 1)`. -/
theorem treeKeys_at_full_depth (K₀ s r : ℝ) (L : ℕ) (hK : 0 < K₀) (hs : 0 < s)
    (hr : r ≠ 1) (hfull : r ^ L = K₀ / s) :
    treeKeys K₀ s r L = s + s * ((r ^ L - 1) / (r - 1)) := by
  unfold treeKeys
  rw [geom_sum_eq hr L, hfull]
  have h2 : K₀ / (K₀ / s) = s := by field_simp
  rw [h2]

/-- При `r^L = K₀/s`: `K_L = s + s·(r^L − 1)/(r − 1)`, и так как `r^L − 1 < r^L = K₀/s`,
`K_L < s + K₀/(r − 1)` — стоимость индексатора **ограничена независимо от глубины**. -/
theorem treeKeys_lt_log (K₀ s r : ℝ) (L : ℕ) (hK : 0 < K₀) (hs : 0 < s) (hr : 1 < r)
    (hfull : r ^ L = K₀ / s) :
    treeKeys K₀ s r L < s + K₀ / (r - 1) := by
  rw [treeKeys_at_full_depth K₀ s r L hK hs hr.ne' hfull]
  have h1 : s * ((K₀ / s - 1) / (r - 1)) < s * ((K₀ / s) / (r - 1)) := by
    apply (mul_lt_mul_of_pos_left _ hs)
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    have hK0 : 0 < K₀ / s := div_pos hK hs
    linarith
  have h2 : s * ((K₀ / s) / (r - 1)) = K₀ / (r - 1) := by field_simp
  rw [h2] at h1
  rw [show s + s * ((r ^ L - 1) / (r - 1)) = s + s * ((K₀ / s - 1) / (r - 1)) from
    congrArg (fun x => s + s * ((x - 1) / (r - 1))) hfull]
  exact add_lt_add_right h1 s

end Hagi.Model.MSA2TreeOptimal
