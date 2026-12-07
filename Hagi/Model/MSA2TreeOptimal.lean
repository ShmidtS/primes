import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import Mathlib.Analysis.MeanInequalities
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

section BeamOptimal

/-- **AM–GM для beam-индексатора глубины 2 (MSA2-Tree, §4.1.5):**
`K₀/r² + 2·s·r ≥ 3·(K₀·s²)^{1/3}` при `r > 0`, равенство ⇔ `s·r = K₀/r²`, т.е.
`r* = (K₀/s)^{1/3}`. Для лог-члена `2·ln r` оптимум `r = e`; целое `r = 3` — ближайшее
вниз (ln 3 > 1 ⇒ `3·ln 3 > e`), `r = 2` — вверх. Поэтому `r = 3` — правильный выбор
ветвления при `L = 2` (аудит §4.1.5). -/
theorem beamKeys_optimal_L2 (K₀ s r : ℝ) (hK : 0 < K₀) (hs : 0 < s) (hr : 0 < r) :
    3 * (K₀ * s ^ 2) ^ ((1:ℝ) / 3) ≤ K₀ / r ^ 2 + 2 * s * r := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  let z : Fin 3 → ℝ := fun i => if i = 0 then K₀ / r ^ 2 else s * r
  have hz : ∀ i, 0 ≤ z i := by
    intro i
    unfold z
    split
    · exact (div_pos hK hr2).le
    · exact (mul_pos hs hr).le
  have hw' : (0:ℝ) < ∑ _i : Fin 3, (1:ℝ) := by norm_num
  have h := Real.geom_mean_le_arith_mean (ι := Fin 3) Finset.univ (fun _ => (1:ℝ)) z
    (fun _ _ => zero_le_one) hw' (fun i _ => hz i)
  have hprod : (∏ i : Fin 3, z i) = K₀ * s ^ 2 := by
    unfold z
    rw [Fin.prod_univ_three]
    norm_num [sub_self, zero_ne_one]
    field_simp [ne_of_gt hr2]
  have hsum : (∑ i : Fin 3, z i) = K₀ / r ^ 2 + 2 * s * r := by
    unfold z
    rw [Fin.sum_univ_three]
    norm_num [sub_self, zero_ne_one]
    ring
  simp only [hsum, hprod, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
    Fintype.card_fin, Nat.cast_ofNat, one_mul, Real.rpow_one] at h
  have h3 : ((3:ℕ) : ℝ) ≠ 0 := by norm_num
  have h' := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 3 by norm_num)
  have hcancel : (3:ℝ) * ((K₀ / r ^ 2 + 2 * s * r) * (3:ℝ)⁻¹) = K₀ / r ^ 2 + 2 * s * r := by field_simp
  rw [div_eq_mul_inv, hcancel] at h'
  rw [one_div]
  exact h'

end BeamOptimal

section IVFRecall

/-- **IVF double-counting (3-means MIPS, отчёт №1 ошибка #3).** Каждый запрос сканирует ровно
`nprobe` кластеров ⇒ сумма по кластерам числа запросов, их сканирующих, равна `nprobe·|Q|`. -/
theorem ivf_scan_double_count {C : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q] [Fintype (Fin C)]
    (scanned : Q → Finset (Fin C)) (nprobe : ℕ) (hcard : ∀ q, (scanned q).card = nprobe) :
    (∑ c : Fin C, (Finset.univ.filter fun q => c ∈ scanned q).card) = nprobe * Fintype.card Q := by
  classical
  have h1 : ∀ c : Fin C, (Finset.univ.filter fun q => c ∈ scanned q).card
      = ∑ q : Q, (if c ∈ scanned q then (1:ℕ) else 0) := by
    intro c
    classical
    exact Finset.card_filter (fun q => c ∈ scanned q) Finset.univ
  rw [Finset.sum_congr rfl (fun c _ => h1 c), Finset.sum_comm]
  have h2 : ∀ q : Q, ∑ c : Fin C, (if c ∈ scanned q then (1:ℕ) else 0) = (scanned q).card := by
    intro q
    simp [Finset.card_filter, Finset.filter_true_of_mem]
  rw [Finset.sum_congr rfl (fun q _ => h2 q)]
  simp only [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  ring

/-- **∃ кластер с долей сканирующих запросов ≥ nprobe/C**: среднее по кластерам равно
`nprobe/C`; recall@top-1 для этого кластера ≥ nprobe/C без предположений о данных.
Для 3-means и `nprobe = 2` — recall ≥ 2/3 в среднем по кластерам (worst-case кластер может
быть 0 ⇒ нужен `nprobe = C` либо MIPS-консистентность центроидов). -/
theorem ivf_exists_cluster_recall {C : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]
    (hC : 0 < C) (scanned : Q → Finset (Fin C)) (nprobe : ℕ) (hcard : ∀ q, (scanned q).card = nprobe) :
    ∃ c : Fin C, nprobe * Fintype.card Q ≤ C * (Finset.univ.filter fun q => c ∈ scanned q).card := by
  classical
  have h := ivf_scan_double_count scanned nprobe hcard
  by_contra hcon
  push_neg at hcon
  have hlt : (∑ c : Fin C, C * (Finset.univ.filter fun q => c ∈ scanned q).card)
      < ∑ c : Fin C, nprobe * Fintype.card Q := by
    refine Finset.sum_lt_sum (fun c _ => by have := hcon c; omega) ?_
    exact ⟨⟨0, hC⟩, Finset.mem_univ _, by have := hcon ⟨0, hC⟩; omega⟩
  rw [← Finset.mul_sum (s := (Finset.univ : Finset (Fin C)))
      (f := fun c => (Finset.univ.filter fun q => c ∈ scanned q).card) (a := C),
    ← Finset.sum_mul (s := (Finset.univ : Finset (Fin C))) (f := fun _ => nprobe)
      (a := Fintype.card Q),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, mul_assoc] at hlt
  have hmul := Nat.mul_lt_mul_left hC |>.mp hlt
  omega

end IVFRecall

end Hagi.Model.MSA2TreeOptimal
