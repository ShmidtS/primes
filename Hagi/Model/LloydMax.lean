import Mathlib.Tactic

/-!
# LloydMax — два шага оптимальности скалярного квантователя (Lloyd–Max)

Скалярный квантователь (`K` уровней `c : Fin k → ℝ`, назначение `a : Fin n → Fin k`,
точки `x : Fin n → ℝ`) минимизирует искажение `D = Σ_i (x_i − c_{a_i})²`:

* `lloyd_assign_nonincrease` — **шаг назначения (nearest)**: присвоив каждой точке
  ближайший уровень (не дальше текущего), искажение не растёт;
* `centroid_minimizes` — **шаг центра тяжести**: среднее по группе минимизирует
  сумму квадратов: `Σ_{i∈S}(x_i − μ_S)² = Σ x_i² − (Σ x_i)²/|S|`
  и ≤ `Σ (x_i − c)²` для любого `c`, с зазором `|S|(c − μ_S)²`;
* `lloyd_iteration_nonincrease` — **одна итерация Ллойда** (назначить + центроид)
  не увеличивает искажение;
* `lloyd_fixed_point` — неподвижная точка (назначение — nearest, уровень — среднее)
  локализует оптимум: искажение в ней ≤ искажения любого `c` при том же назначении.

Источник: Lloyd (1982), Max (1960); v4.0-цель «Lloyd–Max caching».
-/

namespace Hagi.Model.LloydMax

open Finset

/-- Искажение назначения: `D(x, c, a) = Σ_i (x_i − c_{a_i})²`. -/
noncomputable def distortion {n k : ℕ} (x : Fin n → ℝ) (c : Fin k → ℝ)
    (a : Fin n → Fin k) : ℝ :=
  ∑ i, (x i - c (a i)) ^ 2

/-- **Шаг назначения (nearest)**: если `a'` не хуже `a` поточечно (каждой точке —
    не дальше), искажение не растёт. -/
theorem lloyd_assign_nonincrease {n k : ℕ} (x : Fin n → ℝ) (c : Fin k → ℝ)
    (a a' : Fin n → Fin k)
    (h : ∀ i, (x i - c (a' i)) ^ 2 ≤ (x i - c (a i)) ^ 2) :
    distortion x c a' ≤ distortion x c a :=
  Finset.sum_le_sum fun i _ => h i

/-- **Шаг центра тяжести**: среднее `μ_S = (Σ_{i∈S} x_i)/|S|` минимизирует сумму
    квадратов по группе; зазор для любого `c` равен `|S|·(c − μ_S)²`. -/
theorem centroid_minimizes {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    (hS : S.Nonempty) (c : ℝ) :
    ∑ i ∈ S, (x i - (∑ i ∈ S, x i) / (S.card : ℝ)) ^ 2 ≤ ∑ i ∈ S, (x i - c) ^ 2 := by
  have hcard : (0 : ℝ) < (S.card : ℝ) := by
    have hpos : 0 < S.card := Finset.card_pos.mpr hS
    exact_mod_cast hpos
  have hcardne : (S.card : ℝ) ≠ 0 := ne_of_gt hcard
  set μ : ℝ := (∑ i ∈ S, x i) / (S.card : ℝ) with hμ
  have hμcard : μ * (S.card : ℝ) = ∑ i ∈ S, x i := by
    rw [hμ]; field_simp
  -- разложение: Σ (x − c)² = Σ (x − μ)² + |S|(c − μ)²
  have hsplit : ∑ i ∈ S, (x i - c) ^ 2
      = ∑ i ∈ S, (x i - μ) ^ 2 + (S.card : ℝ) * (c - μ) ^ 2 := by
    have h1 : ∀ i ∈ S, (x i - c) ^ 2 = (x i - μ) ^ 2 + 2 * (x i - μ) * (μ - c) + (c - μ) ^ 2 := by
      intros; ring
    rw [Finset.sum_congr rfl h1]
    simp only [Finset.sum_add_distrib]
    have h2 : ∑ i ∈ S, (2 * (x i - μ) * (μ - c)) = 0 := by
      have : ∑ i ∈ S, (2 * (x i - μ) * (μ - c))
          = 2 * (μ - c) * ∑ i ∈ S, (x i - μ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [this]
      have hzero : ∑ i ∈ S, (x i - μ) = 0 := by
        rw [Finset.sum_sub_distrib, ← hμcard]
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hzero, mul_zero]
    rw [h2, add_zero]
    rw [Finset.sum_const, nsmul_eq_mul]
  nlinarith [hsplit, sq_nonneg (c - μ), hcard]

/-- **Одна итерация Ллойда не увеличивает искажение**: назначение (nearest) + центроид. -/
theorem lloyd_iteration_nonincrease {n k : ℕ} (x : Fin n → ℝ) (c c' : Fin k → ℝ)
    (a a' : Fin n → Fin k)
    (hassign : ∀ i, (x i - c (a' i)) ^ 2 ≤ (x i - c (a i)) ^ 2)
    (hupd : ∀ j, (∑ i ∈ Finset.univ.filter (fun i => a' i = j),
        (x i - c' j) ^ 2)
      ≤ (∑ i ∈ Finset.univ.filter (fun i => a' i = j), (x i - c j) ^ 2)) :
    distortion x c' a' ≤ distortion x c a := by
  have h1 : distortion x c' a' ≤ distortion x c a' := by
    unfold distortion
    rw [← Finset.sum_fiberwise Finset.univ a' (fun i => (x i - c' (a' i)) ^ 2)]
    have hstep : ∀ j : Fin k, ∑ i ∈ Finset.univ.filter (fun i => a' i = j),
        (x i - c' (a' i)) ^ 2
          = ∑ i ∈ Finset.univ.filter (fun i => a' i = j), (x i - c' j) ^ 2 := by
      intro j
      refine Finset.sum_congr rfl (fun i hi => ?_)
      simp only [Finset.mem_filter] at hi
      rw [hi.2]
    calc ∑ j, ∑ i ∈ Finset.univ.filter (fun i => a' i = j), (x i - c' (a' i)) ^ 2
        = ∑ j, ∑ i ∈ Finset.univ.filter (fun i => a' i = j), (x i - c' j) ^ 2 :=
          Finset.sum_congr rfl (fun j _ => hstep j)
      _ ≤ ∑ j, ∑ i ∈ Finset.univ.filter (fun i => a' i = j), (x i - c j) ^ 2 :=
          Finset.sum_le_sum (fun j _ => hupd j)
      _ = distortion x c a' := by
          unfold distortion
          rw [← Finset.sum_fiberwise Finset.univ a' (fun i => (x i - c (a' i)) ^ 2)]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          refine Finset.sum_congr rfl (fun i hi => ?_)
          simp only [Finset.mem_filter] at hi
          rw [hi.2]
  exact le_trans h1 (lloyd_assign_nonincrease x c a a' hassign)

/-- **Неподвижная точка Ллойда**: если назначение — ближайшее, а уровень — среднее своей
    группы (`hcent : ∀ j, c' j = (Σ_{i∈S_j} x i)/|S_j|`), то искажение не больше искажения
    при любом `c` на том же назначении `a'`. -/
theorem lloyd_fixed_point {n k : ℕ} (x : Fin n → ℝ) (c c' : Fin k → ℝ)
    (a' : Fin n → Fin k)
    (hcent : ∀ j, (Finset.univ.filter (fun i => a' i = j)).Nonempty →
      c' j = (∑ i ∈ Finset.univ.filter (fun i => a' i = j), x i)
        / ((Finset.univ.filter (fun i => a' i = j)).card : ℝ)) :
    distortion x c' a' ≤ distortion x c a' := by
  have hupd : ∀ j, (∑ i ∈ Finset.univ.filter (fun i => a' i = j),
      (x i - c' j) ^ 2)
        ≤ (∑ i ∈ Finset.univ.filter (fun i => a' i = j), (x i - c j) ^ 2) := by
    intro j
    by_cases hne : (Finset.univ.filter (fun i => a' i = j)).Nonempty
    · rw [hcent j hne]
      exact centroid_minimizes _ x hne (c j)
    · have hempty : Finset.univ.filter (fun i => a' i = j) = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hempty]
      simp
  have h1 : distortion x c' a' ≤ distortion x c a' := by
    unfold distortion
    rw [← Finset.sum_fiberwise Finset.univ a' (fun i => (x i - c' (a' i)) ^ 2)]
    have hstep : ∀ j : Fin k, ∑ i ∈ Finset.univ.filter (fun i => a' i = j),
        (x i - c' (a' i)) ^ 2
          = ∑ i ∈ Finset.univ.filter (fun i => a' i = j), (x i - c' j) ^ 2 := by
      intro j
      refine Finset.sum_congr rfl (fun i hi => ?_)
      simp only [Finset.mem_filter] at hi
      rw [hi.2]
    calc ∑ j, ∑ i ∈ Finset.univ.filter (fun i => a' i = j), (x i - c' (a' i)) ^ 2
        = ∑ j, ∑ i ∈ Finset.univ.filter (fun i => a' i = j), (x i - c' j) ^ 2 :=
          Finset.sum_congr rfl (fun j _ => hstep j)
      _ ≤ ∑ j, ∑ i ∈ Finset.univ.filter (fun i => a' i = j), (x i - c j) ^ 2 :=
          Finset.sum_le_sum (fun j _ => hupd j)
      _ = distortion x c a' := by
          unfold distortion
          rw [← Finset.sum_fiberwise Finset.univ a' (fun i => (x i - c (a' i)) ^ 2)]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          refine Finset.sum_congr rfl (fun i hi => ?_)
          simp only [Finset.mem_filter] at hi
          rw [hi.2]
  exact h1

end Hagi.Model.LloydMax
