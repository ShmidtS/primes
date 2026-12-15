import Hagi.State.StormPhi

/-!
# Скалярное произведение в суммовой форме: единый набор лемм

`dotP x y = ∑ i, x i * y i` на `Fin n → ℝ`. Все модули STORM-цепочки (шаг, траектория,
цель = CE, допуск шага) пользуются этими леммами; дублировавшиеся ранее версии в
`StormStep`, `LogitCEStep`, `LogitCEAccept` сведены сюда.
-/

namespace Hagi.State.DotP

open Hagi.State.StormPhi

/-- Скалярное произведение в суммовой форме. -/
def dotP {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ i, x i * y i

theorem dotP_comm {n : ℕ} (u v : Fin n → ℝ) : dotP u v = dotP v u := by
  unfold dotP; exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem dotP_diff {n : ℕ} (x y : Fin n → ℝ) : dotP (x - y) (x - y) = diffSq x y := by
  unfold dotP diffSq
  exact Finset.sum_congr rfl (fun i _ => (sq (x i - y i)).symm)

theorem diffSq_symm {n : ℕ} (x y : Fin n → ℝ) : diffSq x y = diffSq y x := by
  unfold diffSq; exact Finset.sum_congr rfl (fun i _ => by ring)

/-- `‖x − y‖² = ‖y − x‖²`. -/
theorem dotP_sub_swap {n : ℕ} (u v : Fin n → ℝ) : dotP (u - v) (u - v) = dotP (v - u) (v - u) := by
  rw [dotP_diff, diffSq_symm, ← dotP_diff]

theorem dotP_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ dotP x x :=
  Finset.sum_nonneg (fun _i _ => mul_self_nonneg _)

theorem dotP_add {n : ℕ} (x a b : Fin n → ℝ) : dotP x (a + b) = dotP x a + dotP x b := by
  unfold dotP
  have e : ∀ i, x i * (a + b) i = x i * a i + x i * b i := fun i => by simp only [Pi.add_apply, mul_add]
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib]

theorem dotP_sub_right {n : ℕ} (u a b : Fin n → ℝ) : dotP u (a - b) = dotP u a - dotP u b := by
  unfold dotP
  have e : ∀ i, u i * (a - b) i = u i * a i - u i * b i := fun i => by
    simp only [Pi.sub_apply, mul_sub]
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_sub_distrib]

theorem dotP_sub_left {n : ℕ} (a b u : Fin n → ℝ) : dotP (a - b) u = dotP a u - dotP b u := by
  rw [dotP_comm, dotP_sub_right, dotP_comm a u, dotP_comm b u]

theorem dotP_smul_left {n : ℕ} (c : ℝ) (a u : Fin n → ℝ) : dotP (c • a) u = c * dotP a u := by
  unfold dotP
  have e : ∀ i, (c • a) i * u i = c * (a i * u i) := fun i => by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [Finset.sum_congr rfl (fun i _ => e i), ← Finset.mul_sum]

theorem dotP_smul_right {n : ℕ} (u v : Fin n → ℝ) (c : ℝ) : dotP u (c • v) = c * dotP u v := by
  rw [dotP_comm, dotP_smul_left, dotP_comm]

theorem dotP_combo {n : ℕ} (x a b : Fin n → ℝ) (c d : ℝ) :
    dotP x (c • a + d • b) = c * dotP x a + d * dotP x b := by
  rw [dotP_add, dotP_smul_right, dotP_smul_right]

theorem dotP_sum_left {n : ℕ} {ι : Type} [Fintype ι] (a : ι → Fin n → ℝ) (u : Fin n → ℝ) :
    dotP (∑ b, a b) u = ∑ b, dotP (a b) u := by
  unfold dotP
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_apply (ι := ι) (s := Finset.univ) (g := fun b => a b), ← Finset.sum_mul]

theorem dotP_sum_right {n : ℕ} {ι : Type} [Fintype ι] (u : Fin n → ℝ) (a : ι → Fin n → ℝ) :
    dotP u (∑ b, a b) = ∑ b, dotP u (a b) := by
  rw [dotP_comm, dotP_sum_left]
  exact Finset.sum_congr rfl (fun b _ => dotP_comm _ _)

/-- Коши–Буняковский: `(⟨x, y⟩)² ≤ ‖x‖²·‖y‖²`. -/
theorem dotP_sq_le {n : ℕ} (x y : Fin n → ℝ) : dotP x y ^ 2 ≤ dotP x x * dotP y y := by
  have hsx : (∑ i, x i ^ 2) = dotP x x := by unfold dotP; simp only [sq]
  have hsy : (∑ i, y i ^ 2) = dotP y y := by unfold dotP; simp only [sq]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => x i) (fun i => y i)
  rw [hsx, hsy] at h
  change dotP x y ^ 2 ≤ _
  exact h

/-- Коши–Буняковский, нижняя оценка: `−‖x‖·‖y‖ ≤ ⟨x, y⟩`. -/
theorem dotP_lower {n : ℕ} (x y : Fin n → ℝ) :
    -√(dotP x x) * √(dotP y y) ≤ dotP x y := by
  have hX : 0 ≤ dotP x x := dotP_nonneg x
  have hY : 0 ≤ dotP y y := dotP_nonneg y
  have hle : |dotP x y| ≤ √(dotP x x * dotP y y) :=
    (Real.le_sqrt (abs_nonneg _) (mul_nonneg hX hY)).2 (by rw [sq_abs]; exact dotP_sq_le x y)
  rw [Real.sqrt_mul hX] at hle
  linarith [neg_abs_le (dotP x y)]

/-- Коши–Буняковский, верхняя оценка: `|⟨x, y⟩| ≤ ‖x‖·‖y‖`. -/
theorem dotP_abs_le {n : ℕ} (x y : Fin n → ℝ) :
    |dotP x y| ≤ Real.sqrt (dotP x x) * Real.sqrt (dotP y y) := by
  have hX : 0 ≤ dotP x x := dotP_nonneg x
  have hY : 0 ≤ dotP y y := dotP_nonneg y
  have hle : |dotP x y| ≤ Real.sqrt (dotP x x * dotP y y) :=
    (Real.le_sqrt (abs_nonneg _) (mul_nonneg hX hY)).2 (by rw [sq_abs]; exact dotP_sq_le x y)
  rwa [Real.sqrt_mul hX] at hle

/-- `‖−γ·m‖² = γ²·‖m‖²`. -/
theorem dotP_neg_smul_sq {n : ℕ} (m : Fin n → ℝ) (γ : ℝ) :
    dotP (-γ • m) (-γ • m) = γ ^ 2 * dotP m m := by
  rw [dotP_smul_left, dotP_smul_right]; ring

/-- `‖∑_b v_b‖² ≤ |Ι|·∑_b ‖v_b‖²` (Коши–Буняковский по координатам). -/
theorem sum_norm_sq_le_card {n : ℕ} (ι : Type) [Fintype ι] (v : ι → Fin n → ℝ) :
    dotP (∑ b, v b) (∑ b, v b) ≤ (Fintype.card ι) * ∑ b, dotP (v b) (v b) := by
  have hcs : ∀ i, (∑ b, v b i) ^ 2 ≤ (Fintype.card ι) * ∑ b, (v b i) ^ 2 := by
    intro i
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b => (1:ℝ)) (fun b => v b i)
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  have key : (∑ i, (∑ b, v b i) ^ 2) ≤ (Fintype.card ι) * ∑ b, dotP (v b) (v b) := by
    calc (∑ i, (∑ b, v b i) ^ 2)
        ≤ ∑ i, ((Fintype.card ι : ℝ) * ∑ b, (v b i) ^ 2) := Finset.sum_le_sum (fun i _ => hcs i)
      _ = (Fintype.card ι) * ∑ i, ∑ b, (v b i) ^ 2 := by rw [Finset.mul_sum]
      _ = (Fintype.card ι) * ∑ b, ∑ i, (v b i) ^ 2 := by rw [Finset.sum_comm]
      _ = (Fintype.card ι) * ∑ b, dotP (v b) (v b) := by
          congr 1
          exact Finset.sum_congr rfl (fun b _ => by
            unfold dotP
            exact Finset.sum_congr rfl (fun i _ => sq (v b i)))
  have e : ∀ i, (∑ b, v b) i * (∑ b, v b) i = (∑ b, v b i) ^ 2 := by
    intro i; rw [Finset.sum_apply]; ring
  unfold dotP
  exact le_trans (Finset.sum_le_sum (fun i _ => le_of_eq (e i))) key

end Hagi.State.DotP
