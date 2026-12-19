import Mathlib.Tactic

/-!
# `mHC`: смесь перестановок не растягивает

HAGI v14: «4-lane Birkhoff mHC-4» — остаточная смесь координатных перестановок с
весами, сумма которых 1 (выпуклая комбинация, по Биркгофу–фон Нейману — дважды
стохастическая матрица). При малой глубине модель сама загнала веса в единичную
перестановку (`α = (0.96, 0.01, 0.01, 0.01)`), plain residual оказался лучше.

Здесь — сертификат безопасности такой смеси для двух веток: перестановка координат —
изометрия `ℓ²`; среднее двух векторов удовлетворяет параллелограмму; следовательно
`‖(σ₁·x + σ₂·x)/2‖² ≤ ‖x‖²`. Общий случай `k` веток — через тот же параллелограмм
(индукция), здесь не проведён.
-/

namespace Hagi.Model.MixPermutationContractive

open scoped BigOperators

variable {n ι : Type} [Fintype n] [Fintype ι]

/-- Квадрат `ℓ²`-нормы. -/
def n2 (x : n → ℝ) : ℝ := ∑ i, x i ^ 2
/-- Перестановка координат — изометрия. -/
theorem perm_isometry (σ : n ≃ n) (x : n → ℝ) : n2 (fun i => x (σ i)) = n2 x :=
  Fintype.sum_equiv σ _ _ (fun _ => rfl)
/-- Тождество параллелограмма. -/
theorem parallelogram (a b : n → ℝ) :
    n2 (fun i => (a i + b i) / 2) = (n2 a + n2 b) / 2 - n2 (fun i => a i - b i) / 4 := by
  simp only [n2]
  have h : ∀ i, ((a i + b i) / 2) ^ 2 = (a i ^ 2 + b i ^ 2) / 2 - (a i - b i) ^ 2 / 4 := by
    intro i; ring
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_div, Finset.sum_add_distrib]
theorem n2_nonneg (x : n → ℝ) : 0 ≤ n2 x := by
  unfold n2
  exact Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
/-- **2-веточная смесь контрактивных операторов контрактивна.** Если `‖T₁x‖² ≤ c₁`,
`‖T₂x‖² ≤ c₂`, то `‖(T₁x + T₂x)/2‖² ≤ (c₁ + c₂)/2`. -/
theorem avg_two_contractive (a b : n → ℝ) (c₁ c₂ : ℝ)
    (h1 : n2 a ≤ c₁) (h2 : n2 b ≤ c₂) :
    n2 (fun i => (a i + b i) / 2) ≤ (c₁ + c₂) / 2 := by
  rw [parallelogram a b]
  have := n2_nonneg (fun i => a i - b i)
  linarith
/-- **`mHC-2` из перестановок не растягивает.** -/
theorem mix_two_perms (σ₁ σ₂ : n ≃ n) (x : n → ℝ) :
    n2 (fun i => (x (σ₁ i) + x (σ₂ i)) / 2) ≤ n2 x := by
  have h := avg_two_contractive (fun i => x (σ₁ i)) (fun i => x (σ₂ i)) (n2 x) (n2 x)
    (perm_isometry σ₁ x).le (perm_isometry σ₂ x).le
  have h2 : (n2 x + n2 x) / 2 = n2 x := by ring
  rwa [h2] at h

/-- **Взвешенное среднее с весами-квадратами — контрактивно.** Если `Σ wᵢ² = 1` и
`‖aᵢ‖² ≤ c` для всех `i`, то `‖∑ wᵢ²·aᵢ‖² ≤ c` (Иенсен для выпуклой квадратичной функции,
через дискретный Коши–Буняковский). -/
theorem jensen_sq (w : ι → ℝ) (a : ι → n → ℝ) (c : ℝ)
    (hw : ∑ i, w i ^ 2 = 1) (ha : ∀ i, n2 (a i) ≤ c) :
    n2 (fun j => ∑ i, w i ^ 2 * a i j) ≤ c := by
  have hpoint : ∀ j, (∑ i, w i ^ 2 * a i j) ^ 2 ≤ ∑ i, w i ^ 2 * a i j ^ 2 := by
    intro j
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => w i) (fun i => w i * a i j)
    have heq : (∑ i, w i * (w i * a i j)) = ∑ i, w i ^ 2 * a i j := by
      apply Finset.sum_congr rfl; intro i _; ring
    have hl : (∑ i, w i ^ 2) * ∑ i, (w i * a i j) ^ 2 = ∑ i, w i ^ 2 * a i j ^ 2 := by
      rw [hw, one_mul]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [heq, hl] at h
    exact h
  unfold n2
  calc ∑ j, (∑ i, w i ^ 2 * a i j) ^ 2 ≤ ∑ j, ∑ i, w i ^ 2 * a i j ^ 2 :=
        Finset.sum_le_sum (fun j _ => hpoint j)
    _ = ∑ i, w i ^ 2 * n2 (a i) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        rw [n2, ← Finset.mul_sum]
    _ ≤ ∑ i, w i ^ 2 * c := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ha i) (sq_nonneg _))
    _ = c := by rw [← Finset.sum_mul, hw, one_mul]

/-- **`mHC` из `k` перестановок не растягивает.** Смесь `∑ wᵢ²·(σᵢ·x)` при `Σ wᵢ² = 1`
имеет `‖·‖² ≤ ‖x‖²` (выпуклая комбинация изометрий; при `k = 4` — «Birkhoff mHC-4»). -/
theorem mix_k_perms (w : ι → ℝ) (σ : ι → (n ≃ n)) (x : n → ℝ) (hw : ∑ i, w i ^ 2 = 1) :
    n2 (fun j => ∑ i, w i ^ 2 * x (σ i j)) ≤ n2 x :=
  jensen_sq w (fun i => fun j => x (σ i j)) (n2 x) hw
    (fun i => (perm_isometry (σ i) x).le)

end Hagi.Model.MixPermutationContractive
