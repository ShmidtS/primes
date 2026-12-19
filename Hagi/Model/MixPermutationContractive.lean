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

variable {n : Type} [Fintype n]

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

end Hagi.Model.MixPermutationContractive
