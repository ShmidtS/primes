import Hagi.Core.Hadamard

/-!
# BraidedTensorLab: тернарный Штрассен через `D₁₂₃(7)` и циклы эндоморфизмов

Лаборатория `Left ⋈ Right`: численно найденные code-agent'ом факты, которые
проверяемы в Lean точно (независимо перепроверены в NumPy/SymPy).

* `strassen_ternary_mul` — слепо переоткрытая факторизация `<2,2,2>` ранга 7
  (умножение матриц 2×2 за 7 умножений) с коэффициентами `{-1,0,1}`:
  свёртка копирующего тензора `D₁₂₃(7)` с `U,V,W` даёт тензор умножения.
* `cycle_perm_of_finite` — из `μ₁μ₂μ₃ = 1` в группе следуют циклические
  перестановки («recursive identity» диаграммы Left).
* `copyTensor3_perm_inv` — `D₁₂₃(d)` инвариантен относительно S_d и только
  относительно него (причина `AlignedMerge.swiglu_perm_invariant`).
* `euler_top_casimir` — волчок Эйлера `dL/dt = L × I⁻¹L` сохраняет `‖L‖²` и
  `E = ∑ L_i²/I_i` — два точных закона, найденных SVD нуль-пространства.
-/

namespace Hagi.Core.BraidedTensorLab

/-! ### Штрассен, тернарная версия -/

/-- Семь произведений Штрассена как тернарные линейные формы от элементов
`a..h` двух матриц `A = [[a,b],[c,d]]`, `B = [[e,f],[g,h]]`. -/
def strassenM (a b c d e f g h : ℝ) : Fin 7 → ℝ :=
  ![(-b + c) * (e + h), c * (f - h), (-b) * (-e + g), (-a - b) * e,
    (b + d) * (-g - h), (a + c) * (-e - f), (-c - d) * h]

/-- **Произведение 2×2 восстанавливается из семи произведений с коэффициентами
`{-1,0,1}`** — тензор умножения имеет ранг ≤ 7. -/
theorem strassen_ternary_mul (a b c d e f g h : ℝ) :
    (-strassenM a b c d e f g h 2 - strassenM a b c d e f g h 3 = a * e + b * g) ∧
    (-strassenM a b c d e f g h 0 - strassenM a b c d e f g h 1
        + strassenM a b c d e f g h 3 - strassenM a b c d e f g h 5 = a * f + b * h) ∧
    (strassenM a b c d e f g h 0 + strassenM a b c d e f g h 2
        - strassenM a b c d e f g h 4 + strassenM a b c d e f g h 6 = c * e + d * g) ∧
    (strassenM a b c d e f g h 1 - strassenM a b c d e f g h 6 = c * f + d * h) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [strassenM] <;> ring

/-! ### Циклическая перестановка в группе -/

variable {G : Type*} [Group G]

/-- В группе из `μ₁μ₂μ₃ = 1` следуют циклические перестановки. -/
theorem cycle_perm_of_finite (μ₁ μ₂ μ₃ : G) (h : μ₁ * μ₂ * μ₃ = 1) :
    μ₂ * μ₃ * μ₁ = 1 ∧ μ₃ * μ₁ * μ₂ = 1 := by
  have key : μ₂ * μ₃ = μ₁⁻¹ := by
    rw [mul_assoc] at h
    exact Eq.symm (DivisionMonoid.inv_eq_of_mul μ₁ (μ₂ * μ₃) h)
  refine ⟨?_, ?_⟩
  · rw [key]; group
  · calc μ₃ * μ₁ * μ₂ = μ₃ * (μ₁ * μ₂ * μ₃) * μ₃⁻¹ := by group
      _ = μ₃ * 1 * μ₃⁻¹ := by rw [h]
      _ = 1 := by group

/-! ### Копирующий тензор `D₁₂₃` -/

/-- Диагональный копирующий тензор `D₁₂₃(d)_{ijk} = δ_{ij}δ_{jk}`. -/
def copyTensor3 (d : ℕ) : Fin d → Fin d → Fin d → ℝ :=
  fun i j k => if i = j ∧ j = k then 1 else 0

/-- `D₁₂₃` инвариантен относительно одновременной перестановки всех трёх
индексов (симметрия S_d); под общим GL(V) он не инвариантен. -/
theorem copyTensor3_perm_inv (d : ℕ) (σ : Equiv.Perm (Fin d)) (i j k : Fin d) :
    copyTensor3 d (σ i) (σ j) (σ k) = copyTensor3 d i j k := by
  unfold copyTensor3
  simp only [σ.injective.eq_iff]

/-! ### Волчок Эйлера -/

/-- Уравнения Эйлера для асимметричного волчка: `dL/dt = L × I⁻¹L`,
`ω_i = L_i / I_i`. -/
noncomputable def eulerFlow (I L : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => L 1 * (L 2 / I 2) - L 2 * (L 1 / I 1)
  | 1 => L 2 * (L 0 / I 0) - L 0 * (L 2 / I 2)
  | _ => L 0 * (L 1 / I 1) - L 1 * (L 0 / I 0)

/-- **Два закона сохранения волчка Эйлера.** Вдоль потока `dL/dt = eulerFlow`
скалярное произведение `⟨L, dL/dt⟩ = 0` (сохраняется `‖L‖²`, Казимир) и
`⟨L ∘ I⁻¹, dL/dt⟩ = 0` (сохраняется энергия `E = ∑ L_i²/I_i`). -/
theorem euler_top_casimir (I L : Fin 3 → ℝ) :
    (∑ i, L i * eulerFlow I L i = 0) ∧
    (∑ i, (L i / I i) * eulerFlow I L i = 0) := by
  refine ⟨?_, ?_⟩ <;> simp only [eulerFlow, Fin.sum_univ_three] <;> field_simp <;> ring

end Hagi.Core.BraidedTensorLab
