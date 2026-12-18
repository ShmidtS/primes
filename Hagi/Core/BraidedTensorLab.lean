import Hagi.Core.Hadamard

/-!
# BraidedTensorLab: тернарный Штрассен через `D₁₂₃(7)` и циклы эндоморфизмов

Лаборатория `Left ⋈ Right`: численно найденные code-agent'ом факты, которые
проверяемы в Lean точно (независимо перепроверены в NumPy/SymPy).

* `strassen_ternary_mul` — слепо переоткрытая факторизация `<2,2,2>` ранга 7
  (умножение матриц 2×2 за 7 умножений) с коэффициентами `{-1,0,1}`:
  свёртка копирующего тензора `D₁₂₃(7)` с `U,V,W` даёт тензор умножения.
* `laderman_ternary_mul` — `<3,3,3>` за 23 умножения (Ладерман 1976), коэффициенты
  `{-1,0,1}`; предел тернарного поиска code-agent'а (R = 22 не найден).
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

/-! ### Ладерман `<3,3,3>` за 23 умножения -/

/-- 23 произведения Ладермана (ранг 23 для `<3,3,3>`) как тернарные линейные формы;
`a`, `b` — строки матриц 3×3. -/
def ladermanM (a b : Fin 9 → ℝ) : Fin 23 → ℝ :=
  ![
    ((a 1) + (a 5)) * (-(b 3) + (b 6) + (b 8)),
    (-(a 0) - (a 2) + (a 5) + (a 6) + (a 8)) * ((b 7)),
    ((a 5)) * (-(b 3) + (b 6)),
    ((a 1) + (a 5) - (a 7)) * ((b 3) - (b 6) - (b 7)),
    (-(a 2) + (a 5)) * (-(b 8)),
    (-(a 0) + (a 6)) * ((b 0) - (b 6)),
    (-(a 0)) * ((b 2)),
    (-(a 0) + (a 5) + (a 6) + (a 8)) * (-(b 1) + (b 2) + (b 7)),
    (-(a 5) - (a 8)) * (-(b 1) + (b 2) + (b 7) - (b 8)),
    ((a 3) - (a 4) + (a 5) + (a 6) - (a 7) + (a 8)) * (-(b 1) + (b 2)),
    ((a 1) + (a 2)) * (-(b 6) - (b 8)),
    ((a 1) + (a 3) - (a 4) - (a 7)) * (-(b 4)),
    ((a 1) + (a 7)) * (-(b 5)),
    ((a 0) - (a 6)) * ((b 1) - (b 7)),
    ((a 3) - (a 4) - (a 7)) * ((b 1) - (b 2) + (b 4)),
    (-(a 3)) * ((b 0) + (b 3)),
    ((a 3)) * ((b 1) + (b 4)),
    ((a 1) - (a 7)) * (-(b 3) - (b 4) + (b 6) + (b 7)),
    (-(a 0) - (a 1) - (a 2) + (a 6) + (a 7) + (a 8)) * ((b 6) + (b 7)),
    ((a 0)) * (-(b 0)),
    (-(a 3) + (a 4) + (a 5)) * (-(b 3)),
    ((a 4) + (a 7)) * ((b 1) - (b 2) + (b 4) - (b 5)),
    ((a 1)) * ((b 3) + (b 5) - (b 6) - (b 8))]

/-- **Умножение 3×3 за 23 умножения с коэффициентами из {-1,0,1}** (Ладерман 1976):
тензор <3,3,3> имеет ранг ≤ 23. Проверено символьно (остаток 0). -/
theorem laderman_ternary_mul (a b : Fin 9 → ℝ) :
    ((- ladermanM a b 0)+(ladermanM a b 2)+(- ladermanM a b 4)+(- ladermanM a b 10)+(- ladermanM a b 19) = a 0 * b 0+a 1 * b 3+a 2 * b 6) ∧
    ((- ladermanM a b 1)+(- ladermanM a b 6)+(ladermanM a b 7)+(- ladermanM a b 9)+(- ladermanM a b 11)+(- ladermanM a b 14) = a 0 * b 1+a 1 * b 4+a 2 * b 7) ∧
    ((ladermanM a b 0)+(- ladermanM a b 2)+(ladermanM a b 4)+(- ladermanM a b 6)+(ladermanM a b 22) = a 0 * b 2+a 1 * b 5+a 2 * b 8) ∧
    ((ladermanM a b 2)+(- ladermanM a b 15)+(- ladermanM a b 20) = a 3 * b 0+a 4 * b 3+a 5 * b 6) ∧
    ((- ladermanM a b 2)+(- ladermanM a b 3)+(ladermanM a b 11)+(ladermanM a b 16)+(- ladermanM a b 17) = a 3 * b 1+a 4 * b 4+a 5 * b 7) ∧
    ((ladermanM a b 0)+(- ladermanM a b 2)+(ladermanM a b 12)+(- ladermanM a b 14)+(ladermanM a b 16)+(- ladermanM a b 21)+(ladermanM a b 22) = a 3 * b 2+a 4 * b 5+a 5 * b 8) ∧
    ((- ladermanM a b 0)+(- ladermanM a b 1)+(- ladermanM a b 3)+(- ladermanM a b 4)+(ladermanM a b 5)+(- ladermanM a b 10)+(ladermanM a b 18)+(- ladermanM a b 19) = a 6 * b 0+a 7 * b 3+a 8 * b 6) ∧
    ((ladermanM a b 2)+(ladermanM a b 3)+(- ladermanM a b 6)+(ladermanM a b 7)+(- ladermanM a b 9)+(- ladermanM a b 11)+(- ladermanM a b 13)+(- ladermanM a b 14)+(ladermanM a b 17) = a 6 * b 1+a 7 * b 4+a 8 * b 7) ∧
    ((- ladermanM a b 0)+(ladermanM a b 2)+(- ladermanM a b 6)+(ladermanM a b 7)+(ladermanM a b 8)+(- ladermanM a b 12)+(- ladermanM a b 13)+(- ladermanM a b 22) = a 6 * b 2+a 7 * b 5+a 8 * b 8) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [ladermanM] <;> ring

end Hagi.Core.BraidedTensorLab
