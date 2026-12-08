import Hagi.Model.BatchCEDescent

/-!
# BatchCEDescentMgdaCode

Мост соответствия между Frank-Wolfe-решателем `mgda_weights` из HAGI_v2
(`hagi/selfmodel.py:35-60` на коммите `1ae924e`, волна 254) и точкой
минимальной нормы `batchGradientMinimizer` выпуклой оболочки сырых градиентов остатков.

Код нормализует градиенты задач (`G = g / (‖g‖ + 1e-12)`), стартует
из равномерной точки симплекса и делает не более 200 шагов Frank-Wolfe
с шагом `γ = 2 / (2 + t)`. Он останавливается, как только
`min_j ⟪G_j, d⟫ ≥ ‖d‖^2 - 1e-16` для смеси `d = ∑ α_j • G_j`
(selfmodel.py:48-50); затем веса обрезаются и перенормируются
(selfmodel.py:55-60), что является тождеством, если цикл был
войдён через проверку останова.

* `MgdaStationary v α ε` — эта проверка останова с допуском `ε`.
* `mgda_norm_sq_le_of_stationary`: `ε`-стационарная смесь `2ε`-субоптимальна
  по квадрату нормы относительно каждой точки оболочки (неравенство Юнга).
* `mgda_eq_of_stationary`: при `ε = 0` смесь — точка минимальной нормы
  (единственность через существующее `Hagi.Step.eq_of_mem_of_forall_norm_le`).
* `batchGradientMinimizer_eq_mgdaCodeDirection_of_stationary`: каноническая
  конкретизация на `batchResidualGradient`.

Честные ограничения: код решает задачу на
НОРМАЛИЗОВАННЫХ градиентах, поэтому каноническое утверждение применимо дословно,
только когда все градиенты задач имеют равную норму (например, тестовые пары);
при неравных нормах `d` кода — точка минимальной нормы нормализованной
оболочки, а не сырой. Прогон, исчерпавший 200 итераций без срабатывания
проверки останова, даёт лишь веса симплекса — из этого модуля не следует
никакого сертификата; оценка `2ε` — единственное приближённое утверждение.
-/

set_option relaxedAutoImplicit false

namespace Hagi.Model.BatchCEDescent

open Set InnerProductSpace

variable {d K : ℕ}

/-- Смесь градиентов задач, которую код строит по возвращённым весам. -/
noncomputable def mgdaCodeDirection (v : Fin K → EuclideanSpace ℝ (Fin d))
    (α : Fin K → ℝ) : EuclideanSpace ℝ (Fin d) :=
  ∑ j, α j • v j

/-- Веса лежат на симплексе: неотрицательны и в сумме дают единицу. -/
def SimplexWeights (α : Fin K → ℝ) : Prop :=
  (∀ j, 0 ≤ α j) ∧ ∑ j, α j = 1

/-- Проверка останова Frank-Wolfe из кода с допуском `ε`: каждая вершина
имеет выравнивание не меньше квадрата нормы смеси. -/
def MgdaStationary (v : Fin K → EuclideanSpace ℝ (Fin d))
    (α : Fin K → ℝ) (ε : ℝ) : Prop :=
  ∀ j, ‖mgdaCodeDirection v α‖ ^ 2 - ε ≤ ⟪v j, mgdaCodeDirection v α⟫_ℝ

/-- Каждая точка конечной оболочки — выпуклая комбинация
вершин, и её выравнивание с любым вектором — взвешенное среднее. -/
theorem inner_le_of_mem_convexHull_range [Nonempty (Fin K)]
    (v : Fin K → EuclideanSpace ℝ (Fin d))
    {c : EuclideanSpace ℝ (Fin d)}
    (hc : c ∈ convexHull ℝ (Set.range v)) (D : EuclideanSpace ℝ (Fin d))
    {m : ℝ} (hm : ∀ j, m ≤ ⟪v j, D⟫_ℝ) : m ≤ ⟪c, D⟫_ℝ := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hc
  obtain ⟨s, w, hw₀, hw₁, hc⟩ := hc
  have hc' : c = mgdaCodeDirection v (fun j => if j ∈ s then w j else 0) := by
    classical
    rw [← hc, Finset.affineCombination_eq_linear_combination _ _ _ hw₁, mgdaCodeDirection]
    simp
  have hβ₀ : ∀ j, 0 ≤ (if j ∈ s then w j else 0) :=
    fun j => by
      split_ifs with h
      · exact hw₀ j h
      · exact le_rfl
  have hβ₁ : ∑ j, (if j ∈ s then w j else 0) = 1 := by
    classical
    simpa using hw₁
  subst hc'
  classical
  simp only [mgdaCodeDirection, sum_inner]
  calc
    m = ∑ j, (if j ∈ s then w j else 0) * m := by rw [← Finset.sum_mul, hβ₁, one_mul]
    _ ≤ ∑ j, (if j ∈ s then w j else 0) * ⟪v j, D⟫_ℝ :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hm j) (hβ₀ j)
    _ = ∑ j, ⟪(if j ∈ s then w j else 0) • v j, D⟫_ℝ := by
      exact Finset.sum_congr rfl fun j _ => by rw [real_inner_smul_left]

/-- Смесь на симплексе лежит в выпуклой оболочке своих вершин. -/
theorem mgdaCodeDirection_mem_convexHull [Nonempty (Fin K)]
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (α : Fin K → ℝ)
    (hα : SimplexWeights α) :
    mgdaCodeDirection v α ∈ convexHull ℝ (Set.range v) := by
  rw [mgdaCodeDirection]
  exact (convex_convexHull ℝ _).sum_mem (fun j _ => hα.1 j) (by simpa using hα.2)
    (fun j _ => subset_convexHull ℝ _ ⟨j, rfl⟩)

/-- Стационарная смесь — точка оболочки минимальной нормы: любая точка `c`
оболочки выровнена со смесью не хуже, чем наименее выровненная вершина, а
неравенство Юнга превращает выравнивание в квадрат нормы. -/
theorem mgda_norm_sq_le_of_stationary [Nonempty (Fin K)]
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (α : Fin K → ℝ)
    (hα : SimplexWeights α) {ε : ℝ} (hstat : MgdaStationary v α ε)
    {c : EuclideanSpace ℝ (Fin d)}
    (hc : c ∈ convexHull ℝ (Set.range v)) :
    ‖mgdaCodeDirection v α‖ ^ 2 - 2 * ε ≤ ‖c‖ ^ 2 := by
  have hmem := mgdaCodeDirection_mem_convexHull v α hα
  have hcD : ‖mgdaCodeDirection v α‖ ^ 2 - ε ≤ ⟪c, mgdaCodeDirection v α⟫_ℝ :=
    inner_le_of_mem_convexHull_range v hc _ hstat
  have hDc : ‖mgdaCodeDirection v α‖ ^ 2 - ε ≤
      ⟪mgdaCodeDirection v α, c⟫_ℝ := by
    rw [real_inner_comm]
    exact hcD
  have hyoung : ⟪mgdaCodeDirection v α, c⟫_ℝ ≤
      (‖mgdaCodeDirection v α‖ ^ 2 + ‖c‖ ^ 2) / 2 := by
    have h := real_inner_le_norm (mgdaCodeDirection v α) c
    have hsq := sq_nonneg (‖mgdaCodeDirection v α‖ - ‖c‖)
    have hs2 := sq_nonneg (‖mgdaCodeDirection v α‖ + ‖c‖)
    linarith [h, hsq, hs2]
  have hy := (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp hyoung
  linarith [hDc, hy]

/-- Точная проверка останова из кода (нулевой допуск) делает смесь
канонической точкой минимальной нормы. -/
theorem mgda_eq_of_stationary [Nonempty (Fin K)]
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (α : Fin K → ℝ)
    (hα : SimplexWeights α)
    (hstat : MgdaStationary v α 0)
    {ω : EuclideanSpace ℝ (Fin d)}
    (hω : ω ∈ convexHull ℝ (Set.range v))
    (hmin : ∀ c ∈ convexHull ℝ (Set.range v), ‖ω‖ ≤ ‖c‖) :
    mgdaCodeDirection v α = ω := by
  have hle : ∀ c ∈ convexHull ℝ (Set.range v),
      ‖mgdaCodeDirection v α‖ ≤ ‖c‖ := by
    intro c hc
    have h := mgda_norm_sq_le_of_stationary v α hα hstat hc
    have hnn : 0 ≤ ‖c‖ ^ 2 := sq_nonneg _
    have hnn' : 0 ≤ ‖mgdaCodeDirection v α‖ ^ 2 := sq_nonneg _
    exact le_of_sq_le_sq (by nlinarith [h]) (norm_nonneg c)
  exact Hagi.Step.eq_of_mem_of_forall_norm_le (convex_convexHull ℝ _)
    (mgdaCodeDirection_mem_convexHull v α hα) hω hle hmin

/-- Конкретизация на каноне: веса, смесь нормализованных вершин по которым
проходит точная проверка останова кода, воспроизводят `batchGradientMinimizer`. -/
theorem batchGradientMinimizer_eq_mgdaCodeDirection_of_stationary
    {V : Type} [Fintype V] {B n : ℕ} [Nonempty (Fin B)]
    (X : Fin B → Matrix V (Fin n) ℝ) (θ : EuclideanSpace ℝ (Fin n))
    (y : Fin B → V) (α : Fin B → ℝ) (hα : SimplexWeights α)
    (hstat : MgdaStationary (fun b => batchResidualGradient (X b) θ (y b)) α 0) :
    mgdaCodeDirection (fun b => batchResidualGradient (X b) θ (y b)) α =
      batchGradientMinimizer X θ y :=
  mgda_eq_of_stationary _ α hα hstat (batchGradientMinimizer_mem X θ y)
    (fun c hc => batchGradientMinimizer_norm_le X θ y hc)

end Hagi.Model.BatchCEDescent

