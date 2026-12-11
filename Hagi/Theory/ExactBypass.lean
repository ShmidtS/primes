/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Math.Info.InfoCore
set_option linter.unusedSectionVars false

/-!
# ExactBypass — нулевой CE символьного bypass на PROVEN_EXACT-покрытии

HAGI_v2 Exact-First
Residual Coupling — детерминированные паттерны перехватываются
символьными экспертами с сертификатом PROVEN_EXACT (0 нейронных
FLOP на покрытых позициях), остаток — нейронным ядром
(z_joint = z_core + Σ g·α·φ; связанные модули Unified/DerivAlong,
`CECoupledShortcut`). Этот модуль — теорема корректности в
вероятностной семантике: если предсказатель ставит вероятность
1 на истинный байт, точечный log-loss равен −ln 1 = 0 РОВНО,
суммарный CE-вклад покрытия нулевой, и общий CE
разлагается линейно: CE_total = 0 + CE_residual (позиции
независимы — обоснование GapBuffer-архитектуры).

Модель (честная, KISS):

* позиция `x : ι` абстрактна; `p x : ℝ` — вероятность,
  назначенная истинному байту (ВХОД модели; калибровка p и
  способ её получения из символьного сертификата не
  утверждаются);
* `cePoint p = -Real.log p` — точечный log-loss. `Real.log`
  на p ≤ 0 даёт junk-значение, поэтому нулевой CE утверждается
  ТОЛЬКО при p = 1, а ошибочное покрытие (p = 0 на истинном
  байте) закрывается отрицанием гейта: сертификат отвергается,
  «CE = −ln 0» физически не вычисляется;
* покрытие — явный список позиций `xs : List ι` (конечность
  структурная).

Не утверждается: скорость исполнения, калибровка, агрегация
байтов внутри одной позиции (это делает канонический
`Hagi.Core.ceOneHot`, мост ниже), общность на непокрытых
позициях.
-/

set_option relaxedAutoImplicit false

namespace Hagi.Theory.ExactBypass

variable {ι : Type}

/-- Поточечный log-loss: `-log p`, где `p` — вероятность, назначенная
истинному байту. -/
noncomputable def cePoint (p : ℝ) : ℝ := -Real.log p

/-- Суммарный CE по конечному списку позиций (биты независимы:
сумма, а не совместный нормализатор). -/
noncomputable def ceSum (p : ι → ℝ) (xs : List ι) : ℝ :=
  (xs.map fun x => cePoint (p x)).sum

/-- Честный гейт PROVEN_EXACT: покрытие сертифицировано только
тогда, когда истинному байту в каждой покрытой позиции назначена
вероятность 1. -/
def ExactGate (p : ι → ℝ) (xs : List ι) : Prop := ∀ x ∈ xs, p x = 1

/-- Ядро: предиктор, кладущий вероятность 1 на истинный байт, имеет
поточечный CE в точности `-ln 1 = 0`. -/
theorem ce_pointwise_of_prob_one (p : ℝ) (h : p = 1) :
    cePoint p = 0 := by
  rw [h, cePoint, Real.log_one, neg_zero]

/-- Вклад покрытия PROVEN_EXACT в суммарный CE в
точности нулевой. -/
theorem ce_covered_zero (p : ι → ℝ) (xs : List ι)
    (h : ∀ x ∈ xs, p x = 1) : ceSum p xs = 0 := by
  unfold ceSum
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hv
  rw [← hxe, h x hx]
  exact ce_pointwise_of_prob_one 1 rfl

/-- Линейность по позициям (независимые биты): CE аддитивен вдоль
разбиения последовательности. -/
theorem ce_split (p : ι → ℝ) (xs ys : List ι) :
    ceSum p (xs ++ ys) = ceSum p xs + ceSum p ys := by
  unfold ceSum
  rw [List.map_append, List.sum_append]

/-- Линейное разложение: на смешанной последовательности (сначала
покрытые позиции, где p = 1, затем позиции остатка) суммарный CE
равен одному лишь остаточному CE — покрытая часть даёт вклад,
равный в точности нулю. -/
theorem ce_total_eq_residual (p : ι → ℝ) (cov res : List ι)
    (h : ∀ x ∈ cov, p x = 1) :
    ceSum p (cov ++ res) = ceSum p res := by
  rw [ce_split, ce_covered_zero p cov h, zero_add]

/-- Корректность гейта: сертифицированное покрытие вносит в точности
нулевой CE. -/
theorem exact_gate_sound (p : ι → ℝ) (xs : List ι)
    (h : ExactGate p xs) : ceSum p xs = 0 :=
  ce_covered_zero p xs h

/-- Гейт отклоняет ошибочное покрытие: вероятность 0 на истинном байте
в покрытой позиции запрещает сертификат PROVEN_EXACT
(бесконечный log-loss — отклонённый сертификат, а не вычисленное
значение). -/
theorem exact_gate_rejects_zero (p : ι → ℝ) (xs : List ι) (x₀ : ι)
    (hx₀ : x₀ ∈ xs) (hz : p x₀ = 0) : ¬ ExactGate p xs := fun h =>
  zero_ne_one (hz ▸ h x₀ hx₀)

/-- Мост к каноническому SSOT для CE (семантика логитов): если
каноническая softmax-вероятность истинного байта в точности 1,
то канонический `Hagi.Core.ceOneHot` в этой позиции в точности ноль.
Композиция с модулями Unified/DerivAlong и `CECoupledShortcut`
проходит через этот общий SSOT.
Типы этих модулей здесь не дублируются. -/
theorem ceOneHot_eq_zero_of_softmaxP_eq_one {k : Type} [Fintype k]
    [Nonempty k] (z : k → ℝ) (t : k)
    (h : Hagi.Core.softmaxP z t = 1) : Hagi.Core.ceOneHot t z = 0 := by
  have hpos : 0 < ∑ v, Real.exp (z v) := Hagi.Core.exp_sum_pos z
  have hsum : ∑ v, Real.exp (z v) = Real.exp (z t) := by
    simp only [Hagi.Core.softmaxP, Hagi.Prelude.softDef] at h
    rw [div_eq_one_iff_eq hpos.ne'] at h
    exact h.symm
  show Hagi.Core.lse z - z t = 0
  unfold Hagi.Core.lse
  rw [hsum, Real.log_exp, sub_self]

end Hagi.Theory.ExactBypass
