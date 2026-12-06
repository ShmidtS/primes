/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Step.GPMProjection

/-!
# GPMFreeRatio — доля градиента в свободном подпространстве GPM (триггер роста)

Отчёт hagi_opt: на 5-м домене защищённое подпространство GPM заполнилось до `0.7·d`,
градиент нового домена почти лёг в занятую часть, защита откатила обучение (ROLLBACK).
Вместо порога по рангу — измеряемая доля `rhoFree = ‖(I−UUᵀ)g‖²/‖g‖²`: если она ≤ τ,
GPM-проекция выбрасывает ≥ `1−τ` квадрата нормы градиента (`rhoFree_le_iff_lost`,
следствие `pythagoras_k`), обучаться в защищённом базисе нечему — расти
(`Net2Widen.rms_widen`) или открывать волокно (`fiberPythagoras`).
-/

namespace Hagi.Step.GPM
private theorem dot_pos_of_ne_zero (g : Fin n → ℝ) (hg : g ≠ 0) : 0 < dot g g := by
  have hnn : 0 ≤ dot g g := Finset.sum_nonneg fun i _ => mul_self_nonneg (g i)
  have hz : dot g g ≠ 0 := by
    intro h
    apply hg; funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (g j))).mp (by simpa [dot] using h)
    simpa using this i (Finset.mem_univ i)
  exact lt_of_le_of_ne hnn (Ne.symm hz)

/-- Доля градиента в свободном (незащищённом) подпространстве: `ρ_free = ‖(I−UUᵀ)g‖²/‖g‖²`
(отчёт hagi_opt: триггер насыщения GPM). -/
noncomputable def rhoFree (U : Fin k → (Fin n → ℝ)) (g : Fin n → ℝ) : ℝ :=
  dot (projOut U g) (projOut U g) / dot g g

/-- Насыщение: если `ρ_free ≤ τ`, то GPM-проекция выбрасывает `≥ 1−τ` квадрата нормы градиента —
обучение в защищённом подпространстве почти бессмысленно, нужен рост или
новое волокно (fiberPythagoras). -/
theorem rhoFree_le_iff_lost (U : Fin k → (Fin n → ℝ)) (hU : Orthonormal U) (g : Fin n → ℝ)
    (hg : g ≠ 0) (τ : ℝ) :
    rhoFree U g ≤ τ ↔ dot g g - dot (projOut U g) (projOut U g) ≥ (1 - τ) * dot g g := by
  have hgg : 0 < dot g g := dot_pos_of_ne_zero g hg
  rw [rhoFree, div_le_iff₀ hgg]
  constructor <;> intro h
  · linarith [pythagoras_k U hU g]
  · linarith [pythagoras_k U hU g]

/-- Свободная доля — между 0 и 1. -/
theorem rhoFree_nonneg (U : Fin k → (Fin n → ℝ)) (g : Fin n → ℝ) (hg : g ≠ 0) : 0 ≤ rhoFree U g := by
  have hgg : 0 < dot g g := dot_pos_of_ne_zero g hg
  unfold rhoFree; exact div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg _) hgg.le

/-- При ортонормальном `U` свободная доля ≤ 1 (проекция не увеличивает норму). -/
theorem rhoFree_le_one (U : Fin k → (Fin n → ℝ)) (hU : Orthonormal U) (g : Fin n → ℝ)
    (hg : g ≠ 0) : rhoFree U g ≤ 1 := by
  have hgg : 0 < dot g g := dot_pos_of_ne_zero g hg
  rw [rhoFree, div_le_one hgg]
  have := pythagoras_k U hU g
  have h : 0 ≤ ∑ j, dot (U j) g ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith

/-- После точного расширения ширины (`d₀ → d₁`) старые входы живут в первых `d₀`
координатах; градиент нового домена, лежащий в свежих `d₁ − d₀` измерениях, ортогонален
защищённому базису — свободная доля равна 1, GPM его не трогает (расти достаточно). -/
theorem rhoFree_eq_one_of_orth (U : Fin k → (Fin n → ℝ)) (hU : Orthonormal U) (g : Fin n → ℝ)
    (hg : dot g g ≠ 0) (horth : ∀ j, dot (U j) g = 0) : rhoFree U g = 1 := by
  have hp : projOut U g = g := projOut_of_orth U g horth
  rw [rhoFree, hp, div_self hg]

/-- Сигнал GPM-проектированного шага: `⟨g, projOut g⟩ = ‖projOut g‖²` (проекция ортогональна
выброшенной части), поэтому при `rhoFree ≤ τ` первое-order убывание CE от шага `η·projOut g`
составляет долю `≤ τ` от убывания полного шага `η·g`: τ — это допустимая доля потери сигнала. -/
theorem dot_projOut_self (U : Fin k → (Fin n → ℝ)) (hU : Orthonormal U) (g : Fin n → ℝ) :
    dot g (projOut U g) = dot (projOut U g) (projOut U g) := by
  have hd := proj_decomp U g
  have horth : dot (projOut U g) (∑ j, dot (U j) g • U j) = 0 := by
    rw [dot_comm, dot_sum_left]
    exact Finset.sum_eq_zero fun j _ => by
      rw [dot_comm (U j) (projOut U g), projOut_orth U hU j g]; ring
  have key : dot (g - projOut U g) (projOut U g) = 0 := by
    have hsub : g - projOut U g = ∑ j, dot (U j) g • U j := by
      apply sub_eq_of_eq_add
      rw [add_comm]
      exact hd
    rw [hsub, dot_comm, horth]
  have := dot_sub_left g (projOut U g) (projOut U g)
  rw [key] at this
  linarith
/-- Насыщение `rhoFree ≤ τ` ⇔ сигнал GPM-проектированного шага `⟨g, Pg⟩` составляет
долю `≤ τ` квадрата нормы градиента: τ — допустимая доля потери сигнала за шаг. -/
theorem signal_share_le (U : Fin k → (Fin n → ℝ)) (hU : Orthonormal U) (g : Fin n → ℝ)
    (hg : dot g g ≠ 0) (τ : ℝ) (h : rhoFree U g ≤ τ) :
    dot g (projOut U g) ≤ τ * dot g g := by
  have hpos : 0 < dot g g := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (Ne.symm hg)
  unfold rhoFree at h
  have := (div_le_iff₀ hpos).mp h
  rw [dot_projOut_self U hU g]
  exact this

/-- Матричный вес `G : Fin k → (Fin n → ℝ)` (столбцы `G j`): код считает `ρ` по Фробениусу;
это в точности взвешенное среднее столбцовых `rhoFree` с весами `‖G j‖²`. -/
theorem rhoFree_matrix_eq (U : Fin r → (Fin n → ℝ)) (hU : Orthonormal U) {k : ℕ} (G : Fin k → (Fin n → ℝ))
    (hG : 0 < ∑ j, dot (G j) (G j)) :
    (∑ j, dot (projOut U (G j)) (projOut U (G j))) / (∑ j, dot (G j) (G j))
      = (∑ j, dot (G j) (G j) * rhoFree U (G j)) / (∑ j, dot (G j) (G j)) := by
  rw [Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hz : dot (G j) (G j) = 0
  · have h0 : G j = 0 := by
      funext i
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg ((G j) i))).mp hz
      simpa using h i (Finset.mem_univ i)
    have hp : projOut U 0 = 0 := by
      have := projOut_smul U (0:ℝ) (0 : Fin n → ℝ)
      simpa using this
    simp [h0, hp, dot]
  · unfold rhoFree
    field_simp [hz]
/-- **Норма GPM-проекции через ρ_free:** `‖g_⊥‖² = ρ_free·‖g‖²`. -/
theorem proj_norm_sq_eq_rhoFree (U : Fin k → (Fin n → ℝ)) (g : Fin n → ℝ) (hg : g ≠ 0) :
    dot (projOut U g) (projOut U g) = rhoFree U g * dot g g := by
  rw [rhoFree, div_mul_cancel₀ _ (ne_of_gt (dot_pos_of_ne_zero g hg))]

/-- **Обоснование WIDEN_MIN_RHO (HAGI_v2 fced513).** Если после расширения свободная доля
`ρ_free ≤ ρ_min`, то следующий GPM-шаг имеет норму `≤ √ρ_min·‖g‖`: расширение, после
которого `ρ_free` не достигла минимума, «не окупается» — градиент почти целиком в
защищённом подпространстве. При `ρ_min = 0.025` шаг `≤ 0.158·‖g‖`. Поэтому правило
«рост принят ⇔ ρ_free(after) ≥ max(ρ_free(before), ρ_min)» необходимо. -/
theorem widen_min_rho_step_bound (U : Fin k → (Fin n → ℝ)) (g : Fin n → ℝ) (hg : g ≠ 0)
    (ρmin : ℝ) (hρ : rhoFree U g ≤ ρmin) :
    Real.sqrt (dot (projOut U g) (projOut U g)) ≤ Real.sqrt ρmin * Real.sqrt (dot g g) := by
  rw [proj_norm_sq_eq_rhoFree U g hg, Real.sqrt_mul (rhoFree_nonneg U g hg)]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hρ) (Real.sqrt_nonneg _)

end Hagi.Step.GPM
