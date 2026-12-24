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

section Payback

/-! **DEPRECATED (аудит 1.1.7).** `widen_payback_iff`, `widen_payback_dB_upper`,
`widen_payback_selfconsistent` — квадратичный порог `ρ_min ≥ (2λ_B δB/(kη gmin²))²`.
Они смешивают **верхнюю** оценку нормы шага `‖Pg‖ ≤ √ρ‖g‖` с **нижней** границей спуска:
реальное снижение `≥ η·ρ·‖g‖²/2` линейно по `ρ` (`gpm_step_descent_linear`), поэтому
квадратичный порог занижен и окупаемость не гарантирована. Корректная версия —
`widen_payback_linear` (`ρ ≥ 4λ_B δB/(kη gmin²)`). Теоремы сохранены как
условные тождества и как контрпример к рассуждению; использовать `widen_payback_linear`. -/

/-- **Окупаемость widen'а за k шагов (WIDEN_MIN_RHO × budget gate 14p).** После widen с
`ρ_free ≥ ρ_min` GPM-шаг имеет норму `≤ √ρ_min·‖g‖` (`widen_min_rho_step_bound`); при
шаге вдоль проекции градиента и L-гладкой CE снижение `ΔE_t ≈ η·√ρ_min·‖g_t‖²`.
Если `‖g_t‖ ≥ gmin > 0` на k шагах, суммарный `dE ≥ k·η·√ρ_min·gmin²`, и widen
окупается (`dE ≥ 2·λ_B·δB`, 14p) ровно при
`ρ_min ≥ (2·λ_B·δB / (k·η·gmin²))²` — это нижняя граница WIDEN_MIN_RHO. -/
theorem widen_payback_iff (lamB δB η gmin ρ : ℝ) (k : ℕ)
    (hlamB : 0 ≤ lamB) (hδB : 0 ≤ δB) (hη : 0 < η) (hgmin : 0 < gmin) (hk : 0 < k) (hρ : 0 ≤ ρ) :
    2 * lamB * δB ≤ (k : ℝ) * η * Real.sqrt ρ * gmin ^ 2 ↔
      (2 * lamB * δB / ((k : ℝ) * η * gmin ^ 2)) ^ 2 ≤ ρ := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hA : (0:ℝ) < (k : ℝ) * η * gmin ^ 2 := by positivity
  have hB : (0:ℝ) ≤ 2 * lamB * δB := by positivity
  constructor
  · intro h
    have h1 : 2 * lamB * δB / ((k : ℝ) * η * gmin ^ 2) ≤ Real.sqrt ρ := by
      rw [div_le_iff₀ hA]
      convert h using 1 ; ring
    have h1' : 0 ≤ 2 * lamB * δB / ((k : ℝ) * η * gmin ^ 2) := by positivity
    calc (2 * lamB * δB / ((k : ℝ) * η * gmin ^ 2)) ^ 2 ≤ Real.sqrt ρ ^ 2 := pow_le_pow_left₀ h1' h1 2
      _ = ρ := Real.sq_sqrt hρ
  · intro h
    have h1 : 2 * lamB * δB / ((k : ℝ) * η * gmin ^ 2) ≤ Real.sqrt ρ := by
      have h1' : 0 ≤ 2 * lamB * δB / ((k : ℝ) * η * gmin ^ 2) := by positivity
      exact (Real.le_sqrt h1' hρ).mpr h
    rw [div_le_iff₀ hA] at h1
    convert h1 using 1 ; ring

/-- **Следствие при `ρ ≤ 1` (ρ_free — доля): окупаемость требует `δB ≤ k·η·gmin²/(2·λ_B)`.**
Числовые примеры (k, η, gmin из кода) — в TO-CODE 14u: widen'ы с `δB = dparams/P` порядка
0.02 нат (ширина +25%) не окупаются при реалистичных gmin, а порог WIDEN_MIN_RHO их пропускает. -/
theorem widen_payback_dB_upper (lamB δB η gmin ρ : ℝ) (k : ℕ)
    (hlamB : 0 < lamB) (hδB : 0 ≤ δB) (hη : 0 < η) (hgmin : 0 < gmin) (hk : 0 < k) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hpay : 2 * lamB * δB ≤ (k : ℝ) * η * Real.sqrt ρ * gmin ^ 2) :
    δB ≤ (k : ℝ) * η * gmin ^ 2 / (2 * lamB) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hs1 : Real.sqrt ρ ≤ 1 := by
    nlinarith [Real.sq_sqrt hρ, Real.sqrt_nonneg ρ]
  have h := mul_le_mul_of_nonneg_left hs1 (mul_nonneg (mul_nonneg hk'.le hη.le) (sq_nonneg gmin))
  have h2 : (k : ℝ) * η * Real.sqrt ρ * gmin ^ 2 ≤ (k : ℝ) * η * 1 * gmin ^ 2 := by
    nlinarith [h]
  refine (le_div_iff₀ (by linarith : 0 < 2 * lamB)).2 ?_
  nlinarith [hpay, h2]

/-- **Самосогласованная окупаемость: если свободная доля после widen пропорциональна
новому блоку, `ρ = δB/λ_B` (новые оси полностью свободны, биты блока `λ_B·δB`), то
условие 14t `2λ_B·δB ≤ k·η·√ρ·gmin²` равносильно `√δB ≤ k·η·gmin²/(2λ_B)`, т.е.
`δB ≤ (k·η·gmin²/(2·λ_B))²`. Это оптимальный размер блока роста: малый блок даёт
мало свободы (шаг ≤ √ρ·‖g‖), большой — дорого стоит; квадратичная граница замыкает
оба ограничения. -/
theorem widen_payback_selfconsistent (lamB δB η gmin : ℝ) (k : ℕ)
    (hlamB : 0 < lamB) (hδB : 0 < δB) (hη : 0 < η) (hgmin : 0 < gmin) (hk : 0 < k)
    (hρ : lamB * (2 * lamB * δB / ((k : ℝ) * η * gmin ^ 2)) ^ 2 ≤ δB) :
    2 * lamB * δB ≤ (k : ℝ) * η * Real.sqrt (δB / lamB) * gmin ^ 2 := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hA : (0:ℝ) < (k : ℝ) * η * gmin ^ 2 := by positivity
  -- из hρ: λ_B·(2λ_B δB/(kη gmin²))² ≤ δB  ⇔  (2λ_B δB/(kη gmin²))² ≤ δB/λ_B
  have hρ' : (2 * lamB * δB / ((k : ℝ) * η * gmin ^ 2)) ^ 2 ≤ δB / lamB := by
    exact (le_div_iff₀ hlamB).mpr (by rw [mul_comm]; exact hρ)
  have h1 : 2 * lamB * δB / ((k : ℝ) * η * gmin ^ 2) ≤ Real.sqrt (δB / lamB) := by
    have h1' : 0 ≤ 2 * lamB * δB / ((k : ℝ) * η * gmin ^ 2) := by positivity
    exact (Real.le_sqrt h1' (div_pos hδB hlamB).le).mpr hρ'
  rw [div_le_iff₀ hA] at h1
  convert h1 using 1 ; ring

/-- **ИСПРАВЛЕНИЕ `widen_payback_iff` (нормировка шага).** `widen_payback_iff` смешивал
`√ρ` (из верхней границы нормы `‖Pg‖ ≤ √ρ‖g‖`) с `gmin²` как если бы это была нижняя граница
снижения CE. Правильная оценка: для шага `θ' = θ − η·Pg` на L-гладкой CE
(`E₁ ≤ E₀ − η·⟨g, Pg⟩ + (L/2)·η²·‖Pg‖²`), с `⟨g, Pg⟩ = ‖Pg‖²` и `‖Pg‖² = ρ_free·‖g‖²`:
`ΔE ≥ η·‖Pg‖²·(1 − Lη/2) ≥ (ρ·‖g‖²/2)·η` при `η ≤ 1/L` — **линейно по ρ**, без квадрата. -/
theorem gpm_step_descent_linear (U : Fin k → (Fin n → ℝ)) (hU : Orthonormal U)
    (g : Fin n → ℝ) (hg : g ≠ 0) (L η E₀ E₁ : ℝ)
    (hL : 0 < L) (hη : 0 < η) (hηL : η ≤ 1 / L)
    (hsmooth : E₁ ≤ E₀ - η * (g ⬝ᵥ projOut U g) + L / 2 * (η ^ 2 * dot (projOut U g) (projOut U g))) :
    E₀ - E₁ ≥ (rhoFree U g * dot g g / 2) * η := by
  have hself : g ⬝ᵥ projOut U g = dot (projOut U g) (projOut U g) := dot_projOut_self U hU g
  have hrho : dot (projOut U g) (projOut U g) = rhoFree U g * dot g g := proj_norm_sq_eq_rhoFree U g hg
  rw [hself, hrho] at hsmooth
  have hρ : 0 ≤ rhoFree U g := rhoFree_nonneg U g hg
  have hgg : 0 ≤ dot g g := (dot_pos_of_ne_zero g hg).le
  have hprod : 0 ≤ rhoFree U g * dot g g := mul_nonneg hρ hgg
  have hlin : L / 2 * (η ^ 2 * (rhoFree U g * dot g g)) ≤ (rhoFree U g * dot g g) * η / 2 := by
    have hη2 : η ^ 2 ≤ η / L := by
      calc η ^ 2 = η * η := by ring
        _ ≤ η * (1 / L) := mul_le_mul_of_nonneg_left hηL hη.le
        _ = η / L := by ring
    have h1 : η ^ 2 * (rhoFree U g * dot g g) ≤ (η / L) * (rhoFree U g * dot g g) :=
      mul_le_mul_of_nonneg_right hη2 hprod
    calc L / 2 * (η ^ 2 * (rhoFree U g * dot g g))
        ≤ L / 2 * ((η / L) * (rhoFree U g * dot g g)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (rhoFree U g * dot g g) * η / 2 := by field_simp [ne_of_gt hL]
  linarith

/-- **Окупаемость widen'а — исправленная (линейная по ρ):** за k шагов с `‖g_t‖² ≥ gmin²`
`dE ≥ k·η·ρ·gmin²/2`; widen окупается (`dE ≥ 2λ_B·δB`) при `ρ ≥ 4·λ_B·δB/(k·η·gmin²)` —
без квадрата (ср. `widen_payback_iff`, где порог был квадратичным и заниженным). -/
theorem widen_payback_linear (lamB δB η gmin ρ : ℝ) (k : ℕ)
    (hδB : 0 ≤ δB) (hη : 0 < η) (hgmin : 0 < gmin) (hk : 0 < k) (hρ : 0 ≤ ρ) :
    2 * lamB * δB ≤ (k : ℝ) * η * ρ * gmin ^ 2 / 2 ↔ 4 * lamB * δB / ((k : ℝ) * η * gmin ^ 2) ≤ ρ := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hA : (0:ℝ) < (k : ℝ) * η * gmin ^ 2 := by positivity
  constructor
  · intro h
    have h1 : 4 * lamB * δB ≤ (k : ℝ) * η * ρ * gmin ^ 2 := by linarith
    have h2 : (k : ℝ) * η * ρ * gmin ^ 2 = ρ * ((k : ℝ) * η * gmin ^ 2) := by ring
    rw [h2] at h1
    exact (div_le_iff₀ hA).2 h1
  · intro h
    have h1 : 4 * lamB * δB ≤ ρ * ((k : ℝ) * η * gmin ^ 2) := (div_le_iff₀ hA).mp h
    have h2 : ρ * ((k : ℝ) * η * gmin ^ 2) = (k : ℝ) * η * ρ * gmin ^ 2 := by ring
    rw [h2] at h1
    linarith

end Payback

theorem projOut_eq_sub (U : Fin k → (Fin n → ℝ)) (y : Fin n → ℝ) :
    projOut U y = y - ∑ i, dot (U i) y • U i := by
  funext a
  simp [projOut, Finset.sum_apply]

/-- Ортогональный проектор на дополнение самосопряжён: `⟨g, P s⟩ = ⟨P g, s⟩`. -/
theorem dot_projOut_swap (U : Fin k → (Fin n → ℝ)) (g s : Fin n → ℝ) :
    dot g (projOut U s) = dot (projOut U g) s := by
  have key : ∀ x y : Fin n → ℝ, dot x (projOut U y) = dot x y - ∑ i, dot (U i) y * dot x (U i) := by
    intro x y
    rw [projOut_eq_sub, dot_sub_right, dot_sum_right]
  rw [key g s]
  have hr : dot (projOut U g) s = dot s (projOut U g) := dot_comm _ _
  rw [hr, key s g, dot_comm g s]
  have e : ∀ i, dot (U i) s * dot g (U i) = dot (U i) g * dot s (U i) := by
    intro i
    rw [dot_comm (U i) s, dot_comm g (U i)]
    ring
  exact congrArg _ (Finset.sum_congr rfl fun i _ => e i)

/-- **Вред старому домену от шага в дополнении GPM пропорционален √ρ_old** (TO-CODE 21zz,
доп. 3: доля откатов падает с числом блоков). Шаг `s` действует на старый домен через
`⟨g_old, s⟩`; после проекции шага `P s` сигнал старого — это `⟨P g_old, s⟩`, а
`‖P g_old‖ = √ρ_old·‖g_old‖`. По Коши–Буняковскому
`|⟨g_old, P s⟩| ≤ √ρ_old·‖g_old‖·‖s‖`: когда свободная доля старого градиента мала,
любой шаг вне защиты старому почти не вредит; расширение (новые координаты) обнуляет
`ρ_old` в них — конфликт снимается. -/
theorem old_harm_le_sqrt_rhoFree (U : Fin k → (Fin n → ℝ)) (g s : Fin n → ℝ) (hg : g ≠ 0) :
    |dot g (projOut U s)|
      ≤ Real.sqrt (rhoFree U g) * Real.sqrt (dot g g) * Real.sqrt (dot s s) := by
  rw [dot_projOut_swap]
  have hC : dot (projOut U g) s ^ 2 ≤ dot (projOut U g) (projOut U g) * dot s s := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (projOut U g) s
    unfold dot at h ⊢
    have e1 : (∑ i, projOut U g i * projOut U g i) = ∑ i, projOut U g i ^ 2 :=
      Finset.sum_congr rfl fun i _ => by ring
    have e2 : (∑ i, s i * s i) = ∑ i, s i ^ 2 := Finset.sum_congr rfl fun i _ => by ring
    have e3 : (∑ i, projOut U g i * s i) * (∑ i, projOut U g i * s i)
        = (∑ i, projOut U g i * s i) ^ 2 := by ring
    rw [e1, e2]
    nlinarith [h]
  have hnn1 : 0 ≤ dot (projOut U g) (projOut U g) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (projOut U g i)
  have hnn2 : 0 ≤ dot s s := Finset.sum_nonneg fun i _ => mul_self_nonneg (s i)
  have hnn3 : 0 ≤ rhoFree U g := rhoFree_nonneg U g hg
  have hnn4 : 0 ≤ dot g g := Finset.sum_nonneg fun i _ => mul_self_nonneg (g i)
  have h1 : Real.sqrt (dot (projOut U g) s ^ 2)
      ≤ Real.sqrt (dot (projOut U g) (projOut U g)) * Real.sqrt (dot s s) := by
    rw [← Real.sqrt_mul hnn1]
    exact Real.sqrt_le_sqrt hC
  rw [Real.sqrt_sq_eq_abs] at h1
  rw [proj_norm_sq_eq_rhoFree U g hg, Real.sqrt_mul hnn3] at h1
  exact h1

/-- **Накопленный вред старому домену от последовательности шагов вне защиты** (TO-CODE 21zz,
доп. 4; потребитель — кумулятивный veto `spent_le_budget`). Сумма первых порядков вреда по
шагам `s t`, спроецированных на дополнение GPM, не превосходит `Σ t, √ρ_t·‖g_t‖·‖s_t‖`, где
`ρ_t` — свободная доля градиента старого домена на шаге `t`. Если на каждом шаге старый
градиент целиком в защите (`ρ_t = 0`), сумма равна нулю при любом числе шагов. -/
theorem old_harm_sum_le (U : Fin k → (Fin n → ℝ)) (T : ℕ) (g s : ℕ → (Fin n → ℝ))
    (hg : ∀ t, g t ≠ 0) :
    |∑ t ∈ Finset.range T, dot (g t) (projOut U (s t))|
      ≤ ∑ t ∈ Finset.range T,
          Real.sqrt (rhoFree U (g t)) * Real.sqrt (dot (g t) (g t))
            * Real.sqrt (dot (s t) (s t)) := by
  classical
  have hstep : ∀ t ∈ Finset.range T,
      |dot (g t) (projOut U (s t))|
        ≤ Real.sqrt (rhoFree U (g t)) * Real.sqrt (dot (g t) (g t)) * Real.sqrt (dot (s t) (s t)) :=
    fun t _ => old_harm_le_sqrt_rhoFree U (g t) (s t) (hg t)
  calc |∑ t ∈ Finset.range T, dot (g t) (projOut U (s t))|
      ≤ ∑ t ∈ Finset.range T, |dot (g t) (projOut U (s t))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ Finset.range T,
          Real.sqrt (rhoFree U (g t)) * Real.sqrt (dot (g t) (g t)) * Real.sqrt (dot (s t) (s t)) :=
      Finset.sum_le_sum hstep

/-- **Полностью защищённый старый градиент ⇒ нулевой вред при любом числе шагов.** -/
theorem old_harm_sum_zero_of_rho_zero (U : Fin k → (Fin n → ℝ)) (T : ℕ) (g s : ℕ → (Fin n → ℝ))
    (hg : ∀ t, g t ≠ 0) (hρ : ∀ t, rhoFree U (g t) = 0) :
    ∑ t ∈ Finset.range T, dot (g t) (projOut U (s t)) = 0 := by
  have h : ∀ t ∈ Finset.range T, dot (g t) (projOut U (s t)) = 0 := by
    intro t ht
    have h0 : Real.sqrt (rhoFree U (g t)) = 0 := by rw [hρ t]; exact Real.sqrt_zero
    have hle := old_harm_le_sqrt_rhoFree U (g t) (s t) (hg t)
    rw [h0] at hle
    simp only [zero_mul] at hle
    exact abs_nonpos_iff.mp hle
  exact Finset.sum_eq_zero h

open scoped RealInnerProductSpace in
/-- **Неизбежный вред старому домену (нижняя оценка).** `f` — `L`-гладкая в форме
неравенства спуска (без производных), градиент в точке `x` равен `g`. Если шаг `s` идёт
вдоль градиента старой функции (`⟨g, s⟩ ≥ τ·‖g‖·‖s‖`) и при этом короче, чем допускает
кривизна (`(L/2)·‖s‖ < τ·‖g‖`), то
`(τ·‖g‖ − (L/2)·‖s‖)·‖s‖ ≤ f(x + s) − f(x)`, и эта величина положительна: шаг обязан
навредить, какой бы ни была остальная часть функции.
Парная к `old_harm_le_sqrt_rhoFree` (верхняя оценка): та говорит, когда вред мал,
эта — когда он гарантирован. Вред линеен по длине шага, пока та мала против кривизны:
более точное направление не спасает от вреда старым, если длину шага не уменьшить. -/
theorem old_harm_lower {n : Type*} [NormedAddCommGroup n] [InnerProductSpace ℝ n]
    (f : n → ℝ) (x g s : n) (L τ : ℝ)
    (hsmooth : ∀ y : n, f y ≥ f x + ⟪g, y - x⟫ - (L / 2) * ‖y - x‖ ^ 2)
    (hL : 0 ≤ L) (hτ : 0 < τ) (hdot : τ * ‖g‖ * ‖s‖ ≤ ⟪g, s⟫)
    (hbig : (L / 2) * ‖s‖ < τ * ‖g‖) (hs : s ≠ 0) :
    0 < (τ * ‖g‖ - (L / 2) * ‖s‖) * ‖s‖ ∧
      (τ * ‖g‖ - (L / 2) * ‖s‖) * ‖s‖ ≤ f (x + s) - f x := by
  have h1 := hsmooth (x + s)
  have hxs : x + s - x = s := by simp
  rw [hxs] at h1
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hgt : 0 < τ * ‖g‖ - (L / 2) * ‖s‖ := sub_pos.mpr hbig
  refine ⟨mul_pos hgt hsn, ?_⟩
  have hsq : ‖s‖ ^ 2 = ‖s‖ * ‖s‖ := sq ‖s‖
  rw [hsq] at h1
  have h2 : f x + (τ * ‖g‖ * ‖s‖ - (L / 2) * (‖s‖ * ‖s‖))
      ≤ f x + (⟪g, s⟫ - (L / 2) * ‖s‖ ^ 2) := by
    linarith [hdot]
  linarith [h1, h2]

/-- **В линейной зоне шага оптимум по длине исчерпывается порогом вреда.** Gain нового
`G(η) = a·η`, вред старому `H(η) = h·η` (`a, h > 0`), допуск на вред `T`. Тогда
`{η : H(η) ≤ T} = [0, T/h]`, `max G = a·T/h`, и отношение `G/H = a/h` **не зависит от `η`**:
перебор `η` даёт только `η = T/h`, а достижимый gain фиксирован направлением шага
(отношением `a/h`). Улучшать можно лишь направление — проекцией вреда (GPM), не длиной.
Отзыв запроса «искать η заново» из §4.1 addendum: без изменения направления он даёт
не больше `a·T/h`. -/
theorem eta_from_tol_gain_ratio {a h T η : ℝ} (ha : 0 < a) (hh : 0 < h) (hT : 0 < T)
    (hη : 0 ≤ η) (hH : h * η ≤ T) :
    a * η ≤ a * T / h := by
  have : η ≤ T / h := (le_div_iff₀ hh).mpr (by linarith [hH])
  calc a * η ≤ a * (T / h) := mul_le_mul_of_nonneg_left this ha.le
    _ = a * T / h := by ring

/-- Отношение gain к вреду в линейной зоне — константа направления: `G(η)/H(η) = a/h`
для любого `η > 0`. -/
theorem gain_over_harm_const {a h η : ℝ} (ha : 0 < a) (hh : 0 < h) (hη : 0 < η) :
    (a * η) / (h * η) = a / h := by
  field_simp

/-- **Проектированный шаг не трогает ни один градиент из подпространства памяти.**
Для любого `y` из линейной оболочки `U` (`y = Σ c j • U j`) верно `⟨y, P x⟩ = 0`:
шаг `P x` ортогонален всем направлениям, по которым защищаемые домены меняются. 
Это точная форма условия «защитить стража» (21zz add.8–9): градиент старого домена
защищён полностью тогда и только тогда, когда он попал в оболочку `U` — линейный по шагу
вред `h` из `eta_from_tol_gain_ratio` равен нулю, и отношение `a/h` не ограничивает шаг;
в противном случае остаточный вред пропорционален `√ρ_old` (`old_harm_le_sqrt_rhoFree`),
а сохранённый gain нового равен `ρ·‖g‖²` (`proj_norm_sq_eq_rhoFree`, `dot_projOut_self`).
-/
theorem dot_projOut_span_orth (U : Fin k → (Fin n → ℝ)) (hU : Orthonormal U)
    (c : Fin k → ℝ) (x : Fin n → ℝ) :
    dot (∑ j, c j • U j) (projOut U x) = 0 := by
  rw [dot_sum_left]
  apply Finset.sum_eq_zero
  intro j _
  rw [dot_comm, projOut_orth U hU j x]
  ring

/-- Квадратичный выигрыш вдоль направления: `g(t) = a·t − c·t²` (выигрыш нового
домена при масштабе `t`: линейный член `a`, кривизна `c ≥ 0`). -/
def backtrackGain (a c t : ℝ) : ℝ := a * t - c * t ^ 2

/-- На отрезке `[0, T]`, целиком лежащем слева от вершины `a/(2c)`, выигрыш
неубывает по масштабу: больший разрешённый масштаб — не меньший выигрыш. -/
theorem backtrackGain_mono_left (a c t T : ℝ) (hc : 0 ≤ c) (ht : 0 ≤ t) (htT : t ≤ T)
    (hTc : c * (2 * T) ≤ a) : backtrackGain a c t ≤ backtrackGain a c T := by
  unfold backtrackGain
  have h2 : 0 ≤ a - c * (T + t) := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr htT) h2]

/-- **Потолок бэктрекинга.** Если вред старому домену линейно по масштабу (`h·t`) и
гейт допускает `h·t ≤ τ`, то выигрыш шага не превосходит выигрыша на границе гейта
`t = τ/h`, пока эта граница левее вершины параболы (21zz add.10). -/
theorem backtrack_gain_cap (a c h τ t : ℝ) (ha : 0 < a) (hc : 0 ≤ c) (hh : 0 < h)
    (hτ : 0 ≤ τ) (ht : 0 ≤ t) (hgate : h * t ≤ τ) (hleft : c * (2 * τ) ≤ a * h) :
    backtrackGain a c t ≤ backtrackGain a c (τ / h) := by
  have hT : t ≤ τ / h := by rw [le_div_iff₀ hh]; linarith
  have hcT : c * (2 * (τ / h)) ≤ a := by
    rw [show c * (2 * (τ / h)) = c * (2 * τ) / h by ring]
    rw [div_le_iff₀ hh]
    have : c * (2 * τ) * h = h * (c * (2 * τ)) := by ring
    nlinarith
  exact backtrackGain_mono_left a c t (τ / h) hc ht hT hcT

/-- Выигрыш на границе гейта не выше `a·τ/h`: доля `τ/h` линейного выигрыша. -/
theorem backtrack_gain_frac_le (a c h τ : ℝ) (ha : 0 < a) (hc : 0 ≤ c) (hh : 0 < h)
    (hτ : 0 ≤ τ) : backtrackGain a c (τ / h) ≤ (τ / h) * a := by
  unfold backtrackGain
  have : c * (τ / h) ^ 2 ≥ 0 := by positivity
  linarith

/-- Коэффициент ridge-шага по `m` одинаковым наблюдениям `(x, y)`: решение
`min_w Σ (⟨w,x⟩ − y)² + λ‖w‖²` вдоль `x` — это `c_m • x`, `c_m = m·y / (m·‖x‖² + λ)`. -/
noncomputable def ridgeCoef (y lam X : ℝ) (m : ℕ) : ℝ := (m : ℝ) * y / ((m : ℝ) * X + lam)

/-- **Больше одинаковых наблюдений — больше шаг:** `c_m` не убывает по `m` при
`λ > 0`, `‖x‖² > 0`, `y ≥ 0` (дублирование домена ослабляет относительную силу
регуляризации: `λ/m → 0`). -/
theorem ridgeCoef_mono (y lam X : ℝ) (hX : 0 < X) (hlam : 0 < lam) (hy : 0 ≤ y)
    (m₁ m₂ : ℕ) (h : m₁ ≤ m₂) : ridgeCoef y lam X m₁ ≤ ridgeCoef y lam X m₂ := by
  unfold ridgeCoef
  have hd1 : 0 < (m₁ : ℝ) * X + lam := by positivity
  have hd2 : 0 < (m₂ : ℝ) * X + lam := by positivity
  rw [div_le_div_iff₀ hd1 hd2]
  have hm' : ((m₁ : ℝ)) ≤ (m₂ : ℝ) := by exact_mod_cast h
  have e : (m₂ : ℝ) * y * ((m₁ : ℝ) * X + lam) - (m₁ : ℝ) * y * ((m₂ : ℝ) * X + lam)
      = lam * y * ((m₂ : ℝ) - (m₁ : ℝ)) := by ring
  have hn := mul_nonneg (mul_nonneg hlam.le hy) (sub_nonneg.mpr hm')
  linarith

/-- **Насыщение: шаг не превышает безрегуляризационного решения.** `c_m ≤ y/‖x‖²`
при `y ≥ 0`, `λ ≥ 0`: сколько бы раз домен ни повторился, шаг вдоль `x` не превысит
`(y/‖x‖²)·x`. Этим объясняется выход доли откатов на плато по размеру домена
(книга: 0.55 → 0.79 по квинтилям, без линейного роста). -/
theorem ridgeCoef_le_limit (y lam X : ℝ) (hX : 0 < X) (hlam : 0 ≤ lam) (hy : 0 ≤ y)
    (m : ℕ) : ridgeCoef y lam X m ≤ y / X := by
  unfold ridgeCoef
  by_cases hm : m = 0
  · rw [hm]; simp [div_nonneg hy hX.le]
  have hm' : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hd : 0 < (m : ℝ) * X + lam := by positivity
  rw [le_div_iff₀ hX, div_mul_eq_mul_div, div_le_iff₀ hd]
  nlinarith [mul_nonneg hlam hy]



/-- Шаг ridge по `m` одинаковым наблюдениям `(x, y)`: `c_m • x`. -/
noncomputable def ridgeStep (x : Fin n → ℝ) (y lam : ℝ) (m : ℕ) : Fin n → ℝ :=
  ridgeCoef y lam (dot x x) m • x

/-- Линейный вред старому домену с направлением градиента `g`: `⟨g, шаг⟩ = c_m·⟨g, x⟩`. -/
theorem dot_ridgeStep (g x : Fin n → ℝ) (y lam : ℝ) (m : ℕ) :
    dot g (ridgeStep x y lam m) = ridgeCoef y lam (dot x x) m * dot g x := by
  unfold ridgeStep
  unfold dot
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Априорная граница вреда (до обучения).** При `y ≥ 0` и `⟨g, x⟩ ≥ 0` вред старому
домену не превышает `y·√(‖g‖²/‖x‖²)` — как бы велик ни был новый домен (`m` любо). -/
theorem apriori_harm_bound (g x : Fin n → ℝ) (y lam : ℝ) (m : ℕ)
    (hy : 0 ≤ y) (hlam : 0 ≤ lam) (hX : 0 < dot x x) (hgx : 0 ≤ dot g x) :
    dot g (ridgeStep x y lam m) ≤ y * Real.sqrt (dot g g / dot x x) := by
  rw [dot_ridgeStep]
  have hlim := ridgeCoef_le_limit y lam (dot x x) hX hlam hy m
  have h1 : ridgeCoef y lam (dot x x) m * dot g x ≤ (y / dot x x) * dot g x :=
    mul_le_mul_of_nonneg_right hlim hgx
  have hcs : (dot g x) ^ 2 ≤ dot x x * dot g g := by
    unfold dot
    calc (dot g x) ^ 2 ≤ (∑ i, g i ^ 2) * ∑ i, x i ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g x
      _ = dot x x * dot g g := by unfold dot; ring
  have hG : 0 ≤ dot g g := by
    unfold dot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (g i)
  have h2 : dot g x ≤ Real.sqrt (dot x x * dot g g) := by
    exact (Real.le_sqrt hgx (mul_nonneg hX.le hG)).2 hcs
  have h3 : (y / dot x x) * Real.sqrt (dot x x * dot g g)
      = y * Real.sqrt (dot g g / dot x x) := by
    have e : dot x x * dot g g = (dot x x) ^ 2 * (dot g g / dot x x) := by
      field_simp [ne_of_gt hX]
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hX.le]
    calc y / dot x x * (dot x x * Real.sqrt (dot g g / dot x x))
        = (y / dot x x * dot x x) * Real.sqrt (dot g g / dot x x) := by ring
      _ = y * Real.sqrt (dot g g / dot x x) := by rw [div_mul_cancel₀ _ (ne_of_gt hX)]
  calc ridgeCoef y lam (dot x x) m * dot g x ≤ (y / dot x x) * dot g x := h1
    _ ≤ (y / dot x x) * Real.sqrt (dot x x * dot g g) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg hy hX.le)
    _ = y * Real.sqrt (dot g g / dot x x) := h3

/-- **Априорный сертификат домена:** если `y·√(‖g‖²/‖x‖²) ≤ τ` для градиента `g`
каждого старого домена, шаг по `(x, y)` не может поднять его CE больше `τ` —
worst-гейт для этого домена можно не вычислять. -/
theorem apriori_cert (g x : Fin n → ℝ) (y lam τ : ℝ) (m : ℕ)
    (hy : 0 ≤ y) (hlam : 0 ≤ lam) (hX : 0 < dot x x) (hgx : 0 ≤ dot g x)
    (hτ : y * Real.sqrt (dot g g / dot x x) ≤ τ) :
    dot g (ridgeStep x y lam m) ≤ τ :=
  (apriori_harm_bound g x y lam m hy hlam hX hgx).trans hτ



/-- **Антикогерентный старый домен нельзя не повредить:** если `⟨g, x⟩ ≤ −c` (градиент
старого домена направлен против сигнала нового), то шаг вдоль `x` увеличивает потери
старого в первом порядке не меньше чем на `c·c_m` (⟨g, шаг⟩ ≤ −c·c_m); уменьшение шага `y` уменьшает вред
лишь линейно и не устраняет его. -/
theorem apriori_harm_lower_anticoherent (g x : Fin n → ℝ) (y lam c : ℝ) (m : ℕ)
    (hy : 0 < y) (hlam : 0 < lam) (hX : 0 < dot x x) (hm : 0 < m)
    (hanti : dot g x ≤ -c) :
    dot g (ridgeStep x y lam m) ≤ -c * ridgeCoef y lam (dot x x) m := by
  have hcoef : 0 < ridgeCoef y lam (dot x x) m := by
    unfold ridgeCoef
    have hmc : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    exact div_pos (mul_pos hmc hy) (by linarith [mul_pos hmc hX])
  rw [dot_ridgeStep]
  exact (mul_le_mul_of_nonneg_left hanti hcoef.le).trans_eq (mul_comm _ _)

/-- **Априорная граница вреда с квадратичной поправкой (L-гладкий старый домен).**
Если CE старого домена L-гладкая: `CE(w₀ + w) ≤ CE(w₀) + ⟨g, w⟩ + (L/2)·‖w‖²`, то
шаг ridge по `(x, y)` вредит не больше чем
`y·√(‖g‖²/‖x‖²) + (L/2)·y²/‖x‖²` — линейный член (`apriori_harm_bound`) плюс
кривизна, ограниченная через `c_m ≤ y/‖x‖²` (`ridgeCoef_le_limit`). -/
theorem apriori_harm_smooth (g x w : Fin n → ℝ) (y L : ℝ)
    (hy : 0 ≤ y) (hX : 0 < dot x x) (hgx : 0 ≤ dot g x) (hL : 0 ≤ L)
    (hw : dot w w ≤ (y * y) / dot x x) (hlin : dot g w ≤ y * Real.sqrt (dot g g / dot x x)) :
    dot g w + (L / 2) * dot w w ≤ y * Real.sqrt (dot g g / dot x x) + (L / 2) * ((y * y) / dot x x) := by
  have h1 : (L / 2) * dot w w ≤ (L / 2) * ((y * y) / dot x x) := mul_le_mul_of_nonneg_left hw (by linarith)
  linarith

/-- **Норма ridge-шага ограничена:** `‖c_m•x‖² = c_m²·‖x‖² ≤ y²/‖x‖²`. -/
theorem dot_ridgeStep_le (x : Fin n → ℝ) (y lam : ℝ) (m : ℕ)
    (hy : 0 ≤ y) (hlam : 0 ≤ lam) (hX : 0 < dot x x) :
    dot (ridgeStep x y lam m) (ridgeStep x y lam m) ≤ (y * y) / dot x x := by
  have hlim := ridgeCoef_le_limit y lam (dot x x) hX hlam hy m
  have hnn : 0 ≤ dot x x := hX.le
  unfold ridgeStep
  have e : dot (ridgeCoef y lam (dot x x) m • x) (ridgeCoef y lam (dot x x) m • x)
      = (ridgeCoef y lam (dot x x) m) ^ 2 * dot x x := by
    unfold dot
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [e]
  have hc0 : 0 ≤ ridgeCoef y lam (dot x x) m := by
    unfold ridgeCoef
    apply div_nonneg
    · exact mul_nonneg (Nat.cast_nonneg m) hy
    · positivity
  have hsq : (ridgeCoef y lam (dot x x) m) ^ 2 ≤ (y / dot x x) ^ 2 := (sq_le_sq₀ hc0 (div_nonneg hy hnn)).mpr hlim
  have hmul : (ridgeCoef y lam (dot x x) m) ^ 2 * dot x x ≤ (y / dot x x) ^ 2 * dot x x :=
    mul_le_mul_of_nonneg_right hsq hnn
  have e2 : (y / dot x x) ^ 2 * dot x x = (y * y) / dot x x := by
    field_simp [ne_of_gt hX]
  linarith

/-- **Априорный сертификат для L-гладкого старого домена:** вред
`ΔCE ≤ y·√(‖g‖²/‖x‖²) + (L/2)·y²/‖x‖²` при любом `m`; если это ≤ τ, worst-гейт
для данного старого домена можно не вычислять. -/
theorem apriori_cert_smooth (g x : Fin n → ℝ) (y lam L τ : ℝ) (m : ℕ)
    (hy : 0 ≤ y) (hlam : 0 ≤ lam) (hX : 0 < dot x x) (hgx : 0 ≤ dot g x) (hL : 0 ≤ L)
    (hτ : y * Real.sqrt (dot g g / dot x x) + (L / 2) * ((y * y) / dot x x) ≤ τ) :
    dot g (ridgeStep x y lam m) + (L / 2) * dot (ridgeStep x y lam m) (ridgeStep x y lam m) ≤ τ :=
  (apriori_harm_smooth g x (ridgeStep x y lam m) y L hy hX hgx hL
    (dot_ridgeStep_le x y lam m hy hlam hX)
    (apriori_harm_bound g x y lam m hy hlam hX hgx)).trans hτ



/-! ### Чувствительность rho_hat (агрегат по окнам) к одному окну -/
theorem rho_hat_expand (n : ℕ) (s rho : Fin n → ℝ) (j : Fin n) :
    (∑ i, s i * rho i) - rho j * ∑ i, s i = ∑ i, s i * (rho i - rho j) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

-- кирпич 2: |sum s_i (rho_i - rho_j)| <= sum s_i - s_j   (s >= 0, rho in [0,1])
theorem rho_hat_abs_bound (n : ℕ) (s rho : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hr : ∀ i, 0 ≤ rho i ∧ rho i ≤ 1) (j : Fin n) :
    |∑ i, s i * (rho i - rho j)| ≤ ∑ i, s i - s j := by
  calc |∑ i, s i * (rho i - rho j)|
      ≤ ∑ i, |s i * (rho i - rho j)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, s i * |rho i - rho j| := by
        apply Finset.sum_congr rfl; intro i _
        rw [abs_mul, abs_of_nonneg (hs i)]
    _ = s j * |rho j - rho j| + ∑ i ∈ Finset.univ.erase j, s i * |rho i - rho j| :=
        (Finset.add_sum_erase Finset.univ (fun i => s i * |rho i - rho j|) (Finset.mem_univ j)).symm
    _ ≤ ∑ i ∈ Finset.univ.erase j, s i := by
        rw [sub_self, abs_zero, mul_zero, zero_add]
        apply Finset.sum_le_sum; intro i _
        have h1 : |rho i - rho j| ≤ 1 := by
          have hi := hr i; have hj := hr j
          rw [abs_sub_le_iff]; constructor <;> linarith
        simpa using mul_le_mul_of_nonneg_left h1 (hs i)
    _ = ∑ i, s i - s j := by
        have h := Finset.add_sum_erase Finset.univ (fun i => s i) (Finset.mem_univ j)
        linarith

/-- **Чувствительность `ρ̂` к одному окну.** `ρ̂ = Σ s_i ρ_i / Σ s_i` — взвешенное среднее
пооконных `ρ_i ∈ [0,1]`; отклонение от значения любого окна `j` не превосходит суммарного
веса остальных окон: `|ρ̂ − ρ_j| ≤ 1 − s_j/Σ s_i`. Одно окно с весом `w` определяет `ρ̂`
с точностью `1 − w`. -/
theorem rho_hat_single_window (n : ℕ) (s rho : Fin n → ℝ)
    (hs : ∀ i, 0 ≤ s i)
    (hsum : 0 < ∑ i, s i) (hr : ∀ i, 0 ≤ rho i ∧ rho i ≤ 1) (j : Fin n) :
    |(∑ i, s i * rho i) / ∑ i, s i - rho j| ≤ 1 - s j / ∑ i, s i := by
  have hE : (∑ i, s i * rho i) / ∑ i, s i - rho j
      = ((∑ i, s i * rho i) - rho j * ∑ i, s i) / ∑ i, s i := by
    field_simp
  have habs : |∑ i, s i| = ∑ i, s i := abs_of_nonneg (Finset.sum_nonneg (fun i _ => hs i))
  have hR : (1 - s j / ∑ i, s i) * ∑ i, s i = ∑ i, s i - s j := by
    rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hsum)]; simp
  rw [hE, abs_div, habs, rho_hat_expand, div_le_iff₀ hsum, hR]
  exact rho_hat_abs_bound n s rho hs hr j
end Hagi.Step.GPM
