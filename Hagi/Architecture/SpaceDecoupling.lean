/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Architecture.OrthoInjection

/-!
# Пространственное разделение: ортогональная I/R-декомпозиция обновлений на слои

Для ортонормированного базиса кортекса `U` (`IsOrthoCol U`, носитель
`OrthoInjection` используется повторно) тождество распадается в сумму
ортогональных проекций `P_I = U * Uᵀ` на инвариантное подпространство
`I = span(cols U)` и `P_R = 1 − U * Uᵀ` на его ортогональное
дополнение `R`:

* `projI_add_projR` — `P_I + P_R = 1` точно.
* `projI_idem` / `projR_idem` — обе проекции идемпотентны.
* `spaceDecoupling_zero_drift` — обновление `Δ` из дополнения
  (`Uᵀ * Δ = 0`, т.е. в направлении `Δ = P_R Δ`) оставляет I-координаты
  любого состояния в точности неизменными: `Uᵀ *ᵥ (x + Δ) = Uᵀ *ᵥ x`.
* `exists_orth_direction` — как только `rank(I) = c < d`, дополнение
  нетривиально: есть `v ≠ 0` с `Uᵀ *ᵥ v = 0` (противоречие с рангом:
  инъективное линейное отображение `Fin d → Fin c` не может
  существовать при `c < d`).
* `spaceDecoupling_capacity` — для такого направления `v` R-координаты
  действительно сдвигаются: `P_R *ᵥ v = v ≠ 0`.

В совокупности: при `rank(I) < d` пара (нулевой дрейф на I, ненулевая
ёмкость на R) непуста — R-направления существуют, и обновления в них
оставляют инвариантное подпространство точно неподвижным. Это форма
утверждения о действии GPM `gpm_zero_forgetting` на уровне проекций
(цитируется; другой носитель) и ортогональные слои Space-Decoupled
архитектуры модели.
-/

namespace Hagi.Architecture

open Finset Matrix

variable {d c : ℕ}

/-- Ортогональная проекция на инвариантное подпространство
`I = span(columns U)`. -/
def projI (U : Matrix (Fin d) (Fin c) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  U * Uᵀ

/-- Ортогональная проекция на дополнение `R` к `I`. -/
def projR (U : Matrix (Fin d) (Fin c) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 - U * Uᵀ

/-- Две проекции в сумме дают тождество точно. -/
theorem projI_add_projR (U : Matrix (Fin d) (Fin c) ℝ) :
    projI U + projR U = 1 := by
  unfold projI projR
  rw [eq_comm, add_comm, sub_add_cancel]

/-- `P_I` идемпотентна. -/
theorem projI_idem (U : Matrix (Fin d) (Fin c) ℝ) (hU : IsOrthoCol U) :
    projI U * projI U = projI U := by
  unfold projI
  rw [Matrix.mul_assoc U Uᵀ (U * Uᵀ), ← Matrix.mul_assoc Uᵀ U Uᵀ, hU,
    Matrix.one_mul]

/-- `P_R` идемпотентна. -/
theorem projR_idem (U : Matrix (Fin d) (Fin c) ℝ) (hU : IsOrthoCol U) :
    projR U * projR U = projR U := by
  have hPP : (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := projI_idem U hU
  unfold projR
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, hPP, sub_self, sub_zero, one_mul]

/-- **Нулевой дрейф на I**: обновление `Δ`, ортогональное к cortex
(`Uᵀ * Δ = 0`), оставляет I-координаты каждого состояния без изменений. -/
theorem spaceDecoupling_zero_drift (U : Matrix (Fin d) (Fin c) ℝ)
    (_hU : IsOrthoCol U) (x : Fin d → ℝ) (Δ : Fin d → ℝ)
    (hΔ : Uᵀ *ᵥ Δ = 0) :
    Uᵀ *ᵥ (x + Δ) = Uᵀ *ᵥ x := by
  rw [Matrix.mulVec_add, hΔ, add_zero]

/-- Если `rank(I) = c < d`, ортогональное дополнение нетривиально:
существует `v ≠ 0` с `Uᵀ *ᵥ v = 0` (инъективное линейное отображение
`Fin d → ℝ → Fin c → ℝ` вынуждало бы `d ≤ c`). -/
theorem exists_orth_direction (hcd : c < d) (U : Matrix (Fin d) (Fin c) ℝ) :
    ∃ v : Fin d → ℝ, v ≠ 0 ∧ Uᵀ *ᵥ v = 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  have hker : LinearMap.ker (Matrix.toLin' Uᵀ) = ⊥ := by
    ext v
    simp only [LinearMap.mem_ker, Submodule.mem_bot, Matrix.toLin'_apply]
    constructor
    · intro hv
      by_contra v0
      exact hcon v v0 hv
    · intro h
      rw [show v = 0 from h]
      simp
  have hinj : Function.Injective ⇑(Matrix.toLin' Uᵀ) :=
    LinearMap.ker_eq_bot.mp hker
  have h2 : Module.finrank ℝ ↥(Matrix.toLin' Uᵀ).range
      = Module.finrank ℝ (Fin d → ℝ) :=
    LinearMap.finrank_range_of_inj hinj
  have h1 : Module.finrank ℝ ↥(Matrix.toLin' Uᵀ).range
      ≤ Module.finrank ℝ (Fin c → ℝ) :=
    Submodule.finrank_le _
  have hd : Module.finrank ℝ (Fin d → ℝ) = d := by simp
  have hc : Module.finrank ℝ (Fin c → ℝ) = c := by simp
  rw [h2, hd, hc] at h1
  omega

/-- **Ненулевая capacity на R**: ненулевое направление дополнения `v`
неподвижно при `P_R`, поэтому R-координаты при таком
обновлении действительно меняются. -/
theorem spaceDecoupling_capacity (U : Matrix (Fin d) (Fin c) ℝ)
    (_hU : IsOrthoCol U) (v : Fin d → ℝ) (hv : v ≠ 0)
    (horth : Uᵀ *ᵥ v = 0) :
    projR U *ᵥ v = v ∧ v ≠ 0 := by
  constructor
  · unfold projR
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec v U Uᵀ,
      horth, Matrix.mulVec_zero, sub_zero]
  · exact hv

end Hagi.Architecture
