/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Architecture.CortexFiber
/-!
# FiberSplit: разложение волокна на cortex ⊕ новое направление

Для ортонормированного базиса кортекса `U` и любой матрицы волокна `A`
тождество проекции
`A = U * (Uᵀ * A) + (A - U * (Uᵀ * A))` раскладывает волокно на
вложенную в кортекс часть и остаток:

* `fiberSplitOrtho` — остаток ортогонален кортексу:
  `Uᵀ * (A - U * (Uᵀ * A)) = 0`.
* `fiberActionNoInterference` — две части действия
  никогда не интерферируют: `(U *ᵥ z) ⬝ᵥ ((A - U * (Uᵀ * A)) *ᵥ x) = 0`.
* `fiberSplitEnergy` — энергии складываются точно, без
  перекрёстного члена.
-/

namespace Hagi.Architecture

open Finset Matrix

/-- Остаток проекции на кортекс ортогонален кортексу:
`Uᵀ * (A - U * (Uᵀ * A)) = 0`. -/
theorem fiberSplitOrtho {d c r : ℕ} (U : Matrix (Fin d) (Fin c) ℝ)
    (hU : IsOrthoCol U) (A : Matrix (Fin d) (Fin r) ℝ) :
    Uᵀ * (A - U * (Uᵀ * A)) = 0 := by
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU,
    Matrix.one_mul, sub_self]

/-- Кортексная часть и остаточная часть действия имеют
нулевое перекрёстное скалярное произведение. -/
theorem fiberActionNoInterference {d c r : ℕ}
    (U : Matrix (Fin d) (Fin c) ℝ) (hU : IsOrthoCol U)
    (A : Matrix (Fin d) (Fin r) ℝ)
    (z : Fin c → ℝ) (x : Fin r → ℝ) :
    (U *ᵥ z) ⬝ᵥ ((A - U * (Uᵀ * A)) *ᵥ x) = 0 := by
  refine fiberCross U (A - U * (Uᵀ * A)) ?_ z x
  exact fiberSplitOrtho U hU A

/-- Энергия действия разлагается без перекрёстного члена:
`(A *ᵥ x) ⬝ᵥ (A *ᵥ x) = ((Uᵀ * A) *ᵥ x) ⬝ᵥ ((Uᵀ * A) *ᵥ x) +
((A - U * (Uᵀ * A)) *ᵥ x) ⬝ᵥ ((A - U * (Uᵀ * A)) *ᵥ x)`. -/
theorem fiberSplitEnergy {d c r : ℕ} (U : Matrix (Fin d) (Fin c) ℝ)
    (hU : IsOrthoCol U) (A : Matrix (Fin d) (Fin r) ℝ)
    (x : Fin r → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x)
      = ((Uᵀ * A) *ᵥ x) ⬝ᵥ ((Uᵀ * A) *ᵥ x)
        + ((A - U * (Uᵀ * A)) *ᵥ x) ⬝ᵥ ((A - U * (Uᵀ * A)) *ᵥ x) := by
  have hA : A *ᵥ x = (U * (Uᵀ * A)) *ᵥ x
      + (A - U * (Uᵀ * A)) *ᵥ x := by
    rw [← Matrix.add_mulVec, add_sub_cancel]
  have hsplit : (A *ᵥ x) ⬝ᵥ (A *ᵥ x)
      = ((U * (Uᵀ * A)) *ᵥ x) ⬝ᵥ ((U * (Uᵀ * A)) *ᵥ x)
        + 2 * ((U * (Uᵀ * A)) *ᵥ x ⬝ᵥ ((A - U * (Uᵀ * A)) *ᵥ x))
        + ((A - U * (Uᵀ * A)) *ᵥ x) ⬝ᵥ ((A - U * (Uᵀ * A)) *ᵥ x) := by
    rw [hA, dotProduct_add, add_dotProduct, add_dotProduct]
    linarith [dotProduct_comm ((A - U * (Uᵀ * A)) *ᵥ x)
      ((U * (Uᵀ * A)) *ᵥ x)]
  have hcross : (U * (Uᵀ * A)) *ᵥ x
      ⬝ᵥ ((A - U * (Uᵀ * A)) *ᵥ x) = 0 := by
    rw [← Matrix.mulVec_mulVec]
    exact fiberActionNoInterference U hU A ((Uᵀ * A) *ᵥ x) x
  have hUenergy : ((U * (Uᵀ * A)) *ᵥ x) ⬝ᵥ ((U * (Uᵀ * A)) *ᵥ x)
      = ((Uᵀ * A) *ᵥ x) ⬝ᵥ ((Uᵀ * A) *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec]
    exact orthoNorm U hU (((Uᵀ * A)) *ᵥ x)
  rw [hsplit, hcross, hUenergy]
  ring

/-!
# OrthoInjection — геометрическая инъекция способности

Остаток нового навыка инъецируется только в подпространство,
ортогональное сохранённому состоянию кортекса:
`h' = h + (A - U * (Uᵀ * A)) *ᵥ x`.

* `fiber_cortex_zero` — инъецированное волокно имеет нулевые
  координаты в кортексе.
* `fiber_injection_preserves_cortex` — координаты кортекса
  состояния не меняются инъекцией при любой
  полезной нагрузке `x`.
* `fiber_injection_norm_split` — инъецированная энергия добавляется
  ортогонально кортексной компоненте.
-/

open Matrix
open Finset

/-- Координаты кортекса состояния не меняются инъекцией
при любой полезной нагрузке `x`. -/
theorem fiber_injection_preserves_cortex {d c r : ℕ}
    (U : Matrix (Fin d) (Fin c) ℝ) (hU : IsOrthoCol U)
    (A : Matrix (Fin d) (Fin r) ℝ)
    (h : Fin d → ℝ) (x : Fin r → ℝ) :
    Uᵀ *ᵥ (h + (A - U * (Uᵀ * A)) *ᵥ x)
      = Uᵀ *ᵥ h := by
  have h1 : Uᵀ *ᵥ ((A - U * (Uᵀ * A)) *ᵥ x) = 0 := by
    have hz : Uᵀ * (A - U * (Uᵀ * A)) = 0 :=
      fiberSplitOrtho U hU A
    rw [Matrix.mulVec_mulVec, hz, Matrix.zero_mulVec]
  rw [Matrix.mulVec_add, h1, add_zero]

/-- Инъецированная энергия добавляется ортогонально кортексной
компоненте состояния: итог раскладывается без перекрёстного
члена. -/
theorem fiber_injection_norm_split {d c r : ℕ}
    (U : Matrix (Fin d) (Fin c) ℝ) (hU : IsOrthoCol U)
    (A : Matrix (Fin d) (Fin r) ℝ)
    (z : Fin c → ℝ) (x : Fin r → ℝ) :
    (U.mulVec z + (A - U * (Uᵀ * A)) *ᵥ x) ⬝ᵥ
      (U.mulVec z + (A - U * (Uᵀ * A)) *ᵥ x)
    = (U.mulVec z) ⬝ᵥ (U.mulVec z)
      + ((A - U * (Uᵀ * A)) *ᵥ x) ⬝ᵥ
        ((A - U * (Uᵀ * A)) *ᵥ x) := by
  have hint : (U.mulVec z) ⬝ᵥ ((A - U * (Uᵀ * A)) *ᵥ x) = 0 :=
    fiberActionNoInterference U hU A z x
  have hint2 : ((A - U * (Uᵀ * A)) *ᵥ x) ⬝ᵥ (U *ᵥ z) = 0 := by
    rw [dotProduct_comm]; exact hint
  simp only [dotProduct_add, add_dotProduct, hint, hint2]
  ring

/-! ### Изоляция волокон: банк по имени домена -/

variable {State Domain : Type*}
/-- Модель с банком волокон `F`: для домена `d` применяется ствол,
затем волокно `F d`, если оно есть. -/
noncomputable def applyBank (trunk : State → State) (F : Domain → Option (State → State))
    (d : Domain) (s : State) : State :=
  match F d with
  | none => trunk s
  | some f => f (trunk s)

/-- **Изоляция волокон (TO-CODE 21zz).** Волокно подгоняется для откатанного домена `x`;
«вред старым = 0 по построению»: на любом другом домене `d ≠ x` выход не меняется. -/
theorem fiber_isolation [DecidableEq Domain] (trunk : State → State)
    (F : Domain → Option (State → State)) (x : Domain) (f : State → State)
    (d : Domain) (hd : d ≠ x) (s : State) :
    applyBank trunk (Function.update F x (some f)) d s = applyBank trunk F d s := by
  unfold applyBank
  rw [Function.update_of_ne hd]
end Hagi.Architecture
