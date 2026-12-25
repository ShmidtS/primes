/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic


/-!
# CortexFiber: энергетические законы геометрии «общая кора ⊕ волокно эксперта»


Модель: общая ортонормированная кора `U` (`IsOrthoCol U`, т.е.
`Uᵀ * U = 1`) и базы волокон экспертов `V`. Формализовано:

* `orthoNorm` — ортонормированный базис есть изометрия:
  `(U *ᵥ z) ⬝ᵥ (U *ᵥ z) = z ⬝ᵥ z`.
* `fiberCross` — если `Uᵀ * V = 0`, то
  `(U *ᵥ z) ⬝ᵥ (V *ᵥ w) = 0`.
* `fiberPythagoras` — при ортонормированных `U`, `V` и
  `Uᵀ * V = 0` энергия разлагается без перекрёстного члена:
  `(U *ᵥ z + V *ᵥ w) ⬝ᵥ (U *ᵥ z + V *ᵥ w) = z ⬝ᵥ z + w ⬝ᵥ w`.
* `fiberParamCount` — для `r < d` выполнено `r * d < d * d`.

То, что обученные эксперты выравниваются на общую `U`, — гипотеза,
здесь не доказана.
-/

namespace Hagi.Architecture

open Finset Matrix

/-- Ортонормированные столбцы: Uᵀ U = I (общая семантическая кора или
согласованная база волокна). -/
def IsOrthoCol {d c : ℕ} (U : Matrix (Fin d) (Fin c) ℝ) : Prop :=
  Uᵀ * U = 1


/-- Ключевое тождество транспонирования: смешанное произведение равно произведению в грам-форме. -/
theorem mulVec_vecMul_gram {d c r : ℕ} (U : Matrix (Fin d) (Fin c) ℝ)
    (V : Matrix (Fin d) (Fin r) ℝ) (z : Fin c → ℝ) :
    (U *ᵥ z) ᵥ* V = z ᵥ* (Uᵀ * V) := by
  ext i
  simp only [Matrix.vecMul, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring

/-- Ортонормированный базис точно сохраняет энергию:
`(U *ᵥ z) ⬝ᵥ (U *ᵥ z) = z ⬝ᵥ z`. -/
theorem orthoNorm {d c : ℕ} (U : Matrix (Fin d) (Fin c) ℝ)
    (hU : IsOrthoCol U) (z : Fin c → ℝ) :
    (U.mulVec z) ⬝ᵥ (U.mulVec z) = z ⬝ᵥ z := by
  have key : (U.mulVec z) ⬝ᵥ (U.mulVec z)
      = z ⬝ᵥ ((Uᵀ * U).mulVec z) := by
    rw [Matrix.dotProduct_mulVec, mulVec_vecMul_gram, dotProduct_comm,
      Matrix.dotProduct_mulVec, dotProduct_comm]
  rw [key, hU, Matrix.one_mulVec]

/-- Если `Uᵀ * V = 0`, перекрёстное скалярное произведение равно нулю:
`(U *ᵥ z) ⬝ᵥ (V *ᵥ w) = 0`. -/
theorem fiberCross {d c r : ℕ} (U : Matrix (Fin d) (Fin c) ℝ)
    (V : Matrix (Fin d) (Fin r) ℝ) (hUV : Uᵀ * V = 0)
    (z : Fin c → ℝ) (w : Fin r → ℝ) :
    (U.mulVec z) ⬝ᵥ (V.mulVec w) = 0 := by
  have key : (U.mulVec z) ⬝ᵥ (V.mulVec w)
      = z ⬝ᵥ ((Uᵀ * V).mulVec w) := by
    rw [Matrix.dotProduct_mulVec, mulVec_vecMul_gram, dotProduct_comm,
      Matrix.dotProduct_mulVec, dotProduct_comm]
  rw [key, hUV, Matrix.zero_mulVec, dotProduct_zero]

/-- При ортонормированных `U`, `V` и `Uᵀ * V = 0` энергия разлагается
без перекрёстного члена:
`(U *ᵥ z + V *ᵥ w) ⬝ᵥ (U *ᵥ z + V *ᵥ w) = z ⬝ᵥ z + w ⬝ᵥ w`. -/
theorem fiberPythagoras {d c r : ℕ} (U : Matrix (Fin d) (Fin c) ℝ)
    (V : Matrix (Fin d) (Fin r) ℝ)
    (hU : IsOrthoCol U) (hV : IsOrthoCol V) (hUV : Uᵀ * V = 0)
    (z : Fin c → ℝ) (w : Fin r → ℝ) :
    (U.mulVec z + V.mulVec w) ⬝ᵥ (U.mulVec z + V.mulVec w)
      = z ⬝ᵥ z + w ⬝ᵥ w := by
  have h1 : (U.mulVec z + V.mulVec w) ⬝ᵥ (U.mulVec z + V.mulVec w)
      = (U.mulVec z) ⬝ᵥ (U.mulVec z)
        + 2 * ((U.mulVec z) ⬝ᵥ (V.mulVec w))
        + (V.mulVec w) ⬝ᵥ (V.mulVec w) := by
    rw [dotProduct_add, add_dotProduct, add_dotProduct]
    nlinarith [dotProduct_comm (U *ᵥ z) (V *ᵥ w)]
  rw [h1, orthoNorm U hU z, fiberCross U V hUV z w, orthoNorm V hV w]
  ring

/-- Для `r < d` число координат волокна ранга `r` строго меньше, чем у
полного слоя: `r * d < d * d`. -/
theorem fiberParamCount {d r : ℕ} (hr : r < d) :
    r * d < d * d := by
  have h0 : 0 < d := lt_of_le_of_lt (Nat.zero_le r) hr
  exact Nat.mul_lt_mul_of_lt_of_le hr (Nat.le_refl d) h0

/-- Невязка замороженного ствола: цель `t`, достижимое `y = U·z + V·w` с
ортонормальными `U`, `V`, `Uᵀ V = 0`; `P t = t − U·(Uᵀ t) − V·(Vᵀ t)` —
компонента цели вне `span U ⊕ span V`. Тогда
`‖t − y‖² = ‖P t‖² + ‖Uᵀ t − z‖² + ‖Vᵀ t − w‖²`: минимум по `(z, w)` равен
`‖P t‖²` — пока ствол `U` заморожен (ранний FrozenTrunk), эта компонента
недостижима при любом волокне `V` (HagiOptimalV3: заморозка ствола после
одного домена, варианты Frozen и Hybrid). -/
theorem frozen_trunk_unreachable {d c r : ℕ} (U : Matrix (Fin d) (Fin c) ℝ)
    (V : Matrix (Fin d) (Fin r) ℝ) (hU : IsOrthoCol U) (hV : IsOrthoCol V)
    (hUV : Uᵀ * V = 0) (t : Fin d → ℝ) (z : Fin c → ℝ) (w : Fin r → ℝ) :
    (t - (U *ᵥ z + V *ᵥ w)) ⬝ᵥ (t - (U *ᵥ z + V *ᵥ w))
      = (t - U *ᵥ (Uᵀ *ᵥ t) - V *ᵥ (Vᵀ *ᵥ t)) ⬝ᵥ (t - U *ᵥ (Uᵀ *ᵥ t) - V *ᵥ (Vᵀ *ᵥ t))
        + (U *ᵥ (Uᵀ *ᵥ t - z) + V *ᵥ (Vᵀ *ᵥ t - w)) ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ t - z) + V *ᵥ (Vᵀ *ᵥ t - w)) := by
  have dotMulVec : ∀ (A : Matrix (Fin d) (Fin c) ℝ) (x : Fin c → ℝ) (y : Fin d → ℝ),
      (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
    intro A x y
    rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm]
    have h := Matrix.vecMul_transpose (Aᵀ) y
    simp only [Matrix.transpose_transpose] at h
    rw [h]
  have dotMulVec' : ∀ (A : Matrix (Fin d) (Fin r) ℝ) (x : Fin r → ℝ) (y : Fin d → ℝ),
      (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
    intro A x y
    rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm]
    have h := Matrix.vecMul_transpose (Aᵀ) y
    simp only [Matrix.transpose_transpose] at h
    rw [h]
  set a := Uᵀ *ᵥ t - z with ha
  set b := Vᵀ *ᵥ t - w with hb
  set P := t - U *ᵥ (Uᵀ *ᵥ t) - V *ᵥ (Vᵀ *ᵥ t) with hP
  have hsum : t - (U *ᵥ z + V *ᵥ w) = P + (U *ᵥ a + V *ᵥ b) := by
    simp only [hP, ha, hb, Matrix.mulVec_sub]
    abel
  have hPa : (U *ᵥ a) ⬝ᵥ P = 0 := by
    have key : ∀ u : Fin c → ℝ, (U *ᵥ u) ⬝ᵥ P = 0 := by
      intro u
      rw [hP, dotProduct_sub, dotProduct_sub]
      have h1 : (U *ᵥ u) ⬝ᵥ t = u ⬝ᵥ (Uᵀ *ᵥ t) := by
        exact dotMulVec U u t
      have h2 : (U *ᵥ u) ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ t)) = u ⬝ᵥ (Uᵀ *ᵥ t) := by
        rw [dotMulVec U u (U *ᵥ (Uᵀ *ᵥ t)), Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
      have h3 : (U *ᵥ u) ⬝ᵥ (V *ᵥ (Vᵀ *ᵥ t)) = 0 := fiberCross U V hUV u _
      rw [h1, h2, h3]; ring
    exact key a
  have hPb : (V *ᵥ b) ⬝ᵥ P = 0 := by
    have key : ∀ u : Fin r → ℝ, (V *ᵥ u) ⬝ᵥ P = 0 := by
      intro u
      rw [hP, dotProduct_sub, dotProduct_sub]
      have h1 : (V *ᵥ u) ⬝ᵥ t = u ⬝ᵥ (Vᵀ *ᵥ t) := by
        exact dotMulVec' V u t
      have h2 : (V *ᵥ u) ⬝ᵥ (V *ᵥ (Vᵀ *ᵥ t)) = u ⬝ᵥ (Vᵀ *ᵥ t) := by
        rw [dotMulVec' V u (V *ᵥ (Vᵀ *ᵥ t)), Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
      have h3 : (V *ᵥ u) ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ t)) = 0 := by
        rw [dotProduct_comm]; exact fiberCross U V hUV _ u
      rw [h1, h2, h3]; ring
    exact key b
  have hPa' : P ⬝ᵥ (U *ᵥ a) = 0 := by rw [dotProduct_comm]; exact hPa
  have hPb' : P ⬝ᵥ (V *ᵥ b) = 0 := by rw [dotProduct_comm]; exact hPb
  have hperp : (U *ᵥ a) ⬝ᵥ (V *ᵥ b) = 0 := fiberCross U V hUV a b
  have hperp' : (V *ᵥ b) ⬝ᵥ (U *ᵥ a) = 0 := by rw [dotProduct_comm]; exact hperp
  rw [hsum]
  simp only [add_dotProduct, dotProduct_add, hPa, hPb, hPa', hPb', hperp, hperp',
    add_zero, zero_add, add_zero]

/-! ## Число параметров волокна `CortexFiber` по рангу

Код `optimal_lm.py:1216` выбирает `FIBER_RANK = 1` с комментарием «97 % выигрыша rank 8 при
29 % параметров». Выигрыш — A/B код-агента (не измерялся здесь); доля параметров ниже
пересчитана точно. -/


/-- **Число параметров волокна.** `CortexFiber(model, rank = r)` (`optimal_lm.py:1828–1834`):
`A_h : d×r`, `B_h : r×d`, `U_o : d×r`, `V_o : r×256`, `b_f : 256`, `Bu_f : 256×4`,
`Bv_f : 4×256`. Итого `N(r) = r·(3d + 256) + 2304`. -/
noncomputable def fiberParams (d r : ℕ) : ℕ := r * (3 * d + 256) + 256 + 2048

/-- **Число параметров в вещественных числах — линейно по рангу.** `2304` параметров
(смещение и биграммные таблицы) от ранга не зависят. -/
theorem fiberParams_real (d r : ℕ) :
    (fiberParams d r : ℝ) = r * (3 * (d : ℝ) + 256) + 2304 := by
  unfold fiberParams
  push_cast
  ring

/-- **Снижение ранга с `8` к `1` экономит не более семи восьмых параметров рангозависимой
части:** `N(1)/N(8) ≥ 1/8` при любом `d`. -/
theorem fiberParams_ratio_ge (d : ℕ) :
    1 / 8 ≤ (fiberParams d 1 : ℝ) / fiberParams d 8 := by
  rw [fiberParams_real, fiberParams_real, le_div_iff₀ (by positivity : (0 : ℝ) < _)]
  have hnn : (0 : ℝ) ≤ 3 * (d : ℝ) + 256 + 2304 := by positivity
  nlinarith

/-- **При `d = 64` отношение равно `2752 / 5888 ≈ 0.467`.** Константа `2304` ограничивает
экономию: заявление «29 % параметров» арифметически не воспроизводится для одного волокна
при малых `d` (нужно `d ≈ 328`). -/
theorem fiberParams_ratio_d64 :
    (fiberParams 64 1 : ℝ) / fiberParams 64 8 = 2752 / 5888 := by
  rw [fiberParams_real, fiberParams_real]
  norm_num

theorem fiberParams_ratio_d64_gt_046 : 0.46 < (fiberParams 64 1 : ℝ) / fiberParams 64 8 := by
  rw [fiberParams_ratio_d64]
  norm_num

end Hagi.Architecture
