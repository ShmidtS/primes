/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Core.ErrorProp
import Hagi.Core.RootContrast
import Hagi.Architecture.SpaceDecoupling

/-!
# Оценка каскадной утечки для проецируемых адаптеров

Над абстрактным носителем линейного каскада из `Hagi.Core.ErrorProp`
(`propagate` над `List (Matrix n n ℝ × (n → ℝ))`) аддитивный адаптер,
входящий в один слой через проекцию на дополнение, утекает на выход не более
чем на вес роутера, умноженный на коэффициент стека,
операторную норму адаптера и достижимую компоненту входа:

* `cascade_leak_bound` — родовая форма входящего вектора:
  `‖propagate S (x + w • ε) − propagate S x‖ ≤ |w| · cascadeGain S · ‖ε‖`.
* `cascade_leak_bound_op` — форма адаптера
  `ε = ΔR *ᵥ (projR U *ᵥ x)`:
  `≤ |w| · cascadeGain S · ‖ΔR‖ · ‖projR U *ᵥ x‖`, i.e.
  `‖net(W + w·Δ_R, x) − net(W, x)‖ ≤ |w| · L_stack · ‖Δ_R‖_op · ‖P_R x‖`
  с `L_stack = ∏ L_m` (`cascadeGain`) и `P_R = projR U`
  (`Hagi.Architecture.SpaceDecoupling`).
* `cascade_leak_bound_contractive` — нерасширяющий стек
  (`‖p.1‖ ≤ 1`, форма `propagate_bound_contractive`): коэффициент
  выпадает.
* `cascade_leak_router_linear` — утечка РОВНО линейна по весу роутера
  `w`: утечка при `w` — это `w •` утечка при `1`.
* `cascade_leak_eq_empty` — точность: на пустом стеке оценка достигается
  с равенством.
* `tailDiag_mulVec_norm_le` + `cascade_leak_bound_rhoTail` — связь со
  спектральным хвостом: для адаптера хвоста спектра `tailDiag m r s`
  (захват ранга `r` оставляет живыми индексы `j ≥ r`) утечка масштабируется как
  `sqrt (rhoTail m s r · ∑ (s j)^2)` (`Hagi.Core.RootContrast`).
* `readback_noise_witness` — свидетель оговорки об односторонней изоляции:
  шум `n` внутри подпространства с `Uᵀ *ᵥ n ≠ 0` существует, когда `0 < c`,
  поэтому `Uᵀ * A_orth = 0` (`fiberSplitOrtho`) защищает инъекцию
  (`fiber_injection_preserves_cortex`), но НЕ считывание волокна `Uᵀ h`,
  которому нужны гейтирование (`w → 0`) или посылка
  `spaceDecoupling_zero_drift` `Uᵀ *ᵥ Δ = 0`.

Граница модели: доказан только линейный каскад — `w = 0.1` даёт ровно
одну десятую утечки при `w = 1` здесь
(`cascade_leak_router_linear`), и одна проекция никогда не обнуляет оценку
(обнуляют только роутер `w → 0` или захват ранга `rhoTail → 0`).
Поведение нелинейной сети не формализовано.
-/

namespace Hagi.Architecture

open Finset Matrix
open scoped Matrix Matrix.Norms.Operator

/-! ## Оценка композиции -/

/-- Основная лемма композиции (форма входящего вектора): утечка на выходе
входного возмущения `w • ε` через каскад `S` не более
`|w| * cascadeGain S * ‖ε‖`. Никаких гипотез сверх носителя. -/
theorem cascade_leak_bound {d : ℕ}
    (S : List (Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)))
    (w : ℝ) (ε : Fin d → ℝ) (x : Fin d → ℝ) :
    ‖Hagi.Core.propagate S (x + w • ε) - Hagi.Core.propagate S x‖
      ≤ |w| * Hagi.Core.cascadeGain S * ‖ε‖ := by
  have hx : x + w • ε - x = w • ε := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [Hagi.Core.propagate_sub, hx, Hagi.Core.propagateLin_smul,
    show ‖w • Hagi.Core.propagateLin S ε‖ = |w| * ‖Hagi.Core.propagateLin S ε‖ from
      norm_smul w (Hagi.Core.propagateLin S ε), mul_assoc]
  exact mul_le_mul_of_nonneg_left (Hagi.Core.propagateLin_norm_le S ε)
    (abs_nonneg w)

/-- С путем адаптера
`ε = ΔR *ᵥ (projR U *ᵥ x)` (адаптер применён к достижимой компоненте входа,
спроецированной на дополнение),
`‖propagate S (x + w • ε) − propagate S x‖ ≤
|w| * cascadeGain S * ‖ΔR‖ * ‖projR U *ᵥ x‖` — то есть
`|w_route| · L_stack · ‖Δ_R‖_op · ‖P_R x‖`, где произведение
по слоям `L_stack = cascadeGain S` и `P_R = projR U`. -/
theorem cascade_leak_bound_op {d c : ℕ} (U : Matrix (Fin d) (Fin c) ℝ)
    (S : List (Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)))
    (w : ℝ) (ΔR : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    ‖Hagi.Core.propagate S (x + w • (ΔR *ᵥ (projR U *ᵥ x)))
        - Hagi.Core.propagate S x‖
      ≤ |w| * Hagi.Core.cascadeGain S * ‖ΔR‖ * ‖projR U *ᵥ x‖ := by
  have h1 := cascade_leak_bound S w (ΔR *ᵥ (projR U *ᵥ x)) x
  have h2 : ‖ΔR *ᵥ (projR U *ᵥ x)‖ ≤ ‖ΔR‖ * ‖projR U *ᵥ x‖ :=
    (Matrix.linfty_opNorm_mulVec ΔR (projR U *ᵥ x)).trans
      (mul_le_mul_of_nonneg_right le_rfl (norm_nonneg _))
  have hG : 0 ≤ Hagi.Core.cascadeGain S :=
    List.prod_nonneg (by
      intro z hz
      simp only [List.mem_map] at hz
      obtain ⟨q, _, rfl⟩ := hz
      exact norm_nonneg q.1)
  calc ‖Hagi.Core.propagate S (x + w • (ΔR *ᵥ (projR U *ᵥ x)))
        - Hagi.Core.propagate S x‖
      ≤ |w| * Hagi.Core.cascadeGain S * ‖ΔR *ᵥ (projR U *ᵥ x)‖ := h1
    _ ≤ |w| * Hagi.Core.cascadeGain S * (‖ΔR‖ * ‖projR U *ᵥ x‖) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg w) hG)
    _ = |w| * Hagi.Core.cascadeGain S * ‖ΔR‖ * ‖projR U *ᵥ x‖ := by ring

/-- Нерасширяющий стек (`‖p.1‖ ≤ 1` для каждого слоя, форма гипотезы
`Hagi.Core.propagate_bound_contractive`): коэффициент стека
выпадает из оценки утечки. -/
theorem cascade_leak_bound_contractive {d c : ℕ}
    (U : Matrix (Fin d) (Fin c) ℝ)
    (S : List (Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)))
    (hα : ∀ p ∈ S, ‖p.1‖ ≤ 1)
    (w : ℝ) (ΔR : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    ‖Hagi.Core.propagate S (x + w • (ΔR *ᵥ (projR U *ᵥ x)))
        - Hagi.Core.propagate S x‖
      ≤ |w| * ‖ΔR‖ * ‖projR U *ᵥ x‖ := by
  have h := cascade_leak_bound_op U S w ΔR x
  have h1 := Hagi.Core.cascadeGain_le_one S hα
  have hG : 0 ≤ Hagi.Core.cascadeGain S :=
    List.prod_nonneg (by
      intro z hz
      simp only [List.mem_map] at hz
      obtain ⟨q, _, rfl⟩ := hz
      exact norm_nonneg q.1)
  calc ‖Hagi.Core.propagate S (x + w • (ΔR *ᵥ (projR U *ᵥ x)))
        - Hagi.Core.propagate S x‖
      ≤ |w| * Hagi.Core.cascadeGain S * ‖ΔR‖ * ‖projR U *ᵥ x‖ := h
    _ ≤ |w| * 1 * ‖ΔR‖ * ‖projR U *ᵥ x‖ := by gcongr
    _ = |w| * ‖ΔR‖ * ‖projR U *ᵥ x‖ := by ring

/-- Утечка РОВНО линейна по весу роутера: разность выходов при весе `w` — это
`w •` разность при весе `1` (форма масштабирования роутером в линейном
каскаде: при `w`, равном одной десятой от `1`, утечка ровно
одна десятая). -/
theorem cascade_leak_router_linear {d : ℕ}
    (S : List (Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)))
    (w : ℝ) (ΔR : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    Hagi.Core.propagate S (x + w • (ΔR *ᵥ x)) - Hagi.Core.propagate S x
      = w • (Hagi.Core.propagate S (x + ΔR *ᵥ x)
          - Hagi.Core.propagate S x) := by
  have hw : x + w • (ΔR *ᵥ x) - x = w • (ΔR *ᵥ x) := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h1 : x + ΔR *ᵥ x - x = ΔR *ᵥ x := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [Hagi.Core.propagate_sub, Hagi.Core.propagate_sub, hw, h1,
    Hagi.Core.propagateLin_smul]

/-- Точность: на пустом стеке утечка — в точности входящий вектор, поэтому
оценка `cascade_leak_bound` достигается (равенство) — оценка
ненулевая и информативная, когда `|w| * ‖ε‖ > 0`. -/
theorem cascade_leak_eq_empty {d : ℕ} (w : ℝ) (ε x : Fin d → ℝ) :
    Hagi.Core.propagate
        ([] : List (Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)))
        (x + w • ε)
      - Hagi.Core.propagate [] x = w • ε := by
  simp [Hagi.Core.propagate]

/-! ## Связь со спектральным хвостом (`rhoTail`) -/

/-- Адаптер хвоста спектра: диагональная матрица, оставляющая живыми
спектральные индексы `j ≥ r` (захват ранга `r`) и обнуляющая захваченные
индексы `j < r`. -/
def tailDiag (m r : ℕ) (s : ℕ → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun j => if r ≤ (j : ℕ) then s j else 0

/-- Перенос индексов между фильтром `Finset.range` из
`Hagi.Core.rhoTail` и фильтром `Finset.univ` по `Fin m`. -/
theorem sum_range_filter_eq_univ_filter (m r : ℕ) (s : ℕ → ℝ) :
    ∑ j ∈ Finset.filter (fun j : ℕ => r ≤ j) (Finset.range m), (s j)^2
      = ∑ j ∈ Finset.filter (fun j : Fin m => r ≤ (j : ℕ)) Finset.univ,
          (s ↑j)^2 := by
  have hR : ∑ j ∈ Finset.filter (fun j : Fin m => r ≤ (j : ℕ)) Finset.univ,
        (s ↑j)^2
      = ∑ j : Fin m, if r ≤ (j : ℕ) then (s ↑j)^2 else 0 :=
    Finset.sum_filter _ _
  rw [hR, Fin.sum_univ_eq_sum_range (f := fun j => if r ≤ j then (s j)^2 else 0),
    ← Finset.sum_filter (fun j : ℕ => r ≤ j) (fun j => (s j)^2)]

/-- Адаптер хвоста спектра действует не более чем на массу хвоста `ℓ₂`:
`‖tailDiag m r s *ᵥ y‖ ≤ sqrt (rhoTail m s r * ∑ (s j)^2) * ‖y‖`
(наибольший живой элемент хвоста не больше квадратного корня из спектральной
энергии хвоста; нормировку даёт `Hagi.Core.rhoTail`). -/
theorem tailDiag_mulVec_norm_le (m r : ℕ) (s : ℕ → ℝ)
    (htot : 0 < ∑ j ∈ Finset.range m, (s j)^2) (y : Fin m → ℝ) :
    ‖tailDiag m r s *ᵥ y‖
      ≤ Real.sqrt (Hagi.Core.rhoTail m s r * ∑ j ∈ Finset.range m, (s j)^2)
          * ‖y‖ := by
  have hnn : 0 ≤ Real.sqrt (Hagi.Core.rhoTail m s r
      * ∑ j ∈ Finset.range m, (s j)^2) :=
    Real.sqrt_nonneg _
  have hmemsq : ∀ i : Fin m,
      ((if r ≤ (i : ℕ) then s i else 0))^2
        ≤ ∑ j ∈ Finset.filter (fun j : ℕ => r ≤ j) (Finset.range m), (s j)^2 := by
    intro i
    by_cases hi : r ≤ (i : ℕ)
    · simp only [hi, ite_true]
      have hle : (s i)^2
          ≤ ∑ j ∈ Finset.filter (fun j : Fin m => r ≤ (j : ℕ)) Finset.univ,
              (s ↑j)^2 := by
        refine Finset.single_le_sum (fun (j : Fin m) _ => sq_nonneg (s ↑j)) ?_
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [← sum_range_filter_eq_univ_filter] at hle
      exact hle
    · simp only [hi, ite_false]
      have h0 : (0:ℝ)^2 = 0 := by ring
      rw [h0]
      exact Finset.sum_nonneg (fun j _ => sq_nonneg (s j))
  have hsq : ∀ i : Fin m,
      |(if r ≤ (i : ℕ) then s i else 0)|
        ≤ Real.sqrt (Hagi.Core.rhoTail m s r
            * ∑ j ∈ Finset.range m, (s j)^2) := by
    intro i
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs]
    have heq : Hagi.Core.rhoTail m s r * ∑ j ∈ Finset.range m, (s j)^2
        = ∑ j ∈ Finset.filter (fun j : ℕ => r ≤ j) (Finset.range m), (s j)^2 := by
      unfold Hagi.Core.rhoTail
      rw [div_mul_cancel₀ _ (ne_of_gt htot)]
    rw [heq]
    exact hmemsq i
  have hyi : ∀ i : Fin m, |y i| ≤ ‖y‖ := fun i =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mp (le_refl _) i
  have hentry : ∀ i : Fin m,
      ‖(tailDiag m r s *ᵥ y) i‖
        ≤ Real.sqrt (Hagi.Core.rhoTail m s r
            * ∑ j ∈ Finset.range m, (s j)^2) * ‖y‖ := by
    intro i
    have hd : (tailDiag m r s *ᵥ y) i
        = (if r ≤ (i : ℕ) then s i else 0) * y i := by
      simp only [tailDiag, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
        mul_ite, zero_mul, Finset.sum_ite_eq']
      simp
    rw [hd, Real.norm_eq_abs, abs_mul]
    calc |(if r ≤ (i : ℕ) then s i else 0)| * |y i|
        ≤ Real.sqrt (Hagi.Core.rhoTail m s r
            * ∑ j ∈ Finset.range m, (s j)^2) * |y i| :=
            mul_le_mul_of_nonneg_right (hsq i) (abs_nonneg _)
      _ ≤ Real.sqrt (Hagi.Core.rhoTail m s r
            * ∑ j ∈ Finset.range m, (s j)^2) * ‖y‖ :=
            mul_le_mul_of_nonneg_left (hyi i) hnn
  exact (pi_norm_le_iff_of_nonneg (mul_nonneg hnn (norm_nonneg y))).mpr hentry

/-- Оценка утечки с адаптером, специализированным к хвосту спектра:
утечка не более `|w| * cascadeGain S * sqrt (rhoTail m s r *
∑ (s j)^2) * ‖projR U *ᵥ x‖` — одна проекция оставляет произведение
`sqrt rhoTail · router`; захват ранга (`rhoTail → 0`) или роутер (`w → 0`)
убивают его. -/
theorem cascade_leak_bound_rhoTail (m r : ℕ) (s : ℕ → ℝ)
    (htot : 0 < ∑ j ∈ Finset.range m, (s j)^2) (c : ℕ)
    (U : Matrix (Fin m) (Fin c) ℝ)
    (S : List (Matrix (Fin m) (Fin m) ℝ × (Fin m → ℝ)))
    (w : ℝ) (x : Fin m → ℝ) :
    ‖Hagi.Core.propagate S (x + w • (tailDiag m r s *ᵥ (projR U *ᵥ x)))
        - Hagi.Core.propagate S x‖
      ≤ |w| * Hagi.Core.cascadeGain S
          * Real.sqrt (Hagi.Core.rhoTail m s r
              * ∑ j ∈ Finset.range m, (s j)^2)
          * ‖projR U *ᵥ x‖ := by
  have h1 := cascade_leak_bound S w (tailDiag m r s *ᵥ (projR U *ᵥ x)) x
  have h2 := tailDiag_mulVec_norm_le m r s htot (projR U *ᵥ x)
  have hG : 0 ≤ Hagi.Core.cascadeGain S :=
    List.prod_nonneg (by
      intro z hz
      simp only [List.mem_map] at hz
      obtain ⟨q, _, rfl⟩ := hz
      exact norm_nonneg q.1)
  calc ‖Hagi.Core.propagate S (x + w • (tailDiag m r s *ᵥ (projR U *ᵥ x)))
        - Hagi.Core.propagate S x‖
      ≤ |w| * Hagi.Core.cascadeGain S
          * ‖tailDiag m r s *ᵥ (projR U *ᵥ x)‖ := h1
    _ ≤ |w| * Hagi.Core.cascadeGain S
          * (Real.sqrt (Hagi.Core.rhoTail m s r
              * ∑ j ∈ Finset.range m, (s j)^2) * ‖projR U *ᵥ x‖) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg w) hG)
    _ = |w| * Hagi.Core.cascadeGain S
          * Real.sqrt (Hagi.Core.rhoTail m s r
              * ∑ j ∈ Finset.range m, (s j)^2)
          * ‖projR U *ᵥ x‖ := by ring

/-! ## Оговорка об односторонней изоляции (считывание) -/

/-- Свидетель оговорки об односторонней изоляции: когда кора нетривиальна
(`0 < c`), существует шум состояния `n ≠ 0`, чьё считывание
`Uᵀ *ᵥ n` ненулевое (возьмите направление внутри подпространства
`U *ᵥ Pi.single 0 1`). Значит, изоляция со стороны адаптера
`Uᵀ * A_orth = 0` (`fiberSplitOrtho`,
`fiber_injection_preserves_cortex`) НЕ защищает считывание волокна
`Uᵀ h` от шума состояния с компонентой в инвариантном подпространстве:
для защиты считывания нужны гейтирование (вес роутера `0`) или посылка
о шуме из `spaceDecoupling_zero_drift`
(`Uᵀ *ᵥ Δ = 0`). -/
theorem readback_noise_witness {d c : ℕ} (hc : 0 < c)
    (U : Matrix (Fin d) (Fin c) ℝ) (hU : IsOrthoCol U) :
    ∃ n : Fin d → ℝ, n ≠ 0 ∧ Uᵀ *ᵥ n ≠ 0 := by
  have h1 : Uᵀ *ᵥ (U *ᵥ (Pi.single (⟨0, hc⟩ : Fin c) 1))
      = (Pi.single (⟨0, hc⟩ : Fin c) 1 : Fin c → ℝ) := by
    rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  have h2 : (Pi.single (⟨0, hc⟩ : Fin c) 1 : Fin c → ℝ) ≠ 0 := by
    intro h
    have := congrFun h ⟨0, hc⟩
    simp at this
  refine ⟨U *ᵥ (Pi.single (⟨0, hc⟩ : Fin c) 1), ?_, ?_⟩
  · intro h0
    apply h2
    rw [← h1, h0, Matrix.mulVec_zero]
  · rw [h1]
    exact h2

end Hagi.Architecture
