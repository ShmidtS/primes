/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Core.Concat


/-!
# Низкоранговое смешивание листьев: когда миксер после конкатенации невидим

Постановка: лист `a` читает смешанное представление `∑_b Q a b • h_b` через
голову `W a`, а объединённый логит — среднее по листьям (`mixedLogits`)
этих логитов отдельных листьев.

`mixed_invisible` — если суммы столбцов `Q` воспроизводят каждую голову
(`∀ b, ∑_a Q a b • W a = W b`), смешанные логиты равны обычным логитам
среднего ансамбля (`plainLogits`): миксер невидим для головы.
Условие необходимо и достаточно: обратное доказано (`mixed_visible_iff`),
поскольку разность логитов — линейная форма по `h` с ядром `∑_a Q a b • W a − W b`.
-/

open scoped Matrix

namespace Hagi.Core

variable {k n : Type*} [Fintype k] [Fintype n]

/-- Объединённые логиты смешанной лестницы: каждый лист a читает
Q-смешанные скрытые состояния через свою голову W a, а головы
усредняются. -/
noncomputable def mixedLogits (Q : n → n → ℝ)
    (W : n → (k → ℝ)) (h : n → (k → ℝ)) : ℝ :=
  (∑ a, (W a) ⬝ᵥ (∑ b, Q a b • h b)) / (Fintype.card n)

/-- Логит среднего несмешанного ансамбля (головы читают тождественные
представления). -/
noncomputable def plainLogits (W : n → (k → ℝ)) (h : n → (k → ℝ)) : ℝ :=
  (∑ a, (W a) ⬝ᵥ h a) / (Fintype.card n)

/-- Если суммы столбцов миксера воспроизводят каждую голову (`hinv`), то
смешанные логиты равны обычным логитам среднего ансамбля: миксер
невидим для головы. По билинейности двойная сумма перегруппировывается
в `∑_b (∑_a Q a b • W a) ⬝ᵥ h b`, а каждая внутренняя сумма голов равна `W b`
по `hinv`. -/
theorem mixed_invisible {Q : n → n → ℝ} {W : n → (k → ℝ)}
    {h : n → (k → ℝ)}
    (hinv : ∀ b : n, ∑ a, Q a b • W a = W b) :
    mixedLogits Q W h = plainLogits W h := by
  unfold mixedLogits plainLogits
  have key : ∀ a : n,
      (W a) ⬝ᵥ (∑ b, Q a b • h b)
        = ∑ b, Q a b * ((W a) ⬝ᵥ h b) := by
    intro a
    rw [dotProduct_sum]
    exact Finset.sum_congr rfl fun b _ => dotProduct_smul _ _ _
  have hstep : (∑ a, (W a) ⬝ᵥ (∑ b, Q a b • h b))
      = ∑ b, (∑ a, Q a b • W a) ⬝ᵥ h b := by
    simp only [key]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    -- ∑_a Q a b * (W a ⬝ᵥ h b) = (∑_a Q a b • W a) ⬝ᵥ h b
    have h2 : (∑ a, Q a b • W a) ⬝ᵥ h b
        = ∑ a, Q a b * ((W a) ⬝ᵥ h b) := by
      simp only [Finset.sum_apply, dotProduct, Finset.sum_mul,
        Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h2]
  rw [hstep]
  simp only [hinv]

/-- **Разность смешанных и обычных логитов — линейная форма по `h` с ядром
`r_b = ∑_a Q a b • W a − W b`.** -/
theorem mixed_minus_plain {Q : n → n → ℝ} {W : n → (k → ℝ)} {h : n → (k → ℝ)} :
    mixedLogits Q W h - plainLogits W h
      = (∑ b, ((∑ a, Q a b • W a - W b) ⬝ᵥ h b)) / (Fintype.card n) := by
  have key : ∀ a : n,
      (W a) ⬝ᵥ (∑ b, Q a b • h b) = ∑ b, Q a b * ((W a) ⬝ᵥ h b) := by
    intro a
    rw [dotProduct_sum]
    exact Finset.sum_congr rfl fun b _ => dotProduct_smul _ _ _
  have hstep : (∑ a, (W a) ⬝ᵥ (∑ b, Q a b • h b))
      = ∑ b, (∑ a, Q a b • W a) ⬝ᵥ h b := by
    simp only [key]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Finset.sum_apply, dotProduct, Finset.sum_mul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hplain : (∑ a, (W a) ⬝ᵥ h a) = ∑ b, (W b) ⬝ᵥ h b := rfl
  unfold mixedLogits plainLogits
  rw [← sub_div, ← Finset.sum_sub_distrib, Finset.sum_sub_distrib, hstep, hplain]
  rw [← Finset.sum_sub_distrib]
  apply congrArg (fun v : ℝ => v / (Fintype.card n))
  apply Finset.sum_congr rfl
  intro b _
  simp only [dotProduct, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- **Обратное к `mixed_invisible` (без дополнительных условий):** если миксер
невиден для ВСЕХ представлений `h`, то суммы столбцов `Q` воспроизводят каждую
голову. Каждое `h b` входит в разность свободно, поэтому взятие
`h b' = δ_{b'} • r_b` даёт `0 = ‖r_b‖²`. -/
theorem mixed_visible_iff [Nonempty n] [DecidableEq n] {Q : n → n → ℝ} {W : n → (k → ℝ)} :
    (∀ h : n → (k → ℝ), mixedLogits Q W h = plainLogits W h)
      ↔ ∀ b : n, ∑ a, Q a b • W a = W b := by
  constructor
  · intro hall b
    set r : k → ℝ := ∑ a, Q a b • W a - W b with hr
    have hdiff := mixed_minus_plain (Q := Q) (W := W)
      (h := fun b' => if b' = b then r else 0)
    have hzero : mixedLogits Q W (fun b' => if b' = b then r else 0)
        - plainLogits W (fun b' => if b' = b then r else 0) = 0 :=
      sub_eq_zero.mpr (hall _)
    have hsum : (∑ b', ((∑ a, Q a b' • W a - W b') ⬝ᵥ (if b' = b then r else 0)))
        = ((∑ a, Q a b • W a - W b) ⬝ᵥ r) := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'
        rw [ite_eq_right hb']
        exact dotProduct_zero _
      · intro hb
        exact absurd (Finset.mem_univ b) hb
    rw [hsum] at hdiff
    rw [hzero] at hdiff
    have hdot : (∑ a, Q a b • W a - W b) ⬝ᵥ r = r ⬝ᵥ r := by
      rw [hr]
    rw [hdot] at hdiff
    have hz := (div_eq_zero_iff).mp hdiff.symm
    have hcard : ((Fintype.card n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)
    have hr0 : r = 0 := dotProduct_self_eq_zero.mp (hz.resolve_right hcard)
    exact sub_eq_zero.mp hr0
  · intro hinv h
    exact mixed_invisible hinv

end Hagi.Core

