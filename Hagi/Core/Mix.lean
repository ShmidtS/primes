/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Core.Concat

set_option linter.style.header false

/-!
# Низкоранговое смешивание листьев: когда миксер после конкатенации невидим

Постановка: лист `a` читает смешанное представление `∑_b Q a b • h_b` через
голову `W a`, а объединённый логит — среднее по листьям (`mixedLogits`)
этих логитов отдельных листьев.

`mixed_invisible` — если суммы столбцов `Q` воспроизводят каждую голову
(`∀ b, ∑_a Q a b • W a = W b`), смешанные логиты равны обычным логитам
среднего ансамбля (`plainLogits`): миксер невидим для головы.
Это достаточное условие; обратное не доказано.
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

end Hagi.Core

