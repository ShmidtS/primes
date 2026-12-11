/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Model.LogitBennett

/-!
# LogitBennettBatch — точный батчевый Беннетт (синтез V13, B.2)

Скалярный `bennett_majorant` (`LogitBennett`) суммируется по батчу: при общем
сдвиге логита `h` средняя logit-потеря мажорируется **средней кривизной**
`c̄ = mean σ(tᵢ)(1−σ(tᵢ))` и средним градиентом `ḡ = mean σ(tᵢ)`:

* `batchLoss` — `L̄(h) = (1/n)·Σ logitLoss(tᵢ + h)`;
* `batch_majorant` — `L̄(h) − L̄(0) − ḡ·h ≤ c̄·(e^{|h|} − 1 − |h|)`

Следствие: оптимальный для мажоранты шаг `h* = ln(1 + ḡ/c̄)` (при `0 < ḡ < c̄`)
— глобальный минимум `B(h) = −ḡ·h + c̄·(e^{h} − 1 − h)`, а не корень
уравнения «выигрыш = 0» (аудит §C о Беннетте).

-/

open Hagi.Model.LogitSelfConcord Hagi.Model.LogitBennett
namespace Hagi.Model
/-- Средняя logit-потеря батча при общем сдвиге логита `h`. -/
noncomputable def batchLoss {n : ℕ} (t : Fin n → ℝ) (h : ℝ) : ℝ :=
  (∑ i, logitLoss (t i + h)) / (n : ℝ)

/-- **Батчевый Беннетт (точный).** Средняя потеря батча при общем сдвиге `h`
мажорируется средней кривизной `c̄ = mean σ(1−σ)`: 
`L̄(h) − L̄(0) − h·ḡ ≤ c̄·(e^{|h|} − 1 − |h|)`, где `ḡ = mean σ(t)`. -/
theorem batch_majorant {n : ℕ} (hn : 0 < n) (t : Fin n → ℝ) (h : ℝ) :
    batchLoss t h - batchLoss t 0 - ((∑ i, Real.sigmoid (t i)) / (n : ℝ)) * h
      ≤ ((∑ i, Real.sigmoid (t i) * (1 - Real.sigmoid (t i))) / (n : ℝ))
          * (Real.exp |h| - 1 - |h|) := by
  unfold batchLoss
  have key : (∑ i, (logitLoss (t i + h) - logitLoss (t i) - Real.sigmoid (t i) * h))
      ≤ ∑ i, Real.sigmoid (t i) * (1 - Real.sigmoid (t i)) * (Real.exp |h| - 1 - |h|) :=
    Finset.sum_le_sum fun i _ => bennett_majorant (t i) h
  have hsplit : (∑ i, (logitLoss (t i + h) - logitLoss (t i) - Real.sigmoid (t i) * h))
      = (∑ i, logitLoss (t i + h)) - (∑ i, logitLoss (t i)) - (∑ i, Real.sigmoid (t i)) * h := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hsplit2 : (∑ i, Real.sigmoid (t i) * (1 - Real.sigmoid (t i)) * (Real.exp |h| - 1 - |h|))
      = (∑ i, Real.sigmoid (t i) * (1 - Real.sigmoid (t i))) * (Real.exp |h| - 1 - |h|) := by
    rw [← Finset.sum_mul]
  rw [hsplit, hsplit2] at key
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [add_zero]
  have hle := div_le_div_of_nonneg_right key hn0.le
  have e1 : (∑ i, logitLoss (t i + h)) - (∑ i, logitLoss (t i)) - (∑ i, Real.sigmoid (t i)) * h
      = (∑ i, logitLoss (t i + h)) - (∑ i, logitLoss (t i))
        - ((∑ i, Real.sigmoid (t i)) / (n : ℝ)) * h * (n : ℝ) := by
    field_simp
  have e2 : (∑ i, Real.sigmoid (t i) * (1 - Real.sigmoid (t i))) * (Real.exp |h| - 1 - |h|)
      = ((∑ i, Real.sigmoid (t i) * (1 - Real.sigmoid (t i))) / (n : ℝ))
          * (Real.exp |h| - 1 - |h|) * (n : ℝ) := by
    field_simp
  rw [e1, e2, sub_div, sub_div] at hle
  convert hle using 1 <;> field_simp
end Hagi.Model
