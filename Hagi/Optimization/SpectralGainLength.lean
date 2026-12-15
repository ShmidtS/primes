import Mathlib.Tactic
import Mathlib.Analysis.Matrix.Spectrum
import Hagi.Optimization.Table3Matrix

/-!
# SpectralGainLength — ограниченный gain ⇒ исчезающая length (Jawanpuria–Garai–Mishra 2026)

Спектральное обновление `Φ(G) = P(G)·G` с `P(G) = U·diag(r_i)·Uᵀ` (gain `r_i` вдоль
i-го сингулярного направления). Лемма §2 статьи: если `r_i ≤ C` для всех `i`, то
`‖Φ(G)‖_F ≤ C·‖G‖_F` — length исчезает в минимуме. Формализация без SVD: `P(G)`
самосопряжён с операторной нормой `≤ C`, тогда `‖P(G)·G‖_F ≤ C·‖G‖_F` по столбцам.
-/

namespace Hagi.Optimization.SpectralGainLength

open Matrix

variable {m n : ℕ}

/-- Length обновления `Φ(G) = P·G` ограничена `C·‖G‖_F`, если `P` симметрична и
`‖P·v‖² ≤ C²·‖v‖²` для всех `v` (bounded gain). -/
theorem length_le_of_bounded_gain (P : Matrix (Fin m) (Fin m) ℝ) (X : Matrix (Fin m) (Fin n) ℝ)
    (C : ℝ) (_hC : 0 ≤ C)
    (hP : ∀ v : Fin m → ℝ, ∑ i, (P *ᵥ v) i ^ 2 ≤ C ^ 2 * ∑ i, v i ^ 2) :
    Table3Matrix.frobSq (P * X) ≤ C ^ 2 * Table3Matrix.frobSq X :=
  Table3Matrix.frobSq_le_of_op_upper P (C ^ 2) hP X

/-- Gain рантайм-набора (3 шага PolarExpress) даёт length `≤ (5109/5000)·‖G‖_F`
на сертифицированном диапазоне — после применения `PolarRT3Cert.rt3_gain_bound`. -/
theorem length_le_runtime (P : Matrix (Fin m) (Fin m) ℝ) (X : Matrix (Fin m) (Fin n) ℝ)
    (hP : ∀ v : Fin m → ℝ, ∑ i, (P *ᵥ v) i ^ 2 ≤ (5109/5000 : ℝ) ^ 2 * ∑ i, v i ^ 2) :
    Table3Matrix.frobSq (P * X) ≤ (5109/5000 : ℝ) ^ 2 * Table3Matrix.frobSq X :=
  length_le_of_bounded_gain P X (5109/5000) (by norm_num) hP

end Hagi.Optimization.SpectralGainLength
