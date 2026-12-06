import Mathlib.Tactic
import Hagi.Optimization.NewtonSchulzCompose
import Hagi.Optimization.PolarExpressCert

open Hagi.Optimization Hagi.Optimization.NewtonSchulzCompose

namespace Hagi.Optimization.Table3Cert

/-!
# Table3Cert — 10-шаговый Muon (MiniMax-M4, Table 3): формальный сертификат

Коэффициенты `(a_k, b_k, c_k)` взяты как точные рациональные числа из Table 3
(десятичная запись → `Fraction`). Все шаги в режиме `polar_express_step_bound_up`;
интервалы и breakpoints вычислены скриптом `scripts/table3_cert.py` (адаптивный
знаменатель `BL`: при фиксированном 4096 `BL` обнуляется уже на шаге 1).
Итог: `σ ∈ [1/100000, 1] ↦ [0.99687, 1.002]` — закрывает HONEST-GAP малых σ.
-/

set_option maxHeartbeats 1000000 in
noncomputable def steps : List (ℝ × ℝ × ℝ) :=
  [((4732508849/1000000000 : ℝ), (-12335020239/1000000000 : ℝ), (4398126631/500000000 : ℝ)), ((89420089/20000000 : ℝ), (-7504230597/1000000000 : ℝ), (722558403/200000000 : ℝ)), ((709120541/200000000 : ℝ), (-1052300873/250000000 : ℝ), (180941483/125000000 : ℝ)), ((3640357367/1000000000 : ℝ), (-4583299393/1000000000 : ℝ), (1733817117/1000000000 : ℝ)), ((3640357367/1000000000 : ℝ), (-4583299393/1000000000 : ℝ), (1733817117/1000000000 : ℝ)), ((3640357367/1000000000 : ℝ), (-4583299393/1000000000 : ℝ), (1733817117/1000000000 : ℝ)), ((3640357367/1000000000 : ℝ), (-4583299393/1000000000 : ℝ), (1733817117/1000000000 : ℝ)), ((1543733341/500000000 : ℝ), (-3887196433/1000000000 : ℝ), (91905513/62500000 : ℝ)), ((2379997469/1000000000 : ℝ), (-2344821481/1000000000 : ℝ), (926746169/1000000000 : ℝ)), ((2/1 : ℝ), (-3/2 : ℝ), (1/2 : ℝ))]

theorem step1_bound {x : ℝ} (hx1 : ((1/100000) : ℝ) ≤ x) (hx2 : x ≤ (1 : ℝ)) :
    ((1893/40000000) : ℝ) ≤ p5 (4732508849/1000000000 : ℝ) (-12335020239/1000000000 : ℝ) (4398126631/500000000 : ℝ) x ∧ p5 (4732508849/1000000000 : ℝ) (-12335020239/1000000000 : ℝ) (4398126631/500000000 : ℝ) x ≤ ((747/625) : ℝ) := by
  refine polar_express_step_bound_up (4732508849/1000000000 : ℝ) (-12335020239/1000000000 : ℝ) (4398126631/500000000 : ℝ) ((1/100000) : ℝ) (1 : ℝ) ((203/512) : ℝ) ((1625/4096) : ℝ) ((3387/4096) : ℝ) ((847/1024) : ℝ) ((1893/40000000) : ℝ) ((747/625) : ℝ)
    (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)
    hx1 hx2

theorem step2_bound {x : ℝ} (hx1 : ((1893/40000000) : ℝ) ≤ x) (hx2 : x ≤ ((747/625) : ℝ)) :
    ((21159/100000000) : ℝ) ≤ p5 (89420089/20000000 : ℝ) (-7504230597/1000000000 : ℝ) (722558403/200000000 : ℝ) x ∧ p5 (89420089/20000000 : ℝ) (-7504230597/1000000000 : ℝ) (722558403/200000000 : ℝ) x ≤ ((7059/5000) : ℝ) := by
  refine polar_express_step_bound_up (89420089/20000000 : ℝ) (-7504230597/1000000000 : ℝ) (722558403/200000000 : ℝ) ((1893/40000000) : ℝ) ((747/625) : ℝ) ((2039/4096) : ℝ) ((255/512) : ℝ) ((1023/1024) : ℝ) ((4093/4096) : ℝ) ((21159/100000000) : ℝ) ((7059/5000) : ℝ)
    (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)
    hx1 hx2

theorem step3_bound {x : ℝ} (hx1 : ((21159/100000000) : ℝ) ≤ x) (hx2 : x ≤ ((7059/5000) : ℝ)) :
    ((75021/100000000) : ℝ) ≤ p5 (709120541/200000000 : ℝ) (-1052300873/250000000 : ℝ) (180941483/125000000 : ℝ) x ∧ p5 (709120541/200000000 : ℝ) (-1052300873/250000000 : ℝ) (180941483/125000000 : ℝ) x ≤ ((13321/10000) : ℝ) := by
  refine polar_express_step_bound_up (709120541/200000000 : ℝ) (-1052300873/250000000 : ℝ) (180941483/125000000 : ℝ) ((21159/100000000) : ℝ) ((7059/5000) : ℝ) ((607/1024) : ℝ) ((2429/4096) : ℝ) ((2417/2048) : ℝ) ((4835/4096) : ℝ) ((75021/100000000) : ℝ) ((13321/10000) : ℝ)
    (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)
    hx1 hx2

theorem step4_bound {x : ℝ} (hx1 : ((75021/100000000) : ℝ) ≤ x) (hx2 : x ≤ ((13321/10000) : ℝ)) :
    ((2731/1000000) : ℝ) ≤ p5 (3640357367/1000000000 : ℝ) (-4583299393/1000000000 : ℝ) (1733817117/1000000000 : ℝ) x ∧ p5 (3640357367/1000000000 : ℝ) (-4583299393/1000000000 : ℝ) (1733817117/1000000000 : ℝ) x ≤ ((13321/10000) : ℝ) := by
  refine polar_express_step_bound_up (3640357367/1000000000 : ℝ) (-4583299393/1000000000 : ℝ) (1733817117/1000000000 : ℝ) ((75021/100000000) : ℝ) ((13321/10000) : ℝ) ((2373/4096) : ℝ) ((1187/2048) : ℝ) ((4579/4096) : ℝ) ((1145/1024) : ℝ) ((2731/1000000) : ℝ) ((13321/10000) : ℝ)
    (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)
    hx1 hx2

theorem step5_bound {x : ℝ} (hx1 : ((2731/1000000) : ℝ) ≤ x) (hx2 : x ≤ ((13321/10000) : ℝ)) :
    ((99417/10000000) : ℝ) ≤ p5 (3640357367/1000000000 : ℝ) (-4583299393/1000000000 : ℝ) (1733817117/1000000000 : ℝ) x ∧ p5 (3640357367/1000000000 : ℝ) (-4583299393/1000000000 : ℝ) (1733817117/1000000000 : ℝ) x ≤ ((13321/10000) : ℝ) := by
  refine polar_express_step_bound_up (3640357367/1000000000 : ℝ) (-4583299393/1000000000 : ℝ) (1733817117/1000000000 : ℝ) ((2731/1000000) : ℝ) ((13321/10000) : ℝ) ((2373/4096) : ℝ) ((1187/2048) : ℝ) ((4579/4096) : ℝ) ((1145/1024) : ℝ) ((99417/10000000) : ℝ) ((13321/10000) : ℝ)
    (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)
    hx1 hx2

theorem step6_bound {x : ℝ} (hx1 : ((99417/10000000) : ℝ) ≤ x) (hx2 : x ≤ ((13321/10000) : ℝ)) :
    ((18093/500000) : ℝ) ≤ p5 (3640357367/1000000000 : ℝ) (-4583299393/1000000000 : ℝ) (1733817117/1000000000 : ℝ) x ∧ p5 (3640357367/1000000000 : ℝ) (-4583299393/1000000000 : ℝ) (1733817117/1000000000 : ℝ) x ≤ ((13321/10000) : ℝ) := by
  refine polar_express_step_bound_up (3640357367/1000000000 : ℝ) (-4583299393/1000000000 : ℝ) (1733817117/1000000000 : ℝ) ((99417/10000000) : ℝ) ((13321/10000) : ℝ) ((2373/4096) : ℝ) ((1187/2048) : ℝ) ((4579/4096) : ℝ) ((1145/1024) : ℝ) ((18093/500000) : ℝ) ((13321/10000) : ℝ)
    (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)
    hx1 hx2

theorem step7_bound {x : ℝ} (hx1 : ((18093/500000) : ℝ) ≤ x) (hx2 : x ≤ ((13321/10000) : ℝ)) :
    ((13151/100000) : ℝ) ≤ p5 (3640357367/1000000000 : ℝ) (-4583299393/1000000000 : ℝ) (1733817117/1000000000 : ℝ) x ∧ p5 (3640357367/1000000000 : ℝ) (-4583299393/1000000000 : ℝ) (1733817117/1000000000 : ℝ) x ≤ ((13321/10000) : ℝ) := by
  refine polar_express_step_bound_up (3640357367/1000000000 : ℝ) (-4583299393/1000000000 : ℝ) (1733817117/1000000000 : ℝ) ((18093/500000) : ℝ) ((13321/10000) : ℝ) ((2373/4096) : ℝ) ((1187/2048) : ℝ) ((4579/4096) : ℝ) ((1145/1024) : ℝ) ((13151/100000) : ℝ) ((13321/10000) : ℝ)
    (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)
    hx1 hx2

theorem step8_bound {x : ℝ} (hx1 : ((13151/100000) : ℝ) ≤ x) (hx2 : x ≤ ((13321/10000) : ℝ)) :
    ((9931/25000) : ℝ) ≤ p5 (1543733341/500000000 : ℝ) (-3887196433/1000000000 : ℝ) (91905513/62500000 : ℝ) x ∧ p5 (1543733341/500000000 : ℝ) (-3887196433/1000000000 : ℝ) (91905513/62500000 : ℝ) x ≤ ((5649/5000) : ℝ) := by
  refine polar_express_step_bound_up (1543733341/500000000 : ℝ) (-3887196433/1000000000 : ℝ) (91905513/62500000 : ℝ) ((13151/100000) : ℝ) ((13321/10000) : ℝ) ((2373/4096) : ℝ) ((1187/2048) : ℝ) ((4579/4096) : ℝ) ((1145/1024) : ℝ) ((9931/25000) : ℝ) ((5649/5000) : ℝ)
    (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)
    hx1 hx2

theorem step9_bound {x : ℝ} (hx1 : ((9931/25000) : ℝ) ≤ x) (hx2 : x ≤ ((5649/5000) : ℝ)) :
    ((80761/100000) : ℝ) ≤ p5 (2379997469/1000000000 : ℝ) (-2344821481/1000000000 : ℝ) (926746169/1000000000 : ℝ) x ∧ p5 (2379997469/1000000000 : ℝ) (-2344821481/1000000000 : ℝ) (926746169/1000000000 : ℝ) x ≤ ((10181/10000) : ℝ) := by
  refine polar_express_step_bound_up (2379997469/1000000000 : ℝ) (-2344821481/1000000000 : ℝ) (926746169/1000000000 : ℝ) ((9931/25000) : ℝ) ((5649/5000) : ℝ) ((1461/2048) : ℝ) ((11689/16384) : ℝ) ((8229/8192) : ℝ) ((16459/16384) : ℝ) ((80761/100000) : ℝ) ((10181/10000) : ℝ)
    (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)
    hx1 hx2

theorem step10_bound {x : ℝ} (hx1 : ((80761/100000) : ℝ) ≤ x) (hx2 : x ≤ ((10181/10000) : ℝ)) :
    ((99687/100000) : ℝ) ≤ p5 (2/1 : ℝ) (-3/2 : ℝ) (1/2 : ℝ) x ∧ p5 (2/1 : ℝ) (-3/2 : ℝ) (1/2 : ℝ) x ≤ ((501/500) : ℝ) := by
  refine polar_express_step_bound_up (2/1 : ℝ) (-3/2 : ℝ) (1/2 : ℝ) ((80761/100000) : ℝ) ((10181/10000) : ℝ) ((7327/8192) : ℝ) ((14655/16384) : ℝ) ((16383/16384) : ℝ) ((16385/16384) : ℝ) ((99687/100000) : ℝ) ((501/500) : ℝ)
    (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)
    hx1 hx2

/-- **Полный сертификат Table 3**: `σ ∈ [1/100000, 1] ↦ [0.99687, 1.002]`. -/
theorem table3_cert : PolarChainCert (1/100000) 1 steps ((99687/100000) : ℝ) ((501/500) : ℝ) := by
  refine .cons (fun h1 h2 => step1_bound h1 h2) (.cons (fun h1 h2 => step2_bound h1 h2) (
    .cons (fun h1 h2 => step3_bound h1 h2) (.cons (fun h1 h2 => step4_bound h1 h2) (
    .cons (fun h1 h2 => step5_bound h1 h2) (.cons (fun h1 h2 => step6_bound h1 h2) (
    .cons (fun h1 h2 => step7_bound h1 h2) (.cons (fun h1 h2 => step8_bound h1 h2) (
    .cons (fun h1 h2 => step9_bound h1 h2) (.cons (fun h1 h2 => step10_bound h1 h2) (.nil le_rfl le_rfl))))))))))

/-- Итоговая теорема: для любого `x ∈ [1e-5, 1]` десятишаговая композиция лежит в `[0.99687, 1.002]`. -/
theorem table3_sigma {x : ℝ} (hx1 : (1/100000 : ℝ) ≤ x) (hx2 : x ≤ 1) :
    ((99687/100000) : ℝ) ≤ p5Chain steps x ∧ p5Chain steps x ≤ ((501/500) : ℝ) :=
  polar_express_compose_cert table3_cert hx1 hx2



set_option maxHeartbeats 1000000 in
/-- **Table 3 на нулевом окне**: `σ ∈ [0, 1e-5] ↦ [0, 0.997]` — нижний край домена,
где цепочка ещё не успевает вытянуть σ к 1 (компоненты с относительным σ < 1e-5
подавляются — фильтрация шума); верхняя граница всё равно ≤ 1.002. -/
theorem table3_cert0 : PolarChainCert 0 (1/100000 : ℝ) steps 0 ((501/500) : ℝ) := by
  refine   .cons (polar_step_box_zero (4732508849/1000000000 : ℝ) (-12335020239/1000000000 : ℝ)
      (4398126631/500000000 : ℝ) (1/100000 : ℝ) (4733/100000000 : ℝ) (by norm_num1) (by norm_num1)
      (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)
    (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)
    (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1))
    (
      .cons (polar_step_box_zero (89420089/20000000 : ℝ) (-7504230597/1000000000 : ℝ)
          (722558403/200000000 : ℝ) (4733/100000000 : ℝ) (2117/10000000 : ℝ) (by norm_num1) (by norm_num1)
          (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)
    (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)
    (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1))
        (
          .cons (polar_step_box_zero (709120541/200000000 : ℝ) (-1052300873/250000000 : ℝ)
              (180941483/125000000 : ℝ) (2117/10000000 : ℝ) (7507/10000000 : ℝ) (by norm_num1) (by norm_num1)
              (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)
    (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)
    (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1))
            (
              .cons (polar_step_box_zero (3640357367/1000000000 : ℝ) (-4583299393/1000000000 : ℝ)
                  (1733817117/1000000000 : ℝ) (7507/10000000 : ℝ) (2733/1000000 : ℝ) (by norm_num1) (by norm_num1)
                  (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)
    (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)
    (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1))
                (
                  .cons (polar_step_box_zero (3640357367/1000000000 : ℝ) (-4583299393/1000000000 : ℝ)
                      (1733817117/1000000000 : ℝ) (2733/1000000 : ℝ) (9951/1000000 : ℝ) (by norm_num1) (by norm_num1)
                      (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)
    (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)
    (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1))
                    (
                      .cons (polar_step_box_zero (3640357367/1000000000 : ℝ) (-4583299393/1000000000 : ℝ)
                          (1733817117/1000000000 : ℝ) (9951/1000000 : ℝ) (3623/100000 : ℝ) (by norm_num1) (by norm_num1)
                          (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)
    (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)
    (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1))
                        (
                          .cons (polar_step_box_zero (3640357367/1000000000 : ℝ) (-4583299393/1000000000 : ℝ)
                              (1733817117/1000000000 : ℝ) (3623/100000 : ℝ) (1317/10000 : ℝ) (by norm_num1) (by norm_num1)
                              (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)
    (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)
    (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1))
                            (
                              .cons (polar_step_box_zero (1543733341/500000000 : ℝ) (-3887196433/1000000000 : ℝ)
                                  (91905513/62500000 : ℝ) (1317/10000 : ℝ) (1989/5000 : ℝ) (by norm_num1) (by norm_num1)
                                  (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)
    (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)
    (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1))
                                (
                                  .cons (polar_step_box_zero (2379997469/1000000000 : ℝ) (-2344821481/1000000000 : ℝ)
                                      (926746169/1000000000 : ℝ) (1989/5000 : ℝ) (2021/2500 : ℝ) (by norm_num1) (by norm_num1)
                                      (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)
    (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)
    (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1))
                                    (
                                      .cons (polar_step_box_zero (2/1 : ℝ) (-3/2 : ℝ)
                                          (1/2 : ℝ) (2021/2500 : ℝ) (501/500 : ℝ) (by norm_num1) (by norm_num1)
                                          (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)
    (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)
    (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1))
                                        (.nil (by norm_num1) (by norm_num1)))))))))))

/-- **Table 3 на всём замкнутом домене `σ ∈ [0, 1]`**: `0 ≤ p5Chain steps σ ≤ 1.002`
(нижняя граница 0.99687 — только на `[1e-5, 1]`, `table3_sigma`). -/
theorem table3_sigma0 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ p5Chain steps x ∧ p5Chain steps x ≤ (501/500 : ℝ) := by
  by_cases hxm : x ≤ 1/100000
  · have h := polar_express_compose_cert (lo := (0 : ℝ)) (hi := (1/100000 : ℝ)) (BL := (0 : ℝ))
      (BH := (501/500 : ℝ)) table3_cert0 (x := x)
    exact h hx0 hxm
  · have h := table3_sigma (show 1/100000 ≤ x by linarith) hx1
    exact ⟨le_trans (by norm_num1) h.1, h.2⟩

end Hagi.Optimization.Table3Cert
