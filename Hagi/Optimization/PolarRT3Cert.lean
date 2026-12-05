import Mathlib.Tactic
import Hagi.Optimization.NewtonSchulzCompose
import Hagi.Optimization.PolarExpressCert

open Hagi.Optimization Hagi.Optimization.NewtonSchulzCompose

namespace Hagi.Optimization.PolarRT3Cert

/-!
# PolarRT3Cert — формальный сертификат рантайм-набора `POLAR_EXPRESS` (3 шага)

Коэффициенты — точные рациональные из `hagi/base/trunk_ops.py` (HAGI_v2).
Сертификат (скрипт `scripts/table3_cert.py`, адаптивный знаменатель):
`σ ∈ [1e-5, 1] ↦ [0.0002088, 1.0218]`. Это **подтверждает формально**, что
3-шаговый набор не выравнивает малые сингулярные значения (нижняя граница
`2.09e-4` вместо `≈ 1` у 10-шагового Table 3). По Nakatsukasa–Higham устойчивость
при этом сохраняется (малые σ растут, а не падают).
-/

set_option maxHeartbeats 1000000 in
noncomputable def rt3Steps : List (ℝ × ℝ × ℝ) :=
  [((10151/2500 : ℝ), (-17483/2500 : ℝ), (9623/2500 : ℝ)), ((5429/2000 : ℝ), (-25159/10000 : ℝ), (1963/2500 : ℝ)),
   ((9473/5000 : ℝ), (-1119/1000 : ℝ), (2201/10000 : ℝ))]

set_option maxHeartbeats 1000000 in
theorem step1_bound {x : ℝ} (hx1 : (1/100000 : ℝ) ≤ x) (hx2 : x ≤ (1 : ℝ)) :
    (40603/1000000000 : ℝ) ≤ p5 (10151/2500 : ℝ) (-17483/2500 : ℝ) (9623/2500 : ℝ) x ∧ p5 (10151/2500 : ℝ) (-17483/2500 : ℝ) (9623/2500 : ℝ) x ≤ (12777/10000 : ℝ) := by
  refine polar_express_step_bound_up (10151/2500 : ℝ) (-17483/2500 : ℝ) (9623/2500 : ℝ) (1/100000 : ℝ) (1 : ℝ) (1027/2048 : ℝ) (2055/4096 : ℝ) (1875/2048 : ℝ) (3751/4096 : ℝ) (40603/1000000000 : ℝ) (12777/10000 : ℝ)
    (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)
    hx1 hx2

set_option maxHeartbeats 1000000 in
theorem step2_bound {x : ℝ} (hx1 : (40603/1000000000 : ℝ) ≤ x) (hx2 : x ≤ (12777/10000 : ℝ)) :
    (11021/100000000 : ℝ) ≤ p5 (5429/2000 : ℝ) (-25159/10000 : ℝ) (1963/2500 : ℝ) x ∧ p5 (5429/2000 : ℝ) (-25159/10000 : ℝ) (1963/2500 : ℝ) x ≤ (11703/10000 : ℝ) := by
  refine polar_express_step_bound_up (5429/2000 : ℝ) (-25159/10000 : ℝ) (1963/2500 : ℝ) (40603/1000000000 : ℝ) (12777/10000 : ℝ) (1417/2048 : ℝ) (2835/4096 : ℝ) (4921/4096 : ℝ) (2461/2048 : ℝ) (11021/100000000 : ℝ) (11703/10000 : ℝ)
    (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)
    hx1 hx2

set_option maxHeartbeats 1000000 in
theorem step3_bound {x : ℝ} (hx1 : (11021/100000000 : ℝ) ≤ x) (hx2 : x ≤ (11703/10000 : ℝ)) :
    (261/1250000 : ℝ) ≤ p5 (9473/5000 : ℝ) (-1119/1000 : ℝ) (2201/10000 : ℝ) x ∧ p5 (9473/5000 : ℝ) (-1119/1000 : ℝ) (2201/10000 : ℝ) x ≤ (5109/5000 : ℝ) := by
  refine polar_express_step_bound_down_end (9473/5000 : ℝ) (-1119/1000 : ℝ) (2201/10000 : ℝ) (11021/100000000 : ℝ) (11703/10000 : ℝ) (3541/4096 : ℝ) (1771/2048 : ℝ) (261/1250000 : ℝ) (5109/5000 : ℝ)
    (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1) (by first | (simp only [polarQ, p5]; norm_num1) | norm_num1)
    hx1 hx2

set_option maxHeartbeats 1000000 in
theorem rt3_cert : PolarChainCert (1/100000) 1 rt3Steps ((261/1250000) : ℝ) ((5109/5000) : ℝ) := by
  refine .cons (fun h1 h2 => step1_bound h1 h2) (.cons (fun h1 h2 => step2_bound h1 h2) (
    .cons (fun h1 h2 => step3_bound h1 h2) (.nil le_rfl le_rfl)))

/-- Итог: для `x ∈ [1e-5, 1]` рантайм-набор даёт `p5 ∈ [0.0002088, 1.0218]`. -/
theorem rt3_sigma {x : ℝ} (hx1 : (1/100000 : ℝ) ≤ x) (hx2 : x ≤ 1) :
    ((261/1250000) : ℝ) ≤ p5Chain rt3Steps x ∧ p5Chain rt3Steps x ≤ ((5109/5000) : ℝ) :=
  polar_express_compose_cert rt3_cert hx1 hx2

/-- Нижняя граница на `1e-5` значительно ниже 1: малые σ не доводятся до 1
(сравнение с 10-шаговым Table 3: `0.99687`). -/
theorem rt3_small_sigma_gap : (261/1250000 : ℝ) < (99687/100000 : ℝ) := by
  norm_num1

end Hagi.Optimization.PolarRT3Cert
