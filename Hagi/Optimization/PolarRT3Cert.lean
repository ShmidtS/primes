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



/-! ### Gain/length-границы рантайм-набора (Jawanpuria–Garai–Mishra 2026, Peng–Wang–Yu 2026)

Спектральный шаг Muon характеризуется «gain» `g(σ) = |p5(σ)|` (усиление вдоль
сингулярного направления) и «length» `g(σ)·σ`. Jawanpuria et al. (arXiv 2610.27747):
при **ограниченном gain** спектральный оптимизатор сходится как preconditioned GD
(шаг по наибольшей кривизне). Peng–Wang–Yu (arXiv 2609.39595): сходимость практического
Muon с конечным NS не требует положительной нижней границы на выходные σ.
Для рантайм-набора: `gain ≤ 5109/5000` на `[1e-5, 1]` — bounded gain; length ≤ gain. -/

/-- **Bounded gain**: `|p5(σ)| ≤ 5109/5000` на `[1e-5, 1]`. -/
theorem rt3_gain_bound {x : ℝ} (hx1 : (1/100000 : ℝ) ≤ x) (hx2 : x ≤ 1) :
    |p5Chain rt3Steps x| ≤ (5109/5000 : ℝ) := by
  rw [abs_of_nonneg]
  exact (rt3_sigma hx1 hx2).2
  have := (rt3_sigma hx1 hx2).1
  linarith [(show (0 : ℝ) ≤ 261/1250000 by norm_num)]

/-- **Length bound**: `|p5(σ)|·σ ≤ 5109/5000` на `[1e-5, 1]` (т.к. `σ ≤ 1`). -/
theorem rt3_length_bound {x : ℝ} (hx1 : (1/100000 : ℝ) ≤ x) (hx2 : x ≤ 1) :
    |p5Chain rt3Steps x| * x ≤ (5109/5000 : ℝ) := by
  have hg := rt3_gain_bound hx1 hx2
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx1
  calc |p5Chain rt3Steps x| * x ≤ (5109/5000 : ℝ) * x := mul_le_mul_of_nonneg_right hg hx0
    _ ≤ (5109/5000 : ℝ) * 1 := mul_le_mul_of_nonneg_left hx2 (by norm_num)
    _ = (5109/5000 : ℝ) := mul_one _



/-! ### Gain-границы для нормализации `‖G‖_F + ε` (Jawanpuria–Garai–Mishra, Table 1)

NS-обновление с входом `σ/(‖G‖_F + ε)`: `g_i = p(σ_i/(‖G‖_F+ε))`, gain `g_i/σ_i`.
При `ε > 0`: gain `≤ C_p/ε`, `C_p = max_{0<u≤1} p(u)/u` — bounded gain ⇒ линейная
сходимость (Theorem 1). При `ε = 0`: gain неограничен, length `≥ c_p` не исчезает —
**несходимость** при постоянном шаге (Lemma 4). Рантайм `muon_orth` делит на `‖G‖_F`
без ε — это режим `ε = 0`. Ниже — формальные константы для рантайм-набора. -/

/-- `c_p` рантайм-набора: `261/1250000 ≤ p(u)/u` на `[1e-5, 1]`. -/
theorem rt3_cp {u : ℝ} (hu0 : (1/100000 : ℝ) ≤ u) (hu1 : u ≤ 1) :
    (261/1250000 : ℝ) ≤ p5Chain rt3Steps u / u := by
  have h := (rt3_sigma hu0 hu1).1
  rw [le_div_iff₀ (lt_of_lt_of_le (by norm_num) hu0)]
  calc (261/1250000 : ℝ) * u ≤ (261/1250000 : ℝ) * 1 := mul_le_mul_of_nonneg_left hu1 (by norm_num)
    _ = 261/1250000 := mul_one _
    _ ≤ p5Chain rt3Steps u := h

/-- **Gain при `ε = 0` ограничен снизу** на сертифицированном диапазоне: для NS без
смещения `g_i/σ_i = p(σ_i/‖G‖_F)/σ_i`; при `‖G‖_F = 1` это `p(σ)/σ ≥ c_p` — length
`g_i ≥ c_p·σ` не исчезает относительно `σ`, т.е. update не является vanishing-length
в смысле Jawanpuria et al. (Table 1, regime «NS, ε=0»). Формально: Lemma 4 их статьи —
наша нижняя граница gain есть необходимое условие режима (iii). -/
theorem rt3_gain_zero_eps_lower {u : ℝ} (hu0 : (1/100000 : ℝ) ≤ u) (hu1 : u ≤ 1) :
    (261/1250000 : ℝ) ≤ p5Chain rt3Steps u / u := rt3_cp hu0 hu1

end Hagi.Optimization.PolarRT3Cert
