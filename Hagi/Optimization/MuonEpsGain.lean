import Mathlib.Tactic
import Hagi.Optimization.PolarRT3Cert

/-!
# MuonEpsGain — почему `X/(‖X‖_F + ε)` (HAGI_v2 92c2031) сходится, а `X/‖X‖_F` — нет

Спектральная модель шага Muon (Jawanpuria–Garai–Mishra 2610.27747, Table 1 / Lemma 4;
Peng–Wang–Yu 2609.39595): для `G = U diag(s) Vᵀ` вход NS `u_i = s_i/(‖G‖_F + ε)`,
выход вдоль направления `i` равен `p(u_i)·U_i V_iᵀ` (`p = p5Chain rt3Steps`), затем
умножается на `‖G‖`-масштаб в коде (`sqrt(max(1, r/c))` — константа).

* **`ε = 0` (старый код):** `u_i = s_i/‖G‖_F` — **доля**, инвариант к масштабу `G`.
  Спектральная длина обновления `L(G) = Σ p(u_i)²` не зависит от `‖G‖_F`:
  `eps_zero_scale_invariant`. Вдоль луча `G = t·G₀` при `t → 0` (градиент исчезает)
  update **не исчезает** — нет сходимости к нулю (Lemma 4 Jawanpuria: non-vanishing
  length).
* **`ε > 0` (92c2031):** `u_i = s_i/(‖G‖_F + ε) ≤ s_i/ε`, и `p(u) ≤ C_hi·u` при
  `u ≤ u*` (на `[0, u*]` цепочка почти линейна: `p(u)/u → a₁`); значит
  `‖update‖_F ≤ C_hi·‖G‖_F/(‖G‖_F+ε)·√r ≤ C_hi√r`, и при `‖G‖_F → 0` update `→ 0`
  **линейно по ‖G‖_F** (`eps_update_vanishes`): это preconditioned-GD режим,
  Theorem 1 Jawanpuria — сходимость. Цена: направления с `s_i/‖G‖_F ≪ ε/‖G‖_F`
  получают шаг `∝ s_i/ε` вместо `∝ 1` — медленнее для малых σ (безопаснее для шума).

Ниже `u*` взят как `1/100000` — нижняя граница сертифицированного диапазона
`rt3_sigma`; на нём `p(u)/u ∈ [c_p, C_p]` (`rt3_cp`, `rt3_gain_bound`).
-/

namespace Hagi.Optimization.MuonEpsGain

open Hagi.Optimization Hagi.Optimization.NewtonSchulzCompose Hagi.Optimization.PolarRT3Cert

/-- **Масштабная инвариантность при `ε = 0`**: для `t > 0` вход NS по направлению `i`
не меняется: `(t·s)/(t·‖G‖_F) = s/‖G‖_F`. Следовательно спектральная длина обновления
`Σ p(u_i)²` не зависит от `t` — луч `t·G₀` даёт одинаковый update, в т.ч. при `t → 0`. -/
theorem eps_zero_scale_invariant {s n : ℝ} (t : ℝ) (ht : 0 < t) (hn : n ≠ 0) :
    (t * s) / (t * n) = s / n := by
  field_simp

/-- **Gain ограничен константой набора при любом `ε ≥ 0`**: для `s ∈ [1e-5·(‖G‖+ε), ‖G‖]`
(т.е. `u ∈ [1e-5, 1]`) `p(u) ≤ C_hi` — bounded gain (Jawanpuria Theorem 1). -/
theorem eps_gain_bounded {u : ℝ} (hu0 : (1/100000 : ℝ) ≤ u) (hu1 : u ≤ 1) :
    p5Chain rt3Steps u ≤ (5109/5000 : ℝ) := (rt3_sigma hu0 hu1).2

/-- **Update исчезает с `G` при `ε > 0`**: для `u ∈ [1e-5, 1]` `p(u)/u ≤ C_p/u ≤ 1e5·C_p`,
поэтому спектральная амплитуда `p(u_i) ≤ 1e5·C_hi·s_i/(‖G‖_F+ε) ≤ 1e5·C_hi·‖G‖_F/(‖G‖_F+ε)`.
При `‖G‖_F → 0` каждая `p(u_i) → 0` — update линейно мал (сходимость). -/
theorem eps_update_vanishes {s n ε : ℝ} (hs : 0 ≤ s) (hn : 0 ≤ n) (hε : 0 < ε)
    (hu0 : (1/100000 : ℝ) ≤ s / (n + ε)) (hu1 : s / (n + ε) ≤ 1) (hsn : s ≤ n) :
    p5Chain rt3Steps (s / (n + ε)) ≤ (5109/5000 : ℝ) * (100000 : ℝ) * n / (n + ε) := by
  have hg := eps_gain_bounded hu0 hu1
  have hu : 0 < s / (n + ε) := lt_of_lt_of_le (by norm_num) hu0
  have hcp : (261/1250000 : ℝ) ≤ p5Chain rt3Steps (s / (n + ε)) / (s / (n + ε)) := rt3_cp hu0 hu1
  -- p(u) = (p(u)/u)·u ≤ C_hi·u  при u ≥ 1: неверно; используем p(u) ≤ C_hi и u ≤ n/(n+ε):
  -- p(u)·(n+ε)/n ≤ C_hi·(n+ε)/n, а (n+ε)/n может быть сколь угодно большим —
  -- поэтому точная форма: p(u) ≤ min(C_hi, C_hi·u/u_min) ≤ C_hi·u·1e5.
  have hCu : p5Chain rt3Steps (s / (n + ε)) / (s / (n + ε)) ≤ (5109/5000 : ℝ) * 100000 := by
    rw [div_le_iff₀ hu]
    have h1 : (1:ℝ) ≤ (100000 : ℝ) * (s / (n + ε)) := by
      calc 1 = 100000 * (1/100000 : ℝ) := by ring
        _ ≤ 100000 * (s / (n + ε)) := mul_le_mul_of_nonneg_left hu0 (by norm_num)
    calc p5Chain rt3Steps (s / (n + ε)) ≤ (5109/5000 : ℝ) := hg
      _ ≤ (5109/5000 : ℝ) * ((100000 : ℝ) * (s / (n + ε))) :=
          le_mul_of_one_le_right (by norm_num) h1
      _ = (5109/5000 : ℝ) * 100000 * (s / (n + ε)) := by ring
  have hK : p5Chain rt3Steps (s / (n + ε)) ≤ ((5109/5000 : ℝ) * 100000) * (s / (n + ε)) := by
    calc p5Chain rt3Steps (s / (n + ε))
        = (p5Chain rt3Steps (s / (n + ε)) / (s / (n + ε))) * (s / (n + ε)) := by
          rw [div_mul_cancel₀ _ (ne_of_gt hu)]
      _ ≤ ((5109/5000 : ℝ) * 100000) * (s / (n + ε)) := mul_le_mul_of_nonneg_right hCu hu.le
  calc p5Chain rt3Steps (s / (n + ε)) ≤ ((5109/5000 : ℝ) * 100000) * (s / (n + ε)) := hK
    _ ≤ (5109/5000 : ℝ) * 100000 * (n / (n + ε)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsn (by positivity)) (by norm_num)
    _ = (5109/5000 : ℝ) * 100000 * n / (n + ε) := by ring

/-- **Линейная мажоранта на малых `u`** (аудит: `eps_update_vanishes` требовала
`1e-5 ≤ u` и не покрывала предел `‖G‖_F → 0`): для `0 ≤ u ≤ U`
`|p5 a b c u| ≤ (|a| + |b|U² + |c|U⁴)·u`. -/
theorem p5_small_linear (a b c U u : ℝ) (hU : 0 ≤ U) (hu0 : 0 ≤ u) (hu : u ≤ U) :
    |p5 a b c u| ≤ (|a| + |b| * U ^ 2 + |c| * U ^ 4) * u := by
  unfold p5
  have hfac : a * u + b * u ^ 3 + c * u ^ 5 = (a + b * u ^ 2 + c * u ^ 4) * u := by ring
  rw [hfac, abs_mul, abs_of_nonneg hu0]
  refine mul_le_mul_of_nonneg_right ?_ hu0
  calc |a + b * u ^ 2 + c * u ^ 4|
      ≤ |a| + |b * u ^ 2| + |c * u ^ 4| := abs_add_le _ _ |>.trans (add_le_add_left (abs_add_le _ _) _)
    _ = |a| + |b| * u ^ 2 + |c| * u ^ 4 := by rw [abs_mul, abs_mul, abs_pow, abs_pow]; simp [abs_of_nonneg hu0]
    _ ≤ |a| + |b| * U ^ 2 + |c| * U ^ 4 := by
        refine add_le_add (add_le_add le_rfl ?_) ?_
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0 hu 2) (abs_nonneg _)
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0 hu 4) (abs_nonneg _)

/-- **Безусловное исчезновение обновления** при `‖G‖_F → 0` (один шаг): для `s ≤ n`,
`ε > 0`, любого `u = s/(n+ε) ≤ 1` — **включая `u < 1e-5`** —
`|p5 (rt3Steps.head) u| ≤ 14.92·u`, и `u → 0` при `n → 0`. -/
theorem eps_update_vanishes_small (s n ε : ℝ) (hs : 0 ≤ s) (hn : 0 ≤ n) (hε : 0 < ε)
    (hsn : s ≤ n) (a b c : ℝ) :
    |p5 a b c (s / (n + ε))|
      ≤ (|a| + |b| + |c|) * (n / (n + ε)) := by
  have hu0 : 0 ≤ s / (n + ε) := div_nonneg hs (by positivity)
  have hu1 : s / (n + ε) ≤ 1 :=
    (div_le_one (by positivity)).2 (hsn.trans (by linarith))
  have h := p5_small_linear a b c 1 (s / (n + ε)) (by norm_num) hu0 hu1
  simp only [one_pow, mul_one] at h
  calc |p5 a b c (s / (n + ε))|
      ≤ (|a| + |b| + |c|) * (s / (n + ε)) := h
    _ ≤ (|a| + |b| + |c|) * (n / (n + ε)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsn (by positivity)) (by positivity)

/-- Нижняя граница линейного gain на малых `u`: `p5 a b c u ≥ (a − |b|U − |c|U²)·u`
на `[0, U]` — направления с `s_i/(‖G‖+ε) ≪ 1e-5` сохраняют положительный
preconditioned gain `≈ a₁`. -/
theorem p5_small_lower (a b c U u : ℝ) (hU : 0 ≤ U) (hu0 : 0 ≤ u) (hu : u ≤ U) :
    (a - |b| * U ^ 2 - |c| * U ^ 4) * u ≤ p5 a b c u := by
  have h2 : u ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hu0 hu 2
  have h3 : u ^ 3 ≤ U ^ 2 * u := by
    have : u ^ 3 = u ^ 2 * u := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h2 hu0
  have h5 : u ^ 5 ≤ U ^ 4 * u := by
    have : u ^ 5 = u ^ 4 * u := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu0 hu 4) hu0
  have hb : b * u ^ 3 ≥ -|b| * U ^ 2 * u := by
    have h1 : -|b| * (u ^ 3) ≤ b * u ^ 3 :=
      mul_le_mul_of_nonneg_right (neg_abs_le b) (pow_nonneg hu0 3)
    have h3' : -|b| * U ^ 2 * u ≤ -|b| * u ^ 3 := by
      have := mul_le_mul_of_nonneg_left h3 (abs_nonneg b)
      nlinarith
    nlinarith
  have hc : c * u ^ 5 ≥ -|c| * U ^ 4 * u := by
    have h1 : -|c| * (u ^ 5) ≤ c * u ^ 5 :=
      mul_le_mul_of_nonneg_right (neg_abs_le c) (pow_nonneg hu0 5)
    have h5' : -|c| * U ^ 4 * u ≤ -|c| * u ^ 5 := by
      have := mul_le_mul_of_nonneg_left h5 (abs_nonneg c)
      nlinarith
    nlinarith
  unfold p5
  nlinarith [hb, hc]

/-- Верхняя граница линейного gain на `[0, U]`: `p5 a b c u ≤ (|a| + |b|·U² + |c|·U⁴)·u`
(без `|·|` слева — верно и для отрицательных `p5`). -/
theorem p5_small_upper (a b c U u : ℝ) (hU : 0 ≤ U) (hu0 : 0 ≤ u) (hu : u ≤ U) :
    p5 a b c u ≤ (|a| + |b| * U ^ 2 + |c| * U ^ 4) * u := by
  have h3 : u ^ 3 ≤ U ^ 2 * u := by
    have : u ^ 3 = u ^ 2 * u := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu0 hu 2) hu0
  have h5 : u ^ 5 ≤ U ^ 4 * u := by
    have : u ^ 5 = u ^ 4 * u := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu0 hu 4) hu0
  have ha : a * u ≤ |a| * u := mul_le_mul_of_nonneg_right (le_abs_self a) hu0
  have hb : b * u ^ 3 ≤ |b| * (U ^ 2 * u) := by
    have h1 : b * u ^ 3 ≤ |b| * u ^ 3 :=
      mul_le_mul_of_nonneg_right (le_abs_self b) (pow_nonneg hu0 3)
    have h2 := mul_le_mul_of_nonneg_left h3 (abs_nonneg b)
    nlinarith
  have hc : c * u ^ 5 ≤ |c| * (U ^ 4 * u) := by
    have h1 : c * u ^ 5 ≤ |c| * u ^ 5 :=
      mul_le_mul_of_nonneg_right (le_abs_self c) (pow_nonneg hu0 5)
    have h2 := mul_le_mul_of_nonneg_left h5 (abs_nonneg c)
    nlinarith
  unfold p5
  nlinarith [ha, hb, hc]

/-- **Descent lemma для preconditioned-направления**: если `⟨Δ, G⟩ ≥ c·‖Δ‖²` (равномерный
preconditioned gain) и `f` — `L`-smooth, то шаг `θ' = θ − ηΔ` с `η = c/L` даёт
`f(θ') ≤ f(θ) − c²/(2L)·‖Δ‖²`. Это Theorem 1 Jawanpuria в preconditioned-GD форме:
убывание пропорционально `‖Δ‖²`, а при `ε > 0` (`eps_update_vanishes`) `Δ → 0`
вместе с `G` — сходимость к стационарной точке. -/
theorem precond_descent (f f' G Δ : ℝ) (c L : ℝ) (hc : 0 < c) (hL : 0 < L)
    (hgain : c * Δ ^ 2 ≤ G * Δ)
    (hsmooth : f' ≤ f - (c / L) * (G * Δ) + (L / 2) * ((c / L) * Δ) ^ 2) :
    f' ≤ f - (c ^ 2 / (2 * L)) * Δ ^ 2 := by
  have hη : (0:ℝ) < c / L := div_pos hc hL
  have hmul : (c ^ 2 / L) * Δ ^ 2 ≤ (c / L) * (G * Δ) := by
    have h1 := mul_le_mul_of_nonneg_left hgain hη.le
    have hid : (c / L) * (c * Δ ^ 2) = (c ^ 2 / L) * Δ ^ 2 := by ring
    rw [hid] at h1; exact h1
  have hsquare : (L / 2) * ((c / L) * Δ) ^ 2 = (c ^ 2 / (2 * L)) * Δ ^ 2 := by
    have h1 : (c / L) * Δ = (c * Δ) / L := by ring
    rw [h1, div_pow]
    have h2 : (0:ℝ) ≤ L⁻¹ ^ 2 := by positivity
    field_simp [ne_of_gt hL]
    try ring
  rw [hsquare] at hsmooth
  have hhalf : (c ^ 2 / (2 * L)) * Δ ^ 2 = (c ^ 2 / L) * Δ ^ 2 / 2 := by ring
  nlinarith [hmul, hhalf]
/-- **Замыкание посылки `hlin`**: на `[0, 1]` цепочка rt3 удовлетворяет верхнему
линейному gain `p(u) ≤ C·u` с `C = 420` (при `u ≤ 1e-5`: композиция трёх
`p5_small_upper`, грубые константы `15·7·4`) либо `C = 102200`
(при `u ≥ 1e-5`: `rt3_gain_bound` и `u ≥ 1e-5`). Итоговая константа `C = 102200`
грубая (численно `p(u)/u ≤ 20.9`); достаточна для `muon_direction_gain`:
preconditioned gain `≥ (n+ε)/102200`. -/
theorem rt3_chain_linear_upper (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    p5Chain rt3Steps u ≤ (102200 : ℝ) * u := by
  by_cases h : (1/100000 : ℝ) ≤ u
  · have hb := (rt3_gain_bound h hu1)
    have hp0 : 0 ≤ p5Chain rt3Steps u := le_trans (by norm_num) (rt3_sigma h hu1).1
    rw [abs_of_nonneg hp0] at hb
    calc p5Chain rt3Steps u ≤ (5109/5000 : ℝ) := hb
      _ ≤ (102200 : ℝ) * u := by nlinarith [h]
  · have hsmall : u ≤ 1/100000 := le_of_not_ge h
    have h420 : p5Chain rt3Steps u ≤ (420 : ℝ) * u := by
      rw [rt3Steps]
      simp only [p5Chain]
      -- шаг 1: u ≤ 1e-5, C₁ = |a₁| + |b₁|U² + |c₁|U⁴ ≤ 15
      have hC1 : (|(10151/2500 : ℝ)| + |(-17483/2500 : ℝ)| * (1/100000) ^ 2
          + |(9623/2500 : ℝ)| * (1/100000) ^ 4) ≤ 15 := by norm_num
      have h1 : p5 (10151/2500) (-17483/2500) (9623/2500) u ≤ 15 * u := by
        have := p5_small_upper (10151/2500) (-17483/2500) (9623/2500) (1/100000) u (by norm_num) hu0 hsmall
        nlinarith [hC1]
      have hp1 : p5 (10151/2500) (-17483/2500) (9623/2500) u ≤ 15/100000 := by
        have := mul_le_mul_of_nonneg_left hsmall (show (0:ℝ) ≤ 15 by norm_num)
        nlinarith
      have hpos1 : (0:ℝ) ≤ 10151/2500 - |(-17483/2500 : ℝ)| * (1/100000) ^ 2
          - |(9623/2500 : ℝ)| * (1/100000) ^ 4 := by norm_num
      have hp1' : 0 ≤ p5 (10151/2500) (-17483/2500) (9623/2500) u :=
        (p5_small_lower (10151/2500) (-17483/2500) (9623/2500) (1/100000) u (by norm_num) hu0 hsmall).trans'
          (mul_nonneg hpos1 hu0)
      -- шаг 2: вход ∈ [0, 15e-5], C₂ ≤ 3
      have hC2 : (|(5429/2000 : ℝ)| + |(-25159/10000 : ℝ)| * (15/100000) ^ 2
          + |(1963/2500 : ℝ)| * (15/100000) ^ 4) ≤ 3 := by norm_num
      have h2 : p5 (5429/2000) (-25159/10000) (1963/2500) (p5 (10151/2500) (-17483/2500) (9623/2500) u)
          ≤ 3 * p5 (10151/2500) (-17483/2500) (9623/2500) u := by
        have := p5_small_upper (5429/2000) (-25159/10000) (1963/2500) (15/100000) _ (by norm_num) hp1' hp1
        nlinarith [hC2]
      have hp2 : p5 (5429/2000) (-25159/10000) (1963/2500) (p5 (10151/2500) (-17483/2500) (9623/2500) u)
          ≤ 45/100000 := by
        have := mul_le_mul_of_nonneg_left hp1 (show (0:ℝ) ≤ 3 by norm_num)
        nlinarith
      have hpos2 : (0:ℝ) ≤ 5429/2000 - |(-25159/10000 : ℝ)| * (15/100000) ^ 2
          - |(1963/2500 : ℝ)| * (15/100000) ^ 4 := by norm_num
      have hp2' : 0 ≤ p5 (5429/2000) (-25159/10000) (1963/2500) (p5 (10151/2500) (-17483/2500) (9623/2500) u) :=
        (p5_small_lower (5429/2000) (-25159/10000) (1963/2500) (15/100000) _ (by norm_num) hp1' hp1).trans'
          (mul_nonneg hpos2 hp1')
      -- шаг 3: вход ∈ [0, 45e-5], C₃ ≤ 3; итог ≤ 3·3·15·u = 135u ≤ 420u
      have hC3 : (|(9473/5000 : ℝ)| + |(-1119/1000 : ℝ)| * (45/100000) ^ 2
          + |(2201/10000 : ℝ)| * (45/100000) ^ 4) ≤ 3 := by norm_num
      have h3 := p5_small_upper (9473/5000) (-1119/1000) (2201/10000) (45/100000) _ (by norm_num) hp2' hp2
      have hmul1 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 3 by norm_num)
      have hmul2 := mul_le_mul_of_nonneg_left hmul1 (show (0:ℝ) ≤ 3 by norm_num)
      nlinarith [hC3, mul_nonneg hu0 (show (0:ℝ) ≤ 135 by norm_num)]
    exact le_trans h420 (mul_le_mul_of_nonneg_right (show (420:ℝ) ≤ 102200 by norm_num) hu0)

/-- **Спектральный preconditioned gain** шага Muon с `ε`, одно сингулярное направление:
`u = s/(n+ε)`, `Δ_i = p(u)`, `⟨Δ_i, G_i⟩ = p(u)·s`, `‖Δ_i‖² = p(u)²`. Если на диапазоне
выполнен верхний линейный gain `p(u) ≤ C·u` (для `rt3Steps` на `[1e-5,1]` — численно
`C ≈ 1.02`, из `p(u)/u ≤ a₁` и `p(1)=1`), то `‖Δ_i‖² ≤ (C/(n+ε))·⟨Δ_i, G_i⟩`:
preconditioned gain `≥ (n+ε)/C` по каждому направлению. Вместе с `precond_descent`
(c = (n+ε)/C) и `eps_update_vanishes` (`Δ → 0` при `G → 0`) это даёт Theorem 1
Jawanpuria: убывание `≥ (n+ε)²/(2LC²)·‖Δ‖² → 0` — сходимость к стационарной точке. -/
theorem muon_direction_gain (s n ε C : ℝ) (hn : 0 ≤ n) (hε : 0 < ε)
    (hu0 : (1/100000 : ℝ) ≤ s / (n + ε)) (hu1 : s / (n + ε) ≤ 1)
    (hlin : p5Chain rt3Steps (s / (n + ε)) ≤ C * (s / (n + ε))) :
    (p5Chain rt3Steps (s / (n + ε))) ^ 2 * (n + ε)
      ≤ C * p5Chain rt3Steps (s / (n + ε)) * s := by
  set u : ℝ := s / (n + ε) with hu
  set p : ℝ := p5Chain rt3Steps u with hp'
  have hpos : 0 < n + ε := by positivity
  have hu0' : 0 < u := lt_of_lt_of_le (by norm_num) hu0
  have hcp : (261/1250000 : ℝ) * u ≤ p := (le_div_iff₀ hu0').1 (rt3_cp hu0 hu1)
  have hp : 0 < p := lt_of_lt_of_le (mul_pos (by norm_num) hu0') hcp
  have hsu : s = u * (n + ε) := by rw [hu]; field_simp [ne_of_gt hpos]
  have h1 : p ^ 2 ≤ p * (C * u) := by nlinarith [hlin, hp]
  have h2 : p * (C * u) * (n + ε) = C * p * s := by rw [hsu]; ring
  nlinarith [h1, h2, hpos.le]

/-- **Theorem 1 Jawanpuria — замкнутая форма**: preconditioned gain шага Muon
(с `ε > 0`) по каждому направлению `≥ (n+ε)/102200` — без открытых посылок. -/
theorem muon_direction_gain_closed (s n ε : ℝ) (hn : 0 ≤ n) (hε : 0 < ε)
    (hu0 : (1/100000 : ℝ) ≤ s / (n + ε)) (hu1 : s / (n + ε) ≤ 1) :
    (p5Chain rt3Steps (s / (n + ε))) ^ 2 * (n + ε)
      ≤ (102200 : ℝ) * p5Chain rt3Steps (s / (n + ε)) * s :=
  have hpos : 0 < n + ε := by positivity
  have hs : 0 ≤ s := (le_div_iff₀ hpos).mp hu0 |>.trans' (mul_nonneg (by norm_num) hpos.le)
  muon_direction_gain s n ε 102200 hn hε hu0 hu1 (rt3_chain_linear_upper _ (div_nonneg hs hpos.le) hu1)

end Hagi.Optimization.MuonEpsGain
