import Mathlib.Tactic
import Mathlib.Algebra.Field.GeomSum
import Hagi.Optimization.PolarRT3Cert
import Hagi.External.MemT.GDN2Spectral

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
/-- **Точный верхний линейный gain при отрицательном кубическом члене**: если `b ≤ 0`,
`c ≥ 0` и `c·U² ≤ −b`, то на `[0, U]` нечлен `b·x³ + c·x⁵ ≤ 0`, поэтому
`p5 a b c x ≤ a·x` — константа `a` (не `|a|+|b|U²+|c|U⁴`). Для rt3-шагов
(`b < 0`, `c > 0`, `U ≤ sqrt(−b/c)`) это даёт точный каскад `a₁·a₂·a₃ = 20.9`. -/
theorem p5_small_upper_neg (a b c U x : ℝ) (hU : 0 ≤ U) (hx0 : 0 ≤ x) (hx : x ≤ U)
    (hb : b ≤ 0) (hc : 0 ≤ c) (hkey : c * U ^ 2 ≤ -b) : p5 a b c x ≤ a * x := by
  have h2 : x ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hx0 hx 2
  have hx4 : x ^ 4 ≤ U ^ 2 * x ^ 2 := by nlinarith [h2, mul_nonneg (pow_nonneg hx0 2) hx0]
  have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx0 3
  have hneg : b * x ^ 3 + c * x ^ 5 ≤ 0 := by
    have h1 : c * x ^ 5 ≤ (c * U ^ 2) * x ^ 3 := by nlinarith [hx4, mul_nonneg hc hx0]
    have h2' : (c * U ^ 2) * x ^ 3 ≤ (-b) * x ^ 3 := mul_le_mul_of_nonneg_right hkey hx3
    nlinarith [mul_nonneg (neg_nonneg.mpr hb) hx3]
  unfold p5
  nlinarith [hneg]

/-- **Замыкание посылки `hlin`** — точная константа: на `[0, 1]` `p(u) ≤ 21·u`.
При `u ≥ 1/10`: `rt3_gain_bound` даёт `p ≤ 5109/5000 ≤ 10.22·u`. При `u ≤ 1/10`: каждый
шаг rt3 имеет `b < 0`, `c > 0` и `c·U² ≤ −b` на своём диапазоне каскада, поэтому
`p5_small_upper_neg` даёт точный линейный gain `p_i(x) ≤ a_i·x`, и
`p(u) ≤ a₁·a₂·a₃·u = 20.88·u`. Численно `sup p(u)/u = 20.882` (при `u → 0`) — константа
21 совпадает с оптимумом (граница `1/10`: `p(0.1)/0.1 = 10.1 < 21`). -/
theorem rt3_chain_linear_upper (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    p5Chain rt3Steps u ≤ (21 : ℝ) * u := by
  by_cases h : (1/10 : ℝ) ≤ u
  · have hb := rt3_gain_bound (by linarith [h]) hu1
    have hp0 : 0 ≤ p5Chain rt3Steps u := le_trans (by norm_num) (rt3_sigma (by linarith [h]) hu1).1
    rw [abs_of_nonneg hp0] at hb
    calc p5Chain rt3Steps u ≤ (5109/5000 : ℝ) := hb
      _ ≤ (21 : ℝ) * u := by nlinarith [h]
  · have hsmall : u ≤ 1/10 := le_of_not_ge h
    rw [rt3Steps]
    simp only [p5Chain]
    -- шаг 1: u ≤ 1/10, b<0, c>0, c·U² ≤ −b ⇒ p₁ ≤ a₁·u
    have hC1 : (9623/2500 : ℝ) * (1/10) ^ 2 ≤ -(-17483/2500 : ℝ) := by norm_num
    have h1 : p5 (10151/2500) (-17483/2500) (9623/2500) u ≤ (10151/2500 : ℝ) * u :=
      p5_small_upper_neg (10151/2500) (-17483/2500) (9623/2500) (1/10) u (by norm_num) hu0 hsmall
        (by norm_num) (by norm_num) hC1
    have hp1 : p5 (10151/2500) (-17483/2500) (9623/2500) u ≤ 10151/25000 := by
      calc p5 (10151/2500) (-17483/2500) (9623/2500) u ≤ (10151/2500 : ℝ) * u := h1
        _ ≤ (10151/2500 : ℝ) * (1/10) := mul_le_mul_of_nonneg_left hsmall (by norm_num)
        _ = 10151/25000 := by ring
    have hp1' : 0 ≤ p5 (10151/2500) (-17483/2500) (9623/2500) u :=
      (p5_small_lower (10151/2500) (-17483/2500) (9623/2500) (1/10) u (by norm_num) hu0 hsmall).trans'
        (mul_nonneg (by norm_num [abs_of_neg, abs_of_pos]) hu0)
    -- шаг 2: вход ∈ [0, 0.406], c·U² ≤ −b ⇒ p₂ ≤ a₂·p₁
    have hC2 : (1963/2500 : ℝ) * (10151/25000) ^ 2 ≤ -(-25159/10000 : ℝ) := by norm_num
    have h2 : p5 (5429/2000) (-25159/10000) (1963/2500) (p5 (10151/2500) (-17483/2500) (9623/2500) u)
        ≤ (5429/2000 : ℝ) * p5 (10151/2500) (-17483/2500) (9623/2500) u :=
      p5_small_upper_neg (5429/2000) (-25159/10000) (1963/2500) (10151/25000) _ (by norm_num) hp1' hp1
        (by norm_num) (by norm_num) hC2
    have hp2 : p5 (5429/2000) (-25159/10000) (1963/2500) (p5 (10151/2500) (-17483/2500) (9623/2500) u)
        ≤ 55109779/50000000 := by
      calc p5 (5429/2000) (-25159/10000) (1963/2500) (p5 (10151/2500) (-17483/2500) (9623/2500) u)
          ≤ (5429/2000 : ℝ) * p5 (10151/2500) (-17483/2500) (9623/2500) u := h2
        _ ≤ (5429/2000 : ℝ) * (10151/25000) := mul_le_mul_of_nonneg_left hp1 (by norm_num)
        _ = 55109779/50000000 := by ring
    have hp2' : 0 ≤ p5 (5429/2000) (-25159/10000) (1963/2500) (p5 (10151/2500) (-17483/2500) (9623/2500) u) :=
      (p5_small_lower (5429/2000) (-25159/10000) (1963/2500) (10151/25000) _ (by norm_num) hp1' hp1).trans'
        (mul_nonneg (by norm_num [abs_of_neg, abs_of_pos]) hp1')
    -- шаг 3: вход ∈ [0, 1.0998], c·U² ≤ −b ⇒ p₃ ≤ a₃·p₂; итог a₁a₂a₃ = 20.88 ≤ 21
    have hC3 : (2201/10000 : ℝ) * (55109779/50000000) ^ 2 ≤ -(-1119/1000 : ℝ) := by norm_num
    have h3 : p5 (9473/5000) (-1119/1000) (2201/10000)
          (p5 (5429/2000) (-25159/10000) (1963/2500) (p5 (10151/2500) (-17483/2500) (9623/2500) u))
        ≤ (9473/5000 : ℝ) * p5 (5429/2000) (-25159/10000) (1963/2500) (p5 (10151/2500) (-17483/2500) (9623/2500) u) :=
      p5_small_upper_neg (9473/5000) (-1119/1000) (2201/10000) (55109779/50000000) _ (by norm_num) hp2' hp2
        (by norm_num) (by norm_num) hC3
    have hmul1 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 5429/2000 by norm_num)
    have hmul2 := mul_le_mul_of_nonneg_left hmul1 (show (0:ℝ) ≤ 9473/5000 by norm_num)
    nlinarith [hmul2, mul_nonneg hu0 (show (0:ℝ) ≤ 21 by norm_num)]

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
(с `ε > 0`) по каждому направлению `≥ (n+ε)/104` — без открытых посылок. -/
theorem muon_direction_gain_closed (s n ε : ℝ) (hn : 0 ≤ n) (hε : 0 < ε)
    (hu0 : (1/100000 : ℝ) ≤ s / (n + ε)) (hu1 : s / (n + ε) ≤ 1) :
    (p5Chain rt3Steps (s / (n + ε))) ^ 2 * (n + ε)
      ≤ (21 : ℝ) * p5Chain rt3Steps (s / (n + ε)) * s :=
  have hpos : 0 < n + ε := by positivity
  have hs : 0 ≤ s := (le_div_iff₀ hpos).mp hu0 |>.trans' (mul_nonneg (by norm_num) hpos.le)
  muon_direction_gain s n ε 21 hn hε hu0 hu1 (rt3_chain_linear_upper _ (div_nonneg hs hpos.le) hu1)

/-- **Общая форма спуска по направлению (шаг `η ≤ c/L`, не только `η = c/L`):**
если вдоль направления выполнена лемма о спуске `f(θ − ηΔ) ≤ f(θ) − η·G·Δ + (L/2)·(ηΔ)²`
и направление имеет усиление `c·Δ² ≤ G·Δ`, то при `0 ≤ η ≤ c/L` убывание не меньше
`η·Δ²·(c − η·L/2)` — это форма, в которой код клипает шаг Muon по секущей. -/
theorem precond_descent_general (f f' G Δ c L η : ℝ) (hL : 0 < L) (hη0 : 0 ≤ η)
    (hη : η ≤ c / L) (hc : 0 ≤ c)
    (hgain : c * Δ ^ 2 ≤ G * Δ)
    (hdm : f' ≤ f - η * (G * Δ) + (L / 2) * (η * Δ) ^ 2) :
    f' ≤ f - η * Δ ^ 2 * (c - η * L / 2) := by
  have h1 : η * (c * Δ ^ 2) ≤ η * (G * Δ) := mul_le_mul_of_nonneg_left hgain hη0
  have h2 : (L / 2) * (η * Δ) ^ 2 = η * Δ ^ 2 * (η * L / 2) := by ring
  have hbound : η ≤ c / L := hη
  have hLpos : 0 < L := hL
  have key : η * L ≤ c := (le_div_iff₀ hLpos).mp hη
  have hsq : 0 ≤ Δ ^ 2 := sq_nonneg Δ
  have hnonneg : 0 ≤ η * Δ ^ 2 * (η * L / 2) := by positivity
  rw [h2] at hdm
  have h1' : η * Δ ^ 2 * (c - η * L / 2) ≤ η * (G * Δ) - η * Δ ^ 2 * (η * L / 2) := by
    have := mul_le_mul_of_nonneg_left hgain hη0
    nlinarith [this, sq_nonneg Δ]
  linarith

/-- **Скорость убывания Muon с ε по одному направлению**: с `c = (n+ε)/21`
(`muon_direction_gain_closed`) и `L`-smooth `f` шаг `θ ← θ − (c/L)·Δ_i` даёт
`f' ≤ f − (n+ε)²/(2L·441)·Δ_i²`. При `‖G‖ → 0` (`n → 0`) gain `→ ε/21`, а `Δ_i → 0`
линейно (`eps_update_vanishes`) — убывание `O(n²)`: preconditioned-GD сходится, но
со скоростью, определяемой `ε` (не градиентом) в малом — компромисс 92c2031. -/
theorem muon_direction_descent (f f' n ε L Δ : ℝ) (hn : 0 ≤ n) (hε : 0 < ε) (hL : 0 < L)
    (hsm : f' ≤ f - ((n + ε)/21 / L) * ((Δ * (n + ε) / 21) * Δ)
      + (L / 2) * (((n + ε)/21 / L) * Δ) ^ 2) :
    f' ≤ f - ((n + ε) ^ 2 / (2 * L * 441)) * Δ ^ 2 := by
  have hc : (0:ℝ) < (n + ε)/21 := by positivity
  have hgain : ((n + ε)/21) * Δ ^ 2 ≤ Δ * (n + ε) / 21 * Δ := by ring_nf; exact le_refl _
  have := precond_descent f f' (Δ * (n + ε) / 21) Δ ((n + ε)/21) L hc hL hgain hsm
  calc f' ≤ f - (((n + ε)/21) ^ 2 / (2 * L)) * Δ ^ 2 := this
    _ = f - ((n + ε) ^ 2 / (2 * L * 441)) * Δ ^ 2 := by
      have h441 : (21 : ℝ) ^ 2 = 441 := by norm_num
      rw [div_pow, h441]
      ring

/-- **Armijo-backtracking завершается**: критерий приёма `f(θ − ηΔ) ≤ f − η·c·Δ²`
(c ≤ preconditioned gain, `Δ² = ‖Δ‖²`). Если `f` `L`-smooth и `⟨Δ,G⟩ ≥ cΔ²`
(descent lemma: `f(θ − ηΔ) ≤ f − η⟨Δ,G⟩ + Lη²Δ²/2`), то при `η ≤ c/L` шаг
принимается. Значит после `k` отказов (`η_k = η₀/2^k ≤ c/L`) приём гарантирован:
`k ≥ log₂(η₀L/c)`. Дешёвая альтернатива оценке `L̂` (TO-CODE 80, п.3). -/
theorem armijo_accept_of_small_eta (f f' c L η Δ G : ℝ) (hc : 0 < c) (hL : 0 < L) (hη : 0 < η)
    (hgain : c * Δ ^ 2 ≤ G * Δ) (hηc : η ≤ c / L)
    (hsm : f' ≤ f - η * (G * Δ) + (L / 2) * (η * Δ) ^ 2) :
    f' ≤ f - (η * c / 2) * Δ ^ 2 := by
  have h1 : η * (G * Δ) ≥ η * (c * Δ ^ 2) := mul_le_mul_of_nonneg_left hgain hη.le
  have h2 : (L / 2) * (η * Δ) ^ 2 = (L * η ^ 2 / 2) * Δ ^ 2 := by ring
  have h3 : L * η ^ 2 / 2 * Δ ^ 2 ≤ η * c / 2 * Δ ^ 2 := by
    have hk : L * η ≤ c := by have h := (le_div_iff₀ hL).1 hηc; nlinarith
    have : L * η ^ 2 ≤ η * c := by nlinarith [mul_le_mul_of_nonneg_right hk hη.le]
    exact mul_le_mul_of_nonneg_right (by nlinarith [this]) (sq_nonneg Δ)
  rw [h2] at hsm
  have hX : η * c * Δ ^ 2 - η * c / 2 * Δ ^ 2 = η * c / 2 * Δ ^ 2 := by ring
  nlinarith [h1, h3]

/-- Число отказов Armijo до гарантированного приёма: `η₀/2^k ≤ c/L` при `k ≥ log₂(η₀L/c)`. -/
theorem armijo_rejections_bound (η₀ c L : ℝ) (hη : 0 < η₀) (hc : 0 < c) (hL : 0 < L)
    (k : ℕ) (hk : Real.log (η₀ * L / c) ≤ k * Real.log 2) : η₀ / 2 ^ k ≤ c / L := by
  have h2k : (0:ℝ) < 2 ^ k := by positivity
  have hlog : Real.log (η₀ * L / c) ≤ Real.log (2 ^ k) := by
    rw [Real.log_pow]
    exact hk
  have hle : η₀ * L / c ≤ 2 ^ k := by
    exact (Real.log_le_log_iff (div_pos (mul_pos hη hL) hc) (by positivity)).1 hlog
  have hmul : η₀ * L ≤ c * 2 ^ k := by have := (div_le_iff₀ hc).1 hle; nlinarith
  rw [le_div_iff₀ hL]
  calc η₀ / 2 ^ k * L = (η₀ * L) / 2 ^ k := by ring
    _ ≤ (c * 2 ^ k) / 2 ^ k := div_le_div_of_nonneg_right hmul h2k.le
    _ = c := by field_simp [ne_of_gt h2k]

/-- **Weight decay в направлении шага** (код: `delta = upd + wd·W`, `optimal_lm.py:351`):
объединённое направление `Δ = U + wW` имеет gain `⟨Δ,G⟩ = ⟨U,G⟩ + w⟨W,G⟩` и норму
`‖Δ‖² = ‖U‖² + 2w⟨U,W⟩ + w²‖W‖²`. Если `⟨W,G⟩ < 0` (веса направлены против градиента —
типичный случай у решения), decay-член **уменьшает** gain на `w·|⟨W,G⟩|`, при этом норма
растёт ⇒ эффективный preconditioned gain `⟨Δ,G⟩/‖Δ‖²` падает; Armijo по `Δ` с константой
`c = (n+ε)/21` может отклонять шаги, которые без decay были бы приняты. -/
theorem decay_gain_sub (U W G w : ℝ) : (U + w * W) * G = U * G + w * (W * G) := by ring

/-- Если `⟨W,G⟩ ≤ 0`, gain объединённого шага не превосходит gain muon-направления. -/
theorem decay_gain_le (U W G w : ℝ) (hw : 0 ≤ w) (hW : W * G ≤ 0) :
    (U + w * W) * G ≤ U * G := by
  rw [decay_gain_sub]
  have : w * (W * G) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw hW
  linarith

/-- Эффективный gain падает: при `⟨U,W⟩ ≥ 0` и `w > 0`, `W ≠ 0` норма `Δ` строго больше
`‖U‖²`, поэтому `⟨Δ,G⟩/Δ² ≤ ⟨U,G⟩/U²` при `⟨W,G⟩ ≤ 0`. -/
theorem decay_ratio_le (U W G w : ℝ) (hw : 0 < w) (hW : W * G ≤ 0) (hUW : 0 ≤ U * W)
    (hU : U ^ 2 ≠ 0) (hG : 0 < U * G) :
    (U + w * W) * G / (U + w * W) ^ 2 ≤ U * G / U ^ 2 := by
  have hU0 : U ≠ 0 := fun h => hU (by rw [h]; ring)
  have hU2 : 0 < U ^ 2 := sq_pos_of_ne_zero hU0
  have hnorm : U ^ 2 + 2 * w * (U * W) + w ^ 2 * W ^ 2 ≤ (U + w * W) ^ 2 := by ring_nf; exact le_refl _
  have hw2W : 0 ≤ w ^ 2 * W ^ 2 := mul_nonneg (sq_nonneg w) (sq_nonneg W)
  have hΔ : 0 < (U + w * W) ^ 2 := by nlinarith [sq_nonneg (U + w * W), hU2, mul_nonneg hw.le hUW, mul_nonneg (sq_nonneg w) (sq_nonneg W)]
  have hg := decay_gain_le U W G w hw.le hW
  rw [div_le_div_iff₀ hΔ hU2]
  calc (U + w * W) * G * U ^ 2 ≤ (U * G) * U ^ 2 := mul_le_mul_of_nonneg_right hg hU2.le
    _ ≤ U * G * ((U + w * W) ^ 2) := by
      have hUΔ : U ^ 2 ≤ (U + w * W) ^ 2 := by
        have := hnorm
        nlinarith [mul_nonneg hw.le hUW, mul_nonneg (sq_nonneg w) (sq_nonneg W)]
      exact mul_le_mul_of_nonneg_left hUΔ hG.le

/-- **Gain momentum-направления** (код `optimal_lm.py:338–343`): буфер сбрасывается при
антикогерентности `μ·⟨buf,g⟩ < −‖g‖²`, иначе `v = g + μ·buf`. Тогда
`⟨v,g⟩ =   ‖g‖² + μ⟨buf,g⟩ ≥ 0` — gain не отрицателен; при строгом неравенстве
`μ⟨buf,g⟩ > −‖g‖²` — положителен, но может быть сколь угодно мал (no uniform `c`):
Armijo-константа для `v` должна вычисляться фактически (`⟨v,g⟩/‖U(v)‖²`), не браться
равной `(‖g‖+ε)/21`. -/
theorem momentum_gain_nonneg (g buf μ : ℝ) (hμ : 0 ≤ μ)
    (hcoh : -(g ^ 2) ≤ μ * (buf * g)) : 0 ≤ (g + μ * buf) * g := by
  have : (g + μ * buf) * g = g ^ 2 + μ * (buf * g) := by ring
  rw [this]
  nlinarith [sq_nonneg g]

theorem momentum_gain_pos (g buf μ : ℝ) (hμ : 0 ≤ μ)
    (hcoh : -(g ^ 2) < μ * (buf * g)) : 0 < (g + μ * buf) * g := by
  have : (g + μ * buf) * g = g ^ 2 + μ * (buf * g) := by ring
  rw [this]
  nlinarith [sq_nonneg g]

/-- Пример: gain может быть сколь угодно мал при когерентном моменте (`buf = −g`, `μ → 1`). -/
theorem momentum_gain_arbitrarily_small (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ g buf μ, 0 ≤ μ ∧ -(g ^ 2) < μ * (buf * g) ∧ (g + μ * buf) * g < δ := by
  have hδ2 : 0 ≤ 1 - δ / 2 := by linarith
  refine ⟨1, -1, 1 - δ / 2, hδ2, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- **Порог κ для сброса момента** (TO-CODE 82, п.2): если буфер сбрасывается при
`μ·⟨buf,g⟩ < −(1−κ)·‖g‖²` (в коде `κ = 1`: порог `−‖g‖²`), то для несброшенного момента
`⟨v,g⟩ =   ‖g‖² + μ⟨buf,g⟩ ≥ κ·‖g‖²` — равномерная нижняя граница gain, и Armijo с
`c = κ·‖g‖²/‖U(v)‖²` корректен. `κ = 1` (код) даёт лишь `≥ 0`. -/
theorem momentum_gain_kappa (g buf μ κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hcoh : -(1 - κ) * g ^ 2 ≤ μ * (buf * g)) :
    κ * g ^ 2 ≤ (g + μ * buf) * g := by
  have : (g + μ * buf) * g = g ^ 2 + μ * (buf * g) := by ring
  rw [this]
  nlinarith [sq_nonneg g]

/-- `κ = 1/2` (рекомендация TO-CODE 82): gain `≥ ‖g‖²/2`. -/
theorem momentum_gain_half (g buf μ : ℝ)
    (hcoh : -(1 / 2 : ℝ) * g ^ 2 ≤ μ * (buf * g)) :
    (1 / 2 : ℝ) * g ^ 2 ≤ (g + μ * buf) * g :=
  momentum_gain_kappa g buf μ (1/2 : ℝ) (by norm_num) (by norm_num) (by nlinarith [hcoh])

section ProjOut
open scoped Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Проекция шага из защищённого подпространства** (optimal_lm.py:316–352 (_proj_out)):
градиент и шаг проецируются одним ортопроектором `P` (`P² = P`, `Pᵀ = P`). Тогда
`⟨P·U, P·g⟩ = ⟨P·U, g⟩` — gain не зависит от того, проецирован ли градиент;
`‖P·u‖² ≤ ‖u‖²`. Согласованность кода: `g = P g`, `delta = P delta` ⇒ Armijo по
`⟨delta, g⟩` корректен без поправок. -/
theorem vecMul_proj (P : Matrix n n ℝ) (v : n → ℝ) (hPsym : Matrix.transpose P = P) :
    v ᵥ* P = P *ᵥ v := by
  conv_lhs => rw [← hPsym]
  exact Matrix.vecMul_transpose P v

theorem proj_gain_consistent (P : Matrix n n ℝ) (U g : n → ℝ)
    (hP : P * P = P) (hPsym : Matrix.transpose P = P) :
    (P *ᵥ U) ⬝ᵥ (P *ᵥ g) = (P *ᵥ U) ⬝ᵥ g := by
  rw [Matrix.dotProduct_mulVec, vecMul_proj P (P *ᵥ U) hPsym, Matrix.mulVec_mulVec, hP]

/-- Проекция не увеличивает норму: `‖P u‖² ≤ ‖u‖²` (ортопроектор). -/
theorem proj_norm_le (P : Matrix n n ℝ) (u : n → ℝ) (hP : P * P = P) (hPsym : Matrix.transpose P = P) :
    (P *ᵥ u) ⬝ᵥ (P *ᵥ u) ≤ u ⬝ᵥ u := by
  have hPu : (P *ᵥ u) ⬝ᵥ (P *ᵥ u) = u ⬝ᵥ (P *ᵥ (P *ᵥ u)) := by
    rw [Matrix.dotProduct_mulVec, vecMul_proj P (P *ᵥ u) hPsym, dotProduct_comm]
  have hPP : P *ᵥ (P *ᵥ u) = P *ᵥ u := by
    have h := Matrix.mulVec_mulVec u P P
    rw [hP] at h
    exact h
  have hP' : (P *ᵥ u) ⬝ᵥ u = u ⬝ᵥ (P *ᵥ u) := dotProduct_comm _ _
  have h3 : ((1 - P) *ᵥ u) ⬝ᵥ ((1 - P) *ᵥ u) = (u ⬝ᵥ u) - (u ⬝ᵥ (P *ᵥ u)) := by
    have hsplit : ((1 - P) *ᵥ u) = u - (P *ᵥ u) := by
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec]
    have hEq : (P *ᵥ u) ⬝ᵥ (P *ᵥ u) = u ⬝ᵥ (P *ᵥ u) := by rw [hPu, hPP]
    rw [hsplit]
    simp only [sub_dotProduct, dotProduct_sub, hP', hEq]
    ring
  rw [hPu, hPP]
  have h2 : 0 ≤ (u ⬝ᵥ u) - (u ⬝ᵥ (P *ᵥ u)) := by
    rw [← h3]
    simpa using dotProduct_self_star_nonneg ((1 - P) *ᵥ u)
  linarith

end ProjOut

/-- **Секущая оценка гладкости — нижняя** (TO-CODE 83): если градиент `L`-Липшицев
(`‖g(θ₁) − g(θ₀)‖ ≤ L·‖θ₁ − θ₀‖`), то каждая секущая `‖Δg‖/‖Δθ‖ ≤ L`, и максимум секущих
`L̂` по любой истории удовлетворяет `L̂ ≤ L` — это **нижняя** оценка `L`. Условие теоремы
`lr·21·L ≤ n` с `L̂` вместо `L` необходимо, но не достаточно: возможны ложные PASS. -/
theorem secant_le_smooth (dg dθ L : ℝ) (hL : 0 < L) (hdθ : 0 < dθ) (hdg : 0 ≤ dg)
    (hlip : |dg| ≤ L * dθ) : dg / dθ ≤ L := by
  rw [div_le_iff₀ hdθ]
  calc dg = |dg| := (abs_of_nonneg hdg).symm
    _ ≤ L * dθ := hlip
  

theorem secant_max_le_smooth (L : ℝ) (hL : 0 < L) (hist : List ℝ)
    (hsec : ∀ x ∈ hist, ∃ dg dθ, 0 < dθ ∧ 0 ≤ dg ∧ |dg| ≤ L * dθ ∧ x = dg / dθ) :
    hist.foldr max 0 ≤ L := by
  induction hist with
  | nil => simpa using hL.le
  | cons x xs ih =>
    rw [List.foldr_cons]
    obtain ⟨dg, dθ, hdθ, hdg, hlip, hx⟩ := hsec x (List.mem_cons_self ..)
    have hxL : x ≤ L := by rw [hx]; exact secant_le_smooth dg dθ L hL hdθ hdg hlip
    exact max_le hxL (ih (fun y hy => hsec y (List.mem_cons_of_mem x hy)))

/-- Контрпример к достаточности: `L = 2`, секущая `1` (L̂ = 1 ≤ L), `lr = 1`, `n = 21`:
`lr·21·L̂ = 21 ≤ n` — PASS, но `lr·21·L = 42 > n` — вне теоремы. -/
theorem secant_check_false_pass :
    (1 : ℝ) * 21 * 1 ≤ 21 ∧ 1 * 21 * 2 > 21 := by norm_num

/-- **Сквозной Armijo-протокол шага Muon** (TO-CODE 80–83): направление `Δ` после
проекций (`proj_gain_consistent`: `⟨Δ,g⟩` инвариантен к проекции градиента), фактически
измеренный gain `c_eff·Δ² ≤ ⟨Δ,g⟩` (momentum: `momentum_gain_kappa`; decay: `decay_gain_le`),
backtracking `η_k = η₀/2^k` до первого приёма. Тогда (1) при `η ≤ c_eff/L` приём гарантирован
(`armijo_accept_of_small_eta`), (2) число отказов `≤ ⌈log₂(η₀L/c_eff)⌉`
(`armijo_rejections_bound`), (3) принятый шаг убывает: `f' ≤ f − (η·c_eff/2)·Δ²`.
Оценка `L̂` не требуется — вместо `secant_max_le_smooth` (нижней). -/
theorem muon_armijo_descent (f f' c L η Δ g : ℝ) (hc : 0 < c) (hL : 0 < L) (hη : 0 < η)
    (hgain : c * Δ ^ 2 ≤ Δ * g) (hηc : η ≤ c / L)
    (hsm : f' ≤ f - η * (Δ * g) + (L / 2) * (η * Δ) ^ 2) :
    f' ≤ f - (η * c / 2) * Δ ^ 2 :=
  armijo_accept_of_small_eta f f' c L η Δ g hc hL hη (by nlinarith [hgain]) hηc (by rw [mul_comm Δ g] at hsm; exact hsm)

/-- Backtracking завершается: существует `k ≤ ⌈log₂(η₀L/c_eff)⌉`, для которого `η₀/2^k ≤ c_eff/L`. -/
theorem muon_armijo_terminates (η₀ c L : ℝ) (hη : 0 < η₀) (hc : 0 < c) (hL : 0 < L) :
    ∃ k : ℕ, η₀ / 2 ^ k ≤ c / L := by
  refine ⟨Nat.ceil (Real.log (η₀ * L / c) / Real.log 2), ?_⟩
  have hlog : Real.log (η₀ * L / c) ≤ (Nat.ceil (Real.log (η₀ * L / c) / Real.log 2) : ℝ) * Real.log 2 := by
    have h2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have h := Nat.le_ceil (Real.log (η₀ * L / c) / Real.log 2)
    have hcast : ((Nat.ceil (Real.log (η₀ * L / c) / Real.log 2) : ℝ)) = Nat.ceil (Real.log (η₀ * L / c) / Real.log 2) := by norm_cast
    rw [hcast] at h
    have := (div_le_iff₀ h2).1 h
    nlinarith
  exact armijo_rejections_bound η₀ c L hη hc hL _ hlog

/-- **LazyAdam-затухание** (`optimal_lm.py:377–384`): строка таблицы с нулевым градиентом
(редкий байт/токен вне батча) не затухает; активная строка — `p ← (1 − lr·wd)·p`.
Инвариант: неактивные строки неизменны (иначе редкие токены сжимаются к нулю независимо
от частоты), активные — уменьшаются при `0 ≤ lr·wd ≤ 1`. -/
noncomputable def lazyDecay (lr wd p g : ℝ) : ℝ :=
  if g = 0 then p else (1 - lr * wd) * p

theorem lazyDecay_inactive (lr wd p : ℝ) : lazyDecay lr wd p 0 = p := by
  simp [lazyDecay]

theorem lazyDecay_active (lr wd p g : ℝ) (hg : g ≠ 0) : lazyDecay lr wd p g = (1 - lr * wd) * p := by
  simp [lazyDecay, hg]

theorem lazyDecay_active_le (lr wd p g : ℝ) (hg : g ≠ 0) (hp : 0 ≤ p) (h0 : 0 ≤ lr * wd)
    (h1 : lr * wd ≤ 1) : lazyDecay lr wd p g ≤ p := by
  rw [lazyDecay_active lr wd p g hg]
  nlinarith [mul_le_mul_of_nonneg_left h1 hp, mul_nonneg (sub_nonneg.2 h1) hp]

/-- Без lazy (полное затухание) неактивная строка сжимается: `p ← (1−lr·wd)p < p` при
`lr·wd > 0` — потеря редких токенов (баг, устранённый LazyAdam). -/
theorem full_decay_shrinks_inactive (lr wd p : ℝ) (hp : 0 < p) (h : 0 < lr * wd)
    (h1 : lr * wd ≤ 1) : (1 - lr * wd) * p < p := by
  nlinarith [mul_lt_mul_of_pos_left h hp]

/-- **AdamW, первый шаг** (`optimal_lm.py:385–388`, bias-corrected `t = 1`):
`m̂ = g`, `v̂ = g²` ⇒ `upd = lr·g/(|g| + ε)`. Тогда `|upd| ≤ lr` (равномерная граница шага,
ε-режим: `|upd| ≤ lr·|g|/ε` — линейно по `g` при малых градиентах, как Muon с ε
`eps_update_vanishes`). -/
theorem adam_first_step_bound (lr g ε : ℝ) (hlr : 0 ≤ lr) (hε : 0 < ε) :
    |lr * g / (|g| + ε)| ≤ lr * |g| / ε := by
  have hden : 0 < |g| + ε := by positivity
  rw [abs_div, abs_mul, abs_of_nonneg hden.le, abs_of_nonneg hlr]
  by_cases hg : g = 0
  · rw [hg, abs_zero]; simp [hlr]
  · have h1 : |g| / (|g| + ε) ≤ |g| / ε := (div_le_div_iff₀ hden hε).2 (by nlinarith [abs_nonneg g])
    have h4 : lr * |g| / (|g| + ε) = lr * (|g| / (|g| + ε)) := by ring
    have h5 : lr * |g| / ε = lr * (|g| / ε) := by ring
    rw [h4, h5]
    exact mul_le_mul_of_nonneg_left h1 hlr

theorem adam_first_step_le_lr (lr g ε : ℝ) (hlr : 0 ≤ lr) (hε : 0 < ε) :
    |lr * g / (|g| + ε)| ≤ lr := by
  have hden : 0 < |g| + ε := by positivity
  rw [abs_div, abs_mul, abs_of_nonneg hden.le, abs_of_nonneg hlr]
  by_cases hg : g = 0
  · rw [hg, abs_zero]; simp [hlr]
  · have h1 : |g| / (|g| + ε) ≤ 1 := (div_le_one hden).2 (by linarith [abs_nonneg g])
    have h4 : lr * |g| / (|g| + ε) = lr * (|g| / (|g| + ε)) := by ring
    rw [h4]
    simpa using mul_le_mul_of_nonneg_left h1 hlr

/-- **Скорость EMA** (`optimal_lm.py:389`): `d_t = min(0.99, (1+t)/(10+t))` — ограничена
`1/10` (окно `10/9`) к `0.99` (окно `100` шагов), монотонна; эквивалентное окно `1/(1−d)`. -/
noncomputable def emaRate (t : ℕ) : ℝ := min (99 / 100) ((1 + t : ℝ) / (10 + t))

theorem emaRate_le (t : ℕ) : emaRate t ≤ 99 / 100 := min_le_left _ _

theorem emaRate_pos (t : ℕ) : 0 < emaRate t :=
  lt_min_iff.2 ⟨by norm_num, div_pos (by linarith) (by linarith)⟩

theorem emaRate_mono (s t : ℕ) (h : s ≤ t) : emaRate s ≤ emaRate t := by
  have hs : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have ht : (0:ℝ) ≤ t := Nat.cast_nonneg t
  have hst : (s:ℝ) ≤ t := Nat.cast_le.2 h
  unfold emaRate
  exact min_le_min (le_refl _) ((div_le_div_iff₀ (by linarith) (by linarith)).2 (by nlinarith))

/-- Окно EMA: эффективный размер `1/(1−d)`: на старте `d₀ = 1/10` ⇒ окно `10/9` (почти без усреднения),
при насыщении `d = 0.99` ⇒ окно `100` шагов. -/
theorem ema_window_init : emaRate 0 = 1 / 10 := by unfold emaRate; norm_num
theorem ema_window_init_size : 1 / (1 - emaRate 0) = 10 / 9 := by rw [ema_window_init]; field_simp; ring

theorem ema_window_sat : 1 / (1 - 99 / 100 : ℝ) = 100 := by norm_num

/-- **Расписание шага** (`optimal_lm.py:1129`): warmup `s = 0.2 + 0.8·(t+1)/W` линейно
от `0.2+0.8/W` к `1`; далее косинус `ms + (1−ms)·(1+cos πu)/2 ∈ [ms, 1]`, монотонно убывает
по фазе `u ∈ [0,1]`. Масштаб ≤ 1 ⇒ клип `lr ← min(lr·s, c_eff/L̂)` сохраняет условие теоремы. -/
theorem warmup_bounds (W : ℕ) (t : ℕ) (hW : 0 < W) (ht : t < W) :
    (2 / 10 : ℝ) < (2 / 10 : ℝ) + (8 / 10 : ℝ) * ((t + 1 : ℝ) / W) ∧
    (2 / 10 : ℝ) + (8 / 10 : ℝ) * ((t + 1 : ℝ) / W) ≤ 1 := by
  have hW' : (0:ℝ) < W := Nat.cast_pos.2 hW
  have ht' : (t:ℝ) + 1 ≤ W := by exact_mod_cast Nat.succ_le_of_lt ht
  have hq : (t + 1 : ℝ) / W ≤ 1 := (div_le_one hW').2 ht'
  have hq0 : (0:ℝ) < (t + 1 : ℝ) / W := div_pos (by linarith) hW'
  have hm := mul_le_mul_of_nonneg_left hq (show (0:ℝ) ≤ 8/10 by norm_num)
  constructor <;> nlinarith

theorem warmup_mono (W : ℕ) (s t : ℕ) (hW : 0 < W) (h : s ≤ t) :
    (2 / 10 : ℝ) + (8 / 10 : ℝ) * ((s + 1 : ℝ) / W) ≤ (2 / 10 : ℝ) + (8 / 10 : ℝ) * ((t + 1 : ℝ) / W) := by
  have hW' : (0:ℝ) < W := Nat.cast_pos.2 hW
  have hst : (s:ℝ) ≤ t := Nat.cast_le.2 h
  have hq : ((s:ℝ) + 1) / W ≤ ((t:ℝ) + 1) / W :=
    div_le_div_of_nonneg_right (by linarith) hW'.le
  have h8 : (0:ℝ) ≤ 8 / 10 := le_of_lt (by norm_num)
  have := mul_le_mul_of_nonneg_left hq h8
  nlinarith

theorem cos_decay_bounds (ms u : ℝ) (h1 : ms ≤ 1) :
    ms ≤ ms + (1 - ms) * (1 + Real.cos (Real.pi * u)) / 2 ∧
    ms + (1 - ms) * (1 + Real.cos (Real.pi * u)) / 2 ≤ 1 := by
  have hc : -1 ≤ Real.cos (Real.pi * u) ∧ Real.cos (Real.pi * u) ≤ 1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hn : (0:ℝ) ≤ 1 - ms := by linarith
  constructor
  · nlinarith [mul_nonneg hn (show (0:ℝ) ≤ 1 + Real.cos (Real.pi * u) by linarith)]
  · nlinarith [mul_le_mul_of_nonneg_left hc.2 hn]

theorem cos_decay_mono (ms u v : ℝ) (hms : ms ≤ 1) (hu : 0 ≤ u) (hv : v ≤ 1)
    (huv : u ≤ v) :
    ms + (1 - ms) * (1 + Real.cos (Real.pi * v)) / 2 ≤ ms + (1 - ms) * (1 + Real.cos (Real.pi * u)) / 2 := by
  have hn : (0:ℝ) ≤ 1 - ms := by linarith
  have hv0 : (0:ℝ) ≤ v := hu.trans huv
  have h1 : Real.pi * u ≤ Real.pi * v := mul_le_mul_of_nonneg_left huv Real.pi_pos.le
  have hv' : Real.pi * v ≤ Real.pi := (mul_le_mul_of_nonneg_left hv Real.pi_pos.le).trans_eq (mul_one Real.pi)
  have hcos : Real.cos (Real.pi * v) ≤ Real.cos (Real.pi * u) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (x := Real.pi * u) (y := Real.pi * v)
      (mul_nonneg Real.pi_pos.le hu) hv' h1
  have h2 : (1 + Real.cos (Real.pi * v)) / 2 ≤ (1 + Real.cos (Real.pi * u)) / 2 := by
    linarith
  have := mul_le_mul_of_nonneg_left h2 hn
  nlinarith

/-- Масштаб `0 ≤ s ≤ 1` не нарушает клип: если `0 ≤ c/L` и `lr ≤ c/L`, то `lr·s ≤ c/L`. -/
theorem scale_preserves_clip (lr c L s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hc : 0 ≤ c / L)
    (h : lr ≤ c / L) : lr * s ≤ c / L := by
  have h2 : c / L * s ≤ c / L * 1 := mul_le_mul_of_nonneg_left hs1 hc
  have h3 := mul_le_mul_of_nonneg_right h hs0
  nlinarith
/-- **Граница первого момента Adam (взвешенный Коши–Буняковский)**: для весов `w ≥ 0`
(`w_i = (1−β)β^i`, `Σw = 1−β^t ≤ 1`) и градиентов `g_i`:
`(Σ w_i g_i)² ≤ (Σ w_i)·(Σ w_i g_i²)`. Без bias correction `|m_t|² ≤ v_t`; после —
`|m̂_t| ≤ √v̂_t·√(1−β₂^t)/(1−β₁^t)`, шаг Adam `≤ lr·√(1−β₂^t)/(1−β₁^t)` — равномерно по `t`
(при β₁=β₂ — `≤ lr`, классический Kingma–Ba). -/
theorem weighted_cauchy_schwarz (n : Type) [Fintype n] (w g : n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * g i) ^ 2 ≤ (∑ i, w i) * ∑ i, w i * g i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * g i)
  have hs : ∀ i, Real.sqrt (w i) ^ 2 = w i := fun i => Real.sq_sqrt (hw i)
  simp only [hs] at h
  have e : ∀ i, Real.sqrt (w i) * (Real.sqrt (w i) * g i) = w i * g i := by
    intro i; rw [← mul_assoc, Real.mul_self_sqrt (hw i)]
  simp only [e] at h
  have e2 : ∀ i, (Real.sqrt (w i) * g i) ^ 2 = w i * g i ^ 2 := by
    intro i
    rw [mul_pow, Real.sq_sqrt (hw i), mul_comm]
  simp only [e2] at h
  exact h

/-- Следствие: `Σw ≤ 1` ⇒ `(Σ w g)² ≤ Σ w g²` (без bias correction `m_t² ≤ v_t`). -/
theorem weighted_cs_le_one (n : Type) [Fintype n] (w g : n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i ≤ 1) : (∑ i, w i * g i) ^ 2 ≤ ∑ i, w i * g i ^ 2 := by
  have h := weighted_cauchy_schwarz n w g hw
  have hv : 0 ≤ ∑ i, w i * g i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  exact h.trans ((mul_le_mul_of_nonneg_right h1 hv).trans_eq (one_mul _))

theorem adam_step_bound (m v β₁ β₂ lr ε : ℝ) (t : ℕ) (hm : 0 ≤ v) (hε : 0 < ε)
    (h₁ : β₁ ^ (t + 1) < 1) (h₂ : β₂ ^ (t + 1) < 1) (hlr : 0 ≤ lr) (hcs : m ^ 2 ≤ v) :
    |lr * (m / (1 - β₁ ^ (t + 1))) / (Real.sqrt (v / (1 - β₂ ^ (t + 1))) + ε)| ≤
      lr * Real.sqrt (1 - β₂ ^ (t + 1)) / (1 - β₁ ^ (t + 1)) := by
  have hA : (0:ℝ) < 1 - β₁ ^ (t + 1) := sub_pos.2 h₁
  have hB : (0:ℝ) < 1 - β₂ ^ (t + 1) := sub_pos.2 h₂
  have hBs : (0:ℝ) < Real.sqrt (1 - β₂ ^ (t + 1)) := Real.sqrt_pos.2 hB
  have hm2 : |m| ≤ Real.sqrt v := (Real.le_sqrt (abs_nonneg m) hm).2 (by rw [sq_abs]; exact hcs)
  have hden : (0:ℝ) < Real.sqrt (v / (1 - β₂ ^ (t + 1))) + ε := by positivity
  have hsqrt : Real.sqrt (v / (1 - β₂ ^ (t + 1))) = Real.sqrt v / Real.sqrt (1 - β₂ ^ (t + 1)) :=
    Real.sqrt_div hm _
  rw [abs_div, abs_mul, abs_of_nonneg hlr, abs_of_pos hden]
  rw [abs_div, abs_of_pos hA, hsqrt]
  have hs : Real.sqrt (1 - β₂ ^ (t + 1)) * (Real.sqrt v / Real.sqrt (1 - β₂ ^ (t + 1)) + ε) =
      Real.sqrt v + ε * Real.sqrt (1 - β₂ ^ (t + 1)) := by
    field_simp
  have key : |m| ≤ Real.sqrt (1 - β₂ ^ (t + 1)) * (Real.sqrt v / Real.sqrt (1 - β₂ ^ (t + 1)) + ε) := by
    rw [hs]
    linarith [mul_nonneg hε.le hBs.le]
  have hA0 : (0:ℝ) ≤ 1 - β₁ ^ (t + 1) := hA.le
  have hden' : (0:ℝ) < Real.sqrt v / Real.sqrt (1 - β₂ ^ (t + 1)) + ε := by positivity
  have hdenB : (0:ℝ) ≤ Real.sqrt (1 - β₂ ^ (t + 1)) := hBs.le
  have e1 : lr * (|m| / (1 - β₁ ^ (t + 1))) / (Real.sqrt v / Real.sqrt (1 - β₂ ^ (t + 1)) + ε) =
      lr * (|m| / (Real.sqrt v / Real.sqrt (1 - β₂ ^ (t + 1)) + ε)) / (1 - β₁ ^ (t + 1)) := by
    field_simp
  have hle : |m| / (Real.sqrt v / Real.sqrt (1 - β₂ ^ (t + 1)) + ε) ≤
      Real.sqrt (1 - β₂ ^ (t + 1)) := (div_le_iff₀ hden').2 key
  have := mul_le_mul_of_nonneg_left hle hlr
  rw [e1]
  exact div_le_div_of_nonneg_right this hA0

open scoped Matrix in
/-- **Проекция Adam-шага** (`optimal_lm.py:387`, `upd_v = _proj_out(…)`): ортопроектор не
увеличивает квадрат нормы ⇒ граница `adam_step_bound` (по модулю, покоординатно) сохраняется
для проецированного шага. -/
theorem proj_step_norm_le {n : Type} [Fintype n] [DecidableEq n] (P : Matrix n n ℝ) (u : n → ℝ)
    (hP : P * P = P) (hPsym : Matrix.transpose P = P) :
    (P *ᵥ u) ⬝ᵥ (P *ᵥ u) ≤ u ⬝ᵥ u :=
  proj_norm_le P u hP hPsym

open scoped Matrix in
/-- Каскад: проекция шага + масштаб `s ∈ [0,1]` ⇒ норма шага ≤ `s·‖u‖`. -/
theorem proj_step_scaled_le {n : Type} [Fintype n] [DecidableEq n] (P : Matrix n n ℝ) (u : n → ℝ) (s : ℝ)
    (hP : P * P = P) (hPsym : Matrix.transpose P = P) :
    (s • (P *ᵥ u)) ⬝ᵥ (s • (P *ᵥ u)) ≤ s ^ 2 * (u ⬝ᵥ u) := by
  have h := proj_norm_le P u hP hPsym
  have e : (s • (P *ᵥ u)) ⬝ᵥ (s • (P *ᵥ u)) = s ^ 2 * ((P *ᵥ u) ⬝ᵥ (P *ᵥ u)) := by
    simp [dotProduct, smul_apply, mul_comm, Finset.mul_sum]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg s)

/-- **EMA-инвариант** (`optimal_lm.py:391–393`, `e ← d·e + (1−d)·p`): при `d ∈ [0,1]` и
`p ∈ [lo, hi]` выпуклая комбинация остаётся в `[lo, hi]` — EMA-веса не выходят за диапазон
параметров ни при одном шаге (устойчивость к spike), индукцией по истории. -/
theorem ema_convex_invariant (d e p lo hi : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (he : lo ≤ e) (he' : e ≤ hi) (hp : lo ≤ p) (hp' : p ≤ hi) :
    lo ≤ d * e + (1 - d) * p ∧ d * e + (1 - d) * p ≤ hi := by
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left he hd0, mul_le_mul_of_nonneg_left hp (sub_nonneg.2 hd1)]
  · nlinarith [mul_le_mul_of_nonneg_left he' hd0, mul_le_mul_of_nonneg_left hp' (sub_nonneg.2 hd1)]

theorem ema_convex_invariant_list (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (ps : List ℝ)
    (lo hi : ℝ) (hp : ∀ p ∈ ps, lo ≤ p ∧ p ≤ hi) : ∀ e₀, lo ≤ e₀ → e₀ ≤ hi →
    lo ≤ (ps.foldl (fun e p => d * e + (1 - d) * p) e₀) ∧
    (ps.foldl (fun e p => d * e + (1 - d) * p) e₀) ≤ hi := by
  induction ps with
  | nil => intro e₀ he he'; exact ⟨he, he'⟩
  | cons p ps ih =>
    intro e₀ he he'
    obtain ⟨h1, h2⟩ := hp p (List.mem_cons_self ..)
    have hstep := ema_convex_invariant d e₀ p lo hi hd0 hd1 he he' h1 h2
    rw [List.foldl_cons]
    exact ih (fun q hq => hp q (List.mem_cons_of_mem p hq)) _ hstep.1 hstep.2

open scoped Matrix in
/-- `P = I − UUᵀ` симметричен при любом `U`. -/
theorem proj_out_sym (m k : Type) [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    (U : Matrix m k ℝ) : Matrix.transpose (1 - U * Matrix.transpose U) = 1 - U * Matrix.transpose U := by
  rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose]

open scoped Matrix in
/-- **`_proj_out` как ортопроектор** (`optimal_lm.py:316–327`): `P = I − UUᵀ` идемпотентен
(и симметричен, `proj_out_sym`) ⇔ столбцы `U` ортонормированы (`UᵀU = I`). Без этого `UUᵀ` —
не проектор: `proj_gain_consistent`, `proj_norm_le` неприменимы, шаг искажается. -/
theorem proj_out_idem_of_orth (m k : Type) [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    (U : Matrix m k ℝ) (hU : Matrix.transpose U * U = 1) :
    (1 - U * Matrix.transpose U) * (1 - U * Matrix.transpose U) = 1 - U * Matrix.transpose U := by
  have e : U * Matrix.transpose U * (U * Matrix.transpose U) = U * Matrix.transpose U := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc U (Matrix.transpose U) U, hU, Matrix.mul_one]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  rw [e]
  abel

open scoped Matrix in
/-- Без ортонормальности свойство нарушается: `U = [[2]]`, `P = I − UUᵀ = [−3]`, `P² = [9] ≠ P`. -/
theorem proj_out_idem_fails_without_orth :
    (1 - (Matrix.of fun _ _ : Fin 1 × Fin 1 => (2 : ℝ)) * Matrix.transpose (Matrix.of fun _ _ : Fin 1 × Fin 1 => (2 : ℝ))) *
      (1 - (Matrix.of fun _ _ : Fin 1 × Fin 1 => (2 : ℝ)) * Matrix.transpose (Matrix.of fun _ _ : Fin 1 × Fin 1 => (2 : ℝ))) ≠
      1 - (Matrix.of fun _ _ : Fin 1 × Fin 1 => (2 : ℝ)) * Matrix.transpose (Matrix.of fun _ _ : Fin 1 × Fin 1 => (2 : ℝ)) := by
  have hP : 1 - (Matrix.of fun _ _ : Fin 1 × Fin 1 => (2 : ℝ)) * Matrix.transpose (Matrix.of fun _ _ : Fin 1 × Fin 1 => (2 : ℝ)) =
      Matrix.of fun _ _ => (-3 : ℝ) := by
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Function.swap, Matrix.one_apply]
    norm_num
  rw [hP]
  have h2 : (Matrix.of fun _ _ : Fin 1 × Fin 1 => (-3 : ℝ)) * (Matrix.of fun _ _ : Fin 1 × Fin 1 => (-3 : ℝ)) =
      Matrix.of fun _ _ : Fin 1 × Fin 1 => (9 : ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]; norm_num
  rw [h2]
  intro h
  have h9 : (9:ℝ) = -3 := congrArg (fun M : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ => M 0 0) h
  norm_num at h9

open scoped Matrix in
/-- **Widen базиса нулевыми строками**: `U' = [U; 0]` (на `m ⊕ r`) сохраняет
ортонормальность `U'ᵀU' = UᵀU` ⇒ после widen без пере-QR `_proj_out` остаётся
ортопроектором (`proj_out_idem_of_orth`), на новых осях `P = I`. -/
theorem widen_rows_preserves_orth (m k r : Type) [Fintype m] [Fintype k] [Fintype r]
    [DecidableEq m] [DecidableEq k] [DecidableEq r] [DecidableEq (m ⊕ r)]
    (U : Matrix m k ℝ) (hU : Matrix.transpose U * U = 1) :
    let U' : Matrix (m ⊕ r) k ℝ := Matrix.of fun (x : m ⊕ r) (j : k) => Sum.elim (fun a => U a j) (fun _ => (0:ℝ)) x
    Matrix.transpose U' * U' = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, Matrix.of_apply]
  have h : (∑ x : m, U x i * U x j) = (Matrix.transpose U * U) i j := by
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  rw [h, hU]
  simp [Matrix.one_apply]

open scoped Matrix in
/-- **Объединение базисов GPM** (merge_keep_old, optimal_lm.py:1352–1358): если `Uo` и `Q`
ортонормальны и `UoᵀQ = 0` (проекция на дополнение + QR), то `U' = [Uo Q]` ортонормален —
`_proj_out` с расширенным базисом остаётся ортопроектором (`proj_out_idem_of_orth`). -/
theorem merge_orth (m k₁ k₂ : Type) [Fintype m] [Fintype k₁] [Fintype k₂]
    [DecidableEq m] [DecidableEq k₁] [DecidableEq k₂] [DecidableEq (k₁ ⊕ k₂)]
    (Uo : Matrix m k₁ ℝ) (Q : Matrix m k₂ ℝ)
    (h₁ : Matrix.transpose Uo * Uo = 1) (h₂ : Matrix.transpose Q * Q = 1)
    (h₀ : Matrix.transpose Uo * Q = 0) :
    let U' : Matrix m (k₁ ⊕ k₂) ℝ := Matrix.of fun (a : m) (j : k₁ ⊕ k₂) => Sum.elim (Uo a) (Q a) j
    Matrix.transpose U' * U' = 1 := by
  ext i j
  show (Matrix.transpose (Matrix.of fun (a : m) (j : k₁ ⊕ k₂) => Sum.elim (Uo a) (Q a) j) * Matrix.of fun (a : m) (j : k₁ ⊕ k₂) => Sum.elim (Uo a) (Q a) j) i j = (1 : Matrix (k₁ ⊕ k₂) (k₁ ⊕ k₂) ℝ) i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  rcases i with i | i <;> rcases j with j | j
  all_goals
    first
    | (have e : ∀ a : m, (Uo a ⊕ᵥ Q a) (Sum.inl i) * (Uo a ⊕ᵥ Q a) (Sum.inl j) = Uo a i * Uo a j := fun a => rfl
       rw [Finset.sum_congr rfl (fun a _ => e a)])
    | (have e : ∀ a : m, (Uo a ⊕ᵥ Q a) (Sum.inl i) * (Uo a ⊕ᵥ Q a) (Sum.inr j) = Uo a i * Q a j := fun a => rfl
       rw [Finset.sum_congr rfl (fun a _ => e a)])
    | (have e : ∀ a : m, (Uo a ⊕ᵥ Q a) (Sum.inr i) * (Uo a ⊕ᵥ Q a) (Sum.inl j) = Q a i * Uo a j := fun a => rfl
       rw [Finset.sum_congr rfl (fun a _ => e a)])
    | (have e : ∀ a : m, (Uo a ⊕ᵥ Q a) (Sum.inr i) * (Uo a ⊕ᵥ Q a) (Sum.inr j) = Q a i * Q a j := fun a => rfl
       rw [Finset.sum_congr rfl (fun a _ => e a)])
  · have h : (∑ a : m, Uo a i * Uo a j) = (Matrix.transpose Uo * Uo) i j := by
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [h, h₁]
    simp [Matrix.one_apply]
  · have h : (∑ a : m, Uo a i * Q a j) = (Matrix.transpose Uo * Q) i j := by
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [h, h₀]
    simp
  · have h : (∑ a : m, Q a i * Uo a j) = (Matrix.transpose Q * Uo) i j := by
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    have h₀' : Matrix.transpose Q * Uo = 0 := by
      have := Matrix.transpose_mul (Matrix.transpose Uo) Q
      rw [← Matrix.transpose_transpose Uo, ← this, h₀, Matrix.transpose_zero]
    rw [h, h₀']
    simp
  · have h : (∑ a : m, Q a i * Q a j) = (Matrix.transpose Q * Q) i j := by
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [h, h₂]
    simp [Matrix.one_apply]


/-- **Псевдопроектор при дрейфе ортонормальности** (TO-CODE 85, порог 1e-5), одномерный базис
`U = [u]`: `|u² − 1| ≤ ε` ⇒ `P = 1 − u²`: `|P| ≤ ε`, `|P² − P| ≤ ε·(1 + ε)`, и для вектора
`|P·x| ≤ ε·|x|` — проекция «съедает» не более ε доли шага; при `ε = 0` — точный проектор
(`proj_out_idem_of_orth`). Замер живой книги: ε = 7e-8 ⇒ искажение < 1e-7. -/
theorem pseudo_proj_idem_error_scalar (u ε : ℝ) (hε : 0 ≤ ε) (hE : |u ^ 2 - 1| ≤ ε) :
    |(1 - u ^ 2) ^ 2 - (1 - u ^ 2)| ≤ ε * (1 + ε) := by
  have h1 : |1 - u ^ 2| ≤ ε := by rw [abs_sub_comm]; exact hE
  have h2 : |u ^ 2| ≤ 1 + ε := by
    rw [abs_of_nonneg (sq_nonneg u)]
    nlinarith [abs_le.1 hE]
  have e : (1 - u ^ 2) ^ 2 - (1 - u ^ 2) = (1 - u ^ 2) * (-(u ^ 2)) := by ring
  rw [e, abs_mul, abs_neg]
  exact mul_le_mul h1 h2 (abs_nonneg _) hε

/-- Скалярная «проекция» с дрейфом: `|P·x| ≤ ε·|x|` — дополнение почти не пропускает шаг. -/
theorem pseudo_proj_kills_step (u x ε : ℝ) (hε : 0 ≤ ε) (hE : |u ^ 2 - 1| ≤ ε) :
    |(1 - u ^ 2) * x| ≤ ε * |x| := by
  have h1 : |1 - u ^ 2| ≤ ε := by rw [abs_sub_comm]; exact hE
  calc |(1 - u ^ 2) * x| = |1 - u ^ 2| * |x| := abs_mul _ _
    _ ≤ ε * |x| := mul_le_mul_of_nonneg_right h1 (abs_nonneg x)

open scoped Matrix in
/-- **Проекция новых направлений на дополнение старого базиса** (merge_keep_old: `Q ← Q − Uo(UoᵀQ)`):
при ортонормальном `Uo` (`UoᵀUo = I`) получаем `UoᵀQ' = 0` — посылка `merge_orth` (объединённый
базис ортонормален, `_proj_out` остаётся проектором). -/
theorem merge_orth_compl (m k₁ k₂ : Type) [Fintype m] [Fintype k₁] [Fintype k₂] [DecidableEq m]
    [DecidableEq k₁] [DecidableEq k₂] (Uo Q : Matrix m k₁ ℝ) (h₁ : Matrix.transpose Uo * Uo = 1) :
    Matrix.transpose Uo * (Q - Uo * (Matrix.transpose Uo * Q)) = 0 := by
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, h₁, Matrix.one_mul, sub_self]

/-- **1/√T-скейлинг шага** (sqrt_t_scale, optimal_lm.py:27–28; Universal scaling
`η(T) = η_ref/√T`): `s(T) = √(REF/max 1 T)`; `s(REF) = 1`, монотонно убывает по `T`,
`s(T)·√T = √REF` при `T ≥ 1` — произведение шага на √T инвариантно (постоянная
«эффективной длины пути» `η·√T` для sum-of-steps за горизонт `T`). -/
noncomputable def sqrtTScale (ref : ℕ) (T : ℕ) : ℝ := Real.sqrt (ref / max 1 T)

theorem sqrtTScale_ref (ref : ℕ) (href : 0 < ref) : sqrtTScale ref ref = 1 := by
  unfold sqrtTScale
  rw [max_eq_right href, div_self (Nat.cast_ne_zero.2 href.ne'), Real.sqrt_one]

theorem sqrtTScale_mono (ref : ℕ) (a b : ℕ) (hab : a ≤ b) : sqrtTScale ref b ≤ sqrtTScale ref a := by
  unfold sqrtTScale
  apply Real.sqrt_le_sqrt
  have hma : (0:ℝ) < (max 1 a : ℕ) := by
    have : (1:ℝ) ≤ (max 1 a : ℕ) := Nat.cast_le.2 (Nat.le_max_left 1 a)
    linarith
  have hmb : (0:ℝ) < (max 1 b : ℕ) := by
    have : (1:ℝ) ≤ (max 1 b : ℕ) := Nat.cast_le.2 (Nat.le_max_left 1 b)
    linarith
  rw [div_le_div_iff₀ hmb hma]
  have hmax : (max 1 a : ℕ) ≤ (max 1 b : ℕ) := max_le_max (le_refl 1) hab
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 hmax) (Nat.cast_nonneg ref)

theorem sqrtTScale_mul_sqrt (ref : ℕ) (T : ℕ) (hT : 0 < T) : sqrtTScale ref T * Real.sqrt T = Real.sqrt ref := by
  unfold sqrtTScale
  rw [max_eq_right hT, ← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg ref) (Nat.cast_nonneg T)), div_mul_cancel₀]
  exact (Nat.cast_ne_zero.2 hT.ne')

/-- **Weight decay монотонно понижает gain** (следствие `decay_gain_le`; 1/√T-скейлинг
`λ(T) = λ_ref/√T`, optimal_lm.py:22): `gain(w) = (U + wW)·G = U·G − w·|WG|` убывает по `w ≥ 0`,
поэтому на длинных горизонтах (`λ` мал) gain ближе к чистому `U·G` — клип lr реже. -/
theorem decay_gain_mono_w (U W G w₁ w₂ : ℝ) (hw₁ : 0 ≤ w₁) (hw₂ : w₁ ≤ w₂) (hW : W * G ≤ 0) :
    (U + w₂ * W) * G ≤ (U + w₁ * W) * G := by
  have e : (U + w₂ * W) * G = U * G - w₂ * (-(W * G)) := by ring
  have e1 : (U + w₁ * W) * G = U * G - w₁ * (-(W * G)) := by ring
  rw [e, e1]
  have h : w₁ * (-(W * G)) ≤ w₂ * (-(W * G)) := mul_le_mul_of_nonneg_right hw₂ (neg_nonneg.2 hW)
  linarith

/-- С 1/√T-скейлингом `w = λ_ref·s(T)`: `gain ≥ U·G − λ_ref·|WG|·s(T)`, и `s(T) → 0` ⇒ gain → `U·G`. -/
theorem decay_gain_sqrt_t (U W G lam : ℝ) (hlam : 0 ≤ lam) (hW : W * G ≤ 0)
    (ref T : ℕ) (hT : 0 < T) :
    (U + lam * sqrtTScale ref T * W) * G ≤ U * G := by
  have hw : 0 ≤ lam * sqrtTScale ref T := mul_nonneg hlam (Real.sqrt_nonneg _)
  have := decay_gain_le U W G (lam * sqrtTScale ref T) hw hW
  convert this using 1 <;> ring

/-- **Связанный weight decay** (`optimal_lm.py:1025–1026`: `lr_muon = lr·s(T)`,
`wd = wd_ref·s(T)`): отношение `wd/lr` инвариантно по горизонту (`wd/lr = wd_ref/lr_ref`), а
произведение `lr·wd ∝ s(T)² = REF/T`. Это «слабая» форма coupled WD (Andriushenko et al. 2023:
`wd = λ·lr` ⇒ равновесная норма весов не зависит от lr). Следствие: при `T → ∞` равновесие
`‖W‖² ∝ wd/lr` сохраняется, а скорость релаксации к нему `∝ lr·wd = REF/T` — замедляется. -/
theorem coupled_wd_ratio (lr wd lr_ref wd_ref s : ℝ) (hlr : 0 < lr) (hlr_ref : 0 < lr_ref)
    (h : lr = lr_ref * s) (h' : wd = wd_ref * s) : wd / lr = wd_ref / lr_ref := by
  rw [h', h, div_eq_mul_inv, div_eq_mul_inv]
  by_cases hs : s = 0
  · subst s; simp at h; linarith
  · field_simp

theorem coupled_wd_product (lr wd lr_ref wd_ref s : ℝ)
    (h : lr = lr_ref * s) (h' : wd = wd_ref * s) : lr * wd = (lr_ref * wd_ref) * s ^ 2 := by
  rw [h, h']; ring

/-- **Равновесие Adam с weight decay (coupled WD)**: скалярный шаг для `w > 0`
(`|upd| ≈ lr`, optimal_lm.py:377–388): `w' = (1 − lr·wd)·w − lr`.
(1) если `w ≥ 1/wd` и `lr·wd ≤ 1`, то `|w'| ≤ w` — норма убывает;
(2) если `w ≤ lr/(2 − lr·wd)`, то `|w'| ≥ w` — растёт (граница `1/wd − lr` недостаточна: при
`w = 1/wd − lr` шаг `−lr` доминирует — Lean поймал). Равновесная норма `w* ≈ 1/wd` **не зависит от
lr** (Andriushenko et al. 2023; Zhang et al. «Why Adam normalizes»: `wd = λ·lr` ⇒ `‖W‖ → λ⁻¹`),
поэтому 1/√T-скейлинг сохраняет равновесие (`coupled_wd_ratio`). -/
theorem adam_wd_shrinks_above (w lr wd : ℝ) (hlr : 0 ≤ lr) (hwd : 0 < wd) (hl : lr * wd ≤ 1)
    (hw : 1 / wd ≤ w) : |(1 - lr * wd) * w - lr| ≤ w := by
  have hinv : wd * (1 / wd) = 1 := (one_div wd).symm ▸ mul_inv_cancel₀ (ne_of_gt hwd)
  have hw0 : 0 ≤ w := (div_nonneg (by norm_num) hwd.le).trans hw
  have hW1 : wd * (1 / wd) ≤ wd * w := mul_le_mul_of_nonneg_left hw hwd.le
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (mul_nonneg hlr hwd.le) hw0]
  · have h1 : lr * wd * w ≤ w := by
      nlinarith [mul_le_mul_of_nonneg_right hl hw0]
    have h2 : lr ≤ lr * wd * w := by nlinarith [mul_le_mul_of_nonneg_right hW1 hlr]
    nlinarith

theorem adam_wd_grows_below (w lr wd : ℝ) (hlr : 0 < lr) (hwd : 0 < wd) (hl : lr * wd ≤ 1)
    (hw : w ≤ lr / (2 - lr * wd)) : w ≤ |(1 - lr * wd) * w - lr| := by
  have hden : 0 < 2 - lr * wd := by linarith
  have ha : 0 ≤ 1 - lr * wd := sub_nonneg.2 hl
  have hkey : (1 - lr * wd) * w - lr < 0 := by
    by_cases hw0 : w ≤ 0
    · have : (1 - lr * wd) * w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hw0
      linarith
    · have hw0' : 0 ≤ w := (not_le.1 hw0).le
      have h1 : (1 - lr * wd) * w ≤ (1 - lr * wd) * (lr / (2 - lr * wd)) :=
        mul_le_mul_of_nonneg_left hw ha
      have h2 : (1 - lr * wd) * (lr / (2 - lr * wd)) < lr := by
        rw [← mul_div_assoc, div_lt_iff₀ hden]
        nlinarith
      linarith
  rw [abs_of_neg hkey]
  by_cases hw0 : w ≤ 0
  · nlinarith
  · have hw0' : 0 ≤ w := (not_le.1 hw0).le
    have h3 : lr - (1 - lr * wd) * w ≥ lr - (1 - lr * wd) * (lr / (2 - lr * wd)) := by
      have := mul_le_mul_of_nonneg_left hw ha
      linarith
    have h4 : lr - (1 - lr * wd) * (lr / (2 - lr * wd)) ≥ lr / (2 - lr * wd) := by
      refine (div_le_iff₀ hden).2 ?_
      have hc : lr / (2 - lr * wd) * (2 - lr * wd) = lr := by field_simp
      have := mul_nonneg hlr.le hden.le
      nlinarith [hc]
    linarith

/-- **Секущая при малом шаге неустойчива** (`optimal_lm.py` `131cf8f`, `MUON_L_MIN_STEP = 1e-4`):
для L-гладкого градиента с аддитивным шумом δ (float32) `‖g₁ − g₀ + δ‖/‖Δθ‖ = L + δ/‖Δθ‖`
не ограничена при `‖Δθ‖ → 0`; порог `‖Δθ‖ ≥ h` даёт `L̂ ≤ L + δ/h` — потолок
(MUON_L_CAP). -/
theorem secant_noise_blowup (L δ h dθ : ℝ) (hδ : 0 < δ) (hh0 : 0 < h) (hh : h ≤ dθ) (hdθ : 0 < dθ) :
    (L * dθ + δ) / dθ = L + δ / dθ ∧ L + δ / dθ ≤ L + δ / h := by
  constructor
  · field_simp
  · have h2 : 1 / dθ ≤ 1 / h := one_div_le_one_div_of_le hh0 hh
    calc L + δ / dθ = L + δ * (1 / dθ) := by ring
      _ ≤ L + δ * (1 / h) := by linarith [mul_le_mul_of_nonneg_left h2 hδ.le]
      _ = L + δ / h := by ring

/-- **Секущая окна SPAN = k шагов** (optimal_lm.py b332c7c, `MUON_SECANT_SPAN = 50`):
для L-гладкого градиента и аддитивного шума с `‖ξ‖ ≤ b` стохастическая секущая
`‖g_t − g_s‖/‖θ_t − θ_s‖ ≤ L + 2b/‖θ_t − θ_s‖`; если `‖θ_t − θ_s‖ ≥ k·h`
(путь не короче k шагов по h), смещение `≤ 2b/(k·h)` убывает как `1/k` —
поэтому окно в k шагов уменьшает вклад шума батча в k раз относительно соседних шагов. -/
theorem secant_span_bias (L b k h dθ a : ℝ) (hb : 0 ≤ b) (hk : 0 < k) (hh : 0 < h)
    (hd : k * h ≤ dθ) (hdθ : 0 < dθ) (hL : a ≤ L * dθ) :
    (a + 2 * b) / dθ ≤ L + 2 * b / (k * h) := by
  have h1 : (a + 2 * b) / dθ ≤ (L * dθ + 2 * b) / dθ := by
    exact div_le_div_of_nonneg_right (by linarith) hdθ.le
  have h2 : (L * dθ + 2 * b) / dθ = L + 2 * b / dθ := by field_simp
  have h3 : 1 / dθ ≤ 1 / (k * h) := one_div_le_one_div_of_le (by positivity) hd
  rw [h2] at h1
  refine h1.trans ?_
  have h4 : 0 ≤ 2 * b := by linarith
  calc L + 2 * b / dθ = L + 2 * b * (1 / dθ) := by ring
    _ ≤ L + 2 * b * (1 / (k * h)) := by linarith [mul_le_mul_of_nonneg_left h3 h4]
    _ = L + 2 * b / (k * h) := by ring

/-- **Минимальное число окон n\*** для EB-радиуса ≤ ε (ANCHOR_MIN_WINDOWS, TO-CODE 86 п.3):
при `n ≥ 8σ²L/ε²` и `n ≥ 4bL/ε` (L = ln(2m/α)) оба слагаемых границы
`√(2σ²L/n) + 2bL/n` не превосходят ε/2. -/
theorem eb_radius_le_of_n (sig b L n ε : ℝ) (hsig : 0 ≤ sig) (hb : 0 ≤ b) (hL : 0 ≤ L)
    (hn : 0 < n) (hε : 0 < ε) (h1 : 8 * sig ^ 2 * L / ε ^ 2 ≤ n)
    (h2 : 4 * b * L / ε ≤ n) :
    Real.sqrt (2 * sig ^ 2 * L / n) + 2 * b * L / n ≤ ε := by
  have hs : Real.sqrt (2 * sig ^ 2 * L / n) ≤ ε / 2 := by
    have hsq : Real.sqrt (2 * sig ^ 2 * L / n) ^ 2 = 2 * sig ^ 2 * L / n :=
      Real.sq_sqrt (by positivity)
    have hle : Real.sqrt (2 * sig ^ 2 * L / n) ≤ Real.sqrt ((ε / 2) ^ 2) :=
      (Real.le_sqrt (Real.sqrt_nonneg _) (sq_nonneg (ε / 2))).2 (by
        rw [hsq, show (ε / 2) ^ 2 = ε ^ 2 / 4 by ring, div_le_iff₀ hn]
        have := (div_le_iff₀ (sq_pos_of_pos hε)).1 h1
        nlinarith [mul_nonneg (sq_nonneg sig) hL])
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (show (0:ℝ) ≤ ε / 2 by linarith)] at hle
    nlinarith [sq_nonneg ε, h1]
  have hlin : 2 * b * L / n ≤ ε / 2 := by
    rw [div_le_iff₀ hn]
    have := (div_le_iff₀ hε).1 h2
    nlinarith
  linarith

/-- **Взвешенный Коши–Буняковский с разными весами** (adam_step_bound при β₁ ≠ β₂,
HAGI_v2 34f7a8c): для `a_k = (1−β₁)β₁^k`, `b_k = (1−β₂)β₂^k` (`b_k > 0`)
`(Σ a_k g_k)² ≤ (Σ a_k²/b_k)·(Σ b_k g_k²)`, причём `a_k²/b_k = D·r^k`,
`D = (1−β₁)²/(1−β₂)`, `r = β₁²/β₂`. -/
theorem weighted_cs_ratio (n : Type) [Fintype n] (a b g : n → ℝ) (hb : ∀ k, 0 < b k) :
    (∑ k, a k * g k) ^ 2 ≤ (∑ k, a k ^ 2 / b k) * ∑ k, b k * g k ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => a k / Real.sqrt (b k))
    (fun k => Real.sqrt (b k) * g k)
  have hs : ∀ k, Real.sqrt (b k) ^ 2 = b k := fun k => Real.sq_sqrt (hb k).le
  have e' : ∀ k, (a k / Real.sqrt (b k)) * (Real.sqrt (b k) * g k) = a k * g k := by
    intro k
    field_simp [Real.sqrt_ne_zero'.2 (hb k)]
    <;> ring
  have e2 : ∀ k, (a k / Real.sqrt (b k)) ^ 2 = a k ^ 2 / b k := by
    intro k
    rw [div_pow, Real.sq_sqrt (hb k).le]
  simp only [e', e2, mul_pow, hs] at h
  exact h

/-- Отношение весов: `(1−β₁)²β₁^{2k}/((1−β₂)β₂^k) = D·r^k`, `D = (1−β₁)²/(1−β₂)`, `r = β₁²/β₂`. -/
theorem adam_weight_ratio (β₁ β₂ : ℝ) (k : ℕ) (h₂ : β₂ ≠ 0) (h₂' : 1 - β₂ ≠ 0) :
    ((1 - β₁) * β₁ ^ k) ^ 2 / ((1 - β₂) * β₂ ^ k) =
      ((1 - β₁) ^ 2 / (1 - β₂)) * (β₁ ^ 2 / β₂) ^ k := by
  have h : (β₁ ^ k) ^ 2 = (β₁ ^ 2) ^ k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [mul_pow, h, div_pow, ← div_div]
  field_simp

/-- **Adam с общим весом Коши–Буняковского**: если `m² ≤ c·v` (`c ≥ 0`), то
`|upd| ≤ lr·√c·√(1−β₂^t)/(1−β₁^t)` — обобщение `adam_step_bound` (c = 1−β₁^t = 1−β₂^t). -/
theorem adam_step_bound_gen (m v β₁ β₂ lr ε c : ℝ) (t : ℕ) (hm : 0 ≤ v) (hε : 0 < ε)
    (h₁ : β₁ ^ (t + 1) < 1) (h₂ : β₂ ^ (t + 1) < 1) (hlr : 0 ≤ lr) (hc : 0 ≤ c)
    (hcs : m ^ 2 ≤ c * v) :
    |lr * (m / (1 - β₁ ^ (t + 1))) / (Real.sqrt (v / (1 - β₂ ^ (t + 1))) + ε)| ≤
      lr * Real.sqrt c * Real.sqrt (1 - β₂ ^ (t + 1)) / (1 - β₁ ^ (t + 1)) := by
  by_cases hc0 : c = 0
  · have h0 : m ^ 2 ≤ 0 := by rw [hc0] at hcs; simpa using hcs
    have hm0 : m = 0 := sq_eq_zero_iff.1 (le_antisymm h0 (sq_nonneg m))
    subst hm0; simp [hc0]
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hA : (0:ℝ) < 1 - β₁ ^ (t + 1) := sub_pos.2 h₁
    have hB : (0:ℝ) < 1 - β₂ ^ (t + 1) := sub_pos.2 h₂
    have hBs : (0:ℝ) < Real.sqrt (1 - β₂ ^ (t + 1)) := Real.sqrt_pos.2 hB
    have hcs' : m ^ 2 ≤ Real.sqrt c ^ 2 * v := by
      rw [Real.sq_sqrt hc]; exact hcs
    have hm2 : |m| ≤ Real.sqrt (Real.sqrt c ^ 2 * v) :=
      (Real.le_sqrt (abs_nonneg m) (mul_nonneg (sq_nonneg _) hm)).2 (by rw [sq_abs]; exact hcs')
    have hsplit : Real.sqrt (Real.sqrt c ^ 2 * v) = Real.sqrt c * Real.sqrt v := by
      rw [Real.sqrt_mul (sq_nonneg (Real.sqrt c)), Real.sqrt_sq (Real.sqrt_nonneg c)]
    rw [hsplit] at hm2
    have hden : (0:ℝ) < Real.sqrt (v / (1 - β₂ ^ (t + 1))) + ε := by positivity
    have hsqrt : Real.sqrt (v / (1 - β₂ ^ (t + 1))) = Real.sqrt v / Real.sqrt (1 - β₂ ^ (t + 1)) :=
      Real.sqrt_div hm _
    rw [abs_div, abs_mul, abs_of_nonneg hlr, abs_of_pos hden]
    rw [abs_div, abs_of_pos hA, hsqrt]
    have hs : Real.sqrt (1 - β₂ ^ (t + 1)) * (Real.sqrt v / Real.sqrt (1 - β₂ ^ (t + 1)) + ε) =
        Real.sqrt v + ε * Real.sqrt (1 - β₂ ^ (t + 1)) := by
      field_simp
    have hkey : |m| ≤ Real.sqrt c * (Real.sqrt v + ε * Real.sqrt (1 - β₂ ^ (t + 1))) := by
      nlinarith [mul_nonneg (Real.sqrt_nonneg c) (mul_nonneg hε.le hBs.le)]
    have hA0 : (0:ℝ) ≤ 1 - β₁ ^ (t + 1) := hA.le
    have hden' : (0:ℝ) < Real.sqrt v / Real.sqrt (1 - β₂ ^ (t + 1)) + ε := by positivity
    have hle : |m| / (Real.sqrt v / Real.sqrt (1 - β₂ ^ (t + 1)) + ε) ≤
        Real.sqrt c * Real.sqrt (1 - β₂ ^ (t + 1)) := by
      rw [div_le_iff₀ hden', mul_assoc, hs]
      convert hkey using 1 <;> ring
    have := mul_le_mul_of_nonneg_left hle hlr
    have e1 : lr * (|m| / (1 - β₁ ^ (t + 1))) / (Real.sqrt v / Real.sqrt (1 - β₂ ^ (t + 1)) + ε) =
        lr * (|m| / (Real.sqrt v / Real.sqrt (1 - β₂ ^ (t + 1)) + ε)) / (1 - β₁ ^ (t + 1)) := by
      field_simp
    rw [e1]
    calc lr * (|m| / (Real.sqrt v / Real.sqrt (1 - β₂ ^ (t + 1)) + ε)) / (1 - β₁ ^ (t + 1)) ≤
          (lr * (Real.sqrt c * Real.sqrt (1 - β₂ ^ (t + 1)))) / (1 - β₁ ^ (t + 1)) :=
        div_le_div_of_nonneg_right this hA0
      _ = lr * Real.sqrt c * Real.sqrt (1 - β₂ ^ (t + 1)) / (1 - β₁ ^ (t + 1)) := by ring

/-- **Adam при β₁ ≠ β₂** (HAGI_v2 34f7a8c): `m² ≤ D_t·v`, `D_t = D·Σ_{k≤t} r^k`,
`D = (1−β₁)²/(1−β₂)`, `r = β₁²/β₂`; замкнутая форма суммы. При β₁ = β₂: `D_t = 1−β^{t+1}`. -/
theorem adam_D_t_closed (β₁ β₂ : ℝ) (t : ℕ) (hr : β₁ ^ 2 / β₂ ≠ 1) :
    ∑ k ∈ Finset.range (t + 1), (β₁ ^ 2 / β₂) ^ k =
      (1 - (β₁ ^ 2 / β₂) ^ (t + 1)) / (1 - β₁ ^ 2 / β₂) := by
  rw [geom_sum_eq hr]
  have : 1 - β₁ ^ 2 / β₂ ≠ 0 := sub_ne_zero.2 (Ne.symm hr)
  field_simp
  ring

/-- **Секущая со стохастическим шумом (аудит HAGI_v2 (коммит bd1d474)).** `‖Δg‖ ≤ L‖Δθ‖ + 2σ`
(плавная часть по Липшицу, две шумовые части ≤ σ каждая) ⇒ секущая `‖Δg‖/‖Δθ‖ ≤ L + 2σ/‖Δθ‖`. -/
theorem secant_noise_bound (dg dθ L σ : ℝ) (hdθ : 0 < dθ)
    (hnoise : dg ≤ L * dθ + 2 * σ) (hσ : 0 ≤ σ) :
    dg / dθ ≤ L + 2 * σ / dθ := by
  rw [div_le_iff₀ hdθ, add_mul, div_mul_cancel₀ _ (ne_of_gt hdθ)]
  linarith [mul_le_mul_of_nonneg_right hσ hdθ.le]

/-- **Порог шага для секущей:** чтобы шумовая добавка не превышала `κ·L` (запас
сглаженности), достаточно `‖Δθ‖ ≥ 2σ/(κ·L)`. При `σ̂ = ‖Δg‖/√2` (16b) — это точная калибровка
`MUON_L_MIN_STEP`; занижение `σ̂` на 29 % (правило `/2`) уменьшает порог и пропускает шум в `L̂`. -/
theorem lmin_step_rule (σ κ L : ℝ) (hσ : 0 ≤ σ) (hκ : 0 < κ) (hL : 0 < L)
    (dθ : ℝ) (hdθ0 : 0 < dθ) (hdθ : 2 * σ / (κ * L) ≤ dθ) :
    2 * σ / dθ ≤ κ * L := by
  have hkL : 0 < κ * L := mul_pos hκ hL
  rw [div_le_iff₀ hkL] at hdθ
  rw [div_le_iff₀ hdθ0]
  nlinarith [mul_le_mul_of_nonneg_right hdθ hdθ0.le]

/-- **Нижняя оценка гладкости с поправкой на шум (weak spot «value of L for the trunk`).**
Для пары шагов с шумом `‖Δg‖² = ‖L-часть‖² + 2σ²` (два независимых шума): если гладкая часть
не превосходит `L·‖Δθ‖`, то `L² ≥ (‖Δg‖² − 2σ²)/‖Δθ‖²` — состоятельная нижняя оценка, тогда
как наивная `‖Δg‖²/‖Δθ‖²` завышает `L²` на `2σ²/‖Δθ‖²`. -/
theorem smoothness_lower_with_noise (dg dθ σ : ℝ) (hdθ : 0 < dθ) (hσ : 0 ≤ σ)
    (hnoise : 2 * σ ^ 2 ≤ dg ^ 2) :
    (dg ^ 2 - 2 * σ ^ 2) / dθ ^ 2 ≤ dg ^ 2 / dθ ^ 2 ∧ 0 ≤ (dg ^ 2 - 2 * σ ^ 2) / dθ ^ 2 := by
  have hθ2 : 0 < dθ ^ 2 := sq_pos_of_pos hdθ
  constructor
  · exact div_le_div_of_nonneg_right (sub_le_self _ (mul_nonneg (by norm_num) (sq_nonneg σ))) hθ2.le
  · exact div_nonneg (sub_nonneg.mpr hnoise) hθ2.le

/-- **Наивная секущая завышает L на шум:** при `‖Δg‖² = L²‖Δθ‖² + 2σ²` секущая
`‖Δg‖/‖Δθ‖ ≥ √2·σ/‖Δθ‖` растёт как `1/‖Δθ‖` при малых шагах («планка 2000») — это не
гладкость. Поправка: `√((‖Δg‖² − 2σ̂²)/‖Δθ‖²)` или пропуск пар с `‖Δθ‖ < 2σ̂/(κL)` (16b-доп). -/
theorem naive_secant_inflated_by_noise (L dg dθ σ : ℝ) (hdθ : 0 < dθ) (hσ : 0 < σ)
    (hdg : 0 ≤ dg) (hnoise : dg ^ 2 = L ^ 2 * dθ ^ 2 + 2 * σ ^ 2) :
    Real.sqrt 2 * σ / dθ ≤ dg / dθ := by
  have hsq : 0 ≤ Real.sqrt 2 * σ := by positivity
  have hs2 : (Real.sqrt 2 * σ) ^ 2 = 2 * σ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hkey : Real.sqrt 2 * σ ≤ dg := by
    apply (sq_le_sq₀ hsq hdg).1
    rw [hs2, hnoise]
    exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg L) (sq_nonneg dθ))
  exact (div_le_div_iff_of_pos_right hdθ).2 hkey


section DirectionalLipschitz

/-! **Однонаправленная оценка Липшица — только нижняя граница.** Для квадратичной
`f (x₁, x₂) = (λ₁x₁² + λ₂x₂²)/2` измеренная вдоль антиградиента «гладкость»
`ρ = (f(x − γg) − f(x) + γ‖g‖²)/(γ²‖g‖²)` есть число Рэлея `(λ₁g₁² + λ₂g₂²)/(g₁² + g₂²)`
и не превосходит `max λᵢ`; `L = ρ` занижает истинную гладкость `λ_max`, если градиент
не выровнен с top-собственным направлением (код `derived_lipschitz`: JVP по `D = −g`). -/

/-- **Шаг `γ = 1/ρ` расходится поперёк направления измерения.** Если `λ₂ > 2λ₁` и градиент
лежит на первой оси (`g = (g₁, 0)`, `g₁ ≠ 0`), измеренная гладкость `ρ = λ₁`, шаг `γ = 1/λ₁`,
и вторая координата `x₂ ≠ 0` умножается на `|1 − λ₂/λ₁| > 1` (расходимость поперёк). -/
theorem directional_step_diverges (lam1 lam2 g1 x2 : ℝ) (hl1 : 0 < lam1) (hl2 : 2 * lam1 < lam2)
    (hg1 : g1 ≠ 0) (hx2 : x2 ≠ 0) :
    |1 - lam2 / lam1| * |x2| > |x2| := by
  have hr : 2 < lam2 / lam1 := (lt_div_iff₀ hl1).2 (by linarith)
  have hratio : 1 < |1 - lam2 / lam1| := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hpos : 0 < |x2| := abs_pos.mpr hx2
  exact (lt_mul_iff_one_lt_left hpos).2 hratio

/-- **Однонаправленная `ρ` может занижать `L` произвольно сильно:** при `λ₂ = K·λ₁`
  `ρ/λ_max = 1/K` для градиента вдоль первой оси. -/
theorem directional_rho_ratio (lam1 lam2 K : ℝ) (hl1 : 0 < lam1) (hK : 1 < K)
    (hlam2 : lam2 = K * lam1) :
    lam1 / lam2 = 1 / K := by
  rw [hlam2]; field_simp

end DirectionalLipschitz

open scoped Matrix in
/-- Скалярное произведение образов через ортонормированный базис: `⟨U c, U y⟩ = ⟨c, y⟩`. -/
theorem dot_mulVec_orth {m k : Type} [Fintype m] [Fintype k] [DecidableEq k] (U : Matrix m k ℝ)
    (hU : Matrix.transpose U * U = 1) (c y : k → ℝ) :
    (U *ᵥ c) ⬝ᵥ (U *ᵥ y) = c ⬝ᵥ y := by
  rw [Hagi.External.MemT.mulVec_dotProduct' U c (U *ᵥ y),
    Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

open scoped Matrix in
/-- **Шаги вне защиты не трогают защищённое подпространство** (TO-CODE 21zy). Для
ортонормированного базиса `U` (`UᵀU = I`) шаг `s = g − U (Uᵀ g)` (проекция `_proj_out`
на дополнение `span U`) ортогонален каждому `u` из `span U`. Следствие для кода: сколько бы
раз домен ни перечитывался, параметр вдоль защищённого направления не сдвинется —
«пропущенная» закономерность внутри `span U` недостижима ни числом повторений;
достижимая доля градиента и есть `h d = ‖s‖/‖g‖` из 21zy. -/
theorem proj_step_orth_complement {m k : Type} [Fintype m] [Fintype k] [DecidableEq k]
    (U : Matrix m k ℝ)
    (hU : Matrix.transpose U * U = 1) (g : m → ℝ) (c : k → ℝ) :
    (U *ᵥ c) ⬝ᵥ (g - U *ᵥ (Matrix.transpose U *ᵥ g)) = 0 := by
  rw [dotProduct_sub, Hagi.External.MemT.mulVec_dotProduct' U c g,
    dot_mulVec_orth U hU c (Matrix.transpose U *ᵥ g), sub_self]

open scoped Matrix in
/-- **Энергетическое разложение градиента** (TO-CODE 21zy):
`‖g‖² = ‖U Uᵀ g‖² + ‖g − U Uᵀ g‖²` — доля градиента внутри защиты и доля вне неё
в сумме дают весь градиент. -/
theorem proj_energy_split {m k : Type} [Fintype m] [Fintype k] [DecidableEq k] (U : Matrix m k ℝ)
    (hU : Matrix.transpose U * U = 1) (g : m → ℝ) :
    g ⬝ᵥ g = (U *ᵥ (Matrix.transpose U *ᵥ g)) ⬝ᵥ (U *ᵥ (Matrix.transpose U *ᵥ g)) +
      (g - U *ᵥ (Matrix.transpose U *ᵥ g)) ⬝ᵥ (g - U *ᵥ (Matrix.transpose U *ᵥ g)) := by
  have h2 : (U *ᵥ (Matrix.transpose U *ᵥ g)) ⬝ᵥ (U *ᵥ (Matrix.transpose U *ᵥ g)) =
      g ⬝ᵥ (U *ᵥ (Matrix.transpose U *ᵥ g)) := by
    rw [dot_mulVec_orth U hU, dotProduct_comm g (U *ᵥ (Matrix.transpose U *ᵥ g)),
      ← Hagi.External.MemT.mulVec_dotProduct' U (Matrix.transpose U *ᵥ g) g]
  have h := proj_step_orth_complement U hU g (Matrix.transpose U *ᵥ g)
  rw [dotProduct_sub, h2] at h
  simp only [sub_dotProduct, dotProduct_sub]
  linarith

/-! ### Завышенный gain: критическое смещение -/
/-- Нижняя граница убывания при шаге `η = c_eff/L` с завышенным gain (`c_eff = c + d`,
истинный gain `c`): `(c+d)(c−d)·‖Δ‖²/(2L)`. -/
theorem descent_lower_biased_gain (c d L dn2 : ℝ) (hc : 0 < c) (hL : 0 < L) (hdn : 0 ≤ dn2) :
    ((c + d) / L) * dn2 * (c - ((c + d) / L) * L / 2) = (c + d) * (c - d) * dn2 / (2 * L) := by
  field_simp
  ring
/-- **Истинное убывание при половинном шаге.** Клип `η = (c + d)/(2L)` (запас ×2 к `c_eff/L̂`),
где `c_eff = c + d` — gain, измеренный на своём батче со смещением `d`, а `c` — истинный gain.
Истинное убывание `η·(c − ηL/2)` равно `(c + d)(3c − d)/(8L)`. -/
theorem descent_true_half_step (c d L : ℝ) (hL : L ≠ 0) :
    ((c + d) / (2 * L)) * (c - ((c + d) / (2 * L)) * L / 2) = (c + d) * (3 * c - d) / (8 * L) := by
  field_simp
  ring
/-- **Половинный шаг устойчив к смещению gain.** При любом смещении `0 ≤ d ≤ c` истинное
убывание не меньше `¾` гарантии `precond_descent` (`c²/(2L)`), тогда как клип без запаса при
`d = c` даёт нуль (`no_descent_guarantee_of_bias`). -/
theorem half_step_robust_to_bias (c d L : ℝ) (hc : 0 < c) (hL : 0 < L) (hd0 : 0 ≤ d) (hd : d ≤ c) :
    (3 / 4) * (c ^ 2 / (2 * L)) ≤ (c + d) * (3 * c - d) / (8 * L) := by
  have hL8 : (0 : ℝ) < 8 * L := by positivity
  rw [le_div_iff₀ hL8]
  field_simp
  nlinarith [mul_nonneg hd0 (sub_nonneg.mpr hd), mul_pos hc hc]

/-- **Матричная (суммарная) версия `momentum_gain_kappa`** — как в коде: условие сброса
проверяется по сумме `(buf·g).sum()` и `(g·g).sum()`; граница gain переносится на сумму. -/
theorem momentum_gain_kappa_sum (n : ℕ) (g buf : Fin n → ℝ) (μ κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hcoh : -(1 - κ) * (∑ i, g i ^ 2) ≤ μ * ∑ i, (buf i * g i)) :
    κ * (∑ i, g i ^ 2) ≤ ∑ i, (g i + μ * buf i) * g i := by
  have hexp : ∑ i, (g i + μ * buf i) * g i = (∑ i, g i ^ 2) + μ * ∑ i, (buf i * g i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [hexp]
  nlinarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (g i))]

/-- **Критическое смещение.** При `d ≥ c` (завышенный gain вдвое и больше истинного) нижняя
граница убывания неположительна: гарантии спуска нет. -/
theorem no_descent_guarantee_of_bias (c d L dn2 : ℝ) (hc : 0 < c) (hL : 0 < L)
    (hdn : 0 ≤ dn2) (hd0 : 0 ≤ d) (hd : c ≤ d) :
    ((c + d) / L) * dn2 * (c - ((c + d) / L) * L / 2) ≤ 0 := by
  rw [descent_lower_biased_gain c d L dn2 hc hL hdn]
  have h1 : 0 ≤ (c + d) * dn2 / (2 * L) := by positivity
  have h2 : c - d ≤ 0 := by linarith
  have hE : (c + d) * (c - d) * dn2 / (2 * L) = ((c + d) * dn2 / (2 * L)) * (c - d) := by
    field_simp
  rw [hE]
  exact mul_nonpos_of_nonneg_of_nonpos h1 h2
end Hagi.Optimization.MuonEpsGain
