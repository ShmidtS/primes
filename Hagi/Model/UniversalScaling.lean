import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# UniversalScaling — universal scaling law (arXiv:2611.35517v1): срезы траектории и Φ

Соотношение (3.1): `L_{T,N}(xT+(1−x)T_off) = (1−Φ(x))·L_off + Φ(x)·(L* + α·C^β)`,
где `Φ` — универсальная траектория, `C = 6·B·N·T`. Формализованы алгебраические
и аналитические ядра без эмпирических посылок:
* `universal_slice_same_exponent` — каждый срез `x` имеет вид
  `L(x) = L*_x + (α·Φ(x))·C^β`: показатель `β` один и тот же для всех `x`,
  меняются только амплитуда `α·Φ(x)` и пол `L*_x` (§3.1);
* `universal_end_point` — при `x = 1` и `Φ(1) = 1` получаем концевой закон `L* + α·C^β`;
* `tpp_body_ratio_invariant` — `TPP_body/TPP_active = 1 + stale/active`: если отношение
  stale/active не зависит от масштаба, фиксированное `TPP_active` ⇔ фиксированное
  `TPP_body` (§4.1);
* `phiLinear` — замкнутая форма (2.5) для линейного расписания `s(x) = 1 − x`
  (`∫₀ˣ s = x − x²/2`, дискретный аналог — в `LastIterateConvex.sufSum_linSched`);
* `phiLinear_antitone`, `phiLinear_ge_one` — при `A, R ≥ 0`, `Q > 0` числитель
  убывает по `x ∈ [0,1]`, поэтому `Φ(x) ≥ Φ(1) = 1`, т.е. область значений `[1, ∞)`
  выводится, а не постулируется.
-/

set_option relaxedAutoImplicit false

namespace Hagi.Model.UniversalScaling

/-- Срез траектории в точке `x` по (3.1). -/
noncomputable def slice (phi : ℝ → ℝ) (Loff Lstar alpha beta C : ℝ) (x : ℝ) : ℝ :=
  (1 - phi x) * Loff + phi x * (Lstar + alpha * C ^ beta)

/-- **Один и тот же показатель для всех срезов**: `L(x) = [(1−Φ)·L_off + Φ·L*] + (α·Φ(x))·C^β`. -/
theorem universal_slice_same_exponent (phi : ℝ → ℝ) (Loff Lstar alpha beta C : ℝ) (x : ℝ) :
    slice phi Loff Lstar alpha beta C x
      = ((1 - phi x) * Loff + phi x * Lstar) + (alpha * phi x) * C ^ beta := by
  unfold slice
  ring

/-- **Концевой закон — срез `x = 1`** при `Φ(1) = 1`. -/
theorem universal_end_point (phi : ℝ → ℝ) (Loff Lstar alpha beta C : ℝ) (h1 : phi 1 = 1) :
    slice phi Loff Lstar alpha beta C 1 = Lstar + alpha * C ^ beta := by
  unfold slice
  rw [h1]
  ring

/-- **Отношение `TPP_body/TPP_active` инвариантно** по масштабу, если отношение
объёма stale-параметров к active-параметрам фиксировано. -/
theorem tpp_body_ratio_invariant (active stale : ℝ) (hact : 0 < active) (hst : 0 ≤ stale) :
    (active + stale) / active = 1 + stale / active := by
  field_simp

/-- Линейное расписание `s(x) = 1 − x`. -/
noncomputable def linS (x : ℝ) : ℝ := 1 - x

/-- Замкнутая форма (2.5) с линейным расписанием: `Φ = num(x)/num(1)`. -/
noncomputable def phiNum (A R Q x : ℝ) : ℝ :=
  A + 1 / ((x - x ^ 2 / 2) + Q) + R * linS x

noncomputable def phiLinear (A R Q : ℝ) (x : ℝ) : ℝ := phiNum A R Q x / phiNum A R Q 1

theorem phiLinear_num_eq (A R Q x : ℝ) : phiLinear A R Q x = phiNum A R Q x / phiNum A R Q 1 := rfl

/-- `g(x) = x − x²/2` не убывает на `[0,1]`: `b − a ≥ (b² − a²)/2` при `a + b ≤ 2`. -/
theorem sub_half_sq_mono {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    a - a ^ 2 / 2 ≤ b - b ^ 2 / 2 := by
  have ha' := ha
  have h1 : (b - a) * (1 - (a + b) / 2) ≥ 0 := mul_nonneg (sub_nonneg.mpr hab) (by linarith)
  nlinarith [h1]

theorem sub_half_sq_pos {a : ℝ} (ha : 0 ≤ a) (hab : a ≤ 1) (hQ : 0 < Q) : 0 < a - a ^ 2 / 2 + Q := by
  have : a - a ^ 2 / 2 ≥ 0 := by nlinarith [sq_nonneg (a - 1), sq_nonneg a]
  linarith

/-- Числитель не возрастает на `[0,1]` (чистая алгебра, без производных). -/
theorem phiLinear_num_antitone (A R Q : ℝ) (hR : 0 ≤ R) (hQ : 0 < Q) :
    AntitoneOn (phiNum A R Q) (Set.Icc 0 1) := by
  intro a ha b hb hab
  unfold phiNum linS
  have hpos_a : (0 : ℝ) < a - a ^ 2 / 2 + Q := sub_half_sq_pos ha.1 ha.2 hQ
  have hpos_b : (0 : ℝ) < b - b ^ 2 / 2 + Q := sub_half_sq_pos hb.1 hb.2 hQ
  have h1 : a - a ^ 2 / 2 + Q ≤ b - b ^ 2 / 2 + Q := by
    have h := sub_half_sq_mono ha.1 hb.2 hab
    linarith
  have hinv : 1 / (b - b ^ 2 / 2 + Q) ≤ 1 / (a - a ^ 2 / 2 + Q) :=
    one_div_le_one_div_of_le hpos_a h1
  have h2 : R * (1 - b) ≤ R * (1 - a) := mul_le_mul_of_nonneg_left (by linarith [hab]) hR
  have hinv' : A + 1 / (b - b ^ 2 / 2 + Q) ≤ A + 1 / (a - a ^ 2 / 2 + Q) :=
    add_le_add_right hinv A
  exact add_le_add hinv' h2

/-- `Φ(1) = 1`. -/
theorem phiLinear_one (A R Q : ℝ) (hden : phiNum A R Q 1 ≠ 0) : phiLinear A R Q 1 = 1 :=
  div_self hden

/-- **`Φ(x) ≥ 1` на `[0,1]`** — область значений `[1, ∞)` выведена, а не постулирована. -/
theorem phiLinear_ge_one (A R Q : ℝ) (hR : 0 ≤ R) (hQ : 0 < Q)
    (hden : 0 < phiNum A R Q 1) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    1 ≤ phiLinear A R Q x := by
  have hanti := phiLinear_num_antitone A R Q hR hQ
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := by simp
  have hle : phiNum A R Q 1 ≤ phiNum A R Q x := hanti hx h1 hx.2
  unfold phiLinear
  exact (le_div_iff₀ hden).mpr (by simpa using hle)

/-- `Φ` не возрастает по `x`: нормированная траектория убывает вместе с ошибкой. -/
theorem phiLinear_antitone (A R Q : ℝ) (hR : 0 ≤ R) (hQ : 0 < Q)
    (hden : 0 < phiNum A R Q 1) :
    AntitoneOn (phiLinear A R Q) (Set.Icc 0 1) := by
  intro a ha b hb hab
  unfold phiLinear
  exact div_le_div_of_nonneg_right (phiLinear_num_antitone A R Q hR hQ ha hb hab) hden.le

end Hagi.Model.UniversalScaling
