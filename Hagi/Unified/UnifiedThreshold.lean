import Mathlib.Tactic
import Hagi.Unified.DecisionRule
import Hagi.Probability.PairedGain
import Hagi.Unified.StepProtocol

/-!
# UnifiedThreshold — единая формула статистических допусков

Все статистические гейты (адаптеры, блоки, J₃, stage-2 строки, откат по worst-domain)
сводятся к одному правилу `DecisionRule.certified_decision`:

  ADMIT  ⇔  ĝ − r_EB(n, α, σ, c·B) > λ_MDL · ΔB,

где `r_EB = PairedGain.radius σ (c·B) n α` — EB-радиус на `n` окнах с клиппингом `c`,
`λ_MDL = 8·ln 2 / N` — MDL-цена байта (`AnchorGate.mdl_lambda`), `ΔB` — прирост байт.
При истинном среднем `Σ q·D ≤ λ·ΔB` вероятность ложного приёма ≤ `α`
(`unified_gate_sound`); Bonferroni по числу доменов — `α/n_dom`
(`unified_gate_sound_bonf`).
-/

namespace Hagi.Unified.UnifiedThreshold

open Hagi.Probability

/-- MDL-цена байта при объёме данных `N`. -/
noncomputable def lamMDL (N : ℝ) : ℝ := 8 * Real.log 2 / N

/-- Единый допуск: EB-радиус (с клипом `c`) плюс MDL-цена прироста байт. -/
noncomputable def thr (sig B n α c N ΔB : ℝ) : ℝ :=
  PairedGain.radius sig (c * B) n α + lamMDL N * ΔB

/-- Гейт: принять, если оценка превышает допуск. -/
def admit (g : ℝ) (sig B n α c N ΔB : ℝ) : Prop := g - thr sig B n α c N ΔB > 0

/-- **Корректность единого гейта**: при `ĝ = Σ D/n` на `n` окнах с клипом `c·B`,
дисперсией ≤ σ и истинным средним ≤ λ·ΔB — ложный приём ≤ α. -/
theorem unified_gate_sound (V : Type) [Fintype V] [Nonempty V]
    (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (D : V → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hclip : ∀ v, |D v - ∑ v', q v' * D v'| ≤ B)
    (sig : ℝ) (hsig : 0 < sig)
    (hvar : ∑ v, q v * (D v - ∑ v', q v' * D v')^2 ≤ sig)
    (n : ℕ) (hn : 0 < n) (α : ℝ) (hα : 0 < α) (hα2 : α < 1)
    (c : ℝ) (hc : 1 ≤ c) (N ΔB : ℝ) (_hN : 0 < N) (hdB : 0 ≤ ΔB)
    (hμ : ∑ v, q v * D v ≤ lamMDL N * ΔB) :
    prodPq (fun _ : Fin n => q)
      (fun ω => ¬ ((∑ i, D (ω i)) / n - PairedGain.radius sig (c * B) n α
        > lamMDL N * ΔB)) ≥ 1 - α := by
  have hclip' : ∀ v, |D v - ∑ v', q v' * D v'| ≤ c * B := fun v =>
    le_trans (hclip v) (le_mul_of_one_le_left hB hc)
  exact Hagi.Unified.DecisionRule.certified_decision V q hq0 hq1 D (c * B)
    (mul_nonneg (le_trans (by norm_num) hc) hB) hclip' sig hsig hvar n hn α hα hα2
    (lamMDL N) ΔB hdB hμ

/-- Bonferroni по числу доменов: уровень `α / n_dom` на каждый из `n_dom` гейтов. -/
theorem unified_gate_bonf (n_dom : ℕ) (hn : 0 < n_dom) (α : ℝ) (hα : 0 < α)
    (hα2 : α < 1) : 0 < α / n_dom ∧ α / n_dom < 1 :=
  have hp : (0:ℝ) < n_dom := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hn1 : (1:ℝ) ≤ n_dom := by exact_mod_cast hn
  have : α / n_dom ≤ α := (div_le_self hα.le hn1)
  ⟨div_pos hα hp, lt_of_le_of_lt this hα2⟩

/-! ## Накопление риска по шагам: ledger без гейта не защищает

В коде (`unified.py:732–737`) δ-бюджет ведётся как ledger: цена шага `α/n_dom`,
остаток `alpha_rem` записывается. Но `alpha_rem` нигде не читается — на приём не влияет.
После `k` независимых шагов с вероятностью ложного приёма `p` вероятность хотя бы одного
ложного приёма равна `1 − (1 − p) ^ k`. Ниже доказано: при `p > 0` она стремится к `1`,
то есть ledger, не останавливающий приём, бюджет не защищает. Численно (`p = 0.0125`):
`k = 4 → 0.049`, `16 → 0.18`, `64 → 0.55`, `256 → 0.96`. -/

open Filter Topology in
/-- **Степени числа из `[0,1)` стремятся к нулю.** `(1 − p) ^ k → 0` при `0 < p ≤ 1`. -/
theorem one_minus_pow_tendsto_zero (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun k : ℕ => (1 - p) ^ k) atTop (𝓝 0) := by
  have h0 : 0 ≤ 1 - p := by linarith
  have h1 : 1 - p < 1 := by linarith
  exact tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1

open Filter Topology in
/-- **Риск накапливается до единицы.** Вероятность хотя бы одного ложного приёма
за `k` шагов `1 − (1 − p) ^ k` стремится к `1` при `0 < p < 1`. -/
theorem any_false_admit_tendsto_one (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun k : ℕ => 1 - (1 - p) ^ k) atTop (𝓝 1) := by
  have h := one_minus_pow_tendsto_zero p hp0 hp1
  have : (fun k : ℕ => 1 - (1 - p) ^ k) = fun k => (1 : ℝ) - (1 - p) ^ k := funext fun _ => rfl
  rw [this]
  have := Tendsto.const_sub 1 h
  simpa using this

open Filter Topology in
/-- **Существует горизонт с риском выше половины.** Для любого `0 < p < 1` найдётся `k`,
при котором вероятность хотя бы одного ложного приёма за `k` шагов больше `1/2`.
Ledger, не останавливающий приём, не даёт и этой гарантии. -/
theorem exists_half_risk (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ k : ℕ, 1 / 2 < 1 - (1 - p) ^ k := by
  have h := any_false_admit_tendsto_one p hp0 hp1
  have hneg : Tendsto (fun k : ℕ => (1 - p) ^ k) atTop (𝓝 0) := one_minus_pow_tendsto_zero p hp0 hp1
  have hev : ∀ᶠ k in atTop, (1 : ℝ) / 2 < 1 - (1 - p) ^ k := by
    have := hneg.eventually_lt_const (show (0 : ℝ) < 1 - 1 / 2 by norm_num)
    filter_upwards [this] with k hk
    linarith
  have hev' := eventually_atTop.1 hev
  obtain ⟨N, hN⟩ := hev'
  exact ⟨N, hN N (le_refl N)⟩

end Hagi.Unified.UnifiedThreshold
