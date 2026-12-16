/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Hagi.Probability.PairedGain

/-!
# DecisionRule — одно правило для всех порогов

Каждая константа-порог в HAGI (MIN_GAIN, SE_MULT, MIN_WINDOWS, λ, θ) — частный
случай одного сравнения: измеренный выигрыш минус его радиус больше цены байт.
Какая константа выводится и какая остаётся честным пробелом — см. ALGORITHMS.md § 28.
-/

namespace Hagi.Unified.DecisionRule
open Hagi.Probability.PairedGain
/-- Единое правило решения: действие с измеренным выигрышем `ĝ` и ценой байт `λ·ΔB`
сертифицируется, когда `ĝ − radius(n, α) > λ·ΔB`; тогда вероятность ложного
сертифицирования (истинный выигрыш не больше цены) ≤ α. Все гейты HAGI — частные
случаи: приём адаптера/блока (ΔB = 0, `ĝ` = парный выигрыш), откат по наихудшему
домену (с Bonferroni α/16), вторая стадия строк (ΔB = байты строк, `ĝ` из
δ-кривой), MDL (λ = 8·ln 2 / N, `AnchorGate.mdl_lambda`). Порог в правиле — не
константа, а радиус; число окон — не константа, а `n*(ε) = ⌈1/rootT²⌉`. -/
theorem certified_decision (V : Type) [Fintype V] [Nonempty V] (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (D : V → ℝ) (b : ℝ) (hb : 0 ≤ b) (hbnd : ∀ v, |D v - ∑ v', q v' * D v'| ≤ b)
    (sig : ℝ) (hsig : 0 < sig) (hvar : ∑ v, q v * (D v - ∑ v', q v' * D v')^2 ≤ sig)
    (n : ℕ) (hn : 0 < n) (α : ℝ) (hα : 0 < α) (hα2 : α < 1) (lam dB : ℝ) (_hdB : 0 ≤ dB)
    (hμ : ∑ v, q v * D v ≤ lam * dB) :
    prodPq (fun _ : Fin n => q)
      (fun ω => ¬ ((∑ i, D (ω i)) / n - radius sig b n α > lam * dB)) ≥ 1 - α :=
  admit_false_le_shifted q hq0 hq1 D b hb hbnd sig hsig hvar n hn α hα hα2 (lam * dB) hμ

/-- Пол выигрыша `floor` при цене байт `ΔB` — это MDL-цена (`AnchorGate.mdl_lambda`,
`λ_b = 8·ln 2 / N`) при **эффективном** объёме данных `N_eff = 8·ln 2·ΔB/floor`:
HAGI_v2 2b63d81 (`ADAPTER_MIN_GAIN = 0.005`, адаптер 384 байта) кодирует
`N_eff = 425 кБ` — в 183 раза меньше книги 78 МБ, т.е. вечные байты адаптера стоят
в 183 раза дороже MDL. Пол не выводится из радиуса (при 4096 окнах радиус 0.099
решает раньше); он выводится из того, *сколько* данных адаптер должен окупить. -/
theorem floor_as_effective_data (dB floor : ℝ) (hdB : 0 < dB) (hfloor : 0 < floor)
    (N_eff : ℝ) (hN : N_eff = 8 * Real.log 2 * dB / floor) :
    floor = (8 * Real.log 2 / N_eff) * dB := by
  rw [hN]; field_simp

/-- Пол выигрыша как горизонт окупаемости: `floor = 8·ln 2·ΔB / (T_pay·N_intake)` —
MDL-цена `ΔB` вечных байт, размазанная по `T_pay` приёмам данных по `N_intake` байт.
HAGI_v2 de9f7b5: `ADAPTER_MIN_GAIN = 0.005` при `ΔB = 384` Б — это `T_pay = 2`
приёма (`N_eff = 426 кБ`). Единственный свободный выбор — `T_pay`; всё остальное
выводится (`AnchorGate.mdl_lambda`). -/
theorem floor_of_horizon (dB N_intake floor : ℝ) (hdB : 0 < dB) (hN : 0 < N_intake)
    (T_pay : ℝ) (hT : 0 < T_pay) (h : floor = 8 * Real.log 2 * dB / (T_pay * N_intake)) :
    floor = (8 * Real.log 2 / (T_pay * N_intake)) * dB := by
  rw [h]; field_simp

/-- Окупается ли квантование (42) по MDL при положительной плате `ΔCE > 0`:
дешевле ⟺ `ΔCE < λ_b·ΔB`, `λ_b = 8·ln 2/N` (`AnchorGate.mdl_lambda`), т.е.
`N < N* = 8·ln 2·ΔB/ΔCE`. Для 4-бит на toy: `ΔCE = 0.036 nat`, `ΔB = 74 322 Б`
⇒ `N* ≈ 11.4 МБ`; книга 78 МБ — квантование модели по MDL **не окупается**
(экономия 5e-3 nat против потери 0.036). Оно оправдано не MDL, а ограничением
объёма (определение `Pareto` по осям obj/risk/bytes; содержательная Парето-точка — `IdealModel4.designopt_rank_is_pareto4`) — другое условие, его
надо задавать явно. -/
theorem quant_pays_iff (N dCE dB : ℝ) (hN : 0 < N) (_hdB : 0 < dB) (hdCE : 0 < dCE) :
    dCE < (8 * Real.log 2 / N) * dB ↔ N < 8 * Real.log 2 * dB / dCE := by
  have e : (8 * Real.log 2 / N) * dB = (8 * Real.log 2 * dB) / N := by rw [div_eq_mul_inv]; ring
  rw [e]
  constructor
  · intro h
    apply (lt_div_iff₀ hdCE).mpr
    have h1 := (lt_div_iff₀ hN).mp h
    nlinarith
  · intro h
    apply (lt_div_iff₀ hN).mpr
    have h1 := (lt_div_iff₀ hdCE).mp h
    nlinarith
/-- Книга больше `N*` ⟹ квантование модели по MDL не окупается: `λ_b·ΔB ≤ ΔCE`. -/
theorem quant_not_pays_of_large_book (N dCE dB : ℝ) (hN : 0 < N) (hdB : 0 < dB) (hdCE : 0 < dCE)
    (h : 8 * Real.log 2 * dB / dCE ≤ N) : (8 * Real.log 2 / N) * dB ≤ dCE :=
  not_lt.mp ((quant_pays_iff N dCE dB hN hdB hdCE).not.mpr (not_lt.mpr h))

end Hagi.Unified.DecisionRule
