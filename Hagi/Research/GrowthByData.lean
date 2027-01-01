/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Research.Takeoff
import Hagi.Probability.PairedGain
import Hagi.Probability.GibbsThermo

/-! ## Рост по данным: длинные домены с выигрышем дают линейный рост, короткие — остановку -/

open scoped BigOperators
open Hagi.Probability.PairedGain

namespace Hagi

/-- Правило допуска кода (paired_gain_lcb (код HAGI_v2, trunk_ops.py)): на шаге `t` блок добавляется (`a t = 1`)
тогда и только тогда, когда EB-радиус меньше наблюдаемого запаса `g t − g₀`
(`g t` — парный выигрыш CE «до − после», `g₀` — цена блока, `n t` — число окон домена),
иначе `a t = 0`. -/
def AdmissionRule (a g : ℕ → ℝ) (n : ℕ → ℕ) (sig b α g₀ : ℝ) : Prop :=
  ∀ t, a t = if radius sig b (n t) α < g t - g₀ then 1 else 0

/-- **Достаточно длинный домен с выигрышем допускается.** Если `n t ≥ N`, где `N` —
порог из `radius_eventually_le` (радиус не больше `ε` на всех доменах длины ≥ `N`),
и запас `g t − g₀` больше `ε`, то по правилу допуска блок добавляется: `a t = 1`. -/
theorem admitted_of_long_domain (a g : ℕ → ℝ) (n : ℕ → ℕ) (sig b α g₀ ε : ℝ) (N : ℕ)
    (hrule : AdmissionRule a g n sig b α g₀)
    (hrad : ∀ m : ℕ, N ≤ m → radius sig b m α ≤ ε)
    (t : ℕ) (hN : N ≤ n t) (hgain : ε < g t - g₀) :
    a t = 1 := by
  rw [hrule t, if_pos (lt_of_le_of_lt (hrad (n t) hN) hgain)]

/-- **Короткий домен не допускается.** Если число окон домена не больше `M`, а радиус
на `M` окнах не меньше запаса `g t − g₀`, то блок не добавляется. Радиус убывает по `n`
(`radius_anti`), значит у короткого домена радиус не меньше, чем на `M` окнах:
малые данные не дают роста независимо от выигрыша. -/
theorem not_admitted_short_domain (a g : ℕ → ℝ) (n : ℕ → ℕ) (sig b α g₀ : ℝ) (M : ℕ)
    (hα : 0 < α) (hα2 : α < 1) (hsig : 0 ≤ sig) (hb : 0 ≤ b)
    (hrule : AdmissionRule a g n sig b α g₀)
    (t : ℕ) (hn : 0 < n t) (hshort : n t ≤ M)
    (hbig : g t - g₀ ≤ radius sig b M α) :
    a t = 0 := by
  have hle : radius sig b M α ≤ radius sig b (n t) α :=
    radius_anti sig b α hα hα2 (n t) M hn hshort hsig hb
  rw [hrule t, if_neg (by linarith)]

/-- **Линейный рост по данным.** При блочном росте без удалений (`r = 0`), правиле допуска
и доменах длины не меньше `N` с запасом больше `ε` — каждый шаг добавляет блок, и за `T`
шагов ёмкость равна `C 0 + Δ·T`: рост строго линейный с максимальной скоростью. Это первый
закон, связывающий данные (длину доменов) с ростом модели в HAGI_v2. -/
theorem growth_linear_on_long_domains (C a g : ℕ → ℝ) (n : ℕ → ℕ)
    (Δ sig b α g₀ ε : ℝ) (N : ℕ)
    (hrule : AdmissionRule a g n sig b α g₀)
    (hrad : ∀ m : ℕ, N ≤ m → radius sig b m α ≤ ε)
    (hgrow : BlockGrowth C Δ a (fun _ => 0))
    (hdomains : ∀ t, N ≤ n t ∧ ε < g t - g₀)
    (T : ℕ) :
    C T = C 0 + Δ * T := by
  have ha : ∀ t, a t = 1 := by
    intro t
    obtain ⟨h1, h2⟩ := hdomains t
    exact admitted_of_long_domain a g n sig b α g₀ ε N hrule hrad t h1 h2
  rw [block_growth_telescope C Δ a (fun _ => 0) hgrow T]
  have hs : ∑ t ∈ Finset.range T, a t = T := by
    induction T with
    | zero => simp
    | succ T ih =>
        rw [Finset.sum_range_succ, ih]
        simp [ha T]
  rw [hs]
  simp

/-- **Остановка роста на коротких доменах.** При блочном росте без удалений, если каждый
домен не длиннее `M` окон и его запас не больше радиуса на `M` окнах, то за `T` шагов
ёмкость не меняется: `C T = C 0`. -/
theorem growth_stalls_on_short_domains (C a g : ℕ → ℝ) (n : ℕ → ℕ)
    (Δ sig b α g₀ : ℝ) (M : ℕ)
    (hα : 0 < α) (hα2 : α < 1) (hsig : 0 ≤ sig) (hb : 0 ≤ b)
    (hrule : AdmissionRule a g n sig b α g₀)
    (hgrow : BlockGrowth C Δ a (fun _ => 0))
    (hshort : ∀ t, 0 < n t ∧ n t ≤ M)
    (hbig : ∀ t, g t - g₀ ≤ radius sig b M α)
    (T : ℕ) :
    C T = C 0 := by
  have ha : ∀ t, a t = 0 := by
    intro t
    obtain ⟨h1, h2⟩ := hshort t
    exact not_admitted_short_domain a g n sig b α g₀ M hα hα2 hsig hb hrule t h1 h2 (hbig t)
  rw [block_growth_telescope C Δ a (fun _ => 0) hgrow T]
  have hs : ∑ t ∈ Finset.range T, a t = 0 := by
    simp [ha]
  rw [hs]
  simp

/-! ## Радиус кода не меньше Lean-радиуса: формальная граница оптимистична -/

/-- Радиус кода (paired_margin_eb_clipped в HAGI_v2, `trunk_ops.py:160`):
`√(2σL/n) + 14·b·L/(3(n−1))`, где `L = ln(2/α)`, `b = 2c`. Отличается от `radius`
в `PairedGain.lean` только аддитивным членом: `2b·L/n` в Lean против `14·b·L/(3(n−1))`. -/
noncomputable def radiusCode (sig b : ℝ) (n : ℕ) (α : ℝ) : ℝ :=
  Real.sqrt (2 * sig * Real.log (2 / α) / n) + 14 * b * Real.log (2 / α) / (3 * (n - 1))

/-- **Lean-радиус не превосходит радиус кода.** При `n ≥ 2`, `b ≥ 0`, `0 < α < 1`: формальная
граница `radius` оптимистична относительно кода — она не больше настоящей. Числа: при
`σ² = 0.25`, `c = 1`, `α = 0.05` код/Lean = 2.1 (n = 16) … 1.1 (n = 16384). Значит перенос
утверждений о допуске с Lean на код идёт только в консервативную сторону. -/
theorem radius_le_radiusCode (sig b α : ℝ) (hb : 0 ≤ b) (n : ℕ) (hn : 2 ≤ n)
    (hα : 0 < α) (hα2 : α < 1) :
    radius sig b n α ≤ radiusCode sig b n α := by
  have hL : 0 ≤ Real.log (2 / α) := Real.log_nonneg (by rw [le_div_iff₀ hα]; linarith)
  -- аддитивный член: 2/n ≤ 14/(3(n−1)) при n ≥ 2  ⟺  6(n−1) ≤ 14n  ⟺  6n − 6 ≤ 14n, верно
  have hadd : 2 * b * Real.log (2 / α) / n ≤ 14 * b * Real.log (2 / α) / (3 * (n - 1)) := by
    have hpos : (0:ℝ) < 3 * ((n:ℝ) - 1) := by
      have : (1:ℝ) < n := by exact_mod_cast hn
      linarith
    have hnum : 0 ≤ 2 * b * Real.log (2 / α) := by positivity
    rw [div_le_div_iff₀ (by positivity) hpos]
    have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hbl : b * Real.log (2 / α) ≥ 0 := by positivity
    nlinarith
  unfold radius radiusCode
  linarith

/-- **Перенос с кода на Lean — в безопасную сторону.** Если запас больше радиуса **кода**
(настоящая граница), то он больше и Lean-радиуса: допуск, данный по коду, допустим и по
формальной границе. Обратно неверно — Lean-радиус меньше. -/
theorem admitted_code_implies_lean (sig b α g : ℝ) (n : ℕ) (hn : 2 ≤ n) (hb : 0 ≤ b)
    (hα : 0 < α) (hα2 : α < 1)
    (hcode : radiusCode sig b n α < g) :
    radius sig b n α < g :=
  lt_of_le_of_lt (radius_le_radiusCode sig b α hb n hn hα hα2) hcode

end Hagi
