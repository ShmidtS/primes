import Mathlib.Tactic

/-!
# GateDetectionBudget: цена обнаружения вреда при широком охвате доменов

Гейт вреда решает по **среднему на окно** для каждого домена и объединяет вероятности по числу
доменов `D`. При фиксированном бюджете окон `N` на домен приходится `n = N/D` окон, а нижний
предел обнаружения сдвига размера `L` (в натах на окно) имеет вид

`limit = c·σ·√(2·ln(2/α)/n)`,

где `c` — множитель (в коде `c = 3`), `σ` — СКО парных разностей, `α` — объединённый уровень.
Именно эту величину код пишет в delta_min (`unified.py`, `_worst_decision`).

Здесь фиксируется то, что из формулы следует, но нигде не доказано:

* `gateLimit_antitone_windows` — предел **убывает** с числом окон: больше окон — тоньше
  обнаружение. Это монотонность, а не асимптотика.
* `gateLimit_le_of_windows_ge` — **точное достаточное число окон** для целевого предела `L`:
  `n ≥ c²·σ²·2·ln(2/α)/L²` влечёт `limit ≤ L`. То есть требуемое число окон обратно
  пропорционально `L²`: обнаружение вчетверо меньшего сдвига стоит вчетверо больше окон.
* `budget_linear_in_domains` — **главное**: чтобы при бюджете `N = D·n` держать предел `L`
  на каждом из `D` доменов, нужно `N ≥ D·c²·σ²·2·ln(2/α)/L²`, то есть полная цена
  обнаружения **линейна по числу доменов**. Широкий охват и тонкое обнаружение нельзя иметь
  одновременно при фиксированном бюджете: каждое удвоение числа доменов удваивает окна.

Практический смысл: расширять панель гейта «на все домены» (как `OLD_GATE_DOMAINS = 0`)
означает платить линейно и терять чувствительность как `√D` на домен. Это и есть цена
вычислений, которую цель «минимум вычислений» требует назвать явно.
-/

namespace Hagi.Probability.GateDetectionBudget

open Real

/-- Нижний предел обнаружения сдвига `L` при `n` окнах на домен: `c·σ·√(2·ln(2/α)/n)`. Та же
форма, что delta_min в гейте (`c = 3`). -/
noncomputable def gateLimit (c σ α n : ℝ) : ℝ :=
  c * σ * Real.sqrt (2 * Real.log (2 / α) / n)

/-- **Больше окон — тоньше обнаружение.** При положительных `c, σ, α < 2` предел не растёт с
числом окон: монотонность точная, без асимптотических оговорок. -/
theorem gateLimit_antitone_windows {c σ α n₁ n₂ : ℝ} (hc : 0 < c) (hσ : 0 < σ)
    (hα : 0 < α) (hα2 : α < 2) (hn₁ : 0 < n₁) (hle : n₁ ≤ n₂) :
    gateLimit c σ α n₂ ≤ gateLimit c σ α n₁ := by
  have hnum : 0 < 2 * Real.log (2 / α) := by
    have h1 : 1 < 2 / α := by
      rw [lt_div_iff₀ hα]
      linarith
    have := Real.log_pos h1
    linarith
  have hn₂ : 0 < n₂ := lt_of_lt_of_le hn₁ hle
  have hdiv : 2 * Real.log (2 / α) / n₂ ≤ 2 * Real.log (2 / α) / n₁ :=
    div_le_div_of_nonneg_left hnum.le hn₁ hle
  have h₁ : 0 ≤ 2 * Real.log (2 / α) / n₁ := div_nonneg hnum.le hn₁.le
  have hsq : Real.sqrt (2 * Real.log (2 / α) / n₂) ≤ Real.sqrt (2 * Real.log (2 / α) / n₁) :=
    Real.sqrt_le_sqrt hdiv
  have hcs : 0 ≤ c * σ := (mul_pos hc hσ).le
  unfold gateLimit
  calc c * σ * Real.sqrt (2 * Real.log (2 / α) / n₂)
      ≤ c * σ * Real.sqrt (2 * Real.log (2 / α) / n₁) :=
        mul_le_mul_of_nonneg_left hsq hcs
    _ = c * σ * Real.sqrt (2 * Real.log (2 / α) / n₁) := rfl

/-- **Точное достаточное число окон для целевого предела.** Если окон не меньше
`c²·σ²·2·ln(2/α)/L²`, то предел не превосходит `L`. Требуемое число окон обратно
пропорционально `L²`. -/
theorem gateLimit_le_of_windows_ge {c σ α L n : ℝ} (hc : 0 < c) (hσ : 0 < σ)
    (hα : 0 < α) (hα2 : α < 2) (hL : 0 < L) (hn : 0 < n)
    (hneed : c ^ 2 * σ ^ 2 * (2 * Real.log (2 / α)) / L ^ 2 ≤ n) :
    gateLimit c σ α n ≤ L := by
  have hnum : 0 < 2 * Real.log (2 / α) := by
    have h1 : 1 < 2 / α := by
      rw [lt_div_iff₀ hα]
      linarith
    have := Real.log_pos h1
    linarith
  -- цель: c·σ·√(2ln/n) ≤ L  ⇔  c²σ²·2ln/n ≤ L²  ⇔  c²σ²·2ln/L² ≤ n
  have hcs : 0 < c * σ := mul_pos hc hσ
  have hleft : 0 ≤ c * σ * Real.sqrt (2 * Real.log (2 / α) / n) := by
    have : 0 ≤ Real.sqrt (2 * Real.log (2 / α) / n) := Real.sqrt_nonneg _
    exact mul_nonneg hcs.le this
  rw [gateLimit]
  have hsq : (c * σ * Real.sqrt (2 * Real.log (2 / α) / n)) ^ 2
      = c ^ 2 * σ ^ 2 * (2 * Real.log (2 / α) / n) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hnum.le hn.le)]
  have hkey : (c * σ * Real.sqrt (2 * Real.log (2 / α) / n)) ^ 2 ≤ L ^ 2 := by
    rw [hsq]
    have hne : (0 : ℝ) < L ^ 2 := by positivity
    -- из `c²σ²(2ln)/L² ≤ n` получаем `c²σ²(2ln) ≤ n·L²`, затем `c²σ²(2ln)/n ≤ L²`
    have hnL : c ^ 2 * σ ^ 2 * (2 * Real.log (2 / α)) ≤ n * L ^ 2 := by
      have h1 : c ^ 2 * σ ^ 2 * (2 * Real.log (2 / α)) / L ^ 2 * L ^ 2
          ≤ n * L ^ 2 := mul_le_mul_of_nonneg_right hneed hne.le
      have h2 : c ^ 2 * σ ^ 2 * (2 * Real.log (2 / α)) / L ^ 2 * L ^ 2
          = c ^ 2 * σ ^ 2 * (2 * Real.log (2 / α)) := by
        field_simp
      rw [h2] at h1
      exact h1
    have hdiv : c ^ 2 * σ ^ 2 * (2 * Real.log (2 / α) / n) ≤ L ^ 2 := by
      have hrw : c ^ 2 * σ ^ 2 * (2 * Real.log (2 / α) / n)
          = c ^ 2 * σ ^ 2 * (2 * Real.log (2 / α)) / n := by ring
      rw [hrw, div_le_iff₀ hn]
      linarith
    exact hdiv
  calc c * σ * Real.sqrt (2 * Real.log (2 / α) / n)
      = Real.sqrt ((c * σ * Real.sqrt (2 * Real.log (2 / α) / n)) ^ 2) :=
        (Real.sqrt_sq hleft).symm
    _ ≤ Real.sqrt (L ^ 2) := Real.sqrt_le_sqrt hkey
    _ = L := Real.sqrt_sq hL.le

/-- **Цена обнаружения линейна по числу доменов.** Чтобы держать предел `L` на каждом из `D`
доменов при `N = D·n` окнах всего, нужно `N ≥ D·(c²·σ²·2·ln(2/α)/L²)`. Удвоение охвата
удваивает вычисления — при фиксированном бюджете широкий охват покупается только
огрублением обнаружения. -/
theorem budget_linear_in_domains {c σ α L n D N : ℝ} (hc : 0 < c) (hσ : 0 < σ)
    (hα : 0 < α) (hα2 : α < 2) (hL : 0 < L) (hn : 0 < n) (hD : 0 < D)
    (hN : N = D * n)
    (hneed : c ^ 2 * σ ^ 2 * (2 * Real.log (2 / α)) / L ^ 2 ≤ n) :
    gateLimit c σ α n ≤ L ∧
      D * (c ^ 2 * σ ^ 2 * (2 * Real.log (2 / α)) / L ^ 2) ≤ N := by
  refine ⟨gateLimit_le_of_windows_ge hc hσ hα hα2 hL hn hneed, ?_⟩
  rw [hN]
  exact mul_le_mul_of_nonneg_left hneed hD.le

end Hagi.Probability.GateDetectionBudget
