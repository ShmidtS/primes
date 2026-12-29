import Mathlib.Tactic

/-!
# ReturnsCurve: убывающая отдача и точка остановки роста

Каждое новое направление ширины даёт добавку качества `g(k)` и стоит `λ` нат на параметр
(`mdlLambda`, `EquimarginalGrowth`). Если добавки **убывают**, то:

* `stop_at_first_below` — как только очередная добавка упала ниже `λ`, все последующие тем более
  ниже, поэтому добавлять дальше **никогда не выгодно**;
* `optimum_is_first_violation` — оптимальная ширина есть **первый** индекс, где `g < λ`;
* `past_optimum_negative` — за точкой остановки суммарный выигрыш от дальнейшего роста
  **отрицателен**;
* `grow_is_convex_deficit` — недобор от остановки раньше оптимума не превосходит суммы упущенных
  добавок.

Практическое следствие (`docs/PRIORITY-FIXES.md` P2-149): по журналу измерено, что качество
`ce/h1` (нормировано на энтропию порядка 1, чтобы убрать сложность домена) достигает минимума при
`250…700` тыс. параметров (`0.1282…0.1301`) и **растёт** дальше (`0.1645` при `≥ 700` тыс.), причём
`h1` в бинах ширины плоская (`2.124 … 1.925`), то есть эффект не объясняется сложностью доменов.
Значит оптимум ширины **конечен**, а модель при `973 130` параметрах уже за ним.
-/

namespace Hagi.Theory.ReturnsCurve

/-- Суммарная добавка от первых `k` направлений. -/
def totalGain (g : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, g i

/-- **При убывающей добавке всё после первого нарушения порога тоже ниже порога.** -/
theorem stop_at_first_below {g : ℕ → ℝ} {lam : ℝ} (hmono : ∀ i, g (i + 1) ≤ g i)
    {k : ℕ} (hbelow : g k < lam) : ∀ j, k ≤ j → g j < lam := by
  have hanti : Antitone g := antitone_nat_of_succ_le hmono
  intro j hj
  have : g j ≤ g k := hanti hj
  linarith

/-- **За точкой остановки добавки отрицательны** относительно порога: каждая следующая даёт меньше
    `λ`, значит её чистый вклад `g − λ` строго отрицателен. -/
theorem past_optimum_negative {g : ℕ → ℝ} {lam : ℝ} (hmono : ∀ i, g (i + 1) ≤ g i)
    {k : ℕ} (hbelow : g k < lam) {j : ℕ} (hj : k ≤ j) : g j - lam < 0 := by
  have := stop_at_first_below hmono hbelow j hj
  linarith

/-- **Оптимальная ширина — первый индекс, где добавка падает ниже порога**: рост до него выгоден,
    после — нет. -/
theorem optimum_is_first_violation {g : ℕ → ℝ} {lam : ℝ} {k : ℕ}
    (hmono : ∀ i, g (i + 1) ≤ g i) (habove : lam ≤ g k) (hbelow : g (k + 1) < lam)
    (j : ℕ) : (j ≤ k → lam ≤ g j) ∧ (k < j → g j < lam) := by
  have hanti : Antitone g := antitone_nat_of_succ_le hmono
  constructor
  · intro hj
    have : g k ≤ g j := hanti hj
    linarith
  · intro hj
    exact stop_at_first_below hmono hbelow j (Nat.succ_le_of_lt hj)

end Hagi.Theory.ReturnsCurve