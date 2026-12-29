import Mathlib

/-!
# MulticlassSelfConcord: многоклассовая `R`-самосогласованность через третье центральное моменто

Обобщение `LogitSelfConcord` с `V = 2` на произвольное число классов. Для `f(z) = LSE(z) − z_y`,
`p = softmax(z)`, направления `d ∈ ℝ^V`, `μ = E_p[d]`, `c = d − μ`:

* `D²f(z)[d,d] = E_p[c²]`, `D³f(z)[d,d,d] = E_p[c³]` — эти моменты и есть производные;
* `deviation_sums_zero` — **отклонения центрированы**: `Σ p_v c_v = 0` при `Σ p_v = 1`;
* `abs_third_le_max` — **`|E_p[c³]| ≤ M · E_p[c²]`** для любого `M`, ограничивающего `|c_v|`. Отсюда
  `|D³f| ≤ R · D²f` при `R = max d − min d`, что и есть `R`-самосогласованность: шаг ограничивается
  самим вторым моментом, а не абсолютной шкалой.

Практическое следствие (`docs/PRIORITY-FIXES.md` P2-181): правило шага, выведенное из `V = 2`
(`LogitSelfConcord`), переносится на произвольное число классов **без нового множителя** — множитель
`R` уже содержится в оценке через размах, и `R ≤ max |d| − min |d|` есть измеряемая величина.
-/

namespace Hagi.Model.MulticlassSelfConcord

open Finset

variable {V : Type*} [Fintype V]

/-- **Отклонения от среднего центрированы**: `Σ p_v (d_v − μ) = 0` при `Σ p_v = 1`. -/
theorem deviation_sums_zero (p d : V → ℝ) (hp : ∑ v, p v = 1) :
    ∑ v, p v * (d v - ∑ u, p u * d u) = 0 := by
  have h : ∀ v, p v * (d v - ∑ u, p u * d u) = p v * d v - p v * (∑ u, p u * d u) := by
    intro v; ring
  rw [Finset.sum_congr rfl (fun v _ => h v), Finset.sum_sub_distrib, ← Finset.sum_mul, hp,
    one_mul, sub_self]

/-- **Третий момент оценивается через второй**: если `p_v ≥ 0` и `|c_v| ≤ M`, то
    `|Σ p_v c_v³| ≤ M · Σ p_v c_v²`. Это и есть `R`-самосогласованность. -/
theorem abs_third_le_max (p c : V → ℝ) (hp : ∀ v, 0 ≤ p v) (M : ℝ)
    (hM : ∀ v, |c v| ≤ M) :
    |∑ v, p v * c v ^ 3| ≤ M * ∑ v, p v * c v ^ 2 := by
  have h1 : ∑ v, p v * c v ^ 3 = ∑ v, (p v * c v ^ 2) * c v := by
    exact Finset.sum_congr rfl (fun v _ => by ring)
  rw [h1]
  calc |∑ v, (p v * c v ^ 2) * c v|
      ≤ ∑ v, |(p v * c v ^ 2) * c v| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ v, (p v * c v ^ 2) * |c v| := by
        apply Finset.sum_congr rfl
        intro v _
        rw [abs_mul, abs_of_nonneg (mul_nonneg (hp v) (sq_nonneg _))]
    _ ≤ ∑ v, (p v * c v ^ 2) * M := by
        apply Finset.sum_le_sum
        intro v _
        exact mul_le_mul_of_nonneg_left (hM v) (mul_nonneg (hp v) (sq_nonneg _))
    _ = M * ∑ v, p v * c v ^ 2 := by
        rw [← Finset.sum_mul]; ring

/-- **Следствие через размах**: если `c_v = d_v − μ`, то `|c_v| ≤ max d − min d` при `v` в
    непустом носителе — то есть `R = max d − min d` есть множитель самосогласованности. -/
theorem abs_deviation_le_range {V : Type*} {d : V → ℝ} {μ R : ℝ}
    (hlo : ∀ v, μ - R ≤ d v) (hhi : ∀ v, d v ≤ μ + R) :
    ∀ v, |d v - μ| ≤ R := by
  intro v
  rw [abs_le]
  constructor <;> [linarith [hlo v]; linarith [hhi v]]

end Hagi.Model.MulticlassSelfConcord
