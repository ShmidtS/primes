import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Нижняя граница эффективного ранга (Канторович) для регуляризатора CM-SADL

Эффективный ранг ковариации `C` с собственными значениями `s_i`:
`erank = (∑ s_i)² / ∑ s_i²`. Для изотропного спектра `erank = d`, для ранг-1 — `1`.

**Теорема (Канторович).** Если `m ≤ s_i ≤ M` (`m > 0`), `κ = M/m`, то

`erank ≥ d · 4κ/(1 + κ)² = d · 4Mm/(M + m)²`.

Равенство — на двухточечном спектре `{m, M}` с равными весами. Это нижняя оценка,
которую CM-SADL (`−λ log det(C + εI)`) гарантирует стационарной точке:
`s_i + ε = λ/(μ/2 + a_i)` ограничивает отношение `κ = (s_max+ε)/(s_min+ε)`
сверху через разброс штрафов `a_i`, а Канторович превращает `κ` в `erank`.
Без регуляризатора `κ → ∞` и `erank → 1` (коллапс, O78).

Доказательство: `Q := ∑ s² ≤ (M+m) S − d·M m` (сумма `(M − s_i)(s_i − m) ≥ 0`),
затем `S² (M+m)² − 4Mm·d·Q ≥ S²(M+m)² − 4Mm·d·((M+m)S − dMm) = ((M+m)S − 2dMm)² ≥ 0`.
-/

namespace Hagi.Information.ErankKantorovich

variable {d : ℕ} (s : Fin d → ℝ) (m M : ℝ)

/-- Сумма квадратов ограничена через сумму и крайние значения:
`∑ s² ≤ (M + m) ∑ s − d·M·m`. -/
theorem sum_sq_le_of_mem_Icc (hm : ∀ i, m ≤ s i) (hM : ∀ i, s i ≤ M) :
    (∑ i, (s i) ^ 2) ≤ (M + m) * (∑ i, s i) - d * (M * m) := by
  have h : ∀ i, (M - s i) * (s i - m) ≥ 0 := by
    intro i; nlinarith [hm i, hM i]
  have hs : (∑ i, (M - s i) * (s i - m)) ≥ 0 := Finset.sum_nonneg fun i _ => h i
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, sq] at hs
  have hs2 : ∑ x, (s x) ^ 2 = ∑ x, s x * s x := Finset.sum_congr rfl fun x _ => (sq (s x))
  rw [hs2]
  nlinarith

/-- **Канторович для эффективного ранга.** При `0 < m ≤ s_i ≤ M`:
`(∑ s)² / ∑ s² ≥ d · 4Mm/(M+m)²`. -/
theorem erank_ge_kantorovich (hm : 0 < m) (hM : m ≤ M) (hmi : ∀ i, m ≤ s i)
    (hMi : ∀ i, s i ≤ M) :
    (∑ i, s i) ^ 2 * (M + m) ^ 2 ≥ (d * 4 * M * m) * ∑ i, (s i) ^ 2 := by
  have hQ := sum_sq_le_of_mem_Icc s m M hmi hMi
  have hMm : 0 ≤ M * m := mul_nonneg (le_trans hm.le hM) hm.le
  have hS : 0 ≤ ∑ i, s i := Finset.sum_nonneg fun i _ => (le_trans hm.le (hmi i))
  have hsq : 0 ≤ ((M + m) * (∑ i, s i) - 2 * (d * (M * m))) ^ 2 := sq_nonneg _
  have hpos : 0 ≤ d * 4 * (M * m) := by positivity
  calc (∑ i, s i) ^ 2 * (M + m) ^ 2
      = ((M + m) * (∑ i, s i)) ^ 2 := by ring
    _ ≥ 4 * (M * m) * (d * ((M + m) * (∑ i, s i) - d * (M * m))) := by nlinarith
    _ ≥ (d * 4 * M * m) * ∑ i, (s i) ^ 2 := by
        have : (d:ℝ) * ((M + m) * (∑ i, s i) - d * (M * m))
            ≥ (d:ℝ) * (∑ i, (s i) ^ 2) := by nlinarith [hQ]
        nlinarith [this, hpos]

/-- Частный случай `κ = 1` (изотропный спектр `s_i = m = M`): граница даёт `erank ≥ d`. -/
theorem erank_ge_kappa_one (hm : 0 < m) (hmi : ∀ i, m ≤ s i) (hMi : ∀ i, s i ≤ m) :
    (∑ i, s i) ^ 2 = (d * 4 * m * m / (m + m) ^ 2) * ∑ i, (s i) ^ 2 := by
  have hs : s = fun _ => m := funext fun i => le_antisymm (hMi i) (hmi i)
  subst s
  simp [Finset.sum_const, nsmul_eq_mul]
  have hm0 : m ≠ 0 := ne_of_gt hm
  field_simp
  ring

end Hagi.Information.ErankKantorovich
