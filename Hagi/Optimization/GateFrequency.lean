import Mathlib

/-!
# Оптимальная частота проверки забывания
-/
namespace Hagi.Optimization

/-- **Оптимальная частота проверки забывания.** Проверка старых доменов стоит `m`,
обучение приёма — `t`, регрессия случается на приёме с вероятностью `p`, цена
незаметенной регрессии — `c` за приём. Если проверять раз в `n` приёмов, регрессия
в среднем живёт `n/2` приёмов: средняя цена на приём
`f(n) = m/n + (p·c/2)·n`. Тогда `f(n) ≥ √(2·m·p·c)` для всех `n > 0`, с равенством
только при `n = √(2·m/(p·c))`.
Прогон (377 приёмов): `m = 513.5 с` (семь проходов по старым доменам), `t = 222.8 с`,
`p = 11/377 ≈ 0.029` (`regression = True`), гейт «доказанный вред» не сработал ни разу
(`tail_harm_proven > 0` в 0 из 375). Проверка каждый приём (`n = 1`) оправдана, только
если `m < p·c/2`. -/
theorem gate_frequency_min (m p c n : ℝ) (hm : 0 < m) (hp : 0 < p) (hc : 0 < c) (hn : 0 < n) :
    Real.sqrt (2 * m * p * c) ≤ m / n + (p * c / 2) * n := by
  have hprod : (m / n) * ((p * c / 2) * n) = m * p * c / 2 := by field_simp
  have hsq : 2 * m * p * c ≤ (m / n + (p * c / 2) * n) ^ 2 := by
    nlinarith [sq_nonneg (m / n - (p * c / 2) * n), hprod]
  calc Real.sqrt (2 * m * p * c) ≤ Real.sqrt ((m / n + (p * c / 2) * n) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = m / n + (p * c / 2) * n := Real.sqrt_sq (by positivity)

/-- **Равенство — только в оптимальной точке.** `f(n) = √(2·m·p·c)` ⟺
`n = √(2·m/(p·c))`: среднее арифметическое равно геометрическому только при
равенстве слагаемых. Чаще проверять — лишние замеры, реже — лишняя
незаметенная регрессия. -/
theorem gate_frequency_eq_iff (m p c n : ℝ) (hm : 0 < m) (hp : 0 < p) (hc : 0 < c) (hn : 0 < n) :
    m / n + (p * c / 2) * n = Real.sqrt (2 * m * p * c) ↔ n = Real.sqrt (2 * m / (p * c)) := by
  have hpc : 0 < p * c := mul_pos hp hc
  have hq : 0 < 2 * m / (p * c) := by positivity
  have hprod : (m / n) * ((p * c / 2) * n) = m * p * c / 2 := by field_simp
  have hsqe : (m / n + (p * c / 2) * n) ^ 2 = 2 * m * p * c ↔ m / n = (p * c / 2) * n := by
    constructor
    · intro h
      have hd : (m / n - (p * c / 2) * n) ^ 2 = 0 := by
        have e : (m / n - (p * c / 2) * n) ^ 2 = (m / n + (p * c / 2) * n) ^ 2 - 4 * (m / n) * ((p * c / 2) * n) := by ring
        have hp2 : 4 * (m / n) * ((p * c / 2) * n) = 2 * m * p * c := by nlinarith [hprod]
        linarith [e, hp2]
      linarith [sq_eq_zero_iff.mp hd]
    · intro h
      nlinarith [h, hprod, sq_nonneg (m / n - (p * c / 2) * n)]
  -- f = √(2mpc) ↔ f² = 2mpc (f ≥ 0, 2mpc ≥ 0)
  have hf : m / n + (p * c / 2) * n = Real.sqrt (2 * m * p * c) ↔
      (m / n + (p * c / 2) * n) ^ 2 = 2 * m * p * c := by
    have hnn : 0 ≤ m / n + (p * c / 2) * n := by positivity
    have hs2 : 0 ≤ 2 * m * p * c := by positivity
    constructor
    · intro h
      have hs2' := Real.sq_sqrt hs2
      rw [h]; exact hs2'
    · intro h
      have hs2' : Real.sqrt (2 * m * p * c) ^ 2 = 2 * m * p * c := Real.sq_sqrt hs2
      have h' : (m / n + (p * c / 2) * n) ^ 2 = Real.sqrt (2 * m * p * c) ^ 2 := by linarith
      have := (sq_eq_sq_iff_eq_or_eq_neg (a := m / n + (p * c / 2) * n)).mp h'
      rcases this with e | e
      · exact e
      · exfalso
        have hspos : 0 < Real.sqrt (2 * m * p * c) := by
          apply Real.sqrt_pos.2; positivity
        have : m / n + (p * c / 2) * n = 0 := by linarith
        have : (0:ℝ) < 0 := by nlinarith [this, div_pos hm hn]
        linarith
  rw [hf, hsqe]
  constructor
  · intro heq
    have e1 : m * 2 = (p * c) * n ^ 2 := by
      have := (div_eq_iff (ne_of_gt hn)).mp heq
      nlinarith [this, mul_pos hn hn]
    have e2 : n ^ 2 = 2 * m / (p * c) := by
      apply (eq_div_iff (ne_of_gt hpc)).mpr; nlinarith [e1]
    have e3 : n ^ 2 = Real.sqrt (2 * m / (p * c)) ^ 2 := by rw [e2, Real.sq_sqrt hq.le]
    exact (sq_eq_sq_iff_eq_or_eq_neg (a := n)).mp e3 |>.resolve_right (by have := Real.sqrt_pos.2 hq; linarith)
  · intro h
    have e2 : n ^ 2 = 2 * m / (p * c) := by rw [h, Real.sq_sqrt hq.le]
    have e1 : m * 2 = (p * c) * n ^ 2 := by
      have := (eq_div_iff (ne_of_gt hpc)).mp e2
      nlinarith [this]
    apply (div_eq_iff (ne_of_gt hn)).mpr
    nlinarith [e1, mul_pos hn hn]

end Hagi.Optimization
