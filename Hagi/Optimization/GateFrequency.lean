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

/-- **Край модели: редкая регрессия.** Оптимальная цена проверки `√(2·m·p·c)`
стремится к `0` при любых `m`, `c`, а оптимальный период `√(2·m/(p·c))` — к `+∞`
при `m, c > 0`, когда вероятность
регрессии `p → 0+`. Формально предельный случай `gate_frequency_min` /
`gate_frequency_eq_iff`: модель говорит «проверять всё реже», но при `p = 0`
минимума на `ℕ` уже нет (`m/n ↓ 0`) — вывод чувствителен к хвосту `p` и не
экстраполируется на «никогда».
Прогон после P2-46 (ревизия `3a66e60630`, 32 приёма): `regression = True` в 0 из 32,
`m = 513.5 с` — модель даёт `n* > 4000`, т.е. практический вывод — не частота,
а **дедупликация замеров** (уменьшать `m`), а не их редкость. -/
theorem gate_cost_tendsto_zero (m c : ℝ) :
    Filter.Tendsto (fun p : ℝ => Real.sqrt (2 * m * p * c)) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (0:ℝ)) := by
  have hcont : ContinuousAt (fun p : ℝ => 2 * m * p * c) (0 : ℝ) := by fun_prop
  have h : Filter.Tendsto (fun p : ℝ => Real.sqrt (2 * m * p * c)) (nhds (0:ℝ)) (nhds (Real.sqrt (2 * m * 0 * c))) :=
    ContinuousAt.tendsto hcont.sqrt (x := 0)
  have h' : Filter.Tendsto (fun p : ℝ => Real.sqrt (2 * m * p * c)) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (Real.sqrt (2 * m * 0 * c))) :=
    h.mono_left nhdsWithin_le_nhds
  simpa [mul_zero] using h'

-- **Период уходит в бесконечность.** `√(2·m/(p·c)) → +∞` при `p → 0+`. -/
theorem gate_period_tendsto_atTop (m c : ℝ) (hm : 0 < m) (hc : 0 < c) :
    Filter.Tendsto (fun p : ℝ => Real.sqrt (2 * m / (p * c))) (nhdsWithin (0:ℝ) (Set.Ioi 0)) Filter.atTop := by
  have hKc : 0 < 2 * m / c := by positivity
  have hK : 0 < Real.sqrt (2 * m / c) := Real.sqrt_pos.2 hKc
  -- √K / p → +∞ при p → 0+
  have hdiv : Filter.Tendsto (fun p : ℝ => Real.sqrt (2 * m / c) / p)
      (nhdsWithin (0:ℝ) (Set.Ioi 0)) Filter.atTop := by
    refine tendsto_nhdsGT_zero_of_comp_inv_tendsto_atTop ?_
    have h2 : Filter.Tendsto (fun x : ℝ => Real.sqrt (2 * m / c) * x) Filter.atTop Filter.atTop :=
      (Filter.tendsto_const_mul_atTop_of_pos hK).2 Filter.tendsto_id
    have e : (fun x : ℝ => Real.sqrt (2 * m / c) / x⁻¹) = fun x : ℝ => Real.sqrt (2 * m / c) * x := by
      funext x; field_simp
    rw [e]; exact h2
  -- √p → 0+ при p → 0+
  have hs : Filter.Tendsto (fun p : ℝ => Real.sqrt p) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhdsWithin (0:ℝ) (Set.Ioi 0)) := by
    have h0 : ContinuousWithinAt (fun p : ℝ => Real.sqrt p) (Set.Ioi (0:ℝ)) (0 : ℝ) :=
      (continuousAt_id.sqrt : ContinuousAt (fun p : ℝ => Real.sqrt p) (0 : ℝ)).continuousWithinAt
    have hm : Set.MapsTo (fun p : ℝ => Real.sqrt p) (Set.Ioi (0:ℝ)) (Set.Ioi (Real.sqrt (0:ℝ))) :=
      fun p hp => Set.mem_Ioi.2 (by simpa using Real.sqrt_pos.2 hp)
    simpa using h0.tendsto_nhdsWithin hm
  -- √(K/p) = √K / √p
  have e : (fun p : ℝ => Real.sqrt (2 * m / (p * c)))
      = fun p : ℝ => Real.sqrt (2 * m / c) / Real.sqrt p := by
    funext p
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp
  rw [e]
  exact hdiv.comp hs

end Hagi.Optimization
