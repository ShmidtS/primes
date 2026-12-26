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

/-- **Оптимальное распределение бюджета окон между доменами.** Радиус гейта по
домену `i` пропорционален `σ_i/√n_i` (ведущий член Бернстайна). При бюджете
`N = Σ n_i` никакое распределение не даёт `max_i σ_i/√n_i < √(Σσ_i²/N)`:
если все радиусы меньше, то `σ_i² < (Σσ²/N)·n_i`, и суммирование даёт
`Σσ² < Σσ²` — противоречие.
Прогон (catoni_diag, 4 приёма чистой ревизии `3a66e60630`): окна делятся
**поровну** (`n_i = OLD_GATE_WINDOWS // len(sample)` = 564 на домен,
`unified.py:2413`), а `σ_i` гетерогенны (медианный радиус EB 0.242 при
pooled σ 2.05 ⇒ σ_med ≈ 1.32). При равном делении max-радиус =
`σ_max·√(2L/N) ≥ √(2L·Σσ²/N)`; оптимальное `n_i ∝ σ_i²` даёт равенство
(см. `window_alloc_optimal`) — 0.364–0.371, ровно catoni_radius_median
отчёта (сверено: 0.3646 против 0.3646). eb_blind = 263/345, 161/349,
100/351, 179/367 (28–76 % доменов с радиусом EB > допуска 0.25);
eb_flagged = 0 во всех четырёх. Для радиуса ≤ 0.25 нужен бюджет ×2.2. -/
theorem window_alloc_max_ge {ι : Type*} [Fintype ι] [Nonempty ι]
    (σ n : ι → ℝ) (hσ : ∀ i, 0 < σ i) (hn : ∀ i, 0 < n i) :
    ∃ i, Real.sqrt ((∑ j, σ j ^ 2) / (∑ j, n j)) ≤ σ i / Real.sqrt (n i) := by
  by_contra h
  push_neg at h
  have hS : 0 < ∑ j, σ j ^ 2 := Finset.sum_pos (fun i _ => pow_pos (hσ i) 2) Finset.univ_nonempty
  have hN : 0 < ∑ j, n j := Finset.sum_pos (fun i _ => hn i) Finset.univ_nonempty
  have hSN : 0 < (∑ j, σ j ^ 2) / (∑ j, n j) := div_pos hS hN
  have hterm : ∀ i, σ i ^ 2 < ((∑ j, σ j ^ 2) / (∑ j, n j)) * n i := by
    intro i
    have h1 := h i
    have hsq : (σ i / Real.sqrt (n i)) ^ 2
        < (Real.sqrt ((∑ j, σ j ^ 2) / (∑ j, n j))) ^ 2 :=
      pow_lt_pow_left₀ h1 (div_nonneg (le_of_lt (hσ i)) (Real.sqrt_nonneg _)) two_ne_zero
    rw [Real.sq_sqrt (le_of_lt hSN), div_pow, Real.sq_sqrt (le_of_lt (hn i))] at hsq
    exact (div_lt_iff₀ (hn i)).mp hsq
  have hlt : ∑ j, σ j ^ 2 < ∑ i, ((∑ j, σ j ^ 2) / (∑ j, n j)) * n i :=
    Finset.sum_lt_sum (fun i _ => le_of_lt (hterm i))
      ⟨Classical.arbitrary ι, Finset.mem_univ _, hterm (Classical.arbitrary ι)⟩
  have heq : ∑ i, ((∑ j, σ j ^ 2) / (∑ j, n j)) * n i = ∑ j, σ j ^ 2 := by
    rw [← Finset.mul_sum, div_mul_cancel₀ _ (ne_of_gt hN)]
  linarith

/-- **Оптимум — выравнивание радиусов.** Распределение `n_i ∝ σ_i²` даёт
`σ_i/√n_i = √(Σσ²/N)` для всех `i` — все радиусы равны, и по предыдущей
теореме это минимально возможный максимум. -/
theorem window_alloc_optimal {ι : Type*} [Fintype ι] [Nonempty ι]
    (σ : ι → ℝ) (hσ : ∀ i, 0 < σ i) (N : ℝ) (hN : 0 < N) :
    (∀ i, 0 < N * σ i ^ 2 / (∑ j, σ j ^ 2)) ∧
      (∑ i, N * σ i ^ 2 / (∑ j, σ j ^ 2) = N) ∧
      (∀ i, σ i / Real.sqrt (N * σ i ^ 2 / (∑ j, σ j ^ 2))
        = Real.sqrt ((∑ j, σ j ^ 2) / N)) := by
  have hS : 0 < ∑ j, σ j ^ 2 := Finset.sum_pos (fun i _ => pow_pos (hσ i) 2) Finset.univ_nonempty
  refine ⟨fun i => div_pos (mul_pos hN (pow_pos (hσ i) 2)) hS, ?_, ?_⟩
  · rw [← Finset.sum_div, ← Finset.mul_sum]
    exact mul_div_cancel_right₀ N (ne_of_gt hS)
  · intro i
    have hsi : σ i ≠ 0 := ne_of_gt (hσ i)
    have hn : N * σ i ^ 2 / (∑ j, σ j ^ 2) = σ i ^ 2 * (N / (∑ j, σ j ^ 2)) := by ring
    have h2 : Real.sqrt (N * σ i ^ 2 / (∑ j, σ j ^ 2))
        = σ i * Real.sqrt (N / (∑ j, σ j ^ 2)) := by
      rw [hn, Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt (hσ i))]
    rw [h2]
    have h3 : σ i / (σ i * Real.sqrt (N / (∑ j, σ j ^ 2)))
        = 1 / Real.sqrt (N / (∑ j, σ j ^ 2)) := by
      field_simp
    rw [h3, one_div, ← Real.sqrt_inv]
    congr 1
    field_simp

end Hagi.Optimization
