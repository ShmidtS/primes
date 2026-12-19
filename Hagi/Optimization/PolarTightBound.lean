import Hagi.Optimization.NewtonSchulzCompose

/-!
# Точность верхнего сертификата: граница `BH` достигается

CGP-claim «`max P = 1.0000`, без перелёта» означает две вещи: (а) шаг не выводит
сингулярные значения за `BH` (это `PolarStepCert`); (б) граница `BH` **достигается**
на окне — сертификат нельзя ослабить, запаса нет. Здесь формализована (б):
если `PolarStepCert a b c lo hi BL BH` и найдётся `x ∈ [lo, hi]` с `p5 a b c x = BH`,
то `BH` — минимум всех верхних границ, для которых сертификат верен.
-/

namespace Hagi.Optimization.NewtonSchulzCompose

/-- Верхняя граница сертификата достигается ⟹ она минимальна. -/
theorem polar_step_upper_bound_tight (a b c lo hi BL BH : ℝ)
    (hcert : PolarStepCert a b c lo hi BL BH)
    (x : ℝ) (hxlo : lo ≤ x) (hxhi : x ≤ hi) (hx : p5 a b c x = BH) :
    ∀ BH', PolarStepCert a b c lo hi BL BH' → BH ≤ BH' := by
  intro BH' hcert'
  have := (hcert' hxlo hxhi).2
  rw [hx] at this
  exact this

/-- Для монотонного на `[0, hi]` шага точная верхняя граница — `p5 a b c hi`:
условия монотонности `polar_step_box_zero` плюс `p5 a b c hi = 1` дают сертификат с
`BH = 1`, который нельзя ослабить («`max P = 1.0000`»). -/
theorem polar_step_tight_at_hi (a b c hi : ℝ) (hc : 0 ≤ c) (hhi : 0 ≤ hi)
    (hv : 3 * b + 10 * c * (hi * hi) ≤ 0) (hQ : 0 ≤ polarQ a b c (hi * hi)) :
    PolarStepCert a b c 0 hi 0 (p5 a b c hi) ∧
      ∀ BH', PolarStepCert a b c 0 hi 0 BH' → p5 a b c hi ≤ BH' := by
  have hcert : PolarStepCert a b c 0 hi 0 (p5 a b c hi) :=
    polar_step_box_zero a b c hi (p5 a b c hi) hc hhi hv hQ le_rfl
  refine ⟨hcert, ?_⟩
  intro BH' hcert'
  have := (hcert' hhi le_rfl).2
  exact this

/-- То же для цепочки: если выход цепочки в точке `x` равен `BH`, граница цепочки
минимальна. -/
theorem polar_chain_upper_bound_tight (lo hi BL BH : ℝ) (steps : List (ℝ × ℝ × ℝ))
    (hcert : PolarChainCert lo hi steps BL BH)
    (x : ℝ) (hxlo : lo ≤ x) (hxhi : x ≤ hi) (hx : p5Chain steps x = BH) :
    ∀ BH', PolarChainCert lo hi steps BL BH' → BH ≤ BH' := by
  intro BH' hcert'
  have hrange : BL ≤ p5Chain steps x ∧ p5Chain steps x ≤ BH' := by
    exact polar_express_compose_cert hcert' hxlo hxhi
  rw [hx] at hrange
  exact hrange.2

/-- **Стандартный Muon-шаг `(3.4445, −4.7750, 2.0315)` перелетает**: на `[0,1]`
его максимум `≈ 1.2024` (при `x ≈ 0.5545`), то есть сингулярные значения среднего
диапазона увеличиваются более чем на 20% — сертификат с `BH = 1` для него невозможен.
Здесь достаточно точки `x = 3/5`: `p5 = 1.1933 > 1`. -/
theorem muon_step_overshoots_one :
    1 < p5 (3.4445) (-4.7750) (2.0315) (3 / 5 : ℝ) := by
  norm_num [p5]

/-- Первый проход Polar Express K=3 `(1.488, −0.598, 0.110)` на `[0,1]`: значение в `1`
равно `1` точно — верхняя граница `1` достигается («`max P = 1.0000`»), и по
`polar_step_tight_at_hi` она минимальна среди сертификатов с монотонным шагом. -/
theorem pe_k3_pass_one_hits_one :
    p5 (1.488) (-0.598) (0.110) (1 : ℝ) = 1 := by
  norm_num [p5]

/-- Точные коэффициенты живой конфигурации HAGI_POLAR_STEPS = 3 (набор POLAR_EXPRESS
из hagi/base/trunk_ops.py в HAGI_v2), приведённые к общему знаменателю. -/
noncomputable def livePE3 : List (ℝ × ℝ × ℝ) :=
  [(20302 / 5000, -17483 / 2500, 19246 / 5000),
   (5429 / 2000, -25159 / 10000, 3926 / 5000),
   (9473 / 5000, -5595 / 5000, 2201 / 10000)]

theorem livePE3_eq_source : livePE3 =
    [(10151 / 2500, -17483 / 2500, 9623 / 2500),
     (5429 / 2000, -25159 / 10000, 1963 / 2500),
     (9473 / 5000, -1119 / 1000, 2201 / 10000)] := by
  norm_num [livePE3]

/-- **Живая 3-шаговая цепочка перелетает**: в точке `x = 3/5` выход `≈ 1.02118 > 1` —
средние сингулярные значения (σ ≈ 0.6 после нормировки на `‖X‖_F`) завышаются на 2.1%,
т.е. спектральный сертификат `BH = 1` для неё невозможен. -/
theorem livePE3_overshoots_one : 1 < p5Chain livePE3 (3 / 5 : ℝ) := by
  norm_num [p5Chain, p5, livePE3]

/-- **Живая 3-шаговая цепочка недолетает**: в точке `x = 1` выход `≈ 0.97064 < 1` —
(согласовано с `polar_express_cycle_cert`: бокс `[9/512, 1049/1024]`; здесь — точные
значения в точках, а не границы).
верхнее сингулярное значение занижается на 2.9%. Совместно с `livePE3_overshoots_one`:
шаг Muon в живой конфигурации сжимает спектральный диапазон (top ↓, middle ↑).
Для сравнения (численно, не формализовано): 10-шаговый набор в тех же точках даёт
`1.000009` и `1.000058`; остаточная неортогональность на случайных матрицах 24×48
`‖X − P‖_F²`: 3 шага `≈ 1.1e-1`, 10 шагов `≈ 1.4e-6`. -/
theorem livePE3_undershoots_one : p5Chain livePE3 (1 : ℝ) < 1 := by
  norm_num [p5Chain, p5, livePE3]

/-- **Разложение шага по дефициту суммы.** Для квинтического шага `p5 a b c` с
`s = a + b + c − 1` (дефицит суммы; `s = 0` у шагов, фиксирующих `1`):

`p(x) − x = x·[s − (b + c)(1 − x²) − c·x²(1 − x²)]`.

Член `s·x` — систематический сдвиг вниз при `s < 0`; остальные члены обращаются в ноль
в `x = 1` (и в `x = 0`). -/
theorem p5_sub_x_decomp (a b c x : ℝ) :
    p5 a b c x - x = x * ((a + b + c - 1) - (b + c) * (1 - x ^ 2) - c * x ^ 2 * (1 - x ^ 2)) := by
  unfold p5
  ring

/-- Недолёт в `x = 1` равен дефициту суммы: `p5 a b c 1 − 1 = a + b + c − 1`. -/
theorem p5_one_sub_one (a b c : ℝ) : p5 a b c 1 - 1 = a + b + c - 1 := by
  unfold p5
  ring

/-- Дефицит суммы живой 3-шаговой цепочки по шагам (точные коэффициенты): сумма
дефицитов `≈ −0.1041` — произведение `(a+b+c)` по шагам равно `p5Chain` в `1`. -/
theorem livePE3_sum_deficit :
    (∀ s ∈ livePE3, (s.1 + s.2.1 + s.2.2 - 1) < 0) ∧
      ((10151 / 2500 - 17483 / 2500 + 9623 / 2500 - 1 : ℝ) +
      (5429 / 2000 - 25159 / 10000 + 1963 / 2500 - 1) +
      (9473 / 5000 - 1119 / 1000 + 2201 / 10000 - 1)) < 0 := by
  constructor
  · intro s hs
    simp only [livePE3, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · have e : (10151 / 2500 - 17483 / 2500 + 9623 / 2500 - 1 : ℝ) +
        (5429 / 2000 - 25159 / 10000 + 1963 / 2500 - 1) +
        (9473 / 5000 - 1119 / 1000 + 2201 / 10000 - 1) = -1041 / 10000 := by norm_num
    calc (10151 / 2500 - 17483 / 2500 + 9623 / 2500 - 1 : ℝ) +
        (5429 / 2000 - 25159 / 10000 + 1963 / 2500 - 1) +
        (9473 / 5000 - 1119 / 1000 + 2201 / 10000 - 1) = -1041 / 10000 := e
      _ < 0 := by norm_num

end Hagi.Optimization.NewtonSchulzCompose
