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

/-! ## Квинтик `Sq` без перелёта: оптимальный начальный наклон `a = 9/4`

`Sq(x) = (9/4)x − (5/2)x³ + (5/4)x⁵` (`P2-345`): производная есть точный квадрат
`(5x²−3)²/4`, поэтому шаг **монотонен на всей прямой** и **не имеет перелёта**:
на `[0,1]` он возрастает от `0` до ровно `1`. Среди семейства квинтиков с двойным
корнем производной `p' = k(x²−r)²`, нормированных `p(1) = 1`, наклон в нуле равен
`r²/(r²−2r/3+1/5)` и **максимален при `r = 3/5`**, где достигает `9/4` — то есть `Sq`
единственный в семействе с наибольшей начальной скоростью при нулевом перелёте. -/

/-- Семейство квинтиков с двойным корнем производной: `p' = k(x²−r)²`. -/
noncomputable def sqFam (k r x : ℝ) : ℝ := k * (x ^ 5 / 5 - 2 * r * x ^ 3 / 3 + r ^ 2 * x)

/-- Производная семейства — точный квадрат, поэтому монотонность при `k ≥ 0` бесплатна. -/
theorem sqFam_hasDerivAt (k r x : ℝ) :
    HasDerivAt (sqFam k r) (k * (x ^ 2 - r) ^ 2) x := by
  have h : sqFam k r = fun y => k * (y ^ 5 / 5 - 2 * r * y ^ 3 / 3 + r ^ 2 * y) := rfl
  rw [h]
  have d5 : HasDerivAt (fun y : ℝ => y ^ 5 / 5) (5 * x ^ 4 / 5) x := by
    have := (hasDerivAt_pow 5 x).div_const 5; simpa using this
  have d3 : HasDerivAt (fun y : ℝ => 2 * r * y ^ 3 / 3) (2 * r * (3 * x ^ 2) / 3) x := by
    have := ((hasDerivAt_pow 3 x).const_mul (2 * r)).div_const 3; simpa using this
  have d1 : HasDerivAt (fun y : ℝ => r ^ 2 * y) (r ^ 2) x := by
    simpa using (hasDerivAt_id x).const_mul (r ^ 2)
  have s := ((d5.sub d3).add d1).const_mul k
  convert s using 1
  ring

/-- **Производная `Sq` — точный квадрат**: `((9/4)x − (5/2)x³ + (5/4)x⁵)' = (5x²−3)²/4`. -/
theorem sq_hasDerivAt (x : ℝ) :
    HasDerivAt (p5 (9/4) (-5/2) (5/4)) ((5 * x ^ 2 - 3) ^ 2 / 4) x := by
  have hf : p5 (9/4) (-5/2) (5/4) = fun y => (9/4) * y + (-5/2) * y ^ 3 + (5/4) * y ^ 5 := by
    funext y; simp only [p5]
  rw [hf]
  have d1 : HasDerivAt (fun y : ℝ => (9/4) * y) (9/4) x := by
    simpa using (hasDerivAt_id x).const_mul (9/4)
  have d3 : HasDerivAt (fun y : ℝ => (-5/2) * y ^ 3) ((-5/2) * (3 * x ^ 2)) x := by
    have := (hasDerivAt_pow 3 x).const_mul (-5/2); simpa using this
  have d5 : HasDerivAt (fun y : ℝ => (5/4) * y ^ 5) ((5/4) * (5 * x ^ 4)) x := by
    have := (hasDerivAt_pow 5 x).const_mul (5/4); simpa using this
  have s := (d1.add d3).add d5
  convert s using 1
  ring

/-- **`Sq` монотонен на всей прямой** (не только на окне сингулярных значений). -/
theorem sq_monotone : Monotone (p5 (9/4) (-5/2) (5/4)) := by
  apply monotone_of_deriv_nonneg
  · intro x; exact (sq_hasDerivAt x).differentiableAt
  · intro x
    rw [(sq_hasDerivAt x).deriv]
    positivity

/-- **`Sq(1) = 1`**: шаг доводит `1` в `1` точно. -/
theorem sq_fix_one : p5 (9/4) (-5/2) (5/4) 1 = 1 := by simp only [p5]; norm_num

/-- **Перелёта нет**: на `[0,1]` шаг не превышает `1`. -/
theorem sq_le_one {x : ℝ} (hx1 : x ≤ 1) : p5 (9/4) (-5/2) (5/4) x ≤ 1 := by
  have := sq_monotone hx1
  rwa [sq_fix_one] at this

/-- **Шаг неотрицателен** при `x ≥ 0` (факторизация `x·(5(x²−1)²+4)/4`). -/
theorem sq_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ p5 (9/4) (-5/2) (5/4) x := by
  have h : p5 (9/4) (-5/2) (5/4) x = x * (5 * (x ^ 2 - 1) ^ 2 + 4) / 4 := by
    simp only [p5]; ring
  rw [h]
  have h2 : 0 ≤ 5 * (x ^ 2 - 1) ^ 2 + 4 := by positivity
  positivity

/-- Знаменатель нормировки семейства положителен при любом `r`. -/
theorem sqFam_denom_pos (r : ℝ) : 0 < r ^ 2 - 2 * r / 3 + 1 / 5 := by
  nlinarith [mul_self_nonneg (r - 1 / 3)]

/-- **`Sq` — это элемент семейства** при `r = 3/5`, `k = 25/4`. -/
theorem sq_eq_sqFam (x : ℝ) : p5 (9/4) (-5/2) (5/4) x = sqFam (25/4) (3/5) x := by
  simp only [p5, sqFam]; ring

/-- **ОПТИМАЛЬНОСТЬ НАКЛОНА.** В семействе с двойным корнем производной, нормированном
    `p(1) = 1`, начальный наклон равен `r²/(r²−2r/3+1/5)` и **не превосходит `9/4`**. -/
theorem sq_slope_le (r : ℝ) : r ^ 2 / (r ^ 2 - 2 * r / 3 + 1 / 5) ≤ 9 / 4 := by
  have hd := sqFam_denom_pos r
  rw [div_le_iff₀ hd]
  nlinarith [mul_self_nonneg (r - 3 / 5)]

/-- Равенство в `sq_slope_le` достигается **ровно при `r = 3/5`** — то есть `Sq` единственный
    в семействе с наибольшей начальной скоростью при нулевом перелёте. -/
theorem sq_slope_eq_iff (r : ℝ) :
    r ^ 2 / (r ^ 2 - 2 * r / 3 + 1 / 5) = 9 / 4 ↔ r = 3 / 5 := by
  have hd := sqFam_denom_pos r
  constructor
  · intro h
    rw [div_eq_iff (ne_of_gt hd)] at h
    have : 5 * (r - 3 / 5) ^ 2 = 0 := by nlinarith
    have h2 : (r - 3 / 5) ^ 2 = 0 := by nlinarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
    linarith
  · intro h; rw [h]; norm_num

/-- **`Sq` переводит `[0,1]` в себя**: нижняя `0` и верхняя `1` одновременно —
    `Sq` как экземпляр интерфейса сертификата. -/
theorem sq_polarCert : PolarStepCert (9/4) (-5/2) (5/4) 0 1 0 1 := by
  intro x hx0 hx1
  exact ⟨sq_nonneg hx0, sq_le_one hx1⟩

/-- **Цепочка любой длины без перелёта**: сколько бы раз ни применяли `Sq`
    на `[0,1]`, граница `1` держится — POLAR_STEPS итераций безопасны. -/
theorem sq_chainCert (n : ℕ) :
    PolarChainCert 0 1
      (List.replicate n ((9/4 : ℝ), (-5/2 : ℝ), (5/4 : ℝ))) 0 1 := by
  induction n with
  | zero =>
    simpa using PolarChainCert.nil (lo := (0:ℝ)) (hi := (1:ℝ))
      (BL := 0) (BH := 1) le_rfl le_rfl
  | succ k ih =>
    rw [List.replicate_succ]
    exact PolarChainCert.cons sq_polarCert ih

/-- **Граница `BH = 1` у `Sq` не ослабляема**: достигается при `x = 1`. -/
theorem sq_upper_tight (BH' : ℝ)
    (h : PolarStepCert (9/4) (-5/2) (5/4) 0 1 0 BH') : 1 ≤ BH' := by
  have := polar_step_upper_bound_tight (9/4) (-5/2) (5/4) 0 1 0 1 sq_polarCert
    1 (by norm_num) (by norm_num) sq_fix_one BH' h
  simpa using this

/-- **`Sq` чинит дефект `livePE3`**: живая схема перелетает `1` в точке `3/5`, `Sq` — нет. -/
theorem sq_fixes_livePE3_overshoot :
    1 < p5Chain livePE3 (3 / 5 : ℝ) ∧ p5 (9/4) (-5/2) (5/4) (3 / 5 : ℝ) ≤ 1 := by
  refine ⟨livePE3_overshoots_one, ?_⟩
  exact sq_le_one (by norm_num)

/-! ## Композиция `Sq³·T2²`: оба множителя — самопереводы `[0,1]`, значит цепочка сертифицируема

Отчёт о C-прототипе предложил композицию `Sq` (трижды) и `T2` (дважды) как замену живому
`livePE3`. Здесь показано, что **оба** многочлена — самопереводы `[0,1]` (`Sq` и `T2` имеют
производные точные квадраты и `p(1) = 1`), поэтому **любая** их композиция остаётся в `[0,1]`:
сертификат `BH = 1` получается бесплатно, в отличие от `livePE3`, который доказуемо
перелетает (`livePE3_overshoots_one`). -/

/-- Второй многочлен композиции: `T2 = (15/8, −10/8, 3/8)`. -/
noncomputable def t2 : ℝ → ℝ := fun x => p5 (15/8) (-10/8) (3/8) x

/-- Производная `T2` — тоже **точный квадрат**: `15/8·(1−x²)²`, поэтому `T2` монотонен. -/
theorem t2_hasDerivAt (x : ℝ) : HasDerivAt t2 (15/8 * (1 - x ^ 2) ^ 2) x := by
  have h : t2 = fun y => (15/8) * y + (-10/8) * y ^ 3 + (3/8) * y ^ 5 := by
    funext y; simp only [t2, p5]
  rw [h]
  have d1 : HasDerivAt (fun y : ℝ => (15/8) * y) (15/8) x := by
    simpa using (hasDerivAt_id x).const_mul (15/8)
  have d3 : HasDerivAt (fun y : ℝ => (-10/8) * y ^ 3) ((-10/8) * (3 * x ^ 2)) x := by
    have := (hasDerivAt_pow 3 x).const_mul (-10/8); simpa using this
  have d5 : HasDerivAt (fun y : ℝ => (3/8) * y ^ 5) ((3/8) * (5 * x ^ 4)) x := by
    have := (hasDerivAt_pow 5 x).const_mul (3/8); simpa using this
  have s := (d1.add d3).add d5
  convert s using 1
  ring

theorem t2_monotone : Monotone t2 := by
  apply monotone_of_deriv_nonneg
  · intro x; exact (t2_hasDerivAt x).differentiableAt
  · intro x
    rw [(t2_hasDerivAt x).deriv]
    positivity

theorem t2_fix_one : t2 1 = 1 := by simp only [t2, p5]; norm_num

theorem t2_le_one {x : ℝ} (hx1 : x ≤ 1) : t2 x ≤ 1 := by
  have h := t2_monotone hx1
  rwa [t2_fix_one] at h

theorem t2_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ t2 x := by
  have h : t2 x = x * (3 * (x ^ 2 - 5 / 3) ^ 2 + 20 / 3) / 8 := by
    simp only [t2, p5]; ring
  rw [h]
  have h2 : 0 ≤ 3 * (x ^ 2 - 5 / 3) ^ 2 + 20 / 3 := by positivity
  positivity

/-- **`T2` переводит `[0,1]` в себя** — как и `Sq`. -/
theorem t2_polarCert : PolarStepCert (15/8) (-10/8) (3/8) 0 1 0 1 := by
  intro x hx0 hx1
  exact ⟨t2_nonneg hx0, t2_le_one hx1⟩

/-- **Композиция `Sq³` затем `T2²` сертифицируема**: `[0,1]` в себя, перелёта нет. -/
theorem sq3t2_chainCert :
    PolarChainCert 0 1
      [((9/4 : ℝ), (-5/2 : ℝ), (5/4 : ℝ)), ((9/4 : ℝ), (-5/2 : ℝ), (5/4 : ℝ)),
       ((9/4 : ℝ), (-5/2 : ℝ), (5/4 : ℝ)), ((15/8 : ℝ), (-10/8 : ℝ), (3/8 : ℝ)),
       ((15/8 : ℝ), (-10/8 : ℝ), (3/8 : ℝ))] 0 1 :=
  PolarChainCert.cons sq_polarCert (PolarChainCert.cons sq_polarCert
    (PolarChainCert.cons sq_polarCert (PolarChainCert.cons t2_polarCert
      (PolarChainCert.cons t2_polarCert
        (PolarChainCert.nil (lo := (0:ℝ)) (hi := (1:ℝ)) (BL := 0) (BH := 1) le_rfl le_rfl)))))

/-- **Композиция не перелетает там, где `livePE3` перелетает**: при `x = 3/5` живая цепочка
    даёт `> 1`, композиция — `≤ 1`. -/
theorem sq3t2_vs_livePE3 :
    1 < p5Chain livePE3 (3 / 5 : ℝ) ∧
      p5Chain [((9/4 : ℝ), (-5/2 : ℝ), (5/4 : ℝ)), ((9/4 : ℝ), (-5/2 : ℝ), (5/4 : ℝ)),
        ((9/4 : ℝ), (-5/2 : ℝ), (5/4 : ℝ)), ((15/8 : ℝ), (-10/8 : ℝ), (3/8 : ℝ)),
        ((15/8 : ℝ), (-10/8 : ℝ), (3/8 : ℝ))] (3 / 5 : ℝ) ≤ 1 := by
  refine ⟨livePE3_overshoots_one, ?_⟩
  norm_num [p5Chain, p5]

/-- Композиция монотонна, если монотонен каждый её множитель (шаг индукции). -/
theorem p5Chain_monotone_cons {a b c : ℝ} {rest : List (ℝ × ℝ × ℝ)}
    (h : Monotone (p5 a b c)) (hrest : Monotone (p5Chain rest)) :
    Monotone (p5Chain ((a, b, c) :: rest)) := by
  intro x y hxy
  exact hrest (h hxy)

/-- `T2` как `p5` (defeq к `t2`). -/
theorem t2_monotone_p5 : Monotone (p5 (15/8) (-10/8) (3/8)) := t2_monotone

/-- **Композиция `Sq³·T2²` монотонна** — все её множители имеют точный квадрат производной. -/
theorem sq3t2_monotone :
    Monotone (p5Chain [((9/4 : ℝ), (-5/2 : ℝ), (5/4 : ℝ)), ((9/4 : ℝ), (-5/2 : ℝ), (5/4 : ℝ)),
      ((9/4 : ℝ), (-5/2 : ℝ), (5/4 : ℝ)), ((15/8 : ℝ), (-10/8 : ℝ), (3/8 : ℝ)),
      ((15/8 : ℝ), (-10/8 : ℝ), (3/8 : ℝ))]) := by
  apply p5Chain_monotone_cons sq_monotone
  apply p5Chain_monotone_cons sq_monotone
  apply p5Chain_monotone_cons sq_monotone
  apply p5Chain_monotone_cons t2_monotone_p5
  apply p5Chain_monotone_cons t2_monotone_p5
  intro x y hxy
  exact hxy

/-- **Нижняя граница на `[1/10, 1]`**: минимум композиции — в левом конце (монотонность), и
    там значение `> 999996/1000000`. Это формальная версия числа `0.999997` из отчёта: точное
    значение в `1/10` равно `0.9999969…`, поэтому более сильная граница `9999969/10000000`
    **неверна** (проверено). -/
theorem sq3t2_ge_1_10 {x : ℝ} (hx : 1 / 10 ≤ x) :
    (999996 : ℝ) / 1000000 ≤
      p5Chain [((9/4 : ℝ), (-5/2 : ℝ), (5/4 : ℝ)), ((9/4 : ℝ), (-5/2 : ℝ), (5/4 : ℝ)),
        ((9/4 : ℝ), (-5/2 : ℝ), (5/4 : ℝ)), ((15/8 : ℝ), (-10/8 : ℝ), (3/8 : ℝ)),
        ((15/8 : ℝ), (-10/8 : ℝ), (3/8 : ℝ))] x := by
  have hmono := sq3t2_monotone hx
  have hval : (999996 : ℝ) / 1000000 <
      p5Chain [((9/4 : ℝ), (-5/2 : ℝ), (5/4 : ℝ)), ((9/4 : ℝ), (-5/2 : ℝ), (5/4 : ℝ)),
        ((9/4 : ℝ), (-5/2 : ℝ), (5/4 : ℝ)), ((15/8 : ℝ), (-10/8 : ℝ), (3/8 : ℝ)),
        ((15/8 : ℝ), (-10/8 : ℝ), (3/8 : ℝ))] (1 / 10) := by
    norm_num [p5Chain, p5]
  linarith

/-- **Сертификат композиции на окне `[1/10, 1]`**: нижняя граница `0.999996` и верхняя `1`
    одновременно — то, чего у `livePE3` нет (`livePE3_overshoots_one`). -/
theorem sq3t2_cert_unit {x : ℝ} (hx : 1 / 10 ≤ x) (hx1 : x ≤ 1) :
    (999996 : ℝ) / 1000000 ≤
      p5Chain [((9/4 : ℝ), (-5/2 : ℝ), (5/4 : ℝ)), ((9/4 : ℝ), (-5/2 : ℝ), (5/4 : ℝ)),
        ((9/4 : ℝ), (-5/2 : ℝ), (5/4 : ℝ)), ((15/8 : ℝ), (-10/8 : ℝ), (3/8 : ℝ)),
        ((15/8 : ℝ), (-10/8 : ℝ), (3/8 : ℝ))] x ∧
      p5Chain [((9/4 : ℝ), (-5/2 : ℝ), (5/4 : ℝ)), ((9/4 : ℝ), (-5/2 : ℝ), (5/4 : ℝ)),
        ((9/4 : ℝ), (-5/2 : ℝ), (5/4 : ℝ)), ((15/8 : ℝ), (-10/8 : ℝ), (3/8 : ℝ)),
        ((15/8 : ℝ), (-10/8 : ℝ), (3/8 : ℝ))] x ≤ 1 := by
  refine ⟨sq3t2_ge_1_10 hx, ?_⟩
  have hcert := polar_express_compose_cert sq3t2_chainCert (x := x) (by linarith) hx1
  exact hcert.2

end Hagi.Optimization.NewtonSchulzCompose
