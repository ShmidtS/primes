/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Math.Info.InfoCore
import Hagi.Math.Foundations.Hoeffding

set_option linter.style.header false
/-! # Устойчивость PoE logZ во втором порядке — точный закон (1/8)·ΣwR² на эксперта

Для нормировщика произведения экспертов

`Z_w = Σ_v exp(Σ_i w_i·z_{i,v})`

(= статистическая сумма геометрического пула из `geometric_pool_identity`, с нормировщиками
экспертов `Z_i = Σ_v exp(z_{i,v})`) приближение «быстрого вывода» — это нормировщик ЛИНЕЙНОГО пула

`Z_approx = Π_i Z_i^{w_i}` (log Z_approx = Σ_i w_i·log Z_i),

требующий лишь арифметики скорости softmax. Этот модуль сертифицирует приближение точным законом
второго порядка

`|log Z_w − log Z_approx| ≤ (1/8)·Σ_i w_i·(R_i)²`,

где `R_i` доминирует над размахом центрированного отклонения эксперта i от усреднённого среднего
`μ = Σ_l w_l·z_l`: `∀ u v, (z i u − μ u) − (z i v − μ v) ≤ R i` (`poe_logZ_second_order`).

**Маршрут** (три столпа, без аппарата Гессе):

1. **Лемма Хёфдинга, конечная форма** (`mgf_hoeffding_ab`, `mgf_hoeffding`): для вероятностного
вектора `q` и `h` с размахом ≤ D `log E_q[e^h] ≤ E_q[h] + D²/8`. Доказательство: оценка хордой для
exp (выпуклость на [a,b] — маршрут) сводится к двухточечной MGF Бернулли
`1 − θ + θ·e^s ≤ e^{θs + s²/8}` (`bern_mgf_bound`), доказанной анализом: F(s) = θs + s²/8 −
log(1−θ+θeˢ) имеет F(0) = F'(0) = 0 и монотонный наклон по оценке бернуллиевской дисперсии ρ(1−ρ) ≤
¼. Это трансцендентный шаг (b−a)²/8, отсутствующий в Mathlib, в нужном здесь направлении.

2. **Оценки отклонения log-sum-exp** (`lse_shift_lower`, `lse_shift_upper`): отклонение lse от `x` к
y равно `log E_{σ(x)}[e^{y−x}]`; столп 1 даёт верхнюю оценку второго порядка, exp-Йенсен — нижнюю
(оценку опорной гиперплоскости).

3. **Сборка** (`poe_logZ_second_order`): `lse_shift_upper` для каждого эксперта при x:= μ
(УСРЕДНЁННОЕ СРЕДНЕЕ), y:= z i, затем взвешивание на w i и суммирование — линейные члены сокращаются
В ТОЧНОСТИ (после перестановки суммирования каждый равен σ(μ)_v · Σ_i w_i(z_i v − μ v) = σ(μ)_v · 0,
тождество центрирования `sum_w_center`). Знак разрыва даёт `lse_shift_lower` (Йенсен в центре через
`weighted_center_le`).

**Почему форма с размахом на эксперта, а не попарный закон.** Утверждался попарный закон
`|·| ≤ (1/8)·Σ_{i,j} w_i w_j D_{ij}²` с D — попарным диаметром логитов. Эта форма ЛОЖНА —
контрпример z₁ = (1,−1), z₂ = (0,0), w = (½,½): истинный разрыв равен ½·log[cosh(1)/cosh²(½)] ≈
0.0968 > ⅛·ΣΣ w w D² = 0.0625. Точный закон — форма с размахом на эксперта выше (константа 1/8,
асимптотически точная: z₁ = (A,−A), z₂ = (−A,A), равные веса, R = 2A дают разрыв = log cosh A ~ A²/2
= R²/8). При попарной гипотезе о диаметре доказуемая константа равна ½ (`poe_logZ_pairwise`, через R
i:= 2·Σ_j w_j D_ij и взвешенный Коши–Буняковского `weighted_var_bound`). Форма M²/8 на токен верна
как `poe_softmax_speed` — когда разброс каждого эксперта вокруг μ ≤ M (случай K = 2 имеет μ =
середина, что восстанавливает попарное утверждение).

**Предписание для исполнения** (`poe_softmax_speed`, `poe_sequence_speed`): при центрированном
размахе на токен ≤ M_t ошибка нормировщика на токен у пула PoE со скоростью softmax ≤ M_t²/8 —
вычислять логиты усреднённого среднего плюс поправку, без произведений длинных экспонент;
произведение по всей последовательности компонуется сложением разрывов по токенам: полная ошибка ≤
(1/8)·Σ_t M_t² (никакого сокращения между токенами не утверждается).

















-/

open Finset Real

namespace Hagi.Energy

/-! ## (Столпы Хёфдинга делегированы в Foundations.Hoeffding) -/

/-! ## Столп 2: оценки отклонения log-sum-exp -/

/-- Softmax логитов `x` по конечному словарю: мост-псевдоним `Hagi.Prelude.softDef` (см.
`smax_eq_softDef`). -/
noncomputable def smax {V : Type} [Fintype V] (x : V → ℝ) : V → ℝ :=
  Hagi.Prelude.softDef x

/-- Мост: `smax` по определению есть `Hagi.Prelude.softDef`. -/
theorem smax_eq_softDef {V : Type} [Fintype V] (x : V → ℝ) :
    smax x = Hagi.Prelude.softDef x := rfl

theorem sum_exp_pos {V : Type} [Fintype V] [Nonempty V] (x : V → ℝ) :
    0 < ∑ v, Real.exp (x v) :=
  Finset.sum_pos (fun _v _ => Real.exp_pos _) Finset.univ_nonempty

theorem smax_pos {V : Type} [Fintype V] [Nonempty V] (x : V → ℝ) (v : V) :
    0 < smax x v :=
  div_pos (Real.exp_pos _) (sum_exp_pos x)

theorem smax_nonneg {V : Type} [Fintype V] [Nonempty V] (x : V → ℝ) (v : V) :
    0 ≤ smax x v :=
  le_of_lt (smax_pos x v)

theorem smax_sum_one {V : Type} [Fintype V] [Nonempty V] (x : V → ℝ) :
    ∑ v, smax x v = 1 := by
  have hdiv : ∑ v, Real.exp (x v) / ∑ u, Real.exp (x u)
      = (∑ v, Real.exp (x v)) / ∑ u, Real.exp (x u) :=
    (Finset.sum_div _ _ _).symm
  unfold smax Hagi.Prelude.softDef
  rw [hdiv, div_self (ne_of_gt (sum_exp_pos x))]

theorem sum_smax_exp {V : Type} [Fintype V] [Nonempty V] {x : V → ℝ}
    (g : V → ℝ) :
    ∑ v, smax x v * Real.exp (g v)
      = (∑ v, Real.exp (x v + g v)) / (∑ v, Real.exp (x v)) := by
  have hterm : ∀ v : V, smax x v * Real.exp (g v)
      = Real.exp (x v + g v) / (∑ u, Real.exp (x u)) := by
    intro v
    unfold smax Hagi.Prelude.softDef
    rw [div_mul_eq_mul_div]
    congr 1
    rw [← Real.exp_add]
  rw [Finset.sum_congr rfl (fun v _ => hterm v), Finset.sum_div]

/-- **Оценка опорной гиперплоскости (первого порядка) для lse**: `lse(x) + ⟨σ(x), y − x⟩ ≤ lse(y)` —
exp-Йенсен в мере softmax `x`.
 -/
theorem lse_shift_lower {V : Type} [Fintype V] [Nonempty V] (x y : V → ℝ) :
    Real.log (∑ v, Real.exp (x v)) + ∑ v, smax x v * (y v - x v)
      ≤ Real.log (∑ v, Real.exp (y v)) := by
  have hZx := sum_exp_pos x
  have hZy := sum_exp_pos y
  have hjen := (convexOn_exp : ConvexOn ℝ Set.univ Real.exp).map_sum_le
    (t := Finset.univ) (w := smax x) (p := fun v => y v - x v)
    (fun v _ => smax_nonneg x v) (smax_sum_one x)
    (fun v _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hjen
  have hE : ∑ v, smax x v * Real.exp (y v - x v)
      = (∑ v, Real.exp (y v)) / (∑ v, Real.exp (x v)) := by
    rw [sum_smax_exp (x := x) (fun v => y v - x v)]
    congr 1
    exact Finset.sum_congr rfl (fun v _ => by
      congr 1
      ring)
  rw [hE] at hjen
  have hlog := Real.log_le_log (Real.exp_pos _) hjen
  rw [Real.log_div (ne_of_gt hZy) (ne_of_gt hZx)] at hlog
  have hexplog : Real.log (Real.exp (∑ v, smax x v * (y v - x v)))
      = ∑ v, smax x v * (y v - x v) := Real.log_exp _
  rw [hexplog] at hlog
  linarith

/-- **Оценка второго порядка (Хёфдинга) для lse**: отклонение `lse(y) − lse(x)` превосходит член
первого порядка не более чем на `r²/8`, коль скоро размах `y − x` доминируется величиной r.
 -/
theorem lse_shift_upper {V : Type} [Fintype V] [Nonempty V] (x y : V → ℝ)
    (r : ℝ) (hr : ∀ u v, (y u - x u) - (y v - x v) ≤ r) :
    Real.log (∑ v, Real.exp (y v)) ≤ Real.log (∑ v, Real.exp (x v))
      + ∑ v, smax x v * (y v - x v) + r ^ 2 / 8 := by
  have hZx := sum_exp_pos x
  have hZy := sum_exp_pos y
  have hH := Hagi.Foundations.mgf_hoeffding (smax x) (fun v => y v - x v)
    (fun v => smax_nonneg x v) (smax_sum_one x) r hr
  have hE : ∑ v, smax x v * Real.exp ((fun v => y v - x v) v)
      = (∑ v, Real.exp (y v)) / (∑ v, Real.exp (x v)) := by
    rw [sum_smax_exp (x := x) (fun v => y v - x v)]
    congr 1
    exact Finset.sum_congr rfl (fun v _ => by
      congr 1
      ring)
  rw [hE] at hH
  rw [Real.log_div (ne_of_gt hZy) (ne_of_gt hZx)] at hH
  linarith


/-! ## Столп 3: лемма сборки со взвешенным центром -/

/-- Если каждое `c + ⟨q, d x⟩ ≤ F x` и `d` центрированы по весам ρ (`∑ ρ d = 0` поточечно), то
`c ≤ ∑ ρ F` — паттерн Йенсена в центре, дважды используемый в основной теореме.
 -/
theorem weighted_center_le {X V : Type} [Fintype X] [Fintype V] [Nonempty V]
    (F : X → ℝ) (c : ℝ) (ρ : X → ℝ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : ∑ x, ρ x = 1)
    (q : V → ℝ) (_hq0 : ∀ v, 0 ≤ q v) (_hq1 : ∑ v, q v = 1)
    (d : X → V → ℝ) (hd : ∀ v, ∑ x, ρ x * (d x v) = 0)
    (hlow : ∀ x, c + ∑ v, q v * d x v ≤ F x) :
    c ≤ ∑ x, ρ x * F x := by
  have hsum : ∑ x, ρ x * (c + ∑ v, q v * d x v) ≤ ∑ x, ρ x * F x :=
    Finset.sum_le_sum (fun x _ =>
      mul_le_mul_of_nonneg_left (hlow x) (hρ0 x))
  have hsplit : ∀ x : X, ρ x * (c + ∑ v, q v * d x v)
      = ρ x * c + ρ x * ∑ v, q v * d x v := fun x => by ring
  have hcross : ∑ x, ρ x * ∑ v, q v * d x v
      = ∑ v, q v * ∑ x, ρ x * d x v := by
    have hstep1 : ∀ x : X, ρ x * ∑ v, q v * d x v
        = ∑ v, ρ x * (q v * d x v) := fun x =>
      Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl (fun x _ => hstep1 x), Finset.sum_comm]
    have hstep2 : ∀ v : V, ∑ x, ρ x * (q v * d x v)
        = q v * ∑ x, ρ x * d x v := by
      intro v
      rw [Finset.sum_congr rfl (fun x _ => (by ring :
        ρ x * (q v * d x v) = q v * (ρ x * d x v))), ← Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun v _ => hstep2 v)]
  have hkey : ∑ x, ρ x * (c + ∑ v, q v * d x v)
      = ∑ x, ρ x * c + ∑ v, q v * ∑ x, ρ x * d x v := by
    rw [Finset.sum_congr rfl (fun x _ => hsplit x), Finset.sum_add_distrib,
      hcross]
  rw [hkey, ← Finset.sum_mul, hρ1, one_mul] at hsum
  have hzero : ∑ v, q v * ∑ x, ρ x * d x v = 0 := by
    have hterm : ∀ v : V, q v * ∑ x, ρ x * d x v = 0 := by
      intro v
      rw [hd v, mul_zero]
    rw [Finset.sum_congr rfl (fun v _ => hterm v)]
    simp
  rw [hzero, add_zero] at hsum
  exact hsum

/-! ## Тождества взвешенной алгебры -/

theorem sum_w_center {K V : Type} [Fintype K] (z : K → V → ℝ) (w : K → ℝ)
    (hw1 : ∑ i, w i = 1) (v : V) :
    ∑ i, w i * (z i v - ∑ l, w l * z l v) = 0 := by
  have hsplit : ∀ i : K, w i * (z i v - ∑ l, w l * z l v)
      = w i * z i v - w i * (∑ l, w l * z l v) := fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_sub_distrib,
    ← Finset.sum_mul, hw1, one_mul, sub_self]

/-! ## Основная теорема: точный закон (1/8)·ΣwR² на эксперта -/

/-- ** Основная теорема: устойчивость PoE logZ во втором порядке, точная форма с размахом на
эксперта.** Для логитов `z i: V → ℝ` экспертов i с весами пула `w` (неотрицательными, в сумме 1)
пусть

`Z_w = ∑ v exp(∑ i w i · z i v)` (статистическая сумма геометрического пула / PoE из
`geometric_pool_identity`) и

`Z_approx = ∏ i Z_i^{w i}` с `Z_i = ∑ v exp(z i v)` (быстрое приближение линейным пулом,
`log Z_approx =
∑ i w i · log Z_i`).

Тогда ошибка приближения со скоростью softmax ограничена точным законом второго порядка

`|log Z_w − log Z_approx| ≤ (1/8)·∑_i w_i·(R i)²`,

где каждый `R i` доминирует над РАЗМАХОМ центрированного отклонения `z i − μ` вокруг усреднённого
среднего `μ = ∑_l w_l·z_l`: `∀ u v, (z i u − μ u) − (z i v − μ v) ≤ R i`.

Маршрут (намеренно без середин — см. заголовок модуля): оценка второго порядка на эксперта
`lse_shift_upper` в УСРЕДНЁННОМ СРЕДНЕМ `x:= μ, y:= z i` даёт
`lse(z i) ≤ lse(μ) + ⟨σ(μ), z i − μ⟩ + (R i)²/8`; после взвешивания на `w i` и суммирования линейные
члены сокращаются В ТОЧНОСТИ — после перестановки суммирования каждый равен
`σ(μ)_v · ∑_i w_i (z i v − μ v) = σ(μ)_v · 0` по тождеству центрирования (`sum_w_center`). Знак
разрыва даёт `lse_shift_lower` (Йенсен в центре, `weighted_center_le`).

Точность: два эксперта z₁ = (A,−A), z₂ = (−A,A), равные веса, R = 2A: разрыв равен
`log cosh A ~ A²/2 = R²/8` — асимптотически точная. ЗАМЕЧАНИЕ: попарная форма
`(1/8)·∑_{ij} w_i w_j D_ij²` ЛОЖНА (см. `poe_logZ_pairwise` и заголовок модуля); корректный точный
закон — форма с размахом на эксперта выше, а ½ — доказуемая попарная константа.





 -/
theorem poe_logZ_second_order {V K : Type} [Fintype V] [Nonempty V]
    [Fintype K]
    (z : K → V → ℝ) (w : K → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (R : K → ℝ)
    (hR : ∀ i u v,
      (z i u - ∑ l, w l * z l u) - (z i v - ∑ l, w l * z l v) ≤ R i) :
    abs (Real.log (∑ v, Real.exp (∑ i, w i * z i v))
         - ∑ i, w i * Real.log (∑ v, Real.exp (z i v)))
      ≤ (1 / 8) * ∑ i, w i * (R i) ^ 2 := by
  -- Step 1: the gap is nonnegative (Jensen at the pooled mean).
  have hgap0 : Real.log (∑ v, Real.exp (∑ l, w l * z l v))
      ≤ ∑ i, w i * Real.log (∑ v, Real.exp (z i v)) := by
    refine weighted_center_le
      (fun i => Real.log (∑ v, Real.exp (z i v)))
      (Real.log (∑ v, Real.exp (∑ l, w l * z l v))) w hw hw1
      (smax (fun v => ∑ l, w l * z l v))
      (fun v => smax_nonneg _ v) (smax_sum_one _)
      (fun i v => z i v - ∑ l, w l * z l v)
      (fun v => sum_w_center z w hw1 v)
      (fun i => lse_shift_lower (fun v => ∑ l, w l * z l v) (z i))
  -- Step 2: per-expert second-order bound at the pooled mean.
  have hper : ∀ i : K, Real.log (∑ v, Real.exp (z i v))
      ≤ Real.log (∑ v, Real.exp (∑ l, w l * z l v))
        + ∑ v, smax (fun u => ∑ l, w l * z l u) v
            * (z i v - ∑ l, w l * z l v)
        + (R i) ^ 2 / 8 := fun i =>
    lse_shift_upper (fun u => ∑ l, w l * z l u) (z i) (R i) (hR i)
  -- Step 3: weight and sum.
  have hsum : ∑ i, w i * Real.log (∑ v, Real.exp (z i v))
      ≤ ∑ i, w i * (Real.log (∑ v, Real.exp (∑ l, w l * z l v))
        + ∑ v, smax (fun u => ∑ l, w l * z l u) v
            * (z i v - ∑ l, w l * z l v)
        + (R i) ^ 2 / 8) :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hper i) (hw i))
  -- Step 4: the linear term vanishes (swap sums, factor σ(μ),
  -- centering identity).
  have hlin : ∑ i, w i * ∑ v, smax (fun u => ∑ l, w l * z l u) v
      * (z i v - ∑ l, w l * z l v) = 0 := by
    have hstep1 : ∀ i : K, w i * ∑ v, smax (fun u => ∑ l, w l * z l u) v
        * (z i v - ∑ l, w l * z l v)
        = ∑ v, w i * (smax (fun u => ∑ l, w l * z l u) v
          * (z i v - ∑ l, w l * z l v)) :=
      fun i => (Finset.mul_sum _ _ _)
    have hstep2 : ∀ v : V, ∑ i, w i * (smax (fun u => ∑ l, w l * z l u) v
        * (z i v - ∑ l, w l * z l v))
        = smax (fun u => ∑ l, w l * z l u) v
          * ∑ i, w i * (z i v - ∑ l, w l * z l v) := by
      intro v
      rw [Finset.sum_congr rfl (fun i _ => (by ring :
        w i * (smax (fun u => ∑ l, w l * z l u) v
          * (z i v - ∑ l, w l * z l v))
        = smax (fun u => ∑ l, w l * z l u) v
          * (w i * (z i v - ∑ l, w l * z l v)))), ← Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun i _ => hstep1 i), Finset.sum_comm,
      Finset.sum_congr rfl (fun v _ => hstep2 v)]
    have hterm : ∀ v : V, smax (fun u => ∑ l, w l * z l u) v
        * ∑ i, w i * (z i v - ∑ l, w l * z l v) = 0 := by
      intro v
      rw [sum_w_center z w hw1 v, mul_zero]
    rw [Finset.sum_congr rfl (fun v _ => hterm v)]
    simp
  -- Step 5: flatten the weighted constant and tail.
  have hterm : ∀ i : K, w i * (Real.log (∑ v, Real.exp (∑ l, w l * z l v))
      + ∑ v, smax (fun u => ∑ l, w l * z l u) v
          * (z i v - ∑ l, w l * z l v)
      + (R i) ^ 2 / 8)
      = w i * Real.log (∑ v, Real.exp (∑ l, w l * z l v))
        + w i * (∑ v, smax (fun u => ∑ l, w l * z l u) v
            * (z i v - ∑ l, w l * z l v))
        + w i * ((R i) ^ 2 / 8) := fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i),
    Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hA : ∑ i, w i * Real.log (∑ v, Real.exp (∑ l, w l * z l v))
      = Real.log (∑ v, Real.exp (∑ l, w l * z l v)) := by
    rw [← Finset.sum_mul, hw1, one_mul]
  have hRt : ∑ i, w i * ((R i) ^ 2 / 8)
      = (1 / 8) * ∑ i, w i * (R i) ^ 2 := by
    have hsplit : ∀ i : K, w i * ((R i) ^ 2 / 8)
        = (1 / 8) * (w i * (R i) ^ 2) := fun i => by ring
    rw [Finset.sum_congr rfl (fun i _ => hsplit i), ← Finset.mul_sum]
  rw [hA, hlin, hRt] at hsum
  -- Step 6: assemble the absolute value (the gap is ≥ 0).
  rw [abs_of_nonpos (by linarith)]
  linarith

/-! ## Следствия -/

/-- **Форма для исполнения с равномерным размахом**: если центрированное отклонение каждого эксперта
от усреднённого среднего имеет размах ≤ M, ошибка нормировщика на токен у пула PoE со скоростью
softmax ≤ M²/8 — вычислять логиты усреднённого среднего плюс поправку M²/8, без произведений длинных
экспонент. (Здесь разброс каждого эксперта вокруг μ ≤ M — случай K = 2 имеет μ = середина, что
восстанавливает попарное утверждение.)

 -/
theorem poe_softmax_speed {V K : Type} [Fintype V] [Nonempty V] [Fintype K]
    (z : K → V → ℝ) (w : K → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (M : ℝ)
    (hM : ∀ i u v,
      (z i u - ∑ l, w l * z l u) - (z i v - ∑ l, w l * z l v) ≤ M) :
    abs (Real.log (∑ v, Real.exp (∑ i, w i * z i v))
         - ∑ i, w i * Real.log (∑ v, Real.exp (z i v)))
      ≤ M ^ 2 / 8 := by
  have h := poe_logZ_second_order z w hw hw1 (fun _ => M) hM
  have hsumR : ∑ i, w i * ((fun _ => (M : ℝ)) i) ^ 2 = M ^ 2 := by
    simp only []
    rw [← Finset.sum_mul, hw1, one_mul]
  rw [hsumR] at h
  have hconv : (1 / 8) * M ^ 2 = M ^ 2 / 8 := by ring
  linarith

/-- Разложение центрированного отклонения в попарные разности:
`z i v − μ v = ∑_j w_j (z i v − z j v)`. -/
theorem sum_w_decomp {K V : Type} [Fintype K] (z : K → V → ℝ) (w : K → ℝ)
    (hw1 : ∑ i, w i = 1) (i : K) (v : V) :
    ∑ j, w j * (z i v - z j v) = z i v - ∑ l, w l * z l v := by
  have hsplit : ∀ j : K, w j * (z i v - z j v)
      = w j * z i v - w j * z j v := fun j => by ring
  rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_sub_distrib,
    ← Finset.sum_mul, hw1, one_mul]

/-- **Взвешенная оценка Коши–Буняковского / дисперсии**: для вероятностных весов `w`
`(∑_j w_j d_j)² ≤ ∑_j w_j d_j²`. Маршрут: раскрытие двойной суммы плюс `(d_j − d_k)² ≥ 0` (то есть
2ab ≤ a² + b²), затем веса в сумме дают 1 с каждой стороны.
 -/
theorem weighted_var_bound {K : Type} [Fintype K] (w : K → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (d : K → ℝ) :
    (∑ j, w j * d j) ^ 2 ≤ ∑ j, w j * (d j) ^ 2 := by
  set Q : ℝ := ∑ j, w j * (d j) ^ 2 with hQ
  have hprod : (∑ j, w j * d j) ^ 2
      = ∑ j, ∑ k, (w j * d j) * (w k * d k) := by
    rw [sq, Finset.sum_mul_sum]
  have hterm : ∀ j k : K, (w j * d j) * (w k * d k)
      ≤ w j * w k * ((d j) ^ 2 + (d k) ^ 2) / 2 := by
    intro j k
    have hww : (0:ℝ) ≤ w j * w k := mul_nonneg (hw j) (hw k)
    have hcs : d j * d k ≤ ((d j) ^ 2 + (d k) ^ 2) / 2 := by
      have h2 : (0:ℝ) ≤ (d j - d k) ^ 2 := sq_nonneg _
      nlinarith
    calc (w j * d j) * (w k * d k)
        = w j * w k * (d j * d k) := by ring
      _ ≤ w j * w k * (((d j) ^ 2 + (d k) ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left hcs hww
      _ = w j * w k * ((d j) ^ 2 + (d k) ^ 2) / 2 := by ring
  have hsumle : ∑ j, ∑ k, (w j * d j) * (w k * d k)
      ≤ ∑ j, ∑ k, w j * w k * ((d j) ^ 2 + (d k) ^ 2) / 2 :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hterm j k
  have hsplit : ∀ j k : K, w j * w k * ((d j) ^ 2 + (d k) ^ 2) / 2
      = (w j * w k * (d j) ^ 2 + w j * w k * (d k) ^ 2) / 2 :=
    fun j k => by ring
  have hf1 : ∑ j, ∑ k, w j * w k * (d j) ^ 2 = Q := by
    have hinner : ∀ j : K, ∑ k, w j * w k * (d j) ^ 2
        = w j * (d j) ^ 2 := by
      intro j
      rw [Finset.sum_congr rfl (fun k _ => (by ring :
        w j * w k * (d j) ^ 2 = w j * (d j) ^ 2 * w k)),
        ← Finset.mul_sum, hw1, mul_one]
    rw [Finset.sum_congr rfl (fun j _ => hinner j)]
  have hf2 : ∑ j, ∑ k, w j * w k * (d k) ^ 2 = Q := by
    have hinner : ∀ k : K, ∑ j, w j * w k * (d k) ^ 2
        = w k * (d k) ^ 2 := by
      intro k
      rw [Finset.sum_congr rfl (fun j _ => (by ring :
        w j * w k * (d k) ^ 2 = w k * (d k) ^ 2 * w j)),
        ← Finset.mul_sum, hw1, mul_one]
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun k _ => hinner k)]
  have hfinal : ∑ j, ∑ k, w j * w k * ((d j) ^ 2 + (d k) ^ 2) / 2
      = Q := by
    have h1 : ∀ j k : K, w j * w k * ((d j) ^ 2 + (d k) ^ 2) / 2
        = w j * w k * (d j) ^ 2 / 2 + w j * w k * (d k) ^ 2 / 2 :=
      fun j k => by ring
    have hsplit : ∑ j, ∑ k, w j * w k * ((d j) ^ 2 + (d k) ^ 2) / 2
        = ∑ j, ∑ k, w j * w k * (d j) ^ 2 / 2
          + ∑ j, ∑ k, w j * w k * (d k) ^ 2 / 2 := by
      rw [Finset.sum_congr rfl (fun j _ =>
        Finset.sum_congr rfl (fun k _ => h1 j k))]
      simp only [Finset.sum_add_distrib]
    have hdiv1 : ∑ j, ∑ k, w j * w k * (d j) ^ 2 / 2 = Q / 2 := by
      simp only [← Finset.sum_div]
      rw [hf1]
    have hdiv2 : ∑ j, ∑ k, w j * w k * (d k) ^ 2 / 2 = Q / 2 := by
      simp only [← Finset.sum_div]
      rw [hf2]
    rw [hsplit, hdiv1, hdiv2]
    ring
  calc (∑ j, w j * d j) ^ 2
      = ∑ j, ∑ k, (w j * d j) * (w k * d k) := hprod
    _ ≤ ∑ j, ∑ k, w j * w k * ((d j) ^ 2 + (d k) ^ 2) / 2 := hsumle
    _ = Q := hfinal

/-- ** Попарное следствие — честная константа ½.** Если `D` доминирует над попарными диаметрами
логитов (`∀ v, |z i v − z j v| ≤ D i j`),

`|log Z_w − log Z_approx| ≤ (1/2)·∑_{i,j} w_i w_j·(D_ij)²`.

Маршрут: `R i:= 2·∑_j w_j D_ij` доминирует над размахом центрированного отклонения через тождество
`(z i u − μ u) − (z i v − μ v) = ∑_j w_j[(z i u − z j u) − (z i v − z j v)]` (каждая скобка ≤ 2·D_ij
по неравенству треугольника), затем взвешенная оценка дисперсии `weighted_var_bound` поглощает
внутренний квадрат: `(2∑_j w_j D_ij)² ≤ 4∑_j w_j D_ij²`.

**Попарная константа 1/8 ЛОЖНА**: для z₁ = (1,−1), z₂ = (0,0), w = (½,½) истинный разрыв равен
`½·log[cosh(1)/cosh²(½)] ≈ 0.0968`, тогда как `⅛·∑_{ij} w_i w_j D_ij² = 0.0625` (при D = 1) — оценка
1/8 НЕ ВЫПОЛНЯЕТСЯ. Точный закон — форма с размахом на эксперта (`poe_logZ_second_order`, константа
1/8); ½ — доказуемая попарная константа.





 -/
theorem poe_logZ_pairwise {V K : Type} [Fintype V] [Nonempty V] [Fintype K]
    (z : K → V → ℝ) (w : K → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (D : K → K → ℝ) (hD : ∀ i j v, abs (z i v - z j v) ≤ D i j) :
    abs (Real.log (∑ v, Real.exp (∑ i, w i * z i v))
         - ∑ i, w i * Real.log (∑ v, Real.exp (z i v)))
      ≤ (1 / 2) * ∑ i, ∑ j, w i * w j * (D i j) ^ 2 := by
  -- the per-expert range is dominated by 2·Σ_j w_j D_ij
  have hR : ∀ i u v,
      (z i u - ∑ l, w l * z l u) - (z i v - ∑ l, w l * z l v)
        ≤ 2 * ∑ j, w j * D i j := by
    intro i u v
    have hdecomp : ∀ x : V,
        z i x - ∑ l, w l * z l x = ∑ j, w j * (z i x - z j x) :=
      fun x => (sum_w_decomp z w hw1 i x).symm
    rw [hdecomp u, hdecomp v]
    have h1 : ∀ j ∈ (Finset.univ : Finset K),
        w j * (z i u - z j u) ≤ w j * D i j := by
      intro j _
      have h := abs_le.mp (hD i j u)
      exact mul_le_mul_of_nonneg_left (by linarith) (hw j)
    have h2 : ∀ j ∈ (Finset.univ : Finset K),
        w j * (-(D i j)) ≤ w j * (z i v - z j v) := by
      intro j _
      have h := abs_le.mp (hD i j v)
      exact mul_le_mul_of_nonneg_left (by linarith) (hw j)
    have hu := Finset.sum_le_sum h1
    have hv := Finset.sum_le_sum h2
    have hv' : -(∑ j, w j * D i j)
        ≤ ∑ j, w j * (z i v - z j v) := by
      have hneg : ∑ j, w j * (-(D i j))
          = -(∑ j, w j * D i j) := by
        rw [← Finset.sum_neg_distrib]
        congr 1
        exact funext fun j => by ring
      rw [hneg] at hv
      exact hv
    linarith
  have hmain := poe_logZ_second_order z w hw hw1
    (fun i => 2 * ∑ j, w j * D i j) hR
  refine le_trans hmain ?_
  -- (1/8)·Σ_i w_i (2Σ_j w_j D_ij)² ≤ (1/2)·Σ_ij w_i w_j D_ij²
  have hterm : ∀ i : K, (1 / 8) * (w i * (2 * ∑ j, w j * D i j) ^ 2)
      ≤ (1 / 2) * ∑ j, w i * w j * (D i j) ^ 2 := by
    intro i
    have hcs := weighted_var_bound w hw hw1 (fun j => D i j)
    have hwi := hw i
    have hre : ∑ j, w i * w j * (D i j) ^ 2
        = w i * ∑ j, w j * (D i j) ^ 2 := by
      rw [Finset.sum_congr rfl (fun j _ => (by ring :
        w i * w j * (D i j) ^ 2 = w i * (w j * (D i j) ^ 2))),
        ← Finset.mul_sum]
    rw [hre]
    have hmul : w i * ((2 * ∑ j, w j * D i j) ^ 2)
        ≤ w i * (4 * ∑ j, w j * (D i j) ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hwi
    nlinarith
  have hsplit : (1 / 8) * ∑ i, w i * ((fun i => 2 * ∑ j, w j * D i j) i : ℝ) ^ 2
      = ∑ i, (1 / 8) * (w i * (2 * ∑ j, w j * D i j) ^ 2) := by
    rw [Finset.mul_sum]
  have hsplit2 : (1 / 2) * ∑ i, ∑ j, w i * w j * (D i j) ^ 2
      = ∑ i, ((1 / 2) * ∑ j, w i * w j * (D i j) ^ 2) := Finset.mul_sum _ _ _
  rw [hsplit, hsplit2]
  exact Finset.sum_le_sum (fun i _ => hterm i)

/-- ** Форма для последовательности**: произведение по всей последовательности компонуется сложением
разрывов по токенам — полная ошибка нормировщика ≤ (1/8)·Σ_t M_t², когда эксперты каждого токена
имеют центрированный размах ≤ M_t. Никакого сокращения между токенами не утверждается (честный
бюджет на токен). -/
theorem poe_sequence_speed {T V K : Type} [Fintype T] [Fintype V]
    [Nonempty V] [Fintype K]
    (z : T → K → V → ℝ) (w : K → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (M : T → ℝ)
    (hM : ∀ t i u v,
      (z t i u - ∑ l, w l * z t l u) - (z t i v - ∑ l, w l * z t l v)
        ≤ M t) :
    ∑ t, abs (Real.log (∑ v, Real.exp (∑ i, w i * z t i v))
         - ∑ i, w i * Real.log (∑ v, Real.exp (z t i v)))
      ≤ (1 / 8) * ∑ t, (M t) ^ 2 := by
  have hper : ∀ t : T,
      abs (Real.log (∑ v, Real.exp (∑ i, w i * z t i v))
         - ∑ i, w i * Real.log (∑ v, Real.exp (z t i v)))
        ≤ (M t) ^ 2 / 8 :=
    fun t => poe_softmax_speed (z t) w hw hw1 (M t) (hM t)
  have hsum : ∑ t, abs (Real.log (∑ v, Real.exp (∑ i, w i * z t i v))
       - ∑ i, w i * Real.log (∑ v, Real.exp (z t i v)))
      ≤ ∑ t, (M t) ^ 2 / 8 :=
    Finset.sum_le_sum (fun t _ => hper t)
  have hrw : ∑ t, (M t) ^ 2 / 8 = (1 / 8) * ∑ t, (M t) ^ 2 := by
    rw [← Finset.sum_div]
    ring
  rw [hrw] at hsum
  exact hsum


end Hagi.Energy

namespace Hagi

end Hagi
