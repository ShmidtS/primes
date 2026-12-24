/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib
import Hagi.Core.Concat
import Hagi.Model.SoftmaxHead
import Hagi.Model.SoftmaxPerturb
import Hagi.Model.GatedCEDescent

/-!
# Глобальная сходимость лог-линейной head CE при PL

Теория спуска CE репозитория (`Hagi.Model.CEDescent`, семейство
`BatchCEDescent*`) даёт локальные одношаговые сертификаты; этот
модуль добавляет глобальное утверждение: минимизация one-hot перекрёстной энтропии по лог-линейной
(softmax) head при условии Полака–Лоясиевича (PL) даёт
геометрическое затухание зазора loss при градиентном спуске с фиксированным шагом.

Две половины намеренно независимы:

* выпуклость лог-линейного CE по параметрам
  (`ce_loglinear_convex`): `Hagi.ceOneHot t (X *ᵥ θ)` — это
  log-sum-exp линейных функций `θ` минус линейный функционал,
  следовательно выпукла.  Это теорема честности, делающая посылку PL
  правдоподобной для линейной head (`LogitMap.ident` в
  `Hagi.Model.SoftmaxHead`: `headCE .ident t z = Hagi.ceOneHot t z`
  по `headCE_ident`).

* скорость PL (`pl_descent_step`, `ce_global_convergence`): на
  абстрактном вещественном евклидовом пространстве лемма спуска с
  константой гладкости `L` (посылка) плюс неравенство PL в
  форме нормы градиента `2 * μ * (f x - fstar) ≤ ‖grad x‖ ^ 2` даёт
  одношаговую контракцию с фактором `1 - μ / L` и, по
  индукции по итератам градиентного спуска, геометрическую скорость
  `f (plStep^[T] θ₀) - fstar ≤ (1 - μ / L) ^ T * (f θ₀ - fstar)`.
  Для самой скорости выпуклость не нужна: достаточно PL + гладкости;
  выпуклость — отдельное утверждение выше.

## Честные ограничения (закреплены)

* Выпуклость доказана только для **линейной** head.  Насыщающая
  head (`LogitMap.tanh`) невыпукла по `θ`; для неё утверждение о выпуклости
  не делается.
* Посылка гладкости ЗАКРЫТА для линейной head:
  `ce_smooth_ident` выводит лемму спуска с константой
  константа `ceSmoothL X = \sum v \sum j X v j ^ 2` (the
  однообразцовый аналог оценки геометрии данных
  `(1/n) \sum |phi(x_i)|^2`, здесь ненормированной).  Точная
  константа `lambda_max(X^T X)` и оценка признаков в стиле `L <= B^2`
  не формализованы.  Посылка PL остаётся посылкой: она
  выполняется для CE только при дополнительных условиях (реализуемые логиты
  с разделимостью маржинального типа), не формализованных в этом снимке;
  `ce_global_convergence_ident` формулирует следствие с
  закрытым `h_smooth` и всё ещё явными PL/полом. Часть 5
  ЗАКРЫВАЕТ PL для ℓ2-РЕГУЛЯРИЗОВАННОЙ цели (`ceReg`, weight
  decay): сильная выпуклость `λ` ⟹ PL `μ = λ` (`strong_convex_pl`),
  давая `ce_global_convergence_reg` с выведенными PL/гладкостью;
  маршрут без регуляризации через маржу — `Hagi.Model.CEMarginPL`
(2-классная head с зазором и многоклассовая, на шаре).
* Только фиксированный шаг `1 / L`; никаких адаптивных размеров шага.
* `ce_loglinear_convex` сформулирована на обычном пространстве параметров
  `Fin d → ℝ`.  Перенос `ConvexOn` на носитель
  `EuclideanSpace ℝ (Fin d)` из `Hagi.Model.CEGradient` —
  перенос линейной изометрии, здесь не формализованный.
* Скорость O(1/T) БЕЗ PL формализована здесь для линейной head
  (`ce_rate_no_pl_ident`): выпуклость + выведенная гладкость дают
  прогресс на шаг `δ ← δ − δ²/(2LR²)`, а нелинейная рекурсия даёт
  `f(θ_T) − f* ≤ 2·L·R²/(T+1)` для каждого `T ≥ 1` (одновременно оценка
  минимума и последней итераты; форма среднего по итератам не
  формализована).  Её закреплённые посылки: пол loss `f*`, ДОСТИЖЕНИЕ
  `f(θstar) ≤ f*` (без него утверждение ложно) и оценка R на
  расстояние ВСЕХ итерат до минимизатора (ограниченность множеств уровня
  не формализована).

Поиск по ссылкам не нашёл
logsumexp или PL API в закреплённом коммите Mathlib; маршрут взвешенного
AM-GM для двух точек адаптирует паттерн нормализации
`lse_mean_le_mean_lse` из `Hagi.Core.Concat`.
-/


open scoped Matrix InnerProductSpace

namespace Hagi.Model.CEGlobalConvergence

/-! ## Часть 1: выпуклость лог-линейного CE по параметрам -/

section Convexity

variable {V : Type} [Fintype V] [Nonempty V] {d : ℕ}

/-- Взвешенное Гёльдера для двух точек применительно к сумме экспонент: для веса
`a ∈ [0, 1]` сумма `exp (a * z₁ v + (1 - a) * z₂ v)` не
превосходит `S ^ a * T ^ (1 - a)`, где `S`, `T` — две суммы экспонент.  Взвешенное AM-GM
по координатам (`Real.
geom_mean_le_arith_mean2_weighted`), просуммированное по словарю;
массы детей после нормализации равны `1`. -/
theorem holder_exp_sum (a : ℝ) (ha : a ∈ Set.Icc 0 1) (z₁ z₂ : V → ℝ) :
    ∑ v, Real.exp (a * z₁ v + (1 - a) * z₂ v)
      ≤ (∑ v, Real.exp (z₁ v)) ^ a * (∑ v, Real.exp (z₂ v)) ^ (1 - a) := by
  have ha' : 0 ≤ a := ha.1
  have hb' : 0 ≤ 1 - a := by linarith [ha.1, ha.2]
  have hw : a + (1 - a) = 1 := by ring
  have hSpos : 0 < ∑ v, Real.exp (z₁ v) := Hagi.Core.exp_sum_pos z₁
  have hTpos : 0 < ∑ v, Real.exp (z₂ v) := Hagi.Core.exp_sum_pos z₂
  set S : ℝ := ∑ v, Real.exp (z₁ v) with hSdef
  set T : ℝ := ∑ v, Real.exp (z₂ v) with hTdef
  set p : V → ℝ := fun v => Real.exp (z₁ v) / S with hp
  set q : V → ℝ := fun v => Real.exp (z₂ v) / T with hq
  have hSa : 0 < S ^ a := Real.rpow_pos_of_pos hSpos a
  have hTb : 0 < T ^ (1 - a) := Real.rpow_pos_of_pos hTpos (1 - a)
  have hppos : ∀ v, 0 ≤ p v :=
    fun v => div_nonneg (Real.exp_nonneg _) hSpos.le
  have hqpos : ∀ v, 0 ≤ q v :=
    fun v => div_nonneg (Real.exp_nonneg _) hTpos.le
  have hamgm : ∀ v, p v ^ a * q v ^ (1 - a) ≤ a * p v + (1 - a) * q v :=
    fun v => Real.geom_mean_le_arith_mean2_weighted
      ha' hb' (hppos v) (hqpos v) hw
  have hrew : ∀ v,
      Real.exp (a * z₁ v + (1 - a) * z₂ v)
        = S ^ a * T ^ (1 - a) * (p v ^ a * q v ^ (1 - a)) := by
    intro v
    have h1 : Real.exp (a * z₁ v) = (Real.exp (z₁ v)) ^ a := by
      rw [Real.rpow_def_of_pos (Real.exp_pos (z₁ v)) a, Real.log_exp,
        mul_comm]
    have h2 : Real.exp ((1 - a) * z₂ v) = (Real.exp (z₂ v)) ^ (1 - a) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos (z₂ v)) (1 - a), Real.log_exp,
        mul_comm]
    rw [Real.exp_add, h1, h2, hp, hq,
      Real.div_rpow (Real.exp_nonneg _) hSpos.le a,
      Real.div_rpow (Real.exp_nonneg _) hTpos.le (1 - a)]
    field_simp
  have hp1 : ∑ v, p v = 1 := by
    show ∑ v, Real.exp (z₁ v) / S = 1
    rw [← Finset.sum_div, hSdef, div_self (ne_of_gt hSpos)]
  have hq1 : ∑ v, q v = 1 := by
    show ∑ v, Real.exp (z₂ v) / T = 1
    rw [← Finset.sum_div, hTdef, div_self (ne_of_gt hTpos)]
  have hmass : ∑ v, (a * p v + (1 - a) * q v) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1, hq1]
    ring
  have hsumle : ∑ v, (p v ^ a * q v ^ (1 - a))
      ≤ ∑ v, (a * p v + (1 - a) * q v) :=
    Finset.sum_le_sum (fun v _ => hamgm v)
  rw [Finset.sum_congr rfl (fun v _ => hrew v)]
  calc ∑ v, S ^ a * T ^ (1 - a) * (p v ^ a * q v ^ (1 - a))
      = S ^ a * T ^ (1 - a) * ∑ v, (p v ^ a * q v ^ (1 - a)) := by
        rw [← Finset.mul_sum]
    _ ≤ S ^ a * T ^ (1 - a) * ∑ v, (a * p v + (1 - a) * q v) :=
        mul_le_mul_of_nonneg_left hsumle (mul_nonneg hSa.le hTb.le)
    _ = S ^ a * T ^ (1 - a) * 1 := by rw [hmass]
    _ = S ^ a * T ^ (1 - a) := mul_one _

/-- Глобальная выпуклость log-sum-exp: `Hagi.lse` `ConvexOn`
на всём пространстве логитов.  Обобщает `lse_midpoint_le` (случай веса
`1/2`) на произвольные веса через `holder_exp_sum` и
монотонность логарифма. -/
theorem convexOn_lse : ConvexOn ℝ (Set.univ : Set (V → ℝ)) Hagi.lse := by
  refine ⟨convex_univ, fun x _ y _ c d hc hd hcd => ?_⟩
  have hc' : c ∈ Set.Icc 0 1 := ⟨hc, by linarith [hd, hcd]⟩
  have hS : (0 : ℝ) < ∑ v, Real.exp (x v) := Hagi.Core.exp_sum_pos x
  have hT : (0 : ℝ) < ∑ v, Real.exp (y v) := Hagi.Core.exp_sum_pos y
  have hH := holder_exp_sum c hc' x y
  have hcd1 : 1 - c = d := by linarith [hcd]
  rw [hcd1] at hH
  have hfun : ∀ v, (c • x + d • y) v = c * x v + d * y v := by
    intro v
    simp [smul_eq_mul]
  show Real.log (∑ v, Real.exp ((c • x + d • y) v))
      ≤ c * Real.log (∑ v, Real.exp (x v))
        + d * Real.log (∑ v, Real.exp (y v))
  rw [Finset.sum_congr rfl (fun v _ => by rw [hfun])]
  have hrr : c * Real.log (∑ v, Real.exp (x v))
      + d * Real.log (∑ v, Real.exp (y v))
      = Real.log ((∑ v, Real.exp (x v)) ^ c * (∑ v, Real.exp (y v)) ^ d) := by
    rw [← Real.log_rpow hS, ← Real.log_rpow hT,
      Real.log_mul (by positivity) (by positivity)]
  rw [hrr]
  exact Real.log_le_log (Hagi.Core.exp_sum_pos (fun v => c * x v + d * y v)) hH

/-- Лог-линейная head CE выпукла по параметрам: `θ ↦
Hagi.ceOneHot t (X *ᵥ θ)` выпукла на всём пространстве параметров
`Fin d → ℝ`.  Это выпуклость линейной head (`LogitMap.ident`),
стоящая за посылкой PL; для насыщающей head никаких
утверждений не делается.  Log-sum-exp линейных функций (`convexOn_lse`,
скомпонованный с `Matrix.mulVecLin`) минус линейный функционал. -/
theorem ce_loglinear_convex (X : Matrix V (Fin d) ℝ) (t : V) :
    ConvexOn ℝ (Set.univ : Set (Fin d → ℝ))
      (fun θ => Hagi.ceOneHot t (X *ᵥ θ)) := by
  have h1 : ConvexOn ℝ (Set.univ : Set (Fin d → ℝ))
      (fun θ : Fin d → ℝ => Hagi.lse (X *ᵥ θ)) := by
    have h := (convexOn_lse (V := V)).comp_linearMap (Matrix.mulVecLin X)
    rwa [Set.preimage_univ] at h
  have h2 : ConvexOn ℝ (Set.univ : Set (Fin d → ℝ))
      (fun θ : Fin d → ℝ => -((X *ᵥ θ) t)) := by
    refine ⟨convex_univ, fun x _ y _ c d _ _ hcd => ?_⟩
    have hmul : (X *ᵥ (c • x + d • y)) t
        = c * (X *ᵥ x) t + d * (X *ᵥ y) t := by
      have hmix : (X *ᵥ (c • x + d • y))
          = c • (X *ᵥ x) + d • (X *ᵥ y) := by
        simp [Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul]
      rw [hmix]
      simp [smul_eq_mul]
    show -(X *ᵥ (c • x + d • y)) t
        ≤ c * (-(X *ᵥ x) t) + d * (-(X *ᵥ y) t)
    rw [hmul, neg_add, ← mul_neg, ← mul_neg]
  have h3 := h1.add h2
  convert h3 using 1
  funext θ
  show Hagi.lse (X *ᵥ θ) - (X *ᵥ θ) t
      = Hagi.lse (X *ᵥ θ) + -((X *ᵥ θ) t)
  rw [sub_eq_add_neg]

end Convexity


/-! ## Часть 1b: гладкость лог-линейного CE по параметрам

Лемма спуска для `Hagi.lse` с константой `1`, доказанная
классической редукцией к одномерному случаю (гессиан log-sum-exp `diag p − ppᵀ ⪯ I`,
ср. Boyd–Vandenberghe, Convex Optimization §9.1): для прямой
`s ↦ log ∑ exp (a v + s * b v)` вторая производная — это
дисперсия по `softDef` величины `b`, следовательно лежит в `[0, ∑ b v ^ 2]`; два
применения теоремы о среднем значении
(`exists_deriv_eq_slope`) дают `lse_descent`.  Композиция с
матрицей признаков `X` (Коши–Буняковский по строкам,
`Finset.sum_mul_sq_le_sq_mul_sq`) даёт лемму спуска для
`θ ↦ ceOneHot t (X *ᵥ θ)` с константой энергии строк `ceSmoothL`.
-/

section Smoothness

variable {V : Type} [Fintype V] [Nonempty V] {d : ℕ}

/-- Производная нормализатора экспонент вдоль прямой. -/
private theorem hasDerivAt_exp_sum_line (a b : V → ℝ) (s : ℝ) :
    HasDerivAt (fun s => ∑ v, Real.exp (a v + s * b v))
      (∑ v, b v * Real.exp (a v + s * b v)) s := by
  have hEach : ∀ v : V, HasDerivAt
      (fun s => Real.exp (a v + s * b v))
      (b v * Real.exp (a v + s * b v)) s := by
    intro v
    have h1 : HasDerivAt (fun s => a v + s * b v) (b v) s := by
      convert (((hasDerivAt_id s).const_mul (b v)).add_const (a v)) using 1
      · funext x; simp only [id]; ring
      · ring
    have h2 := h1.exp
    convert h2 using 1
    · ring
  convert HasDerivAt.sum (u := Finset.univ)
    (A := fun v (s : ℝ) => Real.exp (a v + s * b v))
    (A' := fun v => b v * Real.exp (a v + s * b v)) (fun v _ => hEach v) using 1
  funext x
  simp only [Finset.sum_apply]

private theorem exp_sum_line_pos (a b : V → ℝ) (s : ℝ) :
    0 < ∑ v, Real.exp (a v + s * b v) :=
  Hagi.Core.exp_sum_pos _

/-- Производная прямой `s ↦ lse (a + s • b)`. -/
private theorem hasDerivAt_log_exp_sum_line (a b : V → ℝ) (s : ℝ) :
    HasDerivAt (fun s => Real.log (∑ v, Real.exp (a v + s * b v)))
      ((∑ v, b v * Real.exp (a v + s * b v))
        / ∑ v, Real.exp (a v + s * b v)) s :=
  (hasDerivAt_exp_sum_line a b s).log (ne_of_gt (exp_sum_line_pos a b s))

/-- Производная числителя `∑ b v * exp (a v + s * b v)`. -/
private theorem hasDerivAt_bexp_sum_line (a b : V → ℝ) (s : ℝ) :
    HasDerivAt (fun s => ∑ v, b v * Real.exp (a v + s * b v))
      (∑ v, b v * (b v * Real.exp (a v + s * b v))) s := by
  have hEach : ∀ v : V, HasDerivAt
      (fun s => b v * Real.exp (a v + s * b v))
      (b v * (b v * Real.exp (a v + s * b v))) s := by
    intro v
    have h1 : HasDerivAt (fun s => a v + s * b v) (b v) s := by
      convert (((hasDerivAt_id s).const_mul (b v)).add_const (a v)) using 1
      · funext x; simp only [id]; ring
      · ring
    have h2 := (hasDerivAt_const s (b v)).mul h1.exp
    convert h2 using 1
    · ring
  convert HasDerivAt.sum (u := Finset.univ)
    (A := fun v (s : ℝ) => b v * Real.exp (a v + s * b v))
    (A' := fun v => b v * (b v * Real.exp (a v + s * b v)))
    (fun v _ => hEach v) using 1
  funext x
  simp only [Finset.sum_apply]

/-- Вторая производная прямой: форма дисперсии по `softDef`
`(N''·N − N'²)/N²`. -/
private theorem hasDerivAt_grad_log_exp_sum_line (a b : V → ℝ) (s : ℝ) :
    HasDerivAt
      (fun s => (∑ v, b v * Real.exp (a v + s * b v))
        / ∑ v, Real.exp (a v + s * b v))
      (((∑ v, b v * b v * Real.exp (a v + s * b v))
          * ∑ v, Real.exp (a v + s * b v)
        - (∑ v, b v * Real.exp (a v + s * b v))^2)
        / (∑ v, Real.exp (a v + s * b v))^2) s := by
  convert (hasDerivAt_bexp_sum_line a b s).div
    (hasDerivAt_exp_sum_line a b s) (ne_of_gt (exp_sum_line_pos a b s)) using 1
  · rw [show (∑ v, b v * (b v * Real.exp (a v + s * b v)))
        = ∑ v, b v * b v * Real.exp (a v + s * b v) from
      Finset.sum_congr rfl (fun v _ => by ring), ← pow_two]

/-- Взвешенный Коши–Буняковский: `(∑ b e)² ≤ (∑ b² e)(∑ e)`. -/
private theorem exp_line_cs (a b : V → ℝ) (s : ℝ) :
    (∑ v, b v * Real.exp (a v + s * b v))^2
      ≤ (∑ v, b v * b v * Real.exp (a v + s * b v))
        * ∑ v, Real.exp (a v + s * b v) :=
  Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun v _ => mul_nonneg (mul_self_nonneg (b v)) (Real.exp_nonneg _))
    (fun v _ => Real.exp_nonneg _)
    (fun v _ => by
      have h : (b v * Real.exp (a v + s * b v))^2
          = b v * b v * Real.exp (a v + s * b v)
            * Real.exp (a v + s * b v) := by ring
      rw [h])

/-- Неотрицательность второй производной (форма дисперсии). -/
private theorem second_deriv_nonneg (a b : V → ℝ) (s : ℝ) :
    (0:ℝ) ≤ ((∑ v, b v * b v * Real.exp (a v + s * b v))
          * ∑ v, Real.exp (a v + s * b v)
        - (∑ v, b v * Real.exp (a v + s * b v))^2)
        / (∑ v, Real.exp (a v + s * b v))^2 := by
  refine div_nonneg ?_ (sq_nonneg _)
  nlinarith [exp_line_cs a b s]

/-- Вторая производная не превосходит квадрата нормы
направления: дисперсия `≤ ∑ softDef v * b v² ≤ ∑ b v²`. -/
private theorem second_deriv_le (a b : V → ℝ) (s : ℝ) :
    ((∑ v, b v * b v * Real.exp (a v + s * b v))
          * ∑ v, Real.exp (a v + s * b v)
        - (∑ v, b v * Real.exp (a v + s * b v))^2)
        / (∑ v, Real.exp (a v + s * b v))^2
      ≤ ∑ v, b v * b v := by
  have hNpos : (0:ℝ) < ∑ v, Real.exp (a v + s * b v) :=
    exp_sum_line_pos a b s
  have hNsq : (0:ℝ) < (∑ v, Real.exp (a v + s * b v))^2 := by positivity
  have hfrac : ((∑ v, b v * b v * Real.exp (a v + s * b v))
          * ∑ v, Real.exp (a v + s * b v)
        - (∑ v, b v * Real.exp (a v + s * b v))^2)
        / (∑ v, Real.exp (a v + s * b v))^2
      ≤ (∑ v, b v * b v * Real.exp (a v + s * b v))
        / ∑ v, Real.exp (a v + s * b v) := by
    rw [div_le_div_iff₀ hNsq hNpos]
    nlinarith [sq_nonneg (∑ v, b v * Real.exp (a v + s * b v))]
  have h : ∀ v : V, Real.exp (a v + s * b v)
      / ∑ c, Real.exp (a c + s * b c)
      = Hagi.Prelude.softDef (fun w => a w + s * b w) v := fun _ => rfl
  have hnn : (∑ v, b v * b v * Real.exp (a v + s * b v))
        / ∑ v, Real.exp (a v + s * b v)
      = ∑ v, Hagi.Prelude.softDef (fun w => a w + s * b w) v * (b v * b v) := by
    have hrw : ∑ v, Hagi.Prelude.softDef (fun w => a w + s * b w) v * (b v * b v)
        = ∑ v, (b v * b v * Real.exp (a v + s * b v))
          / ∑ c, Real.exp (a c + s * b c) :=
      Finset.sum_congr rfl (fun v _ => by rw [← h v]; ring)
    rw [hrw, Finset.sum_div]
  refine le_trans hfrac ?_
  rw [hnn]
  calc ∑ v, Hagi.Prelude.softDef (fun w => a w + s * b w) v * (b v * b v)
      ≤ ∑ v, 1 * (b v * b v) :=
        Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_right
          (GatedCEUniformCurvature.softDef_le_one _ v) (mul_self_nonneg _))
    _ = ∑ v, b v * b v := by simp

/-- Оценка среднего значения на градиент прямой: производная
прямой монотонна с константой Липшица `∑ b v²`. -/
private theorem grad_line_bounds (a b : V → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (∑ v, b v * Real.exp (a v)) / ∑ v, Real.exp (a v)
      ≤ (∑ v, b v * Real.exp (a v + s * b v))
        / ∑ v, Real.exp (a v + s * b v)
    ∧ (∑ v, b v * Real.exp (a v + s * b v))
        / ∑ v, Real.exp (a v + s * b v)
      ≤ (∑ v, b v * Real.exp (a v)) / ∑ v, Real.exp (a v)
        + s * ∑ v, b v * b v := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · constructor <;> simp
  set Gp : ℝ → ℝ := fun s => (∑ v, b v * Real.exp (a v + s * b v))
        / ∑ v, Real.exp (a v + s * b v) with hGp
  have hGp_deriv : ∀ x : ℝ, HasDerivAt Gp
      (((∑ v, b v * b v * Real.exp (a v + x * b v))
          * ∑ v, Real.exp (a v + x * b v)
        - (∑ v, b v * Real.exp (a v + x * b v))^2)
        / (∑ v, Real.exp (a v + x * b v))^2) x :=
    fun x => hasDerivAt_grad_log_exp_sum_line a b x
  have hcont : ContinuousOn Gp (Set.Icc 0 s) := fun x _ =>
    ((hGp_deriv x).continuousAt.continuousWithinAt)
  have hdiff : DifferentiableOn ℝ Gp (Set.Ioo 0 s) := fun x hx =>
    (hGp_deriv x).differentiableAt.differentiableWithinAt
  obtain ⟨η, _, hη⟩ := exists_deriv_eq_slope Gp hpos hcont hdiff
  rw [(hGp_deriv η).deriv] at hη
  have hM := second_deriv_nonneg a b η
  have hM' := second_deriv_le a b η
  have hkey : Gp s - Gp 0 = ((∑ v, b v * b v * Real.exp (a v + η * b v))
          * ∑ v, Real.exp (a v + η * b v)
        - (∑ v, b v * Real.exp (a v + η * b v))^2)
        / (∑ v, Real.exp (a v + η * b v))^2 * s := by
    rw [hη, sub_zero]
    field_simp
  have hG0 : Gp 0 = (∑ v, b v * Real.exp (a v)) / ∑ v, Real.exp (a v) := by
    simp only [hGp]
    norm_num
  rw [← hG0]
  constructor <;> nlinarith

/-- **Лемма спуска для log-sum-exp** с константой гладкости `1`
(норма L2 записана явной суммой):
`lse (a + b) ≤ lse a + ∑ softDef a v * b v + (∑ b v ^ 2) / 2`.
Доказательство — классическая редукция к прямой: вторая производная
`s ↦ lse (a + s • b)` — дисперсия по `softDef`, ограниченная `∑ b v²`;
два аргумента среднего значения интегрируют эту оценку. -/
theorem lse_descent (a b : V → ℝ) :
    Hagi.lse (a + b) ≤ Hagi.lse a
      + ∑ v, Hagi.Prelude.softDef a v * b v
      + (∑ v, b v * b v) / 2 := by
  set G : ℝ → ℝ := fun s => Real.log (∑ v, Real.exp (a v + s * b v)) with hG
  have hGd : ∀ x : ℝ, HasDerivAt G
      ((∑ v, b v * Real.exp (a v + x * b v))
        / ∑ v, Real.exp (a v + x * b v)) x :=
    fun x => hasDerivAt_log_exp_sum_line a b x
  set M : ℝ := ∑ v, b v * b v with hM
  set h : ℝ → ℝ := fun s => G 0 + ((∑ v, b v * Real.exp (a v))
        / ∑ v, Real.exp (a v)) * s + M / 2 * s ^ 2 - G s with hH
  have hhd : ∀ x : ℝ, HasDerivAt h
      ((∑ v, b v * Real.exp (a v)) / ∑ v, Real.exp (a v)
        + M * x - (∑ v, b v * Real.exp (a v + x * b v))
          / ∑ v, Real.exp (a v + x * b v)) x := by
    intro x
    have hGx := hGd x
    have hcomp := (((hasDerivAt_const x (G 0)).add
      ((hasDerivAt_const x ((∑ v, b v * Real.exp (a v))
        / ∑ v, Real.exp (a v))).mul (hasDerivAt_id x))).add
      ((hasDerivAt_const x (M / 2)).mul
        ((hasDerivAt_id x).pow 2))).sub hGx
    convert hcomp using 1
    · first | (funext z; simp only [id]) | rfl
    · simp only [id]; norm_num; ring
  have hcont : ContinuousOn h (Set.Icc 0 1) := fun x _ =>
    (hhd x).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ h (Set.Ioo 0 1) := fun x hx =>
    (hhd x).differentiableAt.differentiableWithinAt
  obtain ⟨ξ, hξ, hξd⟩ := exists_deriv_eq_slope h (by norm_num) hcont hdiff
  rw [(hhd ξ).deriv] at hξd
  have hb2 : (∑ v, b v * Real.exp (a v + ξ * b v))
        / ∑ v, Real.exp (a v + ξ * b v)
      ≤ (∑ v, b v * Real.exp (a v)) / ∑ v, Real.exp (a v)
        + ξ * ∑ v, b v * b v :=
    (grad_line_bounds a b (le_of_lt hξ.1)).2
  rw [← hM] at hb2
  have h1 : h 1 - h 0
      = (∑ v, b v * Real.exp (a v)) / ∑ v, Real.exp (a v)
        + M * ξ - (∑ v, b v * Real.exp (a v + ξ * b v))
          / ∑ v, Real.exp (a v + ξ * b v) := by
    rw [hξd]; norm_num
  have h0 : h 0 = 0 := by
    simp only [hH]
    norm_num
  rw [h0] at h1
  have hMnn : 0 ≤ M := Finset.sum_nonneg (fun v _ => mul_self_nonneg _)
  have hξpos : 0 < ξ := hξ.1
  have hres : h 1 ≥ 0 := by nlinarith
  simp only [hH, one_pow] at hres
  have hGab : G 1 = Hagi.lse (a + b) := by
    simp only [hG]
    congr 1
    exact Finset.sum_congr rfl (fun v _ => by simp [Pi.add_apply])
  have hGa : G 0 = Hagi.lse a := by
    simp only [hG]
    congr 1
    exact Finset.sum_congr rfl (fun v _ => by simp [Pi.add_apply])
  rw [hGab, hGa] at hres
  have hsoft : (∑ v, b v * Real.exp (a v)) / ∑ v, Real.exp (a v)
      = ∑ v, Hagi.Prelude.softDef a v * b v := by
    have hdef : ∀ v : V, Real.exp (a v) / ∑ c, Real.exp (a c)
        = Hagi.Prelude.softDef a v := fun _ => rfl
    have hrw : ∑ v, Hagi.Prelude.softDef a v * b v
        = ∑ v, Real.exp (a v) * b v / ∑ c, Real.exp (a c) :=
      Finset.sum_congr rfl (fun v _ => by rw [← hdef v]; ring)
    rw [hrw, Finset.sum_div]
    try exact Finset.sum_congr rfl (fun v _ => by ring)
  rw [hsoft] at hres
  linarith


/-- **`lse` 1-липшицева вдоль прямой в евклидовой норме:**
`|lse (a + b) − lse a| ≤ √(∑ b v²)`. Доказательство: `G 1 − G 0 = G'(τ) = Σ softDef_v · b v`
и Коши–Буняковский по вероятности `softDef` (её сумма равна 1, каждый член ≤ 1):
`(Σ p v · b v)² ≤ (Σ p v)·(Σ p v · b v²) ≤ Σ b v²`. -/
theorem lse_line_lipschitz_one (a b : V → ℝ) :
    Hagi.lse (a + b) - Hagi.lse a ≤ Real.sqrt (∑ v, b v * b v) := by
  set G : ℝ → ℝ := fun s => Real.log (∑ v, Real.exp (a v + s * b v)) with hG
  have hGd : ∀ x : ℝ, HasDerivAt G
      ((∑ v, b v * Real.exp (a v + x * b v))
        / ∑ v, Real.exp (a v + x * b v)) x :=
    fun x => hasDerivAt_log_exp_sum_line a b x
  have hcont : Continuous G := continuous_iff_continuousAt.2 fun x => (hGd x).continuousAt
  have hdiff : DifferentiableOn ℝ G (Set.Ioo 0 1) := fun x _ =>
    (hGd x).differentiableAt.differentiableWithinAt
  obtain ⟨τ, hτ, hτd⟩ := exists_deriv_eq_slope G (by norm_num) hcont.continuousOn hdiff
  rw [(hGd τ).deriv] at hτd
  have hτ0 : (0:ℝ) < τ := hτ.1
  have hτ1 : τ < 1 := hτ.2
  have hbound : ∀ x : ℝ,
      (∑ v, b v * Real.exp (a v + x * b v)) / ∑ v, Real.exp (a v + x * b v)
        ≤ Real.sqrt (∑ v, b v * b v) := by
    intro x
    set S : ℝ := ∑ v, Real.exp (a v + x * b v) with hS
    have hpos : 0 < S := exp_sum_line_pos a b x
    have hS1 : (∑ v, b v * Real.exp (a v + x * b v)) / S = ∑ v, (Real.exp (a v + x * b v) / S) * b v := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun v _ => by field_simp
    rw [hS1]
    have hle1 : ∀ v, Real.exp (a v + x * b v) / S ≤ 1 := fun v =>
      (div_le_one hpos).2 (Finset.single_le_sum
        (fun (k:V) (_ : k ∈ Finset.univ) => (Real.exp_pos (a k + x * b k)).le) (Finset.mem_univ v))
    have hnn : ∀ v, 0 ≤ Real.exp (a v + x * b v) / S := fun v => (div_pos (Real.exp_pos _) hpos).le
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun v => Real.exp (a v + x * b v) / S) (fun v => b v)
    have hsq : (∑ v, (Real.exp (a v + x * b v) / S) ^ 2) ≤ 1 := by
      calc ∑ v, (Real.exp (a v + x * b v) / S) ^ 2
          ≤ ∑ v, Real.exp (a v + x * b v) / S :=
            Finset.sum_le_sum fun v _ => by nlinarith [hnn v, hle1 v]
        _ = 1 := by rw [← Finset.sum_div]; exact div_self hpos.ne'
    have hbn : 0 ≤ ∑ v, b v * b v := Finset.sum_nonneg fun v _ => mul_self_nonneg _
    have hcs' : (∑ v, (Real.exp (a v + x * b v) / S) * b v) ^ 2
        ≤ (∑ v, b v * b v) := by
      have h := hcs.trans (mul_le_mul_of_nonneg_right hsq
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      simpa [pow_two] using h
    have h1 : (∑ v, (Real.exp (a v + x * b v) / S) * b v) ^ 2
        ≤ (Real.sqrt (∑ v, b v * b v)) ^ 2 := by
      rw [Real.sq_sqrt hbn]; exact hcs'
    exact le_of_sq_le_sq h1 (Real.sqrt_nonneg _)
  have hG0 : G 0 = Hagi.lse a := by
    simp [hG, Hagi.lse]
  have hG1 : G 1 = Hagi.lse (a + b) := by
    show Real.log (∑ v, Real.exp (a v + 1 * b v)) = Hagi.lse (a + b)
    congr 1
    exact Finset.sum_congr rfl fun v _ => by simp [Pi.add_apply]
  rw [hG0, hG1] at hτd
  rw [sub_zero, div_one] at hτd
  have := hbound τ
  linarith

/-- **`lse` 1-липшицева вдоль прямой, симметричная форма:** `|lse (a + b) − lse a| ≤ ‖b‖₂`. -/
theorem lse_line_lipschitz_abs (a b : V → ℝ) :
    |Hagi.lse (a + b) - Hagi.lse a| ≤ Real.sqrt (∑ v, b v * b v) := by
  have h1 := lse_line_lipschitz_one a b
  have h2 : Hagi.lse a - Hagi.lse (a + b) ≤ Real.sqrt (∑ v, (-b v) * (-b v)) := by
    have := lse_line_lipschitz_one (a + b) (fun v => -b v)
    have hab : a + b + (fun v => -b v) = a := by
      funext v; simp [Pi.add_apply, Pi.neg_apply]
    rw [hab] at this
    simpa [sub_eq_add_neg] using this
  simp only [neg_mul_neg] at h2
  rw [abs_le]
  exact ⟨by linarith, h1⟩


/-- **Оценка среднего значения вдоль прямой:** если `f` непрерывна, везде дифференцируема и
производная ограничена сверху `C`, то `f 1 − f 0 ≤ C`. -/
private theorem line_slope_le (f f' : ℝ → ℝ) (hcont : Continuous f)
    (hd : ∀ x, HasDerivAt f (f' x) x) (C : ℝ) (h : ∀ x, f' x ≤ C) :
    f 1 - f 0 ≤ C := by
  have hdiff : DifferentiableOn ℝ f (Set.Ioo 0 1) := fun x _ =>
    (hd x).differentiableAt.differentiableWithinAt
  obtain ⟨τ, hτ, hτd⟩ := exists_deriv_eq_slope f (by norm_num) hcont.continuousOn hdiff
  have hτ0 : (0:ℝ) < τ := hτ.1
  have hτ1 : τ < 1 := hτ.2
  rw [(hd τ).deriv] at hτd
  have := h τ
  rw [hτd] at this
  field_simp at this
  nlinarith

/-- **One-hot CE √2-липшицева по логитам (евклидова):** `|CE (a + b) − CE a| ≤ √2·‖b‖₂`.
Вдоль прямой `f t = lse (a + t·b) − (a y + t·b y)` производная равна `Σ (p v − 𝟙_{v=y})·b v`;
Коши–Буняковский и `ce_grad_l2_sq_le_two` (`‖p − e_y‖₂² ≤ 2`) дают `|f'| ≤ √2·‖b‖₂`. -/
theorem ce_line_lipschitz_sqrt_two {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (a : V → ℝ) (y : V) (b : V → ℝ) :
    |(Hagi.lse (a + b) - (a + b) y) - (Hagi.lse a - a y)|
      ≤ Real.sqrt 2 * Real.sqrt (∑ v, b v * b v) := by
  set G : ℝ → ℝ := fun s => Real.log (∑ v, Real.exp (a v + s * b v)) with hG
  set f : ℝ → ℝ := fun s => G s - (a y + s * b y) with hf
  have hGd : ∀ x : ℝ, HasDerivAt G
      ((∑ v, b v * Real.exp (a v + x * b v))
        / ∑ v, Real.exp (a v + x * b v)) x :=
    fun x => hasDerivAt_log_exp_sum_line a b x
  have hfd : ∀ x : ℝ, HasDerivAt f
      ((∑ v, b v * Real.exp (a v + x * b v)) / ∑ v, Real.exp (a v + x * b v) - b y) x := by
    intro x
    have h2 : HasDerivAt (fun s => a y + s * b y) (b y) x := by
      simpa [id, one_mul, add_comm] using (((hasDerivAt_id x).mul_const (b y)).add_const (a y))
    exact (hGd x).sub h2
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun x => (hfd x).continuousAt
  have hbound : ∀ x : ℝ,
      |(∑ v, b v * Real.exp (a v + x * b v)) / ∑ v, Real.exp (a v + x * b v) - b y|
        ≤ Real.sqrt 2 * Real.sqrt (∑ v, b v * b v) := by
    intro x
    set S : ℝ := ∑ v, Real.exp (a v + x * b v) with hS
    have hpos : 0 < S := exp_sum_line_pos a b x
    set p : V → ℝ := Hagi.Prelude.softDef (fun w => a w + x * b w) with hp
    have hp0 : ∀ v, 0 ≤ p v := Hagi.Prelude.softDef_nonneg _
    have hps : ∑ v, p v = 1 := Hagi.Prelude.softDef_sum_one _
    have hnum : (∑ v, b v * Real.exp (a v + x * b v)) / S = ∑ v, p v * b v := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun v _ => by
        show b v * Real.exp (a v + x * b v) / S = p v * b v
        rw [hp]; show _ = (Real.exp (a v + x * b v) / S) * b v
        field_simp
    have hby : b y = ∑ v, (if v = y then 1 else 0) * b v := by
      simp
    rw [hnum, hby, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl (fun v _ => (sub_mul (p v) _ (b v)).symm)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun v => p v - if v = y then 1 else 0) (fun v => b v)
    have hgrad := Hagi.Model.SoftmaxPerturb.ce_grad_l2_sq_le_two p y hp0 hps
    have hbnn : 0 ≤ ∑ v, b v * b v := Finset.sum_nonneg fun v _ => mul_self_nonneg _
    have hb2 : ∑ v, b v ^ 2 = ∑ v, b v * b v := by simp [pow_two]
    have heq : (∑ v, (p v - if v = y then 1 else 0) * b v) ^ 2
        ≤ (Real.sqrt 2 * Real.sqrt (∑ v, b v * b v)) ^ 2 := by
      have h1 : (∑ v, (p v - if v = y then 1 else 0) * b v) ^ 2
          ≤ (∑ v, (p v - if v = y then 1 else 0) ^ 2) * ∑ v, b v ^ 2 := by
        simpa [mul_comm, hb2] using hcs
      have h2 : (∑ v, (p v - if v = y then 1 else 0) ^ 2) * ∑ v, b v ^ 2
          ≤ (Real.sqrt 2 * Real.sqrt (∑ v, b v * b v)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hbnn]
        have : ∑ v, b v ^ 2 = ∑ v, b v * b v := hb2
        nlinarith [hgrad]
      exact h1.trans h2
    have hnn : 0 ≤ Real.sqrt 2 * Real.sqrt (∑ v, b v * b v) :=
      mul_nonneg (by positivity) (Real.sqrt_nonneg _)
    rw [abs_le]
    constructor
    · have hneg : (-(∑ v, (p v - if v = y then 1 else 0) * b v)) ^ 2
          ≤ (Real.sqrt 2 * Real.sqrt (∑ v, b v * b v)) ^ 2 := by
        rw [neg_pow_two]; exact heq
      simpa using (neg_le_neg_iff).2 (le_of_sq_le_sq hneg hnn)
    · exact le_of_sq_le_sq heq hnn
  have hf0 : f 0 = Hagi.lse a - a y := by
    simp only [hf, hG, zero_mul, add_zero, Hagi.lse]
  have hf1 : f 1 = Hagi.lse (a + b) - (a + b) y := by
    simp only [hf, hG, one_mul, Hagi.lse, Pi.add_apply]
  have hup : f 1 - f 0 ≤ Real.sqrt 2 * Real.sqrt (∑ v, b v * b v) :=
    have hb := fun x => (abs_le.mp (hbound x)).2
    line_slope_le f (fun x => (∑ v, b v * Real.exp (a v + x * b v))
      / ∑ v, Real.exp (a v + x * b v) - b y) hcont hfd _ hb
  have hlo : -f 1 - (-f 0) ≤ Real.sqrt 2 * Real.sqrt (∑ v, b v * b v) := by
    refine line_slope_le (fun t => -f t)
      (fun x => -((∑ v, b v * Real.exp (a v + x * b v))
        / ∑ v, Real.exp (a v + x * b v) - b y)) hcont.neg (fun x => (hfd x).neg) _ ?_
    intro x
    have := (abs_le.mp (hbound x)).1
    linarith
  rw [hf0, hf1] at hup hlo
  rw [abs_le]
  constructor
  · linarith
  · exact hup

end Smoothness

/-! ## Часть 2: скорость PL на абстрактном евклидовом пространстве -/

section PL

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Один шаг градиентного спуска с каноническим шагом
гладкости `1 / L`. -/
noncomputable def plStep (grad : E → E) (L : ℝ) : E → E :=
  fun θ => θ - (1 / L) • grad θ

/-- **Общая лемма спуска (общее ядро).** Шаг `θ ← θ − γ•grad θ` при гладкости `L`
уменьшает `f` не менее чем на `γ (1 − Lγ/2)‖grad θ‖²`. Её частный случай `γ = 1/L` —
`plStep_descent`; потребители: `pl_descent_step`, `Model.CEMarginPL.pl_descent_step_at`,
`Theory.SafeStep.plStep_nonincreasing`, `gd_progress_convex`,
`Theory.NegativeTransfer.nl_step_mono`. -/
theorem gd_descent (f : E → ℝ) (grad : E → E) (L γ : ℝ)
    (hγpos : 0 < γ) (θ : E)
    (h_smooth : ∀ x y : E, f y ≤ f x + ⟪grad x, y - x⟫_ℝ
      + L / 2 * ‖y - x‖ ^ 2) :
    f (θ - γ • grad θ) ≤ f θ
      - γ * (1 - L * γ / 2) * ‖grad θ‖ ^ 2 := by
  have hstep := h_smooth θ (θ - γ • grad θ)
  have hin : ⟪grad θ, θ - γ • grad θ - θ⟫_ℝ = -(γ) * ‖grad θ‖ ^ 2 := by
    rw [show θ - γ • grad θ - θ = -(γ • grad θ) by module,
      inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hnorm : ‖θ - γ • grad θ - θ‖ ^ 2 = γ ^ 2 * ‖grad θ‖ ^ 2 := by
    rw [show θ - γ • grad θ - θ = -(γ • grad θ) by module,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hγpos, mul_pow]
  rw [hin, hnorm] at hstep
  have hcoef : L / 2 * (γ ^ 2 * ‖grad θ‖ ^ 2)
      = γ * (L * γ / 2) * ‖grad θ‖ ^ 2 := by ring
  rw [hcoef] at hstep
  linarith

/-- **Лемма спуска (общее ядро).** При гладкости `L` в форме посылки шаг `plStep`
уменьшает `f` не менее чем на `‖grad θ‖² / (2L)`. Её используют `pl_descent_step`,
`Model.CEMarginPL.pl_descent_step_at` и `Theory.SafeStep.plStep_nonincreasing`. -/
theorem plStep_descent {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (L : ℝ) (θ : E) (hL : 0 < L)
    (h_smooth : ∀ x y : E, f y ≤ f x + ⟪grad x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2) :
    f (plStep grad L θ) ≤ f θ - ‖grad θ‖ ^ 2 / (2 * L) := by
  have h := gd_descent f grad L (1 / L) (by positivity) θ h_smooth
  rw [plStep]
  have hg : (1 / L : ℝ) * (1 - L * (1 / L) / 2) * ‖grad θ‖ ^ 2 = ‖grad θ‖ ^ 2 / (2 * L) := by
    field_simp
    ring
  rw [hg] at h
  exact h

/-- Одношаговый спуск PL: при лемме спуска с константой
гладкости `L` (форма посылки) и неравенстве PL в форме
нормы градиента `2 * μ * (f x - fstar) ≤ ‖grad x‖ ^ 2` один
`plStep` контрагирует зазор loss на фактор `1 - μ / L`.  Чистая
арифметика первого порядка; выпуклость не используется. -/
theorem pl_descent_step (f : E → ℝ) (grad : E → E) (L μ fstar : ℝ)
    (θ : E) (hL : 0 < L)
    (h_smooth : ∀ x y : E, f y ≤ f x + ⟪grad x, y - x⟫_ℝ
      + L / 2 * ‖y - x‖ ^ 2)
    (h_pl : ∀ x : E, 2 * μ * (f x - fstar) ≤ ‖grad x‖ ^ 2)
    (h_floor : ∀ x : E, fstar ≤ f x) :
    f (plStep grad L θ) - fstar
      ≤ (1 - μ / L) * (f θ - fstar) := by
  have h := plStep_descent f grad L θ hL h_smooth
  have hA : 0 ≤ f θ - fstar := sub_nonneg.2 (h_floor θ)
  have hg : 2 * μ * (f θ - fstar) ≤ ‖grad θ‖ ^ 2 := h_pl θ
  have hd : (1 - μ / L) * (f θ - fstar)
      = (f θ - fstar) - μ * (f θ - fstar) / L := by
    ring
  rw [hd]
  have hmu : μ * (f θ - fstar) / L ≤ ‖grad θ‖ ^ 2 / (2 * L) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hg, hL]
  linarith

/-- Глобальная геометрическая сходимость при PL: после `T` шагов
`plStep grad L` зазор loss затухает геометрически с фактором
`1 - μ / L`.  Посылка `h_rate : μ ≤ L` держит фактор
неотрицательным (чтение как контракции); достаточно PL + гладкости —
выпуклость не посылка. -/
theorem ce_global_convergence (f : E → ℝ) (grad : E → E) (L μ fstar : ℝ)
    (hL : 0 < L) (h_rate : μ ≤ L)
    (h_smooth : ∀ x y : E, f y ≤ f x + ⟪grad x, y - x⟫_ℝ
      + L / 2 * ‖y - x‖ ^ 2)
    (h_pl : ∀ x : E, 2 * μ * (f x - fstar) ≤ ‖grad x‖ ^ 2)
    (h_floor : ∀ x : E, fstar ≤ f x)
    (θ₀ : E) (T : ℕ) :
    f ((plStep grad L)^[T] θ₀) - fstar
      ≤ (1 - μ / L) ^ T * (f θ₀ - fstar) := by
  induction T with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero, one_mul]
  | succ T ih =>
    have hstep := pl_descent_step f grad L μ fstar
      ((plStep grad L)^[T] θ₀) hL h_smooth h_pl h_floor
    have hnn : 0 ≤ 1 - μ / L := by
      rw [sub_nonneg, div_le_one hL]
      linarith
    rw [Function.iterate_succ_apply', pow_succ]
    calc f (plStep grad L ((plStep grad L)^[T] θ₀)) - fstar
        ≤ (1 - μ / L) * (f ((plStep grad L)^[T] θ₀) - fstar) := hstep
      _ ≤ (1 - μ / L) * ((1 - μ / L) ^ T * (f θ₀ - fstar)) :=
          mul_le_mul_of_nonneg_left ih hnn
      _ = (1 - μ / L) ^ T * (1 - μ / L) * (f θ₀ - fstar) := by ring

end PL


/-! ## Часть 3: посылка гладкости закрыта для линейной head

Лемма спуска для `θ ↦ Hagi.ceOneHot t (X *ᵥ θ)` на
`EuclideanSpace ℝ (Fin d)` с константой энергии строк
`ceSmoothL X = ∑ v ∑ j X v j ^ 2` (типа Фробениуса: однообразцовый
аналог гладкости по геометрии данных
`(1/n) ∑ ‖φ(xᵢ)‖²`, здесь ненормированной).  Градиентный функционал
совпадает с направлением производной
`CEGradient.fderiv_ceOneHot_mulVec` (`Xᵀ (softmax (Xθ) − oneHot t)`).
-/

section IdentSmoothness

variable {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] {d : ℕ}

/-- Константа гладкости по энергии строк для линейной head: сумма
квадратов норм строк матрицы признаков `X`. -/
def ceSmoothL (X : Matrix V (Fin d) ℝ) : ℝ := ∑ v, ∑ j, X v j * X v j

/-- Градиент `θ ↦ ceOneHot t (X *ᵥ θ)` в пространстве параметров:
`Xᵀ (softmax (Xθ) − oneHot t)`. -/
noncomputable def ceGrad (X : Matrix V (Fin d) ℝ) (t : V)
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j => ∑ v, (Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v
    - if v = t then 1 else 0) * X v j)

/-- Мост внутреннего произведения: внутреннее произведение с `ceGrad` — это
спаривание softmax-минус-onehot с `X *ᵥ Δ` (направление
`CEGradient.fderiv_ceOneHot_mulVec`). -/
theorem ceGrad_inner (X : Matrix V (Fin d) ℝ) (t : V)
    (θ Δ : EuclideanSpace ℝ (Fin d)) :
    ⟪ceGrad X t θ, Δ⟫_ℝ = ∑ v, (Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v
      - if v = t then 1 else 0) * (X *ᵥ Δ.ofLp) v := by
  simp only [ceGrad, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun v _ =>
    Finset.sum_congr rfl (fun j _ => by ring))

/-- Оценка энергии строк на отображение признаков: `‖X *ᵥ h‖² ≤ ceSmoothL X * ‖h‖²`
(форма явной суммы), по Коши–Буняковскому для каждой строки. -/
theorem feature_map_sq_le (X : Matrix V (Fin d) ℝ)
    (h : EuclideanSpace ℝ (Fin d)) :
    ∑ v, (X *ᵥ h.ofLp) v * (X *ᵥ h.ofLp) v
      ≤ ceSmoothL X * ∑ j, h.ofLp j * h.ofLp j := by
  have hrow : ∀ v : V, (X *ᵥ h.ofLp) v * (X *ᵥ h.ofLp) v
      ≤ (∑ j, X v j * X v j) * ∑ j, h.ofLp j * h.ofLp j := by
    intro v
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ)
      (fun j => X v j) (fun j => h.ofLp j)
    have hexp : (X *ᵥ h.ofLp) v = ∑ j, X v j * h.ofLp j := by
      simp [Matrix.mulVec, dotProduct]
    rw [hexp, show (∑ j, X v j * h.ofLp j) * (∑ j, X v j * h.ofLp j)
        = (∑ j, X v j * h.ofLp j) ^ 2 from by ring]
    have h2 : (∑ j, X v j * X v j) = ∑ j, X v j ^ 2 :=
      Finset.sum_congr rfl (fun j _ => by ring)
    have h3 : ∑ j, h.ofLp j * h.ofLp j = ∑ j, h.ofLp j ^ 2 :=
      Finset.sum_congr rfl (fun j _ => by ring)
    rw [h2, h3]
    exact hcs
  calc ∑ v, (X *ᵥ h.ofLp) v * (X *ᵥ h.ofLp) v
      ≤ ∑ v, (∑ j, X v j * X v j) * ∑ j, h.ofLp j * h.ofLp j :=
        Finset.sum_le_sum (fun v _ => hrow v)
    _ = ceSmoothL X * ∑ j, h.ofLp j * h.ofLp j := by
        rw [ceSmoothL, ← Finset.sum_mul]

/-- **Лемма спуска для CE линейной head**: посылка
гладкости `ce_global_convergence` выведена, а не предположена — с
константой энергии строк `ceSmoothL X` из геометрии данных `X`. -/
theorem ce_smooth_ident (X : Matrix V (Fin d) ℝ) (t : V)
    (θ θ' : EuclideanSpace ℝ (Fin d)) :
    Hagi.ceOneHot t (X *ᵥ θ'.ofLp)
      ≤ Hagi.ceOneHot t (X *ᵥ θ.ofLp) + ⟪ceGrad X t θ, θ' - θ⟫_ℝ
        + ceSmoothL X / 2 * ‖θ' - θ‖ ^ 2 := by
  have hsplit : ∀ w : EuclideanSpace ℝ (Fin d),
      Hagi.ceOneHot t (X *ᵥ w.ofLp)
        = Hagi.lse (X *ᵥ w.ofLp) - (X *ᵥ w.ofLp) t := fun _ => rfl
  have hadd : X *ᵥ θ'.ofLp = X *ᵥ θ.ofLp + X *ᵥ (θ' - θ).ofLp := by
    have h1 : (θ' - θ).ofLp = θ'.ofLp - θ.ofLp := by
      simp [WithLp.ofLp_sub]
    rw [h1, Matrix.mulVec_sub]
    try ring
  have hlsed := lse_descent (X *ᵥ θ.ofLp) (X *ᵥ (θ' - θ).ofLp)
  rw [← hadd] at hlsed
  -- линейная часть точна
  have hlin : (X *ᵥ θ'.ofLp) t = (X *ᵥ θ.ofLp) t + (X *ᵥ (θ' - θ).ofLp) t := by
    rw [hadd, Pi.add_apply]
  -- мост норм
  have hnorm : ‖θ' - θ‖ ^ 2 = ∑ j, (θ' - θ).ofLp j * (θ' - θ).ofLp j := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  -- оценка отображения признаков
  have hfeat := feature_map_sq_le X (θ' - θ)
  -- спаривание softmax минус one-hot часть равно градиентному спариванию
  have hsoftpair : ∑ v, Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v
        * (X *ᵥ (θ' - θ).ofLp) v - (X *ᵥ (θ' - θ).ofLp) t
      = ∑ v, (Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v
          - if v = t then 1 else 0) * (X *ᵥ (θ' - θ).ofLp) v := by
    have hte : (X *ᵥ (θ' - θ).ofLp) t
        = ∑ v, (if v = t then 1 else 0) * (X *ᵥ (θ' - θ).ofLp) v := by
      simp
    rw [hte, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun v _ => by ring)
  -- константа гладкости поглощает норму отображения признаков
  have hsum : (∑ v, (X *ᵥ (θ' - θ).ofLp) v * (X *ᵥ (θ' - θ).ofLp) v) / 2
      ≤ ceSmoothL X / 2 * ∑ j, (θ' - θ).ofLp j * (θ' - θ).ofLp j :=
    by nlinarith [hfeat]
  -- сборка
  rw [hsplit θ', hsplit θ, hlin, ceGrad_inner X t θ (θ' - θ), hnorm]
  linarith [hlsed, hsoftpair, hsum]

/-- Энергия строк положительна тогда и только тогда, когда матрица признаков
ненулевая. -/
theorem ceSmoothL_pos (X : Matrix V (Fin d) ℝ) (hne : X ≠ 0) :
    0 < ceSmoothL X := by
  by_contra hcon
  push Not at hcon
  have hnn : 0 ≤ ceSmoothL X := Finset.sum_nonneg (fun v _ =>
    Finset.sum_nonneg (fun j _ => mul_self_nonneg _))
  have hzero : (∑ v, ∑ j, X v j * X v j : ℝ) = 0 := by
    have := le_antisymm hcon hnn
    exact this
  have hz2 : ∀ v ∈ (Finset.univ : Finset V), ∑ j, X v j * X v j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun v _ =>
      Finset.sum_nonneg (fun j _ => mul_self_nonneg _))).1 hzero
  have hall : ∀ v j, X v j = 0 := by
    intro v j
    have hv := hz2 v (Finset.mem_univ v)
    have hj2 : X v j * X v j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_self_nonneg _)).1 hv j (Finset.mem_univ j)
    nlinarith [mul_self_nonneg (X v j)]
  apply hne
  ext v j
  simp [hall v j]

set_option maxHeartbeats 400000 in
/-- **Глобальная сходимость вещественной лог-линейной head CE с закрытой
посылкой гладкости.**  Конкретизирует `ce_global_convergence`
на `E = EuclideanSpace ℝ (Fin d)` с `f θ = ceOneHot t (X *ᵥ θ)`
и градиентом `ceGrad X t` (`Xᵀ (softmax (Xθ) − oneHot t)`): посылка
леммы спуска `h_smooth` поставляется `ce_smooth_ident`
с константой геометрии данных `ceSmoothL X`.

Честный ledger посылок: PL (`h_pl`), пол loss (`h_floor`),
оптимальное значение `fstar` и условие скорости `h_rate : μ ≤ L`
остаются явными.  PL для one-hot CE не автоматична: она выполняется
при условиях реализуемости/разделимости маржинального типа (softmax
должен уметь выражать цель `t`), что — отдельная
задача формализации.  Вырожденный случай `X = 0` (постоянный loss,
`L = 0`, размер шага `1/L` не определён) исключён `hne`. -/
theorem ce_global_convergence_ident (X : Matrix V (Fin d) ℝ) (t : V)
    (μ fstar : ℝ) (hne : X ≠ 0) (h_rate : μ ≤ ceSmoothL X)
    (h_pl : ∀ θ : EuclideanSpace ℝ (Fin d),
      2 * μ * (Hagi.ceOneHot t (X *ᵥ θ.ofLp) - fstar)
        ≤ ‖ceGrad X t θ‖ ^ 2)
    (h_floor : ∀ θ : EuclideanSpace ℝ (Fin d),
      fstar ≤ Hagi.ceOneHot t (X *ᵥ θ.ofLp))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    Hagi.ceOneHot t (X *ᵥ ((plStep (ceGrad X t) (ceSmoothL X))^[T]
        θ₀).ofLp) - fstar
      ≤ (1 - μ / ceSmoothL X) ^ T
        * (Hagi.ceOneHot t (X *ᵥ θ₀.ofLp) - fstar) := by
  refine ce_global_convergence
    (E := EuclideanSpace ℝ (Fin d))
    (fun θ => Hagi.ceOneHot t (X *ᵥ θ.ofLp)) (ceGrad X t)
    (ceSmoothL X) μ fstar ?_ ?_ ?_ ?_ ?_ θ₀ T <;>
    [exact ceSmoothL_pos X hne; exact h_rate;
     exact fun x y => ce_smooth_ident X t x y; exact h_pl; exact h_floor]


/-- **Сэндвич гладкости линейного CE-головы.** Гессиан `θ ↦ CE(Xθ)` в любой точке —
`Xᵀ diag(w) X`, где `w` — веса softmax с `w v ∈ [0, 1]` (`ce_hessian_rayleigh_le_one`).
Число Рэлея любого направления `d` (то, что измеряет код — JVP вдоль `d = −g`,
`directional_rho_ratio`) не превосходит `ceSmoothL X = ∑‖X_v‖²`: 
`∑ w v (X_v·d)² ≤ ∑ (X_v·d)² ≤ (∑‖X_v‖²)·‖d‖²` (CS по строкам). Значит `ρ ≤ L_true ≤ ceSmoothL X`:
измеренная вдоль одного направления `ρ` — нижняя граница, `ceSmoothL` — верхняя. -/
theorem rayleigh_softmax_hessian_le_frobenius {V : Type} [Fintype V]
    (X : Matrix V (Fin d) ℝ) (w : V → ℝ) (hw0 : ∀ v, 0 ≤ w v) (hw1 : ∀ v, w v ≤ 1)
    (dir : Fin d → ℝ) :
    ∑ v, w v * (∑ j, X v j * dir j) ^ 2
      ≤ (∑ v, ∑ j, X v j * X v j) * (∑ j, dir j * dir j) := by
  have hstep1 : ∑ v, w v * (∑ j, X v j * dir j) ^ 2 ≤ ∑ v, (∑ j, X v j * dir j) ^ 2 := by
    refine Finset.sum_le_sum fun v _ => ?_
    calc w v * (∑ j, X v j * dir j) ^ 2 ≤ 1 * (∑ j, X v j * dir j) ^ 2 :=
          mul_le_mul_of_nonneg_right (hw1 v) (sq_nonneg _)
      _ = (∑ j, X v j * dir j) ^ 2 := one_mul _
  have hstep2 : ∑ v, (∑ j, X v j * dir j) ^ 2
      ≤ (∑ v, ∑ j, X v j * X v j) * (∑ j, dir j * dir j) := by
    have hcs : ∀ v : V, (∑ j, X v j * dir j) ^ 2
        ≤ (∑ j, X v j * X v j) * (∑ j, dir j * dir j) := fun v =>
      by simpa [pow_two] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => X v j) (fun j => dir j)
    calc ∑ v, (∑ j, X v j * dir j) ^ 2
        ≤ ∑ v, (∑ j, X v j * X v j) * (∑ j, dir j * dir j) :=
          Finset.sum_le_sum fun v _ => hcs v
      _ = (∑ v, ∑ j, X v j * X v j) * (∑ j, dir j * dir j) := by rw [Finset.sum_mul]
  exact hstep1.trans hstep2

/-- **Сэндвич:** `ρ(d) ≤ ceSmoothL X` для ненулевого `d` — измеренная однонаправленная
гладкость (нижняя граница истинной `λ_max`) и `ceSmoothL` (верхняя граница, `ce_smooth_ident`)
стягивают `L` с двух сторон. -/
theorem smoothness_sandwich {V : Type} [Fintype V]
    (X : Matrix V (Fin d) ℝ) (w : V → ℝ) (hw0 : ∀ v, 0 ≤ w v) (hw1 : ∀ v, w v ≤ 1)
    (dir : Fin d → ℝ) (hd : ∑ j, dir j * dir j ≠ 0) :
    (∑ v, w v * (∑ j, X v j * dir j) ^ 2) / (∑ j, dir j * dir j)
      ≤ ceSmoothL X := by
  have h := rayleigh_softmax_hessian_le_frobenius X w hw0 hw1 dir
  rw [ceSmoothL]
  have hpos : 0 < ∑ j, dir j * dir j := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Ne.symm hd)
  exact (div_le_iff₀ hpos).2 (by simpa [mul_comm] using h)

end IdentSmoothness

/-! ## Часть 4: сублинейная скорость O(1/T) без PL

Классический градиентный спуск для выпуклой + L-гладкой функции (шаг `1/L`), БЕЗ
посылки Полака–Лоясиевича.  Маршрут (ср. Bubeck, *Convex Optimization:
Algorithms and Complexity*, Thm 3.3; Nesterov, *Introductory Lectures*,
§1.2.3): лемма спуска даёт `f(x⁺) ≤ f(x) − ‖∇f(x)‖²/(2L)`; выпуклость
первого порядка плюс Коши–Буняковский дают зазор субоптимальности
`δ ≤ ⟨∇f(x), x − θstar⟩ ≤ ‖∇f(x)‖·R`; отсюда нелинейная рекурсия
`δ_{t+1} ≤ δ_t − δ_t²/(2LR²)`, замыкаемая нелинейным телескопом без деления
(`nonlin_rec_bound`) в `δ_T ≤ 2LR²/(T+1)` для каждого `T ≥ 1`.

Ledger честности: оценка выполняется для КАЖДОГО индекса итераты `t ≥ 1`, так что
одновременно это форма минимума по итератам и последней итераты; классическая
скорость по СРЕДНЕЙ итерате `f(θ̄_T) − f* ≤ LR²/T` (Йенсен по
среднему итерат) здесь НЕ формализована.  Требуется `h_attains : f θstar ≤ fstar`:
иначе `fstar` — лишь пол, и при всех итератах, закреплённых в
`θstar`, зазор был бы произвольной константой (утверждение
ложно).  Оценка R на все итераты (следствие ограниченности множеств
уровня для CE) остаётся посылкой.
-/

section TangentLower

variable {V : Type} [Fintype V] [Nonempty V]

/-- Нижняя оценка первого порядка (касательная) для log-sum-exp: линейный
андерестиматор в `a`, вычисленный в направлении `b`.  Теорема о среднем
значении на прямой `s ↦ lse (a + s • b)`: `G 1 − G 0 = G'(η)` для
некоторого `η ∈ (0,1)`, и монотонность градиента прямой
(`grad_line_bounds`) даёт `G'(0) ≤ G'(η)`.  Форма первого порядка
выпуклости `ce_loglinear_convex`. -/
theorem lse_tangent_lower (a b : V → ℝ) :
    Hagi.lse a + ∑ v, Hagi.Prelude.softDef a v * b v
      ≤ Hagi.lse (a + b) := by
  set G : ℝ → ℝ := fun s => Real.log (∑ v, Real.exp (a v + s * b v)) with hG
  have hGd : ∀ x : ℝ, HasDerivAt G
      ((∑ v, b v * Real.exp (a v + x * b v))
        / ∑ v, Real.exp (a v + x * b v)) x :=
    fun x => (hasDerivAt_exp_sum_line a b x).log
      (ne_of_gt (exp_sum_line_pos a b x))
  have hcont : ContinuousOn G (Set.Icc 0 1) := fun x _ =>
    (hGd x).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ G (Set.Ioo 0 1) := fun x hx =>
    (hGd x).differentiableAt.differentiableWithinAt
  obtain ⟨η, hη, hηd⟩ := exists_deriv_eq_slope G (by norm_num) hcont hdiff
  rw [(hGd η).deriv] at hηd
  have hmono := grad_line_bounds a b (le_of_lt hη.1)
  have hG1 : G 1 = Hagi.lse (a + b) := by
    simp only [hG]
    congr 1
    exact Finset.sum_congr rfl (fun v _ => by simp [Pi.add_apply])
  have hG0 : G 0 = Hagi.lse a := by
    simp only [hG]
    congr 1
    exact Finset.sum_congr rfl (fun v _ => by simp [Pi.add_apply])
  have hsoft : (∑ v, b v * Real.exp (a v)) / ∑ v, Real.exp (a v)
      = ∑ v, Hagi.Prelude.softDef a v * b v := by
    have hdef : ∀ v : V, Real.exp (a v) / ∑ c, Real.exp (a c)
        = Hagi.Prelude.softDef a v := fun _ => rfl
    have hrw : ∑ v, Hagi.Prelude.softDef a v * b v
        = ∑ v, Real.exp (a v) * b v / ∑ c, Real.exp (a c) :=
      Finset.sum_congr rfl (fun v _ => by rw [← hdef v]; ring)
    rw [hrw, Finset.sum_div]
    exact Finset.sum_congr rfl (fun v _ => by ring)
  have hslope : G 1 - G 0
      = (∑ v, b v * Real.exp (a v + η * b v))
        / ∑ v, Real.exp (a v + η * b v) := by
    rw [hηd]
    field_simp
    ring
  linarith [hG1, hG0, hslope, hmono, hsoft]

end TangentLower

section NoPL

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Одношаговый прогресс при выпуклости + гладкости (БЕЗ PL): один
`plStep` (размер шага `1/L`) уменьшает зазор loss по крайней мере на
квадрат зазора над `2LR²`.  Половина спуска — вычисление
`pl_descent_step`; половина выпуклости — неравенство первого порядка
в минимизаторе `θstar` плюс Коши–Буняковский.  Посылка
`h_attains : f θstar ≤ fstar` ОБЯЗАТЕЛЬНА (вместе с `h_floor` она закрепляет
`fstar = f θstar`); чтение `R = 0` для деления — тривиальное
`δ' ≤ δ` (`x / 0 = 0` в Lean). -/
theorem gd_progress_convex (f : E → ℝ) (grad : E → E) (L fstar R : ℝ)
    (θstar θ : E) (hL : 0 < L) (hR : 0 ≤ R)
    (h_smooth : ∀ x y : E, f y ≤ f x + ⟪grad x, y - x⟫_ℝ
      + L / 2 * ‖y - x‖ ^ 2)
    (h_convex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ ≤ f y)
    (h_floor : ∀ x : E, fstar ≤ f x)
    (h_attains : f θstar ≤ fstar)
    (h_dist : ‖θ - θstar‖ ≤ R) :
    f (plStep grad L θ) - fstar
      ≤ (f θ - fstar)
        - (f θ - fstar) ^ 2 / (2 * L * R ^ 2) := by
  have hstep := plStep_descent f grad L θ hL h_smooth
  rw [plStep] at hstep
  -- половина выпуклости
  have hcvx := h_convex θ θstar
  have hinner : ⟪grad θ, θstar - θ⟫_ℝ = -⟪grad θ, θ - θstar⟫_ℝ := by
    rw [show θstar - θ = -(θ - θstar) from (neg_sub θ θstar).symm,
      inner_neg_right]
  rw [hinner] at hcvx
  have hcs : ⟪grad θ, θ - θstar⟫_ℝ ≤ ‖grad θ‖ * ‖θ - θstar‖ :=
    real_inner_le_norm _ _
  have hdelta : f θ - fstar ≤ ‖grad θ‖ * R := by
    have h1 : f θ - fstar ≤ ⟪grad θ, θ - θstar⟫_ℝ := by
      have h2 := sub_le_sub_right hcvx (f θ)
      linarith [h2, h_attains]
    have h2 : ‖grad θ‖ * ‖θ - θstar‖ ≤ ‖grad θ‖ * R :=
      mul_le_mul_of_nonneg_left h_dist (norm_nonneg _)
    exact le_trans h1 (le_trans hcs h2)
  set δ : ℝ := f θ - fstar with hδ
  have hδnn : 0 ≤ δ := sub_nonneg.2 (h_floor θ)
  have hgnn : (0:ℝ) ≤ ‖grad θ‖ := norm_nonneg _
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · -- R = 0: δ ≤ 0, деление вырождается в 0
    have h0 : δ ≤ 0 := by
      have hm0 : ‖grad θ‖ * 0 = 0 := mul_zero _
      linarith [hdelta, hm0]
    have hzero2 : (2 * L * (0:ℝ) ^ 2) = 0 := by ring
    have hgnn2 : (0:ℝ) ≤ ‖grad θ‖ ^ 2 / (2 * L) :=
      div_nonneg (sq_nonneg _) (by positivity)
    rw [hzero2, div_zero]
    rw [plStep]
    linarith [hstep, h0, hgnn2]
  · have hkey : δ ^ 2 ≤ ‖grad θ‖ ^ 2 * R ^ 2 := by
      nlinarith [hdelta, sq_nonneg δ, sq_nonneg ‖grad θ‖,
        mul_nonneg hgnn hR]
    have h2 : δ ^ 2 / (2 * L * R ^ 2) ≤ ‖grad θ‖ ^ 2 / (2 * L) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hkey]
    rw [plStep]
    linarith [hstep, h2, hδ]

/-- Нелинейный телескоп (форма без деления): из рекурсии
`a (n+1) ≤ a n − c·(a n)²` с `a ≥ 0` и `c > 0` заключаем
`c·(m+2)·a (m+1) ≤ 1`, т.е. `a (m+1) ≤ 1/(c·(m+2))`.  База через AM-GM
(`x − c·x² ≤ 1/(4c)`); шаг через монотонность `x ↦ x·(1−c·x)` на
`[0, 1/(2c)]` (разбор случаев `(m+3)·c·a (m+1) ≥ 1`). -/
theorem nonlin_rec_bound {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hnn : ∀ n, 0 ≤ a n)
    (hrec : ∀ n, a (n + 1) ≤ a n - c * (a n) ^ 2) (m : ℕ) :
    c * ((m:ℝ) + 2) * a (m + 1) ≤ 1 := by
  induction m with
  | zero =>
    have h2 := hrec 0
    have hsq : (1 - 2 * c * (a 0)) ^ 2 ≥ 0 := sq_nonneg _
    have hA : (0:ℝ) ≤ a 0 - c * (a 0) ^ 2 := by nlinarith [h2, hnn 1]
    have hA1 : c * a 1 ≤ c * (a 0 - c * (a 0) ^ 2) :=
      mul_le_mul_of_nonneg_left h2 hc.le
    have hA2 : 2 * c * (a 0 - c * (a 0) ^ 2) ≤ 1 := by nlinarith [hsq]
    have hA3 : 2 * (c * (a 0 - c * (a 0) ^ 2))
        ≤ 2 * c * (a 0 - c * (a 0) ^ 2) := by nlinarith [hA]
    have hA4 : 2 * c * a 1 ≤ 2 * c * (a 0 - c * (a 0) ^ 2) := by
      nlinarith [hA1]
    have hfin : 2 * c * a 1 ≤ 1 := by nlinarith [hA2, hA3, hA4]
    have hgoal : c * 2 * a (0 + 1) ≤ 1 := by
      have e : c * 2 * a (0 + 1) = 2 * c * a 1 := by ring
      rw [e]
      exact hfin
    simpa using hgoal
  | succ m ih =>
    have hcz : (0:ℝ) ≤ c * a (m + 1) := mul_nonneg hc.le (hnn (m + 1))
    have hrecn := hrec (m + 1)
    have hw : c * a (m + 1 + 1) ≤ c * (a (m + 1) - c * (a (m + 1) ^ 2)) :=
      mul_le_mul_of_nonneg_left hrecn hc.le
    have key : c * (((m:ℝ) + 1) + 2) * a (m + 1 + 1)
        ≤ (((m:ℝ) + 1) + 2) * (c * a (m + 1))
          - (((m:ℝ) + 1) + 2) * (c * a (m + 1)) * (c * a (m + 1)) := by
      have m1 : (((m:ℝ) + 1 + 2)) * (c * a (m + 1 + 1))
          ≤ (((m:ℝ) + 1 + 2)) * (c * (a (m + 1) - c * a (m + 1) ^ 2)) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
      have e : (((m:ℝ) + 1 + 2)) * (c * (a (m + 1) - c * a (m + 1) ^ 2))
          = (((m:ℝ) + 1 + 2)) * (c * a (m + 1))
            - (((m:ℝ) + 1 + 2)) * (c * a (m + 1)) * (c * a (m + 1)) := by
        ring
      have e2 : c * (((m:ℝ) + 1 + 2) * a (m + 1 + 1))
          = (((m:ℝ) + 1 + 2)) * (c * a (m + 1 + 1)) := by ring
      nlinarith [m1, e, e2]
    have hIH : (((m:ℝ) + 1) + 1) * (c * a (m + 1)) ≤ 1 := by
      have e : (((m:ℝ) + 1) + 1) * (c * a (m + 1))
          = c * ((m:ℝ) + 2) * a (m + 1) := by ring
      rw [e]
      exact ih
    rcases lt_or_ge 1 ((((m:ℝ) + 1) + 2) * (c * a (m + 1))) with hA' | hB
    · -- 1 < u: произведение u·(c·a) доминирует над членом c·a
      have hA : (1:ℝ) ≤ (((m:ℝ) + 1 + 2)) * (c * a (m + 1)) :=
        le_of_lt hA'
      have step : (((m:ℝ) + 1 + 2)) * (c * a (m + 1))
          - (((m:ℝ) + 1 + 2)) * (c * a (m + 1)) * (c * a (m + 1)) ≤ 1 := by
        have e3 : (((m:ℝ) + 1 + 2)) * (c * a (m + 1)) - (c * a (m + 1))
            = (((m:ℝ) + 1) + 1) * (c * a (m + 1)) := by ring
        nlinarith [hA, hIH, hcz, e3]
      show c * (((m + 1 : ℕ) : ℝ) + 2) * a (m + 1 + 1) ≤ 1
      rw [show ((m + 1 : ℕ) : ℝ) = (m:ℝ) + 1 from by norm_num]
      linarith [key, step]
    · -- u ≤ 1: член с произведением неотрицателен
      have step : (((m:ℝ) + 1 + 2)) * (c * a (m + 1))
          - (((m:ℝ) + 1 + 2)) * (c * a (m + 1)) * (c * a (m + 1)) ≤ 1 := by
        nlinarith [hB, hcz]
      show c * (((m + 1 : ℕ) : ℝ) + 2) * a (m + 1 + 1) ≤ 1
      rw [show ((m + 1 : ℕ) : ℝ) = (m:ℝ) + 1 from by norm_num]
      linarith [key, step]

/-- **Сублинейная скорость O(1/T) БЕЗ PL**: для выпуклой + L-гладкой `f`
градиентный спуск с шагом `1/L` удовлетворяет
`f (θ_T) − fstar ≤ 2·L·R²/(T+1)` для каждого `T ≥ 1`, где `R` ограничивает
расстояние КАЖДОЙ итераты (включая `θ₀`) до минимизатора
`θstar`, достигающего `fstar` (`h_attains`).  Ни PL, ни сильной
выпуклости.  Оценка выполняется для каждого индекса итераты, так что это и форма
минимума по итератам, и форма последней итераты; форма средней итераты
доказана — `ce_rate_averaged`: `f(x̄_T) − f* ≤ L·‖θ₀ − θ*‖²/(2T)`. -/
theorem ce_rate_no_pl (f : E → ℝ) (grad : E → E) (L fstar R : ℝ)
    (hL : 0 < L) (hR : 0 ≤ R)
    (h_smooth : ∀ x y : E, f y ≤ f x + ⟪grad x, y - x⟫_ℝ
      + L / 2 * ‖y - x‖ ^ 2)
    (h_convex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ ≤ f y)
    (h_floor : ∀ x : E, fstar ≤ f x)
    (θstar θ₀ : E) (h_attains : f θstar ≤ fstar)
    (h_dist : ∀ t : ℕ,
      ‖(plStep grad L)^[t] θ₀ - θstar‖ ≤ R)
    (T : ℕ) (hT : 0 < T) :
    f ((plStep grad L)^[T] θ₀) - fstar
      ≤ 2 * L * R ^ 2 / (T + 1) := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · -- R = 0: выпуклость + достижимость дают нулевой зазор на каждой итерате
    have hzero : ∀ t : ℕ,
        f ((plStep grad L)^[t] θ₀) - fstar ≤ 0 := by
      intro t
      have hcvx := h_convex ((plStep grad L)^[t] θ₀) θstar
      have hd0 : ‖(plStep grad L)^[t] θ₀ - θstar‖ ≤ 0 := h_dist t
      have hinner : ⟪grad ((plStep grad L)^[t] θ₀),
          θstar - (plStep grad L)^[t] θ₀⟫_ℝ = 0 := by
        have hnorm0 : (plStep grad L)^[t] θ₀ - θstar = 0 :=
          norm_le_zero_iff.mp hd0
        have hsub : θstar - (plStep grad L)^[t] θ₀
            = -((plStep grad L)^[t] θ₀ - θstar) := (neg_sub _ _).symm
        rw [hsub, inner_neg_right, hnorm0, inner_zero_right, neg_zero]
      rw [hinner] at hcvx
      linarith
    have hrw : 2 * L * (0:ℝ) ^ 2 / (T + 1) = 0 := by
      rw [div_eq_zero_iff]
      exact Or.inl (by ring)
    rw [hrw]
    exact hzero T
  · -- R > 0: нелинейная рекурсия с c = 1/(2LR²)
    set c : ℝ := 1 / (2 * L * R ^ 2) with hc
    have hcpos : 0 < c := by
      rw [hc]
      exact div_pos (by positivity) (by positivity)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hT)
    have hprog : ∀ n : ℕ,
        f ((plStep grad L)^[n + 1] θ₀) - fstar
        ≤ (f ((plStep grad L)^[n] θ₀) - fstar)
          - (f ((plStep grad L)^[n] θ₀) - fstar) ^ 2 / (2 * L * R ^ 2) := by
      intro n
      have h := gd_progress_convex f grad L fstar R θstar
        ((plStep grad L)^[n] θ₀) hL hR
        h_smooth h_convex h_floor h_attains (h_dist n)
      rwa [Function.iterate_succ_apply']
    have hnn : ∀ n, 0 ≤ f ((plStep grad L)^[n] θ₀) - fstar :=
      fun n => sub_nonneg.2 (h_floor _)
    have hrec : ∀ n, (fun t => f ((plStep grad L)^[t] θ₀) - fstar) (n + 1)
        ≤ (fun t => f ((plStep grad L)^[t] θ₀) - fstar) n
        - c * (fun t => f ((plStep grad L)^[t] θ₀) - fstar) n ^ 2 := by
      intro n
      have hconv : ∀ z : ℝ, c * z = z / (2 * L * R ^ 2) := by
        intro z; rw [hc]; field_simp
      have hp := hprog n
      show f ((plStep grad L)^[n + 1] θ₀) - fstar ≤ _ - c * _
      rw [hconv _]
      exact hp
    have hbound := nonlin_rec_bound hcpos hnn hrec m
    have hpos : (0:ℝ) < c * ((m:ℝ) + 2) :=
      mul_pos hcpos (by positivity)
    have hfinal : f ((plStep grad L)^[m + 1] θ₀) - fstar
        ≤ 1 / (c * ((m:ℝ) + 2)) := by
      rw [le_div_iff₀ hpos]
      have he : (f ((plStep grad L)^[m + 1] θ₀) - fstar) * (c * ((m:ℝ) + 2))
          = c * ((m:ℝ) + 2)
            * (f ((plStep grad L)^[m + 1] θ₀) - fstar) := by ring
      rw [he]
      exact hbound
    have hrw : 1 / (c * ((m:ℝ) + 2)) = 2 * L * R ^ 2 / ((m:ℝ) + 1 + 1) := by
      have h1 : c * ((m:ℝ) + 2) = ((m:ℝ) + 2) / (2 * L * R ^ 2) := by
        rw [hc]; field_simp
      rw [h1, one_div_div]
      congr 1
      ring
    rw [hrw] at hfinal
    rw [show ((m + 1 : ℕ) : ℝ) + 1 = (m:ℝ) + 1 + 1 from by norm_num]
    exact hfinal

/-- Разложение нормы после градиентного шага `x⁺ = x − (1/L)•g`. -/
theorem step_norm_sq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a g : E) (L : ℝ)
    (hL : 0 < L) :
    ‖a - (1/L : ℝ) • g‖^2 = ‖a‖^2 - (2/L) * ⟪g, a⟫_ℝ + ‖g‖^2 / L^2 := by
  have h2 : (1 / L * ‖g‖) ^ 2 = ‖g‖ ^ 2 / L ^ 2 := by field_simp
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity), h2]
  ring

/-- **Сильная форма кокоэрцитивного шага (Ryu)**: для выпуклой `L`-гладкой `f`
`f y ≥ f x + ⟪g x, y − x⟫ + (1/(2L))·‖g y − g x‖²`. -/
theorem smooth_convex_tangent_gap {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (L : ℝ) (hL : 0 < L)
    (h_smooth : ∀ x y : E, f y ≤ f x + ⟪grad x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)
    (h_convex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ ≤ f y) (x y : E) :
    f x + ⟪grad x, y - x⟫_ℝ + (1 / (2 * L)) * ‖grad y - grad x‖ ^ 2 ≤ f y := by
  set e := grad y - grad x with he
  set w := y - (1 / L : ℝ) • e with hw
  have hw1 : w - y = (-(1 / L : ℝ)) • e := by simp [hw]
  have hw2 : w - x = (y - x) - (1 / L : ℝ) • e := by simp [hw]; abel
  have h1 := h_smooth y w
  have h2 := h_convex x w
  rw [hw1] at h1
  rw [hw2] at h2
  have hinn1 : ⟪grad y, (-(1 / L : ℝ)) • e⟫_ℝ = -(1 / L) * ⟪grad y, e⟫_ℝ := by
    rw [real_inner_smul_right]
  have hinn2 : ⟪grad x, (y - x) - (1 / L : ℝ) • e⟫_ℝ
      = ⟪grad x, y - x⟫_ℝ - (1 / L) * ⟪grad x, e⟫_ℝ := by
    rw [inner_sub_right, real_inner_smul_right]
  have hnorm : ‖-(1 / L : ℝ) • e‖ ^ 2 = (1 / L) ^ 2 * ‖e‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), mul_pow]
  rw [hinn1, hnorm] at h1
  rw [hinn2] at h2
  have key : f x + ⟪grad x, y - x⟫_ℝ - (1 / L) * ⟪grad x, e⟫_ℝ
      ≤ f y - (1 / L) * ⟪grad y, e⟫_ℝ + L / 2 * ((1 / L) ^ 2 * ‖e‖ ^ 2) := by
    linarith [h1, h2]
  have hee : ⟪grad y - grad x, e⟫_ℝ = ‖e‖ ^ 2 := by
    rw [he]; exact real_inner_self_eq_norm_sq _
  have hee' : ⟪grad y, e⟫_ℝ - ⟪grad x, e⟫_ℝ = ‖e‖ ^ 2 := by
    rw [← inner_sub_left, hee]
  have hcoef : L / 2 * ((1 / L) ^ 2 * ‖e‖ ^ 2) = (1 / (2 * L)) * ‖e‖ ^ 2 := by field_simp
  rw [hcoef] at key
  have hsplit : (1 / L) * ‖e‖ ^ 2 = (1 / (2 * L)) * ‖e‖ ^ 2 + (1 / (2 * L)) * ‖e‖ ^ 2 := by
    field_simp
    ring
  have hd : (1 / L) * (⟪grad y, e⟫_ℝ - ⟪grad x, e⟫_ℝ)
      = (1 / L) * ⟪grad y, e⟫_ℝ - (1 / L) * ⟪grad x, e⟫_ℝ := by ring
  rw [hee'] at hd
  linarith [key, hd, hsplit]

/-- **Кокоэрцитивность (Байон–Хаддад)**: `⟪g y − g x, y − x⟫ ≥ (1/L)·‖g y − g x‖²` —
сумма сильной формы для `(x, y)` и `(y, x)`. -/
theorem grad_cocoercive {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (L : ℝ) (hL : 0 < L)
    (h_smooth : ∀ x y : E, f y ≤ f x + ⟪grad x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)
    (h_convex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ ≤ f y) (x y : E) :
    (1 / L) * ‖grad y - grad x‖ ^ 2 ≤ ⟪grad y - grad x, y - x⟫_ℝ := by
  have h1 := smooth_convex_tangent_gap f grad L hL h_smooth h_convex x y
  have h2 := smooth_convex_tangent_gap f grad L hL h_smooth h_convex y x
  have hn : ‖grad x - grad y‖ ^ 2 = ‖grad y - grad x‖ ^ 2 := by
    rw [norm_sub_rev]
  have hn2 : (1 / (2 * L)) * ‖grad y - grad x‖ ^ 2 + (1 / (2 * L)) * ‖grad y - grad x‖ ^ 2
      = (1 / L) * ‖grad y - grad x‖ ^ 2 := by field_simp; ring
  -- атомы: a = ⟨g x, y − x⟩, b = ⟨g y, x − y⟩, c = ⟨g y − g x, y − x⟩;  c = − (a + b)
  have hc : ⟪grad y - grad x, y - x⟫_ℝ = -(⟪grad x, y - x⟫_ℝ + ⟪grad y, x - y⟫_ℝ) := by
    rw [inner_sub_left]
    have h1 : ⟪grad x, y - x⟫_ℝ = -⟪grad x, x - y⟫_ℝ := by
      rw [show y - x = -(x - y) by abel, inner_neg_right]
    have h2 : ⟪grad y, y - x⟫_ℝ = -⟪grad y, x - y⟫_ℝ := by
      rw [show y - x = -(x - y) by abel, inner_neg_right]
    rw [h1, h2]; ring
  rw [hn] at h2
  rw [hc]
  linarith

/-- **Убывание расстояния до минимизатора**: один шаг `1/L` даёт
`‖x⁺ − x*‖² ≤ ‖x − x*‖² − (2/L)·(f x⁺ − f*)` — ядро телескопа для средней итераты. -/
theorem gd_dist_drop {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (L fstar : ℝ) (θstar θ : E) (hL : 0 < L)
    (h_smooth : ∀ x y : E, f y ≤ f x + ⟪grad x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)
    (h_convex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ ≤ f y)
    (h_attains : f θstar ≤ fstar) :
    ‖(θ - (1 / L : ℝ) • grad θ) - θstar‖ ^ 2
      ≤ ‖θ - θstar‖ ^ 2 - (2 / L) * (f (θ - (1 / L : ℝ) • grad θ) - fstar) := by
  have hstep := plStep_descent f grad L θ hL h_smooth
  rw [plStep] at hstep
  have hcvx := h_convex θ θstar
  have hinner : ⟪grad θ, θstar - θ⟫_ℝ = -⟪grad θ, θ - θstar⟫_ℝ := by
    rw [show θstar - θ = -(θ - θstar) from (neg_sub θ θstar).symm, inner_neg_right]
  rw [hinner] at hcvx
  have hgap : f θ - fstar ≤ ⟪grad θ, θ - θstar⟫_ℝ := by
    have h2 := sub_le_sub_right hcvx (f θ)
    linarith [h2, h_attains]
  have hexp := Hagi.Model.CEGlobalConvergence.step_norm_sq (θ - θstar) (grad θ) L hL
  have hsub : (θ - θstar) - (1 / L : ℝ) • grad θ
      = (θ - (1 / L : ℝ) • grad θ) - θstar := by abel
  rw [hsub] at hexp
  have hpos : (0 : ℝ) ≤ 2 / L := by positivity
  have h1 : (2 / L) * (f θ - fstar) ≤ (2 / L) * ⟪grad θ, θ - θstar⟫_ℝ :=
    mul_le_mul_of_nonneg_left hgap hpos
  have h2 : ‖grad θ‖ ^ 2 / L ^ 2 = (2 / L) * (‖grad θ‖ ^ 2 / (2 * L)) := by field_simp
  have h3 : (2 / L) * (‖grad θ‖ ^ 2 / (2 * L)) ≤ (2 / L) * (f θ - f (θ - (1 / L : ℝ) • grad θ)) :=
    mul_le_mul_of_nonneg_left (show ‖grad θ‖ ^ 2 / (2 * L) ≤ f θ - f (θ - (1 / L : ℝ) • grad θ) by linarith [hstep]) hpos
  have h4 : (2 / L) * (f θ - f (θ - (1 / L : ℝ) • grad θ))
      = (2 / L) * (f θ - fstar) - (2 / L) * (f (θ - (1 / L : ℝ) • grad θ) - fstar) := by ring
  rw [hexp, h2]
  linarith

/-- **Телескоп расстояний (усиленная форма)**: для GD с шагом `1/L`
`‖x_T − θ*‖² + (2/L)·Σ_{t=1}^{T} (f x_t − f*) ≤ ‖θ₀ − θ*‖²`, где `x_t = (plStep)^[t] θ₀`. -/
theorem gd_dist_telescope {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : E → ℝ) (grad : E → E) (L fstar : ℝ)
    (θstar θ₀ : E) (hL : 0 < L)
    (h_smooth : ∀ x y : E, f y ≤ f x + ⟪grad x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)
    (h_convex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ ≤ f y)
    (h_attains : f θstar ≤ fstar) (T : ℕ) :
    ‖(plStep grad L)^[T] θ₀ - θstar‖ ^ 2
        + (2 / L) * ∑ t ∈ Finset.range T, (f ((plStep grad L)^[t + 1] θ₀) - fstar)
      ≤ ‖θ₀ - θstar‖ ^ 2 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ]
    have hstep := gd_dist_drop f grad L fstar θstar ((plStep grad L)^[T] θ₀) hL h_smooth
      h_convex h_attains
    have hit : (plStep grad L)^[T + 1] θ₀
        = (plStep grad L)^[T] θ₀ - (1 / L : ℝ) • grad ((plStep grad L)^[T] θ₀) := by
      rw [Function.iterate_succ_apply']
      rfl
    rw [← hit] at hstep
    have hmul : (2 / L) * (∑ t ∈ Finset.range T, (f ((plStep grad L)^[t + 1] θ₀) - fstar)
        + (f ((plStep grad L)^[T + 1] θ₀) - fstar))
        = (2 / L) * ∑ t ∈ Finset.range T, (f ((plStep grad L)^[t + 1] θ₀) - fstar)
          + (2 / L) * (f ((plStep grad L)^[T + 1] θ₀) - fstar) := by ring
    rw [hmul]
    linarith
/-- **Сумма зазоров ограничена**: `Σ_{t=1}^{T} (f x_t − f*) ≤ (L/2)·‖θ₀ − θ*‖²`. -/
theorem gd_gap_sum_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (L fstar : ℝ)
    (θstar θ₀ : E) (hL : 0 < L)
    (h_smooth : ∀ x y : E, f y ≤ f x + ⟪grad x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)
    (h_convex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ ≤ f y)
    (h_attains : f θstar ≤ fstar) (T : ℕ) :
    ∑ t ∈ Finset.range T, (f ((plStep grad L)^[t + 1] θ₀) - fstar)
      ≤ (L / 2) * ‖θ₀ - θstar‖ ^ 2 := by
  have h := gd_dist_telescope f grad L fstar θstar θ₀ hL h_smooth h_convex h_attains T
  have hn : 0 ≤ ‖(plStep grad L)^[T] θ₀ - θstar‖ ^ 2 := sq_nonneg _
  have hpos : 0 < 2 / L := by positivity
  have : (2 / L)⁻¹ * ((2 / L) * ∑ t ∈ Finset.range T, (f ((plStep grad L)^[t + 1] θ₀) - fstar))
      = ∑ t ∈ Finset.range T, (f ((plStep grad L)^[t + 1] θ₀) - fstar) := by field_simp
  have hinv : (2 / L)⁻¹ = L / 2 := by field_simp
  calc ∑ t ∈ Finset.range T, (f ((plStep grad L)^[t + 1] θ₀) - fstar)
      = (2 / L)⁻¹ * ((2 / L) * ∑ t ∈ Finset.range T, (f ((plStep grad L)^[t + 1] θ₀) - fstar)) := this.symm
    _ ≤ (2 / L)⁻¹ * ‖θ₀ - θstar‖ ^ 2 := (mul_le_mul_of_nonneg_left (by linarith [h, hn]) (by positivity))
    _ = (L / 2) * ‖θ₀ - θstar‖ ^ 2 := by rw [hinv]

/-- Субградиентная выпуклость ⇒ `ConvexOn` на всём пространстве. -/
theorem convexOn_of_subgrad {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (h_convex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ ≤ f y) :
    ConvexOn ℝ (Set.univ : Set E) f := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have h1 := h_convex (a • x + b • y) x
  have h2 := h_convex (a • x + b • y) y
  have hz : a • (x - (a • x + b • y)) + b • (y - (a • x + b • y)) = (0 : E) := by
    calc a • (x - (a • x + b • y)) + b • (y - (a • x + b • y))
        = (a • x + b • y) - (a + b) • (a • x + b • y) := by module
      _ = (0 : E) := by rw [hab]; simp
  have hcomb : a * ⟪grad (a • x + b • y), x - (a • x + b • y)⟫_ℝ
      + b * ⟪grad (a • x + b • y), y - (a • x + b • y)⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hz,
      inner_zero_right]
  have hsm : a • f x + b • f y = a * f x + b * f y := by simp [smul_eq_mul]
  rw [hsm]
  have k1 : a * f (a • x + b • y) + a * ⟪grad (a • x + b • y), x - (a • x + b • y)⟫_ℝ
      ≤ a * f x := by nlinarith [mul_le_mul_of_nonneg_left h1 ha]
  have k2 : b * f (a • x + b • y) + b * ⟪grad (a • x + b • y), y - (a • x + b • y)⟫_ℝ
      ≤ b * f y := by nlinarith [mul_le_mul_of_nonneg_left h2 hb]
  have hab2 : a + b = 1 := hab
  have hfm : (a + b) * f (a • x + b • y) = f (a • x + b • y) := by rw [hab2, one_mul]
  nlinarith [k1, k2, hcomb, hfm]

/-- **Дженсен для конечного среднего**: для выпуклой `f` и `T ≥ 1`
`f((1/T)·Σ_{t<T} g t) ≤ (1/T)·Σ_{t<T} f (g t)`. -/
theorem convexOn_mean_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (hf : ConvexOn ℝ (Set.univ : Set E) f) (g : ℕ → E) {T : ℕ} (hT : 0 < T) :
    f ((1 / T : ℝ) • ∑ t ∈ Finset.range T, g t)
      ≤ (1 / T : ℝ) * ∑ t ∈ Finset.range T, f (g t) := by
  induction T with
  | zero => exact absurd hT (by omega)
  | succ T ih =>
    by_cases hT0 : T = 0
    · simp [hT0]
    · have hTpos : 0 < T := Nat.pos_of_ne_zero hT0
      have ih' := ih hTpos
      rw [Finset.sum_range_succ]
      have hcast : ((T + 1 : ℕ) : ℝ) = (T : ℝ) + 1 := by norm_num
      rw [Finset.sum_range_succ, hcast]
      have e : (1 : ℝ) / ((T : ℝ) + 1) = (T : ℝ) / ((T : ℝ) + 1) * (1 / (T : ℝ)) := by
        field_simp
      have hsplit : (1 / ((T : ℝ) + 1)) • (∑ t ∈ Finset.range T, g t + g T)
          = ((T : ℝ) / ((T : ℝ) + 1)) • ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, g t)
            + (1 / ((T : ℝ) + 1)) • g T := by
        rw [smul_add, e, smul_smul]
      rw [hsplit]
      have hw : (T : ℝ) / ((T : ℝ) + 1) + 1 / ((T : ℝ) + 1) = 1 := by field_simp
      have hc : f (((T : ℝ) / ((T : ℝ) + 1)) • ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, g t)
            + (1 / ((T : ℝ) + 1)) • g T)
          ≤ ((T : ℝ) / ((T : ℝ) + 1)) * f ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, g t)
            + (1 / ((T : ℝ) + 1)) * f (g T) :=
        hf.2 (Set.mem_univ _) (Set.mem_univ _) (by positivity) (by positivity) hw
      calc f (((T : ℝ) / ((T : ℝ) + 1)) • ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, g t)
            + (1 / ((T : ℝ) + 1)) • g T)
          ≤ ((T : ℝ) / ((T : ℝ) + 1)) * f ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, g t)
            + (1 / ((T : ℝ) + 1)) * f (g T) := hc
        _ ≤ ((T : ℝ) / ((T : ℝ) + 1)) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, f (g t))
            + (1 / ((T : ℝ) + 1)) * f (g T) :=
          add_le_add (mul_le_mul_of_nonneg_left ih' (div_nonneg (Nat.cast_nonneg T) (by positivity))) (le_refl _)
        _ = (1 / ((T : ℝ) + 1)) * (∑ t ∈ Finset.range T, f (g t) + f (g T)) := by
          rw [mul_add]; field_simp
/-- **Оценка средней итераты O(1/T) без PL**: для выпуклой `L`-гладкой `f` и GD с
шагом `1/L` средняя итерата `x̄_T = (1/T)·Σ_{t=1}^{T} x_t` удовлетворяет
`f(x̄_T) − f* ≤ L·‖θ₀ − θ*‖² / (2T)` (Дженсен + сумма зазоров). -/
theorem ce_rate_averaged {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (L fstar : ℝ) (θstar θ₀ : E) (hL : 0 < L)
    (h_smooth : ∀ x y : E, f y ≤ f x + ⟪grad x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)
    (h_convex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ ≤ f y)
    (h_attains : f θstar ≤ fstar) (T : ℕ) (hT : 0 < T) :
    f ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, (plStep grad L)^[t + 1] θ₀) - fstar
      ≤ L * ‖θ₀ - θstar‖ ^ 2 / (2 * (T : ℝ)) := by
  have hconv := convexOn_of_subgrad f grad h_convex
  have hj := convexOn_mean_le f hconv (fun t => (plStep grad L)^[t + 1] θ₀) hT
  have hs := gd_gap_sum_le f grad L fstar θstar θ₀ hL h_smooth h_convex h_attains T
  have hsum : ∑ t ∈ Finset.range T, (f ((plStep grad L)^[t + 1] θ₀) - fstar)
      = (∑ t ∈ Finset.range T, f ((plStep grad L)^[t + 1] θ₀)) - (T : ℝ) * fstar := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hT)
  have h1 : f ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, (plStep grad L)^[t + 1] θ₀)
      ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (f ((plStep grad L)^[t + 1] θ₀) - fstar)
        + fstar := by
    rw [hsum]
    have hf0 : (1 / (T : ℝ)) * ((T : ℝ) * fstar) = fstar := by field_simp
    linarith [hj, hf0]
  have h2 : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (f ((plStep grad L)^[t + 1] θ₀) - fstar)
      ≤ (1 / (T : ℝ)) * ((L / 2) * ‖θ₀ - θstar‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  have hlast : (1 / (T : ℝ)) * ((L / 2) * ‖θ₀ - θstar‖ ^ 2)
      = L * ‖θ₀ - θstar‖ ^ 2 / (2 * (T : ℝ)) := by field_simp
  linarith

/-- **Число шагов до точности `ε` (средняя итерата)**: при `ε > 0` и
`T ≥ L·D²/(2ε)` средняя итерата достигает `f(x̄_T) − f* ≤ ε`. -/
theorem ce_rate_averaged_steps {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (L fstar : ℝ) (θstar θ₀ : E) (hL : 0 < L)
    (h_smooth : ∀ x y : E, f y ≤ f x + ⟪grad x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)
    (h_convex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ ≤ f y)
    (h_attains : f θstar ≤ fstar) (ε : ℝ) (hε : 0 < ε)
    (T : ℕ) (hT : 0 < T) (hsteps : L * ‖θ₀ - θstar‖ ^ 2 / (2 * ε) ≤ (T : ℝ)) :
    f ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, (plStep grad L)^[t + 1] θ₀) - fstar
      ≤ ε := by
  have h := ce_rate_averaged f grad L fstar θstar θ₀ hL h_smooth h_convex h_attains T hT
  have hD : 0 ≤ ‖θ₀ - θstar‖ ^ 2 := sq_nonneg _
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hcmp : L * ‖θ₀ - θstar‖ ^ 2 / (2 * (T : ℝ)) ≤ ε := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (T : ℝ))]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ε)] at hsteps
    nlinarith [hsteps, hL, hD]
  linarith [h, hcmp]

/-- **Один шумный шаг SGD (точная алгебра)**: для unbiased-оценки `gt = g + ξ`,
шага `γ` и выпуклой `f`: `‖x⁺ − x*‖² ≤ ‖x − x*‖² − 2γ(f x − f*) + γ²‖gt‖²`
(перекрёстный член `⟨g, d⟩ ≥ f x − f*`; шум входит только через `‖gt‖²`). -/
theorem sgd_step_dist_drop {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (fstar γ : ℝ) (θstar θ gt : E)
    (h_convex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ ≤ f y)
    (h_attains : f θstar ≤ fstar) (hγ : 0 ≤ γ) (h_unbiased : gt = grad θ) :
    ‖(θ - γ • gt) - θstar‖ ^ 2
      ≤ ‖θ - θstar‖ ^ 2 - 2 * γ * (f θ - fstar) + γ ^ 2 * ‖gt‖ ^ 2 := by
  rw [h_unbiased]
  have hcvx := h_convex θ θstar
  have hinner : ⟪grad θ, θstar - θ⟫_ℝ = -⟪grad θ, θ - θstar⟫_ℝ := by
    rw [show θstar - θ = -(θ - θstar) from (neg_sub θ θstar).symm, inner_neg_right]
  rw [hinner] at hcvx
  have hgap : f θ - fstar ≤ ⟪grad θ, θ - θstar⟫_ℝ := by
    have h2 := sub_le_sub_right hcvx (f θ)
    linarith [h2, h_attains]
  have hexp : ‖(θ - θstar) - γ • grad θ‖ ^ 2
      = ‖θ - θstar‖ ^ 2 - 2 * γ * ⟪grad θ, θ - θstar⟫_ℝ + γ ^ 2 * ‖grad θ‖ ^ 2 := by
    have hn : (‖γ‖ * ‖grad θ‖) ^ 2 = γ ^ 2 * ‖grad θ‖ ^ 2 := by
      rw [mul_pow, ← sq_abs γ, Real.norm_eq_abs]
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul, hn]
    ring
  have hsub : (θ - θstar) - γ • grad θ = (θ - γ • grad θ) - θstar := by abel
  rw [hsub] at hexp
  rw [hexp]
  have h5 : 2 * (γ * ⟪grad θ, θ - θstar⟫_ℝ) ≥ 2 * (γ * (f θ - fstar)) := by
    have := mul_le_mul_of_nonneg_left hgap hγ
    nlinarith [this]
  linarith [h5]


/-- **Телескоп SGD (детерминированная форма)**: для траектории
`x_{t+1} = x_t − γ•gt_t`, шага `γ ≥ 0`, выпуклой `f` с минимумом `f*` в `x*`:
`‖x_T − x*‖² + 2γ·Σ_{t<T}(f x_t − f*) ≤ ‖x₀ − x*‖² + γ²·Σ_{t<T}‖gt_t‖²`. -/
theorem sgd_dist_telescope {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (fstar γ : ℝ) (θstar : E) (x : ℕ → E) (gt : ℕ → E)
    (hγ : 0 ≤ γ)
    (h_convex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ ≤ f y)
    (h_attains : f θstar ≤ fstar)
    (hstep : ∀ t, x (t + 1) = x t - γ • gt t) (hunb : ∀ t, gt t = grad (x t))
    (T : ℕ) :
    ‖x T - θstar‖ ^ 2 + 2 * γ * ∑ t ∈ Finset.range T, (f (x t) - fstar)
      ≤ ‖x 0 - θstar‖ ^ 2 + γ ^ 2 * ∑ t ∈ Finset.range T, ‖gt t‖ ^ 2 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h := sgd_step_dist_drop f grad fstar γ θstar (x T) (gt T) h_convex h_attains hγ
      (hunb T)
    rw [← hstep T] at h
    have hm1 : 2 * γ * (∑ t ∈ Finset.range T, (f (x t) - fstar) + (f (x T) - fstar))
        = 2 * γ * ∑ t ∈ Finset.range T, (f (x t) - fstar) + 2 * γ * (f (x T) - fstar) := by
      rw [mul_add]
    have hm2 : γ ^ 2 * (∑ t ∈ Finset.range T, ‖gt t‖ ^ 2 + ‖gt T‖ ^ 2)
        = γ ^ 2 * ∑ t ∈ Finset.range T, ‖gt t‖ ^ 2 + γ ^ 2 * ‖gt T‖ ^ 2 := by
      rw [mul_add]
    rw [hm1, hm2]
    linarith
/-- **Усреднённый SGD (детерминированная форма)**: `f(x̄_T) − f* ≤ (‖x₀ − x*‖² +
γ²·Σ_{t<T}‖gt_t‖²)/(2γT)` при `γ > 0`, `T ≥ 1`; с `‖gt_t‖² ≤ σ²` даёт
`D²/(2γT) + γσ²/2`. -/
theorem sgd_rate_averaged {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (fstar γ : ℝ) (θstar : E) (x : ℕ → E) (gt : ℕ → E)
    (hγ : 0 < γ)
    (h_convex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ ≤ f y)
    (h_attains : f θstar ≤ fstar)
    (hstep : ∀ t, x (t + 1) = x t - γ • gt t) (hunb : ∀ t, gt t = grad (x t))
    (T : ℕ) (hT : 0 < T) :
    f ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, x t) - fstar
      ≤ (‖x 0 - θstar‖ ^ 2 + γ ^ 2 * ∑ t ∈ Finset.range T, ‖gt t‖ ^ 2) / (2 * γ * (T : ℝ)) := by
  have htel := sgd_dist_telescope f grad fstar γ θstar x gt hγ.le h_convex h_attains hstep
    hunb T
  have hconv := convexOn_of_subgrad f grad h_convex
  have hj := convexOn_mean_le f hconv x hT
  have hnn : 0 ≤ ‖x T - θstar‖ ^ 2 := sq_nonneg _
  have hsum : ∑ t ∈ Finset.range T, (f (x t) - fstar)
      = (∑ t ∈ Finset.range T, f (x t)) - (T : ℝ) * fstar := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hT)
  have h1 : f ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, x t)
      ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (f (x t) - fstar) + fstar := by
    rw [hsum]
    have hf0 : (1 / (T : ℝ)) * ((T : ℝ) * fstar) = fstar := by field_simp
    linarith [hj, hf0]
  have hbound : 2 * γ * ∑ t ∈ Finset.range T, (f (x t) - fstar)
      ≤ ‖x 0 - θstar‖ ^ 2 + γ ^ 2 * ∑ t ∈ Finset.range T, ‖gt t‖ ^ 2 := by
    linarith [htel, hnn]
  have hdiv : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (f (x t) - fstar)
      ≤ (‖x 0 - θstar‖ ^ 2 + γ ^ 2 * ∑ t ∈ Finset.range T, ‖gt t‖ ^ 2) / (2 * γ * (T : ℝ)) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * γ * (T : ℝ))]
    have hinv : (1 / (T : ℝ)) * (2 * γ * (T : ℝ)) = 2 * γ := by field_simp
    calc ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (f (x t) - fstar)) * (2 * γ * (T : ℝ))
        = 2 * γ * ∑ t ∈ Finset.range T, (f (x t) - fstar) := by
          field_simp
      _ ≤ ‖x 0 - θstar‖ ^ 2 + γ ^ 2 * ∑ t ∈ Finset.range T, ‖gt t‖ ^ 2 := hbound
  linarith [h1, hdiv]
/-- **Усреднённый SGD с ограниченной второй моментой градиента**: если
`‖gt_t‖² ≤ σ²` и `‖x₀ − x*‖² ≤ D²`, то `f(x̄_T) − f* ≤ D²/(2γT) + γσ²/2`. -/
theorem sgd_rate_averaged_bounded {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (fstar γ σ D : ℝ) (θstar : E) (x : ℕ → E) (gt : ℕ → E)
    (hγ : 0 < γ) (hσ : 0 ≤ σ) (hD : 0 ≤ D)
    (h_convex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ ≤ f y)
    (h_attains : f θstar ≤ fstar)
    (hstep : ∀ t, x (t + 1) = x t - γ • gt t) (hunb : ∀ t, gt t = grad (x t))
    (hσb : ∀ t, ‖gt t‖ ^ 2 ≤ σ ^ 2) (hDb : ‖x 0 - θstar‖ ^ 2 ≤ D ^ 2)
    (T : ℕ) (hT : 0 < T) :
    f ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, x t) - fstar
      ≤ D ^ 2 / (2 * γ * (T : ℝ)) + γ * σ ^ 2 / 2 := by
  have h := sgd_rate_averaged f grad fstar γ θstar x gt hγ h_convex h_attains hstep hunb T hT
  have hsumσ : γ ^ 2 * ∑ t ∈ Finset.range T, ‖gt t‖ ^ 2 ≤ γ ^ 2 * ((T : ℝ) * σ ^ 2) := by
    calc γ ^ 2 * ∑ t ∈ Finset.range T, ‖gt t‖ ^ 2
        ≤ γ ^ 2 * ∑ t ∈ Finset.range T, σ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hσb t) (sq_nonneg γ)
      _ = γ ^ 2 * ((T : ℝ) * σ ^ 2) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hT)
  have heq : (D ^ 2 + γ ^ 2 * ((T : ℝ) * σ ^ 2)) / (2 * γ * (T : ℝ))
      = D ^ 2 / (2 * γ * (T : ℝ)) + γ * σ ^ 2 / 2 := by
    field_simp
  have hle : (‖x 0 - θstar‖ ^ 2 + γ ^ 2 * ∑ t ∈ Finset.range T, ‖gt t‖ ^ 2) / (2 * γ * (T : ℝ))
      ≤ (D ^ 2 + γ ^ 2 * ((T : ℝ) * σ ^ 2)) / (2 * γ * (T : ℝ)) :=
    div_le_div_of_nonneg_right (add_le_add hDb hsumσ) (by positivity)
  rw [heq] at hle
  linarith [h, hle]
/-- **Оптимальный шаг SGD**: для `D ≥ 0`, `σ > 0` минимум по `γ > 0` выражения
`D²/(2γT) + γσ²/2` равен `Dσ/√T` и достигается при `γ = D/(σ√T)`; в частности при
`γ = D/(σ√T)` оценка не превосходит `Dσ/√T`. -/
theorem sgd_optimal_step (D σ T γ : ℝ) (hD : 0 ≤ D) (hσ : 0 < σ) (hT : 0 < T)
    (hγ : γ = D / (σ * Real.sqrt T)) :
    D ^ 2 / (2 * γ * T) + γ * σ ^ 2 / 2 ≤ D * σ / Real.sqrt T := by
  rw [hγ]
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hsq : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT.le
  have hsD : Real.sqrt T ≠ 0 := ne_of_gt hs
  by_cases hD0 : D = 0
  · simp [hD0]
  · have hDpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hD0)
    field_simp
    rw [hsq]
    nlinarith [sq_nonneg (D - σ * 0), mul_pos hDpos hσ, sq_nonneg (Real.sqrt T - 1),
      Real.sqrt_nonneg T]


/-- **Шумовой пол SGD**: при шаге `γ = 1/L` усреднённый SGD с `‖gt‖² ≤ σ²` достигает
`f(x̄_T) − f* ≤ ε` за `T ≥ L·D²/(2·(ε − σ²/(2L)))` шагов, если `σ²/(2L) < ε`; иначе
(при `σ²/(2L) ≥ ε`) цель недостижима этой оценкой — пол `σ²/(2L)`. -/
theorem sgd_noise_floor {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (fstar L σ D ε : ℝ) (θstar : E) (x gt : ℕ → E) (T : ℕ)
    (hL : 0 < L) (hσ : 0 ≤ σ) (hD : 0 < D) (hε : 0 < ε)
    (hgap : σ ^ 2 / (2 * L) < ε)
    (h_convex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ ≤ f y)
    (h_attains : f θstar ≤ fstar)
    (hstep : ∀ t, x (t + 1) = x t - (1 / L) • gt t)
    (hunb : ∀ t, gt t = grad (x t))
    (hσb : ∀ t, ‖gt t‖ ^ 2 ≤ σ ^ 2) (hDb : ‖x 0 - θstar‖ ^ 2 ≤ D ^ 2)
    (hT : 0 < T)
    (hsteps : L * D ^ 2 / (2 * (ε - σ ^ 2 / (2 * L))) ≤ (T : ℝ)) :
    f ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, x t) - fstar ≤ ε := by
  have hγ : 0 < 1 / L := by positivity
  have h := sgd_rate_averaged_bounded f grad fstar (1 / L) σ D θstar x gt hγ hσ hD.le
    h_convex h_attains hstep hunb hσb hDb T hT
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsplit : D ^ 2 / (2 * (1 / L) * (T : ℝ)) + (1 / L) * σ ^ 2 / 2
      = L * D ^ 2 / (2 * (T : ℝ)) + σ ^ 2 / (2 * L) := by field_simp
  rw [hsplit] at h
  have hpos : 0 < ε - σ ^ 2 / (2 * L) := by linarith [hgap]
  have hden : 0 < 2 * (ε - σ ^ 2 / (2 * L)) := by positivity
  rw [div_le_iff₀ hden] at hsteps
  have hmain : L * D ^ 2 / (2 * (T : ℝ)) ≤ ε - σ ^ 2 / (2 * L) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (T : ℝ))]
    nlinarith [hsteps, sq_nonneg (L * D ^ 2 - 2), mul_pos hL (sq_pos_of_pos hD)]
  linarith [h, hmain]


/-- Поэлементная оценка минибатча для CE: `|V|·g_v` несмещена как оценка `ceGrad`
(среднее по равномерному `v ∈ V`): `(1/|V|) Σ_v |V|·g_v = ceGrad`. -/
theorem ce_minibatch_unbiased {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (t : V) (θ : EuclideanSpace ℝ (Fin d)) :
    (1 / (Fintype.card V : ℝ)) • ∑ v, (Fintype.card V : ℝ) •
        (WithLp.toLp 2 (fun j => (Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v
          - if v = t then 1 else 0) * X v j))
      = ceGrad X t θ := by
  classical
  have hN : (Fintype.card V : ℝ) ≠ 0 := by
    have := Fintype.card_pos (α := V)
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt this)
  rw [ceGrad]
  ext j
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_congr rfl (fun v _ => by rw [one_div, inv_mul_cancel₀ hN, one_smul])]
  simp [Finset.sum_apply]


end NoPL

/-! ## Часть 4b: скорость без PL, конкретизированная на линейной head -/

section IdentNoPL

variable {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] {d : ℕ}

/-- Выпуклость первого порядка CE ident-head, ЗАКРЫТА (не
посылка): касательный андерестиматор в `θ`, вычисленный в `θ'`.
`lse_tangent_lower` плюс точная линейная часть `- (X·) t`;
градиентное спаривание через `ceGrad_inner`.  Форма первого порядка
`ce_loglinear_convex` на носителе `EuclideanSpace`. -/
theorem ce_convex_ident (X : Matrix V (Fin d) ℝ) (t : V)
    (θ θ' : EuclideanSpace ℝ (Fin d)) :
    Hagi.ceOneHot t (X *ᵥ θ.ofLp)
      + ⟪ceGrad X t θ, θ' - θ⟫_ℝ
      ≤ Hagi.ceOneHot t (X *ᵥ θ'.ofLp) := by
  have hsplit : ∀ w : EuclideanSpace ℝ (Fin d),
      Hagi.ceOneHot t (X *ᵥ w.ofLp)
        = Hagi.lse (X *ᵥ w.ofLp) - (X *ᵥ w.ofLp) t := fun _ => rfl
  have hadd : X *ᵥ θ'.ofLp = X *ᵥ θ.ofLp + X *ᵥ (θ' - θ).ofLp := by
    have h1 : (θ' - θ).ofLp = θ'.ofLp - θ.ofLp := by
      simp [WithLp.ofLp_sub]
    rw [h1, Matrix.mulVec_sub]
    try ring
  have hlow := lse_tangent_lower (X *ᵥ θ.ofLp) (X *ᵥ (θ' - θ).ofLp)
  rw [← hadd] at hlow
  have hlin : (X *ᵥ θ'.ofLp) t
      = (X *ᵥ θ.ofLp) t + (X *ᵥ (θ' - θ).ofLp) t := by
    rw [hadd, Pi.add_apply]
  have hsoftpair : ∑ v, Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v
        * (X *ᵥ (θ' - θ).ofLp) v - (X *ᵥ (θ' - θ).ofLp) t
      = ∑ v, (Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v
          - if v = t then 1 else 0) * (X *ᵥ (θ' - θ).ofLp) v := by
    have hte : (X *ᵥ (θ' - θ).ofLp) t
        = ∑ v, (if v = t then 1 else 0) * (X *ᵥ (θ' - θ).ofLp) v := by
      simp
    rw [hte, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun v _ => by ring)
  have hinner := ceGrad_inner X t θ (θ' - θ)
  rw [hsplit θ', hsplit θ, hlin]
  linarith [hlow, hsoftpair, hinner]

set_option maxHeartbeats 400000 in
/-- **Сублинейная скорость без PL для вещественной лог-линейной head CE.**  Без посылки
PL: выпуклость поставляется `ce_convex_ident` (выведена), а
гладкость — `ce_smooth_ident` (`L = ceSmoothL X`), давая
`f (θ_T) − fstar ≤ 2·ceSmoothL X·R²/(T+1)` для каждого `T ≥ 1`.

Честный ledger посылок: пол loss (`h_floor`), достижение
(`h_attains` : `f θstar ≤ fstar`) и оценка R по всем итератам
(`h_dist`) остаются явными.  Ограниченность множеств уровня CE (которая
закрыла бы `R`/`h_dist` для подходящего подуровня) и
существование минимизатора — отдельные задачи формализации.  `X ≠ 0`
исключает вырожденный случай постоянного loss (`L = 0`). -/
theorem ce_rate_no_pl_ident (X : Matrix V (Fin d) ℝ) (t : V)
    (fstar R : ℝ) (hne : X ≠ 0) (hR : 0 ≤ R)
    (h_floor : ∀ θ : EuclideanSpace ℝ (Fin d),
      fstar ≤ Hagi.ceOneHot t (X *ᵥ θ.ofLp))
    (θstar θ₀ : EuclideanSpace ℝ (Fin d))
    (h_attains : Hagi.ceOneHot t (X *ᵥ θstar.ofLp) ≤ fstar)
    (h_dist : ∀ n : ℕ,
      ‖((plStep (ceGrad X t) (ceSmoothL X))^[n] θ₀) - θstar‖ ≤ R)
    (T : ℕ) (hT : 0 < T) :
    Hagi.ceOneHot t (X *ᵥ ((plStep (ceGrad X t) (ceSmoothL X))^[T]
      θ₀).ofLp) - fstar
      ≤ 2 * ceSmoothL X * R ^ 2 / (T + 1) := by
  have main := ce_rate_no_pl
    (E := EuclideanSpace ℝ (Fin d))
    (fun θ => Hagi.ceOneHot t (X *ᵥ θ.ofLp))
    (ceGrad X t) (ceSmoothL X) fstar R
    (ceSmoothL_pos X hne) hR
    (fun x y => ce_smooth_ident X t x y)
    (fun x y => ce_convex_ident X t x y) h_floor θstar θ₀ h_attains
    h_dist T hT
  exact main

/-- **Скорость средней итераты для реального CE (без PL)**: для кросс-энтропии с
признаками `X` и градиентом `ceGrad` с шагом `1/ceSmoothL` средняя итерата даёт
`CE(x̄_T) − f* ≤ ceSmoothL·‖θ₀ − θ*‖²/(2T)`; нужна только дистанция начальной точки. -/
theorem ce_rate_averaged_ident {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] {d : ℕ} (X : Matrix V (Fin d) ℝ)
    (t : V) (fstar : ℝ) (hne : X ≠ 0)
    (θstar θ₀ : EuclideanSpace ℝ (Fin d))
    (h_attains : Hagi.ceOneHot t (X *ᵥ θstar.ofLp) ≤ fstar)
    (T : ℕ) (hT : 0 < T) :
    Hagi.ceOneHot t (X *ᵥ ((1 / (T : ℝ)) • ∑ n ∈ Finset.range T,
      (plStep (ceGrad X t) (ceSmoothL X))^[n + 1] θ₀).ofLp) - fstar
      ≤ ceSmoothL X * ‖θ₀ - θstar‖ ^ 2 / (2 * (T : ℝ)) := by
  exact ce_rate_averaged
    (E := EuclideanSpace ℝ (Fin d))
    (fun θ => Hagi.ceOneHot t (X *ᵥ θ.ofLp))
    (ceGrad X t) (ceSmoothL X) fstar θstar θ₀
    (ceSmoothL_pos X hne)
    (fun x y => ce_smooth_ident X t x y)
    (fun x y => ce_convex_ident X t x y) h_attains T hT

end IdentNoPL

/-! ## Часть 5: PL закрыта через регуляризацию

Посылка PL `ce_global_convergence_ident` (Часть 3) НЕ
выводима для нерегуляризованного CE: даже при реализуемых данных
loss не является сильно выпуклым, и PL в форме нормы градиента в общем
случае не выполняется.  Честный обозримый маршрут — `ℓ2`-РЕГУЛЯРИЗАЦИЯ:
регуляризованная цель `ceReg = ceOneHot t (Xθ) + (λ/2)‖θ‖²`
λ-сильно выпукла (выпуклая касательная CE из `ce_convex_ident` плюс
тождество квадрата), а сильная выпуклость первого порядка ПЛЮС
достижение `fstar` даёт неравенство PL с `μ = λ` дополнением
квадрата — это `strong_convex_pl`.  Для самого вывода PL гладкость
не нужна; лемма спуска для
`ceReg` с `L = ceSmoothL X + λ` (`ceReg_smooth_ident`) — это
оценка CE плюс точный квадратичный сдвиг.  Следствие
`ce_global_convergence_reg` конкретизирует машину скорости для
РЕАЛЬНОЙ регуляризованной модели: геометрический фактор
`1 − λ/(ceSmoothL X + λ)` только с явными `λ > 0`, полом `fstar` и
достижением (`h_att`, паттерн) — PL и гладкость
полностью закрыты. -/

section StrongConvexPL

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Тождество аддитивности квадрата нормы: `‖x+y‖² = ‖x‖² + 2⟪x,y⟫ + ‖y‖²`
на вещественном евклидовом пространстве. -/
private theorem norm_add_sq' (x y : E) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := by
  have h1 : ‖x + y‖ ^ 2 = ⟪x + y, x + y⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
  rw [h1, inner_add_left, inner_add_right, inner_add_right,
    real_inner_comm y x, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  ring

/-- **Сильная выпуклость влечёт PL** (форма нормы градиента, `μ = λ`):
из неравенства сильной выпуклости первого порядка и ДОСТИЖЕНИЯ
`fstar` в `θstar` следует неравенство PL `2λ(f x − fstar) ≤ ‖grad x‖²`
дополнением квадрата в направлении `θstar − x`.
Гладкость не используется.  Достижение ОБЯЗАТЕЛЬНО: если `fstar` — лишь
пол, утверждение ложно (`fstar` может лежать далеко ниже `f`). -/
theorem strong_convex_pl (f : E → ℝ) (grad : E → E) (lam fstar : ℝ)
    (hlam : 0 < lam)
    (h_sconvex : ∀ x y : E, f x + ⟪grad x, y - x⟫_ℝ
      + lam / 2 * ‖y - x‖ ^ 2 ≤ f y)
    (θstar : E) (h_att : f θstar ≤ fstar) (x : E) :
    2 * lam * (f x - fstar) ≤ ‖grad x‖ ^ 2 := by
  have hstep := h_sconvex x θstar
  -- дополнение квадрата: -‖g‖² ≤ 2λ(⟪g, d⟫ + λ/2‖d‖²)
  have hsc : -(‖grad x‖ ^ 2)
      ≤ 2 * lam * (⟪grad x, θstar - x⟫_ℝ + lam / 2 * ‖θstar - x‖ ^ 2) := by
    have hexp := norm_add_sq' (θstar - x) ((1 / lam) • grad x)
    rw [inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), mul_pow] at hexp
    have hnn : (0:ℝ) ≤ ‖(θstar - x) + (1 / lam) • grad x‖ ^ 2 :=
      sq_nonneg _
    have heq : lam * lam * (‖(θstar - x) + (1 / lam) • grad x‖ ^ 2)
        = ‖grad x‖ ^ 2 + 2 * lam * ⟪θstar - x, grad x⟫_ℝ
          + lam * lam * ‖θstar - x‖ ^ 2 := by
      rw [hexp]
      field_simp
      ring
    rw [real_inner_comm (θstar - x) (grad x)]
    nlinarith [hnn, heq]
  nlinarith [hstep, hsc, h_att, hlam]

end StrongConvexPL

section IdentReg

variable {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] {d : ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Точный квадратичный сдвиг: `λ/2‖x‖² + λ⟪x,δ⟫ + λ/2‖δ‖² = λ/2‖x+δ‖²`
(тождество; используется И для нижней оценки сильной выпуклости, И
для верхней оценки гладкости регуляризатора). -/
private theorem quad_shift (lam : ℝ) (x δ : E) :
    lam / 2 * ‖x‖ ^ 2 + lam * ⟪x, δ⟫_ℝ + lam / 2 * ‖δ‖ ^ 2
      = lam / 2 * ‖x + δ‖ ^ 2 := by
  have h := norm_add_sq' x δ
  rw [h]
  ring

/-- ℓ2-регуляризованная лог-линейная цель CE:
`ceOneHot t (X *ᵥ θ) + (λ/2)‖θ‖²` (weight decay). -/
noncomputable def ceReg {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (t : V) (lam : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Hagi.ceOneHot t (X *ᵥ θ.ofLp) + lam / 2 * ‖θ‖ ^ 2

/-- Градиент регуляризованной цели:
`ceGrad X t θ + λ • θ`. -/
noncomputable def ceGradReg {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (t : V) (lam : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ceGrad X t θ + lam • θ

/-- Сильная выпуклость первого порядка регуляризованной цели:
`ceReg` λ-сильно выпукла в смысле первого порядка (выпуклая
касательная CE `ce_convex_ident` плюс точный квадратичный сдвиг). -/
theorem ceReg_strong_convex_ident (X : Matrix V (Fin d) ℝ) (t : V)
    (lam : ℝ) (θ θ' : EuclideanSpace ℝ (Fin d)) :
    ceReg X t lam θ + ⟪ceGradReg X t lam θ, θ' - θ⟫_ℝ
      + lam / 2 * ‖θ' - θ‖ ^ 2
      ≤ ceReg X t lam θ' := by
  have hcvx := ce_convex_ident X t θ θ'
  have hq : lam / 2 * ‖θ‖ ^ 2 + lam * ⟪θ, θ' - θ⟫_ℝ
      + lam / 2 * ‖θ' - θ‖ ^ 2 = lam / 2 * ‖θ'‖ ^ 2 := by
    have h := quad_shift lam θ (θ' - θ)
    rwa [show θ + (θ' - θ) = θ' by abel] at h
  have hin : ⟪ceGradReg X t lam θ, θ' - θ⟫_ℝ
      = ⟪ceGrad X t θ, θ' - θ⟫_ℝ + lam * ⟪θ, θ' - θ⟫_ℝ := by
    rw [ceGradReg, inner_add_left, real_inner_smul_left]
  simp only [ceReg, hin]
  linarith [hcvx, hq]

/-- **Лемма спуска для регуляризованной цели** с константой
`ceSmoothL X + λ`: оценка CE плюс точный
квадратичный сдвиг. -/
theorem ceReg_smooth_ident (X : Matrix V (Fin d) ℝ) (t : V)
    (lam : ℝ) (θ θ' : EuclideanSpace ℝ (Fin d)) :
    ceReg X t lam θ' ≤ ceReg X t lam θ + ⟪ceGradReg X t lam θ, θ' - θ⟫_ℝ
      + (ceSmoothL X + lam) / 2 * ‖θ' - θ‖ ^ 2 := by
  have hsm := ce_smooth_ident X t θ θ'
  have hq : lam / 2 * ‖θ'‖ ^ 2
      = lam / 2 * ‖θ‖ ^ 2 + lam * ⟪θ, θ' - θ⟫_ℝ
      + lam / 2 * ‖θ' - θ‖ ^ 2 := by
    have h := quad_shift lam θ (θ' - θ)
    rwa [show θ + (θ' - θ) = θ' by abel, eq_comm] at h
  have hin : ⟪ceGradReg X t lam θ, θ' - θ⟫_ℝ
      = ⟪ceGrad X t θ, θ' - θ⟫_ℝ + lam * ⟪θ, θ' - θ⟫_ℝ := by
    rw [ceGradReg, inner_add_left, real_inner_smul_left]
  have hcoef : (ceSmoothL X + lam) / 2 * ‖θ' - θ‖ ^ 2
      = ceSmoothL X / 2 * ‖θ' - θ‖ ^ 2 + lam / 2 * ‖θ' - θ‖ ^ 2 := by
    ring
  simp only [ceReg, hin, hcoef]
  linarith [hsm, hq]

/-- **Глобальная геометрическая сходимость РЕАЛЬНОЙ ℓ2-регуляризованной
лог-линейной head CE — PL полностью закрыта.**  Конкретизирует
машину скорости `ce_global_convergence` с `f = ceReg`, градиентом
`ceGradReg`, `L = ceSmoothL X + λ` и `μ = λ`: посылки гладкости и
PL ВЫВЕДЕНЫ (`ceReg_smooth_ident`, `ceReg_strong_convex_ident`
+ `strong_convex_pl`), а не предположены.

Честный ledger посылок: `hlam : 0 < λ` (сила регуляризации;
константа PL равна в точности `λ`, вклад одного регуляризатора),
пол loss `h_floor` и ДОСТИЖЕНИЕ `h_att : ceReg θstar
≤ fstar` (with `h_floor` it pins `fstar = ceReg θstar`) остаются
явными; минимизатор поставляется `ceReg_attains` ниже.  В отличие от
Части 3, `X = 0`
допустимо (`L = λ > 0`). -/
theorem ce_global_convergence_reg (X : Matrix V (Fin d) ℝ) (t : V)
    (lam fstar : ℝ) (hlam : 0 < lam)
    (h_floor : ∀ θ : EuclideanSpace ℝ (Fin d), fstar ≤ ceReg X t lam θ)
    (θstar θ₀ : EuclideanSpace ℝ (Fin d))
    (h_att : ceReg X t lam θstar ≤ fstar) (T : ℕ) :
    ceReg X t lam
        ((plStep (ceGradReg X t lam) (ceSmoothL X + lam))^[T] θ₀) - fstar
      ≤ (1 - lam / (ceSmoothL X + lam)) ^ T
        * (ceReg X t lam θ₀ - fstar) := by
  have hLnn : (0:ℝ) ≤ ceSmoothL X := Finset.sum_nonneg (fun v _ =>
    Finset.sum_nonneg (fun j _ => mul_self_nonneg _))
  have hLpos : (0:ℝ) < ceSmoothL X + lam := by nlinarith
  exact ce_global_convergence (ceReg X t lam) (ceGradReg X t lam)
    (ceSmoothL X + lam) lam fstar hLpos (by nlinarith)
    (fun x y => ceReg_smooth_ident X t lam x y)
    (fun x => strong_convex_pl (ceReg X t lam) (ceGradReg X t lam)
      lam fstar hlam (fun a b => ceReg_strong_convex_ident X t lam a b)
      θstar h_att x)
    h_floor θ₀ T

/-! ### Достижение: последняя аналитическая посылка закрыта

ℓ2-регуляризованная цель КОЭРЦИТИВНА (`ceReg_coerce`: CE ≥ 0, значит
`ceReg ≥ (λ/2)‖θ‖²`) и непрерывна (`ceReg_continuous`), следовательно на
конечномерном пространстве параметров достигает минимума
(`ceReg_attains`).  Это закрывает посылку достижения
`ce_global_convergence_reg` и даёт полностью замкнутый эндшпиль
`ce_global_convergence_reg_closed`, чья единственная аналитическая посылка —
`0 < λ`.

Закреплено (честный негатив): нерегуляризованная head
(`ce_rate_no_pl`) сохраняет `h_attains` как посылку по математической
необходимости — голый CE не коэрцитивен (напр. `X = 0` даёт постоянную
цель); маршрут через маржу/реализуемость остаётся открытым. -/

/-- Непрерывность log-sum-exp: `lse z = log (∑ v, exp (z v))`, сумма
строго положительна, поскольку `V` непусто и каждая `exp`
положительна. -/
private theorem continuous_lse : Continuous (Hagi.Core.lse : (V → ℝ) → ℝ) := by
  have hsum : Continuous (fun z : V → ℝ => ∑ v, Real.exp (z v)) := by
    apply continuous_finsetSum
    intro v _
    exact Real.continuous_exp.comp (continuous_apply v)
  refine hsum.log fun z => ne_of_gt ?_
  exact Finset.sum_pos (fun v _ => Real.exp_pos (z v)) Finset.univ_nonempty

/-- One-hot перекрёстная энтропия непрерывна по логитам: `lse` минус
координатный функционал. -/
private theorem continuous_ceOneHot (t : V) :
    Continuous (Hagi.ceOneHot t : (V → ℝ) → ℝ) :=
  continuous_lse.sub (continuous_apply t)

/-- Линейное отображение признаков `θ ↦ X *ᵥ θ.ofLp` непрерывно: каждая
выходная координата — конечная сумма масштабированных координат параметров
(`PiLp.continuous_apply`). -/
private theorem continuous_mulVec_ofLp (X : Matrix V (Fin d) ℝ) :
    Continuous (fun w : EuclideanSpace ℝ (Fin d) => X *ᵥ w.ofLp) := by
  have hsum : ∀ v : V,
      Continuous (fun w : EuclideanSpace ℝ (Fin d) => ∑ j, X v j * w.ofLp j) := by
    intro v
    apply continuous_finsetSum
    intro j _
    exact continuous_const.mul (PiLp.continuous_apply (p := 2) (β := fun _ : Fin d => ℝ) j)
  refine continuous_pi fun v => (hsum v).congr fun w => ?_
  simp only [Matrix.mulVec, dotProduct]

/-- ℓ2-регуляризованная цель непрерывна (CE через линейное
отображение признаков плюс непрерывный квадратичный штраф). -/
theorem ceReg_continuous (X : Matrix V (Fin d) ℝ) (t : V) (lam : ℝ) :
    Continuous (fun w : EuclideanSpace ℝ (Fin d) => ceReg X t lam w) := by
  have hquad : Continuous
      (fun w : EuclideanSpace ℝ (Fin d) => lam / 2 * ‖w‖ ^ 2) := by
    fun_prop
  unfold ceReg
  exact ((continuous_ceOneHot t).comp (continuous_mulVec_ofLp X)).add hquad

/-- **Оценка коэрцитивности** регуляризованной цели: поскольку one-hot
CE неотрицательна (`Hagi.Model.CEHeldout.ceOneHot_nonneg`), один
регуляризатор даёт `ceReg ≥ (λ/2)‖θ‖²`; при `λ > 0` цель
расходится вдоль `‖θ‖ → ∞`. -/
theorem ceReg_coerce (X : Matrix V (Fin d) ℝ) (t : V) (lam : ℝ)
    (hlam : 0 ≤ lam) (θ : EuclideanSpace ℝ (Fin d)) :
    lam / 2 * ‖θ‖ ^ 2 ≤ ceReg X t lam θ := by
  have hnn := Hagi.Model.CEHeldout.ceOneHot_nonneg t (X *ᵥ θ.ofLp)
  unfold ceReg
  linarith

/-- **Достижение**: при `λ > 0` регуляризованная цель достигает
глобального минимума.  Маршрут: множество подуровня `{θ | ceReg θ ≤ ceReg 0}`
замкнуто (непрерывность) и ограничено (коэрцитивность: `‖θ‖ ≤ √(2·ceReg 0/λ)`),
следовательно компактно в конечномерном `EuclideanSpace`; теорема о
экстремальном значении `IsCompact.exists_isMinOn` даёт минимизатор, а любая
точка вне подуровня имеет значение строго выше `ceReg 0 ≥ ceReg
θstar`. -/
theorem ceReg_attains (X : Matrix V (Fin d) ℝ) (t : V) (lam : ℝ)
    (hlam : 0 < lam) :
    ∃ θstar : EuclideanSpace ℝ (Fin d), ∀ θ,
      ceReg X t lam θstar ≤ ceReg X t lam θ := by
  set f : EuclideanSpace ℝ (Fin d) → ℝ := ceReg X t lam
  have hcont : Continuous f := ceReg_continuous X t lam
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ {θ | f θ ≤ f 0} :=
    Set.mem_ofPred.2 le_rfl
  have hclosed : IsClosed {θ : EuclideanSpace ℝ (Fin d) | f θ ≤ f 0} :=
    isClosed_le hcont continuous_const
  have hbdd : Bornology.IsBounded {θ : EuclideanSpace ℝ (Fin d) | f θ ≤ f 0} := by
    have hsub : {θ : EuclideanSpace ℝ (Fin d) | f θ ≤ f 0} ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt (2 * f 0 / lam) + 1) := by
      intro θ hθ
      have hle : lam / 2 * ‖θ‖ ^ 2 ≤ f 0 :=
        (ceReg_coerce X t lam hlam.le θ).trans hθ
      have hf0 : (0:ℝ) ≤ f 0 := by
        have h := ceReg_coerce X t lam hlam.le 0
        simpa using h
      have hnorm : ‖θ‖ ≤ Real.sqrt (2 * f 0 / lam) := by
        refine (Real.le_sqrt (norm_nonneg θ)
          (div_nonneg (by nlinarith [hf0]) hlam.le)).2 ?_
        rw [le_div_iff₀ hlam]
        nlinarith [hle, sq_nonneg ‖θ‖]
      have hpos : (0:ℝ) < Real.sqrt (2 * f 0 / lam) + 1 := by positivity
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    exact Metric.isBounded_ball.subset hsub
  have hcomp : IsCompact {θ : EuclideanSpace ℝ (Fin d) | f θ ≤ f 0} :=
    Metric.isCompact_iff_isClosed_bounded.2 ⟨hclosed, hbdd⟩
  obtain ⟨θstar, hmem, hmin⟩ :=
    hcomp.exists_isMinOn ⟨0, h0⟩ hcont.continuousOn
  refine ⟨θstar, fun θ => ?_⟩
  by_cases hθ : θ ∈ {θ : EuclideanSpace ℝ (Fin d) | f θ ≤ f 0}
  · exact hmin hθ
  · have hlt : f 0 < f θ := by
      by_contra hc
      exact hθ (not_lt.1 hc)
    exact (hmin h0).trans hlt.le

/-- **ЭНДШПИЛЬ — геометрическая сходимость вещественной ℓ2-регуляризованной
лог-линейной head CE с закрытой каждой аналитической посылкой.**
Конкретизирует `ce_global_convergence_reg` с `fstar := ceReg θstar`,
где `θstar` поставляется `ceReg_attains` (достижение даёт И пол
`h_floor`, И достижение `h_att`).

Честный ledger посылок: единственная аналитическая посылка — `hlam : 0 < lam`
(сила регуляризации).  Ни `h_floor`, ни `h_att`, ни явного
связывающего `θstar` (он экзистенциален внутри).  Данные `X`, цель `t`,
старт `θ₀` и горизонт `T` явные.  `X = 0` допустимо (цель
вырождается в `(λ/2)‖θ‖²` с минимизатором `0` и `L = λ`).
Скорость без регуляризации сохраняет посылку `h_attains` по
математической необходимости (голый CE не коэрцитивен). -/
theorem ce_global_convergence_reg_closed (X : Matrix V (Fin d) ℝ) (t : V)
    (lam : ℝ) (hlam : 0 < lam)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ∃ θstar : EuclideanSpace ℝ (Fin d),
      ceReg X t lam
          ((plStep (ceGradReg X t lam) (ceSmoothL X + lam))^[T] θ₀)
        - ceReg X t lam θstar
      ≤ (1 - lam / (ceSmoothL X + lam)) ^ T
        * (ceReg X t lam θ₀ - ceReg X t lam θstar) := by
  obtain ⟨θstar, hmin⟩ := ceReg_attains X t lam hlam
  exact ⟨θstar, ce_global_convergence_reg X t lam (ceReg X t lam θstar) hlam
    (fun _ => hmin _) θstar θ₀ (le_refl _) T⟩

/-- **Скорость средней итераты для регуляризованного CE**: `ceReg(x̄_T) − f* ≤
(ceSmoothL + λ)·‖θ₀ − θ*‖²/(2T)` при `λ ≥ 0`; только начальная дистанция. -/
theorem ceReg_rate_averaged_ident {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    {d : ℕ} (X : Matrix V (Fin d) ℝ) (t : V) (lam fstar : ℝ)
    (hlam : 0 ≤ lam) (hne : X ≠ 0)
    (θstar θ₀ : EuclideanSpace ℝ (Fin d))
    (h_att : ceReg X t lam θstar ≤ fstar) (T : ℕ) (hT : 0 < T) :
    ceReg X t lam ((1 / (T : ℝ)) • ∑ n ∈ Finset.range T,
      (plStep (ceGradReg X t lam) (ceSmoothL X + lam))^[n + 1] θ₀) - fstar
      ≤ (ceSmoothL X + lam) * ‖θ₀ - θstar‖ ^ 2 / (2 * (T : ℝ)) := by
  have hL : 0 < ceSmoothL X + lam := by have := ceSmoothL_pos X hne; linarith
  have hconv : ∀ x y : EuclideanSpace ℝ (Fin d),
      ceReg X t lam x + ⟪ceGradReg X t lam x, y - x⟫_ℝ ≤ ceReg X t lam y := by
    intro x y
    have h := ceReg_strong_convex_ident X t lam x y
    have hn : 0 ≤ lam / 2 * ‖y - x‖ ^ 2 := mul_nonneg (div_nonneg hlam (by norm_num)) (sq_nonneg _)
    linarith [h, hn]
  exact ce_rate_averaged
    (E := EuclideanSpace ℝ (Fin d))
    (fun θ => ceReg X t lam θ)
    (ceGradReg X t lam) (ceSmoothL X + lam) fstar θstar θ₀ hL
    (fun x y => ceReg_smooth_ident X t lam x y) hconv h_att T hT

/-- Несмещённость построчной оценки для `ceGradReg` при равномерном однострочном
минибатче: `(1/|V|)·Σ_v (|V|·g_v + λ•θ) = ceGradReg X t λ θ`. -/
theorem ceReg_minibatch_unbiased {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (t : V) (lam : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    (1 / (Fintype.card V : ℝ)) • ∑ v, ((Fintype.card V : ℝ) •
        (WithLp.toLp 2 (fun j => (Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v
          - if v = t then 1 else 0) * X v j)) + lam • θ)
      = ceGradReg X t lam θ := by
  classical
  have hN : (Fintype.card V : ℝ) ≠ 0 := by
    have := Fintype.card_pos (α := V)
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt this)
  rw [ceGradReg, ← ce_minibatch_unbiased X t θ, Finset.smul_sum]
  simp only [smul_add, Finset.sum_add_distrib]
  have hreg : (1 / (Fintype.card V : ℝ)) • ∑ v : V, lam • θ = lam • θ := by
    rw [Finset.sum_const, Finset.card_univ (α := V), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      one_div, inv_mul_cancel₀ hN, one_smul]
  rw [show ∑ x : V, (1 / (Fintype.card V : ℝ)) • lam • θ = (1 / (Fintype.card V : ℝ)) • ∑ x : V, lam • θ from (Finset.smul_sum).symm, hreg, Finset.smul_sum]


/-- Количественная оценка шума CE-строчного градиента: `‖g_v(θ)‖² ≤ ‖X_v‖²`
(коэффициент `softmax_v − onehot_v` по модулю ≤ 1). -/
theorem ce_row_grad_norm_sq_le {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (t : V) (θ : EuclideanSpace ℝ (Fin d)) (v : V)
    (R : ℝ) (hR : ‖(WithLp.toLp 2 (X v) : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤ R ^ 2) :
    ‖(WithLp.toLp 2 (fun j => (Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v
      - if v = t then 1 else 0) * X v j) : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤ R ^ 2 := by
  classical
  set c : ℝ := (Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v - if v = t then 1 else 0) with hc
  have hn : Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v ≥ 0 := Hagi.Prelude.softDef_nonneg _ v
  have h1 : Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v ≤ 1 := Hagi.Model.GatedCEUniformCurvature.softDef_le_one _ v
  have habs : |c| ≤ 1 := by
    rw [hc]
    split <;> rw [abs_le] <;> constructor <;> linarith
  have hsmul : (WithLp.toLp 2 (fun j => c * X v j) : EuclideanSpace ℝ (Fin d))
      = c • (WithLp.toLp 2 (X v) : EuclideanSpace ℝ (Fin d)) := by
    ext j
    simp
  have heq : (WithLp.toLp 2 (fun j => (Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v
      - if v = t then 1 else 0) * X v j) : EuclideanSpace ℝ (Fin d))
      = WithLp.toLp 2 (fun j => c * X v j) := rfl
  rw [heq, hsmul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hx : 0 ≤ ‖(WithLp.toLp 2 (X v) : EuclideanSpace ℝ (Fin d))‖ ^ 2 := sq_nonneg _
  have hc2 : c ^ 2 ≤ 1 := by
    obtain ⟨h1, h2⟩ := abs_le.mp habs
    nlinarith
  have := mul_le_mul_of_nonneg_right hc2 hx
  nlinarith [hR]


/-- Усреднение минибатча не увеличивает шум: если каждая строка `B` имеет норму ≤ R,
то среднее строчных градиентов по `B` имеет квадрат нормы ≤ R². -/
theorem ce_batch_avg_norm_sq_le {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] {d : ℕ}
    (X : Matrix V (Fin d) ℝ) (t : V) (θ : EuclideanSpace ℝ (Fin d)) (B : Finset V)
    (R : ℝ) (hR0 : 0 ≤ R) (hB : B.Nonempty)
    (hrow : ∀ v ∈ B, ‖(WithLp.toLp 2 (X v) : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤ R ^ 2) :
    ‖(1 / (B.card : ℝ)) • ∑ v ∈ B, (WithLp.toLp 2 (fun j => (Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v
      - if v = t then 1 else 0) * X v j) : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤ R ^ 2 := by
  classical
  have hcard : (0 : ℝ) < B.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hB)
  have hgv : ∀ v ∈ B, ‖(WithLp.toLp 2 (fun j => (Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v
      - if v = t then 1 else 0) * X v j) : EuclideanSpace ℝ (Fin d))‖ ≤ R := by
    intro v hv
    have := ce_row_grad_norm_sq_le X t θ v R (hrow v hv)
    nlinarith [sq_nonneg (‖(WithLp.toLp 2 (fun j => (Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v
      - if v = t then 1 else 0) * X v j) : EuclideanSpace ℝ (Fin d))‖ - R), hR0]
  set g : V → EuclideanSpace ℝ (Fin d) := fun v => (WithLp.toLp 2 (fun j => (Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v - if v = t then 1 else 0) * X v j) : EuclideanSpace ℝ (Fin d)) with hg
  have hsum : ‖∑ v ∈ B, g v‖ ≤ ∑ v ∈ B, R :=
    le_trans (norm_sum_le B (fun v => g v)) (Finset.sum_le_sum (fun v hv => hgv v hv))
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  rw [norm_smul, one_div, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hcard.le), sq]
  have hinv : (B.card : ℝ)⁻¹ * (B.card : ℝ) = 1 := inv_mul_cancel₀ (ne_of_gt hcard)
  have hkey : ‖∑ v ∈ B, g v‖ * (B.card : ℝ)⁻¹ ≤ R := by
    have := mul_le_mul_of_nonneg_right hsum (inv_nonneg.mpr hcard.le)
    rw [show (B.card : ℝ) * R * (B.card : ℝ)⁻¹ = (B.card : ℝ) * (B.card : ℝ)⁻¹ * R from by ring,
      mul_inv_cancel₀ (ne_of_gt hcard), one_mul] at this
    exact this
  have hxn : 0 ≤ ‖∑ v ∈ B, g v‖ * (B.card : ℝ)⁻¹ := mul_nonneg (norm_nonneg _) (inv_nonneg.mpr hcard.le)
  nlinarith [sq_nonneg (‖∑ v ∈ B, g v‖ * (B.card : ℝ)⁻¹ - R), sq_nonneg (‖∑ v ∈ B, g v‖ * (B.card : ℝ)⁻¹ + R)]


/-- Явная граница второй момента регуляризованной построчной оценки:
`‖|V|•g_v + λ•θ‖² ≤ 2(|V|²R² + λ²‖θ‖²)` — константа `σ²` для SGD-каркаса. -/
theorem ceReg_row_estimate_norm_sq_le {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    {d : ℕ} (X : Matrix V (Fin d) ℝ) (t : V) (lam : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (v : V)
    (R : ℝ)
    (hrow : ‖(WithLp.toLp 2 (X v) : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤ R ^ 2) :
    ‖((Fintype.card V : ℝ) • (WithLp.toLp 2 (fun j => (Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v
      - if v = t then 1 else 0) * X v j) : EuclideanSpace ℝ (Fin d)) + lam • θ)‖ ^ 2
      ≤ 2 * ((Fintype.card V : ℝ) ^ 2 * R ^ 2 + lam ^ 2 * ‖θ‖ ^ 2) := by
  classical
  set a : EuclideanSpace ℝ (Fin d) := (Fintype.card V : ℝ) • (WithLp.toLp 2 (fun j =>
    (Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v - if v = t then 1 else 0) * X v j)) with ha
  have hpara : ‖a + lam • θ‖ ^ 2 + ‖a - lam • θ‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖lam • θ‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real]
    ring
  have ha2 : ‖a‖ ^ 2 ≤ (Fintype.card V : ℝ) ^ 2 * R ^ 2 := by
    have hrow' := ce_row_grad_norm_sq_le X t θ v R hrow
    rw [ha, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have := mul_le_mul_of_nonneg_right hrow' (sq_nonneg (Fintype.card V : ℝ))
    nlinarith [sq_nonneg ((Fintype.card V : ℝ) ^ 2 * ‖(WithLp.toLp 2 (fun j =>
      (Hagi.Prelude.softDef (X *ᵥ θ.ofLp) v - if v = t then 1 else 0) * X v j)
      : EuclideanSpace ℝ (Fin d))‖)]
  have hb2 : ‖lam • θ‖ ^ 2 = lam ^ 2 * ‖θ‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hnn : 0 ≤ ‖a - lam • θ‖ ^ 2 := sq_nonneg _
  nlinarith [hpara, ha2, hb2, hnn]


end IdentReg

end Hagi.Model.CEGlobalConvergence

