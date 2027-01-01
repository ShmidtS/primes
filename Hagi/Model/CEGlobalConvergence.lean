/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib
import Hagi.Core.Concat
import Hagi.Model.SoftmaxHead
import Hagi.Model.SoftmaxPerturb
import Hagi.Model.GatedCEDescent
import Hagi.Optimization.PLRate
import Hagi.Optimization.PLRateIdent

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

open Hagi.Optimization.PLRate

namespace Hagi.Model.CEGlobalConvergence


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

