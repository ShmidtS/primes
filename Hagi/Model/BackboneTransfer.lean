/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Hagi.Model.Residual

set_option linter.style.header false

/-!
# Перенос сертифицированного спуска через резидуальные блоки

Сертифицированный спуск head переносится через резидуальные блоки с
явной оценкой утечки — паттерн каскадной утечки из
`Hagi.Architecture.CascadeLeak`, применённый к пути обновления,
а не к пути адаптера.

Носитель — абстрактный резидуальный поток из `Hagi.Model.Residual`
(`resStep f x = x + f x`, источник №22). Нигде не предполагается
дифференцируемость: отклик резидуальной ветки `f (x + dx) − f x`
оценивается формой посылки `LipschitzWith`, а сертифицированное падение
head входит как посылка (`hdrop`) указанной формы
(`ceOneHot_next_le_param` её конкретизирует).

Один блок (`resStep_lipschitz`, `residual_transfer_le`,
`residual_transfer_descent`, `residual_transfer_descent_strict`):
если `f` `μ`-Липшицева, а loss `Lc`-Липшицева, то спуск головы
`δ`, реализованный шагом параметров `dx` через тождественный путь,
переживает блок:

`loss (resStep f (x + dx)) ≤ loss (resStep f x) − δ + Lc·μ·‖dx‖`,

со строгим убыванием, когда `Lc·μ·‖dx‖ < δ`. Член утечки —
в точности отклик резидуальной ветки (`μ = 0` ⇒ утечка нулевая).

Стек (`resStack`, `stackGain`, `stackGain_ge_one`,
`resStack_bounds`, `resStack_lipschitz`, `resStack_leak_le`,
`resStack_transfer_descent`, `resStack_transfer_descent_strict`):
стек — это список блоков `(f, μ)` с `μ`-Липшицевым `f`; для
`B` блоков утечка сквозного прохода по тождественному пути компонуется
МУЛЬТИПЛИКАТИВНО по паттерну `cascadeGain` (`Hagi.Core.ErrorProp`):

`‖G (x + dx) − G x − dx‖ ≤ (∏ (1 + μᵢ) − 1)·‖dx‖`,

поэтому спуск головы `δ` на выходе стека переносится как
`loss (G (x + dx)) ≤ loss (G x) − δ + Lc·(∏ (1 + μᵢ) − 1)·‖dx‖`.
Это шаг индукции для наслоения блоков: каждый блок
умножает коэффициент утечки на `(1 + μᵢ)`.

Объём: полный прямой и обратный проход FastArch3 здесь НЕ утверждается;
перенос внимания (`Hagi.Model.AttentionTransfer`), RMSNorm
(`Hagi.Model.RMSNormTransfer`) и RoPE (`Hagi.Model.RoPETransfer`)
— отдельные модули.
-/

namespace Hagi.Model.BackboneTransfer

open Hagi.Model.Residual

variable {X : Type*} [NormedAddCommGroup X]

/-!
## Один резидуальный блок
-/

/-- Резидуальный шаг `x ↦ x + f x` является `(1 + μ)`-Липшицевым, когда
`f` `μ`-Липшицева: тождественный путь даёт `1`, резидуальная ветка —
`μ` (константы Липшица складываются). -/
theorem resStep_lipschitz {f : X → X} {μ : NNReal} (hf : LipschitzWith μ f) :
    LipschitzWith (1 + μ) (resStep f) :=
  LipschitzWith.add (LipschitzWith.id : LipschitzWith 1 (fun x : X => x)) hf

/-- Перенос от head через ОДИН резидуальный блок, форма утечки: loss на
реализованном выходе `resStep f (x + dx)` (шаг пропущен через
тождественный путь плюс отклик резидуальной ветки) превосходит loss
на предполагаемом выходе головы `resStep f x + dx` не более чем на утечку
`Lc·μ·‖dx‖` — паттерн каскадной утечки входящего вектора, применённый
к пути обновления. `μ = 0` возвращает тождественный стек (нулевая утечка). -/
theorem residual_transfer_le {f : X → X} {loss : X → ℝ}
    {μ Lc : NNReal} (hf : LipschitzWith μ f) (hloss : LipschitzWith Lc loss)
    (x dx : X) :
    loss (resStep f (x + dx))
      ≤ loss (resStep f x + dx) + Lc * μ * ‖dx‖ := by
  have hab : resStep f (x + dx) - (resStep f x + dx)
      = f (x + dx) - f x := by
    unfold resStep
    abel
  have h1 := hloss.norm_sub_le (resStep f (x + dx)) (resStep f x + dx)
  rw [hab] at h1
  have h2 := hf.norm_sub_le (x + dx) x
  rw [show (x + dx) - x = dx from by abel] at h2
  have h3 : loss (resStep f (x + dx)) - loss (resStep f x + dx)
      ≤ ‖loss (resStep f (x + dx)) - loss (resStep f x + dx)‖ :=
    le_abs_self _
  have key : ‖loss (resStep f (x + dx)) - loss (resStep f x + dx)‖
      ≤ (Lc * μ : NNReal) * ‖dx‖ := by
    have hcoe : ((Lc * μ : NNReal) : ℝ) = Lc * μ := NNReal.coe_mul Lc μ
    rw [hcoe]
    calc ‖loss (resStep f (x + dx)) - loss (resStep f x + dx)‖
        ≤ Lc * ‖f (x + dx) - f x‖ := h1
      _ ≤ Lc * (μ * ‖dx‖) :=
          mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg Lc)
      _ = Lc * μ * ‖dx‖ := by ring
  rw [NNReal.coe_mul] at key
  linarith

/-- Сертифицированный спуск головы переносится через ОДИН резидуальный блок:
падение `δ`, сертифицированное на выходе блока для предполагаемого шага
(форма посылки), переживает блок с точностью до резерва утечки `Lc·μ·‖dx‖`. -/
theorem residual_transfer_descent {f : X → X} {loss : X → ℝ}
    {μ Lc : NNReal} {δ : ℝ} (hf : LipschitzWith μ f)
    (hloss : LipschitzWith Lc loss) (x dx : X)
    (hdrop : loss (resStep f x + dx) ≤ loss (resStep f x) - δ) :
    loss (resStep f (x + dx))
      ≤ loss (resStep f x) - δ + Lc * μ * ‖dx‖ := by
  have h := residual_transfer_le hf hloss x dx
  linarith

/-- Строгое составное убывание: если сертифицированное падение head `δ` превышает
резерв утечки `Lc·μ·‖dx‖`, составная цель (loss на
реализованном выходе блока) строго убывает. -/
theorem residual_transfer_descent_strict {f : X → X} {loss : X → ℝ}
    {μ Lc : NNReal} {δ : ℝ} (hf : LipschitzWith μ f)
    (hloss : LipschitzWith Lc loss) (x dx : X)
    (hdrop : loss (resStep f x + dx) ≤ loss (resStep f x) - δ)
    (hstrict : (Lc : ℝ) * μ * ‖dx‖ < δ) :
    loss (resStep f (x + dx)) < loss (resStep f x) := by
  have h := residual_transfer_descent hf hloss x dx hdrop
  linarith

/-!
## Стек резидуальных блоков
-/

/-- Стек резидуальных блоков: список пар `(f, μ)`, свёрнутый через
`resStep` (блок головы применяется первым, `foldl`). -/
def resStack (blocks : List ((X → X) × NNReal)) (x : X) : X :=
  blocks.foldl (fun acc b => resStep b.1 acc) x

/-- Мультипликативный коэффициент стека: `∏ (1 + μᵢ)` по демпфированиям блоков,
паттерн `cascadeGain` (`Hagi.Core.ErrorProp`), специализированный для
резидуальных блоков. -/
def stackGain (blocks : List ((X → X) × NNReal)) : NNReal :=
  (blocks.map (fun b => 1 + b.2)).prod

omit [NormedAddCommGroup X] in
/-- Каждый множитель коэффициента стека не меньше `1`, значит и сам
коэффициент (нужно для неотрицательных коэффициентов утечки). -/
theorem stackGain_ge_one (blocks : List ((X → X) × NNReal)) :
    1 ≤ stackGain blocks := by
  induction blocks with
  | nil => unfold stackGain; simp
  | cons b bs ih =>
      unfold stackGain at *
      rw [List.map_cons, List.prod_cons]
      exact one_le_mul (by linarith) ih

/-- Треугольная лемма: `‖a‖ ≤ ‖a − b‖ + ‖b‖` (свёртка `a = (a − b) + b`). -/
private theorem norm_le_sub_add (a b : X) : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by
  have he : a = (a - b) + b := by abel
  conv_lhs => rw [he]
  exact norm_add_le (a - b) b

/-- Комбинированная индукция по стеку: для списка блоков с хорошим демпфированием
стек `stackGain`-Липшицев по шагу, И его утечка сквозного прохода
по тождественному пути равна `(stackGain − 1)` на единицу шага (обе оценки
в каждой базовой точке — взаимная индукция, питающая `resStack_lipschitz` и
`resStack_leak_le`). -/
theorem resStack_bounds (blocks : List ((X → X) × NNReal))
    (h : ∀ b ∈ blocks, LipschitzWith b.2 b.1) (x dx : X) :
    ‖resStack blocks (x + dx) - resStack blocks x‖
      ≤ (stackGain blocks : ℝ) * ‖dx‖
    ∧ ‖resStack blocks (x + dx) - resStack blocks x - dx‖
      ≤ ((stackGain blocks : ℝ) - 1) * ‖dx‖ := by
  induction blocks generalizing x dx with
  | nil =>
      constructor <;>
        · unfold resStack stackGain
          simp
  | cons b bs ih =>
      obtain ⟨f, μ⟩ := b
      have hfμ : LipschitzWith μ f := h (f, μ) (List.mem_cons_self ..)
      have htail : ∀ c ∈ bs, LipschitzWith c.2 c.1 := fun c hc =>
        h c (List.mem_cons_of_mem _ hc)
      have hstep : ∀ y : X,
          resStack ((f, μ) :: bs) y = resStack bs (resStep f y) :=
        fun _ => rfl
      set d : X := resStep f (x + dx) - resStep f x with hddef
      have hdy : ‖d‖ ≤ ((1 : ℝ) + μ) * ‖dx‖ := by
        have h0 := (resStep_lipschitz hfμ).norm_sub_le (x + dx) x
        rw [show (x + dx) - x = dx from by abel] at h0
        simpa [hddef, dist_eq_norm] using h0
      have hdyleak : ‖d - dx‖ ≤ μ * ‖dx‖ := by
        have h2 := hfμ.norm_sub_le (x + dx) x
        rw [show (x + dx) - x = dx from by abel] at h2
        have hsplit : d - dx = f (x + dx) - f x := by
          unfold d
          unfold resStep
          abel
        rw [hsplit]
        exact h2
      have e1 : resStep f (x + dx) = resStep f x + d := by
        unfold d
        abel
      obtain ⟨hlip', hleak'⟩ :=
        ih htail (resStep f x) d
      rw [hstep, hstep, e1]
      have gcons : ((stackGain ((f, μ) :: bs) : ℝ))
          = ((1 : ℝ) + μ) * (stackGain bs : ℝ) := by
        have hc : ((stackGain ((f, μ) :: bs) : NNReal))
            = (1 + μ) * stackGain bs := by
          unfold stackGain
          rw [List.map_cons, List.prod_cons]
        rw [hc]
        push_cast
        ring
      rw [gcons]
      have hge1 : (1 : ℝ) ≤ (stackGain bs : ℝ) :=
        by exact_mod_cast stackGain_ge_one bs
      have hP0 : (0 : ℝ) ≤ (stackGain bs : ℝ) := by positivity
      set A : X := resStack bs (resStep f x + d) with hA
      set B : X := resStack bs (resStep f x) with hB
      constructor
      · calc ‖A - B‖
            ≤ ‖A - B - d‖ + ‖d‖ := norm_le_sub_add (A - B) d
          _ ≤ ((stackGain bs : ℝ) - 1) * ‖d‖ + ‖d‖ :=
              add_le_add_left hleak' _
          _ = (stackGain bs : ℝ) * ‖d‖ := by ring
          _ ≤ (stackGain bs : ℝ) * (((1 : ℝ) + μ) * ‖dx‖) :=
              mul_le_mul_of_nonneg_left hdy hP0
          _ = ((1 : ℝ) + μ) * (stackGain bs : ℝ) * ‖dx‖ := by ring
      · calc ‖A - B - dx‖
            ≤ ‖A - B - dx - (d - dx)‖ + ‖d - dx‖ :=
              norm_le_sub_add (A - B - dx) (d - dx)
          _ = ‖A - B - d‖ + ‖d - dx‖ := by abel_nf
          _ ≤ ((stackGain bs : ℝ) - 1) * ‖d‖ + μ * ‖dx‖ :=
              add_le_add hleak' hdyleak
          _ ≤ ((stackGain bs : ℝ) - 1) * (((1 : ℝ) + μ) * ‖dx‖)
              + μ * ‖dx‖ :=
              add_le_add
                (mul_le_mul_of_nonneg_left hdy (sub_nonneg.mpr hge1))
                (le_refl _)
          _ = (((1 : ℝ) + μ) * (stackGain bs : ℝ) - 1) * ‖dx‖ := by
              ring

/-- Стек `stackGain`-Липшицев по шагу: композиция
`(1 + μᵢ)`-Липшицевых резидуальных шагов (мультипликативный
паттерн `cascade_exp_bound`). -/
theorem resStack_lipschitz (blocks : List ((X → X) × NNReal))
    (h : ∀ b ∈ blocks, LipschitzWith b.2 b.1) (x dx : X) :
    ‖resStack blocks (x + dx) - resStack blocks x‖
      ≤ (stackGain blocks : ℝ) * ‖dx‖ :=
  (resStack_bounds blocks h x dx).1

/-- Утечка сквозного прохода стека: реализованный шаг выхода
`G (x + dx) − G x` отклоняется от предполагаемого шага по тождественному пути
`dx` не более чем на `(∏ (1 + μᵢ) − 1)·‖dx‖`. Утечка компонуется
МУЛЬТИПЛИКАТИВНО (один блок: `μ·‖dx‖`; каждый новый блок умножает
коэффициент на `(1 + μᵢ)`) — композиция каскадной утечки на пути
обновления. -/
theorem resStack_leak_le (blocks : List ((X → X) × NNReal))
    (h : ∀ b ∈ blocks, LipschitzWith b.2 b.1) (x dx : X) :
    ‖resStack blocks (x + dx) - resStack blocks x - dx‖
      ≤ ((stackGain blocks : ℝ) - 1) * ‖dx‖ :=
  (resStack_bounds blocks h x dx).2

/-- Сертифицированный спуск головы переносится через ВЕСЬ стек: падение
`δ` на выходе стека, резерв утечки `Lc·(∏ (1 + μᵢ) − 1)·‖dx‖`. -/
theorem resStack_transfer_descent (blocks : List ((X → X) × NNReal))
    {loss : X → ℝ} {Lc : NNReal} {δ : ℝ}
    (h : ∀ b ∈ blocks, LipschitzWith b.2 b.1)
    (hloss : LipschitzWith Lc loss) (x dx : X)
    (hdrop : loss (resStack blocks x + dx)
      ≤ loss (resStack blocks x) - δ) :
    loss (resStack blocks (x + dx))
      ≤ loss (resStack blocks x) - δ
        + Lc * ((stackGain blocks : ℝ) - 1) * ‖dx‖ := by
  have h1 := hloss.norm_sub_le (resStack blocks (x + dx))
    (resStack blocks x + dx)
  have h2 := resStack_leak_le blocks h x dx
  have heq : resStack blocks (x + dx) - (resStack blocks x + dx)
      = resStack blocks (x + dx) - resStack blocks x - dx := by abel
  rw [heq] at h1
  have h3 : loss (resStack blocks (x + dx))
      - loss (resStack blocks x + dx)
      ≤ ‖loss (resStack blocks (x + dx))
        - loss (resStack blocks x + dx)‖ :=
    le_abs_self _
  have key : ‖loss (resStack blocks (x + dx))
      - loss (resStack blocks x + dx)‖
      ≤ Lc * (((stackGain blocks : ℝ) - 1) * ‖dx‖) := by
    calc ‖loss (resStack blocks (x + dx))
        - loss (resStack blocks x + dx)‖
        ≤ Lc * ‖resStack blocks (x + dx)
            - resStack blocks x - dx‖ := h1
      _ ≤ Lc * (((stackGain blocks : ℝ) - 1) * ‖dx‖) :=
          mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg Lc)
  linarith

/-- Строгое составное убывание сквозь стек: сертифицированное падение `δ`
побеждает резерв утечки стека. -/
theorem resStack_transfer_descent_strict (blocks : List ((X → X) × NNReal))
    {loss : X → ℝ} {Lc : NNReal} {δ : ℝ}
    (h : ∀ b ∈ blocks, LipschitzWith b.2 b.1)
    (hloss : LipschitzWith Lc loss) (x dx : X)
    (hdrop : loss (resStack blocks x + dx)
      ≤ loss (resStack blocks x) - δ)
    (hstrict : (Lc : ℝ) * ((stackGain blocks : ℝ) - 1) * ‖dx‖ < δ) :
    loss (resStack blocks (x + dx)) < loss (resStack blocks x) := by
  have h := resStack_transfer_descent blocks h hloss x dx hdrop
  linarith

/-!
## Скалярные якоря непустоты (μ = 1/10)
-/

/-- Якорь: один блок с `μ = 1/10` имеет коэффициент утечки
`1 + μ − 1 = 1/10` на единицу шага. -/
example : ((1 : ℝ) + 1 / 10) - 1 = 1 / 10 := by norm_num

/-- Якорь: два блока компонуются мультипликативно:
`(1 + μ)² − 1 = 21/100 ≥ 2μ = 1/5` (форма Σ слабее). -/
example : (1 / 5 : ℝ) ≤ (1 + 1 / 10) * (1 + 1 / 10) - 1 := by norm_num

end Hagi.Model.BackboneTransfer
