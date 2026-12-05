import Mathlib.Tactic
import Hagi.Unified.IdealModel
import Hagi.Budget.DesignOpt

/-!
# IdealModel4 — четыре оси идеальной модели: obj, risk, bytes, wallclock (аудит §4.1)

`IdealModel.Axes` имеет три оси `(obj, risk, bytes)`; `ideal_is_bytes_minimization`
говорит: при фиксированных obj и risk остаётся только минимизация байт. Но
минимальный объём ≠ минимальные вычисления (`DesignOpt.wallClock F B Rc Rb Tl =
max(F/Rc, B/Rb) + Tl`): две модели с одинаковыми байтами могут отличаться по FLOPs
в сотни раз (LowRankPolar: ×386). Ниже — честное расширение до **четырёх осей**:

* `Axes4 S := (obj, risk, bytes, flops)`; `Dominates4`, `Pareto4`.
* `Dominates4` строгое по всем 4 осям (аудит: без строгого улучшения по flops
  равные по 3 осям, но дешёвые по FLOPs не доминируют). Замечание: ни `Pareto3 ⇒ Pareto4`,
  ни обратное — без дополнительных посылок (4-осевое доминирование с улучшением только по
  flops не является 3-осевым; 3-осевое не требует `flops`).
* `ideal4_is_bytes_flops_minimization`: при равных obj/risk минимум байт **и** FLOPs
  даёт Парето-точку по 4 осям (обобщение `ideal_is_bytes_minimization`).
* `wallclock_mono`: `wallClock` монотонна по `F` и `B` ⇒ Парето по (bytes, flops)
  влечёт Парето по wallclock-оценке сверху.
-/

namespace Hagi.Unified.IdealModel4

open Hagi.Unified Hagi.Budget

variable {S : Type*}

/-- Четыре оси: качество, риск, байты, вычисления. -/
structure Axes4 (S : Type*) where
  obj : S → ℝ
  risk : S → ℝ
  bytes : S → ℝ
  flops : S → ℝ

/-- Проекция в три оси. -/
def Axes4.toAxes (ax : Axes4 S) : IdealModel.Axes S where
  obj := ax.obj
  risk := ax.risk
  bytes := ax.bytes

/-- `Q` доминирует `P` по четырём осям: не хуже по всем и строго лучше хотя бы по одной
(включая `flops` — аудит: без этого равные по 3 осям, но дешёвые по FLOPs не доминируют). -/
def Dominates4 (S : Type*) (ax : Axes4 S) (P Q : S) : Prop :=
  ax.obj Q ≤ ax.obj P ∧ ax.risk Q ≤ ax.risk P ∧ ax.bytes Q ≤ ax.bytes P ∧ ax.flops Q ≤ ax.flops P
    ∧ (ax.obj Q < ax.obj P ∨ ax.risk Q < ax.risk P ∨ ax.bytes Q < ax.bytes P ∨ ax.flops Q < ax.flops P)

/-- Парето-точка по четырём осям. -/
def Pareto4 (S : Type*) (ax : Axes4 S) (P : S) : Prop := ∀ Q : S, ¬ Dominates4 S ax P Q

theorem ideal4_is_bytes_flops_minimization (ax : Axes4 S) (P : S)
    (hmin : ∀ Q : S, ax.risk Q ≤ ax.risk P → ax.obj P ≤ ax.obj Q ∧ ax.risk P ≤ ax.risk Q
      ∧ (ax.obj P = ax.obj Q → ax.bytes P ≤ ax.bytes Q ∧ ax.flops P ≤ ax.flops Q)) :
    Pareto4 S ax P := by
  intro Q hdom
  obtain ⟨h1, h2, h3, h5, h4⟩ := hdom
  obtain ⟨hobj, hrisk, hboth⟩ := hmin Q h2
  have heq : ax.obj P = ax.obj Q := le_antisymm hobj h1
  obtain ⟨hbytes, hflops⟩ := hboth heq
  rcases h4 with h | h | h | h
  · exact absurd h (not_lt_of_ge hobj)
  · exact absurd h (not_lt_of_ge hrisk)
  · exact absurd hbytes (not_le_of_gt h)
  · exact absurd hflops (not_le_of_gt h)

/-- **wallclock монотонна** по FLOPs и байтам (roofline + launch). -/
theorem wallclock_mono (F₁ F₂ B₁ B₂ Rc Rb Tl : ℝ) (hRc : 0 < Rc) (hRb : 0 < Rb)
    (hF : F₁ ≤ F₂) (hB : B₁ ≤ B₂) :
    Hagi.Budget.wallClock F₁ B₁ Rc Rb Tl ≤ Hagi.Budget.wallClock F₂ B₂ Rc Rb Tl :=
  add_le_add (max_le_max (div_le_div_of_nonneg_right hF hRc.le)
    (div_le_div_of_nonneg_right hB hRb.le)) (le_refl _)

end Hagi.Unified.IdealModel4
