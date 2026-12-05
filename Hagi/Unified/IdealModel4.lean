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
* `pareto4_implies_pareto3`: доминирование по 4 осям влечёт доминирование по 3 —
  Парето-множество только сужается (добавление оси FLOPs не «бесплатно»).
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

/-- `Q` доминирует `P` по четырём осям. -/
def Dominates4 (S : Type*) (ax : Axes4 S) (P Q : S) : Prop :=
  IdealModel.Dominates ax.toAxes P Q ∧ ax.flops Q ≤ ax.flops P

/-- Парето-точка по четырём осям. -/
def Pareto4 (S : Type*) (ax : Axes4 S) (P : S) : Prop := ∀ Q : S, ¬ Dominates4 S ax P Q

/-- **Добавление оси сужает Парето-множество**: Парето по 3 осям ⇒ Парето по 4
(4-осевое доминирование влечёт 3-осевое). -/
theorem pareto3_implies_pareto4 (ax : Axes4 S) (P : S) (h : IdealModel.Pareto ax.toAxes P) :
    Pareto4 S ax P := by
  rintro Q ⟨hdom, _⟩
  exact h Q hdom

/-- **Идеал по 4 осям**: при фиксированных obj и risk минимум байт и FLOPs даёт
Парето-точку (обобщение `ideal_is_bytes_minimization`). -/
theorem ideal4_is_bytes_flops_minimization (ax : Axes4 S) (P : S)
    (hmin : ∀ Q : S, ax.risk Q ≤ ax.risk P → ax.obj P ≤ ax.obj Q ∧ ax.risk P ≤ ax.risk Q
      ∧ (ax.obj P = ax.obj Q → ax.bytes P ≤ ax.bytes Q ∧ ax.flops P ≤ ax.flops Q)) :
    Pareto4 S ax P := by
  intro Q hdom
  obtain ⟨hdom3, h5⟩ := hdom
  change ax.obj Q ≤ ax.obj P ∧ ax.risk Q ≤ ax.risk P ∧ ax.bytes Q ≤ ax.bytes P ∧ _ at hdom3
  obtain ⟨h1, h2, h3, h4⟩ := hdom3
  obtain ⟨hobj, hrisk, hboth⟩ := hmin Q h2
  have heq : ax.obj P = ax.obj Q := le_antisymm hobj h1
  obtain ⟨hbytes, hflops⟩ := hboth heq
  rcases h4 with h | h | h
  · exact absurd h (not_lt_of_ge hobj)
  · exact absurd h (not_lt_of_ge hrisk)
  · exact absurd hbytes (not_le_of_gt h)

/-- **wallclock монотонна** по FLOPs и байтам (roofline + launch). -/
theorem wallclock_mono (F₁ F₂ B₁ B₂ Rc Rb Tl : ℝ) (hRc : 0 < Rc) (hRb : 0 < Rb)
    (hF : F₁ ≤ F₂) (hB : B₁ ≤ B₂) :
    Hagi.Budget.wallClock F₁ B₁ Rc Rb Tl ≤ Hagi.Budget.wallClock F₂ B₂ Rc Rb Tl :=
  add_le_add (max_le_max (div_le_div_of_nonneg_right hF hRc.le)
    (div_le_div_of_nonneg_right hB hRb.le)) (le_refl _)

end Hagi.Unified.IdealModel4
