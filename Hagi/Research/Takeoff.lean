/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Tactic
import Hagi.Research.LinearCone
import Hagi.Math.Foundations.ConeTakeoff

/-!
# TakeoffElasticity — произведение эластичностей петли

* `elasticity_chain`: если `(1 + e t)·x t ≤ x (t+1)` при
  всех t и `1 + e t > 0` на горизонте T, то
  `x 0·∏_{t<T}(1 + e t) ≤ x T`;
* `elasticity_growth`: если дополнительно
  `1 < ∏_{t<T}(1 + e t)` и `0 < x 0`, то `x 0 < x T`;
* `decay_elasticity`: если `x (t+1) ≤ (1 + e t)·x t`,
  `0 < x 0` и `∏_{t<T}(1 + e t) < 1`, то `x T < x 0`.

Эластичности e t — измеряемые посылки; когда произведение
превышает 1 — вопрос измерения, не теоремы.
-/


open Finset Real

namespace Hagi.Growth

/-- Если `(1 + e t)·x t ≤ x (t+1)` при всех t и `1 + e t > 0`
для `t < T`, то `x 0·∏_{t<T}(1 + e t) ≤ x T`. -/
theorem elasticity_chain (x : ℕ → ℝ) (e : ℕ → ℝ) (T : ℕ)
    (hstep : ∀ t, (1 + e t) * x t ≤ x (t + 1))
    (hpos : ∀ t ∈ Finset.range T, 0 < 1 + e t) :
    x 0 * ∏ t ∈ Finset.range T, (1 + e t) ≤ x T := by
  induction T with
  | zero => simp
  | succ T ih =>
      have hmem : ∀ t ∈ Finset.range T, 0 < 1 + e t :=
        fun t ht => hpos t
          (Finset.mem_range.mpr
            (Nat.lt_succ_of_lt (Finset.mem_range.mp ht)))
      have hprod : (0:ℝ)
          < ∏ t ∈ Finset.range T, (1 + e t) :=
        Finset.prod_pos fun t ht => hmem t ht
      have hih := ih hmem
      have hs := hstep T
      rw [Finset.prod_range_succ]
      calc x 0 * ((∏ t ∈ Finset.range T, (1 + e t)) * (1 + e T))
          = (x 0 * ∏ t ∈ Finset.range T, (1 + e t)) * (1 + e T) := by
              ring
        _ ≤ x T * (1 + e T) := mul_le_mul_of_nonneg_right hih
              (le_of_lt (hpos T (Finset.mem_range.mpr (by omega))))
        _ = (1 + e T) * x T := mul_comm _ _
        _ ≤ x (T + 1) := hs

/-- При посылках `elasticity_chain`, `1 < ∏_{t<T}(1 + e t)`
и `0 < x 0` выполнено `x 0 < x T`. -/
theorem elasticity_growth (x : ℕ → ℝ) (e : ℕ → ℝ) (T : ℕ)
    (hstep : ∀ t, (1 + e t) * x t ≤ x (t + 1))
    (hpos : ∀ t ∈ Finset.range T, 0 < 1 + e t)
    (hprod : 1 < ∏ t ∈ Finset.range T, (1 + e t))
    (hx0 : 0 < x 0) :
    x 0 < x T := by
  have hchain := elasticity_chain x e T hstep hpos
  have hstrict : x 0 < x 0 * ∏ t ∈ Finset.range T, (1 + e t) := by
    nlinarith [hx0, hprod]
  linarith

/-- Если `x (t+1) ≤ (1 + e t)·x t` при всех t,
`1 + e t > 0` для `t < T`, `0 < x 0` и
`∏_{t<T}(1 + e t) < 1`, то `x T < x 0`. -/
theorem decay_elasticity (x : ℕ → ℝ) (e : ℕ → ℝ) (T : ℕ)
    (hstep : ∀ t, x (t + 1) ≤ (1 + e t) * x t)
    (hpos : ∀ t ∈ Finset.range T, 0 < 1 + e t)
    (hx0 : 0 < x 0)
    (hprod : ∏ t ∈ Finset.range T, (1 + e t) < 1) :
    x T < x 0 := by
  have hmain : ∀ K : ℕ, K ≤ T →
      x K ≤ x 0 * ∏ t ∈ Finset.range K, (1 + e t) := by
    intro K
    induction K with
    | zero => intro _; simp
    | succ K ih =>
        intro hle
        have hs := hstep K
        have hpK : (0:ℝ) ≤ 1 + e K :=
          le_of_lt (hpos K (Finset.mem_range.mpr (by omega)))
        have hmul : (1 + e K) * x K
            ≤ (1 + e K) * (x 0 * ∏ t ∈ Finset.range K, (1 + e t)) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) hpK
        rw [Finset.prod_range_succ]
        linarith [hs, hmul]
  have hbound := hmain T (le_refl T)
  nlinarith


/-- **Горизонтная форма эластичной цепочки**: то же, но шаг
требуется только внутри горизонта `t < T` (внешние шаги
не контролируются). Канонический позвоночник для takeoff-
теорем, чьи эмпирические посылки даны на `range T`, а не на всём `ℕ`
(например, ChainToCone.geometric_growth_from_certificate). -/
theorem elasticity_chain_horizon (x : ℕ → ℝ) (e : ℕ → ℝ) (T : ℕ)
    (hstep : ∀ t < T, (1 + e t) * x t ≤ x (t + 1))
    (hpos : ∀ t ∈ Finset.range T, 0 < 1 + e t) :
    x 0 * ∏ t ∈ Finset.range T, (1 + e t) ≤ x T := by
  have hmain : ∀ T' : ℕ, T' ≤ T →
      (∀ t < T', (1 + e t) * x t ≤ x (t + 1)) →
      (∀ t ∈ Finset.range T', 0 < 1 + e t) →
      x 0 * ∏ t ∈ Finset.range T', (1 + e t) ≤ x T' := by
    intro T' hle hs' hp'
    induction T' with
    | zero => simp
    | succ n ih =>
        have hmem : ∀ t ∈ Finset.range n, 0 < 1 + e t :=
          fun t ht => hp' t
            (Finset.mem_range.mpr
              (Nat.lt_succ_of_lt (Finset.mem_range.mp ht)))
        have hprod : (0:ℝ)
            < ∏ t ∈ Finset.range n, (1 + e t) :=
          Finset.prod_pos fun t ht => hmem t ht
        have hih := ih (by omega) (fun t ht => hs' t (by omega)) hmem
        have hs := hs' n (Nat.lt_succ_self n)
        rw [Finset.prod_range_succ]
        calc x 0 * ((∏ t ∈ Finset.range n, (1 + e t)) * (1 + e n))
            = (x 0 * ∏ t ∈ Finset.range n, (1 + e t)) * (1 + e n) := by ring
          _ ≤ x n * (1 + e n) :=
              mul_le_mul_of_nonneg_right hih
              (hp' n (Finset.mem_range.mpr (Nat.lt_succ_self n))).le
          _ = (1 + e n) * x n := by ring
          _ ≤ x (n + 1) := hs
  exact hmain T (le_refl T) hstep hpos

end Hagi.Growth


/-!
# RatioTakeoff

Посылки: точный шаг `C' = C + γ·D`, односторонняя динамика
`D' ≥ ρ·D + β·C − ξ` (ξ = 0 в ядре), без верхней границы на `C'`.

* `cone_ratio_step`: при `ρ ≥ γk` и пороге
  `β ≥ γk² + (1−ρ)k` конус `k·C t ≤ D t` переходит из t в t+1
  (одностороннее неравенство: `D' − kC' ≥ (ρ−γk)(D−kC) + margin·C`);
* `cone_ratio_invariant`: индукция — конус при всех t;
* `cone_ratio_geometric_growth`: при конусе `C 0·(1+γk)^T ≤ C T`, без h_C_cap;
* `frontier_decay_no_growth`: при `D (t+1) ≤ ρ·D t` выполнено
  `D T ≤ ρ^T·D 0`.

ξ ≠ 0-компенсация и насыщение C* — вне этого модуля.
-/

open Finset Real

namespace Hagi.Growth

/-- Конус отношения: `ConeRatio C D k` означает
`∀ t, k·C t ≤ D t` (без деления). -/
def ConeRatio (C D : ℕ → ℝ) (k : ℝ) : Prop :=
  ∀ t, k * C t ≤ D t

/-- Шаг конуса (ξ = 0): при `C (t+1) = C t + γ·D t`,
`ρ·D t + β·C t ≤ D (t+1)`, `γ·k ≤ ρ`,
`γ·k² + (1−ρ)·k ≤ β`, `0 < C t` и `k·C t ≤ D t` следует
`k·C (t+1) ≤ D (t+1)`. При ξ ≠ 0 полю усиливается до
`β ≥ γk² + (1−ρ)k + ξ/C`. -/
theorem cone_ratio_step (C D : ℕ → ℝ) (γ ρ β k : ℝ)
    (h_emp_step : ∀ t, C (t + 1) = C t + γ * D t)
    (h_emp_dyn : ∀ t, ρ * D t + β * C t ≤ D (t + 1))
    (hrhogk : γ * k ≤ ρ)
    (hbeta : γ * k ^ 2 + (1 - ρ) * k ≤ β)
    {t : ℕ}
    (hCpos : 0 < C t) (h_emp_cone : k * C t ≤ D t) :
    k * C (t + 1) ≤ D (t + 1) :=
  -- делегирование каноническому `Hagi.Foundations.cone_step`
  Hagi.Foundations.cone_step C D γ ρ β k t hCpos
    (h_emp_step t) (h_emp_dyn t) hrhogk hbeta h_emp_cone

/-- Если `0 < C t` при всех t, выполнены посылки
`cone_ratio_step` и `k·C 0 ≤ D 0`, то `ConeRatio C D k`. -/
theorem cone_ratio_invariant (C D : ℕ → ℝ) (γ ρ β k : ℝ)
    (hCpos : ∀ t, 0 < C t)
    (h_emp_step : ∀ t, C (t + 1) = C t + γ * D t)
    (h_emp_dyn : ∀ t, ρ * D t + β * C t ≤ D (t + 1))
    (hrhogk : γ * k ≤ ρ)
    (hbeta : γ * k ^ 2 + (1 - ρ) * k ≤ β)
    (h_emp_cone0 : k * C 0 ≤ D 0) :
    ConeRatio C D k := by
  intro t
  induction t with
  | zero => exact h_emp_cone0
  | succ t ih =>
      exact cone_ratio_step C D γ ρ β k h_emp_step h_emp_dyn hrhogk hbeta
        (hCpos t) ih

/-- Если `0 < γ`, `0 < k`, `C (t+1) = C t + γ·D t` и
`ConeRatio C D k`, то `C 0·(1+γk)^T ≤ C T`. -/
theorem cone_ratio_geometric_growth (C D : ℕ → ℝ) (γ k : ℝ)
    (hγ : 0 < γ) (hk : 0 < k)
    (h_emp_step : ∀ t, C (t + 1) = C t + γ * D t)
    (h_emp_cone : ConeRatio C D k) (T : ℕ) :
    C 0 * (1 + γ * k) ^ T ≤ C T := by
  -- частный случай `elasticity_chain` с постоянной
  -- эластичкой `e t = γ·k`: конус даёт пошаговую оценку,
  -- произведение — остальное.
  have hstep : ∀ t, (1 + γ * k) * C t ≤ C (t + 1) := by
    intro t
    rw [h_emp_step t]
    have hring2 : C t + γ * k * C t = C t + γ * (k * C t) := by ring
    have hmul : γ * (k * C t) ≤ γ * D t :=
      mul_le_mul_of_nonneg_left (h_emp_cone t) hγ.le
    have hring : C t + γ * k * C t = (1 + γ * k) * C t := by ring
    linarith [hring, hring2, hmul]
  have hchain := Hagi.Growth.elasticity_chain C (fun _ => γ * k) T
    hstep (fun t _ => by positivity)
  rwa [Finset.prod_const, Finset.card_range] at hchain

/-- Если `0 ≤ ρ` и `D (t+1) ≤ ρ·D t` при всех t, то
`D T ≤ ρ^T·D 0`. -/
theorem frontier_decay_no_growth (D : ℕ → ℝ) (ρ : ℝ)
    (hrho : 0 ≤ ρ)
    (h_emp_dyn : ∀ t, D (t + 1) ≤ ρ * D t) (T : ℕ) :
    D T ≤ ρ ^ T * D 0 := by
  induction T with
  | zero => simp
  | succ T ih =>
      have h1 := h_emp_dyn T
      have h2 : ρ ^ (T + 1) * D 0 = ρ * (ρ ^ T * D 0) := by ring
      calc D (T + 1) ≤ ρ * D T := h1
        _ ≤ ρ * (ρ ^ T * D 0) :=
            mul_le_mul_of_nonneg_left ih hrho
        _ = ρ ^ (T + 1) * D 0 := h2.symm

end Hagi.Growth

namespace Hagi
export Hagi.Growth (ConeRatio cone_ratio_invariant cone_ratio_geometric_growth)
/-- Прирост ёмкости как разность coded-size, нормированная на γ (глобальное определение). -/
noncomputable def D_of (C : ℕ → ℝ) (γ : ℝ) : ℕ → ℝ := fun t => (C (t + 1) - C t) / γ

/-- **Закон роста ёмкости — определение, а не посылка (h_emp_step → def).** Если прирост
определён как `D t := (C (t+1) − C t)/γ` (γ ≠ 0) — ровно то, что даёт `WidenEvent`
с `δB = γ·D t`: `B s' = B s + δB` — то `h_emp_step : C (t+1) = C t + γ·D t` выполняется
автоматически. 25 байнеров `h_emp_step` в Research/Takeoff и Research/Legacy/Assumptions —
заменяются определением `D` из измеренного `δB` (coded_size_term). -/
theorem step_law_of_growth_def (C : ℕ → ℝ) (γ : ℝ) (hγ : γ ≠ 0) :
    let D : ℕ → ℝ := fun t => (C (t + 1) - C t) / γ
    ∀ t, C (t + 1) = C t + γ * D t := by
  intro D t
  unfold D
  field_simp
  ring

/-- **Обратное: из закона роста прирост выражается через δB.** Если
`C (t+1) = C t + δB` (WidenEvent) и `γ ≠ 0`, то `D t = δB/γ` удовлетворяет закону. -/
theorem growth_def_of_widen (C : ℕ → ℝ) (γ δB : ℝ) (hγ : γ ≠ 0) (t : ℕ)
    (hB : C (t + 1) = C t + δB) :
    C (t + 1) = C t + γ * (δB / γ) := by
  field_simp [hγ]
  exact hB

/-- **h_emp_dyn выводится из бюджетного гейта следующего шага.** Динамика
`ρ·D t + β·C t − ξ t ≤ D (t+1)` — это требование к приросту следующего шага:
если гейт гарантирует `δB_{t+1} ≥ γ·(ρ·D t + β·C t − ξ t)` (бюджетный минимум,
`admissionMargin` с учётом затухания ρ и вклада ёмкости β), то `h_emp_dyn` выполняется
по `D (t+1) = δB_{t+1}/γ`. -/
theorem dyn_of_budget_gate (C : ℕ → ℝ) (γ ρ β ξ δB : ℝ) (hγ : 0 < γ) (t : ℕ)
    (hD : D_of C γ (t + 1) = δB / γ)
    (hgate : γ * (ρ * D_of C γ t + β * C t - ξ) ≤ δB) :
    ρ * D_of C γ t + β * C t - ξ ≤ D_of C γ (t + 1) := by
  rw [hD, le_div_iff₀ hγ]
  rw [mul_comm]
  exact hgate

/-- **h_emp_gain_prod выводится из бюджетного гейта.** `γ·D t ≤ G t` (прирост ёмкости
не превосходит выигрыша) при `D t = (C(t+1) − C t)/γ` — это `C(t+1) − C t ≤ G t`:
выигрыш шага покрывает прирост coded-size. Это часть гейта `gain − margin ≥ λ_B·δB`
(`widen_event_psi_drop`) при `λ_B ≥ 1, margin = 0`; в общем случае `γ·D ≤ G` —
более слабое требование, следует из гейта при `λ_B ≥ 1`. -/
theorem gain_prod_of_budget_gate (C : ℕ → ℝ) (γ G : ℝ) (t : ℕ) (hγ : γ ≠ 0)
    (hgate : C (t + 1) - C t ≤ G) :
    γ * D_of C γ t ≤ G := by
  unfold D_of
  field_simp [hγ]
  exact hgate

/-! ## Потолок ёмкости при росте блоками фиксированного размера

Сопоставление теории взлёта с кодом HAGI_v2: `_maybe_grow` добавляет на свежий
домен блок-тождество фиксированного размера, только если запас допуска положителен.
Прирост ёмкости там — константа `Δ`, а не доля данных. -/

/-- **Потолок ёмкости при блочном росте.** Если данные удерживаются в конусе
(`k·C t ≤ D t`) и на текущем шаге посылка взлёта «прирост не меньше доли данных»
(`γ·D t ≤ Δ`) верна, то `k·C t ≤ Δ / γ`. -/
theorem fixed_block_ceiling (C D : ℕ → ℝ) (γ k Δ : ℝ)
    (hγ : 0 < γ) (hk : 0 < k)
    (hcone : ∀ t, k * C t ≤ D t)
    (t : ℕ) (ht : ∀ s, s ≤ t → γ * D s ≤ Δ) :
    k * C t ≤ Δ / γ := by
  have h := hcone t
  have hg := ht t le_rfl
  have hmul : γ * (k * C t) ≤ γ * D t :=
    mul_le_mul_of_nonneg_left h hγ.le
  have hkey : γ * (k * C t) ≤ Δ := le_trans hmul hg
  rw [le_div_iff₀ hγ]
  nlinarith

/-- **За потолком посылка взлёта ложна.** Как только ёмкость превышает `Δ/(γk)`,
посылка `γ·D t ≤ Δ` несовместима с конусом `k·C t ≤ D t`. Экспоненциальный взлёт
`h_emp_takeoff_exponential` требует этой посылки на каждом шаге, значит при блочном
росте фиксированного размера он невозможен выше потолка `Δ/(γk)`. -/
theorem fixed_block_gain_fails (C D : ℕ → ℝ) (γ k Δ : ℝ)
    (hγ : 0 < γ) (hk : 0 < k)
    (hcone : ∀ t, k * C t ≤ D t)
    (t : ℕ) (habove : Δ / (γ * k) < C t) :
    ¬ (γ * D t ≤ Δ) := by
  intro hgain
  have h := hcone t
  have hmul : γ * (k * C t) ≤ γ * D t := mul_le_mul_of_nonneg_left h hγ.le
  have hkey : γ * (k * C t) ≤ Δ := le_trans hmul hgain
  rw [div_lt_iff₀ (mul_pos hγ hk)] at habove
  have hab' : Δ < γ * k * C t := by
    have hEq : γ * k * C t = C t * (γ * k) := by ring
    rw [hEq]; exact habove
  have hkey' : γ * k * C t ≤ Δ := by
    have hEq : γ * k * C t = γ * (k * C t) := by ring
    rw [hEq]; exact hkey
  linarith

/-! ## Закон роста, который гарантирует код: блоки фиксированного размера с удалениями

`grow_depth` (`optimal_lm.py:1685`) добавляет SwiGLU-блок `3·dim·hidden` — размеры модели
не зависят от числа блоков, так что `Δ` — константа; `drop_block` блок может удалить. -/

/-- Ёмкость при блочном росте: `C (t+1) = C t + Δ·(a t − r t)`, где `a t = 1` — блок
добавлен (допуск с положительным запасом), `r t = 1` — блок удалён (self-pruning). -/
def BlockGrowth (C : ℕ → ℝ) (Δ : ℝ) (a r : ℕ → ℝ) : Prop :=
  ∀ t, C (t + 1) = C t + Δ * (a t - r t)

/-- **Телескоп блочного роста** — точное тождество: за `T` шагов ёмкость меняется ровно
на `Δ·(число добавлений − число удалений)`. Данные `D t` в этот закон не входят. -/
theorem block_growth_telescope (C : ℕ → ℝ) (Δ : ℝ) (a r : ℕ → ℝ)
    (h : BlockGrowth C Δ a r) (T : ℕ) :
    C T = C 0 + Δ * ((∑ t ∈ Finset.range T, a t) - ∑ t ∈ Finset.range T, r t) := by
  induction T with
  | zero => simp
  | succ T ih =>
      rw [h T, ih, Finset.sum_range_succ, Finset.sum_range_succ]
      ring

/-- **Рост ограничен числом допусков**: при неотрицательных удалениях
`C T ≤ C 0 + Δ·(число добавлений)`. Чтобы модель выросла, нужны допуски, а не данные. -/
theorem block_growth_le_admissions (C : ℕ → ℝ) (Δ : ℝ) (a r : ℕ → ℝ)
    (hΔ : 0 ≤ Δ) (hr : ∀ t, 0 ≤ r t)
    (h : BlockGrowth C Δ a r) (T : ℕ) :
    C T ≤ C 0 + Δ * ∑ t ∈ Finset.range T, a t := by
  rw [block_growth_telescope C Δ a r h T]
  have hsum : 0 ≤ ∑ t ∈ Finset.range T, r t :=
    Finset.sum_nonneg fun t _ => hr t
  nlinarith

/-- **Доля блока убывает.** Если ёмкость не падает ниже начальной (удалений не больше,
чем добавлений), относительная цена нового блока `Δ / C T` не больше, чем на старте:
`Δ / C T ≤ Δ / C 0`. Формальная версия предсказания P2-25 («`Δnumel/numel` убывает по
приёмам»): оно следует из самого закона роста, без измерений. -/
theorem block_growth_share_decays (C : ℕ → ℝ) (Δ : ℝ) (a r : ℕ → ℝ)
    (hC0 : 0 < C 0) (hΔ : 0 ≤ Δ)
    (hmono : ∀ t, C t ≤ C (t + 1)) (T : ℕ) :
    Δ / C T ≤ Δ / C 0 := by
  have hchain : ∀ T, C 0 ≤ C T := by
    intro T
    induction T with
      | zero => exact le_rfl
      | succ T ih => exact le_trans ih (hmono T)
  have hpos : 0 < C T := lt_of_lt_of_le hC0 (hchain T)
  apply (div_le_div_iff₀ hpos hC0).2
  exact mul_le_mul_of_nonneg_left (hchain T) hΔ

/-! ## При D := D_of конус превращается в условие прироста

Разряд посылки h_emp_step «по определению» (`step_law_of_growth_def`: `D t := (C (t+1) − C t)/γ`)
не бесплатный: содержание переходит в посылку конуса. -/

/-- **Конус = условие прироста (γ > 0).** Если данные определены приростом ёмкости
(`D t = (C (t+1) − C t)/γ`), то посылка конуса `k·C t ≤ D t` равносильна тому, что прирост
ёмкости не меньше `γk`-й доли текущей ёмкости: `γ·k·C t ≤ C (t+1) − C t`. А это в точности
условие `hgain`, которое по `fixed_block_gain_fails` ложно для блочного роста выше потолка.
Значит замена `h_emp_step` определением не делает теорию взлёта применимой к блочному росту:
содержание просто переехало из одной посылки в другую. -/
theorem cone_iff_gain_of_def (C : ℕ → ℝ) (γ k : ℝ) (hγ : 0 < γ) (t : ℕ) :
    k * C t ≤ (C (t + 1) - C t) / γ ↔ γ * k * C t ≤ C (t + 1) - C t := by
  rw [le_div_iff₀ hγ]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

end Hagi
