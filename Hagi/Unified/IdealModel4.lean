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

section DesignOptComposition

/-- **Архитектура как ранг.** Состояние `S = ℕ` — ранг усечения спектра; оси:
`obj r = tail(r) = Σ_{j≥r} σ_j²` (качество: меньше — лучше), `risk` константа,
`bytes r = c_B·r`, `flops r = c_F·r` — линейны по рангу (`c_B, c_F > 0`). -/
noncomputable def rankAxes (sigma : ℕ → ℝ) (s : Finset ℕ) (cB cF : ℝ) : Axes4 ℕ :=
  { obj := fun r => ∑ j ∈ s.filter (fun j => j ≥ r), (sigma j) ^ 2
    risk := fun _ => 0
    bytes := fun r => cB * r
    flops := fun r => cF * r }

/-- **Композиция IdealModel4 + DesignOpt: минимальный спектральный ранг — Парето-точка
по 4 осям.** Если `r*` — минимальный ранг с `tail(r*) ≤ ε·total` (`spectral_rank_min`)
и `ε·total < tail(r')` для всех `r' < r*`, то нет `Q = r'`, доминирующего `r*`:
`obj r' ≤ obj r* ≤ ε·total` ⇒ `r* ≤ r'` (иначе `ε·total < tail(r')`), а `tail`
антитонен по рангу ⇒ при `r* ≤ r'` bytes/flops `r'` не меньше. -/
theorem designopt_rank_is_pareto4 (sigma : ℕ → ℝ) (eps : ℝ) (heps : 0 < eps)
    (s : Finset ℕ) (hs : s.Nonempty) (cB cF : ℝ) (hB : 0 < cB) (hF : 0 < cF) :
    ∃ r : ℕ, Pareto4 ℕ (rankAxes sigma s cB cF) r := by
  obtain ⟨r, hbud, hmin⟩ := Hagi.Budget.spectral_rank_min sigma eps heps s hs
  refine ⟨r, ?_⟩
  intro r' hdom
  rcases hdom with ⟨hobj, _, hbytes, hflops, hstrict⟩
  -- obj r' ≤ obj r ≤ ε·total; если r' < r — противоречие с минимальностью
  have hr : r ≤ r' := by
    by_contra hlt
    have hlt' : r' < r := Nat.not_le.1 hlt
    have := hmin r' hlt'
    exact absurd (le_trans hobj hbud) (not_le_of_gt this)
  -- bytes/flops монотонны по рангу
  have hb' : cB * r ≤ cB * r' := mul_le_mul_of_nonneg_left (Nat.cast_le.2 hr) hB.le
  have hf' : cF * r ≤ cF * r' := mul_le_mul_of_nonneg_left (Nat.cast_le.2 hr) hF.le
  -- bytes r' ≤ bytes r и bytes r ≤ bytes r' ⇒ равны ⇒ r' = r (cB > 0)
  simp only [rankAxes] at hbytes hflops hobj
  have heq : cB * (r:ℝ) = cB * (r':ℝ) := le_antisymm hb' hbytes
  have hrr : (r:ℝ) = (r':ℝ) := mul_left_cancel₀ (ne_of_gt hB) heq
  have hrr' : r = r' := by exact_mod_cast hrr
  subst hrr'
  rcases hstrict with h | h | h | h
  · exact absurd h (lt_irrefl _)
  · exact absurd h (lt_irrefl _)
  · exact absurd h (lt_irrefl _)
  · exact absurd h (lt_irrefl _)

end DesignOptComposition

section QATBytesCE

/-- **Bytes ↔ ΔCE для QAT (отчёт №1 §IV.Б, IdealModel4 на полном стеке).**
Веса `n` по `B` бит каждое; ошибка квантования на вес ≤ `c·2^{−B}` (равномерная сетка),
гладкость `‖∇_W CE‖ ≤ G` ⇒ избыточная CE ≤ `G·√n·c·2^{−B}` (Коши–Буняковский). -/
noncomputable def qatBytes (B : ℝ) (n : ℕ) : ℝ := n * B

/-- Избыточная CE от квантования: `G·√n·c·2^{−B}`. -/
noncomputable def qatCeExcess (B : ℝ) (n : ℕ) (G c : ℝ) : ℝ := G * Real.sqrt n * c * (1 / 2) ^ B

/-- **Кривая Bytes↔ΔCE:** добавление одного бита на вес (`B → B + 1`) увеличивает байты ровно
на `n` и уменьшает избыточную CE ровно вдвое. Точки кривой не доминируют друг друга:
меньше байтов ⇔ больше ΔCE. -/
theorem qat_bytes_ce_tradeoff (B : ℝ) (n : ℕ) (G c : ℝ) :
    qatBytes (B + 1) n - qatBytes B n = n ∧
      qatCeExcess (B + 1) n G c = qatCeExcess B n G c / 2 := by
  constructor
  · unfold qatBytes; push_cast; ring
  · unfold qatCeExcess
    have h : (1 / 2 : ℝ) ^ (B + 1) = (1 / 2) ^ B / 2 := by
      rw [Real.rpow_add_one (by norm_num : (1/2:ℝ) ≠ 0)]
      ring
    rw [h]
    ring

/-- **Точки кривой образуют Парето-фронт:** при `B₁ < B₂`, `n > 0`, `G·c > 0` конфигурация с
меньшей точностью `B₁` строго дешевле по байтам и строго хуже по ΔCE ⇒ ни одна не доминирует
другую по осям (obj, bytes) — оптимум выбирает только скорость канала (bandwidth, compute). -/
theorem qat_curve_pareto (B₁ B₂ n : ℕ) (G c : ℝ) (hn : 0 < n) (hG : 0 < G) (hc : 0 < c)
    (hB : B₁ < B₂) :
    qatBytes B₁ n < qatBytes B₂ n ∧ qatCeExcess B₂ n G c < qatCeExcess B₁ n G c := by
  constructor
  · unfold qatBytes
    have hcast : ((n : ℕ) : ℝ) > 0 := by exact_mod_cast hn
    have hBc : ((B₁ : ℕ) : ℝ) < ((B₂ : ℕ) : ℝ) := by exact_mod_cast hB
    exact mul_lt_mul_of_pos_left hBc hcast
  · unfold qatCeExcess
    have hpow' : ((1 / 2 : ℝ) ^ B₂ : ℝ) < (1 / 2) ^ B₁ := by
      have hreal : ((2 : ℝ) ^ B₁ : ℝ) < (2 : ℝ) ^ B₂ := by
        have h := Nat.pow_lt_pow_right (by norm_num : 1 < (2:ℕ)) hB
        have h' : (((2 : ℕ) ^ B₁ : ℕ) : ℝ) < ((2 : ℕ) ^ B₂ : ℕ) := by exact_mod_cast h
        rw [Nat.cast_pow, Nat.cast_pow] at h'
        exact h'
      have hpos : (0:ℝ) < (2 : ℝ) ^ B₁ := by positivity
      have hpos2 : (0:ℝ) < (2 : ℝ) ^ B₂ := by positivity
      have hinv : ((2 : ℝ) ^ B₂ : ℝ)⁻¹ < ((2 : ℝ) ^ B₁ : ℝ)⁻¹ := (inv_lt_inv₀ hpos2 hpos).2 hreal
      have he1 : ((1 / 2 : ℝ) ^ B₁ : ℝ) = ((2 : ℝ) ^ B₁ : ℝ)⁻¹ := by
        rw [one_div_pow, inv_eq_one_div]
      have he2 : ((1 / 2 : ℝ) ^ B₂ : ℝ) = ((2 : ℝ) ^ B₂ : ℝ)⁻¹ := by
        rw [one_div_pow, inv_eq_one_div]
      rw [he1, he2]
      exact hinv
    have hpow : ((1 / 2 : ℝ) ^ (B₂ : ℝ) : ℝ) < (1 / 2) ^ (B₁ : ℝ) := by
      rw [Real.rpow_natCast (1/2 : ℝ) B₂, Real.rpow_natCast (1/2 : ℝ) B₁]
      exact hpow'
    have hmul : 0 < G * Real.sqrt n * c := by positivity
    exact mul_lt_mul_of_pos_left hpow hmul

end QATBytesCE

end Hagi.Unified.IdealModel4
