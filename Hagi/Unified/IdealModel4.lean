/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic
import Hagi.Unified.IdealModel
import Hagi.Budget.DesignOpt

/-!
# IdealModel4 — четыре оси: obj, risk, bytes, flops

Минимальный объём ≠ минимальные вычисления (`DesignOpt.wallClock F B Rc Rb Tl =
max(F/Rc, B/Rb) + Tl`): две модели с одинаковыми байтами могут отличаться по FLOPs в сотни раз.
Поэтому осей четыре: `Axes4 S := (obj, risk, bytes, flops)`, `Dominates4`, `Pareto4`.

Содержательные утверждения:
* `designopt_rank_is_pareto4` — минимальный спектральный ранг есть Парето-точка по 4 осям;
* `wallclock_mono` — оценка времени монотонна по FLOPs и байтам;
* `qat_curve_antichain` — точки кривой «биты на вес ↔ избыточная CE» попарно несравнимы.

Раньше здесь стояла `ideal4_is_bytes_flops_minimization` — её посылка дословно повторяла
определение `Pareto4`; удалена. Ни `Pareto3 ⇒ Pareto4`, ни обратное без посылок верно.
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

/-- `Q` доминирует `P` по четырём осям: не хуже по всем и строго лучше хотя бы по одной
(включая `flops` — иначе равные по 3 осям, но дешёвые по FLOPs не доминируют). -/
def Dominates4 (S : Type*) (ax : Axes4 S) (P Q : S) : Prop :=
  ax.obj Q ≤ ax.obj P ∧ ax.risk Q ≤ ax.risk P ∧ ax.bytes Q ≤ ax.bytes P ∧ ax.flops Q ≤ ax.flops P
    ∧ (ax.obj Q < ax.obj P ∨ ax.risk Q < ax.risk P ∨ ax.bytes Q < ax.bytes P ∨ ax.flops Q < ax.flops P)

/-- Парето-точка по четырём осям. -/
def Pareto4 (S : Type*) (ax : Axes4 S) (P : S) : Prop := ∀ Q : S, ¬ Dominates4 S ax P Q

/-- **wallclock монотонна** по FLOPs и байтам (roofline + launch). -/
theorem wallclock_mono (F₁ F₂ B₁ B₂ Rc Rb Tl : ℝ) (hRc : 0 < Rc) (hRb : 0 < Rb)
    (hF : F₁ ≤ F₂) (hB : B₁ ≤ B₂) :
    wallClock F₁ B₁ Rc Rb Tl ≤ wallClock F₂ B₂ Rc Rb Tl :=
  add_le_add (max_le_max (div_le_div_of_nonneg_right hF hRc.le)
    (div_le_div_of_nonneg_right hB hRb.le)) (le_refl _)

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


/-- Веса `n` по `B` бит каждое. -/
noncomputable def qatBytes (B : ℝ) (n : ℕ) : ℝ := n * B

/-- Избыточная CE от квантования: ошибка на вес ≤ `c·2^{−B}`, гладкость `‖∇_W CE‖ ≤ G` ⇒
`G·√n·c·2^{−B}` (Коши–Буняковский). -/
noncomputable def qatCeExcess (B : ℝ) (n : ℕ) (G c : ℝ) : ℝ := G * Real.sqrt n * c * (1 / 2) ^ B

/-- **Кривая «биты на вес ↔ избыточная CE» — антицепь.** Добавление одного бита на вес
увеличивает байты ровно на `n` и уменьшает избыточную CE ровно вдвое; поэтому при `B₁ < B₂`
точка с меньшей точностью строго дешевле по байтам и строго хуже по CE — никакие две точки
кривой не сравнимы по осям (obj, bytes); оптимум выбирает только цена канала. -/
theorem qat_curve_antichain (B : ℝ) (n : ℕ) (G c : ℝ) (B₁ B₂ : ℕ) (hn : 0 < n) (hG : 0 < G)
    (hc : 0 < c) (hB : B₁ < B₂) :
    qatBytes (B + 1) n - qatBytes B n = n ∧
      qatCeExcess (B + 1) n G c = qatCeExcess B n G c / 2 ∧
      qatBytes B₁ n < qatBytes B₂ n ∧ qatCeExcess B₂ n G c < qatCeExcess B₁ n G c := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold qatBytes; ring
  · unfold qatCeExcess
    rw [Real.rpow_add_one (by norm_num : (1/2:ℝ) ≠ 0)]
    ring
  · unfold qatBytes
    exact_mod_cast mul_lt_mul_of_pos_left hB hn
  · unfold qatCeExcess
    have hreal : ((2 : ℝ) ^ B₁ : ℝ) < (2 : ℝ) ^ B₂ := by
      have h := Nat.pow_lt_pow_right (by norm_num : 1 < (2:ℕ)) hB
      exact_mod_cast h
    have hpos : (0:ℝ) < (2 : ℝ) ^ B₁ := by positivity
    have hpos2 : (0:ℝ) < (2 : ℝ) ^ B₂ := by positivity
    have hinv : ((2 : ℝ) ^ B₂ : ℝ)⁻¹ < ((2 : ℝ) ^ B₁ : ℝ)⁻¹ := (inv_lt_inv₀ hpos2 hpos).2 hreal
    have he1 : ((1 / 2 : ℝ) ^ B₁ : ℝ) = ((2 : ℝ) ^ B₁ : ℝ)⁻¹ := by
      rw [one_div_pow, inv_eq_one_div]
    have he2 : ((1 / 2 : ℝ) ^ B₂ : ℝ) = ((2 : ℝ) ^ B₂ : ℝ)⁻¹ := by
      rw [one_div_pow, inv_eq_one_div]
    rw [Real.rpow_natCast (1/2 : ℝ) B₂, Real.rpow_natCast (1/2 : ℝ) B₁, he1, he2]
    exact mul_lt_mul_of_pos_left hinv (by positivity)

end Hagi.Unified.IdealModel4
