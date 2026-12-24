/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic
/-!
# Бюджетные тождества: геометрическое убывание, якорная рекуррентность, оптимальный батч

Точные тождества сравнения «слияние vs с нуля» при равном бюджете и закон
оптимального батча. Все эмпирические константы остаются явными посылками.

- `aitken_exact`, `aitken_consistency`: для L_i = L* + d·c^i оценки Эйткена
  точны и согласованы при любом сдвиге окна — измеренное расхождение
  опровергает геометрическую модель.
- `budget_gap_sign_const`, `headstart_pays_iff`, `head_start_timeshift`:
  знак разности двух кривых постоянен; выигрыш слияния — это сдвиг по времени.
- `anchor_recurrence`: D_{t+1} ≤ (1−γ)D_t + ρs ⇒ D_t ≤ (1−γ)^t·D₀ + ρs/γ.
- `amgm_batch_bound`, `amgm_equality`, `amgm_uniqueness`, `batch_T_min`:
  закон AM-GM для батча, равенство ровно при B*² = B_n·t₀/c.

Честная граница: предполагается геометрическое (PL) убывание; расписание WSD
нарушает его по построению, поэтому `aitken_consistency` — обязательный
предтест.
-/
open Real

namespace Hagi.Budget

section EqualBudget

/-- Точность Эйткена: для L_i = L* + d·c^i при
d ≠ 0, c ≠ 1 трёхточечные оценки величин L* и c
точны. -/
theorem aitken_exact (Lstar d c L0 L1 L2 : ℝ)
    (h0 : L0 = Lstar + d) (h1 : L1 = Lstar + d * c)
    (h2 : L2 = Lstar + d * c^2) (hd : d ≠ 0) (hc : c ≠ 1) :
    (L0 * L2 - L1^2) / (L0 + L2 - 2*L1) = Lstar
      ∧ (L2 - L1) / (L1 - L0) = c := by
  constructor
  · rw [h0, h1, h2]
    have hz : Lstar + d + (Lstar + d * c^2) - 2*(Lstar + d * c)
        = d * (1 - c)^2 := by ring
    rw [hz]
    field_simp
    nlinarith [sq_nonneg (Lstar - Lstar * c), sq_nonneg (d * c - d)]
  · rw [h0, h1, h2]
    have hz2 : Lstar + d * c - (Lstar + d) = d * (c - 1) := by ring
    have hz3 : Lstar + d * c^2 - (Lstar + d * c) = d * c * (c - 1) := by ring
    rw [hz2, hz3]
    have hdc : d * (c - 1) ≠ 0 := by
      intro hcon
      rcases mul_eq_zero.mp hcon with h' | h'
      · exact absurd h' hd
      · exact absurd (sub_eq_zero.mp h') hc
    field_simp

/-- Согласованность окон Эйткена: на истинной
геометрической траектории оценка c
(L_{n+2}−L_{n+1})/(L_{n+1}−L_n) равна c в каждом окне —
измеренное расхождение опровергает геометрическую модель (расписание WSD
нарушает её по построению). -/
theorem aitken_consistency (Lstar d c : ℝ)
    (L : ℕ → ℝ) (hL : ∀ i, L i = Lstar + d * c^(i:ℕ))
    (hdne : d ≠ 0) (hcne : c ≠ 0) (hc1 : c ≠ 1) :
    ∀ k : ℕ, (L (k+2) - L (k+1)) / (L (k+1) - L k) = c := by
  intro k
  rw [hL (k+2), hL (k+1), hL k]
  have e1 : Lstar + d * c^((k+2:ℕ)) - (Lstar + d * c^((k+1:ℕ)))
      = d * c^(k:ℕ) * (c - 1) * c := by
    have h1 : (k+2:ℕ) = (k:ℕ) + 2 := by omega
    have h2 : (k+1:ℕ) = (k:ℕ) + 1 := by omega
    rw [h1, h2, pow_add, pow_add, pow_two, pow_one]
    ring
  have e2 : Lstar + d * c^((k+1:ℕ)) - (Lstar + d * c^(k:ℕ))
      = d * c^(k:ℕ) * (c - 1) := by
    have h2 : (k+1:ℕ) = (k:ℕ) + 1 := by omega
    rw [h2, pow_add, pow_one]
    ring
  rw [e1, e2]
  have hdenom : d * c^(k:ℕ) * (c - 1) ≠ 0 := by
    intro hcon
    rcases mul_eq_zero.mp hcon with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact absurd h'' hdne
      · exact absurd h'' (pow_ne_zero k hcne)
    · exact absurd (sub_eq_zero.mp h') hc1
  rw [show d * c^(k:ℕ) * (c - 1) * c = c * (d * c^(k:ℕ) * (c - 1)) from by ring]
  field_simp

/-- Знак бюджетного разрыва постоянен по C при равных скоростях: в модели двух
экспонент с равными скоростями затухания знак L_m − L_s ПОСТОЯНЕН по C:
всё сравнение бюджетов сводится к сравнению констант
d_m·exp(−u·C₀) < d_s. -/
theorem budget_gap_sign_const (dM dS u C C0 : ℝ)
    (_hdM : 0 < dM) (_hdS : 0 < dS) :
    dM * Real.exp (u * (C - C0)) < dS * Real.exp (u * C)
      ↔ dM * Real.exp (-(u * C0)) < dS := by
  have hpos : (0:ℝ) < Real.exp (u * C) := Real.exp_pos _
  have hsplit : dM * Real.exp (u * (C - C0))
      = (dM * Real.exp (-(u * C0))) * Real.exp (u * C) := by
    have h1 : Real.exp (u * (C - C0)) = Real.exp (-(u * C0)) * Real.exp (u * C) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h1, mul_assoc]
  rw [hsplit]
  exact mul_lt_mul_iff_of_pos_right hpos



/-- Двусторонняя точка безубыточности: при преимуществе старта слитого пула
d_M < d_S, скорости сжатия c ∈ (0,1), скорости κ на шаг и
стоимости листовых вычислений C₀ слитая траектория выигрывает у обучения с нуля
за вычетом стоимости листа **тогда и только тогда**, когда C₀ < κ·ln(d_S/d_M)/ln(1/c).
Показатель равен −C₀/κ (листовые вычисления *расходуются* из бюджета), поэтому бюджет
безубыточности положителен. -/
theorem headstart_pays_iff (dM dS c kappa C0 : ℝ)
    (hdM : 0 < dM) (hdS : 0 < dS) (hdSdM : dM < dS) (hc : 0 < c) (hc1 : c < 1)
    (hk : 0 < kappa) :
    dM * c^(-(C0 / kappa)) < dS ↔ C0 < (Real.log (dS / dM) / Real.log (1/c)) * kappa := by
  have hsum : Real.log c + Real.log (1/c) = 0 := by
    have hcne : c ≠ 0 := ne_of_gt hc
    have h2 : Real.log (1/c) = Real.log 1 - Real.log c := Real.log_div (one_ne_zero) hcne
    rw [h2, Real.log_one, zero_sub]; ring
  have hlnc : Real.log c < 0 := by
    have h1 : Real.log c < Real.log 1 := Real.log_lt_log hc (by linarith : c < (1:ℝ))
    rw [Real.log_one] at h1; exact h1
  have hln1c : 0 < Real.log (1/c) := by linarith
  have hB : 0 < Real.log (dS / dM) :=
    Real.log_pos ((one_lt_div hdM).mpr hdSdM)
  -- ядро: c^{−t} < dS/dM ↔ t·ln(1/c) < B  [логарифм монотонен, в обе стороны через контрапозицию]
  have key : c^(-(C0/kappa)) < dS / dM ↔ C0/kappa * Real.log (1/c) < Real.log (dS/dM) := by
    constructor
    · intro h
      have := Real.log_lt_log (Real.rpow_pos_of_pos hc _) h
      rw [Real.log_rpow hc] at this
      rw [show -(C0/kappa) * Real.log c = C0/kappa * Real.log (1/c) from by
      have h0 : -(C0/kappa) * Real.log c + C0/kappa * Real.log c = 0 := by ring
      have h1 : C0/kappa * Real.log c + C0/kappa * Real.log (1/c) = 0 := by
        have := hsum; nlinarith [hsum]
      linarith] at this
      exact this
    · intro h
      by_contra hcon
      push Not at hcon
      have hge : Real.log (dS/dM) ≤ Real.log (c^(-(C0/kappa))) :=
        Real.log_le_log (by positivity) hcon
      rw [Real.log_rpow hc] at hge
      rw [show -(C0/kappa) * Real.log c = C0/kappa * Real.log (1/c) from by
      have h0 : -(C0/kappa) * Real.log c + C0/kappa * Real.log c = 0 := by ring
      have h1 : C0/kappa * Real.log c + C0/kappa * Real.log (1/c) = 0 := by
        have := hsum; nlinarith [hsum]
      linarith] at hge
      linarith
  constructor
  · intro h
    have h1 : c^(-(C0/kappa)) < dS / dM := by
      rw [lt_div_iff₀ hdM]
      linarith
    have h2 := (key.mp h1)
    -- h2: (C0/κ)·L < B  ⟹ C0 < κ·B/L
    -- goal: C0 < (B/L)·κ; have h2: (C0/κ)·L < B; L>0, κ>0
    have hrew : Real.log (dS/dM) / Real.log (1/c) * kappa
        = Real.log (dS/dM) * kappa / Real.log (1/c) := by
      rw [div_mul_eq_mul_div]
    rw [hrew, lt_div_iff₀ hln1c]
    -- теперь: C0*L < B*κ; из h2: (C0/κ)·L < B умножаем на κ
    have hkey : C0 / kappa * Real.log (1/c) * kappa = C0 * Real.log (1/c) := by
      rw [div_mul_eq_mul_div]
      rw [show C0 * Real.log (1/c) / kappa * kappa = C0 * Real.log (1/c) from by
        field_simp]
    nlinarith [h2, hkey]
  · intro h
    -- C0 < κ·B/L ⟹ (C0/κ)·L < B
    have h2 : C0/kappa * Real.log (1/c) < Real.log (dS/dM) := by
      have h3 : C0 * Real.log (1/c) < Real.log (dS/dM) * kappa := by
        have h5 : C0 * Real.log (1/c)
            < (Real.log (dS/dM) / Real.log (1/c) * kappa) * Real.log (1/c) :=
          mul_lt_mul_of_pos_right h hln1c
        rw [div_mul_eq_mul_div] at h5
        rw [show Real.log (dS/dM) * kappa / Real.log (1/c) * Real.log (1/c)
            = Real.log (dS/dM) * kappa from by field_simp] at h5
        exact h5
      have hkey : C0 / kappa * Real.log (1/c) * kappa = C0 * Real.log (1/c) := by
        rw [div_mul_eq_mul_div]
        rw [show C0 * Real.log (1/c) / kappa * kappa = C0 * Real.log (1/c) from by
          field_simp]
      nlinarith [h3, hkey]
    have h1 := key.mpr h2
    have h3 : c^(-(C0/kappa)) * dM < dS := (lt_div_iff₀ hdM).mp h1
    linarith

end EqualBudget

end Hagi.Budget
namespace Hagi.Budget

section AnchorRecurrence

/-- **Рекуррентность дрейфа якоря**: D_{t+1} ≤ (1−γ)D_t + ρs при
0 < γ ≤ 1 влечёт D_t ≤ (1−γ)^t·D₀ + ρs/γ. Стационарная оценка ρs/γ
— это предел при t → ∞; критерий частоты якоря s ≤ γε/ρ применяется, когда
(1−γ)^t·D₀ затухло ниже запаса. -/
theorem anchor_recurrence {D : ℕ → ℝ} (gamma rho s : ℝ)
    (hg : 0 < gamma) (hgle : gamma ≤ 1) (hrho : 0 ≤ rho) (hs : 0 ≤ s)
    (hstep : ∀ t, D (t+1) ≤ (1 - gamma) * D t + rho * s) :
    ∀ t, D t ≤ (1 - gamma)^t * D 0 + rho * s / gamma := by
  have hdiv : 0 ≤ rho * s / gamma := by positivity
  intro t
  induction t with
  | zero =>
      have hz : (1 - gamma) ^ 0 = 1 := pow_zero _
      rw [hz, one_mul]
      linarith
  | succ t ih =>
      have hm : 0 ≤ (1 - gamma) := by linarith
      have hmul := mul_le_mul_of_nonneg_left ih hm
      have h1 := hstep t
      have hpow : (1 - gamma) ^ (t + 1) = (1 - gamma) * (1 - gamma) ^ t :=
        pow_succ' (1 - gamma) t
      have hg0 : gamma ≠ 0 := by linarith
      have hkey : (1 - gamma) * (rho * s / gamma) + rho * s = rho * s / gamma := by
        field_simp
        ring
      have hsplit : (1 - gamma) * ((1 - gamma) ^ t * D 0 + rho * s / gamma) + rho * s
          = (1 - gamma) ^ (t + 1) * D 0 + rho * s / gamma := by
        rw [hpow, mul_add]
        linarith [hkey]
      calc D (t + 1) ≤ (1 - gamma) * D t + rho * s := h1
        _ ≤ (1 - gamma) * ((1 - gamma) ^ t * D 0 + rho * s / gamma) + rho * s := by linarith
        _ = (1 - gamma) ^ (t + 1) * D 0 + rho * s / gamma := hsplit

end AnchorRecurrence

section BatchOpt

/-- **Оценка батча по AM-GM**: cB + B_n·t₀/B ≥
2√(c·B_n·t₀) при B > 0 — ядро закона оптимального батча
T(B) = S_min(1 + B_n/B)(t₀ + cB): раскрывая,
T(B)/S_min = t₀ + c·B_n + (cB + B_n·t₀/B), оценка AM-GM
даёт РАВНОМЕРНУЮ нижнюю оценку с равенством ровно при
B* = √(B_n·t₀/c) (где cB = B_n·t₀/B) — единственный оптимум,
вычислимый из измеренного критического батча B_n и модели
пропускной способности (t₀, c). -/
theorem amgm_batch_bound (Bn t0 c B : ℝ)
    (hBn : 0 ≤ Bn) (ht0 : 0 ≤ t0) (hc : 0 ≤ c) (hB : 0 < B) :
    2 * Real.sqrt (c * Bn * t0) ≤ c * B + Bn * t0 / B := by
  have h2 : (Real.sqrt (c * B))^2 = c * B := Real.sq_sqrt (mul_nonneg hc hB.le)
  have h3 : (Real.sqrt (Bn * t0 / B))^2 = Bn * t0 / B :=
    Real.sq_sqrt (div_nonneg (mul_nonneg hBn ht0) hB.le)
  have h4 : Real.sqrt (c * B) * Real.sqrt (Bn * t0 / B)
      = Real.sqrt (c * Bn * t0) := by
    have hd : 0 ≤ Bn * t0 / B := div_nonneg (mul_nonneg hBn ht0) hB.le
    have hrw := Real.sqrt_mul' (c * B) hd
    have heq : c * B * (Bn * t0 / B) = c * Bn * t0 := by
      field_simp
    rw [heq] at hrw
    exact hrw.symm
  have h1 : 0 ≤ (Real.sqrt (c * B) - Real.sqrt (Bn * t0 / B))^2 := sq_nonneg _
  have hexp : (Real.sqrt (c * B) - Real.sqrt (Bn * t0 / B))^2
      = c * B + Bn * t0 / B - 2 * Real.sqrt (c * Bn * t0) := by
    have hev : ∀ u v : ℝ, (u - v)^2 = u^2 - 2*u*v + v^2 := by
      intro u v
      ring
    rw [hev, h2, h3]
    have huv : Real.sqrt (c * B) * Real.sqrt (Bn * t0 / B) = Real.sqrt (c * Bn * t0) := h4
    linarith [huv]
  rw [hexp] at h1
  linarith

end BatchOpt

section TimeShift

/-- **Преимущество старта слияния как сдвиг по времени**: при геометрическом затухании
L−L* = Δ·c^t (Δs > Δm > 0, 0 < c < 1), Lm(t+k) = Ls(t), коль скоро
dm·c^k = ds, т.е. k = ln(Δs/Δm)/ln(c): слияние покупает k
эквивалентных обучению с нуля шагов в каждой точке траектории. -/
theorem head_start_timeshift (Lm Ls Lstar : ℝ → ℝ) (dm ds c : ℝ) (k t : ℝ)
    (hcm : ∀ s, Lm s - Lstar s = dm * c^s)
    (hcs : ∀ s, Ls s - Lstar s = ds * c^s)
    (hshift : dm * c^k = ds) (hc : 0 < c) :
    Lm (t + k) - Lstar (t + k) = Ls t - Lstar t := by
  rw [hcm (t + k), hcs t, ← hshift, Real.rpow_add hc t k, mul_comm]
  ring

end TimeShift

section BatchExact

/-- **Случай равенства AM-GM**: при B*² = B_n·t₀/c оценка AM-GM
точна. -/
theorem amgm_equality (Bn t0 c B : ℝ) (hBn : 0 < Bn) (ht0 : 0 < t0)
    (hc : 0 < c) (hB : 0 < B) (hBstar : B^2 = Bn * t0 / c) :
    c * B + Bn * t0 / B = 2 * Real.sqrt (c * Bn * t0) := by
  have hcross : c * B^2 = Bn * t0 := by
    rw [hBstar]
    field_simp
  have hBc : 0 ≤ c * B := le_of_lt (by positivity : 0 < c * B)
  have hsq : c * Bn * t0 = (c * B) * (c * B) := by
    nlinarith [hcross]
  have hsqrt : Real.sqrt (c * Bn * t0) = c * B := by
    rw [hsq, Real.sqrt_mul_self hBc]
  rw [hsqrt]
  have hdiv : Bn * t0 / B = c * B := by
    field_simp
    linarith [hcross]
  rw [hdiv]
  ring

/-- **Единственность AM-GM**: равенство в оценке батча по AM-GM влечёт
B² = B_n·t₀/c. -/
theorem amgm_uniqueness (Bn t0 c B : ℝ) (hc : 0 < c) (hB : 0 < B)
    (hBn : 0 ≤ Bn) (ht0 : 0 ≤ t0)
    (heq : c * B + Bn * t0 / B = 2 * Real.sqrt (c * Bn * t0)) :
    B^2 = Bn * t0 / c := by
  have h1 : 0 ≤ (Real.sqrt (c * B) - Real.sqrt (Bn * t0 / B))^2 := sq_nonneg _
  have h2 : (Real.sqrt (c * B))^2 = c * B := Real.sq_sqrt (by positivity)
  have h3 : (Real.sqrt (Bn * t0 / B))^2 = Bn * t0 / B :=
    Real.sq_sqrt (by positivity)
  have h4 : Real.sqrt (c * B) * Real.sqrt (Bn * t0 / B)
      = Real.sqrt (c * B * (Bn * t0 / B)) := by
    rw [← Real.sqrt_mul' (c * B) (by positivity : 0 ≤ Bn * t0 / B)]
  have hexp : (Real.sqrt (c * B) - Real.sqrt (Bn * t0 / B))^2
      = c * B + Bn * t0 / B - 2 * Real.sqrt (c * B * (Bn * t0 / B)) := by
    have hev : ∀ u v : ℝ, (u - v)^2 = u^2 - 2*u*v + v^2 := by intro u v; ring
    rw [hev, h2, h3, ← h4]
    ring
  have hcB : c * B * (Bn * t0 / B) = c * Bn * t0 := by
    field_simp
  rw [heq, hcB] at hexp
  have hzero : (Real.sqrt (c * B) - Real.sqrt (Bn * t0 / B))^2 = 0 := by
    rw [hexp]
    ring
  have hsq0 : Real.sqrt (c * B) - Real.sqrt (Bn * t0 / B) = 0 := by
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hzero
  rw [sub_eq_zero] at hsq0
  have h5 : (Real.sqrt (c * B))^2 = (Real.sqrt (Bn * t0 / B))^2 := by
    rw [hsq0]
  rw [Real.sq_sqrt (by positivity : 0 ≤ c * B),
    Real.sq_sqrt (by positivity : 0 ≤ Bn * t0 / B)] at h5
  have hmulB : (c * B) * B = (Bn * t0 / B) * B := by
    rw [h5]
  have hgoal : B^2 * c = Bn * t0 := by
    have hBne : B ≠ 0 := by
      have := hB
      exact fun h => by subst h; exact absurd this (by norm_num)
    rw [show B^2 * c = (c * B) * B from by ring, hmulB, div_mul_cancel₀ _ hBne]
  field_simp
  linarith

/-- **Минимум пропускной способности батча**: T(B) = (1 + B_n/B)(t₀ + cB) ≥
t₀ + c·B_n + 2√(c·B_n·t₀) равномерно по B > 0 с равенством ровно при
B = B* = √(B_n·t₀/c). -/
theorem batch_T_min (S Bn t0 c B : ℝ) (_hS : 0 < S) (hBn : 0 ≤ Bn)
    (ht0 : 0 ≤ t0) (hc : 0 ≤ c) (hB : 0 < B) :
    (1 + Bn / B) * (t0 + c * B)
      ≥ t0 + c * Bn + 2 * Real.sqrt (c * Bn * t0) := by
  have hAG : 2 * Real.sqrt (c * Bn * t0) ≤ c * B + Bn * t0 / B :=
    amgm_batch_bound Bn t0 c B hBn ht0 hc hB
  have hexp : (1 + Bn / B) * (t0 + c * B)
      = t0 + c * Bn + (c * B + Bn * t0 / B) := by
    field_simp
    ring
  rw [hexp]
  linarith

end BatchExact

end Hagi.Budget
