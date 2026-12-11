/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Core.Ambig

set_option linter.style.header false

/-!
# Grow — certified-gain criterion for the GROW trigger

Граница среднего CE пула (через `ensemble_ce_le_mean_general`)
улучшается ровно на `certifiedGain N M c = (M − c)/(N + 1)`, когда лист
с отдельным CE `c` добавляется в пул из `N` листьев
со средним `M`.

* `newBound`: новая граница равна `(N·M + c)/(N+1) = M − certifiedGain`;
* `certifiedGain_monotone`: меньшее `c` даёт не меньший
  сертифицированный выигрыш;
* `grow_epsilon_stop`: если наименьший кандидат по CE сертифицирует
  выигрыш ниже `ε`, то сертифицирует каждый кандидат;
* `certifiedGain_positive`: из `c < M` следует строго положительный
  выигрыш и строго меньшая граница;
* `pl_stop_certificate`: из посылки PL `μ(Lw − L*) ≤ gnorm²/2`
  следует `Lw − L* ≤ gnorm²/(2μ)`.

Примечание: ранжирование по границе сертифицировано, но фактический
объединённый CE — не граница (`selection_hurts` показывает, что ранжирование
ансамбля может перевернуться); сходимость к оптимуму не утверждается.
-/

namespace Hagi.Growth

section Grow

variable {k : Type*} [Fintype k] [Nonempty k]

/-- `certifiedGain N M c = (M − c)/(N + 1)`: улучшение границы
среднего CE, когда лист с CE `c` присоединяется к пулу из `N` листьев
со средним `M`; положительно тогда и только тогда, когда `c < M`. -/
noncomputable def certifiedGain (N : ℕ) (M c : ℝ) : ℝ :=
  (M - c) / (N + 1)

/-- `(N * M + c) / (N + 1) = M - certifiedGain N M c`. -/
theorem newBound (N : ℕ) (M c : ℝ) :
    (N * M + c) / (N + 1) = M - certifiedGain N M c := by
  unfold certifiedGain
  field_simp
  ring

/-- Если `c' ≤ c`, то `certifiedGain N M c' ≥ certifiedGain N M c`.
(Верно только для границы; ранжирование по фактическому
объединённому CE может перевернуться — см. `Hagi.selection_hurts`.) -/
theorem certifiedGain_monotone (N : ℕ) (M c c' : ℝ) (h : c' ≤ c) :
    certifiedGain N M c' ≥ certifiedGain N M c := by
  have hN : (0:ℝ) < (N:ℝ) + 1 := by
    exact_mod_cast Nat.succ_pos N
  have hkey : (M - c') / ((N:ℝ) + 1) ≥ (M - c) / ((N:ℝ) + 1) := by
    have h3 : (0:ℝ) ≤ ((M - c') - (M - c)) / ((N:ℝ) + 1) :=
      div_nonneg (by linarith) (le_of_lt hN)
    have h4 : (M - c') / ((N:ℝ) + 1) - (M - c) / ((N:ℝ) + 1)
        = ((M - c') - (M - c)) / ((N:ℝ) + 1) := by
      field_simp
    linarith
  unfold certifiedGain
  norm_num
  exact_mod_cast hkey

/-- Если `cstar ≤ c` и `certifiedGain N M cstar < ε`, то
`certifiedGain N M c < ε`. -/
theorem grow_epsilon_stop {N : ℕ} {M ε : ℝ}
    (cstar c : ℝ)
    (hbest : cstar ≤ c)
    (hstop : certifiedGain N M cstar < ε) :
    certifiedGain N M c < ε := by
  have h1 : certifiedGain N M c ≤ certifiedGain N M cstar :=
    certifiedGain_monotone N M c cstar hbest
  linarith

/-- Если `c < M`, то `0 < certifiedGain N M c` и
`M - certifiedGain N M c < M`. -/
theorem certifiedGain_positive (N : ℕ) (M c : ℝ) (h : c < M) :
    0 < certifiedGain N M c ∧
      M - certifiedGain N M c < M := by
  have hN : (0:ℝ) < (N:ℝ) + 1 := by
    exact_mod_cast Nat.succ_pos N
  have hpos : 0 < certifiedGain N M c := by
    unfold certifiedGain
    exact div_pos (by linarith) hN
  constructor
  · exact hpos
  · unfold certifiedGain
    have hnum : (0:ℝ) < (M - c) / ((N:ℝ) + 1) :=
      div_pos (by linarith) hN
    linarith

end Grow

/-- Если `0 < μ` и `μ * (Lw − Lstar) ≤ gnorm ^ 2 / 2`, то
`Lw − Lstar ≤ gnorm ^ 2 / (2 * μ)`. -/
theorem pl_stop_certificate (Lw Lstar mu gnorm : ℝ)
    (hmu : 0 < mu)
    (h_emp_pl : mu * (Lw - Lstar) ≤ gnorm ^ 2 / 2) :
    Lw - Lstar ≤ gnorm ^ 2 / (2 * mu) := by
  rw [le_div_iff₀ (by linarith : (0:ℝ) < 2 * mu)]
  nlinarith [h_emp_pl]

/-- Каноническая квадратичная PL-модель: для `E(w)=μ(w−a)²/2`
и `L*=E(a)=0` PL-неравенство выполняется ТОЧНО на каждом `w`,
поэтому общий `pl_stop_certificate` применяется без `h_emp_pl`. -/
theorem pl_stop_certificate_quadratic (a w mu : ℝ) (hmu : 0 < mu) :
    mu / 2 * (w - a) ^ 2 ≤ (mu * (w - a)) ^ 2 / (2 * mu) := by
  have hpl : mu * (mu / 2 * (w - a) ^ 2 - 0)
      ≤ (mu * (w - a)) ^ 2 / 2 := by
    ring_nf
    exact le_rfl
  have h := pl_stop_certificate (mu / 2 * (w - a) ^ 2) 0 mu
    (mu * (w - a)) hmu hpl
  simpa using h

end Hagi.Growth

namespace Hagi

end Hagi
