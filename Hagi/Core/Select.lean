/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Core.Concat

set_option linter.style.header false

/-!
# Отбор листьев: когда ранжирование по отдельному CE помогает, а когда вредит

* `meanBound_greedy` — добавление новичка, чей отдельный CE не превосходит
  среднего по пулу, не повышает оценку среднего CE.
* `selection_hurts` — контрпример: листья `zB`, `zC` и партнёр `zA` над
  словарём из двух токенов, где
  `ceOneHot t₁ zB < ceOneHot t₁ zC` (отдельный CE у `zB` лучше), но
  `ceOneHot t₂ (ens zA zB) > ceOneHot t₂ (ens zA zC)`:
  ранжирование по отдельному CE может строго ухудшить ансамбль.
-/

open scoped Matrix

namespace Hagi.Core

namespace SelectionCounterexample

/-- Логиты листа над словарём из двух токенов: лист `a` задаётся парой
`(x, y)` его пар логитов на двух позициях; `t` — one-hot цель на
каждую позицию (`0` для позиции 1, `1` для позиции 2). Берём
*сбалансированные* цели (цель позиции 1 — токен 0, цель позиции 2 —
токен 1) — самая чистая постановка, в которой возможна
взаимодополняющая калибровка. -/
abbrev V := Fin 2

/-- Позиция 1: цель — токен 0. -/
abbrev t₁ : V := 0

/-- Позиция 2: цель — токен 1. -/
abbrev t₂ : V := 1

/-- Лист B: сильное расхождение (`±log 8`). -/
noncomputable def zB : V → ℝ := ![Real.log 8, -(Real.log 8)]

/-- Лист C: слабое расхождение (`±log 2`). -/
noncomputable def zC : V → ℝ := ![Real.log 2, -(Real.log 2)]

/-- Лист A: фиксированный лист-партнёр (`±log 2`). Совпадает с `zC` по значению
намеренно — в контрпримере партнёр равен одному из кандидатов; отдельное имя
фиксирует роль (партнёр), а не величину. -/
noncomputable def zA : V → ℝ := ![Real.log 2, -(Real.log 2)]

/-- Ансамбль из двух кандидатов (вектор логитов, слитый в отношении 1/2). -/
noncomputable def ens (z z' : V → ℝ) : V → ℝ := fun j => (z j + z' j) / 2

end SelectionCounterexample

section
open SelectionCounterexample

/-- Если `newcomer ≤ mean`, то `(N * mean + newcomer) / (N + 1)
≤ mean`: добавление новичка не повышает среднее. -/
theorem meanBound_greedy {N : ℕ} (mean newcomer : ℝ)
    (h : newcomer ≤ mean) :
    (N * mean + newcomer) / (N + 1) ≤ mean := by
  field_simp
  linarith

/-- Контрпример к отбору по отдельному CE: у `zB` строго лучше
отдельный CE, чем у `zC`, на позиции 1, однако ансамбль `zB` с
партнёром `zA` имеет строго худший CE, чем ансамбль `zC` с тем же
партнёром на позиции 2. -/
theorem selection_hurts :
    ceOneHot t₁ zB < ceOneHot t₁ zC ∧
    ceOneHot t₂ (ens zA zB) > ceOneHot t₂ (ens zA zC) := by
  constructor
  · -- standalone, position 1: CE(B) = log(65/64) < log(5/4) = CE(C)
    have hB : ceOneHot 0 zB = Real.log (65/64) := by
      have e1 : Real.exp (Real.log 8) = 8 := Real.exp_log (by norm_num)
      have e2 : Real.exp (-(Real.log 8)) = 1/8 := by
        rw [Real.exp_neg, e1]
        norm_num
      unfold ceOneHot lse zB
      simp only [Fin.isValue, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [e1, e2,
        ← Real.log_div (by norm_num : (8:ℝ) + 1/8 ≠ 0)
          (by norm_num)]
      congr 1
      norm_num
    have hC : ceOneHot 0 zC = Real.log (5/4) := by
      have e1 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
      have e2 : Real.exp (-(Real.log 2)) = 1/2 := by
        rw [Real.exp_neg, e1]
        norm_num
      unfold ceOneHot lse zC
      simp only [Fin.isValue, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [e1, e2,
        ← Real.log_div (by norm_num : (2:ℝ) + 1/2 ≠ 0)
          (by norm_num)]
      congr 1
      norm_num
    rw [hB, hC]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  · -- ensemble, position 2: CE(A,B) = log 17 > log 5 = CE(A,C)
    have h8 : (8:ℝ) ≠ 0 := by norm_num
    have h2 : (2:ℝ) ≠ 0 := by norm_num
    have h4 : (4:ℝ) ≠ 0 := by norm_num
    have h5 : (5:ℝ) ≠ 0 := by norm_num
    have e8 : Real.exp (Real.log 8) = 8 := Real.exp_log (by norm_num)
    have e2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
    have e4 : Real.exp (Real.log 4) = 4 := Real.exp_log (by norm_num)
    have e8n : Real.exp (-(Real.log 8)) = 1/8 := by
      rw [Real.exp_neg, e8]; norm_num
    have e2n : Real.exp (-(Real.log 2)) = 1/2 := by
      rw [Real.exp_neg, e2]; norm_num
    have e4n : Real.exp (-(Real.log 4)) = 1/4 := by
      rw [Real.exp_neg, e4]; norm_num
    -- midpoints: (log 2 + log 8)/2 = log 4 and friends
    have mABp : (Real.log 2 + Real.log 8) / 2 = Real.log 4 := by
      rw [← Real.log_mul h2 h8,
        show (2:ℝ) * 8 = 4^2 from by norm_num, Real.log_pow]
      norm_num
    have mABn : (-(Real.log 2) + -(Real.log 8)) / 2 = -(Real.log 4) := by
      have : (-(Real.log 2) + -(Real.log 8)) / 2
          = -((Real.log 2 + Real.log 8) / 2) := by ring
      rw [this, mABp]
    have mACp : (Real.log 2 + Real.log 2) / 2 = Real.log 2 := by
      rw [← Real.log_mul h2 h2,
        show (2:ℝ) * 2 = 2^2 from by norm_num, Real.log_pow]
      norm_num
    have mACn : (-(Real.log 2) + -(Real.log 2)) / 2 = -(Real.log 2) := by
      have : (-(Real.log 2) + -(Real.log 2)) / 2
          = -((Real.log 2 + Real.log 2) / 2) := by ring
      rw [this, mACp]
    have hAB : ceOneHot 1 (ens zA zB) = Real.log 17 := by
      have c0 : (ens zA zB) 0 = Real.log 4 := by
        change (zA 0 + zB 0) / 2 = Real.log 4
        simp only [zA, zB, Matrix.cons_val_zero]
        exact mABp
      have c1 : (ens zA zB) 1 = -(Real.log 4) := by
        change (zA 1 + zB 1) / 2 = -(Real.log 4)
        simp only [zA, zB, Matrix.cons_val_one]
        exact mABn
      unfold ceOneHot lse
      simp only [Fin.isValue, Fin.sum_univ_two]
      rw [c0, c1]
      simp only [e4, e4n]
      have h174 : (4:ℝ) + 1/4 = 17/4 := by norm_num
      rw [h174, Real.log_div (by norm_num : (17:ℝ) ≠ 0) h4]
      linarith
    have hAC : ceOneHot 1 (ens zA zC) = Real.log 5 := by
      have c0 : (ens zA zC) 0 = Real.log 2 := by
        change (zA 0 + zC 0) / 2 = Real.log 2
        simp only [zA, zC, Matrix.cons_val_zero]
        exact mACp
      have c1 : (ens zA zC) 1 = -(Real.log 2) := by
        change (zA 1 + zC 1) / 2 = -(Real.log 2)
        simp only [zA, zC, Matrix.cons_val_one]
        exact mACn
      unfold ceOneHot lse
      simp only [Fin.isValue, Fin.sum_univ_two]
      rw [c0, c1]
      simp only [e2, e2n]
      have h252 : (2:ℝ) + 1/2 = 5/2 := by norm_num
      rw [h252, Real.log_div (by norm_num : (5:ℝ) ≠ 0) h2]
      linarith
    rw [hAB, hAC]
    exact Real.log_lt_log (by norm_num) (by norm_num)

end

end Hagi.Core
