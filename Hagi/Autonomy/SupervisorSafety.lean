/-
Copyright (c) 2026 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/
import Mathlib.Tactic
/-!
# троичное сжатие по Чинчилле — закон масштабирования по ёмкости

Источники: закон Чинчиллы L = E + A/N^alpha + B/D^beta;
Источники: закон Чинчиллы L = E + A/N^alpha + B/D^beta;
2609.36437 (разделение по битовой чувствительности: веса выдерживают меньше
битов, активациям нужно 12-14 бит — член при b
отдельный), 2607.14630 (1.125 бита на вес при бинаризации),
2610.00983 (разброс потери реконструкции 10^4x).

Модель: параметрический член потери масштабируется на
информационную ёмкость на вес b: A/(b*N)^alpha.

Теоремы:

* `capacity_member_mono` — при ФИКСИРОВАННОМ числе параметров
член ёмкости строго убывает с ростом b.
* `ternary_beats_binary` — в конкретном виде: троичная ёмкость
b = log2(3) превосходит бинарную b = 1 в параметрическом члене.

Честная граница: полный сдвиг к оптимуму по вычислениям
(перебалансировка N*/D* при фиксированном бюджете) требует совместных
условий первого порядка с эмпирическими константами A, B, alpha, beta
(данные h_emp, вне области Lean); здесь точное утверждение —
сравнение членов ёмкости.
-/

namespace Hagi.Data

/-- The capacity-scaled parameter member of the Chinchilla
law: A / (b * N)^alpha. -/
noncomputable def capMember (A b N alpha : ℝ) : ℝ :=
  A / (b * N)^alpha

/-- Монотонность по ёмкости: при фиксированном числе
параметров параметрический член строго убывает с ростом
ёмкости на вес b. -/
theorem capacity_member_mono (A N alpha b1 b2 : ℝ)
    (hA : 0 < A) (hN : 0 < N) (halpha : 0 < alpha)
    (hb1 : 0 < b1) (hb2 : 0 < b2) (h12 : b1 < b2) :
    capMember A b2 N alpha < capMember A b1 N alpha := by
  unfold capMember
  have hkey : (b1 * N)^alpha < (b2 * N)^alpha :=
    Real.rpow_lt_rpow (by positivity)
      (mul_lt_mul_of_pos_right h12 hN) halpha
  have hpow1 : 0 < (b1 * N)^alpha := by positivity
  have hpow2 : 0 < (b2 * N)^alpha := by positivity
  rw [div_lt_div_iff₀ hpow2 hpow1]
  exact mul_lt_mul_of_pos_left hkey hA

/-- Instantiated: ternary capacity b = log2(3) beats
binary b = 1 in the parameter term. -/
theorem ternary_beats_binary (A N alpha : ℝ)
    (hA : 0 < A) (hN : 0 < N) (halpha : 0 < alpha) :
    capMember A (Real.log 3 / Real.log 2) N alpha
      < capMember A 1 N alpha := by
  apply capacity_member_mono A N alpha _ _
    hA hN halpha (by norm_num) (by positivity)
  have h2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [one_lt_div h2]
  exact Real.log_lt_log (by norm_num : (0:ℝ) < 2)
    (by norm_num)

end Hagi.Data
set_option linter.style.header false

/-!
# Безопасность супервизора — модель решений

У запуска есть идентичность (`RunId`); супервизор испускает события
(`SupEv`). История корректна (`ValidHist`) тогда и только тогда, когда каждое
восстановление соответствует более ранней контрольной точке той же
идентичности с монотонным временем, и каждое прекращение следует за контрольной точкой.

`no_restore_without_checkpoint`: в корректной истории каждое
восстановление имеет парную более раннюю контрольную точку той же
идентичности с `t' <= t`.
-/

namespace Hagi.Autonomy

/-- Идентичность запуска: метод, seed, конфигурация и данные должны
совпадать для безопасного восстановления. -/
structure RunId where
  method : String
  seed : Nat
  config : String
  data : String

/-- События супервизора. -/
inductive SupEv
  | checkpoint (t : Nat) (id : RunId)
  | restore (t : Nat) (id : RunId)
  | kill (t : Nat)
  | crash (t : Nat)

/-- Один допустимый шаг: восстановление (или прекращение) соответствует
более ранней контрольной точке той же идентичности с монотонным
временем. -/
def admissibleIn (e : SupEv) (past : List SupEv) : Prop :=
  match e with
  | SupEv.restore t id =>
      ∃ t', (SupEv.checkpoint t' id ∈ past) ∧ t' ≤ t
  | SupEv.kill t =>
      ∃ t', ∃ id', (SupEv.checkpoint t' id' ∈ past) ∧ t' ≤ t
  | _ => True

/-- Корректные истории, построенные добавлением допустимых событий
(индуктивный предикат). -/
inductive ValidHist : List SupEv → Prop
  | nil : ValidHist []
  | snoc (h : List SupEv) (e : SupEv)
      (hv : ValidHist h) (ha : admissibleIn e h) :
      ValidHist (h ++ [e])

/-- В корректной истории каждое событие восстановления `restore t id`
имеет парный более ранний `checkpoint t' id` с `t' <= t`. -/
theorem no_restore_without_checkpoint (h : List SupEv)
    (hv : ValidHist h) (t : Nat) (id : RunId)
    (hmem : SupEv.restore t id ∈ h) :
    ∃ t', (SupEv.checkpoint t' id ∈ h) ∧ t' ≤ t := by
  induction hv with
  | nil => simp at hmem
  | snoc h e _ ha ih =>
      rcases List.mem_append.mp hmem with hin | hin'
      · obtain ⟨t0, h0, hle⟩ := ih hin
        exact ⟨t0, List.mem_append.mpr (Or.inl h0), hle⟩
      · cases e with
      | restore t1 id1 =>
          simp only [List.mem_singleton] at hin'
          injection hin' with eid ett
          subst eid
          subst ett
          obtain ⟨t0, h0, hle⟩ := ha
          exact ⟨t0, List.mem_append.mpr (Or.inl h0), hle⟩
      | checkpoint t1 id1 =>
          simp only [List.mem_singleton] at hin'
          exact SupEv.noConfusion hin'
      | kill t1 =>
          simp only [List.mem_singleton] at hin'
          exact SupEv.noConfusion hin'
      | crash t1 =>
          simp only [List.mem_singleton] at hin'
          exact SupEv.noConfusion hin'

end Hagi.Autonomy

