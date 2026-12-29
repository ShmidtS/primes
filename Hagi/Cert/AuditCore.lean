/-
Copyright (c) 2026 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/
import Mathlib.Tactic

/-!
# AuditCore: **данные** реестра аудита, вынесенные ниже Contracts

Здесь только структуры протокола (`AuditStream`, `AuditLedger`) и их поля-инварианты — без теорем,
которые требуют `Contracts/GatePipeline`. Вынесено из `Contracts/AuditLedger.lean`, чтобы
`Learning/ContinualForgetting` (слой `4`) мог пользоваться типом реестра, не поднимая зависимость до
слоя `7` (`docs/PRIORITY-FIXES.md`, фаза P0 рефакторинга: `LAYER_EXCEPTIONS → 0`).

Инварианты полей — часть типа, поэтому они остаются здесь вместе с данными: `streamsDisjoint`,
`spentNonneg`, `spentTotal`, `finalIsolated`. Теоремы протокола (мост к концентрации) остаются в
`Hagi.Contracts.AuditLedger`.
-/

open Finset

namespace Hagi.Cert.AuditCore

/-! ## Срезы тестов -/

/-- Один поток аудита: полуинтервал [lo, hi) индексов образцов с
курсором (все индексы ниже курсора потреблены). Соответствует
disjoint audit cursor одного потока проверок Python-протокола
(proposal-independent slice: срез задаётся ТОЛЬКО интервалом
индексов, никак свойствами кандидата). -/
structure AuditStream where
  /-- Нижняя граница среза (включительно). -/
  lo : ℕ
  /-- Верхняя граница среза (исключительно). -/
  hi : ℕ
  /-- Позиция курсора: индексы < cursor потреблены. -/
  cursor : ℕ
  /-- Курсор не левее среза (поле-инвариант). -/
  lo_le_cursor : lo ≤ cursor
  /-- Курсор не правее среза (поле-инвариант). -/
  cursor_le_hi : cursor ≤ hi

/-! ## Реестр аудита -/

variable {σ : Type} [Fintype σ] [DecidableEq σ] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Реестр аудита — машина состояний протокола над срезами тестов.
Поля-инварианты (streamsDisjoint, spentNonneg, spentTotal,
finalIsolated) поддерживаются каждым шагом протокола
(`audit_consume_alpha_valid`, `audit_streams_disjoint`). -/
structure AuditLedger (σ : Type) [Fintype σ] [DecidableEq σ]
    (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- Суммарный доверительный бюджет протокола (δ_total). -/
  δtotal : ℝ
  /-- Потоки аудита: по одному полуинтервалу на поток. -/
  streams : σ → AuditStream
  /-- Repeat-task floors: taskId → floor metric value (старые
  задачи; вред им входит через Bad t в мастер-теореме). -/
  floors : ι → ℝ
  /-- Alpha spending: потраченный α per task (старый расход). -/
  spent : ι → ℝ
  /-- Счётчик отклонённых кандидатов (rejected consumption). -/
  rejected : ℕ
  /-- Флаг финального теста: false = финальный тест ещё нетронут. -/
  finalTest : Bool
  /-- Нижняя граница полуинтервала финального теста. -/
  finalLo : ℕ
  /-- Верхняя граница полуинтервала финального теста. -/
  finalHi : ℕ
  /-- ИНВАРИАНТ disjoint cursors: потоки попарно не пересекаются
  (полуинтервалы упорядочены) — proposal-independent slices. -/
  streamsDisjoint : ∀ s t, s ≠ t →
    (streams s).hi ≤ (streams t).lo ∨ (streams t).hi ≤ (streams s).lo
  /-- ИНВАРИАНТ: расход неотрицателен per task. -/
  spentNonneg : ∀ t, 0 ≤ spent t
  /-- ИНВАРИАНТ: суммарный расход в бюджете (Σ spent ≤ δtotal). -/
  spentTotal : ∑ t, spent t ≤ δtotal
  /-- ИНВАРИАНТ held-out: пока финальный тест не тронут (flag =
  false), каждый поток вне [finalLo, finalHi). -/
  finalIsolated : finalTest = false → ∀ s,
    (streams s).hi ≤ finalLo ∨ finalHi ≤ (streams s).lo

end Hagi.Cert.AuditCore
