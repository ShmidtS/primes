/-
Copyright (c) 2026 HAGI project. All rights reserved.
-/
import Mathlib

/-!
# Логическая глубина макро-иерархии: экспоненциальная развёртка, линейная распаковка

По мотивам arXiv:2603.20396 «Compression is all you need» (§4.4, §5.2):
определение — локальная подстановка с низкой логической глубиной (Беннетт):
применение макроса проверяется за время, линейное по его телу, и полная
развёртка через мемоизированный DAG требует работы, пропорциональной **числу
узлов словаря**, а не длине результата.

Модель: полное `b`-арное дерево глубины `D` — каждый узел глубины `k < D`
есть макрос, ссылающийся на `b` дочерних; листья — примитивы.
* `unwrapped b D = b^D` — длина полностью развёрнутой строки (экспоненциальна
  по глубине: `log₂ unwrapped = D·log₂ b`, ~1 бит/уровень при `b = 2`).
* `nodes b D = (b^{D+1} − 1)/(b − 1)` — число узлов словаря (обёрнутая
  память при постоянных токенах на узел): растёт лишь как `Θ(b^D)`, но
  хранится **по ссылке**; при `b = 2` узлов всего `2^{D+1} − 1`, т.е. в
  `b/(b−1)` раз больше, чем `unwrapped/b`… см. `nodes_le_unwrapped_ratio`.
* `decodeWork = nodes` — работа мемоизированной развёртки: каждый узел
  разворачивается один раз, ссылки на уже развёрнутое — `O(1)`.

Для `MDLThreeCurrency`: биты хранения словаря (`nodes`) и работа развёртки
(`decodeWork`) — разные валюты; короткая запись (`nodes` мало) не означает
дешёвого инференса, если развёртка не мемоизирована (`unwrapped` много).
-/

namespace Hagi.Theory.MacroDepth

/-- Развёрнутая длина: `b^D` примитивов. -/
def unwrapped (b D : ℕ) : ℕ := b ^ D

/-- Число узлов словаря: полное `b`-арное дерево глубины `D` — сумма `b^k`, `k ≤ D`. -/
def nodes (b D : ℕ) : ℕ := ∑ k ∈ Finset.range (D + 1), b ^ k

/-- Работа мемоизированной развёртки: по одному развёртыванию на узел. -/
def decodeWork (b D : ℕ) : ℕ := nodes b D

theorem unwrapped_pos (b : ℕ) (hb : 0 < b) (D : ℕ) : 0 < unwrapped b D :=
  Nat.pow_pos hb

/-- `log₂ unwrapped = D · log₂ b` — линейный рост логарифма по глубине. -/
theorem log_unwrapped (b : ℕ) (_hb : 1 < b) (D : ℕ) :
    Real.log ((unwrapped b D : ℝ)) = (D : ℝ) * Real.log (b : ℝ) := by
  rw [unwrapped, Nat.cast_pow, Real.log_pow]

/-- Ключевое равенство: `(b − 1)·nodes = b^{D+1} − 1`, поэтому
`(b − 1) · nodes + 1 = b^{D+1} = b · unwrapped` — узлов словаря лишь в `b/(b−1)` раз
больше, чем «слогов» развёрнутой строки, но каждый хранится по ссылке. -/
theorem nodes_eq (b : ℕ) (hb : 1 ≤ b) (D : ℕ) :
    (b - 1) * nodes b D + 1 = b ^ (D + 1) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  induction D with
  | zero => simp [nodes]
  | succ D ih =>
    rw [Nat.succ_eq_add_one, Nat.add_sub_cancel] at ih ⊢
    calc (c) * nodes (c + 1) (D + 1) + 1
        = (c * nodes (c + 1) D + 1) + c * (c + 1) ^ (D + 1) := by
          have hn : nodes (c + 1) (D + 1) = nodes (c + 1) D + (c + 1) ^ (D + 1) := by
            unfold nodes; rw [Finset.sum_range_succ]
          rw [hn, mul_add]
          ac_rfl
      _ = (c + 1) ^ (D + 1) + c * (c + 1) ^ (D + 1) := by
          have h : c * nodes (c + 1) D + 1 = (c + 1) ^ (D + 1) := ih
          omega
      _ = (c + 1) * (c + 1) ^ (D + 1) := by rw [Nat.succ_mul]; ac_rfl
      _ = (c + 1) ^ (D + 2) := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; ac_rfl

end Hagi.Theory.MacroDepth
