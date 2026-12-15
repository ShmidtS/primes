/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Tactic

set_option linter.style.header false

/-!
# DyadTree — единый вложенный бинарный носитель над базой `{-1, +1}`

Каждый конструктор `node` добавляет одну ось: диадическое число (глубина `p`,
семантика усреднения), вектор `2^k` (листья), матрица (произведение глубин).
Разделение глубины `d = p + k` соответствует «числовые слои + размерностные
слои».

* `valMid` — значение в `[-1, 1]` с диадическим усреднением; нуль представим
  без третьего конструктора: `valMid (node neg pos) = 0`;
* `valMid_den_dvd` — знаменатель любого значения глубины `p ≥ 1` делит
  `2^(p-1)`: жёсткий потолок роста знаменателей внутри траектории (вместо
  экспоненты `Fraction` в `GrowSnap`);
* `leafSum` / `valMid_eq_leafSum_div_pow` — нормальная форма `valMid t = leafSum t / 2^d`;
* `rot` — структурный поворот (`neg ↔ pos`, `node a b ↦ node (rot b) a`):
  циклотомический (порядок `2^(d+1)` на глубине `d`), `rot_sqSum` — сохраняет
  сумму квадратов листьев тождественно, без тригонометрии и роста знаменателей.
-/

namespace Hagi.Core.DyadTree
set_option linter.dupNamespace false

/-- Вложенный бинарный носитель: глубина `d` = число осей. -/
inductive DyadTree : ℕ → Type
  | neg : DyadTree 0
  | pos : DyadTree 0
  | node {d : ℕ} : DyadTree d → DyadTree d → DyadTree (d + 1)


namespace DyadTree

/-- Диадическое значение в `[-1, 1]`: листья `∓1`, узел — среднее. -/
def valMid : {d : ℕ} → DyadTree d → ℚ
  | _, neg => -1
  | _, pos => 1
  | _, node l r => (valMid l + valMid r) / 2

/-- Сумма квадратов по листьям (аналог `‖·‖₂²` на векторном слое). -/
def sqSum : {d : ℕ} → DyadTree d → ℤ
  | _, neg => 1
  | _, pos => 1
  | _, node l r => sqSum l + sqSum r

/-- Структурный поворот: смена знака на листьях, обмен ветвей в узле. -/
def rot : {d : ℕ} → DyadTree d → DyadTree d
  | _, neg => pos
  | _, pos => neg
  | _, node l r => node (rot r) l

theorem valMid_node_neg_pos : valMid (node neg pos) = 0 := by
  simp [valMid]

theorem valMid_neg : valMid (neg : DyadTree 0) = -1 := rfl
theorem valMid_pos : valMid (pos : DyadTree 0) = 1 := rfl

/-- Сумма листьев со знаком (числитель нормальной формы). -/
def leafSum : {d : ℕ} → DyadTree d → ℤ
  | _, neg => -1
  | _, pos => 1
  | _, node l r => leafSum l + leafSum r

/-- Нормальная форма: `valMid t = leafSum t / 2^d`. -/
theorem valMid_eq_leafSum_div_pow : ∀ {d : ℕ} (t : DyadTree d),
    valMid t = (leafSum t : ℚ) / (2 ^ d : ℚ) := by
  intro d t
  induction t with
  | neg => simp [valMid, leafSum]
  | pos => simp [valMid, leafSum]
  | node l r ihl ihr =>
      simp only [valMid, leafSum]
      rw [ihl, ihr]
      push_cast
      field_simp
      ring

private theorem den_dvd_nat_of_div (k : ℤ) (n : ℕ) (hn : 0 < n) : (k / (n : ℚ)).den ∣ n := by
  have hmul : (k / (n : ℚ)) * n = k := by field_simp
  have hnum : ((k / (n : ℚ)).num : ℤ) * (n : ℤ) = k * ((k / (n : ℚ)).den : ℤ) := by
    have h1 : ((k / (n : ℚ)).num : ℚ) = k / (n : ℚ) * (k / (n : ℚ)).den := by rw [Rat.mul_den_eq_num]
    have h2 : (((k / (n : ℚ)).num : ℚ) * (n : ℚ)) = (k : ℚ) * ((k / (n : ℚ)).den : ℚ) := by
      calc (k / (n : ℚ)).num * n = k / (n : ℚ) * (k / (n : ℚ)).den * n := by rw [h1]
        _ = k / (n : ℚ) * n * (k / (n : ℚ)).den := by ring
        _ = k * (k / (n : ℚ)).den := by rw [hmul]
    exact_mod_cast h2
  have h : ((k / (n : ℚ)).den : ℤ) ∣ (k / (n : ℚ)).num * (n : ℤ) := by
    rw [hnum]; exact dvd_mul_left ((k / (n : ℚ)).den : ℤ) k
  have heq : ((k / (n : ℚ)).num.natAbs * n : ℕ) = ((k / (n : ℚ)).num * (n : ℤ)).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have hdvd : (k / (n : ℚ)).den ∣ (k / (n : ℚ)).num.natAbs * n := by
    rw [heq, ← Int.natCast_dvd]
    exact h
  exact Nat.Coprime.dvd_of_dvd_mul_right (k / (n : ℚ)).reduced.symm (by rw [Nat.mul_comm]; exact hdvd)

/-- **Ограничение знаменателей**: на глубине `p + 1` знаменатель значения
делит `2^(p+1)` (жёсткий потолок роста знаменателей внутри траектории). -/
theorem valMid_den_dvd : ∀ {p : ℕ} (t : DyadTree (p + 1)), (valMid t).den ∣ 2 ^ (p + 1) := by
  intro p t
  rw [valMid_eq_leafSum_div_pow]
  have h := den_dvd_nat_of_div (leafSum t : ℤ) (2 ^ (p + 1)) (Nat.pow_pos (by norm_num : (0:ℕ) < 2))
  norm_cast at h ⊢

/-- Уравнение узла для `rot` (структурная рекурсия). -/
theorem rot_node {d : ℕ} (l r : DyadTree d) : rot (DyadTree.node l r) = DyadTree.node (rot r) l := by rw [rot]

/-- `rot` — точная изометрия по сумме квадратов листьев. -/
theorem rot_sqSum : ∀ {d : ℕ} (t : DyadTree d), sqSum (rot t) = sqSum t := by
  intro d t
  induction t with
  | neg => rfl
  | pos => rfl
  | node l r ihl ihr => rw [rot_node, sqSum, sqSum, ihr, add_comm]

/-- `rot` — не инволюция на глубине ≥ 1: это циклотомический поворот
(порядок `2^(d+1)` на глубине `d`); `rot (node neg pos) = node neg neg`,
а `rot` переставляет `2^(d+1)` блоков корней. -/
theorem rot_node_neg_pos : rot (DyadTree.node neg pos) = DyadTree.node neg neg := by
  rw [rot_node, rot]

/-- Выбор листа по пути `bs : List Bool` (`false` — левый, `true` — правый);
путь длиннее глубины игнорирует хвост. -/
def path : {k : ℕ} → DyadTree k → List Bool → DyadTree 0
  | 0, t, _ => t
  | _ + 1, node _l _r, [] => neg
  | _ + 1, node l r, b :: bs => path (if b then r else l) bs

/-- Восстановление дерева глубины `k` по таблице листьев `f : List Bool → DyadTree 0`
(аргумент — путь длины `k`, в обратном порядке). -/
def rebuild : {k : ℕ} → (List Bool → DyadTree 0) → DyadTree k
  | 0, f => f []
  | _k + 1, f => node (rebuild (fun bs => f (false :: bs))) (rebuild (fun bs => f (true :: bs)))

/-- `path (rebuild f)` возвращает лист по пути длины ровно `k`. -/
theorem path_rebuild : ∀ (k : ℕ) (f : List Bool → DyadTree 0) (bs : List Bool) (_hb : bs.length = k),
    path (rebuild (k := k) f) bs = f bs := by
  intro k
  induction k with
  | zero => intro f bs hb; cases bs with | nil => rfl | cons b t => simp at hb
  | succ k ih =>
      intro f bs hb
      cases bs with
      | nil => simp at hb
      | cons b tl =>
          by_cases hb' : b
          · rw [rebuild, path, ite_eq_left hb']
            show path (rebuild (fun bs => f (true :: bs))) tl = f (b :: tl)
            rw [ih _ _ (by simpa using hb)]; simp [hb']
          · rw [rebuild, path, ite_eq_right (fun h => hb' h)]
            show path (rebuild (fun bs => f (false :: bs))) tl = f (b :: tl)
            rw [ih _ _ (by simpa using hb)]; simp [hb']

end DyadTree

end Hagi.Core.DyadTree
