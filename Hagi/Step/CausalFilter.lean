/-
Copyright (c) 2026 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HAGI_v2 formalization team
-/
import Hagi.Core.RoPEMoments
/-!
# Геометрия GQA: точное сжатие KV-кэша при общих ключах

Модель: сюръективное отображение группировки `kvOf : Q → KV` назначает каждому
голове запроса её общую KV-голову (`GQA`).

* `gqa_shared_score` — если проекции ключей MHA совпадают внутри
  каждой группы, оценка внимания GQA для головы равна оценке MHA
  с делегированным ключом.
* `gqa_cache_card` — сюръективная группировка влечёт
  `Fintype.card KV ≤ Fintype.card Q`: кэш GQA на позицию никогда
  не больше кэша MHA.

Любое утверждение о почти нулевых потерях эмпирическое и здесь не доказано. -/

open Finset

namespace Hagi.Core

variable {Q KV : Type} [Fintype Q] [Fintype KV] [DecidableEq Q] [DecidableEq KV]

/-- Отображение группировки: каждая голова запроса использует KV-голову `kvOf q`;
  каждая KV-голова используется (сюръективность). -/
structure GQA (Q KV : Type) where
  kvOf : Q → KV
  hsurj : Function.Surjective kvOf

/-- Кэш на позицию: один K-вектор на каждую хранимую голову. -/
def mhaCache {d : ℕ} (K : Q → (Fin d → ℝ)) : Q → (Fin d → ℝ) := K

def gqaCache {d : ℕ} (K : KV → (Fin d → ℝ)) : KV → (Fin d → ℝ) := K

/-- Оценка внимания головы запроса q (запрос = Wq q, применённый к
входу, ключ = K q). -/
def scoreOf {d : ℕ} (Wq : Q → (Fin d → ℝ) → (Fin d → ℝ))
    (K : Q → (Fin d → ℝ)) (x : Fin d → ℝ) (q : Q) : ℝ :=
  ∑ i, Wq q x i * K q i

/-- Внимание GQA: голова q использует ОБЩИЙ ключ kvOf q. -/
def gqaScoreOf {d : ℕ} (Wq : Q → (Fin d → ℝ) → (Fin d → ℝ))
    (Kv : KV → (Fin d → ℝ)) (g : GQA Q KV) (x : Fin d → ℝ) (q : Q) : ℝ :=
  ∑ i, Wq q x i * Kv (g.kvOf q) i

/-- Эквивалентность общих ключей: если проекции ключей MHA совпадают
внутри каждой группы (hshared), оценка GQA головы q равна
оценке MHA с делегированным назначением ключей. -/
theorem gqa_shared_score {d : ℕ} (Wq : Q → (Fin d → ℝ) → (Fin d → ℝ))
    (Km : Q → (Fin d → ℝ)) (Kv : KV → (Fin d → ℝ)) (g : GQA Q KV)
    (hshared : ∀ q, Km q = Kv (g.kvOf q)) (x : Fin d → ℝ) (q : Q) :
    gqaScoreOf Wq Kv g x q = scoreOf Wq Km x q := by
  unfold gqaScoreOf scoreOf
  rw [hshared q]

/-- Точный учёт кэша: сюръективная группировка влечёт
card KV <= card Q - кэш GQA на позицию никогда
не больше кэша MHA. -/
theorem gqa_cache_card (g : GQA Q KV) :
    Fintype.card KV ≤ Fintype.card Q := by
  classical
  choose s hs using fun k => g.hsurj k
  refine Fintype.card_le_of_injective s fun a b hab => ?_
  rw [← hs a, ← hs b, hab]

end Hagi.Core


/-!
# Скользящее окно + реле: рекурсия рецептивного поля

* `swa_reach_step`, `swa_reach_eq`, `swa_reach_mono` — рекурсия
  `reach W (L + 1) = reach W L + (W - 1)` (при `2 ≤ W`)
  и её замкнутая форма `reach W L = L * (W - 1) + 1`.
  (источник: 2609.34049)
* `swa_relay_full` — один слой полной ширины покрывает весь
  контекст: `reach T 1 = T`.
* `swa_cost_bound` — размер каузальной маски скользящего окна лежит
  между `(T - W) * W` и `T * W` при `W ≤ T`.

Сохранение информации при прохождении через реле — архитектурное
предположение, здесь не доказано. -/

namespace Hagi.Core

/-- Рецептивное поле после L слоёв скользящего окна ширины W. -/
def reach (W L : ℕ) : ℕ := L * (W - 1) + 1

/-- При `2 ≤ W` каждый дополнительный слой окна добавляет ровно
`W - 1` позиций. -/
theorem swa_reach_step (W L : ℕ) (_hW : 2 ≤ W) :
    reach W (L + 1) = reach W L + (W - 1) := by
  unfold reach
  have h : (L + 1) * (W - 1) = L * (W - 1) + (W - 1) := by ring_nf
  rw [h]; omega

/-- Замкнутая форма: `reach W L = L * (W - 1) + 1`. -/
theorem swa_reach_eq (W L : ℕ) : reach W L = L * (W - 1) + 1 := rfl

/-- Монотонность: больше слоёв никогда не уменьшают охват. -/
theorem swa_reach_mono (W L : ℕ) (hW : 2 ≤ W) :
    reach W L ≤ reach W (L + 1) := by
  rw [swa_reach_step W L hW]; omega

/-- Слой-реле — это слой полного внимания, то есть окно на всю
длину T: он один покрывает весь контекст. -/
theorem swa_relay_full (T : ℕ) (hT : 1 ≤ T) : reach T 1 = T := by
  unfold reach
  omega

/-- При `1 ≤ W` и `W ≤ T` размер маски скользящего окна
`∑ t < T, min (t + 1) W` лежит между `(T - W) * W` и `T * W`:
ни одна позиция не внимает более чем к `W` предшественникам. -/
theorem swa_cost_bound (T W : ℕ) (_hW : 1 ≤ W) (hTW : W ≤ T) :
    (T - W) * W ≤ ∑ t ∈ Finset.range T, min (t + 1) W
      ∧ ∑ t ∈ Finset.range T, min (t + 1) W ≤ T * W := by
  constructor
  · -- split: range T = range W ∪ Ico W T (disjoint)
    have hsplit : Finset.range T
        = Finset.range W ∪ Finset.Ico W T := by
      ext t
      simp only [Finset.mem_range, Finset.mem_Ico, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.range W) (Finset.Ico W T) := by
      rw [Finset.disjoint_iff_ne]
      intro a ha b hb
      simp only [Finset.mem_range] at ha
      simp only [Finset.mem_Ico] at hb
      omega
    -- on Ico W T each term is exactly W
    have hico : ∑ t ∈ Finset.Ico W T, min (t + 1) W
        = (T - W) * W := by
      have h1 : ∑ t ∈ Finset.Ico W T, min (t + 1) W
          = ∑ t ∈ Finset.Ico W T, W := by
        refine Finset.sum_congr rfl fun t ht => ?_
        simp only [Finset.mem_Ico] at ht
        have hw : W ≤ t + 1 := by omega
        simp only [min_eq_right hw]
      rw [h1, Finset.sum_Ico_eq_sum_range (fun _ => W),
        Finset.sum_const, Finset.card_range]
      simp
    -- head sum is nonnegative (Nat)
    have hle : (T - W) * W
        ≤ ∑ t ∈ Finset.range W, min (t + 1) W
          + ∑ t ∈ Finset.Ico W T, min (t + 1) W := by
      have h0 : 0 ≤ ∑ t ∈ Finset.range W, min (t + 1) W :=
        Nat.zero_le _
      omega
    rw [hsplit, Finset.sum_union hdisj, hico]
    omega
  · calc ∑ t ∈ Finset.range T, min (t + 1) W
          ≤ ∑ _ ∈ Finset.range T, W :=
        Finset.sum_le_sum fun t _ => Nat.min_le_right (t + 1) W
      _ = T * W := by
          rw [Finset.sum_const, Finset.card_range]
          simp

end Hagi.Core

namespace Hagi

end Hagi
set_option linter.style.header false

/-!
# CausalFilter — каузальная свёртка: нулевая утечка из будущего при левом паддинге

Каузальная свёртка с левым паддингом
`y t = Σ_{i ≤ t} w (t−i) · x i` — выход в t зависит только от
префикса `x 0..t`.

* `causal_prefix_determined`: если входы совпадают на префиксе
  `0..t`, выходы совпадают в t — нулевая утечка из будущего;
* `leak_same_step`: контрпример — центрированная свёртка
  (читающая `x (t+1)`) протекает: изменение `x (t+1)` на c
  меняет выход в t на `w 0 · c` (при `w 0 ≠ 0`).
-/

namespace Hagi.Step
open Finset

/-- Каузальная свёртка с левым паддингом:
`causalConv w x t = Σ_{i ≤ t} w (t−i)·x i` — выход в t зависит
только от префикса `x 0..t`. -/
def causalConv (w x : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (t + 1), w (t - i) * x i

/-- Если `x i = y i` для всех `i ≤ t`, то
`causalConv w x t = causalConv w y t`. -/
theorem causal_prefix_determined (w x y : ℕ → ℝ) (t : ℕ)
    (hagree : ∀ i ≤ t, x i = y i) :
    causalConv w x t = causalConv w y t := by
  unfold causalConv
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_range] at hi
  have : x i = y i := hagree i (by omega)
  rw [this]

/-- Центрированная свёртка: читает на шаг вперёд
(`Σ_{i ≤ t+1} w (t+1−i)·x i`). -/
def centeredConv (w x : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (t + 2), w (t + 1 - i) * x i

/-- При `w 0 ≠ 0` изменение `x (t+1)` на c меняет выход
центрированной свёртки в t ровно на `w 0 · c`. -/
theorem leak_same_step (w x : ℕ → ℝ) (t : ℕ) (_hw : w 0 ≠ 0)
    (c : ℝ) :
    centeredConv w (fun i => if i = t + 1 then x i + c else x i) t
      = centeredConv w x t + w 0 * c := by
  unfold centeredConv
  have key : ∀ i ∈ Finset.range (t + 2),
      w (t + 1 - i) * (if i = t + 1 then x i + c else x i)
      = w (t + 1 - i) * x i
        + (if i = t + 1 then w 0 * c else 0) := by
    intro i hi
    simp only [Finset.mem_range] at hi
    by_cases h : i = t + 1
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl, Nat.sub_self]
      ring
    · rw [ite_eq_right h, ite_eq_right h]
      ring
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib]
  have hlast : ∑ x ∈ Finset.range (t + 2),
      (if x = t + 1 then w 0 * c else 0) = w 0 * c := by
    rw [Finset.sum_eq_single (t + 1)]
    · rw [ite_eq_left rfl]
    · intro b hb hne
      rw [ite_eq_right hne]
    · intro hcon
      exfalso
      simp only [Finset.mem_range] at hcon
      omega
  rw [hlast]

end Hagi.Step

