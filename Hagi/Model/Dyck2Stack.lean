/-
Copyright (c) 2026 HAGI_v2 authors.
-/
import Mathlib.Tactic
namespace Hagi.Model.Dyck2Stack
/-!
# Dyck-2: двух счётчиков недостаточно, нужен стек с порядком
-/

inductive Tok | a | b | A | B deriving DecidableEq
/-- `a` = `(`, `A` = `)`, `b` = `[`, `B` = `]`. -/
def isOpen : Tok → Bool | Tok.a => true | Tok.b => true | _ => false
def openOf : Tok → Option Tok | Tok.A => some Tok.a | Tok.B => some Tok.b | _ => none
def closes (o c : Tok) : Bool := openOf c == some o

/-- Один шаг стека: открывающий кладётся, закрывающий снимает совпадающую верхушку. -/
def step1 (st : Option (List Tok)) (t : Tok) : Option (List Tok) := do
  let s <- st
  if isOpen t then some (t :: s)
  else match s with
    | [] => none
    | o :: s' => if closes o t then some s' else none

/-- Стековая валидность (чтение слева направо): стек пуст в конце. -/
def stackOf (w : List Tok) : Option (List Tok) := w.foldl step1 (some [])
def isDyck2 (w : List Tok) : Prop := stackOf w = some []
instance (w : List Tok) : Decidable (isDyck2 w) := inferInstanceAs (Decidable (stackOf w = some []))
/-- Допустимый префикс: стек не «сломался». -/
def PrefOk (w : List Tok) : Prop := stackOf w ≠ none
instance (w : List Tok) : Decidable (PrefOk w) := inferInstanceAs (Decidable (stackOf w ≠ none))

/-- «Счётчиковое» состояние: число открытых `(` и `[` и минимальная глубина. -/
def dstep (t : Tok) : ℤ := if isOpen t then 1 else -1
def depthOf (o : Tok) (w : List Tok) : ℤ :=
  (w.map (fun t => if t = o then 1 else if openOf t = some o then -1 else 0)).sum
def minPrefix2 (w : List Tok) : ℤ :=
  ((List.range (w.length + 1)).map (fun k => (w.take k).map dstep |>.sum)).foldl min 0
def counters (w : List Tok) : ℤ × ℤ × ℤ := (depthOf Tok.a w, depthOf Tok.b w, minPrefix2 w)

/-- Оба префикса сами по себе корректны (незакрыты). -/
theorem prefix_valid : PrefOk [Tok.a, Tok.b] ∧ PrefOk [Tok.b, Tok.a] := by decide

/-- **Два счётчика (и минимум глубины) не видят порядок стека.** -/
theorem counters_conflate :
    counters [Tok.a, Tok.b] = counters [Tok.b, Tok.a] := by
  decide

/-- `")]"` продолжает `"(["`, но не `"[("`; `"])"` — наоборот. -/
theorem continuations_differ :
    isDyck2 [Tok.a, Tok.b, Tok.B, Tok.A] ∧ ¬ isDyck2 [Tok.b, Tok.a, Tok.B, Tok.A] ∧
    isDyck2 [Tok.b, Tok.a, Tok.A, Tok.B] ∧ ¬ isDyck2 [Tok.a, Tok.b, Tok.A, Tok.B] := by
  decide

/-- **Нижняя граница памяти для Dyck-2.** Любое состояние `S`, факторизующееся через
счётчики `(depth₁, depth₂, minPrefix)`, не может предсказывать допустимость продолжения:
существуют два допустимых префикса с равным состоянием и токен, допустимый ровно после
одного из них. Нужен стек с порядком. -/
theorem counters_insufficient {σ : Type} (f : ℤ × ℤ × ℤ → σ) (S : List Tok → σ)
    (hS : ∀ w, S w = f (counters w)) (next : σ → Tok → Bool)
    (hcorrect : ∀ w t, PrefOk w → PrefOk (w ++ [t]) → next (S w) t = true)
    (hsound : ∀ w t, PrefOk w → next (S w) t = true → PrefOk (w ++ [t])) : False := by
  have hconfl : S [Tok.a, Tok.b] = S [Tok.b, Tok.a] := by
    rw [hS, hS, counters_conflate]
  have e1 : PrefOk ([Tok.a, Tok.b] ++ [Tok.B]) := by
    decide
  have e2 : ¬ PrefOk ([Tok.b, Tok.a] ++ [Tok.B]) := by decide
  have h1 := hcorrect [Tok.a, Tok.b] Tok.B prefix_valid.1 e1
  have h2 := hsound [Tok.b, Tok.a] Tok.B prefix_valid.2 (by rw [← hconfl]; exact h1)
  exact e2 h2

end Hagi.Model.Dyck2Stack
