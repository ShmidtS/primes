/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic

/-!
# NandComplete — NAND функционально полон (конструктивно)

Слой 0 (`ExactBypass`) перебирает булевы правила; минимальный по описанию базис — один
оператор NAND (`A ↑ B`). Доказано: любая булева функция `f : (Fin n → Bool) → Bool`
выражима замкнутым термом над `{var, nand}` — индукцией по `n` через разбор последнего
аргумента: `f t = if t_last then f₁ else f₀`; `if c then a else b = (c ∧ a) ∨ (¬c ∧ b)`.
-/

namespace Hagi.Data.NandComplete

/-- Терм над базисом NAND. -/
inductive NandTerm (n : ℕ) : Type where
  | var : Fin n → NandTerm n
  | nand : NandTerm n → NandTerm n → NandTerm n

def NandTerm.value {n : ℕ} : NandTerm n → (Fin n → Bool) → Bool
  | var i, t => t i
  | nand a b, t => !(value a t && value b t)

def notT {n : ℕ} (a : NandTerm n) : NandTerm n := .nand a a
def andT {n : ℕ} (a b : NandTerm n) : NandTerm n := notT (.nand a b)
def orT {n : ℕ} (a b : NandTerm n) : NandTerm n := .nand (notT a) (notT b)
/-- `trueT i = x NAND (NOT x)` — всегда true; `constT c` — true или его отрицание. -/
def trueT {n : ℕ} (i : Fin n) : NandTerm n := .nand (.var i) (notT (.var i))
def constT {n : ℕ} (c : Bool) (i : Fin n) : NandTerm n :=
  if c then trueT i else notT (trueT i)

theorem eval_notT {n : ℕ} (a : NandTerm n) (t : Fin n → Bool) :
    NandTerm.value (notT a) t = !NandTerm.value a t := by simp [notT, NandTerm.value]

theorem eval_andT {n : ℕ} (a b : NandTerm n) (t : Fin n → Bool) :
    NandTerm.value (andT a b) t = (NandTerm.value a t && NandTerm.value b t) := by
  simp [andT, NandTerm.value, notT]

theorem eval_orT {n : ℕ} (a b : NandTerm n) (t : Fin n → Bool) :
    NandTerm.value (orT a b) t = (NandTerm.value a t || NandTerm.value b t) := by
  simp [orT, NandTerm.value, notT]

theorem eval_constT {n : ℕ} (c : Bool) (i : Fin n) (t : Fin n → Bool) :
    NandTerm.value (constT c i) t = c := by
  cases hv : t i <;> cases c <;> simp [constT, trueT, notT, NandTerm.value, hv]

/-- Подъём терма: `Fin n → Fin (n+1)` через `castSucc`. -/
def liftT {n : ℕ} : NandTerm n → NandTerm (n + 1)
  | .var i => .var (Fin.castSucc i)
  | .nand a b => .nand (liftT a) (liftT b)

theorem eval_liftT {n : ℕ} (T : NandTerm n) (t : Fin n → Bool) (b : Bool) :
    NandTerm.value (liftT T) (Fin.snoc t b) = NandTerm.value T t := by
  induction T with
  | var i => simp [liftT, NandTerm.value, Fin.snoc_castSucc]
  | nand a b iha ihb => simp [liftT, NandTerm.value, iha, ihb]

/-- Любое приписывание `Fin 1 → Bool` определяется единственным аргументом. -/
theorem fin_one_ext (t : Fin 1 → Bool) : t = fun _ => t 0 := by
  ext i; rw [Fin.fin_one_eq_zero i]

/-- Базовый случай: одна переменная; `g b := f (fun _ => b)` — та же функция. -/
theorem nand_complete_one (f : (Fin 1 → Bool) → Bool) :
    ∃ T : NandTerm 1, ∀ t, NandTerm.value T t = f t := by
  let g : Bool → Bool := fun b => f (fun _ => b)
  have hg : ∀ t : Fin 1 → Bool, f t = g (t 0) := fun t => by rw [fin_one_ext t]
  by_cases h0 : g false = true
  · by_cases h1 : g true = true
    · refine ⟨constT true 0, fun t => ?_⟩
      rw [eval_constT, hg t]; cases hb : t 0 <;> simp_all
    · refine ⟨notT (.var 0), fun t => ?_⟩
      rw [hg t]; simp only [NandTerm.value, notT, Bool.not_not]
      cases hb : t 0 <;> simp_all
  · by_cases h1 : g true = true
    · refine ⟨.var 0, fun t => ?_⟩
      rw [hg t]; simp only [NandTerm.value]
      cases hb : t 0 <;> simp_all
    · refine ⟨constT false 0, fun t => ?_⟩
      rw [eval_constT, hg t]; cases hb : t 0 <;> simp_all

/-- **Полнота NAND** (при наличии хотя бы одной переменной для констант). -/
theorem nand_complete : ∀ (n : ℕ), 1 ≤ n → ∀ f : (Fin n → Bool) → Bool,
    ∃ T : NandTerm n, ∀ t, NandTerm.value T t = f t := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (by omega)
  | succ n ih =>
      intro _ f
      by_cases hn0 : n = 0
      · subst n; exact nand_complete_one f
      · obtain ⟨T₀, hT₀⟩ := ih (by omega) (fun u => f (Fin.snoc u false))
        obtain ⟨T₁, hT₁⟩ := ih (by omega) (fun u => f (Fin.snoc u true))
        refine ⟨orT (andT (.var (Fin.last _)) (liftT T₁))
          (andT (notT (.var (Fin.last _))) (liftT T₀)), ?_⟩
        intro t
        rw [← Fin.snoc_init_self t]
        cases hl : t (Fin.last n)
        · simp only [eval_orT, eval_andT, eval_notT, NandTerm.value, eval_liftT]
          simpa using hT₀ (Fin.init t)
        · simp only [eval_orT, eval_andT, eval_notT, NandTerm.value, eval_liftT]
          simpa using hT₁ (Fin.init t)

end Hagi.Data.NandComplete
