import Mathlib
/-! Minimal model of the HAGI_v2 message inbox (`checkpoints/inbox`).
Producer (`hagi/data/law_critique.py`): `tmp + os.replace`, never removes an existing file.
Consumer (`scripts/neuro_symbolic_cycle.py:200-230`): list, then per file: long work, read, delete.
Fact proved here: a message that is `present` stays `present` for as long as no consumer acts
on it, however many producer steps happen in between. Hence with ONE consumer a listed file is
always still there when its turn comes; losses need a second consumer. -/
namespace Hagi.System.Inbox
/-- State of one message file. -/
inductive St where
  | absent : St
  | present : St
  | consumed : St
  deriving DecidableEq

/-- One actor's action on this file. -/
inductive Act where
  | produce : Act
  | consume : Act
  deriving DecidableEq

/-- Producer creates only from `absent`; a consumer deletes only from `present`. -/
def step : St → Act → St
  | .absent, .produce => .present
  | s, .produce => s
  | .present, .consume => .consumed
  | s, .consume => s

/-- The producer is the identity on a message that already exists
(it never overwrites, never removes). -/
theorem produce_id (s : St) (h : s ≠ .absent) : step s .produce = s := by
  cases s <;> simp_all [step]

/-- A run without a `consume` leaves a present message present: a listed file is still there
when its turn comes, however long the earlier work took. -/
theorem listed_file_survives (s : St) (r : List Act) (h : s = .present)
    (hc : ∀ a ∈ r, a = .produce) : r.foldl step s = .present := by
  subst h
  induction r with
  | nil => rfl
  | cons a r ih =>
    have ha : a = .produce := hc a (List.mem_cons_self ..)
    subst ha
    simp only [List.foldl_cons, step]
    exact ih (fun b hb => hc b (List.mem_cons_of_mem _ hb))
end Hagi.System.Inbox
