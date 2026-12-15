import Mathlib.Tactic
/-!
# Корректность спекулятивного шага: приём черновика только по совпадению не меняет вывод

Жадная генерация из состояния `s` (`greedy`) и спекулятивный шаг с черновиком (`specOut`):
черновик принимается побайтово, пока его байт совпадает с жадным байтом текущего
состояния; затем выводится жадный байт. `specOut_get`: каждый байт выхода равен байту
жадной генерации с тем же номером — потому для детерминированного (argmax) декодера
спекулятивный путь даёт побитно тот же поток, что и последовательный (21zz add.27).
Стоимость и оптимальный бюджет — `Hagi.Model.SpecDecodingCost`.
-/

namespace Hagi.Model.SpeculativeCorrect

variable {S α : Type*} [DecidableEq α]

/-- Жадная генерация из состояния `s`: байт `i` — это `emit` после `i` переходов. -/
def greedy (emit : S → α) (next : S → S) (s : S) (i : ℕ) : α := emit ((next^[i]) s)

omit [DecidableEq α] in
theorem greedy_succ (emit : S → α) (next : S → S) (s : S) (i : ℕ) :
    greedy emit next s (i + 1) = greedy emit next (next s) i := by
  unfold greedy; exact (congrArg emit (Function.iterate_succ_apply next i s)).symm

/-- Спекулятивный шаг с черновиком `draft` и бюджетом `k`: принимать байты черновика,
пока они совпадают с жадным байтом текущего состояния (каждый принятый продвигает
состояние), затем вывести жадный байт. -/
def specOut (emit : S → α) (next : S → S) (draft : ℕ → α) : S → ℕ → List α
  | s, 0 => [emit s]
  | s, k + 1 => if draft 0 = emit s then emit s :: specOut emit next (fun i => draft (i + 1)) (next s) k else [emit s]

/-- **Корректность спекулятивного шага:** каждый байт выхода совпадает с жадной
генерацией из того же состояния — приём только по совпадению не меняет вывод. -/
theorem specOut_get (emit : S → α) (next : S → S) :
    ∀ (k : ℕ) (draft : ℕ → α) (s : S) (i : ℕ) (hi : i < (specOut emit next draft s k).length),
      (specOut emit next draft s k)[i] = greedy emit next s i := by
  intro k
  induction k with
  | zero =>
      intro draft s i hi
      have : i = 0 := by simp only [specOut, List.length_singleton] at hi; omega
      subst this; rfl
  | succ k ih =>
      intro draft s i hi
      by_cases h : draft 0 = emit s
      · simp only [specOut, h, ite_true, List.length_cons] at hi ⊢
        by_cases h0 : i = 0
        · subst h0; rfl
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          rw [List.getElem_cons_succ]
          have hlt : j < (specOut emit next (fun i => draft (i + 1)) (next s) k).length := by omega
          rw [ih _ (next s) j hlt, greedy_succ]
      · have : i = 0 := by
          simp only [specOut, h, ite_false, List.length_singleton] at hi; omega
        subst this
        simp only [specOut, h, ite_false, List.getElem_cons_zero, greedy, Function.iterate_zero_apply]

end Hagi.Model.SpeculativeCorrect
