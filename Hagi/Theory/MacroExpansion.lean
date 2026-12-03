/-
Copyright (c) 2026 HAGI project. All rights reserved.
-/
import Hagi.Theory.AdapterGrowth

/-!
# Расширение выразительности стека адаптеров: режимы `Fₙ` и `Nilₙ`

По мотивам arXiv:2603.20396 «Compression is all you need» (§2.2, §4.3):
в свободном неабелевом моноиде `Fₙ` (порядок важен, нет отношений) шары
растут экспоненциально — полиномиальное число макросов даёт лишь линейное
расширение выразительности (Theorem 4); в свободных нильпотентных моноидах
`Nilₙ` (произведение `c+1` образующих обращается в нуль) шары растут
полиномиально — как в абелевом случае, логарифмически разреженные макросы
дают экспоненциальное расширение (§4.3).

Здесь этот критерий применён к стеку адаптеров
`Hagi.Theory.AdapterGrowth.stackProd L = ∏ (I + E)`.

* `stackProd_nil2` — если список без повторов и любые два различных `E` из него
  аннулируют друг друга (`Eᵢ·Eⱼ = 0` при `i ≠ j`, порядок нильпотентности `c = 1`), то
  `stackProd L = I + Σ Eᵢ`: все перекрёстные мономы `EᵢEⱼ` исчезают, и
  стек вырождается в сумму — режим `A₁`/`Nilₙ`, полиномиальный рост.
* Без этого условия `stackProd` содержит `2^L` мономов (режим `Fₙ`,
  экспоненциальный рост числа членов): `adapter_stack_rank_bound` из
  `AdapterGrowth` оценивает лишь ранг, а не число членов.
-/

namespace Hagi.Theory.MacroExpansion

open Matrix List

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Умножение на сумму по списку — сумма произведений. -/
theorem mul_sum_list (a : Matrix d d ℝ) (l : List (Matrix d d ℝ)) :
    a * l.sum = (l.map (fun x => a * x)).sum := by
  induction l with
  | nil => simp
  | cons h t ih => simp [ih, mul_add]

/-- **Нильпотентность порядка 2**: стек ортогональных адаптеров — сумма. -/
theorem stackProd_nil2 (L : List (Matrix d d ℝ)) (hnd : L.Nodup)
    (hnil : ∀ E ∈ L, ∀ E' ∈ L, E ≠ E' → E * E' = 0) :
    Hagi.Theory.AdapterGrowth.stackProd L = 1 + L.sum := by
  induction L with
  | nil => simp [Hagi.Theory.AdapterGrowth.stackProd]
  | cons E L' ih =>
    rw [Hagi.Theory.AdapterGrowth.stackProd]
    have hnd' : L'.Nodup := (List.nodup_cons.mp hnd).2
    have hnil' : ∀ E' ∈ L', ∀ E'' ∈ L', E' ≠ E'' → E' * E'' = 0 :=
      fun E' hE' E'' hE'' h => hnil E' (List.mem_cons_of_mem _ hE') E'' (List.mem_cons_of_mem _ hE'') h
    rw [ih hnd' hnil']
    have hcross : E * (L'.sum : Matrix d d ℝ) = 0 := by
      rw [mul_sum_list]
      refine List.sum_eq_zero ?_
      intro x hx
      obtain ⟨E', hE', rfl⟩ := List.mem_map.mp hx
      have hne : E ≠ E' := by
        intro h
        subst h
        exact (List.nodup_cons.mp hnd).1 hE'
      exact hnil E (List.mem_cons_self ..) E' (List.mem_cons_of_mem _ hE') hne
    simp only [mul_add, add_mul, one_mul, mul_one, hcross, add_zero, zero_add, List.sum_cons]
    abel

/-! ### Коммутативная нормализация сжимает пространство поиска (п.3.2 разбора статьи)

В `OEComplete` перебор идёт в некоммутативном синтаксисе (`Fₙ`: `n^r` слов длины `r`).
Приведение коммутативных фрагментов к мультимножествам (`Aₙ`) даёт `C(r+n−1, n−1)`;
для `n = 2` это `r + 1` против `2^r`. -/

/-- Число мультимножеств размера `r` из двух типов — `r + 1` (значение `f 0` из `0..r`). -/
theorem multiset_count_two (r : ℕ) :
    Nat.card {f : Fin 2 → ℕ // f 0 + f 1 = r} = r + 1 := by
  classical
  have h : {f : Fin 2 → ℕ // f 0 + f 1 = r} ≃ Fin (r + 1) := by
    refine ⟨fun f => ⟨f.1 0, by have := f.2; omega⟩,
      fun i => ⟨fun j => if j = 0 then (i : ℕ) else r - i, by simp; omega⟩, ?_, ?_⟩
    · intro f
      apply Subtype.ext
      funext j
      fin_cases j <;> simp [(f.2 : f.1 0 + f.1 1 = r)] <;> omega
    · intro i
      apply Fin.ext
      simp
  exact Nat.card_congr h |>.trans (Nat.card_fin _)

theorem commutative_count_two (r : ℕ) :
    Nat.card {f : Fin 2 → ℕ // f 0 + f 1 = r} ≤ Fintype.card (Fin r → Fin 2) := by
  rw [multiset_count_two, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  induction r with
  | zero => norm_num
  | succ r ih =>
    have : (r + 1) + 1 ≤ 2 ^ r + 2 ^ r := by linarith
    rw [pow_succ]
    linarith

end Hagi.Theory.MacroExpansion
