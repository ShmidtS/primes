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

end Hagi.Theory.MacroExpansion
