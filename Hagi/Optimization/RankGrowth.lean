/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Mathlib.Tactic


/-!
# Прирост ранга при ортогональном росте

Формальное ядро работы "What Does Model Growth Really Add?
Functional Capacity Beyond Parameters" (arXiv:2607.14571):
рост с нулевым гейтом, сохраняющий функцию, добавляет ровно `K` новых
функционально независимых направлений — здесь формализовано как
прирост ранга у сложенного функционального якобиана при
ОРТОГОНАЛЬНОЙ поперечности (новые направления дормантны:
ортогональны старому пространству строк).

`rank_orthogonal_growth`: если `k` новых строк линейно
независимы и каждая ортогональна всем старым строкам, то
сложенная матрица имеет ранг ровно `rank M + k`.

Мораль о декомпозиции (главный тезис работы, отражённый
в форме теоремы): capacity (ранг) растёт, а старая функция
(пространство строк M) не тронута — прирост точный,
а не неравенство.

## References

[1] arXiv:2607.14571 (2026).
-/

open Matrix

open Finset

namespace Hagi.Optimization

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Вертикальная стопка из `M : Matrix m n ℝ` и `R : Matrix k n ℝ`
как матрица над `m ⊕ k` — выросший функциональный якобиан. -/
def stackRows {k : Type*} [Fintype k] [DecidableEq k]
    (M : Matrix m n ℝ) (R : Matrix k n ℝ) : Matrix (m ⊕ k) n ℝ :=
  Matrix.of fun i c => Sum.elim (fun x => M x c) (fun y => R y c) i

/-- Новые направления дормантны: каждая новая строка
ортогональна каждой старой строке (явное скалярное произведение). -/
def OrthRows {k : Type*} [Fintype k]
    (M : Matrix m n ℝ) (R : Matrix k n ℝ) : Prop :=
  ∀ i j, ∑ c, M i c * R j c = 0

/-- **Прирост ранга при ортогональном росте**: при
`k` линейно независимых новых строках, ортогональных всем старым
строкам, сложенный якобиан имеет ранг РОВНО
`M.rank + k` — capacity растёт на полное число
добавленных направлений, а старое пространство строк не тронуто. -/
theorem rank_orthogonal_growth {k : Type*} [Fintype k] [DecidableEq k]
    (M : Matrix m n ℝ) (R : Matrix k n ℝ)
    (hind : LinearIndependent ℝ R.row)
    (horth : OrthRows M R) :
    (stackRows M R).rank = M.rank + Fintype.card k := by
  classical
  -- области значений строк стека — объединение двух областей
  have hrange : Set.range (stackRows M R).row
      = Set.range M.row ∪ Set.range R.row := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      cases i with
      | inl i => exact Or.inl ⟨i, rfl⟩
      | inr j => exact Or.inr ⟨j, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr j, rfl⟩
  -- ортогональность оболочек строк (индукция по обеим оболочкам)
  have hdotgen : ∀ v ∈ Submodule.span ℝ (Set.range M.row),
      ∀ w ∈ Submodule.span ℝ (Set.range R.row),
      ∑ c, v c * w c = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        intro w hw
        induction hw using Submodule.span_induction with
        | mem y hy =>
            obtain ⟨j, rfl⟩ := hy
            exact horth i j
        | zero => simp
        | add y z _ _ hy hz =>
            rw [show ∑ c, M.row i c * (y + z) c = ∑ c, M.row i c * y c
              + ∑ c, M.row i c * z c from by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun c _ => by rw [Pi.add_apply]; ring]
            rw [hy, hz]
            ring
        | smul d y _ hy =>
            rw [show ∑ c, M.row i c * (d • y) c = d * ∑ c, M.row i c * y c from by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun c _ => by rw [Pi.smul_apply, smul_eq_mul]; ring]
            rw [hy]
            ring
    | zero => intro w _; simp
    | add x y _ _ ihx ihy =>
        intro w hw
        rw [show ∑ c, (x + y) c * w c = ∑ c, x c * w c + ∑ c, y c * w c from by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun c _ => by rw [Pi.add_apply]; ring]
        rw [ihx w hw, ihy w hw]
        ring
    | smul d x _ ihx =>
        intro w hw
        rw [show ∑ c, (d • x) c * w c = d * ∑ c, x c * w c from by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by rw [Pi.smul_apply, smul_eq_mul]; ring]
        rw [ihx w hw]
        ring
  -- значит, пересечение тривиально (ортогональный себе вектор равен 0)
  have hinf : Submodule.span ℝ (Set.range M.row)
      ⊓ Submodule.span ℝ (Set.range R.row) = ⊥ := by
    refine Submodule.ext fun v => ⟨fun hv => ?_, fun hv => ?_⟩
    · have hzero : ∑ c, v c * v c = 0 := hdotgen v hv.1 v hv.2
      have hall := (Finset.sum_eq_zero_iff_of_nonneg
        (fun c _ => mul_self_nonneg (v c))).mp hzero
      have hv0 : v = 0 := by
        funext c
        exact mul_self_eq_zero.mp (hall c (mem_univ c))
      rw [hv0]
      simp
    · rw [Submodule.mem_bot] at hv
      rw [hv]
      simp
  -- ранг = finrank оболочки строк; оболочка распадается в объединение
  rw [Matrix.rank_eq_finrank_span_row, hrange, Submodule.span_union]
  rw [Matrix.rank_eq_finrank_span_row M]
  have hfs := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℝ (Set.range M.row))
    (Submodule.span ℝ (Set.range R.row))
  rw [hinf] at hfs
  simp at hfs
  rw [finrank_span_eq_card hind] at hfs
  linarith

/-!
## Направления роста автоматически безопасны

Мост между `rank_orthogonal_growth` (новые дормантные
строки растят функциональную capacity) и ограничениями SafeQP
на старые домены: ЛЮБОЕ направление обновления, лежащее в линейной
оболочке новых (ортогональных старым градиентам) направлений,
мешает КАЖДОМУ защищённому старому градиенту ровно на нуль —
новая capacity и сохранение старой функции совместимы по построению.
Росту не нужно платить бюджет безопасности.
-/

/-- Если каждое из `k` направлений роста `u` ортогонально
всем защищённым градиентам `g i`, то каждое обновление `d` из
их линейной оболочки удовлетворяет всем жёстким ограничениям SafeQP
(`ε = 0`): нулевое мешание старым доменам. -/
theorem span_growth_zero_interference {α κ : Type*}
    [Fintype α] [Fintype κ]
    (g : α → (n → ℝ)) (u : κ → (n → ℝ))
    (horth : ∀ i j, ∑ c, g i c * u j c = 0)
    (d : n → ℝ)
    (hd : d ∈ Submodule.span ℝ (Set.range u)) :
    ∀ i, ∑ c, g i c * d c = 0 := by
  intro i
  induction hd using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact horth i j
  | zero => simp
  | add x y _ _ ihx ihy =>
      rw [show ∑ c, g i c * (x + y) c = ∑ c, g i c * x c
        + ∑ c, g i c * y c from by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => by rw [Pi.add_apply]; ring]
      rw [ihx, ihy]
      ring
  | smul a x _ ihx =>
      rw [show ∑ c, g i c * (a • x) c = a * ∑ c, g i c * x c from by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by
          rw [Pi.smul_apply, smul_eq_mul]; ring]
      rw [ihx]
      ring

end Hagi.Optimization

