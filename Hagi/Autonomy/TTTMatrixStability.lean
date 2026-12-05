import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic

/-!
# TTTMatrixStability — BIBO-устойчивость test-time training для матричных операторов

`Autonomy.TTTStability` доказана только для скалярного `W : ℝ` (`abs W ≤ 1`). Адаптация
в TTT — матрица (лонг-контекст `W ΔW`, LoRA-подобные волокна). Ниже — честная версия
для оператора `W : E →L[ℝ] E` (E = EuclideanSpace, норма CLM = спектральная норма матрицы
`toEuclideanCLM`, `Matrix.l2_opNorm_toEuclideanCLM` — rfl): `‖W‖ ≤ 1` ⇒
`‖Wᵀ v‖ ≤ ‖v‖` для любого `T`, и то же для композиции разных операторов. Это критерий
«адаптация не усиливает вход» — тест на взрыв активаций при TTT.
-/

namespace Hagi.Autonomy

open scoped InnerProductSpace
open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- **Операторная норма степеней**: `‖W ^ T‖ ≤ ‖W‖ ^ T`. -/
theorem ttt_clm_product_norm_pow (W : (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)) (T : ℕ) :
    ‖W ^ T‖ ≤ ‖W‖ ^ T := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hp : W ^ (T + 1) = (W ^ T).comp W := by rw [pow_succ]; rfl
    rw [hp]
    refine le_trans (ContinuousLinearMap.opNorm_comp_le (W ^ T) W) ?_
    calc ‖W ^ T‖ * ‖W‖ ≤ (‖W‖ ^ T) * ‖W‖ := mul_le_mul_of_nonneg_right ih (norm_nonneg _)
      _ = ‖W‖ ^ (T + 1) := by rw [pow_succ]

/-- **BIBO**: если `‖W‖ ≤ 1`, то `‖Wᵀ v‖ ≤ ‖v‖` для всех `T`. -/
theorem ttt_clm_bibo (W : (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)) (hW : ‖W‖ ≤ 1)
    (v : EuclideanSpace ℝ n) (T : ℕ) : ‖(W ^ T) v‖ ≤ ‖v‖ := by
  have hpow : ‖W ^ T‖ ≤ 1 :=
    (ttt_clm_product_norm_pow W T).trans ((pow_le_pow_left₀ (norm_nonneg W) hW T).trans_eq (one_pow T))
  exact ((W ^ T).le_opNorm v).trans ((mul_le_mul_of_nonneg_right hpow (norm_nonneg v)).trans_eq (one_mul _))

/-- **Матричный мостик**: для `W : Matrix n n ℝ` с операторной нормой `≤ 1` (норма CLM
`Matrix.toEuclideanCLM W`) обновление TTT `Wᵀ v` не усиливает вход. -/
theorem ttt_matrix_bibo (W : Matrix n n ℝ)
    (hW : ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) W : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)‖ ≤ 1) (v : EuclideanSpace ℝ n) (T : ℕ) :
    ‖((Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) W : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) ^ T) v‖ ≤ ‖v‖ :=
  ttt_clm_bibo _ hW v T

/-- **Цепочка операторов**: композиция `W_{T−1} ⋯ W₀` с `‖W t‖ ≤ 1` не усиливает вход. -/
theorem ttt_clm_chain_bounded (W : ℕ → (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n))
    (hW : ∀ t, ‖W t‖ ≤ 1) (v : EuclideanSpace ℝ n) (T : ℕ) :
    ‖((List.map W (List.range T)).foldr (· * ·) (1 : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)) v‖ ≤ ‖v‖ := by
  have hnorm : ∀ T : ℕ, ‖(List.map W (List.range T)).foldr (· * ·) (1 : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)‖ ≤ 1 := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      have hprod : (List.map W (List.range (T + 1))).foldr (· * ·)
            (1 : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) =
          ((List.map W (List.range T)).foldr (· * ·) 1).comp (W T) := by
        have hgen : ∀ (l : List (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)),
            l.foldr (· * ·) (W T) = (l.foldr (· * ·) 1) * (W T) := by
          intro l
          induction l with
          | nil => simp
          | cons a l ih => simp [mul_assoc, ih]
        simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
          List.foldr_append, List.foldr_cons, List.foldr_nil, mul_one]
        exact hgen _
      rw [hprod]
      exact (ContinuousLinearMap.opNorm_comp_le _ (W T)).trans ((mul_le_mul ih (hW T) (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1))
  have hP := ((List.map W (List.range T)).foldr (· * ·) 1 :
      EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n).le_opNorm v
  exact hP.trans
    ((mul_le_mul_of_nonneg_right (hnorm T) (norm_nonneg v)).trans_eq (one_mul _))


