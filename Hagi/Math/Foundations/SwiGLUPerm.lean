import Mathlib.Tactic

/-!
# Симметрия SwiGLU по перестановке скрытых каналов (слой 0)

SwiGLU-блок: `f(x) = Σ_k silu(x·Wg k)·(x·Wu k)·Wd k`, где
`silu(y) = y / (1 + e^{−y})`.

Скрытые каналы `k` нумерованы произвольно, поэтому одновременная перестановка
строк `Wg`, `Wu`, `Wd` (одна и та же `π` на всех трёх) **не меняет функцию** --
это точная симметрия, а не приближение. Обратное тоже верно и важно практически:
наивный мердж двух блоков **без** выравнивания каналов (берутся `Wg` одного,
`Wu` другого) даёт **другую** функцию, поэтому «слияние» нейронов обязано
согласовывать перестановку.

Модуль вынесен из `Architecture/AlignedMerge.lean`: содержимое — чистый анализ
над `ℝ` без единой зависимости от архитектурных объектов, и его должны уметь
переиспользовать слои 1…8 (`LayerLint` разрешает импорт только из строго нижнего
слоя, поэтому оставить его в `Architecture` (2) и вынести в другой файл слоя 2
было бы незаконно).
-/

namespace Hagi.Math.Foundations.SwiGLUPerm

/-- SwiGLU-блок со скрытой шириной `K`: `f(x) = Σ_k silu(x·Wg k)·(x·Wu k)·Wd k`. -/
noncomputable def swiglu (K : ℕ) (Wg Wu Wd : Fin K → ℝ) (x : ℝ) : ℝ :=
  ∑ k, (x * Wg k) / (1 + Real.exp (-(x * Wg k))) * (x * Wu k) * Wd k

/-- **Перестановка скрытых каналов — симметрия SwiGLU:** любая `π` одновременно на
`Wg, Wu, Wd` не меняет функцию. -/
theorem swiglu_perm_invariant (K : ℕ) (Wg Wu Wd : Fin K → ℝ) (π : Equiv.Perm (Fin K)) (x : ℝ) :
    swiglu K (fun k => Wg (π k)) (fun k => Wu (π k)) (fun k => Wd (π k)) x = swiglu K Wg Wu Wd x := by
  unfold swiglu
  exact Fintype.sum_equiv π _ _ (fun k => by simp)

/-- **Наивный мердж без выравнивания ломает функцию.** A: `Wg = (1, 0)`, `Wu = (0, 1)`,
`Wd = (1, 1)`; B = A с перестановкой каналов (`f^B = f^A = 0`). Наивный мердж
`(Wg^A, Wu^B, Wd^A)` даёт `silu(x)·x` — не равно ни `f^A`, ни `f^B`. -/
theorem swiglu_naive_merge_mismatch (x : ℝ) (hx : x ≠ 0) :
    swiglu 2 (fun k => if k = 0 then 1 else 0) (fun k => if k = 0 then 0 else 1) (fun _ => 1) x = 0
    ∧ swiglu 2 (fun k => if k = 0 then 0 else 1) (fun k => if k = 0 then 1 else 0) (fun _ => 1) x = 0
    ∧ swiglu 2 (fun k => if k = 0 then 1 else 0) (fun k => if k = 0 then 1 else 0) (fun _ => 1) x ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold swiglu; simp
  · unfold swiglu; simp
  · unfold swiglu
    have h0 : (0 : Fin 2) ≠ 1 := by decide
    have h1 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h0, h1, ite_false, ite_true, mul_one, mul_zero, zero_mul, add_zero, Fin.sum_univ_two]
    have he : (0:ℝ) < 1 + Real.exp (-x) := by positivity
    have hd : x / (1 + Real.exp (-x)) ≠ 0 := div_ne_zero hx he.ne'
    simpa [mul_comm, mul_one] using mul_ne_zero hx (mul_ne_zero hd one_ne_zero)

end Hagi.Math.Foundations.SwiGLUPerm