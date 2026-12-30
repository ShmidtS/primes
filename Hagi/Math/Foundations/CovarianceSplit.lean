import Mathlib.Tactic

/-!
# Ковариация, разложение по позициям и гессиан CE (слой 0)

Три скалярных факта, которые нужны всюду, где сравнивается **истинный** гессиан
кросс-энтропии с формулой кода:

* `ce_hessian_rayleigh_nonneg` -- квадратичная форма гессиана CE неотрицательна
  (это в точности неравенство Коши--Шварца для `sqrt(p_j)` и `sqrt(p_j)·d_j`);
* `cov_split_two_positions` -- «произведение сумм» по двум позициям раскладывается в
  сумму ковариаций **минус перекрёстный член**; перекрёстный член -- единственное
  отличие формулы кода от гессиана, он нулевой при одной позиции или при нулевых средних;
* `cov_code_lt_true` -- следствие: при строго положительных средних «произведение сумм»
  строго меньше суммы ковариаций, то есть матрица кода **систематически занижена**
  (и потому не PSD, когда ковариации малы).

Вынесено из `Model/SoftmaxPerturb.lean`, где жило в секции `PriorInit` рядом с
вероятностными утверждениями, хотя ни одно из трёх не ссылается на `softmax` -- это
чистый анализ над конечными суммами. Разрез файла слоя 4 на файлы слоя 4 запрещён
`LayerLint`, поэтому содержание уходит **вниз**, в слой 0.
-/

namespace Hagi.Math.Foundations.CovarianceSplit

theorem ce_hessian_rayleigh_nonneg {V : Type} [Fintype V] (p d : V → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hps : ∑ j, p j = 1) :
    0 ≤ (∑ j, p j * (d j) ^ 2) - (∑ j, p j * d j) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j => Real.sqrt (p j) * 1) (fun j => Real.sqrt (p j) * d j)
  have e1 : ∀ j, (Real.sqrt (p j) * 1) * (Real.sqrt (p j) * d j) = p j * d j := by
    intro j
    rw [mul_one, ← mul_assoc, ← Real.sqrt_mul (hp j), ← pow_two, Real.sqrt_sq (hp j)]
  have e2 : ∀ j, (Real.sqrt (p j) * 1) ^ 2 = p j := by
    intro j; rw [mul_one, Real.sq_sqrt (hp j)]
  have e3 : ∀ j, (Real.sqrt (p j) * d j) ^ 2 = p j * (d j) ^ 2 := by
    intro j
    rw [mul_pow, Real.sq_sqrt (hp j)]
  simp only [e1, e2, e3] at h
  rw [hps, one_mul] at h
  exact sub_nonneg.2 h

/-- **Разложение дефекта гессиана.** Для двух позиций с распределениями `p q` на `V`
и направлений `d e`: «произведение сумм» `E₂ - (m_p d + m_q d)(m_p e + m_q e)` равно
сумме ковариаций по позициям **минус перекрёстный член** `m_p d · m_q e + m_q d · m_p e`.
Перекрёстный член — единственное отличие формулы кода от гессиана; он обращается
в ноль при одной позиции или при нулевых средних. -/
theorem cov_split_two_positions {V : Type} [Fintype V] (p q d e : V → ℝ) :
    (∑ v, p v * d v * e v + ∑ v, q v * d v * e v)
        - ((∑ v, p v * d v) + ∑ v, q v * d v) * ((∑ v, p v * e v) + ∑ v, q v * e v)
      = ((∑ v, p v * d v * e v) - (∑ v, p v * d v) * (∑ v, p v * e v))
        + ((∑ v, q v * d v * e v) - (∑ v, q v * d v) * (∑ v, q v * e v))
        - ((∑ v, p v * d v) * (∑ v, q v * e v) + (∑ v, q v * d v) * (∑ v, p v * e v)) := by
  set A := ∑ v, p v * d v
  set B := ∑ v, q v * d v
  set C := ∑ v, p v * e v
  set D := ∑ v, q v * e v
  set P := ∑ v, p v * d v * e v
  set Q := ∑ v, q v * d v * e v
  ring


/-- **Следствие: гессиан кода занижен.** Если в обеих позициях средние `d` и `e` строго
положительны, то «произведение сумм» строго меньше суммы ковариаций — матрица кода
систематически сдвинута вниз (и потому не PSD, когда ковариации малы). -/
theorem cov_code_lt_true {V : Type} [Fintype V] (p q d e : V → ℝ)
    (hd1 : 0 < ∑ v, p v * d v) (hd2 : 0 < ∑ v, q v * d v)
    (he1 : 0 < ∑ v, p v * e v) (he2 : 0 < ∑ v, q v * e v) :
    (∑ v, p v * d v * e v + ∑ v, q v * d v * e v)
        - ((∑ v, p v * d v) + ∑ v, q v * d v) * ((∑ v, p v * e v) + ∑ v, q v * e v)
      < ((∑ v, p v * d v * e v) - (∑ v, p v * d v) * (∑ v, p v * e v))
        + ((∑ v, q v * d v * e v) - (∑ v, q v * d v) * (∑ v, q v * e v)) := by
  have h := cov_split_two_positions (V := V) p q d e
  set A := ∑ v, p v * d v
  set B := ∑ v, q v * d v
  set C := ∑ v, p v * e v
  set D := ∑ v, q v * e v
  rw [h]
  have : 0 < A * D + B * C := add_pos (mul_pos hd1 he2) (mul_pos hd2 he1)
  linarith

end Hagi.Math.Foundations.CovarianceSplit
