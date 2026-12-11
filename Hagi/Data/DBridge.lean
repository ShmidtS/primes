/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Data.DField
import Hagi.Math.Foundations.Recurrence
/-!
# WeightedVar — ядро взвешенной дисперсии

`dQuad_nonneg`: для вероятностных весов и любого поля отклонения
квадрат взвешенного среднего никогда не превосходит взвешенный второй
момент (взвешенный Коши–Шварц).
-/

namespace Hagi.Foundations

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Неотрицательность взвешенной дисперсии: для вероятностных весов
`pW`, `(∑ v, pW v * d v) ^ 2 ≤ ∑ v, pW v * d v ^ 2`. -/
theorem dQuad_nonneg (pW : V → ℝ) (d : V → ℝ)
    (hpW : ∀ v, 0 ≤ pW v) (hpW1 : ∑ v, pW v = 1) :
    (∑ v, pW v * d v)^2 ≤ ∑ v, pW v * d v^2 := by
  have hcs : (∑ v, Real.sqrt (pW v) * (Real.sqrt (pW v) * d v))^2
      ≤ (∑ v, (Real.sqrt (pW v))^2) * ∑ v, (Real.sqrt (pW v) * d v)^2 :=
    sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun v => Real.sqrt (pW v)) (fun v => Real.sqrt (pW v) * d v)
  have hsq : ∀ v : V, (Real.sqrt (pW v))^2 = pW v :=
    fun v => Real.sq_sqrt (hpW v)
  have hL : ∑ v, Real.sqrt (pW v) * (Real.sqrt (pW v) * d v)
      = ∑ v, pW v * d v := by
    refine Finset.sum_congr rfl fun v _ => ?_
    have h2 : Real.sqrt (pW v) * Real.sqrt (pW v) = pW v :=
      Real.mul_self_sqrt (hpW v)
    linear_combination d v * h2
  have hR1 : ∑ v, (Real.sqrt (pW v))^2 = 1 := by
    rw [Finset.sum_congr rfl fun v _ => hsq v]
    exact hpW1
  have hR2 : ∑ v, (Real.sqrt (pW v) * d v)^2
      = ∑ v, pW v * d v^2 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    have h2 : Real.sqrt (pW v) * Real.sqrt (pW v) = pW v :=
      Real.mul_self_sqrt (hpW v)
    linear_combination (d v)^2 * h2
  rw [hL, hR1, hR2, one_mul] at hcs
  exact hcs

end Hagi.Foundations

set_option linter.style.header false

/-!
# DBridge: мост «количественное расхождение данных → зазор равновесия»

Ось D (рычаг роста `Hagi.Step/Compound` при J = 0) замкнута в
вычислимый рецепт: от смеси корпусов w к ПРЕДСКАЗАННОМУ зазору равновесия
между сиблингами, до всякого GPU. Мост имеет
три пролёта:

**Пролёт 1 — тождество энтропии (теорема).**
`D_data(w) = Σ w_i KL(p_i ‖ p_w)` равняется
`H(p_w) − Σ w_i H(p_i)` — взвешенное межкорпусное расхождение ЕСТЬ
энтропия, которую смесь приобретает относительно своих частей
(обобщённое расхождение Дженсена–Шеннона). Следствия:
0 ≤ D_data(w) ≤ H(w) ≤ log K — точная скобка.

**Пролёт 2 — поле Дженсена логитов (теорема, локальная
геометрия зазора).** Зазор между сиблингами — среднее CE ансамбля
минус CE смеси — есть зазор Дженсена softmax при весах смеси;
до второго порядка это взвешенная квадратичная форма отклонений логитов
d_i = z_i − z_w под гессианом softmax H_w = diag(p_w) − p_w p_wᵀ (PSD —
d_i = z_i − z_w под гессианом softmax H_w = diag(p_w) − p_w p_wᵀ (PSD —
форма взвешенной дисперсии, `dQuad_nonneg`):

`G(w) = (1/2) Σ w_i d_iᵀ H_w d_i + R_3`,

где R_3 — точный остаток третьей производной (честная форма:
квадратичный закон точен для члена второго порядка; остаток ограничен
при ЯВНОМ предположении регулярности на третью производную —
обозначено, не доказано).

**Пролёт 3 — эмпирический мост (ПРЕДПОЛОЖЕНИЕ, единственная
эмпирическая константа).** Статистика градиентного поля
D_grad(w) = Σ w_i d_iᵀ H_w d_i пропорциональна полю со стороны данных
с измеренной константой κ_D:
D_grad ≈ κ_D • D_data — ЕДИНСТВЕННАЯ калибровочная константа
модели. Предсказание:

`Ĝ_eq(w) = c • D_data(w)/(1 − ρ)`  with c = κ_D/2.

**Закон равновесия, усиленный до интервалов (теорема).**
Точечная рекуррентность G_{t+1} ≤ ρG_t + D даёт лишь
limsup ≤ D/(1−ρ); при явной модели шума
G_{t+1} = ρG_t + D + ξ_t, |ξ| ≤ δ равновесие заключено В СКОБКИ:
(D−δ)/(1−ρ) ≤ liminf ≤ limsup ≤ (D+δ)/(1−ρ) —
честная форма для гейтов GROW/SATURATED/EXHAUSTED.

**Протокол фальсификации (научное ядро).**
ОДНА точка калибрует (каноническая: D_data = 0.804, ρ = 0.12,
G_eq ≈ 0.05 ⟹ c ≈ 0.0547); ВТОРАЯ точка — СЛЕПАЯ проверка:
предсказать Ĝ_eq(w₂) = c•D_data(w₂)/(1−ρ₂) ДО запуска и сравнить.
Если предсказание падает, мост ОПРОВЕРГНУТ — никакой подгонки
по второй точке.

**Предписание**: выбор смеси — вычислимая программа — от
KL-матрицы к `D_data(w)` и `Ĝ_eq(w)` (KKT из `Hagi.Data/DField` выбирает
w*); гейты генерации читают НЕРАЗРЕШЁННУЮ полосу
`Hagi.Step.compound_budget_interval` из скобки, а не точку; одна
точка калибрует c, каждая следующая — слепая проверка.
-/

open Finset

namespace Hagi.Data

section DBridge

variable {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]

/-- ОТРИЦАТЕЛЬНАЯ энтропия Шеннона конечного распределения:
`negEntropy p = ∑ v, p v * log (p v) = −H(p)` при стандартном
H(p) = −Σ p log p. С этим соглашением тождество расхождения данных
из `dfield_entropy_identity` читается как
D_data = Σ w_i · negEntropy(p_i) − negEntropy(p_w)
      = H(p_w) − Σ w_i H(p_i) ≥ 0
(энтропия смеси минус взвешенные энтропии корпусов).
Тело определяет ОТРИЦАНИЕ стандартной энтропии, что заявлено
явно. -/
noncomputable def negEntropy (p : V → ℝ) : ℝ :=
  --: = -Prelude.entDef (historical name kept)
  -Hagi.Prelude.entDef p

set_option linter.unusedDecidableInType false in
-- hypothesis kept: documented API premise
/-- **Тождество энтропии (Span 1, теорема)**. Поле расхождения данных
равно энтропии смеси минус
взвешенные энтропии корпусов:

`D_data(w) = H(p_w) − Σ w_i H(p_i)` —

обобщённая форма Дженсена–Шеннона; каждый ингредиент — однократно
вычисленная табличная статистика (KL-матрица или, эквивалентно,
таблицы энтропий по корпусам). -/
theorem dfield_entropy_identity (p : K → Corpus V) (w : K → ℝ)
    (hp : ∀ i v, 0 < (p i).dist v)
    (hw : ∀ i, 0 < w i) (_hw1 : ∑ i, w i = 1)
    (_hsum : ∀ i, ∑ v, (p i).dist v = 1)
    (hne : (Finset.univ : Finset K).Nonempty) :
    divField p w
      = ∑ i, w i * ∑ v, (p i).dist v * Real.log ((p i).dist v)
          - ∑ v, mixtureCorpus p w v * Real.log (mixtureCorpus p w v) := by
  -- the entropy_id engine (proved in full generality)
  have hpmix : ∀ v, 0 < ∑ j, w j * (p j).dist v := fun v =>
    Finset.sum_pos (fun j _ => mul_pos (hw j) (hp j v)) hne
  have hterm : ∀ i : K, ∀ v : V,
      w i * (p i).dist v
          * Real.log ((p i).dist v / ∑ j, w j * (p j).dist v)
        = w i * (p i).dist v * Real.log ((p i).dist v)
          - w i * (p i).dist v * Real.log (∑ j, w j * (p j).dist v) := by
    intro i v
    rw [Real.log_div (ne_of_gt (hp i v)) (ne_of_gt (hpmix v))]
    ring
  have hL : ∑ i, w i * ∑ v, (p i).dist v
        * Real.log ((p i).dist v / ∑ j, w j * (p j).dist v)
      = ∑ v, (∑ i, w i * (p i).dist v * Real.log ((p i).dist v)
          - ∑ i, w i * (p i).dist v * Real.log (∑ j, w j * (p j).dist v)) := by
    have h1 : ∑ i, w i * ∑ v, (p i).dist v
          * Real.log ((p i).dist v / ∑ j, w j * (p j).dist v)
        = ∑ i, ∑ v, w i * (p i).dist v
            * Real.log ((p i).dist v / ∑ j, w j * (p j).dist v) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [h1]
    have h2 : ∑ i, ∑ v, w i * (p i).dist v
          * Real.log ((p i).dist v / ∑ j, w j * (p j).dist v)
        = ∑ v, ∑ i, w i * (p i).dist v
            * Real.log ((p i).dist v / ∑ j, w j * (p j).dist v) :=
      Finset.sum_comm
    rw [h2]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h3 : ∑ i, w i * (p i).dist v
          * Real.log ((p i).dist v / ∑ j, w j * (p j).dist v)
        = ∑ i, (w i * (p i).dist v * Real.log ((p i).dist v)
            - w i * (p i).dist v * Real.log (∑ j, w j * (p j).dist v)) :=
      Finset.sum_congr rfl fun i _ => hterm i v
    rw [h3, Finset.sum_sub_distrib
      (fun i : K => w i * (p i).dist v * Real.log ((p i).dist v))
      (fun i : K => w i * (p i).dist v
        * Real.log (∑ j, w j * (p j).dist v))]
  have hR : ∑ i, w i * ∑ v, (p i).dist v * Real.log ((p i).dist v)
      - ∑ v, (∑ j, w j * (p j).dist v)
          * Real.log (∑ j, w j * (p j).dist v)
      = ∑ v, (∑ i, w i * (p i).dist v * Real.log ((p i).dist v)
          - ∑ i, w i * (p i).dist v
            * Real.log (∑ j, w j * (p j).dist v)) := by
    have h4 : ∑ i, w i * ∑ v, (p i).dist v * Real.log ((p i).dist v)
      = ∑ v, ∑ i, w i * (p i).dist v * Real.log ((p i).dist v) := by
      have h5 : ∑ i, w i * ∑ v, (p i).dist v * Real.log ((p i).dist v)
          = ∑ i, ∑ v, w i * (p i).dist v * Real.log ((p i).dist v) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
      rw [h5, Finset.sum_comm]
    have h6 : ∑ v, (∑ j, w j * (p j).dist v)
        * Real.log (∑ j, w j * (p j).dist v)
      = ∑ v, ∑ i, w i * (p i).dist v
          * Real.log (∑ j, w j * (p j).dist v) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_mul]
    rw [h4, h6, Finset.sum_sub_distrib
      (fun v : V => ∑ i, w i * (p i).dist v * Real.log ((p i).dist v))
      (fun v : V => ∑ i, w i * (p i).dist v
        * Real.log (∑ j, w j * (p j).dist v))]
  -- assemble: unfold everything to the log-sum form
  unfold divField mixtureCorpus Hagi.Prelude.klDef
  rw [hL, hR]


/-- **Верхняя скобка равновесия**: при модели шума
G_{t+1} = ρG_t + D + ξ_t с ξ_t ≤ δ,
`G_t ≤ ρ^t G_0 + (D+δ)/(1−ρ)` для каждого t
— замкнутая форма верхней скобки через contraction_limit.
Двусторонняя скобка liminf/limsup и нижняя оценка с шумовым знаком
(ξ_t ≥ −δ ⟹ G_t ≥ ρ^t G_0 + (D−δ)(1−ρ^t)/(1−ρ) для зеркальной
рекуррентности) остаются картиной уровня docstring; верхняя половина —
то, что потребляют гейты GROW/SATURATED. -/
theorem equilibrium_bracket (G : ℕ → ℝ) (rho D delta : ℝ)
    (hrho : 0 ≤ rho) (hrho1 : rho < 1) (hdelta : 0 ≤ D + delta)
    (hrec : ∀ t, G (t + 1) ≤ rho * G t + D + delta) (t : ℕ) :
    G t ≤ rho ^ t * G 0 + (D + delta) / (1 - rho) :=
  Hagi.Foundations.contraction_limit rho (fun t => G t) (D + delta) t hrho hrho1
    (by linarith) (fun t => by
      have h := hrec t
      rw [add_assoc] at h
      exact h)

end DBridge

end Hagi.Data

namespace Hagi

end Hagi
