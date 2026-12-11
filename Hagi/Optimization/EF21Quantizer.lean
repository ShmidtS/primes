/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/

import Hagi.Energy.Ternary
import Mathlib.Tactic
import Hagi.Math.Foundations.Recurrence

/-!
# EF21 Markov feedback: сжимающие компрессоры и сертифицированный спуск


Среднескоростной цикл обучения целевой архитектуры сжимает градиент
через канал с обратной связью по ошибке (марковский канал в стиле EF21),
прежде чем его потребляет тело Muon. Этот файл сертифицирует абстрактный
слой этого цикла:

* `IsContractive` — контракт сжимающего компрессора
  `‖C u − u‖₂ ≤ (1 − α) ‖u‖₂` на простом носителе `n → ℝ`
  (квадрат L2 записан явными суммами — без игр с приведениями).
* Конкретные экземпляры: тождественный (`α = 1`), нулевой компрессор
  (`α = 0`) и масштабирующий компрессор `u ↦ c • u` (`α = c`,
  `c ∈ [0, 1]` — честный невырожденный экземпляр).
* `ef21_update_norm_le` — перенос сжатия за один шаг для марковского
  обновления `v + C (g − v)`: вектор момента остаётся в пределах
  ошибки компрессора `(1 − α)` от свежего градиента.
* `ef21_lyapunov_descent` — спуск значения функции за один шаг для
  L-гладкой цели при дефекте выравнивания градиента `δ` и дефекте
  нормы, с ЯВНЫМИ константами
  `(η/2)(1 − 2Lη)` и `(η/2)(1 + 2Lη)` в режиме `η ≤ 1/(2L)`.
* `ef21_pl_linear_rate` — линейная скорость при условии PL с явным
  сжатием `ρ = 1 − 2μc₁ + c₂cδ ∈ [0, 1)` при гейте доминирования
  `c₂cδ < 2μc₁` и ограничении `2μc₁ ≤ 1`; рекурсия делегируется
  канону `Hagi.Foundations.recurrence_pure`.

Честная граница: мост к РЕАЛЬНЫМ экземплярам квантователей построен
ниже: TopK с фиксированным носителем и тернарный подъём `qTernVec`
сжимающие с `α = 0`, а НЕ с `α > 0` (оба опровергнуты явными
свидетелями), и контракт аддитивной ошибки `IsInexactCompressor`
проводит их через `ef21_inexact_descent`. Что остаётся только
задокументированным: относительная сжимаемость с масштабом на вектор
(`c < 1`, маршрут литературы по EF21) и неточный экземпляр с
насыщающимся хвостом (доказан в энергетической форме в
`Hagi/Runtime/TernaryExact.lean` (`ternary_split_le`). Игрушечная
теория EF на квадратичной функции (`Hagi/Theory/Compression.lean`:
точное телескопирование, перенос качества на квадратичных функциях)
не подключена к этому абстрактному контракту.
-/

set_option linter.style.header false

namespace Hagi.Optimization.EF21Markov

section Contract

variable {n : Type*} [Fintype n]

/--  Контракт сжимающего компрессора EF21 на простом носителе:
`‖C u − u‖₂² ≤ (1 − α)² ‖u‖₂²` для каждого `u`. -/
def IsContractive (C : (n → ℝ) → (n → ℝ)) (α : ℝ) : Prop :=
  ∀ u : n → ℝ, ∑ i, (C u i - u i) ^ 2 ≤ (1 - α) ^ 2 * ∑ i, u i ^ 2

/--  Тождественный — идеальный компрессор: `α = 1`. -/
theorem contractive_id : IsContractive (fun u : n → ℝ => u) (1 : ℝ) := by
  intro u
  simp only [sub_self]
  norm_num

/--  Нулевой компрессор — вырожденный: `α = 0` (вся ошибка
сохранена, ничего не отброшено сжатием). -/
theorem contractive_zero : IsContractive (fun _ => (0 : n → ℝ)) (0 : ℝ) := by
  intro u
  simp only [Pi.zero_apply, zero_sub]
  rw [Finset.sum_congr rfl (fun i _ => (neg_sq (u i)).symm), sub_zero, one_pow, one_mul]

/--  Масштабирующий компрессор `u ↦ c • u` сжимающий с `α = c` для
каждого `c ∈ [0, 1]` — невырожденный экземпляр с промежуточным
сжатием строго между тождественным и нулевым концами. -/
theorem contractive_scale (c : ℝ) (_hc : 0 ≤ c) :
    IsContractive (fun u : n → ℝ => c • u) c := by
  intro u
  simp only [Pi.smul_apply, smul_eq_mul]
  have h : ∀ i : n, (c * u i - u i) ^ 2 = (1 - c) ^ 2 * u i ^ 2 :=
    fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.mul_sum]

end Contract

section Step

variable {n : Type*} [Fintype n]

/--  Перенос сжатия за один шаг для марковского обновления EF21: после
`v_{t+1} = v_t + C (g − v_t)` вектор момента отстоит от свежего
градиента не дальше, чем на расстояние сжатия:
`‖v_{t+1} − g‖₂² ≤ (1 − α)² ‖g − v_t‖₂²`. Точно — без запаса. -/
theorem ef21_update_norm_le (C : (n → ℝ) → (n → ℝ)) (α : ℝ)
    (hC : IsContractive C α) (v g : n → ℝ) :
    ∑ i, (v i + C (g - v) i - g i) ^ 2
      ≤ (1 - α) ^ 2 * ∑ i, (g i - v i) ^ 2 := by
  have h := hC (g - v)
  have hexp : ∀ i : n,
      (v i + C (g - v) i - g i) ^ 2 = (C (g - v) i - (g i - v i)) ^ 2 :=
    fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => hexp i)]
  exact h

/--  Спуск по Ляпунову (значения функции), один шаг, в форме посылок:
неравенство шага L-гладкости `hsm` для сжатого направления `w`,
дефект выравнивания градиента `δ` (`hal`: `⟪g, w⟫ ≥ s² − sδ`, где
`s² = ‖g‖₂²`) и дефект нормы `hnorm` дают при `η ≤ 1/(2L)`:

`f' ≤ f − (η/2)(1 − 2Lη)·‖g‖₂² + (η/2)(1 + 2Lη)·δ²`.

Константа запаса точная: разность двух частей точной оценки равна
`η/2 · (1 + Lη) · (s − δ)² / 2 ≥ 0`
(доказательство: тождество ring + Коши `2sδ ≤ s² + δ²`). -/
theorem ef21_lyapunov_descent {n : Type*} [Fintype n]
    (L η δ s : ℝ) (hL : 0 < L) (hη : 0 < η) (_hηL : η ≤ 1 / (2 * L))
    (f f' : ℝ) (g w : n → ℝ)
    (hsm : f' ≤ f - η * (∑ i, g i * w i) + L * η ^ 2 / 2 * ∑ i, w i ^ 2)
    (hsq : s ^ 2 = ∑ i, g i ^ 2) (_hsn : 0 ≤ s) (_hδ : 0 ≤ δ)
    (hal : s ^ 2 - s * δ ≤ ∑ i, g i * w i)
    (hnorm : ∑ i, w i ^ 2 ≤ (s + δ) ^ 2) :
    f' ≤ f - η / 2 * (1 - 2 * L * η) * ∑ i, g i ^ 2
      + η / 2 * (1 + 2 * L * η) * δ ^ 2 := by
  have hηI : η * (s ^ 2 - s * δ) ≤ η * ∑ i, g i * w i :=
    mul_le_mul_of_nonneg_left hal hη.le
  have hW2 : L * η ^ 2 / 2 * ∑ i, w i ^ 2
      ≤ L * η ^ 2 / 2 * (s + δ) ^ 2 :=
    mul_le_mul_of_nonneg_left hnorm (by positivity)
  have hsm2 : f' ≤ f - η * (s ^ 2 - s * δ)
      + L * η ^ 2 / 2 * (s + δ) ^ 2 := by
    linarith
  have h2sd : 2 * s * δ ≤ s ^ 2 + δ ^ 2 := by
    nlinarith [sq_nonneg (s - δ)]
  rw [show f - η / 2 * (1 - 2 * L * η) * ∑ i, g i ^ 2
        + η / 2 * (1 + 2 * L * η) * δ ^ 2
      = f - η * (s ^ 2 - s * δ) + L * η ^ 2 / 2 * (s + δ) ^ 2
        + η / 2 * (1 + L * η) * (s - δ) ^ 2 from by
      rw [← hsq]
      ring]
  have hnn : 0 ≤ η / 2 * (1 + L * η) * (s - δ) ^ 2 := by
    have hLη : 0 ≤ 1 + L * η := by nlinarith
    positivity
  linarith [hsm2, hnn]

end Step

section Rate

/--  Линейная скорость при условии PL для сжатого цикла EF21-Маркова,
в форме посылок. При спуске на шаг `E(t+1) ≤ E t − c₁·G t + c₂·D t`
(`G` — квадрат нормы градиента, `D` — квадрат ошибки компрессора),
доминировании PL `2μ(E t − E*) ≤ G t`, доминировании ошибки
`D t ≤ cδ·(E t − E*)`, гейте доминирования `c₂·cδ < 2μ·c₁` и ограничении `2μ·c₁ ≤ 1`:

`E t − E* ≤ ρ^t · (E 0 − E*)` с ЯВНОЙ скоростью
`ρ = 1 − 2μ·c₁ + c₂·cδ ∈ [0, 1)`.

Рекурсия делегирована канону `Hagi.Foundations.recurrence_pure`. -/
theorem ef21_pl_linear_rate (E G D : ℕ → ℝ) (Estar c1 c2 μ cδ : ℝ)
    (_hμ : 0 < μ) (hc1 : 0 < c1) (hc2 : 0 ≤ c2) (hcδ : 0 ≤ cδ)
    (hE : ∀ t, Estar ≤ E t)
    (hstep : ∀ t, E (t + 1) ≤ E t - c1 * G t + c2 * D t)
    (hPL : ∀ t, 2 * μ * (E t - Estar) ≤ G t)
    (hD : ∀ t, D t ≤ cδ * (E t - Estar))
    (hgate : c2 * cδ < 2 * μ * c1) (hcap : 2 * μ * c1 ≤ 1) (t : ℕ) :
    E t - Estar ≤ (1 - 2 * μ * c1 + c2 * cδ) ^ t * (E 0 - Estar) := by
  have hc2cδ : 0 ≤ c2 * cδ := mul_nonneg hc2 hcδ
  have hrho : 0 ≤ 1 - 2 * μ * c1 + c2 * cδ := by
    linarith
  have hrho1 : 1 - 2 * μ * c1 + c2 * cδ < 1 := by nlinarith [hgate]
  have hrec : ∀ k, E (k + 1) - Estar
      ≤ (1 - 2 * μ * c1 + c2 * cδ) * (E k - Estar) := by
    intro k
    have hEk : (0:ℝ) ≤ E k - Estar := by
      have := hE k
      linarith
    have hGk := hPL k
    have hDk := hD k
    have hst := hstep k
    have hc2D : c2 * D k ≤ c2 * cδ * (E k - Estar) := by
      nlinarith [hDk, hc2]
    nlinarith
  exact Hagi.Foundations.recurrence_pure (1 - 2 * μ * c1 + c2 * cδ)
    (fun k => E k - Estar) t hrho (fun k _ => hrec k)

end Rate

end Hagi.Optimization.EF21Markov

set_option linter.style.header false
set_option linter.style.openClassical false

/-!
# Экземпляры компрессоров-квантователей для EF21


Мост от РЕАЛЬНЫХ квантователей (тернарное округление,
разрежитель TopK) к марковскому контракту EF21 `IsContractive`.
Честная математика:

* `topK` (маска с фиксированным носителем) сжимающий при `alpha = 0`
  (`topK_contractive`): обнуление хвоста никогда не увеличивает. Он НЕ сжимающий
  ни при каком `alpha in (0, 1]` (`topK_not_contractive_pos`): вектор, целиком
  лежащий на хвосте, теряется полностью.
* `qTernVec` — векторный подъём тернарного квантователя
  `s * roundTern (./s)`, та же формула, что `Hagi.Runtime.qTern`
  (повторно сформулирован: DAG слоёв позволяет `Optimization`
  импортировать `Energy`, но не `Runtime`) — сжимающий при `alpha = 0`
  (`qTernVec_contractive_zero`, покоординатно
  `|x - s*roundTern (x/s)| <= |x|`). Он НЕ сжимающий ни при каком
  `alpha in (0, 1]` (`qTernVec_not_contractive`): свидетель полушага `u = s/2`
  округляется в `0`, сохраняя `|Q u - u| = |u|`. Относительная
  сжимаемость `|Q u - u| <= c|u|` с `c < 1` ОПРОВЕРГНУТА для простого
  округления — в литературе по EF21 это решается масштабом на вектор, что
  здесь НЕ моделируется (задокументированная граница).
* `IsInexactCompressor` — контракт аддитивной ошибки
  `|C u - u|_2 <= (1-alpha)|u|_2 + eps`, которому квантователи реально
  удовлетворяют: `inexact_of_contractive` вкладывает точные
  сжимающие операторы (eps = 0), `ef21_update_norm_le_inexact` переносит
  его через марковское обновление, `ef21_inexact_descent` выводит спуск по Ляпунову за один шаг
  (дефекты выравнивания и нормы выводятся из неточной оценки через
  Коши–Буняковского, затем подаются в `ef21_lyapunov_descent`).
* Экземпляры: `topK_inexact`, `qTernVec_inexact` (alpha = 0, eps = 0) и бюджет
  полушага в диапазоне `qTernVec_error_inrange` (`|Q u - u|_2 <= sqrt(n)*s/2`
  при `|u i| <= 3s/2`). Форма с насыщающимся хвостом (без предположения о
  диапазоне) — `ternary_split_le` в `Hagi/Runtime/TernaryExact.lean`
  (энергетическая форма); её подключение к этому контракту требует
  слой Runtime и остаётся документированным, а не доказанным,
  здесь.
-/

namespace Hagi.Optimization.EF21Quantizer

open Finset Real

section TopK

variable {n : Type*} [Fintype n] [DecidableEq n]

/--  Компрессор TopK с фиксированным носителем: сохраняет координаты в
носителе `S` и обнуляет хвост. (Адаптивный argmax-TopK из литературы
выбирает `S` для каждого вектора; доказательство сжимаемости при
alpha = 0 ниже не зависит от носителя, поэтому форма с
фиксированным носителем его переносит.) -/
def topK (S : Finset n) (u : n → ℝ) : n → ℝ :=
  fun i => if i ∈ S then u i else 0

/--  TopK сжимающий при `alpha = 0`: отбрасывание хвостовых координат
никогда не увеличивает — `|topK S u - u|_2 <= |u|_2` для каждого `u`. -/
theorem topK_contractive (S : Finset n) :
    EF21Markov.IsContractive (topK S) 0 := by
  intro u
  have h : ∀ i : n, (topK S u i - u i) ^ 2 ≤ u i ^ 2 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [topK, hi, ite_true]; ring_nf; positivity
    · have e : topK S u i - u i = -u i := by simp [topK, hi]
      rw [e, neg_sq]
  have h' := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i)
  rw [show (1 - (0:ℝ)) ^ 2 * ∑ i, u i ^ 2 = ∑ i, u i ^ 2 by norm_num]
  exact h'

/--  TopK НЕ сжимающий ни при каком `alpha in (0, 1]`, если носитель
пропускает координату: вектор на хвосте теряется полностью, так что
`|Q u - u| = |u|` точно. -/
theorem topK_not_contractive_pos (S : Finset n) (hne : S ≠ Finset.univ)
    (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) :
    ¬EF21Markov.IsContractive (topK S) α := by
  intro h
  have hw := h (fun i => if i ∈ S then (0:ℝ) else 1)
  have hQ : topK S (fun i => if i ∈ S then (0:ℝ) else 1) = 0 := by
    funext i
    by_cases hi : i ∈ S
    · simp [topK, hi]
    · simp [topK, hi]
  simp only [hQ, Pi.zero_apply, zero_sub, neg_sq] at hw
  obtain ⟨i, hi⟩ : ∃ i, i ∉ S := by
    by_contra hcon
    exact hne (Finset.eq_univ_of_forall fun j =>
      Classical.byContradiction fun hc => hcon ⟨j, hc⟩)
  have hpos : (0:ℝ) < ∑ j, (if j ∈ S then (0:ℝ) else 1) ^ 2 := by
    have hterm : (0:ℝ) < (if i ∈ S then (0:ℝ) else 1) ^ 2 := by
      have : ¬ i ∈ S := hi
      simp [this]
    have hle : (0:ℝ) ≤ ∑ j, (if j ∈ S then (0:ℝ) else 1) ^ 2 :=
      Finset.sum_nonneg (fun j _ => by
        by_cases hj : j ∈ S <;> simp [hj] <;> positivity)
    have hsing : (if i ∈ S then (0:ℝ) else 1) ^ 2
        ≤ ∑ j, (if j ∈ S then (0:ℝ) else 1) ^ 2 :=
      Finset.single_le_sum
        (f := fun j => (if j ∈ S then (0:ℝ) else 1) ^ 2)
        (fun j _ => by by_cases hj : j ∈ S <;> simp [hj] <;> positivity)
        (Finset.mem_univ i)
    simp only [hi, ite_false, one_pow] at hterm hsing
    linarith
  have h1 : (1 - α) ^ 2 < 1 := by nlinarith
  nlinarith

end TopK

section Ternary

variable {n : Type*} [Fintype n]

/--  Векторный подъём тернарного квантователя: покоординатно
округление до ближайшего узла `s * roundTern (u i / s)` на `{-1, 0, +1}*s` —
та же формула, что `Hagi.Runtime.qTern`; повторена, потому что DAG
слоёв позволяет `Optimization` видеть `Energy`, но не `Runtime`. -/
noncomputable def qTernVec (s : ℝ) (u : n → ℝ) : n → ℝ :=
  fun i => s * ((roundTern (u i / s) : ℝ))

/--  Покоординатное неувеличение тернарного округления на сетке
`{-1, 0, +1}*s`: `|x - s*roundTern (x/s)| <= |x|` — ошибка
квантования не превышает модуля (точное округление в 0 на
полусетке `|x| <= s/2`, а за `s/2` узел сетки ближе, чем начало
координат). -/
theorem qTern_pointwise_le (s x : ℝ) (hs : 0 < s) :
    |x - s * ((roundTern (x / s) : ℝ))| ≤ |x| := by
  rw [← sq_le_sq]
  unfold roundTern
  by_cases h1 : 1 / 2 < x / s
  · rw [ite_eq_left h1]
    have hx : s / 2 < x := by
      rw [lt_div_iff₀ hs] at h1; linarith
    push_cast
    ring_nf
    nlinarith [hx]
  · by_cases h2 : x / s < -1 / 2
    · rw [ite_eq_right h1, ite_eq_left h2]
      have hx : x < -s / 2 := by
        rw [div_lt_iff₀ hs] at h2; linarith
      push_cast
      ring_nf
      nlinarith [hx]
    · rw [ite_eq_right h1, ite_eq_right h2]
      push_cast
      ring_nf
      exact le_refl _

/--  Тернарный квантователь сжимающий при `alpha = 0`: покоординатно
ошибка квантования не превышает модуля, поэтому
(вырожденный конец контракта
`IsContractive`, та же конвенция, что
`contractive_zero`). -/
theorem qTernVec_contractive_zero (s : ℝ) (hs : 0 < s) :
    EF21Markov.IsContractive (qTernVec s : (n → ℝ) → (n → ℝ)) 0 := by
  intro u
  have h : ∀ i : n, (qTernVec s u i - u i) ^ 2 ≤ u i ^ 2 := by
    intro i
    have hle := qTern_pointwise_le s (u i) hs
    have e : qTernVec s u i - u i = -(u i - qTernVec s u i) := by ring
    rw [e, neg_sq]
    exact sq_le_sq.mpr hle
  have h' := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i)
  rw [show (1 - (0:ℝ)) ^ 2 * ∑ i, u i ^ 2 = ∑ i, u i ^ 2 by norm_num]
  exact h'

end Ternary

section Negative

/--  Равенство на полусетке округляется в ноль: `roundTern (1/2) = 0`
(равенство разрешается как `1/2 < x`, строгое). -/
private theorem roundTern_half : roundTern (1 / 2) = 0 := by
  unfold roundTern
  norm_num

variable {n : Type*} [Fintype n] [Nonempty n]

/--  Простое тернарное округление НЕ сжимающее ни при каком
`alpha in (0, 1]` (непустой носитель): свидетель полушага
`u = s/2` (каждая координата) округляется в `0`, сохраняя
`|Q u - u| = |u|`. Относительная сжимаемость `|Q u - u| <= c*|u|`
с `c < 1` опровергнута для простого округления. -/
theorem qTernVec_not_contractive (s : ℝ) (hs : 0 < s)
    (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) :
    ¬EF21Markov.IsContractive (qTernVec s : (n → ℝ) → (n → ℝ)) α := by
  intro h
  have hw := h (fun _ => s / 2)
  have hQ : ∀ i : n, qTernVec s (fun _ => s / 2) i = 0 := by
    intro i
    have hbeta : qTernVec s (fun _ : n => s / 2) i
        = s * ((roundTern ((s / 2) / s) : ℝ)) := rfl
    have hd : (s / 2) / s = 1 / 2 := by field_simp
    rw [hbeta, hd, roundTern_half]
    push_cast
    ring
  simp only [hQ, zero_sub, neg_sq] at hw
  have hC : (0:ℝ) < ∑ i : n, (s / 2) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (0:ℝ) < (Fintype.card n : ℝ) := by
      have : 0 < Fintype.card n := Fintype.card_pos
      exact_mod_cast this
    exact mul_pos hcard (by positivity)
  have h1 : (1 - α) ^ 2 < 1 := by nlinarith
  nlinarith

end Negative

section Inexact

variable {n : Type*} [Fintype n]

/--  Контракт компрессора с аддитивной ошибкой, неточная форма EF21:
`|C u - u|_2 <= (1-alpha)*|u|_2 + eps` для каждого `u` (в квадрате,
явные суммы — дисциплина носителя `IsContractive`). -/
def IsInexactCompressor (C : (n → ℝ) → (n → ℝ)) (α ε : ℝ) : Prop :=
  ∀ u : n → ℝ, ∑ i, (C u i - u i) ^ 2
    ≤ ((1 - α) * Real.sqrt (∑ i, u i ^ 2) + ε) ^ 2

/--  Каждый точный сжимающий оператор — неточный компрессор с `eps = 0`. -/
theorem inexact_of_contractive (C : (n → ℝ) → (n → ℝ)) (α : ℝ)
    (hC : EF21Markov.IsContractive C α) : IsInexactCompressor C α 0 := by
  intro u
  have h := hC u
  have hs : (0:ℝ) ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hrw : ((1 - α) * Real.sqrt (∑ i, u i ^ 2)) ^ 2
      = (1 - α) ^ 2 * ∑ i, u i ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hs]
  rw [add_zero, hrw]
  exact h

/--  Неточный перенос через марковское обновление: при аддитивном
контракте `|v + C(g-v) - g|_2 <= (1-alpha)*|g-v|_2 + eps` —
неточный двойник `ef21_update_norm_le`. -/
theorem ef21_update_norm_le_inexact (C : (n → ℝ) → (n → ℝ)) (α ε : ℝ)
    (hC : IsInexactCompressor C α ε) (v g : n → ℝ) :
    ∑ i, (v i + C (g - v) i - g i) ^ 2
      ≤ ((1 - α) * Real.sqrt (∑ i, (g i - v i) ^ 2) + ε) ^ 2 := by
  have h := hC (g - v)
  have hexp : ∀ i : n,
      (v i + C (g - v) i - g i) ^ 2 = (C (g - v) i - (g i - v i)) ^ 2 :=
    fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => hexp i)]
  exact h

/--  Спуск по Ляпунову за один шаг для неточного компрессора: при
аддитивном контракте на свежем градиенте, неравенстве шага
L-гладкости для сжатого направления `C g`, `alpha in [0,1]`,
`eps >= 0`, `eta <= 1/(2L)`:

`f' <= f - (eta/2)(1-2*L*eta)*|g|_2^2
      + (eta/2)(1+2*L*eta)*((1-alpha)*|g|_2 + eps)^2`.

Дефекты выравнивания и нормы ВЫВЕДЕНЫ из неточной оценки через
Коши–Буняковского (`Real.sum_mul_le_sqrt_mul_sqrt`) и поданы в
`ef21_lyapunov_descent` — константы остаются точными. -/
theorem ef21_inexact_descent (C : (n → ℝ) → (n → ℝ)) (α ε L η f f' : ℝ)
    (g : n → ℝ)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hε : 0 ≤ ε)
    (hL : 0 < L) (hη : 0 < η) (hηL : η ≤ 1 / (2 * L))
    (hC : IsInexactCompressor C α ε)
    (hsm : f' ≤ f - η * ∑ i, g i * C g i + L * η ^ 2 / 2 * ∑ i, (C g i) ^ 2) :
    f' ≤ f - η / 2 * (1 - 2 * L * η) * ∑ i, g i ^ 2
      + η / 2 * (1 + 2 * L * η) * ((1 - α) * Real.sqrt (∑ i, g i ^ 2) + ε) ^ 2 := by
  have hsnn : (0:ℝ) ≤ ∑ i, g i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hsn : (0:ℝ) ≤ Real.sqrt (∑ i, g i ^ 2) := Real.sqrt_nonneg _
  have hαn : 0 ≤ 1 - α := by linarith
  have hδ : 0 ≤ (1 - α) * Real.sqrt (∑ i, g i ^ 2) + ε := by positivity
  -- the residual r = C g − g and its norm bound
  have hr : ∑ i, (C g i - g i) ^ 2
      ≤ ((1 - α) * Real.sqrt (∑ i, g i ^ 2) + ε) ^ 2 := hC g
  -- Cauchy–Schwarz: ⟪g, r⟫ ≤ ‖g‖·‖r‖
  have hcs : ∑ i, g i * (C g i - g i)
      ≤ Real.sqrt (∑ i, g i ^ 2) * Real.sqrt (∑ i, (C g i - g i) ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => g i)
      (fun i => C g i - g i)
  have hcs' : ∑ i, (-g i) * (C g i - g i)
      ≤ Real.sqrt (∑ i, (-g i) ^ 2) * Real.sqrt (∑ i, (C g i - g i) ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => -g i)
      (fun i => C g i - g i)
  have hcsn : ∑ i, (-g i) ^ 2 = ∑ i, g i ^ 2 := by
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hrdelta : Real.sqrt (∑ i, (C g i - g i) ^ 2)
      ≤ (1 - α) * Real.sqrt (∑ i, g i ^ 2) + ε := by
    refine (Real.sqrt_le_sqrt hr).trans ?_
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hδ]
  have hstep : ∑ i, g i * (C g i - g i)
      ≤ Real.sqrt (∑ i, g i ^ 2)
        * ((1 - α) * Real.sqrt (∑ i, g i ^ 2) + ε) := by
    calc ∑ i, g i * (C g i - g i)
        ≤ Real.sqrt (∑ i, g i ^ 2)
            * Real.sqrt (∑ i, (C g i - g i) ^ 2) := hcs
      _ ≤ Real.sqrt (∑ i, g i ^ 2)
            * ((1 - α) * Real.sqrt (∑ i, g i ^ 2) + ε) :=
          mul_le_mul_of_nonneg_left hrdelta (Real.sqrt_nonneg _)
  -- alignment: ⟪g, C g⟫ ≥ s² − s·δ
  have hal : (Real.sqrt (∑ i, g i ^ 2)) ^ 2
      - Real.sqrt (∑ i, g i ^ 2) * ((1 - α) * Real.sqrt (∑ i, g i ^ 2) + ε)
      ≤ ∑ i, g i * C g i := by
    have hexp : ∑ i, g i * C g i
        = ∑ i, g i ^ 2 + ∑ i, g i * (C g i - g i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have ht2 : (Real.sqrt (∑ i, g i ^ 2)) ^ 2 = ∑ i, g i ^ 2 :=
      Real.sq_sqrt hsnn
    rw [hexp, ht2]
    rw [hcsn] at hcs'
    have hlow : -(Real.sqrt (∑ i, g i ^ 2)
          * ((1 - α) * Real.sqrt (∑ i, g i ^ 2) + ε))
        ≤ ∑ i, g i * (C g i - g i) := by
      have hnA : ∑ i, g i * (C g i - g i)
          = -∑ i, (-g i) * (C g i - g i) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      have hge : -(Real.sqrt (∑ i, g i ^ 2)
            * ((1 - α) * Real.sqrt (∑ i, g i ^ 2) + ε))
          ≤ -Real.sqrt (∑ i, g i ^ 2)
            * Real.sqrt (∑ i, (C g i - g i) ^ 2) := by
        nlinarith [hrdelta, hsn]
      rw [hnA]
      linarith
    linarith
  -- norm: ‖C g‖² ≤ (s + δ)²
  have hnorm : ∑ i, (C g i) ^ 2
      ≤ (Real.sqrt (∑ i, g i ^ 2)
          + ((1 - α) * Real.sqrt (∑ i, g i ^ 2) + ε)) ^ 2 := by
    have hsplit : ∑ i, (C g i) ^ 2
        = ∑ i, g i ^ 2 + 2 * ∑ i, g i * (C g i - g i)
          + ∑ i, (C g i - g i) ^ 2 := by
      have hterm : ∀ i : n, (C g i) ^ 2
          = g i ^ 2 + 2 * (g i * (C g i - g i)) + (C g i - g i) ^ 2 :=
        fun i => by ring
      rw [Finset.sum_congr rfl (fun i _ => hterm i),
        Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    have ht2 : (Real.sqrt (∑ i, g i ^ 2)) ^ 2 = ∑ i, g i ^ 2 :=
      Real.sq_sqrt hsnn
    rw [hsplit]
    nlinarith [hstep, hr, ht2, hsn, hδ, mul_nonneg hsn hδ]
  exact EF21Markov.ef21_lyapunov_descent L η
    ((1 - α) * Real.sqrt (∑ i, g i ^ 2) + ε)
    (Real.sqrt (∑ i, g i ^ 2)) hL hη hηL f f' g (C g) hsm
    (Real.sq_sqrt hsnn) hsn hδ hal hnorm

end Inexact

section Instances

variable {n : Type*} [Fintype n]

/--  TopK вкладывается в неточный контракт с `ε = 0`. -/
theorem topK_inexact (S : Finset n) [DecidableEq n] :
    IsInexactCompressor (topK S) 0 0 :=
  inexact_of_contractive _ _ (topK_contractive S)

/--  Тернарный квантователь вкладывается в неточный контракт с
`α = 0`, `ε = 0`: ошибка квантования не превышает нормы входа. -/
theorem qTernVec_inexact (s : ℝ) (hs : 0 < s) :
    IsInexactCompressor (qTernVec s : (n → ℝ) → (n → ℝ)) 0 0 :=
  inexact_of_contractive _ _ (qTernVec_contractive_zero s hs)

/--  Бюджет полушага в диапазоне, форма нормы: если каждая координата
удовлетворяет `|u i| ≤ 3s/2`, то `‖Q u − u‖₂ ≤ √n · s / 2`. Версия
с насыщающимся хвостом (без предположения о диапазоне) —
`ternary_split_le` в `Hagi/Runtime/TernaryExact.lean` (энергетическая
форма; подключение здесь требует слой Runtime). -/
theorem qTernVec_error_inrange (s : ℝ) (hs : 0 < s) (u : n → ℝ)
    (hall : ∀ i, |u i| ≤ 3 * s / 2) :
    Real.sqrt (∑ i, (qTernVec s u i - u i) ^ 2)
      ≤ Real.sqrt ((Fintype.card n : ℝ)) * s / 2 := by
  have hpt : ∀ i : n, (qTernVec s u i - u i) ^ 2 ≤ (s / 2) ^ 2 := by
    intro i
    have hle := Hagi.Energy.roundTern_error_scaled s (u i) hs (hall i)
    have e2 : (qTernVec s u i - u i) ^ 2 = (u i - qTernVec s u i) ^ 2 := by ring
    have hq : qTernVec s u i = s * ((roundTern (u i / s) : ℝ)) := rfl
    rw [e2, hq]
    exact sq_le_sq.mpr (hle.trans (le_abs_self (s / 2)))
  have hsum : ∑ i, (qTernVec s u i - u i) ^ 2
      ≤ (Fintype.card n : ℝ) * (s / 2) ^ 2 := by
    calc ∑ i, (qTernVec s u i - u i) ^ 2
        ≤ ∑ i, (s / 2) ^ 2 :=
          Finset.sum_le_sum (fun i _ => hpt i)
      _ = (Fintype.card n : ℝ) * (s / 2) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN : (0:ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast Nat.zero_le _
  refine (Real.sqrt_le_sqrt hsum).trans_eq ?_
  rw [Real.sqrt_mul hN, Real.sqrt_sq_eq_abs, abs_of_pos (by linarith : (0:ℝ) < s / 2)]
  ring

end Instances


section MeanScaleTopK

/-! **Mean-scale top-k: разложение ошибки и оптимальность среднего масштаба.**
Оператор `msTop S s a` с масштабом `s` и носителем `S`; ошибка раскладывается точно в
хвост плюс отклонение топа от масштаба; средний масштаб минимизирует второе слагаемое.
Численная проверка (d ≤ 64): worst-case ошибки стремится к 1 при малом `|S|/d` — оператор
передаёт лишь `|S|·s²` энергии, поэтому адаптивный выбор носителя надо вести по
переданной энергии `(Σ_S |a|)²/|S|`, а не по константе контрактивности. -/

/-- Знак: `1`, `−1` или `0`. -/
noncomputable def sgnR (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

theorem sgnR_sq (s x : ℝ) (hx : x ≠ 0) : (s * sgnR x - x) ^ 2 = (|x| - s) ^ 2 := by
  unfold sgnR
  by_cases hp : 0 < x
  · rw [if_pos hp, abs_of_pos hp]
    nlinarith
  · rw [if_neg hp, if_pos (lt_of_le_of_ne (not_lt.mp hp) hx), abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) hx)]
    nlinarith

/-- Mean-scale top-k оператор: `s·sgn(a_i)` на `S`, ноль вне. -/
noncomputable def msTop {n : Type*} [Fintype n] [DecidableEq n]
    (S : Finset n) (s : ℝ) (a : n → ℝ) : n → ℝ :=
  fun i => if i ∈ S then s * sgnR (a i) else 0

/-- Точное разложение ошибки: хвост плюс отклонение топа от масштаба. -/
theorem msTop_error_decomp {n : Type*} [Fintype n] [DecidableEq n]
    (a : n → ℝ) (S : Finset n) (s : ℝ) (ha : ∀ i ∈ S, a i ≠ 0) :
    ∑ i, (msTop S s a i - a i) ^ 2 =
      ((∑ i, a i ^ 2) - ∑ i ∈ S, a i ^ 2) + ∑ i ∈ S, (|a i| - s) ^ 2 := by
  classical
  have hsplit : ∑ i, (msTop S s a i - a i) ^ 2 =
      (∑ i ∈ S, (s * sgnR (a i) - a i) ^ 2) + ∑ i ∈ Sᶜ, a i ^ 2 := by
    have h1 : ∑ i, (if i ∈ S then (s * sgnR (a i) - a i) ^ 2 else 0) =
        ∑ i ∈ S, (s * sgnR (a i) - a i) ^ 2 := by
      simpa using Finset.sum_ite_mem Finset.univ S (fun i => (s * sgnR (a i) - a i) ^ 2)
    have h2 : ∑ i, (if i ∈ S then 0 else a i ^ 2) = ∑ i ∈ Sᶜ, a i ^ 2 := by
      have : ∀ i, (if i ∈ S then 0 else a i ^ 2) = (if i ∈ Sᶜ then a i ^ 2 else 0) := by
        intro i; by_cases hi : i ∈ S <;> simp [hi]
      rw [Finset.sum_congr rfl (fun i _ => this i)]
      simpa using Finset.sum_ite_mem Finset.univ Sᶜ (fun i => a i ^ 2)
    unfold msTop
    rw [← h1, ← h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi]
  rw [hsplit, Finset.sum_congr rfl (fun i hi => sgnR_sq s (a i) (ha i hi))]
  have htail : ∑ i ∈ Sᶜ, a i ^ 2 = (∑ i, a i ^ 2) - ∑ i ∈ S, a i ^ 2 := by
    linarith [Finset.sum_add_sum_compl S (fun i => a i ^ 2)]
  rw [htail]
  ring

/-- **Средний масштаб оптимален для фиксированного носителя.** -/
theorem msTop_optimal_scale {n : Type*} [Fintype n] [DecidableEq n]
    (a : n → ℝ) (S : Finset n) (s : ℝ) :
    let m : ℝ := (∑ i ∈ S, |a i|) / (S.card : ℝ)
    ∑ i ∈ S, (|a i| - m) ^ 2 ≤ ∑ i ∈ S, (|a i| - s) ^ 2 := by
  intro m
  classical
  by_cases hS : S.Nonempty
  · have hk : (S.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hS
    have hsum : ∑ i ∈ S, (|a i| - m) = 0 := by
      have hcard : ∑ i ∈ S, (m : ℝ) = (S.card : ℝ) * m := by
        rw [Finset.sum_const, nsmul_eq_mul]
      have hmdef : (S.card : ℝ) * m = ∑ i ∈ S, |a i| := by
        rw [show m = (∑ i ∈ S, |a i|) / (S.card : ℝ) from rfl]
        field_simp
      rw [Finset.sum_sub_distrib, hcard, hmdef, sub_self]
    have hid : ∀ t : ℝ, ∑ i ∈ S, (|a i| - t) ^ 2 =
        ∑ i ∈ S, (|a i| - m) ^ 2 + (S.card : ℝ) * (t - m) ^ 2 := by
      intro t
      have e : ∀ i ∈ S, (|a i| - t) ^ 2 =
          (|a i| - m) ^ 2 + 2 * (|a i| - m) * (m - t) + (m - t) ^ 2 := by
        intro i _; ring
      rw [Finset.sum_congr rfl (fun i hi => e i hi)]
      have h2 : ∑ i ∈ S, 2 * (|a i| - m) * (m - t) = 2 * (∑ i ∈ S, (|a i| - m)) * (m - t) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      have h3 : ∑ i ∈ S, (m - t) ^ 2 = (S.card : ℝ) * (m - t) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h2, h3]
      rw [hsum]
      ring
    rw [hid s]
    have hc : 0 ≤ (S.card : ℝ) := by exact_mod_cast Nat.zero_le S.card
    nlinarith [sq_nonneg (s - m)]
  · have e : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst e
    simp [m]

end MeanScaleTopK

end Hagi.Optimization.EF21Quantizer
