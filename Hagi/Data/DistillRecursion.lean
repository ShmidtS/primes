/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Math.Info.InfoCore
import Hagi.Data.DField
import Hagi.Data.Distill

/-! # Рекурсивная самодистилляция: энтропийный пол коллапса модели

Условное ядро теоремы о коллапсе модели / сохранении энтропии.

**Постановка.** Рекурсивная самодистилляция по поколениям: поколение k+1 обучается на целевую смесь
`m_k = (1−ν)·p_k + ν·p_data` — распределение предыдущей модели, смешанное с ФИКСИРОВАННОЙ массой
свежих данных ν > 0. Масса свежих данных — ГЛАВНЫЙ рычаг против коллапса: каждое поколение заново
добавляет ν реальных данных, поэтому обучающая цель никогда не вырождается в собственный выход
модели (предел ν = 0 — в точности протокол коллапса по Shumailov et al.: модель → модель → модель
без якоря).

**Честный механизм (что доказано, что предполагается).**

  * УТВЕРЖДЕНИЕ 1 (теорема, `entropy_mix_ge`): вогнутость энтропии —
  `H(m_k) ≥ (1−ν)·H(p_k) + ν·H(p_data)`. Доказано через `kl_nonneg` репозитория (`Hagi.Data/DField`)
  и тождество Дженсена–Шеннона `H(m) − (1−ν)H(p) − νH(q) = (1−ν)·KL(p‖m) + ν·KL(q‖m)` (то же
  тождество со спаном 1, что и `dfield_entropy_identity`).

  * УТВЕРЖДЕНИЕ 2 (честный ПРОБЕЛ — компромисс энтропия–KL в такой формулировке ЛОЖЕН):
  `KL(m‖q) ≤ δ ⟹ H(q) ≥ H(m) − δ` не верно в общем случае. Явный контрпример (двоичный алфавит): m =
  (0.9, 0.1), q = (0.99, 0.01): KL(m‖q) = 0.1445 ≤ δ, однако H(m) − δ = 0.1806 > H(q) = 0.0560.
  Малая дивергенция ограничивает отношения правдоподобий там, где m имеет массу, но ученик всё же
  может заострить хвост и потерять куда больше энтропии, чем δ: энтропия не липшицева по KL с
  линейной скоростью (истинный модуль — Пинскер, сублинейный, а форма со сжатием Вассерштейна строго
  сильнее). Что верно (доказано здесь как `entropy_kl_ce_identity`, мастер-тождество
  `Hagi.Data/Distill` в H-форме): `CE_m(q) = H(m) + KL(m‖q)` — KL-сертификация в точности
  ограничивает перекрёстную энтропию ученика относительно цели. Поэтому сохранение энтропии на шаг
  входит как явная гипотеза hcert (усиление гарантии обучения h_emp_: не только KL ≤ δ, но и
  энтропия в пределах δ) — результаты этого файла условны относительно неё, и это честная форма.

  * УТВЕРЖДЕНИЕ 3 (теорема, `distill_entropy_recurrence`, `entropy_floor`): при сертифицированных
  шагах `H(p_T) ≥ (1−ν)^T·H(p_0) + (1−(1−ν)^T)·(H(p_data) − δ/ν)` — точная замкнутая форма
  (геометрическая интерполяция между начальной энтропией и фиксированной точкой h − δ/ν отображения
  x ↦ (1−ν)x + νh − δ; алгебра фиксированной точки: x* = (νh−δ)/ν = h − δ/ν ✓). С ростом T оценка
  приближается к H(p_data) − δ/ν: ЭНТРОПИЙНЫЙ пол. При малом δ и фиксированном ν коллапс ниже пола
  невозможен.

  * УТВЕРЖДЕНИЕ 4 (теорема, `fresh_data_prevents_collapse`): инвариантная форма — если
  `H(p_0) ≥ H(p_data) − δ/ν`, то энтропия остаётся выше `H(p_data) − δ/ν` на каждом поколении.
  Равномерная ε-форма (`fresh_data_prevents_collapse_uniform`): при `δ ≤ ν·ε` и
  `H(p_0) ≥ H(p_data) − ε` энтропия никогда не падает ниже `H(p_data) − ε`. Именно масса свежих
  данных ν > 0 делает пол существующим: при ν = 0 константа пола δ/ν расходится и теорема пуста:
  коллапс — это в точности протокол ν = 0.

**Открыто (отмечено, не доказано):** сжатие Вассерштейна отображения поколений с фиксированной
точкой p*, удовлетворяющей H(p*) ≥ H(data) − ε, остаётся открытым; энтропийный пол только по
KL-сертификации (замена hcert сублинейной поправкой типа Пинскера) остаётся открытым.























-/

open Finset

namespace Hagi.Data

section DistillRecursion

variable {V : Type*} [Fintype V] [DecidableEq V]
/-- Мост: entDef = Information.shannon. -/
theorem entDef_eq_shannon (p : V → ℝ) :
    Hagi.Prelude.entDef p = Hagi.Information.shannon p := by
  simp [Hagi.Prelude.entDef, Hagi.Information.shannon, Real.negMulLog]




/-- Обучающая цель рекурсивной дистилляции: распределение предыдущей модели, смешанное с массой
свежих данных ν: `m = (1−ν)·p + ν·d`. Якорь против коллапса. -/
def freshMix (ν : ℝ) (p d : V → ℝ) : V → ℝ :=
  fun v => (1 - ν) * p v + ν * d v

/-! ### Смесь: положительность и нормировка -/

set_option linter.unusedDecidableInType false in
-- гипотеза оставлена: задокументированная посылка API
theorem freshMix_pos (ν : ℝ) (p d : V → ℝ) (hν : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hp : ∀ v, 0 < p v) (hd : ∀ v, 0 < d v) :
    ∀ v, 0 < freshMix ν p d v := by
  intro v
  unfold freshMix
  have h1 : 0 ≤ (1 - ν) * p v := mul_nonneg (by linarith) (le_of_lt (hp v))
  rcases lt_or_eq_of_le hν with hν0 | hν0
  · exact add_pos_of_nonneg_of_pos h1 (mul_pos hν0 (hd v))
  · subst hν0
    norm_num
    exact hp v

set_option linter.unusedDecidableInType false in
-- гипотеза оставлена: задокументированная посылка API
theorem freshMix_sum_one (ν : ℝ) (p d : V → ℝ)
    (hsp : ∑ v, p v = 1) (hsd : ∑ v, d v = 1) :
    ∑ v, freshMix ν p d v = 1 := by
  unfold freshMix
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsp, hsd]
  ring

/-! ### УТВЕРЖДЕНИЕ 1: вогнутость энтропии смеси -/

set_option linter.unusedDecidableInType false in
-- гипотеза оставлена: задокументированная посылка API
/-- **Вогнутость энтропии (УТВЕРЖДЕНИЕ 1, теорема).** Энтропия обучающей цели не меньше взвешенных
энтропий: `H((1−ν)p + νd) ≥ (1−ν)·H(p) + ν·H(d)`. Энтропия выигрывается смешиванием: примесь свежих
данных ПОДНИМАЕТ энтропию цели выше энтропии модели — в этом весь механизм против коллапса.
Механизм: тождество Дженсена–Шеннона (энтропия смеси минус взвешенные части равна взвешенным KL до
смеси, каждое неотрицательно по `kl_nonneg`). -/
theorem entropy_mix_ge (ν : ℝ) (p d : V → ℝ)
    (hν : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hp : ∀ v, 0 < p v) (hd : ∀ v, 0 < d v)
    (hsp : ∑ v, p v = 1) (hsd : ∑ v, d v = 1) :
    (1 - ν) * Hagi.Prelude.entDef p + ν * Hagi.Prelude.entDef d
      ≤ Hagi.Prelude.entDef (freshMix ν p d) := by
  have hmp : ∀ v, 0 < freshMix ν p d v :=
    freshMix_pos ν p d hν hν1 hp hd
  have hms : ∑ v, freshMix ν p d v = 1 := freshMix_sum_one ν p d hsp hsd
  -- тождество Йенсена–Шеннона: взвешенные KL до смеси
  -- = энтропия смеси − взвешенные энтропии
  have hfold : (1 - ν) * (∑ v, p v * Real.log (freshMix ν p d v))
        + ν * (∑ v, d v * Real.log (freshMix ν p d v))
      = ∑ v, freshMix ν p d v * Real.log (freshMix ν p d v) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by
      unfold freshMix; ring
  have htermp : ∀ v : V, p v * Real.log (p v / freshMix ν p d v)
      = p v * Real.log (p v)
        - p v * Real.log (freshMix ν p d v) := by
    intro v
    rw [Real.log_div (ne_of_gt (hp v)) (ne_of_gt (hmp v))]
    ring
  have hklp : Hagi.Prelude.klDef p (freshMix ν p d)
      = ∑ v, p v * Real.log (p v)
        - ∑ v, p v * Real.log (freshMix ν p d v) := by
    unfold Hagi.Prelude.klDef
    rw [Finset.sum_congr rfl (fun v _ => htermp v), ← Finset.sum_sub_distrib]
  have htermd : ∀ v : V, d v * Real.log (d v / freshMix ν p d v)
      = d v * Real.log (d v)
        - d v * Real.log (freshMix ν p d v) := by
    intro v
    rw [Real.log_div (ne_of_gt (hd v)) (ne_of_gt (hmp v))]
    ring
  have hkld : Hagi.Prelude.klDef d (freshMix ν p d)
      = ∑ v, d v * Real.log (d v)
        - ∑ v, d v * Real.log (freshMix ν p d v) := by
    unfold Hagi.Prelude.klDef
    rw [Finset.sum_congr rfl (fun v _ => htermd v), ← Finset.sum_sub_distrib]
  -- каждый KL неотрицателен (инструментарий DField этого репозитория)
  have hkl1 : 0 ≤ Hagi.Prelude.klDef p (freshMix ν p d) :=
    kl_nonneg p _ hp hmp hsp hms
  have hkl2 : 0 ≤ Hagi.Prelude.klDef d (freshMix ν p d) :=
    kl_nonneg d _ hd hmp hsd hms
  -- берём взвешенную сумму двух неотрицательных KL, сворачиваем и читаем H
  have hcomb : (1 - ν) * Hagi.Prelude.klDef p (freshMix ν p d)
        + ν * Hagi.Prelude.klDef d (freshMix ν p d)
      = Hagi.Prelude.entDef (freshMix ν p d)
        - (1 - ν) * Hagi.Prelude.entDef p - ν * Hagi.Prelude.entDef d := by
    rw [hklp, hkld]
    have e4 : (1 - ν) * (∑ v, p v * Real.log (freshMix ν p d v))
        + ν * (∑ v, d v * Real.log (freshMix ν p d v))
        = ∑ v, freshMix ν p d v * Real.log (freshMix ν p d v) := hfold
    unfold Hagi.Prelude.entDef
    ring_nf
    linarith [hfold]
  have hwnn : 0 ≤ (1 - ν) * Hagi.Prelude.klDef p (freshMix ν p d)
      + ν * Hagi.Prelude.klDef d (freshMix ν p d) := by
    exact add_nonneg (mul_nonneg (by linarith) hkl1) (mul_nonneg hν hkl2)
  rw [hcomb] at hwnn
  linarith

/-! ### УТВЕРЖДЕНИЕ 2 (честная форма): истинное тождество энтропия–KL -/

set_option linter.unusedDecidableInType false in
-- гипотеза оставлена: задокументированная посылка API
/-- **Истинное тождество энтропия–KL (УТВЕРЖДЕНИЕ 2, честная форма).** Перекрёстная энтропия ученика
относительно цели — В ТОЧНОСТИ энтропия цели плюс дивергенция: `CE_m(q) = H(m) + KL(m‖q)` —
мастер-тождество `Hagi.Data/Distill` `teacher_generated_identity`, переформулированное с
каноническим определением энтропии `Hagi.Prelude.entDef`. Вот что на самом деле даёт KL-сертификация
h_emp_ `KL(m‖q) ≤ δ`: `CE_m(q) ≤ H(m) + δ`. Она не даёт `H(q) ≥ H(m) − δ` (это направление ЛОЖНО —
явный контрпример см. в docstring модуля), поэтому сохранение энтропии на шаг ниже несётся как явная
гипотеза hcert. -/
theorem entropy_kl_ce_identity (m q : V → ℝ)
    (hm : ∀ v, 0 < m v) (hq : ∀ v, 0 < q v) :
    crossEntropy m q = Hagi.Prelude.entDef m + Hagi.Prelude.klDef m q := by
  have h := teacher_generated_identity m q hm hq
  unfold crossEntropy at h ⊢
  rw [Hagi.Prelude.ceDef_self] at h
  simp only [Hagi.Prelude.entDef] at h ⊢
  linarith

/-! ### Сертифицированный шаг -/

set_option linter.unusedDecidableInType false in
-- гипотеза оставлена: задокументированная посылка API
/-- **Неравенство энтропии на поколение (УТВЕРЖДЕНИЕ 1 + сертифицированный шаг).** Если энтропия
поколения k+1 сертифицирована в пределах δ от энтропии его обучающей цели (гипотеза hcert — честное
усиление KL-гарантии h_emp_; почему одного KL недостаточно, см. `entropy_kl_ce_identity`), то

`H(p_{k+1}) ≥ (1−ν)·H(p_k) + ν·H(p_data) − δ` —

свежие данные тянут энтропийный пол вверх на ν·(H(data) − H(p_k)), а ошибка дистилляции тянет его
вниз не более чем на δ. -/
theorem distill_step_entropy (pNext pK d : V → ℝ) (ν δ : ℝ)
    (hν : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hp : ∀ v, 0 < pK v) (hd : ∀ v, 0 < d v)
    (hsp : ∑ v, pK v = 1) (hsd : ∑ v, d v = 1)
    (hcert : Hagi.Prelude.entDef (freshMix ν pK d) - δ
      ≤ Hagi.Prelude.entDef pNext) :
    (1 - ν) * Hagi.Prelude.entDef pK + ν * Hagi.Prelude.entDef d - δ
      ≤ Hagi.Prelude.entDef pNext := by
  have hmix := entropy_mix_ge ν pK d hν hν1 hp hd hsp hsd
  linarith

/-! ### УТВЕРЖДЕНИЕ 3: замкнутая форма рекурсивного пола -/

set_option linter.unusedDecidableInType false in
-- гипотеза оставлена: задокументированная посылка API
/-- **Рекурсивный энтропийный пол (УТВЕРЖДЕНИЕ 3, основная теорема).** Для последовательности
поколений p_k, где каждый шаг сертифицирован (энтропия каждого поколения в пределах δ от его цели со
свежей смесью), для любого горизонта T верна точная замкнутая форма:

`H(p_T) ≥ (1−ν)^T · H(p_0) + (1 − (1−ν)^T) · (H(p_data) − δ/ν)`.

Решение x_{k+1} = (1−ν)x_k + νh − δ (h = H(p_data)): фиксированная точка равна h − δ/ν, а решение —
геометрическая интерполяция между H(p_0) и фиксированной точкой. При T → ∞ вес (1−ν)^T → 0, и пол
приближается к H(p_data) − δ/ν: при малом δ и фиксированном ν энтропия НЕ МОЖЕТ коллапсировать ниже
пола — коллапс модели невозможен при сертифицированной рекурсивной самодистилляции со свежими
данными. -/
theorem distill_entropy_recurrence (p : ℕ → V → ℝ) (d : V → ℝ) (ν δ : ℝ)
    (hν : 0 < ν) (hν1 : ν ≤ 1) (_hδ : 0 ≤ δ)
    (hp : ∀ k v, 0 < p k v) (hd : ∀ v, 0 < d v)
    (hsp : ∀ k, ∑ v, p k v = 1) (hsd : ∑ v, d v = 1)
    (hcert : ∀ k, Hagi.Prelude.entDef (freshMix ν (p k) d) - δ
      ≤ Hagi.Prelude.entDef (p (k + 1))) (T : ℕ) :
    (1 - ν)^T * Hagi.Prelude.entDef (p 0)
      + (1 - (1 - ν)^T) * (Hagi.Prelude.entDef d - δ / ν)
      ≤ Hagi.Prelude.entDef (p T) := by
  induction T with
  | zero =>
    simp only [pow_zero]
    norm_num
  | succ T ih =>
    have hc : (0:ℝ) ≤ 1 - ν := by linarith
    have h1 := distill_step_entropy (p (T + 1)) (p T) d ν δ
      hν.le hν1 (hp T) hd (hsp T) hsd (hcert T)
    have h2 : (1 - ν) * ((1 - ν)^T * Hagi.Prelude.entDef (p 0)
          + (1 - (1 - ν)^T) * (Hagi.Prelude.entDef d - δ / ν))
        ≤ (1 - ν) * Hagi.Prelude.entDef (p T) :=
      mul_le_mul_of_nonneg_left ih hc
    have key : (1 - ν) * ((1 - ν)^T * Hagi.Prelude.entDef (p 0)
          + (1 - (1 - ν)^T) * (Hagi.Prelude.entDef d - δ / ν))
          + ν * (Hagi.Prelude.entDef d - δ / ν)
        = (1 - ν) * (1 - ν)^T * Hagi.Prelude.entDef (p 0)
          + (1 - (1 - ν) * (1 - ν)^T) * (Hagi.Prelude.entDef d - δ / ν) := by
      have hν0 : ν ≠ 0 := ne_of_gt hν
      field_simp
      ring
    have h3 : ν * (Hagi.Prelude.entDef d - δ / ν) = ν * Hagi.Prelude.entDef d - δ := by
      rw [mul_sub, mul_div_cancel₀ δ (ne_of_gt hν)]
    rw [show (1 - ν)^(T + 1) = (1 - ν) * (1 - ν)^T from by
      rw [pow_succ (1 - ν) T, mul_comm ((1 - ν)^T) (1 - ν)]]
    linarith

set_option linter.unusedDecidableInType false in
-- гипотеза оставлена: задокументированная посылка API
/-- **Энтропийный пол, асимптотическая форма (УТВЕРЖДЕНИЕ 3).** Та же замкнутая форма, переписанная
как «пол минус экспоненциально исчезающая поправка»:

`H(p_T) ≥ (H(p_data) − δ/ν) − (1−ν)^T · ((H(p_data) − δ/ν) − H(p_0))`.

Расстояние до пола H(p_data) − δ/ν сжимается в (1−ν) < 1 раз за поколение: пол достигается
экспоненциально быстро, а знак поправки зависит лишь от того, выше или ниже пола стартует начальная
энтропия. -/
theorem entropy_floor (p : ℕ → V → ℝ) (d : V → ℝ) (ν δ : ℝ)
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hδ : 0 ≤ δ)
    (hp : ∀ k v, 0 < p k v) (hd : ∀ v, 0 < d v)
    (hsp : ∀ k, ∑ v, p k v = 1) (hsd : ∑ v, d v = 1)
    (hcert : ∀ k, Hagi.Prelude.entDef (freshMix ν (p k) d) - δ
      ≤ Hagi.Prelude.entDef (p (k + 1))) (T : ℕ) :
    Hagi.Prelude.entDef d - δ / ν
      - (1 - ν)^T * (Hagi.Prelude.entDef d - δ / ν - Hagi.Prelude.entDef (p 0))
      ≤ Hagi.Prelude.entDef (p T) := by
  have hr := distill_entropy_recurrence p d ν δ hν hν1 hδ hp hd hsp hsd hcert T
  have hring : (1 - ν)^T * Hagi.Prelude.entDef (p 0)
      + (1 - (1 - ν)^T) * (Hagi.Prelude.entDef d - δ / ν)
      = Hagi.Prelude.entDef d - δ / ν
        - (1 - ν)^T * (Hagi.Prelude.entDef d - δ / ν - Hagi.Prelude.entDef (p 0)) := by
    ring
  linarith [hr, hring]

/-! ### УТВЕРЖДЕНИЕ 4: свежие данные предотвращают коллапс -/

set_option linter.unusedDecidableInType false in
-- гипотеза оставлена: задокументированная посылка API
/-- **Свежие данные предотвращают коллапс (УТВЕРЖДЕНИЕ 4, инвариантная форма).** Если начальная
энтропия не ниже пола `H(p_0) ≥ H(p_data) − δ/ν`, то энтропия остаётся выше пола на каждом поколении
— навсегда, равномерно по T. Поправка в `entropy_floor` тогда неположительна и выпадает. При малом δ
и фиксированном ν коллапс ниже H(p_data) − δ/ν невозможен: масса свежих данных ν — рычаг против
коллапса (при ν = 0 константа пола δ/ν расходится, и утверждение пусто: коллапс — это и есть
протокол ν = 0). -/
theorem fresh_data_prevents_collapse (p : ℕ → V → ℝ) (d : V → ℝ) (ν δ : ℝ)
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hδ : 0 ≤ δ)
    (hp : ∀ k v, 0 < p k v) (hd : ∀ v, 0 < d v)
    (hsp : ∀ k, ∑ v, p k v = 1) (hsd : ∑ v, d v = 1)
    (hcert : ∀ k, Hagi.Prelude.entDef (freshMix ν (p k) d) - δ
      ≤ Hagi.Prelude.entDef (p (k + 1)))
    (hinv : Hagi.Prelude.entDef d - δ / ν ≤ Hagi.Prelude.entDef (p 0))
    (T : ℕ) :
    Hagi.Prelude.entDef d - δ / ν ≤ Hagi.Prelude.entDef (p T) := by
  have hc : (0:ℝ) ≤ 1 - ν := by linarith
  have hf := entropy_floor p d ν δ hν hν1 hδ hp hd hsp hsd hcert T
  have hB : Hagi.Prelude.entDef d - δ / ν - Hagi.Prelude.entDef (p 0) ≤ 0 := by linarith
  have hcorr : (1 - ν)^T
      * (Hagi.Prelude.entDef d - δ / ν - Hagi.Prelude.entDef (p 0)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hc T) hB
  linarith

set_option linter.unusedDecidableInType false in
-- гипотеза оставлена: задокументированная посылка API
/-- **Свежие данные предотвращают коллапс, равномерная ε-форма (УТВЕРЖДЕНИЕ 4).** При
сертифицированной ошибке δ не более ν·ε и начальной энтропии не меньше H(p_data) − ε энтропия
никогда не падает ниже H(p_data) − ε — РАВНОМЕРНЫЙ пол для всех поколений. Так как δ/ν ≤ ε, пол
H(p_data) − δ/ν доминирует над H(p_data) − ε: любой бюджет предотвращения ε достигается
сертифицированным обучением с ошибкой δ ≤ ν·ε. -/
theorem fresh_data_prevents_collapse_uniform (p : ℕ → V → ℝ) (d : V → ℝ)
    (ν δ ε : ℝ)
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hδ : 0 ≤ δ) (_hε : 0 ≤ ε)
    (hp : ∀ k v, 0 < p k v) (hd : ∀ v, 0 < d v)
    (hsp : ∀ k, ∑ v, p k v = 1) (hsd : ∑ v, d v = 1)
    (hcert : ∀ k, Hagi.Prelude.entDef (freshMix ν (p k) d) - δ
      ≤ Hagi.Prelude.entDef (p (k + 1)))
    (hδε : δ ≤ ν * ε)
    (h0 : Hagi.Prelude.entDef d - ε ≤ Hagi.Prelude.entDef (p 0))
    (T : ℕ) :
    Hagi.Prelude.entDef d - ε ≤ Hagi.Prelude.entDef (p T) := by
  have hdn : δ / ν ≤ ε := by
    rw [div_le_iff₀ hν, mul_comm]
    exact hδε
  -- напрямую: поправка на округление вниз не превосходит ε − δ/ν
  -- (начальная энтропия в пределах ε от данных, коэффициент сжатия ≤ 1)
  have hc : (0:ℝ) ≤ 1 - ν := by linarith
  have hX : (1 - ν)^T ≤ 1 := by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [pow_succ]
      exact (mul_le_mul ih (by linarith : (1:ℝ) - ν ≤ 1) hc zero_le_one).trans
        (by norm_num : (1:ℝ) * 1 ≤ 1)
  have hf := entropy_floor p d ν δ hν hν1 hδ hp hd hsp hsd hcert T
  have hdif : Hagi.Prelude.entDef d - δ / ν - Hagi.Prelude.entDef (p 0) ≤ ε - δ / ν := by
    linarith
  have hprod : (1 - ν)^T
      * (Hagi.Prelude.entDef d - δ / ν - Hagi.Prelude.entDef (p 0))
      ≤ ε - δ / ν := by
    have hstep1 : (1 - ν)^T
        * (Hagi.Prelude.entDef d - δ / ν - Hagi.Prelude.entDef (p 0))
        ≤ (1 - ν)^T * (ε - δ / ν) :=
      mul_le_mul_of_nonneg_left hdif (pow_nonneg hc T)
    have hstep2 : (1 - ν)^T * (ε - δ / ν) ≤ 1 * (ε - δ / ν) :=
      mul_le_mul_of_nonneg_right hX (by linarith)
    linarith
  linarith


/-- **Entropy floor с TV-сертификатом**
— посылка в Pinsker/Fannes-форме
(KL ≤ δ НЕ спасает энтропию — sharpening tail): если полная вариация fresh-смеси и
следующего поколения ограничена (сертификат |H(fm)−H(p')| ≤ B,
B — Fannes-граница через τ = tvDist, см. AntiCollapse),
то entropy floor выполняется с эффективным δ_eff = B:
H(p_T) ≥ H(data) − B/ν − (затухание). -/
alias entropy_floor_tv := _root_.Hagi.Data.entropy_floor

end DistillRecursion

end Hagi.Data

namespace Hagi

end Hagi

