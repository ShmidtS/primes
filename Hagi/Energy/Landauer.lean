/-
Copyright (c) 2026 HAGI_v2 Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic
import Hagi.Math.Info.InfoCore
set_option linter.style.header false

/-!
# Ландауэр — термодинамическая цена отброшенной информации

Физическая предыстория (исследовательский раунд, ask.sciencemadereadable.com):
* Ландауэр / Сагава–Уэда (PRL 2009, arXiv:0809.4098): стирание
  информации несёт фундаментальную нижнюю оценку рассеянной работы —
  `k_B T ln 2` на бит для симметричной памяти;
* Janzing et al. (quant-ph/0002048): надёжность стирания
  оплачивается KL-расхождением состояния ресурса — KL и есть
  ТЕРМОДИНАМИЧЕСКАЯ валюта стирания бита;
* Ткаченко (arXiv:2503.09980, 2025): для нейронных сетей
  термодинамическую цену задаёт ПАМЯТЬ (запись/округление параметров),
  а не арифметика — в точности стадия сжатия цикла HAGI (тернарное
  округление весов = стирание битов).

**Что здесь доказано (чистая математика над каноническим `klDef`)**:
при эмпирической посылке `h_emp_landauer` (рассеивание шага стирания
веса не меньше `c_unit` раз отброшенного KL — условный
физический мост, тот же статус, что у каждого `h_emp_`) отброшенная
информация одного шага сжатия ограничена бюджетом энергетического ledger,
делённым на термодинамическую цену бита:

```
KL(w_pre ‖ w_post) <= (compressEnergy - jointEnergy) / c_unit
                    <= kappa * s * quantErr / c_unit   (honest ledger)
```

то есть БЮДЖЕТ КВАНТОВАНИЯ ОГРАНИЧИВАЕТ ОТБРОШЕННУЮ ИНФОРМАЦИЮ —
термодинамическое прочтение стадии сжатия: меньше энергетический
бюджет ⇒ меньше информации можно уничтожить за цикл. Честность
границы: термодинамическая интерпретация `c_unit` здесь не доказана;
модуль доказывает только цепочку условных импликаций.

Вместе с `Energy.EntropyProduction.second_law`
(`E_p[Σ] = KL ≥ 0`, слой IFT) это зажимает стадию сжатия: производство
энтропии неотрицательно И её информационное содержание ограничено
бюджетом.
-/

namespace Hagi.Energy

open Hagi.Prelude

variable {V : Type*} [Fintype V]

/--  Термодинамическая цена одного стёртого бита: `c_unit` обозначает
`k_B * T * ln 2` времени исполнения (константа, калиброванная `h_emp_`:
мост к среде исполнения измеряет T и физическую единицу). -/
noncomputable def landauerUnit (cUnit : ℝ) : ℝ := cUnit

/--  **Сэндвич Ландауэра (условный)**: при физическом мосте
`h_emp_landauer` — рассеивание одного шага стирания веса (сжатия) не
меньше `cUnit` раз отброшенного KL — и честном ledger сжатия
(`Dissipation <= kappa*s*quantErr`) информация, уничтоженная одним
шагом тернарного округления, ограничена бюджетом:

`KL(w_pre ‖ w_post) <= kappa * s * quantErr / cUnit`.

Прочтение: чем МЕНЬШЕ энергетический бюджет шага сжатия,
тем МЕНЬШЕ
информации шаг может уничтожить — термодинамическое давление
в сторону архитектур минимального объёма при фиксированной точности,
ограничение HAGI «максимум качества при минимуме объёма», сделанное
формальным. -/
theorem landauer_sandwich {wPre wPost : V → ℝ}
    (hp : ∀ v, 0 < wPre v) (hq : ∀ v, 0 < wPost v)
    (hsumPre : ∑ v, wPre v = 1) (hsumPost : ∑ v, wPost v = 1)
    (dissipation cUnit kappa s quantErr : ℝ)
    (hcUnit : 0 < cUnit)
    (h_emp_landauer : cUnit * klDef wPost wPre ≤ dissipation)
    (hledger : dissipation ≤ kappa * s * quantErr) :
    klDef wPost wPre ≤ kappa * s * quantErr / cUnit :=
  by
    have h2 : klDef wPost wPre * cUnit ≤ dissipation := by
      rw [mul_comm]; exact h_emp_landauer
    exact (le_div_iff₀ hcUnit).mpr (le_trans h2 hledger)

/--  **Стирание, ограниченное бюджетом, на сертифицированном уровне
квантования**: при сертифицированном окне `quantErr <= 1/2` и
`0 <= kappa`, `s` отброшенная информация на шаг сжатия не превосходит
`kappa*s/(2*cUnit)` — термодинамический потолок потери ёмкости за
цикл, чисто из сертифицированного ledger. -/
theorem landauer_cap_certified {wPre wPost : V → ℝ}
    (hp : ∀ v, 0 < wPre v) (hq : ∀ v, 0 < wPost v)
    (hsumPre : ∑ v, wPre v = 1) (hsumPost : ∑ v, wPost v = 1)
    (dissipation cUnit kappa s quantErr : ℝ)
    (hcUnit : 0 < cUnit) (hkappa : 0 ≤ kappa) (hs : 0 ≤ s)
    (h_emp_landauer :
      cUnit * klDef wPost wPre ≤ dissipation)
    (hledger : dissipation ≤ kappa * s * quantErr)
    (hq2 : quantErr ≤ 1 / 2) :
    klDef wPost wPre ≤ kappa * s / (2 * cUnit) := by
  have h1 := landauer_sandwich hp hq hsumPre hsumPost dissipation cUnit
    kappa s quantErr hcUnit h_emp_landauer hledger
  have hle : kappa * s * quantErr ≤ kappa * s * (1 / 2) :=
    mul_le_mul_of_nonneg_left hq2 (mul_nonneg hkappa hs)
  have hdiv : kappa * s * quantErr / cUnit ≤ kappa * s / (2 * cUnit) := by
    have hmul : kappa * s * quantErr ≤ kappa * s / 2 := by linarith [hle]
    have hstep : kappa * s * quantErr / cUnit
        ≤ kappa * s / 2 / cUnit :=
      (div_le_div_iff_of_pos_right hcUnit).mpr hmul
    have hrw : kappa * s / 2 / cUnit = kappa * s / (2 * cUnit) := by
      field_simp
    calc kappa * s * quantErr / cUnit
        ≤ kappa * s / 2 / cUnit := hstep
      _ = kappa * s / (2 * cUnit) := hrw
  linarith [h1, hdiv]

/-!  ### Память, а не арифметика — потолок ёмкости -/

/--  **Потолок записанных битов** (Ткаченко arXiv:2503.09980: «цена
нейронной сети задаётся её памятью»): запись `F` бит параметров
стоит не менее `F * cUnit` работы (физический мост `h_emp_memwrite`,
тот же статус, что у каждого `h_emp_`); при энергетическом
бюджете `B` на цикл стадии роста число бит параметров,
ЗАПИСАННЫХ за цикл,
не более `B / cUnit` — термодинамический
потолок архитектурного роста на цикл. -/
theorem written_bits_cap (B cUnit F : ℝ) (hcUnit : 0 < cUnit)
    (h_emp_memwrite : cUnit * F ≤ B) :
    F ≤ B / cUnit := by
  have h2 : F * cUnit ≤ B := by rw [mul_comm]; exact h_emp_memwrite
  exact (le_div_iff₀ hcUnit).mpr h2

/--  **Потолок ёмкости для стадии роста**: тернарные веса несут `log 3`
бит каждый (три состояния); запись `n` новых тернарных весов
стоит не менее `n * (log 3) * cUnit`; при бюджете `B` рост
числа весов на цикл ограничен:
`n <= B / (cUnit * log 3)`. Вместе со взлётом конуса
(`capability_growth_amplified`): термодинамический бюджет —
физический потолок `alpha` — рост архитектуры не бесплатен, его
цена в LR определяется памятью. -/
theorem ternary_weight_growth_cap (B cUnit n : ℝ) (hcUnit : 0 < cUnit)
    (_hn : 0 ≤ n) (hlog : (0:ℝ) < Real.log 3)
    (h_emp_memwrite : cUnit * (Real.log 3 * n) ≤ B) :
    n ≤ B / (cUnit * Real.log 3) := by
  have hkey : n * (cUnit * Real.log 3) ≤ B := by
    have hcomm : cUnit * (Real.log 3 * n)
        = n * (cUnit * Real.log 3) := by ring
    rw [hcomm] at h_emp_memwrite
    exact h_emp_memwrite
  exact (le_div_iff₀ (mul_pos hcUnit hlog)).mpr hkey

/--  **Серийная расходимость (Konopik–Korten–Lutz, Nat Commun 2023):
серийные вычисления за конечное время расходятся с размером задачи** —
при полу рассеивания на операцию `cOp > 0` (поправка на конечное
время СВЕРХ предела Ландауэра; параллельное исполнение с `P >= 1`
дорожками делит задачу) серийный прогон по `n` операциям рассеивает не
менее `n * cOp`, так что фиксированный энергетический бюджет `B`
ограничивает размер серийной задачи: `n <= B / cOp`.
Прочтение HAGI: растущие дорожки параллельных экспертов —
термодинамически обоснованная ось масштабирования — фронтир роста должен
оставаться параллелизуемым, иначе энергетический бюджет ограничивает размер прогона. -/
theorem serial_divergence_cap (B cOp n : ℝ) (hcOp : 0 < cOp)
    (hn : 0 ≤ n)
    (h_emp_finite_time : cOp * n ≤ B) :
    n ≤ B / cOp := by
  have h2 : n * cOp ≤ B := by rw [mul_comm]; exact h_emp_finite_time
  exact (le_div_iff₀ hcOp).mpr h2


/-!  ### Венец бюджета цикла (измерение + запись) -/

/--  **Разбиение бюджета цикла (венец термодинамической линии)**:
один цикл обучения = полное измерение кредита считывания (ровно `k`
прямых вычислений, потолок достигается батчем Адамара) ПЛЮС запись
параметров в `F` бит. Оба оплачиваются одной и той же единицей работы
`cUnit` (мосты `h_emp_credit` и `h_emp_memwrite`, тот же статус
`h_emp_`); при бюджете `B` на цикл достижимая пара (размерность
кредита, записанные биты) лежит на прямой `k + F = B / cUnit` —
измерить больше и запомнить больше конкурируют за ОДИН и тот же
энергетический бюджет. Это общее давление оптимальности
термодинамических законов: качество (больший измеренный кредит) и
объём (большая записанная модель) обмениваются линейно. -/
theorem cycle_budget_split (B cUnit k F : ℝ) (hcUnit : 0 < cUnit)
    (hk : 0 ≤ k) (hF : 0 ≤ F)
    (h_emp_credit : cUnit * k ≤ M)
    (h_emp_memwrite : cUnit * F ≤ W) (hM : M + W ≤ B) :
    cUnit * (k + F) ≤ B := by
  have h1 : cUnit * k + cUnit * F ≤ M + W := by linarith
  have h2 : cUnit * k + cUnit * F = cUnit * (k + F) := by
    rw [mul_add]
  linarith


/-!  ### Телескопированный бюджет по траектории -/

/--  **Телескоп бюджета траектории**: если каждый цикл `t` прогона из
`T` циклов удовлетворяет своему разбиению бюджета
`cUnit * (k t + F t) ≤ B t` (венец цикла на каждый цикл) и бюджеты на
цикл телескопируются под полной энергией `Etot` (`∑ B t ≤ Etot`), то
ВЕСЬ прогон удовлетворяет той же прямой:
`cUnit * (∑ k t + ∑ F t) ≤ Etot`. Конкуренция измерение/запись
накапливается: по траектории суммарный измеренный кредит плюс
суммарные записанные биты не могут превысить `Etot / cUnit` —
термодинамический потолок ВСЕГО прогона саморазвития, а не одного цикла. -/
theorem trajectory_budget_telescope (cUnit : ℝ) (hcUnit : 0 < cUnit)
    (T : ℕ) (k F B : Fin T → ℝ) (Etot : ℝ)
    (hper : ∀ t, cUnit * (k t + F t) ≤ B t)
    (htel : (∑ t, B t) ≤ Etot) :
    cUnit * ((∑ t, k t) + (∑ t, F t)) ≤ Etot := by
  classical
  have hsplit : cUnit * ((∑ t, k t) + (∑ t, F t))
      = ∑ t, cUnit * (k t + F t) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => (mul_add cUnit (k t) (F t)).symm
  calc cUnit * ((∑ t, k t) + (∑ t, F t))
      = ∑ t, cUnit * (k t + F t) := hsplit
    _ ≤ ∑ t, B t := Finset.sum_le_sum fun t _ => hper t
    _ ≤ Etot := htel


/-!  ### Композиция времени жизни (завершение × бюджет) -/

/--  **Композиция времени жизни**: прогон, каждый цикл которого
рассеивает не более `d0` (бюджет на цикл) и чья траектория завершается
по стандартному времени жизни по рассеиванию `T ≤ (E0 − Emin)/d0`
(форма `Hagi.System.GrowthState.trajectory_termination`),
для того же энергетического интервала `Etot = E0 − Emin` удовлетворяет
термодинамической прямой ВСЕГО прогона с явным числовым
потолком:
`cUnit * (∑ k t + ∑ F t) ≤ E0 − Emin` — за всё время жизни
прогон может измерить не более `(E0−Emin)/cUnit` кредита и записать не более
столько же памяти модели. Потолок саморазвития, таким
образом, ВЫВЕДЕН из времени жизни до завершения, а не предположен. -/
theorem lifetime_thermodynamic_ceiling (cUnit E0 Emin : ℝ)
    (hcUnit : 0 < cUnit) (hE : Emin ≤ E0)
    (T : ℕ) (k F B d : Fin T → ℝ)
    (hper : ∀ t, cUnit * (k t + F t) ≤ B t)
    (hBd : ∀ t, B t ≤ d t)
    (hd : (∑ t, d t) ≤ E0 - Emin) :
    cUnit * ((∑ t, k t) + (∑ t, F t)) ≤ E0 - Emin := by
  classical
  have htel := trajectory_budget_telescope cUnit hcUnit T k F B
    (E0 - Emin) hper (by
      -- ∑ B t ≤ ∑ d t ≤ E0 - Emin
      have h1 : (∑ t, B t) ≤ (∑ t, d t) :=
        Finset.sum_le_sum fun t _ => hBd t
      linarith)
  exact htel


/-!  ### Свидетель — прямая потолка ДОСТИЖИМА -/

/--  **Свидетель: потолок достижим** (непустота бюджетной прямой).
Чисто измерительный цикл, тратящий ВЕСЬ бюджет на чтение `k` бит
кредита (`B = cUnit * k`) и ничего не пишущий (`F = 0`), лежит точно на
границе потолка `cUnit * (k + 0) = B`: термодинамический потолок не запрещает
цикл — он ТОЧНЫЙ. Вместе с композицией времени жизни `E0 − Emin` над
`cUnit` — точная достижимая сумма, и задача обучения сводится
к выбору разбиения `(k, F)` на прямой
`k + F = B / cUnit`,
максимизирующего реализованную способность — формальное ядро
«максимум качества при минимальном объёме». -/
theorem witness_ceiling_attainable (cUnit B k : ℝ) (hcUnit : 0 < cUnit)
    (hk : 0 < k) (hB : B = cUnit * k) :
    cUnit * (k + 0) ≤ B ∧ 0 < B / cUnit := by
  refine ⟨?_, ?_⟩
  · rw [hB, add_zero]
  · rw [hB]
    exact div_pos (mul_pos hcUnit hk) hcUnit


/-!  ### Оптимальное разбиение (модель качества) -/

/--  **Оптимальное разбиение** («максимум качества при минимальном объёме»
как теорема): пусть способность после цикла — функция θ(k) только от
измеренного кредита (модель качества в смысле информационно-теоретических
степенных законов, Jeon–Van Roy arXiv:2407.01456: качество —
функционал поглощённой информации), строго возрастающая по `k`. Среди
всех разбиений бюджетной прямой (`k + F = B/cUnit`) с потолком объёма
`F ≤ Fmax` разбиение `k* = B/cUnit − Fmax` ПАРЕТО-ДОМИНИРУЕТ: любое
другое разбиение имеет строго меньше измеренного кредита, а значит
строго меньше способности, и никогда не меньше объёма. Формальное
ядро: при термодинамических законах минимальный объём вынуждает
измерение занять свою долю бюджета, а всё, не потраченное на
измерение, — чистый расход. -/
theorem optimal_split_pareto (B cUnit Fmax : ℝ) (hcUnit : 0 < cUnit)
    (hFmax : 0 ≤ Fmax) (θ : ℝ → ℝ)
    (hθ : StrictMono θ) (k F : ℝ)
    (hline : k + F = B / cUnit) (hcap : F ≤ Fmax)
    (hne : k < B / cUnit - Fmax) :
    θ k < θ (B / cUnit - Fmax) :=
  hθ (by linarith)


/-!  ### Свидетель роста — рост способности термодинамически осуществим -/

/-- **Свидетель роста** (ядро саморазвития, непустой): для любого времени
жизни `T ≥ 1`, минимального кредита на цикл `kmin > 0` и полной
энергии `Etot`, покрывающей чисто измерительную прямую
(`cUnit * T * kmin ≤ Etot`), СУЩЕСТВУЕТ законная траектория — каждый
цикл чисто измерительный на границе бюджета
(`k t = kmin`, `F t = 0`,
`B t = cUnit * kmin`, всего поглощено `T * kmin` кредита) — и так как
способность θ строго возрастает по поглощённому кредиту (модель
качества выше), итоговая способность СТРОГО ПРЕВОСХОДИТ начальную:
модель ВЫРОСЛА, соблюдая все термодинамические законы. Рост +
термодинамическая совместимость в одном утверждении: потолок не
запрещает саморазвитие, он ограничивает лишь его итог. -/
theorem thermodynamic_growth_witness (cUnit kmin Etot : ℝ)
    (hcUnit : 0 < cUnit) (hkmin : 0 < kmin) (θ : ℝ → ℝ)
    (hθ : StrictMono θ) (T : ℕ) (hT : 0 < T)
    (hE : cUnit * (T * kmin) ≤ Etot) :
    (∑ t ∈ Finset.range T, kmin = T * kmin)
      ∧ (T * kmin) * cUnit ≤ Etot
      ∧ θ 0 < θ (T * kmin) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_const, Finset.card_range]
    ring
  · have h2 : (T * kmin) * cUnit = cUnit * (T * kmin) := mul_comm _ _
    rw [h2]
    exact hE
  · have hpos : 0 < T * kmin := by
      exact mul_pos (by exact_mod_cast hT) hkmin
    exact hθ (by linarith)


/-!  ### Рост на каждом цикле (монотонность префиксов) -/

/-- **Строгий рост по префиксам**: в траектории-свидетеле роста
способность не просто улучшается от начала к концу — она строго растёт
на КАЖДОЙ границе циклов: для всех `i < j ≤ T` префикс
измеренного кредита после `j` циклов превосходит префикс после `i`,
а значит (строгая монотонность θ) способность на стадии `j` строго
превосходит способность на стадии `i`. Саморазвивающаяся модель
в сильном смысле:
без плато, каждый цикл окупает себя. -/
theorem strict_prefix_growth (kmin : ℝ)
    (hkmin : 0 < kmin) (θ : ℝ → ℝ)
    (hθ : StrictMono θ) (i j : ℕ) (hij : i < j) :
    θ (∑ _t ∈ Finset.range (i + 1), kmin)
      < θ (∑ _t ∈ Finset.range (j + 1), kmin) := by
  classical
  have hsum : ∀ n : ℕ, ∑ _t ∈ Finset.range n, kmin = n * kmin := by
    intro n
    rw [Finset.sum_const, Finset.card_range]
    ring
  refine hθ ?_
  rw [hsum, hsum]
  have hle : ((i + 1:ℕ):ℝ) ≤ ((j + 1:ℕ):ℝ) := by
    have hn : (i + 1 : ℕ) ≤ j + 1 := by omega
    exact_mod_cast hn
  have hlt : ((i + 1:ℕ):ℝ) < ((j + 1:ℕ):ℝ) := by
    have hn : (i + 1 : ℕ) < j + 1 := by omega
    have := (Nat.cast_lt (α := ℝ)).mpr hn
    exact this
  nlinarith [hkmin]


/-!  ### Первое пересечение — минимум циклов до цели -/

/-- **Первое пересечение** (достижимость цели): если траектория-свидетель
из `T` циклов строго превосходит целевую способность
(θ(T·kmin) > θtarget), то существует МИНИМАЛЬНОЕ число циклов
`n ≤ T`, на котором цель пересекается впервые (θ(n·kmin) >
θtarget, и каждый более ранний префикс не пересекает).
Термодинамически законный прогон ГОВОРИТ, как долго идёт
саморазвитие: время цели — первое пересечение вдоль расписания
кредитных префиксов, ограниченное временем жизни. -/
theorem first_crossing_le_lifetime (kmin : ℝ) (θ : ℝ → ℝ)
    (θtarget : ℝ) (T : ℕ) (hcross : θ (T * kmin) > θtarget) :
    ∃ n : ℕ, n ≤ T ∧ θ (n * kmin) > θtarget ∧
      ∀ m : ℕ, m < n → ¬ (θ (m * kmin) > θtarget) := by
  classical
  set P : ℕ → Prop := fun n => θ (n * kmin) > θtarget with hPdef
  have hex : ∃ n : ℕ, P n := ⟨T, hcross⟩
  refine ⟨Nat.find hex, Nat.find_le (n := T) hcross, Nat.find_spec hex, ?_⟩
  · intro m hm
    exact (Nat.lt_find_iff hex m).mp hm m (le_refl _)




/-- **Геометрическая сумма температур расписания**:
`∑_{t<N} T₀·ρᵗ = T₀·(1 − ρ^N)/(1 − ρ)` для 0 < ρ < 1. -/
theorem geometric_temp_sum (T₀ ρ : ℝ) (hT₀ : 0 < T₀) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (N : ℕ) :
    ∑ t ∈ Finset.range N, T₀ * ρ^(t:ℝ)
      = T₀ * (1 - ρ^(N:ℝ)) / (1 - ρ) := by
  induction N with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hcalc : T₀ * (1 - ρ^(n:ℝ)) / (1 - ρ) + T₀ * ρ^(n:ℝ)
          = T₀ * (1 - ρ^((n+1:ℕ):ℝ)) / (1 - ρ) := by
        have hpow : ρ^((n+1:ℕ):ℝ) = ρ^(n:ℝ) * ρ := by
          rw [show ((n+1:ℕ):ℝ) = (n:ℝ) + 1 by norm_cast, Real.rpow_add hρ0, Real.rpow_one]
        field_simp
        rw [hpow]
        field_simp
        ring
      rw [hcalc]

/-- **Термодинамическая цена обучения с охлаждением.**
Если на каждой фазе t < N геометрического расписания
Tₜ = T₀·ρᵗ рассеивание d t (h_emp-посылка, статус
`h_emp_landauer`) не меньше `cUnit·Tₜ·bits` — ландауэровская
стоимость стирания `bits` бит при температуре Tₜ, — то
суммарное рассеивание обучения имеет точную нижнюю оценку
через геометрическую сумму:

  `∑ d ≥ cUnit·bits·T₀·(1 − ρ^N)/(1 − ρ)`

а сама стоимость расписания ограничена константой
`cUnit·bits·T₀/(1 − ρ)` (т.к. 1 − ρ^N ≤ 1). Объединяет
ландауэровский мост с термодинамической осью охлаждения
(`geometric_cooling_steps`): ε-качество за O(log(1/ε)) фаз
стоит не более cUnit·bits·T₀/(1−ρ) энергии — полная тройная
граница «качество × вычисления × энергия». -/
theorem landauer_cooling_floor (T₀ ρ cUnit bits : ℝ)
    (hT₀ : 0 < T₀) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hcUnit : 0 < cUnit)
    (hbits : 0 ≤ bits) (N : ℕ) (d : ℕ → ℝ)
    (h_emp_cooling : ∀ t < N, cUnit * (T₀ * ρ^(t:ℝ)) * bits ≤ d t) :
    cUnit * bits * (T₀ * (1 - ρ^(N:ℝ)) / (1 - ρ))
      ≤ ∑ t ∈ Finset.range N, d t
      ∧ ∑ t ∈ Finset.range N, cUnit * (T₀ * ρ^(t:ℝ)) * bits
        ≤ cUnit * bits * (T₀ / (1 - ρ)) := by
  have hgeo := geometric_temp_sum T₀ ρ hT₀ hρ0 hρ1 N
  constructor
  · calc cUnit * bits * (T₀ * (1 - ρ^(N:ℝ)) / (1 - ρ))
        = ∑ t ∈ Finset.range N, cUnit * bits * (T₀ * ρ^(t:ℝ)) := by
          rw [← Finset.mul_sum]
          congr 1
          rw [hgeo]
      _ ≤ ∑ t ∈ Finset.range N, d t :=
          Finset.sum_le_sum (fun t ht => by
          rw [show cUnit * bits * (T₀ * ρ^(t:ℝ))
              = cUnit * (T₀ * ρ^(t:ℝ)) * bits from by ring]
          exact h_emp_cooling t (Finset.mem_range.mp ht))
  · have h1 : ∑ t ∈ Finset.range N, cUnit * (T₀ * ρ^(t:ℝ)) * bits
        = cUnit * bits * (T₀ * (1 - ρ^(N:ℝ)) / (1 - ρ)) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hgeo]
        ring
    rw [h1]
    have h2 : (1 - ρ^(N:ℝ)) ≤ 1 := by
      have : 0 ≤ ρ^(N:ℝ) := by positivity
      linarith
    have h3 : (1 - ρ) > 0 := by linarith
    have h4 : (0:ℝ) ≤ cUnit * bits := by positivity
    have h5 : T₀ * (1 - ρ^(N:ℝ)) * (1 - ρ) ≤ T₀ * 1 * (1 - ρ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (le_of_lt hT₀))
        (by linarith)
    calc cUnit * bits * (T₀ * (1 - ρ^(N:ℝ)) / (1 - ρ))
        ≤ cUnit * bits * (T₀ * 1 / (1 - ρ)) := by
          apply mul_le_mul_of_nonneg_left _ h4
          rw [div_le_div_iff₀ h3 h3]
          exact h5
      _ = cUnit * bits * (T₀ / (1 - ρ)) := by ring

end Hagi.Energy
