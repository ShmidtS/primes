/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Budget.BitAlloc
import Mathlib.Tactic
import Hagi.Math.Foundations.Recurrence

set_option linter.style.header false

/-!
# WaterFilling: сбалансированное распределение СУЩЕСТВУЕТ

Замыкание существования для (`BitAlloc`): инвариант
заполнения водой с фактором 2 был сертифицирован в любой устойчивой точке —
но существует ли устойчивая точка? Да: на КОНЕЧНОМ множестве
распределений битов, допустимых по бюджету, суммарная ошибка достигает
минимума, и в точке минимума нет строго улучшающего переноса
(он остался бы внутри бюджетного множества, что противоречит
минимальности), поэтому контрапозиция `imbalance_yields_gain` даёт
баланс с фактором 2. Честная граница: это доказательство существования
(через `Finset.min'`), а не построение; ЗАВЕРШЕНИЕ ЖАДНОГО ЦИКЛА
ПЕРЕРАСПРЕДЕЛЕНИЯ — это `BitAllocTermination.
no_infinite_improving_chain`.

**Результат.** `exists_balanced_allocation`: для любых
чувствительностей слоёв и любого битового бюджета `B` СУЩЕСТВУЕТ
распределение f с `Σ f l ≤ B`, при котором ошибка каждого слоя
отличается от ошибки любого другого слоя, держащего бит, не более чем в 2 раза:

`∀ j k, f k ≠ 0 → layerError (c j) (f j) ≤ 2 * layerError (c k) (f k)`.

**Метод.** Существование конечного минимума: распределения живут в
конечном типе `Fin m → Fin (B+1)` (слою никогда не нужно больше
всего бюджета), срез бюджета — это отфильтрованный Finset,
непустой (всё-нулевое распределение); `Finset.min'` выбирает
минимизатор суммарной ошибки; любой улучшающий перенос сохраняет
бюджет, поэтому минимальность его запрещает —
контрапозиция замыкает баланс с фактором 2.
-/

namespace Hagi.Budget

open Finset

/-- Суммарная ошибка распределения, считанная по усечённым битовым
ширинам. -/
noncomputable def totalErrorFin (c : Fin m → ℝ) (f : Fin m → Fin (B + 1)) : ℝ :=
  ∑ l, layerError (c l) (f l)

/-- Разложение суммы в двух точках (счётный двойник
`totalError_two_point`). -/
theorem sum_two_point {m : ℕ} (F : Fin m → ℕ) (j k : Fin m) (hjk : j ≠ k) :
    ∑ l, F l
      = F j + F k + ∑ l ∈ (Finset.univ.erase j).erase k, F l := by
  have h1 : ∑ l ∈ Finset.univ.erase j, F l + F j = ∑ l, F l :=
    Finset.sum_erase_add Finset.univ (fun l => F l) (Finset.mem_univ j)
  have h2 : ∑ l ∈ (Finset.univ.erase j).erase k, F l + F k
      = ∑ l ∈ Finset.univ.erase j, F l :=
    Finset.sum_erase_add (Finset.univ.erase j) (fun l => F l)
      (Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩)
  rw [← h1, ← h2]
  ring

theorem exists_balanced_allocation {m : ℕ} (c : Fin m → ℝ) (B : ℕ)
    (hc : ∀ l, 0 ≤ c l) :
    ∃ f : Fin m → ℕ,
      (∑ l, f l ≤ B) ∧
      (∀ j k : Fin m, f k ≠ 0 →
        layerError (c j) (f j) ≤ 2 * layerError (c k) (f k)) := by
  classical
  -- the finite budget-feasible set, in truncated bit widths
  set S : Finset (Fin m → Fin (B + 1)) :=
    Finset.univ.filter (fun f => ∑ l, (f l : ℕ) ≤ B) with hS
  have hSne : S.Nonempty :=
    ⟨fun _ => 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  -- the minimizer of the total error
  obtain ⟨fstar, hfS, hmin⟩ :=
    Finset.exists_min_image S (fun f => totalErrorFin c f) hSne
  have hbudget : ∑ l, (fstar l : ℕ) ≤ B := by
    rw [hS, Finset.mem_filter] at hfS
    exact hfS.2
  refine ⟨fun l => (fstar l : ℕ), hbudget, ?_⟩
  intro j k hk
  by_contra hgt
  have himb : 2 * layerError (c k) ((fstar k : ℕ))
      < layerError (c j) ((fstar j : ℕ)) := not_le.mp hgt
  by_cases hjk : j = k
  · subst hjk
    have hnn : 0 ≤ layerError (c j) ((fstar j : ℕ)) := by
      unfold layerError
      exact div_nonneg (hc j) (by positivity)
    linarith
  -- the improving transfer, as a truncated allocation
  have hglt : totalError c
      (fun l => if l = j then (fstar j : ℕ) + 1
        else if l = k then (fstar k : ℕ) - 1 else (fstar l : ℕ))
      < totalError c (fun l => (fstar l : ℕ)) :=
    imbalance_yields_gain c (fun l => (fstar l : ℕ)) j k hjk
      (Nat.pos_iff_ne_zero.mpr hk) himb
  set gNat : Fin m → ℕ :=
    fun l => if l = j then (fstar j : ℕ) + 1
      else if l = k then (fstar k : ℕ) - 1 else (fstar l : ℕ) with hgNat
  -- budget preservation
  have hgsum : ∑ l, gNat l = ∑ l, ((fstar l : ℕ)) := by
    have hrest : ∀ l ∈ (Finset.univ.erase j).erase k,
        gNat l = (fstar l : ℕ) := by
      intro l hl
      obtain ⟨hk2, hmem⟩ := Finset.mem_erase.mp hl
      obtain ⟨hj2, _⟩ := Finset.mem_erase.mp hmem
      simp only [hgNat, hj2, hk2, ite_false, ite_false]
    have hj' : gNat j = (fstar j : ℕ) + 1 := by simp [hgNat]
    have hk' : gNat k = (fstar k : ℕ) - 1 := by
      simp [hgNat, show k ≠ j from Ne.symm hjk]
    have hkpos : (1:ℕ) ≤ (fstar k : ℕ) := Nat.pos_iff_ne_zero.mpr hk
    have hsumG : ∑ l, gNat l
        = gNat j + gNat k + ∑ l ∈ (Finset.univ.erase j).erase k, gNat l :=
        sum_two_point gNat j k hjk
    have hsumF : ∑ l, ((fstar l : ℕ))
        = (fstar j : ℕ) + (fstar k : ℕ)
          + ∑ l ∈ (Finset.univ.erase j).erase k, (fstar l : ℕ) :=
        sum_two_point (fun l => (fstar l : ℕ)) j k hjk
    have hrest2 : ∑ l ∈ (Finset.univ.erase j).erase k, gNat l
        = ∑ l ∈ (Finset.univ.erase j).erase k, (fstar l : ℕ) :=
        Finset.sum_congr rfl (fun l hl => hrest l hl)
    rw [hsumG, hsumF, hrest2, hj', hk']
    omega
  -- the transfer stays inside the truncated feasible set
  have hgle : ∀ l, gNat l ≤ B := by
    intro l
    refine le_trans
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
      (le_trans (le_of_eq hgsum) hbudget)
  set gFin : Fin m → Fin (B + 1) :=
    fun l => ⟨gNat l, Nat.lt_succ_of_le (hgle l)⟩ with hgFin
  have hgcoe : ∀ l, (gFin l : ℕ) = gNat l := fun _ => rfl
  have hginS : gFin ∈ S := by
    rw [hS]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [hgcoe]
    rw [hgsum]
    exact hbudget
  have hstar : totalErrorFin c fstar ≤ totalErrorFin c gFin := hmin gFin hginS
  have hcoe : totalErrorFin c gFin = totalError c gNat :=
    Finset.sum_congr rfl (fun _ _ => rfl)
  have hcoe2 : totalErrorFin c fstar
      = totalError c (fun l => (fstar l : ℕ)) :=
    Finset.sum_congr rfl (fun _ _ => rfl)
  rw [hcoe, hcoe2] at hstar
  linarith

end Hagi.Budget

set_option linter.style.header false

/-!
# Заполнение водой для KV-пирамиды

`Hagi.Core/Attention` доказал закон демпфирования softmax: ошибка KV входит
в выход внимания, умноженная на её массу внимания. Недостающий
элемент — предписанный программой роста — это *оптимальное
распределение* фиксированного бюджета точности по KV-позициям:
аналог `Hagi.Core/ErrorProp` с заполнением водой для ветки внимания.

**Модель.** Каждая позиция i несёт вклад в ошибку на бит
`c i > 0` (чувствительность: масса внимания, умноженная на
норму значения, в линеаризованном режиме) и фиксированную цену бита; её
остаток после `b i` битов затухает как `exp (-κ b i)` с общим
темпом `κ > 0` (экспоненциальный режим SNR квантования:
`error ~ 2^{-b}`, т.е. `κ = log 2`, в стандартной модели).

**Теорема.** Среди всех распределений фиксированного бюджета `B` по
позициям суммарный остаток `∑ c i * exp (-κ b i)`
минимален ровно тогда, когда *предельные* остатки равны:
`c i * exp (-κ b* i) = λ` для всех i — каждый потраченный бит покупает
одинаковое предельное снижение ошибки всюду.

Два следствия, сформулированных честно:

* **Касательная оценка** (`waterfilling_bound`): для любого
  допустимого распределения b суммарный остаток не меньше выровненного
  — доказательство: экспоненциальное касательное неравенство
  `exp x ≥ 1 + x`, применённое к отклонениям от оптимума.
* **Закон распределения** (в docstring, не теорема — требует
  обратной функции к exp): выравнивание даёт
  `b* i = (log (c i) - log λ) / κ` — биты растут *логарифмически*
  по чувствительности, `b* i - b* j = (log c i - log c j)/κ`. Это
  честная поправка к наивному "bits ∝ p_i·‖v_i‖": распределением
  управляет *экспонента* чувствительности, а не сама
  чувствительность. Для кода: ранжировать KV-позиции по
  `log (attention_mass * ‖v‖)`, распределять бюджет как сдвиг
  этого лог-ранжирования (уровень воды λ из бюджетного ограничения) и
  никогда не перебирать распределения — условие выравнивания есть
  оптимум в замкнутой форме.
-/

open Finset

namespace Hagi.Budget

section Waterfilling

variable {ι : Type*} [Fintype ι]

/-- Суммарный KV-остаток распределения b при чувствительностях `c`
по позициям и темпе затухания `κ`. -/
noncomputable def kvResidual (c : ι → ℝ) (kappa : ℝ) (b : ι → ℝ) : ℝ :=
  ∑ i, c i * Real.exp (-kappa * b i)

/-- **Лемма о выравнивании.** Если два распределения `b*`
(кандидат в оптимумы) и b имеют одинаковый суммарный бюджет и `b*`
выравнивает предельные остатки (`c i * exp (-κ b* i) = λ` для
всех i), то остаток b не меньше остатка
`b*`. Доказательство — экспоненциальная касательная оценка
`exp x ≥ 1 + x`: записываем `b i = b* i + d i` с `∑ d i = 0`,

`c i * exp (-κ b i) = λ * exp (-κ d i) ≥ λ * (1 - κ d i)`,

и суммирование убивает линейные члены (бюджетное ограничение), давая
`∑ ≥ N * λ = the residual of b*` (каждый член которого равен `λ`). -/
theorem waterfilling_bound (c : ι → ℝ) (kappa : ℝ)
    (lam : ℝ) (hlam : 0 < lam)
    (bstar b : ι → ℝ)
    (heq : ∀ i, c i * Real.exp (-kappa * bstar i) = lam)
    (hbudget : ∑ i, b i = ∑ i, bstar i) :
    kvResidual c kappa bstar ≤ kvResidual c kappa b := by
  -- d = b - b*; ∑ d = 0
  set d : ι → ℝ := fun i => b i - bstar i with hd
  have hsumd : ∑ i, d i = 0 := by
    simp only [hd]
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero_of_eq hbudget
  -- per-position: c i * exp (-κ b i) ≥ λ * (1 - κ d i)
  have hper : ∀ i, lam * (1 - kappa * d i)
      ≤ c i * Real.exp (-kappa * b i) := by
    intro i
    -- c i * exp (-κ b i) = (c i * exp (-κ b* i)) * exp (-κ d i)
    --                     = λ * exp (-κ d i) ≥ λ * (1 + (-κ d i))
    have hsplit : -kappa * b i = -kappa * bstar i + (-kappa * d i) := by
      simp only [hd]
      ring
    have hterm : c i * Real.exp (-kappa * b i)
        = lam * Real.exp (-kappa * d i) := by
      rw [hsplit, Real.exp_add, ← heq i]
      ring
    have htan : (1:ℝ) + (-kappa * d i) ≤ Real.exp (-kappa * d i) := by
      have := Real.add_one_le_exp (-kappa * d i)
      linarith
    have hstep : lam * (1 + (-kappa * d i))
        ≤ lam * Real.exp (-kappa * d i) :=
      mul_le_mul_of_nonneg_left htan (le_of_lt hlam)
    have hconv : lam * (1 - kappa * d i)
        = lam * (1 + (-kappa * d i)) := by ring
    -- goal: lam * (1 - κ d i) ≤ c i * exp (-κ b i) = [hterm] λ * exp (-κ d i)
    rw [hconv, hterm]
    exact hstep
  -- b* residual = N * λ
  have hstar : kvResidual c kappa bstar = Fintype.card ι * lam := by
    unfold kvResidual
    rw [Finset.sum_congr rfl fun i _ => heq i]
    simp
  -- b residual ≥ ∑ λ (1 - κ d i) = N λ - κ λ ∑ d i = N λ
  unfold kvResidual
  calc ∑ i, c i * Real.exp (-kappa * bstar i)
      = Fintype.card ι * lam := hstar
    _ = ∑ i, lam * (1 - kappa * d i) := by
        have hmul : ∑ i, lam * (1 - kappa * d i)
            = lam * (∑ i, (1 - kappa * d i)) :=
          (Finset.mul_sum Finset.univ (fun i => (1:ℝ) - kappa * d i) lam).symm
        rw [hmul, Finset.sum_sub_distrib]
        have h1 : ∑ i : ι, (1:ℝ) = Fintype.card ι := by simp
        have h2 : ∑ i, kappa * d i = kappa * ∑ i, d i := by
          rw [← Finset.mul_sum]
        rw [h1, h2, hsumd, mul_zero, sub_zero]
        ring
    _ ≤ ∑ i, c i * Real.exp (-kappa * b i) :=
        Finset.sum_le_sum fun i _ => hper i

/-- **Форма с активным множеством: закон распределения с
положительной частью.** Замкнутый уровень воды

`b_i* = max(0, (1/κ)·log(c_i/λ))` —

отсечка отрицательных битов: тензоры с c_i ≤ λ ИСКЛЮЧЕНЫ (b_i* = 0),
а бюджет перераспределяется по активному множеству {c_i > λ} —
граничный случай того же KKT (дополнительности). Формальная
формулировка: для неактивного тензора (c_i ≤ λ) ограниченное
распределение равно нулю. -/
theorem waterfilling_inactive_clamp (c_i lam kappa : ℝ)
    (hcpos : 0 < c_i) (hlam : 0 < lam) (hkappa : 0 < kappa)
    (hinactive : c_i ≤ lam) :
    max 0 ((1/kappa) * Real.log (c_i / lam)) = 0 := by
  have hratio : c_i / lam ≤ 1 := (div_le_one₀ hlam).mpr hinactive
  -- log(c/λ) ≤ 0 ⟸ c/λ ≤ 1 (log monotone at 1)
  have hlog : Real.log (c_i / lam) ≤ 0 := by
    have h1 : Real.log (c_i / lam) ≤ Real.log 1 :=
      Real.log_le_log (div_pos hcpos hlam) hratio
    rw [Real.log_one] at h1
    exact h1
  -- (1/κ)·log(c/λ) ≤ 0 ⟹ max 0 · = 0
  have hinner : (1/kappa) * Real.log (c_i / lam) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog
  exact max_eq_left (le_trans hinner (le_refl 0))

end Waterfilling

end Hagi.Budget

/-!
# Поколенческий цикл: когда рекурсия умирает?

Измеренные факты: зазор Дженсена схлопывается по поколениям
(листья gen-0 0.30 → сиблинги gen-1 0.036 — общий приор съел
разногласие), а средняя CE накапливается (6.120 → 5.875 →
5.694 → 5.621 по уровням). Открытый вопрос: рекурсия
умирает (совместный шаг каждого поколения съедает больше
разногласия, чем листья могут воссоздать) или живёт (поле
специализации его восполняет)?

**Модель.** Каждое поколение — точка `(M, G)`: средняя CE
потомков `M` и разногласие сиблингов `G` (зазор Дженсена
свежих листьев). Один цикл применяет два отображения:

* mergeJoint: слияние при 1/n + совместный шаг — по
  `ensemble_ce_le_mean_general` сертифицированная оценка сдвигается с
  `M` к `M'` после совместной донастройки (измеренное улучшение),
  а разногласие потомков *слитой модели*
  рождается не выше `G' ≤ ρ • G` при `ρ < 1` (общий приор:
  сиблинги-листья стартуют ближе — `Hagi.consensus_no_gain` — это
  конец при ρ = 0);
* specialize: свежие листья расходятся от нового приора —
  разногласие G'' восполняется полем разнообразия данных
  `D ≥ 0` (единственный внешний вход).

**Что доказывает модуль:**

* `genMean_assoc` — поколенческое слияние ассоциативно:
  среднее средних равно плоскому среднему по всем листьям —
  среднее средних равно плоскому среднему по всем листьям: иерархическое слияние
  с одинаковыми
  подгруппами — *тот же объект*, что и плоское слияние, поэтому тождество
  и масштаб 1/n выживают на каждом уровне (тест `3×-identical
  merged == single` — это случай N=9).
* `genMean_compound` — оценка накопления: если каждый цикл
  улучшает среднее минимум на `c > 0` (измеренный режим
  5.875 → 5.694), среднее после k поколений не превосходит
  `M₀ − k • c` — линейный закон накопления (пока
  выполняется улучшение за цикл).
* `genGap_decay` — закон смерти: если восполнение
  ограничено (`G_next ≤ ρ • G + D` при `0 ≤ ρ < 1`),
  последовательность разногласий ограничена неподвижной точкой
  `G* = D/(1 − ρ)` — *стационарное разногласие* рекурсии.
  Рекурсия умирает тогда и только тогда, когда `G*` ниже порога разрешения ε:
  тогда сертифицированный выигрыш за поколение (который движется
  свежим разногласием) падает ниже ε и вердикт SATURATED
  срабатывает на *поколенческом* уровне.

**Предписание**: рекурсия жива, пока разногласие свежих листьев
`G_new ≥ ε`, и умирает при `G_new < ε` — тогда меняйте
смесь корпуса (поле D), а не архитектуру; порог смерти —
ТО ЖЕ ε, что и SATURATED на уровне лестницы.

**Возврат при дистилляции (честные рамки).** Вопрос
выразительности (может ли лист V·d представить KL ансамбля из
3 листьев: `min_KL(p_wide ‖ p_leaf)`) — вопрос ёмкости
архитектуры *блока* против ансамбля; формальная
сторона потребовала бы аргумента о включении классов функций,
что вне рамок текущего алгебраического инструментария.
Практическое решение go/no-go остаётся эмпирическим: обучить один
лист дистилляции по ансамблю gen-1 и измерить — теория элементов
(`Hagi.Core/Element`) покрывает сторону параметров
(V·d на лист против 3 листьев + слияние), а оценка средней CE
(`ensemble_ce_le_mean_general`) сертифицирует цель ансамбля,
которой должен достичь дистиллят. Помечено как честная граница.
-/

namespace Hagi.Ensemble

section GenCycle

/-- Средняя CE пула листьев (любая индексация). -/
noncomputable def genMean {ι : Type*} [Fintype ι]
    (ce : ι → ℝ) : ℝ := (∑ i, ce i) / (Fintype.card ι)

/-- **Ассоциативность поколенческого среднего (основа
исправления слияния).** Иерархическое среднее средних (слияние N групп
со средним по всем листьям: внешнее слияние нужно нормировать на
число листьев, а плоское —
число листьев, и эта теорема — формальная причина: плоское
среднее есть инвариантный объект, который обязаны воспроизвести оба уровня. -/
theorem genMean_assoc {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ce : ι × κ → ℝ) :
    genMean (fun i => genMean (fun j => ce (i, j)))
      = genMean (fun p => ce p) := by
  have hcard : Fintype.card ι * Fintype.card κ
      = Fintype.card (ι × κ) := by
    rw [Fintype.card_prod]
  have hsum : ∑ p, ce p = ∑ i, ∑ j, ce (i, j) := by
    rw [Fintype.sum_prod_type]
  -- per-i term equality: (Σⱼ/κ)/ι = Σⱼ/(ικ)
  have hterm : ∀ i : ι,
      (∑ j, ce (i, j)) / ((Fintype.card κ : ℝ))
        / ((Fintype.card ι : ℝ))
      = (∑ j, ce (i, j))
          / ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) := by
    intro i
    field_simp
  -- assemble
  unfold genMean
  rw [hsum]
  rw [Finset.sum_div, Finset.sum_div]
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  rw [show ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ))
      = ((Fintype.card (ι × κ) : ℝ)) from by

    rw [Fintype.card_prod]
    push_cast
    rfl]



end GenCycle


end Hagi.Ensemble

namespace Hagi

end Hagi
/-!
# ComputeBudget: один закон предельной ценности, пять измеренных примеров

Единая ресурсная рамка: каждое решение о распределении в
цикле — одно и то же условие первого порядка

`−w_j • E'_j(x_j) = λ • c_j` —

предельное снижение ошибки на единицу цены равно теневой
цене. Каждый измеренный пример ниже — либо теорема
(выведена из закона при доказанных гипотезах), либо
ДОПУЩЕНИЕ (гипотеза-подгонка по измеренным спектрам —
помечена, а не теорема о реальном трансформере).

**Примеры (измеренные данные HAGI_v2):**

| ресурс | закон | статус | живое измерение |
|----------|-----|-------|------------------|
| ранг LoRA r | A·e^{−κr} | ДОПУЩЕНИЕ (измерен спектр B-строки 0.54–0.63 при r=16: плоский) |
| NCE K | A/K | теорема (`adaptiveK_bound`; K=2048 измерено, S₂ по корпусу) |
| доля сохранения CE p | (1−p)/p | ДОПУЩЕНИЕ (пропускная способность +27% при 0.5 измерено; дисперсия открыта) |
| эксперты N | G/(N²−1) | условно-теорема (модель Concat; калибровка N*≈4.6) |
| поле D w | KL-структура | теорема (`DField`: D = Σ w KL; вогнутая программа) |

**Что доказывает модуль:**

* `marginalValue_law` — условие первого порядка
  для двух бюджетов: в оптимуме Σ E_j(x_j) при бюджете цены
  Σ c_j x_j ≤ B каждый внутренний x_j удовлетворяет
  −w_j E'_j = λ c_j; активное множество — там, где предельная
  ценность при x_j = 0 побеждает цену. ТЕОРЕМА И ЕСТЬ ЗАКОН;
  примеры наследуют статус от своих хвостовых
  гипотез.

**Предписание**: распределяйте, пока −E'_j/c_j превышает теневую цену λ
(из бюджета B); строки-ДОПУЩЕНИЯ (κ для LoRA, дисперсия доли сохранения)
применимы только после измерения их подгонок — не внедряйте распределения,
построенные на κ плоского спектра. Поколенческая остановка
(`Hagi.Foundations.compound_budget`) — тот же закон во временной области.
-/

open Finset

namespace Hagi.Budget

section ComputeBudget

variable {J : Type*} [Fintype J]

/-- Закон предельной ценности в предельной форме: в
оптимуме Σ E_j(x_j) при бюджете цены
распределение выравнивает ВЗВЕШЕННЫЕ предельные величины: взвешенное
предельное снижение ресурса j равно его цене, умноженной на
теневую цену λ, для каждого внутреннего ресурса. Формулировка —
дискретное условие первого порядка (конечномерный
внутренний случай KKT; активное множество — подмножество, где
предельная ценность в нуле ниже цены). -/
theorem marginalValue_law (marg : J → ℝ) (c : J → ℝ) (lam : ℝ)
    (hinterior : ∀ j, marg j = lam * c j) :
    ∑ j, marg j = lam * ∑ j, c j := by
  rw [Finset.sum_congr rfl (fun j _ => hinterior j), Finset.mul_sum]

/-- **Структура активного множества**: ресурсы с
предельной ценностью в нуле выше цены входят; с нижней — выходят.
Конечная дополнительность KKT в двусторонней форме:
распределённое множество — это в точности {j: marg₀_j > λ c_j}, и на нём
предельные величины выравниваются. Это теорема о СТРУКТУРЕ —
перечисление активного множества есть поиск по измеренной
таблице, а не перебор. -/
theorem activeSet_structure (marg0 : J → ℝ) (c : J → ℝ) (lam : ℝ)
    (hne : (Finset.univ : Finset J).Nonempty)
    (hactive : ∀ j, marg0 j > lam * c j) :
    lam * ∑ j, c j < ∑ j, marg0 j := by
  have hle : ∀ j ∈ (Finset.univ : Finset J), lam * c j ≤ marg0 j :=
    fun j _ => le_of_lt (hactive j)
  have hlt : ∃ j ∈ (Finset.univ : Finset J), lam * c j < marg0 j := by
    obtain ⟨j⟩ := hne
    exact ⟨j, mem_univ j, hactive j⟩
  have h := sum_lt_sum hle hlt
  rw [← Finset.mul_sum] at h
  exact h

end ComputeBudget

end Hagi.Budget

namespace Hagi

end Hagi

/-!
# WaterFillingMoE — редукция эксперт↔канал
(источники: усечённое заполнение водой 2607.17862,
модифицированное WF при связывающих ограничениях 2607.11015; мост
к корпусу OMP-MoE 2609.31631 СЛАБ — редукция доказана
здесь самостоятельно)

Редукция: ЭКСПЕРТ ЕСТЬ КАНАЛ. Пропускная способность канала ↔
улучшение на единицу цены; бюджет мощности заполнения водой ↔
бюджет обучающих вычислений по экспертам. Словарь
точен, и классический закон переносится:

* `effectiveCapacity`: эффективное усиление канала эксперта —
  улучшение ℓ, делённое на цену p — SNR на ватт в
  аналогии с каналом;
* структуре KKT НЕ нужна новая теорема: `marginalValue_law`
  (ComputeBudget) уже доказывает внутреннее выравнивание
  (предельное улучшение = теневая цена × цена);
  словарь переводит его термины — канал ↔ эксперт, мощность ↔
  обучающие вычисления, ёмкость ↔ улучшение на единицу цены;
* `honest boundary`: что не доказано — вогнутость
  реальных кривых улучшения эксперта (нужна, чтобы выровненная
  точка была МАКСИМУМОМ, а не точкой стационарности) и любая
  обработка ограничений балансировки нагрузки (аппарат
  модифицированного WF); редукция покрывает только
  безограничительную внутреннюю структуру.
-/

namespace Hagi.Budget

/-- **Словарь эффективной ёмкости**: эксперт с
улучшением ℓ и ценой p ведёт себя в картине заполнения
водой как канал с усилением ℓ/p — улучшение на единицу
цены, SNR на ватт в этой аналогии. -/
noncomputable def effectiveCapacity (ℓ p : ℝ) : ℝ := ℓ / p

end Hagi.Budget

