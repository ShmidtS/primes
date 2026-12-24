/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Theory.ExactBypass
import Hagi.Theory.AdapterGrowth
import Hagi.Theory.OEComplete
import Hagi.Probability.EmpiricalBernstein
import Mathlib.Tactic

/-!
# Полный самоулучшающийся цикл Mini-HAGI (мост к бенчу)

ПОЛНЫЙ бенч сертифицированной эры
(`scripts/bench_bridge.py`, `--mode mini-hagi-loop`) — все
компоненты в ОДНОМ трассировочном прогоне: точный обход P1 (символический закон
покрывает часть корпуса с РОВНО нулевым вкладом в CE), сертифицированное
обучение и рост адаптера P2/P3 (приём по измеренному падению > 0, рост из
нейтральной инициализации, детерминизм привязки), непрерывная
изоляция P4 (адаптеры на задачу, замороженная задача A сохраняет свои выходы
ИДЕНТИЧНО — forgetA = 0 бит в бит), поиск примитивов OE P5 с приёмом через
EB-гейт (валидация точная; n_EB vs n_Hoeffding как
 контраст стоимости), финальные метрики P6.

`full_loop_sound` — это КОМПОЗИЦИОННАЯ ОБОЛОЧКА: при фазовых
гипотезах (каждая — в точности гипотеза существующей теоремы)
составной прогон сохраняет каждый фазовый инвариант —
никаких новых глубоких фактов, никакого ослабления (каждый конъюнкт —
вывод теоремы компонента дословно).

## Ограничения

1. P1 квантует цели по сетке привязки 1/2 (заявлено в docstring в
   мосте); «вклад в CE 0» — это вклад суррогатного MSE бенча,
   семантика точного гейта (`p x = 1` на покрытых позициях)
   отображается в него позиционно.
2. Числа EB для P5 (n_EB vs n_Hoeffding) — вещественная
   ТЕЛЕМЕТРИЯ стоимости; решение о приёме в бенче точное
   (валидация всё-или-ничего, error == 0 в Fractions).
3. Фазы адаптера/непрерывности — утверждения об адаптере на задачу
   (`AdapterGrowth.ContinualIsolation`); этот модуль добавляет
   только композицию, а не новую теорию забывания.
-/

namespace Hagi.Theory.MiniHagiLoop

open Hagi.Theory.ExactBypass Hagi.Theory.AdapterGrowth
open Hagi.Theory.OEComplete

/-! ## `full_loop_sound`: композиция -/

section FullLoop

variable {ι V : Type} [Fintype V] [Nonempty V]
    {Prog Obs : Type}
    [DecidableEq Obs] (obsV : Prog → Obs)

/-- **Корректность полного цикла**: один сертифицированный прогон
полного цикла сохраняет ВСЕ фазовые инварианты одновременно. Каждый конъюнкт
вывода — ДОСЛОВНЫЙ вывод теоремы компонента
(`exact_gate_sound`, `adapter_step_certified`,
`adapter_isolation_zero_forgetting`, `oe_search_complete`,
`empirical_bernstein_mean_bound`) — композиция не добавляет
гипотез и ничего не ослабляет. -/
theorem full_loop_sound {p : ι → ℝ} {cov : List ι}
    (hGate : ExactGate p cov)
    -- П2/П3: принятый сертифицированный шаг адаптера
    {S : Type*} {obj : S → ℝ} {s s' : S}
    (hStep : obj s' < obj s)
    -- П4: задача A заморожена во время обучения задачи B
    {r d : Type*} [Fintype r] [Fintype d]
    (sA sA' : ι → AdaptState r d) (a : ι)
    (hFrozen : sA' a = sA a) (x : d → ℝ)
    -- П5: гипотеза полноты поиска OE
    {pP : Prog} {space : List Prog} (hIn : pP ∈ space)
    -- П5: гипотезы оценки среднего по EB
    (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∑ v, q v = 1)
    (X : ∀ t, (Fin t → V) → ℝ)
    (b : ℝ) (hb : 0 ≤ b) (hbnd : ∀ t pref, |X t pref| ≤ b)
    (sig : ℝ) (hsig : 0 < sig)
    (hmean : ∀ t pref,
      ∑ v, q v * X (t + 1) (Fin.snoc (α := fun _ => V) pref v) = 0)
    (hvar : ∀ t pref,
      ∑ v, q v * (X (t + 1) (Fin.snoc (α := fun _ => V) pref v)) ^ 2
        ≤ sig)
    (n : ℕ) (hn : 0 < n)
    (alpha : ℝ) (halpha1 : 0 < alpha) (halpha2 : alpha < 1) :
    -- П1: покрытые позиции дают РОВНО нулевой CE
    ceSum p cov = 0 ∧
    -- П2/П3: принятый шаг обновляет и строго убывает
    adapterStep obj s s' = s' ∧
      obj (adapterStep obj s s') < obj s ∧
    -- П4: выход задачи A ИДЕНТИЧЕН (нулевое забывание)
    perTaskVec sA' a x = perTaskVec sA a x ∧
    -- П5a: поиск OE с дедупликацией находит программу, эквивалентную по obs
    (∃ qw ∈ oeFirsts obsV space, obsV qw = obsV pP) ∧
    -- П5b: радиус среднего по EB ограничивает среднее по валидации
    1 - alpha ≤ Hagi.Probability.prodPq (fun _ => q)
      (fun ω => |Hagi.Probability.azumaSum X n ω / (n : ℝ)| <
        Real.sqrt (2 * sig * Real.log (2 / alpha) / (n : ℝ))
          + 2 * b * Real.log (2 / alpha) / (n : ℝ)) := by
  obtain ⟨hst, hobj⟩ := adapter_step_certified obj s s' hStep
  obtain ⟨q1, hq1mem, hq1obs⟩ := oe_search_complete obsV hIn
  exact ⟨exact_gate_sound p cov hGate, hst, hobj,
    adapter_isolation_zero_forgetting sA sA' a hFrozen x,
    ⟨q1, hq1mem, hq1obs⟩,
    Hagi.Probability.empirical_bernstein_mean_bound q hq0 hq1
      X b hb hbnd sig hsig hmean hvar n hn alpha halpha1 halpha2⟩

end FullLoop

/-! ## `IterativeLoop`: ЦИКЛ самоулучшения -/

section IterativeLoop

/-- Состояние итеративного цикла после k итераций: список
принятых примитивных программ (пополняется, без удаления, между итерациями).
-/ structure IterState (Prog ι : Type) where
  prims : List Prog

/-- Шаг цикла: итерация только ДОБАВЛЯЕТ новые принятые
примитивы (ничего никогда не удаляется и не изменяется). -/
def iterStep {Prog ι : Type} (st : IterState Prog ι)
    (new : List Prog) : IterState Prog ι where
  prims := st.prims ++ new

/-- Позиция покрыта состоянием тогда и только тогда, когда её
покрывает некоторый принятый примитив (задан абстрактным предикатом `CovP`). -/
def coversPrim {Prog ι : Type} (CovP : Prog → ι → Prop)
    (st : IterState Prog ι) (i : ι) : Prop :=
  ∃ p ∈ st.prims, CovP p i

/-- **Монотонность покрытия за одну итерацию**: шаг с
добавлением сохраняет каждую ранее покрытую позицию. -/
theorem coverage_append_monotone {Prog ι : Type}
    (CovP : Prog → ι → Prop) (st : IterState Prog ι)
    (new : List Prog) (i : ι)
    (h : coversPrim CovP st i) :
    coversPrim CovP (iterStep st new) i := by
  obtain ⟨p, hp, hcov⟩ := h
  exact ⟨p, List.mem_append_left _ hp, hcov⟩

/-- **Корректность итеративного цикла**: если КАЖДАЯ итерация
прогона из n итераций расширяет список примитивов аддитивно
(точный гейт консервативен: позиция, покрытая принятым
примитивом, остаётся покрытой — `coverage_append_monotone`), то
покрытие финального состояния содержит покрытие КАЖДОГО
более раннего состояния (в частности начального). Индукция по n.

ОГРАНИЧЕНИЕ: инварианты полного цикла на итерацию (гейт, шаг
адаптера, изоляция, OE, EB) — это в точности выводы `full_loop_sound`,
применённые на каждой итерации при её собственных гипотезах;
НОВОЕ математическое содержание здесь — только цепочка монотонного
покрытия. -/
theorem iterative_loop_sound {Prog ι : Type}
    (CovP : Prog → ι → Prop)
    (n : ℕ) (st : ℕ → IterState Prog ι)
    (hAdd : ∀ k < n, ∃ new, st (k + 1) = iterStep (st k) new)
    (k : ℕ) (hk : k ≤ n) (i : ι)
    (h0 : coversPrim CovP (st k) i) :
    coversPrim CovP (st n) i := by
  have key : ∀ (m k : ℕ), k + m = n →
      coversPrim CovP (st k) i → coversPrim CovP (st n) i := by
    intro m
    induction m with
    | zero =>
      intro k hk h
      have hkn : k = n := by omega
      subst hkn
      exact h
    | succ m ih =>
      intro k hk h
      obtain ⟨new, hstep⟩ := hAdd k (by omega)
      have h1 : coversPrim CovP (st (k + 1)) i := by
        rw [hstep]
        exact coverage_append_monotone CovP (st k) new i h
      exact ih (k + 1) (by omega) h1
  exact key (n - k) k (by omega) h0

end IterativeLoop

/-! ## `UniversalLoop`: полный живой корпус -/

section UniversalLoop

/-- **Аддитивность покрытия по объединению**: если состояние
цикла покрывает каждую позицию списка домена `lA` И каждую
позицию списка домена `lB`, то оно покрывает каждую позицию
корпуса-ОБЪЕДИНЕНИЯ `lA ++ lB`. Расширение корпуса объединением
доменов никогда не нарушает монотонность покрытия. -/
theorem universal_loop_corpus_mono {Prog ι : Type}
    (CovP : Prog → ι → Prop) (st : IterState Prog ι)
    (lA lB : List ι)
    (hA : ∀ i ∈ lA, coversPrim CovP st i)
    (hB : ∀ i ∈ lB, coversPrim CovP st i) :
    ∀ i ∈ lA ++ lB, coversPrim CovP st i := by
  intro i hi
  rcases List.mem_append.mp hi with h | h
  · exact hA i h
  · exact hB i h

end UniversalLoop

end Hagi.Theory.MiniHagiLoop
