/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Cert.StepGen
import Mathlib.Tactic

set_option linter.style.header false

/-!
# KV-cache на инференсе: кэшированное внимание — это точный пересчёт


Расширение линии сертификации вычислений
(`SparseInferenceCert` `ComputeToQuality`) на последовательностный инференс: сертификат
KV-cache — у кэшированного внимания (каждый новый токен посещает
сохранённые ключи/значения через накопленную сводку) работа на
токен равна `t + 1`, тогда как режим пересчёта с нуля на каждом
шаге ПОВТОРНО посещает каждый прошлый токен, а кэшированный выход
ТОЧНО равен полному пересчёту. Новым является только УПАКОВКА; каждый
ингредиент — на честном уровне List:

* объект точности — маршрут (b) из анализа: softmax-внимание НЕ
  разлагается аддитивно по ВЕСАМ (нормализатор глобальный), зато пара
  аккумуляторов (den, num) разлагается: den = Σ e^{q·k}, num = Σ
  e^{q·k}·v — ПРОСТЫЕ СУММЫ по списку токенов, поэтому инкрементальное
  обновление (den + e^s, num + e^s·v) — это ровно один добавленный член
  — `kv_cache_exact`. Бегущий logsumexp — лог-образ
  аддитивного den: `lseCombine a b = log(eᵃ + eᵇ)`
  ассоциативно (`lse_combine_assoc`, доказано точно) и комбинирует
  нормализаторы (`lse_cache_step`); маршрут (a) (линейные
  аддитивные сводные в стиле GDN, контраст с рекуррентностью
  лага 1 в `Hagi.External.MemT.GDN2`) разлагается ещё более тривиально и
  цитируется как контраст, здесь не формализуется;
* модель работы — это дисциплина (стиль `localField_dense_
  work`, `denseMatVecWork`): определения на ℕ, теоремы только О
  произведениях, тождества произведений без деления —
  `2·cachedTotalWork n = n(n+1)` (квадрат) против
  `6·recomputeTotalWork n = n(n+1)(n+2)` (куб), точное
  отношение `(n+2)/3` (`kv_work_ratio`), строго cached <
  recompute при n ≥ 2 (`kv_total_work_lt`);
* сертифицированный переход — паттерн упаковки
  (`sparse_step_certified` над ядром
  `Hagi.Cert.CertStepGen`): `kv_step_certified` тратит
  `cachedTokenWork` в канале бюджета и НОЛЬ в канале риска —
  точность (`kv_cache_exact`) делает трату ошибки
  нулевой; это и есть сертификат.

Честная область действия:

* ОДНА голова, СКАЛЯРНЫЙ носитель: score = q·k на ℝ, value ∈ ℝ;
  список токенов несёт пары (ключ, значение) (нет опасности усечения
  через `List.zip`); только потоковая инкрементальная форма.
* НЕТ утверждений о раскладке памяти (ни страничного/блочного кэша, ни
  вытеснения по ёмкости); НЕТ учёта d² проекций — проекции
  исключены из ОБОИХ режимов, сертификат — только контраст числа
  проходов внимания;
  ни нескольких голов, ни утверждения о численной устойчивости (форма
  lse ДАНА как устойчивый образ, её превосходство не доказывается).
* Работа измеряется в модели чтения элементов; асимптотики в
  утверждениях нет; числа живут только в числовых леммах `Anchor`.
-/

set_option relaxedAutoImplicit false

namespace Hagi.Contracts.KVCacheCert

open scoped BigOperators

/-!  ## Носитель: score, состояние кэша, полный пересчёт -/

/--  Скор ключа `k` против запроса `q` (одна голова, скаляр). -/
def score (q k : ℝ) : ℝ := q * k

/--  Состояние KV-cache: сохранённый нормализатор (Σ e^{q·k}) и
сохранённая взвешенная сумма значений (Σ e^{q·k}·v) — бегущая сводка. -/
structure KVCache where
  /-- Сохранённый нормализатор `Σ e^{score}`. -/
  den : ℝ
  /-- Сохранённая взвешенная сумма значений `Σ e^{score}·v`. -/
  num : ℝ

/--  Пустой кэш (пустой префикс: den = num = 0). -/
def kvEmpty : KVCache := ⟨0, 0⟩

/--  Одно инкрементальное обновление кэша: токен `(k, v)` добавляется;
сводка получает ровно новый член. -/
noncomputable def kvStep (q : ℝ) (c : KVCache) (k v : ℝ) : KVCache :=
  ⟨c.den + Real.exp (score q k), c.num + Real.exp (score q k) * v⟩

/--  Знаменатель полного пересчёта по списку токенов: `Σ e^{score}`. -/
noncomputable def tokDen (q : ℝ) (toks : List (ℝ × ℝ)) : ℝ :=
  (toks.map fun t => Real.exp (score q t.1)).sum

/--  Числитель полного пересчёта по списку токенов:
`Σ e^{score}·v` (взвешенная сумма значений). -/
noncomputable def tokNum (q : ℝ) (toks : List (ℝ × ℝ)) : ℝ :=
  (toks.map fun t => Real.exp (score q t.1) * t.2).sum

/--  Полный выход softmax-внимания: взвешенная сумма значений по
глобальному нормализатору — эталон пересчёта с нуля. -/
noncomputable def tokFull (q : ℝ) (toks : List (ℝ × ℝ)) : ℝ :=
  tokNum q toks / tokDen q toks

/--  Кэш, построенный из префикса инкрементальными обновлениями
(foldl по списку токенов — потоковое построение). -/
noncomputable def tokKV (q : ℝ) (toks : List (ℝ × ℝ)) : KVCache :=
  toks.foldl (fun c t => kvStep q c t.1 t.2) kvEmpty

/--  Выход кэшированного внимания для нового токена, вычисленный только
по сохранённой сводке: `(num + e^s·v) / (den + e^s)`. -/
noncomputable def cachedAttn (c : KVCache) (s v : ℝ) : ℝ :=
  (c.num + Real.exp s * v) / (c.den + Real.exp s)

/-!  ## Механизм точности (аккумулятор foldl = сумма по map) -/

/--  **Механизм (den)**: den потокового аккумулятора foldl равен
начальному den плюс сумма экспонент по map — индукция по списку
токенов. -/
theorem foldl_den_eq (q : ℝ) (toks : List (ℝ × ℝ)) (c : KVCache) :
    (toks.foldl (fun c t => kvStep q c t.1 t.2) c).den
      = c.den + tokDen q toks := by
  induction toks generalizing c with
  | nil => simp [tokDen]
  | cons t ts ih =>
    rw [List.foldl_cons, ih]
    simp only [tokDen, List.map_cons, List.sum_cons, kvStep]
    ring

/--  **Механизм (num)**: num потокового аккумулятора foldl равен
начальному num плюс сумма взвешенных значений по map. -/
theorem foldl_num_eq (q : ℝ) (toks : List (ℝ × ℝ)) (c : KVCache) :
    (toks.foldl (fun c t => kvStep q c t.1 t.2) c).num
      = c.num + tokNum q toks := by
  induction toks generalizing c with
  | nil => simp [tokNum]
  | cons t ts ih =>
    rw [List.foldl_cons, ih]
    simp only [tokNum, List.map_cons, List.sum_cons, kvStep]
    ring

/--  **Добавление (den)**: добавление одного токена прибавляет к
знаменателю ровно его экспоненту. -/
theorem tokDen_append (q k v : ℝ) (toks : List (ℝ × ℝ)) :
    tokDen q (toks ++ [(k, v)])
      = tokDen q toks + Real.exp (score q k) := by
  simp [tokDen, List.map_append, List.sum_append]

/--  **Добавление (num)**: добавление одного токена прибавляет к
числителю ровно его взвешенное значение. -/
theorem tokNum_append (q k v : ℝ) (toks : List (ℝ × ℝ)) :
    tokNum q (toks ++ [(k, v)])
      = tokNum q toks + Real.exp (score q k) * v := by
  simp [tokNum, List.map_append, List.sum_append]

/--  **ГЛАВНОЕ 1 — корректность KV-cache**:
кэшированный инкрементальный выход (только по сохранённой
сводке) РАВЕН полному пересчёту по расширенному списку токенов —
`cached = exact
recompute`, на уровне носителя List. Почти определение ПО
ЗАМЫСЛУ: честный объект — пара (den, num) простых сумм (сами softmax-веса НЕ
разлагаются; нормализатор переносится с собой — маршрут (b) анализа). -/
theorem kv_cache_exact (q k v : ℝ) (toks : List (ℝ × ℝ)) :
    cachedAttn (tokKV q toks) (score q k) v
      = tokFull q (toks ++ [(k, v)]) := by
  have hden : (tokKV q toks).den = tokDen q toks := by
    have h := foldl_den_eq q toks kvEmpty
    simpa [tokKV, kvEmpty] using h
  have hnum : (tokKV q toks).num = tokNum q toks := by
    have h := foldl_num_eq q toks kvEmpty
    simpa [tokKV, kvEmpty] using h
  unfold cachedAttn tokFull
  rw [hnum, hden, tokDen_append, tokNum_append]

/-!  ## Слой бегущего logsumexp -/

/--  Комбинирование log-sum-exp: ассоциативный лог-образ аддитивного
обновления знаменателя. -/
noncomputable def lseCombine (a b : ℝ) : ℝ :=
  Real.log (Real.exp a + Real.exp b)

/--  Знаменатель непустого списка токенов положителен (каждая
экспонента положительна; `List.sum_pos`). -/
theorem den_pos (q : ℝ) (toks : List (ℝ × ℝ)) (hne : toks ≠ []) :
    0 < tokDen q toks := by
  induction toks with
  | nil => exact absurd rfl hne
  | cons t ts ih =>
    simp only [tokDen]
    exact List.sum_pos _ (fun x hx => by
      simp only [List.mem_map] at hx
      obtain ⟨t', _, hx'⟩ := hx
      rw [← hx']
      exact Real.exp_pos _) (by simp)

/--  **Комбинирование lse ассоциативно** — доказано ТОЧНО (без
численных методов): `log(e^{log(eᵃ+eᵇ)} + e^c) = log(eᵃ + e^{log(eᵇ+e^c)})`
через `Real.exp_log` на положительных суммах и обычный `add_assoc`.
Обновление бегущего нормализатора применимо при любой группировке. -/
theorem lse_combine_assoc (a b c : ℝ) :
    lseCombine (lseCombine a b) c = lseCombine a (lseCombine b c) := by
  have h1 : 0 < Real.exp a + Real.exp b := by
    have := Real.exp_pos a; have := Real.exp_pos b; linarith
  have h2 : 0 < Real.exp b + Real.exp c := by
    have := Real.exp_pos b; have := Real.exp_pos c; linarith
  unfold lseCombine
  rw [Real.exp_log h1, Real.exp_log h2]
  congr 1
  ring

/--  **Бегущий logsumexp**: лог-знаменатель расширенного списка —
lse-комбинация сохранённого лог-знаменателя и нового скор —
устойчивая форма `tokDen_append` (нужен непустой префикс: лог пустого
den 0 не определён). -/
theorem lse_cache_step (q k v : ℝ) (toks : List (ℝ × ℝ))
    (hne : toks ≠ []) :
    Real.log (tokDen q (toks ++ [(k, v)]))
      = lseCombine (Real.log (tokDen q toks)) (score q k) := by
  have hpos := den_pos q toks hne
  unfold lseCombine
  rw [tokDen_append, Real.exp_log hpos]

/-!  ## Модель работы (дисциплина, без деления) -/

/--  Работа кэша на токен при длине префикса `t`: ОДИН проход нового
запроса по `t` сохранённым ключам плюс сам токен — `t + 1` чтений
элементов. (Проекции исключены из ОБОИХ режимов: сертификат — контраст
проходов внимания.) -/
def cachedTokenWork (t : ℕ) : ℕ := t + 1

/--  Работа режима пересчёта на токен при длине префикса `t`:
порождение с нуля повторно посещает КАЖДЫЙ прошлый токен — токен `s`
(из `t + 1` в префиксе) посещает `s + 1` ключей, в сумме. -/
def recomputeTokenWork (t : ℕ) : ℕ := ∑ s ∈ Finset.range (t + 1), (s + 1)

/--  Полная работа кэша на потоке из `n` токенов: сумма проходов на
токен — КВАДРАТИЧНЫЙ режим. -/
def cachedTotalWork (n : ℕ) : ℕ :=
  ∑ t ∈ Finset.range n, cachedTokenWork t

/--  Полная работа пересчёта на потоке из `n` токенов: каждый шаг
повторяет весь префикс — КУБИЧЕСКИЙ режим. -/
def recomputeTotalWork (n : ℕ) : ℕ :=
  ∑ t ∈ Finset.range n, recomputeTokenWork t

/--  **Оценка работы кэша на токен**: при константе `C ≥ 1` работа кэша
на токен не превосходит `C·(t + 1)` — честное утверждение O(n)
на токен (константа 1 уже её даёт: проход — это ровно
`t + 1` чтений). -/
theorem cached_step_work_le (t C : ℕ) (hC : 1 ≤ C) :
    cachedTokenWork t ≤ C * (t + 1) := by
  unfold cachedTokenWork
  nlinarith

/--  **Честное разбиение**: работа шага в режиме пересчёта — это работа
шага кэша ПЛЮС повторно посещённое прошлое (внутренняя сумма по
`s < t`) — пересчёт предыдущих токенов и есть вся разница
режимов. -/
theorem recompute_step_split (t : ℕ) :
    recomputeTokenWork t
      = cachedTokenWork t + ∑ s ∈ Finset.range t, (s + 1) := by
  unfold recomputeTokenWork cachedTokenWork
  rw [Finset.sum_range_succ]
  omega

theorem cachedTotalWork_succ (n : ℕ) :
    cachedTotalWork (n + 1)
      = cachedTotalWork n + cachedTokenWork n := by
  unfold cachedTotalWork
  rw [Finset.sum_range_succ]

theorem recomputeTokenWork_succ (t : ℕ) :
    recomputeTokenWork (t + 1)
      = recomputeTokenWork t + (t + 2) := by
  unfold recomputeTokenWork
  rw [Finset.sum_range_succ]

/--  **Замкнутая форма шага кэша** (без деления): удвоенная работа
шага пересчёта равна `(t+1)(t+2)` — тождество треугольных чисел
`∑_{s ≤ t} (s+1) = (t+1)(t+2)/2` без деления в ℕ. -/
theorem recompute_step_work_eq (t : ℕ) :
    2 * recomputeTokenWork t = (t + 1) * (t + 2) := by
  induction t with
  | zero => simp [recomputeTokenWork]
  | succ t ih =>
    rw [recomputeTokenWork_succ]
    have h : (t + 1) * (t + 2) + 2 * (t + 2)
        = (t + 2) * (t + 3) := by ring
    nlinarith [ih, h]

/--  **ГЛАВНОЕ 2 (полная работа кэша, квадрат)**: тождество полной
работы кэша — `2·cachedTotalWork n = n(n+1)` (форма суммы
треугольных чисел без деления; индукция, без деления в ℕ). -/
theorem cached_total_work_eq (n : ℕ) :
    2 * cachedTotalWork n = n * (n + 1) := by
  induction n with
  | zero => simp [cachedTotalWork]
  | succ n ih =>
    rw [cachedTotalWork_succ]
    have h : n * (n + 1) + 2 * (n + 1) = (n + 1) * (n + 2) := by ring
    unfold cachedTokenWork
    nlinarith [ih, h]

/--  **ГЛАВНОЕ 2 (полная работа пересчёта, куб)**: тождество полной
работы пересчёта — `6·recomputeTotalWork n = n(n+1)(n+2)` (тождество
тетраэдрических чисел без деления; индукция по рекурсии шагов с
замкнутой формой шага `recompute_step_work_eq`). -/
theorem recompute_total_work_eq (n : ℕ) :
    6 * recomputeTotalWork n = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp [recomputeTotalWork]
  | succ n ih =>
    have hstep := recompute_step_work_eq n
    have hrec : recomputeTotalWork (n + 1)
        = recomputeTotalWork n + recomputeTokenWork n := by
      unfold recomputeTotalWork
      rw [Finset.sum_range_succ]
    rw [hrec]
    have h : n * (n + 1) * (n + 2) + 3 * ((n + 1) * (n + 2))
        = (n + 1) * (n + 2) * (n + 3) := by ring
    nlinarith [ih, hstep, h]

/--  **ГЛАВНОЕ 2 — точное отношение вычислений**: полный пересчёт
РОВНО в `(n+2)/3` раз больше полной работы кэша — учёт KV-cache
куб против квадрата в одном тождестве (`3·recompute = (n+2)·cached`),
сокращение множителя 2 из двух тождеств произведений. -/
theorem kv_work_ratio (n : ℕ) :
    3 * recomputeTotalWork n = (n + 2) * cachedTotalWork n := by
  have h6 : 6 * recomputeTotalWork n = (n + 2) * (2 * cachedTotalWork n) := by
    have hA := recompute_total_work_eq n
    have hB := cached_total_work_eq n
    nlinarith [hA, hB]
  have h2 : 2 * (3 * recomputeTotalWork n)
      = 2 * ((n + 2) * cachedTotalWork n) := by
    calc 2 * (3 * recomputeTotalWork n)
        = 6 * recomputeTotalWork n := by ring
      _ = (n + 2) * (2 * cachedTotalWork n) := h6
      _ = 2 * ((n + 2) * cachedTotalWork n) := by ring
  exact Nat.mul_left_cancel (by norm_num) h2

/--  **ГЛАВНОЕ 3 — строгое преимущество по полной работе**: со второго
токена полная работа кэша СТРОГО меньше полной работы пересчёта
(шаг t = 1 уже платит за один повторно посещённый прошлый токен).
Посылка необходима: при n ≤ 1 режимы совпадают. -/
theorem kv_total_work_lt (n : ℕ) (hn : 2 ≤ n) :
    cachedTotalWork n < recomputeTotalWork n := by
  have hsplit : recomputeTotalWork n
      = cachedTotalWork n
        + ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range t, (s + 1) := by
    unfold recomputeTotalWork cachedTotalWork
    rw [Finset.sum_congr rfl (fun t _ => recompute_step_split t)]
    simp [Finset.sum_add_distrib]
  have hterm : (∑ s ∈ Finset.range (1 : ℕ), (s + 1))
      ≤ ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range t, (s + 1) :=
    Finset.single_le_sum
      (f := fun t => ∑ s ∈ Finset.range t, (s + 1))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hn)
  have h1 : (∑ s ∈ Finset.range (1 : ℕ), (s + 1)) = 1 := by simp
  omega

/-!  ## Сертифицированный переход (упаковка над ядром) -/

/--  **Шаг KV-cache — сертифицированный переход**:
шаг кэшированного внимания, упакованный как
`Hagi.Cert.CertStepGen` (паттерн
`sparse_step_certified`): канал бюджета тратит работу кэша на токен
`workSpend` (подставить `cachedTokenWork t`; учёт вычислений), канал
риска тратит НОЛЬ ошибки — точность (`kv_cache_exact`) делает трату
ошибки нулевой, а весь прежний риск — явным неотрицательным
остатком — это и есть сертификат: корректность + утверждение о стоимости в
одном объекте. -/
noncomputable def kv_step_certified {S TaskId : Type*}
    (M : Hagi.Cert.SystemMetrics S TaskId)
    (obl : Hagi.Cert.StepObligations TaskId)
    (deltaLevel : S → ℝ)
    (workSpend : ℝ) (s s' : S)
    (drop : ℝ) (hdrop : 0 < drop)
    (hdesc : M.objective s' ≤ M.objective s - drop)
    (hbud : M.budget s' = M.budget s - workSpend)
    (hbudnn : 0 ≤ M.budget s')
    (riskRem : ℝ)
    (hrisk : M.risk s = 0 + riskRem)
    (hrisk' : M.risk s' = riskRem)
    (hrem : 0 ≤ riskRem)
    (delta : ℝ)
    (hdelta : deltaLevel s' = deltaLevel s - delta)
    (hdeltaNN : 0 ≤ deltaLevel s')
    (hfloors : Hagi.Cert.FloorsKept M obl s') :
    Hagi.Cert.CertStepGen M obl deltaLevel s s' where
  drop := drop
  drop_pos := hdrop
  descent := hdesc
  budgetSpend := workSpend
  budget_next := hbud
  budget_nonneg := hbudnn
  riskSpend := 0
  riskRem := riskRem
  risk_next := hrisk'
  risk_split := hrisk
  risk_nonneg := hrem
  delta := delta
  delta_next := hdelta
  delta_nonneg := hdeltaNN
  floorsKept := hfloors

/--  Трата риска упакованного шага KV-cache ровно нулевая — половина
сертификата о точности, структурно. -/
theorem kv_step_certified_zeroError {S TaskId : Type*}
    (M : Hagi.Cert.SystemMetrics S TaskId)
    (obl : Hagi.Cert.StepObligations TaskId)
    (deltaLevel : S → ℝ)
    (workSpend : ℝ) {s s' : S}
    (drop : ℝ) (hdrop : 0 < drop)
    (hdesc : M.objective s' ≤ M.objective s - drop)
    (hbud : M.budget s' = M.budget s - workSpend)
    (hbudnn : 0 ≤ M.budget s')
    (riskRem : ℝ)
    (hrisk : M.risk s = 0 + riskRem)
    (hrisk' : M.risk s' = riskRem)
    (hrem : 0 ≤ riskRem)
    (delta : ℝ)
    (hdelta : deltaLevel s' = deltaLevel s - delta)
    (hdeltaNN : 0 ≤ deltaLevel s')
    (hfloors : Hagi.Cert.FloorsKept M obl s') :
    (kv_step_certified M obl deltaLevel workSpend s s' drop hdrop
      hdesc hbud hbudnn riskRem hrisk hrisk' hrem delta hdelta hdeltaNN
      hfloors).riskSpend = 0 := rfl

/--  Трата вычислений упакованного шага KV-cache — аргумент работы
(подставить `cachedTokenWork t`). -/
theorem kv_step_certified_budgetSpend {S TaskId : Type*}
    (M : Hagi.Cert.SystemMetrics S TaskId)
    (obl : Hagi.Cert.StepObligations TaskId)
    (deltaLevel : S → ℝ)
    (workSpend : ℝ) {s s' : S}
    (drop : ℝ) (hdrop : 0 < drop)
    (hdesc : M.objective s' ≤ M.objective s - drop)
    (hbud : M.budget s' = M.budget s - workSpend)
    (hbudnn : 0 ≤ M.budget s')
    (riskRem : ℝ)
    (hrisk : M.risk s = 0 + riskRem)
    (hrisk' : M.risk s' = riskRem)
    (hrem : 0 ≤ riskRem)
    (delta : ℝ)
    (hdelta : deltaLevel s' = deltaLevel s - delta)
    (hdeltaNN : 0 ≤ deltaLevel s')
    (hfloors : Hagi.Cert.FloorsKept M obl s') :
    (kv_step_certified M obl deltaLevel workSpend s s' drop hdrop
      hdesc hbud hbudnn riskRem hrisk hrisk' hrem delta hdelta hdeltaNN
      hfloors).budgetSpend = workSpend := rfl

/-!  ## Числовые якоря: последовательность из 3 токенов -/

namespace Anchor

/--  Якорный префикс: два токена, скор `1·0 = 0`, значения 1, 2. -/
private def pre : List (ℝ × ℝ) := [(0, 1), (0, 2)]

/--  Полный якорь на 3 токена: скор 0, 0, 0; значения 1, 2, 3. -/
private def toks3 : List (ℝ × ℝ) := [(0, 1), (0, 2), (0, 3)]

/--  **Якорь полного пересчёта**: равномерные веса (все e⁰ = 1) дают
выход внимания `(1+2+3)/3 = 2`. -/
private theorem anchor_full : tokFull 1 toks3 = 2 := by
  simp only [tokFull, tokNum, tokDen, score, toks3, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/--  **Якорь кэшированного инкремента**: третий токен, вычисленный по
кэшу двух токенов — ЧЕРЕЗ `kv_cache_exact` (не голое
вычисление): шаг кэша равен полному пересчёту = 2. -/
theorem anchor_cached :
    cachedAttn (tokKV 1 pre) (score 1 0) 3 = 2 := by
  rw [kv_cache_exact 1 0 3 pre]
  have : pre ++ [(0, 3)] = toks3 := by
    simp [pre, toks3]
  rw [this, anchor_full]

/--  **Якорь lse-комбинации**: бегущий нормализатор в лог-пространстве
— `lseCombine (log 2) 0 = log 3` (знаменатели 2 → 3). -/
theorem anchor_lse : lseCombine (Real.log 2) 0 = Real.log 3 := by
  unfold lseCombine
  rw [Real.exp_log (by norm_num), Real.exp_zero]
  norm_num

/--  **Якоря работы**: поток из 3 токенов стоит `cachedTotalWork 3
= 1+2+3 = 6` cached reads against `recomputeTotalWork 3 =
1+3+6 = 10` чтений пересчёта — точное отношение
`(3+2)/3 = 10/6` из `kv_work_ratio`. -/
theorem anchor_work :
    cachedTotalWork 3 = 6 ∧ recomputeTotalWork 3 = 10 := by
  constructor
  · norm_num [cachedTotalWork, cachedTokenWork,
      Finset.sum_range_succ]
  · norm_num [recomputeTotalWork, recomputeTokenWork,
      Finset.sum_range_succ]

end Anchor

end Hagi.Contracts.KVCacheCert
