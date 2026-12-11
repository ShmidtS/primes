/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Mathlib.Tactic

set_option relaxedAutoImplicit false

/-!
# RollbackGate — точный гейт отката к состоянию до шага

Мост в Lean для гейта отката HAGI_v2: шаг оптимизатора,
пропускаемый валидацией, с ТОЧНЫМ откатом. Состояние контроллера —
снимок из трёх компонент (параметры, состояние оптимизатора, RNG);
шаг ФИКСИРУЕТСЯ, только если взвешенный выигрыш валидации строго
превышает бюджет ошибки, иначе ПОЛНОЕ состояние до шага
восстанавливается — точно, без частичного заимствования из кандидата.

## Якоря в источнике (HAGI_v2 ТОЛЬКО ДЛЯ ЧТЕНИЯ)

- снимки трёх компонент:
  источник: hagi/selfmodel.py:62-76 (params / optimizer / RNG);
- делаются на входе в шаг, до любых измерений:
  источник: hagi/selfmodel.py:88-91;
- условие фиксации `wb - wa > total_bound` (total_bound = e_gen +
  e_quant + e_route + m_safety):
  источник: hagi/selfmodel.py:127 и :145;
- точное восстановление состояния до шага при ОСТАНОВКЕ (params, optimizer, RNG):
  источник: hagi/selfmodel.py:151-156;
- контракт самопроверки `torch.equal(p, snap)` при ОСТАНОВКЕ — кодовой
  двойник `rollback_obj_exact`:
  источник: hagi/selfmodel.py:175-183.

## Ограничения

- Модель состояния — снимок из трёх компонент из источника;
  бэктрекинг (деление масштаба пополам) — это поиск ВНУТРИ
  шага; описанная выше семантика гейта/отката от него не зависит (он
  влияет лишь на ТО, КАКОЙ кандидат доходит до гейта). Расписание масштаба
  и предикат приёма для пробы НИЖЕ смоделированы; сам пробный шаг Adam — нет.
- Ветки ранней ОСТАНОВКИ (отсутствующие задачи, сбой backward,
  неконечный градиент, конфликт градиентов, вырожденное направление —
  источник: hagi/selfmodel.py:95-124) оставляют состояние нетронутым
  тем же образом; теорема гейта покрывает их все как `gate = false`.
- Покрытие соседями: `Hagi.Unified.CommitGate.holdSafe` покрывает
  только скалярный потенциал; объединяющая состояния `hold_rollback_total`
 — другая постановка без условия гейта; TTCAT
 восстанавливает последний ЗАФИКСИРОВАННЫЙ чекпоинт, а не
  состояние до шага. Ни одна из них не покрывает этот набор
  (условие гейта + полное состояние + бюджет + цепочка телеметрии).
-/

namespace Hagi.Theory.RollbackGate

/-- Вердикт контроллера для охраняемого шага.
источник: hagi/selfmodel.py:17 (`StepResult.action` ∈ {COMMIT, HOLD}). -/
inductive Action : Type
  | COMMIT : Action
  | HOLD : Action
deriving Repr

/-- Снимок состояния контроллера из трёх компонент: обучаемые
параметры, состояние оптимизатора, счётчик RNG. Откат восстанавливает
ВСЕ ТРИ в точности.
источник: hagi/selfmodel.py:62-76 (_snapshot_trainable,
_snapshot_optim, _snapshot_rng). -/
structure CtrlState (P O : Type*) where
  /-- Обучаемые параметры (снимок по индексу). -/
  params : P
  /-- Состояние оптимизатора (глубоко скопированный словарь состояния). -/
  optim : O
  /-- Состояние RNG (py/numpy/torch, смоделировано одним счётчиком). -/
  rng : ℕ
deriving Repr

/-- Гейт фиксации: взвешенный выигрыш валидации строго превышает
бюджет ошибки (`wb`/`wa` = взвешенные loss до/после,
`errBound` = e_gen + e_quant + e_route + m_safety).
источник: hagi/selfmodel.py:127 и :145 (`gain > total_bound`). -/
def commitGate (wb wa errBound : ℝ) : Prop := wb - wa > errBound

/-- Охраняемый шаг: состояние кандидата устанавливается, только когда
гейт проходит; иначе шаг ЕСТЬ тождественное отображение на
снимке (точное восстановление состояния до шага).
источник: hagi/selfmodel.py:139-156 (COMMIT устанавливает кандидата,
итоговый HOLD восстанавливает params + optimizer + RNG). -/
def guardedStep (gate : Bool) (s cand : CtrlState P O) :
    CtrlState P O :=
  if gate then cand else s

/-- Действие охраняемого шага. -/
def stepAction (gate : Bool) : Action :=
  if gate then Action.COMMIT else Action.HOLD

/-! ## Теорема о гейте: откат точен -/

/-- ГЕЙТ ОТКАТА КОРРЕКТЕН: не пройденный гейт оставляет ПОЛНОЕ
состояние контроллера (params, optimizer, RNG) РОВНО на снимке до шага.
источник: hagi/selfmodel.py:151-156 (итоговое восстановление при HOLD). -/
theorem rollback_gate_sound (gate : Bool) (s cand : CtrlState P O)
    (h : gate = false) : guardedStep gate s cand = s := by
  simp [guardedStep, h]

/-- Компонента: параметры не меняются при откате. -/
theorem rollback_state_params (gate : Bool) (s cand : CtrlState P O)
    (h : gate = false) :
    (guardedStep gate s cand).params = s.params := by
  rw [rollback_gate_sound gate s cand h]

/-- Компонента: состояние оптимизатора не меняется при откате. -/
theorem rollback_state_optim (gate : Bool) (s cand : CtrlState P O)
    (h : gate = false) :
    (guardedStep gate s cand).optim = s.optim := by
  rw [rollback_gate_sound gate s cand h]

/-- Компонента: состояние RNG не меняется при откате. -/
theorem rollback_state_rng (gate : Bool) (s cand : CtrlState P O)
    (h : gate = false) :
    (guardedStep gate s cand).rng = s.rng := by
  rw [rollback_gate_sound gate s cand h]

/-- ТОЧНОСТЬ ЦЕПОЧКИ ОБЪЕКТИВОВ: для ЛЮБОГО детерминированного
наблюдателя объективов на состоянии объектив после отката равен
объективу до шага — ТОЧНОЕ равенство, а не оценка. Это
функциональный двойник самопроверки `torch.equal` из источника на
каждом параметре.
источник: hagi/selfmodel.py:175-183 (case2 HOLD+rollback утверждает
точное равенство параметров). -/
theorem rollback_obj_exact (gate : Bool) (s cand : CtrlState P O)
    (obj : CtrlState P O → ℝ) (h : gate = false) :
    obj (guardedStep gate s cand) = obj s := by
  rw [rollback_gate_sound gate s cand h]

/-! ## Бюджет: откат ничего не тратит -/

/-- Трата бюджета валидации для охраняемого шага: бюджет
списывается только при COMMIT; шаг HOLD/откат ничего не тратит. -/
def budgetSpend (gate : Bool) (δ : ℝ) : ℝ :=
  if gate then δ else 0

/-- Не пройденный гейт НЕ потребляет бюджет валидации — δ-бюджет
тратится только зафиксированными раундами. -/
theorem rollback_budget_unspent (gate : Bool) (δ : ℝ)
    (h : gate = false) : budgetSpend gate δ = 0 := by
  simp [budgetSpend, h]

/-- Полный бюджет списка шагов: траты суммируются
только по зафиксированным шагам. -/
def budgetOf (gates : List Bool) (δ : ℝ) : ℝ :=
  (gates.map (fun g => budgetSpend g δ)).sum

/-- Бюджет списка шагов ограничен числом
зафиксированных шагов, умноженным на δ за одну фиксацию. -/
theorem budgetOf_le (gates : List Bool) (δ : ℝ) (_hδ : 0 ≤ δ) :
    budgetOf gates δ ≤ gates.count true * δ := by
  induction gates with
  | nil => simp [budgetOf]
  | cons g gs ih =>
    have hcount : (g :: gs).count true
        = gs.count true + (if g then 1 else 0) := by
      cases g <;> simp
    simp only [budgetOf, List.map_cons, List.sum_cons]
    simp only [budgetOf, budgetSpend] at ih
    rw [hcount]
    cases g
    · simp only [budgetSpend, Bool.false_eq_true, ite_false, Nat.add_zero]
      linarith
    · simp only [budgetSpend, ite_true]
      push_cast
      linarith

/-! ## Фиксация: гейт сертифицирует реальный выигрыш -/

/-- ЗАФИКСИРОВАННЫЙ СЕРТИФИЦИРОВАННЫЙ ВЫИГРЫШ: пройденный гейт означает,
что взвешенный loss после шага строго меньше loss до шага минус бюджет
ошибки — сертифицированный выигрыш не меньше бюджета.
источник: hagi/selfmodel.py:145 (`gain > total_bound`,
certified_gain). -/
theorem commit_certified_gain (wb wa errBound : ℝ)
    (herr : 0 ≤ errBound) (h : commitGate wb wa errBound) :
    wa < wb - errBound ∧ 0 < wb - wa := by
  unfold commitGate at h
  constructor <;> linarith

/-! ## Телеметрия: в смешанной цепочке нет фантомных остановок -/

/-- Один шаг цепочки: решение гейта вместе с состоянием
кандидата, относительно которого оно вычислялось. -/
abbrev ChainStep (P O : Type*) := Bool × CtrlState P O

/-- Свёртка смешанной цепочки commit/hold по начальному снимку:
каждый шаг — это `guardedStep`. -/
def runChain (s : CtrlState P O) :
    List (ChainStep P O) → CtrlState P O
  | [] => s
  | (g, cand) :: rest => runChain (guardedStep g s cand) rest

/-- Последнее ЗАФИКСИРОВАННОЕ состояние цепочки: самое недавнее
состояние, установленное пройденным гейтом (`s`, если таких нет). -/
def lastCommitted (s : CtrlState P O) :
    List (ChainStep P O) → CtrlState P O
  | [] => s
  | (g, cand) :: rest =>
      if g = true then lastCommitted cand rest
      else lastCommitted s rest

/-- ТЕЛЕМЕТРИЯ: после смешанной цепочки итоговое состояние ЕСТЬ
последнее зафиксированное состояние — каждый концевой/внутренний откат
вносит ровно ничего, поэтому в цепочке телеметрии нет фантомных состояний. -/
theorem rollback_chain_telemetry (s : CtrlState P O)
    (chain : List (ChainStep P O)) :
    runChain s chain = lastCommitted s chain := by
  induction chain generalizing s with
  | nil => rfl
  | cons step rest ih =>
    obtain ⟨g, cand⟩ := step
    cases hg : g with
    | false =>
      subst hg
      simpa [runChain, lastCommitted, guardedStep] using ih s
    | true =>
      subst hg
      simpa [runChain, lastCommitted, guardedStep] using ih cand

/-! ## Отрицательный результат: слабый гейт может проигрывать -/

/-- СЛАБЫЙ ГЕЙТ ПРОИГРЫВАЕТ: фиксация без условия гейта может
строго УХУДШИТЬ объектив — мотивирующий контрпример для
гейта. Конкретно: состояние с одним параметром, где у кандидата
хуже объектив, проталкивается с `gate = true`, хотя
условие гейта не выполнено. -/
theorem weak_gate_loses :
    ∃ (obj : CtrlState ℕ ℕ → ℝ) (s cand : CtrlState ℕ ℕ)
      (errBound : ℝ),
        ¬ commitGate (obj s) (obj cand) errBound ∧
        obj (guardedStep true s cand) > obj s := by
  refine ⟨fun st => st.params, ⟨0, 0, 0⟩, ⟨1, 0, 0⟩, 0, ?_, ?_⟩
  · unfold commitGate; norm_num
  · unfold guardedStep; norm_num

/-- Мост к бэктрекингу: пробный масштаб `btScale bt`
bt-й пробы (`scale = 1.0`, затем `scale *= 0.5` после каждой пробы,
которая не зафиксировала).
источник: hagi/selfmodel.py:133-134 и :174. -/
noncomputable def btScale (bt : ℕ) : ℝ := (1 / 2 : ℝ) ^ bt

/-- Предикат приёма ОДНОЙ пробы бэктрекинга: худшая регрессия по
задачам остаётся в пределах `mtr` (max_task_regression), а взвешенный
выигрыш валидации строго превышает бюджет ошибки (`gain > total_bound`).
Здесь НЕТ члена Арьихо: код никогда не образует скалярного
произведения градиента и направления для решения о приёме.
источник: hagi/selfmodel.py:164-169. -/
def backtrackAccept (wb wa errBound worst mtr : ℝ) : Prop :=
  worst ≤ mtr ∧ wb - wa > errBound

/-- **`backtrack_accept_drop`** (форма h1 для `warmup_safe` при пробе COMMIT):
принятая проба понижает взвешенный loss валидации больше чем на бюджет
ошибки: `wa ≤ wb − drop`, где `drop := wb − wa − errBound ≥ 0` (на деле
строго положительно). `drop` — факт предиката приёма, а не
гипотеза.
источник: hagi/selfmodel.py:169 (ранний возврат при `gain > total_bound`). -/
theorem backtrack_accept_drop (wb wa errBound worst mtr : ℝ)
    (herr : 0 ≤ errBound) (h : backtrackAccept wb wa errBound worst mtr) :
    wa ≤ wb - (wb - wa - errBound) ∧ 0 ≤ wb - wa - errBound := by
  unfold backtrackAccept at h
  obtain ⟨_, hg⟩ := h
  constructor <;> linarith

/-- Без фиксации следующая проба использует половину масштаба.
источник: hagi/selfmodel.py:174 (`scale *= 0.5`). -/
theorem backtrack_scale_halves (bt : ℕ) :
    btScale (bt + 1) = btScale bt / 2 := by
  unfold btScale
  rw [pow_succ]
  ring

/-- **`backtrack_trials_bounded`**: `btScale` не возрастает, поэтому
масштаб более поздней пробы никогда не превосходит масштаб ранней; при
значении по умолчанию `btScale 8 = 1 / 256`. Цикл — ограниченный for по
`max_backtracks + 1` пробам, поэтому завершение — по построению, а не
по критерию минимального шага.
источник: hagi/selfmodel.py:78 и :134. -/
theorem backtrack_trials_bounded :
    Monotone (fun bt => -btScale bt) ∧ btScale 8 = 1 / 256 := by
  constructor
  · intro a b hab
    unfold btScale
    have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) hab
    linarith
  · unfold btScale
    norm_num

end Hagi.Theory.RollbackGate
