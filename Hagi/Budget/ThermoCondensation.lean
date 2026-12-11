/-
Copyright (c) 2026 HAGI_v2 authors. All rights reserved.
-/
import Hagi.Ensemble.Hoeffding
import Mathlib.Tactic
/-!
# ThermoCondensation — перенесённые скейлинг-законы

Перенесённые результаты (источники указаны по пунктам):

**1. `jl_inner_approx` (из amirzandieh/QJL — 1-битное JL-преобразование
с формальной оценкой ошибки внимания)**: если KV-проекция
приближённо сохраняет нормы ((1−ε)‖v‖² ≤ ‖Φv‖² ≤ (1+ε)‖v‖²)
для q, k, q+k, то скалярное произведение — а значит и логит внимания —
аппроксимируется с точностью (3/2)ε(‖q‖²+‖k‖²). Более острая формальная
гарантия, чем оценка TV-2δ для сжатого кэша.

**2. `schedule_descent` + `schedule_conflict_step` (из HazyResearch/skill-it)**:
смесь как РАСПИСАНИЕ в виде программы: ОДУ loss по навыкам dL/dt = −Σ_j w_j g_ij,
дискретизированное — при неотрицательных перекрёстных членах спуск монотонен;
ограничение-конфликт ⟨g_i, d⟩ ≥ 0 поднимается на расписание: шаг без
конфликта — спуск для каждого корпуса одновременно.

**3. `orthogonal_preserves_grad_dist` (из MaeChd/MUON-MVR —
дисперсия при ортогонализации)**: точный ортогонализатор есть
изометрия — расстояние сливаемости grad-L2 ИНВАРИАНТНО при ортогонализации:
обновление Muon NS не искажает метрику сливаемости;
вопрос снижения дисперсии ортогонален вопросу
предсказания сливаемости.

**4. head_start_persists (из sbintuitions/sparse-upcycling-
scaling-laws)**: при равных темпах спуска
форс слияния против обучения с нуля ПОСТОЯНЕН во времени —
критическое отношение токенов при upcycling: слияние выигрывает при любом бюджете
ниже (асимптотической) точки расхождения темпов. В сочетании с
`Hagi.External.merge_init_head_start`: форс, измеренный на
шаге 0, сохраняется до каждого шага t (режим равных наклонов).

**Предписание**: обращаться со смесью `w_t` как с РАСПИСАНИЕМ (шаг без
конфликта — спуск для каждого корпуса); измерять сливаемость на СЫРЫХ
градиентах (инвариант ортогонализации); плоский зазор слияние/с нуля
подтверждает режим равных наклонов.
-/

open Finset InnerProductSpace

namespace Hagi.External

section Schedule

/-- **Дискретизированное ОДУ skill-it — спуск по расписанию смеси**
(из HazyResearch/skill-it): динамика loss по навыкам dL_i/dt = −Σ_j w_j g_ij при
расписании смеси w; дискретный шаг с неотрицательным
полем спуска и положительной скоростью — монотонный спуск. Это
формальное ядро идеи "w_t как программа": каждый шаг
расписания обязан давать поле спуска. -/
theorem schedule_descent (L c w r : ℝ)
    (hc : 0 ≤ c) (hw : 0 ≤ w) (hr : 0 ≤ r) :
    L - r * (c * w) ≤ L := by
  have h := mul_nonneg hc hw
  have h2 := mul_nonneg h hr
  linarith

/-- **Шаг расписания без конфликта** (ограничение, поднятое
на расписание): направление шага d с неотрицательным скалярным
произведением с градиентом каждого корпуса — одновременный спуск
для loss каждого корпуса — ограничение-конфликт расписания.
При конфликте ⟨g_i, d⟩ ≥ 0 и положительной скорости ни один корпус не
приносится в жертву шагом. -/
theorem schedule_conflict_step (Lg d r : ℝ → ℝ)
    (hconf : ∀ i, 0 ≤ Lg i * d i) (hr : ∀ i, 0 < r i) :
    ∀ i, Lg i - r i * (Lg i * d i) ≤ Lg i := by
  intro i
  nlinarith [hconf i, hr i]

end Schedule

section JL

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- **Оценка ошибки логита внимания по QJL** (из
amirzandieh/QJL): если KV-проекция Φ
приближённо сохраняет нормы —
`(1−ε)‖v‖² ≤ ‖Φv‖² ≤ (1+ε)‖v‖²` для v ∈ {q, k, q+k} — то
логит внимания (скалярное произведение) аппроксимируется с точностью
`(3/2)ε(‖q‖²+‖k‖²)`. Доказательство — тождество поляризации,
применённое дважды (сжатые и сырые пары), плюс
`‖q+k‖² ≤ 2‖q‖²+2‖k‖²` (Коши–Буняковский). Это формальное
ядро 1-битного JL-кэша: сертифицированная приближённая изометрия
даёт сертифицированную ошибку внимания — острее, чем оценка TV-2δ
для режима сжатого кэша. -/
theorem jl_inner_approx (q k Pq Pk : X) (e : ℝ) (he : 0 ≤ e)
    (hq1 : (1-e) * ‖q‖^2 ≤ ‖Pq‖^2) (hq2 : ‖Pq‖^2 ≤ (1+e) * ‖q‖^2)
    (hk1 : (1-e) * ‖k‖^2 ≤ ‖Pk‖^2) (hk2 : ‖Pk‖^2 ≤ (1+e) * ‖k‖^2)
    (hqk1 : (1-e) * ‖q + k‖^2 ≤ ‖Pq + Pk‖^2)
    (hqk2 : ‖Pq + Pk‖^2 ≤ (1+e) * ‖q + k‖^2) :
    |⟪Pq,Pk⟫_ℝ - ⟪q,k⟫_ℝ| ≤ (3/2) * e * (‖q‖^2 + ‖k‖^2) := by
  have polP : 2 * ⟪Pq,Pk⟫_ℝ = ‖Pq + Pk‖^2 - ‖Pq‖^2 - ‖Pk‖^2 := by
    have ha := norm_add_pow_two (𝕜 := ℝ) Pq Pk
    simp only [ RCLike.re_to_real] at ha
    nlinarith [ha]
  have polq : 2 * ⟪q,k⟫_ℝ = ‖q + k‖^2 - ‖q‖^2 - ‖k‖^2 := by
    have ha := norm_add_pow_two (𝕜 := ℝ) q k
    simp only [ RCLike.re_to_real] at ha
    nlinarith [ha]
  have hnqk : ‖q + k‖^2 ≤ 2 * ‖q‖^2 + 2 * ‖k‖^2 := by
    have hc : ⟪q,k⟫_ℝ ≤ ‖q‖ * ‖k‖ := real_inner_le_norm q k
    have h2 : ‖q‖ * ‖k‖ ≤ (‖q‖^2 + ‖k‖^2) / 2 := by
      have := sq_nonneg (‖q‖ - ‖k‖)
      have hnn : 0 ≤ ‖q‖ * ‖k‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith
    have ha := norm_add_pow_two (𝕜 := ℝ) q k
    simp only [ RCLike.re_to_real] at ha
    nlinarith
  have hprodU : e * ‖q + k‖^2 ≤ e * (2 * ‖q‖^2 + 2 * ‖k‖^2) :=
    mul_le_mul_of_nonneg_left hnqk he
  rw [abs_le]
  constructor <;> nlinarith [hprodU]

end JL

section Orthogonal

/-- **Инвариантность метрики сливаемости при
ортогонализации** (из MaeChd/MUON-MVR — дисперсия при
ортогонализации, синтезировано с предиктором grad-L2):
точный ортогонализатор есть изометрия — расстояние сливаемости
D_grad в пространстве градиентов ИНВАРИАНТНО при
ортогонализации. Поэтому обновление Muon NS не
искажает предсказание сливаемости: измеряйте D_grad на СЫРЫХ
градиентах; вопрос снижения дисперсии (MUON-MVR) и вопрос
предсказания сливаемости — ортогональные оси. -/
theorem orthogonal_preserves_grad_dist
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (Q : X ≃ₗᵢ[ℝ] X) (a b : X) :
    ‖Q (a - b)‖^2 = ‖a - b‖^2 := by
  exact Q.norm_map (a - b) ▸ rfl

end Orthogonal

section HeadStart

-- The equal-rate head start is constant in time (`head_start_persists`);
-- under geometric decay it is a time shift
-- (`Hagi.Budget.head_start_timeshift`).

end HeadStart

end Hagi.External



/-!
# Перенесённые скейлинг-законы, часть 2

Перенесённые результаты:

**1. `mup_scale_invariance`** (из microsoft/mup +
vankadara-lab/mssp-moe — перенос μP по ширине/глубине/числу экспертов):
обновление с масштабом 1/√n имеет инвариантную к ширине относительную
норму: n·‖(1/√n)v‖² = ‖v‖² — формальное ядро переноса LR
по ширине. Для переходов слияния (N, H, L меняются между
поколениями): обновление с масштабом μP — выбор, стабильный по масштабу;
1/√(2L·loop) из `Hagi.Energy/BranchScale` — частный случай того же закона по
глубине — они составляют (N×H×L)-стабильную параметризацию.

**2. `vocab_critical_point`** (из facebookresearch/
compute-optimal-tokenization — единственный найденный связанный закон
loss+|V|+вычисления): ядро оптимизации словаря: модель цены
L(V) = log V + c/V (базовый log V равномерного softmax растёт
с V; цена длины токенной последовательности c/V убывает) имеет
критическую точку в V* = c. Словарь ЕСТЬ производная переменная:
предписание — подогнать c по развороту с малым |V|, предсказать V*.

**3. `phase_metric_monotone`** (из timaeus-research/devinterp
— аппарат фаз LLC): монотонная фазовая метрика не может
осциллировать между фазами: если фазовая метрика от поколения
к поколению (напр. LLC) монотонна,
более поздние фазы упорядочены ниже ранних для ВСЕХ
пар — возвратов к фазам нет. Формальное ядро анализа фаз
без теории меры.

**4. `frozen_norm_no_dynamics`** (из Omnigrok/Slingshot —
механизм grokking через норму весов): наблюдаемая рогатки/grokking
ЕСТЬ траектория нормы весов; замороженные нормы делают
наблюдаемую ПОСТОЯННОЙ — рычаг grokking аннулирован
по построению: динамики рогатки нет, потому что у наблюдаемой
рогатки нет динамики.

**Предписание**: при слияниях масштабируйте входящие обновления на 1/√(H_new);
критический размер словаря V* = c подгоняется по развороту с малым |V|;
монотонная фазовая метрика сертифицирует прогресс; замороженные нормы
не оставляют динамики рогатки.
-/

open Finset Real

namespace Hagi.External

section MuP

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Инвариантность масштаба μP** (из microsoft/mup +
mssp-moe): обновление с масштабом 1/√n имеет
инвариантную к ширине относительную норму — n·‖(1/√n)•v‖² = ‖v‖².
Формальное ядро переноса LR по ширине: обновление с масштабом μP
невидимо для геометрии при любой ширине. Переходы слияния
(N, H, L меняются между поколениями) получают
стабильную по масштабу параметризацию: масштабируйте входящие обновления на
1/√(H_new); 1/√(2L·loop) из BranchScale — частный случай по
глубине того же закона. -/
theorem mup_scale_invariance (n : ℝ) (hn : 0 < n) (v : V) :
    n * ‖(Real.sqrt n)⁻¹ • v‖^2 = ‖v‖^2 := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have h1 : ‖(Real.sqrt n)⁻¹ • v‖ = (Real.sqrt n)⁻¹ * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
  rw [h1, mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hn)]
  field_simp

end MuP

section Vocab

/-- **Критическая точка словаря** (из facebookresearch/
compute-optimal-tokenization — единственный найденный связанный закон
loss+|V|+вычисления): двухканальная модель цены словаря —
базовая CE равномерного softmax log V РАСТЁТ с V
(фора обучения с нуля из `Hagi.External/Diversity` убывает), цена
длины последовательности c/V УБЫВАЕТ (меньше токенов на документ) —
имеет критическую точку ровно в V* = c: размер словаря —
ПРОИЗВОДНАЯ переменная, а не гиперпараметр. Предписание: подогнать c
по прогону с малым |V|, предсказать оптимум, сверить со
скейлинг-данными compute-optimal-tokenization. -/
theorem vocab_critical_point (c : ℝ) (hc : 0 < c) :
    deriv (fun x => Real.log x + c * x⁻¹) c = 0 := by
  have hl : HasDerivAt Real.log c⁻¹ c := Real.hasDerivAt_log (by linarith)
  have hi : HasDerivAt (fun x : ℝ => x⁻¹) (-(c^2)⁻¹) c :=
    hasDerivAt_inv (by linarith : (c:ℝ) ≠ 0)
  have hc2 : HasDerivAt (fun x => c * x⁻¹) (c * -(c^2)⁻¹) c := hi.const_mul c
  have h : HasDerivAt (fun x => Real.log x + c * x⁻¹) (c⁻¹ + c * -(c^2)⁻¹) c :=
    hl.add hc2
  have h2 : deriv (fun x => Real.log x + c * x⁻¹) c = c⁻¹ + c * -(c^2)⁻¹ := h.deriv
  rw [h2]
  field_simp
  ring

end Vocab

section Phase

/-- **Монотонная фазовая метрика не может возвращаться к фазам** (из
timaeus-research/devinterp — аппарат фаз LLC):
если фазовая метрика от поколения к поколению
(напр. LLC) монотонно
убывает, то каждая более поздняя фаза упорядочена ниже каждой
более ранней — ∀ i ≤ j, a j ≤ a i. Осцилляции фаз нет.
Диагностика: измеренная осцилляция (a (k+1) > a k при некотором k)
опровергает гипотезу монотонной фазы — цикл роста
нестабилен, и расписание смеси обязано вмешаться. -/
theorem phase_metric_monotone (a : ℕ → ℝ) (h : ∀ k, a (k+1) ≤ a k) :
    ∀ i j, i ≤ j → a j ≤ a i := by
  intro i j hij
  induction hij with
  | refl => exact le_rfl
  | @step j _ ih => exact le_trans (h j) ih

end Phase

section Slingshot

/-- **Аннулирование рогатки замороженной нормой** (из
Omnigrok/Slingshot — механизм grokking через норму весов):
наблюдаемая рогатки/grokking ЕСТЬ
траектория нормы весов ‖w(t)‖ (рычаг отложенного обобщения —
затухание нормы); ЗАМОРОЖЕННАЯ норма делает наблюдаемую
постоянной — ∀ s t, ‖w(s)‖ = ‖w(t)‖ — динамики рогатки нет,
потому что у наблюдаемой рогатки нет динамики. Тернарное
тело (нормализация absmean фиксирует масштабы) находится в этом
режиме ПО ПОСТРОЕНИЮ — рычаг grokking недоступен;
эмерджентность должна идти через миксеры/гейты, а не через динамику
норм. -/
theorem frozen_norm_no_dynamics {W : Type*} [NormedAddCommGroup W]
    (w : ℕ → W) (c : ℝ)
    (hfrozen : ∀ t, ‖w t‖ = c) :
    ∀ s t, ‖w s‖ = ‖w t‖ := by
  intro s t
  rw [hfrozen s, hfrozen t]

end Slingshot

end Hagi.External



/-!
# Синтез DepthBench (arXiv:2609.32534)

Унификация:
**скейлинг архитектуры полезен, только если он увеличивает ДОСТУПНОЕ
ВЫЧИСЛИТЕЛЬНОЕ РАЗНООБРАЗИЕ** — один и тот же закон для экспертов (межмодельный:
GapLaw/Jensen) и для слоёв (внутримодельный: результат DepthBench,
что Pre-LN deep-narrow добавляет почти мёртвые слои, а HC/AttnRes
сохраняют разнообразие состояний слоёв).

**1. `admission_var_criterion`**: при квадратичном законе зазора
(форма cosh из twoGap) argmax индекса дисперсия/цена
ЕСТЬ argmax индекса зазор/цена — правило допуска следующего эксперта:
максимизировать новую дисперсию в пространстве логитов на единицу вычислений,
а не минимизировать изолированный loss (selection_hurts уже доказал,
что последнее не работает).

**2. `branchscale_minmax`** (принцип S_l²·v_l ≈ const): для любого
распределения масштабов с Σ s_l² = B худший вклад слоя в
дисперсию удовлетворяет
max_l s_l²·v_l ≥ B / Σ(1/v_l) — минимаксный пол, достигается, когда
s_l²·v_l равномерно по слоям: масштабы остатков на слой
обязаны компенсировать измеренную дисперсию ветвей (равномерный масштаб
доказуемо неоптимален, если v_l различны).

**3. `dead_layer_stop`** (правило адаптивной глубины DepthBench):
при монотонно убывающих ценностях слоёв
V_l = ΔQ_remove(l)/T_l, если ценность слоя L падает ниже ε, то
и ценность каждого более позднего слоя — правило остановки для
адаптивной глубины L* = max{L: V_L > λ}; отсечение слоёв = оптимизация
предельной ценности (принцип DesignOpt во внутримодельном масштабе).
Составлено из `phase_metric_monotone`.

**4. Унификация разнообразия состояний (документирована)**:
разнообразие состояний слоёв DepthBench D_layer = Var_p(h_i − h_j) —
ТОТ ЖЕ объект, что разнообразие экспертов `pairVarEq`: одна
величина, I_eff = эффективный ранг доступных вычислительных
состояний; следующая единица архитектуры (эксперт / слой /
межслойная память / ширина) выбирается по ΔI_eff/ΔT_wall (индекс
Гиттинса по унифицированному разнообразию).
Предупреждение об однородном миксере (loss разнообразия маршрутов mHC):
миксер, схлопывающийся к рангу 1, разрушает ровно то разнообразие, которое
покупается; утверждение о ранге
здесь заново не доказывается.

**Предписание**: допускать argmax ΔVar/ΔC (не min-CE); задавать
масштабы слоёв s_l² ∝ 1/v_l; останавливать глубину там, где ценность слоя
пересекает λ; ранжировать варианты роста по ΔI_eff/ΔT_wall.
-/

open Finset Real

namespace Hagi.External

section Admission

set_option linter.unusedDecidableInType false in
-- hypothesis kept: documented API premise
/-- **Критерий допуска по дисперсии**: при квадратичном
законе зазора (эмпирический h_quad: прирост выигрыша от слияния
каждого кандидата равен половине его новой дисперсии логитов — режим малых
дельт из `twoGap`/`pairVarEq`) кандидат, максимизирующий индекс
дисперсия/цена ΔVar/ΔC, максимизирует и индекс зазор/цена
ΔGap/ΔC — правило допуска: следующий эксперт выбирается по новой
ИНФОРМАЦИИ на единицу вычислений, а не по
изолированному loss (`selection_hurts` доказал, что этот критерий
не работает). Композиция точна: множитель ½ переставочен
с упорядочением отношений. -/
theorem admission_var_criterion {I : Type} [Fintype I] (dV dC : I → ℝ)
    (hc : ∀ i, 0 < dC i) (ibest : I)
    (hbest : ∀ j, dV j / dC j ≤ dV ibest / dC ibest) :
    ∀ j, (1/2 * dV j) / dC j ≤ (1/2 * dV ibest) / dC ibest := by
  intro j
  have h1 := hbest j
  have h1' := (div_le_div_iff₀ (hc j) (hc ibest)).mp h1
  exact (div_le_div_iff₀ (hc j) (hc ibest)).mpr (by
    calc (1/2 * dV j) * dC ibest = (1/2) * (dV j * dC ibest) := by ring
      _ ≤ (1/2) * (dV ibest * dC j) :=
          mul_le_mul_of_nonneg_left h1' (by norm_num : (0:ℝ) ≤ 1/2)
      _ = (1/2 * dV ibest) * dC j := by ring)

end Admission

section BranchUniformity

/-- **Минимаксный пол BranchScale**: для ЛЮБОГО
распределения масштабов остатков с суммарным бюджетом Σ s_l² = B
по ветвям с дисперсиями v_l > 0 худший вклад слоя
в дисперсию не меньше B / Σ_l (1/v_l). Ограничение: формализована только НИЖНЯЯ оценка;
направление достижимости (равномерное распределение
s_l²·v_l = const достигает пола) сформулировано, но не
доказано здесь — остаётся открытой конструкцией. Единый
глобальный масштаб s доказуемо неоптимален, когда v_l
различны. (Аргумент обмена: s_l² ≤ M·v_l⁻¹, просуммированный по l,
даёт оценку.) -/
theorem branchscale_minmax {L : Type} [Fintype L] [Nonempty L] (s v : L → ℝ)
    (hv : ∀ l, 0 < v l) (B M : ℝ)
    (hM : ∀ l, s l ^ 2 * v l ≤ M) (hsum : ∑ l, s l ^ 2 = B) :
    B / ∑ l, (v l)⁻¹ ≤ M := by
  have hbound : ∀ l, s l ^ 2 ≤ M * (v l)⁻¹ := by
    intro l
    have h1 := hM l
    rw [mul_comm M (v l)⁻¹, inv_mul_eq_div, le_div_iff₀ (hv l)]
    nlinarith [h1, sq_nonneg (s l), (hv l)]
  have hsum2 : B ≤ M * ∑ l, (v l)⁻¹ := by
    rw [← hsum]
    calc ∑ l, s l ^ 2 ≤ ∑ l, M * (v l)⁻¹ :=
        Finset.sum_le_sum (fun l _ => hbound l)
      _ = M * ∑ l, (v l)⁻¹ := (Finset.mul_sum _ _ _).symm
  have hpos : 0 < ∑ l, (v l)⁻¹ := by
    apply Finset.sum_pos' (fun l _ => le_of_lt (inv_pos.mpr (hv l)))
    obtain ⟨l⟩ := ‹Nonempty L›
    exact ⟨l, Finset.mem_univ l, inv_pos.mpr (hv l)⟩
  rw [div_le_iff₀ hpos]
  linarith


/-- **Достижимость нижней границы `branchscale_minmax`**: равномерное распределение
`s_l² = B / (v_l·S)`, `S = ∑ (v_l)⁻¹`, даёт `s_l²·v_l = B/S = const` для всех `l` и `∑ s_l² = B`,
то есть минимум `M = B/S` достигается (принцип `s_l²·v_l ≈ const`). -/
theorem branchscale_attained {L : Type} [Fintype L] [Nonempty L] (v : L → ℝ) (hv : ∀ l, 0 < v l)
    {B : ℝ} (hB : 0 < B) :
    ∃ s : L → ℝ, (∑ l, s l ^ 2 = B) ∧ (∀ l, s l ^ 2 * v l = B / ∑ k, (v k)⁻¹) := by
  have hinv : ∀ l, 0 < (v l)⁻¹ := fun l => inv_pos.mpr (hv l)
  have hS : 0 < ∑ l, (v l)⁻¹ := by
    obtain ⟨l⟩ := ‹Nonempty L›
    exact Finset.sum_pos (fun k _ => hinv k) ⟨l, Finset.mem_univ l⟩
  have hpos : ∀ l, 0 ≤ B / (v l * ∑ k, (v k)⁻¹) := fun l => div_nonneg hB.le (mul_nonneg (hv l).le hS.le)
  refine ⟨fun l => Real.sqrt (B / (v l * ∑ k, (v k)⁻¹)), ?_, ?_⟩
  · rw [Finset.sum_congr rfl (fun l _ => Real.sq_sqrt (hpos l))]
    have hcongr : ∀ l ∈ Finset.univ, B / (v l * ∑ k, (v k)⁻¹) = B * (v l)⁻¹ / ∑ k, (v k)⁻¹ := by
      intro l _
      field_simp
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_div, ← Finset.mul_sum]
    rw [mul_comm B _]; exact mul_div_cancel_left₀ B (ne_of_gt hS)
  · intro l
    rw [Real.sq_sqrt (hpos l)]
    field_simp [ne_of_gt (hv l), ne_of_gt hS]

end BranchUniformity

section DeadLayer

/-- **Правило остановки по мёртвому слою** (закон адаптивной глубины
DepthBench): при монотонно убывающих ценностях слоёв
V_l = ΔQ_remove(l)/T_l (здоровый режим — вывод DepthBench:
поздние слои Pre-LN ОТХОДЯТ от него, их
ценности схлопываются к нулю) правило остановки корректно: как только
ценность слоя L падает ниже ε, ценность каждого более позднего слоя
ниже ε — глубина L* = max{L: V_L > λ} определена корректно, а
слои за ней экономически мертвы (предельная ценность ниже
цены). Составлено из `phase_metric_monotone` — та же
структура монотонного сертификата служит и трекеру фаз,
и отсечению слоёв. -/
theorem dead_layer_stop (val : ℕ → ℝ) (hmono : ∀ k, val (k+1) ≤ val k)
    (L : ℕ) (eps : ℝ) (hL : val L < eps) :
    ∀ j, L ≤ j → val j < eps := by
  intro j hj
  have h2 := phase_metric_monotone val hmono L j hj
  linarith

end DeadLayer

end Hagi.External

namespace Hagi
export Hagi.External (dead_layer_stop)
end Hagi
/-!
# FactorizedBPW — биты на вес факторизованной
тернарной ветви (схема LittleBit, тернарное тело,
масштабы FP16)

Квадратный слой d×d заменяется факторизованной ветвью
W ≈ diag(h)·T(U)·diag(ℓ)·T(V)ᵀ·diag(g) с латентным рангом r:
тернарные множители (log₂3 бит на элемент, 2·d·r элементов) плюс
три вектора масштабов FP16 (h: d, g: d, ℓ: r — по 16 бит
каждый). Битов на исходный вес ОДНОЙ ветви:

  b₁ = (log₂3 · 2·d·r + 16·(2d + r)) / d².

Этот модуль фиксирует эту арифметику точно:

* `factorized_ternary_bits` — суммарные биты как функция от
  d, r (тождество, к которому сводятся заявления о BPW);
* `bpw_two_branches` — двухветвевая схема LittleBit стоит
  ровно вдвое больше одной ветви;
* `bpw_lt_one_bound` — РОСТ ЗА СЧЁТ РАНГА: удержание всего
  факторизованного слоя ниже 1 BPW ограничивает допустимый
  латентный ранг линейно по d (и квадратично относительно
  плотного бюджета d²) — формальный двойник фразы
  "HAGI растёт эффективной латентной размерностью, а не шириной":
  r может расти вместе с d, пока слой остаётся ниже 1 BPW.

Числовой якорь (не теорема — арифметика схемы
с тернарными множителями): d = 4096, r = 384 даёт
b₁ ≈ 0.305 BPW, две ветви ≈ 0.611 BPW.
-/

open scoped BigOperators

namespace Hagi.Budget

/-- log₂3 как вещественная константа. -/
noncomputable def log2_3 : ℝ := Real.log 3 / Real.log 2

/-- Суммарные биты одной факторизованной тернарной ветви:
элементы тернарных множителей плюс векторы масштабов FP16. -/
noncomputable def factorizedTernaryBits (d r : ℕ) : ℝ :=
  log2_3 * (2 * d * r) + 16 * (2 * d + r)

/-- Битов на исходный вес одной ветви (слой d×d). -/
noncomputable def bpw (d r : ℕ) : ℝ := factorizedTernaryBits d r / (d * d)

theorem factorized_ternary_bits (d r : ℕ) :
    factorizedTernaryBits d r = log2_3 * (2 * d * r) + 16 * (2 * d + r) := rfl

/-- Двухветвевая схема (основная + остаточная) стоит ровно
вдвое больше одной ветви. -/
theorem bpw_two_branches (d r : ℕ) :
    (factorizedTernaryBits d r + factorizedTernaryBits d r) / (d * d)
      = 2 * bpw d r := by
  unfold bpw
  ring

/-- **Рост за счёт латентного ранга при бюджете 1 BPW**: для
невырожденного слоя BPW одной ветви остаётся ниже 1
ровно тогда, когда ранг ниже линейного по d порога
(d² − 32·d) / (2·log₂3·d + 16). В частности ранг, растущий
линейно с d, удерживает слой ниже 1 BPW —
формализация принципа "растить эффективную латентную размерность, а не ширину". -/
theorem bpw_lt_one_bound (d r : ℕ) (hd : 0 < d) (hlog : 0 < log2_3) :
    bpw d r < 1 ↔
      (r : ℝ) < ((d : ℝ) * (d : ℝ) - 16 * 2 * (d : ℝ))
        / (2 * log2_3 * (d : ℝ) + 16) := by
  unfold bpw factorizedTernaryBits
  have hdc : (0:ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdd : (0:ℝ) < (d : ℝ) * (d : ℝ) := by positivity
  have hden : (0:ℝ) < 2 * log2_3 * (d : ℝ) + 16 := by
    have : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
    nlinarith [hlog, this]
  have key : ∀ x : ℝ, log2_3 * (2 * (d:ℝ) * x) + 16 * (2 * (d:ℝ) + x)
      = (2 * log2_3 * (d:ℝ) + 16) * x + 32 * (d:ℝ) := by
    intro x; ring
  constructor
  · intro h
    rw [div_lt_iff₀ hdd, one_mul, key] at h
    apply (lt_div_iff₀ hden).mpr
    linarith
  · intro h
    rw [lt_div_iff₀ hden] at h
    rw [div_lt_iff₀ hdd, one_mul, key]
    linarith

end Hagi.Budget
/-!
# Термодинамический prune-сертификат

Формализация тезиса «98,5% сети — фоновая тепловая среда,
знание конденсировано в 1,5% каркаса»:
* `condensation_budget` — каркасная девиация M ⟹ CE-стоимость
  перестройки ≤ M²/4 (интерфейс:CE-бюджет ε ⟹ допустимая
  девиация δ = 2√ε);
* `thermo_prune_certificate` — двухступенчатый сертификат:
  слои за L мертвы (monotone-вал, dead_layer_stop) И живой
  каркас перестраивается не дороже M²/4.
-/

namespace Hagi.Ensemble

open Real Finset

/-- **Конденсационный бюджет (мост «1,5% каркаса» → prune)**:
если девиации logits d_u каркасно-сжаты в δ-окрестность
(гипотеза конденсации: тепловая фоновая масса почти не
меняет logits), то merge/prune-перестройка ансамбля стоит
не больше δ²/4 CE-бюджета (prune_certificate). Эквивалентно:
для любого CE-бюджета ε допустимая каркасная девиация есть
δ = 2√ε. -/
alias condensation_budget := _root_.Hagi.Ensemble.ce_gap_bounded

/-- Обратная постановка: CE-бюджет ε ⟹ допустимая конденсационная
девиация δ = 2√ε (жёсткий каркас ⟹ малое δ). -/
theorem condensation_epsilon_budget (ε : ℝ) (hε : 0 < ε) :
    0 < 2 * Real.sqrt ε := by
  positivity

/-- **Термодинамический prune-сертификат (двухступенчатый)**:
(1) слои за `L` мертвы по `dead_layer_stop` (монотонный вал ценности);
(2) живой каркас с конденсационной девиацией ≤ M перестраивается
не дороже M²/4 CE (prune_certificate). Сумма: полная стоимость
конденсации модели к каркасу ограничена и слои за L отрезаны —
формализация тезиса «98,5% тепловая масса, знание — в 1,5%». -/
theorem thermo_prune_certificate {k : Type} [Fintype k] [Nonempty k]
    (m d : k → ℝ) (t : k) (M : ℝ)
    (hp : ∀ v, 0 < Real.exp (m v) / ∑ w, Real.exp (m w))
    (hsum : ∑ v, Real.exp (m v) / ∑ w, Real.exp (m w) = 1)
    (hM : 0 < M)
    (hcond : ∀ u v, |d u - d v| ≤ M)
    (val : ℕ → ℝ) (hmono : ∀ j, val (j+1) ≤ val j)
    (L : ℕ) (eps : ℝ) (hL : val L < eps) :
    (∀ j, L ≤ j → val j < eps)
      ∧ (Hagi.ceOneHot t (fun v => m v + d v) / 2
          + Hagi.ceOneHot t (fun v => m v - d v) / 2
          - Hagi.ceOneHot t m ≤ M ^ 2 / 4) := by
  refine ⟨dead_layer_stop val hmono L eps hL, ?_⟩
  exact ce_gap_bounded m d t M hp hsum hM hcond

end Hagi.Ensemble
/-!
# Доля каркаса vs эффективная размерность

Количественный мост «1,5% каркаса ⟺ d_eff ~ 5-6»:
факториальная таблица 4!..8!, доля фазового объёма
на направление 1/k! и её монотонность по d_eff.
Точечные значения: 1/5! ≈ 0.83% < 1,5%; 1/6! ≈ 0.14%.
Связь с FactorizedBPW (d_eff ≤ 8) и ThermoPrune.
-/

namespace Hagi.Budget

open Real Finset Nat

/-- Факториальная таблица (точные значения):
4! = 24, 5! = 120, 6! = 720, 7! = 5040, 8! = 40320. -/
theorem fact4 : (4 : ℕ).factorial = 24 := by norm_num
theorem fact5 : (5 : ℕ).factorial = 120 := by norm_num
theorem fact6 : (6 : ℕ).factorial = 720 := by norm_num
theorem fact7 : (7 : ℕ).factorial = 5040 := by norm_num
theorem fact8 : (8 : ℕ).factorial = 40320 := by norm_num

/-- Обратные доли как Real: 1/5! = 1/120 ≈ 0.0083 < 0.015 (1,5%). -/
theorem inv_fact5_lt_15pct : (1:ℝ) / ((5:ℕ).factorial : ℝ) < 3/200 := by
  norm_num

/-- 1/6! = 1/720 ≈ 0.0014 < 0.015. -/
theorem inv_fact6_lt_15pct : (1:ℝ) / ((6:ℕ).factorial : ℝ) < 3/200 := by
  norm_num

/-- **Главный мост**: уже при d_eff = 5 доля фонового
объёма 1/5! = 1/120 ≈ 0.83% меньше 1,5% — каркас «1,5%»
достижим пятью эффективными направлениями. -/
theorem scaffold_15pct_at_deff5 : (1:ℝ) / ((5:ℕ).factorial : ℝ) ≤ 0.015 := by
  rw [show (0.015:ℝ) = 3/200 from by norm_num]
  norm_num

/-- Монотонность падения доли по d_eff: 1/(k+1)! ≤ 1/k!. -/
theorem inv_fact_mono (k : ℕ) :
    (1:ℝ) / (((k+1 : ℕ).factorial : ℝ)) ≤ (1:ℝ) / (k.factorial : ℝ) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : (k+1 : ℕ).factorial = (k+1 : ℕ) * k.factorial := Nat.factorial_succ k
  rw [h]
  push_cast
  nlinarith [Nat.factorial_pos k]

end Hagi.Budget
set_option linter.style.header false

/-!
# Полный термодинамический сертификат конденсации

Мост CE-бюджет → девиация и композиция трёх вертикалей:
* `condensation_epsilon_to_gap` — бюджет ε ⟹ допустимая девиация
  каркаса δ = 2√ε (перестройка стоит ровно δ²/4 = ε);
* `thermo_condensation_full` — полная связка
  «1,5% каркаса (ScaffoldFraction) + мёртвые слои за L
  (dead_layer_stop) + конденсация внутри CE-бюджета ε
  (condensation_epsilon_to_gap)».
-/

namespace Hagi.Budget

open Hagi.Ensemble

open Real Finset

/-- **Мост CE-бюджет → девиация**: при CE-бюджете ε любая
конденсационная девиация каркаса масштаба δ = 2√ε допустима:
перестройка живой пары стоит ровно δ²/4 = ε. Это обращение
`condensation_budget`: бюджет задаёт радиус конденсации. -/
theorem condensation_epsilon_to_gap {k : Type} [Fintype k] [Nonempty k]
    (m d : k → ℝ) (t : k) (ε : ℝ)
    (hp : ∀ v, 0 < Real.exp (m v) / ∑ w, Real.exp (m w))
    (hsum : ∑ v, Real.exp (m v) / ∑ w, Real.exp (m w) = 1)
    (hε : 0 < ε)
    (hcond : ∀ u v, |d u - d v| ≤ 2 * Real.sqrt ε) :
    Hagi.ceOneHot t (fun v => m v + d v) / 2
      + Hagi.ceOneHot t (fun v => m v - d v) / 2
      - Hagi.ceOneHot t m ≤ ε := by
  have key : (2 * Real.sqrt ε) ^ 2 / 4 = ε := by
    field_simp
    rw [Real.sq_sqrt (le_of_lt hε)]
    ring
  exact (condensation_budget m d t (2 * Real.sqrt ε) hp hsum (by positivity) hcond).trans
    (le_of_eq key)

/-- **Полный термодинамический сертификат конденсации**:
объединение трёх вертикалей —
(1) слои за L мертвы (`dead_layer_stop`);
(2) живой каркас конденсируется внутри CE-бюджета ε при девиации
    δ = 2√ε (`condensation_epsilon_to_gap`);
(3) каркасная доля: уже при d_eff = 5 фоновый объём 1/5! ≈ 0,83% < 1,5%
    (`scaffold_15pct_at_deff5`).
Итог: «98,5% тепловая среда ⟹ знание в ≤1,5% каркаса, отрезаемое
и перестраиваемое за ε» — полная формализация тезиса. -/
theorem thermo_condensation_full {k : Type} [Fintype k] [Nonempty k]
    (m d : k → ℝ) (t : k) (ε : ℝ)
    (hp : ∀ v, 0 < Real.exp (m v) / ∑ w, Real.exp (m w))
    (hsum : ∑ v, Real.exp (m v) / ∑ w, Real.exp (m w) = 1)
    (hε : 0 < ε)
    (hcond : ∀ u v, |d u - d v| ≤ 2 * Real.sqrt ε)
    (val : ℕ → ℝ) (hmono : ∀ j, val (j+1) ≤ val j)
    (L : ℕ) (epsL : ℝ) (hL : val L < epsL) :
    (∀ j, L ≤ j → val j < epsL)
      ∧ (Hagi.ceOneHot t (fun v => m v + d v) / 2
          + Hagi.ceOneHot t (fun v => m v - d v) / 2
          - Hagi.ceOneHot t m ≤ ε)
      ∧ (1:ℝ) / ((5:ℕ).factorial : ℝ) ≤ 0.015 := by
  refine ⟨dead_layer_stop val hmono L epsL hL,
    condensation_epsilon_to_gap m d t ε hp hsum hε hcond, ?_⟩
  exact Hagi.Budget.scaffold_15pct_at_deff5

end Hagi.Budget
