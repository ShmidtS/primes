# Единая теория HAGI — карта доказанного и связей

> Назначение: карта сертификатов HAGI — что доказано и как компоненты связаны.
> Источник истины: доказательства Lean в primes (якоря вида File.lean:N заморожены Freeze) и код HAGI_v2; статус «в коде / не вызывается» сверяется с репозиторием кода.

Формулировка цели (Hagi/Unified/IdealModel.lean): «идеальная модель под
бюджетом» — это точка Парето **внутри класса гарантий**, а не абсолют. Класс
фиксируется тремя вещами: пределом риска на шаг, полом качества, который
сохраняет каждый шаг, и ошибкой экспорта δ(bytes). Каждый сертификат ниже —
лемма об одном компоненте; `IdealModel` — единственное место, где сказано, что
означает их конъюнкция.

## Единственная диаграмма

```
data → windows ──► paired EB gate ──► certified step ──► composed loop ──► export ──► bytes
       ValWindows    PairedGain        CertifiedLoop      CertifiedStepCompose  ResidualVQ  IdealModel
       (step ≥ k)    radius, α/n      StepCert           composed_never_increases  fisher_optimal_scale  Pareto in class
       no overlap    worst gate ≤ m·α risk ≤ n·riskLim   gate ⇒ obj ↓            bit_swap 4×, stages     bytes = last axis

step size (55→58):  logits d = f'u  ── Bennett η* ── root g(η)=0 ── θ ← θ + η·u
                    JVPStep (1 fwd)    M₊ ≤ R        eta_star_stat.   hasDerivAt_ce_along (A = −dirAction)
growth (57):  rhoFree ≤ τ ──► grow_width (Net2Widen) / CortexFiber ──► rho = 1 in fresh coords
              signal_share_le    exact (eps)                 frozen_trunk        rhoFree_eq_one_of_orth
mix (54):     W* = argmin mixsum (golden) ──► w = W·p/m ──► neuron learns only the residual ──► 2-condition admit
              mixsum_min_unique                    mixloss_grad_eq_weighted    mix_gate_blind               admit_two_conditions (shifted)
```

## Компоненты и их точные сертификаты

Слои (модуль → сертификаты → код HAGI_v2):

| Слой | Модуль | Сертификаты | Код HAGI_v2 |
| --- | --- | --- | --- |
| Измерение | [PairedGain](Hagi/Probability/PairedGain.lean) | `radius` (EB), `admit_false_le`, `admit_false_le_shifted` (μ ≤ g₀), `radius_anti`, `budget_split_radius_bounds`, `clamped_budget_radius_le`, `worst_gate_certified_false_rollback` (≤ m·α), `worst_gate_certified_false_rollback_shifted` (μ_r ≤ tol, ≤ m·α), `admit_two_conditions_false_le` (shifted, ≤ α₁+α₂) | `paired_margin_eb`, `WORST_GATE_MARGIN` (4f5dc81, default on, Bonferroni 16) |
| Окна | [ValWindows](Hagi/Data/ValWindows.lean), [ValCoverage](Hagi/Data/ValCoverage.lean), [ValCost](Hagi/Probability/ValCost.lean) | `adjacent_disjoint_iff`, `windows_exist`, `inv_sqrt_convex` | `step = max(k, n//w)` (fd040a7) |
| Шаг | [CertifiedLoop](Hagi/Unified/CertifiedLoop.lean) | `StepCert`, `certified_loop`, `certified_loop_risk` (Σ risk ≤ n·riskLim) | HybridMuonAdamW, GPM (3c19a8c default on) |
| Композиция | [CertifiedStepCompose](Hagi/Unified/CertifiedStepCompose.lean) | `composed_never_increases`, `composed_gate_false_le` | rollback loop |
| Защита | [GPMProjection](Hagi/Step/GPMProjection.lean), [GPMFreeRatio](Hagi/Step/GPMFreeRatio.lean) | `pythagoras_k`, `decay_keeps_protected`, `truncation_loses_old`, `rhoFree_le_iff_lost` (ρ ≤ τ ⇔ проекция отбрасывает ≥ (1−τ)‖g‖²) | базы GPM сохраняются (test_gpm_persist); триггер насыщения не подключён (57) |
| Рост | [GaugeBalance](Hagi/Step/GaugeBalance.lean) | `dead_loss_const`, `pairGrad_u_at_eps`, `rank1_gauge`, `stock_balance_attained`, `rank1_ntk_gauge_invariant` | `grow_depth` (нулевой блок), `grow_width` |
| Оптимизатор | [LazyAdam](Hagi/Step/LazyAdam.lean), [AdamSNR](Hagi/Step/AdamSNR.lean), [EF21Scale](Hagi/Optimization/EF21Scale.lean), [RareDecay](Hagi/Step/RareDecay.lean), [PathNorm](Hagi/Step/PathNorm.lean) | `lazy_moment_drift`, `return_step_underestimates`, `coupled_decay_fixed_point`, `penalty_eq_path_norm` | затухание под гейтом `act` (ветка Muon) |
| Экспорт | ResidualVQ, [GaugeBalance](Hagi/Step/GaugeBalance.lean) | `fisher_optimal_scale`, `bit_swap_improves_iff`, `stage2_swap_stationary`, `residualTwoStage_error_le` | `quant_per_row(stages)`, `gauge_balance` (не вызывается) |
| Маршрутизация | [MirrorHedge](Hagi/Optimization/MirrorHedge.lean), [MixtureCoding](Hagi/Information/MixtureCoding.lean), [LzpExpert](Hagi/Information/LzpExpert.lean), [SoftRouterMix](Hagi/Learning/SoftRouterMix.lean) | `hedge_eta_sqrt` (√(2T ln K)), `mixCE_le_best_regret`, `lzp_false_ce` | архиватор MirrorHedge |
| Состояние / TBPTT | [GDNBridge](Hagi/Model/GDNBridge.lean) | `carry_influence_abs_le` (хвост g^T) | `state_carry` |
| Обход | [BypassMinK](Hagi/Theory/BypassMinK.lean), [ResidualMasking](Hagi/Theory/ResidualMasking.lean) | `min3/min6_coincidence`, `masked_importance_unbiased`, `bernoulli_prop_le_one` | `ExactBypass` |
| Размер шага | [BennettOneSided](Hagi/Theory/BennettOneSided.lean), [JVPStep](Hagi/Theory/JVPStep.lean) | `mgf_bennett_one_sided`, `ce_eta_le_bennett` (mgf→CE), `exists_root`, `bennett_honest_step` (HonestTransition), `direction_deriv`, `direction_tendsto`, `direction_fd_error` | правило размаха в `ce_adaptive_curv_le_range_tight` (55, 58 не подключены) |
| Смесь | [MixWeights](Hagi/Information/MixWeights.lean) | `mixsum_min_unique`, `mix_weight_residual`, `mix_gate_blind`, `golden_40_error` | `HAGI_MIX_W`/`HAGI_MIX_VAL` в коде (91c2eff, 1614fa1) |
| Ремонт | [RepairShare](Hagi/Unified/RepairShare.lean) | `sqrt_share_not_minimax`, `water_filling_exists` | не подключено (18) |
| Сжатая память | [HadamardRotateInvariant](Hagi/Contracts/HadamardRotateInvariant.lean) | `rotate_mul_transpose`, `frob_sq_inv` | не подключено (56) |
| Цель | [IdealModel](Hagi/Unified/IdealModel.lean) | `Pareto`, `ideal_is_bytes_minimization` | — |

## Что из этого следует (и чего нет)

1. **Внутри класса единственная улучшаемая ось — байты.** Риск ограничен одним
   и тем же `n·riskLim` для каждой программы класса; obj никогда не растёт на
   сертифицированном шаге; экспорт добавляет δ. Две программы с равными obj и
   риском различаются только байтами → PROPOSAL 29 (та же ошибка за меньше
   байт) — *единственный* оставшийся рычаг. Измерено: −1.0 из 2.3 nat за +13 %
   байт (только emb, колено на 128 строках).
2. **Каждый гейт — утверждение об измерении, а не эвристика.** Гейт худшего
   домена в отгруженном виде (4f5dc81) — это дословно
   `worst_gate_certified_false_rollback`; заменённый им точечный порог
   срабатывает на шуме в 5.8 % на домен (w = 16). **Измерено слепым (42b8998):**
   *точечный якорь* (`post ≤ tol`) проходит каждый домен, дрейф которого лежит
   где угодно в `[0, tol − pre]` — допуск зависит от начальной точки, а не от
   дрейфа; все 397 доменов сидели на 0.25. Только *парное* правило
   (`D̄ − radius > tol` на разностях одних и тех же окон,
   `worst_gate_certified_false_rollback_shifted`) измеряет дрейф; в коде оно за
   флагом `HAGI_PAIRED_ANCHOR` (по умолчанию выключен) — оно должно быть
   умолчанием.
3. **Законы бюджета измерены, а не предположены.** radius(W/m): шум ×√n,
   смещение ×n — подтверждено код-агентом (0.16 → 0.044 nat, предсказано 0.042).
4. **Некоторые «улучшения» доказуемо ничего не меняют в этом масштабе.**
   Калибровка масштабов (25b) и асимметричная инициализация роста (27) — точные
   тождества без эффекта по CE при адаптивных построчных масштабах / горизонтах
   в 150 шагов. Держать их как страховку честно; заявлять выигрыш — нет.
5. **Ось байт обучаема.** `CodedSizeQAT.prefixCode_ge_entropy`:
   байты ≥ H(гистограмма уровней) (Крафт + Йенсен), поэтому слагаемое loss за
   кодовый размер двигает единственную улучшаемую ось *во время обучения* — но
   только с энтропийным кодером: при фиксированных битах/вес экспорт ничего из
   этого не собирает (`fixed_length_gap`; измерено на книге: +0.32 nat за −31 %
   H, байты без изменений — PROPOSAL 37 откат). Теорема и откат согласны.
   Счета Фишера (29c/d, `FisherRowScore`) выбирают, *где* тратить байты;
   QAT по кодовому размеру сжимает, *сколько* их нужно; `BitsBackPerm`
   возвращает log₂(n!) из них бесплатно на каждом блоке роста.

6. **Каждый порог — одно правило.** `DecisionRule.certified_decision`: действовать
   iff `ĝ − radius(n, α) > λ·ΔB`; вероятность сертифицировать действие, чей
   истинный выигрыш ниже его байтовой цены, ≤ α (гип. `μ ≤ λ·ΔB`, *сдвинутая*
   форма — не только `μ = 0`). Гейты (ΔB = 0), откат по худшему домену (α/16),
   строки второй ступени (ΔB = байты строки), MDL (λ = 8 ln 2 / N), COMMIT по
   `J₃` (ΔB = 0 на парных `J₃(old) − J₃(new)`, 59) — экземпляры. Приёмка домена с
   контролем смесью — два экземпляра через И: `admit_two_conditions_false_le`
   (сдвинутая, ложная приёмка ≤ α₁ + α₂) — одно условие слепо (`mix_gate_blind`,
   измерено 2.49 против 2.19 код-агентом).
   Следствие для кода (DERIVED-CONFIG §3): `ADAPTER_MIN_GAIN = 0.005` и
   `FIBER_MIN_GAIN = 0.01` лежат *ниже* радиуса при 4096 окнах (0.073), а
   `ANCHOR_MIN_WINDOWS = 32` даёт радиус 1.5–3.0 nat против допуска
   0.25 — они проходят эмпирически, а не с гарантией на конечной выборке;
   сертифицированные числа окон: n*(0.005) = 764 311, n*(0.01) = 193 272,
   n*(0.25) = 463–978.

7. **Размер шага — формула на оси логитов, и ось достигается одним прямым
   проходом.** Мост закрыт для линейных логитов
   (`BatchCEDescent.hasDerivAt_ce_along`): CE вдоль `θ + η·u` имеет производную
   `dirAction X θ t u` в 0, поэтому сигнал Bennett `A = −dirAction` *и есть*
   первая производная loss по параметру вдоль `u`; JVP точен (`direction_fd_error`
   даёт 0, `L = 0`), и гарантия по логитам переносится дословно. Для нелинейного
   ствола `L > 0`, и перенос даёт `O(ε²)`. `BennettOneSided`: односторонний
   избыток `M₊ = max d − ⟨p,d⟩` заменяет размах `R` (выигрыш над правилом
   размаха: медиана 2.6–4.6×, p90 5–12×; против симметричного Bennett ≈ 1×, так
   что это не доминирование). `JVPStep`: направление `d = f'u` на логитах —
   предел `(f(θ+εu) − fθ)/ε`, поэтому `θ ← θ + clip(γ·η*)·u` переносит гарантию
   по логитам с точностью `o(ε)`; `A ≤ 0 ⇒ η = 0` — бесплатное правило
   остановки.
8. **Рост запускается измеренным насыщением, а не подсчётом ранга.**
   `GPMFreeRatio.rhoFree_le_iff_lost`: когда свободная доля градиента
   ≤ τ, проекция GPM отбрасывает ≥ 1−τ от ‖g‖² — обучение в защищённом базисе
   бессмысленно, поэтому расти (`Net2Widen.rms_widen`, нужно исправление eps —
   BUG 49) или открыть волокно (`CortexFiber.fiberPythagoras`).

## Сертификаты роста и времени выполнения Ψ₄ (TO-CODE 14l–15k)

Синтез цепочки роста, доказанной в `Psi4Composition`, `GDN2Spectral`, `GPMFreeRatio`,
`AlignedMerge`, `ProcrustesTransfer`, `Planar2D` (коммиты 829e384a…b56d6f09).

**Расширение (Net2Widen).** Дополнение нулями коммутирует с оператором
забывания GDN2 (`gdn2_forget_pad_invariant`), поэтому расширение точно сохраняет
функцию (выигрыш = 0). Но новые параметры стоят бит: одиночное расширение поднимает
Ψ₄ ровно на λ_B·δB (`widen_zero_gain_psi_le`) и допустимо только как первая половина
композита `widen → opt` с `dE ≥ 2λ_B·δB` (`widen_opt_nonincreasing`, бюджетный гейт 13n).
Откат точный (`widen_shrink_roundtrip`).
Анализ окупаемости — исправленный (15o): шаг GPM даёт `ΔE ≥ (ρ‖g‖²/2)·η` (линейно по ρ, через
`⟨g,Pg⟩ = ‖Pg‖²`), поэтому окупаемость за k шагов требует `ρ ≥ 4λ_B·δB/(k·η·gmin²)`; более ранний
квадратичный порог (`widen_payback_iff`) смешивал верхнюю оценку нормы с нижней оценкой спуска.
При k = 50, η = 1e-3, gmin = 0.5: δB ≈ 0.02 всё ещё никогда не окупается (ρ_min > 1), но малые
блоки (δB ≤ 1e-4) окупаются при ρ_free ≥ 0.03.

**Цикл слияния (доминирующая стратегия).** Клон (δB бит, 14l) → k отдельных OptEvents → слияние.
Ошибка слияния ≤ max(E_a, E_b) (`merge_error_le_max`, Йенсен с G = ¼‖a−b‖²); допустимо, когда
`|E_a − E_b| ≤ 2λ_B·dB_m` (`merge_admissible`), с зазором ≤ gap₀ + Σw·d по доменам
(`merge_gap_budget`) и дедлайном `k ≤ (2λ_B·dB_m − gap₀)/w` (`merge_k_upper`). Успех:
`ψ₄(final) ≤ ψ₄(0)`, когда `dB_m ≥ δB` (`merge_cycle_nonincreasing`); неудача: откат через
Net2Shrink сохраняет обучающий выигрыш, `ψ₄(s3) ≤ ψ₄(s0)` (`merge_fail_rollback`). Поэтому цикл
**безрисков по Ψ₄** — бюджетный гейт не нужен, нужен только гейт FLOPs `(T_a+T_b)·Δ_s ≤ T_s·(Δ_a+Δ_b)`
(`merge_cycle_flops_iff`). Выравнивание: FFN нужен венгерский алгоритм (`merge_perm_aligned_exact`,
`orthogonal_idempotent_is_perm`); планарные/линейные слои сливаются простым усреднением
(`planar_pred_affine`).

**Телескоп Ψ₄ во время выполнения.** Все четыре типа событий (opt, quant, grow, widenOpt) несут снижение
(`mixed_event_drop`); телескоп верен без по-шагового знака (`psi4_telescope'`), поэтому
оконное утверждение `Σ drop ≥ 0` по W шагам даёт `ψ₄(iter(t₀+W)) ≤ ψ₄(iter t₀)`
(`window_drop_nonneg`). Внутри окна экскурсия ограничена W·λ_B·δB_max
(`window_excursion`); W = D_allow/(λ_B·δB_max).

**Что из этого следует для кода.** Заменить расширение ствола циклом слияния как основным
механизмом роста (не нужен контроль `WIDEN_MAX` сверх фильтра δB из 14v); логировать снижения
StepProtocol по типам событий и утверждать сумму по окну; слои обхода (cache → planar → model)
композиционируются аддитивно (`bypass_compose_net`, `cache_breakeven`, `cache_ttl`).

**Динамика ветвей (15l, 15m, 15n).** projOut линеен по градиенту, поэтому защита GPM
непрерывна через слияние (`projOut_avg_norm_le`); на одном домене со сжимающим GD
ветви сходятся (`branch_gap_contract`), поэтому цикл клон–слияние на одном домене бессмыслен —
слияние осмысленно только между доменами или при различной инициализации. Иерархическое слияние
n ветвей свёрткой держит ошибку ≤ максимума по ветвям (`mergeList_error_le`), поэтому k клонов
сливаются за один проход с одним гейтом по максимальному зазору.

**Что не доказано.** *Скорость расхождения между доменами* теперь ограничена (16c, `branch_divergence_lyapunov`): ветви, разошедшиеся на
`d₀` при `λ`-липшицевой динамике, остаются в пределах `G·d₀·e^{λt}` по CE, поэтому допуск
допустимости из 14y держится только до `t* = ln(D/(G·d₀))/λ` — у слияния есть дедлайн, после
которого повторное выравнивание Прокруста (14z) обязательно. По-доменная `λ` теперь *измерима* (16f,
`branch_growth_from_secants`, `lambda_hat_horizon`): бегущий максимум секущих
`d(t+1)/d(t)` даёт `ρ`, а `λ̂ = ln ρ` превращает горизонт из 16c в вычислимый дедлайн;
`ρ ≤ 1` означает, что ветви сжимаются и у слияния нет дедлайна вовсе. *Неподвижная точка циклов
клон–слияние* теперь охарактеризована (16d, `merge_cycle_eq_avg_step`): при слиянии простым
усреднением цикл — ровно один шаг градиента по усреднённому градиенту;
неподвижная точка стационарна (`ḡ = 0`), и при сильной выпуклости это оптимум
(`merge_cycle_fixed_point_optimal`) — ложных неподвижных точек нет. Вне сильной
выпуклости цикл может застрять в седле, для чего и нужен бюджет исследования из 15v.
Сходимость *к ограниченному уровню*
слившейся ветви доказана (15z, `merge_branch_ce_bound`): с безрисковым слиянием из 15i
и оконным утверждением из 15j `E_T + Σ drop ≤ E_0 + λ_M‖m_0‖² + λ_B B_0 + λ_F F_0` для каждого
`T` — слияние не может взорвать ветвь; сходимость *к нулю* по-прежнему требует положительного суммарного
снижения.

## Сертификаты сжатия, точности и причинности (TO-CODE 15s–15x)

Три независимых канала ошибки времени выполнения теперь закрыты точно, и один причинный
интерфейс открыт.

- **Расцепление компрессора (15s).** Для фиксированной опоры `S` ошибка EF21 `Σ_{i∈S}(a_i − s)²`
  минимизируется средним `s* = Σa_i/|S|` (`ef21_scale_mean_min`), а при
  `s*` ошибка top-k равна `‖a‖² − (Σ_{i<k}a_i)²/k` (`ef21_topk_error_decomp`). Опора и масштаб —
  поэтому независимые решения; правило времени выполнения `s = ‖u‖_∞/2` их связывает и
  рушится на выбросах. Это то же расцепление, которое 14t→15o нашло для окупаемости
  расширения: бюджетный гейт и размер шага — отдельные величины, и их смешение есть ошибка.
- **Итерация polar, учитывающая точность (15t).** Ньютон–Шульц `σ ↦ σ·p(σ²)` не имеет
  перелёта iff `s·p(s)² ≤ 1` на `s ∈ (0,1]`. Линейный HS `p = (3−s)/2` удовлетворяет этому
  тождественно (`s(3−s)²/4 − 1 = (s−1)²(s−4)/4 ≤ 0`); квадратичный QHC перелетает при `s = 4/5`
  (`3481/3125 > 1`) и безопасен только при `s ≤ 1/4`. Отказ bf16 на поздних шагах polar —
  не артефакт округления, а детерминированный перелёт полинома на верхнем крае.
- **Полнота кластеров (15u).** Двойной счёт даёт `Σ_c |{q : c ∈ scanned q}| = nprobe·|Q|`,
  поэтому *некоторый* кластер достигает `nprobe/C` — в среднем, а не гарантия на элемент.
  Полнота recall@1 для IVF не ограничена снизу без MIPS-согласованности центроидов;
  `nprobe = C` или проверенная проверка согласованности — единственный закрытый путь.
- **Вмешательство против наблюдения (15v).** Для `Y = X₁ ⊕ X₂` `I(X₁;Y) = 0`, но после
  `do(X₁ := a)` `I(X₂;Y) = ln 2`. Бюджет исследования `GainRenewal` должен назначать цену
  `I(·|do) − I(·|obs)`, иначе домены с XOR-смешением навсегда получают ноль исследования.
- **Причинное волокно MDL (15w).** Стоимость структуры `(d + k)·ln d`; волокно с `k` рёбрами
  экономит `(d(d−1)/2 − k)·ln d`; ребро входит iff `ΔCE ≥ λ·ln d`. Это правило BIC,
  записанное как бюджет пруна, и оно композиционирует с 15v: вмешательства — то, что делает
  `ΔCE` ребра вообще наблюдаемым.
- **Макро-шина (15x).** В алгебре обхода (15g) верифицированный макрос — это обход с
  `ρ = 0`, `c_p = 0`: он сохраняет весь `(1−h)·g_p`. Любая проверка во время выполнения (`c_p > 0`)
  или доля промахов (`ρ > 0`) строго хуже. Поэтому нейро-символическая граница точна:
  *доказательство заменяет проверку*.

**Что из этого следует.** Три канала времени выполнения (компрессор, шаг polar, проба кластеров)
теперь каждый — закрытое неравенство с именованной константой; причинный интерфейс говорит,
*когда* исследование стоит своей цены. **Что не доказано.** Сходимость графа после MDL-пруна к
истинной SCM (только стоимость волокна); взаимодействие 15t с 15s внутри одного шага bf16
(каждое доказано на своём канале); выигрыш `do`-исследования за пределами XOR (механизм одного
бита).

## Сертификаты ответа на аудит (TO-CODE 16l–17n)

- **Знак OptEvent (16l).** Допустимое событие оптимизации позволяет буферу DualTrust
  вырасти до `+ΔE/2` (прежний предикат `−ΔE/2` был пуст при `m = 0`);
  `optEvent_realizable`, а `WidenFlopsEvent` платит по обеим осям ресурсов:
  `gain ≥ λ_B·δB + λ_F·dF` (`widen_flops_psi_drop`, `widen_flops_admissible`).
- **Нелинейная скобка Bennett (16m).** `η_hi = min(A/(V+2C), ln(1+AM/V)/M)`,
  `η_lo = A/(V e^{η_hi M} + 2C)`, `0 < η_lo ≤ η_hi`, `G'(η_lo) ≤ 0 ≤ G'(η_hi)`,
  `G(η_lo) ≤ −A η_lo/4` — шаг `η_lo` сертифицирован без бисекции.
- **Таблица 3 на QR-ядре (16n).** `frobSq (p5MatChain steps (QA·C·QBᵀ)) =
  frobSq (p5MatChain steps C)` (`frobSq_chain_isometry`): каждый frob-сертификат
  Table3MatrixCert переносится на `r×r`-ядро; препятствия нулевого собственного значения нет,
  оценка нормы шага сужается в `m/r` раз.
- **Забывание GDN-2 ранга k (16o).** `‖(I − βUᵀU)y‖² = ‖Py‖² + (1−β)²‖Uy‖² ≤ ‖y‖²`
  для любого `k` и `β ∈ [0,2]` (`gdn2_forget_rank_k_sq`, `…_nonexpansive`).
- **Бюджет забывания (16p).** Фиксированный допуск худшего гейта допускает `T·tol`
  забывания; геометрическое расписание `tol₀·ρ^t` допускает `tol₀/(1−ρ)` и стремится к 0
  (`tol_fixed_cumulative_unbounded`, `tol_decaying_sum_bounded`,
  `tol_decaying_eventually_le`).
- **Якорь Липшица для CE (16r).** `|CE(z+h) − CE(z)| ≤ 2‖h‖_∞` с `Lc`, не зависящим
  от словаря и контекста (`lse_lipschitz_inf`, `ce_lipschitz_inf_two`);
  вместе с `ce_grad_l2_sq_le_two` и `ce_hessian_rayleigh_le_one` посылка
  `hloss : LipschitzWith Lc loss` из AttentionTransfer — это `Lc = 2` (√2 в L2).

## Слабые места (верно, но уже, чем нужно коду)

- **`hmean = 0` против `μ ≤ g₀` — закрыто.** У каждого гейта теперь есть *сдвинутая*
  форма EB: `admit_false_le_shifted`, `certified_decision`, `admit_two_conditions_false_le`
  (сдвинутая), `worst_gate_certified_false_rollback_shifted` (μ_r ≤ tol на домен,
  ложный откат ≤ m·α). Несдвинутые леммы остаются частным случаем «истинный
  выигрыш ровно ноль»; `WORST_GATE_MARGIN` код-агента (4f5dc81) реализует
  сдвинутое правило (tol = 0.25), так что сертификат теперь совпадает с гипотезой кода.
- **Перенос JVP: ошибка конечного `ε` теперь квантифицирована** (`direction_fd_error`):
  если `f'` L-липшицево вдоль луча, `‖f(θ+εu) − fθ − ε f'u‖ ≤ L ε²‖u‖²`; при
  `ε = 1e-3` это `1e-6·L·‖u‖²` против округления float32 ~1e-7 относительного —
  направление конечной разности так же точно, как арифметика. Значение `L` для ствола HAGI_v2 теперь
  *вычислимая* оценка (16k, `smoothness_lower_with_noise`): вычесть энергию шума,
  `L̂² = (‖Δg‖² − 2σ̂²)/‖Δθ‖²` с `σ̂` из 16b; наивная секущая завышена на
  `√2σ/‖Δθ‖` (`naive_secant_inflated_by_noise`), что в точности артефакт «планки 2000».
  Измерением остаётся только *само ограничение гессиана* (свойство ствола).
- **η* минимизирует мажоранту И сертифицирует спуск (исправлено, A.1).** `g(η) = −Aη +
  (V/M²)(e^{ηM} − 1 − ηM)`: `g'(η*) = 0` (`eta_star_stationary`) и
  **`g(η*) = A/M − ((AM+V)/M²)·ln(1+AM/V) < 0` для всех A, M, V > 0**
  (`majorant_at_eta_star_neg`; при A = M = V = 1: g(η*) = −0.386, η* = 0.693).
  Более ранний текст читал `((AM+V)/M²)·ln(1+AM/V) − A/M = 0.386` как «g(η*) > 0»; эта
  величина есть `−g(η*)`, то есть **гарантированное снижение**, а не подъём. `η*` — глобальный
  минимизатор (`eta_star_minimizes_majorant`), `0 < η* < η_root` (`eta_star_lt_root`);
  корень даёт `g = 0` — нулевую гарантию. `exists_root` и
  `majorant_neg_between_roots` остаются верными (сертифицировано каждое `0 < η < η_root`),
  но код должен брать **`η*`** (Ньютон/бисекция по `g' = 0` или `(1−δ)·η*` для
  запаса безопасности BennettClip), а не корень.
  **Мост mgf → CE закрыт**: `ce_eta_eq_log_mgf` / `ce_eta_plus_eq_log_mgf`
  (точно: ΔCE = η(μ − d_y) + log Σ q e^{η(d−μ)}), `ce_eta_le_bennett`
  (ΔCE ≤ η(μ − d_y) + (Var_q(d)/M₊²)(e^{ηM₊} − 1 − ηM₊) при η ≥ 0). Вместе с
  `eta_star_minimizes_majorant` это сертифицированный шаг спуска на логитах — вся
  цепочка `mgf → CE → η* → clip` формализована от начала до конца.
  `batch_ce_le_bennett` (среднее по батчу ΔCE ≤ среднему по батчу мажорант при
  общем η). **Закрыто (16g)**: Ньютон не нужен — бисекция по `g'` формализована:
  `gprime_root_in_bracket` (IVT + строгая монотонность дают единственный корень внутри любого
  отрезка с `g'(lo) ≤ 0 ≤ g'(hi)`), `bisection_step_invariant` (один шаг сохраняет корень
  и делит отрезок пополам), `bisection_length_after` (`(hi − lo)/2ⁿ` после `n` шагов).
  Возврат левого края даёт `η̂ ≤ η*` с `g(η̂) ≤ 0`, так что шаг сертифицирован даже
  до полной сходимости.
  `direction_fd_exact_linear`: для линейного слоя конечная разность точна при любом
  ε ≠ 0 (слой логитов hnet `ceLogits X w = X·w` линеен, поэтому JVP в сигнал Bennett
  `A = −dirAction` несёт нулевую ошибку приближения; L = 0).
  `bennett_honest_step` упаковывает это как `HonestTransition` (objectiveDrop = −g(η) > 0,
  actualDescent из `ce_eta_le_bennett`). `StepCert` = `HonestTransition` + `FloorKept`
  + `budgetSpend ≥ 0` — шаг Bennett даёт честную половину; пол качества —
  отдельная гипотеза кода (он проверяется тем же парным гейтом), поэтому цикл
  композиционирует, как только эта проверка прикреплена.
- **Выигрыш Bennett зависит от распределения.** Против симметричного Bennett
  медианный выигрыш ≈ 1×; 6×/44× из отчёта hagi_opt — их выборка.
  Теорема — оценка; какая оценка точнее, определяется данными.
- **Порог τ для `rhoFree` теперь имеет смысл.** `dot_projOut_self` (сигнал
  спроецированного шага — это ‖Pg‖², так как отброшенная часть ортогональна P g) и
  `signal_share_le`: ρ ≤ τ ⇔ снижение CE спроецированного шага в первом порядке —
  не более доли τ от полного шага. То есть τ *и есть* допускаемая потеря сигнала на шаг
  (τ = 0.25 = «четверть градиента — всё, что нам можно использовать»). Радиус Catoni
  по `Var(‖g‖²)` больше не требует измерения (16h, `var_gradnorm_sq_le`): для
  клипированного градиента `Var(‖g‖²) ≤ G²·E‖g‖²`, поэтому `n* = 2G²s·ln(1/α)/tol²` вычислим из радиуса
  клипа и EMA второго момента (`catoni_n_star_gradnorm`).
- **Вращение Адамара: отозвано для живого пути (ccff82d глобально; 61b3b89/497d20e поблочно — A/B с −11.8 % было на нереалистичном режиме; со второй ступенью ResidualVQ вращение ломает согласование координат вес/остаток, +3.55 → +4.15 nat). Теорема — об ОДНОМ линейном слое; вторая ступень живёт в исходных координатах (`two_stage_error_split`: ошибка = ошибка без вращения + рассогласование `X·Q₁ − (XH)·Q₁(WᵀH)ᵀ`). Исправление формализовано: `two_stage_rot_both` — вращение обеих ступеней даёт `(XH)·Ãᵀ = X·(H·Ãᵀ)` и `W − H·Ãᵀ = H·(WᵀH − Ã)ᵀ`, то есть ошибка весов — ошибка во вращённой системе, протолкнутая через ортогональное H (инвариантность Фробениуса — `two_stage_rot_both_frob`: норма ошибки весов равна ошибке во вращённой системе, через `frob_sq_inv` и `Matrix.mul_eq_one_comm_of_card_eq` для `Hᵀ·H = 1`). Глобальное утверждение: Инвариант точен
  (7.6e-16 на 28 матрицах), однако при построчных масштабах квантования вращение
  стоит +6.8 nat вместо +1.0: `frob_sq_inv` сохраняет норму Фробениуса, но
  ничего не говорит о построчном накоплении ошибки при обратном вращении.
  5.36× / +0.03 nat из hagi_opt не воспроизводится на масштабировщике HAGI_v2. Сохранить
  теорему; убрать рекомендацию, пока масштабы не применяются после вращения.
  Почему (теперь формализовано, 16i `perRow_error_after_rotation_le`): при построчных масштабах `|e_ij| ≤ s_i` повернутая
  ошибка удовлетворяет `|(E·H)_ij| ≤ s_i·√n` — каждая строка собирает все `n` координат с равными
  весами, поэтому построчная оценка растёт на `√n`, хотя норма Фробениуса инвариантна.
  Исходная заметка: при построчных масштабах `|e_ij| ≤ s_i` неповернутая ошибка
  выхода j равна `Σ_i X_ij e_ij` (сосредоточена на немногих больших строках X), тогда как
  повернутая — `Σ_i (XH)_ij e_ij`, и H размазывает каждую строку по всем k
  координатам, поэтому `Σ_i |(XH)_ij| ≈ √k · ‖X‖_F/k` для каждого j — каждый выход теперь
  собирает ошибку квантования *всех* строк. Вращение помогает, только когда масштаб
  задаётся на повернутую строку (масштабировщик hagi_opt) — теорема об
  инварианте ничего не говорит об этом, и ровно это измерил ccff82d.
- **Вращение Адамара с выравниванием по Фишеру (новое, `FisherRowScore.fisher_eq_rotate_logits` / `rowFisherScore_eq_rotate`)**: при симметричной обратимой `D` (диагональной `d_j² = (1/B)·Σ_b X_bj²`) и ортогональной `H` `(X·D⁻¹·H)·(Wᵀ·D·H)ᵀ = X·W` точно — логиты не меняются, `D⁻¹` бесплатно поглощается предшествующей RMSNorm. После выравнивания энергии каналов `X·D⁻¹` все равны `B`, поэтому для некоррелированных каналов `rowFisherScore (X·D⁻¹) e = ‖e‖²` (режим `rowFisherScore_isotropic`): вращение больше не смешивает каналы разной энергии — именно это механизм деградации на +6.8 nat / 47.8× у наивного вращения на анизотропных входах. Отзыв выше относится к *невыравненному* вращению; выравненную форму и нужно проверять A/B (`D` — RMS по столбцу батча, свёрнутый в усиление предыдущей RMSNorm).
- **Вращение Адамара точно ровно на ширинах, равных степени двойки.**
  `hadamard_rotate_mul_transpose` инстанцирует родовое `rotate_mul_transpose_gen`
  матрицей Сильвестра (`hadamardOrthonormal_mul_transpose`), которая существует только
  на `Fin k → ZMod 2`. Для `grow_width` до ширины, не равной степени двойки, ортогональной
  матрицы Сильвестра нет: дополнить ось входа до следующей `2^k` (нули в FWHT ничего не
  стоят) или отказаться от вращения — код должен выбирать явно, а не молча.
- **Батчевый Bennett `min(Bennett, η²ΣR²/8)`** записан (`batch_majorant_le`);
  код всё ещё берёт только оценку по размаху — минимум строго точнее, когда
  `M₊ < R` (обычный случай: медиана `M₊/R` 0.6 в `ab_asym_bennett.py`).
- **После роста свежий градиент полностью свободен** (`rhoFree_eq_one_of_orth`):
  градиент в новых координатах `d₁ − d₀` имеет ρ = 1, поэтому GPM его не трогает —
  рост *достаточен*, чтобы разблокировать насыщенный домен; триггер (57) —
  необходимая часть.

## Что не доказано (и не может быть доказано отсюда)

- Что в классе нет лучшей программы — только что отгруженная достигает границы
  класса; в формулировке дробного бюджета (масштабируемый сертифицированный шаг) жадный порядок
  выигрыш/цена оптимален (`fractional_step_optimum`); в неделимом K-шаговом случае жадный план
  плюс первый отвергнутый элемент доминирует над любым допустимым планом
  (`knapsack_greedy_half`), поэтому жадный или единственный лучший элемент — в пределах фактора 2 от оптимума. Параметры класса теперь частично выведены: `riskLim* = √(B/(n·D))`
  из компромисса повреждение/сертификация (`risklim_optimum`), кривая δ `tol_t` из
  16p/16t/17b, а пол качества — как расписание `floor_t = q_t − max(δ₀·ρ^t, radius_t)`
  (`floor_relax_budget`); посылкой остаётся только существование вектора качества.
- NTK-спектральная энтропия для общего ядра формализована в форме конечного спектра
  (`spectral_entropy_eq`, `uniform_spec_entropy`: `H = log T − (1/T)∑λ log λ`, `H = log r`
  для равномерного спектра, `log det₊ = r·(log T − H)`); предел бесконечной ширины `K̄` — нет.
- Числовое смещение TBPTT ограничено в замкнутой форме (`tbptt_tail_partial_le`,
  `tbptt_len_sufficient`: остаток `≤ B·γ^L/(1−γ)`, `L ≈ log(ε(1−γ)/B)/log γ`); измеренное
  затухание `γ` отгруженного GDN теории недоступно.

  Там, где неделимость мешает гладкой оптимизации, её можно вынести из действия в выбор:
  `Φ_τ(v) = τ·log ∑_{x∈s} exp(⟪v,x⟫/τ)` берёт сумму только по целым допустимым планам.
  Доказано (`Hagi/Optimization/IndivisibleSmooth.lean`): лучший план не теряется
  (`le_smoothVal`), зазор сглаживания не больше `τ·log |s|` (`smoothVal_le`), при
  `τ → 0+` значение сходится к лучшему плану (`smoothVal_tendsto_best`), производная по
  ценности действия равна вероятности его выбора по Гиббсу (`hasDerivAt_smoothVal`) и
  лежит в `[0, 1]` (`marginal_mem`). Значение 0.5 — вероятность выбрать целое действие, а
  не выполнение половины действия. Несколько ограничений (память, риск) не меняют
  математику: они лишь сужают множество `s`. Не доказано: выпуклость по `v` и вид
  гессиана как ковариации планов (численно сверено). Стоимость растёт псевдополиномиально
  по произведению размеров ресурсов.

## Карта пробелов: memory-consolidation (HAGI_v2)

Источник-код: `C:\HAGI_v2` (READ-ONLY). Наш мост —
`Hagi/Theory/KnowledgeConsolidation.lean` (hagi/unified.py:285-358:
`memory`/`remember`/`consolidate`/`learn_from_dialog` поверх
SQLite/FTS5-архива) — 3 инварианта
(`consolidate_prompt_empty`, `remember_preserves_pages`,
`learn_from_dialog_archives`).

Таблица: что из механизмов consolidation НЕ формализовано (сверено
с репозиторием primes: мост — 3 теоремы, плюс
`warm_transfer_sound`). Каждая строка — rg-факт (файл:строка).
Сложность: low = List/String-композиция уровня моста; med = нужна
новая модель или честный суррогат-инвариант; high = floating/NN-семантика
вне Nat/ℚ-ядра.

| Механизм | Код-якорь (HAGI_v2) | Формализовано? | Сложность |
| --- | --- | --- | --- |
| memory/remember/consolidate/learn_from_dialog (prompt-сборка, append-only, архивация-до-ingest) | hagi/unified.py:330-358 | Да — `Hagi/Theory/KnowledgeConsolidation.lean` (3 теоремы, membership-уровень) | (done) |
| Hybrid retrieval: FTS5-bm25 candidate set → gemma-cosine rerank (+ fallback полный cosine-sweep на rare-token) | hagi/memory_store/__init__.py:55-80 | Нет; pin: top-k ранжирование НЕ монотонно — теорема про top-k опущена | med |
| Incremental embedding-индекс (страницы после первого запроса эмбеддятся лениво; fix про «stale semantic index») | hagi/memory_store/__init__.py:24-54 | Нет | low |
| Replay budget-split: fresh + cumulative replay всех доменов, replay_cap = total budget, per_domain = budget/n_past, floor 8000 байт | hagi/unified.py:93-113 | Нет | med |
| Forgetting-метрика: per-domain CE на собственном holdout после cumulative-тренировки (evolve_step) | hagi/unified.py:565-595 | Нет (CE над NN-выходами) | high |
| Anti-forgetting gate (P0 fix): incumbent CE измеряется ДО weight-обновлений; деплой-лог = CE последнего repeat, не min | hagi/unified.py:142-146, 155-158 | Нет (порядок измерение→обновление формализуем как state-monotonicity, но сам CE — high) | med |
| Semantic distill ALWAYS ON: gemma-учитель → cosine-align hidden LM на фрагментах (SemanticDistillHead.align_step) | hagi/lm.py:68-140; scripts/restore_domains.py:42-43; scripts/neuro_symbolic_cycle.py:152-190 | Частично смежное: topk-бюджет/хвосты (Hagi/Data/Distill.lean), quant-сертификат + consolidation_bound (Hagi/Model/DistillCert.lean); сам align-цикл — нет | high |
| Warm-start адаптера best-домена (ce ≤ 0.5, identity в B=0) | hagi/unified.py:174-186 | Да — `warm_transfer_sound` (sufficient-transfer gate) | (done) |
| Полный хронологический контекст отдельно от retrieval | hagi/pipeline.py:140 | Нет (тривиально-составной) | low |

Итого гэпов: 7 — low 2, med 3, high 2.

Рекомендация порядка: low-гэпы (incremental-index membership,
chronological-context composition) — следующие по канону моста;
med (replay budget-split как ℕ-модель, pre/post-измерение как
state-монотонность) — после; high (CE-метрика, cosine-align) —
отложены до появления Real/float-слоя.
