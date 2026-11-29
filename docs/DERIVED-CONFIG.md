# DERIVED-CONFIG v2 — выводимая конфигурация обучения

PROPOSAL-уровень: код HAGI_v2 не менялся (факты кода — `hagi/`,
только чтение). Lean-сборка — `Hagi/Theory/DerivedConfig.lean`
(`TrainingConfig`, `optimalConfig`, `optimalConfig_spec`).
Расчёт — `python scripts/derive_config.py` (stdlib, детерминированный;
вывод ниже без правки). Константы `L` для relu-блока по `W1` —
`Hagi/Theory/FirstLayerLip.lean` (Lipschitz `Lfun`, гладкость `S`);
батч-версия — `Hagi/Theory/FirstLayerLipBatch.lean` (`S_batch`,
mean-форма кода). v2 выведена из `hagi_master_v35`
(Hagi/Theory/MasterTheoremV3.lean:458) — единая теорема = клозы
(1)–(14) машины + оптимизаторный блок (O7) ∧ (O1)–(O6), где (O7) —
сам контракт посылок `OptimizerPremises`
(Hagi/Theory/MasterTheoremV3.lean:428).
Кредо: число появляется только если оно (a) доказано в Lean, (b)
вывод скрипта из констант кода, (c) результат бенча; иначе —
`HONEST-GAP` с причиной.

## 1. Дерево вывода

Статусы: **DERIVED** — формула из теоремы + число на входах кода;
**BOUNDED** — теорема даёт интервал/неравенство, код внутри или
число — из бенча; **HONEST-GAP** — не выводится (указано, чего не хватает).

| Группа | Параметр | Теорема (FQN, якорь) | Статус |
|---|---|---|---|
| Шаг | γ* = 1/L, drop = G²/(2L) | `Hagi.Theory.NegativeTransfer.nl_drop_optimal`, NegativeTransfer.lean:481; максимум — `nlDrop_le_optimal`, NegativeTransfer.lean:467 | DERIVED (γ_auto = 1/(2·trH̄), bench); Adam lr — HONEST-GAP-число: для relu-блока по `W1` гладкость `S = ‖wo‖_F²·‖x‖₂²` ДОКАЗАНА (`w1CE_descent_lemma`), но код не логирует `‖wo‖_F`, `‖x‖₂` и Adam-шаг нормирован (не `1/S·∇`) |
| Шаг (W1) | S = ‖wo‖_F²·‖x‖₂²; Lfun = 2·‖wo‖_F·‖x‖₂ | `Hagi.Theory.FirstLayerLip.w1CE_descent_lemma`, FirstLayerLip.lean:258; `w1CE_optimal_step_drop`, FirstLayerLip.lean:392; `w1CE_lipschitz_param`, FirstLayerLip.lean:182 | DERIVED-формула (witness 35, 1/35) / HONEST-GAP-число кода (‖wo‖, ‖x‖ не логируются) |
| Шаг (W1, батч) | S_batch = ‖wo‖_F²·Σ_t‖x t‖₂²; mean: S_batch/B | `Hagi.Theory.FirstLayerLipBatch.w1BatchCE_descent_lemma`, FirstLayerLipBatch.lean:113; `w1BatchCE_optimal_step_drop`, FirstLayerLipBatch.lean:218; `w1MeanCE_optimal_step_drop`, FirstLayerLipBatch.lean:247 | DERIVED-формула (witness 49, 1/49; mean 2/49) / HONEST-GAP-число до телеметрии PROPOSAL-smoothness-logging |
| Направление / момент (Muon) | вдоль любого `d`: γ* = a/(L‖d‖²), drop a²/(2L‖d‖²), `a = ⟨G,d⟩`; момент: `⟨G,m1⟩ = 0.15‖G‖² + 0.85⟨G,m1_prev⟩`; Muon с моментом: `⟨G,X₃⟩ ≥ ‖m1‖_F − ‖G−m1‖_F‖X₃‖_F` | `Hagi.Theory.MomentumAlign.dir_drop_optimal`, MomentumAlign.lean:112; `w1BatchCE_dir_optimal_step_drop`, MomentumAlign.lean:261; `momentum_align`, MomentumAlign.lean:140; `muon_momentum_bound`, MomentumAlign.lean:419 | BOUNDED (формулы; числа — из телеметрии PROPOSAL-muon-guards (e)); значение 0.85 — HONEST-GAP |
| Шаг (certified) | L_dir = denom (кривизна направления) | `Hagi.Theory.AdaptiveMajorizer.ce_range_code_drop`, AdaptiveMajorizer.lean:1453; `ce_adaptive_code_drop`, AdaptiveMajorizer.lean:1429 | DERIVED: `denom = Q' + 4·curv_reg` (core.py:1314-1319) — код ИЗМЕРЯет L_dir, majorizer `η·A − η²·R²/8` |
| Шаг | η* = −4a/R², drop = 2a²/R² | `Hagi.Theory.FunctionPreservingGrowth.useful_first_step`, FunctionPreservingGrowth.lean:583 | DERIVED: код `eta = 4A/denom`, `cert_drop = 2A²/denom` (core.py:1320-1321, lm.py:861) — та же формула при d = −ḡ (a = −A, R² = denom) |
| Warm-up | COMMIT iff drop > 0 | `warmup_h1_of_certified_steps`, FunctionPreservingGrowth.lean:409 | BOUNDED: теорема требует drop > stepEps > 0; порог 1e-12 (core.py:1333) — любое положительное |
| Snap | k* = ⌈log₂(L·d/ε)⌉ − 1 | `Hagi.Theory.GrowSnap.snap_k_eq_ceil`, GrowSnap.lean:342; минимальность — `snap_k_min`, GrowSnap.lean:301 | DERIVED (числа — bench; в коде snap-грида нет) |
| Окно | w* = √(a/c), cost ≥ 2√(a·c) | `Hagi.Theory.WindowTradeoff.mixedCost_relax_min_eq`, CoverageReading.lean:648; `mixedCost_relax_min`, CoverageReading.lean:628; total ≥ 2n√(a·c) — `mixedCost_lower`, CoverageReading.lean:675 | DERIVED-формула / HONEST-GAP-число (a, c в коде не измеряются). Fixed-cost: бери w_max — `windowCost_fixed_mono`, CoverageReading.lean:575 |
| Growth | stay ⟺ bound ≤ c_add | `Hagi.Theory.GrowthGate.growth_gate_stay_char`, NegativeTransfer.lean:576 | DERIVED: c_add кода совпадает с формой теоремы; n и L — HONEST-GAP |
| Holdout | k ≥ ln(2N/δ)/(2(ε/B)²) | `holdout_gate_two_way_delta`, HoldoutGateTwoWay.lean:109 | BOUNDED: таблица 877/1199 не доказана в Lean (PROPOSAL-holdout-size) |
| LCB | P[ложный GROW] ≤ 2·exp(−2k(r/2B)²) | `paired_lcb_false_grow_bound`, NadyaOptimal.lean:270 | BOUNDED: r детерминированный в теореме, z·σ̂/√n в коде — случайная |
| Muon | σ₃ ≥ 39/40 при σ₀ ≥ 1/2 | `ns_sigma_min_three`, NewtonSchulzSigma.lean:126 | DERIVED (iters = 3, core.py:1755) |
| Cosine | 3/20 ≤ sched ≤ 1 | `cosine_sched_bounds`, NadyaOptimal.lean:143 | BOUNDED (описание, не оптимум): относится к schedule «Надя» (floor 0.15·lr₀); `train_minibatch` использует PyTorch-косинус с eta_min = 0 (lm.py:404) — другой schedule, floor не выводится |
| Batch | B² = Bn·t0/c | `amgm_equality`, Audit.lean:647 | HONEST-GAP-число: Bn, t0, c не измерены |
| Decay | (1−ηλ)-leak | `naive_decay_leak`, WeightDecayLeak.lean:126 | HONEST-GAP: значение λ не выводится |
| **v3.5 (O1)** | grad structure: `∇_{W1} CE = g ⊗ x` (rank one); батч: `D CE[Δ] = −⟨Σ_t g_t ⊗ x_t, Δ⟩` | `w1_grad_rank_one`, FirstLayerGrad.lean:123; `batch_directional_derivative`, BatchRankOne.lean:65 (оба в `hagi_master_v35`, MasterTheoremV3.lean:458) | DERIVED-формула (без посылок; код не логирует `g`, `x` по отдельности) |
| **v3.5 (O2)** | smooth step: γ* = 1/S_batch (сумма CE по батчу; mean — `B/S_batch`), drop = ‖D‖²/(2·S_batch); вдоль любого `d`: γ* = a/(L‖d‖²), drop a²/(2L‖d‖²) | `w1BatchCE_optimal_step_drop`, FirstLayerLipBatch.lean:218; `w1MeanCE_optimal_step_drop`, FirstLayerLipBatch.lean:247; `dir_drop_optimal`, MomentumAlign.lean:112 | DERIVED-формула / HONEST-GAP-число (посылки `S_batch > 0`, равные маски; код шага `1/S_batch` не делает) |
| **v3.5 (O3)** | Muon optimality: `⟨G, Δ⟩ ≤ Σσ` на изометриях (`ΔᵀΔ = 1`, `ΔΔᵀ = 1`), максимум достигается | `muon_step_optimal_in_isometry_group`, MuonIsometry.lean:175; `wide_step_optimal'`, WideSVD.lean:317 | DERIVED (теорема-факт шага кода `ns₃(Ĝ)`; не значение параметра) |
| **v3.5 (O4)** | NS approximation: σ₃ ≥ 39/40 при σ₀ ∈ [1/2, 1]; `⟨G, ns_k G⟩ = Σ σ i·ns_seq k (σ i)` | `ns_sigma_min_three`, NewtonSchulzSigma.lean:126; `muon_alignment_exact`, MuonAlignment.lean:104; `wide_alignment_exact'`, WideSVD.lean:306 | DERIVED (iters = 3, core.py:1755) |
| **v3.5 (O5)** | descent certificate: `∃ η > 0`, CE строго убывает после `W1 − η·ns_k(Ĝ)`, слой любой формы (батч и один вход) | `muon_step_useful_w1_rect_batch'`, MuonDescentW1Rect.lean:369; `muon_step_useful_w1_rect'`, MuonDescentW1Rect.lean:348 | BOUNDED (только `∃η`; величина `η` и `cos_lr·0.7` не связаны; посылки — вне kink, `G ≠ 0`) |
| **v3.5 (O6)** | momentum: `⟨G,m⟩ ≥ (1−μ)‖G‖² − μ‖G‖‖m_prev‖` всегда; `≥ ‖G‖²` при `⟨G,m_prev⟩ ≥ ‖G‖²`; Muon с моментом: `⟨G,Xₖ⟩ ≥ ‖m‖_F − ‖G−m‖_F‖Xₖ‖_F` | `momentum_align_cs`, MomentumAlign.lean:149; `momentum_align_ge_grad`, MomentumAlign.lean:179; `muon_momentum_bound`, MomentumAlign.lean:419 | BOUNDED (числа — телеметрия PROPOSAL-muon-guards (e)); μ = 0.85 — HONEST-GAP) |

Сборка: `Hagi.Theory.DerivedConfig.optimalConfig_spec` — γ, η, k*, w*
подставлены в теоремы выше без переформулировки (аксиом ≤3).
Holdout/LCB/cosine/Muon в структуру не вошли: их теоремы не являются
«значение-оптимум» интервала/вероятности — подстановка потребовала
бы новых statements.

Вторая сборка (v2): `hagi_master_v35` (MasterTheoremV3.lean:458) —
(1)–(14) машины + (O7) ∧ (O1)–(O6) ОДНОЙ конъюнкцией ((O7) — контракт
`OptimizerPremises` как первая конъюнкта блока); посылки слоя —
контрактом `OptimizerPremises` (MasterTheoremV3.lean:428:
`S_batch > 0`, равные маски, вне kink, `G ≠ 0`), прочие — в точности
посылки делегатов (`d ≠ 0`, `0 ≤ μ`, `⟨grad z, m_prev⟩ ≥ ‖grad z‖²`,
`card m ≤ card n`, `σ ∈ [1/2, 1]`, `m ≠ 0`). Ноль новых
доказательств, аксиом 3.

## 2. Рассчитанная таблица

Генерируется: `python scripts/derive_config.py` (62 строки: параметр · код ·
выведено · отношение · статус · теорема `File.lean:N`; итог BOUNDED 18 /
DERIVED 22 / HONEST-GAP 16). Здесь — только обозначения и числа, на которые
ссылаются §3–§5.

Обозначения: `ATA/TGC` — машины bench; `A = ‖ḡ‖²`; `denom` — кривизна
направления. Строки `witness` скрипта — числа на toy-входах (x = (1,2),
wo = [[1,0],[0,2],[1,1]]), не на коде: код не логирует `‖wo‖_F`, `‖x‖₂`.
Batch: x₁ = (1,2), x₂ = (1,1), B = 2 ⇒ S_batch = 7·(5+2) = 49,
γ*_batch = 1/49, γ*_mean = 2/49.

Числа, используемые далее: γ_auto 0.4775 / 0.5203 / 0.6671 (ATA, TGC, TGC')
⇒ L = 1/γ_auto = 2.998–4.188; η = 4A/denom, drop = 2A²/denom (`useful_first_step`);
holdout k ≥ 877 (N = 2) / 1199 (N = 10) при δ = 0.05, ε = 0.05B ⇒ n ≥ 59 950 окон
при 2 %; LCB-проба ≥ 513 при z = 2.4, σ̂ = 0.05B (код 256: P ≤ 0.3166); σ₃(σ₀)
после 3 итераций: 0.1→0.328, 0.5→0.975, 1.0→1.000 (`ns_sigma_min_three`);
snap k* = ⌈log₂(L·d/ε)⌉−1 (код 40 против 18–20); growth c_add = 2.1357 при
N = 115 072.

## 3. Расхождения кода с выведенным (top)

1. **Cosine floor.** Код: `cos_lr = lr0·½(1+cos(πt/T))` (lm.py:468),
   `CosineAnnealingLR` с `eta_min = 0` (lm.py:404) ⇒ sched(T) = 0;
   доказанный коридор — [3/20, 1] (`cosine_sched_bounds`). Код выходит
   ниже доказанного минимума; шаги в конце цикла не покрыты теоремой.
2. **Growth L.** Код подставляет значение CE-функции потерь в роль L
   (unified.py:400-405); теорема требует Lipschitz-константу majorizer
   (`nl_drop_optimal`). Пока L ≠ Lipschitz, `signal ≤ c_add` — не
   certified-stay. Квантификация: сигнал = n·G²/(2L) обратно пропорционален
   L; γ_auto-бенчи дают L = 2.998–4.188 (1/γ_auto), код — L = CE.
   Знак вердикта при такой замене не выводится (HONEST-GAP).
   Для relu-блока по `W1` липшицева константа функции
   `Lfun = 2·‖wo‖_F·‖x‖₂` и гладкость градиента `S = ‖wo‖_F²·‖x‖₂²` —
   доказанные формулы (`w1CE_lipschitz_param`, `w1CE_descent_lemma`),
   но код не логирует `‖wo‖_F`, `‖x‖₂`, а growth-гейт подставляет значение
   CE — другая величина; в роль `L` гейта годится `S`, не `Lfun`:
   `n·G²/(2L)` — из `nl_drop_optimal`, где `L` — гладкость.
3. **Holdout и LCB-размер пробы.** Код: `max(256, 2%·n)` окон (lm.py:391),
   growth-проба 128, old-domains 256. Выведено: holdout ≥ 1199 (N = 10)
   ⇒ нужно n ≥ 59950 окон при 2%, либо доля ≥ 1199/n; LCB-проба ≥ 513
   при σ̂ = 0.05B, z = 2.4 для P ≤ 0.05. Код в ≥ 2 раза ниже обеих границ.

Дополнительно (без доказанного «должно быть», только факт):
- Adam lr 3e-3 / 1e-3 против γ_auto 0.477–0.667 — разные объекты
  (Adam-шаг нормирован, γ — линейный); сравнение ratio не определено.
- Coverage: w-choices до 16 при бенче 256 (fixed-cost режим — бери w_max).

## 4. Что НЕ выводится (HONEST-GAP)

| Параметр | Чего не хватает |
|---|---|
| Adam lr (число) | Теорема для нормированного Adam-шага (`m̂/√v̂`; γ* = 1/S_batch доказана только для `γ·∇`) + измерение (`‖wo‖_F²`, `Σ_t‖x_t‖₂²`, PROPOSAL-smoothness-logging); Adam lr 3e-3 против γ_auto 0.48–0.67 — разные объекты |
| Adam β₁, β₂, eps | Теорема оптимальности моментов/дисперсии; β₂/warmup — внешнее правило Ma–Yarats `2/(1−β₂)` шагов (в §6) |
| Adam-направление (⟨g, d⟩ > 0 только на первом шаге, клоз 13) | Теорема спуска после первого шага |
| Muon μ = 0.85 | Теорема оптимальности μ + измерение (`⟨G,m1⟩`, `‖G−m1‖_F`); выравнивание и граница drop доказаны (MomentumAlign, v3.5 O4/O6: σ₃ ≥ 39/40) |
| cos_lr·0.7 ↔ γ* | Теорема (η в O5 — только `∃η`; связь с `1/S_batch` для шага Muon) + измерение (телеметрия §3.2) |
| Фон Нейман (максимум `⟨G, Δ⟩` по шару) | Доказан максимум только на изометриях (O3) |
| kink (relu) | Теорема о шаге через kink + измерение (доля входов на kink) |
| Малые σ (< 1/2) | После 3 итераций нет нижней границы; зависимость от `iters` |
| weight decay λ | Теорема оптимального λ; механизм — `naive_decay_leak`, горизонт — `decay_lambda_ge` (в §6) |
| batch B | `amgm_equality` есть; входов Bn, t0, c в коде нет |
| steps / epochs, T_max | Теорема о длине цикла |
| k_ctx, dim, hidden, seed, init scale | Теорема о ёмкости/ширине |
| backtrack β, число проб | Теорема |
| LCB z | r — свободный параметр теоремы; z не выводится; LCB-проба ≥ 513 при σ̂ = 0.05B, z = 2.4 (код: 128) |
| adapter min gain, ternary grid | Теорема оптимальности; MIN_GAIN 0.005/0.01 при 4096 окнах — ниже радиуса |
| holdout k | Таблица чисел не доказана; код `max(256, 2 %·n)` (lm.py:453) ≥ 2× ниже выведенного ≥ 1199 (N = 10) |
| growth probe n | Формализация `n` |
| growth L (гейт) | Измерение (`S`, не значение CE; не логируется) + теорема certified-stay при такой замене; код подставляет CE (unified.py:400) |
| coverage w | Измерение (`a`, `c` в коде не измеряются); fixed-cost режим — бери w_max |
| HAGI_ARCH_LAMBDA = 0.02 | Не MDL: цена +10 % параметров по MDL 3.4e-5 nat/байт (`quant_pays_iff`) — в 590× ниже; это бюджет объёма, значение свободно |


## 5. Текущий код (unified.py / optimal_lm): константа → формула

σ² = 1.6 — дисперсия CE окна (код, замер ANCHOR_SE_MULT); `radius` —
`Hagi.Probability.PairedGain.radius`, `rootT` — `radius_le_iff_ge_root`;
`n*(ε) = ⌈1/rootT²⌉` — число окон, при котором радиус ≤ ε (вероятность ≥ 1 − α).

| Константа кода | Значение | Вывод | Формула вместо константы | Статус |
|---|---|---|---|---|
| `choose_emb_rows2(lam)` | 5e-4 nat/байт | MDL: `N·CE + 8·ln2·B` — `AnchorGate.mdl_lambda` | `λ = 8·ln 2 / N` (N — байт данных): 6.8e-4 при 8 кБ, 1.4e-5 при 400 кБ | DERIVED (λ не свободна) |
| `EMB_ROWS2_MIN_FRAC` (auto) | 0.10 | порог ⇒ цена: `ResidualVQ.auto_rule_is_kstar` | θ = λ·b/((1−1/ρ)·c₀); при Fisher-весах кривая немонотонна ⇒ перебор (`sweep_ge_argmin`) | DERIVED / заменён свипом |
| `ADAPTER_MIN_GAIN` | 0.005 | `DecisionRule.floor_as_effective_data`: пол = MDL-цена при `N_eff = 8·ln2·ΔB/floor` | ΔB = 384 Б ⇒ N_eff = 425 870 Б — вечные байты адаптера стоят в 183× дороже MDL книги (78 МБ); при 4096 окнах радиус 0.099 решает раньше пола (2b63d81) | DERIVED (`DecisionRule.floor_of_horizon`: `T_pay = 2` приёма, de9f7b5 — единственный свободный выбор; пол не активен при текущем радиусе) |
| `FIBER_MIN_GAIN` | 0.01 | то же | n* = 193 272 окон для ε = 0.01 | HONEST-GAP в коде |
| `ADAPTER_VAL_WINDOWS` | 4096 | из требуемого порога | `n = n*(ε)` | DERIVED (обратно к MIN_GAIN) |
| `ANCHOR_SE_MULT` | 4.0 | 4·SE — не EB-гарантия | `AnchorGate.anchor_windows_certified`: допуск ε сертифицирован при n ≥ n*(ε) | HONEST-GAP: замена на радиус |
| `ANCHOR_MIN_WINDOWS` | 32 | радиус при 32 окнах 1.5–3.0 nat | для ε = 0.25: n* = 463 (Bonf 1) … 978 (Bonf 16) | HONEST-GAP в коде (32 ≪ n*) |
| `WORST_TOL_ROLLBACK` | 0.25 nat | допуск = бюджет риска шага | из `IdealModel.riskLim` (не выведено) | HONEST-GAP |
| `WORST_GATE_BONF` | 16 | Bonferroni по числу доменов | `worst_gate_false_rollback_le`: α/n_domains | DERIVED (равен числу доменов) |
| `OLD_GATE_WINDOWS` | 282 600 (≈ 1 405/домен) | `AnchorGate.window_budget_step`: при ступенчатой цене окон (скачок после ~1 400/домен, c976467) оптимум — `min(n*(ε), n_jump)` | с клипом (43) `n*(0.25) = 1 474` ≈ n_jump ⇒ бюджет 1 405 даёт ~0.26 nat при полном сертификате | DERIVED (согласовано) |
| `QAT_CODED_LAM` (37) | 1e-2 | MDL-цена байта на шаг | λ·(8·ln2/N)·ΔH; H ≤ 2 бит/вес | BOUNDED: потолок 2-бит мал |
| `HAGI_SEM_K / LAM / N` (36) | 8 / 0.3 / 16 | λ калибруется по точности (SemCache) | λ_t = λ·max(Δacc, 0)·s; τ = 0.02 — свободна | BOUNDED (τ) |
| `lr_adam`, `momentum` | 5e-3, 0.9 | `ce_adaptive_curv_le_range_tight`: η* = 1/C* | C* = min(κ(R)·Var, R²/8) измеряется кодом (ATA) | BOUNDED |
| `beta2`, `warmup_frac` | 0.999, evolved | внешнее правило Ma–Yarats (AAAI 2021): linear warmup over `2/(1−β₂)` iterations ⟹ `β₂ ≤ 1 − 2/T` для горизонта `T`; warmup нужен только чтобы допустить η_target > η_stable (Kalra–Barkeshli 2024) | при T = 60: β₂ ≤ 0.967; измерено (`scripts/ab_beta2_warmup.py`, η = 3e-3): warmup по правилу **вредит** (2.909 vs 2.249 без warmup при β₂ = 0.999), β₂ без warmup почти не влияет (2.249…2.265) | BOUNDED (правило внешнее; при малом η warmup не нужен) |
| `wd` (λ) | 1e-4 | `WeightDecayLeak.decay_horizon`, `decay_lambda_ge`: (1−ηλ)^T ≥ 1−Tηλ | λ ≥ ρ/(ηT): при T=60, η=3e-3 усадка ≤ 0.2 % — измерено: ‖W‖ 16.17 при λ∈[1e-5,1e-2] (`ab_wd_quant.py`) | DERIVED (λ задаётся целью (ρ, T); в горизонте цикла — no-op) |
| `rms_eps` | 1e-6 | масштабируется d₀/d при росте (`grow_width`) | `WidthGrowth` | DERIVED (относительная) |
| `ADMIT_MEM_COST` | 1.0 nat / доля параметров | `Admission.admissionMargin`, `slot_vs_bytes_price`: цена слота `λ_M·m/M` против MDL `λ_b·4m` | `λ_M/(4·λ_b·M)` = 72× при N = 46 МБ, M = 28 778 — слот дороже байтов, т.к. `MAX_BLOCKS = 4` (e045206) | DERIVED (выбор цены слота; `slot_price_dominates_bytes` — блок, принятый по слоту, окупает байты) |
| `BYPASS_BOOST` | 8 | логит точного словаря | — | HONEST-GAP |
| `SPIKE_K` / `SPIKE_START` | 3 / 0.8 | `SpikeThreshold` | — | HONEST-GAP (0.8) |

Итого (20 констант): DERIVED 9 (λ, n, Bonf, θ, OLD_GATE, rms_eps, ADAPTER_MIN_GAIN, ADMIT_MEM_COST …),
BOUNDED 4, HONEST-GAP 7. Противоречат радиусу: MIN_GAIN 0.005/0.01 при 4096 окнах и
ANCHOR_MIN_WINDOWS = 32 — пороги ниже шума, допуск на числе окон, где радиус в 6–12 раз больше допуска.

## 6. Ссылки

- STATUS.md: NegativeTransfer, GrowSnap, CoverageReading, NadyaOptimal,
  MuonDescentW1Rect, NewtonSchulzSigma, FirstLayerLipBatch,
  MomentumAlign (шаг вдоль направления, момент `m1`, Muon с моментом),
  MasterTheoremV3 (`hagi_master_v35`, клозы O1–O6), FirstLayerLip
  (`w1CE_lipschitz_param`, `w1CE_descent_lemma`, `w1CE_optimal_step_drop`).
- docs/paper-draft.md: таблица «доказано vs код» (бенчи GrowSnap,
  auto-LR, coverage).
- docs/PROPOSAL-holdout-size.md (#8), docs/PROPOSAL-certified-warmup.md (#7),
  docs/PROPOSAL-muon-guards.md (#9), docs/PROPOSAL-smoothness-logging.md (#11).


