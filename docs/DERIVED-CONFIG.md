# DERIVED-CONFIG v3.6 — выводимая конфигурация обучения

> Назначение: вывести каждый параметр обучения HAGI_v2 (формула + число) или честно пометить пробел (`HONEST-GAP`); каталог расхождений кода с выведенным.
> Источник истины: первичны доказательства Lean (`Hagi/Theory/DerivedConfig.lean`, базовая теорема MasterCertV36) и детерминированный расчёт `python scripts/derive_config.py`; факты кода HAGI_v2 — только чтение `hagi/`; числа — бенчи.

Обновлено: базовая теорема — `Hagi/Theory/MasterCertV36.lean` (v3.6) вместо
`hagi_master_v35`; малые σ закрыты `Table3Cert.table3_sigma` (см. §ниже), статус
`HONEST-GAP` для малых σ снят. Пункты, оставшиеся на v35-базе, помечены ниже.

PROPOSAL-уровень: код HAGI_v2 не менялся (факты кода — `hagi/`,
только чтение). Lean-сборка — `Hagi/Theory/DerivedConfig.lean`
(`TrainingConfig`, `optimalConfig`, `optimalConfig_spec`).
Расчёт — `python scripts/derive_config.py` (stdlib, детерминированный;
вывод ниже без правки). Константы `L` для relu-блока по `W1` —
`Hagi/Theory/FirstLayerLip.lean` (Lipschitz `Lfun`, гладкость `S`);
батч-версия — `Hagi/Theory/FirstLayerLipBatch.lean` (`S_batch`,
mean-форма кода). v2 выведена из `hagi_master_v35`
([MasterTheoremV3.lean:458](Hagi/Theory/MasterTheoremV3.lean)) — единая теорема = клозы
(1)–(14) машины + оптимизаторный блок (O7) ∧ (O1)–(O6), где (O7) —
сам контракт посылок `OptimizerPremises`
([MasterTheoremV3.lean:428](Hagi/Theory/MasterTheoremV3.lean)).
Кредо: число появляется только если оно (a) доказано в Lean, (b)
вывод скрипта из констант кода, (c) результат бенча; иначе —
`HONEST-GAP` с причиной.

## 1. Дерево вывода

Статусы: **DERIVED** — формула из теоремы + число на входах кода;
**BOUNDED** — теорема даёт интервал/неравенство, код внутри или
число — из бенча; **HONEST-GAP** — не выводится (указано, чего не хватает).

- **Группа**: Шаг; **Параметр**: γ* = 1/L, drop = G²/(2L); **Теорема (FQN, якорь)**: `Hagi.Theory.NegativeTransfer.nl_drop_optimal`, [NegativeTransfer.lean:481](Hagi/Theory/NegativeTransfer.lean); максимум — `nlDrop_le_optimal`, [NegativeTransfer.lean:467](Hagi/Theory/NegativeTransfer.lean); **Статус**: DERIVED (γ_auto = 1/(2·trH̄), bench); Adam lr — HONEST-GAP-число: для relu-блока по `W1` гладкость `S = ‖wo‖_F²·‖x‖₂²` ДОКАЗАНА (`w1CE_descent_lemma`), но код не логирует `‖wo‖_F`, `‖x‖₂` и Adam-шаг нормирован (не `1/S·∇`)
- **Группа**: Шаг (W1); **Параметр**: S = ‖wo‖_F²·‖x‖₂²; Lfun = 2·‖wo‖_F·‖x‖₂; **Теорема (FQN, якорь)**: `Hagi.Theory.FirstLayerLip.w1CE_descent_lemma`, [FirstLayerLip.lean:258](Hagi/Theory/FirstLayerLip.lean); `w1CE_optimal_step_drop`, [FirstLayerLip.lean:392](Hagi/Theory/FirstLayerLip.lean); `w1CE_lipschitz_param`, [FirstLayerLip.lean:182](Hagi/Theory/FirstLayerLip.lean); **Статус**: DERIVED-формула (witness 35, 1/35) / HONEST-GAP-число кода (‖wo‖, ‖x‖ не логируются)
- **Группа**: Шаг (W1, батч); **Параметр**: S_batch = ‖wo‖_F²·Σ_t‖x t‖₂²; mean: S_batch/B; **Теорема (FQN, якорь)**: `Hagi.Theory.FirstLayerLipBatch.w1BatchCE_descent_lemma`, [FirstLayerLipBatch.lean:113](Hagi/Theory/FirstLayerLipBatch.lean); `w1BatchCE_optimal_step_drop`, [FirstLayerLipBatch.lean:218](Hagi/Theory/FirstLayerLipBatch.lean); `w1MeanCE_optimal_step_drop`, [FirstLayerLipBatch.lean:247](Hagi/Theory/FirstLayerLipBatch.lean); **Статус**: DERIVED-формула (witness 49, 1/49; mean 2/49) / HONEST-GAP-число до телеметрии PROPOSAL-smoothness-logging
- **Группа**: Направление / момент (Muon); **Параметр**: вдоль любого `d`: γ* = a/(L‖d‖²), drop a²/(2L‖d‖²), `a = ⟨G,d⟩`; момент: `⟨G,m1⟩ = 0.15‖G‖² + 0.85⟨G,m1_prev⟩`; Muon с моментом: `⟨G,X₃⟩ ≥ ‖m1‖_F − ‖G−m1‖_F‖X₃‖_F`; **Теорема (FQN, якорь)**: `Hagi.Theory.MomentumAlign.dir_drop_optimal`, [MomentumAlign.lean:112](Hagi/Theory/MomentumAlign.lean); `w1BatchCE_dir_optimal_step_drop`, [MomentumAlign.lean:261](Hagi/Theory/MomentumAlign.lean); `momentum_align`, [MomentumAlign.lean:140](Hagi/Theory/MomentumAlign.lean); `muon_momentum_bound`, [MomentumAlign.lean:419](Hagi/Theory/MomentumAlign.lean); **Статус**: BOUNDED (формулы; числа — из телеметрии PROPOSAL-muon-guards (e)); значение 0.85 — HONEST-GAP
- **Группа**: Шаг (certified); **Параметр**: L_dir = denom (кривизна направления); **Теорема (FQN, якорь)**: `Hagi.Theory.AdaptiveMajorizer.ce_range_code_drop`, [AdaptiveMajorizer.lean:1453](Hagi/Theory/AdaptiveMajorizer.lean); `ce_adaptive_code_drop`, [AdaptiveMajorizer.lean:1429](Hagi/Theory/AdaptiveMajorizer.lean); **Статус**: DERIVED: `denom = Q' + 4·curv_reg` (core.py:1314-1319) — код ИЗМЕРЯет L_dir, majorizer `η·A − η²·R²/8`
- **Группа**: Шаг; **Параметр**: η* = −4a/R², drop = 2a²/R²; **Теорема (FQN, якорь)**: `Hagi.Theory.FunctionPreservingGrowth.useful_first_step`, [FunctionPreservingGrowth.lean:583](Hagi/Theory/FunctionPreservingGrowth.lean); **Статус**: DERIVED: код `eta = 4A/denom`, `cert_drop = 2A²/denom` (core.py:1320-1321, lm.py:861) — та же формула при d = −ḡ (a = −A, R² = denom)
- **Группа**: Warm-up; **Параметр**: COMMIT iff drop > 0; **Теорема (FQN, якорь)**: `warmup_h1_of_certified_steps`, [FunctionPreservingGrowth.lean:409](Hagi/Theory/FunctionPreservingGrowth.lean); **Статус**: BOUNDED: теорема требует drop > stepEps > 0; порог 1e-12 (core.py:1333) — любое положительное
- **Группа**: Snap; **Параметр**: k* = ⌈log₂(L·d/ε)⌉ − 1; **Теорема (FQN, якорь)**: `Hagi.Theory.GrowSnap.snap_k_eq_ceil`, [GrowSnap.lean:342](Hagi/Theory/GrowSnap.lean); минимальность — `snap_k_min`, [GrowSnap.lean:301](Hagi/Theory/GrowSnap.lean); **Статус**: DERIVED (числа — bench; в коде snap-грида нет)
- **Группа**: Окно; **Параметр**: w* = √(a/c), cost ≥ 2√(a·c); **Теорема (FQN, якорь)**: `Hagi.Theory.WindowTradeoff.mixedCost_relax_min_eq`, [CoverageReading.lean:648](Hagi/Theory/CoverageReading.lean); `mixedCost_relax_min`, [CoverageReading.lean:628](Hagi/Theory/CoverageReading.lean); total ≥ 2n√(a·c) — `mixedCost_lower`, [CoverageReading.lean:675](Hagi/Theory/CoverageReading.lean); **Статус**: DERIVED-формула / HONEST-GAP-число (a, c в коде не измеряются). Fixed-cost: бери w_max — `windowCost_fixed_mono`, [CoverageReading.lean:575](Hagi/Theory/CoverageReading.lean)
- **Группа**: Growth; **Параметр**: stay ⟺ bound ≤ c_add; **Теорема (FQN, якорь)**: `Hagi.Theory.GrowthGate.growth_gate_stay_char`, [NegativeTransfer.lean:576](Hagi/Theory/NegativeTransfer.lean); **Статус**: DERIVED: c_add кода совпадает с формой теоремы; n и L — HONEST-GAP
- **Группа**: Holdout; **Параметр**: k ≥ ln(2N/δ)/(2(ε/B)²); **Теорема (FQN, якорь)**: `holdout_gate_two_way_delta`, [HoldoutGateTwoWay.lean:109](Hagi/Theory/HoldoutGateTwoWay.lean); **Статус**: BOUNDED: таблица 877/1199 не доказана в Lean (PROPOSAL-holdout-size)
- **Группа**: LCB; **Параметр**: P[ложный GROW] ≤ 2·exp(−2k(r/2B)²); **Теорема (FQN, якорь)**: `paired_lcb_false_grow_bound`, [NadyaOptimal.lean:270](Hagi/Theory/NadyaOptimal.lean); **Статус**: BOUNDED: r детерминированный в теореме, z·σ̂/√n в коде — случайная
- **Группа**: Muon; **Параметр**: σ₃ ≥ 39/40 при σ₀ ≥ 1/2; **Теорема (FQN, якорь)**: `ns_sigma_min_three`, [NewtonSchulzSigma.lean:126](Hagi/Theory/NewtonSchulzSigma.lean); **Статус**: DERIVED (iters = 3, core.py:1755)
- **Группа**: Cosine; **Параметр**: 3/20 ≤ sched ≤ 1; **Теорема (FQN, якорь)**: `cosine_sched_bounds`, [NadyaOptimal.lean:143](Hagi/Theory/NadyaOptimal.lean); **Статус**: BOUNDED (описание, не оптимум): относится к schedule «Надя» (floor 0.15·lr₀); `train_minibatch` использует PyTorch-косинус с eta_min = 0 (lm.py:404) — другой schedule, floor не выводится
- **Группа**: Batch; **Параметр**: B² = Bn·t0/c; **Теорема (FQN, якорь)**: `amgm_equality`, [AuditBudget.lean](Hagi/Budget/AuditBudget.lean); **Статус**: HONEST-GAP-число: Bn, t0, c не измерены
- **Группа**: Decay; **Параметр**: (1−ηλ)-leak; **Теорема (FQN, якорь)**: `naive_decay_leak`, [WeightDecayLeak.lean:126](Hagi/Theory/WeightDecayLeak.lean); **Статус**: HONEST-GAP: значение λ не выводится
- **Группа**: **v3.5 (O1)**; **Параметр**: grad structure: `∇_{W1} CE = g ⊗ x` (rank one); батч: `D CE[Δ] = −⟨Σ_t g_t ⊗ x_t, Δ⟩`; **Теорема (FQN, якорь)**: `w1_grad_rank_one`, [FirstLayerGrad.lean:123](Hagi/Theory/FirstLayerGrad.lean); `batch_directional_derivative`, [BatchRankOne.lean:65](Hagi/Theory/BatchRankOne.lean) (оба в `hagi_master_v35`, [MasterTheoremV3.lean:458](Hagi/Theory/MasterTheoremV3.lean)); **Статус**: DERIVED-формула (без посылок; код не логирует `g`, `x` по отдельности)
- **Группа**: **v3.5 (O2)**; **Параметр**: smooth step: γ* = 1/S_batch (сумма CE по батчу; mean — `B/S_batch`), drop = ‖D‖²/(2·S_batch); вдоль любого `d`: γ* = a/(L‖d‖²), drop a²/(2L‖d‖²); **Теорема (FQN, якорь)**: `w1BatchCE_optimal_step_drop`, [FirstLayerLipBatch.lean:218](Hagi/Theory/FirstLayerLipBatch.lean); `w1MeanCE_optimal_step_drop`, [FirstLayerLipBatch.lean:247](Hagi/Theory/FirstLayerLipBatch.lean); `dir_drop_optimal`, [MomentumAlign.lean:112](Hagi/Theory/MomentumAlign.lean); **Статус**: DERIVED-формула / HONEST-GAP-число (посылки `S_batch > 0`, равные маски; код шага `1/S_batch` не делает)
- **Группа**: **v3.5 (O3)**; **Параметр**: Muon optimality: `⟨G, Δ⟩ ≤ Σσ` на изометриях (`ΔᵀΔ = 1`, `ΔΔᵀ = 1`), максимум достигается; **Теорема (FQN, якорь)**: `muon_step_optimal_in_isometry_group`, [MuonIsometry.lean:175](Hagi/Theory/MuonIsometry.lean); `wide_step_optimal'`, [WideSVD.lean:317](Hagi/Theory/WideSVD.lean); **Статус**: DERIVED (теорема-факт шага кода `ns₃(Ĝ)`; не значение параметра)
- **Группа**: **v3.5 (O4)**; **Параметр**: NS approximation: σ₃ ≥ 39/40 при σ₀ ∈ [1/2, 1]; `⟨G, ns_k G⟩ = Σ σ i·ns_seq k (σ i)`; **Теорема (FQN, якорь)**: `ns_sigma_min_three`, [NewtonSchulzSigma.lean:126](Hagi/Theory/NewtonSchulzSigma.lean); `muon_alignment_exact`, [MuonAlignment.lean:104](Hagi/Theory/MuonAlignment.lean); `wide_alignment_exact'`, [WideSVD.lean:306](Hagi/Theory/WideSVD.lean); **Статус**: DERIVED (iters = 3, core.py:1755)
- **Группа**: **v3.5 (O5)**; **Параметр**: descent certificate: `∃ η > 0`, CE строго убывает после `W1 − η·ns_k(Ĝ)`, слой любой формы (батч и один вход); **Теорема (FQN, якорь)**: `muon_step_useful_w1_rect_batch'`, [MuonDescentW1Rect.lean:369](Hagi/Theory/MuonDescentW1Rect.lean); `muon_step_useful_w1_rect'`, [MuonDescentW1Rect.lean:348](Hagi/Theory/MuonDescentW1Rect.lean); **Статус**: BOUNDED (только `∃η`; величина `η` и `cos_lr·0.7` не связаны; посылки — вне kink, `G ≠ 0`)
- **Группа**: **v3.5 (O6)**; **Параметр**: momentum: `⟨G,m⟩ ≥ (1−μ)‖G‖² − μ‖G‖‖m_prev‖` всегда; `≥ ‖G‖²` при `⟨G,m_prev⟩ ≥ ‖G‖²`; Muon с моментом: `⟨G,Xₖ⟩ ≥ ‖m‖_F − ‖G−m‖_F‖Xₖ‖_F`; **Теорема (FQN, якорь)**: `momentum_align_cs`, [MomentumAlign.lean:149](Hagi/Theory/MomentumAlign.lean); `momentum_align_ge_grad`, [MomentumAlign.lean:179](Hagi/Theory/MomentumAlign.lean); `muon_momentum_bound`, [MomentumAlign.lean:419](Hagi/Theory/MomentumAlign.lean); **Статус**: BOUNDED (числа — телеметрия PROPOSAL-muon-guards (e)); μ = 0.85 — HONEST-GAP)

Сборка: `Hagi.Theory.DerivedConfig.optimalConfig_spec` — γ, η, k*, w*
подставлены в теоремы выше без переформулировки (аксиом ≤3).
Holdout/LCB/cosine в структуру не вошли: их теоремы не являются
«значение-оптимум» интервала/вероятности — подстановка потребовала
бы новых statements.
**Muon обновлено (снято):** Muon входит не как value-оптимум, а как
**контракт** с доказанными константами: `ns_sigma_min_three` (σ₃ ≥ 39/40 при
σ₀ ∈ [1/2, 1]), `NewtonSchulzCompose.polar_express_compose_cert` (любое K-шаговое
расписание, в т.ч. 10-шаговое M4 Table 3 при наличии коэффициентов),
`polar_3mm_rect_eq` (3-matmul, прямоугольные матрицы), `muon_momentum_third`
(⟨G, X⟩ ≥ ‖G‖_F/3 при антикогерентном сбросе), `mup_scale_invariance`.
**Малые σ закрыты:** `Hagi.Optimization.Table3Cert.table3_sigma` — 10-шаговое расписание
Table 3 (MiniMax-M4) переводит `σ ∈ [10⁻⁵, 1]` в `[0.99687, 1.002]` (формально,
коэффициенты — точные рациональные). HONEST-GAP малых σ снят.

Вторая сборка (v2): `hagi_master_v35` ([MasterTheoremV3.lean:458](Hagi/Theory/MasterTheoremV3.lean)) —
(1)–(14) машины + (O7) ∧ (O1)–(O6) ОДНОЙ конъюнкцией ((O7) — контракт
`OptimizerPremises` как первая конъюнкта блока); посылки слоя —
контрактом `OptimizerPremises` ([MasterTheoremV3.lean:428](Hagi/Theory/MasterTheoremV3.lean):
`S_batch > 0`, равные маски, вне kink, `G ≠ 0`), прочие — в точности
посылки делегатов (`d ≠ 0`, `0 ≤ μ`, `⟨grad z, m_prev⟩ ≥ ‖grad z‖²`,
`card m ≤ card n`, `σ ∈ [1/2, 1]`, `m ≠ 0`). Ноль новых
доказательств, аксиом 3.

## 2. Рассчитанные константы

Генерируется: `python scripts/derive_config.py` (62 строки: параметр · код ·
выведено · отношение · статус · теорема `File.lean:N`; итог BOUNDED 18 /
DERIVED 22 / HONEST-GAP 16). Здесь — только обозначения и числа, на которые
ссылаются §3–§5.

Обозначения: `ATA/TGC` — машины bench; `A = ‖ḡ‖²`; `denom` — кривизна
направления. Строки `witness` скрипта — числа на toy-входах (x = (1,2),
wo = [[1,0],[0,2],[1,1]]]), не на коде: код не логирует `‖wo‖_F`, `‖x‖₂`.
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
   Уточнение (universal scaling, `linear_decay_varTerm_le` /
   `positive_floor_varTerm_ge`, [LastIterateConvex.lean](../Hagi/Optimization/LastIterateConvex.lean)):
   расписание, затухающее до 0, даёт по last-iterate выпуклого SGD
   varTerm ≤ 2 (O(1/√T) без ln T); любой пол c_min > 0 даёт
   Σ c_min²/(T−1−τ) ≤ 2·varTerm, т.е. проигрыш Ω(ln T). Иными словами,
   eta_min = 0 прав по скорости, акоридор [3/20, 1] — это предмет
   `cosine_sched_bounds`, а не требование к полу: не «ложная тревога»,
   а два разных утверждения о разных расписаниях.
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

- **Параметр**: Adam lr (число); **Чего не хватает**: Теорема для нормированного Adam-шага (`m̂/√v̂`; γ* = 1/S_batch доказана только для `γ·∇`) + измерение (`‖wo‖_F²`, `Σ_t‖x_t‖₂²`, PROPOSAL-smoothness-logging); Adam lr 3e-3 против γ_auto 0.48–0.67 — разные объекты
- **Параметр**: Adam β₁, β₂, eps; **Чего не хватает**: Теорема оптимальности моментов/дисперсии; β₂/warmup — внешнее правило Ma–Yarats `2/(1−β₂)` шагов (в §6)
- **Параметр**: Adam-направление (⟨g, d⟩ > 0 только на первом шаге, клоз 13); **Чего не хватает**: Теорема спуска после первого шага
- **Параметр**: Muon μ = 0.85; **Чего не хватает**: Теорема оптимальности μ + измерение (`⟨G,m1⟩`, `‖G−m1‖_F`); выравнивание и граница drop доказаны (MomentumAlign, v3.5 O4/O6: σ₃ ≥ 39/40)
- **Параметр**: cos_lr·0.7 ↔ γ*; **Чего не хватает**: Теорема (η в O5 — только `∃η`; связь с `1/S_batch` для шага Muon) + измерение (телеметрия §3.2)
- **Параметр**: Фон Нейман (максимум `⟨G, Δ⟩` по шару); **Чего не хватает**: Доказан максимум только на изометриях (O3)
- **Параметр**: kink (relu); **Чего не хватает**: Теорема о шаге через kink + измерение (доля входов на kink)
- **Параметр**: Малые σ (< 1/2); **Чего не хватает**: После 3 итераций нет нижней границы; зависимость от `iters`
- **Параметр**: weight decay λ; **Чего не хватает**: Теорема оптимального λ; механизм — `naive_decay_leak`, горизонт — `decay_lambda_ge` (в §6)
- **Параметр**: batch B; **Чего не хватает**: `amgm_equality` есть; входов Bn, t0, c в коде нет
- **Параметр**: steps / epochs, T_max; **Чего не хватает**: Теорема о длине цикла
- **Параметр**: k_ctx, dim, hidden, seed, init scale; **Чего не хватает**: Теорема о ёмкости/ширине
- **Параметр**: backtrack β, число проб; **Чего не хватает**: Теорема
- **Параметр**: LCB z; **Чего не хватает**: r — свободный параметр теоремы; z не выводится; LCB-проба ≥ 513 при σ̂ = 0.05B, z = 2.4 (код: 128)
- **Параметр**: adapter min gain, ternary grid; **Чего не хватает**: Теорема оптимальности; MIN_GAIN 0.005/0.01 при 4096 окнах — ниже радиуса
- **Параметр**: holdout k; **Чего не хватает**: Таблица чисел не доказана; код `max(256, 2 %·n)` (lm.py:453) ≥ 2× ниже выведенного ≥ 1199 (N = 10)
- **Параметр**: growth probe n; **Чего не хватает**: Формализация `n`
- **Параметр**: growth L (гейт); **Чего не хватает**: Измерение (`S`, не значение CE; не логируется) + теорема certified-stay при такой замене; код подставляет CE (unified.py:400)
- **Параметр**: coverage w; **Чего не хватает**: Измерение (`a`, `c` в коде не измеряются); fixed-cost режим — бери w_max
- **Параметр**: HAGI_ARCH_LAMBDA = 0.02; **Чего не хватает**: Не MDL: цена +10 % параметров по MDL 3.4e-5 nat/байт (`quant_pays_iff`) — в 590× ниже; это бюджет объёма, значение свободно

## 5. Текущий код (unified.py / optimal_lm): константа → формула

σ² = 1.6 — дисперсия CE окна (код, замер ANCHOR_SE_MULT); `radius` —
`Hagi.Probability.PairedGain.radius`, `rootT` — `radius_le_iff_ge_root`;
`n*(ε) = ⌈1/rootT²⌉` — число окон, при котором радиус ≤ ε (вероятность ≥ 1 − α).

- **Константа кода**: `choose_emb_rows2(lam)`; **Значение**: 5e-4 nat/байт; **Вывод**: MDL: `N·CE + 8·ln2·B` — `AnchorGate.mdl_lambda`; **Формула вместо константы**: `λ = 8·ln 2 / N` (N — байт данных): 6.8e-4 при 8 кБ, 1.4e-5 при 400 кБ; **Статус**: DERIVED (λ не свободна)
- **Константа кода**: `EMB_ROWS2_MIN_FRAC` (auto); **Значение**: 0.10; **Вывод**: порог ⇒ цена: `ResidualVQ.auto_rule_is_kstar`; **Формула вместо константы**: θ = λ·b/((1−1/ρ)·c₀); при Fisher-весах кривая немонотонна ⇒ перебор (`sweep_ge_argmin`); **Статус**: DERIVED / заменён свипом
- **Константа кода**: `ADAPTER_MIN_GAIN`; **Значение**: 0.005; **Вывод**: `DecisionRule.floor_as_effective_data`: пол = MDL-цена при `N_eff = 8·ln2·ΔB/floor`; **Формула вместо константы**: ΔB = 384 Б ⇒ N_eff = 425 870 Б — вечные байты адаптера стоят в 183× дороже MDL книги (78 МБ); при 4096 окнах радиус 0.099 решает раньше пола (2b63d81); **Статус**: DERIVED (`DecisionRule.floor_of_horizon`: `T_pay = 2` приёма, de9f7b5 — единственный свободный выбор; пол не активен при текущем радиусе)
- **Константа кода**: `FIBER_MIN_GAIN`; **Значение**: 0.01; **Вывод**: то же; **Формула вместо константы**: n* = 193 272 окон для ε = 0.01; **Статус**: HONEST-GAP в коде
- **Константа кода**: `ADAPTER_VAL_WINDOWS`; **Значение**: 4096; **Вывод**: из требуемого порога; **Формула вместо константы**: `n = n*(ε)`; **Статус**: DERIVED (обратно к MIN_GAIN)
- **Константа кода**: `ANCHOR_SE_MULT`; **Значение**: 4.0; **Вывод**: 4·SE — не EB-гарантия; **Формула вместо константы**: `AnchorGate.anchor_windows_certified`: допуск ε сертифицирован при n ≥ n*(ε); **Статус**: HONEST-GAP: замена на радиус
- **Константа кода**: `ANCHOR_MIN_WINDOWS`; **Значение**: 32; **Вывод**: радиус при 32 окнах 1.5–3.0 nat; **Формула вместо константы**: для ε = 0.25: n* = 463 (Bonf 1) … 978 (Bonf 16); **Статус**: HONEST-GAP в коде (32 ≪ n*)
- **Константа кода**: `WORST_TOL_ROLLBACK`; **Значение**: 0.25 nat; **Вывод**: допуск = бюджет риска шага; **Формула вместо константы**: из `IdealModel.riskLim` (не выведено); **Статус**: HONEST-GAP
- **Константа кода**: `WORST_GATE_BONF`; **Значение**: 16; **Вывод**: Bonferroni по числу доменов; **Формула вместо константы**: `worst_gate_false_rollback_le`: α/n_domains; **Статус**: DERIVED (равен числу доменов)
- **Константа кода**: `OLD_GATE_WINDOWS`; **Значение**: 282 600 (≈ 1 405/домен); **Вывод**: `AnchorGate.window_budget_step`: при ступенчатой цене окон (скачок после ~1 400/домен, c976467) оптимум — `min(n*(ε), n_jump)`; **Формула вместо константы**: с клипом (43) `n*(0.25) = 1 474` ≈ n_jump ⇒ бюджет 1 405 даёт ~0.26 nat при полном сертификате; **Статус**: DERIVED (согласовано)
- **Константа кода**: `QAT_CODED_LAM` (37); **Значение**: 1e-2; **Вывод**: MDL-цена байта на шаг; **Формула вместо константы**: λ·(8·ln2/N)·ΔH; H ≤ 2 бит/вес; **Статус**: BOUNDED: потолок 2-бит мал
- **Константа кода**: `HAGI_SEM_K / LAM / N` (36); **Значение**: 8 / 0.3 / 16; **Вывод**: λ калибруется по точности (SemCache); **Формула вместо константы**: λ_t = λ·max(Δacc, 0)·s; τ = 0.02 — свободна; **Статус**: BOUNDED (τ)
- **Константа кода**: `lr_adam`, `momentum`; **Значение**: 5e-3, 0.9; **Вывод**: `ce_adaptive_curv_le_range_tight`: η* = 1/C*; **Формула вместо константы**: C* = min(κ(R)·Var, R²/8) измеряется кодом (ATA); **Статус**: BOUNDED
- **Константа кода**: `beta2`, `warmup_frac`; **Значение**: 0.999, evolved; **Вывод**: внешнее правило Ma–Yarats (AAAI 2021): linear warmup over `2/(1−β₂)` iterations ⟹ `β₂ ≤ 1 − 2/T` для горизонта `T`; warmup нужен только чтобы допустить η_target > η_stable (Kalra–Barkeshli 2024); **Формула вместо константы**: при T = 60: β₂ ≤ 0.967; измерено (`scripts/ab_beta2_warmup.py`, η = 3e-3): warmup по правилу **вредит** (2.909 vs 2.249 без warmup при β₂ = 0.999), β₂ без warmup почти не влияет (2.249…2.265); **Статус**: BOUNDED (правило внешнее; при малом η warmup не нужен)
- **Константа кода**: `wd` (λ); **Значение**: 1e-4; **Вывод**: `WeightDecayLeak.decay_horizon`, `decay_lambda_ge`: (1−ηλ)^T ≥ 1−Tηλ; **Формула вместо константы**: λ ≥ ρ/(ηT): при T=60, η=3e-3 усадка ≤ 0.2 % — измерено: ‖W‖ 16.17 при λ∈[1e-5,1e-2] (`ab_wd_quant.py`); **Статус**: DERIVED (λ задаётся целью (ρ, T); в горизонте цикла — no-op)
- **Константа кода**: `rms_eps`; **Значение**: 1e-6; **Вывод**: масштабируется d₀/d при росте (`grow_width`); **Формула вместо константы**: `WidthGrowth`; **Статус**: DERIVED (относительная)
- **Константа кода**: `ADMIT_MEM_COST`; **Значение**: 1.0 nat / доля параметров; **Вывод**: `Admission.admissionMargin`, `slot_vs_bytes_price`: цена слота `λ_M·m/M` против MDL `λ_b·4m`; **Формула вместо константы**: `λ_M/(4·λ_b·M)` = 72× при N = 46 МБ, M = 28 778 — слот дороже байтов, т.к. `MAX_BLOCKS = 4` (e045206); **Статус**: DERIVED (выбор цены слота; `slot_price_dominates_bytes` — блок, принятый по слоту, окупает байты)
- **Константа кода**: `BYPASS_BOOST`; **Значение**: 8; **Вывод**: `prob_S_boost`, `boost_for_target`, `boost_nonneg_iff` (BypassBoost.lean): буст β на логитах словаря S даёт P(S) = e^β·Z_S/(e^β·Z_S + Z_{¬S}); **Формула вместо константы**: β* = ln((1−ε)·Z_{¬S}/(ε·Z_S)) под цель P(S) = 1 − ε (ε — целевая уверенность словаря, параметр прикладной, не константа); β* ≥ 0 ⇔ ε·Z_S ≤ (1−ε)·Z_{¬S} — при хорошем словаре буст отрицателен и фиксированная добавка 8 вредит; **Статус**: DERIVED (β*), ε — FREE
- **Константа кода**: `SPIKE_K` / `SPIKE_START`; **Значение**: 3 / 0.8; **Вывод**: `SpikeThreshold`; **Формула вместо константы**: —; **Статус**: HONEST-GAP (0.8)

Итого (20 констант): DERIVED 10 (λ, n, Bonf, θ, OLD_GATE, rms_eps, ADAPTER_MIN_GAIN, ADMIT_MEM_COST, BYPASS_BOOST …),
BOUNDED 4, HONEST-GAP 6. Противоречат радиусу: MIN_GAIN 0.005/0.01 при 4096 окнах и
ANCHOR_MIN_WINDOWS = 32 — пороги ниже шума, допуск на числе окон, где радиус в 6–12 раз больше допуска.

## 6. Ссылки

- STATUS.md: NegativeTransfer, GrowSnap, CoverageReading, NadyaOptimal,
  MuonDescentW1Rect, NewtonSchulzSigma, FirstLayerLipBatch,
  MomentumAlign (шаг вдоль направления, момент `m1`, Muon с моментом),
  MasterTheoremV3 (`hagi_master_v35`, клозы O1–O6), FirstLayerLip
  (`w1CE_lipschitz_param`, `w1CE_descent_lemma`, `w1CE_optimal_step_drop`).
- docs/paper-draft.md: список «доказано vs код» (бенчи GrowSnap,
  auto-LR, coverage).
- docs/PROPOSAL-holdout-size.md (#8), docs/PROPOSAL-certified-warmup.md (#7),
  docs/PROPOSAL-muon-guards.md (#9), docs/PROPOSAL-smoothness-logging.md (#11).

