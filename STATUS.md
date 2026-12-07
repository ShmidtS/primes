# STATUS — доказанные результаты по файлам

Формат: раздел = папка (относительный путь), строка = файл корневого замыкания `Hagi.lean`:
- [File.lean](путь) — что доказано (главная теорема словами, из docstring) — `имя_доказательства`.
Для файлов с несколькими результатами перечислены дополнительные теоремы (вложенные строки).
Всё — без `sorry` (SyntaxGuard), CI `scripts/ci.sh`: BUILD, LAYERLINT, DOCLINT, STATUSLINT,
TRIVIALLINT, DOCANCHORS, AssumptionScan. Вне замыкания: `Hagi/Research/`, `Hagi/Benchmarks/`.
Генерация: `python scripts/gen_status.py` (единственный писатель STATUS.md).

Три уровня: 1. математическая база; 2. условные сертификаты; 3. мосты к HAGI_v2.
Передача в код: `docs/TO-CODE-AGENT-constants.md` (пункты 1–85, применены 71–85).

## Hagi/Architecture/

- [AlignedMerge.lean](Hagi/Architecture/AlignedMerge.lean) — для вещественной матрицы M и вектора w выполняется ⟨M·w, M·w⟩ ≤ ‖M‖²_F · ⟨w, w⟩. — `frobSubord`
  | `merge_jensen_quad`/`merge_energy_le_mean` | **h_emp_merge с G = ¼‖a−b‖² (Йенсен для квадратичной энергии)**: ‖(a+b)/2 − y‖² = ½‖a−y‖² + ½‖b−y‖² − ¼‖a−b‖² ⇒ E merged ≤ Emean; зазор растёт с рассогласованием | proved |
  | `merge_error_le_max`/`merge_error_le_of_both` | **Merger как QuantEvent**: E(merged) ≤ max(E a, E b) ≤ E₀ при обеих ветках ≤ E₀ — биты убывают, CE не растёт; merger окупается сразу (в отличие от widen 14t–14v) | proved |
  | `merge_admissible` | **Допустимость слияния**: при расхождении веток |E_a − E_b| ≤ 2λ_B·dB_m ⇒ E_merged ≤ min(E_a, E_b) + λ_B·dB_m — слияние оптимально при минимальном k, когда экономия бит покрывает расхождение | proved |
  | `merge_gap_budget` | **Бюджет расхождения merger**: |E_a − E_b| ≤ gap₀ + W_forget (Σ w·d, 14m); слияние допустимо при gap₀ + W_forget ≤ 2λ_B·dB_m — ветки из одного домена (w = 0) сливаются раньше, чем из разных | proved |
  | `merge_k_upper` | **Горизонт merger-цикла**: gap(k) ≤ gap₀ + w·k ≤ 2λ_B·dB_m ⇒ k ≤ (2λ_B·dB_m − gap₀)/w — иначе расхождение превысит бюджет и цикл не окупится (останется widen без слияния, 14p) | proved |
  | `branch_gap_contract`/`merge_same_domain_admissible` | **Contraction веток**: на одном домене GD (ημ ≤ 1) даёт gap(k) ≤ (1−ημ)ᵏ·gap₀ → 0 — ветки-клоны сходятся, merger допустим с k=0; цикл имеет смысл только при разных данных/инициализации | proved |
  | `mergeAvg`/`mergeList`/`mergeList_error_le` | **Иерархический merger**: foldl-слияние n веток — ошибка ≤ max ошибок всех веток (индукция по хвосту с 14w), биты экономятся (n−1)·dB_m | proved |
  | `mergeList_skew`/`mergeStepW`/`mergeListW`/`mergeListW_eq_avg` | **Дефект foldl и взвешенный merger**: mergeList [a,b,a] = (3a+b)/4 (веса смещены к последним); mergeListW (бегущее среднее с счётчиком от 1) = равномерное (a+b+c)/3 | proved |
  | `mergeList`/`mergeList_error_le` | **Иерархический merger**: попарное слияние n веток — ошибка ≤ max ошибок всех веток (индукция по списку с 14w), биты экономятся (n−1)·dB_m | proved |
  | `branch_divergence_lyapunov`/`branch_divergence_horizon`/`merge_deadline_from_divergence` | **Расхождение веток по доменам**: d(t) ≤ d₀·e^{λt}; при t ≤ ln(D/(G·d₀))/λ расхождение CE ≤ G·d₀·e^{λt} ≤ D — merger обязан состояться до этого горизонта | proved |
- [CascadeLeak.lean](Hagi/Architecture/CascadeLeak.lean) — The one-sided-isolation caveat witness: whenever the cortex is nontrivial (`0 < c`) there is state noise `n ≠ 0` whose readback `Uᵀ *ᵥ n` is nonzero (take the in-span direction `U *ᵥ Pi.single 0 1`). So the adapter-side isolation `Uᵀ * A_orth = 0` (`fiberSp… — `readback_noise_witness`
- [Configuration.lean](Hagi/Architecture/Configuration.lean) — при N·r < d и d > 0 хранение (N·r)·d параметров строго дешевле d·d. — `config_storage_beats_dense`
- [CortexFiber.lean](Hagi/Architecture/CortexFiber.lean) — из Uᵀ·V = 0 следует ⟨U·z, V·w⟩ = 0. — `fiberCross`
- [FactorRank.lean](Hagi/Architecture/FactorRank.lean) — точное разложение M = W·H с поэлементно неотрицательными W, H; nonnegRank M задаёт наименьшую допустимую внутреннюю размерность. — `nonnegFactorization`, `nonnegRank`
- [FactorizedMerge.lean](Hagi/Architecture/FactorizedMerge.lean) — на конечном непустом множестве, если для каждого i выполнено ‖R_i − (W_i − C)‖ ≤ δ_i, то ‖fullMerge(W) − (C + meanResidual(R))‖ не превосходит среднего. — `factorized_error_bound`
- [GpmBasisMerge.lean](Hagi/Architecture/GpmBasisMerge.lean) — Объединение добавляет span новых: столбец Q — образ базисного вектора. — `hcat_span_new`
- [Heterarchy.lean](Hagi/Architecture/Heterarchy.lean) — обращение доминирования a над b в одном контексте и b над a в другом несовместимо ни с одним RankingConsistent. — `no_global_ranking`, `RankingConsistent`
- [IsoFrobCascade.lean](Hagi/Architecture/IsoFrobCascade.lean) — Comparison: the isotropic cascade energy never exceeds the squared spectral-product gain `cascadeGain S ^ 2` (each layer: `frobSq / d ≤ ‖J‖²`, then product monotonicity). — `isoCascadeEnergy_le_cascadeGain_sq`
- [KernelSelect.lean](Hagi/Architecture/KernelSelect.lean) — **Кандидат с минимальным измеренным временем существует** (конечное непустое множество). — `exists_min_measure`
  | `gainCost`/`kernel_select_gain_cost`/`kernel_select_gain_regret`/`kernel_switch_justified` | **Ядро по min T/Δ**: стоимость единицы выигрыша = wall/gain-per-step; argmin T/Δ минимизирует FLOPs на nat; regret ≤ 2δ при зашумлении; смена ядра оправдана iff T'/T ≤ Δ'/Δ | proved |
  | `merge_cycle_flops_iff` | **Merger-цикл по FLOPs**: (T_a+T_b)/(Δ_a+Δ_b) ≤ T_s/Δ_s ⇔ (T_a+T_b)·Δ_s ≤ T_s·(Δ_a+Δ_b) — специализация веток должна окупать удвоение времени (14r × 14x) | proved |
- [LiveDelta.lean](Hagi/Architecture/LiveDelta.lean) — ранг низкорангового блока Aᵀ·B не превосходит мощности внутреннего индексного типа r. — `block_rank_le`, `Fintype.card`
- [ManifoldHyperConn.lean](Hagi/Architecture/ManifoldHyperConn.lean) — гипотезы в форме посылок: неотрицательные элементы, суммы строк = 1, суммы столбцов = 1; Sinkhorn-балансировка не нужна и не утверждается. — `IsRowStochastic`, `IsDoublyStochastic`
  | `mhcLite`/`mhcLite_doubly_stochastic` | **mHC-lite (многогранник Биркгофа)**: M = Σ α_p·P(σ_p), α = softmax(w) — IsDoublyStochastic точно за один проход, без Sinkhorn-итераций (закрывает внешнюю посылку IsDoublyStochastic конструктивным слоем) | proved |
- [OrthoInjection.lean](Hagi/Architecture/OrthoInjection.lean) — при ортонормальных столбцах U остаток проекции удовлетворяет Uᵀ·(A − U·(Uᵀ·A)) = 0. — `fiberSplitOrtho`, `IsOrthoCol`
- [ResidualSplit.lean](Hagi/Architecture/ResidualSplit.lean) — по определению ResidualGateOn(η, E, C, P) ↔ η·E − C − P > 0. — `residual_gate_two_sided`, `ResidualGateOn`
- [SpaceDecoupling.lean](Hagi/Architecture/SpaceDecoupling.lean) — **Nonzero capacity on R**: a nonzero complement direction v is fixed by P_R, so the R-coordinates genuinely move under such an update. — `spaceDecoupling_capacity`

## Hagi/Audit/

- [Audit.lean](Hagi/Audit/Audit.lean) — **The batch throughput minimum**: T(B) = (1 + B_n/B)(t₀ + cB) ≥ t₀ + c·B_n + 2√(c·B_n·t₀) uniformly over B > 0, with equality exactly at B = B* = √(B_n·t₀/c). — `batch_T_min`

## Hagi/Autonomy/

- [Insight.lean](Hagi/Autonomy/Insight.lean) — если B·x = 0, то (A·B)·x = 0; если дополнительно kl ≤ ⟨dW, F·dW⟩/2 и ⟨dW, F·dW⟩ ≤ 2·eps, то kl ≤ eps. — `tldr_two_tier_safety`
- [ParetoController.lean](Hagi/Autonomy/ParetoController.lean) — при ω_i > 0 для всех координат из dirTau(u, ω, a) > 0 следует u_{a,i} > 0. — `pareto_validity`
- [SupervisorSafety.lean](Hagi/Autonomy/SupervisorSafety.lean) — при положительных A, N, α, b1, b2 и b1 < b2 член capMember(A, b, N, α) строго убывает по b. — `capacity_member_mono`
- [SupervisorViability.lean](Hagi/Autonomy/SupervisorViability.lean) — если список примеров L реализуем некоторой гипотезой из конечного H, то 2^(mistakeCount H L) ≤ |H|. — `halving_mistake_bound`
- [TTTMatrixStability.lean](Hagi/Autonomy/TTTMatrixStability.lean) — **аудит А.5**: TTTStability была только скалярной (`abs W ≤ 1`). Матричная/операторная версия: ttt_clm_product_norm_pow, ttt_clm_bibo, ttt_matrix_bibo (через Matrix.toEuclideanCLM — спектральная норма), ttt_clm_chain_bounded.
- [TTTStability.lean](Hagi/Autonomy/TTTStability.lean) — из ‖W‖ ≤ 1 следует ‖W^T·x‖ ≤ ‖x‖ для любого натурального T. — `ttt_bibo`

## Hagi/Budget/

- [AnytimeCondensation.lean](Hagi/Budget/AnytimeCondensation.lean) — при T > 0, если ни для одного v не существует t < T с μ + u ≤ g(v), то g(v) < μ + u. — `pointwise_upper_band`
- [BatchCap.lean](Hagi/Budget/BatchCap.lean) — при X ≥ 0, c > 0, Y ≥ 0 и Y/c < s точка criticalS(c, Y) минимизирует sfoCost(X, c, Y) по таким s. — `sfo_global_min`
- [BitAlloc.lean](Hagi/Budget/BitAlloc.lean) — из S_k ≤ E_k + δ_k для k ≤ n и E_{k+1} ≤ S_k для k < n следует S_n ≤ E_0 + Σ_{k=0}^{n} δ_k. — `distill_chain_telescoping`
- [BitAllocTermination.lean](Hagi/Budget/BitAllocTermination.lean) — если ошибка строго убывает на каждом соседнем шаге, то она строго убывает между любыми временами m < k. — `error_chain_descends`
- [DesignOpt.lean](Hagi/Budget/DesignOpt.lean) — минимальный спектральный ранг существует: для непустого спектра и ε > 0 множество {r : Σ_{j≥r} σ_j² ≤ ε·Σσ_j²} непусто (r = max+1 даёт пустой хвост), значит r* = min множества определено, даёт бюджет, и всякое r < r* его нарушает; при e 100 = 0 адаптивный NS-бюджет — константа s* = 100. — `spectral_rank_exists`, `spectral_rank_min`
- [ElementQuant.lean](Hagi/Budget/ElementQuant.lean) — если ‖dE − AB‖ = tail, ‖AB − QAB‖ = qerr и tail + qerr < qdirect, то ‖dE − QAB‖ < qdirect. — `factor_quant_go`
- [IsoFrobAlloc.lean](Hagi/Budget/IsoFrobAlloc.lean) — The adapter corollary: instantiating the RankBudget/ WeightedExpAlloc machinery at the cascade-weighted sensitivities `c = isoFrobSensitivity` transports the closed-form optimality: the additive model BECOMES the honest deep-net specialization. — `weightedExpAllocation_isoFrob_optimal`
- [JointCost.lean](Hagi/Budget/JointCost.lean) — при N ≥ 2, h > 0 и 0 ≤ r ≤ h стоимость N·nsIter(h, h) + 3·nsIter(r, N·h) не превосходит nsIter(N·h, N·h). — `nsIter_block_le`
- [MarginalValueKKT.lean](Hagi/Budget/MarginalValueKKT.lean) — **Мост к `WaterFilling.marginalValue_law`** (universe-polymorphic): во внутреннем оптимуме `∑ d j = λ · ∑ c j`, λ = d k / c k. — `shadow_price_law_of_interior`
- [RDAlloc.lean](Hagi/Budget/RDAlloc.lean) — The risk-channel spend is the allocation's total quality cost ∑ εᵢ. — `rd_step_certified_errorSpend`
- [RankBudget.lean](Hagi/Budget/RankBudget.lean) — при c_j > 0, κ_j > 0, λ > 0, равенстве c_j·κ_j·e^(−κ_j·r*_j) = λ·(m_j + n_j) и одинаковой взвешенной стоимости распределений суммарный — `rankResidual_equalized`
- [ResidualVQ.lean](Hagi/Budget/ResidualVQ.lean) — Первая производная — смещение `p − q`: в среднем по данным (когда метка — сдвинутый класс с вероятностью p) первый член обнуляется, остаётся второй порядок. — `hasDerivAt_ceShift_zero`
- [ThermoCondensation.lean](Hagi/Budget/ThermoCondensation.lean) — 1/(k+1)! ≤ 1/k! для натурального k. — `inv_fact_mono`
  | `branchscale_minmax`/`branchscale_attained` | **принцип s_l²·v_l = const замкнут**: нижняя граница B/Σ(1/v_l) достигается равномерным распределением `s_l² = B/(v_l·Σ1/v)` | proved |
- [TokenWeightBias.lean](Hagi/Budget/TokenWeightBias.lean) — при Σ_i T_i > 0 токенно-взвешенное среднее g равно обычному среднему плюс выборочной ковариации T и g, делённой на среднее T. — `token_weight_decomposition`
- [WaterFilling.lean](Hagi/Budget/WaterFilling.lean) — для c_l ≥ 0 и любого натурального B существует натуральное распределение f с Σ_l f_l ≤ B, при котором — `exists_balanced_allocation`
- [WaterFillingClamped.lean](Hagi/Budget/WaterFillingClamped.lean) — теоремы: `waterfilling_bound_clamped`
  | `waterfill_minimax_bound` | **Waterfill r* — минимакс-ремонт забывания (SafeQPRepairEngine)**: F_i(b) = f_i·e^{−κb_i}; при активных f_i e^{−κb*_i} = λ (∃ активный), неактивных b*_i = 0 ∧ f_i ≤ λ ⇒ ∀b с той же суммой ∃i: λ ≤ F_i(b), т.е. max F(b) ≥ λ = max F(b*) | proved |
- [WeightedExpAlloc.lean](Hagi/Budget/WeightedExpAlloc.lean) — на конечном непустом ι при κ_i > 0 и w_i > 0 построенное распределение точно удовлетворяет Σ_i w_i·weightedExpAllocation(c, κ, w, B)_i = B. — `weightedExpAllocation_budget`

## Hagi/Causality/

- [CausalCortexFiber.lean](Hagi/Causality/CausalCortexFiber.lean) — **MDL-правило добавления ребра:** ребро `e` с вкладом в CE `ΔCE = CE(k) − CE(k+1) > 0` добавляется ⇔ `ΔCE ≥ λ·ln d` (стоимость кодирования родителя). Эквивалентно: MDL-цель `CE(k) + λ·C(d,k)` не возрастает. — `mdl_edge_rule`
- [DoExploration.lean](Hagi/Causality/DoExploration.lean) — **Do-exploration доминирует:** наблюдение даёт `0`, вмешательство даёт `ln 2 > 0`. Правило для `GainRenewal`: действие исследования `a` оправдано, когда `I(G; Y | do(a)) − I(G; Y | obs) ≥ cost(a)`; для XOR-конфаундеров разность равна `ln 2`. — `do_beats_obs`
- [HorizonGate.lean](Hagi/Causality/HorizonGate.lean) — **Удвоение бит состояния:** `ε → ε/2` отодвигает горизонт ровно на `ln 2 / λ`. — `horizon_bits_gain`

## Hagi/Cert/

- [Adapters.lean](Hagi/Cert/Adapters.lean) — Risk-polarity slice: if the canonical risk level at the pre-state is the remaining risk `riskTotalLimit - protectedRisk`, then a certified step's nonnegative risk remainder converts into the protected-risk-under-limit bound after spending. — `protectedRisk_le_of_riskRem`
- [CertifiedArgmax.lean](Hagi/Cert/CertifiedArgmax.lean) — Averaged certified selection: assuming every estimate `Ghat a` deviates from `g a` by at most `avgRadius e K`, if the safe candidate `a₀` has `3 * avgRadius e K < g a₀`, then some safe candidate a' satisfies `0 < g a'` and `g a₀ - 2 * avgRadius e K ≤ g a'`. — `certified_gain_select_avg`
- [CommitLog.lean](Hagi/Cert/CommitLog.lean) — Композиция «COMMIT затем ROLLBACK к длине до коммита» возвращает исходный лог. — `commit_rollback_cancel`
- [Core.lean](Hagi/Cert/Core.lean) — метрики системы (objective/risk/budget/task как функции состояния), отдельная структура обязательств шага с floor, и предикат сохранения floors. — `SystemMetrics`, `StepObligations`, `FloorsKept`
- [Empirical.lean](Hagi/Cert/Empirical.lean) — типизированная обёртка эмпирических посылок с полями measuredLaw/tolerance. — `Empirical`
- [EvalBinding.lean](Hagi/Cert/EvalBinding.lean) — The machine-side certified drop differs from the abstract one by at most `2·eps` (both readouts carry the rounding bound). — `EvalBinding`
- [StepGen.lean](Hagi/Cert/StepGen.lean) — Журнальная запись gen-шага: drop-ядро + траты бюджет/риск и δ-канал как телеметрия. Законы потребления остаются в `CertStepGen`. — `CertStepGen`
- [StepRecord.lean](Hagi/Cert/StepRecord.lean) — Телескоп журнала: терминальный objective ≤ начального минус сумма записанных drop'ов — специализация `additive_ledger_telescope`. — `stepRecord_telescope`
- [Telescope.lean](Hagi/Cert/Telescope.lean) — Floor-форма: сумма списаний не превосходит начального уровня, если терминальный уровень неотрицателен (остаток ресурса — явная посылка). — `additive_ledger_telescope_floor`

## Hagi/Challenge/

- [MasterChallengeV3.lean](Hagi/Challenge/MasterChallengeV3.lean) — Comparator-формулировка v3: заключение certified_loop прописано полностью; посылки — только StepCert-цепочка. Доказательство делегирует certified_loop_strict / certified_loop: при расхождении формулировок файл не скомпилируется. — `master_hagi_challenge_v3`
- [MasterChallengeV4Kernel.lean](Hagi/Challenge/MasterChallengeV4Kernel.lean) — Comparator-формулировка v4 (kernel-form): заключение ядерного капстона прописано полностью; посылки — только bounded-цепь ядра. Доказательство делегирует `certified_loop_kernel`; при расхождении формулировок файл не скомпилируется. — `master_hagi_challenge_v4_kernel`

## Hagi/Contracts/

- [AuditLedger.lean](Hagi/Contracts/AuditLedger.lean) — После касания финального теста held-out валидность нарушена: аудит с тронутым финальным тестом больше не является валидным аудитом (flag = false — необходимое условие). — `audit_touch_final_breaks`
- [BatchCEAlignmentBudget.lean](Hagi/Contracts/BatchCEAlignmentBudget.lean) — острая оценка R'²(X, θ, y) ≤ rangeCurvature(X) · A(X, θ, y) на среднюю CE-оценку, без посылок (транзитивность
- [BatchCEBestResidual.lean](Hagi/Contracts/BatchCEBestResidual.lean) — при T > 0 найдётся t ∈ {0, …, T−1}, значение A в котором не превосходит среднего Чезаро за префикс. — `exists_alignment_le_fixedAlignmentCesaro`
- [BatchCEBudgetGuard.lean](Hagi/Contracts/BatchCEBudgetGuard.lean) — острый сертифицированный остаток: 0, если R'²(X, θ, y) = 0; иначе 2·A²/R'². — `batchLogitCertifiedDrop`
- [BatchCEGrowth.lean](Hagi/Contracts/BatchCEGrowth.lean) — значение цели роста на точной последовательности итераций шага роста с карантином не возрастает. — `growthObjective_iteratedQuarantinedGrowStep_antitone`
- [BatchCEStepLogit.lean](Hagi/Contracts/BatchCEStepLogit.lean) — шаг с η' = 4A/R'² (logit-размах) — то же состояние, что и словарный шаг, только поле η меняется: L(θ') < L(θ) строго при R'² > 0; сертификат (floor, риск, бюджет) построен для этого шага; при R'² > 0 шаг η ≤ η'. — `batchCEObjective_batchTrainStepLogit_lt`, `batchTrainStepLogitCert`, `batchTrainStepLogit_ge`; оптимальность η* = A/(2C) в классе мажорант: для любой мажоранты CE(θ−ηu) ≤ CE(θ) − ηA + η²C (C > 0) гарантия падения ηA − η²C ≤ A²/(4C) при любом η, равенство при η = A/(2C), и ηA − η²C = A²/(4C) − C·(η − A/(2C))² — шаг A/C из ранней версии давал нулевую гарантию (Map≠Territory) — `certified_drop_le_A2_4C`, `certified_drop_tight`, `certified_drop_decomposition`
- [BatchCETrajectory.lean](Hagi/Contracts/BatchCETrajectory.lean) — при непустом словаре V сумма сертифицированных снижений по префиксу не превосходит точную разность между начальной CE и CE после T фактических
- [BatchGlobalTelescope.lean](Hagi/Contracts/BatchGlobalTelescope.lean) — «Хороший» раунд i: как только certified drop `dropB i` не превосходит фактического drop по выборке раунда, глобальный objective (среднее loss по q) падает минимум на `dropB i − g`. -/ @[reducible] def roundGood {V : Type} [Fintype V] (q : V → ℝ) (loss… — `certified_rounds_union`
- [BatchRangeBF16Cert.lean](Hagi/Contracts/BatchRangeBF16Cert.lean) — точное значение 2·A²/R'² (R'² — logit-размах батча); по-логитная bf16-ошибка — ПОСЫЛКА, универсального утверждения об
- [BudgetedParetoStepCert.lean](Hagi/Contracts/BudgetedParetoStepCert.lean) — Lift the existing strict arithmetic-mean CE certificate to a genuinely admitted guarded budgeted Pareto successor. The full guard premise excludes its rejected full-state holds; positive range proves a nonempty batch, hence supplies vocabulary nonempty thro… — `budgetedParetoStepCert`
- [BudgetedParetoStepContract.lean](Hagi/Contracts/BudgetedParetoStepContract.lean) — Actual CE decrease, risk increment and resource-budget spend of the real budgeted Pareto step. Only a nonnegative supplied risk increment is needed: the existing cost guard rejects negative or unaffordable cost, and holds legitimately have all three deltas … — `budgetedParetoStepContract`
- [CEStepCertificate.lean](Hagi/Contracts/CEStepCertificate.lean) — фактические параметры после реального trainStep совпадают с параметрами безопасного шага по категориальной CE. — `coreParameters_ceTrainStep`
- [CausalKVCacheCert.lean](Hagi/Contracts/CausalKVCacheCert.lean) — **аудит §5.A.4**: KVCacheCert сертифицирует один фиксированный q (тайлы FlashAttention), не авторегрессию. Честная модель: causalAttn, kvRun (шаг t читает q_t и префикс kvs.take (t+1)), kv_run_prefix (причинность: общий префикс длины T ⇒ одинаковые выводы), kv_storage (t+1 пар = O(t·d_k)), kv_step_work (Σ(t+1) = T(T+1)/2; полный пересчёт — в T раз дороже).
- [ComputeToQuality.lean](Hagi/Contracts/ComputeToQuality.lean) — The anchor total compute: `totalComputeProduct 1 (1/100) 1000 = 100000` — 100 certified steps at 1000 FLOPs of per-step work: 100000 total certified FLOPs to quality (norm_num). — `anchor_total`
- [CurriculumCert.lean](Hagi/Contracts/CurriculumCert.lean) — The anchor, SWAPPED: the order-free accounting gives the SAME number 30 with the phases exchanged — the symmetry of `curriculumTotal_comm` at anchor values (norm_num). Note this is the ACCOUNTING reading only: it does NOT certify the swapped schedule under … — `anchor_total_swap`
  | `curriculum_steps_kkt_lower`/`curriculum_steps_kkt_attained` | **CurriculumScheduler KKT-оптимум**: для F(d) = ΣΔ_i/d_i при Σd = D минимум при d_i ∝ √Δ_i, равен (Σ√Δ_i)²/D (Коши–Буняковский); домен с бо́льшим выигрышем Δ получает √Δ-пропорционально больше шагов — обоснование долей OR-Tools | proved |
  | `curriculum_forget_dual_bound` | **Forgetting-aware curriculum (ККТ с ограничением забывания)**: min ΣΔ_i/d_i при Σd = D, Σw_i d_i ≤ W; для любых λ,μ ≥ 0: F ≥ (Σ√(Δ_i(λ+μw_i)))²/(λD+μW); доли d_i ∝ √(Δ_i/(λ+μw_i)) — домены с большим забыванием получают меньше (μ=0,λ=1 → 14j) | proved |
  | `forget_rate_noise_bound` | **Forgetting probe**: |ŵ − w| ≤ 2ε/D при ошибке probe ≤ ε (Clopper–Pearson 14n) — робастность 14m: Σ w d ≤ W выполнено для истинных w при W ≥ Σ d·ŵ + (2ε/D)·Σd | proved |
- [CurriculumMacro.lean](Hagi/Contracts/CurriculumMacro.lean) — Базовая скорость (без словаря) потребовала бы в `κ` раз больше шагов: `n₂·κ·d₂ ≤ n₂'·d₂` ⇔ `n₂·κ ≤ n₂'`. — `curriculum_macro_steps_count`
- [DataToQuality.lean](Hagi/Contracts/DataToQuality.lean) — numeric anchor: at class size `|ι| = 10`, `δ = 0.05`, accuracy `η = 0.1` (the frontier's γ−ε), the sample-complexity functional is `sampleComplexity 20 0.05 0.1 = log 400 / 0.02 ≈ 299.6` (float, orientation only; log 400, not 200 — the union multiplicity is… — `sample_complexity_anchor_334`
- [DepthExitCert.lean](Hagi/Contracts/DepthExitCert.lean) — Если оценка блока недоступна, при сколь угодно малом m и любом `b > 0` граница `2·L_h·b` неограничена относительно m — эвристика не сертификат. — `margin_exit_unbounded_without_bound`
  | `early_exit_argmax_match` | **DepthExitCert argmax-гарантия**: если ‖z − z'‖∞ ≤ ε (ε ≤ L_h·exitLeak) и gap(z) = z_top1 − z_top2 > 2ε, то argmax z' = top1 — детерминированное совпадение (100% argmax match при 42% выходов) | proved |
- [EMTrajectory.lean](Hagi/Contracts/EMTrajectory.lean) — если все наблюдаемые свидетельства положительны: 0 < evidence(c(t,a,i), y(i)), текущие пары сохраняются (условие hKeep) и носители текущих постериоров включены в
- [GatePipeline.lean](Hagi/Contracts/GatePipeline.lean) — ГЕЙТ-ТЕОРЕМА — пайплайн Python-гейта как он реально используется, в ОДНОМ Lean-модуле (состав: rescale → δ-расписание → union → P(false commit) ≤ δ).
- [GatedCEGradientNorm.lean](Hagi/Contracts/GatedCEGradientNorm.lean) — градиент гейтированного одноцелевого CE равен −gatedDirection; покоординатно он совпадает с gatedResidualTranspose без предположений сверх
- [GatedCEStepCertificate.lean](Hagi/Contracts/GatedCEStepCertificate.lean) — при непустом V и A_gated(X, θ(S), t) > 0 фактический гейтированный trainStep строго уменьшает целевую CE с гейтингом
- [GatedCETrajectory.lean](Hagi/Contracts/GatedCETrajectory.lean) — при непустом V квадрат текущего фиксированного гейтированного выравнивания A_gated для фиксированных входных данных стремится к нулю. — `fixedGatedAlignment_sq_tendsto_zero_uniform`
- [GradientBottleneck.lean](Hagi/Contracts/GradientBottleneck.lean) — Low-rank factor updates span at most `card r` directions: `rank(A * Bᵀ) ≤ card r` for `A : m×r`, `B : n×r`. Same bound as `Hagi.Architecture.block_rank_le` (LiveDelta blocks, `Aᵀ * B` orientation). — `factor_update_rank_le`
- [GradientBottleneckIdentification.lean](Hagi/Contracts/GradientBottleneckIdentification.lean) — **Разряжение посылки `hΔ`** для низкорангового шага: обновление вида `Δ = U·Vᴴ` (Muon/PolarExpress: левый и правый факторы ранга r) имеет `rank Δ ≤ r` независимо от `m, n`. В `gradient_bottleneck_bound_rect_true_tail` посылка `hΔ` выполняется с `k = r` дл… — `lowRank_step_rank`
  | `lowRank_step_rank` | `Δ = U·Vᴴ`, `U : m×r`, `V : n×r` ⇒ `rank Δ ≤ r` (Muon/PolarExpress шаг) | proved |
- [GuardedLogitTrajectory.lean](Hagi/Contracts/GuardedLogitTrajectory.lean) — для фиксированного скалярного защищённого контроллера CE не возрастает и сходится к своей точной нижней грани. — `guardedLogitPath_logitCE_antitone`, `guardedLogitPath_logitCE_tendsto_ciInf`
- [HadamardRotateInvariant.lean](Hagi/Contracts/HadamardRotateInvariant.lean) — для ортогональной H выполнено (X·H)·(Wᵀ·H)ᵀ = X·W — обратный поворот квантованных весов не нужен; норма Фробениуса инвариантна; вариант для любого конечного индекса и вариант Адамара—Сильвестра (точно при 2^k); при повороте только первой стадии ошибка = ошибка без поворота + несогласование X·Q₁ − (X·H)·Q₁·(Wᵀ·H)ᵀ; при повороте обеих стадий согласованно: (X·H)·Ãᵀ = X·(H·Ãᵀ) и W − H·Ãᵀ = H·(Wᵀ·H − Ã)ᵀ. — `rotate_mul_transpose`, `frob_sq_inv`, `rotate_mul_transpose_gen`, `hadamard_rotate_mul_transpose`, `two_stage_error_split`, `two_stage_rot_both`
  | `l1_sq_le_card_l2_sq`/`cohSq`/`hadamard_linf_le_l1`/`cohSq_hadamard_le_of_l1` | **Когерентно-Фишеровский мост (OmniHAGI v2 §Б.3)**: ‖v‖₁² ≤ n‖v‖₂²; ‖Hv‖∞ ≤ c·‖v‖₁ при |H_ij| ≤ c; для нормированного ортогонального Адамара cohSq(Hv) ≤ k, если ‖v‖₁² ≤ k‖v‖₂² — Hadamard выравнивает k-разреженные векторы независимо от n (обоснование cohSq-гейта и отказа от next_pow2) | proved |
- [HadamardSpread.lean](Hagi/Contracts/HadamardSpread.lean) — **`spread_anchor_error`** — the error bound numerically: `H x0 = (√2, √2)` is fully spread, both coordinates in ternary range at s = 1 (saturation energy 0), so `hadamard_ternary_error_bound` instantiates to total error ≤ `2 · (1/2)²` — pure half-step round… — `spread_anchor_error`
- [HadamardTernaryBridge.lean](Hagi/Contracts/HadamardTernaryBridge.lean) — при s > 0, 0 ≤ μ ≤ 1, оценке ‖x‖₂ ≤ s·√(2^k) и посылке μ-некогерентности ‖Hx‖∞ ≤ μ·‖x‖₂/√(2^k) каждая координата ортонормального Адамара-образа
- [IdentityMomentConvergence.lean](Hagi/Contracts/IdentityMomentConvergence.lean) — For a singleton batch this is convergence of the actual prediction for that one supplied example, not for every example of a general dataset. — `fixedBatch_meanPrediction_tendsto_empiricalTarget_batch_one`
- [KVCacheCert.lean](Hagi/Contracts/KVCacheCert.lean) — **Work anchors**: the 3-token stream costs `cachedTotalWork 3 = 1+2+3 = 6` cached reads against `recomputeTotalWork 3 = 1+3+6 = 10` recompute reads — the exact ratio `(3+2)/3 = 10/6` of `kv_work_ratio`. — `anchor_work`
- [LogicChoiceCert.lean](Hagi/Contracts/LogicChoiceCert.lean) — выбор маски как CE-задача — 16 масок решётки Венна суть классы (множество функций {0,1,2,3} → {0,1} конечечно), лог-линейная
- [LogitGrad.lean](Hagi/Contracts/LogitGrad.lean) — строчный носитель логит-градиента CE: ∇_z CE = smax(z)_c,v − N(c,v), где N — суб-вероятностная матрица (one-hot или частоты); обобщает форму ceResidual на произвольные N. — `logitGrad`
- [ObjectiveTrajectory.lean](Hagi/Contracts/ObjectiveTrajectory.lean) — A uniform finite-prefix bound on a nonnegative sequence yields the grouped budget package: the bound itself, summability, vanishing terms, and the total at most the same bound. — `budget4_of_sum_le`
- [QuotientShare.lean](Hagi/Contracts/QuotientShare.lean) — ANF дешевле наивного смешивания при `k ≥ 2`. — `anf_beats_naive`
- [SparseInferenceCert.lean](Hagi/Contracts/SparseInferenceCert.lean) — **Ratio anchor**: `6 = (2/3)·9` — the exact ratio identity instantiated at the anchor (`k/n = 1/3` per pass). — `anchor_ratio`
- [StepCertificate.lean](Hagi/Contracts/StepCertificate.lean) — Минимальное ядро `CertStep` TrainState: точный drop вычислен из энергии перехода и положителен при исходном sufficient-step condition; никакой постулированной smoothness-посылки. — `trainStepMinimalCert`
- [TotalError.lean](Hagi/Contracts/TotalError.lean) — **ε_total for a compressed logit head** (MAIN): stage 1 = low-rank truncation (e_svd; the Frobenius side is `sparse_premise_discharged`), stage 2 = quantization (e_quant), both mapped to output space by the input bound B, then chained through the `L`-… — `logit_head_total_error`
- [TruncatedSVDTail.lean](Hagi/Contracts/TruncatedSVDTail.lean) — **The premise discharged**: under the same SVD premise, the hE hypothesis of `sparse_inference_error` holds with EQUALITY for the constructed approximant — `‖A − A_k‖ = (∑ i, (rectangularTail A k i)²) ^{1/2}`. The premise-form becomes theorem-form for exp… — `sparse_premise_discharged`
- [VilleMonitor.lean](Hagi/Contracts/VilleMonitor.lean) — **The anytime-valid master on the unified premise record** for a `ConcVilleChannel` — level α, filtration, e-process with the supermartingale / nonnegativity / unit-budget premises — the crossing probability is at most α for EVERY horizon n at once. One cit… — `concVilleAnytime`

## Hagi/Core/

- [Ambig.lean](Hagi/Core/Ambig.lean) — lse(v ↦ z_v + c) = lse(z) + c. — `lse_shift`
- [Attention.lean](Hagi/Core/Attention.lean) — при p_i ≥ 0 норма ошибки взвешенного выхода не превосходит Σ_i p_i·‖e_i‖. — `attention_error_damped_sum`
- [BlockDiag.lean](Hagi/Core/BlockDiag.lean) — блок k действия блочно-диагональной матрицы M на стекованный вектор равен M_k, умноженной на соответствующий срез вектора. — `blockDiagonal'_mulVec_apply`
- [Concat.lean](Hagi/Core/Concat.lean) — для непустого k, N ≠ 0 и N семейств логитов lse их поэлементного среднего не превосходит среднего отдельных lse. — `lse_mean_le_mean_lse`
- [DyadTree.lean](Hagi/Core/DyadTree.lean) — `path (rebuild f)` возвращает лист по пути длины ровно k. — `path_rebuild`
- [Element.lean](Hagi/Core/Element.lean) — ранг A·B с внутренним индексным типом r не превосходит мощности r. — `delta_rank_le`
- [ErrorProp.lean](Hagi/Core/ErrorProp.lean) — при α ≥ 0, ‖J_l‖ ≤ α и ‖r_l‖ ≤ ρ норма ошибки после L шагов не превосходит α^L·‖δ₀‖ + (Σ_{i<L} α^i)·ρ. — `propagate_bound`
- [F3Root.lean](Hagi/Core/F3Root.lean) — (vi + u)² − (vj + u)² = (vi² − vj²) + 2·u·(vi − vj). — `root_invariance`
- [FrobOuter.lean](Hagi/Core/FrobOuter.lean) — для ортонормальных семейств u, v квадрат фробениусовой нормы outerSum(s, σ, u, v) равен Σ_{i∈s} (σ_i)². — `frobSq_outerSum`
- [Hadamard.lean](Hagi/Core/Hadamard.lean) — H_k·H_kᵀ = 2^k·1 для вещественной матрицы Адамара H_k. — `hadamardReal_mul_transpose`
- [Kronecker.lean](Hagi/Core/Kronecker.lean) — из Aᴴ·A = 1 и Bᴴ·B = 1 следует (A ⊗ₖ B)ᴴ·(A ⊗ₖ B) = 1. — `conjTranspose_kronecker_mul`
- [Lift.lean](Hagi/Core/Lift.lean) — матрица parentPreservingQ ортогональна, то есть Q·Qᵀ = 1. — `parentPreservingQ_mul_transpose`
- [Merge.lean](Hagi/Core/Merge.lean) — при Q·Qᵀ = 1 выполняется (W·Qᵀ)·(Q·x) = W·x. — `head_prerotation`
- [Mix.lean](Hagi/Core/Mix.lean) — если для каждого b выполнено Σ_a Q_{ab}·W_a = W_b, то смешанные логиты равны обычным логитам. — `mixed_invisible`
- [NonlinearStep0.lean](Hagi/Core/NonlinearStep0.lean) — если каждый поблочный модуль коммутирует со своим гейджем, то поблочный слой удовлетворяет GaugeEquiv. — `perBlock_gauge_equiv`, `PerBlockLayer`, `GaugeEquiv`
- [RealF3Ortho.lean](Hagi/Core/RealF3Ortho.lean) — комплексная матрица DFT-степени k унитарна: D_k·D_kᴴ = 1. — `dftPow_mul_conjTranspose`
- [Ridge.lean](Hagi/Core/Ridge.lean) — при λ ≥ 0 всякое w₀, удовлетворяющее нормальному уравнению риджа для X, y, λ, является глобальным минимизатором ридж-функционала: для любого w выполняется — `ridge_optimal`, `ridgeNormalEq`, `ridge`
- [RoPEMoments.lean](Hagi/Core/RoPEMoments.lean) — при m ≤ n поворотный скор равен ⟨x, rotVec(θ, n − m)·y⟩; при общем сдвиге позиций он сохраняется. — `rope_score_delta`, `rope_translation_shift`
- [RootContrast.lean](Hagi/Core/RootContrast.lean) — суммы (s_j)² по индексам j < r и r ≤ j внутри range m вместе равны полной сумме. — `filter_partition_sum`
- [Select.lean](Hagi/Core/Select.lean) — если newcomer ≤ mean, то (N·mean + newcomer)/(N + 1) ≤ mean. — `meanBound_greedy`

## Hagi/Data/

- [AnfTransform.lean](Hagi/Data/AnfTransform.lean) — Anchor (agreement): three Fin 2 candidates; two are declared for `{0}` with the SAME stencil `x₀` (in range and agreeing at `[true, false]`), the third is out of range. Priority dispatch returns the common value true — the `dispatchPriority_agree_ sound` … — `anfFin2_priority_agree`
- [BoolVenn.lean](Hagi/Data/BoolVenn.lean) — булевозначная решётка Венна для 16 функций двух переменных: маска как таблица истинности; каждая функция Bool → Bool → Bool. — `atomIdx`, `vennBool`, `venn_universal`
- [BytePatch.lean](Hagi/Data/BytePatch.lean) — длина сегмента seg(s, a, b) равна b − a в натуральной арифметике. — `seg_length`
- [DBridge.lean](Hagi/Data/DBridge.lean) — при pW_v ≥ 0 и Σ_v pW_v = 1 квадрат взвешенного среднего d не превосходит взвешенного второго момента. — `dQuad_nonneg`
- [DField.lean](Hagi/Data/DField.lean) — для строго положительных p1, q1, p2, q2 и нормированных p1, p2 KL продуктовых распределений равно KL(p1‖q1) + KL(p2‖q2). — `kl_product`
- [DataMixing.lean](Hagi/Data/DataMixing.lean) — при K ≥ 0 функция ρ ↦ mixingLoss(K, c, ρ) выпукла на всём пространстве пропорций. — `mixing_loss_convex`
- [Distill.lean](Hagi/Data/Distill.lean) — для строго положительных q, p выполняется KL(q‖p) = CE(q, p) − CE(q, q). — `kl_eq_ce_gap`
- [HoldoutPurity.lean](Hagi/Data/HoldoutPurity.lean) — В частности, каждый элемент holdout — элемент хвоста. — `mem_holdout_imp_mem_tail`
- [NandComplete.lean](Hagi/Data/NandComplete.lean) — **Полнота NAND** (при наличии хотя бы одной переменной для констант). — `nand_complete`
- [PACBayes.lean](Hagi/Data/PACBayes.lean) — **The Gibbs variational inequality (roadmap #5, PAC-Bayes core)**: for any posterior weights q and prior weights p on a finite hypothesis class, and any values f, E_q f ≤ KL(q‖p) + ln E_p e^f —the change-of-measure lemma underlying every PAC-Bayes bound. Pr… — `gibbs_variational`
- [ReplaySchedule.lean](Hagi/Data/ReplaySchedule.lean) — Replay + repair ограничивают забывание: `f t ≤ f₀ + p·δ` для всех `t`. — `replay_repair_bounded`
- [ValCoverage.lean](Hagi/Data/ValCoverage.lean) — Существование независимой сетки: для любых n, `k ≥ 1` найдётся `m ≤ 256` с шагом `step ≥ k` и `m·step ≤ n` (окна не перекрываются по `adjacent_disjoint_iff`); непокрытый кусок за последним началом не больше `step + 255` (`step = n/256`, остаток `< 256`). — `windows_exist`
- [ValWindows.lean](Hagi/Data/ValWindows.lean) — Порог независимости для сетки _old_domains_ce_vec: `step = max 1 (n // 256)`, окна независимы ⇔ `256·k ≤ n` (при `k = 64`: `n ≥ 16384` байт). — `indep_threshold`

## Hagi/Deployment/

- [CanaryRamp.lean](Hagi/Deployment/CanaryRamp.lean) — The 3-step numeric anchor: at `T = 2` the standard ramp `w = 0, 1/2, 1` with unit leak constants `L = dR = px = 1` has total exposure `0 + 1/2 + 1 = 3/2` — exactly the `(T+1)/2` law of `canary_ramp_linear_sum` at `T = 2`. — `canary_ramp_anchor_3step`

## Hagi/Dynamics/

- [EndpointContraction.lean](Hagi/Dynamics/EndpointContraction.lean) — при 0 ≤ κ < 1, β ≥ 0 и рекуррентности x(t + 1) ≤ κ·x(t) + β·c(t) выполняется x(T) ≤ κ^T·x(0) + β·Σ_{i<T} κ^i·c(T − 1 − i). — `endpoint_bivariate_bound`, `endpoint_geometric_tail`, `endpoint_depth_budget`, `learning_time_lower_bound` (обёртки `geom_sum_le_inv`/`contraction_limit` над Foundations удалены — используются `Hagi.Foundations.*` напрямую)
- [ProductiveTransition.lean](Hagi/Dynamics/ProductiveTransition.lean) — **Зазор оплачен бюджетом**: суммарный self-shift любого подмножества шагов горизонта не превосходит полного бюджета: сертифицированный порог переносится на сдвинутое распределение только за счёт eps (слагаемое зазора нельзя «спрятать» в статистическую часть… — `shift_paid_from_budget`

## Hagi/Energy/

- [EnergyCoordinateStep.lean](Hagi/Energy/EnergyCoordinateStep.lean) — координатная минимизация как ТОЧНЫЙ KL-сертификат — безопасная дискретная альтернатива Эйлеровым шагам непрерывного потока.
- [EnergyFlow.lean](Hagi/Energy/EnergyFlow.lean) — Corollary: the energy derivative along a CRAM-ODE-satisfying supplied trajectory is nonpositive — the Lyapunov identity in nonincrease form (NOT a convergence claim). — `cram_continuous_energy_nonincreasing`
- [EntropyProduction.lean](Hagi/Energy/EntropyProduction.lean) — при p(x) > 0 и q(x) > 0 выполняется e^(−entropyProduction(p, q, x)) = q(x)/p(x). — `exp_neg_entropyProduction`
- [FreeEnergy.lean](Hagi/Energy/FreeEnergy.lean) — при строго положительных q, p и Σ_v q(v) = 1 выражение Σ_v q(v)·((−τ)·ln(p(v)) + C) + τ·Σ_v q(v)·ln(q(v)) равно τ·KL(q‖p) + C. — `free_energy_gap`
- [Landauer.lean](Hagi/Energy/Landauer.lean) — для положительных нормированных распределений до и после шага (wPre, wPost), cUnit > 0 и посылок cUnit·KL(wPost‖wPre) ≤ dissipation и dissipation ≤ κ·s·quantErr следует — `landauer_sandwich`
- [PairwiseCategorical.lean](Hagi/Energy/PairwiseCategorical.lean) — (E1b) Exact mean-field decomposition: `F(p) = E_{∏p_i}[H] + (1/β) Σ_i Σ_a p i a · log (p i a)` — the free energy is the product-marginal expected energy plus the (negative) entropy surcharge. In Shannon form `F(p) = E_{∏p_i}[H] − (1/β) Σ_i H(p_i)`, `H(p_i) … — `meanfield_decomposition`
- [PoEBound.lean](Hagi/Energy/PoEBound.lean) — для конечных непустого множества переменных V и K, весов w(i) ≥ 0 с суммой 1 и границы R(i) на размах z(i) − Σₗ w(l)·z(l) доказано — `poe_logZ_second_order`
- [PowerEnvelope.lean](Hagi/Energy/PowerEnvelope.lean) — **Uniqueness of the optimum**: equality iff `f = √P_s / √(αC)`. — `opEnergy_eq_two_sqrt_iff`
- [PreNorm.lean](Hagi/Energy/PreNorm.lean) — для вещественных x, b, s при условии перекрёстного зануления x·b = 0 доказано точное (x + s·b)² = x² + s²·b²; общая «независимость ветвей» в утверждение не входит. — `var_recursion`
- [Quantizer.lean](Hagi/Energy/Quantizer.lean) — при Δ > 0 ближайший узел сетки Δ·round(x/Δ) отличается от x не более чем на Δ/2, а повторное квантование не меняет узел. — `gridQ_error`, `gridQ_idem`
- [STEBias.lean](Hagi/Energy/STEBias.lean) — Для Lip-Липшицевой по ℓ₂ потери: `|ℓ(spike) − ℓ(h)| ≤ Lip·√d·V/2` — смещение STE (градиент тождества вместо спайка) не превышает этой величины. — `spike_loss_shift_le`
- [STEStep.lean](Hagi/Energy/STEStep.lean) — для нормированного x ∈ [−1, 1] тернарное округление tern(x) имеет ошибку |x − tern(x)| ≤ 1/2. — `tern_distortion_round`
- [SingleCellDescent.lean](Hagi/Energy/SingleCellDescent.lean) — дискретное одно-клеточное ядро — точная дельта энергии переноса ОДНОЙ клетки.
- [SpikeThreshold.lean](Hagi/Energy/SpikeThreshold.lean) — Адаптивный порог `V = ‖h‖₁/(card·k)`: сохраняется ≥ `1 − 1/(2k)` L1-массы. — `spike_mass_ge_adaptive`
- [Ternary.lean](Hagi/Energy/Ternary.lean) — кодирование пяти тритов в base-3 инъективно; используемое арифметическое условие — 3^5 ≤ 2^8. — `tritEncode_injective`

## Hagi/Ensemble/

- [GapLaw.lean](Hagi/Ensemble/GapLaw.lean) — для строго положительного p с суммой 1 зазор twoGap(p, d) неотрицателен; он равен нулю тогда и только тогда, когда d(u) = c для некоторой константы c. — `twoGap_nonneg`, `twoGap_zero_iff`
- [Hoeffding.lean](Hagi/Ensemble/Hoeffding.lean) — для вероятностного p, M > 0 и условия |d(u) − d(v)| ≤ M доказано twoGap(p, d) ≤ M²/4. — `twoGap_bounded`
- [MergePrice.lean](Hagi/Ensemble/MergePrice.lean) — при M − W(i) = −dev(i) квадратичная модель QuadModel(xs, W, M) точно равна sigmaPrice(xs, dev). — `merge_price_quad`
- [PolicyCompatibility.lean](Hagi/Ensemble/PolicyCompatibility.lean) — если Dmax < Dpolicy, то утверждение «интеграция одобрена» (twoGap, price, Dpolicy, Dmax) ложно независимо от величин twoGap и price. — `integration_rejects_far_teacher`
- [QFormerBridge.lean](Hagi/Ensemble/QFormerBridge.lean) — для неотрицательных весов W(b) с маргиналиями Σ_{b: b(i)=t} W(b) = p при t = true и 1 − p при t = false доказано Σ_b W(b)·puncturedSum(x, b) = p·Σ_i x(i). — `punctured_unbiased`
- [SigmaKernel.lean](Hagi/Ensemble/SigmaKernel.lean) — для Σ = Aᵀ·A доказано ⟨v, Σ·v⟩ = ‖A·v‖²; квадратичная форма равна нулю ровно при A·v = 0. — `quad_form_factorization`, `quad_form_zero_iff`
- [UniformCert.lean](Hagi/Ensemble/UniformCert.lean) — для положительных нормированных w, ограниченных центрированных d(k) и 2·|K|·e^(−2ε²/(b − a)²) < 1 существует v, для которого |d(k)(v)| < ε при всех k. — `two_sided_good_point`

## Hagi/External/

- [Diversity.lean](Hagi/External/Diversity.lean) — **(4) THE MERGE-VS-SCRATCH HEAD-START GAP ( honesty fix: an ALGEBRAIC RESTATEMENT, not merge-vs-scratch theory)**: what the theorem proves is exactly that meanCE < log V ⟹ 0 < log V − meanCE, i.e. the head-start quantity (log V − meanCE) is positive wheneve… — `merge_init_head_start`

## Hagi/External/Flywheel/

- [CoherenceCharacterization.lean](Hagi/External/Flywheel/CoherenceCharacterization.lean) — для любой матрицы N ранга не более 1 доказано ‖A − A₁‖ ≤ ‖A − N‖ (A₁ — усеченный SVD ранга 1) в норме соответствующего операторного инстанса. — `trunc1_spectral_optimal_aux`
- [CourantFischer.lean](Hagi/External/Flywheel/CourantFischer.lean) — для эрмитовой A и k > 0 head-подпространство достигает rayleighInf ≥ λ_{k−1}, а всякое k-мерное ненулевое подпространство имеет rayleighInf ≤ λ_{k−1}. — `courantFischer_maxMin_bounds`
- [EckartYoungLower.lean](Hagi/External/Flywheel/EckartYoungLower.lean) — для любой B с rank B ≤ k доказано Σᵢ σ_{≥k}(A, i)² ≤ ‖A − B‖² (хвост сингулярных значений) — общая нижняя граница Эккарта–Юнга в хвостовой форме, замыкающая. — `eckart_young_lower_bound`
- [FrobeniusNorm.lean](Hagi/External/Flywheel/FrobeniusNorm.lean) — ‖A‖² = Re(trace(Aᴴ·A)); инвариантность нормы при левом умножении на унитарную матрицу. — `frobenius_norm_sq_eq_trace`, `frobenius_norm_unitary_mul`
- [MDLRank.lean](Hagi/External/Flywheel/MDLRank.lean) — при λ·c > 0, k* < n, σ_{k*}² ≤ λ·c и стартовом условии k* = 0 ∨ λ·c < σ_{k*−1}² выбранный k* минимизирует mdlJ(A, λ, c) по всем k. — `mdlJ_first_order`
- [MatrixNormRelations.lean](Hagi/External/Flywheel/MatrixNormRelations.lean) — при непустых внутренних размерностях изменение одного сомножителя имеет точную норму, соответственно ‖B − B'‖·‖C‖ и ‖B‖·‖C − C'‖. — `kronecker_perturbation_single_factor_B
- [NegDiagRank.lean](Hagi/External/Flywheel/NegDiagRank.lean) — если Mᵢᵢ < 0, Mᵢⱼ ≥ 0 при i ≠ j и все строчные суммы строго отрицательны, то ядро M·x тривиально (max-|x| аргумент, самодостаточно). — `neg_diag_pos_off_diag_kernel_trivial`
- [NormSupport.lean](Hagi/External/Flywheel/NormSupport.lean) — для комплексной матрицы A квадрат евклидовой нормы A·x ограничен (ΣᵢΣⱼ‖Aᵢⱼ‖²)·‖x‖²; следствие без квадратов. — `mulVec_eucl_norm_sq_le`, `mulVec_eucl_norm_le`
- [SVD.lean](Hagi/External/Flywheel/SVD.lean) — для непустого конечного индекса и эрмитовой H спектральный радиус и операторная норма равны sup |λ| по собственным значениям. — `hermitian_spectralRadius_eq_sup_abs_eigenvalues`, `l2_opNorm_hermitian_eq_sup_abs_eigenvalues`
- [SpectralNormGap.lean](Hagi/External/Flywheel/SpectralNormGap.lean) — спектральная норма внешнего произведения ограничена ‖u‖·‖v‖. — `outerProduct_spectral_norm_le`
- [TruncatedSVDRank1.lean](Hagi/External/Flywheel/TruncatedSVDRank1.lean) — если rank A ≤ 1 и индекс k имеет k ≥ 1, то сингулярное значение № k матрицы A равно 0. — `singularValues₀_eq_zero_of_rank_le_one`
- [WeylInequality.lean](Hagi/External/Flywheel/WeylInequality.lean) — если rank B ≤ r и i + r < n, сингулярное значение A № (i + r) не превосходит сингулярного значения A + B № i. — `thompson_interlacing`

## Hagi/External/MemT/

- [GDN2.lean](Hagi/External/MemT/GDN2.lean) — Корректность сброса: свежая память (M₀ = 0) на всём горизонте ограничена b·(1−qᵗ)/(1−q) ≤ b/(1−q) — независимая траектория стартует с чистого листа и никогда не превышает потолок инжекции. — `gdn2_reset_bound`
- [GDN2Spectral.lean](Hagi/External/MemT/GDN2Spectral.lean) — **Честное сжатие**: `specNorm ((I − UᵀU) * D) ≤ specNorm D`. — `specNorm_forget_decay_le`
  | `gdn2_forget_nonexpansive`/`gdn2_stationary_bound` | **GDN-2 stability (Multi-Head Associative Memory)**: ‖(I − βkkᵀ)y‖² = ‖y‖² − β(2−β)(k·y)² ≤ ‖y‖² при β ∈ [0,2], ‖k‖=1 ⇒ M_t ≤ αM_{t−1} + β‖v‖; стационарно ‖M_t‖ ≤ B + c/(1−α) (α=0.9: B + 10c) — β < 1.9 корректно | proved |
  | `gdn2_forget_pad_invariant` | **Net2Widen GDN2**: при widen d → d+1 нулём (k' = snoc k 0, y' = snoc y 0) forget-обновление (I − βkkᵀ) на расширенном состоянии = расширенное обновление — widen памяти d_h сохраняет функцию и ‖M‖-оценки | proved |
  | `shrink`/`widen_shrink_roundtrip`/`shrink_forget_commute` | **Net2Shrink обратим**: shrink(snoc k 0) = k точно; forget-обновление коммутирует с shrink при нулевой новой компоненте ключа — rollback widen'а (widen_paid.ok=False, 14p) бесплатен по функции | proved |
  | `lyapunov_error_growth`/`lyapunov_horizon` | **Горизонт Ляпунова**: при ‖δx_{t+1}‖ ≤ e^λ‖δx_t‖ ошибка ≤ ε₀·e^{λt}; точечный прогноз возможен лишь до t ≤ ln(Δ/ε₀)/λ — удвоение бит даёт +ln 2/λ шагов; за горизонтом — только макро-прогноз | proved |

## Hagi/Generalization/

- [ModeState.lean](Hagi/Generalization/ModeState.lean) — If the cone holds at `t = 0` and the hypotheses of `qgen_frontier_bridge` hold at every `t`, then `α/γ * C t ≤ D t` for every `t`. — `qgen_frontier_bridge_invariant`

## Hagi/Geometry/

- [SphericalSimplex.lean](Hagi/Geometry/SphericalSimplex.lean) — ГРАНИЦЫ евклидовой суммы двугранных углов правильного n-симплекса при n ≥ 2: (π/3)·K(n) ≤ S_euc(n) < (π/2)·K(n). — `euclid_sum_bounds`

## Hagi/Growth/

- [CapabilityLocal.lean](Hagi/Growth/CapabilityLocal.lean) — СТРОГОСТЬ: при положительной начальной capability и ненулевом gain на первом шаге рост СТРОГО геометрический (нетривиальный witness привязки). — `capability_strict_first`
- [FiberNecessity.lean](Hagi/Growth/FiberNecessity.lean) — если разделённые задачи обслуживаются своими конфигурациями, отображение конфигураций инъективно на семействе и — `configs_injective_on_separated`, `used_configs_lower_bound`
- [GainRenewal.lean](Hagi/Growth/GainRenewal.lean) — при γ > 0, ρ ≥ 0, равенстве gain-канала по смыслу двух оценок γ·D ≤ G ≤ γ·D и D(t + 1) ≥ ρ·D(t) + inj − ξ доказано ρ·G(t) + γ·(inj − ξ) ≤ G(t + 1). — `gain_renewal_recurrence`
- [GammaDeficit.lean](Hagi/Growth/GammaDeficit.lean) — при α, γ, Cstar > 0, верхнем gain-законе, D ≤ Dbar, gate и существовании момента достижения Cstar ≤ C(t) необходимо α·Cstar ≤ γ·Dbar. — `gamma_min_for_target`
- [Grow.lean](Hagi/Growth/Grow.lean) — точно (N·M + c)/(N + 1) = M − certifiedGain(N, M, c); при c < M certifiedGain даёт положительный прирост и строго меньшую новую границу. — `newBound`, `certifiedGain_positive`
- [IntegrationOrder.lean](Hagi/Growth/IntegrationOrder.lean) — Если `i ∈ s` и `g i < 0`, то `∑ j ∈ s.erase i, g j > ∑ j ∈ s, g j`. — `positive_selection_dominates`
- [InterpretiveGrowth.lean](Hagi/Growth/InterpretiveGrowth.lean) — **Голодание при пассивном доминировании**: если живая масса ограничена (wLive·ρ — весь прирост) и capabilities-траектория диктует gate α·C(t) ≤ G(t) при равномерном приросте G ≤ gMax·wLive, то потолок capability пропорционален живой массе — малая живая доля… — `passive_starves`
- [NoiseDisentangle.lean](Hagi/Growth/NoiseDisentangle.lean) — для ненулевого целого N и попарно ортогональных n(i) с ‖n(i)‖² = σ² среднее имеет квадрат нормы ровно σ²/N. — `orthogonal_noise_averaging`
- [PlasticityLedger.lean](Hagi/Growth/PlasticityLedger.lean) — для конечного семейства распределений P(i), строго положительных P(i)(v) и смеси famMix(P)(v) каждое KL(P(i)‖famMix(P)) ≤ ln(|I|). — `kl_le_log_card`
- [SelfDevelopment.lean](Hagi/Growth/SelfDevelopment.lean) — при наличии безопасного a₀ с G(a₀) > 0 существует безопасный a′ с G(a′) > 0 и G(a₀) ≤ G(a′). — `self_development_find`
- [Thermostat.lean](Hagi/Growth/Thermostat.lean) — при 0 < α < 1, T0 > 0, δ > 0, 0 < θ < 1 и t ≥ ⌈ln(δ/(T0·ln(1/θ)))/log(α)⌉ доказано e^(−δ/(T0·α^t)) ≤ θ. — `thermostat_stop`

## Hagi/Information/

- [BitsBackPerm.lean](Hagi/Information/BitsBackPerm.lean) — Скрытые нейроны взаимозаменяемы: одновременная перестановка столбцов W_down и строк W_up матрицей перестановки P не меняет произведение `W_down·W_up` (`Pᵀ·P = 1`). Поэтому порядок n нейронов скрытого слоя не несёт информации — его можно кодировать b… — `hidden_neurons_permutable`
- [Capacity.lean](Hagi/Information/Capacity.lean) — **Self-signal**: a nonzero deviation has strictly positive self-signal — the linear readout ⟨d, ·⟩ extracts d with strength ‖d‖²: disagreement is not only present but linearly readable. — `devSignal_self`
- [CodedSizeQAT.lean](Hagi/Information/CodedSizeQAT.lean) — Зазор между объёмом фиксированного кода и энтропией — то, что member coded-size минимизирует, но чего экспорт не собирает: `E_fixed − H > 0`, если `H < ℓ`. — `fixed_length_gap`
  | `range_coder_symbol_overhead`/`range_coder_overhead_bound` | **Замыкание fixed_length_gap для энтропийного кодера**: при квантовании |p−q| ≤ ε и q ≥ 1/K избыток длины ≤ εK nat/символ (b=32, K=256: 2.4e-7 nat; 10⁶ символов < 0.4 бита) — зазор собирается, в отличие от фиксированного кода | proved |
- [DAGCompression.lean](Hagi/Information/DAGCompression.lean) — **Макрос окупается ⇔ `T₀ ≥ 1`**: обходной макрос с n позициями и экономией g окупает свою запись в словаре w бит (`w ≤ n·g`) и развёрнутая экономия не меньше единицы (`1 ≤ n·g`) — иначе деление на `max w 1` не даёт `≥ 1`. — `bypassT0_ge_one_iff`
- [LogitBoost.lean](Hagi/Information/LogitBoost.lean) — **Единственность**: любое `β` с массой `1 − ε` равно формуле. — `boost_eq_of_dictMass`
- [LzpExpert.lean](Hagi/Information/LzpExpert.lean) — С верным кандидатом b вероятность смеси не меньше `λ·cf` — выигрыш `−log(λ·cf)` относительно любой контекстной вероятности `p b < λ·cf`. — `lzp_true_ce_lower`
- [MixWeights.lean](Hagi/Information/MixWeights.lean) — Производная суммы по W: `d/dW mixsum(W) = Σ (q_i − p_i)/m_i(W)`. — `mixsum_deriv`
- [MixtureCoding.lean](Hagi/Information/MixtureCoding.lean) — CE смеси предикторов на символе: `-log Σ w_k p_k`. — `mixCE`
  | `sum_ce_ge_mix`/`sum_ce_grad_double_at_equal`/`mix_grad_scale_le_pure`/`bypass_paralysis_factor`/`bypass_paralysis_eta` | **Double CE bias (аудит §4.3.2)**: CE_нейро + CE_симв ≥ CE смеси (p ≤ 1); при равных вероятностях производная суммы ровно вдвое больше ⇒ двойной учёт удваивает эффективный шаг и ломает константу η* теоремы спуска; обратное: шаг, сертифицированный по CE нейрона, безопасен для смеси (W/p_mix ≤ 1/p₁ при p_sym без параметров); анти-теорема парализации Bypass: при превосходстве байпаса η⁻¹ градиент ствола ≤ ((1−α)/α)·η·(1/p₁) → 0 при α → 1 ⇒ нужны раздельные контуры | proved |
- [SemCache.lean](Hagi/Information/SemCache.lean) — Косинусное сходство ключа и всех прошлых воспоминаний сохраняется при росте ширины (дополнение нулями). — `cosSim_zeroPad_invariant`
  | `mix_ce_le_convex`/`semcache_calibration_breakeven` | **SemCache-цикл (OmniHAGI v2 §Б.2)**: −ln mix ≤ (1−λs)·(−ln p) + λs·(−ln q) (вогнутость log); если кэш лучше на Δ по EB-гейту, E[CE_mix] + n·λs·Δ ≤ E[CE_p]; при Δ = 0 вес закрывается сам (λ_t = 0) | proved |
  | `cache_breakeven`/`cache_breakeven_threshold` | **Bypass-кэш окупается**: E[CE] = (1−h)·CE_m + h·CE_k + c ≤ CE_m − (h·Δ − c); при hit-rate h ≥ c/Δ кэш не хуже модели (Δ — EB-гейт преимущество kNN, c — цена lookup); порог h* = c/Δ | proved |
  | `cache_ttl` | **TTL кэша**: CE_m невозрастающая, CE_m T ≤ CE_k + c/h ⇒ ∀t ≥ T h·(CE_m t − CE_k) ≤ c — кэш невыгоден после t* = inf{t : CE_m t ≤ CE_k + c/h} | proved |
- [SoftmaxLipschitz.lean](Hagi/Information/SoftmaxLipschitz.lean) — ℓ₂-следствие: ‖softmax a − softmax b‖₂ ≤ 2·(e^{2·‖a − b‖₂} − 1). — `softDef_l2_lipschitz`
- [SoftmaxTemp.lean](Hagi/Information/SoftmaxTemp.lean) — Вес лучшего из двух соседей с зазором g: `1 − e^{−g/T} < w < 1`. — `top_weight_bounds`

## Hagi/Learning/

- [AdapterBank.lean](Hagi/Learning/AdapterBank.lean) — Тёплый старт с нетронутым `B = 0` — тождество (`adapter_init_identity`): перенос ещё не обученного адаптера безвреден. — `warm_start_zero_harmless`
- [ContinualForgetting.lean](Hagi/Learning/ContinualForgetting.lean) — Допуск на наихудшем домене ограничивает среднее забывание тем же tol. — `forgetGate_imp_mean_le`
- [EpochTradeoff.lean](Hagi/Learning/EpochTradeoff.lean) — Условие остановки: эпоха `E + 1` не окупается, если `lam R₀ ρ (1−ρ)^E ≤ c₁`; после этого цель не убывает. — `stop_condition`
- [FOOF.lean](Hagi/Learning/FOOF.lean) — при обратимости regCov(X, λ) определённый foofW(V, X, λ) удовлетворяет foofW·regCov = V·Xᵀ. — `foof_normal_eq`
- [HRCN.lean](Hagi/Learning/HRCN.lean) — при ненулевом знаменателе сдвиг значений v(s, i) на w(s, i)·b меняет доменный вклад ровно на charProjR(w, b). — `domainTerm_gauge_shift`
- [HadamardProjectors.lean](Hagi/Learning/HadamardProjectors.lean) — charProjR(w, charProjR(w, v)) = charProjR(w, v). — `charProjR_idem`
- [RCDL.lean](Hagi/Learning/RCDL.lean) — для dualW(W0, xs, vs) доказана поточечная формула (W0·q)(i) + Σ_t dotProduct(xs(t), q)·vs(t)(i). — `dual_apply`
- [SoftRouterMix.lean](Hagi/Learning/SoftRouterMix.lean) — Классический выбор `η = √(2·ln K / T)` (T ≥ 1, K ≥ 2) обращает границу `ln K/η + η·T/2` в `√(2·T·ln K)` — регрет MirrorHedge против любого эксперта на его активных раундах (граница, на которую ссылается HagiOptimalV3). — `hedge_eta_sqrt`
- [SpectralBudget.lean](Hagi/Learning/SpectralBudget.lean) — если для каждого w квадрат доменной ошибки не превосходит δ²·‖charProjR(w, v)‖² и δ ≥ 0, то ‖v − Q‖² ≤ δ²·‖v‖² в форме скалярного произведения. — `spectral_budget`
- [TernaryPert.lean](Hagi/Learning/TernaryPert.lean) — для конечной вещественной матрицы E выходная норма ограничена √(frobSq(E))·eunorm(x); основа — скалярное произведение. — `frob_submul`, `cs_dotProduct`
- [ToyTrajectory.lean](Hagi/Learning/ToyTrajectory.lean) — при 0 < η < 2, cost ≤ budget и loss(S, a) > 0 существуют положительный drop и соответствующий сертификат шага. — `honest_step_cert`
- [TrainingTransition.lean](Hagi/Learning/TrainingTransition.lean) — энергия после шага равна taskEnergy(S) − (2η − T·η²)/2·Σ_j taskGrad(S, j)². — `taskStep_identity`

## Hagi/Math/Foundations/

- [Chord.lean](Hagi/Math/Foundations/Chord.lean) — Квадратичная cosh-граница: `log (cosh M) ≤ M ^ 2 / 2`. — `log_cosh_le`
- [ConeTakeoff.lean](Hagi/Math/Foundations/ConeTakeoff.lean) — если γ, k ≥ 0, при t < T выполнен шаг C(t + 1) = C(t) + γ·D(t), а при t ≤ T — конус k·C(t) ≤ D(t), то C0·(1 + γ·k)^T ≤ C(T). — `geometric_growth_from_cone`
- [GrowthBand.lean](Hagi/Math/Foundations/GrowthBand.lean) — при 0 ≤ αmin ≤ αmax и двустороннем шаге (1 + αmin)·C(t) ≤ C(t + 1) ≤ (1 + αmax)·C(t) доказаны обе границы (1 + αmin)^T·C0 ≤ C(T) ≤ (1 + αmax)^T·C0. — `growth_band_iter`
- [Hoeffding.lean](Hagi/Math/Foundations/Hoeffding.lean) — для 0 ≤ θ ≤ 1 и любого s доказано 1 − θ + θ·e^s ≤ e^(θ·s + s²/8). — `bern_mgf_bound`
- [MesoScale.lean](Hagi/Math/Foundations/MesoScale.lean) — для неотрицательных A(ℓ), L(ℓ) с оценками A(ℓ) ≤ a0·ℓ^p, L(ℓ) ≤ L0·ℓ^(−q) и p < q доказано A(ℓ)·L(ℓ) → 0 при ℓ → ∞. — `macro_collapse`
- [Ortho.lean](Hagi/Math/Foundations/Ortho.lean) — для ортонормального семейства v на конечном множестве индексов ι доказано ‖Σᵢ c(i)·v(i)‖² = Σᵢ c(i)²; имеется и вариант по произвольному конечному подмножеству. — `ortho_norm_sq`
- [Potential.lean](Hagi/Math/Foundations/Potential.lean) — при ε_Q ≥ 0 и q − ε_Q ≤ q′ доказано max(0, qTarget − q′) ≤ max(0, qTarget − q) + ε_Q. — `hagiPotential_penalty_drop`
- [QuadEta.lean](Hagi/Math/Foundations/QuadEta.lean) — для quadLossAt(a, w) = ½‖w − a‖² градиентный шаг даёт точное E(w − η∇E) = (1 − η)²·E(w). — `quad_eta_identity`
- [Recurrence.lean](Hagi/Math/Foundations/Recurrence.lean) — при 0 ≤ ρ < 1 и x(t + 1) ≤ ρ·x(t) + c для t < T доказано x(T) ≤ ρ^T·x0 + c·(1 − ρ^T)/(1 − ρ). — `recurrence_upper`
- [StageCalculus.lean](Hagi/Math/Foundations/StageCalculus.lean) — при κ, s ≥ 0, эмпирической норме dnorm ≤ 1/2 и оценке E3 − E2pre ≤ κ·s·dnorm следует E3 − E2pre ≤ κ·s/2. — `compress_stage`
- [Telescope.lean](Hagi/Math/Foundations/Telescope.lean) — если E(t + 1) ≤ E(t) − ε для всех t < k, то E(k) ≤ E0 − k·ε. — `lyapunov_telescope_fin`

## Hagi/Math/Info/

- [InfoCore.lean](Hagi/Math/Info/InfoCore.lean) — A one-hot target and `Hagi.Prelude.softDef` satisfy `Hagi.Prelude.KLSupported`. — `KLSupported_pi_single_softDef`

## Hagi/Model/

- [Adaptive.lean](Hagi/Model/Adaptive.lean) — УРОВЕНЬ 1b: ЛИНЕЙНОСТЬ ВОЗМУЩЕНИЯ ПО α — норма отклонения блока от входа растёт ЛИНЕЙНО по |α| (малые α — малое возмущение; управление глубиной через один скаляр). — `rezero_perturb_bound`
- [AdaptiveChunking.lean](Hagi/Model/AdaptiveChunking.lean) — Every non-first head of the paired route lies exactly on a θ-token. — `theta_of_mem_adjacentHeads_tail`
- [AlignmentRisk.lean](Hagi/Model/AlignmentRisk.lean) — для непустого конечного словаря V, строго положительных нормированных p, q: V → ℝ, c ≥ 0 и односторонней посылки risk ≤ c·(½·Σ_v |p_v − q_v|) даёт (формулировка обрывается в оригинале). — `kl_budget_risk_bound`
- [Attention.lean](Hagi/Model/Attention.lean) — при T ≥ 1, d ≥ 1 и n_kv < n_h отношение стоимостей KV-кэшей равно n_kv/n_h и строго меньше единицы; mla_cache_saving даёт (формулировка обрывается в оригинале). — `gqa_kv_ratio`, `gqa_kv_lt`, `mla_cache_saving`
- [AttentionSpend.lean](Hagi/Model/AttentionSpend.lean) — при положительных T, n, n_h, d: hybridAttnCost(T, w, n_kv, d) / denseAttnCost(T, n, n_h, d) = ((2·w+1)/n)·(n_kv/n_h); при 2·w+1 < n и n_kv < n_h отношение строго (формулировка обрывается в оригинале). — `hybrid_ratio`
- [AttentionTransfer.lean](Hagi/Model/AttentionTransfer.lean) — Strict composed decrease through the attention stack: the certified drop `δ` beats the composed stack leak slack. — `attention_stack_transfer_descent_strict`
- [BYOL.lean](Hagi/Model/BYOL.lean) — для bl(u, v) = 1 − cosS(u, v) при посылке CSCarrier(u, v), то есть |cosS(u, v)| ≤ 1: 0 ≤ bl(u, v) ≤ 2; из cosS(u, v) = 1 следует bl(u, v) = 0. — `bl_bounds`, `bl_zero_at_perfect`
- [BackboneTransfer.lean](Hagi/Model/BackboneTransfer.lean) — Strict composed decrease through the stack: certified drop `δ` beats the stack leak slack. — `resStack_transfer_descent_strict`
- [BatchCEDescent.lean](Hagi/Model/BatchCEDescent.lean) — Мост 55 ↔ 58 для линейных логитов: CE вдоль `θ + η•u` имеет в нуле производную `dirAction X θ t u`; сигнал шага Беннетта `A = −dirAction` — первая производная CE по параметру вдоль u. Логиты линейны ⇒ JVP точен, `direction_fd_error` равно 0. — `hasDerivAt_ce_along`
- [BatchCEDescentFixtures.lean](Hagi/Model/BatchCEDescentFixtures.lean) — A second same-label two-sample probe makes the strict-batch theorem explicitly nonvacuous; it is additional to, not a replacement for, the mixed zero-direction counterexample above. — `sameZeroLabels`
- [BatchCEDescentHalfEta.lean](Hagi/Model/BatchCEDescentHalfEta.lean) — The same updated mean loss remains below the old average linear margin. — `batchLoss_batchDirectionHalfNextParameters_le_margin_sum`
- [BatchCEDescentLogitRange.lean](Hagi/Model/BatchCEDescentLogitRange.lean) — The sharp-range step is never smaller than the engine's step whenever the sharp mean range-square is positive. — `batchLogitSafeStep_ge_batchSafeStep`
- [BatchCEDescentMgdaCode.lean](Hagi/Model/BatchCEDescentMgdaCode.lean) — Instantiation at the canon: weights whose normalized-vertex mixture passes the code's exact stop reproduce `batchGradientMinimizer`. — `batchGradientMinimizer_eq_mgdaCodeDirection_of_stationary`
- [BatchCEDescentResidualNorm.lean](Hagi/Model/BatchCEDescentResidualNorm.lean) — The upper-envelope bound for arithmetic-mean MSE under the exact feature-mass proposal and its actual raw CE gradients. This is only an upper bound for the fixed full-sum vector target, not a local-optimality claim. — `selectedMeanGradientMSE_featureNormSum_le`
- [BatchCEDescentStochastic.lean](Hagi/Model/BatchCEDescentStochastic.lean) — `batchLoss_expectedStochasticStep_featureNormSum_lt`: the dampened step — for `0 < eta` inside the gauge `eta * batchFeatureRangeCoefficient X * V̂ < 8 * ‖m‖^2` (with `V̂ = (∑ |featureNormSum|)^2 / B^2`), the expected loss strictly decreases. The gauge is u… — `batchLoss_expectedStochasticStep_featureNormSum_lt`
- [BlockNorm.lean](Hagi/Model/BlockNorm.lean) — РАВНЫЕ БЛОКИ: если RMS всех блоков равны, глобальная нормализация ТОЧНО совпадает с поблочной — ансамбль сохранён без возмущения (шаг 0 слияния честен). — `equal_blocks_global`
- [CECoupledShortcut.lean](Hagi/Model/CECoupledShortcut.lean) — The actual explicit-shortcut packed payload has a decoded parameter vector with strict actual CE descent on the one-block witness. — `ceQuantWitness_decoded_packedShortcutScales_strict_descent`
- [CEDescent.lean](Hagi/Model/CEDescent.lean) — Explicit ordering control: new residual `1/2` exceeds old `1/8`. — `identityTwoClass_residual_comparison_test`
- [CEExpansion.lean](Hagi/Model/CEExpansion.lean) — новый логит равен ceLogits(X, θ)_v + Z_v·γ; поэтому при γ = 0 CE сохраняется при произвольной новой координате. — `ceLogits_expandedParameters`, `ceOneHot_expandedParameters_zero`
- [CEGlobalConvergence.lean](Hagi/Model/CEGlobalConvergence.lean) — **ENDGAME — geometric convergence for the real ℓ2-regularized log-linear CE head with every analytic premise discharged.** Instantiates `ce_global_convergence_reg` with `fstar := ceReg θstar`, where `θstar` is supplied by `ceReg_attains` (attainment gives B… — `ce_global_convergence_reg_closed`
- [CEGradient.lean](Hagi/Model/CEGradient.lean) — производная CE по направлению h равна Σ_v (softmax(Xθ)_v − [v = t])·(Xh)_v: сумма по словарю из остатка softmax, умноженного на сдвиг логитов; направление спуска — антипараллельный транспонированный остаток. — `fderiv_ceOneHot_mulVec`
- [CEGroupedScale.lean](Hagi/Model/CEGroupedScale.lean) — Executable total: the separable certificate bound holds verbatim for the exec selector. — `selectedGroupScalesExec_total_le`
- [CEGroupedScalePattern.lean](Hagi/Model/CEGroupedScalePattern.lean) — **Число различных паттернов на любом конечном множестве положительных шкал не превосходит `n + 1`**: разные паттерны дают разные опоры, а опоры образуют цепь по включению, в которой разные множества имеют разные мощности из `{0, …, n}`. — `pattern_card_le`
- [CEHeldout.lean](Hagi/Model/CEHeldout.lean) — Delta-oriented raw-CE lower confidence after sample-adaptive selection inside the fixed decoded codebook. The raw sample budget accounts for the full factor `2 * 61965 ^ G`; the good event is exactly the parent raw-selected event, with no further rescaling … — `codebook_raw_selected_population_mean_gap_lower_confidence_delta`
- [CEJacobianMajorizer.lean](Hagi/Model/CEJacobianMajorizer.lean) — Пакетная версия (certified_step HAGI_v2): одна сеть `f : E → (b, v) ↦ логит`, общий остаток в sup-норме `‖f(θ+ηd) − fθ − ηJd‖∞ ≤ ρ·(η‖d‖)²`, общий размах `R` линейного сдвига по всем примерам. Тогда Σ_b CE_b(θ+ηd) ≤ Σ_b CE_b(θ) − η·A + η²·(B·R²/8 + 2B·ρ·‖d‖… — `batch_line_majorize_remainder_endpoint`
- [CEJointScale.lean](Hagi/Model/CEJointScale.lean) — The coupled score of the frozen coupled selection is at most the coupled score of any complete alternative; derived through the interface's domination lemma over the full assignment space. — `joint_scale_choice_le`
- [CEMarginPL.lean](Hagi/Model/CEMarginPL.lean) — The multiclass warm-start anchor: a realized margin `γ ≤ a*θstar` bounds the gap-head loss by `log (1+c·e^{−γ})` (which is in turn at most `c·e^{−γ}` by `log (1+w) ≤ w`, not stated here) — the margin anchor of V-class form. — `margin_anchor_multiclass`
- [CEMarkovConfidence.lean](Hagi/Model/CEMarkovConfidence.lean) — On the guarded prefix event, a strict observed raw gap gives a strict conditional-mean gap for the explicitly selected bounded prefix. — `raw_bank_selected_prefix_conditional_ce_gap_pos_of_good`
- [CEModel.lean](Hagi/Model/CEModel.lean) — Interface corollary (proof: the generic `strictDescent`): strict batch CE descent of `Model.BatchCEDescent` at the common safe step. — `batchCE_strictDescent`
- [CEPadding.lean](Hagi/Model/CEPadding.lean) — для любого d: d ≤ paddedDimension(d), paddedLogicalBits(d) = 16·((d+4)/5); unpadVector(padVector(w)) = w. — `paddedDimension`, `paddedLogicalBits`, `unpadVector`, `padVector`
- [CEQuantized.lean](Hagi/Model/CEQuantized.lean) — на непустом конечном словаре V: если |z_v − y_v| ≤ r для всех v, то CE(t, z) ≤ CE(t, y) + 2·r. — `ceOneHot_le_of_abs_sub_le`
- [CEStorageBound.lean](Hagi/Model/CEStorageBound.lean) — |JointCode(G)| ≤ 2^(groupPayloadBits(G)); та же граница для log₂ |JointCode(G)|. — `card_jointCode_le_payload`, `log_card_jointCode_le_payload`
- [CertifiedTransition.lean](Hagi/Model/CertifiedTransition.lean) — при gap ≥ 0, η ≥ 0 и κ·s < 2·growGain (поля входа u и eff) сертификат строится для конкретной пары: состояние S типа GrowthState(X) и шаг advance(S, u). — `certifiedTransition_of_advance`
- [ComputeOptimal.lean](Hagi/Model/ComputeOptimal.lean) — при A, B, C > 0 оптимум N* = √(A·C/B) > 0, и chinchillaLoss(A, B, C, N*) = 2·√(A·B/C); также глобальная нижняя граница этого значения для (формулировка обрывается в оригинале). — `chinchilla_optimum`
- [ConsolidationMirror.lean](Hagi/Model/ConsolidationMirror.lean) — на непустом конечном V, при T > 0 и строго положительном нормированном ρ₀: прирост равен разности потерь приора и шага Гиббса. — `grow_gain_from_mirror`
- [CycleCertificate.lean](Hagi/Model/CycleCertificate.lean) — один сертификат за T шагов для траекторий C, Φ, B даёт: C(T) = C(0) + Σ gain, Φ(T) ≤ Φ(0) − Σ drop + Σ risk, B(T) = B(0) − Σ spend. — `cycle_certificate_composition`
- [DiffAttention.lean](Hagi/Model/DiffAttention.lean) — softmax(x + c) = softmax(x): общий аддитивный сдвиг логитов не меняет softmax-веса. — `sm_shift`
- [DistillCert.lean](Hagi/Model/DistillCert.lean) — на векторах длины n: при δ > 0, lip ≥ 0, 0 ≤ dist2 ≤ dbound и dist2² = Σ(teacher − student)²: Σ(quantStudent − student)² ≤ n·(δ/2)². — `quant_L2`
- [FastArch3Transfer.lean](Hagi/Model/FastArch3Transfer.lean) — The head CE at the identity logit map and fixed label is `2`-Lipschitz on the Euclidean carrier — the honest readout constant `Lc = 2` (the sup-norm estimate at `r = ‖x − y‖`). — `fastarch3_head_Lc`
- [GDNBridge.lean](Hagi/Model/GDNBridge.lean) — one-hot обновление Gated DeltaNet равно colInterp(S, i, v, g, β): записываемый столбец интерполируется между затухшим состоянием и v с коэффициентом β. — `gdn_onehot_interp`
- [GDNContraction.lean](Hagi/Model/GDNContraction.lean) — **Сходимость**: при `β ∈ (0,2)` итерированная запись сходится к v (ошибка → 0). — `gdn_beta_converges`
- [GDNMultikey.lean](Hagi/Model/GDNMultikey.lean) — **аудит §5.A.5**: gdn_beta_contrac — **аудит §5.A.5**: gdn_beta_contraction только для ‖k‖ = 1. Для произвольного k: rank1_norm_sq (‖x − βk(kᵀx)‖² = ‖x‖² − (2β − β²‖k‖²)(kᵀx)²), rank1_nonexpansive_of_le_two (0 ≤ β‖k‖² ≤ 2 ⇒ не расширяет; при k = 0 — тождествен), rank1_expands_of_large (β‖k‖² > 2 ⇒ расширяет на k — взрыв GDN_BETA2). TO-CODE 73.
  | `rank1_proj_residual` | `β = 1/‖k‖²`: `‖res‖² = ‖x‖² − (kᵀx)²/‖k‖²` (проекция на `k^⊥`) | proved |
  | `rank1_proj_min` | `β = 1/‖k‖²` минимизирует `‖res(β)‖²` (разность `≥ 0`) | proved |
- [GDNTransfer.lean](Hagi/Model/GDNTransfer.lean) — Strict composed decrease through the hybrid stack: the certified drop `δ` beats the composed hybrid leak slack. — `hybrid_stack_transfer_descent_strict`
- [GatedCEDescent.lean](Hagi/Model/GatedCEDescent.lean) — The feature-only curvature bound is strictly positive, including at zero features and in dimension zero. — `gatedCurvatureUniformBound_pos`
- [Generative.lean](Hagi/Model/Generative.lean) — DDPM: ᾱ задаётся рекуррентностью произведения. При 0 ≤ β_i ≤ 1 последовательность ᾱ не возрастает; если 0 < b < 1 и b ≤ β_i ≤ 1, даётся экспоненциальная граница (формулировка обрывается в оригинале). — `alphaBar_succ`, `alphaBar_mono`, `alphaBar_exp_bound`
- [GraphTikhonov.lean](Hagi/Model/GraphTikhonov.lean) — Радиус локализации не зависит от масштаба: для любого a носитель `polyFilter a K L` лежит в K-хоп окрестности (следствие `polyFilter_support`). — `polyFilter_radius`
  | `lap_quad` | для симметричного W: `vᵀLv = (Σ_ij W_ij (v_i−v_j)²)/2` (форма Дирихле) | proved |
  | `lap_psd` | `W ≥ 0` ⇒ `vᵀLv ≥ 0` | proved |
  | `tikhonov_lower` | `γ ≥ 0` ⇒ `‖v‖² ≤ vᵀ(I + γL)v` (фильтр `(I+γL)⁻¹` не усиливает) | proved |
  | `schrodinger_psd` | обобщённый лапласиан `L + diag V`, `V ≥ 0` ⇒ PSD | proved |
  | `schrodinger_lower` | `V ≥ vmin` ⇒ `vmin·‖v‖² ≤ vᵀ(L+diag V)v` (потенциал `bits − λπ`, MDLPruneRank) | proved |
  | `pow_support_path` | `(L^k) i j ≠ 0` ⇒ путь длины k по рёбрам-носителю (K-хоп локализация, Shuman III-A2) | proved |
  | `sq_support_two_hop` | `L^2 i j ≠ 0` ⇒ `∃ m, E i m ∧ E m j` | proved |
  | `polyFilter_support` | SGWT: `polyFilter a K L i j ≠ 0` ⇒ `∃ k ≤ K, graphPath E k i j` (радиус K не зависит от масштаба) | proved |
  | `polyFilter_radius` | два масштаба `a, b` одного порядка K локализованы одинаково | proved |
- [Grokfast.lean](Hagi/Model/Grokfast.lean) — g = gLow + gHigh; усиленное направление переписывается как (1+λ)·gLow + gHigh. — `decompose`, `amp_recompose`
- [HNet.lean](Hagi/Model/HNet.lean) — **Субквадратичный латентный миксер (суперпозиционная свёртка `H(x)·V(x) mod x^u`): стоимость `C(u) = a·T²/u + b·u·L` при `u = T/r` чанках и `L = log₂ u` имеет нижнюю границу AM-GM `2·√(ab)·T·√L` — почти линейная по `T` (вместо `Θ(T^{4/3})` в `hnet_cost_floo… — `amgm2`
- [HNet2.lean](Hagi/Model/HNet2.lean) — УСЛОВИЕ ВЫИГРЫША: если сжатая главная сеть с накладными расходами внешних стадий строго дешевле dense-эталона при ЛИНЕЙНОЙ цене главной стадии, то двухстадийная иерархия строго дешевле и при квадратичной цене (квадрат сжатой длины не дороже самой сжатой дли… — `hier2_beats_dense`
- [HNetD.lean](Hagi/Model/HNetD.lean) — D-уровневая иерархия (п.6.2 разбора arXiv:2603.20396)
  | `hierDFlops`/`two_stage_cheaper`/`hierDFlops_two_stage` | **HNet2 two-stage**: FLOPs стадии = узлы × stride; для r = r₁r₂, r₁,r₂ ≥ 2 стоимость T(r₁ + r₂/r₁) ≤ T·r₁r₂ (r₁=r₂=4: 5T vs 16T, 3.2×) при том же receptive field | proved |
- [HypothesisCompetition.lean](Hagi/Model/HypothesisCompetition.lean) — Энтропийная граница: шаноновская энтропия DHC-весов выбора не превышает `log K` — следствие HAGI-гиббсовской леммы `kl_nonneg`, применённой к распределению весов и равномерному. — `dhcWeights_ent_le_logK`
- [KronReduction.lean](Hagi/Model/KronReduction.lean) — **Редукция Крона**: если блочный лапласиан `[A B; C D]` PSD и `D` обратима, то Schur-дополнение `S = A − B D⁻¹ C` PSD — огрубление графа сохраняет форму Дирихле. — `schur_psd`
  | `fromBlocks_quad` | `vᵀ M v` для `fromBlocks A B C D` = `x₁ᵀ(A x₁ + B x₂) + x₂ᵀ(C x₁ + D x₂)` | proved |
  | `schur_psd` | M PSD, `D` обратима ⇒ `A − B D⁻¹ C` PSD (завершение квадрата, `y* = −D⁻¹Cx`) | proved |
- [LMCompose.lean](Hagi/Model/LMCompose.lean) — (d) Certified-голова: при ФИКСИРОВАННОМ trunk (вход x, позиция t) безопасный шаг `ceNextParameters` / `safeStepSize` строго уменьшает one-hot CE LM — буквально `ceOneHot_safeStep_lt` на признаках trunk. Trunk произволен (arbitrary trunk + certified head): е… — `lm_head_safeStep_lt`
- [LabelSmoothing.lean](Hagi/Model/LabelSmoothing.lean) — при ε ≥ 0 на непустом конечном словаре K: |lsTarget(q, ε)_i − q_i| = ε·|q_i − 1/|K||; для нормированной неотрицательной q ограничивает (формулировка обрывается в оригинале). — `ls_pointwise_dist`, `ls_l1_bound`
- [LayerNorm.lean](Hagi/Model/LayerNorm.lean) — LayerNorm инвариантен к масштабу: lnVec(c·x) = lnVec(x) при c > 0. — `ln_scale_invariant`
- [LogitPSV.lean](Hagi/Model/LogitPSV.lean) — для непустого конечного k и строго положительных весов p с суммой 1: 0 ≤ twoGap(p, biasedScore(base, σ) ∘ ε). — `logitPSV_gap_nonneg`
- [Losses.lean](Hagi/Model/Losses.lean) — Антимонотонность по негатив-расстоянию: дальше негатив — меньше лосс. — `tl_mono_neg`
- [MSA2Hierarchical.lean](Hagi/Model/MSA2Hierarchical.lean) — **Иерархия строго дешевле**, если `r₂ ≥ 2`, `s > 0` и `r₂² · s < N / w`. — `hier_indexer_lt_flat`
- [MSA2TreeOptimal.lean](Hagi/Model/MSA2TreeOptimal.lean) — **аудит §5.A.5 + ShmidtS-аудит**: оптимум 2-уровневого индексатора hier2_optimal (min = 2√(K₀ s)), hier2_optimal_value (r₂* = √(K₀/s)); beam-модель L-уровневого дерева beamKeys = K₀/r^L + L·s·r (прежняя Σr^i давала Θ(K₀) — в 21× хуже), beamKeys_at_full_depth, beamKeys_log (s(1 + r·log_r(K₀/s)) — логарифм по K₀; якорь 116 при K₀=65536).
  | `beamKeys_optimal_L2` | **MSA2-Tree r*=e / r=3 (аудит §4.1.5)**: K₀/r² + 2·s·r ≥ 3·(K₀·s²)^{1/3} (AM–GM, Fin 3), равенство при r* = (K₀/s)^{1/3}; для лог-члена 2·ln r оптимум r = e, целое r = 3 — ближайшее вниз (ln 3 > 1) | proved |
  | `ivf_scan_double_count`/`ivf_exists_cluster_recall` | **IVF recall (3-means MIPS)**: double-counting Σ_c |{q : c ∈ scanned q}| = nprobe·|Q| ⇒ ∃ кластер с долей сканирующих запросов ≥ nprobe/C; worst-case кластер может быть 0 ⇒ для C=3 нужен nprobe=3 либо MIPS-консистентность центроидов | proved |
  | `obs_mutual_zero`/`do_mutual_log_two`/`do_beats_obs` | **Do-exploration**: XOR-механизм Y = X₁⊕X₂ — I(X₁;Y)=0 при наблюдении, I(X₂;Y)=ln 2 после do(X₁:=a) ⇒ GainRenewal учитывает I(G;Y|do(a)) − I(G;Y|obs) ≥ cost(a) | proved |
  | `mdlCost_dense`/`fiber_saving_nonneg`/`mdl_edge_rule` | **CausalCortexFiber**: MDL-стоимость структуры (d+k)·ln d; плотный DAG (d+d(d−1)/2)·ln d; фибр с k рёбрами экономит (d(d−1)/2−k)·ln d ≥ 0; ребро добавляется ⇔ ΔCE ≥ λ·ln d | proved |
  | `horizon_gate_valid`/`horizon_gate_skip_faster`/`horizon_bits_gain` | **HorizonGate**: t*_k = ln(Δ/ε_k)/λ_k; gate = первый масштаб с t ≤ t*_k ⇒ δ_k t ≤ Δ; масштаб с t* < t даёт границу > Δ; ε→ε/2 сдвигает горизонт на ln2/λ | proved |
- [MachineBridge.lean](Hagi/Model/MachineBridge.lean) — END-TO-END: машинный цикл в размерности n даёт ФАКТИЧЕСКИЙ спад энергии состояния обучения. Все величины — вычисленные функции весов; леджер сжатия — `compress_energy_ledger`; мост параметров — `machine_param_bridge`. Строгость (hstrict): погрешность шаг+кв… — `machine_actual_descent_n`
- [MambaSSM.lean](Hagi/Model/MambaSSM.lean) — при c > 0, κ > 0 и κ < T: c·T·κ < c·T·T. — `ssm_linear_cost_lt`
- [MeasuredEffects.lean](Hagi/Model/MeasuredEffects.lean) — для MS, содержащего способность, бюджет и типизированные эффекты: эффекты шага отождествляются с measure(S, batch), а trainStep_budget_balance даёт (формулировка обрывается в оригинале). — `trainStep_measured`, `trainStep_budget_balance`
- [MeasurementCert.lean](Hagi/Model/MeasurementCert.lean) — если в измерении claimed ∈ [measured − δ, measured + δ] и δ < measured, то claimed > 0. — `claimed_pos_of_signal`
- [Memory.lean](Hagi/Model/Memory.lean) — для вещественных m, n с m·n > 0: wtParams(m, n) < untiedParams(m, n). — `wt_saving`
- [Mixup.lean](Hagi/Model/Mixup.lean) — при 0 ≤ λ ≤ 1 и двух неотрицательных нормированных y₁, y₂: K → ℝ смесь также неотрицательна и нормирована. — `mixLabel_dist`
- [ModeConnectivity.lean](Hagi/Model/ModeConnectivity.lean) — для квадратичной энергии energy(a, ·) на векторах длины n и 0 ≤ λ ≤ 1 энергия линейного пути ограничена величиной max(energy(a, w₁), energy(a, w₂)). — `linear_no_barrier`
- [ModelSoup.lean](Hagi/Model/ModelSoup.lean) — на непустом конечном K при w_i ≥ 0, Σw = 1 и c ≤ x_i ≤ d: c ≤ soup(w, x) ≤ d. — `soup_mem`
- [ModernHopfield.lean](Hagi/Model/ModernHopfield.lean) — при Δ ≥ 0 и разделении s_{i*} ≥ s_i + Δ для всех i ≠ i*: softmax-вес лучшего паттерна не менее 1/(1 + (K−1)·e^(−Δ)). — `hopfield_concentration`
- [MuPScaling.lean](Hagi/Model/MuPScaling.lean) — при η ≥ 0, c ≥ 0 и строчных нормах ≤ c абсолютное обновление каждого выхода не превышает η·c·√(Σ_j x_j²) без множителя ширины. — `muP_width_invariant`
- [NeuralComputer.lean](Hagi/Model/NeuralComputer.lean) — для состояния S типа NCState и входа u типа NCInput сохраняются (не меняются шагом) соответственно параметры CPU и тритарная база. — `nc_cpu_frozen`, `nc_base_frozen`
- [NonlinearCE.lean](Hagi/Model/NonlinearCE.lean) — Strict actual CE decrease for the tanh head at the general nonlinear safe step; no claim that the true drop is optimal. — `ceOneHot_tanhHead_safeStep_lt`
- [NormAct.lean](Hagi/Model/NormAct.lean) — PreNorm: шаг ограничен суммой норм; при ‖fs(t)‖ ≤ B: ‖x_L‖ ≤ ‖x₀‖ + L·B. — `preNorm_step_bound`, `preNorm_depth_bound`
- [OrbitInvariant.lean](Hagi/Model/OrbitInvariant.lean) — Двухслойная функция потерь на любой точке одинакова вдоль орбиты. — `loss_invariant`
- [Perceiver.lean](Hagi/Model/Perceiver.lean) — при n ≥ 1 и 2·m ≤ n: perceiverCost(n, m) / attnCost(n) < 1. — `perceiver_cost_ratio_lt`
- [QuantizedAdvance.lean](Hagi/Model/QuantizedAdvance.lean) — для состояния S типа GrowthState(X): (advanceQ(S, u, q)).params = q(S.params − η • d), где η и d — поля stepDir входа u. — `advanceQ_quantized`
- [RL.lean](Hagi/Model/RL.lean) — УРОВЕНЬ 2 No31: предпочтение монотонно по награде — p(y1 > y2) > 1/2 ⟺ r1 > r2 (Bradley-Terry link корректно кодирует порядок наград). — `bt_pref_iff`
- [RMSNorm.lean](Hagi/Model/RMSNorm.lean) — RMSNorm инвариантен к масштабу: rnVec(c·x) = rnVec(x) при c > 0. — `rn_scale_invariant`
  | `padWiden`/`rnEpsVec`/`ms_padWiden`/`rnEps_padWiden_invariant` | **Net2Widen rms_eps (OmniHAGI v2 §А.6)**: ms(padWiden x) = (d₀/d₁)·ms x; RMSNorm с ε-полом инвариантен при widen ⇔ ε' = ε·d₀/d₁ и g' = g·√(d₀/d₁) — иначе логиты сдвигаются на √(d₁/d₀) | proved |
- [RMSNormTransfer.lean](Hagi/Model/RMSNormTransfer.lean) — Strict variant of the ε-discharged stack theorem. — `attention_stack_transfer_rmsnorm_eps_strict`
- [RVCore.lean](Hagi/Model/RVCore.lean) — 32-битное сложение слов: (a.toNat + b.toNat) mod 2³²; разность оборачивается по тому же модулю; побитовое И. — `wordAdd_spec`, `wordSub_spec`, `wordAnd_spec`
- [RamProtocol.lean](Hagi/Model/RamProtocol.lean) — ВЫБОР НЕ МЕНЯЕТ ПАМЯТЬ: любые два допущенных доступа по ТОМУ ЖЕ sel дают одно значение — val зависит только от состояния и sel (selection чист: `ramAccess` не пишет, в согласии с изоляцией записей). — `ram_access_selection_free`
- [ReferenceMachine.lean](Hagi/Model/ReferenceMachine.lean) — для a, w: Fin n → ℝ: energy(a, jointStep(a, w, η)) = (1−η)²·energy(a, w); при 0 < η < 2 и a ≠ w спад строгий. — `jointStep_energy`, `jointStep_energy_decrease`
- [Residual.lean](Hagi/Model/Residual.lean) — для нормированного X, ‖f(t, x)‖ ≤ ε и ε ≥ 0: ‖resStream(f, x₀, T) − x₀‖ ≤ T·ε. — `res_bounded_drift`
- [ResidualVQ.lean](Hagi/Model/ResidualVQ.lean) — ОПТИМАЛЬНАЯ ГЛУБИНА K* (budget-optimal lattice depth): если глубина K решётки удовлетворяет `n*delta^2/8 <= floor_budget * 4^(K-1) * (1-q)` (т.е. hardware floor умещается в долю бюджета), то двухуровневый цикл достигает суммарной точности `eps + floor_budge… — `two_level_optimal_depth`
- [RoPETransfer.lean](Hagi/Model/RoPETransfer.lean) — RoPE-передача (изометрия, сдвиговая инвариантность).
- [Routing.lean](Hagi/Model/Routing.lean) — точное обновление шансов softmax при произвольном сдвиге скоров: a⁺_j/a⁺_k = (a_j/a_k)·e^(Δs_j − Δs_k) — без приближений первого порядка. — `softDef_odds`
- [ShiftedTarget.lean](Hagi/Model/ShiftedTarget.lean) — Сдвиг цели на нечётное число позиций превращает точный предиктор в неточный: гейт по сдвинутой цели видит случайную модель. — `shifted_target_breaks`
- [Sidon.lean](Hagi/Model/Sidon.lean) — для Sidon-множества S, t(i) ∈ S, строго монотонного t, i < j, k < l: равенство t(j) − t(i) = t(l) − t(k) влечёт i = k и j = l. — `sidon_pair_diff_injective`
- [SoftmaxHead.lean](Hagi/Model/SoftmaxHead.lean) — Parametric instance of P-DESCENT at the eta-adaptive half window: the bridge form of `BatchCEDescentHalfEta. batchLoss_batchDirectionHalfNextParameters_le_margin_sum`, with the identical conclusion constants (`- (∑ batchDirectionMargin) / ↑B`); the per-exam… — `batchLoss_batchDirectionHalfNextParameters_le_margin_sum_param`
- [SoftmaxPerturb.lean](Hagi/Model/SoftmaxPerturb.lean) — При нулевом возмущении разность равна нулю (константа оценки `e^{2b} − 1` точна в нуле). — `softmax_sub_eq_zero`
  | `softmax_sub_le` | `‖h‖_∞ ≤ b ⇒ |softmax(z+h) i − softmax z i| ≤ e^{2b} − 1` (не зависит от z, `T`, словаря) | proved |
  | `softmax_ratio_le` | `p' i ≤ e^{2b}·p i` и `p i ≤ e^{2b}·p' i` | proved |
  | `softmax_sub_eq_zero` | `h = 0 ⇒ p' = p` | proved |
  | `ce_grad_l2_sq_le_two`/`popoviciu_disc`/`ce_hessian_rayleigh_le_one`/`softmax_log_eq`/`prior_init_start_ce` | **Теоретическая константа Липшица CE по логитам (замена h_emp_lip слоя)**: для p ≥ 0, Σp = 1, one-hot y: ‖p − e_y‖₂² = Σp² − 2p_y + 1 ≤ 2(1 − p_y) ≤ 2 ⇒ ‖∇_z CE‖₂ ≤ √2; κ_layer ≤ √2·‖X‖; Поповичу Var_p(x) ≤ (M−m)²/4; гессиан softmax-CE λ_max ≤ 1 при ‖x‖=1 ⇒ L_CE = σ_max(X)² — теоретическая L-гладкость softmax-головы (замена h_emp_smooth); PriorInit: softmax(log π) = π ⇒ стартовый CE = H(π) ≤ ln|V| (без матричных умножений) | proved |
- [SoftmaxStep.lean](Hagi/Model/SoftmaxStep.lean) — для одномерной CE с логитом w производная равна −1/(1 + e^w), градиент глобально 1/4-липшицев. — `logitCE_deriv`, `grad_lipschitz`
- [SourceMixture.lean](Hagi/Model/SourceMixture.lean) — если Σλ = 1 и каждый источник нормирован, смесь нормирована; неотрицательность смеси дополнительно требует λ ≥ 0 и p(s, x) ≥ 0. — `mixture_sum_one`, `mixture_nonneg`
- [SpecDecoding.lean](Hagi/Model/SpecDecoding.lean) — anchorSeq(α, x, n) = ema(1−α, x, n); при 0 ≤ α ≤ 1 и всех x(t) ∈ [lo, hi] вся якорная траектория лежит в [lo, hi]. — `anchor_eq_ema`, `anchor_stable`
- [SpecDecodingCost.lean](Hagi/Model/SpecDecodingCost.lean) — **аудит §5.A.5**: speculative_win игнорировал цену драфта. Честный критерий (Leviathan 2023): цикл стоит ρk + 1 (ρ = c_draft/c_target); spec_cost_win_iff (ρk < Σ_{i=1..k} α^i), spec_gain_eq (Σ(α^i − ρ)), spec_no_win_of_rho_ge_alpha (ρ ≥ α — выигрыша нет ни при каком k), spec_gain_step/_mono (вогнутость по k), spec_optimal_k_exists (k* = min{k : α^{k+1} ≤ ρ}).
- [StageSemantics.lean](Hagi/Model/StageSemantics.lean) — ЗНАКОВЫЙ МОСТ DREAM → advance (источник №15, уровень 1): при stepDir := (α/η)·g_{k−τ} − (β/η)·(x_k − x_{k−1}) (η > 0) обновление advance params⁺ = params − η·stepDir В ТОЧНОСТИ реализует DREAM-шаг x⁺ = x − α·g_{k−τ} + β·(x − x⁻): задержанный градиент и неза… — `dream_bridge`
- [TanhCEStep.lean](Hagi/Model/TanhCEStep.lean) — The quantitative bound yields strict CE decrease; no second majorizer application and no claim that the actual decrease equals `1 / 66`. — `ceOneHot_tanh_step_lt`
- [UniversalScaling.lean](Hagi/Model/UniversalScaling.lean) — universal scaling law (3.1): срез L(x) = (1−Φ(x))·L_off + Φ(x)·(L* + α·C^β) переписывается как [(1−Φ)L_off + Φ·L*] + (α·Φ(x))·C^β — показатель β один для всех срезов x; при Φ(1) = 1 срез x = 1 — концевой закон L* + α·C^β. — `universal_slice_same_exponent`, `universal_end_point`

## Hagi/Model/EnergyReasoning/

- [Pseudolikelihood.lean](Hagi/Model/EnergyReasoning/Pseudolikelihood.lean) — определения/структуры без теорем

## Hagi/Model/Logic/

- [VennHead.lean](Hagi/Model/Logic/VennHead.lean) — Real-valued composition: `2 * carry + sum = x + y` on the nose (no modulus needed — the two-bit sum is at most two). — `venn2_adder_real`

## Hagi/Numerics/

- [Numerics.lean](Hagi/Numerics/Numerics.lean) — Квантованное безопасное окно: если ИДЕАЛЬНЫЙ шаг направления d укладывается в окно ε (линейная оценка), а реальный шаг — возмущённый d+δ с ‖δ‖ ≤ q, то возмущённая оценка потерь ≤ ε + цена квантования η·‖g i‖·q + L i·η²·(‖d‖·q + q²/2) по каждому домену. — `quantized_safe_window`

## Hagi/Optimization/

- [AdaptiveCycle.lean](Hagi/Optimization/AdaptiveCycle.lean) — **Архитектурный контракт адаптивной HAGI (четыре оси)** — единая сводная теорема, объединяющая все контроллеры: если коридор температур непуст (s/τ ≤ ε/log n), то существует T с одновременной различимостью и качеством. Четыре оси: размерность (Уэлч) × конеч… — `adaptive_hagi_contract_thermal`
- [AdaptiveNS.lean](Hagi/Optimization/AdaptiveNS.lean) — **аудит А.5**: `Foundations.adaptive_ns_exists` опирается на искусственное `e 100 = 0`. Честная версия: `ns_residual_decay` (e(s) ≤ q^s·e₀ при сжатии), `ns_contraction_wellFounded` (бюджет существует для любого ε > 0 без посылки `e 100 = 0`), `ns_budget_minimal` (q^s ≤ ε/e₀ — логарифмическая нижняя граница бюджета, рост 1/(1−q) при q → 1). TO-CODE 66.
- [BacktrackGrid.lean](Hagi/Optimization/BacktrackGrid.lean) — Гарантированное снижение на минимальном шаге сетки: `f − (3/200)‖g‖²`. — `grid_min_drop`
- [Checkpoint.lean](Hagi/Optimization/Checkpoint.lean) — для вещественных k, n > 0: 2·√n ≤ k + n/k. — `ckpt_mem_floor`
- [ComputeScaling.lean](Hagi/Optimization/ComputeScaling.lean) — при a, b, m, n > 0: (√a + √b)² / (m + n) ≤ a/m + b/n; равенство достигается при m = √a·s, n = √b·s, s > 0. — `compute_scaling_lower_bound`, `compute_scaling_bound_attained`
- [DREAM.lean](Hagi/Optimization/DREAM.lean) — если ν = (2τ+1) − 1/2, то ‖y_s − x_s‖ = (2τ + 1/2)·‖x_s − x_{s−1}‖. — `dream_tau_extrapolation`
- [DirectionPacking.lean](Hagi/Optimization/DirectionPacking.lean) — для единичных векторов u_i (i = 1..M) в вещественном пространстве размерности d с ортонормальным базисом, M ≥ 2, d > 0 и |⟨u_i, u_k⟩| ≤ μ при i ≠ k — граница Уэлча. — `welch_bound_core`
- [EF21Quantizer.lean](Hagi/Optimization/EF21Quantizer.lean) — contractive-контракт компрессора C: ‖C u − u‖₂² ≤ (1−α)²·‖u‖₂² на векторе длины n (суммы квадратов выписаны явно). Доказанные инстансы: тождественный компрессор (α = 1), нулевой компрессор. — `IsContractive`
- [EF21Scale.lean](Hagi/Optimization/EF21Scale.lean) — Сертифицированный drop EF21-шага: `A = ⟨m, Q m⟩ ≥ s‖m‖₁ − card n·s²/2`. — `qTernVec_certifiedDrop_ge`
  | `ef21_scale_mean_min`/`ef21_topk_error_decomp` | **Decoupled Hadamard-EF21**: для поддержки S оптимальный масштаб s* = mean|z| (Σ(a−s)² = Σ(a−s*)² + |S|(s−s*)²); при s* ошибка top-k E(k) = ‖a‖² − (Σ_{i<k}a_i)²/k ⇒ k* = argmax (Σ)²/k — поддержка и шаг разделены (O(n log n)) | proved |
  | `ef21_sstar_ge_min` | mean_{i<k} a_i ≥ min_{i<k} a_i ⇒ порог s*/2 не отсекает ни одну координату top-k* (все k* знаков проходят qTern) — подтверждение реализации HAGI_v2 `245f8a7` | proved |
  | `noise_pair_energy`/`pair_estimator_half_underestimates`/`pair_estimator_sqrt2_unbiased`/`half_underestimates_lt` | E‖ξ−ξ'‖² = 2σ² ⇒ несмещённая оценка σ̂ = ‖Δg‖/√2; правило ‖Δg‖/2 (HAGI_v2 optimal_lm.py:390) даёт σ/√2 — занижение на 29% | proved |
- [FrobeniusResidual.lean](Hagi/Optimization/FrobeniusResidual.lean) — **Корректный критерий в общем случае**: если `‖X Xᵀ − I‖₂ ≤ ε` (спектральная норма), то `X Xᵀ ⪰ (1 − ε)·I`: для любого v, `(1 − ε)·‖v‖² ≤ ‖Xᵀ v‖²`. Операторная метрика не маскирует малые сингулярные числа (в отличие от `residual_masks_sigma`). — `opnorm_residual_lower`
  | `diagDrop_residual_frobenius_sq` | для `diag(√(1−r),1,…,1)`: `‖XXᵀ−I‖_F² = r²` | proved |
  | `residual_masks_sigma` | `e(X) = ‖XXᵀ−I‖_F/√m = ε`, но `σ² = 1 − √m·ε` — в `√m` раз хуже, чем допускает `‖·‖₂ ≤ ε` | proved |
  | `diag_max_residual_bounds` | `max_i |(XXᵀ−I) ii| ≤ ε ⇒ σ_i² ≥ 1 − ε` (диагональный случай) | proved |
  | `opnorm_residual_lower` | **общий случай**: `‖XXᵀ−I‖₂ ≤ ε ⇒ (1−ε)‖v‖² ≤ ‖Xᵀv‖²` для всех v (через `specNorm`) | proved |
- [GraphDistanceRouting.lean](Hagi/Optimization/GraphDistanceRouting.lean) — в конечном графе G, где каждая вершина достигает целевой, носитель строки ядра кратчайших путей — нецелевые вершины, имеющие соседа ближе к цели. — `shorterNeighborFinset`, `dist_add_one_eq_of_mem_support`
- [InexactContraction.lean](Hagi/Optimization/InexactContraction.lean) — при 0 < q < 1, ε ≥ 0, x_{k+1} ≤ q·x_k + ε, B > 0, x₀ ≤ B и q^K < (τ − ε/(1−q))/B: x_K < τ. — `inexact_contraction_halt`
- [LRSchedule.lean](Hagi/Optimization/LRSchedule.lean) — для непустого конечного множества C и ε: polyWeights C eps неотрицательны и в сумме дают 1; при ε > 0 и C u < C w веса строго монотонны: вес u больше веса w. — `polyWeights_strict_mono`
- [LastIterateBound.lean](Hagi/Optimization/LastIterateBound.lean) — шаг субградиентного спуска: для g ∈ ∂f(w), η ≥ 0: 2η(f w − f z) ≤ ‖w − z‖² − ‖(w − η•g) − z‖² + η²‖g‖² (нетривиальный ингредиент Eq. 1.5). — `one_step_descent`
- [LastIterateConvex.lean](Hagi/Optimization/LastIterateConvex.lean) — член дисперсии last-iterate выпуклого SGD varTerm(η,T) = ½·Σ_{τ<T−1} η_τ²/S_{τ+1} + η_{T−1}/2, S_k = Σ_{τ∈[k,T)} η_τ: S_k = η_k + S_{k+1} и 1/S_k = 1/S_{k+1} − η_k/(S_k·S_{k+1}). — `sufSum_succ`, `sufSum_inv_split`
- [LowRankPolar.lean](Hagi/Optimization/LowRankPolar.lean) — **факторизованный PolarExpress** (аудит §3.1): для G = Q_A C Q_Bᵀ (тонкое QR, Q_AᵀQ_A = 1, Q_BᵀQ_B = 1) p5Mat/p5MatChain эквивариантны изометриям: gramR_isometry, mul_isometry, p5Mat_isometry, p5MatChain_isometry — PolarExpress ранга r на m×n = PolarExpress на ядре r×r + два тонких умножения (бит-в-бит; 386× FLOPs при 512²/r=32, >20000× при 4096²). TO-CODE 68.
- [MirrorHedge.lean](Hagi/Optimization/MirrorHedge.lean) — АНТИ-ЛОК-ИН: при неотрицательных потерях и η ≥ 0 нормированный вес ЛЮБОГО ключа после T шагов удовлетворяет экспоненциальной нижней оценке выживания `ewNorm ≥ (1/K)·exp(−η·Σ_{t<T} ℓ t i)`. Вес может убывать не быстрее, чем экспоненциально по собственной нак… — `ewNorm_survivor_lower`
- [Momentum.lean](Hagi/Optimization/Momentum.lean) — при q > 0, β, δ ≥ 0, q + β < 1 и e_{k+1} ≤ q·e_k + β·e_{k−1} + δ ошибка ограничена полом δ/(1−q−β) плюс затухающим членом с темпом momentumRate q β. — `momentum_floor`, `momentumRate`
- [MomentumHB.lean](Hagi/Optimization/MomentumHB.lean) — при 0 < β < 1 и (1−√β)² ≤ η·μ ≤ (1+√β)² дискриминант неположителен; для корня уравнения λ² − tλ + β = 0 при β > 0 и дискриминанте ≤ 0 модуль корня ограничен (hb_root_modulus). — `hb_discriminant_interval`, `hb_root_modulus`
- [MuonDual.lean](Hagi/Optimization/MuonDual.lean) — Полярный шаг `X₃ = UVᵀ` (3 шага Polar Express) проходит guard'ы при `‖G‖ > ε`: `⟨G, X₃⟩ = ‖G‖` для точного полярного шага (`polar_step_attains`) — положителен; `‖X₃‖ ≤ 1` для матриц. — `polar_guards`
- [MuonEpsGain.lean](Hagi/Optimization/MuonEpsGain.lean) — **сертификат HAGI_v2 92c2031** (HAGI_MUON_EPS): `eps_zero_scale_invariant` (ε=0: вход NS — доля, инвариант к масштабу G, update не исчезает ⇒ Lemma 4 несходимость), `eps_gain_bounded` (p(u) ≤ 5109/5000), `eps_update_vanishes` (ε>0: p(s/(n+ε)) ≤ C·1e5·n/(n+ε), update → 0 линейно ⇒ Theorem 1). TO-CODE 64: дефолт ε должен быть > 0. **ShmidtS-аудит**: eps_update_vanishes требовала 1e-5 ≤ u; добавлено p5_small_linear (|p5 u| ≤ (|a|+|b|U²+|c|U⁴)u на [0,U]) и eps_update_vanishes_small (включая u < 1e-5, предел ‖G‖→0).
  | `p5_small_lower` | `p5 a b c u ≥ (a − |b|U² − |c|U⁴)·u` на `[0,U]`: малые направления сохраняют gain `≈ a₁` | proved |
  | `precond_descent` | `⟨Δ,G⟩ ≥ c‖Δ‖²`, `L`-smooth ⇒ `f' ≤ f − c²/(2L)·‖Δ‖²` (шаг `η = c/L`) | proved |
  | `muon_direction_gain` | при верхнем линейном gain `p(u) ≤ C·u`: `p(u)²(n+ε) ≤ C·p(u)·s` ⇒ `⟨Δ_i,G_i⟩ ≥ ((n+ε)/C)‖Δ_i‖²` | proved |
  | `p5_small_upper` | `p5 a b c u ≤ (|a|+|b|U²+|c|U⁴)·u` на `[0,U]` | proved |
  | `rt3_chain_linear_upper` | на `[0,1]`: `p(u) ≤ 102200·u` (u ≤ 1e-5: композиция 15·3·3; u ≥ 1e-5: `rt3_gain_bound`) | proved |
  | `muon_direction_gain_closed` | **Theorem 1 Jawanpuria замкнут**: preconditioned gain `≥ (n+ε)/102200` (численно `p(u)/u ≤ 20.9`, константа грубая) | proved |
  | `adam_first_step_bound`/`adam_first_step_le_lr` | AdamW t=1: `|upd| ≤ lr·|g|/ε` (линейный ε-режим) и `|upd| ≤ lr` (равномерная граница шага) | proved |
  | `adam_step_bound` | bias-corrected Adam: `|upd| ≤ lr·√(1−β₂^t)/(1−β₁^t)` равномерно; β₁=β₂ ⇒ ≤ lr (Kingma–Ba) | proved |
  | `weighted_cs_ratio`/`adam_weight_ratio`/`adam_step_bound_gen`/`adam_D_t_closed` | Adam при β₁≠β₂ (34f7a8c): `m² ≤ D_t·v`, `D_t = (1−β₁)²/(1−β₂)·(1−r^{t+1})/(1−r)`, `r=β₁²/β₂`; шаг ≤ lr·√D_t·√B/A | proved |
  | `adam_wd_shrinks_above`/`adam_wd_grows_below` | coupled Adam: норма убывает при `w ≥ 1/wd`, растёт при `w ≤ lr/(2−lr·wd)` ⇒ равновесие `≈1/wd` не зависит от lr | proved |
  | `armijo_accept_of_small_eta` | при `η ≤ c/L` Armijo-критерий `f' ≤ f − (ηc/2)Δ²` выполнен (descent lemma) | proved |
  | `armijo_rejections_bound` | `k ≥ log₂(η₀L/c)` отказов достаточно: `η₀/2^k ≤ c/L` ⇒ приём гарантирован | proved |
  | `coupled_wd_ratio`/`coupled_wd_product` | coupled WD при 1/√T: `wd/lr = const`, `lr·wd ∝ REF/T` — равновесие ‖W‖ стабильно, релаксация замедляется | proved |
  | `decay_gain_mono_w`/`decay_gain_sqrt_t` | gain монотонно ↓ по w; 1/√T-скейлинг WD ⇒ gain → U·G на длинных горизонтах (клип lr реже) | proved |
  | `decay_gain_sub`/`decay_gain_le` | `Δ = U + wW`: `⟨Δ,G⟩ = ⟨U,G⟩ + w⟨W,G⟩`; при `⟨W,G⟩ ≤ 0` gain не выше muon-направления | proved |
  | `decay_ratio_le` | эффективный gain `⟨Δ,G⟩/Δ² ≤ ⟨U,G⟩/U²` при `⟨W,G⟩ ≤ 0`, `⟨U,W⟩ ≥ 0` — decay ослабляет Armijo-константу | proved |
  | `emaRate_le`/`emaRate_mono`/`ema_window_init_size`/`ema_window_sat` | скорость EMA `min(0.99,(1+t)/(10+t))`: ограничена, монотонна; окно `10/9 → 100` | proved |
  | `ema_convex_invariant`/`ema_convex_invariant_list` | EMA — выпуклая комбинация: инвариант диапазона `[lo,hi]` по всей истории (устойчивость к spike) | proved |
  | `fromBlocks_quad` | `vᵀ M v` для `fromBlocks A B C D` = `x₁ᵀ(A x₁ + B x₂) + x₂ᵀ(C x₁ + D x₂)` | proved |
  | `lap_psd` | `W ≥ 0` ⇒ `vᵀLv ≥ 0` | proved |
  | `lap_quad` | для симметричного W: `vᵀLv = (Σ_ij W_ij (v_i−v_j)²)/2` (форма Дирихле) | proved |
  | `lazyDecay_inactive`/`lazyDecay_active_le`/`full_decay_shrinks_inactive` | LazyAdam: неактивная строка неизменна, активная убывает; полное затухание сжимает редкие токены | proved |
  | `lowRank_step_rank` | `Δ = U·Vᴴ`, `U : m×r`, `V : n×r` ⇒ `rank Δ ≤ r` (Muon/PolarExpress шаг) | proved |
  | `merge_orth_compl` | `Q ← Q − Uo(UoᵀQ)` при `UoᵀUo=I` даёт `UoᵀQ=0` — посылка `merge_orth` (замыкает _merge_keep_old) | proved |
  | `merge_orth` | _merge_keep_old: `[Uo Q]` ортонормален при `UoᵀUo=QᵀQ=I`, `UoᵀQ=0` — объединённый базис GPM сохраняет проектор | proved |
  | `momentum_gain_arbitrarily_small` | gain когерентного момента может быть `< δ` — нет равномерной Armijo-константы | proved |
  | `momentum_gain_kappa`/`momentum_gain_half` | порог сброса `−(1−κ)‖g‖²` ⇒ gain `≥ κ‖g‖²` (κ=1/2: `≥ ‖g‖²/2`) — равномерная Armijo-константа | proved |
  | `momentum_gain_nonneg`/`momentum_gain_pos` | `v = g + μ·buf` при несбросе (`μ⟨buf,g⟩ ≥ −‖g‖²`): `⟨v,g⟩ ≥ 0` (> 0 при строгом) | proved |
  | `muon_armijo_descent` | принятый Armijo-шаг: `f' ≤ f − (η·c_eff/2)Δ²` при фактическом gain (momentum/decay/proj) | proved |
  | `muon_armijo_terminates` | backtracking завершается за `k ≤ ⌈log₂(η₀L/c_eff)⌉` отказов — без оценки L̂ | proved |
  | `muon_direction_descent` | шаг `θ ← θ − (c/L)Δ_i`, `c = (n+ε)/21`, `L`-smooth ⇒ `f' ≤ f − (n+ε)²/(2L·441)·Δ_i²`; при `n → 0` gain `→ ε/21`, убывание `O(n²)` | proved |
  | `muon_direction_gain_closed` | **Theorem 1 Jawanpuria замкнут**: preconditioned gain `≥ (n+ε)/21` — совпадает с численным оптимумом `sup p(u)/u = 20.882` | proved |
  | `polyFilter_radius` | два масштаба `a, b` одного порядка K локализованы одинаково | proved |
  | `polyFilter_support` | SGWT: `polyFilter a K L i j ≠ 0` ⇒ `∃ k ≤ K, graphPath E k i j` (радиус K не зависит от масштаба) | proved |
  | `pow_support_path` | `(L^k) i j ≠ 0` ⇒ путь длины k по рёбрам-носителю (K-хоп локализация, Shuman III-A2) | proved |
  | `proj_out_sym`/`proj_out_idem_of_orth`/`proj_out_idem_fails_without_orth` | GPM _proj_out: `I−UUᵀ` — ортопроектор ⇔ `UᵀU=I`; без этого не проектор (контрпример) | proved |
  | `proj_step_norm_le`/`proj_step_scaled_le` | проекция Adam-шага (ортопроектор) и масштаб s не увеличивают норму: `‖P·u‖² ≤ ‖u‖²`, `‖s·P·u‖² ≤ s²‖u‖²` | proved |
  | `pseudo_proj_idem_error_scalar`/`pseudo_proj_kills_step` | дрейф ортонормальности `|u²−1| ≤ ε` ⇒ `|P²−P| ≤ ε(1+ε)`, `|P·x| ≤ ε|x|` — порог 1e-5 ⇒ искажение шага < 1.01e-5 | proved |
  | `rank1_proj_min` | `β = 1/‖k‖²` минимизирует `‖res(β)‖²` (разность `≥ 0`) | proved |
  | `rank1_proj_residual` | `β = 1/‖k‖²`: `‖res‖² = ‖x‖² − (kᵀx)²/‖k‖²` (проекция на `k^⊥`) | proved |
  | `rt3_chain_linear_upper` | на `[0,1]`: `p(u) ≤ 21·u` (u ≤ 0.1: точный каскад a₁a₂a₃ = 20.88; u ≥ 0.1: `rt3_gain_bound` 10.2) | proved |
  | `schrodinger_lower` | `V ≥ vmin` ⇒ `vmin·‖v‖² ≤ vᵀ(L+diag V)v` (потенциал `bits − λπ`, MDLPruneRank) | proved |
  | `schrodinger_psd` | обобщённый лапласиан `L + diag V`, `V ≥ 0` ⇒ PSD | proved |
  | `schur_psd` | M PSD, `D` обратима ⇒ `A − B D⁻¹ C` PSD (завершение квадрата, `y* = −D⁻¹Cx`) | proved |
  | `secant_check_false_pass` | контрпример: `L=2`, `L̂=1` — PASS, но вне теоремы (TO-CODE 83) | proved |
  | `secant_le_smooth`/`secant_max_le_smooth` | секущая `‖Δg‖/‖Δθ‖ ≤ L` при L-Липшицевом градиенте ⇒ `L̂ = max секущих ≤ L` — нижняя оценка L (cert с L̂ необходим, не достаточен) | proved |
  | `softmax_ratio_le` | `p' i ≤ e^{2b}·p i` и `p i ≤ e^{2b}·p' i` | proved |
  | `softmax_sub_eq_zero` | `h = 0 ⇒ p' = p` | proved |
  | `softmax_sub_le` | `‖h‖_∞ ≤ b ⇒ |softmax(z+h) i − softmax z i| ≤ e^{2b} − 1` (не зависит от z, `T`, словаря) | proved |
  | `sq_support_two_hop` | `L^2 i j ≠ 0` ⇒ `∃ m, E i m ∧ E m j` | proved |
  | `sqrtTScale_ref`/`sqrtTScale_mono`/`sqrtTScale_mul_sqrt` | 1/√T-скейлинг: `s(REF)=1`, монотонно ↓, `s(T)·√T=√REF` — инвариант `η·√T` (Universal scaling) | proved |
  | `tikhonov_lower` | `γ ≥ 0` ⇒ `‖v‖² ≤ vᵀ(I + γL)v` (фильтр `(I+γL)⁻¹` не усиливает) | proved |
  | `vecMul_proj`/`proj_gain_consistent`/`proj_norm_le` | ортопроектор P (GPM _proj_out): `v ᵥ* P = P v`, `⟨PU,Pg⟩ = ⟨PU,g⟩`, `‖Pu‖² ≤ ‖u‖²` — Armijo по проекциям без поправок | proved |
  | `warmup_bounds`/`warmup_mono`/`cos_decay_bounds`/`cos_decay_mono`/`scale_preserves_clip` | расписание шага (warmup 0.2→1, cosine ∈ [ms,1] убывает); масштаб ≤1 сохраняет клип lr | proved |
  | `weighted_cauchy_schwarz`/`weighted_cs_le_one` | взвешенный Коши–Буняковский: `(Σwg)² ≤ (Σw)(Σwg²)`; `Σw ≤ 1 ⇒ m² ≤ v` | proved |
  | `widen_rows_preserves_orth` | widen базиса нулевыми строками `[U;0]` сохраняет `UᵀU=I` — после widen без пере-QR _proj_out остаётся проектором | proved |
  | `secant_noise_blowup` | секущая при малом ‖Δθ‖ с шумом δ: L̂ ≤ L + δ/h — обоснование MUON_L_MIN_STEP/CAP (131cf8f) | proved |
  | `secant_span_bias` | секущая окна SPAN=k шагов с шумом батча ≤ L + 2b/(k·h): смещение убывает как 1/k — обоснование MUON_SECANT_SPAN=50 (b332c7c) | proved |
  | `eb_radius_le_of_n` | минимальное число окон n*: n ≥ 8σ²L/ε² и n ≥ 4bL/ε ⇒ EB-радиус ≤ ε (ANCHOR_MIN_WINDOWS, TO-CODE 86 п.3) | proved |
  | `secant_noise_bound`/`lmin_step_rule` | **Секущая с шумом**: ‖Δg‖ ≤ L‖Δθ‖+2σ ⇒ секущая ≤ L + 2σ/‖Δθ‖; чтобы добавка ≤ κL, достаточно ‖Δθ‖ ≥ 2σ/(κL) — точная калибровка MUON_L_MIN_STEP по σ̂=‖Δg‖/√2 | proved |
- [NakatsukasaHighamPolar.lean](Hagi/Optimization/NakatsukasaHighamPolar.lean) — Константа Table 3 численно: `99687/100000 / (501/500) = 0.99490…` (только для справки; доказательство — `nh_table3_constant`). — `table3_ratio_value`
- [NeuronAlloc.lean](Hagi/Optimization/NeuronAlloc.lean) — для положительных c_i, n_i, N с Σ n_i = N: (Σ √c_i)² / N ≤ Σ c_i/n_i. — `neuron_alloc_lower_bound`
- [NewtonSchulzCompose.lean](Hagi/Optimization/NewtonSchulzCompose.lean) — Composition of the matrix step over a list of coefficients. — `p5MatChain`
  | `p5Mat_mul_symm_right`/`p5MatChain_cons_right_gram`/`right_gram_symm` | ядро матричной композиции Table 3: шаг на `X·M` = `X·(M·P(a,b,c,MKM))`; цепочка — правые грамм-полиномы от `K=XᵀX` | proved |
  | `p5MatChain_eq_right_poly` (+`stepPoly`,`chainPoly`,`aeval_stepPoly`,`aeval_symm`,`aeval_comm`,`comm_sq`) | **матричная композиция Table 3**: `p5MatChain s X = X·aeval (XᵀX) (chainPoly s)`, `Q(h::s) = P h·(Q s)∘(P h²·X)` — сведена к одному многочлену от грамма (без SVD) | proved |
  | `stepPoly_eval`/`chainPoly_eval` | скалярный мост Table 3: `σ·eval(σ²)(chainPoly s) = p5Chain s σ` — матричная цепочка на сингулярном числе = скалярной p5Chain | proved |
- [OptimizerVariants.lean](Hagi/Optimization/OptimizerVariants.lean) — накопитель Adagrad не убывает по шагам: A_t ≤ A_{t+1}. — `acc_mono`
- [PLConvergence.lean](Hagi/Optimization/PLConvergence.lean) — при L > 0, 0 < μ ≤ L, E* ≤ E_t, E_{t+1} ≤ E_t − G_t/(2L) и 2μ·(E_t − E*) ≤ G_t: E_t − E* ≤ (1 − μ/L)^t·(E₀ − E*). — `pl_linear_convergence`
- [PercolationPath.lean](Hagi/Optimization/PercolationPath.lean) — The descent path statement for a trajectory that decreases for `T` steps. — `descentPath_of_iterate`
- [PolarExpressCert.lean](Hagi/Optimization/PolarExpressCert.lean) — Предикат приёма для `Option ℝ`: none ⇒ отказ; порог сравнивается только с конечным. — `admitOption`
- [PolarRT3Cert.lean](Hagi/Optimization/PolarRT3Cert.lean) — **Gain при `ε = 0` ограничен снизу** на сертифицированном диапазоне: для NS без смещения `g_i/σ_i = p(σ_i/‖G‖_F)/σ_i`; при `‖G‖_F = 1` это `p(σ)/σ ≥ c_p` — length `g_i ≥ c_p·σ` не исчезает относительно `σ`, т.е. update не является vanishing-length в смысле … — `rt3_gain_zero_eps_lower`
- [PolyOpSpectral.lean](Hagi/Optimization/PolyOpSpectral.lean) — След многочлена от симметричного оператора = сумма значений на спектре. — `trace_polyOp_eq_sum`
- [RobbinsMonro.lean](Hagi/Optimization/RobbinsMonro.lean) — при x₀ ≥ 0, 0 ≤ η_k ≤ 1, рекурсии x_{k+1} ≤ (1−η_k)·x_k и Σ_{k<n} η_k → ∞: для любого ε > 0 найдётся T, начиная с которого x убывает до ε. — `robbins_monro_decay`
- [SigmaBatchEstimator.lean](Hagi/Optimization/SigmaBatchEstimator.lean) — **Занижение на 29 %:** `σ/√2 < σ` при `σ > 0`. — `half_underestimates_lt`
- [SpectralGainLength.lean](Hagi/Optimization/SpectralGainLength.lean) — Gain рантайм-набора (3 шага PolarExpress) даёт length `≤ (5109/5000)·‖G‖_F` на сертифицированном диапазоне — после применения `PolarRT3Cert.rt3_gain_bound`. — `length_le_runtime`
- [SphericalDamping.lean](Hagi/Optimization/SphericalDamping.lean) — для единичных векторов u, v: 1 − ⟨u, v⟩ = ½·‖u − v‖². — `chordal_residual_eq`
- [SubspaceGrowth.lean](Hagi/Optimization/SubspaceGrowth.lean) — остаток проекции projResidual u v = v − Σ_i ⟨u_i, v⟩·u_i. Для единичного попарно ортогонального семейства u остаток ортогонален каждому u_i, его скалярный квадрат с самим собой выписан явно, а его норма не превосходит нормы v. — `projResidual_self_inner`, `projResidual_le_norm`
- [Table3Cert.lean](Hagi/Optimization/Table3Cert.lean) — Итоговая теорема: для любого `x ∈ [1e-5, 1]` десятишаговая композиция лежит в `[0.99687, 1.002]` (`table3_sigma`); на нулевом окне `[0, 1e-5]` — в `[0, 0.997]` (`table3_cert0`, монотонность по шагам), на всём `[0, 1]` — `0 ≤ p5Chain ≤ 1.002` (`table3_sigma0`). — `table3_sigma0`, `table3_cert0`, `table3_sigma`
- [Table3Matrix.lean](Hagi/Optimization/Table3Matrix.lean) — Операторная верхняя граница (`∀ v, Σ(Pv)² ≤ hi·Σv²`) ⇒ фробениусова. — `frobSq_le_of_op_upper`
- [Table3MatrixCert.lean](Hagi/Optimization/Table3MatrixCert.lean) — **Матричный Table 3 (условная форма)**: если все `σ_i = √λ_i ∈ [lo_σ, hi_σ]` и скалярный сертификат даёт `p5(σ) ∈ [B_lo, B_hi]` на этом отрезке, то `B_lo²·Σλ_i ≤ ‖p5Mat a b c X‖_F² ≤ B_hi²·Σλ_i`. — `p5Mat_table3_matrix`
  | `polyMat_eq_aeval`/`polyVal_eq_eval`/`p5MatChain_frob_bounds`/`polyMat_frobSq_exact_gen`/`frobSq_eq_sum_eig`/`p5MatChain_table3`/`p5MatChain_steps_table3` | **Table 3 замкнута на матричном уровне**: `p5Chain s σ ∈ [B_lo,B_hi]` на σ∈[1e-5,1] и σ(X)∈[1e-5,1] ⇒ `B_lo²·m ≤ ‖p5MatChain s X‖² ≤ B_hi²·m` (сертификат ортогонализации, любая длина цепочки); для 10 шагов: `0.99687²·m ≤ ‖p5MatChain steps X‖² ≤ 1.002²·m` | proved |
  | `polyMat_inner_exact_gen`/`p5MatChain_inner_exact`/`p5MatChain_gain_lower` | **точный полярный gain**: `⟨P·X, X⟩_F = Σ p(λ_i)·λ_i`; для цепочки `⟨p5MatChain s X, X⟩ = Σ p5Chain(σ_i)·σ_i ≥ B_lo·‖X‖_*` при `‖Δ‖² ≤ B_hi²·m` ⇒ константа спуска `≥ B_lo·‖X‖_*/(B_hi²·m)` | proved |
  | `gram_eig_nonneg`/`p5MatChain_norm_le`/`p5MatChain_steps_norm_le`/`p5MatChain_steps_frob_le`/`p5MatChain_gain_ratio` | **верхняя граница Table 3 на всём домене**: σ(X) ≤ 1 (без σ ≥ 1e-5, включая нулевые) ⇒ `‖p5MatChain steps X‖_F ≤ 1.002·√m`; c_eff ≥ B_lo·‖X‖_*/(B_hi²·m) (априорная константа спуска); λ_i = ‖Xᵀe_i‖² ≥ 0 (PSD без StarOrderedRing) | proved |
  | `p3_hs_no_overshoot`/`qhc_overshoot_counterexample`/`qhc_no_overshoot_low` | **Precision-Aware P3**: шаг σ↦σ·p(σ²) без overshoot ⇔ s·p(s)² ≤ 1; HS(1/2) точен на [0,1] (s(3−s)²/4−1 = (s−1)²(s−4)/4 ≤ 0); QHC даёт overshoot (s=4/5: 3481/3125 > 1), безопасен лишь при s ≤ 1/4 ⇒ QHC на нижнем крае, HS(1/2) на верхнем | proved |

## Hagi/Planning/

- [Imagination.lean](Hagi/Planning/Imagination.lean) — GRPO-знак: следствие из группы G ≥ 1 наград: если награда следствия строго выше групповой средней, его центрированное преимущество строго положительно — GRPO поощряет его (односторонняя версия без деления на std). — `grpo_advantage_pos`

## Hagi/Pretraining/

- [Dust.lean](Hagi/Pretraining/Dust.lean) — среднее signR(u(i))·signR(u(j)) по булеву кубу вычисляется как 1 при i = j и 0 иначе; при σ ≠ 0 среднее симметричной разности точно — `hcDelta`, `esUnbiased`
- [ProbeError.lean](Hagi/Pretraining/ProbeError.lean) — при σ > 0 и модельной гладкости с константой L абсолютная ошибка прямой разности не превышает (L/2)·σ·‖v‖²; для аффинной функции прямая проба точна. — `fd_probe_error`, `linear_probe_exact`
- [RobustnessLaw.lean](Hagi/Pretraining/RobustnessLaw.lean) — интерполяция точек с L-липшицевой функцией влечёт |y(i + 1) − y(i)| ≤ L·|x(i + 1) − x(i)|; слишком крутая функция не допускает такого интерполятора — `robust_interpolation_lipschitz_floor`, `no_lipschitz_interpolator_of_steep`
- [Speedrun.lean](Hagi/Pretraining/Speedrun.lean) — изменение суммы экспонент при сдвиге одного логита вычисляется точно; при положительной исходной сумме изменение CE выражается как целевой член — `cePartition_move`, `ceLogit_move_change`
- [SyntheticPretrain.lean](Hagi/Pretraining/SyntheticPretrain.lean) — при достижимости порога и монотонности C индекс TimeToCapability является первым с τ ≤ C, до него C < τ, а после него порог сохраняется. — `time_to_capability_correct`

## Hagi/Probability/

- [AdaptiveSuccess.lean](Hagi/Probability/AdaptiveSuccess.lean) — на конечном независимом произведении, для X_{i,v} ∈ [0,1], общего пола SuccessFloor(p, X, p₀), n > 0 и t > 0 вероятность события — `adaptive_success_count_floor`
- [AnchorRelay.lean](Hagi/Probability/AnchorRelay.lean) — эстафета якорей M₀ → M₁ → … → M_K для функции расстояния D (рефлексивность, симметрия, треугольник; tvDef — пример через tvDist): телескоп дрейфа d(M_K, P*) ≤ d(M_0, P*) + Σ_{j<K} d(M_j, M_{j+1}) — без внешнего якоря сумма дрейфов единственная граница. — `Dist`, `chain_le_sum`, `relay_telescope`, `tvDist`
- [Azuma.lean](Hagi/Probability/Azuma.lean) — лемма Хёфдинга для префикса ограничивает MGF условно центрированной величины с −c ≤ X ≤ c через e^(λ²c²/2); MGF-версия Азумы по префиксным условным средним даёт — `hoeffding_lemma_prefix`, `azuma_mgf`
- [Catoni.lean](Hagi/Probability/Catoni.lean) — ψ сжимает к нулю: `ψ(x) ≤ x` при `x ≥ 0`, `ψ(x) ≥ x` при `x ≤ 0` (влияние выброса ограничено логарифмом, а не x). — `psi_squeeze`
- [CertifiedEstimator.lean](Hagi/Probability/CertifiedEstimator.lean) — для независимых X_i ∈ [0,1]: односторонний хвост суммы центрирований имеет границу — `hoeffding_chernoff`, `hoeffding_tail`, `hoeffding_two_sided`
- [ChernoffCGF.lean](Hagi/Probability/ChernoffCGF.lean) — для положительных q: ln Σ q·e^(c·g) = c·μ + ln Σ q·e^(c·(g−μ)); нормировка q в этой алгебраической формуле не требуется. — `cgf_centering`
- [Concentration.lean](Hagi/Probability/Concentration.lean) — The Ville-channel premise record: the anytime-valid side of the unified API. A significance level (α), a filtration, an e-process `L` with the supermartingale / nonnegativity / unit-budget premises — the premise shape of `Hagi.Contracts.VilleMonitor.EProc… — `ConcVilleChannel`
- [ConditionalSuccess.lean](Hagi/Probability/ConditionalSuccess.lean) — при 0 < δ < 1, измеримости, значениях S_t ∈ [0,1] и независимости по i сумма успехов с вероятностью не меньше 1 − δ ограничена — `success_count_lower`, `success_count_lower_p0`, независимости
- [DiscreteVille.lean](Hagi/Probability/DiscreteVille.lean) — anytime-стоп со сдвигом: если E_q e^{Y} ≤ e^{κ}, то P[∃ t ≤ n: Σ_{i<t} Y_i ≥ t·κ + ln(1/δ)] ≤ δ; порог обязан содержать t·κ — при κ > 0 порог ln(1/δ) без сдвига границу δ не даёт (Map≠Territory: код 0f0d1e1 взял ln 20 без t·κ при λ из Bennett). Любая мажоранта E e^{Y} ≤ 1 + κ (Bennett, ψ-Бернстайн) — посылка через 1 + κ ≤ e^κ. — `anytime_stop_shifted`, `anytime_stop_of_mgf_le`
  | `exp_sum_rademacher`/`anytime_sum_units_fails` | **анти-пример единиц anytime-стопа** (TO-CODE 13g): при суммировании Y по m элементам окна и κ = ψ(λc)/4 для одного окна `E e^{Y−κ} = cosh(λc)^m/e^κ > 1` — не супермартингал, FPR → 1; корректно — среднее по окну (`ANYTIME_MODE = mean`) | proved |
  | `exp_le_chord`/`cosh_dominate_bounded` | **Антиконсервативная κ (OmniHAGI v2 §А.2)**: для d ∈ [−c,c], E[d] ≤ 0, λ ≥ 0: E[e^{λd}] ≤ cosh(λc) (хордовое неравенство + выпуклость exp) ⇒ κ_max = ln cosh(λc) ≈ (λc)²/2, а не (e^{λc}−1−λc)/4 (занижение в 3.8× при λc = 0.15) | proved |
  | `positive_drift_mgf_gt_one` | **StitchingEProcess (OmniHAGI v2 §А.4)**: при E[X] > 0 и λ > 0, E[e^{λX}] > 1 (Jensen) ⇒ улучшение train-loss НЕ является нулевым супермартингалом — в e-process допустимы только мартингальные лог-факторы holdout-дрейфа | proved |
  | `mean_window_bound`/`cosh_dominate_mean_window` | **13g закрыт (mean-режим anytime)**: среднее окна d̄ ∈ [−c, c] — тот же bound, что у элементов; κ_w = ln cosh(λc) валидна для λ·d̄ без множителя m (sum-режим требовал бы λcm < 3) | proved |
- [DiscreteVilleConditional.lean](Hagi/Probability/DiscreteVilleConditional.lean) — условный Ville: приращения X_t(ω_{<t}, v) зависят от истории; L_{t+1} = L_t·e^{X_t}; при ∀t ω Σ_v q(v)e^{X_t(ω,v)} ≤ 1 процесс — супермартингал, остановленный при первом пересечении L_{t+1} ≥ a (флаг (ℝ × Bool), реактивен) ⇒ P[∃t ≤ n: L_t ≥ a] ≤ 1/a (a > 1). Делает законным адаптивный λ_t по прошлым данным (выборочная σ̂² по ω_{<t}) — закрывает 13e без априорного бюджета. — `stoppedC_step_le`, `hitC_mono`, `ville_conditional`
- [EmpiricalBernstein.lean](Hagi/Probability/EmpiricalBernstein.lean) — Оценка экономии: `ln(2m/α) − ln(m/α) = ln 2` — константа, не зависящая от m и α. — `eb_one_sided_log_gap`
  | `eb_all_states` | сквозная EB-граница: все m оценённых состояний внутри `ε(L=ln(2m/α))` с вероятностью ≥ 1−α (union bound, без независимости) — paired_margin_eb(n_states) | proved |
  | `eb_union_log_form`/`union_bound_complement` | paired_margin_eb с n_states: L = ln(2m/α) — EB + union bound по m состояниям (код точен) | proved |
  | `repair_accept_sound` | на «хорошем» событии EB принятие с `μ̂ > ε` при `μ ≤ 0` невозможно ⇒ риск ложного принятия ≤ α (gain > margin) | proved |
  | `eb_all_states_multidomain`/`multidomain_log_understated` | worst-domain гейт: m = e·d серий, L = ln(2ed/α); n_states = e занижает на ln d (риск ≤ d·α) | proved |
  | `eb_one_sided_of_two`/`eb_one_sided_log_gap` | двусторонняя EB ⊃ односторонняя; экономия ln 2 (не требуется) | proved |
- [EntropyConvexity.lean](Hagi/Probability/EntropyConvexity.lean) — для положительных a, b: Σa·ln(Σa/Σb) ≤ Σ a·ln(a/b); KL выпукла по первому аргументу при 0 < λ < 1 и положительных — `log_sum_ineq`, `kl_convex_first`
- [ExpChord.lean](Hagi/Probability/ExpChord.lean) — хорда экспоненты есть псевдоним Hagi.Foundations.exp_chord_r; для положительного нормированного q и a ≤ g ≤ b, a < b, центрированный MGF ограничивается хордой между a — `exp_chord`, `Hagi.Foundations.exp_chord_r`, `hoeffding_chord_mgf`
- [FannesPinsker.lean](Hagi/Probability/FannesPinsker.lean) — **CMI iteration** (final assembly of the bounded-CMI route): given per-pair swap gaps `Δ i`, each bounded by its stability term plus information term (`Δ i ≤ stab i + 2√(KL i)` — the `gen_pair_bound` sup-pair bound), the AVERAGE gap obeys the square-root ra… — `cmi_iteration`
- [FiniteBayes.lean](Hagi/Probability/FiniteBayes.lean) — свидетельство наблюдения вычисляется как Σ_x p₀(x)·K(x, y); при положительном свидетельстве апостериорная вероятность p₀(x)·K(x, y) нормируется этим свидетельством, а — `observationEvidence_eq_sum`, `posterior_apply`
- [FiniteEM.lean](Hagi/Probability/FiniteEM.lean) — центральное разложение выражает CE(q, jointMass(model)) − H(q) как −log evidence + KL(q, posterior) при положительном свидетельстве наблюдения и supp(q) ⊆ supp(posterior). — `ceDef`, `jointMass`, `entDef`
- [FiniteLogScore.lean](Hagi/Probability/FiniteLogScore.lean) — при неотрицательных нормированных p, q и поддержке (p_x > 0 → q_x > 0): KL(p‖q) ≥ 0, а равенство нулю эквивалентно — `klDef_nonneg_of_support`, `klDef_eq_zero_iff_of_support`
- [FiniteMultiEM.lean](Hagi/Probability/FiniteMultiEM.lean) — при положительных свидетельствах наблюдения и включениях поддержек старых апостериорных законов в новые суммарное убывание отрицательного — `total_negativeLogEvidence_drop_eq`
- [FisherRowScore.lean](Hagi/Probability/FisherRowScore.lean) — Изотропный вход (`XᵀX = σ²·B·I`): Fisher-балл пропорционален норме ошибки, `rowFisherScore = σ²·‖e‖²` — ранжирование строк по Фишеру совпадает с ранжированием по норме, выигрыша нет. Измерено (scripts/ab_fisher_rows.py): внутренние матрицы HAGI_v2 с RMS-нор… — `rowFisherScore_isotropic`
  | `fisher_eq_rotate_logits`/`rowFisherScore_eq_rotate` | **Fisher-эквилибрированный поворот Адамара**: `(X D⁻¹ H)(Wᵀ D H)ᵀ = X W` точно (D — диагональ энергий каналов, поглощается RMSNorm); после эквилибрования `rowFisherScore (X D⁻¹) e = ‖e‖²` — поворот не смешивает каналы разной энергии (устраняет отзыв поворота на анизотропных входах) | proved |
- [Freedman.lean](Hagi/Probability/Freedman.lean) — при |X| ≤ b, нулевом условном среднем, Σq·X² ≤ σ и λ ≥ 0 MGF не превосходит e^(λ²·σ·e^(λ·b)/2); итерация этой границы по — `freedman_lemma_prefix`, `freedman_mgf`
- [GibbsCooling.lean](Hagi/Probability/GibbsCooling.lean) — при T > 0 и зазоре E(v*) + δ ≤ E(v) для всех v ≠ v* доля Гиббса минимизатора не меньше 1 − |V \ {v*}|·e^(−δ/T). формулировка — `gibbs_concentration`
- [GibbsCore.lean](Hagi/Probability/GibbsCore.lean) — **Optimal Gibbs weights over the simplex (mirror-descent bound)**: for every probability vector q and every loss profile `L` at inverse temperature `T > 0`, `⟨L⟩_q + T · Σ v, q v · log (q v) ≥ - T · log Σ v, exp(-L v / T)`. This is the exact optimization … — `gibbs_optimal_bound`
- [KLSBridge.lean](Hagi/Probability/KLSBridge.lean) — для неотрицательной нормированной q, C ≥ 0, из посылки Пуанкаре для каждого направления и оценки чувствительности (sens(a, x))² ≤ L²·sqN(a) следует — `gradCovBound`
- [LinkedFlip.lean](Hagi/Probability/LinkedFlip.lean) — переход представляется как (ν.map(eventMask(neighbors)))(x ⊕ y); для ν = pure(none) канал оставляет x на месте, а для pure(some(a)) применяет — `linkedChannel_apply`
- [MacroButterfly.lean](Hagi/Probability/MacroButterfly.lean) — «эффект бабочки» при сжатии 0 → k: макро-состояние T : V → W, push p T w = Σ_{T v = w} p v; Σ_w push = Σ_v p, p v ≤ push p T (T v), H(T X) = −Σ_v p_v·ln p_{T v}. — `push`, `push_sum`, `push_self_le`, `ent_push`
- [MarkovPathSupport.lean](Hagi/Probability/MarkovPathSupport.lean) — если начальная точка принадлежит поддержке initial и первые k ≤ T переходов принадлежат поддержкам ядер, существует полная история в поддержке — `historyLaw_support_of_path`
- [MirrorHedgeMWU.lean](Hagi/Probability/MirrorHedgeMWU.lean) — MWU/Hedge с потерями ℓ ≥ 0: при η·ℓ ≤ 1/2 log-потенциал ≤ 2·√(η·ℓ̄·ln K) и regret ≤ √(2T·ln K); при клипе ℓ ≤ L достаточно η ≤ 1/(2L) (код: клип 10, η = 0.05 — ровно граница); оптимальная propensity по нормам потерь минимизирует MSE оценки. — `mwu_sqrt_bound`, `mwu_small_of_clip`, `selectedLoss_optimalPropensity_mse_le`
- [MomentBounds.lean](Hagi/Probability/MomentBounds.lean) — для положительного нормированного q и a ≤ g ≤ b: Var(g) ≤ (b−a)²/4, среднее абсолютного отклонения не превышает (b−a)/2, а также — `popoviciu_var`, `popoviciu_abs_dev`
- [NoiseTemperature.lean](Hagi/Probability/NoiseTemperature.lean) — при непустом наборе из b элементов среднее batchMean равно popMean; далее даётся точное — `batchMean_unbiased`, `batch_variance_eq`
- [Optimality.lean](Hagi/Probability/Optimality.lean) — **Измельчение сетки не портит границу**: если `S ⊆ S'` и `α ≤ α'` на `S`, то `leCam_multi_point` на `(S', α')` даёт не меньшую нижнюю границу — дискретный аналог предельного перехода к непрерывному Le Cam (уточнение сетки пересечения носителей может только … — `leCam_grid_refine`
- [OptimalityFamily.lean](Hagi/Probability/OptimalityFamily.lean) — **аудит А.2**: класс в `skip_optimal_on_family` (маргинал + условная таблица) — синглтон (`family_eq_singleton`: `p = p₀`). Нетривиальная замена `CondFamily` (фиксирована только `conditionalRow`, маргинал свободен): `p0_mem_CondFamily`, `conditionalRow_sum`, `CondFamily_mem_iff` (для любого маргинала m — элемент `m x·cond p₀ x y`), `cond_family_lower_zero` (без реального Budget нижняя граница `L = 0` тривиальна — оптимизация содержательна только при бюджете).
  | `CondFamily'`/`point_marginal_mem_CondFamily'`/`kl_le_uniform'`/`kl_point_marginal_ge`/`uniform_marginal_optimal_cond'` | **нетривиальная оптимальность на невырожденном классе**: на нестрогом условном семействе (свободный маргинал) равномерный маргинал `q* = (1/|X|)·p₀(·|x)` оптимален: `KL(p‖q*) ≤ ln|X|` ∀p, и ∀q ∃x*: `KL(δ_{x*}p₀‖q) = −ln q_X(x*) ≥ ln|X|` — `U = L = ln|X|` (замена вырожденного `skip_optimal_on_family`) | proved |
- [PMFBridge.lean](Hagi/Probability/PMFBridge.lean) — равенство двух явных сумм probAccept и bernPoly; биномиальные веса C(n, j)·p^j·(1−p)^(n−j). — `probAccept_eq_bernPoly`, `bernPoly`, `binomWeight`
- [PairedGain.lean](Hagi/Probability/PairedGain.lean) — Следствие для кода (c8f2c17): δ/2 на каждое условие ⇒ ложный приём ≤ δ. — `admit_two_conditions_half_delta`
- [PmiPinskerLower.lean](Hagi/Probability/PmiPinskerLower.lean) — **аудит §4.5**: построчная Pinsker-нижняя граница для низкорангового скипа PMI (вместо тривиальной σ_{r+1}/√(mn)): kl_row_decomp (chain rule при равных маргиналах), kl_ge_weighted_row_tv (KL ≥ (1/2)Σ_x p(x)·TV_x² через pinsker_sqrt_kl + one_minus_bc_le_half_kl).
- [RankedStopRouting.lean](Hagi/Probability/RankedStopRouting.lean) — если каждый поддерживаемый нетерминальный переход выполняет R(a, b) и строго увеличивает rank, терминальные строки являются pure(a), rank(a) ≤ B и B ≤ T, то — `PMF.pure`
- [RelativeDivergenceGate.lean](Hagi/Probability/RelativeDivergenceGate.lean) — **Независимая сертификация ствола обязательна**: q_mix = p (нулевая дивергенция смеси) не гарантирует малой дивергенции структурного канала. — `trunk_vs_cache_not_implied`
- [SphericalAngle.lean](Hagi/Probability/SphericalAngle.lean) — при n > 0: Ω(n+2) = (2π/n)·Ω(n); чётная ветвь ограничивается геометрически от 8, нечётная — от 9. — `sphericalAngle_add_two`, `sphericalAngle_even_geo`, `sphericalAngle_odd_geo`
- [StationaryFlatness.lean](Hagi/Probability/StationaryFlatness.lean) — для натуральнозначного X ≤ M на конечном вероятностном пространстве E[X] = Σ_{k<M} P(X ≥ k+1). — `tail_sum_identity`
- [Substrate.lean](Hagi/Probability/Substrate.lean) — Следствие для ожиданий: `expD` на постоянных условных весах — сумма вида `prodE`. — `expD_const`
- [ThermoBridge.lean](Hagi/Probability/ThermoBridge.lean) — реализованный SNR записывается как квадрат среднего, делённый на дисперсию batchMean; snr(g, B) = B·snr(g, 1) точно. — `snr_realized`, `snr_linear`
- [TotalCorrelationGap.lean](Hagi/Probability/TotalCorrelationGap.lean) — закон сохранения сложности блоковой дистилляции: для строго положительного p на X×Y и независимого предиктора indepProd p (x,y) = p_X(x)·p_Y(y) зазор CE(p, p_X⊗p_Y) − CE(p, p) = Σ_x p_X(x)·KL(p(·|x) ‖ p_Y) — взаимная информация I(X;Y). — `indep_gap_eq_mutual`
- [ValCost.lean](Hagi/Probability/ValCost.lean) — Стоимость валидации: `c₁·n + c₂·r(n)`. — `cost`
- [VilleGridDelay.lean](Hagi/Probability/VilleGridDelay.lean) — Для `τ j = j²`: задержка `2j + 1`. — `delay_pow_two`
- [ZeroFailureCert.lean](Hagi/Probability/ZeroFailureCert.lean) — **Дизъюнктный контекст**: `p_{X|a,b} = p_{X|a}` ⇒ `I(b;X|a) = 0`, `Ifull = IA`. — `disjoint_cache_Ifull_eq_IA`

## Hagi/Runtime/

- [BF16Delta.lean](Hagi/Runtime/BF16Delta.lean) — код и декодирование задают все конечные BF16-коды с точным значением в ℚ, включая signed zeros и subnormals; для каждого рационального аргумента строится ближайший код без — `Code`, `decode`, `exists_IsNearest`
- [CertChecker.lean](Hagi/Runtime/CertChecker.lean) — Soundness of the trajectory fold: if every element of a passing certificate list describes the real transitions `t j → t (j+1)` of a system (and floors are kept along the way), then the ONE certified telelescope applies — the terminal objective is bounded b… — `checkTrajectory_sound`
- [ContextDictionary.lean](Hagi/Runtime/ContextDictionary.lean) — Контекст с противоречием не отвечает никогда: добавление наблюдений не превращает отказ в ответ. — `answer_none_of_contradiction`
- [ControllerGates.lean](Hagi/Runtime/ControllerGates.lean) — при τ > 0 логитный диапазон масштабируется линейно; при τ ≥ 1 квадратичная величина range²/8 сокращается, а нормализация — `logitRange_scale`, `variance_gate_contract`, `variance_gate_normalize`
- [TernaryExact.lean](Hagi/Runtime/TernaryExact.lean) — при s > 0 ошибка внутри диапазона ограничена s/2, а вне его |x − qTern(s, x)| = |x| − s точно; полная ошибка разлагается. — `qTern_error_in`, `qTern_error_out`, `ternary_split_bound`
- [TwoCutoffAccum.lean](Hagi/Runtime/TwoCutoffAccum.lean) — После n одинаковых малых шагов r: `W·b + acc = W₀·b + acc₀ + n·r` — ни один шаг не потерян (наивное округление теряло бы шаги меньше ULP). — `iterate_invariant`
- [VennPacking.lean](Hagi/Runtime/VennPacking.lean) — The shared-scale variant: thirteen payload bytes plus one shared scale byte — fourteen bytes. — `sharedScaleVennBytes`

## Hagi/Semantics/

- [CanonicalParams.lean](Hagi/Semantics/CanonicalParams.lean) — Тождественный проектор законен (свидетель). — `idProj`
- [DerivedStateCoherence.lean](Hagi/Semantics/DerivedStateCoherence.lean) — The repair is a no-op on derived states: `repairGrowth` fixes the state (`growth_repair_fixes_coherent`). — `derived_repair_fixes`
- [FunctionalState.lean](Hagi/Semantics/FunctionalState.lean) — БЕЗ КВАНТОВАНИЯ: два последовательных шага СТРОГО убывают энергию (0<η<2, η≠1, ненулевой остаток) — обструкция GrowthState НЕ переносится на функциональное состояние: продуктивная многошаговая динамика возможна. — `fs_two_steps_productive`
- [MemorySemantics.lean](Hagi/Semantics/MemorySemantics.lean) — RAM-корректность записи. -/ ram : RamWriteCert S i v /-- Допуск контроллера (novelty ∧ gain). -/ admitted : Hagi.Growth.admit c /-- Звучность допуска: из сертификата следует строгий запас полезности (gain покрывает стоимость+риск+запас) — «необходимый запас… — `certified_gain_margin`
- [Split.lean](Hagi/Semantics/Split.lean) — Independence, concretely: the SAME model part combined with the two objective parts yields genuinely different semantics — the squared-difference semantics is zero at the witness while the cross-entropy semantics is strictly positive there. — `objectives_differ`
- [StateUnification.lean](Hagi/Semantics/StateUnification.lean) — Канонический шаг проецируется в ТОЧНЫЙ рисковый закон ledger'а GrowthState (начисление opRisk, как у `trainStep_risk`). — `toGrowthState_canonicalTrainStep_risk`
- [XorConjugate.lean](Hagi/Semantics/XorConjugate.lean) — семейство T_{k,c}(x) = ((x ⊕ k) + c mod 256) ⊕ k: T_{0,0} = id; заявленная в аудите HAGI-Prime формула (((x ⊕ 37) + 253) mod 256) ⊕ 37 закону i ↦ (3·i mod 256) ⊕ 0x5A не равна (i = 0: 7 ≠ 90). Переборные факты (семейство не замкнуто по композиции; закон не представим) — native_decide, вне ALLAXIOMS-гейта, в NOTES. — `T_id`, `T_37_253_ne_xor_shifted`

## Hagi/Sparsity/

- [SparseStep0.lean](Hagi/Sparsity/SparseStep0.lean) — If `∑ i ∈ sᶜ, c i ^ 2 < tol ^ 2`, then the sparse merge is within tol of the dense merge: `‖(∑ i, c i • v i) - ∑ i ∈ s, c i • v i‖ < tol`. — `sparse_step0`

## Hagi/Spectral/

- [RankGrowth.lean](Hagi/Spectral/RankGrowth.lean) — If the k growth directions u are each orthogonal to every protected gradient `g i`, then every update d in their span satisfies all hard SafeQP constraints (`ε = 0`): zero interference with the old domains. — `span_growth_zero_interference`

## Hagi/StatMech/Hopfield/

- [CharPatterns.lean](Hagi/StatMech/Hopfield/CharPatterns.lean) — charEnergy(v) = ⟨v, v⟩/2 через полный набор характеров. — `charEnergy_eq`
- [Concentration.lean](Hagi/StatMech/Hopfield/Concentration.lean) — норма спинов равна √N, а при N ≠ 0 энергия любой конфигурации ограничена frobSq(J)/2. — `eunorm_spins`, `energy_le_frob`
- [LowerBound.lean](Hagi/StatMech/Hopfield/LowerBound.lean) — при N > 0 существует спиновая конфигурация с максимальной энергией; для любого σ₀ e^(β·energy(σ₀)) ≤ Z. — `exists_max_energy`, `partition_ge_witness`
- [Model.lean](Hagi/StatMech/Hopfield/Model.lean) — в конечном объёме определены спины (векторы битов длины N), энергия energy(N, K, J, σ), статистическая сумма и плотность свободной энергии; термодинамический предел не вводится.
- [SubMemory.lean](Hagi/StatMech/Hopfield/SubMemory.lean) — энергия подмножества выражается как (∑_{w∈S} ⟨charProjR(w, v), charProjR(w, v)⟩)/2. — `subsetEnergy_eq`

## Hagi/State/

- [CanonicalTrainState.lean](Hagi/State/CanonicalTrainState.lean) — АДАПТЕР (TaskId-параметризован): сертифицированный Progress-шаг на каноническом состоянии — шаг общего ядра `Hagi.Cert.CertStepGen`. Один инстанс показывает, что ядро может вести это состояние; delta-канал — нулевой уровень (посылки потребителя). — `fullStepCert_toCertStepGen`
- [CeLedgerRel.lean](Hagi/State/CeLedgerRel.lean) — Следствие: для любого рефлексивного `G` на CE-наблюдениях найдётся контрпара. — `no_ce_predicate_implies_full_descent`
  | `dual_trust_damp_l2`/`dual_trust_beta_bound`/`dual_trust_damp_l1`/`dual_trust_beta_bound_l1` | **DualTrust (позитивное замыкание)**: при сертифицированном ΔE ≥ 0 демпфер буфера β = min(1, √((‖m‖²+ΔE/(2λ))/‖m_raw‖²)) даёт Φ' + ΔE/2 ≤ Φ — без зажима шага; L1-версия для `fullObjective` CanonicalTrainState; β-формула удовлетворяет посылке | proved |
- [EvalBindingCert.lean](Hagi/State/EvalBindingCert.lean) — Machine-side drop honesty: with a rounding bridge over the canonical evaluation, the machine-reported drop differs from the certified bound `L_before − L_after` by at most `2·eps_eval` (no `machine = real` pretense). — `fullEvalCert_machine_drop`
- [LyapunovBuffer.lean](Hagi/State/LyapunovBuffer.lean) — **критический дефект §5.A.1**: fullObjective = energy + Σ|m| + Σ|v| не убывает по валидным шагам (bufferNorm_breaks_descent: Δf = −7/16, Δ|m| = +1/2 ⇒ Δfull = +1/16; fullObjective_not_descent_target — ни при какой f). Исправление: потенциал STORM Φ(w,m) = f(w) + c(m − f'(w))²: phi_at_grad, momentum_closes_gap (шаг момента сжимает разрыв в (1−β) раз), phi_mono (монотонность). TO-CODE 72.
- [MemoryCycle.lean](Hagi/State/MemoryCycle.lean) — Консолидированное качество: при измеряемой L-Lipschitz-посылке на функцию потерь (по Frobenius-норме весов) и per-block бюджетах замены εᵢ, изменение потери от квантованной консолидации ≤ L·√(k·Σ εᵢ). — `consolidation_quality_bound`
- [StateRoles.lean](Hagi/State/StateRoles.lean) — HOLD в форме ядра: opt-компонента `StateWithOptimizer` неизменна. — `hold_kernel_opt`
- [TrainState.lean](Hagi/State/TrainState.lean) — Скалярный агрегат разрешён для маршрутизации, но НЕ заменяет покомпонентный контроль (§4.2): определён отдельно. — `qualityScalar`
- [TrainTrajectory.lean](Hagi/State/TrainTrajectory.lean) — Смешанный прогон длины T: каждый шаг — либо Progress со спуском, либо Hold (тождество на состоянии, нулевые d/e). Тот же телескоп; ненулевые drop'ы только на progress-шагах. — `with_holds_bound`
- [Transition.lean](Hagi/State/Transition.lean) — шаг обучения оставляет качество и его покомпонентное значение неизменными; даёт точный квадратичный закон — `trainStep_quality_unchanged`, `trainStep_evaluate_unchanged`, `trainStep_energy_identity`
- [Views.lean](Hagi/State/Views.lean) — Спецификация view: budget читает ровно budgetOf канона. — `toSystemMetrics_budget`

## Hagi/Step/

- [AdamDirection.lean](Hagi/Step/AdamDirection.lean) — При `e0 = w 0` (копия стартовых весов) и `|d| ≤ 1` вклад `w 0` убывает как `d^k`. — `ema_init_copy_share_le`
- [AdamRel.lean](Hagi/Step/AdamRel.lean) — With a gradient-scale increase (`v0 <= s^2`) the Adam-Rel bias-corrected second moment of the first step is at least the stale global one: the global step is oversized by the ratio. — `rel_vhat_ge_global`
- [AdamSNR.lean](Hagi/Step/AdamSNR.lean) — A fixed per-row rate measured before a gradient rescale `g → c·g` makes the step grow linearly in c — the Adam-Rel / AdaShift failure mode of schedule-frozen second-moment surrogates. — `fixed_rate_step_scales`
- [ArmijoAcceptance.lean](Hagi/Step/ArmijoAcceptance.lean) — из направленности ⟨g, d⟩ ≤ −c₁‖d‖², c₁ > 0, α > 0 и квадратичной гладкости следует J(α·d) ≤ J(0) − (c₁ − L·α/2)·α·‖d‖². — `armijo_sufficient_decrease`
- [BatchBudget.lean](Hagi/Step/BatchBudget.lean) — при m > 0, σ ≥ 0, 0 < δ ≤ |K| вычисляется noiseEps² = σ²·‖d‖²·(2·ln(|K|/δ)/m). — `noiseEps_sq`
- [CPUFreeze.lean](Hagi/Step/CPUFreeze.lean) — по определению безопасного шага CPU-компонента обновления — нулевая. — `cpu_frozen`
- [CausalFilter.lean](Hagi/Step/CausalFilter.lean) — при равенстве числа q-головок и kv-головок (kvOf — биекция) оценки внимания GQA и MHA совпадают; сюръективная группировка даёт |KV| ≤ |Q|. — `gqa_shared_score`, `gqa_cache_card`
- [Compound.lean](Hagi/Step/Compound.lean) — при α > 0, D, J ≥ 0, D < G₀, ε > 0, измеренных оценках c(t) ≤ α·G(t) + J, G(t) ≤ D + (G₀−D)·a^t и a ≤ ε/(α·(G₀−D)) ограничивается именно c(1) через
- [DirectionProvider.lean](Hagi/Step/DirectionProvider.lean) — The SafeQP bridge: a solver output `(d, λ)` with KKT residuals at most `ε`, multiplier bounded by `Λ`, and trust radius `Δ` set so that the certified radius fits the margin budget, satisfies the frozen `safeqp_trust_region` certificate with the residual-der… — `safeqp_kkt_trust_region`
- [Dominate.lean](Hagi/Step/Dominate.lean) — скалярное произведение ⟨g_i, d⟩ раскладывается на компоненту вдоль g_s и остаток. При положительных нормах, ‖d‖·‖g_s‖/2 ≤ ⟨d, g_s⟩ и ⟨g_i, g_s⟩ ≤ −‖g_i‖·‖g_s‖/4 доказывается регрессия
- [ErrorFeedback.lean](Hagi/Step/ErrorFeedback.lean) — ТЕРНАРНАЯ ИНСТАНЦИАЦИЯ (bounded-error): если скалярный квантователь имеет равномерную покоординатную ошибку ≤ δ (форма факта `Hagi.Runtime.TernaryExact.qTern_error_in`: для тернарного округления `qTern s` с in-range входом |qc x − x| ≤ s/2), то поднятый век… — `coordLift_bounded_error`
- [FrobeniusLMO.lean](Hagi/Step/FrobeniusLMO.lean) — при G ≠ 0, η > 0, λ > 0, квадратичной верхней оценке и η < 2⟨G, G⟩/(λ‖G‖²) получается L' < L. — `sgd_stable_step`
- [GPM.lean](Hagi/Step/GPM.lean) — при условии ортогональности ΔW к старым входам xs для любого W и каждого старого входа (W+ΔW)·xs_k = W·xs_k. — `gpm_zero_forgetting`
- [GPMFreeRatio.lean](Hagi/Step/GPMFreeRatio.lean) — ρ_free(U, g) = ‖(I − UUᵀ)g‖² / ‖g‖² — доля градиента в свободном подпространстве GPM; ρ ≤ τ ⇔ проекция выбрасывает ≥ (1 − τ)·‖g‖²; после точного роста градиент в новых координатах имеет ρ = 1; сигнал шага ⟨g, Pg⟩ = ‖Pg‖², τ — допустимая доля потери сигнала; матричный ρ = взвешенное среднее столбцовых ρ (совпадает с кодом). — `rhoFree`, `rhoFree_le_iff_lost`, `rhoFree_eq_one_of_orth`, `dot_projOut_self`, `signal_share_le`, `rhoFree_matrix_eq`
  | `proj_norm_sq_eq_rhoFree`/`widen_min_rho_step_bound` | **WIDEN_MIN_RHO (HAGI_v2 fced513)**: ‖g_⊥‖² = ρ_free·‖g‖²; при ρ_free ≤ ρ_min следующий GPM-шаг ≤ √ρ_min·‖g‖ (ρ_min = 0.025 ⇒ ≤ 0.158‖g‖) — расширение без роста ρ_free не окупается | proved |
  | `widen_payback_iff` | **Окупаемость widen за k шагов**: 2λ_B·δB ≤ k·η·√ρ_min·gmin² ↔ ρ_min ≥ (2λ_BδB/(kη gmin²))² — нижняя граница WIDEN_MIN_RHO, при которой widen платит за себя за k GPM-шагов (14p × widen_min_rho) | proved |
  | `widen_payback_dB_upper` | **Следствие при ρ ≤ 1**: окупаемость widen требует δB ≤ k·η·gmin²/(2λ_B); k=50, η=1e-3, gmin=0.5 → δB ≤ 6.3e-3; gmin=0.1 → δB ≤ 2.5e-4 — widen'ы с δB ≈ 0.02 (dparams/P, +25% ширины) не окупаются, WIDEN_MIN_RHO=0.025 их пропускает | proved |
  | `widen_payback_selfconsistent` | **Самосогласованный размер блока роста**: при ρ_free = δB/λ_B (новые оси свободны) окупаемость ⇔ δB ≤ (k·η·gmin²/(2λ_B))² — квадратичная граница замыкает «малый блок → мало свободы» и «большой → дорого» | proved |
  | `gpm_step_descent_linear`/`widen_payback_linear` | **Исправление widen_payback_iff**: GPM-шаг даёт ΔE ≥ (ρ·‖g‖²/2)·η (линейно по ρ, не √ρ) ⇒ окупаемость widen: ρ ≥ 4λ_B·δB/(k·η·gmin²) — порог линейный, при δB ≤ 1e-3 widen окупается (14t–14v были квадратичны и занижены) | proved |
- [GPMProjection.lean](Hagi/Step/GPMProjection.lean) — Незащищённая компонента: при `dC ⊥ U` — `projOut W' = (1 − c)·projOut W − dC`: спад действует только на неё, а весь градиент dC (ортогональный старым выходам) попадает в незащищённую часть. — `decay_unprotected`
  | `dot_halfr`/`projOut_avg`/`projOut_avg_norm_le` | **projOut линеен по градиенту**: projOut((a+b)/2) = (projOut a + projOut b)/2; ‖projOut merged‖ ≤ (‖projOut a‖ + ‖projOut b‖)/2 — GPM-защита после merger (Коши–Буняковский для dot) | proved |
  | `gpm_polar_kernel_pow`/`gpm_polar_kernel_poly` | **Порядок GPM → Polar**: при U·G = 0 полярный многочлен p(GGᵀ)·G сохраняет левое ядро точно (U·(GGᵀ)^j·G = 0 ∀j); обратный порядок теряет ортогональное выравнивание | proved |
- [GPMRank.lean](Hagi/Step/GPMRank.lean) — При убывающем выпуклом tail (приращения убывают по модулю) и E с неубывающими приращениями остановка устойчива: следующий ранг тоже не улучшает затраты. — `stop_stable`
- [GaugeBalance.lean](Hagi/Step/GaugeBalance.lean) — Мёртвое множество в знаковой модели (Lu–Shin–Su 2020, Rister–Rubin 2020): нейрон с одним входом `x > 0` и случайным знаковым весом мёртв ровно при отрицательном знаке — доля `1/2`. Независимые знаки на `L` слоях дают `2^L` равновероятных назначений и лишь о… — `dead_one_input_fraction`
- [GradCentralization.lean](Hagi/Step/GradCentralization.lean) — сумма центрированного градиента равна нулю; Σ g² = Σ (gc g)² + |V|·(popMean g)². — `gc_zero_sum`, `gc_pythagoras`
- [GradClip.lean](Hagi/Step/GradClip.lean) — при R ≥ 0 норма обрезанного градиента не превосходит R; при ‖g‖ ≤ R обрезка оставляет g на месте; при R ≥ 0 обрезка идемпотентна. — `clip_norm_le`, `clip_eq_of_le`, `clip_idem`
- [HybridState.lean](Hagi/Step/HybridState.lean) — если слот равен устаревшему g₀, существует bias, для которого слот = g_t + bias и ‖bias‖ = ‖g₀ − g_t‖; доказана только эта одношаговая алгебра. — `stale_momentum_bias`
- [Joint.lean](Hagi/Step/Joint.lean) — при L > 0, g ≠ 0, ⟨g_c, g⟩ < 0, двусторонней квадратичной посылке −L‖v‖² ≤ vᵀH_c v ≤ L‖v‖² и 0 < lr < 2|⟨g_c, g⟩|/(L‖g‖²) приращение quadIncr
- [JointPreserve.lean](Hagi/Step/JointPreserve.lean) — верхняя траекторная оценка разнообразия через стартовое разнообразие и геометрическую сумму инъекций; сама по себе она не даёт положительного нижнего порога. — `diversity_noncollapse`
- [LazyAdam.lean](Hagi/Step/LazyAdam.lean) — d-кратная итерация x ↦ β₂·x равна β₂^d·v₀; аналогичная формула для траектории момента. — `lazyDecay_exact`, `dense_m_decay`
- [LiveDeltaSafe.lean](Hagi/Step/LiveDeltaSafe.lean) — при L_i > 0, ε_i ≥ 0, η ≥ 0, d ≠ 0, квадратичной посылке и η ≤ максимального безопасного η для (g, ε, L, d) доказано ΔL_i ≤ ε_i для всех защищаемых целей. — `safe_update_window`
- [LrRestart.lean](Hagi/Step/LrRestart.lean) — Суммарная чувствительность к данным нового домена `∑ η_t` при перезапуске не меньше. — `sum_eta_le`
- [MDLThreeCurrency.lean](Hagi/Step/MDLThreeCurrency.lean) — изменение MDL-цели равно изменению ошибки предсказания плюс λ·(изменение длины описания). — `mdlObjective_delta`
- [Muon.lean](Hagi/Step/Muon.lean) — если ‖Pz‖ ≤ ‖z‖ для всех z, то направление Muon(P, g) не увеличивает норму и квадрат нормы. — `muon_step_bound`, `muonDir_norm_sq_le`, `muonDir`
- [NCEExact.lean](Hagi/Step/NCEExact.lean) — при 0 < p(v) → 0 < q(v) на носителе p выполнено log p = log q + ln(p/q); эта коррекция положительна. — `nce_decomposition`, `nce_correction_pos`
- [NewtonSchulzMatrix.lean](Hagi/Step/NewtonSchulzMatrix.lean) — при x > 0 точно newtonStep(x) − 1 = (x−1)²/(2x); одновременно newtonStep(x) ≥ 1. На ветви x ≥ 1 доказаны спуск и оценка ошибки
- [NoisyPL.lean](Hagi/Step/NoisyPL.lean) — если 0 ≤ c(t) ≤ c₀ < 1, d ≥ 0, e(0) ≤ e₀ и e(t+1) ≤ c(t)·e(t) + d, то e(t) ≤ (∏_{k<t} c(k))·e₀ + d/(1−c₀). — `variable_telescope`
- [PathNorm.lean](Hagi/Step/PathNorm.lean) — Prox-шаг по path norm (порог lam): нейрон с `s ≤ lam` обнуляется за один шаг (удаление), иначе `s ← s − lam` — soft-threshold, точное решение `min ½(s − s₀)² + lam·s`. — `prox_kills_small`
- [PreconditionerDescent.lean](Hagi/Step/PreconditionerDescent.lean) — при L ≥ 0, μ > 0, α > 0, α < 2μ/L, коэрцитивности μ‖u‖² ≤ ⟨g, u⟩ и квадратичной гладкости получается оценка с множителем
- [ProjectionDescent.lean](Hagi/Step/ProjectionDescent.lean) — для выпуклого C, d_s ∈ C и минимальности dist(d_s, g₀) среди всех d ∈ C выполнено ⟨g₀ − d_s, w − d_s⟩ ≤ 0 для всех w ∈ C. — `min_dist_to_vi`
- [RareDecay.lean](Hagi/Step/RareDecay.lean) — Отношение равновесий: плотный режим даёт в f раз меньший масштаб, чем связанный — редкий признак (`f < 1`) теряет масштаб. — `dense_over_coupled`
- [RiemannNewtonPolar.lean](Hagi/Step/RiemannNewtonPolar.lean) — при r > 0 и глобальных производных φ'(x) = g(x), g'(x) = gg(x) производная по s от φ(√(r²+s²)) в нуле равна g(r)/r. — `radial_tangential_curvature`
- [RobustDescent.lean](Hagi/Step/RobustDescent.lean) — из ‖ĝ − g‖ ≤ m следуют ‖ĝ‖ ≤ ‖g‖ + m и (‖g‖² − m²)/2 ≤ ⟨g, ĝ⟩. — `biased_norm_upper`, `biased_inner_lower`
- [SNRWeights.lean](Hagi/Step/SNRWeights.lean) — сумма (1/r)·(dev i)² переписывается как (Σ (dev i)²)/r; условие r > 0 в самом тождестве не требуется из-за тотализации деления Lean. — `uniform_is_mean`
- [SafeQP.lean](Hagi/Step/SafeQP.lean) — При статистических посылках KLS (Poincaré, чувствительность, некоррелированность батча), точной девиации `estInner − trueInner` (hdev), `0 < t` и запасе `ε + |gd|·t ≤ gd·trueInner x` для всех x — множество `{x | ε ≤ gd·estInner x}` имеет q-массу ≥ 1 − (C·L²… — `klsSafeQP_certified`
- [SafeQPStep.lean](Hagi/Step/SafeQPStep.lean) — при L_i > 0, ε_i ≥ 0, η ≥ 0, d ≠ 0, ⟨g_i, d⟩ ≥ 0 и линейной оценке ΔL_i ≤ −η⟨g_i, d⟩ + L_i·η²‖d‖²/2 условие
- [SignSGD.lean](Hagi/Step/SignSGD.lean) — для каждого конечного вектора g Σ_i sign(g_i)·g_i = Σ_i |g_i| ≥ 0. — `sign_inner_nonneg`
- [Upgrades.lean](Hagi/Step/Upgrades.lean) — если p — распределение softmax и масса δ пропущенного множества меньше 1, после удаления этого множества и перенормировки сумма абсолютных изменений весов не
- [WarmupSchedule.lean](Hagi/Step/WarmupSchedule.lean) — при c ≥ 0, ρ, K_ρ > 0 и 0 < Δ' ≤ Δ выполняется warmupEta(Δ) ≤ warmupEta(Δ'). — `warmup_eta_monotone`
- [WeightDecay.lean](Hagi/Step/WeightDecay.lean) — при λ > 0, 0 ≤ ηλ ≤ 1, ‖g(t)‖ ≤ G и рекуррентности w(t+1) = (1−ηλ)·w(t) − η·g(t) для всех t выполняется ‖w(t)‖ ≤ max(‖w(0)‖, G/λ). — `wd_norm_bound`

## Hagi/System/

- [Certificates.lean](Hagi/System/Certificates.lean) — The penalty term grows by at most the probe drop (delegates to `Hagi.Foundations.hagiPotential_penalty_drop`). -/ alias penalty_drop_bound := _root_.Hagi.Foundations.hagiPotential_penalty_drop /-- For a chained `StageCycleCertChain` with `lam, nu ≥ 0` and p… — `cycle_certificate_sound`
- [DerivedState.lean](Hagi/System/DerivedState.lean) — **The flagship**: NO empirical premise survives. For the derived state with `η ≤ 1/L` (and any fixed dataset with `L > 0`), the potential `Φ = energy + protectedRisk` decreases by at least `η · ‖∇‖² / 2` under the joint step — every premise of `potential_jo… — `derived_potential_joint`
- [GrowthAdapter.lean](Hagi/System/GrowthAdapter.lean) — `grow` — сертифицированный шаг, если измеренный выигрыш положителен и бюджет не уходит в минус. — `grow_cert`
- [GrowthState.lean](Hagi/System/GrowthState.lean) — МОСТ-ТЕОРЕМА: в каноническом инстансе (измеренные поля = вычисляемая энергия) h_emp_grow-посылка стадии grow ВЫВОДИТСЯ: growEnergy(после шага) ≤ S.energy − gain при gain = (1 − (1−η)²)·E(w) > 0. Эмпирическая посылка становится теоремой для квадратичного кан… — `growEnergy_derived`
- [StepCertificate.lean](Hagi/System/StepCertificate.lean) — базовая часть сертификата, построенного по состоянию и ε_G ≥ 0, совпадает с verify(S). — `stepCertificate_base`
- [UnifiedStep.lean](Hagi/System/UnifiedStep.lean) — при Δ > 0 и Tt > 0 гиббсовы веса дают ожидаемую потерю не выше m + Tt·log|ι| для некоторой нижней границы m всех потерь, а ошибка gridQ композитного обновления не — `unified_step_budget`

## Hagi/Theory/

- [AdapterBank.lean](Hagi/Theory/AdapterBank.lean) — **(c) bank_composition**: после N доменных обновлений (bankBatch, каждый домен — СВОЙ слот) выход слота i, которого НЕ касался ни один шаг, неизменен ТОЧНО — все инварианты нетронутых доменов держатся при любом числе доменов. Индукция по списку обновлений… — `bank_composition`
- [AdapterGrowth.lean](Hagi/Theory/AdapterGrowth.lean) — **(мини-HAGI v3, референсная сборка)**: единая адаптерная машина = J дистиллированных констант-кластеров (`distill_coverage_preserved` ⇒ CE = 0 на каждом кластере ТОЧНО) + self-compress цикл (`self_compress_loop_sound` ⇒ obj-телескоп `step bs.length ≤ o0 + … — `v3_assembly_sound`
- [AdaptiveContext.lean](Hagi/Theory/AdaptiveContext.lean) — **Бюджет вычислений**: выбранное окно не превосходит максимума списка кандидатов — инференс агрегирует не более maxW окон по k байт независимо от длины источника (unbounded source, bounded compute). — `selectW_budget_bound`
- [AdaptiveMajorizer.lean](Hagi/Theory/AdaptiveMajorizer.lean) — **The scaled claim is honest and not the optimal drop**: for `s ∈ [0, 1]` and `C > 0` the claim at `s * (A / (2 * C))` lies between `s ^ 2` and one times `A ^ 2 / (4 * C)`. The upper side is the defect: claiming the full `A ^ 2 / (4 * C)` for a step scaled … — `adaptive_claim_scaled_bounds`
- [AnytimeHoldoutStop.lean](Hagi/Theory/AnytimeHoldoutStop.lean) — **(d) Пин обязательности мартингальной посылки**: для ЛЮБОГО holdout-дроу ωs data-dependent выбор модели ПОСЛЕ просмотра holdout даёт нулевой измеренный holdout-риск выбранной модели при её population-риске 1/2 (шаблон `selection_bias_holdout_eq_zero` / `se… — `selection_bias_pin`
- [ArchiverCodeLength.lean](Hagi/Theory/ArchiverCodeLength.lean) — **Сэндвич кодера** (двойной пол): любой однозначно декодируемый кодер платит не меньше энтропийного пола H_bits, а идеальный кодер от модели q платит не больше `H_bits + KL(p‖q)/ln 2 + 1` — сверх пола только избыточное поле модели. — `coder_sandwich`
- [AutoTransferGate.lean](Hagi/Theory/AutoTransferGate.lean) — **auto_transfer_gate_sound (main)**: выбор ветки по ИЗМЕРЕННОМУ probe-критерию сохраняет гарантию ВЫБРАННОЙ ветки — дизъюнкция без ослабления (паттерн `hybrid_step_sound`). Warm-ветка: ВСЕ гарантии `warm_transfer_sound` — forgetA = 0 (слот src нетронут), ds… — `auto_transfer_gate_sound`
- [BatchRankOne.lean](Hagi/Theory/BatchRankOne.lean) — **`rank_one_best_v`** (T3'', достижимость): при фикс. u, `Gᵀ u ≠ 0`, шаг `v = (Gᵀu)/‖Gᵀu‖` единичный и достигает `⟨G, u ⊗ v⟩ = ‖Gᵀ u‖` — совместно с `rank_one_le` (`‖v‖ = 1`) это оптимум внутри rank-one-семейства. — `rank_one_best_v`
- [BennettBatchPerSample.lean](Hagi/Theory/BennettBatchPerSample.lean) — Рантайм-форма: на образец `R²_sum/B`, сумма по B образцам равна `R²_sum`. — `runtime_eq_per_sample`
- [BennettClip.lean](Hagi/Theory/BennettClip.lean) — **А.1-фикс**: clipStar, step_le_etaStar_descends, clippedStepStar_descends (min(η_sched, η*) — код 32c1606), clipRoot_worse_than_etaStar.
- [BennettHoldout.lean](Hagi/Theory/BennettHoldout.lean) — ψ-Бернстайна e^M − 1 − M ≤ M²/(2(1 − M/3)) на 0 ≤ M < 3 (из ряда: M^{k+2}/(k+2)! ≤ (M²/2)(M/3)^k, т.к. 2·3^k ≤ (k+2)!; геометрическая сумма) — замена эмпирического радиуса строгим при известной σ²; для независимых координат с λ·(X_i − μ_i) ≤ M и бюджетом дисперсии Σ_v p_i(v)·(λ(X_i(v) − μ_i))² ≤ σ²: Σ_v p_i(v)·e^{λ(X_i(v) − μ_i)} ≤ e^{M²/(2(1−M/3))}, MGF координат и сумм — `bennett_psi_le`, `exp_tail_hasSum`, `two_mul_three_pow_le_factorial`, `coord_mgf_bennett`, `sum_mgf_bennett`, `bennett_chernoff`, `anytime_stop_window`
- [BennettJacobianMajorizer.lean](Hagi/Theory/BennettJacobianMajorizer.lean) — **Bennett + Jacobian**: минимум двух доказанных мажорант плюс остаток. — `ce_bennett_jacobian_le`
- [BennettNonlinear.lean](Hagi/Theory/BennettNonlinear.lean) — **аудит §5.B.1**: мажоранта Bennett + квадратичный остаток Якобиана G = −Aη + (V/M²)(e^{ηM}−1−ηM) + Cη² (C = 2ρ‖d‖²): G_deriv, G_deriv_strict_mono (выпуклость ⇒ единственный минимум при C ≥ 0), linear_fails_of_C_large (C ≥ A/η ⇒ G(η) ≥ 0 — линейный η*_lin без поправки на C не сертифицирует спуск, 8.4% батчей), G_deriv_zero_neg (G'(0) = −A). TO-CODE 71.
- [BennettOneSided.lean](Hagi/Theory/BennettOneSided.lean) — при x ≤ M: e^x − 1 − x ≤ (x/M)²·(e^M − 1 − M); односторонний Bennett при M₊ ≤ R; точное приращение CE при сдвиге логитов на η равно логарифму производящей функции момента; ΔCE ≤ η(μ − d_y) + Var/M₊²·(e^{ηM₊} − 1 − ηM₊); у мажоранты g(η) есть корень η_root > 0, g(η) < 0 на (0, η_root), минимизатор η* стационарен, но Δ* может быть > 0; границы CE и мажоранты по батчу; шаг с g < 0 есть HonestTransition. — `bennett_exp_le, mgf_bennett_one_sided, ce_eta_eq_log_mgf, ce_eta_plus_eq_log_mgf, ce_eta_le_bennett, exists_root, majorant_neg_between_roots, eta_star_stationary, batch_ce_le_bennett, batch_majorant_le, bennett_honest_step`
- [BlockAdmission.lean](Hagi/Theory/BlockAdmission.lean) — **block_admission_sound**: если (i) критерий выполнен (hcrit: `λM·Δcost + λR·Δrisk + ε_cert ≤ gain`), (ii) gain — честная доля certified-шага (hgain: gain ≤ drop), чья holdout- телеметрия валидна (hchan: RiskChannel-контракт — точное равенство risk-по… — `block_admission_sound`
- [BlockLipschitz.lean](Hagi/Theory/BlockLipschitz.lean) — **The derived quantization→loss bridge**: if every weight of an `m×n` linear block feeding the CE head is rounded with componentwise error at most `D`, then the CE of the block output changes by at most `|CE t (Wq.mulVec x) − CE t (W.mulVec x)| ≤ 2 · D · √(… — `quant_loss_bridge_derived`
- [BypassMinK.lean](Hagi/Theory/BypassMinK.lean) — Монотонность по порогу: больше одинаковых наблюдений — реже случайность. — `coincidence_anti`
- [CEChain.lean](Hagi/Theory/CEChain.lean) — Specialization 3 (one line): the gated safe-step descent of `Model.GatedCESafeStep` is an instance of `universal_descent` (positive-curvature branch; the zero-curvature unit fallback stays a premise of the source module). — `gated_descent`
- [CertCEHoldout.lean](Hagi/Theory/CertCEHoldout.lean) — **Certified CE interpretation**: if the executable trajectory check passes, every step describes the real system transitions, and the risk fields ride the holdout risk channel, then (a) the certified telescope applies — the train objective at the terminal s… — `cert_ce_interpretation`
- [CertSandwichBench.lean](Hagi/Theory/CertSandwichBench.lean) — Instantiated bridge: the descent of the rational sandwich certificate `-log (lo u / ∑ hi)` between two logit states lower-bounds the descent of the true one-hot cross-entropy `-log (softDef · u)` by the certificate drop minus the certified gap-width bound `… — `certCE_descent`
- [CertifyThenCommit.lean](Hagi/Theory/CertifyThenCommit.lean) — **certify_then_commit_sound — the end-to-end cycle theorem**: for any T-round certify-then-commit cycle, under the per-round false-commit measure premises (premise-form; discharge routes CITED: `adaptive_anytime_valid` — the stitched Ville master with Σ wei… — `certify_then_commit_sound`
- [Compression.lean](Hagi/Theory/Compression.lean) — A rejected jump is a HOLD: an identity transition with declared `drop = 0`. The executable checker — which demands strict `0 < drop` — rejects it: this is the machine-checked reason the trainer EXCLUDES hold steps from the emitted trajectory and logs them s… — `ternary_hold_rejected`
- [Continual.lean](Hagi/Theory/Continual.lean) — **hybrid_step_sound (main)**: selecting the continual mechanism by the measured per-step state preserves the guarantee of the SELECTED branch — a disjunction of the three mechanisms with no weakening. In the full-GPM branch the step is exactly orthogonal to… — `hybrid_step_sound`
- [CoverageReading.lean](Hagi/Theory/CoverageReading.lean) — Полное окно (n = k) generation-пути — то же `slot k p`, что и у holdout-окна: паддинга нет, порядок общий. — `padSlot_full`
- [DerivedConfig.lean](Hagi/Theory/DerivedConfig.lean) — Каждый компонент — оптимум по своей теореме: drop максимален (`nlDrop_le_optimal`), парабола `linDrop` в максимуме (`useful_first_step`), certified err ≤ ε и минимальность (`snap_k_eq_ceil` + `snap_k_min`), стоимость окна в минимуме (`mixedCost_lower`: tota… — `optimalConfig_spec`
- [EFStepBridge.lean](Hagi/Theory/EFStepBridge.lean) — **Композиция двух фаз EF** (моноид): падения складываются, поправки — тоже; T-инвариантность каждой фазы сохраняется. — `ef_compose_decrease`
- [ExactBypass.lean](Hagi/Theory/ExactBypass.lean) — Bridge to the canonical CE SSOT (logit semantics): if the canonical softmax probability of the true byte is exactly 1, then the canonical `Hagi.Core.ceOneHot` at that position is exactly zero. Composition with the Unified/DerivAlong and CECoupledShortcut … — `ceOneHot_eq_zero_of_softmaxP_eq_one`
- [FactLedger.lean](Hagi/Theory/FactLedger.lean) — **Lookup-монотонность**: факт, найденный в истории, остаётся найденным после append (запрос по истории монотонен по append; get/history читают `facts.guarded_fact_history`, которая только растёт, facts.py:124-140, 196-210). — `fact_lookup_monotone`
- [FirstLayerGrad.lean](Hagi/Theory/FirstLayerGrad.lean) — Rank-one шаг по W1 вдоль входа: `ΔW1 = (c/s) • (u ⊗ x)`, `s = Σ xⱼ²` — эквивалентен сдвигу bias на `c • u`. — `w1_rank_one_step_eq_bias`
- [FirstLayerLip.lean](Hagi/Theory/FirstLayerLip.lean) — **`w1CE_optimal_step_drop`**: при оптимальном шаге `γ* = 1/S`, `S = ‖wo‖_F²·‖x‖₂² > 0`, certified drop равен `‖D‖²/(2S)` — `nl_drop_optimal`; `S` вычисляется из весов слоя и входа. — `w1CE_optimal_step_drop`
- [FirstLayerLipBatch.lean](Hagi/Theory/FirstLayerLipBatch.lean) — **`w1MeanCE_optimal_step_drop`**: форма кода — mean CE по батчу (`ce(reduction="mean")`, lm.py:299 @ca52eb4), `B = |τ| > 0`, шаг `W1 + γ•(D_batch/B)` с направлением `D_mean = (1/B)·D_batch`: `S_mean = S_batch/B`, оптимальный шаг `γ* = B/S_batch`, drop `‖D_m… — `w1MeanCE_optimal_step_drop`
- [FlowMatching.lean](Hagi/Theory/FlowMatching.lean) — The single-sample certified micro-loop closes exactly: at a nonzero error the universal safe step size is `A / (2 * C) = 1 / 2`, and the step `θ − (1/2) · 2 (θ − u)` lands on the OT field u itself, so the sample CFM loss after the safe step is ZERO. One s… — `cfm_lin_safe_step_zero`
- [FullPipeline.lean](Hagi/Theory/FullPipeline.lean) — **trunk_traj_drop_pos**: if the executable list-level checker accepts a trunk-training trajectory witness (the bench emits ONE `CertStepData` trace for the joint cycle), then EVERY step of the trace has a positive declared drop — the machine-checked reason … — `trunk_traj_drop_pos`
- [FunctionPreservingGrowth.lean](Hagi/Theory/FunctionPreservingGrowth.lean) — **T4 `useful_of_adam_first_relu`**: нелинейный носитель relu-блока `reluL w · wo` (b1-блок lm.py:581), все pre-активации ненулевые, `g = chainGrad (reluJac w b wo) (softmax z) (onehot t) ≠ 0`, Adam-first d ⇒ `∃ η > 0, CE_t (reluL w (b + η • d) wo) < CE_t … — `useful_of_adam_first_relu`
- [GaugeQuotient.lean](Hagi/Theory/GaugeQuotient.lean) — **Орбитальная траектория relative equilibrium**: если T z = e^{iφ₀} z, то T^k z = e^{i k φ₀} z навсегда: raw-состояние вечно движется по орбите, quotient-состояние стоит — вычисление «завершено», динамика продолжает симметрический обход (термодинамически: в… — `relativeEquilibrium_orbit`
- [GrowSnap.lean](Hagi/Theory/GrowSnap.lean) — DECISION-ПРАВИЛО (MAIN): выбери k* = snapK — certified err-граница в бюджете ε И минимальные биты среди всех допустимых k (замена ручного 2^40 в v3-машине). d передаётся и как ℝ-вес (границы), и как ℕ (биты), связанные hd. — `snap_optimal_k`
- [GrowTrunkBlock.lean](Hagi/Theory/GrowTrunkBlock.lean) — Bench-форма и контракт-форма совпадают как ФУНКЦИИ: residual-zero блок (γ = 0) и `identityBlock` вычисляют один и тот же результат — тождественное преобразование. Рост bench-trunk'а residual-zero блоком — это рост `identityBlock`-ом в смысле (`trunk_functio… — `bench_bridge_to_C450`
- [HadamardIncoherence.lean](Hagi/Theory/HadamardIncoherence.lean) — Селектор по конечному семейству кандидатов `T` (содержащему w): минимум `cohSq` не хуже `cohSq w`. Применение: `T = {w} ∪ {rotate (D_s w) | s}` — гейт QS-Hadamard-твиста. — `cohSq_min_family_le`
- [HardStart.lean](Hagi/Theory/HardStart.lean) — Смещение оценки CE на hard-start потоках: `E_q[ℓ] − E_u[ℓ] = (q₀ − 1/2)(ℓ₀ − ℓ₁)` — при `q₀ = 4/5` это `3/10·(ℓ₀ − ℓ₁)`. Валидация обязана идти по равномерным окнам (ValWindows), а не по обучающим потокам. — `hardStart_eval_biased`
- [HoldoutGateTwoWay.lean](Hagi/Theory/HoldoutGateTwoWay.lean) — **holdout_gate_two_way_delta** — δ-форма того же сертификата: если `|Θ| ≤ N` и `log(2N/δ) ≤ 2k(ε/B)²`, то с вероятностью ≥ 1 − δ принятый гейтом кандидат имеет популяционный риск ≤ риск old + 2ε − margin. Для двух гипотез без peeking `N = 2`; для кода N —… — `holdout_gate_two_way_delta`
- [HoltzItems.lean](Hagi/Theory/HoltzItems.lean) — Для дрейфа `g a = β` сглаженная сумма равна `β·(H_y − 1)`: медленный дрейф не маскируется сглаживанием (сглаживание действует на осцилляции, не на тренд). — `rieszKernelSum_const`
- [Interpretability.lean](Hagi/Theory/Interpretability.lean) — See `withDescCost_le`: positivity transfers FROM the budget-charged margin TO the budget-free margin admission pointer in margin form. — `admission_margin_mono_descCost`
- [JVPStep.lean](Hagi/Theory/JVPStep.lean) — логиты вдоль θ + ε•u имеют производную f′u; (f(θ+εu) − fθ)/ε → f′u; при L-липшицевой f′: ‖f(θ+εu) − fθ − ε•f′u‖ ≤ L·ε²·‖u‖²; для линейного слоя разность точна при любом ε. — `direction_deriv, direction_tendsto, direction_fd_error, direction_fd_exact_linear`
- [KnowledgeConsolidation.lean](Hagi/Theory/KnowledgeConsolidation.lean) — **Архивация диалога**: после полного цикла консолидации текст диалога присутствует в постоянной памяти (remember выполняется ДО ingest, unified.py:312-315). — `learn_from_dialog_archives`
- [LogitGrowth.lean](Hagi/Theory/LogitGrowth.lean) — теоремы: `initial_consistent`, `measured_gain_pos`, `step_params`, `step_energy`, `step_capability`, `step_budget` …
- [MDLPrune.lean](Hagi/Theory/MDLPrune.lean) — НЕГАТИВНАЯ ТЕОРЕМА (честный предел): prune МОЖЕТ удалить редкого-but-полезного эксперта. Библиотека из двух экспертов (N = 2): эксперт №1 полезен (его удаление СТРОГО ухудшает предсказание: Lpred 0 → 1), но дорог (bits = 2); при λ = 1 MDL-цель всё равно СТР… — `prune_can_drop_useful_expert`
- [MDLPruneRank.lean](Hagi/Theory/MDLPruneRank.lean) — При безразличном Lpred (`Lpred (s.erase e) = Lpred s`) удаление окупающегося несущего узла не уменьшает цель — контрапункт к `prune_can_drop_useful_expert`. — `prune_keeps_load_bearing`
- [MDLSearchOrder.lean](Hagi/Theory/MDLSearchOrder.lean) — MDL-порядок перебора оптимальнен (Крафт-приор `p_k = 2^{-L_k}`).
  | `macro_levin_amortize`/`macro_levin_break_even` | **Levin-амортизация макросов**: k использований тела L_c бит → описание L + L_m + k·r (r = ⌈log₂M⌉), приор Крафта растёт в 2^{k(L_c − r) − L_m}; окупается при k ≥ L_m + 1 (если L_c − r ≥ 1) | proved |
- [MOPDSafeConsolidation.lean](Hagi/Theory/MOPDSafeConsolidation.lean) — **Мост RepairShare → SafeQP**: минимакс-профиль `share` даёт неотрицательные веса с суммой `1`, поэтому `safeQP_weighted_unified_eps` применим к каждому домену с положительным весом. — `share_weights_applicable`
- [MacroDepth.lean](Hagi/Theory/MacroDepth.lean) — Ключевое равенство: `(b − 1)·nodes = b^{D+1} − 1`, поэтому `(b − 1) · nodes + 1 = b^{D+1} = b · unwrapped` — узлов словаря лишь в `b/(b−1)` раз больше, чем «слогов» развёрнутой строки, но каждый хранится по ссылке. — `nodes_eq`
- [MacroExpansion.lean](Hagi/Theory/MacroExpansion.lean) — Число мультимножеств размера r из двух типов — `r + 1` (значение `f 0` из `0..r`). — `multiset_count_two`
- [MasterCertV36.lean](Hagi/Theory/MasterCertV36.lean) — **`hagi_master_v36` — блок сертификации**: конъюнкция (C1)–(C11). — `hagi_master_v36`
- [MasterEF.lean](Hagi/Theory/MasterEF.lean) — T-ПРОТИВ-ОДНОГО разделение на уровне мастер-теоремы (траекторный crossover; per-step — нормы без drops `ef_advantage`): (i) EF endpoint-граница с константой `2·L·ε`; (ii) наивная форма с равномерным пер-шаговым штрафом `2·L·ε` даёт границу с `T·(2·L·ε)` (дв… — `master_ef_vs_naive`
- [MasterTheorem.lean](Hagi/Theory/MasterTheorem.lean) — КАПСТОН ВЕРТИКАЛИ: noisy-спуск с отжигающим полом `d(t) = sigma^2/(B0·c^t)`: `e t <= Estar + q^t·(e0 - Estar) + sigma^2/B0/(1-q)` — спуск сжимает начальный зазор экспоненциально, отжиг измерений опускает пол (floor(t) <= d(0)/(1-q) — консервативная закрытая… — `accuracy_for_budget`
- [MasterTheoremV3.lean](Hagi/Theory/MasterTheoremV3.lean) — **hagi_master_v35 — optimizer-блок**: клозы (1)–(14) карты v3.4 — проекции `hagi_master_v34`; оптимизаторный блок = контракт (O7) ∧ (O1) ∧ … ∧ (O6), каждая конъюнкта — делегат к доказанной теореме без ослабления посылок: (O1) grad structure — `w1_grad_rank_… — `hagi_master_v35`
- [MergeQuant.lean](Hagi/Theory/MergeQuant.lean) — **НЕГАТИВ (обязательный)**: для любого B > 0 существует 1D-лосс с L(w₁) = L(w₂) = 0, но L(mid) ≥ B — вогнутая парабола L(x) = B − 4B(x−½)²: острый минимум между w₁ = 0 и w₂ = 1 ПЕРЕВЁРНУТ (концы — нули, середина — барьер высоты B). Любой merge-bound обязан … — `merge_unsafe_without_measurement`
- [MiniHagi.lean](Hagi/Theory/MiniHagi.lean) — **mini_hagi_gpm_canonical_descent**: the phase-C bridge. A GPM step (each row of `ΔW` orthogonal to every task-A input) leaves the task-A bench loss EXACTLY invariant (`Hagi.Theory.ContinualBench.gpm_bench_bridge`); a measured task-B loss decrease then forc… — `mini_hagi_gpm_canonical_descent`
- [MiniHagi2.lean](Hagi/Theory/MiniHagi2.lean) — **mini_hagi2_gpm_descent**: the accumulated-GPM bridge for the third continual phase. A step (each row of `ΔW` orthogonal to every past-task input) leaves the bench losses of BOTH past tasks EXACTLY invariant (`Hagi.Theory.ContinualBench.gpm_bench_bridge`);… — `mini_hagi2_gpm_descent`
- [MiniHagiLoop.lean](Hagi/Theory/MiniHagiLoop.lean) — **Union-additivity of corpus coverage**: if a loop state covers every position of domain list lA AND every position of domain list lB, then it covers every position of the UNION corpus `lA ++ lB`. Extending the corpus by a union of domains never breaks … — `universal_loop_corpus_mono`
- [MomentumAlign.lean](Hagi/Theory/MomentumAlign.lean) — **`wfdot_mom_align`**: выравнивание момента на носителе слоя: `⟨G, μ•m_prev + (1−μ)•G⟩ = (1−μ)‖G‖_F² + μ⟪G,m_prev⟫` (матричная форма `momentum_align`). — `wfdot_mom_align`
- [MuonAlignment.lean](Hagi/Theory/MuonAlignment.lean) — (T4) Шаг NS не хуже градиентного: при `σ i ∈ [0, 1]` `⟨G, X_k⟩ ≥ ⟨G, G⟩ = Σ σ i²`. — `muon_alignment_ge_gradient`
- [MuonDescent.lean](Hagi/Theory/MuonDescent.lean) — **(S3) `muon_vs_sign_first_order`**: first-order спуск обоих шагов не меньше `‖G‖_F`: Muon — `⟨G, ns_iter k Ĝ⟩ ≥ ‖G‖_F`; sign — `⟨G, sign G⟩ = Σ|G i j| ≥ ‖G‖_F`. — `muon_vs_sign_first_order`
- [MuonDescentW1.lean](Hagi/Theory/MuonDescentW1.lean) — **`muon_step_useful_w1_batch`**: гипотеза `φ` снята по батчу: вне kink, при `G ≠ 0`, шаг `W1 ← W1 − η·ns_iter k Ĝ` строго убывает сумму `CE` по батчу для малого `η > 0` (а значит и mean-лосс lm.py:688). — `muon_step_useful_w1_batch`
- [MuonDescentW1Rect.lean](Hagi/Theory/MuonDescentW1Rect.lean) — **`muon_step_useful_w1_rect_batch'`**: вне kink, при `G ≠ 0`, слой `W1 : ι → δ → ℝ` ЛЮБОЙ формы — шаг `W1 ← W1 − η·wide_iter k Ĝ` строго убывает сумму `CE` по батчу для малого `η > 0` (а значит и mean-лосс). — `muon_step_useful_w1_rect_batch`
- [MuonIsometry.lean](Hagi/Theory/MuonIsometry.lean) — **`muon_step_optimal_in_isometry_group`** (T4): среди изометрий `Δ` (`ΔᵀΔ = 1` — то, что выдаёт идеальный Newton–Schulz) максимум `⟨G, Δ⟩` равен сумме сингулярных чисел `‖G‖_*`, и он достигается. — `muon_step_optimal_in_isometry_group`
- [MuonSpectral.lean](Hagi/Theory/MuonSpectral.lean) — **T2**: операторный коэффициент усиления: `‖G v‖₂ ≤ σ_max(G)·‖v‖₂`. — `opNorm_mulVec_le`
- [MuonWide.lean](Hagi/Theory/MuonWide.lean) — **`code_ns_eq_wide_iter`** (S2): для ЛЮБОЙ формы `G : m×n` код-выход равен `wide_iter k G` — единая формула для широкой и высокой матрицы; транспонирование в коде — только эффективность (I_m вместо I_n). — `code_ns_eq_wide_iter`
- [NadyaOptimal.lean](Hagi/Theory/NadyaOptimal.lean) — EXACT_BYPASS (Надя.txt:695-750): если предиктор q — распределение, ставящее вероятность 1 на каждом байте, возможном по закону (носитель p), то CE в битах равен нулю, идеальная длина кода равна нулю и энтропия данных равна нулю — символьный закон достигает … — `bypass_reaches_compression_limit`
- [NegativeTransfer.lean](Hagi/Theory/NegativeTransfer.lean) — **growth_gate_sound (MAIN — certified stay)**: если потолок возможного выигрыша n-шагового дообучения `n·G²/(2L)` НЕ превышает стоимость добавления ёмкости c_add, то ЛЮБОЕ такое дообучение уменьшает objective не более чем на c_add — рост ёмкости НЕ може… — `growth_gate_sound`
- [NewtonSchulzSigma.lean](Hagi/Theory/NewtonSchulzSigma.lean) — (T5') В терминах `σ`: если `XᵀX v = σ²•v`, то `(YᵀY) v = (ns_p σ)²•v` — сингулярные числа следуют скалярной динамике `σ ← ns_p σ`. — `ns_step_eigenvalue_sigma`
- [OEComplete.lean](Hagi/Theory/OEComplete.lean) — поиск по наблюдательной эквивалентности полон и завершается.
- [OnlinePL.lean](Hagi/Theory/OnlinePL.lean) — LOSS-TRACKING COROLLARY: the per-round excess loss of the online iterate is bounded by `(L/2)` times the square of the tracking envelope — combining `loss_dist_bound` with `online_tracking`. — `online_loss_tracking`
- [ProcrustesTransfer.lean](Hagi/Theory/ProcrustesTransfer.lean) — Procrustes-перенос ключей ẑ_B = μ_B + s·R(z_A − μ_A): масштаб наименьших квадратов lsScale u v = ⟪u,v⟫/‖u‖² при u ≠ 0 — единственный минимизатор невязки ‖v − s•u‖², минимум ‖v‖² − ⟪u,v⟫²/‖u‖² ≥ 0. — `ls_scale_min`, `residual_min_value`, `ls_residual_nonneg`
  | `perm_commutes_pointwise`/`commute_sq_iff_idempotent_entries`/`orthogonal_idempotent_is_perm` | **Re-Basin по типу слоя (OmniHAGI v6)**: перестановка коммутирует с любой поэлементной нелинейностью (SiLU); если ортогональная R коммутирует с поэлементным квадратом, то её элементы идемпотентны и R — матрица перестановки ⇒ плотная Procrustes-калибровка не может переносить нелинейный FFN точно, только P ∈ S_h (венгерский Re-Basin) | proved |
  | `merge_perm_aligned_exact` | **Merger FFN после permutation-выравнивания точен**: Wb1 = P·Wa1, Wb2 = Wa2·Pᵀ ⇒ f_a = f_b точно (покомпонентная φ коммутирует с P); merger нелинейных веток допустим только через P ∈ S_h (Hungarian), не через плотный Procrustes | proved |
- [ProvenTrunk.lean](Hagi/Theory/ProvenTrunk.lean) — Witness-константа: при n = 4, G = 1, ε = 1, W₁ = W₂ = 1/2 массивах выведенная константа ствола РАВНА 108 = 6·9·2: (1 + 1·5/1)·(1 + 2·2·2)·2. — `witness_trunkLip`
- [RangeWrap.lean](Hagi/Theory/RangeWrap.lean) — **Фиксированная точка нулевого сдвига**: если x уже в [lo, lo + m) и c mod m = 0, то rangeWrap возвращает x без изменений. — `rangeWrap_fixed_point`
- [RepairForgetting.lean](Hagi/Theory/RepairForgetting.lean) — Полная формулировка моста: после прогона repair из бюджета r gate НИКОГДА не увеличился (`z ≤ v`) и упал минимум на tol за каждый принятый раунд (`z ≤ v − tol·a`), причём принятых раундов не больше бюджета (`a ≤ r`). — `repair_sound`
- [ResidualMasking.lean](Hagi/Theory/ResidualMasking.lean) — С весом `1/min q 1` оценка несмещённа при любом `q > 0`. — `clipped_weight_unbiased`
- [RollbackGate.lean](Hagi/Theory/RollbackGate.lean) — **`backtrack_trials_bounded`**: `btScale` is nonincreasing, so the scale of a later trial never exceeds that of an earlier one; with the code default `btScale 8 = 1 / 256`. The loop is a bounded for over `max_backtracks + 1` trials, so termination is by con… — `backtrack_trials_bounded`
- [SafeStep.lean](Hagi/Theory/SafeStep.lean) — DERIVED CONFINEMENT for the ridge case: any safe-step dynamics on the ridge CE (λ > 0) — in particular every `UniversalSafeStep` instance of `Theory.CEChain` whose loss is `ceReg` — is confined to the ball of radius `√(2·ceReg θ₀/λ)`, with no confinement pr… — `ceReg_safe_step_confinement`
- [SelfEdit.lean](Hagi/Theory/SelfEdit.lean) — МОСТ К ТЕРМИНАЦИИ: в конечном knob-space бесконечная цепочка принятых momentum-патчей НЕВОЗМОЖНА — прямое следствие `adopt_chain_terminates` (SelfEditGate). Momentum-динамика не расширяет пространство принятий: сколько бы скорость ни накапливала сигнал, при… — `momentum_chain_terminates`
- [Softmax.lean](Hagi/Theory/Softmax.lean) — Refinement preserves certification: if the calibration premise `cert_pred_adaptive` holds for the coarse walls `(lo, hi)` at level `ε`, and the refined walls `(lo', hi')` are only tighter in the `bandWidth_mono` sense while still sandwiching the truth, the … — `cert_pred_adaptive_mono`
- [StackClassOptimality.lean](Hagi/Theory/StackClassOptimality.lean) — **На классе `𝒞` любой валидный a-только стек имеет дефицит `≥ I(b;Y|a) > 0`** — нижняя граница `L := ⨅_{p ∈ 𝒞} I(b;Y|a)(p)` (если положительна) не достижима. — `stack_deficit_pos`
- [StackDepthCond.lean](Hagi/Theory/StackDepthCond.lean) — **Никакой a-только стек не достигает `L = 0`**, если `I(b;Y|a) > 0`. — `no_optimal_a_only`
- [StackDepthLower.lean](Hagi/Theory/StackDepthLower.lean) — **Следствие**: при `I(X;Y) > 0` никакой стек с нулевым полем (валидный условный предиктор) не достигает `L = 0`. — `no_optimal_field_zero`
- [Statistics.lean](Hagi/Theory/Statistics.lean) — **(d) Сравнение с with-replacement Hoeffding**: при проверяемом условии `σ̂²(2N−k)/N + ε ≤ 1/4` без-возвратная граница не хуже `2·exp(−2kε²)` — variance-adaptivity окупается при малой дисперсии популяции (bench σ̂² ≈ 0.01 ≪ 1/4). — `wr_bound_le_with_replacement`
- [TemporalQuantum.lean](Hagi/Theory/TemporalQuantum.lean) — **Конечновременная модель** `c_op(τ) = c_ft/τ`: за горизонт `H` диссипация `H·c_ft/τ²`; бюджет `≤ B` ⇔ `τ ≥ sqrt(H c_ft / B)`. — `ft_tau_lower_bound`
- [ThermoFieldEcology.lean](Hagi/Theory/ThermoFieldEcology.lean) — Допущенный органоид улучшает трёхвалютную цель `J3 = L_pred + λ_M·C_state + λ_R·R_prot` не менее чем на `ε`: L_pred падает на `ΔCE`, цена и риск входят с их весами. — `organoid_admission_improves`
- [TrainerBenchmark.lean](Hagi/Theory/TrainerBenchmark.lean) — The bench band shape describes: the bands on max-shifted logits — `lo v = (1 + s v / n) ^ n`, `hi v = 1 / (1 - s v / n) ^ n` where `s v = z v - z b` and b is any logit maximizer — satisfy the pointwise sandwich (`expLower_le_exp`, `exp_le_expUpper_inv`), … — `bernoulliBandDescribes`
- [TritCodec.lean](Hagi/Theory/TritCodec.lean) — ИНЪЕКТИВНОСТЬ: разные 5-тритные группы дают разные коды (base-3 единственность при фиксированной длине группы = 5). — `tritPack_injective`
- [WarmStart.lean](Hagi/Theory/WarmStart.lean) — CE на СТАРОМ домене ничего не гарантирует на новом: два домена с противоположными оптимумами (`L₁ = −x`, `L₂ = x` на `Fin 1`): адаптер, оптимальный для старого, худший для нового. — `old_ce_not_transfer`
- [WeightDecayLeak.lean](Hagi/Theory/WeightDecayLeak.lean) — Необходимое условие: чтобы за `T` шагов усадить вес на долю `ρ`, шаг затухания должен быть не меньше `ρ/(T·η)` — иначе Bernoulli `(1 − x)^T ≥ 1 − Tx` не даёт нужной усадки. Код (`λ = 1e-4`, `η = 3e-3`, `T = 60`): `ρ ≤ T·ηλ = 1.8e-3` — за цикл усадка не боль… — `decay_lambda_ge`
- [WideSVD.lean](Hagi/Theory/WideSVD.lean) — **(S3) `muon_step_useful_wide`** — сертификат спуска широкого Muon-шага. Носитель — координатное пространство `W Δ : m → n → ℝ` (для прямоугольной `Matrix m n ℝ` нормированного пространства в репо нет; `Matrix m n ℝ` — то же координатное пространство). Если… — `muon_step_useful_wide`
- [WidthGrowth.lean](Hagi/Theory/WidthGrowth.lean) — half растёт. -/ le : half0 ≤ half1 /-- старая ширина ненулевая. -/ pos : 0 < half0 /-- FFN-ширина растёт. -/ hle : h0 ≤ h1 /-- старая FFN-ширина ненулевая. -/ hpos : 0 < h0 /-- eps ×(d0/d1). -/ eps : P1.eps = P0.eps * (((2 * half0 : ℕ) : ℝ) / ((2 * half1 : … — `wlogits_width_preserved`
- [WindowQuadratic.lean](Hagi/Theory/WindowQuadratic.lean) — теоремы: `amgm_two`, `windowCost_quadratic_opt`

## Hagi/Training/

- [AdaptiveAnytime.lean](Hagi/Training/AdaptiveAnytime.lean) — Anchor (constant): the stitched constant at K = 2 rounds of level α = 1/8 is exactly `2 · (1/8) = 1/4` — a nontrivial (below 1) instance of `adaptive_anytime_valid`'s bound. — `adaptive_anytime_anchor_constant`
- [Admission.lean](Hagi/Training/Admission.lean) — Если цена слота не меньше MDL-цены (`λ_M ≥ 4·λ_b·M`), правило приёма со слотом не слабее правила с байтами: каждый блок, принятый по слоту, окупает и свои байты. — `slot_price_dominates_bytes`
- [AlternatingJoint.lean](Hagi/Training/AlternatingJoint.lean) — The DERIVED alternating trajectory bound: over `T` steps the full objective is bounded by its start MINUS the sum of certified head drops PLUS the sum of compression penalties PLUS the sum of DERIVED boundary damages `2 * headLip * D` — no opaque delta bi… — `alternating_trajectory_bound_derived`
- [CRMSM.lean](Hagi/Training/CRMSM.lean) — The block before the step. -/ block : CRMSMBlock Θ X V F mE rE dE /-- The block after the step. -/ block' : CRMSMBlock Θ X V F mE rE dE /-- Fixed extractor: the feature map did not move. -/ extractor_fixed : block.extractor = block'.extractor /-- The step c… — `crmsm_step_descent`
- [Ctv2Telescope.lean](Hagi/Training/Ctv2Telescope.lean) — СЛЕДСТВИЕ: телескоп в форме показателей verify выводится из тех же поштучных условий — гипотеза кумулятивного прогресса для семейства переходов является теоремой. — `verify_family_telescope`
- [ExecutedCert.lean](Hagi/Training/ExecutedCert.lean) — сертификат исполненного измеренного шага как шаг общего ядра (premise-form: спад — декларация носителя, подкреплённая actual; riskRem — свободный параметр, в носителе риск-понятия нет). — `ExecutedCert`
- [GrowthComputedCert.lean](Hagi/Training/GrowthComputedCert.lean) — Вычисленный CertStep роста: drop = `(1−(1−η)²)·E`, фактическое равенство из `growthQuad_step`. — `stepCert`
- [JointTrunkHead.lean](Hagi/Training/JointTrunkHead.lean) — Сравнение ГАРАНТИЙ за один период k шагов (арифметика, НЕ механика): joint-гарантия «start − k·δh + k·damageJ» сильнее alternating-гарантии «start − k·Δh + damageB» ровно при hcond. Обе величины — ВЕРХНИЕ границы (среди joint: `joint_head_trunk_step_le` с δ… — `joint_bound_beats_alternating_bound`
- [MacroStatCert.lean](Hagi/Training/MacroStatCert.lean) — The anchor certificate's monitor is exactly the firing anchor batch: factors `[2, 2]` at `α = 1/4` reach the e-value `4` and the monitor FIRES (a false commit under this monitor is caught by `commit_sound` at level `α = 1/4`). — `freshBatchMonitor_anchor_fires`
- [ModelComparison.lean](Hagi/Training/ModelComparison.lean) — **Нижняя оценка доли чистых нейронов**: если k из N нейронов имеют сертификаты и положительные зазоры, то π̂_R ≥ k/N — рекурсивное обобщение статистически поддержано сетью. — `piR_lower_of_certified`
- [Net2Widen.lean](Hagi/Training/Net2Widen.lean) — точное расширение ширины d₀ ≤ d₁ (старые координаты на местах, новые 0): энергия сохраняется; выход RMSNorm x/√(mean(x²)+eps)·g инвариантен при eps' = eps·d₀/d₁ и g' = g·√(d₀/d₁); без масштабирования eps инвариантность нарушается (контрпример d₀=1, d₁=2, eps=1: выход² g²/2 → g²/3); линейный слой с нулевым расширением столбцов на расширенном нулями входе даёт тот же выход. — `embed0_sq_sum`, `rms_widen`, `rms_widen_needs_eps`, `matmul_widen`
- [SpikeQuant.lean](Hagi/Training/SpikeQuant.lean) — Искажение вектора: `∑ (q_i − h_i)² ≤ d·(V/2)²`, т.е. `‖q − h‖₂ ≤ ‖h‖₁/(2k√d)`. — `spikeQ_sq_err`
- [StepProvider.lean](Hagi/Training/StepProvider.lean) — Провайдер CRAM-спуска: начальное состояние + оракул descent-шагов; метрики читают энергию доски / compute-бюджет / risk-остаток (посылки), полы держатся во ВСЕХ состояниях (явная посылка). — `cramDescentProvider`
- [TTCAT.lean](Hagi/Training/TTCAT.lean) — **Quality-optimality form (corollary)**: the accepted trajectory's total quality change — the full-objective decrease — is at least the sum of certified drops MINUS the compression penalties MINUS the derived boundary damages: the optimality gap is EXACTLY … — `ttcat_quality_optimality`
- [TransitionCert.lean](Hagi/Training/TransitionCert.lean) — COMPOSITION SOUNDNESS, hold case: if the macro decision is hold, the executed state IS the pre-state `s` (through macro_before and the total-rollback invariant behind `hold_safe`) — a hold executes no transition at all, so no book of the record is bypas… — `fourCert_hold_sound`

## Hagi/Unified/

- [AnchorGate.lean](Hagi/Unified/AnchorGate.lean) — Бюджет окон при ступенчатой цене (HAGI_v2 c976467: замер 2.3 / 3.0 / 4.2 / 11.4 / 19.1 с при 32 / 164 / 283 / 410 / 819 тыс. окон — после ~1400 окон на домен цена скачет): если сертифицированное число окон `n*` помещается в дешёвую ступень (`n* ≤ n_jump`), … — `window_budget_step`
- [AnytimeMartingale.lean](Hagi/Unified/AnytimeMartingale.lean) — ПЕРЕНОС ВЫВОДА С HIGH-PROBABILITY СОБЫТИЯ: если событие Good имеет вероятность ≥ 1−δ (anytime-машина с δ_t = δ₀ρᵗ) и на Good детерминированная цепочка MasterHAGI даёт заключение Takeoff (hchain), то Takeoff — тоже ≥ 1−δ. Скелет стохастического MasterHAGI: д… — `high_prob_conclusion`
- [BellmanPlan.lean](Hagi/Unified/BellmanPlan.lean) — **Когда жадность достаточна**: если `V_k(T(s,a))` не зависит от a (действия не меняют долгосрочный потенциал), жадный выбор `argmin c(s,a)` беллман-оптимален. Иначе гейт приёма обязан включать `ΔV̂ = V_k(T(s,a)) − V_k(s)`: шаг с drop = 0 и ценой > 0 прини… — `greedy_iff_const`
- [BypassBoost.lean](Hagi/Unified/BypassBoost.lean) — буст β на логитах словаря S: P(S) = e^β·Z_S/(e^β·Z_S + Z_{¬S}), Z_S = Σ_{i∈S} e^{ℓ_i}, Z_{¬S} = Σ_{i∉S} e^{ℓ_i}. — `prob_S_boost`
- [BypassBoostCalib.lean](Hagi/Unified/BypassBoostCalib.lean) — **аудит B.4 / сертификат d6c8284**: Clopper–Pearson допуск cpEps δ n = 1 − δ^{1/(n+1)} (cp_eps_pos, cp_eps_lt_one, cp_eps_antitone_n — убывает по n); boostFor_antitone (буст не возрастает по ε), cp_boost_le_fixed (фиксированный ε₀ ≤ ε_w(n) ⇒ β*(ε_w) ≤ β*(ε₀) — старый eps = 1e-3 при n = 3..6 завышал буст).
  | `cp_eps_le_of_n_ge` | **Sample complexity bypass-калибровки**: n+1 ≥ ln(1/δ)/ε ⇒ cpEps δ n ≤ ε (через log x ≤ x−1); ε=0.05, δ=0.05 → n ≥ 58 проб | proved |
- [CandidateConfig.lean](Hagi/Unified/CandidateConfig.lean) — кандидатная конфигурация: все параметры вычисляются как функции целей; глобальная оптимальность НЕ доказана и не заявляется. — `CandidateConfig`
- [CertifiedAdmission.lean](Hagi/Unified/CertifiedAdmission.lean) — Состояние кода: (1) выполнено после de61271; (2) нарушено при `n < 256·k` с `k > 1` (k = 64: домены короче 16384 байт — proposal 17); (3) выполнено. — `short_domain_breaks`
- [CertifiedLoop.lean](Hagi/Unified/CertifiedLoop.lean) — Объектива якоря: w². -/ private noncomputable def anchorObj : ℝ → ℝ := fun w => w * w /-- Траектория якоря: 2 → 1 → 1/2. -/ private noncomputable def anchorW : ℕ → ℝ := fun j => if j = 0 then 2 else if j = 1 then 1 else 1 / 2 /-- Бюджет якоря: 10 → 9 → 17/2… — `kernel_anchor_quad`
- [CertifiedStepCompose.lean](Hagi/Unified/CertifiedStepCompose.lean) — Вероятностная часть: при нулевой гипотезе gate проходит с вероятностью `≤ α` (`admit_false_le` в форме дополнения) — ложный проход gate ограничен. — `composed_gate_false_le`
- [CertifiedTrajectory.lean](Hagi/Unified/CertifiedTrajectory.lean) — при decrease = claimed, Φ_{t+1} ≤ Φ_t − decrease + riskCost, Φ_min ≤ Φ_t для всех t ≤ T и заданном интервале measured − δ ≤ claimed ≤ measured + δ. — `certified_progress_honest`
- [CommitGate.lean](Hagi/Unified/CommitGate.lean) — активный gate влечёт commit(c) < c.V; hold даёт точное равенство hold(c) = c.V. — `commitProductive`, `holdSafe`
- [CostComposition.lean](Hagi/Unified/CostComposition.lean) — СИНТЕЗ, НОРМИРОВАННАЯ ФОРМА: относительная стоимость гибрида ≤ (k/n)·((2w+1)/n) < 1 — произведение факторов экономии. — `hybrid_ratio_le`
- [CostCompositionThree.lean](Hagi/Unified/CostCompositionThree.lean) — Три механизма строго дешевле dense, если каждый фактор < 1. — `ratio_lt_one`
- [CountableStitching.lean](Hagi/Unified/CountableStitching.lean) — Numeric anchor: the geometric schedule is a countable stitch. — `stitching_countable_geometric_weights`
- [DecisionRule.lean](Hagi/Unified/DecisionRule.lean) — Книга больше `N*` ⟹ квантование модели по MDL не окупается: `λ_b·ΔB ≤ ΔCE`. — `quant_not_pays_of_large_book`
- [DeltaChannel.lean](Hagi/Unified/DeltaChannel.lean) — **аудит А.3**: все 10 адаптеров toCertStepGen дают `delta := 0` ⇒ `delta_zero_trivial`/`deltaLevel_const_of_zero` (Σ δ = 0, уровень постоянен, `delta_telescope_gen` даёт `0 ≤ 0` — false-commit бюджет пуст). Ремонт: `StepCert.toCertStepGenDelta` с реальным δ = α гейта и носителем deltaLevel по состоянию (hd, hd', `alpha_rem' = alpha_rem − δ`).
- [DerivAlong.lean](Hagi/Unified/DerivAlong.lean) — острая по-примерная оценка: (разброс логитных шагов CE)² ≤ 4·(Σ|features|)²·‖ceDirection‖². — `ceStepLogitRange_sq_le_featureMass_sq_norm_sq`, `ceStepLogitQuad_le_engine`
- [DescentCore.lean](Hagi/Unified/DescentCore.lean) — в Objective с L > 0 и заданной descent-леммой, если ‖dir‖² ≤ ⟨∇f(x), dir⟩ и 0 < η ≤ 1/L, то f(x − η·dir) ≤ f(x) − η·(1 − L·η/2)·‖dir‖². — `descent_drop`
- [DescentCoreDiag.lean](Hagi/Unified/DescentCoreDiag.lean) — для диагональной цели E(x) = ½·Σ_i a_i·(x_i − y_i)² доказано точное разложение E(x + d) = E(x) + ⟨a∘(x − y), d⟩ + ½·Σ_i a_i·d_i². — `diag_descent_eq`
- [DescentCoreQuad.lean](Hagi/Unified/DescentCoreQuad.lean) — для квадратичной цели Q(w) = ½·Σ_i (w_i − a_i)² и градиента w − a: Q(w − η·(w − a)) = (1 − η)²·Q(w) (мост над Hagi.Foundations.quad_eta_identity). — `quad_eta_identity`, `Hagi.Foundations.quad_eta_identity`
- [Distillation.lean](Hagi/Unified/Distillation.lean) — softProb(x) → 1 при x → +∞ и softProb(x) → 1/2 при x → 0. — `soft_dial_max`, `soft_dial_zero`
- [EmpiricalPremises.lean](Hagi/Unified/EmpiricalPremises.lean) — МОСТ 3 (шум): monitor noiseSigma контролирует шумовую составляющую: при noiseSigma = 0 измерение точное (форма h_emp_noise_zero), при > 0 — бюджет шума (h_emp_noise_bound). — `premises_noise_cases`
- [FiniteMeasureBridge.lean](Hagi/Unified/FiniteMeasureBridge.lean) — Consumed bridge: Ville's anytime false-alarm bound (tower 2, `ville_anytime_false_alarm`) instantiated for a tower-1 `pmfMean` process. Every hypothesis is a `pmfMean` statement: nonnegativity, indicator-conditional monotonicity, and the budget `pmfMean p (… — `pmfMean_anytime_false_alarm`
- [HonestTransition.lean](Hagi/Unified/HonestTransition.lean) — честный переход собирается в общее ядро `CertStepGen`: остаток риска — свободный параметр (0-пиннинг снят), δ-канал нулевой на тривиальном носителе `fun _ => 0`. — `HonestTransition`
- [IdealModel.lean](Hagi/Unified/IdealModel.lean) — Итоговая связка: программа HAGI (n сертифицированных шагов, экспорт с ошибкой δ(B)) — Парето-точка в классе (riskLim, floor, δ) среди программ с теми же obj и риском; её единственная степень свободы — байты. Поэтому «идеальность» в этом классе = минимизация… — `ideal_is_bytes_minimization`
- [IdealModel4.lean](Hagi/Unified/IdealModel4.lean) — **аудит §4.1 + ShmidtS-аудит**: расширение IdealModel до 4 осей (obj, risk, bytes, flops): Axes4, Dominates4 (строгое по всем 4 осям — включая flops), Pareto4, ideal4_is_bytes_flops_minimization (4 ветки), wallclock_mono. Замечание: Pareto3 ⇎ Pareto4 без доп. посылок.
  | `rankAxes`/`designopt_rank_is_pareto4` | **Композиция IdealModel4 + DesignOpt (§4)**: архитектура = ранг r; obj = tail(r), bytes/flops = c·r; минимальный спектральный ранг r* (spectral_rank_min) — Парето-точка по 4 осям: доминирование требует bytes r' ≤ bytes r при r ≤ r' ⇒ r' = r ⇒ строгого улучшения нет | proved |
  | `qat_bytes_ce_tradeoff`/`qat_curve_pareto` | **Bytes↔ΔCE (QAT)**: B→B+1 бит/вес — байты +n, избыточная CE G·√n·c·2^{−B} вдвое меньше; точки кривой — Парето-фронт (меньше байтов ⇔ больше ΔCE), оптимум задаёт только скорость канала | proved |
- [LinkedProjects.lean](Hagi/Unified/LinkedProjects.lean) — при 0 < γ < 1, ε ≥ 0 и V(k+1) − V*(k+1) ≤ γ·(V_k − V*_k) + ε получается оценка для всех k. — `value_iteration_via_contraction`
- [LinkedQVec.lean](Hagi/Unified/LinkedQVec.lean) — если начальное и каждое состояние списка удовлетворяют floor (FloorKept), последнее состояние тоже сохраняет покомпонентный floor. — `floor_preserved`
- [LiveDeltaCycle.lean](Hagi/Unified/LiveDeltaCycle.lean) — при SafeQP-окне в фактор-пространстве, L_i > 0, ε_i ≥ 0, η ≥ 0, d ≠ 0, заданной линейной оценке, принятом динамическом аудите и допустимом масштабе базы. — `live_delta_cycle`
- [Liveness.lean](Hagi/Unified/Liveness.lean) — если p строго положительно и нормировано, а отклонения d не являются общим константным вектором, то twoGap(p, d) > 0. — `liveness_merge`
- [LogitCert.lean](Hagi/Unified/LogitCert.lean) — скалярная функция logitCE строго антитонна. — `logitCE_strictAnti`
- [LoopInstances.lean](Hagi/Unified/LoopInstances.lean) — на квадратичной цели шаг x − ∇Q(a, x) даёт Q = 0. — `quadCert_hits_optimum`
- [MachineProto.lean](Hagi/Unified/MachineProto.lean) — вычисленный зазор machineGap(a, w, η) равен loss(w) − loss(jointStep(a, w, η)), так что величина шага берётся из функции весов. — `machineProto_gap`
- [MicroStepCert.lean](Hagi/Unified/MicroStepCert.lean) — ДЕДУП-МОСТ: все имена — делегаты одного `Hagi.Core.frobSq`. — `frobSq_eq_aligned`
- [NCStepCert.lean](Hagi/Unified/NCStepCert.lean) — при положительных gains, допустимых риске и бюджете, покомпонентном начальном floor и n ≥ 1 энергия траектории строго убывает, а счётчик cpu остаётся исходным. — `nc_loop_horizon`
- [NegativeTests.lean](Hagi/Unified/NegativeTests.lean) — любой StepCert даёт riskSpend ≤ riskLim непосредственно из своей структуры. — `risk_limit_respected`, `StepCert`
- [ParetoExecution.lean](Hagi/Unified/ParetoExecution.lean) — определения/структуры без теорем
- [Planar2D.lean](Hagi/Unified/Planar2D.lean) — планарный 2D-предиктор (OmniHAGI v6): точен на аффинных изображениях; калиброванная граница избытка байпаса.
  | `planarPred`/`planar_exact_on_affine`/`bypass_share_2d` | **2D-байпас (c_2d_spatial)**: планарный предиктор a+b−c точен на I = αx+βy+γ; при калибровке Clopper–Pearson ρ ≤ cpEps δ n избыток ≤ cpEps·N·L_max (64×64, δ=0.01: ≈ 4.5 B ≪ 70 B выигрыша против PNG) | proved |
  | `planar_pred_affine`/`planar_residual_merge_le` | **Planar merger**: planarPred аффинен ⇒ усреднение весов = усреднение функций (G=0); residual merged ≤ max residuals — планарный bypass-предиктор после слияния не хуже худшей ветки, bypass_share_2d сохраняется | proved |
  | `bypass_compose_net` | **Композиция bypass-механик**: net = (1−h)·net_planar + (h·Δ − c); при net_planar ≥ 0 и h·Δ ≥ c композиция неотрицательна и доминирует выбор одной механики — планарный bypass на непопавших токенах, кэш на попавших | proved |
  | `macro_bus_gain`/`macro_bus_beats_planar` | **Нейро-символьная шина**: макрос = верифицированный bypass (ρ=0, c_p=0) — полный выигрыш (1−h)·g_p; планарный слой с промахами (ρ>0) или платной проверкой (c_p>0) строго хуже при h<1 | proved |
- [Psi4Composition.lean](Hagi/Unified/Psi4Composition.lean) — **Ψ₄: единый 4-осевой потенциал Ляпунова–Парето** (E + λm‖m‖² + λB·B + λF·F): три события (DualTrust-шаг, квантование, рост) и телескоп.
  | `psi4`/`OptEvent`/`QuantEvent`/`GrowEvent`/`WidenEvent`/`opt_event_psi_drop`/`quant_event_psi_drop`/`grow_event_psi_hold`/`widen_event_psi_drop`/`widen_event_c_cap`/`widen_event_gives_h_emp_grow`/`range_coder_overhead_b`/`psi4_telescope`/`psi4_nonincreasing_of_events` | **Композиция IdealModel4 + Capstone + CeLedgerRel (OmniHAGI v2 §Б.1)**: шаг оптимизатора (ΔE ≥ 0, DualTrust) уменьшает Ψ ≥ ΔE/2; квантование ≥ λB·δB/2; рост сохраняет Ψ; телескоп: Ψ_T + Σ drop ≤ Ψ_0; рост ёмкости с бюджетом: Ψ' + (gain − λB·δB) ≤ Ψ ⇒ снятие потолков WIDEN_MAX/GROW_BLOCKS корректно при гейте admissionMargin ≥ λB·δB + margin; h_emp_C_cap (C' ≤ (1+α)C) выводится из гейта δB ≤ α·B; h_emp_grow = WidenEvent.hE (дедупликация); range coder b бит: overhead ≤ 2^{−(b−2)}·K (b=64, K=256: < 10⁻¹⁶ nat/символ) | proved |
  | `quant_event_of_coder_overhead`/`quant_event_coder_b64` | **Range coder как QuantEvent**: b-битный coder (CE-рост ≤ ε_b·K ≤ 2^{−b+10}) — QuantEvent с dB = 2·ov при lamB ≥ 1; b=64: dB ≤ 2^{−53} — квантование кодера почти бесплатно в Ψ₄ | proved |
  | `widen_zero_gain_psi_le`/`widen_opt_compose`/`widen_opt_nonincreasing` | **Widen gate**: Net2Widen (gain=0) растит Ψ₄ ≤ lamB·δB (одиночное событие недопустимо); составное widen→opt с dE ≥ 2·lamB·δB не убывает Ψ₄ — формальное обоснование budget gate 13n | proved |
  | `MixedEvent`/`mixedDrop`/`mixed_event_drop`/`mixed_psi4_telescope`/`mixed_psi4_nonincreasing` | **Смешанный Ψ₄-telescope**: индуктивный тип Opt/Quant/Grow/Widen+Opt с drop dE/2, λ_B·dB/2, 0, dE/2 − λ_B·δB; при drop ≥ 0 на каждом шаге ψ₄(iter T) + Σ drop ≤ ψ₄(s₀) — неубывание на произвольной смеси событий | proved |
  | `psi4_telescope'`/`iter_add`/`window_drop_nonneg` | **Оконный ассерт StepProtocol**: телескоп без требования drop ≥ 0 на каждом шаге; если за окно W Σ drop ≥ 0 (отдельные drop могут быть < 0 — widen без opt), то ψ₄(iter(t₀+W)) ≤ ψ₄(iter t₀) — локальная runtime-проверка | proved |
  | `psi_excursion_bound`/`window_excursion` | **Экскурсия Ψ₄ в окне**: если drop ≥ −D на каждом шаге, то ψ₄(iter k) ≤ ψ₄(s₀) + W·D для k ≤ W; компромисс выбора W: малое — частые откаты, большое — подъём ≤ W·λ_B·δB_max | proved |
  | `merge_cycle_psi`/`merge_cycle_nonincreasing` | **Merger-цикл в Ψ₄**: клон (WidenEvent δB) → OptEvent → слияние (E' ≤ E по 14w): ψ₄(final) + dE/2 + λ_B·dB_m ≤ ψ₄(0) + λ_B·δB; при dB_m ≥ δB цикл не убывает Ψ₄ при любых dE — рост через merger бесплатен | proved |
  | `merge_fail_rollback` | **Провал merger-цикла безрисков по Ψ₄**: клон → OptEvent → Net2Shrink к одной ветке (точно по 14s) ⇒ ψ₄(s3) ≤ ψ₄(s0) — биты клона возвращены, выигрыш обучения сохранён; успех — экономия + выигрыш, провал — только выигрыш | proved |
  | `merge_branch_ce_bound` | **Сходимость merged-ветки**: после безрискового по Ψ₄ merger-шага (15i) и окна Σ drop ≥ 0 (15j): E_T + Σ drop ≤ E_0 + λ_M‖m_0‖² + λ_B B_0 + λ_F F_0 — CE ограничен начальной энергией/бюджетом, merger не может расходими ветку | proved |
- [QuadMachine.lean](Hagi/Unified/QuadMachine.lean) — БЮДЖЕТНАЯ ГРАНИЦА: #commits ≤ T при любой траектории (цена шага неотрицательна ⇒ бюджет не может тратить больше T·c). — `commitCountBound`
- [RateTheory.lean](Hagi/Unified/RateTheory.lean) — если κ ≥ 0, μ > 0, 2κμ < 1, E* ≤ obj(f_t), 2μ·(obj − E*) ≤ gsqr, κ·gsqr ≤ drops и obj_{t+1} ≤ obj_t − drops, то obj(f_n) − E* ≤ (1 − 2κμ)^n·(obj(f₀) − E*). — `pl_linear`
- [RecursiveClean.lean](Hagi/Unified/RecursiveClean.lean) — из структуры CleanCertificate, положительной внесетевой массы вне корня и непустого множества рёбер следует branchLocality ≤ εA, timeConsistency = 1. — `clean_neuron_of_conditions`, `CleanCertificate`
- [ReliefGate.lean](Hagi/Unified/ReliefGate.lean) — k COMMIT-раундов при `W > 0` на каждом: `W k ≤ W 0 − k`; число раундов ≤ W 0. — `relief_rounds_le`
- [RepairCost.lean](Hagi/Unified/RepairCost.lean) — При `P > 0` block строго дороже по памяти с первого раунда. — `block_mem_gt`
- [RepairLoop.lean](Hagi/Unified/RepairLoop.lean) — Цикл ремонта НЕ гарантирует достижения допуска: если наихудшая CE стагнирует выше tol (кандидат не лучше текущего), цикл завершается с `f > tol` — остаток забывания, который код фиксирует откатом. — `no_tol_guarantee`
- [RepairMarginal.lean](Hagi/Unified/RepairMarginal.lean) — Условие равенства предельных отдач двух активных доменов: `(Δ₁ − Δ₂)·(Δ₁Δ₂ − r(Δ₁+Δ₂)) = 0`. При разных `Δ` равенство возможно (например `Δ₁ = 1`, `Δ₂ = 10`, `r = 10/11`), поэтому water-filling **не** является KKT-точкой по предельной отдаче — его цель mini… — `margYield_share_eq_iff`
- [RepairShare.lean](Hagi/Unified/RepairShare.lean) — доли байтов ремонта: `∝ √Δ` не минимакс (контрпример Δ₁=4, Δ₂=1); водонапорение x_i = (1 − r/Δ_i)₊²/c² выравнивает остатки Δ_i(1 − c√x_i) = r, r существует (IVT) и вычисляется замкнуто: для активного префикса длины m уравнение Σ(1 − r/Δ_j)² = 1 квадратное `A r² − 2B r + (m − 1) = 0`, `A = Σ 1/Δ_j²`, `B = Σ 1/Δ_j`, меньший корень `r* = (B − √(B² − A(m−1)))/A ≥ 0` — без бисекции. — `sqrt_share_not_minimax`, `water_filling_exists`, `waterfill_quadratic_identity`, `waterfill_rstar_root`, `waterfill_rstar_nonneg`, `waterfill_rstar_closed`
- [RepairShareOpt.lean](Hagi/Unified/RepairShareOpt.lean) — **Накопленный вред ограничен** (unified.py `9da848f`, `REPAIR_ROUNDS = 6`): если в каждом отклонённом раунде прирост домена `≤ Δmax`, то за k раундов `hurt ≤ k·Δmax`. С экспоненциальным затуханием `hurt ← β·hurt + прирост` (`β < 1`): `hurt ≤ Δmax/(1 − β)`… — `hurt_total_bound`
  | `resid_max_ge_active` | без посылки `r ≤ Δ i`: при `∑ share = 1` и активном домене любой профиль y имеет `∃ i, r ≤ resid` | proved |
  | `share_is_minimax_active` | `share` (с нулевыми долями у `Δ i ≤ r`) minimax-оптимален | proved |
  | `hurt_total_bound`/`hurt_decay_bound` | накопленный hurt ≤ k·Δmax за k раундов; с затуханием β<1 — инвариант `hurt ≤ Δmax/(1−β)` | proved |
  | `share_mono_Δ` | RepairShareOpt: квота `share c Δ r` монотонна по стоимости домена ⇒ вред от отклонённых раундов смещает ремонт к повреждаемым доменам (9da848f) | proved |
- [RepairSumOpt.lean](Hagi/Unified/RepairSumOpt.lean) — Предельная отдача на профиле `quadShare` одинакова по всем доменам: `c·Δ_i/(2√x_i) = c·√(Σ Δ_j²)/2`. — `margYield_quadShare_const`
- [ReplayCompute.lean](Hagi/Unified/ReplayCompute.lean) — Доля байтов ремонта домена `∝ √Δ` (Δ — прирост CE): монотонна по Δ. — `sqrt_share_mono`
- [Rollback.lean](Hagi/Unified/Rollback.lean) — Именованный откат никогда не меняет длину и не трогает новые имена. — `named_length`
- [SamDescent.lean](Hagi/Unified/SamDescent.lean) — СЛЕДСТВИЕ: сертифицированный спуск по SAM-цели при нулевой остроте (плоский лосс на шаре) — чистый спуск по истинной цели. — `sam_descent_flat`
- [SignComp.lean](Hagi/Unified/SignComp.lean) — на квадратичной цели, если ∇Q(a, x) ≠ 0, 0 < η ≤ 1, начальный floor и signCommCost(k) ≤ riskLim, строится полный StepCert для знакового шага. — `signStepCert`, `StepCert`
- [SignDescent.lean](Hagi/Unified/SignDescent.lean) — масштабированный знаковый шаг signScale(∇f)·sign(∇f) наследует descent_drop: при 0 < η ≤ 1/L f(x − η·dir) ≤ f(x) − η·(1 − L·η/2)·‖dir‖². — `sign_descent`, `descent_drop`
- [StepContract.lean](Hagi/Unified/StepContract.lean) — Адаптер: контракт + пучок системных метрик с посылками собираются в канонический `CertStepGen` (δ-канал нулевой на тривиальном носителе `fun _ => 0`). — `StepContract`
- [StepProtocol.lean](Hagi/Unified/StepProtocol.lean) — **Корректность ADMIT**: при истинном среднем ≤ λ·ΔB вероятность ложного приёма ≤ α. — `admit_sound`
- [StepProtocolTheorems.lean](Hagi/Unified/StepProtocolTheorems.lean) — **Инвариант шага при временной мутации режима** (TO-CODE 79): состояние `S = θ × mode`, где `mode` — флаг шага (trunk mask). Временное переключение `mode` для пробы (логиты ствола) с восстановлением в **константу** false меняет состояние, если исходный `m… — `temp_flag_restore_const_changes`
  | `temp_flag_restore_const_changes` | restore флага в константу false меняет состояние `(θ, true)` — нарушение HOLD-тождественности (TO-CODE 79) | proved |
- [StitchingEProcess.lean](Hagi/Unified/StitchingEProcess.lean) — **Риск остановленного по gate шага — union bound по времени**: если для каждого шага `t < T` ложный проход EB-гейта имеет вероятность `≤ α t` (детерминированная `composed_never_increases` верна лишь условно — на проходах гейта), то вероятность того, что хот… — `gate_risk_union`
  | `gate_risk_union` | `μ{gate_t ∧ bad_t} ≤ α_t ∀t<T ⇒ μ{∃t<T: gate_t ∧ bad_t} ≤ Σ_{t<T} α_t` | proved |
  | `gate_risk_union_le_delta` | при `Σ α_t ≤ δ` (δ-ledger): `P(∃t<T: gate ∧ bad) ≤ δ` | proved |
- [StochasticCELearning.lean](Hagi/Unified/StochasticCELearning.lean) — **PL-discharged endgame corollary**: the global gradient floor cGsq of the main theorem is DERIVED from the PL inequality of the regularized objective (`μ = lam`, `strong_convex_pl` with the first-order strong convexity `ceReg_strong_convex_ident` and att… — `stochastic_ce_loop_whp_pl`
- [StochasticLoop.lean](Hagi/Unified/StochasticLoop.lean) — СЛЕДСТВИЕ (whp total descent): суммарный сертифицированный спуск ∑ drops ≤ obj₀ − obj_T выполняется с вероятностью ≥ 1 − ∑ δ_j (union bound + ядерный телескоп). — `stochastic_loop_descent_whp`
- [TailGate.lean](Hagi/Unified/TailGate.lean) — Гейт по среднему НЕ влечёт гейт по наихудшему: домен 0 = 1.0, домен 1 = 0.0, среднее 0.5 ≤ 0.5, но наихудший 1.0 > 0.5. — `mean_le_not_imp_max_le`
- [TernaryWitness.lean](Hagi/Unified/TernaryWitness.lean) — при s > 0 и «aᵢ в диапазоне» для всех i энергия E_a(quantOpt(s, a)) не превосходит |k|·s²/8. — `quantOpt_energy_bound`
- [TrainBudget.lean](Hagi/Unified/TrainBudget.lean) — При `epochs ≥ 20` баг даёт не более `1/10` заявленного бюджета. — `buggySteps_le_tenth`
- [TransitionCert.lean](Hagi/Unified/TransitionCert.lean) — РИСК КОНТРАКТА ДОМИНИРУЕТ ПРИРОСТ: safety-бухгалтерия CertifiedTransition даёт ΔR ≤ riskCost контракта — риск-канал StepContract честно накрывает реальный прирост риска. — `ctRisk_covers`
- [UnifiedCapstone.lean](Hagi/Unified/UnifiedCapstone.lean) — Линия с `Unit`-посылками тривиально имеет пустой hypothesis_set. — `unit_lane_premise`
  | `dualTrustRel`/`ce_ledger_rel_dual_trust`/`ce_ledger_rel_filled` | **слот ce_ledger_rel заполнен**: CE-гейт + DualTrust-демпфер ⇒ fullObjective убывает минимум на ΔE/2 (AutoHAGI v4, BennettLyapunovDualTrust) | proved |
- [UnifiedCapstoneLedger.lean](Hagi/Unified/UnifiedCapstoneLedger.lean) — **аудит §4.1**: слот ce_ledger_rel (был none) заполнен носителем LedgerRel (alphaRem, stepOK, step_delta, total, alphaRem_nonneg): ce_ledger_rel_filled, ledger_chain_monotone (остаток δ-бюджета не возрастает вдоль COMMIT-цепочки), ledger_spend_le_total (Σ расход ≤ total). Связь с ядром — через DeltaChannel.toCertStepGenDelta.
- [UnifiedThreshold.lean](Hagi/Unified/UnifiedThreshold.lean) — Bonferroni по числу доменов: уровень `α / n_dom` на каждый из n_dom гейтов. — `unified_gate_bonf`
