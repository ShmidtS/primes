# STATUS — доказанные результаты по файлам

Главная теорема каждого Lean-файла корневого замыкания `Hagi.lean` словами: утверждение, существенные условия, граница утверждения. Формулировки — в исходниках; этот файл их не заменяет.

Три уровня результатов:

1. **Математическая база** — безусловные конечные утверждения.
2. **Условные сертификаты** — свойства шага или траектории из явно перечисленных посылок.
3. **Мосты** — связывают посылки сертификатов с конкретными моделями.

Вне корневого замыкания (собираются целью `Hagi.Research` / `Hagi.Benchmarks`): `Hagi/Research/` — исследовательские модели, `Hagi/Research/Legacy/` — архив, `Hagi/Benchmarks/` — демонстрационные свидетели.

## Hagi/Architecture/

- [AlignedMerge.lean](Hagi/Architecture/AlignedMerge.lean) — для вещественной матрицы M и вектора w выполняется ⟨M·w, M·w⟩ ≤ ‖M‖²_F · ⟨w, w⟩. — `frobSubord`
- [Configuration.lean](Hagi/Architecture/Configuration.lean) — при N·r < d и d > 0 хранение (N·r)·d параметров строго дешевле d·d. — `config_storage_beats_dense`
- [CortexFiber.lean](Hagi/Architecture/CortexFiber.lean) — из Uᵀ·V = 0 следует ⟨U·z, V·w⟩ = 0. — `fiberCross`
- [ManifoldHyperConn.lean](Hagi/Architecture/ManifoldHyperConn.lean) — гипотезы в форме посылок: неотрицательные элементы, суммы строк = 1, суммы столбцов = 1; Sinkhorn-балансировка не нужна и не утверждается. — `IsRowStochastic`, `IsDoublyStochastic`
- [FactorRank.lean](Hagi/Architecture/FactorRank.lean) — точное разложение M = W·H с поэлементно неотрицательными W, H; nonnegRank M задаёт наименьшую допустимую внутреннюю размерность. — `nonnegFactorization`, `nonnegRank`
- [FactorizedMerge.lean](Hagi/Architecture/FactorizedMerge.lean) — на конечном непустом множестве, если для каждого i выполнено ‖R_i − (W_i − C)‖ ≤ δ_i, то ‖fullMerge(W) − (C + meanResidual(R))‖ не превосходит среднего. — `factorized_error_bound`
- [Heterarchy.lean](Hagi/Architecture/Heterarchy.lean) — обращение доминирования a над b в одном контексте и b над a в другом несовместимо ни с одним RankingConsistent. — `no_global_ranking`, `RankingConsistent`
- [LiveDelta.lean](Hagi/Architecture/LiveDelta.lean) — ранг низкорангового блока Aᵀ·B не превосходит мощности внутреннего индексного типа r. — `block_rank_le`, `Fintype.card`
- [OrthoInjection.lean](Hagi/Architecture/OrthoInjection.lean) — при ортонормальных столбцах U остаток проекции удовлетворяет Uᵀ·(A − U·(Uᵀ·A)) = 0. — `fiberSplitOrtho`, `IsOrthoCol`
- [ResidualSplit.lean](Hagi/Architecture/ResidualSplit.lean) — по определению ResidualGateOn(η, E, C, P) ↔ η·E − C − P > 0. — `residual_gate_two_sided`, `ResidualGateOn`

- операторы P_I(U) = U·Uᵀ и P_R(U) = 1 − U·Uᵀ: P_I + P_R = 1 точно; идемпотентность обоих при ортонормальных столбцах U. — `projI`, `projR`, `projI_add_projR`, `projI_idem`, `projR_idem`, `IsOrthoCol`

## Hagi/Audit/

- при положительных Bn, t0, c, B и B² = Bn·t0/c выполняется c·B + Bn·t0/B = 2·√(c·Bn·t0). — `amgm_equality`

- при c > 0, B > 0, Bn ≥ 0, t0 ≥ 0 равенство в этой оценке обратно влечёт B² = Bn·t0/c. — `amgm_uniqueness`

- при B > 0 и неотрицательных Bn, t0, c величина (1 + Bn/B)·(t0 + c·B) не меньше t0 + c·Bn + 2·√(c·Bn·t0). — `batch_T_min`

## Hagi/Optimization/
- [LowRankPolar.lean](Hagi/Optimization/LowRankPolar.lean) — **факторизованный PolarExpress** (аудит §3.1): для G = Q_A C Q_Bᵀ (тонкое QR, Q_AᵀQ_A = 1, Q_BᵀQ_B = 1) p5Mat/p5MatChain эквивариантны изометриям: gramR_isometry, mul_isometry, p5Mat_isometry, p5MatChain_isometry — PolarExpress ранга r на m×n = PolarExpress на ядре r×r + два тонких умножения (бит-в-бит; 386× FLOPs при 512²/r=32, >20000× при 4096²). TO-CODE 68.
- [AdaptiveNS.lean](Hagi/Optimization/AdaptiveNS.lean) — **аудит А.5**: `Foundations.adaptive_ns_exists` опирается на искусственное `e 100 = 0`. Честная версия: `ns_residual_decay` (e(s) ≤ q^s·e₀ при сжатии), `ns_contraction_wellFounded` (бюджет существует для любого ε > 0 без посылки `e 100 = 0`), `ns_budget_minimal` (q^s ≤ ε/e₀ — логарифмическая нижняя граница бюджета, рост 1/(1−q) при q → 1). TO-CODE 66.
- [MuonEpsGain.lean](Hagi/Optimization/MuonEpsGain.lean) — **сертификат HAGI_v2 92c2031** (HAGI_MUON_EPS): `eps_zero_scale_invariant` (ε=0: вход NS — доля, инвариант к масштабу G, update не исчезает ⇒ Lemma 4 несходимость), `eps_gain_bounded` (p(u) ≤ 5109/5000), `eps_update_vanishes` (ε>0: p(s/(n+ε)) ≤ C·1e5·n/(n+ε), update → 0 линейно ⇒ Theorem 1). TO-CODE 64: дефолт ε должен быть > 0. **ShmidtS-аудит**: eps_update_vanishes требовала 1e-5 ≤ u; добавлено p5_small_linear (|p5 u| ≤ (|a|+|b|U²+|c|U⁴)u на [0,U]) и eps_update_vanishes_small (включая u < 1e-5, предел ‖G‖→0).

для распределения вероятностей p, потерь 0 ≤ ℓ_i ≤ 1 и 0 ≤ η ≤ 1: Σ_i p_i·e^(−η·ℓ_i) ≤ 1 − η·Σ_i p_i·ℓ_i + η²/2. — `hedge_step`

если 1 + u_t ≥ 0 для всех t < T, то ∏_{t<T}(1 + u_t) ≤ e^(Σ_{t<T} u_t). — `hedge_telescope`

при K > 0, η > 0 и посылке hsurv: A − L* ≤ ln K / η + η·T / 2. — `router_regret_bound`

- [OptimizerVariants.lean](Hagi/Optimization/OptimizerVariants.lean) — накопитель Adagrad не убывает по шагам: A_t ≤ A_{t+1}. — `acc_mono`
- [EF21Quantizer.lean](Hagi/Optimization/EF21Quantizer.lean) — contractive-контракт компрессора C: ‖C u − u‖₂² ≤ (1−α)²·‖u‖₂² на векторе длины n (суммы квадратов выписаны явно). Доказанные инстансы: тождественный компрессор (α = 1), нулевой компрессор. — `IsContractive`

- [Checkpoint.lean](Hagi/Optimization/Checkpoint.lean) — для вещественных k, n > 0: 2·√n ≤ k + n/k. — `ckpt_mem_floor`
- [ComputeScaling.lean](Hagi/Optimization/ComputeScaling.lean) — при a, b, m, n > 0: (√a + √b)² / (m + n) ≤ a/m + b/n; равенство достигается при m = √a·s, n = √b·s, s > 0. — `compute_scaling_lower_bound`, `compute_scaling_bound_attained`
- [DREAM.lean](Hagi/Optimization/DREAM.lean) — если ν = (2τ+1) − 1/2, то ‖y_s − x_s‖ = (2τ + 1/2)·‖x_s − x_{s−1}‖. — `dream_tau_extrapolation`
- [DirectionPacking.lean](Hagi/Optimization/DirectionPacking.lean) — для единичных векторов u_i (i = 1..M) в вещественном пространстве размерности d с ортонормальным базисом, M ≥ 2, d > 0 и |⟨u_i, u_k⟩| ≤ μ при i ≠ k — граница Уэлча. — `welch_bound_core`
- [GraphDistanceRouting.lean](Hagi/Optimization/GraphDistanceRouting.lean) — в конечном графе G, где каждая вершина достигает целевой, носитель строки ядра кратчайших путей — нецелевые вершины, имеющие соседа ближе к цели. — `shorterNeighborFinset`, `dist_add_one_eq_of_mem_support`
- [InexactContraction.lean](Hagi/Optimization/InexactContraction.lean) — при 0 < q < 1, ε ≥ 0, x_{k+1} ≤ q·x_k + ε, B > 0, x₀ ≤ B и q^K < (τ − ε/(1−q))/B: x_K < τ. — `inexact_contraction_halt`
- [LRSchedule.lean](Hagi/Optimization/LRSchedule.lean) — для непустого конечного множества C и ε: polyWeights C eps неотрицательны и в сумме дают 1; при ε > 0 и C u < C w веса строго монотонны: вес u больше веса w. — `polyWeights_strict_mono`

- [LastIterateConvex.lean](Hagi/Optimization/LastIterateConvex.lean) — член дисперсии last-iterate выпуклого SGD varTerm(η,T) = ½·Σ_{τ<T−1} η_τ²/S_{τ+1} + η_{T−1}/2, S_k = Σ_{τ∈[k,T)} η_τ: S_k = η_k + S_{k+1} и 1/S_k = 1/S_{k+1} − η_k/(S_k·S_{k+1}). — `sufSum_succ`, `sufSum_inv_split`
  при T ≥ 1 и линейном затухании s_τ = (T−τ)/T: каждый член s_τ²/S_{τ+1} ≤ 4/T и varTerm ≤ 2 — O(1/√T) без ln T. — `linear_decay_term_bound`, `linear_decay_varTerm_le`
  при 0 < c_min ≤ s_t ≤ 1 (t ≤ T): Σ_{τ<T−1} c_min²/(T−1−τ) ≤ 2·varTerm — гармонический рост Ω(ln T), любой положительный пол расписания проигрывает. — `positive_floor_varTerm_ge`
  при T > 0: (λ_ref/√T)·(η_ref/√T)·T = λ_ref·η_ref — произведение decoupled-WD λ·η·T инвариантно к масштабу времени. — `timescale_invariant_sqrt`
  при η₀ > 0: |−η₀| − 0 > 0²/(2η₀) + η₀/2 — коэффициент ½ при η_{T−1} верен для w_{T−1}, но не для точки w_T после шага (T = 1). — `last_iterate_T1_half_counterex`

- [LastIterateBound.lean](Hagi/Optimization/LastIterateBound.lean) — шаг субградиентного спуска: для g ∈ ∂f(w), η ≥ 0: 2η(f w − f z) ≤ ‖w − z‖² − ‖(w − η•g) − z‖² + η²‖g‖² (нетривиальный ингредиент Eq. 1.5). — `one_step_descent`
  для w_{τ+1} = w_τ − η_τ•g(w_τ), τ < t, η_τ ≥ 0: 2·Σ η_τ(f(w_τ) − f z) ≤ ‖w₀ − z‖² − ‖w_t − z‖² + Σ η_τ²‖g(w_τ)‖² (телескоп). — `telescope_bound`
  при ‖g(w_τ)‖ ≤ G, G ≥ 0, t > 0, η_τ > 0: найдётся τ < t с f(w_τ) − f z ≤ (‖w₀ − z‖² + G²·Ση_τ²)/(2·Ση_τ) — O(1/√t) без ln t. — `average_gap_le`

- [Momentum.lean](Hagi/Optimization/Momentum.lean) — при q > 0, β, δ ≥ 0, q + β < 1 и e_{k+1} ≤ q·e_k + β·e_{k−1} + δ ошибка ограничена полом δ/(1−q−β) плюс затухающим членом с темпом momentumRate q β. — `momentum_floor`, `momentumRate`
- [MomentumHB.lean](Hagi/Optimization/MomentumHB.lean) — при 0 < β < 1 и (1−√β)² ≤ η·μ ≤ (1+√β)² дискриминант неположителен; для корня уравнения λ² − tλ + β = 0 при β > 0 и дискриминанте ≤ 0 модуль корня ограничен (hb_root_modulus). — `hb_discriminant_interval`, `hb_root_modulus`
- [NeuronAlloc.lean](Hagi/Optimization/NeuronAlloc.lean) — для положительных c_i, n_i, N с Σ n_i = N: (Σ √c_i)² / N ≤ Σ c_i/n_i. — `neuron_alloc_lower_bound`
- [PLConvergence.lean](Hagi/Optimization/PLConvergence.lean) — при L > 0, 0 < μ ≤ L, E* ≤ E_t, E_{t+1} ≤ E_t − G_t/(2L) и 2μ·(E_t − E*) ≤ G_t: E_t − E* ≤ (1 − μ/L)^t·(E₀ − E*). — `pl_linear_convergence`
- [RobbinsMonro.lean](Hagi/Optimization/RobbinsMonro.lean) — при x₀ ≥ 0, 0 ≤ η_k ≤ 1, рекурсии x_{k+1} ≤ (1−η_k)·x_k и Σ_{k<n} η_k → ∞: для любого ε > 0 найдётся T, начиная с которого x убывает до ε. — `robbins_monro_decay`

- [SphericalDamping.lean](Hagi/Optimization/SphericalDamping.lean) — для единичных векторов u, v: 1 − ⟨u, v⟩ = ½·‖u − v‖². — `chordal_residual_eq`
- [SubspaceGrowth.lean](Hagi/Optimization/SubspaceGrowth.lean) — остаток проекции projResidual u v = v − Σ_i ⟨u_i, v⟩·u_i. Для единичного попарно ортогонального семейства u остаток ортогонален каждому u_i, его скалярный квадрат с самим собой выписан явно, а его норма не превосходит нормы v. — `projResidual_self_inner`, `projResidual_le_norm`

- если δ > 0, C_{k+1} ≤ C_k − δ и C_j ≥ 0 для всех j, то N ≤ C₀/δ для любого N. — `adaptive_cycle_expansions`

- строка ядра маршрутизации supported ровно на рёбрах графа: b лежит в носителе K(a) ⟺ a и b смежны в G; для поддержанного ядра K, маршрута w и старта в носителе вероятность истории положительна. — `routingKernelSupported` ([PercolationPath.lean:39](Hagi/Optimization/PercolationPath.lean)), `historyLaw_walk_pos` ([PercolationPath.lean:75](Hagi/Optimization/PercolationPath.lean))
- vacant-граф: решётка (L+1)×(L+1) с манхэттенским соседством, сайт открыт ⟺ ω(c) ≠ q; если связная компонента от отмеченного верхнего множества до нижнего пересекается и ядро K поддержано, то существует маршрут w из вершины a (верх) в b (низ) с положительной вероятностью истории. — `vacantGraph` ([PercolationPath.lean:106](Hagi/Optimization/PercolationPath.lean)), `crosses_pos` ([PercolationPath.lean:125](Hagi/Optimization/PercolationPath.lean))
- мост к оптимизации: путь спуска — это перколяция ландшафта. Траектория с шагами в носителе K и строгим убыванием f; при T > 0 существует ω с положительной вероятностью истории, строгим спуском и f(b) < f(a); из пути спуска длины T > 0 следует f(b) < f(a). — `kernelDescentPath` ([PercolationPath.lean:204](Hagi/Optimization/PercolationPath.lean)), `descentPath_apply_pos` ([PercolationPath.lean:238](Hagi/Optimization/PercolationPath.lean)), `descentPath_drop` ([PercolationPath.lean:178](Hagi/Optimization/PercolationPath.lean))
- сертифицированный первый шаг (f(a + η·d) < f(a)) — ребро графа спуска для отображения x ↦ x + η·d. Ядро с точной строгой поддержкой нетотально на конечном V (нет бесконечного спуска), поэтому поддержка односторонняя; вероятности попадания в точку и порога перколяции нет. Код-моста: next (графовой маршрутизации в HAGI_v2 @ca52eb4) нет. — `exists_descentGraph_edge_of_useful_step` ([PercolationPath.lean:230](Hagi/Optimization/PercolationPath.lean)), `supportedDescentKernel`, `descentKernelFullSupport`, `descentOrStayKernel`

## Hagi/Autonomy/
- [TTTMatrixStability.lean](Hagi/Autonomy/TTTMatrixStability.lean) — **аудит А.5**: TTTStability была только скалярной (`abs W ≤ 1`). Матричная/операторная версия: ttt_clm_product_norm_pow, ttt_clm_bibo, ttt_matrix_bibo (через Matrix.toEuclideanCLM — спектральная норма), ttt_clm_chain_bounded.

- [Insight.lean](Hagi/Autonomy/Insight.lean) — если B·x = 0, то (A·B)·x = 0; если дополнительно kl ≤ ⟨dW, F·dW⟩/2 и ⟨dW, F·dW⟩ ≤ 2·eps, то kl ≤ eps. — `tldr_two_tier_safety`
- [ParetoController.lean](Hagi/Autonomy/ParetoController.lean) — при ω_i > 0 для всех координат из dirTau(u, ω, a) > 0 следует u_{a,i} > 0. — `pareto_validity`
- [SupervisorSafety.lean](Hagi/Autonomy/SupervisorSafety.lean) — при положительных A, N, α, b1, b2 и b1 < b2 член capMember(A, b, N, α) строго убывает по b. — `capacity_member_mono`
- [SupervisorViability.lean](Hagi/Autonomy/SupervisorViability.lean) — если список примеров L реализуем некоторой гипотезой из конечного H, то 2^(mistakeCount H L) ≤ |H|. — `halving_mistake_bound`
- [TTTStability.lean](Hagi/Autonomy/TTTStability.lean) — из ‖W‖ ≤ 1 следует ‖W^T·x‖ ≤ ‖x‖ для любого натурального T. — `ttt_bibo`

## Hagi/Budget/

- [AnytimeCondensation.lean](Hagi/Budget/AnytimeCondensation.lean) — при T > 0, если ни для одного v не существует t < T с μ + u ≤ g(v), то g(v) < μ + u. — `pointwise_upper_band`
- [BatchCap.lean](Hagi/Budget/BatchCap.lean) — при X ≥ 0, c > 0, Y ≥ 0 и Y/c < s точка criticalS(c, Y) минимизирует sfoCost(X, c, Y) по таким s. — `sfo_global_min`
- [BitAlloc.lean](Hagi/Budget/BitAlloc.lean) — из S_k ≤ E_k + δ_k для k ≤ n и E_{k+1} ≤ S_k для k < n следует S_n ≤ E_0 + Σ_{k=0}^{n} δ_k. — `distill_chain_telescoping`
- [BitAllocTermination.lean](Hagi/Budget/BitAllocTermination.lean) — если ошибка строго убывает на каждом соседнем шаге, то она строго убывает между любыми временами m < k. — `error_chain_descends`

- [DesignOpt.lean](Hagi/Budget/DesignOpt.lean) — при m ≤ m′ конечная сумма (σ_j)² по индексам j ≥ m′ не превосходит суммы по j ≥ m. — `spectral_tail_mono`
- [DesignOpt.lean](Hagi/Budget/DesignOpt.lean) — минимальный спектральный ранг существует: для непустого спектра и ε > 0 множество {r : Σ_{j≥r} σ_j² ≤ ε·Σσ_j²} непусто (r = max+1 даёт пустой хвост), значит r* = min множества определено, даёт бюджет, и всякое r < r* его нарушает; при e 100 = 0 адаптивный NS-бюджет — константа s* = 100. — `spectral_rank_exists`, `spectral_rank_min`
- [ElementQuant.lean](Hagi/Budget/ElementQuant.lean) — если ‖dE − AB‖ = tail, ‖AB − QAB‖ = qerr и tail + qerr < qdirect, то ‖dE − QAB‖ < qdirect. — `factor_quant_go`
- [JointCost.lean](Hagi/Budget/JointCost.lean) — при N ≥ 2, h > 0 и 0 ≤ r ≤ h стоимость N·nsIter(h, h) + 3·nsIter(r, N·h) не превосходит nsIter(N·h, N·h). — `nsIter_block_le`
- [RankBudget.lean](Hagi/Budget/RankBudget.lean) — при c_j > 0, κ_j > 0, λ > 0, равенстве c_j·κ_j·e^(−κ_j·r*_j) = λ·(m_j + n_j) и одинаковой взвешенной стоимости распределений суммарный — `rankResidual_equalized`
- [ThermoCondensation.lean](Hagi/Budget/ThermoCondensation.lean) — 1/(k+1)! ≤ 1/k! для натурального k. — `inv_fact_mono`
- [TokenWeightBias.lean](Hagi/Budget/TokenWeightBias.lean) — при Σ_i T_i > 0 токенно-взвешенное среднее g равно обычному среднему плюс выборочной ковариации T и g, делённой на среднее T. — `token_weight_decomposition`
- [WaterFilling.lean](Hagi/Budget/WaterFilling.lean) — для c_l ≥ 0 и любого натурального B существует натуральное распределение f с Σ_l f_l ≤ B, при котором — `exists_balanced_allocation`
- [RepairShare.lean](Hagi/Unified/RepairShare.lean) — доли байтов ремонта: `∝ √Δ` не минимакс (контрпример Δ₁=4, Δ₂=1); водонапорение x_i = (1 − r/Δ_i)₊²/c² выравнивает остатки Δ_i(1 − c√x_i) = r, `r` существует (IVT) и вычисляется замкнуто: для активного префикса длины m уравнение Σ(1 − r/Δ_j)² = 1 квадратное `A r² − 2B r + (m − 1) = 0`, `A = Σ 1/Δ_j²`, `B = Σ 1/Δ_j`, меньший корень `r* = (B − √(B² − A(m−1)))/A ≥ 0` — без бисекции. — `sqrt_share_not_minimax`, `water_filling_exists`, `waterfill_quadratic_identity`, `waterfill_rstar_root`, `waterfill_rstar_nonneg`, `waterfill_rstar_closed`
- [WeightedExpAlloc.lean](Hagi/Budget/WeightedExpAlloc.lean) — на конечном непустом ι при κ_i > 0 и w_i > 0 построенное распределение точно удовлетворяет Σ_i w_i·weightedExpAllocation(c, κ, w, B)_i = B. — `weightedExpAllocation_budget`

- Побитное распределение + закон ошибки по стадиям + изо-Фробениус чувствительность + пересертификация собраны в один шаговый сертификат (композиция, без новой математики).

## Hagi/Cert/

- при eps ≥ 0, |Γ̂_k − Γ_k| ≤ eps и 2·eps < Γ̂_i − Γ̂_j следует Γ_j < Γ_i. — `argmax_pair_certified`

- если sel максимизирует Γ̂ и отделён от каждого другого варианта больше чем на 2·eps, то sel максимизирует истинный Γ. — `argmax_select_certified`

- при eps > 0 и 0 < delta < 2·eps существуют две разные истинные функции с противоположными максимумами, обе согласованные с одной eps-точной оценкой. — `tie_ambiguity`

- [Core.lean](Hagi/Cert/Core.lean) — метрики системы (objective/risk/budget/task как функции состояния), отдельная структура обязательств шага с floor, и предикат сохранения floors. — `SystemMetrics`, `StepObligations`, `FloorsKept`
- [Empirical.lean](Hagi/Cert/Empirical.lean) — типизированная обёртка эмпирических посылок с полями measuredLaw/tolerance. — `Empirical`

- тривиальные обязательства (floor 0) держатся при неотрицательном objective. — `zeroFloorObligations`, `floorsKept_zeroFloor`

- положительный drop + реальный спуск + сохранённые уровни budget/risk (нулевой расход) + floors → канонический сертифицированный шаг; переход сохранения floors → переходный шаг через тождественный шаг. — `descentCertStep`, `CertStep`, `holdTransition`, `FloorsKept`, `TransitionStep`, `HoldStep.id`

- Hagi.Cert.CertStepGen — общее ядро сертифицированного шага: общий индекс задач TaskId : Type*; остаток риска — ПОЛЕ riskRem с законом расщепления risk_split (0-пиннинг невозможен по построению), свёрнутый δ-бюджет на явном носителе deltaLevel. — `Hagi.Cert.CertStepGen`, TaskId, riskRem, risk_split, deltaLevel

- Мосты: вложение CertStep и проекция обратно (δ-канал отбрасывается). — `Hagi.Cert.certStep_to_gen`, `CertStep`, `Hagi.Cert.CertStepGen.toCertStep`

## Hagi/Challenge/

- для цепочки StepCert, согласованных drops и spends, начального FloorKept и b_0 ≥ 0, при n ≥ 1 доказаны obj(f(n)) < obj(f(0)) и Σ_{t<n} drops_t ≤ obj(f(0)) − obj(f(n)). — `master_hagi_challenge_v3`, `StepCert`, `FloorKept`

- На конечном состоянии сохраняются FloorKept, b_n ≥ 0 и b_n ≤ b_0 − Σ_{t<n} spends_t. — `FloorKept`

## Hagi/Contracts/
- [CausalKVCacheCert.lean](Hagi/Contracts/CausalKVCacheCert.lean) — **аудит §5.A.4**: KVCacheCert сертифицирует один фиксированный q (тайлы FlashAttention), не авторегрессию. Честная модель: causalAttn, kvRun (шаг t читает q_t и префикс kvs.take (t+1)), kv_run_prefix (причинность: общий префикс длины T ⇒ одинаковые выводы), kv_storage (t+1 пар = O(t·d_k)), kv_step_work (Σ(t+1) = T(T+1)/2; полный пересчёт — в T раз дороже).

- [Hagi/Theory/HadamardIncoherence.lean](Hagi/Theory/HadamardIncoherence.lean) — когерентность `cohSq = ‖w‖∞²/‖w‖₂²`, гейт поворота Адамара.
  - **квадратичный твист**: знаковая диагональ (аналог характеров Лежандра) изометрична: `cohSq (signDiag s hs w) = cohSq w`; гейт по конечному семейству `{w} ∪ {H · signDiag w}` никогда не хуже `cohSq w`. — `signDiag`, `l2Sq_signDiag`, `infNorm_signDiag`, `cohSq_signDiag`, `cohSq_min_family_le`
- [Hagi/Contracts/QuotientShare.lean](Hagi/Contracts/QuotientShare.lean) — разделение работы по фактор-орбите симметрии: точная арифметика стоимости.
  - наивное дерево `W_naive k m = m·(2^k − 1)`, фактор-разделённое `W_sup k (2^k) = k·2^k`. — `W_naive`, `W_sup`, `W_naive_eq`, `W_sup_eq`
  - строгое превосходство при `k ≥ 2` (при `k = 10` — `102×`). — `sup_beats_naive`, `speedup_k10`, `succ_le_two_pow`, `succ_succ_le_two_pow`
  - битовая граница: `n·log n·P²` при `P = k+4` дешевле `n²` ⇔ `k·(k+4)² < 2^k`; порог `k* = 12` (`n ≥ 4096`), при `k = 11` ещё дороже. — `bitCost_beats_dense`, `bitCost_threshold_min`
  - **Hadamard-следствие**: Walsh–Hadamard на `k` кубитах = `W_sup k (2^k)` (`k·2^k` вентилей) и строго дешевле плотного попарного смешивания `W_dense = 2^k(2^k−1)` при `k ≥ 2` (при `k = 10`: 1023×). — `W_dense`, `hadamard_eq_W_sup`, `hadamard_beats_dense`, `hadamard_speedup_k10`; обобщение по основанию `b ≥ 2`: `k·b^k < b^k(b^k−1)` при `k ≥ 2` (случай `b = 3` — ternary/F3-смеси). — `W_sup_b`, `W_naive_b`, `sup_b_beats_naive_b`, `W_sup_b_two`, `ternary_beats_naive`; ANF-полином на `k` переменных: `2^k` монoмов × `k` = `W_sup k (2^k)`, дешевле наивного при `k ≥ 2`. — `anf_monoms_card`, `anf_cost_eq_W_sup`, `anf_beats_naive`
- [BatchCEStepLogit.lean](Hagi/Contracts/BatchCEStepLogit.lean) — шаг с η' = 4A/R'² (logit-размах) — то же состояние, что и словарный шаг, только поле η меняется: L(θ') < L(θ) строго при R'² > 0; сертификат (floor, риск, бюджет) построен для этого шага; при R'² > 0 шаг η ≤ η'. — `batchCEObjective_batchTrainStepLogit_lt`, `batchTrainStepLogitCert`, `batchTrainStepLogit_ge`; оптимальность η* = A/(2C) в классе мажорант: для любой мажоранты CE(θ−ηu) ≤ CE(θ) − ηA + η²C (C > 0) гарантия падения ηA − η²C ≤ A²/(4C) при любом η, равенство при η = A/(2C), и ηA − η²C = A²/(4C) − C·(η − A/(2C))² — шаг A/C из ранней версии давал нулевую гарантию (Map≠Territory) — `certified_drop_le_A2_4C`, `certified_drop_tight`, `certified_drop_decomposition`
- [BatchRangeBF16Cert.lean](Hagi/Contracts/BatchRangeBF16Cert.lean) — точное значение 2·A²/R'² (R'² — logit-размах батча); по-логитная bf16-ошибка — ПОСЫЛКА, универсального утверждения об
- [BatchCEAlignmentBudget.lean](Hagi/Contracts/BatchCEAlignmentBudget.lean) — острая оценка R'²(X, θ, y) ≤ rangeCurvature(X) · A(X, θ, y) на среднюю CE-оценку, без посылок (транзитивность
- [BatchCEBestResidual.lean](Hagi/Contracts/BatchCEBestResidual.lean) — при T > 0 найдётся t ∈ {0, …, T−1}, значение A в котором не превосходит среднего Чезаро за префикс. — `exists_alignment_le_fixedAlignmentCesaro`
- [BatchCEGrowth.lean](Hagi/Contracts/BatchCEGrowth.lean) — значение цели роста на точной последовательности итераций шага роста с карантином не возрастает. — `growthObjective_iteratedQuarantinedGrowStep_antitone`
- [BatchCEBudgetGuard.lean](Hagi/Contracts/BatchCEBudgetGuard.lean) — острый сертифицированный остаток: 0, если R'²(X, θ, y) = 0; иначе 2·A²/R'². — `batchLogitCertifiedDrop`
- [BatchCETrajectory.lean](Hagi/Contracts/BatchCETrajectory.lean) — при непустом словаре V сумма сертифицированных снижений по префиксу не превосходит точную разность между начальной CE и CE после T фактических
- [CEStepCertificate.lean](Hagi/Contracts/CEStepCertificate.lean) — фактические параметры после реального trainStep совпадают с параметрами безопасного шага по категориальной CE. — `coreParameters_ceTrainStep`
- [LogicChoiceCert.lean](Hagi/Contracts/LogicChoiceCert.lean) — выбор маски как CE-задача — 16 масок решётки Венна суть классы (множество функций {0,1,2,3} → {0,1} конечечно), лог-линейная
- [EMTrajectory.lean](Hagi/Contracts/EMTrajectory.lean) — если все наблюдаемые свидетельства положительны: 0 < evidence(c(t,a,i), y(i)), текущие пары сохраняются (условие hKeep) и носители текущих постериоров включены в
- [GatedCEStepCertificate.lean](Hagi/Contracts/GatedCEStepCertificate.lean) — при непустом V и A_gated(X, θ(S), t) > 0 фактический гейтированный trainStep строго уменьшает целевую CE с гейтингом
- [GatedCETrajectory.lean](Hagi/Contracts/GatedCETrajectory.lean) — при непустом V квадрат текущего фиксированного гейтированного выравнивания A_gated для фиксированных входных данных стремится к нулю. — `fixedGatedAlignment_sq_tendsto_zero_uniform`
- [GatedCEGradientNorm.lean](Hagi/Contracts/GatedCEGradientNorm.lean) — градиент гейтированного одноцелевого CE равен −gatedDirection; покоординатно он совпадает с gatedResidualTranspose без предположений сверх
- [GatePipeline.lean](Hagi/Contracts/GatePipeline.lean) — ГЕЙТ-ТЕОРЕМА — пайплайн Python-гейта как он реально используется, в ОДНОМ Lean-модуле (состав: rescale → δ-расписание → union → P(false commit) ≤ δ).

- [GuardedLogitTrajectory.lean](Hagi/Contracts/GuardedLogitTrajectory.lean) — для фиксированного скалярного защищённого контроллера CE не возрастает и сходится к своей точной нижней грани. — `guardedLogitPath_logitCE_antitone`, `guardedLogitPath_logitCE_tendsto_ciInf`
- [HadamardTernaryBridge.lean](Hagi/Contracts/HadamardTernaryBridge.lean) — при s > 0, 0 ≤ μ ≤ 1, оценке ‖x‖₂ ≤ s·√(2^k) и посылке μ-некогерентности ‖Hx‖∞ ≤ μ·‖x‖₂/√(2^k) каждая координата ортонормального Адамара-образа
- [LogitGrad.lean](Hagi/Contracts/LogitGrad.lean) — строчный носитель логит-градиента CE: ∇_z CE = smax(z)_c,v − N(c,v), где N — суб-вероятностная матрица (one-hot или частоты); обобщает форму ceResidual на произвольные N. — `logitGrad`

- формальный audit ledger — Lean-мост Python
  HoeffdingAudit: alpha spending, disjoint cursors
  (proposal-independent slices как полуинтервалы [lo,hi) на ℕ),
  old-task harm, rejected consumption, repeat-task floors, final
  test untouched.

- квадратный n×n комплексный матричный вид логит-градиента — `logitGradM`
  (вещественные записи коэрцированы) — носитель, требуемый Flywheel
  SVD API.

- при посылке rank(Δ) ≤ k всякое достижимое логит-обновление Δ оставляет Frobenius-остаток не меньше квадратичного хвоста сингулярных чисел матрицы логит-градиента за k — прямое следствие нижней оценки Эккарта–Янга. Вывод «голова ранга D ⇒ ранг обновлений ≤ 2D» и нетривиальность хвоста (Prop A.5) отложены и не утверждаются; при k ≥ n оценка тривиальна. — `gradient_bottleneck_bound`

- при заданном θ среднее предсказание усредняет по supplied batch отдельные softmax-вероятности logit-оценок; эмпирическая целевая величина так же усредняет one-hot векторы (единица на позиции y(b)). Это средние вероятностей и one-hot меток, а не среднее параметров или logits. — `meanPrediction`, `empiricalTarget`, `softDef`, `ceLogits`

- для конечного словаря V и κ ≥ 0 реальный бюджетный шаг обучения батча Pareto переводится в обычный контракт шага. Для его состояния-преемника T уменьшение CE равно старому значению batchCEObjective минус новое, стоимость риска равна разности рисков двух состояний, а бюджетный расход — разности бюджетов. — `budgetedParetoStepContract`, `budgetedParetoBatchTrainStep`, `batchCEObjective`

- для реального T — результата бюджетного шага обучения батча Pareto — строится существующий сертификат шага. Требуются положительный словарный размах Q̄(X, θ, y) > 0, κ ≥ 0, κ ≤ предела риска, исходное выполнение FloorHeld для состояния и пола и полная активная guard-посылка: неотрицательный допустимый шаг цены c и не-регрессия CE для каждого supplied sample на каноническом batchTrainStep. Строительство использует существующий batchTrainStepCert и accepted equality, а не новый guard или record cast. — `budgetedParetoStepCert`, `StepCert`, `batchTrainStepCert`, `batchTrainStep`

- при κ > 0 и общей оценке Σ_{t<T} 2·f(t)/κ ≤ A для каждого T следует Σ_{t<T} f(t) ≤ κ·A/2. — `sum_le_of_sum_two_mul_div_le`

- при дополнительном условии f(t) ≥ 0 для всех t последовательность f суммируема и Σ' f(t) ≤ κ·A/2. — `summable_and_tsum_le_of_sum_two_mul_div_le`

- при T > 0 найдётся t < T с f(t) ≤ κ·A/(2·T); это оценка некоторого элемента префикса, а не всех поздних элементов. — `exists_le_of_sum_two_mul_div_le`

- энергия после trainStep с обновлением u равна энергии до шага минус (2·η·Σ_i w_i·g_i − η²·Σ_i g_i²), где η = u.eta, w — веса модели, g = u.grad. — `trainStep_actualDescent`

- при η > 0 и 2·Σ_i w_i·g_i > η·Σ_i g_i² строит сертификат шага с положительным фактическим уменьшением энергии. — `trainStepMinimalCert`

- при дополнительных ограничениях риска, стоимости, исходного FloorHeld и бюджета строит полный сертификат шага; сохранение качества использует неизменность evaluate при параметрическом шаге. — `trainStepCert`

- Мост спектральной идентификации: столбцы row-селектора ортонормированы (P*·P = I)
  → Gram-матрицы встроенного и прямоугольного совпадают → спектр переносится
  (равные матрицы — равные charpoly — равные отсортированные спектры)
  → квадратные сингулярные значения встроенной матрицы равны прямоугольным на Fin(min). — `selP_conjTranspose_mul_selP`, `embedded_gram_eq`, `embedded_eigenvalues₀_eq`, `sort_roots_charpoly_eq_eigenvalues₀`, `embedded_singularValues_eq_rect`

- Детерминированная формализация «средней» контракции квантайзера блоков после Адамара: среднее — энергетическая посылка, не вероятностное усреднение.

- sparsity-certified inference: спектральная маска + compute-доля (упаковка существующих ингредиентов).

- total compute to quality = (шаги до ε) × (FLOP на шаг) — композиция на ядре CertStepGen. — `Hagi.Cert.CertStepGen`
- точная бюджетная идентичность budget(t, n) = budget(t, 0) − Σ расходов. — `budget_telescope_gen`

- cached attention: per-token work t+1 против полного re-attend; cached выход точно равен полной рекомпутации.

- Сколько сэмплов сертифицируют, что выбранная energy-модель оптимальна по population PL-risk.

- при A = U·Σ·Vᴴ ошибка усечённого приближения ранга k равна спектральному хвосту. — `truncated_svd_error_eq_tail`

Код: lm.py:978-1008 — 8 раундов permutation-срезов по 32, per-batch certified drop.

- f(t+1) ≤ f(t) − d(t) ⇒ f(T) + Σd ≤ f(0) (obj = step, [LogitGrowth.lean:62](Hagi/Theory/LogitGrowth.lean); fixedBatchState, [FixedBatch.lean:288](Hagi/Contracts/BatchCETrajectory/FixedBatch.lean); родня fixedBatchObjective_sum_certifiedDrop_le_telescope :368) ([BatchGlobalTelescope.lean:46](Hagi/Contracts/BatchGlobalTelescope.lean), [BatchGlobalTelescope.lean:62](Hagi/Contracts/BatchGlobalTelescope.lean)). — `batch_telescope_fixed`, `fixedBatch_telescope`
- iid-выборка n ⇒ P[mean δ < Σ q·δ + ebGap] ≥ 1 − α (empirical_bernstein_mean_bound, [EmpiricalBernstein.lean:286](Hagi/Probability/EmpiricalBernstein.lean); azumaSum, [Azuma.lean:169](Hagi/Probability/Azuma.lean)) ([BatchGlobalTelescope.lean:76](Hagi/Contracts/BatchGlobalTelescope.lean), [BatchGlobalTelescope.lean:82](Hagi/Contracts/BatchGlobalTelescope.lean), [BatchGlobalTelescope.lean:89](Hagi/Contracts/BatchGlobalTelescope.lean), [BatchGlobalTelescope.lean:98](Hagi/Contracts/BatchGlobalTelescope.lean), [BatchGlobalTelescope.lean:122](Hagi/Contracts/BatchGlobalTelescope.lean)). — `ebGap`, `centeredSample`, `centeredSample_snoc`, `azumaSum_centeredSample`, `batch_drop_generalizes`
- dropB ≤ фактического drop ⇒ obj_G(θ') ≤ obj_G(θ) − dropB + ebGap с вероятностью ≥ 1 − α ([BatchGlobalTelescope.lean:178](Hagi/Contracts/BatchGlobalTelescope.lean)). — `certified_batch_drop_global`
- независимые раунды; union bound 1 − Σ eps ≤ P[A(i) для всех i] (prodPq_union_finset, [CertifiedEstimator.lean:563](Hagi/Probability/CertifiedEstimator.lean)) ([BatchGlobalTelescope.lean:229](Hagi/Contracts/BatchGlobalTelescope.lean), [BatchGlobalTelescope.lean:234](Hagi/Contracts/BatchGlobalTelescope.lean), [BatchGlobalTelescope.lean:237](Hagi/Contracts/BatchGlobalTelescope.lean), [BatchGlobalTelescope.lean:252](Hagi/Contracts/BatchGlobalTelescope.lean), [BatchGlobalTelescope.lean:300](Hagi/Contracts/BatchGlobalTelescope.lean)). — `roundDens`, `roundP`, `roundP_isProb`, `round_marginal`, `rounds_union`
- k раундов: obj(k) ≤ obj(0) − Σ dropB + k·ebGap(α/k) ([BatchGlobalTelescope.lean:341](Hagi/Contracts/BatchGlobalTelescope.lean), [BatchGlobalTelescope.lean:353](Hagi/Contracts/BatchGlobalTelescope.lean), [BatchGlobalTelescope.lean:367](Hagi/Contracts/BatchGlobalTelescope.lean)). — `rounds_telescope`, `roundGood`, `certified_rounds_union`

- Не доказано: консервативность выборки без возвращения относительно iid-EB; независимость раундов от обновления θ — модель, граница условная.
- [HadamardRotateInvariant.lean](Hagi/Contracts/HadamardRotateInvariant.lean) — для ортогональной H выполнено (X·H)·(Wᵀ·H)ᵀ = X·W — обратный поворот квантованных весов не нужен; норма Фробениуса инвариантна; вариант для любого конечного индекса и вариант Адамара—Сильвестра (точно при 2^k); при повороте только первой стадии ошибка = ошибка без поворота + несогласование X·Q₁ − (X·H)·Q₁·(Wᵀ·H)ᵀ; при повороте обеих стадий согласованно: (X·H)·Ãᵀ = X·(H·Ãᵀ) и W − H·Ãᵀ = H·(Wᵀ·H − Ã)ᵀ. — `rotate_mul_transpose`, `frob_sq_inv`, `rotate_mul_transpose_gen`, `hadamard_rotate_mul_transpose`, `two_stage_error_split`, `two_stage_rot_both`
- при повороте обеих стадий ‖W − H·Ãᵀ‖²_F = ‖WᵀH − Ã‖²_F. — `two_stage_rot_both_frob`

## Hagi/Core/

- [Hagi/Core/DyadTree.lean](Hagi/Core/DyadTree.lean) — единый вложенный бинарный носитель над `{-1, +1}`.
  - диадическое значение с нормальной формой `valMid t = leafSum t / 2^d`; нуль без третьего конструктора. — `valMid`, `valMid_eq_leafSum_div_pow`, `valMid_node_neg_pos`
  - потолок знаменателей: на глубине `p+1` знаменатель `valMid` делит `2^(p+1)` (жёсткий потолок вместо экспоненциального роста знаменателей). — `valMid_den_dvd`
  - структурный поворот `rot` — циклотомический (порядок `2^(d+1)`), точная изометрия по сумме квадратов листьев без тригонометрии. — `rot`, `rot_node`, `rot_sqSum`, `rot_node_neg_pos`
  - изоморфизм с гиперкубом: `rebuild f` по таблице листьев `f : List Bool → DyadTree 0`, `path (rebuild f) bs = f bs` на путях длины `k` — `valMid` глубины `k` есть многолинейная оценка по `HC k` (`Dust`). — `path`, `rebuild`, `path_rebuild`
- [Ambig.lean](Hagi/Core/Ambig.lean) — lse(v ↦ z_v + c) = lse(z) + c. — `lse_shift`
- [Attention.lean](Hagi/Core/Attention.lean) — при p_i ≥ 0 норма ошибки взвешенного выхода не превосходит Σ_i p_i·‖e_i‖. — `attention_error_damped_sum`
- [BlockDiag.lean](Hagi/Core/BlockDiag.lean) — блок k действия блочно-диагональной матрицы M на стекованный вектор равен M_k, умноженной на соответствующий срез вектора. — `blockDiagonal'_mulVec_apply`
- [Concat.lean](Hagi/Core/Concat.lean) — для непустого k, N ≠ 0 и N семейств логитов lse их поэлементного среднего не превосходит среднего отдельных lse. — `lse_mean_le_mean_lse`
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

- [BoolVenn.lean](Hagi/Data/BoolVenn.lean) — булевозначная решётка Венна для 16 функций двух переменных: маска как таблица истинности; каждая функция Bool → Bool → Bool. — `atomIdx`, `vennBool`, `venn_universal`
- [BytePatch.lean](Hagi/Data/BytePatch.lean) — длина сегмента seg(s, a, b) равна b − a в натуральной арифметике. — `seg_length`
- [DBridge.lean](Hagi/Data/DBridge.lean) — при pW_v ≥ 0 и Σ_v pW_v = 1 квадрат взвешенного среднего d не превосходит взвешенного второго момента. — `dQuad_nonneg`
- [DField.lean](Hagi/Data/DField.lean) — для строго положительных p1, q1, p2, q2 и нормированных p1, p2 KL продуктовых распределений равно KL(p1‖q1) + KL(p2‖q2). — `kl_product`
- [DataMixing.lean](Hagi/Data/DataMixing.lean) — при K ≥ 0 функция ρ ↦ mixingLoss(K, c, ρ) выпукла на всём пространстве пропорций. — `mixing_loss_convex`
- [Distill.lean](Hagi/Data/Distill.lean) — для строго положительных q, p выполняется KL(q‖p) = CE(q, p) − CE(q, q). — `kl_eq_ce_gap`

- для строго положительной нормированной q и строго положительного x сумма Σ_i q_i·ln(x_i) не превосходит ln(Σ_i q_i·x_i). — `log_weighted_jensen`

- для строго положительных нормированных q, p выполняется Σ_i q_i·f_i ≤ Σ_i q_i·ln(q_i/p_i) + ln(Σ_i p_i·e^(f_i)); вероятностный шаг PAC-Bayes здесь не доказывается. — `gibbs_variational`

- преобразование Жегалкина/Мёбиуса как рекурсивная «бабочка» по последней координате, T(f) = (T(f₀), T(f₀) ⊕ T(f₁)), на таблицах истинности (Bool^n → Bool). — `anfTransform`

## Hagi/Probability/
- [PmiPinskerLower.lean](Hagi/Probability/PmiPinskerLower.lean) — **аудит §4.5**: построчная Pinsker-нижняя граница для низкорангового скипа PMI (вместо тривиальной σ_{r+1}/√(mn)): kl_row_decomp (chain rule при равных маргиналах), kl_ge_weighted_row_tv (KL ≥ (1/2)Σ_x p(x)·TV_x² через pinsker_sqrt_kl + one_minus_bc_le_half_kl).
- [OptimalityFamily.lean](Hagi/Probability/OptimalityFamily.lean) — **аудит А.2**: класс в `skip_optimal_on_family` (маргинал + условная таблица) — синглтон (`family_eq_singleton`: `p = p₀`). Нетривиальная замена `CondFamily` (фиксирована только `conditionalRow`, маргинал свободен): `p0_mem_CondFamily`, `conditionalRow_sum`, `CondFamily_mem_iff` (для любого маргинала `m` — элемент `m x·cond p₀ x y`), `cond_family_lower_zero` (без реального Budget нижняя граница `L = 0` тривиальна — оптимизация содержательна только при бюджете).
- [DiscreteVille.lean](Hagi/Probability/DiscreteVille.lean) — anytime-стоп для iid holdout (дискретный Ville без Measure): L_t = ∏_{i<t} e^{X(ω_i)} на iid q с E_q e^X ≤ 1; остановленный при первом пересечении L_{t+1} ≥ a процесс с явным флагом (ℝ × Bool) — супермартингал E[S_{t+1}] ≤ E[S_t], значит P[∃t ≤ n: L_t ≥ a] ≤ 1/a. В форме stop-rule: P[∃ t ≤ n: Σ_{i<t} X(ω_i) ≥ ln(1/δ)] ≤ δ — без log n (union bound даёт log n). Разряжает «гипотезу контракта» AnytimeHoldoutStop. — `stopped_exp_nonincreasing`, `ville_stopped`, `hit_of_ge`, `hit_mono`, `anytime_stop_iid`, `ville_finset_union` (конечная сетка λ_k: P[∃k∈S: hit_k] ≤ Σ_k 1/a_k — выбор λ по сетке без нарушения iid-посылки, цена ln|S| к порогу)
  - **Ville на детерминированной подпоследовательности**: проверка супермартингала только в точках `τ j ≤ n` (напр. `τ j = j⁴`) даёт `P[∃ j < m: L_{τ j} ≥ a] ≤ 1/a` — та же константа, что у пошагового Ville, **без union-штрафа за `m`**: флаг `stopped` липкий (`hit_mono`), попадание на сетке ⇒ попадание на полном горизонте. — `hitGrid`, `ville_grid`; anytime-стоп на сетке: `P[∃ j < m: Σ_{i<τ j} X_i ≥ log(1/δ)] ≤ δ` (форма stop-rule кода с разреженным каденсом). — `anytime_stop_grid`
- [DiscreteVille.lean](Hagi/Probability/DiscreteVille.lean) — anytime-стоп со сдвигом: если E_q e^{Y} ≤ e^{κ}, то P[∃ t ≤ n: Σ_{i<t} Y_i ≥ t·κ + ln(1/δ)] ≤ δ; порог обязан содержать t·κ — при κ > 0 порог ln(1/δ) без сдвига границу δ не даёт (Map≠Territory: код 0f0d1e1 взял ln 20 без t·κ при λ из Bennett). Любая мажоранта E e^{Y} ≤ 1 + κ (Bennett, ψ-Бернстайн) — посылка через 1 + κ ≤ e^κ. — `anytime_stop_shifted`, `anytime_stop_of_mgf_le`
- [DiscreteVilleConditional.lean](Hagi/Probability/DiscreteVilleConditional.lean) — условный Ville: приращения X_t(ω_{<t}, v) зависят от истории; L_{t+1} = L_t·e^{X_t}; при ∀t ω Σ_v q(v)e^{X_t(ω,v)} ≤ 1 процесс — супермартингал, остановленный при первом пересечении L_{t+1} ≥ a (флаг (ℝ × Bool), реактивен) ⇒ P[∃t ≤ n: L_t ≥ a] ≤ 1/a (a > 1). Делает законным адаптивный λ_t по прошлым данным (выборочная σ̂² по ω_{<t}) — закрывает 13e без априорного бюджета. — `stoppedC_step_le`, `hitC_mono`, `ville_conditional`
  - **Ville на сетке, условная версия**: `P[∃ j < m: L_{τ j} ≥ a] ≤ 1/a` для условного супермартингала (`E[e^{X_t}|префикс] ≤ 1`) — событие на сетке вложено в `∃ t ≤ n`, union-штрафа за `m` нет. — `hitGridC`, `ville_grid_conditional`
- [MirrorHedgeMWU.lean](Hagi/Probability/MirrorHedgeMWU.lean) — MWU/Hedge с потерями ℓ ≥ 0: при η·ℓ ≤ 1/2 log-потенциал ≤ 2·√(η·ℓ̄·ln K) и regret ≤ √(2T·ln K); при клипе ℓ ≤ L достаточно η ≤ 1/(2L) (код: клип 10, η = 0.05 — ровно граница); оптимальная propensity по нормам потерь минимизирует MSE оценки. — `mwu_sqrt_bound`, `mwu_small_of_clip`, `selectedLoss_optimalPropensity_mse_le`

- два условия приёма с δ/2 на каждое (0 < δ < 2): ложный приём ≤ δ — форма для кода выбора снимок|EMA. — `admit_two_conditions_half_delta`
- гейт worst_growth с клиппингом, односторонняя версия: если E D + E(−c − D)₊ ≤ g₀ (большие улучшения не штрафуются), то P(mean clip − radius(σ², 2c) > g₀) ≤ α; посылка слабее симметричной (E(|D| − c)₊), заключение то же. — `admit_false_le_clipped_one_sided`
- при 0 ≤ c: clip c x − (−c − x)₊ ≤ x — нижняя граница без штрафа за большие улучшения (d > c); в среднем E[clip c d] − E[(−c − d)₊] ≤ E[d]; односторонний хвост ≤ симметричного (|x| − c)₊. — `clip_lower_one_sided`, `mean_clip_lower_one_sided`, `clip_one_sided_le_sym`

- при 0 < a ≤ b выполняется ln b − ln a ≤ (b − a)/a. — `log_sub_le_div`

- для положительных a, b справедливо |ln a − ln b| ≤ |a − b|/min(a, b). — `abs_log_sub_le`

- при 0 < δ ≤ 1 и δ ≤ p_v, q_v ≤ 1 для всех v выполняется |H(p) − H(q)| ≤ (2/δ + 2·ln(1/δ))·TV(p, q); полная граница Фаннеса с сингулярным членом не доказывается. — `entropy_lipschitz_smooth`

- на конечном непустом V сумма Σ_v e^(−ℓ_v/T) при T → +∞ стремится к |V|. — `partition_hot_limit`

- для двухуровневой системы с ε > 0 средняя энергия ε/(1 + e^(ε/T)) строго возрастает при 0 < T₁ < T₂. — `two_level_meanEnergy_strictMono`

- если ℓ_v ≥ 0, то при T → 0⁺ сумма статистических весов стремится к числу состояний с ℓ_v = 0. — `partition_cold_limit`

- [AdaptiveSuccess.lean](Hagi/Probability/AdaptiveSuccess.lean) — на конечном независимом произведении, для X_{i,v} ∈ [0,1], общего пола SuccessFloor(p, X, p₀), n > 0 и t > 0 вероятность события — `adaptive_success_count_floor`
- [Azuma.lean](Hagi/Probability/Azuma.lean) — лемма Хёфдинга для префикса ограничивает MGF условно центрированной величины с −c ≤ X ≤ c через e^(λ²c²/2); MGF-версия Азумы по префиксным условным средним даёт — `hoeffding_lemma_prefix`, `azuma_mgf`
- [ThermoBridge.lean](Hagi/Probability/ThermoBridge.lean) — реализованный SNR записывается как квадрат среднего, делённый на дисперсию batchMean; snr(g, B) = B·snr(g, 1) точно. — `snr_realized`, `snr_linear`
- [PMFBridge.lean](Hagi/Probability/PMFBridge.lean) — равенство двух явных сумм probAccept и bernPoly; биномиальные веса C(n, j)·p^j·(1−p)^(n−j). — `probAccept_eq_bernPoly`, `bernPoly`, `binomWeight`
- [CertifiedEstimator.lean](Hagi/Probability/CertifiedEstimator.lean) — для независимых X_i ∈ [0,1]: односторонний хвост суммы центрирований имеет границу — `hoeffding_chernoff`, `hoeffding_tail`, `hoeffding_two_sided`
- [ChernoffCGF.lean](Hagi/Probability/ChernoffCGF.lean) — для положительных q: ln Σ q·e^(c·g) = c·μ + ln Σ q·e^(c·(g−μ)); нормировка q в этой алгебраической формуле не требуется. — `cgf_centering`

- [ConditionalSuccess.lean](Hagi/Probability/ConditionalSuccess.lean) — при 0 < δ < 1, измеримости, значениях S_t ∈ [0,1] и независимости по i сумма успехов с вероятностью не меньше 1 − δ ограничена — `success_count_lower`, `success_count_lower_p0`, независимости
- [EntropyConvexity.lean](Hagi/Probability/EntropyConvexity.lean) — для положительных a, b: Σa·ln(Σa/Σb) ≤ Σ a·ln(a/b); KL выпукла по первому аргументу при 0 < λ < 1 и положительных — `log_sum_ineq`, `kl_convex_first`
- [ExpChord.lean](Hagi/Probability/ExpChord.lean) — хорда экспоненты есть псевдоним Hagi.Foundations.exp_chord_r; для положительного нормированного q и a ≤ g ≤ b, a < b, центрированный MGF ограничивается хордой между a — `exp_chord`, `Hagi.Foundations.exp_chord_r`, `hoeffding_chord_mgf`
- [FiniteBayes.lean](Hagi/Probability/FiniteBayes.lean) — свидетельство наблюдения вычисляется как Σ_x p₀(x)·K(x, y); при положительном свидетельстве апостериорная вероятность p₀(x)·K(x, y) нормируется этим свидетельством, а — `observationEvidence_eq_sum`, `posterior_apply`
- [FiniteEM.lean](Hagi/Probability/FiniteEM.lean) — центральное разложение выражает CE(q, jointMass(model)) − H(q) как −log evidence + KL(q, posterior) при положительном свидетельстве наблюдения и supp(q) ⊆ supp(posterior). — `ceDef`, `jointMass`, `entDef`
- [FiniteFamilyConfidence.lean](Hagi/Probability/FiniteFamilyConfidence.lean) — для заранее фиксированного конечного семейства и независимых [0,1]-выборок все истинные средние одновременно не превосходят выборочные средние плюс eps. — `finite_family_upper_confidence`
- [FiniteLogScore.lean](Hagi/Probability/FiniteLogScore.lean) — при неотрицательных нормированных p, q и поддержке (p_x > 0 → q_x > 0): KL(p‖q) ≥ 0, а равенство нулю эквивалентно — `klDef_nonneg_of_support`, `klDef_eq_zero_iff_of_support`
- [FiniteMultiEM.lean](Hagi/Probability/FiniteMultiEM.lean) — при положительных свидетельствах наблюдения и включениях поддержек старых апостериорных законов в новые суммарное убывание отрицательного — `total_negativeLogEvidence_drop_eq`
- [Freedman.lean](Hagi/Probability/Freedman.lean) — при |X| ≤ b, нулевом условном среднем, Σq·X² ≤ σ и λ ≥ 0 MGF не превосходит e^(λ²·σ·e^(λ·b)/2); итерация этой границы по — `freedman_lemma_prefix`, `freedman_mgf`
- [GibbsCooling.lean](Hagi/Probability/GibbsCooling.lean) — при T > 0 и зазоре E(v*) + δ ≤ E(v) для всех v ≠ v* доля Гиббса минимизатора не меньше 1 − |V \ {v*}|·e^(−δ/T). формулировка — `gibbs_concentration`
- [KLSBridge.lean](Hagi/Probability/KLSBridge.lean) — для неотрицательной нормированной q, C ≥ 0, из посылки Пуанкаре для каждого направления и оценки чувствительности (sens(a, x))² ≤ L²·sqN(a) следует — `gradCovBound`
- [LinkedFlip.lean](Hagi/Probability/LinkedFlip.lean) — переход представляется как (ν.map(eventMask(neighbors)))(x ⊕ y); для ν = pure(none) канал оставляет x на месте, а для pure(some(a)) применяет — `linkedChannel_apply`
- [MarkovPathSupport.lean](Hagi/Probability/MarkovPathSupport.lean) — если начальная точка принадлежит поддержке initial и первые k ≤ T переходов принадлежат поддержкам ядер, существует полная история в поддержке — `historyLaw_support_of_path`
- [MomentBounds.lean](Hagi/Probability/MomentBounds.lean) — для положительного нормированного q и a ≤ g ≤ b: Var(g) ≤ (b−a)²/4, среднее абсолютного отклонения не превышает (b−a)/2, а также — `popoviciu_var`, `popoviciu_abs_dev`
- [NoiseTemperature.lean](Hagi/Probability/NoiseTemperature.lean) — при непустом наборе из b элементов среднее batchMean равно popMean; далее даётся точное — `batchMean_unbiased`, `batch_variance_eq`
- [RankedStopRouting.lean](Hagi/Probability/RankedStopRouting.lean) — если каждый поддерживаемый нетерминальный переход выполняет R(a, b) и строго увеличивает rank, терминальные строки являются pure(a), rank(a) ≤ B и B ≤ T, то — `PMF.pure`
- [SphericalAngle.lean](Hagi/Probability/SphericalAngle.lean) — при n > 0: Ω(n+2) = (2π/n)·Ω(n); чётная ветвь ограничивается геометрически от 8, нечётная — от 9. — `sphericalAngle_add_two`, `sphericalAngle_even_geo`, `sphericalAngle_odd_geo`
- [StationaryFlatness.lean](Hagi/Probability/StationaryFlatness.lean) — для натуральнозначного X ≤ M на конечном вероятностном пространстве E[X] = Σ_{k<M} P(X ≥ k+1). — `tail_sum_identity`

- [TotalCorrelationGap.lean](Hagi/Probability/TotalCorrelationGap.lean) — закон сохранения сложности блоковой дистилляции: для строго положительного p на X×Y и независимого предиктора indepProd p (x,y) = p_X(x)·p_Y(y) зазор CE(p, p_X⊗p_Y) − CE(p, p) = Σ_x p_X(x)·KL(p(·|x) ‖ p_Y) — взаимная информация I(X;Y). — `indep_gap_eq_mutual`
  зазор ≥ 0; зазор = 0 ⇔ p(x,y) = p_X(x)·p_Y(y) для всех (x,y): однопроходная дистилляция блока безубыточна тогда и только тогда, когда элементы блока независимы (латент z, обнуляющий условную взаимную информацию, обязателен). — `indep_gap_nonneg`, `indep_gap_eq_zero_iff_indep`
  при латенте Z: для каждого z зазор независимого предиктора на p(·|z) равен I(X;Y | Z=z) ≥ 0; средний по z зазор — взвешенная сумма условных взаимных информаций: латент полезен ровно настолько, насколько уменьшает I(X;Y|Z). — `condJoint`, `indep_gap_cond`, `indep_gap_cond_nonneg`
  если маргинал X равномерен: `ln|X| − Σ_y p_Y(y)·H(X | Y=y) = Σ_y p_Y(y)·KL(X|y ‖ X) = I(X;Y)` — условная энтропия порядка 1 ≥ (1−τ)·ln|X| ⇔ I(X;Y) ≤ τ·ln|X|: критерий шумового домена `0.985·ln 256` ⇔ `I ≤ 0.083` nat. — `conditionalCol`, `condCol_sum`, `kl_condCol_uniform`, `uniform_cond_gap`
  CE(p, q_X⊗q_Y) = CE(p_X, q_X) + CE(p_Y, q_Y) для любых положительных q_X, q_Y; поэтому p_X⊗p_Y минимизирует CE среди всех произведений (на шумовом доменте p = p_X⊗p_Y — среди всех предикторов по `indep_gap_eq_zero_iff_indep`): «улучшение» опоры на шуме — флуктуация. — `ce_prod_split`, `indep_optimal_on_noise`
  цепное тождество: `H(X,Y) = H(X) + Σ_x p_X(x)·H(Y | X=x)` — выигрыш следующего контекста `H(Y|X_1..X_k) − H(Y|X_1..X_{k+1}) = I(Y; X_{k+1} | X_≤k) ≥ 0`: «читать дальше» полезно ровно на условную взаимную информацию. — `cond_entropy_chain`

- [AnchorRelay.lean](Hagi/Probability/AnchorRelay.lean) — эстафета якорей M₀ → M₁ → … → M_K для функции расстояния D (рефлексивность, симметрия, треугольник; tvDef — пример через tvDist): телескоп дрейфа d(M_K, P*) ≤ d(M_0, P*) + Σ_{j<K} d(M_j, M_{j+1}) — без внешнего якоря сумма дрейфов единственная граница. — `Dist`, `chain_le_sum`, `relay_telescope`, `tvDist`
  если каждый шаг ≥ ε, то max(d(M_K,P*), d(M_{K+1},P*)) ≥ ε/2 — якорь не ближе к истине, чем полшага. — `relay_floor`
  если уровень m ≤ K имеет внешние данные/верификатор с d(M_m, P*) ≤ δ, то d(M_K, P*) ≤ δ + Σ_{j=m}^{K−1} drift j — сброс накопленного дрейфа. — `relay_reset`
  при drift j ≤ c·q^j, 0 ≤ q < 1: Σ_{j<K} drift j ≤ c/(1−q) — бюджет ограничен независимо от глубины лестницы. — `relay_geometric_budget`, `pow_le_one_of_lt_one`
  если d(M_{m·i}, P*) ≤ δ на каждом уровне m·i, шаги ≤ ε и r < m, то d(M_{m·q+r}, P*) ≤ δ + ε·r — периодический сброс ограничивает дрейф величиной δ + m·ε независимо от числа ступеней q (критерий частоты сброса). — `relay_periodic_reset`
  если сертификат уровня m дан в KL: klDef(p_{M_m}, p*) ≤ κ (обе pmf строго положительны), то по Пинскеру d(M_K, p*) ≤ √(2κ) + Σ_{j=m}^{K−1} drift j — мост от KL-сертификатов кода (nat) к TV-метрике. — `relay_kl_reset`
  если δ + ε·m ≤ B и r < m, то d(M_{m·q+r}, P*) ≤ B — достаточная частота сброса: период m ≤ (B − δ)/ε; чем меньше шаг дрейфа, тем реже нужен внешний сброс. — `relay_budget_sufficient`
  сертификат уровня не переносится без ограничения дрейфа: на ℝ с d = |·−·| для любых δ ≥ 0, B ≥ 0 есть M с d(M_0, P*) ≤ δ и d(M_1, P*) > B — опора, установленная на уровне m (смена кода — частный случай смены модели), действительна на K только через `relay_reset`. — `absDist`, `cert_stale_counterex`
### Hagi/Optimization/FrobeniusResidual.lean — остаток Фробениуса маскирует малые σ (аудит POLAR_ADAPTIVE)

| theorem | statement | status |
|---|---|---|
| `diagDrop_residual_frobenius_sq` | для `diag(√(1−r),1,…,1)`: `‖XXᵀ−I‖_F² = r²` | proved |
| `residual_masks_sigma` | `e(X) = ‖XXᵀ−I‖_F/√m = ε`, но `σ² = 1 − √m·ε` — в `√m` раз хуже, чем допускает `‖·‖₂ ≤ ε` | proved |
| `diag_max_residual_bounds` | `max_i |(XXᵀ−I) ii| ≤ ε ⇒ σ_i² ≥ 1 − ε` (диагональный случай) | proved |
| `opnorm_residual_lower` | **общий случай**: `‖XXᵀ−I‖₂ ≤ ε ⇒ (1−ε)‖v‖² ≤ ‖Xᵀv‖²` для всех `v` (через `specNorm`) | proved |

Критерий раннего выхода цепочки PolarExpress (HAGI_v2 `97058f2`, POLAR_ADAPTIVE) должен
использовать `‖XXᵀ−I‖₂` (или `σ_min`), не среднеквадратичный по Фробениусу. TO-CODE 75.

### Hagi/Probability/ZeroFailureCert.lean — правило нуля отказов

  - **разложение CE на потоке**: `CE(p,q) = (фон − I_stream) + KL(p‖q)`, `I_stream = CE(p,p₀) − CE(p,p)`; выигрыш над фоном `ΔCE = I_stream − KL ≤ I_stream` (корреляция потока — потолок), `I_stream − χ² ≤ ΔCE`; избыточная CE: `¼‖p−q‖₁² ≤ KL ≤ χ²`; константа потока сокращается в разности моделей (аналог «дальнего якоря»). — `chiSqDef`, `kl_le_chiSq`, `ce_stream_sandwich`, `IStream`, `ce_stream_split`, `delta_ce_eq_IStream_sub_kl`, `delta_ce_le_IStream`, `delta_ce_ge_IStream_sub_chiSq`, `ce_diff_cancel_stream`; **нулевой тест гейта роста**: `KL(p‖q) ≥ I_stream ⇒ ¬(τ ≤ ΔCE)` при `τ > 0`; модель-фон `q = p₀` имеет `KL = I_stream` — рост от «случайного старта» до уровня фона не проходит гейт. — `gate_rejects_of_kl_ge_IStream`, `kl_background_eq_IStream`; аудит выбеливания: белый остаток (`q = p`) ⇒ `ΔCE = I_stream` (вся структура извлечена); `ΔCE ≤ 0` ⇒ `KL ≥ I_stream` (ничего не извлечено). — `whitened_residual_full_extraction`, `no_gain_implies_kl_ge_IStream`; построчная (лаговая) версия: `∑ w a·ΔCE_a ≤ ∑ w a·I_stream(p_a, p₀)` — корреляция по контексту-лагу `a` есть потолок выигрыша модели, видящей только `a` (при `A = X`, `w = margA`, `r = условная строка по лагу`). — `cond_delta_ce_le`
  - **цепное правило Trunk vs cache**: `I((a,b);X) = I(a;X) + I(b;X|a)`, `I(b;X|a) = H(X|a) − H(X|a,b) ≥ 0` (условие уменьшает энтропию: линейность `ceDef` по первому аргументу + самo-минимальность `ceDef` по строкам); CE-гейт без отключённого кэша переоценивает ствол на величину `I(b;X|a)`. — `ceDef_linear`, `condHAB`, `condHA`, `condHAB_le_condHA`, `Ifull`, `IA`, `IA_le_Ifull`, `mi_chain_rule`, `cond_mi_nonneg`; дизъюнктный контекст (`p_{X|a,b} = p_{X|a}`) ⇒ `Ifull = IA` — провал CE ниже плато `log |V|` на дизъюнктном потоке = чистая структурная корреляция (доля запоминания = `Ifull − IA`). — `condHA_eq_split`, `disjoint_cache_Ifull_eq_IA`, `ceDef_uniform`

- **Идея.** Словарь принимается после `n` успехов без отказа; при истинном отказе `q` это происходит с вероятностью `(1−q)^n ≤ exp(−qn)`. Уверенность `1−δ` в `q ≤ τ` требует `n ≥ ln(1/δ)/τ`.
- **Статус.** DERIVED.
- **Формулы.**
  - `(1−q)^n = ∏_{i<n} (1−q)`; `(1−τ)^n ≤ exp(−τn)` при `τ ≤ 1`. — `zero_failure_prob`, `one_sub_pow_le_exp`
  - если `ln(1/δ)/τ ≤ n`, то `P(ноль отказов | q ≥ τ) = (1−τ)^n ≤ δ`: `n` успехов опровергают `q ≥ τ` с уверенностью `1−δ`. — `zero_failure_count`
  - `τ = 1/1000`, `δ = 1/20`: `n ≥ 1000·ln 20` (≈ 2996). — `zero_failure_count_thousand`
  - если `n ≥ ln(2/δ)/(2τ²)`, то `2·exp(−2τ²n) ≤ δ`: двусторонний Hoeffding-хвост для оценки среднего по `n` наблюдениям в `[0,1]` (дрейф ε, надёжность словаря) в пределах `τ` с уверенностью `1−δ`. — `hoeffding_tail_size`
  - разрешение плато-стопа: при шуме контроля `|ν| ≤ σ` улучшение `Δ` видно по порогу `ε` только если `Δ > ε + σ`; при `Δ ≤ ε − σ` — никогда: порог `ε` обязан превышать `σ`, иначе счётчик плато считает шум. — `plateau_resolution`, `plateau_blind`
  - на разности двух зашумлённых контролей (`|ν_i| ≤ σ` каждый, без независимости) шум ≤ `2σ`: порог `ε` различает только `Δ > ε + 2σ` (при независимости — `√2·σ`). — `plateau_resolution_diff`
  - энергия профиля потерь: `Σ_t ℓ_t² = N·μ² + Σ_t (ℓ_t − μ)²` — нулевая гармоника есть `N·μ²`, остаток — сумма энергий всех гармоник `k ≥ 1`; пик AC на периоде `P` — сигнал `I(X_t; X_{t−P} | …)` (лаговый контекст по `cond_entropy_chain`). — `loss_energy_split`
  - аналитическая инициализация `b_out = ln P_train`: стартовая CE на p равна `H(p) + KL(p ‖ P_train)` — униграммная структура train достаётся бесплатно, междоменная избыточность остаётся нейросети. — `prior_init_shift_ce`
  - успехи на train — не сертификат: для любого `D` и `x ∉ D` есть прогнозатор безошибочный на `D` и ошибающийся на `x`; правило нуля отказов требует независимых испытаний (holdout), не повторов обучающей выборки. — `zero_failure_memorized_counterex`
  - цена пола `q = (1−α)p + α/|V|`: `CE(p,q) ≤ CE(p,p) − ln(1−α)` (для α = 0.02: ≤ 0.020 nat за позицию); отсутствующие в train байты получают массу `α/|V|`. — `prior_floor_cost`
  - сдвиг логита по контексту не меняет распределения: `softmax(z + c) = softmax(z)` — периодическую волну дефицита `d_t = ln(p/q)` нельзя вычесть калибровкой, только формой `q(·|c)` (лаговые признаки). — `softDef_shift_invariant`
- **Следствие для кода.** Пороги `BYPASS_T5_MIN = 3`, `BYPASS_T3_MIN = 6`, `BYPASS_L_MIN = 3` при цели `ε = 10⁻³` не состоятельны: при n = 6 безотказных наблюдений отказ `q ≥ 10⁻³` исключается лишь с уверенностью `1 − (1−10⁻³)^6 ≈ 0.6 %`. Либо порог ≈ 3000, либо цель ε_w ослаблена до `1 − δ^{1/n}` (для n = 6, δ = 0.05: ε ≈ 0.39) — TO-CODE 20.


- [MacroButterfly.lean](Hagi/Probability/MacroButterfly.lean) — «эффект бабочки» при сжатии 0 → k: макро-состояние T : V → W, push p T w = Σ_{T v = w} p v; Σ_w push = Σ_v p, p v ≤ push p T (T v), H(T X) = −Σ_v p_v·ln p_{T v}. — `push`, `push_sum`, `push_self_le`, `ent_push`
  H(T X) ≤ H(X): разность — сумма членов p_v·ln(p_{T v}/p_v) ≥ 0; неинъективный T теряет информацию. — `macro_entropy_le`
  если T v = T v' и q постоянна на волокне, то |p v − q v| + |p v' − q v'| ≥ |p v − p v'|: противоположные микро-продолжения в одном волокне неразличимы для якоря уровня k. — `fiber_collision_bound`

- единый concentration-API для Hoeffding-семейства средних хвостов: concConfidence(ε, n) = e^(−2nε²) — канонический односторонний [0,1] confidence; concConfidenceTwoSided(ε, n) = 2·exp(−2nε²); парный радиус concRadius(δ, n) = √(ln(1/δ)/(2n)) с двойственностью concRadius_valid; concConfidence_pm1_rescale — [−1,1]-форма гейта e^(−nη²/2) есть concConfidence(η/2, n) (радиус на [−1,1] удваивается). — `concConfidence`, `concConfidenceTwoSided`, `concRadius`, `concRadius_valid`, `concConfidence_pm1_rescale`

- EB-confidence как дополнение Freedman — σ̂-подстановка + аддитивный член (Maurer–Pontil). — `freedman_tail_two_sided`, `eb_radius_algebra`, `empirical_bernstein_bound`, `empirical_bernstein_mean_bound`

## Hagi/Dynamics/

- [EndpointContraction.lean](Hagi/Dynamics/EndpointContraction.lean) — при 0 ≤ κ < 1, β ≥ 0 и рекуррентности x(t + 1) ≤ κ·x(t) + β·c(t) выполняется x(T) ≤ κ^T·x(0) + β·Σ_{i<T} κ^i·c(T − 1 − i). — `endpoint_bivariate_bound`, `endpoint_geometric_tail`, `endpoint_depth_budget`, `learning_time_lower_bound` (обёртки `geom_sum_le_inv`/`contraction_limit` над Foundations удалены — используются `Hagi.Foundations.*` напрямую)
- [GrowthBridge.lean](Hagi/Dynamics/GrowthBridge.lean) — при α > 0, C(0) ≥ 0, C(t + 1) ≥ C(t)·(1 + α)^(s(t)) и N ≤ Σ_{t<T} s(t) выполняется C(T) ≥ C(0)·(1 + α)^N. — `capability_exp_growth_floor`

- при δC, δL > 0 переход S → S не удовлетворяет предикату продуктивного шага. — `idle_not_productive`

- сертифицированный переход несовместим с равенством энергии до и после перехода; из такого перехода выводится продуктивность при фактическом спаде энергии не меньше δL > 0. — `ctv3_idle_contra`, `productive_of_ctv3`

- при e(t) + delta(t) ≥ 0 свойство «бюджет жив на шаге T + 1» влечёт «бюджет жив на шаге T». — `budget_consumed`

## Hagi/Energy/

- [EntropyProduction.lean](Hagi/Energy/EntropyProduction.lean) — при p(x) > 0 и q(x) > 0 выполняется e^(−entropyProduction(p, q, x)) = q(x)/p(x). — `exp_neg_entropyProduction`
- [FreeEnergy.lean](Hagi/Energy/FreeEnergy.lean) — при строго положительных q, p и Σ_v q(v) = 1 выражение Σ_v q(v)·((−τ)·ln(p(v)) + C) + τ·Σ_v q(v)·ln(q(v)) равно τ·KL(q‖p) + C. — `free_energy_gap`
- [Landauer.lean](Hagi/Energy/Landauer.lean) — для положительных нормированных распределений до и после шага (wPre, wPost), cUnit > 0 и посылок cUnit·KL(wPost‖wPre) ≤ dissipation и dissipation ≤ κ·s·quantErr следует — `landauer_sandwich`

- [SingleCellDescent.lean](Hagi/Energy/SingleCellDescent.lean) — дискретное одно-клеточное ядро — точная дельта энергии переноса ОДНОЙ клетки.
- [EnergyCoordinateStep.lean](Hagi/Energy/EnergyCoordinateStep.lean) — координатная минимизация как ТОЧНЫЙ KL-сертификат — безопасная дискретная альтернатива Эйлеровым шагам непрерывного потока.

- [PoEBound.lean](Hagi/Energy/PoEBound.lean) — для конечных непустого множества переменных V и K, весов w(i) ≥ 0 с суммой 1 и границы R(i) на размах z(i) − Σₗ w(l)·z(l) доказано — `poe_logZ_second_order`
- [PreNorm.lean](Hagi/Energy/PreNorm.lean) — для вещественных x, b, s при условии перекрёстного зануления x·b = 0 доказано точное (x + s·b)² = x² + s²·b²; общая «независимость ветвей» в утверждение не входит. — `var_recursion`
- [Quantizer.lean](Hagi/Energy/Quantizer.lean) — при Δ > 0 ближайший узел сетки Δ·round(x/Δ) отличается от x не более чем на Δ/2, а повторное квантование не меняет узел. — `gridQ_error`, `gridQ_idem`
- [STEStep.lean](Hagi/Energy/STEStep.lean) — для нормированного x ∈ [−1, 1] тернарное округление tern(x) имеет ошибку |x − tern(x)| ≤ 1/2. — `tern_distortion_round`
- [Ternary.lean](Hagi/Energy/Ternary.lean) — кодирование пяти тритов в base-3 инъективно; используемое арифметическое условие — 3^5 ≤ 2^8. — `tritEncode_injective`

- Дискретная парная энергия: pairwiseEnergy(B, K, x) = Σ_i B(i)(x(i)) + (1/2)·pairwiseInteractionSum(K, x) на конечных переменных/доменах; КОНВЕНЦИЯ: ordered-pair сумма по j ≠ i, множитель 1/2 вне её, симметрия K НЕ предполагается.

- непрерывная часть, разделённая на (1) алгебраические тождества и (2) supplied-trajectory теорему — БЕЗ какого-либо ODE-existence API.

## Hagi/Ensemble/

- [MergePrice.lean](Hagi/Ensemble/MergePrice.lean) — при M − W(i) = −dev(i) квадратичная модель QuadModel(xs, W, M) точно равна sigmaPrice(xs, dev). — `merge_price_quad`
- [GapLaw.lean](Hagi/Ensemble/GapLaw.lean) — для строго положительного p с суммой 1 зазор twoGap(p, d) неотрицателен; он равен нулю тогда и только тогда, когда d(u) = c для некоторой константы c. — `twoGap_nonneg`, `twoGap_zero_iff`
- [Hoeffding.lean](Hagi/Ensemble/Hoeffding.lean) — для вероятностного p, M > 0 и условия |d(u) − d(v)| ≤ M доказано twoGap(p, d) ≤ M²/4. — `twoGap_bounded`
- [PolicyCompatibility.lean](Hagi/Ensemble/PolicyCompatibility.lean) — если Dmax < Dpolicy, то утверждение «интеграция одобрена» (twoGap, price, Dpolicy, Dmax) ложно независимо от величин twoGap и price. — `integration_rejects_far_teacher`
- [QFormerBridge.lean](Hagi/Ensemble/QFormerBridge.lean) — для неотрицательных весов W(b) с маргиналиями Σ_{b: b(i)=t} W(b) = p при t = true и 1 − p при t = false доказано Σ_b W(b)·puncturedSum(x, b) = p·Σ_i x(i). — `punctured_unbiased`
- [SigmaKernel.lean](Hagi/Ensemble/SigmaKernel.lean) — для Σ = Aᵀ·A доказано ⟨v, Σ·v⟩ = ‖A·v‖²; квадратичная форма равна нулю ровно при A·v = 0. — `quad_form_factorization`, `quad_form_zero_iff`
- [UniformCert.lean](Hagi/Ensemble/UniformCert.lean) — для положительных нормированных w, ограниченных центрированных d(k) и 2·|K|·e^(−2ε²/(b − a)²) < 1 существует v, для которого |d(k)(v)| < ε при всех k. — `two_sided_good_point`

## Hagi/Growth/

- при α ≥ 0, γ > 0, ρ ≥ 0, C(t) > 0, начальном конусе, капе C(t + 1) ≤ (1 + α)·C(t), динамике D, пороге на β, шаге C(t + 1) = C(t) + G(t) и γ·D ≤ G доказано одновременно (1 + α)^T·C0 ≤ C(T) и C(T) ≤ (1 + α)^T·C0. — `cone_exact_exponential`

- из C(t + 1) = C(t) + G(t), b·(1 − σ)^t ≤ G(t) для t < T и 0 < σ ≤ 1 следует C(T) ≥ C0 + b·(1 − (1 − σ)^T)/σ. — `band_guaranteed_growth_range`

- при b ≥ 0, 0 < σ < 1, C0 ≤ Cstar, σ·(Cstar − C0) < b и ln(1 − σ·(Cstar − C0)/b)/ln(1 − σ) ≤ T доказано достижение Cstar ≤ C(T). — `time_to_target_log`

- [FiberNecessity.lean](Hagi/Growth/FiberNecessity.lean) — если разделённые задачи обслуживаются своими конфигурациями, отображение конфигураций инъективно на семействе и — `configs_injective_on_separated`, `used_configs_lower_bound`
- [GainDecomposition.lean](Hagi/Growth/GainDecomposition.lean) — из разложения mergeDecomp(W, M, dev) следует N·M = Σ W. — `merge_is_mean`
- [GainRenewal.lean](Hagi/Growth/GainRenewal.lean) — при γ > 0, ρ ≥ 0, равенстве gain-канала по смыслу двух оценок γ·D ≤ G ≤ γ·D и D(t + 1) ≥ ρ·D(t) + inj − ξ доказано ρ·G(t) + γ·(inj − ξ) ≤ G(t + 1). — `gain_renewal_recurrence`
- [GammaDeficit.lean](Hagi/Growth/GammaDeficit.lean) — при α, γ, Cstar > 0, верхнем gain-законе, D ≤ Dbar, gate и существовании момента достижения Cstar ≤ C(t) необходимо α·Cstar ≤ γ·Dbar. — `gamma_min_for_target`
- [Grow.lean](Hagi/Growth/Grow.lean) — точно (N·M + c)/(N + 1) = M − certifiedGain(N, M, c); при c < M certifiedGain даёт положительный прирост и строго меньшую новую границу. — `newBound`, `certifiedGain_positive`
- сумма конечного семейства выигрышей инвариантна относительно любой перестановки индексов. — `sum_perm_invariant`
- [NoiseDisentangle.lean](Hagi/Growth/NoiseDisentangle.lean) — для ненулевого целого N и попарно ортогональных n(i) с ‖n(i)‖² = σ² среднее имеет квадрат нормы ровно σ²/N. — `orthogonal_noise_averaging`
- [PlasticityLedger.lean](Hagi/Growth/PlasticityLedger.lean) — для конечного семейства распределений P(i), строго положительных P(i)(v) и смеси famMix(P)(v) каждое KL(P(i)‖famMix(P)) ≤ ln(|I|). — `kl_le_log_card`

- [SelfDevelopment.lean](Hagi/Growth/SelfDevelopment.lean) — при наличии безопасного a₀ с G(a₀) > 0 существует безопасный a′ с G(a′) > 0 и G(a₀) ≤ G(a′). — `self_development_find`
- [StateBinding.lean](Hagi/Growth/StateBinding.lean) — при 0 < α, 0 < γ, ρ ≥ 0, положительной начальной capability, начальном конусе, полевых законах шага, gain- и frontier-динамики, капе и пороге на β — `capability_geometric_growth_state`
- [Takeoff.lean](Hagi/Growth/Takeoff.lean) — если (1 + e(t))·x(t) ≤ x(t + 1) и 1 + e(t) > 0 при t < T, то x0·∏_{t<T}(1 + e(t)) ≤ x(T). — `elasticity_chain`
- [Thermostat.lean](Hagi/Growth/Thermostat.lean) — при 0 < α < 1, T0 > 0, δ > 0, 0 < θ < 1 и t ≥ ⌈ln(δ/(T0·ln(1/θ)))/log(α)⌉ доказано e^(−δ/(T0·α^t)) ≤ θ. — `thermostat_stop`

- при 0 < σ ≤ 1 и нижнем PL-шаге для любого ε > 0 найдётся T, после которого Cstar − ε ≤ C(t). — `saturation_limit`

- при σ ≤ 1, верхнем PL-шаге и C0 ≤ Cstar доказано (1 − σ)^t·(Cstar − C0) ≤ Cstar − C(t). — `pl_gap_geometric_lo`

- при γ, k > 0, σ ≤ 1, точном cone-шаге, обеих PL-оценках, ConeRatio и C0 ≤ Cstar доказана двусторонняя полоса C0·(1 + γ·k)^T ≤ C(T) ≤ Cstar − (1 − σ)^T·(Cstar − C0). — `geometric_band_with_saturation`

- при α > 0, capability(t + 1) = capability(t) + growGain(t) и α·capability(t) ≤ growGain(t) для всех t получается capability(0)·(1 + α)^T ≤ capability(T). — `capability_geometric_of_local`

- точечный и причинный эффекты неотрицательны; нулевое изменение выхода на всём выбранном наборе даёт нулевой эффект, а существование точки с положительным эффектом делает средний эффект положительным.

- для неотрицательных весов сумма живой и пассивной массы равна полной массе. — `mass_split`

## Hagi/Generalization/

- при λ, ν, ε_Q ≥ 0, посылках эмпирической пригодности, ограничении прироста риска величиной budget и условии Qgen(S′) ≥ Qgen(S) − ε_Q потенциал удовлетворяет Φ′ ≤ Φ − ε_E + λ·budget + ν·ε_Q. — `generalization_safe_step`

- условия ModeDrop, эмпирического обобщения (h_emp_G) и строгое ε_Q < ε_Qmode несовместимы. — `modeDrop_rejected`

- при строго положительных весах скаляризации глобальный argmin не равен строго доминируемому checkpoint. — `selector_skips_dominated`

## Hagi/Geometry/

- при x ≥ 2 выполнено π/3 ≤ arccos(1/x), а при x > 1 — arccos(1/x) < π/2. — `dihedral_angle_ge_pi_div_three`, `dihedral_angle_lt_pi_div_two`

- для n ≥ 2 и K = n·(n+1)/2 доказано (π/3)·K ≤ K·arccos(1/n) < (π/2)·K. — `euclid_sum_bounds`

## Hagi/Information/

### Hagi/Information/DAGCompression.lean — PageRank-ценность узлов DAG (фикс §5.1 arXiv:2603.20396)

- **Идея.** Статья «Compression is all you need» (§5.1) предлагает метрику ценности узла `I₁ = π` (стационарный PageRank на DAG зависимостей с телепортом к высокой компрессии). Формула `P(v,u) = α·w(u,v)/W(u) + (1−α)·J₀(v)/Z` даёт `0/0` для стоков (`W(u)=0`). Здесь: столбец стока = телепорт `τ`; чтобы оператор был чистым `α`-сжатием, нужна расширенная матрица ссылок `Q̃` (для стоков `Q̃(·,u) = τ`), а не `Q` статьи — с `Q` разность образов на стоках не сокращается.
- **Статус.** DERIVED.
- **Формулы.**
  - ℓ¹-норма `l1 x = Σ|x v|`, неотрицательность; вероятностный вектор `IsDist`. — `l1`, `l1_nonneg`, `IsDist`
  - `Q(v,u) = w(u,v)/W(u)`, столбец стока нулевой; субстохастичность `Σ_v Q(v,u) ≤ 1`. — `linkMatrix`, `linkMatrix_nonneg`, `linkMatrix_col_sum_le`
  - `Q̃`: для стоков столбец = `τ`; стохастичность `Σ_v Q̃(v,u) = 1`. — `augmentedLink`, `augmentedLink_nonneg`, `augmentedLink_col_sum`
  - `‖Q̃x‖₁ ≤ ‖x‖₁`. — `augmentedLink_l1_nonexpansive`
  - `P(v,u) = α·Q̃(v,u) + (1−α)·τ(v)`; для стока столбец = `τ`; каждый столбец — распределение. — `pagerankMatrix`, `pagerankMatrix_eq`, `pagerank_col_isDist`
  - `Pπ₁ − Pπ₂ = α·Q̃(π₁ − π₂)` на вероятностных векторах. — `pagerank_diff_eq`
  - **ℓ¹-сжатие**: `‖Pπ₁ − Pπ₂‖₁ ≤ α·‖π₁ − π₂‖₁`. — `pagerank_l1_contraction`
  - **единственность** стационарного распределения при `α < 1` (без Перрона–Фробениуса). — `IsStationary`, `pagerank_stationary_unique`
  - анти-Pudlák гейт: изолированный узел (нет входящих ссылок) получает нулевую массу телепортации. — `pagerank_isolated_zero_teleport`
  - метрики Table 3 статьи: узел с обёрнутой и развёрнутой длинами; T₀(u) = unwrapped/max(wrapped,1), I₀ = proof/max(statement,1); `T₀ ≥ 1` для непустого узла при `wrapped ≤ unwrapped`; сумма wrapped ≤ сумма unwrapped по списку; `I₀ > 1 ↔ max(statement,1) < proof`. — `Node`, `reductiveCompression`, `deductiveCompression`, `reductiveCompression_nonneg`, `reductiveCompression_ge_one`, `hierarchy_compresses`, `deductiveCompression_gt_one_iff`
  - bypass-макрос как источник компрессии (п.3.3): `T₀ = n·g / max w 1` для `n` покрытых позиций с экономией `g` и записью `w` бит; окупается ⇔ `w ≤ n·g ∧ 1 ≤ n·g` (мост `ExactBypass.ce_split` ↔ `reductiveCompression`). — `bypassT0`, `bypassT0_ge_one_iff`
- **Следствие для `MDLPrune`.** Плоская цена `libCodeCost` (см. `prune_can_drop_useful_expert`) не различает несущий макрос и одноразового эксперта; `I₁ = π` различает: узел с входящими ссылками сохраняет массу, изолированный курьёз — нет (`pagerank_isolated_zero_teleport`).
- **Мост к `MDLPrune`** (`Hagi/Theory/MDLPruneRank.lean`): цена с PageRank-скидкой `bits' e = bits e − λ·π e`; удаление `e` меняет код-стоимость на `−(bits e − λ·π e)`; если `bits e ≤ λ·π e` (узел окупается своей PageRank-массой), удаление не уменьшает стоимость и цель при безразличной предсказательной потере — контрапункт к `prune_can_drop_useful_expert`. — `rankedBits`, `rankedCost`, `rankedCost_eq`, `rankedCost_erase`, `rankedCost_erase_ge`, `prune_keeps_load_bearing`

- при росте ширины n ≤ m ключ, дополненный нулями, сохраняет косинусное сходство с любым прошлым воспоминанием: cos(pad u, pad v) = cos(u, v); суммы квадратов и скалярное произведение не меняются. — `cosSim_zeroPad_invariant`

- если каждая задача из sep-separated набора good tasks допускает подходящий ответ через некоторое состояние S, то число задач не превосходит числа состояний. — `separated_needs_capacity`

- в аналогичной модели с кодированием encode: A → Q и |Q| ≤ 2^B число задач не превосходит 2^B. Отдельно доказана лишь неотрицательность log₂(|S|) для непустого конечного S, а не оценка взаимной информации. — `router_capacity_bound`, `bits_floor`

- при N > 0 и положительной энергии devEnergyF(dev) существует k, для которого devEnergyF(dev)/N ≤ ‖dev_k‖². — `recoverable_avg`

## Hagi/Learning/

- [FOOF.lean](Hagi/Learning/FOOF.lean) — при обратимости regCov(X, λ) определённый foofW(V, X, λ) удовлетворяет foofW·regCov = V·Xᵀ. — `foof_normal_eq`
- [HRCN.lean](Hagi/Learning/HRCN.lean) — при ненулевом знаменателе сдвиг значений v(s, i) на w(s, i)·b меняет доменный вклад ровно на charProjR(w, b). — `domainTerm_gauge_shift`
- [HadamardProjectors.lean](Hagi/Learning/HadamardProjectors.lean) — charProjR(w, charProjR(w, v)) = charProjR(w, v). — `charProjR_idem`
- [RCDL.lean](Hagi/Learning/RCDL.lean) — для dualW(W0, xs, vs) доказана поточечная формула (W0·q)(i) + Σ_t dotProduct(xs(t), q)·vs(t)(i). — `dual_apply`
- [SpectralBudget.lean](Hagi/Learning/SpectralBudget.lean) — если для каждого w квадрат доменной ошибки не превосходит δ²·‖charProjR(w, v)‖² и δ ≥ 0, то ‖v − Q‖² ≤ δ²·‖v‖² в форме скалярного произведения. — `spectral_budget`
- [TernaryPert.lean](Hagi/Learning/TernaryPert.lean) — для конечной вещественной матрицы E выходная норма ограничена √(frobSq(E))·eunorm(x); основа — скалярное произведение. — `frob_submul`, `cs_dotProduct`
- [ToyTrajectory.lean](Hagi/Learning/ToyTrajectory.lean) — при 0 < η < 2, cost ≤ budget и loss(S, a) > 0 существуют положительный drop и соответствующий сертификат шага. — `honest_step_cert`
- [TrainingTransition.lean](Hagi/Learning/TrainingTransition.lean) — энергия после шага равна taskEnergy(S) − (2η − T·η²)/2·Σ_j taskGrad(S, j)². — `taskStep_identity`

- CE смеси распределений не хуже взвешенного среднего CE компонент (Jensen); логит-смесь и смесь распределений — разные объекты.

- цепочка из m принятых адаптаций: адаптация k тратит срез δₖ на задачу tsk(k); суммарные расходы равны исходным расходам плюс Σₖ δₖ. Контракт контроля забывания старых задач — не доказан. — `auditSpendChain`, `auditSpendChain_delta_split`

### Hagi/Model/HNetD.lean

- [HNetD.lean](Hagi/Model/HNetD.lean) — D-уровневая иерархия (п.6.2 разбора arXiv:2603.20396)

### Hagi/Unified/RepairShareOpt.lean (дополнение) — minimax в active-set

| theorem | statement | status |
|---|---|---|
| `resid_max_ge_active` | без посылки `r ≤ Δ i`: при `∑ share = 1` и активном домене любой профиль `y` имеет `∃ i, r ≤ resid` | proved |
| `share_is_minimax_active` | `share` (с нулевыми долями у `Δ i ≤ r`) minimax-оптимален | proved |

Закрывает разрыв `share_is_minimax` (hrmin) — покрывает полный water-filling
(`waterfill_rstar_closed`), где малые домены получают долю 0. Аудит п.5.

### Hagi/Unified/StitchingEProcess.lean (дополнение) — вероятностный аналог composed_never_increases

| theorem | statement | status |
|---|---|---|
| `gate_risk_union` | `μ{gate_t ∧ bad_t} ≤ α_t ∀t<T ⇒ μ{∃t<T: gate_t ∧ bad_t} ≤ Σ_{t<T} α_t` | proved |
| `gate_risk_union_le_delta` | при `Σ α_t ≤ δ` (δ-ledger): `P(∃t<T: gate ∧ bad) ≤ δ` | proved |

Закрывает разрыв `CertifiedStepCompose.composed_never_increases` (детерминированная
посылка hcert там — импликация для всех ω): риск anytime-петли ограничен budget'ом,
а не по-ω импликацией. Аудит п.4'.

### Hagi/Optimization/MuonEpsGain.lean (дополнение) — Theorem 1 Jawanpuria (preconditioned GD)

| theorem | statement | status |
|---|---|---|
| `p5_small_lower` | `p5 a b c u ≥ (a − |b|U² − |c|U⁴)·u` на `[0,U]`: малые направления сохраняют gain `≈ a₁` | proved |
| `precond_descent` | `⟨Δ,G⟩ ≥ c‖Δ‖²`, `L`-smooth ⇒ `f' ≤ f − c²/(2L)·‖Δ‖²` (шаг `η = c/L`) | proved |
| `muon_direction_gain` | при верхнем линейном gain `p(u) ≤ C·u`: `p(u)²(n+ε) ≤ C·p(u)·s` ⇒ `⟨Δ_i,G_i⟩ ≥ ((n+ε)/C)‖Δ_i‖²` | proved |
| `p5_small_upper` | `p5 a b c u ≤ (|a|+|b|U²+|c|U⁴)·u` на `[0,U]` | proved |
| `rt3_chain_linear_upper` | на `[0,1]`: `p(u) ≤ 102200·u` (u ≤ 1e-5: композиция 15·3·3; u ≥ 1e-5: `rt3_gain_bound`) | proved |
| `muon_direction_gain_closed` | **Theorem 1 Jawanpuria замкнут**: preconditioned gain `≥ (n+ε)/102200` (численно `p(u)/u ≤ 20.9`, константа грубая) | proved |

С `eps_update_vanishes` (`Δ → 0` при `G → 0`) — сходимость к стационарной точке
(Theorem 1 Jawanpuria в preconditioned-GD форме). Посылка hlin замкнута
(`rt3_chain_linear_upper`): численно p(u)/u ≤ 20.9 на [1e-5,1] (максимум при u→1e-5),
формальная константа 102200 груба — уточнение через пошаговую верхнюю границу.
(максимум при u→1e-5), формальная константа 102200 груба.

### Hagi/Contracts/GradientBottleneckIdentification.lean (дополнение) — разряжение hΔ

| theorem | statement | status |
|---|---|---|
| `lowRank_step_rank` | `Δ = U·Vᴴ`, `U : m×r`, `V : n×r` ⇒ `rank Δ ≤ r` (Muon/PolarExpress шаг) | proved |

В `gradient_bottleneck_bound_rect_true_tail` посылка `hΔ` выполняется с `k = r`.
Аудит п.6 (hΔ) закрыт; hE (Freedman ↔ stitched) остаётся открытым.

### Hagi/Model/KronReduction.lean — редукция Крона сохраняет PSD (Shuman II-F)

| theorem | statement | status |
|---|---|---|
| `fromBlocks_quad` | `vᵀ M v` для `fromBlocks A B C D` = `x₁ᵀ(A x₁ + B x₂) + x₂ᵀ(C x₁ + D x₂)` | proved |
| `schur_psd` | `M` PSD, `D` обратима ⇒ `A − B D⁻¹ C` PSD (завершение квадрата, `y* = −D⁻¹Cx`) | proved |

Обосновывает Kron reduction для HNetD/MSA2 coarsening (TO-CODE 77 доп.).

### Hagi/Model/GraphTikhonov.lean — лапласиан PSD, тихоновский фильтр (Shuman 1211.0053)

| theorem | statement | status |
|---|---|---|
| `lap_quad` | для симметричного `W`: `vᵀLv = (Σ_ij W_ij (v_i−v_j)²)/2` (форма Дирихле) | proved |
| `lap_psd` | `W ≥ 0` ⇒ `vᵀLv ≥ 0` | proved |
| `tikhonov_lower` | `γ ≥ 0` ⇒ `‖v‖² ≤ vᵀ(I + γL)v` (фильтр `(I+γL)⁻¹` не усиливает) | proved |
| `schrodinger_psd` | обобщённый лапласиан `L + diag V`, `V ≥ 0` ⇒ PSD | proved |
| `schrodinger_lower` | `V ≥ vmin` ⇒ `vmin·‖v‖² ≤ vᵀ(L+diag V)v` (потенциал `bits − λπ`, MDLPruneRank) | proved |
| `pow_support_path` | `(L^k) i j ≠ 0` ⇒ путь длины `k` по рёбрам-носителю (K-хоп локализация, Shuman III-A2) | proved |
| `sq_support_two_hop` | `L^2 i j ≠ 0` ⇒ `∃ m, E i m ∧ E m j` | proved |
| `polyFilter_support` | SGWT: `polyFilter a K L i j ≠ 0` ⇒ `∃ k ≤ K, graphPath E k i j` (радиус K не зависит от масштаба) | proved |
| `polyFilter_radius` | два масштаба `a, b` одного порядка K локализованы одинаково | proved |

Обосновывает TO-CODE 77: графовый тихоновский перенос между доменами
(AdapterBank / NegativeTransfer) вместо бинарного «объединять/изолировать».

### Hagi/Model/SoftmaxPerturb.lean — T-независимая устойчивость softmax (P1 разряжен)

| theorem | statement | status |
|---|---|---|
| `softmax_sub_le` | `‖h‖_∞ ≤ b ⇒ |softmax(z+h) i − softmax z i| ≤ e^{2b} − 1` (не зависит от `z`, `T`, словаря) | proved |
| `softmax_ratio_le` | `p' i ≤ e^{2b}·p i` и `p i ≤ e^{2b}·p' i` | proved |
| `softmax_sub_eq_zero` | `h = 0 ⇒ p' = p` | proved |

Разряжает посылку P1 `FastArch3Transfer`; при QK-RMSNorm вклад `≤ e^{2‖dx‖} − 1 ≈ 2‖dx‖`.
TO-CODE 74.

### Hagi/Model/GDNMultikey.lean — ранг-1 обновление GDN: не-расширение и оптимальный шаг

- [GDNMultikey.lean](Hagi/Model/GDNMultikey.lean) — **аудит §5.A.5**: gdn_beta_contrac — **аудит §5.A.5**: gdn_beta_contraction только для ‖k‖ = 1. Для произвольного k: rank1_norm_sq (‖x − βk(kᵀx)‖² = ‖x‖² − (2β − β²‖k‖²)(kᵀx)²), rank1_nonexpansive_of_le_two (0 ≤ β‖k‖² ≤ 2 ⇒ не расширяет; при k = 0 — тождествен), rank1_expands_of_large (β‖k‖² > 2 ⇒ расширяет на k — взрыв GDN_BETA2). TO-CODE 73.

| theorem (доп.) | statement | status |
|---|---|---|
| `rank1_proj_residual` | `β = 1/‖k‖²`: `‖res‖² = ‖x‖² − (kᵀx)²/‖k‖²` (проекция на `k^⊥`) | proved |
| `rank1_proj_min` | `β = 1/‖k‖²` минимизирует `‖res(β)‖²` (разность `≥ 0`) | proved |

- [SpecDecodingCost.lean](Hagi/Model/SpecDecodingCost.lean) — **аудит §5.A.5**: speculative_win игнорировал цену драфта. Честный критерий (Leviathan 2023): цикл стоит ρk + 1 (ρ = c_draft/c_target); spec_cost_win_iff (ρk < Σ_{i=1..k} α^i), spec_gain_eq (Σ(α^i − ρ)), spec_no_win_of_rho_ge_alpha (ρ ≥ α — выигрыша нет ни при каком k), spec_gain_step/_mono (вогнутость по k), spec_optimal_k_exists (k* = min{k : α^{k+1} ≤ ρ}).
- [MSA2TreeOptimal.lean](Hagi/Model/MSA2TreeOptimal.lean) — **аудит §5.A.5 + ShmidtS-аудит**: оптимум 2-уровневого индексатора hier2_optimal (min = 2√(K₀ s)), hier2_optimal_value (r₂* = √(K₀/s)); beam-модель L-уровневого дерева beamKeys = K₀/r^L + L·s·r (прежняя Σr^i давала Θ(K₀) — в 21× хуже), beamKeys_at_full_depth, beamKeys_log (s(1 + r·log_r(K₀/s)) — логарифм по K₀; якорь 116 при K₀=65536).
NetD.lean — D-уровневая иерархия (п.6.2 разбора arXiv:2603.20396)

- **Идея.** Обобщение `hier2Positions` (`T / r1 / r2`) на глубину `D`: позиции главной сети `T / Π r ℓ` сжимаются экспоненциально по `D`, а суммарная память узлов всех уровней остаётся линейной по `T` и не растёт с `D` (геометрическая прогрессия).
- **Статус.** DERIVED.
- **Формулы.**
  - `hierDPositions T r D = T / Π_{ℓ<D} r ℓ`, `levelNodes`, `hierDMemory`. — `hierDPositions`, `levelNodes`, `hierDMemory`
  - `rmin^D ≤ Π r ℓ` при `r ℓ ≥ rmin ≥ 1`. — `prod_ge`
  - при `r ℓ ≥ rmin ≥ 1` позиции `≤ T / rmin^D`. — `hierD_positions_le`
  - узлы уровня `d` `≤ T / rmin^d`. — `levelNodes_le`
  - при `rmin > 1` память `Σ_{d ≤ D} T / rmin^d ≤ T · rmin/(rmin − 1)` — не зависит от `D`. — `hierD_memory_le`
## Hagi/Model/

- при n > 0 и Σ_i P_i = 1 выполнено 1/n ≤ Σ_i P_i², с равенством ровно при P_i = 1/n для всех i; неотрицательность P для этой квадратичной формулировки не требуется. — `switch_floor`, `switch_floor_eq_iff`

- если A·x = 0, то (W + B·A)·x = W·x. — `lora_kernel_preserved`

- ‖rezeroStep(x, fx, α) − x‖ ≤ |α|·‖fx‖; нулевой коэффициент оставляет x неподвижным. — `ReZero.rezero_perturb_bound`

- на конечном носителе уровней l стоимость задана как adaptiveCost(c, M) = Σ_l c_l·M_l²; при c_l ≥ 0, M_l ≥ 0, L ≥ 0, r > 0 и поточечном условии M_l ≤ L/r: adaptiveCost(c, M) ≤ Σ_l c_l·(L/r)². — `adaptive_le_static`

- при тех же условиях, если дополнительно c_{l₀} > 0 и M_{l₀} < L/r, неравенство стоимостей строгое. — `adaptive_lt_of_strict`

- [AlignmentRisk.lean](Hagi/Model/AlignmentRisk.lean) — для непустого конечного словаря V, строго положительных нормированных p, q: V → ℝ, c ≥ 0 и односторонней посылки risk ≤ c·(½·Σ_v |p_v − q_v|) даёт (формулировка обрывается в оригинале). — `kl_budget_risk_bound`
- [Attention.lean](Hagi/Model/Attention.lean) — при T ≥ 1, d ≥ 1 и n_kv < n_h отношение стоимостей KV-кэшей равно n_kv/n_h и строго меньше единицы; mla_cache_saving даёт (формулировка обрывается в оригинале). — `gqa_kv_ratio`, `gqa_kv_lt`, `mla_cache_saving`
- [AttentionSpend.lean](Hagi/Model/AttentionSpend.lean) — при положительных T, n, n_h, d: hybridAttnCost(T, w, n_kv, d) / denseAttnCost(T, n, n_h, d) = ((2·w+1)/n)·(n_kv/n_h); при 2·w+1 < n и n_kv < n_h отношение строго (формулировка обрывается в оригинале). — `hybrid_ratio`
- [BYOL.lean](Hagi/Model/BYOL.lean) — для bl(u, v) = 1 − cosS(u, v) при посылке CSCarrier(u, v), то есть |cosS(u, v)| ≤ 1: 0 ≤ bl(u, v) ≤ 2; из cosS(u, v) = 1 следует bl(u, v) = 0. — `bl_bounds`, `bl_zero_at_perfect`

- [CEExpansion.lean](Hagi/Model/CEExpansion.lean) — новый логит равен ceLogits(X, θ)_v + Z_v·γ; поэтому при γ = 0 CE сохраняется при произвольной новой координате. — `ceLogits_expandedParameters`, `ceOneHot_expandedParameters_zero`
- [CEGradient.lean](Hagi/Model/CEGradient.lean) — производная CE по направлению h равна Σ_v (softmax(Xθ)_v − [v = t])·(Xh)_v: сумма по словарю из остатка softmax, умноженного на сдвиг логитов; направление спуска — антипараллельный транспонированный остаток. — `fderiv_ceOneHot_mulVec`

- [CEPadding.lean](Hagi/Model/CEPadding.lean) — для любого d: d ≤ paddedDimension(d), paddedLogicalBits(d) = 16·((d+4)/5); unpadVector(padVector(w)) = w. — `paddedDimension`, `paddedLogicalBits`, `unpadVector`, `padVector`
- [CEQuantized.lean](Hagi/Model/CEQuantized.lean) — на непустом конечном словаре V: если |z_v − y_v| ≤ r для всех v, то CE(t, z) ≤ CE(t, y) + 2·r. — `ceOneHot_le_of_abs_sub_le`
- [CEStorageBound.lean](Hagi/Model/CEStorageBound.lean) — |JointCode(G)| ≤ 2^(groupPayloadBits(G)); та же граница для log₂ |JointCode(G)|. — `card_jointCode_le_payload`, `log_card_jointCode_le_payload`
- [CertifiedTransition.lean](Hagi/Model/CertifiedTransition.lean) — при gap ≥ 0, η ≥ 0 и κ·s < 2·growGain (поля входа u и eff) сертификат строится для конкретной пары: состояние S типа GrowthState(X) и шаг advance(S, u). — `certifiedTransition_of_advance`
- [ComputeOptimal.lean](Hagi/Model/ComputeOptimal.lean) — при A, B, C > 0 оптимум N* = √(A·C/B) > 0, и chinchillaLoss(A, B, C, N*) = 2·√(A·B/C); также глобальная нижняя граница этого значения для (формулировка обрывается в оригинале). — `chinchilla_optimum`
- [ConsolidationMirror.lean](Hagi/Model/ConsolidationMirror.lean) — на непустом конечном V, при T > 0 и строго положительном нормированном ρ₀: прирост равен разности потерь приора и шага Гиббса. — `grow_gain_from_mirror`
- [CycleCertificate.lean](Hagi/Model/CycleCertificate.lean) — один сертификат за T шагов для траекторий C, Φ, B даёт: C(T) = C(0) + Σ gain, Φ(T) ≤ Φ(0) − Σ drop + Σ risk, B(T) = B(0) − Σ spend. — `cycle_certificate_composition`

- [DiffAttention.lean](Hagi/Model/DiffAttention.lean) — softmax(x + c) = softmax(x): общий аддитивный сдвиг логитов не меняет softmax-веса. — `sm_shift`
- [DistillCert.lean](Hagi/Model/DistillCert.lean) — на векторах длины n: при δ > 0, lip ≥ 0, 0 ≤ dist2 ≤ dbound и dist2² = Σ(teacher − student)²: Σ(quantStudent − student)² ≤ n·(δ/2)². — `quant_L2`
- [GDNBridge.lean](Hagi/Model/GDNBridge.lean) — one-hot обновление Gated DeltaNet равно colInterp(S, i, v, g, β): записываемый столбец интерполируется между затухшим состоянием и v с коэффициентом β. — `gdn_onehot_interp`

- [Generative.lean](Hagi/Model/Generative.lean) — DDPM: ᾱ задаётся рекуррентностью произведения. При 0 ≤ β_i ≤ 1 последовательность ᾱ не возрастает; если 0 < b < 1 и b ≤ β_i ≤ 1, даётся экспоненциальная граница (формулировка обрывается в оригинале). — `alphaBar_succ`, `alphaBar_mono`, `alphaBar_exp_bound`
- [Grokfast.lean](Hagi/Model/Grokfast.lean) — g = gLow + gHigh; усиленное направление переписывается как (1+λ)·gLow + gHigh. — `decompose`, `amp_recompose`
- [RoPETransfer.lean](Hagi/Model/RoPETransfer.lean) — RoPE-передача (изометрия, сдвиговая инвариантность).
  - **диадическая аппроксимация RoPE**: `|x − round x| ≤ 1/2`; для любого `θ` найдётся `k` с `|θ − kπ/2^q| ≤ π/2^(q+1)`; ошибка 2D-поворота `‖rot2 θ v − rot2 θ' v‖² ≤ 4(θ−θ')²‖v‖²` (Липшиц sin/cos) ⇒ при диадическом угле ошибка ≤ `4(π/2^(q+1))²‖v‖²` — RoPE становится точным диадическим оператором без cos/sin. — `abs_sub_round_le_half`, `rot2`, `rot2_sub_le`, `exists_dyadic_angle`
- [Hagi/Model/CEGroupedScalePattern.lean](Hagi/Model/CEGroupedScalePattern.lean) — ≤ n+1 тернарных паттернов на блок по всем шкалам.
  - `pattern w s i = roundTern (w i/s) = sign (w i)`, пока `s < 2|w i|`, затем `0`. — `pattern`, `pattern_eq_if`
  - опора `support w s = {i | s < 2|w i|}` антимонотонна (цепь), паттерн ⇔ опора; в цепи разные множества имеют разные мощности ⇒ на любом конечном `T ⊂ (0,∞)` число паттернов ≤ n+1 (для n = 5: ≤ 6 вместо 255). — `support`, `support_anti`, `pattern_eq_of_support`, `support_eq_of_pattern`, `support_chain`, `support_eq_of_card_eq`, `pattern_card_le`
- [Hagi/Optimization/PolarExpressCert.lean](Hagi/Optimization/PolarExpressCert.lean) — бассейн шага Ньютона–Шульца и конечный гейт.
  - `g(s) = 3s/2 − s³/2`: `g − 1 = −(s−1)²(s+2)/2` (квадратичное сжатие к 1), `g − s = s(1−s²)/2`; на `(0,1)` рост `s < g < 1`; **расходимость `g < −s` только при `s² > 5`** (при `3 < s² < 5` — `|g| < s`, сжатие к −1, а не расходимость). — `nsStep`, `nsStep_sub_one`, `nsStep_sub_self`, `nsStep_lt_one_of_lt_sqrt3`, `nsStep_gt_self_of_lt_one`, `nsStep_neg_of_gt_sqrt5`, `nsStep_abs_lt_self_of_between`
  - предикат приёма для `Option ℝ`: `none ⇒ отказ`, `admitOption = true ⇒ значение конечно` — проверка конечности строго до порогов (NaN-прохождения как ok). — `admitOption`, `admitOption_none`, `admitOption_isSome`
- [Hagi/Runtime/TwoCutoffAccum.lean](Hagi/Runtime/TwoCutoffAccum.lean) — целочисленный суб-сеточный аккумулятор: малые обновления не теряются (ответ на потерю малых шагов в `BF16Delta` и квантовщике EF21).
  - состояние `(W, acc)`, шаг `(W + (acc+r)/b, (acc+r) % b)`: `W·b + acc` растёт ровно на `r` (точно), `0 ≤ acc < b`; после `n` шагов — ровно `n·r`. — `step`, `step_invariant`, `step_acc_bound`, `iterate_invariant`
- [Hagi/Theory/MasterCertV36.lean](Hagi/Theory/MasterCertV36.lean) — блок сертификации `hagi_master_v36`: конъюнкция (C1)–(C11), каждая — делегат к доказанной теореме.
  - (C1)–(C3) разреженный каденс Ville (iid / условный / anytime-стоп), без union-штрафа; (C4)–(C5) гейт приёма по `ΔCE ≥ τ` над фоном — модель-фон не проходит; (C6) условие уменьшает энтропию; (C7)–(C8) Le Cam для всех алгоритмов и измельчение сетки; (C9) суб-сеточный аккумулятор сохраняет сумму; (C10) глубинное демпфирование; (C11) Ньютон–Шульц расходится только при `s² > 5`. — `hagi_master_v36`
- [Hagi/Optimization/Table3Cert.lean](Hagi/Optimization/Table3Cert.lean) — **10-шаговый Muon (MiniMax-M4 Table 3): формальный сертификат**. Коэффициенты — точные рациональные из Table 3; интервальный сертификат по шагам (`scripts/table3_cert.py`, адаптивный знаменатель `BL`) сгенерирован в `scripts/table3_gen.py`.
  - `steps`, `step1_bound … step10_bound` (каждый — `polar_express_step_bound_up`, 25 посылок norm_num1), `table3_cert : PolarChainCert (1/100000) 1 steps 0.99687 1.002`, `table3_sigma`: `σ ∈ [10⁻⁵, 1] ↦ [0.99687, 1.002]` (истинно `[0.99688, 1.00176]`). **Закрывает HONEST-GAP малых σ** Newton–Schulz (`DERIVED-CONFIG` §Muon). — `table3_sigma`
- [Hagi/Unified/UnifiedCapstone.lean](Hagi/Unified/UnifiedCapstone.lean) — **именованная структура капстоуна с независимыми линиями** (§3.3): вместо конъюнкции несвязанных теорем — явные поля, у каждого свой hypothesis_set и `LaneStatus`; перекрёстные импликации между линиями не декларируются.
  - `LaneStatus` (proven / conditional / measured), `Lane`, `Capstone` (6 линий: batchCE, accounting, kernel_soundness, state_coherence, statistical_gates, pareto_bytes; ce_ledger_rel : Option := none), `allProven`, `lane_of_allProven`, `ce_ledger_rel_default`, `unit_lane_premise`. Слот ce_ledger_rel пуст, пока не доказан мост CE-гейт ↔ телескоп. — `allProven`
- [Hagi/Unified/UnifiedThreshold.lean](Hagi/Unified/UnifiedThreshold.lean) — **единая формула статистических допусков** (§3.4): все гейты (адаптеры, блоки, J₃, stage-2, worst-domain) — `ĝ − r_EB(σ, c·B, n, α) > λ_MDL·ΔB`.
  - `lamMDL (N) := 8·ln 2 / N`, `thr`, `admit`; `unified_gate_sound`: ложный приём ≤ α при истинном среднем ≤ λ·ΔB (через `DecisionRule.certified_decision`, клип `c ≥ 1` усиливает диапазон); `unified_gate_bonf`: `α/n_dom` по доменам. — `unified_gate_sound`
- [Hagi/Theory/BennettBatchPerSample.lean](Hagi/Theory/BennettBatchPerSample.lean) — **сумма per-sample мажорант Bennett/Jacobian по batch** (сертификат HAGI_BENNETT_MIX (HAGI_v2 f561b7d)): `R²_sum/8/B` на образец × `B` = `ΣR_b²/8`, без усреднения `R`.
  - `majorant_sum` (`Σ L_b(η) ≤ −ηΣa_b + η²ΣR_b²/8`), `runtime_eq_per_sample`. — `majorant_sum`
- [Hagi/Architecture/GpmBasisMerge.lean](Hagi/Architecture/GpmBasisMerge.lean) — **объединение базисов GPM с сохранением span старого** (сертификат рантайм-фикса `_merge_keep_old`, HAGI_v2 f561b7d): старые столбцы не отбрасываются.
  - `e` (базисный вектор), `hcat` (горизонтальная конкатенация), `hcat_left`, `hcat_right`, `hcat_mulVec`, `hcat_span_old` (столбец `Uo` — образ базисного вектора `hcat`), `hcat_span_new`. — `hcat_span_old`
- [Hagi/System/GrowthAdapter.lean](Hagi/System/GrowthAdapter.lean) — **адаптер `GrowthState` к каноническому ядру** (§3.1): метрики `objective := potential`, `risk := protectedRisk`, `budget := budget`.
  - `growthMetrics`, `unitObl` (floor — вход, Φ не обязана быть ≥ 0), `grow_cert`: `grow S` — `CertStep` с `drop = gainGrow − riskGrow` при измеренном убывании энергии, положительном выигрыше, неотрицательном бюджете и риске; рост риска кодируется как `riskSpend = −growRisk` (ядро требует равенства, не неравенства). — `grow_cert`
- [Hagi/State/StateRoles.lean](Hagi/State/StateRoles.lean) — **строгие роли носителей состояния** (§3.2): `TrainState` ≃ `StateWithOptimizer Core (OptimizerState n)` (параметро-уровневый фасад), без слияния типов.
  - `Core`, `toKernel`, `ofKernel`, `toKernel_ofKernel`, `ofKernel_toKernel` (эквивалентность), `hold_keeps_optimizer` (HOLD сохраняет `(m, v, schedStep)`), `hold_kernel_opt`. — `ofKernel_toKernel`
- [Hagi/Unified/StepProtocolTheorems.lean](Hagi/Unified/StepProtocolTheorems.lean) — **законы решения шага** (TO-CODE 59 п.2): ровно три исхода; рост без EB-приёма — ROLLBACK, не COMMIT.
  - `decide_no_admit_no_commit`, `decide_admit_commit`, `decide_hold_state`, `decide_rollback_log`, `no_zero_drop_cert` (`drop > 0` обязателен ⇒ «GROW с drop = 0» — не `CertStep`). — `decide_no_admit_no_commit`
- [Hagi/State/CeLedgerRel.lean](Hagi/State/CeLedgerRel.lean) — **отрицательный результат: CE-гейт не связан с бухгалтерским телескопом** (TO-CODE 59 п.3).
  - `ce_obs` (только модель), `ce_obs_buffer_blind`, `fullObjective_buffer_up`, `zeroState`, `bufferNorm_zero`, `energy_zero`, `ce_gate_no_ledger_implication` (пара с равными CE-наблюдениями, `fullObjective` строго растёт), `no_ce_predicate_implies_full_descent` (для любого рефлексивного `G` на наблюдениях). — `ce_gate_no_ledger_implication`
- [Hagi/Optimization/Table3Matrix.lean](Hagi/Optimization/Table3Matrix.lean) — **матричная форма Table 3, части 1–2** (без спектральной теоремы): `‖P·X‖_F² = tr(P²·XXᵀ)` для симметричного `P`; операторные границы `∀v, lo·Σv² ≤ Σ(Pv)² ≤ hi·Σv²` ⇒ `lo·‖X‖_F² ≤ ‖P·X‖_F² ≤ hi·‖X‖_F²`.
  - `frobSq`, `frobSq_eq_trace`, `frobSq_mul`, `frobSq_symm_mul`, `frobSq_eq_sum_cols`, `frobSq_ge_of_op_lower`, `frobSq_le_of_op_upper`. Часть 3 (спектральная: `p(G)` симметричен и `‖p(G)v‖² ∈ [lo,hi]·‖v‖²` из `table3_cert` на спектре `G`) — открытая HONEST-GAP: Mathlib не имеет `eigenvalues (G^k) = λ^k`-леммы и `tr (U D U*) = tr D`. — `frobSq_ge_of_op_lower`
- [Hagi/Optimization/SpectralGainLength.lean](Hagi/Optimization/SpectralGainLength.lean) — **bounded gain ⇒ vanishing length** (Jawanpuria–Garai–Mishra 2026, §2): `‖Φ(G)‖_F ≤ C·‖G‖_F`, если gain `≤ C` — без SVD, через операторную границу. — `length_le_of_bounded_gain`
  - `length_le_of_bounded_gain`, `length_le_runtime` (константа рантайм-набора `5109/5000`). Мост к TO-CODE 63 (Theorem 1: bounded gain ⇒ линейная сходимость).
- [Hagi/Optimization/PolarRT3Cert.lean](Hagi/Optimization/PolarRT3Cert.lean) — **формальный сертификат рантайм-набора POLAR_EXPRESS (3 шага, HAGI_v2 `trunk_ops.py:294`)**: `σ ∈ [1e-5, 1] ↦ [0.0002088, 1.0218]` — подтверждает, что 3 шага не выравнивают малые сингулярные значения (нижняя граница `2.09e-4` вместо `0.99687` у 10-шагового Table 3). — `rt3_sigma`
  - `rt3Steps` (3 тройки), `step1_bound`/`step2_bound` (`_up`), `step3_bound` (`_down_end`: `Q(hi²) < 0`, `3b + 10c·hi² < 0` — правый конец за точкой максимума), `rt3_cert`, `rt3_sigma`, `rt3_small_sigma_gap`, `rt3_gain_bound`, `rt3_length_bound`, `rt3_cp` (`p(u)/u ≥ 2.09e-4` на `[1e-5,1]`), `rt3_gain_zero_eps_lower` — **нижняя граница gain при `ε = 0`**: NS без смещения (`X/‖X‖_F`) — режим «non-vanishing length» Jawanpuria–Garai–Mishra (Lemma 4: несходимость при постоянном шаге на strongly convex quadratic). Рантайм muon_orth (HAGI_v2) делит без ε ⇒ рекомендация TO-CODE 63: `nrm + ε`. Генератор — `scripts/table3_cert.py` (тот же, коэф. POLAR_EXPRESS).
- [Hagi/Optimization/NakatsukasaHighamPolar.lean](Hagi/Optimization/NakatsukasaHighamPolar.lean) — **условие обратной устойчивости Накатсукасы–Хайэма (2012) для PolarExpress**: итерация `X ← f(X)` обратно устойчива, если `f` не уменьшает сингулярные числа относительно наибольшего. Для `p5Mat` с сертификатом `B_lo ≤ p5 ≤ B_hi`: `σ_min'/σ_max' ≥ B_lo/B_hi` — константа, не зависящая от обусловленности. — `nh_condition_table3`
  - `step_sv_sq` (`p5(σ)² = p(σ²)²σ²`), `nh_condition_table3`, `nh_table3_constant` (Table 3: `c = 99687/100000 / (501/500) ≈ 0.9949`), `table3_ratio_value`. Источник: doi 10.1137/110857544 (Nakatsukasa, Higham, SIAM J. Matrix Anal. Appl. 2012).
- [Hagi/Optimization/Table3MatrixCert.lean](Hagi/Optimization/Table3MatrixCert.lean) — **замыкание матричного Table 3** (одношаговый): мостик матрица↔оператор (`Matrix.toEuclideanLin`, `Matrix.isSymmetric_toEuclideanLin_iff`), `polyMat c G K` симметричен, `polyMat_frob_bounds`: `∀ i, lo ≤ p(λ_i)² ≤ hi ⇒ lo·‖X‖_F² ≤ ‖polyMat·X‖_F² ≤ hi·‖X‖_F²`. Без SVD прямоугольных матриц.
  - `polyMat`, `toEuclideanLin_polyMat`, `polyMat_symm`, `polyMat_mulVec`, `polyMat_frob_bounds` (константные границы на спектре), `quad`, `polyVal_quad`, `polyMat_quad_eq`, `p5Mat_frob_bounds`, **`p5Mat_frobSq_exact`** — точная формула матричного Table 3: `‖p5Mat a b c X‖_F² = Σ_i p(λ_i)²·λ_i`, где `λ_i` — спектр `G = XXᵀ`, `p(x) = a + b·x + c·x²`. В `PolyOpSpectral`: `trace_eq_sum_inner`, `trace_polyOp_eq_sum` (след многочлена = сумма значений на спектре), `polyOp_isSymmetric`. `p5Mat_table3_matrix` — **условная матричная граница**: если `σ_i = √λ_i ∈ [1e-5, 1]` и скалярный сертификат даёт `p5(σ) ∈ [B_lo, B_hi]` (`B_lo ≥ 0`), то `B_lo²·Σλ_i ≤ ‖p5Mat X‖_F² ≤ B_hi²·m`. Замыкает матричный Table 3 **без SVD прямоугольных матриц** — только симметричная спектральная теорема. — `p5Mat_table3_matrix`
- [Hagi/Optimization/PolyOpSpectral.lean](Hagi/Optimization/PolyOpSpectral.lean) — **операторный сертификат многочлена от симметричного оператора** (часть 3 матричного Table 3, через `LinearMap.IsSymmetric.eigenvectorBasis`, без SVD прямоугольных матриц).
  - `polyOp` (`Σ c_k • T^k`), `polyVal`, `polyOp_eigenvector` (`P b_i = p(λ_i)•b_i`), `polyOp_decomp`, `inner_polyOp_eigenvector`, `polyOp_norm_sq` (`‖Pv‖² = Σ p(λ_i)²⟪b_i,v⟫²`), `polyOp_norm_bounds` (`∀i lo ≤ p(λ_i)² ≤ hi ⇒ lo‖v‖² ≤ ‖Pv‖² ≤ hi‖v‖²`). Мостик к `Table3Matrix.frobSq_*` (матрица `G = XXᵀ` → `Matrix.toLin'` симметричен) — следующий шаг; `Mathlib.Analysis.InnerProductSpace.Matrix` не собран в oleans. — `polyOp_norm_bounds`
- [Hagi/Unified/StepProtocol.lean](Hagi/Unified/StepProtocol.lean) — **единый протокол шага** `PROPOSE → CERTIFY → Decision (COMMIT, HOLD, ROLLBACK) → LOG` (§3.4): ADMIT — статистический (`DecisionRule.certified_decision`), `Decision` — индуктивный, отделён от него.
  - `Admit` (параметры EB-гейта), `Decision`, `decide` (`admit ∧ CertStep` → COMMIT; иначе `s' = s` → HOLD; иначе ROLLBACK), `apply` (к логу), инварианты: `commit_prefix_kept`, `commit_descent`, `hold_log_unchanged`, `hold_opt_unchanged` (`(θ,m,v,t)` неизменны), `admit_sound` (ложный приём ≤ α). — `admit_sound`
- [Hagi/Cert/CommitLog.lean](Hagi/Cert/CommitLog.lean) — **минимальный журнал коммитов и ROLLBACK-инвариант** (протокол `COMMIT | HOLD | ROLLBACK → LOG`).
  - `Log`, `commit`, `rollback` (`take k`), `commit_prefix` (COMMIT сохраняет префикс), `rollback_prefix` (ROLLBACK — префикс старого лога), `rollback_mem_of_mem` (каждый state после отката был committed), `rollback_length_le`, `commit_rollback_cancel`. HOLD-инвариант `(θ,m,v,t)` — `StateWithOptimizer` + `HoldStep.optimizer_state_fixed` (Core.lean). — `rollback_mem_of_mem`
- [Hagi/Theory/StackClassOptimality.lean](Hagi/Theory/StackClassOptimality.lean) — **первый экземпляр `LowerBoundOn` на классе архитектур** (TO-CODE 57): конфигурации — условные предикторы, допустимые — `a`-только (`SeesOnlyA`), задачи — источники с `I(b;Y|a) > 0`.
  - `D := deficitA`, `Valid := SeesOnlyA`, `VQ` (валидность), `𝒞` (`p > 0 ∧ condGap p > 0`); `stack_lower_bound`: `LowerBoundOn D 0 (Valid ∧ VQ) 𝒞 L 0` для любого `L ≤ I(b;Y|a)(p₀)`; `no_isOptimal_zero`: `IsOptimalOn … 0 0 q` **ложен** для валидного `a`-только `q`; `stack_deficit_pos`: `0 < D q p`. — `no_isOptimal_zero`
- [Hagi/Theory/StackDepthCond.lean](Hagi/Theory/StackDepthCond.lean) — **общая нижняя граница по рецептивному полю** (произвольный конечный контекст `(a,b)`; обобщение `StackDepthLower`).
  - `pAB`, `pA`, `pYab`, `pYa`, `sum_ce_linear`, `condGap_eq_sum_kl` (`condHA − condHAB = Σ_a Σ_b p_ab KL(p_{Y|ab}‖p_{Y|a})` — точное тождество), `kl_row_chain`, `sum_log_linear`, `deficitA_eq_condGap_add_kl` (`deficitA p q = I(b;Y|a) + Σ_a p_a KL(p_{Y|a}‖q_a)`), `deficitA_ge_condGap`, `condGap_nonneg`, `no_optimal_a_only`: при `I(b;Y|a) > 0` никакой `a`-только стек не достигает `L = 0`. Без Jensen. — `no_optimal_a_only`
- [Hagi/Theory/BennettClip.lean](Hagi/Theory/BennettClip.lean) — **клиппинг шага Беннетта к корню**: `η*` (стационарная точка) — не сертификат убывания; шаг обязателен `≤ (1−δ)·η_root`.
  - `clip`, `clip_pos_lt_root`, `step_le_clip_descends` (`g(η) < 0` для всех `η ≤ clip`, через `majorant_neg_between_roots`), `clippedStep = min η_sched clip`, `clippedStep_le_clip`, `clippedStep_pos`, `clippedStep_descends`. Заменяет «застрявшую монотонность Ньютона сверху» доказанным правилом клиппинга; `CertifiedLoop` берёт `η := clippedStep`. — `clippedStep_descends`
- [Hagi/Theory/StackDepthLower.lean](Hagi/Theory/StackDepthLower.lean) — **нижняя граница по рецептивному полю** (первый шаг к `IsOptimalOn` для класса стеков): бинарный контекст, стек с полем нуль не различает контексты.
  - `FieldZero`, `deficit` (`KL(p ‖ p_X ⊗ q)`), `mutInfo`, `fieldZero_iff`; `deficit_eq_info_add_kl`: для `q x y = r y` дефицит `= I(X;Y) + KL(p_Y‖r)`; `field_lower_const`: `deficit ≥ I(X;Y)`; `no_optimal_field_zero`: при `I(X;Y) > 0` никакой стек с нулевым полем не достигает `L = 0` — поле обязано расти до порядка зависимости. Общий конечный `X` требует конечной индукции Jensen (не доказано). — `no_optimal_field_zero`
- [Hagi/Model/MSA2Hierarchical.lean](Hagi/Model/MSA2Hierarchical.lean) — **стоимость индексатора MSA2**: плоский скан всех `N/w` ключей против двухуровневой иерархии (`HNet2`).
  - `flatKeys`, `hierKeys`, `mainKeys`, `idxCost`; `indexer_to_main_flat`: отношение индексатор/Main = `(H_I d_I / H_q d_h) · (N/w)/k` — линейный рост по `N` при фиксированном `k` (бюджет Main); `indexer_ge_main_flat`; `hier_indexer_le_flat` (`r₂ ≥ 2`, `r₂²·s ≤ N/w`), `hier_indexer_lt_flat` (`r₂²·s < N/w`). Отношение к Main падает как `1/r₂`. Замыкает `hier2_beats_dense` на индексатор. — `indexer_to_main_flat`
- [Hagi/Probability/VilleGridDelay.lean](Hagi/Probability/VilleGridDelay.lean) — **выбор сетки Ville по задержке обнаружения**: `ville_grid_conditional` верна для любой сетки `τ`, поэтому сетка выбирается по времени реакции на сдвиг.
  - `delay` (стоп на первом узле сетки строго правее `t₀`), `delay_eq_of_strictMono` (`τ (j+1) − τ j` при `t₀ = τ j`), `delay_pow_four` (`j⁴`: `4j³ + 6j² + 4j + 1 ≈ 4 t₀^{2/3}`), `delay_pow_two` (`j²`: `2j + 1`). Обосновывает квадратичную/геометрическую сетку в мониторинге стадий MOPD при той же константе `1/a`. — `delay_pow_four`
- [Hagi/Theory/MOPDSafeConsolidation.lean](Hagi/Theory/MOPDSafeConsolidation.lean) — **мост RepairShare → SafeQP** (консолидация K RL-экспертов): веса доменов `share` (минимакс остатка) переносятся в допуск SafeQP единообразно.
  - `safeQP_weighted_unified_eps`: `d ∈ safeSet (x_j • ḡ_j) (x_j • ε)` ⇒ `⟪ḡ_j, d⟫ ≥ −ε` для всех `j` с `x_j > 0` (вес домена не меняет гарантии по исходному градиенту); `safeQP_zero_weight_vacuous`: домены с `x_j = 0` не ограничивают шаг; `share_weights_applicable`: `share_is_minimax` даёт `x ≥ 0`, `∑ x = 1` — применимость к `safeQP_exists_unique`. Конфликтные остатки (`x_j = 0` или активные λ_j) → `AutoTransferGate` / `LiveDelta` (вне модуля). — `safeQP_weighted_unified_eps`
- [Hagi/Theory/BennettJacobianMajorizer.lean](Hagi/Theory/BennettJacobianMajorizer.lean) — **минимум Bennett и Jacobian-мажорант**: нелинейный ствол `f`, остаток `ρ` на луче, без ограничения `η ≤ 1` из `AdaptiveMajorizer`.
  - `ce_remainder_perturb`: `CE(f(θ+ηd)) ≤ CE(fθ + ηJd) + 2ρ η²‖d‖²` (остаток как возмущение); `min_add_add_right'`; `ce_bennett_jacobian_le`: `CE(f(θ+ηd)) ≤ CE0 + min(Bennett(η,M,Var_q(Jd)), −ηA + η²R²/8) + 2ρ η²‖d‖²` — минимум двух доказанных мажорант (`ce_eta_le_bennett` + `ceOneHot_local_line_majorize_of_jacobian_remainder`). Переключение веток: Bennett лучше iff `Var/M²·(e^{ηM}−1−ηM) < η²R²/8`. — `ce_bennett_jacobian_le`
- [Hagi/Energy/PowerEnvelope.lean](Hagi/Energy/PowerEnvelope.lean) — **энергетическая огибающая частоты**: `Landauer` → уровень кристалла; энергия на операцию `E(f) = αC f + P_s/f` (динамическая мощность `∝ f²`, статическая за время `1/f`).
  - `opEnergy`, `opEnergy_eq_add_sq_div` (ключевое тождество AM-GM: `E(f) = 2√(αCP_s) + (√(αC)f − √P_s)²/f`), `opEnergy_ge_two_sqrt` (нижняя огибающая), `opEnergy_eq_two_sqrt_at_opt` (оптимум `f* = √P_s/√(αC)`), `opEnergy_eq_two_sqrt_iff` (единственность). Замыкает `Hagi.Energy.landauer_sandwich` на частотный уровень (M4: `P_dyn ∝ f^κ`, здесь κ = 2). — `opEnergy_eq_two_sqrt_iff`
- [Hagi/Optimization/NewtonSchulzCompose.lean](Hagi/Optimization/NewtonSchulzCompose.lean) — **параметрическая композиция шагов Newton–Schulz**: перенос сертификата на любое расписание `K` шагов (в т.ч. 10-шаговое) механическим подбором пошаговых интервалов.
  - `Chain`, `iter`, `compose_cert`: если каждый шаг переводит `[lo k, hi k]` в `[lo k+1, hi k+1]`, то `K` шагов переводят `[lo 0, hi 0]` в `[lo K, hi K]` (ℕ-форма).
  - `p5Chain`, `PolarStepCert`, `PolarChainCert`, `polar_express_compose_cert`, `PolarChainCert.append`, `polar_express_iterate_invariant`, `p5Chain_replicate`, `PolarChainCert.replicate_invariant` (List-форма: конкатенация и k-кратный повтор).
  - Четыре режима монотонности шага: `polar_express_step_bound_up_left`, `polar_express_step_bound_up_right`, `polar_express_step_bound_disc_nonpos`, `polar_express_step_bound_down_up` (вместе с `_up`/`_down_end` из `PolarExpressCert` покрывают любой шаг `a ≥ 0, b ≤ 0, c ≥ 0`).
  - Прямоугольная 3mm: `polar_3mm_rect_eq`, `polar_3mm_rect_gram_left`, `polar_3mm_rect_gram_right`, `p5Mat`, `p5Mat_eq_left_gram`, `p5Mat_eq_right_gram`, `p5Mat_transpose`, `p5MatChain`, `p5MatChain_transpose` (мост к `MuonDescentW1Rect`). Для 10-шагового расписания нужны только коэффициенты и пошаговые интервалы. — `polar_express_compose_cert` — **слот обоснованно пуст**: `Hagi/State/CeLedgerRel.lean` доказывает, что никакой предикат только на CE-наблюдениях не имплицирует спуск `fullObjective` (буферы `(m,v)` невидимы CE-гейту).

- [LabelSmoothing.lean](Hagi/Model/LabelSmoothing.lean) — при ε ≥ 0 на непустом конечном словаре K: |lsTarget(q, ε)_i − q_i| = ε·|q_i − 1/|K||; для нормированной неотрицательной q ограничивает (формулировка обрывается в оригинале). — `ls_pointwise_dist`, `ls_l1_bound`
- [LayerNorm.lean](Hagi/Model/LayerNorm.lean) — LayerNorm инвариантен к масштабу: lnVec(c·x) = lnVec(x) при c > 0. — `ln_scale_invariant`
- [LogitPSV.lean](Hagi/Model/LogitPSV.lean) — для непустого конечного k и строго положительных весов p с суммой 1: 0 ≤ twoGap(p, biasedScore(base, σ) ∘ ε). — `logitPSV_gap_nonneg`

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

- [NormAct.lean](Hagi/Model/NormAct.lean) — PreNorm: шаг ограничен суммой норм; при ‖fs(t)‖ ≤ B: ‖x_L‖ ≤ ‖x₀‖ + L·B. — `preNorm_step_bound`, `preNorm_depth_bound`
- [Perceiver.lean](Hagi/Model/Perceiver.lean) — при n ≥ 1 и 2·m ≤ n: perceiverCost(n, m) / attnCost(n) < 1. — `perceiver_cost_ratio_lt`
- [QuantizedAdvance.lean](Hagi/Model/QuantizedAdvance.lean) — для состояния S типа GrowthState(X): (advanceQ(S, u, q)).params = q(S.params − η • d), где η и d — поля stepDir входа u. — `advanceQ_quantized`

- [RMSNorm.lean](Hagi/Model/RMSNorm.lean) — RMSNorm инвариантен к масштабу: rnVec(c·x) = rnVec(x) при c > 0. — `rn_scale_invariant`
- [RVCore.lean](Hagi/Model/RVCore.lean) — 32-битное сложение слов: (a.toNat + b.toNat) mod 2³²; разность оборачивается по тому же модулю; побитовое И. — `wordAdd_spec`, `wordSub_spec`, `wordAnd_spec`
- [ReferenceMachine.lean](Hagi/Model/ReferenceMachine.lean) — для a, w: Fin n → ℝ: energy(a, jointStep(a, w, η)) = (1−η)²·energy(a, w); при 0 < η < 2 и a ≠ w спад строгий. — `jointStep_energy`, `jointStep_energy_decrease`
- [Residual.lean](Hagi/Model/Residual.lean) — для нормированного X, ‖f(t, x)‖ ≤ ε и ε ≥ 0: ‖resStream(f, x₀, T) − x₀‖ ≤ T·ε. — `res_bounded_drift`
- при |a_i − b_i| ≤ d для всех i получается ‖softmax(a) − softmax(b)‖₁ ≤ 2·(e^{2d} − 1) (для d ≤ ½: ≤ 3.44·d); опора: Σ e^{b_j} ≤ e^d·Σ e^{a_j} и Σ|p − q| = 2·Σ_{q ≤ p}(p − q). — `softDef_l1_lipschitz`
- ‖softmax(a) − softmax(b)‖₂ ≤ 2·(e^{2‖a − b‖₂} − 1) — без посылок (следствие ℓ₁-оценки и Σx² ≤ (Σ|x|)²); константа 1 не доказана. — `softDef_l2_lipschitz`
- [Routing.lean](Hagi/Model/Routing.lean) — точное обновление шансов softmax при произвольном сдвиге скоров: a⁺_j/a⁺_k = (a_j/a_k)·e^(Δs_j − Δs_k) — без приближений первого порядка. — `softDef_odds`

- [Sidon.lean](Hagi/Model/Sidon.lean) — для Sidon-множества S, t(i) ∈ S, строго монотонного t, i < j, k < l: равенство t(j) − t(i) = t(l) − t(k) влечёт i = k и j = l. — `sidon_pair_diff_injective`
- [SoftmaxStep.lean](Hagi/Model/SoftmaxStep.lean) — для одномерной CE с логитом w производная равна −1/(1 + e^w), градиент глобально 1/4-липшицев. — `logitCE_deriv`, `grad_lipschitz`

- [UniversalScaling.lean](Hagi/Model/UniversalScaling.lean) — universal scaling law (3.1): срез L(x) = (1−Φ(x))·L_off + Φ(x)·(L* + α·C^β) переписывается как [(1−Φ)L_off + Φ·L*] + (α·Φ(x))·C^β — показатель β один для всех срезов x; при Φ(1) = 1 срез x = 1 — концевой закон L* + α·C^β. — `universal_slice_same_exponent`, `universal_end_point`
  (active + stale)/active = 1 + stale/active при active > 0 — TPP_body/TPP_active фиксируется отношением stale/active. — `tpp_body_ratio_invariant`
  при A ≥ 0, R ≥ 0, Q > 0 и num(1) > 0: Φ(x) = num(x)/num(1), num(x) = A + 1/(x − x²/2 + Q) + R(1−x), не возрастает на [0,1] и Φ(x) ≥ 1 = Φ(1) — область значений [1, ∞) выведена. — `phiLinear_antitone`, `phiLinear_ge_one`, `phiLinear_one`

- [SourceMixture.lean](Hagi/Model/SourceMixture.lean) — если Σλ = 1 и каждый источник нормирован, смесь нормирована; неотрицательность смеси дополнительно требует λ ≥ 0 и p(s, x) ≥ 0. — `mixture_sum_one`, `mixture_nonneg`
- [SpecDecoding.lean](Hagi/Model/SpecDecoding.lean) — anchorSeq(α, x, n) = ema(1−α, x, n); при 0 ≤ α ≤ 1 и всех x(t) ∈ [lo, hi] вся якорная траектория лежит в [lo, hi]. — `anchor_eq_ema`, `anchor_stable`

- среднее собственных отрицательных направлений равно −meanResidualTranspose(X, θ, y); среднее действие равно −batchAlignment(X, θ, y); при batchRangeSquare(X, θ, y) > 0 безопасный шаг строго снижает арифметическое среднее CE на заданном конечном батче. — `batchMeanDirection_eq_neg_meanResidualTranspose`, `batchMeanAction_common`, `batchLoss_safeStep_lt`

- для блочного представления Blocks(m) = Fin 3 → Fin m → ℝ: (globalRms(x))² = (Σ_{b ∈ Fin 3} (blockRms(x(b)))²) / 3. — `global_eq_mean_blocks`

- если blockRms(x(b₁)) = blockRms(x(b₂)) для всех блоков b₁, b₂ ∈ Fin 3, то globalNorm(x) = blockNorm(x). — `equal_blocks_global`

- исходный one-hot CE восстанавливается умножением нормированной потери на положительный ceBound(X); бюджет преобразуется точно при B ≠ 0 и eps ≠ 0. — `ceBound_mul_joint_normalizedCE`, `sample_budget_normalized_eq_raw`

- полный кандидат fast с нулевым связанным штрафом возвращается без изменений; при ненулевом штрафе используется точный связанный выбор scales. — `shortcutScales_eq_fast_of_coupledPenalty_eq_zero`, `selectedCoupledScales`

- в обеих ветвях значение связанного штрафа равно значению на полном связанном минимизаторе; это равенство оценок, а не равенство выбранных кодов или исходного CE. — `shortcutScales_score_eq_selectedCoupled`

- для конечного непустого V и любого η ≥ 0: CE(next(η)) ≤ CE(θ) − η·ceAlignment(X, θ, t) + (η·ceStepRange(X, θ, t))²/8; направление — отрицательный транспонированный softmax-остаток. — `ceOneHot_next_le`

- для эквивалентности (Fin G × Fin 5) ≃ Fin(5·G) и непустого V: CE(jointParameters(e, w, scales)) ≤ CE(w) + Σ_g blockPenalty(e, X, w, g, scales(g)). — `ceOneHot_joint_le_blockPenalties`

- каждый избранный код минимизирует блочный штраф blockPenalty среди полного конечного семейства из 255 кодов; при G ≥ 2 независимый локальный поиск использует строго меньше математических вычислений оценки, чем полное число совместных кандидатов. — `selectedGroupScales_spec`

- для непустого конечного V, f с производной J в точке θ, A = −(производная CE(f) в θ вдоль d), размаха (J·d)_u − (J·d)_v ≤ R и остатка ‖f(w) − f(θ) − J(w−θ)‖ ≤ ρ·‖w−θ‖² на замкнутом шаре радиуса r вокруг θ: при η ≥ 0 и η·‖d‖ ≤ r, CE(f(θ+η·d)) ≤ CE(f(θ)) − η·A + η²·(R²/8 + 2·ρ·‖d‖²). — `ceOneHot_local_line_majorize_of_jacobian_remainder`
- пакетная версия: для батча B примеров с общим остатком sup-нормы ρ (max по (b,v)) и общим размахом R: Σ_b CE_b(θ+ηu) ≤ Σ_b CE_b(θ) − ηA + η²·(B·R²/8 + 2B·ρ‖u‖²), A = −Σ_b dCE_b[u]; это a-priori форма certified_step (optimal_lm.py). — `batch_line_majorize_remainder_endpoint`
- то же с остатком только в конечной точке луча: при ‖f(θ+ηd) − fθ − η·Jd‖ ≤ ρ·(η‖d‖)² (без шаровой посылки) CE(f(θ+ηd)) ≤ CE(fθ) − ηA + η²(R²/8 + 2ρ‖d‖²); достаточно двух forward и JVP для нелинейного ствола. — `ceOneHot_line_majorize_of_remainder_at_endpoint`

- связанный выбор scales минимизирует связанный штраф по всему пространству функций Fin G → DyadicScaleCode; этот минимум сравнивается с суммой раздельных блочных штрафов; исходный CE не упорядочивается. — `selectedCoupledScales_spec`, `selectedCoupledScales_le_selectedGroupScales_total`

- на истории пар «банк кодов — метка» с непустым конечным типом меток, при r > 0 и V ≥ 0: вероятность того, что условная граница дисперсии V влечёт одновременное |historyAdditive| < r для всех m моделей, не менее 1 − 2·m·e^(−r²/(4·(V + ceBound(X)·r))). — `raw_bank_freedman_confidence`

- запись и чтение RAM — протокольный API поверх GDNRAM-носителя: чтение по тому же адресу после записи возвращает значение в точности (упаковка идеального one-hot roundtrip); чтение по другому адресу не затронуто записью (one-hot независимость слотов, режим lag-1). — `ramStore`, `ramLoad`, `ram_store_load_roundtrip`, `ram_store_isolation`

- для непустого конечного V производная CE вдоль направления gatedDirection(X, θ, t) в нуле равна −gatedAlignment(X, θ, t). — `hasDerivAt_gatedLineObjective`

- при gatedAlignment(X, θ, t) > 0 существует η > 0 со строгим локальным снижением фактического CE управляемой модели; явный размер шага не вычисляется. — `exists_gated_ceOneHot_descent`

- NT-Xent: для nt2(m) = ln(1 + e^(−m)): неотрицательность, строгое убывание по марже, значение log 2 при m = 0 и верхняя граница log 2 при m ≥ 0. — `nt2_nonneg`, `nt2_anti`, `nt2_zero_margin`, `nt2_le_log2`

- если параметры состояния S (типа GrowthState евклидова пространства размерности n) равны w, то параметры шага advance равны jointStepE(a, w, η); η > 0 входит в построение входных данных. — `machine_param_bridge`

- нелинейная лемма о спуске: при посылках мажоризатора Якобиана (остаток ‖f(w) − f(θ) − J(w−θ)‖ ≤ ρ·‖w−θ‖² на шаре радиуса r, размах (J·d) ≤ R, η·‖d‖ ≤ r): CE(f(θ+η·d)) ≤ CE(f(θ)) − η·A + (curvature(R, ρ, ‖d‖²)/2)·η², где составная кривизна curvature(R, ρ, dn) = R²/4 + 4·ρ·dn (без отброшенных перекрёстных членов). — `ceOneHot_nonlinear_descent_le`

- GRPO: при n > 0 сумма преимуществ нулевая, а среднее оптимально как baseline; при σ > 0 и явном Σ(r − mean)² = σ²·n: ΣA_i² = n для стандартизованных преимуществ. — `groupAdv_sum_zero`, `groupAdv_sq_min`, `groupAdv_std_unit`

- RLHF: для строго положительных нормированных q, p и β ≥ 0 вычитание β·klDef(q, p) не увеличивает ожидаемую награду. — `rlhf_penalty_floor`

- z = reconstruct(R, k) + (z − reconstruct(R, k)); при D(0) ≥ 0, ρ_k ≥ 0 и D(k+1) ≤ ρ_k·D(k) для k < K: D(K) ≤ (∏_{k<K} ρ_k)·D(0). — `residual_sum_split`, `refine_geometric`

- при 0 ≤ ρ_k ≤ ρ < 1, eps_k ≤ ε, ε ≥ 0, D(k+1) ≤ ρ_k·D(k) + eps_k и D(k) ≥ 0: D(K) ≤ ρ^K·D(0) + ε·(1 − ρ^K)/(1 − ρ). — `error_budget_uniform`

- parametric softmax-head core: оси CE-семейства (gated, tanh, packed, grouped/joint scale, padding, held-out confidence, batch descent) становятся конфигурацией — отображение логитов (ident/tanh; единственная точка рекурсии — применение отображения), редукция с весами, конфигурация головы; функционал headCE определён рекурсией по конфигурации, headLoss — агрегация по редукции. SSOT остаётся Hagi.ceOneHot: существующие утверждения — инстансы при тождественном отображении (headCE_ident — определительное равенство); ни одно утверждение существующих модулей не меняется. Ось scale/quantizer сознательно НЕ конструктор (меняет константы штрафов, не функционал). — `LogitMap`, `LogitMap.apply`, `Reduction`, `HeadConfig`, `headCE`, `headLoss`, `Hagi.ceOneHot`, `LogitMap.ident`, `headCE_ident`

- для состояния S типа GrowthState(X) и свежего входа этапа при законах роста/слияния/совместного шага/сжатия: compressEnergy ≤ S.energy − (growGain + gap + (η·⟪grad, d⟫ − L·η²·‖d‖²/2) − κ·s·quantErr); посылки: gap ≥ 0, L > 0, η ≤ 1/L, ‖d‖² ≤ ⟪grad, d⟫ и соответствующие неравенства энергии. — `advance_energy_drop`

- для модели x ↦ (tanh(x), 0) на Fin 2: CE((tanh(2/33), 0)) ≤ CE((0, 0)) − 1/66; локальная оценка остатка имеет радиус 1 и коэффициент 2. — `ceOneHot_tanh_step_le`

- спуск делается строгим; равенство фактического спада величине 1/66 не утверждается. — `ceOneHot_tanh_step_lt`

- residual-шаг (1+μ)-липшицев при μ-липшицевой ветви f. — `resStep_lipschitz`
- сертифицированный спуск головы δ (посылка hdrop) переносится через один residual-блок с утечкой Lc·μ·‖dx‖; μ = 0 — нулевая утечка. — `residual_transfer_le`, `residual_transfer_descent`, `residual_transfer_descent_strict`
- стек residual-блоков: gain = ∏(1+μᵢ), причём gain ≥ 1; оценка утечки ‖G(x+dx) − G x − dx‖ ≤ (∏(1+μᵢ) − 1)·‖dx‖; перенос спуска через весь стек (нестрогий и строгий). — `resStack`, `stackGain`, `stackGain_ge_one`, `resStack_bounds`, `resStack_lipschitz`, `resStack_leak_le`, `resStack_transfer_descent`, `resStack_transfer_descent_strict`
- Не доказано: attention-якобианы, RoPE-точность, GDN RAM-звено, RMSNorm-константы (следующие четыре файла закрывают их посылками).

- softmax-взвешенная композиция Σ_i p_i·v_i(x); веса p — посылка (фиксированное распределение). — `attnBranch`
- отклонение ветви при возмущении ограничено максимальным откликом value-отображений (инстанция Hagi.Core.attention_error_damped); при равномерном демпфировании μatt ветвь μatt-липшицева; композиция pre-norm (посылка μn) с ветвью (μn·μatt)-липшицева. — `attn_branch_damped`, `attn_branch_lipschitz`, `attn_norm_branch_lipschitz`, `Hagi.Core.attention_error_damped`
- один attention-блок (pre-norm + ветвь + residual) — утечка Lc·(μn·μatt)·‖dx‖. — `attention_block_transfer`
- стек attention-блоков: gain = ∏(1 + μnᵢ·μattᵢ); липшицевость списка блоков и перенос спуска через стек (нестрогий и строгий). — `AttnBlock`, `attnBlockList`, `attnStack`, `attnGain`, `attnBlockList_lipschitz`, `attention_stack_transfer_descent`, `attention_stack_transfer_descent_strict`
- Не доказано: softmax-карта весов (p от x через QKᵀ) — посылка; Lipschitz RMSNorm — посылка μn; полный forward/backward FastArch3.

- вращение RoPE сохраняет парное скалярное произведение: ⟨R x, R y⟩ = ⟨x, y⟩ (θ, m — параметры вращения); норма — случай y = x. — `rope_pair_inner`, `rot_norm`
- транспорт между (Fin d → ℝ × ℝ) и EuclideanSpace ℝ (Fin d ⊕ Fin d): ‖toEuc(x)‖² = pairInner(x, x). — `toEuc`, `fromEuc`, `toEuc_norm_sq`
- композиция toEuc ∘ rotVec ∘ fromEuc — изометрия: ‖R a − R b‖ = ‖a − b‖. — `rope_isometry`
- пре/пост-композиция с изометрией сохраняет константу Липшица; RoPE-обёрнутый pre-norm attention-блок — та же утечка при μn·μatt. — `rope_block_transfer`, `rope_block_post_transfer`, `attention_block_rope_transfer`
- стек RoPE-attention-блоков: gain равен gain стека без RoPE; липшицевость списка блоков; перенос спуска через стек. — `attnRopeBlockList`, `attnRopeStack`, `attnRopeGain`, `attnGain`, `attnRopeGain_eq`, `attnRopeBlockList_lipschitz`, `attention_rope_stack_transfer_descent`
- Не доказано: матричная ортогональность RᵀR = I и операторная норма; полный FastArch3.

- носитель RMSNorm: rnVec(x)_i = x_i / √(ms(x)) (без ε-пола, без аффинного веса); версии на EuclideanSpace ℝ (Fin n); ‖x‖ = √n·√(msE(x)). — `rnVec`, `ms`, `msE`, `rnEuc`, `rnEpsEuc`, `norm_eq_sqrt`
- при n ≥ 2 чистый носитель НЕ липшицев глобально; на области {z | r ≤ ‖z‖} липшицев с константой 2√n/r. — `rnEuc_not_lipschitz_with`, `rn_lipschitz_region`
- ε-носитель rnEpsEuc(ε, x)_i = x_i / √(msE(x) + ε) глобально (2/√ε)-липшицев, через msE_abs_sub_le. — `rnEpsEuc_lipschitz`, `msE_abs_sub_le`
- поточечная версия переноса; attention-блок с константой Lc·((2√n/r)·μatt) (посылки области на обоих концах шага); стек с μn(ε) = 2/√ε. — `residual_transfer_le_pointwise`, `attention_block_transfer_rmsnorm`, `attention_stack_transfer_rmsnorm_eps`
- Не доказано: аффинный вес g в носителе; softmax — посылка; полный FastArch3 certificate.

- GDN-блок здесь — mixing-ветвь gdnMix(M, x) = M·x (в ℓ²) с GDN-гейтом в посылке (μg-липшицев пред-гейт). — `gdnMix`
- если M дважды стохастична, то gdnMix(M) 1-липшицев (через оценки для дважды стохастичных матриц и смешивания); липшицева gdn-ветвь; перенос через gdn-блок: утечка Lc·μg·‖dx‖. — `gdnMix_lipschitz`, `IsDoublyStochastic`, `doublyStochastic_sq_le`, `gdnMix_norm_sub_le`, `gdn_branch_lipschitz`, `gdn_block_transfer`
- стек GDN-блоков: gain = ∏(1+μgᵢ); перенос спуска через стек. — `GdnBlock`, `gdnBlockList`, `gdnStack`, `gdnGain`, `gdn_stack_transfer_descent`
- гибрид: стек из attention- и GDN-блоков (конструкторы att | gdn) с gain, липшицевостью списка блоков и переносом спуска — спускается с произведением gain. — `HybBlock`, `hybBlockList`, `hybStack`, `hybGain`, `hybBlockList_lipschitz`, `hybrid_stack_transfer_descent`
- Не доказано: GDNBridge RAM-чтение/запись и GDN2 memory update как state-сжатия; нелинейный гейт; Sinkhorn (IsDoublyStochastic — посылка).

- FastArch3: блоки двух видов (attention-блок с RoPE-обёрткой — посылка изометрии; gdn-блок), спецификация, список блоков, стек, gain = ∏(1+μᵢ), липшицевость списка блоков, objective. — `FA3Block`, `FastArch3Spec`, `fa3BlockList`, `fa3Stack`, `fa3Gain`, `fa3BlockList_lipschitz`, `fa3Objective`
- параметрический SoftmaxHead поверх гибридного стека — сертифицированный спуск головы δ (посылка, инстанцируется ceOneHot_next_le_param) + Lc-липшицева потеря головы ⇒ утечка Lc·(∏(1+μᵢ) − 1)·‖dx‖; при δ > утечки — строгое убывание end-to-end objective. — `fastarch3_transfer_descent`, `fastarch3_transfer_descent_strict`, `ceOneHot_next_le_param`

Код: hagi/selfmodel.py:35-60 — Frank-Wolfe по симплексу над нормированными градиентами, `gamma = 2/(2+t)`.

- смесь кода d = alpha @ G на симплексе ∈ convex hull ([BatchCEDescentMgdaCode.lean:44](Hagi/Model/BatchCEDescentMgdaCode.lean), [BatchCEDescentMgdaCode.lean:49](Hagi/Model/BatchCEDescentMgdaCode.lean), [BatchCEDescentMgdaCode.lean:91](Hagi/Model/BatchCEDescentMgdaCode.lean)). — `mgdaCodeDirection`, `SimplexWeights`, `mgdaCodeDirection_mem_convexHull`
- ε-стационарная смесь ⇒ ‖d‖² − 2ε ≤ ‖c‖² для всех c из hull ([BatchCEDescentMgdaCode.lean:54](Hagi/Model/BatchCEDescentMgdaCode.lean), [BatchCEDescentMgdaCode.lean:60](Hagi/Model/BatchCEDescentMgdaCode.lean), [BatchCEDescentMgdaCode.lean:102](Hagi/Model/BatchCEDescentMgdaCode.lean)). — `MgdaStationary`, `inner_le_of_mem_convexHull_range`, `mgda_norm_sq_le_of_stationary`
- ε = 0 ⇒ смесь = min-norm точке hull; инстанс канона batchGradientMinimizer ([BatchCEDescent.lean:362](Hagi/Model/BatchCEDescent.lean); потребитель evaluatedBatchMinimumNormPath_floor_kept_and_objective_lt [FixedBatch.lean:147](Hagi/Contracts/BatchCETrajectory/FixedBatch.lean)) ([BatchCEDescentMgdaCode.lean:126](Hagi/Model/BatchCEDescentMgdaCode.lean), [BatchCEDescentMgdaCode.lean:146](Hagi/Model/BatchCEDescentMgdaCode.lean)). — `mgda_eq_of_stationary`, `batchGradientMinimizer_eq_mgdaCodeDirection_of_stationary`

- точно на остановке, приближённо (2ε) по допуску. Свидетель: α = (1/2, 1/2) = segmentMinNorm(e₀, e₁) ([ProjectionDescent.lean:75](Hagi/Step/ProjectionDescent.lean)); негативы [2,−1], [1,0]. Не доказано: код решает на g/‖g‖, канон — на raw (моста нет); скорость O(1/k). — `segmentMinNorm`
- при a, b, T, s > 0, n ≥ 1, |n − s| ≤ 1 и a·T·s³ = 2·b·T²: цена целочисленного ratio переплачивает не больше b·T²·(2n + s)/(n²·s³). — `hnet_ratio_round_gap`

## Hagi/Model/EnergyReasoning/

- псевдоправдоподобие как локальная условная CE на каноническом Prelude-стержне. Логиты conditionalLogit(B, K, y, i, a) = −pairwiseEnergy(B, K, update(y, i, a)), условные распределения conditionalDist = softDef от них, цель pseudolikelihoodObjective = Σ_i ceOneHot(y(i), z_i)/|ι|. 

## Hagi/Model/Logic/

- точная нейро-символьная голова: атомы Венна как ReLU-нейроны на входах {−1, +1} — ровно один активен; голова линейна по атомам с {0,1}-маской. — `vAtoms_sum_one`, `vAtoms_mem`, `vennHead_mem`

- 64-случайный мост: на знаковых входах голова вычисляет значение истинности маски булевой алгебры Венна (16 масок × 4 входа). — `vennHead_exact`

## Hagi/Numerics/

- для нормированного p Σ(softDef(z) − p) = 0; остаток при дистилляции себя обнуляется при zS = zT. — `ce_grad_sum_zero`, `distill_grad_self_zero`

- если универсальное множество минус t непусто, Σ_{j≠t} e^(z(j) − z(t)) = e^(−logitMargin(z, t)), а CE переписывается как ln(1 + e^(−logitMargin(z, t))). — `margin_rest_sum`, `ce_loss_margin`

## Hagi/Planning/

- (удаление zero-consumer дубликатов): forward-thinking форма A − L· regret ≤ log(K)/η + η·T/2. — `router_regret_bound`

- при пошаговой ошибке прогноза не более ε на k < K и L-липшицевости каждой V(k) при k ≤ K разность Σ V(k)(ô(k)) − Σ V(k)(o(k)) не превышает K·L·ε. Доказана односторонняя, а не абсолютная, оценка. — `imagination_compounding`

- из |V̂(π₁) − V(π₁)| ≤ ε и θ ≤ V̂(π₁) следует θ − ε ≤ V(π₁). Разветвление использует одностороннюю ошибку V̂ − V ≤ ε и посылку θ < V̂(π) для исполняемых планов, затем отделяет заведомо плохой π₁ от исполняемого πb. — `adaptive_first_sufficient`, `branching_avoids_detectable_failure`, `branching_dominates_linear`

## Hagi/Pretraining/

- [Dust.lean](Hagi/Pretraining/Dust.lean) — среднее signR(u(i))·signR(u(j)) по булеву кубу вычисляется как 1 при i = j и 0 иначе; при σ ≠ 0 среднее симметричной разности точно — `hcDelta`, `esUnbiased`
  - **чётно-нечётное разложение**: `f(x+δ) = f_even(δ) + f_odd(δ)`, `f_odd = xᵀ(A+Aᵀ)δ + bδ` (= `quadfGrad·δ`), чётная часть инвариантна при `δ ↦ −δ`; антиподальная разность `f(x+δ) − f(x−δ) = 2·f_odd(δ)` — чётная ветвь разделяется между `+δ` и `−δ`, один «разделённый» проход вместо двух. — `quadfEven`, `quadfOdd`, `quadf_even_odd`, `quadfEven_neg`, `quadfOdd_neg`, `quadf_antipodal_diff`
- [ProbeError.lean](Hagi/Pretraining/ProbeError.lean) — при σ > 0 и модельной гладкости с константой L абсолютная ошибка прямой разности не превышает (L/2)·σ·‖v‖²; для аффинной функции прямая проба точна. — `fd_probe_error`, `linear_probe_exact`
- [RobustnessLaw.lean](Hagi/Pretraining/RobustnessLaw.lean) — интерполяция точек с L-липшицевой функцией влечёт |y(i + 1) − y(i)| ≤ L·|x(i + 1) − x(i)|; слишком крутая функция не допускает такого интерполятора — `robust_interpolation_lipschitz_floor`, `no_lipschitz_interpolator_of_steep`
- [Speedrun.lean](Hagi/Pretraining/Speedrun.lean) — изменение суммы экспонент при сдвиге одного логита вычисляется точно; при положительной исходной сумме изменение CE выражается как целевой член — `cePartition_move`, `ceLogit_move_change`
- [SyntheticPretrain.lean](Hagi/Pretraining/SyntheticPretrain.lean) — при достижимости порога и монотонности C индекс TimeToCapability является первым с τ ≤ C, до него C < τ, а после него порог сохраняется. — `time_to_capability_correct`

## Hagi/Runtime/

- [BF16Delta.lean](Hagi/Runtime/BF16Delta.lean) — код и декодирование задают все конечные BF16-коды с точным значением в ℚ, включая signed zeros и subnormals; для каждого рационального аргумента строится ближайший код без — `Code`, `decode`, `exists_IsNearest`
- [ControllerGates.lean](Hagi/Runtime/ControllerGates.lean) — при τ > 0 логитный диапазон масштабируется линейно; при τ ≥ 1 квадратичная величина range²/8 сокращается, а нормализация — `logitRange_scale`, `variance_gate_contract`, `variance_gate_normalize`
- [TernaryExact.lean](Hagi/Runtime/TernaryExact.lean) — при s > 0 ошибка внутри диапазона ограничена s/2, а вне его |x − qTern(s, x)| = |x| − s точно; полная ошибка разлагается. — `qTern_error_in`, `qTern_error_out`, `ternary_split_bound`

## Hagi/Sparsity/

- для ортонормированного семейства v, tol ≥ 0 и строгого условия Σ_{i∉s} c(i)² < tol² норма разности полной и сохранённой сумм строго меньше tol. — `sparse_step0`

- Оценка не зависит от числа отброшенных индексов: вся их совместная энергия уже учтена в посылке htail.

## Hagi/Spectral/

- если строки R линейно независимы и ортогональны строкам M, то ранг stackRows(M, R) равен rank(M) + |k|. — `rank_orthogonal_growth`

- если каждая новая строка u(j) ортогональна каждой g(i), то любой d из линейной оболочки u также ортогонален всем g(i). — `span_growth_zero_interference`

## Hagi/StatMech/Hopfield/

- [CharPatterns.lean](Hagi/StatMech/Hopfield/CharPatterns.lean) — charEnergy(v) = ⟨v, v⟩/2 через полный набор характеров. — `charEnergy_eq`
- [Concentration.lean](Hagi/StatMech/Hopfield/Concentration.lean) — норма спинов равна √N, а при N ≠ 0 энергия любой конфигурации ограничена frobSq(J)/2. — `eunorm_spins`, `energy_le_frob`
- [LowerBound.lean](Hagi/StatMech/Hopfield/LowerBound.lean) — при N > 0 существует спиновая конфигурация с максимальной энергией; для любого σ₀ e^(β·energy(σ₀)) ≤ Z. — `exists_max_energy`, `partition_ge_witness`
- [Model.lean](Hagi/StatMech/Hopfield/Model.lean) — в конечном объёме определены спины (векторы битов длины N), энергия energy(N, K, J, σ), статистическая сумма и плотность свободной энергии; термодинамический предел не вводится.
- [SubMemory.lean](Hagi/StatMech/Hopfield/SubMemory.lean) — энергия подмножества выражается как (∑_{w∈S} ⟨charProjR(w, v), charProjR(w, v)⟩)/2. — `subsetEnergy_eq`

## Hagi/State/
- [LyapunovBuffer.lean](Hagi/State/LyapunovBuffer.lean) — **критический дефект §5.A.1**: fullObjective = energy + Σ|m| + Σ|v| не убывает по валидным шагам (bufferNorm_breaks_descent: Δf = −7/16, Δ|m| = +1/2 ⇒ Δfull = +1/16; fullObjective_not_descent_target — ни при какой f). Исправление: потенциал STORM Φ(w,m) = f(w) + c(m − f'(w))²: phi_at_grad, momentum_closes_gap (шаг момента сжимает разрыв в (1−β) раз), phi_mono (монотонность). TO-CODE 72.

objective = energy, risk = riskOf, budget = budgetOf, TaskId = Unit)

- [Transition.lean](Hagi/State/Transition.lean) — шаг обучения оставляет качество и его покомпонентное значение неизменными; даёт точный квадратичный закон — `trainStep_quality_unchanged`, `trainStep_evaluate_unchanged`, `trainStep_energy_identity`

- для истории пар (v, x) плотная свёртка W₀ + Σ outerProd(v, x) точно равна эффективным весам представления fromHistory(W₀, hist). — `descentFold_eq_effective`

- число сохраняемых элементов блоков истории равно длине истории · (|m| + |n|). — `history_storage_cost`

## Hagi/Step/

- [ArmijoAcceptance.lean](Hagi/Step/ArmijoAcceptance.lean) — из направленности ⟨g, d⟩ ≤ −c₁‖d‖², c₁ > 0, α > 0 и квадратичной гладкости следует J(α·d) ≤ J(0) − (c₁ − L·α/2)·α·‖d‖². — `armijo_sufficient_decrease`
- [BatchBudget.lean](Hagi/Step/BatchBudget.lean) — при m > 0, σ ≥ 0, 0 < δ ≤ |K| вычисляется noiseEps² = σ²·‖d‖²·(2·ln(|K|/δ)/m). — `noiseEps_sq`
- [CPUFreeze.lean](Hagi/Step/CPUFreeze.lean) — по определению безопасного шага CPU-компонента обновления — нулевая. — `cpu_frozen`
- [CausalFilter.lean](Hagi/Step/CausalFilter.lean) — при равенстве числа q-головок и kv-головок (kvOf — биекция) оценки внимания GQA и MHA совпадают; сюръективная группировка даёт |KV| ≤ |Q|. — `gqa_shared_score`, `gqa_cache_card`
- [Compound.lean](Hagi/Step/Compound.lean) — при α > 0, D, J ≥ 0, D < G₀, ε > 0, измеренных оценках c(t) ≤ α·G(t) + J, G(t) ≤ D + (G₀−D)·a^t и a ≤ ε/(α·(G₀−D)) ограничивается именно c(1) через
- [Dominate.lean](Hagi/Step/Dominate.lean) — скалярное произведение ⟨g_i, d⟩ раскладывается на компоненту вдоль g_s и остаток. При положительных нормах, ‖d‖·‖g_s‖/2 ≤ ⟨d, g_s⟩ и ⟨g_i, g_s⟩ ≤ −‖g_i‖·‖g_s‖/4 доказывается регрессия
- [FrobeniusLMO.lean](Hagi/Step/FrobeniusLMO.lean) — при G ≠ 0, η > 0, λ > 0, квадратичной верхней оценке и η < 2⟨G, G⟩/(λ‖G‖²) получается L' < L. — `sgd_stable_step`
- [GPM.lean](Hagi/Step/GPM.lean) — при условии ортогональности ΔW к старым входам xs для любого W и каждого старого входа (W+ΔW)·xs_k = W·xs_k. — `gpm_zero_forgetting`
- [GradCentralization.lean](Hagi/Step/GradCentralization.lean) — сумма центрированного градиента равна нулю; Σ g² = Σ (gc g)² + |V|·(popMean g)². — `gc_zero_sum`, `gc_pythagoras`
- [GradClip.lean](Hagi/Step/GradClip.lean) — при R ≥ 0 норма обрезанного градиента не превосходит R; при ‖g‖ ≤ R обрезка оставляет g на месте; при R ≥ 0 обрезка идемпотентна. — `clip_norm_le`, `clip_eq_of_le`, `clip_idem`
- [HybridState.lean](Hagi/Step/HybridState.lean) — если слот равен устаревшему g₀, существует bias, для которого слот = g_t + bias и ‖bias‖ = ‖g₀ − g_t‖; доказана только эта одношаговая алгебра. — `stale_momentum_bias`
- [Joint.lean](Hagi/Step/Joint.lean) — при L > 0, g ≠ 0, ⟨g_c, g⟩ < 0, двусторонней квадратичной посылке −L‖v‖² ≤ vᵀH_c v ≤ L‖v‖² и 0 < lr < 2|⟨g_c, g⟩|/(L‖g‖²) приращение quadIncr
- [JointPreserve.lean](Hagi/Step/JointPreserve.lean) — верхняя траекторная оценка разнообразия через стартовое разнообразие и геометрическую сумму инъекций; сама по себе она не даёт положительного нижнего порога. — `diversity_noncollapse`
- [LazyAdam.lean](Hagi/Step/LazyAdam.lean) — d-кратная итерация x ↦ β₂·x равна β₂^d·v₀; аналогичная формула для траектории момента. — `lazyDecay_exact`, `dense_m_decay`
- [LiveDeltaSafe.lean](Hagi/Step/LiveDeltaSafe.lean) — при L_i > 0, ε_i ≥ 0, η ≥ 0, d ≠ 0, квадратичной посылке и η ≤ максимального безопасного η для (g, ε, L, d) доказано ΔL_i ≤ ε_i для всех защищаемых целей. — `safe_update_window`
- [MDLThreeCurrency.lean](Hagi/Step/MDLThreeCurrency.lean) — изменение MDL-цели равно изменению ошибки предсказания плюс λ·(изменение длины описания). — `mdlObjective_delta`
- [Muon.lean](Hagi/Step/Muon.lean) — если ‖Pz‖ ≤ ‖z‖ для всех z, то направление Muon(P, g) не увеличивает норму и квадрат нормы. — `muon_step_bound`, `muonDir_norm_sq_le`, `muonDir`
- [NCEExact.lean](Hagi/Step/NCEExact.lean) — при 0 < p(v) → 0 < q(v) на носителе p выполнено log p = log q + ln(p/q); эта коррекция положительна. — `nce_decomposition`, `nce_correction_pos`
- [NewtonSchulzMatrix.lean](Hagi/Step/NewtonSchulzMatrix.lean) — при x > 0 точно newtonStep(x) − 1 = (x−1)²/(2x); одновременно newtonStep(x) ≥ 1. На ветви x ≥ 1 доказаны спуск и оценка ошибки
- [NoisyPL.lean](Hagi/Step/NoisyPL.lean) — если 0 ≤ c(t) ≤ c₀ < 1, d ≥ 0, e(0) ≤ e₀ и e(t+1) ≤ c(t)·e(t) + d, то e(t) ≤ (∏_{k<t} c(k))·e₀ + d/(1−c₀). — `variable_telescope`
- [PreconditionerDescent.lean](Hagi/Step/PreconditionerDescent.lean) — при L ≥ 0, μ > 0, α > 0, α < 2μ/L, коэрцитивности μ‖u‖² ≤ ⟨g, u⟩ и квадратичной гладкости получается оценка с множителем
- [ProjectionDescent.lean](Hagi/Step/ProjectionDescent.lean) — для выпуклого C, d_s ∈ C и минимальности dist(d_s, g₀) среди всех d ∈ C выполнено ⟨g₀ − d_s, w − d_s⟩ ≤ 0 для всех w ∈ C. — `min_dist_to_vi`
- [RiemannNewtonPolar.lean](Hagi/Step/RiemannNewtonPolar.lean) — при r > 0 и глобальных производных φ'(x) = g(x), g'(x) = gg(x) производная по s от φ(√(r²+s²)) в нуле равна g(r)/r. — `radial_tangential_curvature`
- [RobustDescent.lean](Hagi/Step/RobustDescent.lean) — из ‖ĝ − g‖ ≤ m следуют ‖ĝ‖ ≤ ‖g‖ + m и (‖g‖² − m²)/2 ≤ ⟨g, ĝ⟩. — `biased_norm_upper`, `biased_inner_lower`
- [SNRWeights.lean](Hagi/Step/SNRWeights.lean) — сумма (1/r)·(dev i)² переписывается как (Σ (dev i)²)/r; условие r > 0 в самом тождестве не требуется из-за тотализации деления Lean. — `uniform_is_mean`

- [SafeQPStep.lean](Hagi/Step/SafeQPStep.lean) — при L_i > 0, ε_i ≥ 0, η ≥ 0, d ≠ 0, ⟨g_i, d⟩ ≥ 0 и линейной оценке ΔL_i ≤ −η⟨g_i, d⟩ + L_i·η²‖d‖²/2 условие
- [SignSGD.lean](Hagi/Step/SignSGD.lean) — для каждого конечного вектора g Σ_i sign(g_i)·g_i = Σ_i |g_i| ≥ 0. — `sign_inner_nonneg`
- [Upgrades.lean](Hagi/Step/Upgrades.lean) — если p — распределение softmax и масса δ пропущенного множества меньше 1, после удаления этого множества и перенормировки сумма абсолютных изменений весов не
- [WarmupSchedule.lean](Hagi/Step/WarmupSchedule.lean) — при c ≥ 0, ρ, K_ρ > 0 и 0 < Δ' ≤ Δ выполняется warmupEta(Δ) ≤ warmupEta(Δ'). — `warmup_eta_monotone`
- [WeightDecay.lean](Hagi/Step/WeightDecay.lean) — при λ > 0, 0 ≤ ηλ ≤ 1, ‖g(t)‖ ≤ G и рекуррентности w(t+1) = (1−ηλ)·w(t) − η·g(t) для всех t выполняется ‖w(t)‖ ≤ max(‖w(0)‖, G/λ). — `wd_norm_bound`

- минибатч-оценка ĝ_i = g_i + m⁻¹·Σ_j ξ_ij имеет точную проекцию
  ⟨ĝ_i, d⟩ = ⟨g_i, d⟩ + m⁻¹·Σ_j ⟨ξ_ij, d⟩.
  При фиксированном d ≠ 0, σ > 0, 0 < δ < 1 и измеримых, центрированных,
  независимых по j < m проекциях с ‖ξ_ij‖ ≤ σ,
  с вероятностью не менее 1 − δ оценка −ε_i ≤ ⟨ĝ_i, d⟩ переносится в истинное −(ε_i + noiseEps) ≤ ⟨g_i, d⟩. — `stochastic_safeQP_feasibility`

- m̂₁ = g₁ ([AdamDirection.lean:67](Hagi/Step/AdamDirection.lean)). — `ema_one_unbiased`
- d_i = g_i/(|g_i|+eps): ⟨g,d⟩ ≥ 0; > 0 при g ≠ 0 ([AdamDirection.lean:74](Hagi/Step/AdamDirection.lean), [AdamDirection.lean:85](Hagi/Step/AdamDirection.lean)). — `adam_first_step_dot_nonneg`, `adam_first_step_dot_pos`
- контрпример шага 2 (β₁ = 9/10, g₁ = 1, g₂ = −1/10) ⇒ ⟨g₂,d₂⟩ < 0 ([AdamDirection.lean:106](Hagi/Step/AdamDirection.lean), [AdamDirection.lean:125](Hagi/Step/AdamDirection.lean), [AdamDirection.lean:116](Hagi/Step/AdamDirection.lean)). — `adam_coord_sign_flip_neg`, `ema_sign_flip_negative`, `adam_step_not_always_descent`

- шаг кода принимается измерённым гейтом backtrackAccept; шаг h1 для Adam-шага требует backtrackAccept. — `backtrackAccept`
- [GPMFreeRatio.lean](Hagi/Step/GPMFreeRatio.lean) — ρ_free(U, g) = ‖(I − UUᵀ)g‖² / ‖g‖² — доля градиента в свободном подпространстве GPM; ρ ≤ τ ⇔ проекция выбрасывает ≥ (1 − τ)·‖g‖²; после точного роста градиент в новых координатах имеет ρ = 1; сигнал шага ⟨g, Pg⟩ = ‖Pg‖², τ — допустимая доля потери сигнала; матричный ρ = взвешенное среднее столбцовых ρ (совпадает с кодом). — `rhoFree`, `rhoFree_le_iff_lost`, `rhoFree_eq_one_of_orth`, `dot_projOut_self`, `signal_share_le`, `rhoFree_matrix_eq`

## Hagi/System/

- при λ, ν ≥ 0, согласованной цепочке сертификатов и условии λ·(Rgrow + Rmerge + Rjoint) + ν·epsQ ≤ gap + η·inner − L·η²·dnorm²/2 − κ·qerr конечный потенциал E + λ·R + ν·max(0, qTarget − q) не превышает начального. — `cycle_certificate_sound`

- определение joint задаёт именно params′ = params − η·stepDir, energy′ = jointEnergy, protectedRisk′ = protectedRisk + jointRisk и budget′ = budget − jointCost; potential(S) = energy + protectedRisk.

- [StepCertificate.lean](Hagi/System/StepCertificate.lean) — базовая часть сертификата, построенного по состоянию и ε_G ≥ 0, совпадает с verify(S). — `stepCertificate_base`
- [UnifiedStep.lean](Hagi/System/UnifiedStep.lean) — при Δ > 0 и Tt > 0 гиббсовы веса дают ожидаемую потерю не выше m + Tt·log|ι| для некоторой нижней границы m всех потерь, а ошибка gridQ композитного обновления не — `unified_step_budget`

## Hagi/Unified/
- [UnifiedCapstoneLedger.lean](Hagi/Unified/UnifiedCapstoneLedger.lean) — **аудит §4.1**: слот ce_ledger_rel (был none) заполнен носителем LedgerRel (alphaRem, stepOK, step_delta, total, alphaRem_nonneg): ce_ledger_rel_filled, ledger_chain_monotone (остаток δ-бюджета не возрастает вдоль COMMIT-цепочки), ledger_spend_le_total (Σ расход ≤ total). Связь с ядром — через DeltaChannel.toCertStepGenDelta.
- [IdealModel4.lean](Hagi/Unified/IdealModel4.lean) — **аудит §4.1 + ShmidtS-аудит**: расширение IdealModel до 4 осей (obj, risk, bytes, flops): Axes4, Dominates4 (строгое по всем 4 осям — включая flops), Pareto4, ideal4_is_bytes_flops_minimization (4 ветки), wallclock_mono. Замечание: Pareto3 ⇎ Pareto4 без доп. посылок.
- [BypassBoostCalib.lean](Hagi/Unified/BypassBoostCalib.lean) — **аудит B.4 / сертификат d6c8284**: Clopper–Pearson допуск cpEps δ n = 1 − δ^{1/(n+1)} (cp_eps_pos, cp_eps_lt_one, cp_eps_antitone_n — убывает по n); boostFor_antitone (буст не возрастает по ε), cp_boost_le_fixed (фиксированный ε₀ ≤ ε_w(n) ⇒ β*(ε_w) ≤ β*(ε₀) — старый eps = 1e-3 при n = 3..6 завышал буст).
- [DeltaChannel.lean](Hagi/Unified/DeltaChannel.lean) — **аудит А.3**: все 10 адаптеров toCertStepGen дают `delta := 0` ⇒ `delta_zero_trivial`/`deltaLevel_const_of_zero` (Σ δ = 0, уровень постоянен, `delta_telescope_gen` даёт `0 ≤ 0` — false-commit бюджет пуст). Ремонт: `StepCert.toCertStepGenDelta` с реальным δ = α гейта и носителем deltaLevel по состоянию (`hd`, hd', `alpha_rem' = alpha_rem − δ`).

- при w_t ≥ 0 и Σ_t w_t = 1 взвешенная категориальная cross-entropy среднего логита не превосходит взвешенного среднего cross-entropy отдельных логитов. — `merge_stage_linked`

- сшитый мастер: M_t = Σ_i w_i·E_i(t); конечное семейство супермартингалов с неотрицательными весами сшивается в супермартингал (индукция по Finset, канон Mathlib: Supermartingale.add и Supermartingale.smul_nonneg; пустой случай требует [Nonempty k] — для сертификата нулевого процесса нет нужного экземпляра нормы на голом Pi-типе). — `stitching_master_supermartingale`

- счётное сшивание мастером: M_t = Σ'_k w_k·E_k(t); веса на ℕ с посылкой суммируемости Σ|w_k| < ∞ (load-bearing: без неё junk-значение суммы опровергает теорему; контрпример w_k = (3/2)^k с E ≡ 2^(−k) задокументирован в шапке модуля). — `stitchedMasterCountable`, суммируемость

- начальная масса сшитого мастера: μ[M₀] = Σ'_k w_k·μ[E_k(0)] — счётный аналог утверждения для конечного сшивания; перестановка суммы и интеграла через леммы Mathlib integral_tsum и ofReal_integral_norm_eq_lintegral_enorm (ennreal-кастинг — вся счётная бухгалтерия). — `stitching_countable_initial_mass`, `stitching_master_initial_mass`

- если даны начальный floor (FloorKept) и b₀ ≥ 0, а каждое звено — сертифицированный шаг (StepCert), то сумма заявленных убываний Σ (certs t).trans.objectiveDrop не превосходит фактического убывания obj(f₀) − obj(f_n), финальное качество удовлетворяет floor, b_n ≥ 0 и b_n ≤ b₀ − Σ budgetSpend. — `certified_loop`, `FloorKept`, `StepCert`
- для всех t ≤ n сохраняется покомпонентный floor; при n ≥ 1 дополнительно obj(f_n) < obj(f₀). — `certified_loop_all`, `certified_loop_strict`

- [CertifiedTrajectory.lean](Hagi/Unified/CertifiedTrajectory.lean) — при decrease = claimed, Φ_{t+1} ≤ Φ_t − decrease + riskCost, Φ_min ≤ Φ_t для всех t ≤ T и заданном интервале measured − δ ≤ claimed ≤ measured + δ. — `certified_progress_honest`
- [CommitGate.lean](Hagi/Unified/CommitGate.lean) — активный gate влечёт commit(c) < c.V; hold даёт точное равенство hold(c) = c.V. — `commitProductive`, `holdSafe`

- [DerivAlong.lean](Hagi/Unified/DerivAlong.lean) — острая по-примерная оценка: (разброс логитных шагов CE)² ≤ 4·(Σ|features|)²·‖ceDirection‖². — `ceStepLogitRange_sq_le_featureMass_sq_norm_sq`, `ceStepLogitQuad_le_engine`
- [DescentCore.lean](Hagi/Unified/DescentCore.lean) — в Objective с L > 0 и заданной descent-леммой, если ‖dir‖² ≤ ⟨∇f(x), dir⟩ и 0 < η ≤ 1/L, то f(x − η·dir) ≤ f(x) − η·(1 − L·η/2)·‖dir‖². — `descent_drop`
- [DescentCoreDiag.lean](Hagi/Unified/DescentCoreDiag.lean) — для диагональной цели E(x) = ½·Σ_i a_i·(x_i − y_i)² доказано точное разложение E(x + d) = E(x) + ⟨a∘(x − y), d⟩ + ½·Σ_i a_i·d_i². — `diag_descent_eq`
- [DescentCoreQuad.lean](Hagi/Unified/DescentCoreQuad.lean) — для квадратичной цели Q(w) = ½·Σ_i (w_i − a_i)² и градиента w − a: Q(w − η·(w − a)) = (1 − η)²·Q(w) (мост над Hagi.Foundations.quad_eta_identity). — `quad_eta_identity`, `Hagi.Foundations.quad_eta_identity`
- [Distillation.lean](Hagi/Unified/Distillation.lean) — softProb(x) → 1 при x → +∞ и softProb(x) → 1/2 при x → 0. — `soft_dial_max`, `soft_dial_zero`

- [LinkedProjects.lean](Hagi/Unified/LinkedProjects.lean) — при 0 < γ < 1, ε ≥ 0 и V(k+1) − V*(k+1) ≤ γ·(V_k − V*_k) + ε получается оценка для всех k. — `value_iteration_via_contraction`
- [LinkedQVec.lean](Hagi/Unified/LinkedQVec.lean) — если начальное и каждое состояние списка удовлетворяют floor (FloorKept), последнее состояние тоже сохраняет покомпонентный floor. — `floor_preserved`

- [LiveDeltaCycle.lean](Hagi/Unified/LiveDeltaCycle.lean) — при SafeQP-окне в фактор-пространстве, L_i > 0, ε_i ≥ 0, η ≥ 0, d ≠ 0, заданной линейной оценке, принятом динамическом аудите и допустимом масштабе базы. — `live_delta_cycle`
- [Liveness.lean](Hagi/Unified/Liveness.lean) — если p строго положительно и нормировано, а отклонения d не являются общим константным вектором, то twoGap(p, d) > 0. — `liveness_merge`
- [LogitCert.lean](Hagi/Unified/LogitCert.lean) — скалярная функция logitCE строго антитонна. — `logitCE_strictAnti`

- [BypassBoost.lean](Hagi/Unified/BypassBoost.lean) — буст β на логитах словаря S: P(S) = e^β·Z_S/(e^β·Z_S + Z_{¬S}), Z_S = Σ_{i∈S} e^{ℓ_i}, Z_{¬S} = Σ_{i∉S} e^{ℓ_i}. — `prob_S_boost`
  при 0 < ε < 1, Z_S > 0, Z_{¬S} > 0: β* = ln((1−ε)·Z_{¬S}/(ε·Z_S)) даёт ровно P(S) = 1 − ε — формула вместо константы BYPASS_BOOST = 8. — `boostFor`, `boost_for_target`
  β* ≥ 0 ⇔ ε·Z_S ≤ (1−ε)·Z_{¬S}: буст нужен только при большой массе вне словаря, при хорошем словаре β* < 0 (буст вредит). — `boost_nonneg_iff`
  при Z_S > 0 и Z_{¬S} > 0: P(S) строго возрастает по β, поэтому β* — минимальный буст под цель P(S) ≥ 1 − ε. — `prob_S_strictMono`
  при β* + ln w (вес словаря w > 0 в логите): P(S) = w(1−ε)/(w(1−ε)+ε), и P(S) < 1−ε ⇔ w < 1 — вес словаря нельзя смешивать с β* в одном логарифме (TO-CODE 16b). — `boost_with_weight_target`
  если словарь прав с вероятностью c, а после буста P(S) = p, ожидаемый CE словаря `−c·ln p − (1−c)·ln(1−p)` минимален при `p = c` (избыток = KL(Bern c ‖ Bern p)): целевая уверенность `1−ε` обязана быть оценённой надёжностью словаря, а не FREE-константой. — `boost_calib_optimum`
  температура (АРУ): при откалиброванном логите `ℓ = ln(c/(1−c))` масштабирование `s·ℓ` даёт избыток CE `= KL(Bern c ‖ Bern σ(sℓ)) ≥ 0`, равенство при `s = 1`; неограниченная АРУ — сверх-уверенность, ограничение коридором — ограничение KL. — `temp_scale_excess`

- [LoopInstances.lean](Hagi/Unified/LoopInstances.lean) — на квадратичной цели шаг x − ∇Q(a, x) даёт Q = 0. — `quadCert_hits_optimum`
- [MachineProto.lean](Hagi/Unified/MachineProto.lean) — вычисленный зазор machineGap(a, w, η) равен loss(w) − loss(jointStep(a, w, η)), так что величина шага берётся из функции весов. — `machineProto_gap`

- [NCStepCert.lean](Hagi/Unified/NCStepCert.lean) — при положительных gains, допустимых риске и бюджете, покомпонентном начальном floor и n ≥ 1 энергия траектории строго убывает, а счётчик cpu остаётся исходным. — `nc_loop_horizon`
- [NegativeTests.lean](Hagi/Unified/NegativeTests.lean) — любой StepCert даёт riskSpend ≤ riskLim непосредственно из своей структуры. — `risk_limit_respected`, `StepCert`
- [CandidateConfig.lean](Hagi/Unified/CandidateConfig.lean) — кандидатная конфигурация: все параметры вычисляются как функции целей; глобальная оптимальность НЕ доказана и не заявляется. — `CandidateConfig`

- [RateTheory.lean](Hagi/Unified/RateTheory.lean) — если κ ≥ 0, μ > 0, 2κμ < 1, E* ≤ obj(f_t), 2μ·(obj − E*) ≤ gsqr, κ·gsqr ≤ drops и obj_{t+1} ≤ obj_t − drops, то obj(f_n) − E* ≤ (1 − 2κμ)^n·(obj(f₀) − E*). — `pl_linear`
- [RecursiveClean.lean](Hagi/Unified/RecursiveClean.lean) — из структуры CleanCertificate, положительной внесетевой массы вне корня и непустого множества рёбер следует branchLocality ≤ εA, timeConsistency = 1. — `clean_neuron_of_conditions`, `CleanCertificate`

- [SignComp.lean](Hagi/Unified/SignComp.lean) — на квадратичной цели, если ∇Q(a, x) ≠ 0, 0 < η ≤ 1, начальный floor и signCommCost(k) ≤ riskLim, строится полный StepCert для знакового шага. — `signStepCert`, `StepCert`
- [SignDescent.lean](Hagi/Unified/SignDescent.lean) — масштабированный знаковый шаг signScale(∇f)·sign(∇f) наследует descent_drop: при 0 < η ≤ 1/L f(x − η·dir) ≤ f(x) − η·(1 − L·η/2)·‖dir‖². — `sign_descent`, `descent_drop`

- при L ≥ 1, k < n и 2w + 1 < n гибридная стоимость меньше плотной: hybridCost(L, k, w) < denseCost(L, n). — `hybrid_cost_lt`

- при тех же условиях отношение стоимостей не превосходит (k/n)·((2w+1)/n). Стоимости — заданные модельные формулы, а не измеренные аппаратные затраты. — `hybrid_ratio_le`

- монитор holds(p), условие ‖d‖² ≤ inner и отдельно принятая квадратичная модель hsmooth дают E₂ ≤ E₁ − η·‖d‖²/2; монитор сам модель не доказывает. — `premises_give_smooth`

- при holds(p) и s ≥ 0 доказана только оценка 0 ≤ κ·s·‖d‖, а не требуемая липшицева оценка энергии. — `premises_lip_witness`

- если вычислимый список содержит все действия, выбранная стоимость совпадает со стоимостью математического минимума в cast-модели; совпадение самих действий при равных стоимостях не утверждается. — `finiteSelection_cost_eq_minimumResource`

- число вызовов отношения равно (число допущенных − 1) и не превосходит длины исходного списка. Это логические вызовы, а не инструкции процессора или время. — `selectionReport_comparisons`

- частные результаты показывают, что фильтрованный выбор реально является List.argmin по memory-first стоимости среди допущенных элементов списка.

- сертификат содержит строгое фактическое убывание obj(s') < obj(s) и objectiveDrop > 0, а не только положительность числового показателя. — `honest_actual_drop`

- два связанных перехода дают obj(s₂) ≤ obj(s₀) − (drop₁ + drop₂). — `honest_telescope`

- из квадратичной оценки E, ⟨G, ΔW⟩_F ≤ −ε и GPM-ортогональности следует E(W + ΔW) ≤ E(W) − ε + (L/2)·‖ΔW‖_F² и (W + ΔW)·x_k = W·x_k для каждого защищаемого входа. — `microstep_cert`

- если дополнительно (L/2)·‖ΔW‖_F² < ε, энергия строго убывает при сохранении всех этих действий на входах. — `microstep_net_drop`

- квадратичная энергия и градиент вычислительной машины совпадают с соответствующими определениями quadE и quadGrad из DescentCoreQuad. — `quadE_eq_energy`, `quadGrad_eq_grad`

- на этой модели шаг с η = 1 обнуляет энергию. — `machine_one_step_zero`

- при Φ_{t+1} ≤ Φ_t − decrease + riskCost и Φ_min ≤ Φ_t для всех t ≤ T получается Σ decrease ≤ Φ₀ − Φ_min + Σ riskCost. — `trajectory_convergence`

- составной контракт содержит соответственно суммы бюджетных и рисковых затрат звеньев. — `chain_budget`, `chain_risk`

- сертификат перехода содержит фактическое obj(step(s)) < obj(s) и risk(step(s)) ≤ risk(s) + riskLim; строится из V3-перехода для energy и St.protectedRisk. — `TransitionCert`, `of_ctv3`

- для фактической цепочки x_{t+1} = step(x_t) при T > 0 цель строго убывает, а risk(x_T) ≤ risk(x₀) + T·riskLim. — `certs_telescope`
- при 0 ≤ μ и ⟨g_old, g_new⟩ ≤ 0 момент m = μ·g_old + g_new даёт ⟨g_new, m⟩ ≤ ‖g_new‖²; при μ·⟨g_old, g_new⟩ < −‖g_new‖² — ⟨g_new, m⟩ < 0 (шаг вдоль момента идёт вверх); reset m = g_new даёт ‖g_new‖². — `momentum_cross_domain`
- для нестеровского вектора шага v = (1+μ)·g + μ²·g_old (код HAGI_v2): тяга ⟨g, v⟩ = (1+μ)‖g‖² + μ²⟨g_old, g⟩; если reset не сработал (μ·⟨g_old, g⟩ ≥ −‖g‖², 0 ≤ μ), то тяга ≥ ‖g‖²; после reset (v = (1+μ)g) тяга ровно (1+μ)‖g‖². — `momentum_nesterov_pull_of_no_reset`
- SAM: если локальная острота samW(x) − f(x) ≤ sharp и шаг убывает samW на δ, то f(x') ≤ f(x) − (δ − sharp); при плоском минимуме — ровно δ. — `sam_descent_bridge`

## Hagi/Semantics/
- [XorConjugate.lean](Hagi/Semantics/XorConjugate.lean) — семейство T_{k,c}(x) = ((x ⊕ k) + c mod 256) ⊕ k: T_{0,0} = id; заявленная в аудите HAGI-Prime формула (((x ⊕ 37) + 253) mod 256) ⊕ 37 закону i ↦ (3·i mod 256) ⊕ 0x5A не равна (i = 0: 7 ≠ 90). Переборные факты (семейство не замкнуто по композиции; закон не представим) — native_decide, вне ALLAXIOMS-гейта, в NOTES. — `T_id`, `T_37_253_ne_xor_shifted`

- для перехода с ненулевым направлением шага канонические веса S.params действительно различаются; положительность шага закреплена типом входного перехода. — `advance_params_ne`

- законный инъективный проектор toW переносит это различие на канонические веса canonWeights; существование такого проектора на векторах длины d доказано. — `bridge_update`, `idProj`

- при 0 < η < 2, η ≠ 1, a ≠ w и весах w два последовательных шага funStepJoint строго убывают энергию на каждом шаге; условие η ≠ 1 гарантирует ненулевой остаток после первого шага. — `fs_two_steps_productive`

- энергия преемника вычисляется из его новых весов, а не копирует старое значение. — `fs_energy_after`

- сертификат записи в память требует: пост-состояние равно строке pre с заменённой строкой по адресу address на value, чтение по address возвращает value, посторонние адреса неизменны, повторная запись идемпотентна. — `RamWriteCert`

- сертифицированная запись добавляет фактический допуск; из него извлекается λ_M·Δcost + λ_R·Δrisk + ε_cert ≤ gain. — `CertifiedMemoryWrite`, `certified_gain_margin`

## Hagi/Training/

- [Net2Widen.lean](Hagi/Training/Net2Widen.lean) — точное расширение ширины d₀ ≤ d₁ (старые координаты на местах, новые 0): энергия сохраняется; выход RMSNorm x/√(mean(x²)+eps)·g инвариантен при eps' = eps·d₀/d₁ и g' = g·√(d₀/d₁); без масштабирования eps инвариантность нарушается (контрпример d₀=1, d₁=2, eps=1: выход² g²/2 → g²/3); линейный слой с нулевым расширением столбцов на расширенном нулями входе даёт тот же выход. — `embed0_sq_sum`, `rms_widen`, `rms_widen_needs_eps`, `matmul_widen`

- для фактической цепочки шагов S(t + 1) = advance(S(t), u(t)), сертификатов CertifiedTransitionV2, grow/merge-оценок, L > 0, η ≤ 1/L, ‖stepDir‖² ≤ inner, квадратичного joint и compressEnergy − jointEnergy ≤ κ·s·quantErr получается Σ stepDrop(u(t)) ≤ energy(S0) − energy(S(T)). — `ctv2_family_telescope`

- зависимый сертификат связывает измерение m, фактический спад и ошибку d неравенствами drop − d ≤ m ≤ obj(s) − obj(step(s)) + d, а drop > 0 входит в сертификат; имеются честная и нижняя версии. — `measured_honest`, `measured_lower`

- по исполненной цепочке из n шагов Σ m ≤ obj(s) − obj(traj(step(s), n)) + Σ d, и все шаговые спады положительны. — `telescope_measured`

две definitions.

- next(S, η) сохраняет все каналы S, кроме замены весов S.weights на growthStep(S.weights, η).

- при 0 < η < 2 и Σᵢ S.weightsᵢ² ≠ 0 создаётся сертифицированный шаг с drop = (1 − (1 − η)²)·growthQuad(S.weights). Поля CertStep.drop_pos и CertStep.actual содержат доказательства положительности и фактического неравенства, но не являются отдельными top-level теоремами. — `stepCert`, `CertStep`

- при λ > 0, ρ ≥ 0, разности логправдоподобий logS − logR ≤ ρ и разности сложностей cS − cR > ρ/λ разность loglik − λ·complexity строго положительна. — `delta_pos_of_dominates`

- для индикаторов zⱼ ∈ [0, 1], k ≤ N, N > 0 и первых k единиц получается k/N ≤ piR(z, N). — `piR_lower_of_certified`

- интерфейсный слой над слоем сертифицированных шагов: предложение шага (следующее состояние + канонический сертификат — носитель неотделим от доказательства), провайдер шага (init + оракул step: s → Option(предложение шага)); провайдер — ЗНАЧЕНИЕ (выбор провайдера — решение политики, не typeclass), none = сертифицированного продвижения нет (прогресс и hold разделены).

## Hagi/Theory/
- [BennettNonlinear.lean](Hagi/Theory/BennettNonlinear.lean) — **аудит §5.B.1**: мажоранта Bennett + квадратичный остаток Якобиана G = −Aη + (V/M²)(e^{ηM}−1−ηM) + Cη² (C = 2ρ‖d‖²): G_deriv, G_deriv_strict_mono (выпуклость ⇒ единственный минимум при C ≥ 0), linear_fails_of_C_large (C ≥ A/η ⇒ G(η) ≥ 0 — линейный η*_lin без поправки на C не сертифицирует спуск, 8.4% батчей), G_deriv_zero_neg (G'(0) = −A). TO-CODE 71.
- [BennettClip.lean](Hagi/Theory/BennettClip.lean) — **А.1-фикс**: clipStar, step_le_etaStar_descends, clippedStepStar_descends (min(η_sched, η*) — код 32c1606), clipRoot_worse_than_etaStar.

### Hagi/Contracts/CurriculumMacro.lean — макро-обусловленный куррикулум (§3.6 arXiv:2603.20396)

- **Идея.** `curriculum_dependency_chain` несёт скорость фазы 2 как условную посылку (`objective (t n₁) ≤ q₁ → d₂ ≤ drop`). Словарь макросов, построенный в фазе 1, сжимает представление задач (в `MacroDepth`: развёрнутая длина `b^D`, память по числу узлов); если шаг спуска пропорционален длине задачи, то drop фазы 2 укрупняется в `κ ≥ 1` раз — и условная посылка получает механизм.
- **Статус.** DERIVED.
- **Формулы.**
  - если после фазы 1 каждый шаг фазы 2 снижает цель ≥ `κ·d₂` (`κ ≥ 1`), то `n₂` шагов при `objective (t 0) − ε ≤ n₂·κ·d₂` закрывают цель. — `curriculum_macro_speedup`
  - базовой фазе потребовалось бы `n₂' ≥ κ·n₂` шагов. — `curriculum_macro_steps_count`
### Hagi/Theory/MacroDepth.lean — логическая глубина макро-иерархии (§4.4 arXiv:2603.20396)

- **Идея.** Полное `b`-арное дерево макросов глубины `D`: развёрнутая строка экспоненциальна по глубине (`b^D`, `log = D·log b` — ~1 бит/уровень при `b = 2`), а память словаря и работа мемоизированной распаковки — по числу узлов `Σ b^k`, причём `(b − 1)·nodes + 1 = b^{D+1}`. Для `MDLThreeCurrency`: биты хранения словаря и работа развёртки — разные валюты; короткая запись не означает дешёвого инференса без мемоизации.
- **Статус.** DERIVED.
- **Формулы.**
  - `unwrapped b D = b^D`, `> 0`. — `unwrapped`, `unwrapped_pos`
  - `nodes b D = Σ_{k ≤ D} b^k`, `decodeWork = nodes`. — `nodes`, `decodeWork`
  - `log unwrapped = D · log b` — линейный рост логарифма по глубине. — `log_unwrapped`
  - `(b − 1)·nodes + 1 = b^{D+1} = b·unwrapped` при `1 ≤ b`. — `nodes_eq`
### Hagi/Theory/OEComplete.lean — нормализация с сохранением наблюдений (п.3.2 разбора arXiv:2603.20396)

- **Идея.** OE-дедуп `oeFirsts` работает на `Fₙ`-переборе (`n^r` слов). Коммутативно-ассоциативная нормализация norm (мультимножества, `Aₙ`) сохраняет obsV — поиск по нормализованному списку так же полон и не длиннее.
- **Статус.** DERIVED.
- **Формулы.**
  - если norm сохраняет obsV, то для любого `p` из списка в `oeFirsts` по нормализованному списку есть `q` с тем же obs-вектором, что у `p`. — `oe_search_norm_complete`
  - длина такого поиска ≤ длины исходного списка. — `oe_search_norm_length`
### Hagi/Theory/MacroExpansion.lean — нильпотентный критерий для стека адаптеров (§4.3 arXiv:2603.20396)

- **Идея.** Статья различает `Fₙ`-режим (порядок важен, экспоненциальный рост шаров; полиномиальные макросы дают лишь линейное расширение, Theorem 4) и `Nilₙ`/`Aₙ`-режим (произведение `c+1` образующих равно нулю; полиномиальный рост, логарифмические макросы дают экспоненциальное расширение). Для стека адаптеров `stackProd L = ∏(I + E)` режим определяется перекрёстными мономами: без условий их `2^L` (Fₙ); при нильпотентности порядка 2 они исчезают.
- **Статус.** DERIVED.
- **Формулы.**
  - умножение на сумму по списку — сумма произведений. — `mul_sum_list`
  - **нильпотентность порядка 2**: если список без повторов и `E·E' = 0` для различных `E, E'`, то `stackProd L = I + Σ E` — стек вырождается в сумму (режим A₁/Nilₙ). — `stackProd_nil2`
  - коммутативная нормализация сжимает пространство: при двух образующих мультимножеств размера `r` — `r + 1`, слов длины `r` — `2^r`, и `r + 1 ≤ 2^r` (режим Aₙ против Fₙ для перебора в `OEComplete`). — `multiset_count_two`, `commutative_count_two`
- **Следствие для `BlockAdmission`/`DesignOpt`.** Ранг-граница `adapter_stack_rank_bound` из `AdapterGrowth` не различает режимы (оценивает ранг, а не число членов); контроль `‖E_new·E_old‖` — это контроль режима роста, и его стоит включить в условие допуска блока.

- в рекуррентности e(t+1) = d_t + e_t − comp(d_t + e_t) со сжатой и полной траекториями с общим началом получается точное равенство xC_n − xF_n = eta·(e_n − e_0). — `ef_iterate_shadow`

- квадрат нормы несжатого остатка порогового компрессора ограничен |k|·τ². — `thrComp_barrier`

- остаток r_G(z) = inf_φ ‖Tz − e^{iφ}z‖ не меняется при фазовом вращении. — `quotientResidual_gauge_invariant`

- если Tz = rot φ₀ z, то r_G(z) = 0; дополнительно T^k z = rot(kφ₀) z. — `relativeEquilibrium_residual_zero, relativeEquilibrium_orbit`

- при s ≠ 1 скалярная модель имеет точное решение x_t − c/(1−s) = s^t·(x₀ − c/(1−s)). — `seq_dev_exact`

- вычисленный преемник состояния имеет параметры params′ = next(S.params, eta), энергию energy′ = logitCE(params′), а при capability = −logitCE(params) и capability′ = −logitCE(params′) прирост capability — тот же CE-спуск, без второго учёта каналов. — `step_params, step_energy, step_capability`

  TwoDomainConfidence + HoldoutWithoutReplacement + AnytimeHoldoutStop
 .

- для модели f: Ω → [0,1], фиксированной до просмотра данных, при k > 0: P[|holdoutMean − popMean| ≥ ε] ≤ 2exp(−2kε²); выбор модели ПОСЛЕ просмотра holdout ломает несмещённость (негатив). — `holdout_concentration, selection_bias_*`

  (бюджет как premise-канал, пространство имён Hagi.Theory) + VerticalCapstone
  (пространство имён Hagi.Unified).

- OT-условный путь и замкнутый conditional VF (equations 20–22 статьи Flow Matching), честно дискретно — на конечном словаре V. — `cfmPsi, cfmOtField, cfmSigma`

- per-sample CFM loss совпадает с инстанциацией sqDiffObjective на паре (v t (ψ_t x₀), otField) — мост definitional (rfl). — `cfmSampleLoss, cfmSampleLoss_eq_sqDiff`

- контракт — интерпретируемость как description-length bound (iWSP rebuild bottleneck, arXiv 2611.18114): сертификат = существование описания d бюджетом ≤ B, чей rebuild R(d) сохраняет качество в пределах ε по лоссу ℓ. — `RebuildSystem, Rebuildable`
  как description-length bound (iWSP rebuild bottleneck, arXiv
  2611.18114): сертификат = существование описания d бюджетом ≤ B,
  чей rebuild R(d) сохраняет качество в пределах ε по лоссу ℓ.

- adapter snap: Lipschitz-оценка адаптера h = B·A·x; телескоп цикла: admission-вклад 0 + certified fd-шаги + snap q/2^k. — `adapter_snap_bound, adapter_snap_cycle_sound`
- rank-adaptive: скоринг и выбор ранга, детерминированность выбора и корректность. — `rankScore, rankSelect, rank_select_deterministic, rank_select_sound`
- SVD-«матрёшка»: rank(Π(I+E_i)−I) ≤ Σ rank E_i; Frobenius-хвост × Lipschitz ⇒ certified ε-окрестность merge. — `adapter_stack_rank_bound, cs_row, adapter_merge_error_bound`

- непроецируемый weight decay рушит GPM-память (строгая утечка), проецируемый сохраняет точно. — `wd_compl_annihilates, wd_proj_preserves, naive_decay_leak`
- шаг в дополнении + projected decay ⇒ произведение W·P неизменно. — `wd_gpm_step_sound`

- первый представитель каждого класса наблюдательно-эквивалентных программ достигается поиском — дедупликация не теряет решение (полнота относительно проб); поиск завершается. — `oe_classes_partition, oe_search_complete, oe_search_terminates`

- символьные эксперты с p = 1 дают точечный log-loss 0; общий CE = CE остатка. — `ce_pointwise_of_prob_one, ce_covered_zero, ce_split, ce_total_eq_residual, exact_gate_sound, exact_gate_rejects_zero, ceOneHot_eq_zero_of_softmaxP_eq_one`

- композиция инвариантов certified-компонентов одного прогона (без новых фактов). — `full_loop_sound`
- в итеративном цикле покрытие монотонно растёт. — `coverage_append_monotone, iterative_loop_sound`

- обновление слота j не трогает слот i точно; forgetA = 0 копией + certified-обучаемость warm-init; композиция банки. Качество transfer — эмпирика, не теорема. — `bankUpdate, warmTransfer, bankBatch, adapter_bank_isolation, warm_transfer_sound, bank_composition`

- суммарная p̂-анти-монотонность при фиксированном числителе и вложенных стенах одной банки; контрпример при смешении доменов. — `sum_phat_anti_mono_single_domain, band_mix_counterex, phat_total_not_anti_mono`

- certified snap q/2^k на границе grow снимает экспоненциальный рост знаменателей ([GrowSnap.lean:81](Hagi/Theory/GrowSnap.lean), [GrowSnap.lean:119](Hagi/Theory/GrowSnap.lean), [GrowSnap.lean:145](Hagi/Theory/GrowSnap.lean)). — `snap_preserves_objective_bound`, `snap_denominator_reset`, `grow_snap_cycle_sound`
- |obj(g) − obj(f)| ≤ L·d·2^−(k+1) ([GrowSnap.lean:215](Hagi/Theory/GrowSnap.lean)). — `snap_err_bound`
- k* = минимальное k с err(k*) ≤ ε; любое допустимое k ≥ k*; k < k* ⇒ err строго > ε ([GrowSnap.lean:190](Hagi/Theory/GrowSnap.lean), [GrowSnap.lean:287](Hagi/Theory/GrowSnap.lean), [GrowSnap.lean:293](Hagi/Theory/GrowSnap.lean), [GrowSnap.lean:301](Hagi/Theory/GrowSnap.lean), [GrowSnap.lean:308](Hagi/Theory/GrowSnap.lean)). — `snapAdmissible`, `snapK`, `snap_k_admissible`, `snap_k_min`, `snap_k_lt_violates`
- при L·d > ε: k* = ⌈log₂(L·d/ε)⌉ − 1 ([GrowSnap.lean:342](Hagi/Theory/GrowSnap.lean)). — `snap_k_eq_ceil`
- биты = d·(k+1); k* даёт certified err ≤ ε и минимальные биты ([GrowSnap.lean:185](Hagi/Theory/GrowSnap.lean), [GrowSnap.lean:392](Hagi/Theory/GrowSnap.lean), [GrowSnap.lean:401](Hagi/Theory/GrowSnap.lean)). — `snapBits`, `snap_bits_err_tradeoff`, `snap_optimal_k`

- квадратичная obj, равный бюджет: warm хуже cold ⟺ 2⟪θ,t⟫ < ‖θ‖² ([NegativeTransfer.lean:117](Hagi/Theory/NegativeTransfer.lean), [NegativeTransfer.lean:127](Hagi/Theory/NegativeTransfer.lean), [NegativeTransfer.lean:137](Hagi/Theory/NegativeTransfer.lean)). — `neg_transfer_char`, `warm_better_char`, `transfer_boundary`
- t = −c•θ ⇒ adversarial; бюджет не размывает границу ([NegativeTransfer.lean:150](Hagi/Theory/NegativeTransfer.lean), [NegativeTransfer.lean:176](Hagi/Theory/NegativeTransfer.lean), [NegativeTransfer.lean:191](Hagi/Theory/NegativeTransfer.lean)). — `neg_transfer_adversarial`, `gd_run_dist`, `warm_better_budget`
- L-smooth obj + GD равным бюджетом ⇒ f(z) − n·nlBudget·γ·L·G ≤ f(nlRun n γ grad z) ≤ f(z); стартовый запас > n·nlBudget ⇒ warm строго хуже. G — binder вдоль траектории ([NegativeTransfer.lean:386](Hagi/Theory/NegativeTransfer.lean), [NegativeTransfer.lean:406](Hagi/Theory/NegativeTransfer.lean)). — `smooth_obj_transfer_bound`, `sufficient_negative_transfer`
- drop = γG² − Lγ²G²/2 ≤ G²/(2L), равенство при γ* = 1/L ([NegativeTransfer.lean:434](Hagi/Theory/NegativeTransfer.lean), [NegativeTransfer.lean:443](Hagi/Theory/NegativeTransfer.lean), [NegativeTransfer.lean:467](Hagi/Theory/NegativeTransfer.lean), [NegativeTransfer.lean:481](Hagi/Theory/NegativeTransfer.lean)). — `nlDrop`, `nl_drop_bound`, `nlDrop_le_optimal`, `nl_drop_optimal`
- grow ⟺ potential_bound > c_add (равенство → stay) ([NegativeTransfer.lean:570](Hagi/Theory/NegativeTransfer.lean), [NegativeTransfer.lean:576](Hagi/Theory/NegativeTransfer.lean)). — `growthGate`, `growth_gate_stay_char`
- в квадратичной модели n шагов уменьшают obj ≤ n·G²/(2L) ([NegativeTransfer.lean:604](Hagi/Theory/NegativeTransfer.lean), [NegativeTransfer.lean:616](Hagi/Theory/NegativeTransfer.lean)). — `nl_drop_step_eq`, `nl_drop_total`
- n·G²/(2L) ≤ c_add ⟹ любое n-шаговое дообучение выигрывает ≤ c_add (stay сертифицирован, grow — нет) ([NegativeTransfer.lean:673](Hagi/Theory/NegativeTransfer.lean)). — `growth_gate_sound`

Условная граница достаточная, не необходимая. Потенциал-модель квадратичная; для L-smooth потолок шире.

- биекция 5 тритов ↔ байт (3^5 = 243 ≤ 2^8). — `tritPack, tritUnpack, tritPack_lt_243, trit_roundtrip, tritPack_injective`

- 5 гарантий машины v3 (params-бюджет, zero-forgetting, coverage-монотонность, obj-телескоп, transfer-граница) — конъюнкция делегатов; контракт посылок OptimizerPremises (:428); теорема в [MasterTheoremV3.lean:83](Hagi/Theory/MasterTheoremV3.lean). — `master_theorem_v3, OptimizerPremises`
- версии мастер-теоремы: v3.1 (:128) = пункты (1)–(8); v3.2 (:187) = +(9)(10); v3.3 (:252) = +(11); v3.4 (:323) = +(12)(13)(14); v3.5 ([MasterTheoremV3.lean:458](Hagi/Theory/MasterTheoremV3.lean)) = v3.4 + (O1)–(O7). Каждый клоз — делегат к доказанной теореме, гипотезы дословно. — `hagi_master_v31, hagi_master_v32, hagi_master_v33, hagi_master_v34, hagi_master_v35`

- params-бюджет ≤ 2·k·dd — `self_compress_loop_sound`
- zero-forgetting per-task адаптеров ([AdapterGrowth.lean:579](Hagi/Theory/AdapterGrowth.lean)) — `adapter_per_task_sound`
- certified obj-телескоп ≤ o0 + Σ bounds (входит в конъюнкцию 5 гарантий v3, [MasterTheoremV3.lean:83](Hagi/Theory/MasterTheoremV3.lean)) — `master_theorem_v3`
- монотонность покрытия — `iterative_loop_sound`
- точный iff-transfer (квадр) — `neg_transfer_char`
- snap k* = ⌈log₂(L·d/ε)⌉−1 — `snap_optimal_k`
- каждый байт прочитан окном covStarts — `covStarts_covers`
- smooth sufficient-transfer: f(z) − n·nlBudget ≤ f(nlRun(n, γ, grad, z)) ≤ f(z) — `sufficient_negative_transfer`
- guaranteed drop при γ* = 1/L равен G²/(2L) — `nl_drop_optimal`
- любой i < nB покрыт окном hierStarts при 0 < B, 0 < s' ≤ w, любое n — `hier_covers_any_n`
- (hierStarts(nB, B, w, w)).length = ⌈nB/w⌉ (0 < w, w ∣ B) — floor любого покрытия — `hier_optimal`
- growth first step: a < 0, R > 0, stepEps < 2a²/R² ⇒ существует η > 0: CE_t(L(bη, η)) < fOld — `first_step_strict_improves`
- Adam first step: g ≠ 0, eps > 0 ⇒ ⟨g, adamDir(g, g², eps)⟩ > 0 — `adam_first_step_dot_pos`
- holdout two-way: `\ → Θ\
- контракт `OptimizerPremises` ([MasterTheoremV3.lean:428](Hagi/Theory/MasterTheoremV3.lean)) → сама структура
- ∇_{W1} CE одного входа rank-one (g ⊗ x); батч: D CE[Δ] = −⟨Σ_t g_t⊗x_t, Δ⟩ → batch_directional_derivative — `w1_grad_rank_one`
- smooth step: γ* = 1/S_batch, drop = ‖D‖²/(2·S_batch); вдоль любого d: γ* = a/(L‖d‖²) → dir_drop_optimal — `w1BatchCE_optimal_step_drop`
- Muon optimality: ⟨G,Δ⟩ ≤ Σσ на изометриях (ΔᵀΔ = 1, ΔΔᵀ = 1), максимум достигается → wide_step_optimal' — `muon_step_optimal_in_isometry_group`
- NS approximation: σ₀ ∈ [1/2,1] ⇒ σ₃ ≥ 39/40; ⟨G, ns_k(G)⟩ = Σ σ(i)·ns_seq(k, σ(i)) → muon_alignment_exact, wide_alignment_exact' — `ns_sigma_min_three`
- descent certificate: существует η > 0, CE строго убывает после W1 − η·ns_k(Ĝ), слой любой формы (один вход, батч) → muon_step_useful_w1_rect_batch' — `muon_step_useful_w1_rect'`
- momentum: ⟨G,m⟩ ≥ (1−μ)‖G‖² − μ‖G‖‖m_prev‖; ⟨G,Xₖ⟩ ≥ ‖m‖_F − ‖G−m‖_F‖Xₖ‖_F → momentum_align_ge_grad, muon_momentum_bound — `momentum_align_cs`

Условия (O1)–(O6): S_batch > 0, равные маски до/после шага, вне kink, G ≠ 0; прочие посылки — дословно посылки делегатов. Mean-форма батча (w1MeanCE_optimal_step_drop) в v3.5 не входит. — `w1MeanCE_optimal_step_drop`

- append-only история фактов. Идемпотентности append нет. — `fact_append_preserves, fact_lookup_monotone`

- rangeWrap lo c x m ∈ [lo, lo+m); при c % m = 0 не двигает. — `rangeWrap_inrange, rangeWrap_fixed_point`

- «self-CE elbow» — наименьшее W с CE ≤ best·(1+tol); не более maxW окон. — `selectW_spec, selectW_occam_minimal, selectW_budget_bound`

- история диалогов append-only, архивы обучения из диалога. Top-k ранжирование не монотонно — теоремы нет. — `consolidate_prompt_empty, remember_preserves_pages, learn_from_dialog_archives`

- окна k с шагом k (+ суффикс-окно) покрывают каждый байт [0, n) ([CoverageReading.lean:54](Hagi/Theory/CoverageReading.lean)). — `covStarts_covers`
- граница: усечение windows[-max_span:] при окон > m отбрасывает старт 0 ([CoverageReading.lean:130](Hagi/Theory/CoverageReading.lean)). — `covStarts_trunc_uncovered_zero`
- старты с шагом s: покрытие точно при 0 < s ≤ w; окон ≤ (n−w)/s + 2; при (n−w)/s+2 ≤ m усечение не срабатывает ([CoverageReading.lean:171](Hagi/Theory/CoverageReading.lean), [CoverageReading.lean:178](Hagi/Theory/CoverageReading.lean), [CoverageReading.lean:184](Hagi/Theory/CoverageReading.lean), [CoverageReading.lean:220](Hagi/Theory/CoverageReading.lean), [CoverageReading.lean:233](Hagi/Theory/CoverageReading.lean)). — `covStartsStep`, `covStarts_eq_step`, `covStartsStep_covers`, `covStartsStep_len_le`, `covStartsStep_adaptive_covers`
- 2 уровня (блоки B × covStartsStep): покрытие любого n; peak ≤ m окон в блоке при s = w, B = w·(m−1) ([CoverageReading.lean:268](Hagi/Theory/CoverageReading.lean), [CoverageReading.lean:273](Hagi/Theory/CoverageReading.lean), [CoverageReading.lean:282](Hagi/Theory/CoverageReading.lean), [CoverageReading.lean:314](Hagi/Theory/CoverageReading.lean)). — `hierBlockLen`, `hierStarts`, `hier_covers_any_n`, `hier_peak_window_budget`
- total ≤ ⌈n/B⌉·((B−w)/s+2); при s = w, w ∣ B total = ⌈n/w⌉, независимо от B; floor любого покрытия ≥ ⌈n/w⌉ ([CoverageReading.lean:352](Hagi/Theory/CoverageReading.lean), [CoverageReading.lean:387](Hagi/Theory/CoverageReading.lean), [CoverageReading.lean:438](Hagi/Theory/CoverageReading.lean), [CoverageReading.lean:460](Hagi/Theory/CoverageReading.lean), [CoverageReading.lean:494](Hagi/Theory/CoverageReading.lean), [CoverageReading.lean:531](Hagi/Theory/CoverageReading.lean)). — `covStartsStep_len_tiling`, `hier_blocks_sum_tiling`, `hier_total_formula`, `hier_total_min`, `hier_total_floor`, `hier_optimal`
- totalCost(w) = ⌈n/w⌉·c(w): c(w)=c — монотонно, оптимум w_max; c(w)=c·w — total ∈ [c·n, c·(n+w)) ([CoverageReading.lean:553](Hagi/Theory/CoverageReading.lean), [CoverageReading.lean:575](Hagi/Theory/CoverageReading.lean), [CoverageReading.lean:584](Hagi/Theory/CoverageReading.lean), [CoverageReading.lean:600](Hagi/Theory/CoverageReading.lean), [CoverageReading.lean:611](Hagi/Theory/CoverageReading.lean)). — `ceil_div_anti`, `windowCost_fixed_mono`, `windowCost_linear_bounds`, `windowCost_linear_near_const`, `windowCost_hier`
- c(w) = a + c·w²: непрерывный минимум при w = √(a/c); дискретно ⌈n/w⌉(a+c·w²) ≥ 2n√(a·c) ([CoverageReading.lean:628](Hagi/Theory/CoverageReading.lean), [CoverageReading.lean:648](Hagi/Theory/CoverageReading.lean), [CoverageReading.lean:673](Hagi/Theory/CoverageReading.lean)). — `mixedCost_relax_min`, `mixedCost_relax_min_eq`, `mixedCost_lower`

- Правило: c(w) = a + c·w^α ⇒ w* = (a/(c·(α−1)))^(1/α); общий случай α > 1 и чистая c·w^α — вне Lean.

- oldest-first: slot k p j = p + j, query-слот k−1 = байт p+k−1 ([CoverageReading.lean:707](Hagi/Theory/CoverageReading.lean), [CoverageReading.lean:716](Hagi/Theory/CoverageReading.lean), [CoverageReading.lean:720](Hagi/Theory/CoverageReading.lean)). — `slot`, `slot_mono`, `slot_last`
- реверс: слот 0 = новейший байт ([CoverageReading.lean:712](Hagi/Theory/CoverageReading.lean), [CoverageReading.lean:732](Hagi/Theory/CoverageReading.lean), [CoverageReading.lean:726](Hagi/Theory/CoverageReading.lean)). — `slotRev`, `slotRev_first`, `slotRev_last`
- generation-путь: левый паддинг + slot со сдвигом; n = k ⇒ окно = slot k p ([CoverageReading.lean:741](Hagi/Theory/CoverageReading.lean), [CoverageReading.lean:746](Hagi/Theory/CoverageReading.lean), [CoverageReading.lean:754](Hagi/Theory/CoverageReading.lean), [CoverageReading.lean:763](Hagi/Theory/CoverageReading.lean)). — `padSlot`, `padSlot_tail`, `padSlot_last`, `padSlot_full`

- утверждения про начала окон, с порядком слотов не пересекаются; инвариант только порядка (смежность цели — не Lean-утверждение). — `covStarts`

Код: h = h + relu(a@W1+b1)@Wo, Wo = 0 (lm.py:581-601), _maybe_grow (unified.py:383-440), _certified_finite_step (lm.py:826).

- trunk ++ [identity-блок] = старый trunk ⇒ те же логиты (шаг 0). Также: zero_init_identity ([NonlinearStep0.lean:104](Hagi/Core/NonlinearStep0.lean)), adapter_neutral_B ([AdapterGrowth.lean:101](Hagi/Theory/AdapterGrowth.lean)) ([FunctionPreservingGrowth.lean:136](Hagi/Theory/FunctionPreservingGrowth.lean), [FunctionPreservingGrowth.lean:165](Hagi/Theory/FunctionPreservingGrowth.lean), [FunctionPreservingGrowth.lean:175](Hagi/Theory/FunctionPreservingGrowth.lean), [FunctionPreservingGrowth.lean:199](Hagi/Theory/FunctionPreservingGrowth.lean)). — `identityBlock`, `trunk_function_preserving`, `lmLogits_grow_identity` (→ lmLogits [LMCompose.lean:214](Hagi/Model/LMCompose.lean)), `function_preserving_growth`
- h0 (старт = fOld) + h1 (каждый шаг obj' ≤ obj − drop) ⇒ obj n ≤ fOld − Σ drop ([FunctionPreservingGrowth.lean:287](Hagi/Theory/FunctionPreservingGrowth.lean), [FunctionPreservingGrowth.lean:302](Hagi/Theory/FunctionPreservingGrowth.lean), [FunctionPreservingGrowth.lean:317](Hagi/Theory/FunctionPreservingGrowth.lean)). — `warmup_telescope`, `warmup_safe`, `warmup_strict`
- без h1 один шаг растёт obj (негатив) ([FunctionPreservingGrowth.lean:334](Hagi/Theory/FunctionPreservingGrowth.lean)). — `uncertified_step_can_worsen`
- + rollback-гейт (guardedStep [RollbackGate.lean:86](Hagi/Theory/RollbackGate.lean)): при любом вердикте obj ≤ fOld ([FunctionPreservingGrowth.lean:351](Hagi/Theory/FunctionPreservingGrowth.lean), [FunctionPreservingGrowth.lean:370](Hagi/Theory/FunctionPreservingGrowth.lean)). — `post_warmup_growth_safe`, `post_warmup_growth_safe_of_certified`
- контракт COMMIT (drop > 1e-12 ∧ obj' ≤ obj − drop) ∨ HOLD ⇒ h1 ⇒ warmup_safe и rollback-композиция ([FunctionPreservingGrowth.lean:394](Hagi/Theory/FunctionPreservingGrowth.lean), [FunctionPreservingGrowth.lean:401](Hagi/Theory/FunctionPreservingGrowth.lean), [FunctionPreservingGrowth.lean:409](Hagi/Theory/FunctionPreservingGrowth.lean), [FunctionPreservingGrowth.lean:425](Hagi/Theory/FunctionPreservingGrowth.lean), [FunctionPreservingGrowth.lean:436](Hagi/Theory/FunctionPreservingGrowth.lean)). — `stepEps`, `CertifiedFiniteStep`, `warmup_h1_of_certified_steps`, `warmup_safe_of_certified_steps`, `post_warmup_growth_safe_of_certified_steps`
- негативы: растущий шаг не проходит контракт; drop на batch ≠ drop на другом functional ([FunctionPreservingGrowth.lean:449](Hagi/Theory/FunctionPreservingGrowth.lean), [FunctionPreservingGrowth.lean:463](Hagi/Theory/FunctionPreservingGrowth.lean)). — `uncertified_step_not_certified`, `batch_drop_not_global`
- range-лемма о логитах (lse_shift_upper [PoEBound.lean:161](Hagi/Energy/PoEBound.lean)) не зависит от носителя ⇒ шаг certified при range ≤ r ([FunctionPreservingGrowth.lean:490](Hagi/Theory/FunctionPreservingGrowth.lean), [FunctionPreservingGrowth.lean:506](Hagi/Theory/FunctionPreservingGrowth.lean), [FunctionPreservingGrowth.lean:520](Hagi/Theory/FunctionPreservingGrowth.lean), [FunctionPreservingGrowth.lean:535](Hagi/Theory/FunctionPreservingGrowth.lean)). — `certified_step_block_of_range`, `block_step_certified_of_range_bound`, `block_step_commit_of_range_bound`, `block_range_bound_violated_not_certified`
- линейный по η шаг: drop_max = 2a²/R² при η* = −4a/R²; a < 0 ∧ 2a²/R² > stepEps ⇒ COMMIT и CE < fOld; a = 0 ⇒ drop ≤ 0 ([FunctionPreservingGrowth.lean:578](Hagi/Theory/FunctionPreservingGrowth.lean), [FunctionPreservingGrowth.lean:583](Hagi/Theory/FunctionPreservingGrowth.lean), [FunctionPreservingGrowth.lean:589](Hagi/Theory/FunctionPreservingGrowth.lean), [FunctionPreservingGrowth.lean:596](Hagi/Theory/FunctionPreservingGrowth.lean), [FunctionPreservingGrowth.lean:619](Hagi/Theory/FunctionPreservingGrowth.lean), [FunctionPreservingGrowth.lean:640](Hagi/Theory/FunctionPreservingGrowth.lean), [FunctionPreservingGrowth.lean:675](Hagi/Theory/FunctionPreservingGrowth.lean), [FunctionPreservingGrowth.lean:628](Hagi/Theory/FunctionPreservingGrowth.lean)). — `linDrop`, `useful_first_step`, `useful_first_step_pos`, `useful_eta_le`, `exists_useful_eta`, `first_step_useful_certified`, `first_step_strict_improves`, `no_signal_no_drop`
- ∇(CE∘L) = Jᵀ∇CE; Adam-first g ≠ 0 ⇒ a < 0 ⇒ COMMIT на линейном носителе ([FunctionPreservingGrowth.lean:712](Hagi/Theory/FunctionPreservingGrowth.lean), [FunctionPreservingGrowth.lean:720](Hagi/Theory/FunctionPreservingGrowth.lean), [FunctionPreservingGrowth.lean:745](Hagi/Theory/FunctionPreservingGrowth.lean)). — `chainGrad`, `chain_linear`, `useful_of_adam_first`
- fderiv(d) = −c < 0 ⇒ ∃ η > 0 строгого убывания (fderiv_ceOneHot_comp_apply [CEGradient.lean:170](Hagi/Model/CEGradient.lean); smax_pos [PoEBound.lean:101](Hagi/Energy/PoEBound.lean), softDef_sum_one [InfoCore.lean:114](Hagi/Math/Info/InfoCore.lean)); Adam-first по b1 relu-блоку вне kink — без certified-величины drop ([FunctionPreservingGrowth.lean:809](Hagi/Theory/FunctionPreservingGrowth.lean), [FunctionPreservingGrowth.lean:864](Hagi/Theory/FunctionPreservingGrowth.lean), [FunctionPreservingGrowth.lean:892](Hagi/Theory/FunctionPreservingGrowth.lean), [FunctionPreservingGrowth.lean:896](Hagi/Theory/FunctionPreservingGrowth.lean), [FunctionPreservingGrowth.lean:913](Hagi/Theory/FunctionPreservingGrowth.lean), [FunctionPreservingGrowth.lean:925](Hagi/Theory/FunctionPreservingGrowth.lean), [FunctionPreservingGrowth.lean:899](Hagi/Theory/FunctionPreservingGrowth.lean), [FunctionPreservingGrowth.lean:936](Hagi/Theory/FunctionPreservingGrowth.lean), [FunctionPreservingGrowth.lean:981](Hagi/Theory/FunctionPreservingGrowth.lean)). — `useful_step_of_fderiv`, `useful_of_adam_first_fderiv`, `reluL`, `reluMask`, `reluJacLin`, `reluJac`, `hasFDerivAt_relu`, `hasFDerivAt_reluL`, `useful_of_adam_first_relu`

- Не доказано: глобальная достижимость «выразительный блок ⇒ drop ≥ δ»; certified drop для нелинейного носителя b1 и W1; в коде warm-up — голый Adam (unified.py:423-433), h1 условен; L-smooth блока; holdout-гейт — измерение; унификации depth- и width-роста нет.

Слой W1 — матрица с индексами ι × δ, один вход x — вектор на δ, pre-activation (w1Pre x W1) i = Σ_j W1 i j · x j. Код: _block_add lm.py:586, lm.py:594.

- w1L W1 b wo x = reluL (W1ᵀx) b wo; W1 ↦ W1ᵀx непрерывно линейно; якобиан (J·Δ) v = Σ_i mask(i)·(Δᵀx)(i)·wo(i)·v; (J v)(i,j) = mask(i)·wo(i)·v·x(j) ([FirstLayerGrad.lean:49](Hagi/Theory/FirstLayerGrad.lean), [FirstLayerGrad.lean:54](Hagi/Theory/FirstLayerGrad.lean), [FirstLayerGrad.lean:59](Hagi/Theory/FirstLayerGrad.lean), [FirstLayerGrad.lean:72](Hagi/Theory/FirstLayerGrad.lean), [FirstLayerGrad.lean:77](Hagi/Theory/FirstLayerGrad.lean), [FirstLayerGrad.lean:114](Hagi/Theory/FirstLayerGrad.lean)). — `w1Pre`, `w1L`, `w1PreCLM`, `w1Jac`, `w1Jac_apply`, `w1Entry`
- вне kink (w1Pre x W1 i + b(i) ≠ 0) w1L · b wo x дифференцируема по матрице, производная w1Jac ([FirstLayerGrad.lean:87](Hagi/Theory/FirstLayerGrad.lean)). — `hasFDerivAt_w1L`
- chainGrad w1Entry p y (i,j) = g(i) · x(j), g(i) = Σ_v (y(v) − p(v))·mask(i)·wo(i,v) ([FirstLayerGrad.lean:123](Hagi/Theory/FirstLayerGrad.lean)). — `w1_grad_rank_one`
- ⟨p − y, J·Δ⟩ = −Σ_{ij} (g(i) · x(j))·Δ(i,j) ([FirstLayerGrad.lean:140](Hagi/Theory/FirstLayerGrad.lean)). — `w1_directional_derivative`
- вне kink, g ≠ 0 ⇒ ∃ η > 0, CE_t (w1L (W1 + η•d)) < CE_t (w1L W1) ([FirstLayerGrad.lean:167](Hagi/Theory/FirstLayerGrad.lean)). — `useful_of_adam_first_w1`
- ΔW1 = (c/Σx²)•(u ⊗ x) для одного входа равно сдвигу bias b + c • u ([FirstLayerGrad.lean:188](Hagi/Theory/FirstLayerGrad.lean)). — `w1_rank_one_step_eq_bias`

- Не доказано: certified-величина drop по W1 в этом файле (закрыт внутри области активации, [FirstLayerLip.lean:339](Hagi/Theory/FirstLayerLip.lean)/:392); оптимум ΔW1 по норме Фробениуса; kink вне носителя. — `w1CE_drop_of_step, w1CE_optimal_step_drop`

Батч x : τ → δ → ℝ, batchGrad g x i j = Σ_t g t i · x t j, fdot G Δ = Σ_{ij} G i j·Δ i j, frobSq A = Σ_{ij} A i j². Код: W1 -= (cos_lr · 0.7) · newton_schulz_orthogonalize(m1, iters=3) core.py:1755; лосс — среднее CE по батчу (lm.py:688).

- носители: батч-градиент, спаривание, квадрат нормы, u ⊗ v, Gᵀ u ([BatchRankOne.lean:48](Hagi/Theory/BatchRankOne.lean), [BatchRankOne.lean:52](Hagi/Theory/BatchRankOne.lean), [BatchRankOne.lean:55](Hagi/Theory/BatchRankOne.lean), [BatchRankOne.lean:58](Hagi/Theory/BatchRankOne.lean), [BatchRankOne.lean:166](Hagi/Theory/BatchRankOne.lean), [BatchRankOne.lean:170](Hagi/Theory/BatchRankOne.lean)). — `batchGrad`, `fdot`, `frobSq`, `rowGrad`, `r1`, `colComb`
- Σ_t⟨p_t − y_t, J_t·Δ⟩ = −Σ_{ij} (batchGrad g x i j)·Δ(i,j) ([BatchRankOne.lean:65](Hagi/Theory/BatchRankOne.lean)). — `batch_directional_derivative`
- Коши–Шварц: ⟨G,Δ⟩² ≤ ‖G‖²_F·‖Δ‖²_F ([BatchRankOne.lean:93](Hagi/Theory/BatchRankOne.lean), [BatchRankOne.lean:99](Hagi/Theory/BatchRankOne.lean), [BatchRankOne.lean:107](Hagi/Theory/BatchRankOne.lean), [BatchRankOne.lean:114](Hagi/Theory/BatchRankOne.lean)). — `frobSq_nonneg`, `fdot_sq_le`, `frob_inner_abs_le`, `frob_inner_le`
- frobSq Δ ≤ R² ⇒ −R·‖G‖_F ≤ ⟨G, Δ⟩ ([BatchRankOne.lean:120](Hagi/Theory/BatchRankOne.lean)). — `frob_step_le`
- G ≠ 0 ⇒ Δ = −(R/‖G‖_F)•G допустим и ⟨G, Δ⟩ = −R·‖G‖_F — SGD-направление оптимально в шаре Фробениуса ([BatchRankOne.lean:136](Hagi/Theory/BatchRankOne.lean)). — `sgd_step_attains`
- ⟨G, u ⊗ v⟩ = ⟨v, Gᵀu⟩ ([BatchRankOne.lean:176](Hagi/Theory/BatchRankOne.lean)). — `rank_one_inner`
- ⟨G, u ⊗ v⟩ ≤ ‖v‖·‖Gᵀu‖ и ‖Gᵀu‖² ≤ ‖u‖²·‖G‖²_F ([BatchRankOne.lean:184](Hagi/Theory/BatchRankOne.lean)). — `rank_one_le`
- Gᵀu ≠ 0 ⇒ v = Gᵀu/‖Gᵀu‖ даёт ⟨G, u ⊗ v⟩ = ‖Gᵀu‖ ([BatchRankOne.lean:209](Hagi/Theory/BatchRankOne.lean)). — `rank_one_best_v`

- Батч здесь — сумма по τ без деления на размер. Спектральный аналог T2 (max ⟨G, Δ⟩ при ‖Δ‖_2 ≤ 1 равен σ_max(G)) — MuonSpectral; в репо есть только диагональное ядро и оценка спектральной нормы через фробениусову. Гладкость батча — лемма спуска ([FirstLayerLipBatch.lean:113](Hagi/Theory/FirstLayerLipBatch.lean)). — `muon_alignment_optimal, spectral_norm_le_frobenius_norm, w1BatchCE_descent_lemma`

Квадратный слой, smax G = наибольшее сингулярное число, норма — операторная l2.

- Frobenius-спаривание; rank-one u ⊗ v; наибольшее сингулярное число; σ_max ≥ 0 (fdot из [MuonSpectral.lean:46](Hagi/Theory/MuonSpectral.lean)) ([MuonSpectral.lean:46](Hagi/Theory/MuonSpectral.lean), [MuonSpectral.lean:49](Hagi/Theory/MuonSpectral.lean), [MuonSpectral.lean:53](Hagi/Theory/MuonSpectral.lean), [MuonSpectral.lean:58](Hagi/Theory/MuonSpectral.lean), [MuonSpectral.lean:61](Hagi/Theory/MuonSpectral.lean)). — `fdot`, `r1`, `smax`, `Unit`, `smax_nonneg`
- ‖M v‖² = Σ_i v(i)·(Mᵀ(M v))(i); ортогональная M сохраняет норму; явный SVD G = U·Σ·Vᵀ ([MuonSpectral.lean:69](Hagi/Theory/MuonSpectral.lean), [MuonSpectral.lean:89](Hagi/Theory/MuonSpectral.lean), [MuonSpectral.lean:95](Hagi/Theory/MuonSpectral.lean)). — `sum_sq_mulVec`, `ortho_preserves_sq`, `smax_svd`
- ⟨G, u ⊗ v⟩ = Σ_i u(i)·(G v)(i) ([MuonSpectral.lean:81](Hagi/Theory/MuonSpectral.lean)). — `rank_one_inner`
- ‖G v‖² ≤ σ_max(G)²·‖v‖² ([MuonSpectral.lean:118](Hagi/Theory/MuonSpectral.lean)). — `rank_one_norm_bound`
- единичные u, v ⇒ ⟨G, u ⊗ v⟩ ≤ σ_max(G) ([MuonSpectral.lean:156](Hagi/Theory/MuonSpectral.lean)). — `rank_one_inner_le`
- единичные u, v ⇒ ‖u ⊗ v‖₂ = 1 ([MuonSpectral.lean:179](Hagi/Theory/MuonSpectral.lean)). — `rank_one_spectral_norm`
- топ-пара (u₁, v₁) единична и ⟨G, u₁ ⊗ v₁⟩ = σ_max(G) ([MuonSpectral.lean:231](Hagi/Theory/MuonSpectral.lean)). — `rank_one_attains`
- всякий rank-one шаг с единичными u, v имеет норму 1 и ⟨G, Δ⟩ ≤ σ_max(G); граница достигается ([MuonSpectral.lean:289](Hagi/Theory/MuonSpectral.lean)). — `rank_one_spectral_step_optimal`
- YᵀY = 1 ⇒ ‖Y X‖₂ = ‖X‖₂; ‖diag σ‖₂ = max_i |σ(i)| ([MuonSpectral.lean:297](Hagi/Theory/MuonSpectral.lean), [MuonSpectral.lean:306](Hagi/Theory/MuonSpectral.lean), [MuonSpectral.lean:327](Hagi/Theory/MuonSpectral.lean)). — `l2_opNorm_mul_orth`, `l2_opNorm_diagonal_abs`, `l2_opNorm_diagonal_nonneg`
- smax G = ‖G‖₂ ([MuonSpectral.lean:333](Hagi/Theory/MuonSpectral.lean)). — `smax_eq_opNorm`
- σ_max(G) ≤ ‖G‖_F ([MuonSpectral.lean:354](Hagi/Theory/MuonSpectral.lean)). — `smax_le_frobenius`
- ‖G v‖₂ ≤ σ_max(G)·‖v‖₂ в EuclideanSpace ([MuonSpectral.lean:383](Hagi/Theory/MuonSpectral.lean)). — `opNorm_mulVec_le`

- Доказан rank-one срез спектрального оптимума. Полный шаг Muon (max ⟨G, Δ⟩ по шару ‖Δ‖₂ ≤ 1 равен σ_max) требует дуальности спектральной/ядерной норм — в пине Mathlib её нет.

Изометрия Δ означает ΔᵀΔ = 1, ssum G = Σ_i σ i (ядерная норма). Идея: ⟨G, Δ⟩ = Σ_i σ i·(UᵀΔV) i i, Q = UᵀΔV — изометрия, Q i i ≤ 1.

- носители ([MuonIsometry.lean:50](Hagi/Theory/MuonIsometry.lean), [MuonIsometry.lean:53](Hagi/Theory/MuonIsometry.lean), [MuonIsometry.lean:56](Hagi/Theory/MuonIsometry.lean), [MuonIsometry.lean:59](Hagi/Theory/MuonIsometry.lean)). — `Isometry`, `ssum`, `ssum_nonneg`, `ssum_eq`
- QᵀQ = 1 ⇒ Q(i,i) ≤ 1 ([MuonIsometry.lean:65](Hagi/Theory/MuonIsometry.lean)). — `isometry_diag_le_one`
- ⟨G, Δ⟩ = tr(GᵀΔ) = Σ_i σ(i)·(UᵀΔV)(i,i) для G = U·Σ·Vᵀ ([MuonIsometry.lean:85](Hagi/Theory/MuonIsometry.lean), [MuonIsometry.lean:93](Hagi/Theory/MuonIsometry.lean)). — `fdot_eq_trace`, `inner_eq_sigma_weighted_diag`
- UᵀΔV — изометрия ([MuonIsometry.lean:115](Hagi/Theory/MuonIsometry.lean)). — `isometry_conj`
- ΔᵀΔ = 1 ⇒ ⟨G, Δ⟩ ≤ ssum G ([MuonIsometry.lean:128](Hagi/Theory/MuonIsometry.lean)). — `isometry_inner_le_ssum`
- U Vᵀ — изометрия и ⟨G, U Vᵀ⟩ = ssum G ([MuonIsometry.lean:146](Hagi/Theory/MuonIsometry.lean), [MuonIsometry.lean:156](Hagi/Theory/MuonIsometry.lean)). — `uv_transpose_isometry`, `uv_transpose_attains_ssum`
- max по изометриям ⟨G, Δ⟩ = ssum G, оптимум U Vᵀ ([MuonIsometry.lean:175](Hagi/Theory/MuonIsometry.lean)). — `muon_step_optimal_in_isometry_group`

- Максимум доказан на группе изометрий (квадратный вещественный слой), не на всём шаре ‖Δ‖₂ ≤ 1. Формула «идеальный Newton–Schulz = U Vᵀ» не формализована; связь с обновлением слоя W1 — см. MuonDescentW1Rect.

Y = ns_step X = (1/2)·X(3I − XᵀX): σ ← ns_p σ = σ(3 − σ²)/2, дефект d = 1 − σ сжимается как d ← d²(3 − d)/2. Код: X = 0.5 · (3.0 · I_m - X @ X.T) @ X core.py:1363, нормировка Frobenius core.py:1353, iters=3 core.py:1755.

- шаг t(3 − t²)/2; k-я итерация; матричный шаг ([NewtonSchulzSigma.lean:42](Hagi/Theory/NewtonSchulzSigma.lean), [NewtonSchulzSigma.lean:45](Hagi/Theory/NewtonSchulzSigma.lean), [NewtonSchulzSigma.lean:148](Hagi/Theory/NewtonSchulzSigma.lean)). — `ns_p`, `ns_seq`, `ns_step`
- 0 ≤ t ≤ 1 ⇒ t ≤ ns_p(t) ≤ 1 ([NewtonSchulzSigma.lean:51](Hagi/Theory/NewtonSchulzSigma.lean)). — `ns_quadratic_invariant`
- 0 ≤ t ≤ 1 ⇒ t ≤ ns_seq k t ≤ 1 ([NewtonSchulzSigma.lean:62](Hagi/Theory/NewtonSchulzSigma.lean)). — `ns_seq_bounds`
- t ≤ 1 ⇒ 1 − ns_p(t) ≤ (3/2)·(1 − t)² ([NewtonSchulzSigma.lean:73](Hagi/Theory/NewtonSchulzSigma.lean)). — `ns_defect_contraction`
- 0 ≤ d₀ ≤ 1/2 ⇒ 1 − ns_seq k (1 − d₀) ≤ (2/3)·(3/4)^(2^k) ([NewtonSchulzSigma.lean:83](Hagi/Theory/NewtonSchulzSigma.lean)). — `ns_defect_bound`
- монотонность на [0, 1] ([NewtonSchulzSigma.lean:105](Hagi/Theory/NewtonSchulzSigma.lean), [NewtonSchulzSigma.lean:115](Hagi/Theory/NewtonSchulzSigma.lean)). — `ns_p_mono`, `ns_seq_mono`
- 1/2 ≤ σ₀ ≤ 1 ⇒ 39/40 ≤ ns_seq 3 σ₀ ([NewtonSchulzSigma.lean:126](Hagi/Theory/NewtonSchulzSigma.lean)). — `ns_sigma_min_three`
- XᵀX v = μ•v ⇒ (YᵀY) v = (μ·((3 − μ)/2)²)•v ([NewtonSchulzSigma.lean:152](Hagi/Theory/NewtonSchulzSigma.lean), [NewtonSchulzSigma.lean:163](Hagi/Theory/NewtonSchulzSigma.lean)). — `ns_shift_mulVec`, `ns_step_eigenvalue`
- XᵀX v = σ²•v ⇒ (YᵀY) v = (ns_p σ)²•v ([NewtonSchulzSigma.lean:200](Hagi/Theory/NewtonSchulzSigma.lean)). — `ns_step_eigenvalue_sigma`

- σ₀ ≥ 1/2 — гипотеза (после Frobenius-нормировки доказано лишь σ₀ ≤ 1); при σ₀ < 1/2 три итерации сингулярные числа не поднимают. Мост к ⟨G, Δ_k⟩ — через MuonAlignment, не через σ_min.

Шаг кода — правое умножение на симметричный множитель, поэтому X_k = U·diag(ns_seq k ∘ σ)·Vᵀ и ⟨G, X_k⟩ = Σ_i σ i·ns_seq k (σ i). Заменяет ложный в общем виде мост «σ_min(Δ) ≥ 1 − ε ⇒ ⟨G, Δ⟩ ≥ (1 − ε)·ssum G» (поворот на 90° даёт ⟨G, Δ⟩ = 0).

- X = U·diag τ·Vᵀ, UᵀU = VᵀV = 1 ⇒ ns_step X = U·diag (ns_p∘τ)·Vᵀ ([MuonAlignment.lean:45](Hagi/Theory/MuonAlignment.lean)). — `ns_step_svd`
- k итераций шага кода ns_step^[k] X ([MuonAlignment.lean:86](Hagi/Theory/MuonAlignment.lean)). — `ns_iter`
- G = U·diag σ·Vᵀ ⇒ ns_iter k G = U·diag (ns_seq k∘σ)·Vᵀ ([MuonAlignment.lean:91](Hagi/Theory/MuonAlignment.lean)). — `ns_iter_svd`
- ⟨G, ns_iter k G⟩ = Σ_i σ(i)·ns_seq k (σ(i)) ([MuonAlignment.lean:104](Hagi/Theory/MuonAlignment.lean)). — `muon_alignment_exact`
- носитель {i | 1/2 ≤ σ(i) ≤ 1} ([MuonAlignment.lean:125](Hagi/Theory/MuonAlignment.lean)). — `kept`
- σ(i) ≤ 1 для всех i ⇒ (39/40)·Σ_{i∈kept} σ(i) ≤ ⟨G, ns_iter 3 G⟩ ([MuonAlignment.lean:131](Hagi/Theory/MuonAlignment.lean)). — `muon_near_optimal`
- σ(i) ≤ 1 для всех i ⇒ ⟨G, G⟩ ≤ ⟨G, ns_iter k G⟩ ([MuonAlignment.lean:162](Hagi/Theory/MuonAlignment.lean)). — `muon_alignment_ge_gradient`

- Для нормированного градиента гипотеза σ i ≤ 1 снята (доказана в MuonDescent). Учтена только масса σ ≥ 1/2; её доля — величина данных. Носитель — квадратный вещественный G; прямоугольный — MuonWide. — `normed_sigma_le_one`

Ĝ = G/‖G‖_F. Код: G / (G.norm + eps) core.py:1353, итерация core.py:1363, обновление core.py:1755.

- smax (c • G) = |c|·smax G ([MuonDescent.lean:105](Hagi/Theory/MuonDescent.lean)). — `smax_smul`
- σ(i) ≤ smax G ([MuonDescent.lean:115](Hagi/Theory/MuonDescent.lean)). — `sigma_le_smax`
- G ≠ 0 ⇒ σ(i) (G/‖G‖_F) ≤ 1 для всех i ([MuonDescent.lean:122](Hagi/Theory/MuonDescent.lean)). — `normed_sigma_le_one`
- G ≠ 0 ⇒ 1 ≤ ⟨Ĝ, ns_iter k Ĝ⟩ ∧ ‖G‖_F ≤ ⟨G, ns_iter k Ĝ⟩ ([MuonDescent.lean:136](Hagi/Theory/MuonDescent.lean)). — `muon_step_inner_ge_frob`
- G ≠ 0 ⇒ (39/40)·Σ_{kept(Ĝ)} σ ≤ ⟨Ĝ, ns_iter 3 Ĝ⟩ ([MuonDescent.lean:156](Hagi/Theory/MuonDescent.lean)). — `normed_near_optimal`
- HasFDerivAt f φ x, φ(d) < 0 ⇒ ∃ η > 0, f(x + η•d) < f(x) ([MuonDescent.lean:164](Hagi/Theory/MuonDescent.lean)). — `useful_of_neg_fderiv`
- HasFDerivAt f φ W, φ(Δ) = ⟨g, Δ⟩ для всех Δ, g ≠ 0 ⇒ ∃ η > 0, f(W − η•ns_iter k Ĝ) < f(W) ([MuonDescent.lean:176](Hagi/Theory/MuonDescent.lean)). — `muon_step_useful`
- G ≠ 0 ⇒ ‖G‖_F ≤ ⟨G, ns_iter k Ĝ⟩ ∧ ‖G‖_F ≤ ⟨G, sign G⟩ ([MuonDescent.lean:196](Hagi/Theory/MuonDescent.lean)). — `muon_vs_sign_first_order`

- спектральная норма равна наибольшему сингулярному значению (комплексный случай, [MatrixNormRelations.lean:328](Hagi/External/Flywheel/MatrixNormRelations.lean)). Существование η локальное (без величины шага); η = cos_lr·0.7, momentum-буфер m1, липшицева оценка и сходимость — вне теории. Сравнение «на единицу нормы шага» Muon vs sign не доказано. Связь дифференциала φ Δ = ⟨g, Δ⟩ для слоя W1 — MuonDescentW1. — `spectral_norm_eq_max_singularValue`

Носитель — функциональный n → n → ℝ, f = CE_t ∘ w1L.

- ⟨−A, Δ⟩ = −Σ A(i,j)·Δ(i,j) ([MuonDescentW1.lean:56](Hagi/Theory/MuonDescentW1.lean)). — `fdot_neg_of`
- вне kink: f'(W1)[Δ] = ⟨G, Δ⟩, G = −(g ⊗ x) ([MuonDescentW1.lean:65](Hagi/Theory/MuonDescentW1.lean)). — `w1_fderiv_apply`
- g ≠ 0, x ≠ 0 ⇒ G ≠ 0 ([MuonDescentW1.lean:79](Hagi/Theory/MuonDescentW1.lean)). — `w1Grad_ne`
- вне kink, g ≠ 0, x ≠ 0 ⇒ ∃ η > 0, CE_t (w1L (W1 − η·ns_iter k Ĝ)) < CE_t (w1L W1) ([MuonDescentW1.lean:104](Hagi/Theory/MuonDescentW1.lean)). — `muon_step_useful_w1`
- по батчу: f'(W1)[Δ] = ⟨G, Δ⟩, G = −Σ_t g_t ⊗ x_t ([MuonDescentW1.lean:156](Hagi/Theory/MuonDescentW1.lean)). — `w1Batch_fderiv_apply`
- вне kink, G ≠ 0 ⇒ ∃ η > 0, сумма CE по батчу строго убывает вдоль W1 − η·ns_iter k Ĝ ([MuonDescentW1.lean:193](Hagi/Theory/MuonDescentW1.lean)). — `muon_step_useful_w1_batch`

- Ни в одной теореме файла нет посылки «дифференциал равен спариванию». В батче G ≠ 0 — посылка; доказано для суммы CE (mean отличается положительным множителем). Прямоугольный слой — MuonDescentW1Rect.

Итог: для слоя W1 : ι → δ → ℝ любой формы, вне kink, G ≠ 0, любого k шаг кода W1 − η·wide_iter k Ĝ строго спускает CE (один вход и сумма по батчу). Шаг — wide_iter k Ĝ (MuonWide) на матрицах ι × δ. — `muon_step_useful_w1_rect', muon_step_useful_w1_rect_batch'`

- G = −(g ⊗ x) на Matrix ι δ ℝ ([MuonDescentW1Rect.lean:47](Hagi/Theory/MuonDescentW1Rect.lean)). — `w1GradR`
- ⟨−A, Δ⟩ = −Σ A(i,j)·Δ(i,j) ([MuonDescentW1Rect.lean:55](Hagi/Theory/MuonDescentW1Rect.lean)). — `fdot_wide_neg_of`
- вне kink: f'(W1)[Δ] = ⟨G, Δ⟩, G = −(g ⊗ x), f = CE_t ∘ w1L ([MuonDescentW1Rect.lean:63](Hagi/Theory/MuonDescentW1Rect.lean)). — `w1_fderiv_apply_R`
- g ≠ 0, x ≠ 0 ⇒ G ≠ 0 ([MuonDescentW1Rect.lean:77](Hagi/Theory/MuonDescentW1Rect.lean)). — `w1GradR_ne`
- d = wide_iter k Ĝ как элемент носителя ι → δ → ℝ ([MuonDescentW1Rect.lean:100](Hagi/Theory/MuonDescentW1Rect.lean)). — `w1StepR`
- G ≠ 0, card ι ≤ card δ ⇒ 0 < ⟨G, wide_iter k Ĝ⟩ ([MuonDescentW1Rect.lean:105](Hagi/Theory/MuonDescentW1Rect.lean)). — `fdot_wide_w1StepR_pos`
- ядро: f'(W1)[Δ] = ⟨G, Δ⟩, G ≠ 0, card ι ≤ card δ ⇒ ∃ η > 0, f(W1 − η·d) < f(W1) ([MuonDescentW1Rect.lean:113](Hagi/Theory/MuonDescentW1Rect.lean)). — `muon_step_rect_of_fderiv`
- вне kink, g ≠ 0, x ≠ 0, card ι ≤ card δ ⇒ ∃ η > 0, CE_t (w1L (W1 − η·wide_iter k Ĝ)) < CE_t (w1L W1) ([MuonDescentW1Rect.lean:134](Hagi/Theory/MuonDescentW1Rect.lean)). — `muon_step_useful_w1_rect`
- батч-лосс и G = −Σ_t g_t ⊗ x_t на Matrix ι δ ℝ ([MuonDescentW1Rect.lean:154](Hagi/Theory/MuonDescentW1Rect.lean)/:158). — `w1BatchObjR`, `w1BatchGradR`
- по батчу: f'(W1)[Δ] = ⟨G, Δ⟩, G = −Σ_t g_t ⊗ x_t ([MuonDescentW1Rect.lean:166](Hagi/Theory/MuonDescentW1Rect.lean)). — `w1Batch_fderiv_apply_R`
- вне kink, G ≠ 0, card ι ≤ card δ ⇒ ∃ η > 0, сумма CE по батчу строго убывает вдоль W1 − η·wide_iter k Ĝ ([MuonDescentW1Rect.lean:203](Hagi/Theory/MuonDescentW1Rect.lean)). — `muon_step_useful_w1_rect_batch`
- ⟨Gᵀ, Hᵀ⟩ = ⟨G, H⟩ ([MuonDescentW1Rect.lean:248](Hagi/Theory/MuonDescentW1Rect.lean)). — `fdot_transpose`
- ‖Gᵀ‖_F = ‖G‖_F; wnormed Gᵀ = (wnormed G)ᵀ ([MuonDescentW1Rect.lean:256](Hagi/Theory/MuonDescentW1Rect.lean)/:264). — `wfrobSq_transpose`, `wnormed_transpose`
- высокий G (card n ≤ card m), G ≠ 0 ⇒ ‖G‖_F ≤ ⟨G, wide_iter k Ĝ⟩ ([MuonDescentW1Rect.lean:276](Hagi/Theory/MuonDescentW1Rect.lean)). — `tall_alignment_ge_gradient`
- G любой формы, G ≠ 0 ⇒ ‖G‖_F ≤ ⟨G, wide_iter k Ĝ⟩ ([MuonDescentW1Rect.lean:300](Hagi/Theory/MuonDescentW1Rect.lean)). — `alignment_ge_gradient_any`
- G ≠ 0 ⇒ 0 < ⟨G, wide_iter k Ĝ⟩ (без посылки размерности) ([MuonDescentW1Rect.lean:314](Hagi/Theory/MuonDescentW1Rect.lean)). — `fdot_wide_w1StepR_pos'`
- шаг теоремы = вывод кода code_ns (core.py:1358–1361 транспонирует) ([MuonDescentW1Rect.lean:321](Hagi/Theory/MuonDescentW1Rect.lean)). — `w1StepR_eq_code_ns`
- ядро без посылки размерности: f'(W1)[Δ] = ⟨G, Δ⟩, G ≠ 0 ⇒ ∃ η > 0, f (W1 − η·d) < f W1 ([MuonDescentW1Rect.lean:328](Hagi/Theory/MuonDescentW1Rect.lean)). — `muon_step_rect_of_fderiv'`
- вне kink, g ≠ 0, x ≠ 0, слой любой формы ⇒ ∃ η > 0, CE_t строго убывает вдоль W1 − η·wide_iter k Ĝ ([MuonDescentW1Rect.lean:348](Hagi/Theory/MuonDescentW1Rect.lean)). — `muon_step_useful_w1_rect'`
- вне kink, G ≠ 0, слой любой формы ⇒ ∃ η > 0, сумма CE по батчу строго убывает ([MuonDescentW1Rect.lean:369](Hagi/Theory/MuonDescentW1Rect.lean)). — `muon_step_useful_w1_rect_batch'`

- Версии без штриха сохраняют посылку card ι ≤ card δ; высокий слой сведён к широкой через транспонирование. — `fdot_transpose, wnormed_transpose, wide_iter_transpose`
- В батче G ≠ 0 — посылка; для Muon-шага доказана сумма CE (mean-версия есть только для plain batch-gradient шага, [MomentumAlign.lean:261](Hagi/Theory/MomentumAlign.lean)). Момент m1 — граница через невязку G − m1 ([MomentumAlign.lean:419](Hagi/Theory/MomentumAlign.lean)). Шаг η только существует; momentum m1, iters = 3 — вне теории. Оптимум доказан на строчных изометриях, не на шаре. — `w1MeanCE_optimal_step_drop, w1BatchCE_descent_lemma, w1BatchCE_dir_optimal_step_drop, muon_momentum_bound`

- BitAlloc: unpack ∘ pack = id (5 тритов < 243; int4-пара < 256; [TritCodec.lean:132](Hagi/Theory/TritCodec.lean)); ∃ минимизатор MSE на конечном списке. Родитель pack — trit_roundtrip, tritPack_injective ([TritCodec.lean:117](Hagi/Theory/TritCodec.lean), :132) ([NadyaOptimal.lean:72](Hagi/Theory/NadyaOptimal.lean), [NadyaOptimal.lean:79](Hagi/Theory/NadyaOptimal.lean), [NadyaOptimal.lean:87](Hagi/Theory/NadyaOptimal.lean), [NadyaOptimal.lean:98](Hagi/Theory/NadyaOptimal.lean), [NadyaOptimal.lean:126](Hagi/Theory/NadyaOptimal.lean)). — `trit5_unshift`, `trit5_roundtrip`, `trit5Pack_lt_243`, `int4_roundtrip`, `exists_best_mse_scale`
- HybridMuon: 3/20 ≤ sched ≤ 1, sched 0 = 1, sched T = 3/20, монотонно; ‖шаг Muon‖ ≤ a·c при ‖orth‖ ≤ c ([NadyaOptimal.lean:143](Hagi/Theory/NadyaOptimal.lean), [NadyaOptimal.lean:151](Hagi/Theory/NadyaOptimal.lean), [NadyaOptimal.lean:157](Hagi/Theory/NadyaOptimal.lean), [NadyaOptimal.lean:166](Hagi/Theory/NadyaOptimal.lean), [NadyaOptimal.lean:201](Hagi/Theory/NadyaOptimal.lean)). — `cosine_sched_bounds`, `cosine_sched_start`, `cosine_sched_end`, `cosine_sched_mono`, `muon_step_norm_bound`
- LCB-гейт: paired Hoeffding (holdout_concentration [Statistics.lean:177](Hagi/Theory/Statistics.lean)); P[ложный GROW] ≤ 2·e^(−2k(r/2B)²) при popMean(d) ≤ 0 ([NadyaOptimal.lean:221](Hagi/Theory/NadyaOptimal.lean), [NadyaOptimal.lean:270](Hagi/Theory/NadyaOptimal.lean)). — `paired_mean_dev_bound`, `paired_lcb_false_grow_bound`
- EXACT_BYPASS: q = 1 на носителе p ⇒ ceBits = expLen = entBits = 0 (ce_covered_zero [ExactBypass.lean:70](Hagi/Theory/ExactBypass.lean) ↔ idealLen_self_bounds [ArchiverCodeLength.lean:208](Hagi/Theory/ArchiverCodeLength.lean)) ([NadyaOptimal.lean:294](Hagi/Theory/NadyaOptimal.lean), [NadyaOptimal.lean:304](Hagi/Theory/NadyaOptimal.lean)). — `idealLen_eq_zero_of_prob_one`, `bypass_reaches_compression_limit`

- Уже есть, не дублировано: auto_transfer_gate = warm_better_char ([NegativeTransfer.lean:127](Hagi/Theory/NegativeTransfer.lean)) + auto_transfer_gate_sound ([AutoTransferGate.lean:139](Hagi/Theory/AutoTransferGate.lean)); best-snapshot peeking = holdout_gate_two_way_delta. — `warm_better_char, auto_transfer_gate_sound, holdout_gate_two_way_delta`
- Не формализовано: радиус LCB z·σ̂/√n случаен (в теореме детерминированный r); iid-holdout; list-level _pack_int4; список кандидатов _best_mse_ternary; полярная норма c — гипотеза; momentum/weight decay Muon; float32 ≠ ℝ.

- padding-леммы; rmsnorm gain ×√(d0/d1), eps ×(d0/d1) ⇒ первые d0 координат равны старым точно ([WidthGrowth.lean:42](Hagi/Theory/WidthGrowth.lean), [WidthGrowth.lean:46](Hagi/Theory/WidthGrowth.lean), [WidthGrowth.lean:96](Hagi/Theory/WidthGrowth.lean), [WidthGrowth.lean:125](Hagi/Theory/WidthGrowth.lean), [WidthGrowth.lean:129](Hagi/Theory/WidthGrowth.lean), [WidthGrowth.lean:164](Hagi/Theory/WidthGrowth.lean), [WidthGrowth.lean:171](Hagi/Theory/WidthGrowth.lean), [WidthGrowth.lean:190](Hagi/Theory/WidthGrowth.lean), [WidthGrowth.lean:206](Hagi/Theory/WidthGrowth.lean), [WidthGrowth.lean:210](Hagi/Theory/WidthGrowth.lean), [WidthGrowth.lean:233](Hagi/Theory/WidthGrowth.lean)). — `rmsOut`, `rmsMs_pad`, `rmsnorm_scale_inv`, `padTo`, `sum_pad`, `sum_pad_scale`, `eq_padTo`, `mulvec_rowPad`, `matPadS`, `mulvec_matPadS`, `padTo_castLE`
- rotary: padTo-вектор × padTo-таблицы cos/sin ⇒ старые пары (2i, 2i+1) без изменения, новые — 0 ([WidthGrowth.lean:240](Hagi/Theory/WidthGrowth.lean), [WidthGrowth.lean:244](Hagi/Theory/WidthGrowth.lean), [WidthGrowth.lean:250](Hagi/Theory/WidthGrowth.lean), [WidthGrowth.lean:256](Hagi/Theory/WidthGrowth.lean), [WidthGrowth.lean:266](Hagi/Theory/WidthGrowth.lean)). — `rotIdx`, `rotMate`, `rotV`, `rotV_smul`, `rotary_old_pairs_unchanged`
- (K·Q)/√hd1 = старому при W_q × qScale; композиция: logits_new(padTo v, padTo c) = logits_old(v, c) — width-рост function-preserving (nh = 1) ([WidthGrowth.lean:329](Hagi/Theory/WidthGrowth.lean), [WidthGrowth.lean:359](Hagi/Theory/WidthGrowth.lean), [WidthGrowth.lean:375](Hagi/Theory/WidthGrowth.lean), [WidthGrowth.lean:597](Hagi/Theory/WidthGrowth.lean)). — `attn_score_scale_preserved`, `attn_out_pad`, `h1_pad`, `wlogits_width_preserved`
- носитель: параметры, правило роста (нулевые matPadS-блоки, компенсация нормировок, gain ×√(d0/d1)), одноголовый forward ([WidthGrowth.lean:412](Hagi/Theory/WidthGrowth.lean)[WidthGrowth.lean:548](Hagi/Theory/WidthGrowth.lean), [WidthGrowth.lean:452](Hagi/Theory/WidthGrowth.lean), [WidthGrowth.lean:458](Hagi/Theory/WidthGrowth.lean)–:541, :548). — `WParams`, `qScale`, `WGrowth`, `wX0`, `wN1`, `wQ`, `wK`, `wV`, `wKr`, `wQr`, `wScore`, `wW`, `wAttn`, `wH1`, `wN2`, `wG`, `wU`, `wSw` (`swish` [NormAct.lean:166](Hagi/Model/NormAct.lean)), `wH2`, `wLogits`

- Гипотезы WGrowth: nh > 1, нечётная ширина, клип сигмоиды [−20, 20], пулинг/emb/alibi; float32 ≠ ℝ; с depth-ростом носители разные.

Код: hagi/lm.py:1286-1324 (R, C = kappa(R)*Var).

- точный диапазон направленного логит-смещения (sup' − inf')|[AdaptiveMajorizer.lean:1156](Hagi/Theory/AdaptiveMajorizer.lean), [AdaptiveMajorizer.lean:1165](Hagi/Theory/AdaptiveMajorizer.lean), [AdaptiveMajorizer.lean:1178](Hagi/Theory/AdaptiveMajorizer.lean) (lm.py:1286, :1293). — `ceDispRange`, `ceDispRange_nonneg`, `ce_direction_range`
- ceOneHot_next_le_adaptive_tight (:764) на точном диапазоне|[AdaptiveMajorizer.lean:1202](Hagi/Theory/AdaptiveMajorizer.lean), [AdaptiveMajorizer.lean:1214](Hagi/Theory/AdaptiveMajorizer.lean) (lm.py:1287-1300). — `ceAdaptiveCurvRange`, `ceOneHot_next_le_adaptive_range`
- множитель кода (1/2 ниже 1e-5, иначе kappa(min R 50)); на окне (1e-5, 50] равен точному|[AdaptiveMajorizer.lean:1395](Hagi/Theory/AdaptiveMajorizer.lean), [AdaptiveMajorizer.lean:1413](Hagi/Theory/AdaptiveMajorizer.lean), [AdaptiveMajorizer.lean:1400](Hagi/Theory/AdaptiveMajorizer.lean) (lm.py:1298-1300). — `kappaClamp`, `kappaClamp_eq_kappa`, `ceAdaptiveCurvCode`
- CE после шага ≤ текущего − (eta·A − eta²·C), eta ∈ [0,1], C кода, диапазон в окне (без привязки eta к A/2C)|[AdaptiveMajorizer.lean:1429](Hagi/Theory/AdaptiveMajorizer.lean) (lm.py:1313-1324). — `ce_adaptive_code_drop`
- eta ≥ 0: eta·A − eta²·R²/8 ветки range без unit-cap (ceOneHot_next_le [CEDescent.lean:282](Hagi/Model/CEDescent.lean))|[AdaptiveMajorizer.lean:1453](Hagi/Theory/AdaptiveMajorizer.lean) (lm.py:1314, :1323-1324). — `ce_range_code_drop`
- claim в точке s·A/2C = (2s − s²)·A²/4C ∈ [s², 1]·A²/4C; s = 0.05 → 39/400|[AdaptiveMajorizer.lean:1469](Hagi/Theory/AdaptiveMajorizer.lean), [AdaptiveMajorizer.lean:1481](Hagi/Theory/AdaptiveMajorizer.lean) (—). — `adaptive_claim_scaled`, `adaptive_claim_scaled_bounds`

- Сертификат реального кода — ce_range_code_drop (adaptive-ветка может не браться). Вне окна (1e-5, 50] константа C кода занижена, claim не сертифицирован (код полагается на post-step rollback lm.py:1337-1344); теорема — о точном смещении, код строит majorizer на JVP. — `ce_range_code_drop`

Код: unified.py:408-455 (rollback q.copy_(s0) :450, бюджет 6).

- раунд: принятый шаг = кандидат, откаченный = прежнее значение точно ([RepairForgetting.lean:42](Hagi/Theory/RepairForgetting.lean), [RepairForgetting.lean:46](Hagi/Theory/RepairForgetting.lean), [RepairForgetting.lean:52](Hagi/Theory/RepairForgetting.lean)). — `stepValue`, `stepValue_retrain`, `stepValue_rollback`
- отношение «старт → финал»; #принятых ≤ r ([RepairForgetting.lean:61](Hagi/Theory/RepairForgetting.lean), [RepairForgetting.lean:69](Hagi/Theory/RepairForgetting.lean), [RepairForgetting.lean:93](Hagi/Theory/RepairForgetting.lean)). — `RepairRun`, `acceptedCount`, `accepted_le_budget`
- z ≤ v − tol·(#принятых); gate не растёт, линейная граница, бюджет ([RepairForgetting.lean:78](Hagi/Theory/RepairForgetting.lean), [RepairForgetting.lean:105](Hagi/Theory/RepairForgetting.lean)). — `repair_drop_bound`, `repair_sound`

- Точный мост потока управления. Нет геометрической границы (принимается любое улучшение > 1e-4); gate — выборочная CE, не популяционное забывание; Repair пишет в общий trunk ⇒ клоз (2) мастер-теоремы v3 не инстанцируется ([AdapterGrowth.lean:579](Hagi/Theory/AdapterGrowth.lean), [Continual.lean:145](Hagi/Theory/Continual.lean)). — `master_theorem_v3, adapter_per_task_sound, gpm_multi_zero_forgetting`

- E_p[len], H(p) и CE в битах ([ArchiverCodeLength.lean:35](Hagi/Theory/ArchiverCodeLength.lean), [ArchiverCodeLength.lean:38](Hagi/Theory/ArchiverCodeLength.lean), [ArchiverCodeLength.lean:41](Hagi/Theory/ArchiverCodeLength.lean)). — `expLen`, `entBits`, `ceBits`
- Kraft ⇒ H(p) ≤ E[len]; Kraft из uniquely decodable (ceDef_self_le_of_support [FiniteLogScore.lean:168](Hagi/Probability/FiniteLogScore.lean)) ([ArchiverCodeLength.lean:55](Hagi/Theory/ArchiverCodeLength.lean), [ArchiverCodeLength.lean:106](Hagi/Theory/ArchiverCodeLength.lean)). — `codelength_ge_entropy_of_kraft`, `codelength_ge_entropy_of_uniquelyDecodable`
- len = ⌈−log₂ p̂⌉₊: Kraft, H(p) ≤ E[len] ≤ ceBits + 1 ([ArchiverCodeLength.lean:129](Hagi/Theory/ArchiverCodeLength.lean), [ArchiverCodeLength.lean:150](Hagi/Theory/ArchiverCodeLength.lean), [ArchiverCodeLength.lean:157](Hagi/Theory/ArchiverCodeLength.lean), [ArchiverCodeLength.lean:164](Hagi/Theory/ArchiverCodeLength.lean)). — `idealLen`, `idealLen_kraft`, `idealLen_ge_entropy`, `idealLen_le_ce_add_one`
- CE = H + KL/log 2 (klDef_eq_ceDef_sub_of_support [FiniteLogScore.lean:97](Hagi/Probability/FiniteLogScore.lean)); при p̂ = p: H ≤ E[len] ≤ H + 1 ([ArchiverCodeLength.lean:194](Hagi/Theory/ArchiverCodeLength.lean), [ArchiverCodeLength.lean:208](Hagi/Theory/ArchiverCodeLength.lean)). — `ceBits_eq_entBits_add_kl`, `idealLen_self_bounds`

- Сэндвич: H(p) ≤ E_p[len] ≤ H(p) + KL(p‖p̂)/log 2 + 1 — для идеального кодера. Не доказано: lossless round-trip range coder (только тесты); o(1) на поток у range coder; stored-mode и заголовок.

Код: unified.py:536-543 (первые ≤ 512 окон последних 10% домена), peeking :563-567, гейт :577.

- потери ∈ [0,B], k iid: 1 − ‖Θ‖·2·e^(−2k(ε/B)²) ≤ P[гейт принял ⇒ pop_new ≤ pop_old + 2ε − margin]; ‖Θ‖ ≤ N ⇒ P ≥ 1 − δ; union bound покрывает peeking ([HoldoutGateTwoWay.lean:52](Hagi/Theory/HoldoutGateTwoWay.lean), [HoldoutGateTwoWay.lean:89](Hagi/Theory/HoldoutGateTwoWay.lean), [HoldoutGateTwoWay.lean:109](Hagi/Theory/HoldoutGateTwoWay.lean)). — `holdout_gate_two_way`, `two_sided_union_budget`, `holdout_gate_two_way_delta`

- Опора: равномерный кодбук holdout ([Statistics.lean:292](Hagi/Theory/Statistics.lean), [CertifiedEstimator.lean:119](Hagi/Probability/CertifiedEstimator.lean)), дополнение и монотонность произведения ([CertifiedEstimator.lean:103](Hagi/Probability/CertifiedEstimator.lean), :119). Допущение блока ([BlockAdmission.lean:315](Hagi/Theory/BlockAdmission.lean), канал риска [CertCEHoldout.lean:58](Hagi/Theory/CertCEHoldout.lean)) популяции не даёт. Anytime-Catoni ([Statistics.lean:394](Hagi/Theory/Statistics.lean)) и гиббсовский вариационный результат ([PACBayes.lean:99](Hagi/Data/PACBayes.lean)) не подходят (peeking по гипотезам, не по размеру выборки). — `holdout_uniform_codebook, prodPq_compl, prodPq_mono, block_admission_sound, RiskChannel, anytime_catoni, gibbs_variational`
- iid holdout — модель (код — связный срез); нормировка CE на границу ceBound ([CEHeldout.lean:200](Hagi/Model/CEHeldout.lean)) не формализована; при k = 512 ε ≈ 0.12·B ≫ margin 1e-4. — `ceBound`

Код: selfmodel.py:78-180 guarded_optimizer_step.

- масштаб bt-й пробы (1/2)^bt; btScale 8 = 1/256; ровно 9 проб ([RollbackGate.lean:244](Hagi/Theory/RollbackGate.lean), [RollbackGate.lean:270](Hagi/Theory/RollbackGate.lean), [RollbackGate.lean:282](Hagi/Theory/RollbackGate.lean)). — `btScale`, `backtrack_scale_halves`, `backtrack_trials_bounded`
- приём: worst ≤ max_task_regression ∧ wb − wa > total_bound (НЕ Armijo) ⇒ drop = wb − wa − errBound ≥ 0 ([RollbackGate.lean:252](Hagi/Theory/RollbackGate.lean), [RollbackGate.lean:261](Hagi/Theory/RollbackGate.lean)). — `backtrackAccept`, `backtrack_accept_drop`

- Также: rollback_state_params (:105), rollback_gate_sound (:100). h1 для warm-up не закрыт (warm-up — голый Adam); obj в предикате — holdout-лосс; связь с GateCert (Unified/CommitGate.lean:37) не формализована. — `rollback_state_params, rollback_gate_sound, GateCert`

- γ = 0 маскирует любую внутреннюю h (сильнее кода: нулевой гейт vs Wo = 0) ([GrowTrunkBlock.lean:85](Hagi/Theory/GrowTrunkBlock.lean), [GrowTrunkBlock.lean:94](Hagi/Theory/GrowTrunkBlock.lean)). — `benchResidualBlock`, `benchResidual_zero`
- глубина 2 → 3 сохраняет функцию и любой функционал точно; повтор ≤ MAX_BLOCKS = 2 ([GrowTrunkBlock.lean:123](Hagi/Theory/GrowTrunkBlock.lean), [GrowTrunkBlock.lean:134](Hagi/Theory/GrowTrunkBlock.lean), [GrowTrunkBlock.lean:148](Hagi/Theory/GrowTrunkBlock.lean)). — `grow_block_bench_sound`, `grow_block_obj_invariant`, `grow_blocks_repeat_sound`

- Код: lm.py:589-601, unified.py:381 (CertifiedBlock/lmTrunk [LMCompose.lean:113](Hagi/Model/LMCompose.lean), [LMCompose.lean:135](Hagi/Model/LMCompose.lean)). Гейт _maybe_grow ([NegativeTransfer.lean:570](Hagi/Theory/NegativeTransfer.lean), sound-теорема :673) сертифицирует только ветку stay; c_add в коде — эвристика. nl_obj_le_start ([NegativeTransfer.lean:322](Hagi/Theory/NegativeTransfer.lean)) — GD-носитель, Adam в него не вписан. — `growthGate, growth_gate_sound, nl_obj_le_start`

parNorm W1 = √(Σᵢⱼ W1 i j²), w1CE t b wo x W1 = ceOneHot t (w1L W1 b wo x). Гессиан lse: лемма спуска ([CEGlobalConvergence.lean:406](Hagi/Model/CEGlobalConvergence.lean)). — `lse_descent`

- носители: parDiff(W1, V1) = V1 − W1; parNorm(f)² = Σᵢⱼ f(i,j)² ([FirstLayerLip.lean:52](Hagi/Theory/FirstLayerLip.lean), [FirstLayerLip.lean:56](Hagi/Theory/FirstLayerLip.lean), [FirstLayerLip.lean:61](Hagi/Theory/FirstLayerLip.lean), [FirstLayerLip.lean:65](Hagi/Theory/FirstLayerLip.lean), [FirstLayerLip.lean:71](Hagi/Theory/FirstLayerLip.lean)). — `parNorm`, `w1CE`, `parDiff`, `parNorm_sq_parDiff`, `parNorm_sq`
- Коши–Шварц: Σᵢ (Δᵢ·x)² ≤ ‖Δ‖_F²‖x‖² ([FirstLayerLip.lean:76](Hagi/Theory/FirstLayerLip.lean), [FirstLayerLip.lean:91](Hagi/Theory/FirstLayerLip.lean)). — `row_sq_le`, `sum_mul_sq_le`
- глобально: Σ_v (w1L(W1)·v − w1L(V1)·v)² ≤ ‖wo‖_F²·‖W1 − V1‖_F²·‖x‖₂² ([FirstLayerLip.lean:111](Hagi/Theory/FirstLayerLip.lean)). — `w1Logits_sq_le`
- ‖w1CE(W1) − w1CE(V1)‖ ≤ 2·‖wo‖_F·‖W1 − V1‖_F·‖x‖₂ глобально; спуск из неё не следует ([FirstLayerLip.lean:182](Hagi/Theory/FirstLayerLip.lean)). — `w1CE_lipschitz_param`
- внутри области активации логиты линейны по Δ: w1L(V1, v) = w1L(W1, v) + w1Jac(Δ, v) ([FirstLayerLip.lean:218](Hagi/Theory/FirstLayerLip.lean)). — `w1L_eq_add_jac_of_mask_eq`
- гладкость внутри области активации, S = ‖wo‖_F²·‖x‖₂²: CE(V1) ≤ CE(W1) − Σᵢⱼ (gᵢxⱼ)Δᵢⱼ + S/2·‖Δ‖_F² ([FirstLayerLip.lean:258](Hagi/Theory/FirstLayerLip.lean)). — `w1CE_descent_lemma`
- направление спуска D(i,j) = gᵢ·xⱼ ([FirstLayerLip.lean:329](Hagi/Theory/FirstLayerLip.lean)). — `w1DescentDir`
- шаг W1 + γ•D внутри области: CE' ≤ CE − nlDrop·γ·S·‖D‖_F ([FirstLayerLip.lean:339](Hagi/Theory/FirstLayerLip.lean)). — `w1CE_drop_of_step`
- S > 0: γ* = 1/S, certified drop ‖D‖²/(2S) ([FirstLayerLip.lean:392](Hagi/Theory/FirstLayerLip.lean)). — `w1CE_optimal_step_drop`

- Глобальной гладкости по W1 нет (relu kink); один вход (батч — FirstLayerLipBatch); теорема — про шаг γ·∇, Adam-шаг нормирован; L_dir certified-шага (denom) — диапазонная кривизна ([AdaptiveMajorizer.lean:1453](Hagi/Theory/AdaptiveMajorizer.lean)); код не логирует ‖wo‖_F, ‖x‖₂. — `ce_range_code_drop`

X : Matrix m n ℝ, G = U·diag σ·Vᵀ, U : m×m, V : n×m, UᵀU = VᵀV = 1. Ключевая алгебра: (3I − XXᵀ)X = X(3I − XᵀX). Код: core.py:1349 (транспонирование core.py:1358), итерация core.py:1363, iters=3 core.py:1755.

- строка кода core.py:1363: (1/2)•((3•1 − XXᵀ)X) ([MuonWide.lean:47](Hagi/Theory/MuonWide.lean)). — `code_step`
- code_step(X) = NewtonSchulzSigma.ns_step(X) ([MuonWide.lean:52](Hagi/Theory/MuonWide.lean)). — `code_step_eq_ns_step`
- X = U·diag τ·Vᵀ, UᵀU = VᵀV = 1 ⇒ ns_step(X) = U·diag(ns_p∘τ)·Vᵀ ([MuonWide.lean:61](Hagi/Theory/MuonWide.lean)). — `ns_step_wide_svd`
- k итераций кодового шага ns_step^[k](X) ([MuonWide.lean:112](Hagi/Theory/MuonWide.lean)). — `wide_iter`
- G = U·diag σ·Vᵀ ⇒ wide_iter(k, G) = U·diag(ns_seq(k)∘σ)·Vᵀ ([MuonWide.lean:116](Hagi/Theory/MuonWide.lean)). — `ns_iter_wide_svd`
- ⟨G, Y⟩ = Σᵢ Σⱼ G(i,j)·Y(i,j) на m×n ([MuonWide.lean:131](Hagi/Theory/MuonWide.lean)). — `fdot_wide`
- ⟨G, wide_iter(k, G)⟩ = Σᵢ σᵢ·ns_seq(k, σᵢ) ([MuonWide.lean:163](Hagi/Theory/MuonWide.lean)). — `wide_alignment_exact`
- 0 ≤ σᵢ ≤ 1 ⇒ ⟨G, G⟩ ≤ ⟨G, wide_iter(k, G)⟩ ([MuonWide.lean:178](Hagi/Theory/MuonWide.lean)). — `wide_alignment_ge_gradient`
- UUᵀ = VᵀV = 1 ⇒ (UVᵀ)(UVᵀ)ᵀ = 1 ([MuonWide.lean:193](Hagi/Theory/MuonWide.lean)). — `wide_row_isometry`
- ΔΔᵀ = 1, σ ≥ 0 ⇒ ⟨G, Δ⟩ ≤ Σ σᵢ ([MuonWide.lean:210](Hagi/Theory/MuonWide.lean)). — `wide_inner_le_sigma_sum`
- граница + достижимость на Δ = U Vᵀ ([MuonWide.lean:245](Hagi/Theory/MuonWide.lean)). — `wide_step_optimal`
- ns_step(Xᵀ) = (ns_step(X))ᵀ для любых форм ([MuonWide.lean:261](Hagi/Theory/MuonWide.lean)). — `ns_step_transpose`
- wide_iter(k, Xᵀ) = (wide_iter(k, X))ᵀ ([MuonWide.lean:268](Hagi/Theory/MuonWide.lean)). — `wide_iter_transpose`
- code_ns(k, G) = wide_iter(k, G) для любой формы G : m×n ([MuonWide.lean:286](Hagi/Theory/MuonWide.lean)). — `code_ns_eq_wide_iter`

- Носители: равенство fdot через след, внутреннее произведение как σ-взвешенная диагональ, квадраты норм столбцов равны 1. Гипотеза разложения G = U·diag σ·Vᵀ снята в WideSVD (SVD итерации, точное выравнивание, оптимальность шага). — `fdot_wide_eq_trace, wide_inner_eq_sigma_weighted_diag, col_sq_eq_one, wide_iter_svd', wide_alignment_exact', wide_step_optimal'`
- Оптимум доказан на строчных изометриях ΔΔᵀ = 1, не на всём шаре. Проверка norm < 1e-12 (core.py:1355) не формализована.

Вывод (pad-to-square): Ĝ = [G; 0] : n×n, квадратный SVD, нули вне ведущего блока, G = K·V₀ᵀ, квадратный SVD K ⇒ G = U·diag σ·(V₀W)ᵀ. — `zeros_outside_leading`

- Ĝ = [G; 0] : n×n ([WideSVD.lean:53](Hagi/Theory/WideSVD.lean)). — `padSquare`
- ĜᵀĜ = GᵀG ([WideSVD.lean:66](Hagi/Theory/WideSVD.lean)). — `padSquare_transpose_mul_self`
- нумерация n ≃ Fin(card n), согласованная с IsHermitian.eigenvalues ([WideSVD.lean:83](Hagi/Theory/WideSVD.lean)/:87). — `enum`, `eigenvalues_enum`
- первые card m индексов типа n ([WideSVD.lean:92](Hagi/Theory/WideSVD.lean)). — `leadingEmbedding`
- антонатонный σ, #ненулевых ≤ card m ⇒ σ = 0 вне первых card m ([WideSVD.lean:119](Hagi/Theory/WideSVD.lean)). — `zeros_outside_leading`
- f = 0 вне range(e) ⇒ Σⱼ f(e(j)) = Σ_c f(c) ([WideSVD.lean:135](Hagi/Theory/WideSVD.lean)). — `sum_leading`
- card m ≤ card n ⇒ ∃ U σ V: UᵀU = VᵀV = 1 ∧ σ ≥ 0 ∧ G = U·diag σ·Vᵀ ([WideSVD.lean:155](Hagi/Theory/WideSVD.lean)). — `exists_wide_svd`
- ∃ U σ V, … ∧ wide_iter(k, G) = U·diag(ns_seq(k)∘σ)·Vᵀ ([WideSVD.lean:306](Hagi/Theory/WideSVD.lean)). — `wide_iter_svd'`
- ∃ σ ≥ 0: ⟨G, wide_iter(k, G)⟩ = Σ σᵢ·ns_seq(k, σᵢ) ([WideSVD.lean:306](Hagi/Theory/WideSVD.lean)). — `wide_alignment_exact'`
- ∃ σ ≥ 0, P: PPᵀ = 1, ⟨G, P⟩ = Σ σᵢ ∧ ∀ Δ с ΔΔᵀ = 1: ⟨G, Δ⟩ ≤ Σ σᵢ ([WideSVD.lean:317](Hagi/Theory/WideSVD.lean)). — `wide_step_optimal'`
- ‖G‖_F² и Ĝ = G/‖G‖_F для m×n ([WideSVD.lean:332](Hagi/Theory/WideSVD.lean)/:335). — `wfrobSq`, `wnormed`
- G = U·diag σ·Vᵀ, изометрии ⇒ ‖G‖_F² = Σ σᵢ² ([WideSVD.lean:372](Hagi/Theory/WideSVD.lean)). — `wfrobSq_eq_sum_sigma_sq`
- G ≠ 0, Ĝ = U·diag σ·Vᵀ ⇒ 0 ≤ σᵢ² ≤ 1 ([WideSVD.lean:391](Hagi/Theory/WideSVD.lean)). — `wnormed_sigma_le_one`
- ⟨Ĝ, Ĝ⟩ = 1 ([WideSVD.lean:405](Hagi/Theory/WideSVD.lean)). — `wnormed_inner_eq_one`
- ⟨Ĝ, Ĝ⟩ ≤ ⟨Ĝ, wide_iter(k, Ĝ)⟩ ∧ ‖G‖_F ≤ ⟨G, wide_iter(k, Ĝ)⟩ без гипотез ([WideSVD.lean:418](Hagi/Theory/WideSVD.lean)). — `wide_alignment_ge_gradient'`
- f'(W) = ⟨G, ·⟩, G ≠ 0 ⇒ ∃ η > 0: f(W − η·wide_iter(k, Ĝ)) < f(W) ([WideSVD.lean:446](Hagi/Theory/WideSVD.lean)). — `muon_step_useful_wide`

- Порядок σ не утверждается. S1/S3 — только широкая форма; высокая сводится транспонированием. Сертификат muon_step_useful_wide — на координатном носителе; мост к слою W1 — MuonDescentW1Rect. Пустой m разобран (IsEmpty). — `code_ns_eq_wide_iter, muon_step_useful_wide`

Сумма CE по входам x : τ → δ → ℝ, направление — батч-градиент, норма — parNorm. Код: lm.py:586; лосс ce(reduction="mean") lm.py:299. — `parNorm`

- w1BatchCE = Σ_t w1CE(y(t), b, wo, x(t), W1); xMaxSq(x) = max_t ‖x(t)‖₂²; S_batch(wo, x) = ‖wo‖_F²·Σ_t ‖x(t)‖₂²; D_batch(i,j) = Σ_t gₜ(i)·x(t,j) ([FirstLayerLipBatch.lean:44](Hagi/Theory/FirstLayerLipBatch.lean), [FirstLayerLipBatch.lean:50](Hagi/Theory/FirstLayerLipBatch.lean), [FirstLayerLipBatch.lean:56](Hagi/Theory/FirstLayerLipBatch.lean), [FirstLayerLipBatch.lean:61](Hagi/Theory/FirstLayerLipBatch.lean)). — `w1BatchCE`, `xMaxSq`, `S_batch`, `w1BatchDescentDir`
- w1BatchDescentDir = −w1BatchGradR — мост к Muon-батчу ([FirstLayerLipBatch.lean:70](Hagi/Theory/FirstLayerLipBatch.lean)). — `w1BatchDescentDir_eq`
- S_batch ≤ B·‖wo‖_F²·max_t ‖x(t)‖₂² ([FirstLayerLipBatch.lean:77](Hagi/Theory/FirstLayerLipBatch.lean), [FirstLayerLipBatch.lean:86](Hagi/Theory/FirstLayerLipBatch.lean)). — `sum_xMaxSq_le`, `S_batch_le_max`
- w1BatchCE = w1BatchObjR ([FirstLayerLipBatch.lean:95](Hagi/Theory/FirstLayerLipBatch.lean)). — `w1BatchCE_eq`
- parNorm(c • D)² = c²·parNorm(D)² ([FirstLayerLipBatch.lean:101](Hagi/Theory/FirstLayerLipBatch.lean), [FirstLayerLipBatch.lean:236](Hagi/Theory/FirstLayerLipBatch.lean)). — `sum_sq_smul`, `parNorm_sq_smul`
- гладкость суммы CE по батчу внутри области активации каждого входа: CE_batch(V1) ≤ CE_batch(W1) − Σᵢⱼ D_batch(i,j)·Δ(i,j) + S_batch/2·‖Δ‖_F² ([FirstLayerLipBatch.lean:113](Hagi/Theory/FirstLayerLipBatch.lean)). — `w1BatchCE_descent_lemma`
- шаг W1 + γ•D_batch: CE_batch' ≤ CE_batch − nlDrop·γ·S_batch·‖D_batch‖_F ([FirstLayerLipBatch.lean:186](Hagi/Theory/FirstLayerLipBatch.lean)). — `w1BatchCE_drop_of_step`
- S_batch > 0: γ*_batch = 1/S_batch, drop ‖D_batch‖²/(2S_batch) ([FirstLayerLipBatch.lean:218](Hagi/Theory/FirstLayerLipBatch.lean)). — `w1BatchCE_optimal_step_drop`
- mean CE: B > 0, шаг W1 + (B/S_batch)•(D_batch/B), γ*_mean = B/S_batch ([FirstLayerLipBatch.lean:247](Hagi/Theory/FirstLayerLipBatch.lean)). — `w1MeanCE_optimal_step_drop`

- сумма констант по входам, не максимум; глобальной гладкости нет (kink); шаг — plain batch gradient (код применяет Muon/Adam к momentum m1). — `S_batch`

Код: m1 = 0.85·m1 + 0.15·grad (core.py:1754), W1 -= (cos_lr · 0.7) · newton_schulz_orthogonalize(m1, iters=3) (core.py:1755).

- L-smooth ⇒ f(z + γ•d) ≤ f(z) − (γ·a − L·γ²·‖d‖²/2), a = −⟪grad(z), d⟫, любое d ([MomentumAlign.lean:71](Hagi/Theory/MomentumAlign.lean)). — `dir_drop_of_step`
- γ·a − L·γ²·D²/2 ≤ a²/(2L·D²) ([MomentumAlign.lean:89](Hagi/Theory/MomentumAlign.lean)). — `dir_drop_le_optimal`
- при d = −c•grad drop = nlDrop(cγ)·L·‖g‖ ([MomentumAlign.lean:103](Hagi/Theory/MomentumAlign.lean)). — `dir_drop_is_nlDrop`
- d ≠ 0: γ* = a/(L‖d‖²), f(z + γ*•d) ≤ f(z) − a²/(2L‖d‖²) ([MomentumAlign.lean:112](Hagi/Theory/MomentumAlign.lean)). — `dir_drop_optimal`
- mom(μ, mPrev, G) = μ•mPrev + (1−μ)•G ([MomentumAlign.lean:136](Hagi/Theory/MomentumAlign.lean)). — `mom`
- ⟪G, mom(μ, mPrev, G)⟫ = (1−μ)‖G‖² + μ⟪G, mPrev⟫ ([MomentumAlign.lean:140](Hagi/Theory/MomentumAlign.lean)). — `momentum_align`
- (1−μ)‖G‖² − |μ|·‖G‖·‖mPrev‖ ≤ ⟪G,m⟫ всегда ([MomentumAlign.lean:149](Hagi/Theory/MomentumAlign.lean)). — `momentum_align_cs`
- 0 ≤ μ, 0 ≤ ⟪G,mPrev⟫ ⇒ (1−μ)‖G‖² ≤ ⟪G,m⟫ ([MomentumAlign.lean:169](Hagi/Theory/MomentumAlign.lean)). — `momentum_align_ge`
- 0 ≤ μ, ‖G‖² ≤ ⟪G,mPrev⟫ ⇒ ‖G‖² ≤ ⟪G,m⟫ ([MomentumAlign.lean:179](Hagi/Theory/MomentumAlign.lean)). — `momentum_align_ge_grad`
- G − mom(μ, mPrev, G) = μ•(G − mPrev) ([MomentumAlign.lean:187](Hagi/Theory/MomentumAlign.lean)). — `momentum_residual`
- дифференциал ⟪G,·⟫, шаг вдоль m ≠ 0 с γ* = −⟪G,m⟫/(L‖m‖²) даёт drop ⟪G,m⟫²/(2L‖m‖²) ([MomentumAlign.lean:196](Hagi/Theory/MomentumAlign.lean)). — `momentum_dir_drop`
- certified drop вдоль m ≤ ‖G‖²/(2L) ([MomentumAlign.lean:207](Hagi/Theory/MomentumAlign.lean)). — `momentum_dir_drop_le_gd`
- шаг W1 + γ•d (маски равны): CE_batch' ≤ CE_batch − (γ·a − S_batch·γ²·‖d‖²/2) ([MomentumAlign.lean:230](Hagi/Theory/MomentumAlign.lean)). — `w1BatchCE_dir_drop_of_step`
- S_batch > 0, d ≠ 0: γ* = a/(S_batch‖d‖²), drop a²/(2·S_batch·‖d‖²) ([MomentumAlign.lean:261](Hagi/Theory/MomentumAlign.lean)). — `w1BatchCE_dir_optimal_step_drop`
- технические: одна норма; линейность; ‖−A‖_F = ‖A‖_F; симметрия; ⟨A,A⟩ = ‖A‖_F² ([MomentumAlign.lean:311](Hagi/Theory/MomentumAlign.lean), [MomentumAlign.lean:317](Hagi/Theory/MomentumAlign.lean), [MomentumAlign.lean:323](Hagi/Theory/MomentumAlign.lean), [MomentumAlign.lean:328](Hagi/Theory/MomentumAlign.lean), [MomentumAlign.lean:333](Hagi/Theory/MomentumAlign.lean)). — `parNorm_eq_sqrt_wfrobSq`, `fdot_wide_add_left`, `wfrobSq_neg`, `fdot_wide_comm`, `fdot_wide_self`
- |⟨A,B⟩| ≤ ‖A‖_F‖B‖_F ([MomentumAlign.lean:340](Hagi/Theory/MomentumAlign.lean), [MomentumAlign.lean:359](Hagi/Theory/MomentumAlign.lean)). — `wfrob_cauchy`, `wfrob_abs_cauchy`
- ‖A+B‖_F ≤ ‖A‖_F + ‖B‖_F ([MomentumAlign.lean:370](Hagi/Theory/MomentumAlign.lean)). — `wfrob_triangle`
- momStep(m, k) = ns_k(m/‖m‖_F); momStep(m, k, i, j) = w1StepR(m, k, i, j) ([MomentumAlign.lean:388](Hagi/Theory/MomentumAlign.lean), [MomentumAlign.lean:391](Hagi/Theory/MomentumAlign.lean)). — `momStep`, `momStep_apply`
- m ≠ 0 ⇒ 1 ≤ ‖ns_k(m̂)‖_F ([MomentumAlign.lean:396](Hagi/Theory/MomentumAlign.lean)). — `momStep_norm_ge_one`
- m ≠ 0, X = ns_k(m̂): ‖m‖_F − ‖G−m‖_F·‖X‖_F ≤ ⟨G, X⟩ ([MomentumAlign.lean:419](Hagi/Theory/MomentumAlign.lean)). — `muon_momentum_bound`
- ‖G−m‖_F·‖X‖_F ≤ ‖m‖_F/2 ⇒ ‖G‖_F/3 ≤ ⟨G, X⟩ ([MomentumAlign.lean:442](Hagi/Theory/MomentumAlign.lean)). — `muon_momentum_third`
- матричная форма momentum_align ([MomentumAlign.lean:482](Hagi/Theory/MomentumAlign.lean)). — `wfdot_mom_align`

- Безусловное (1−μ)‖G‖² ≤ ⟪G,m⟫ неверно (при m_prev = −G); ‖G‖² — только при ⟪G,m_prev⟫ ≥ ‖G‖²; «следствие ‖G‖/2» ложно — верно ‖G‖/3. Знак ⟨G−m, X⟩ неизвестен; условие muon_momentum_third код не проверяет; μ = 0.85 не выводится. — `muon_momentum_third`
- [OEComplete.lean](Hagi/Theory/OEComplete.lean) — поиск по наблюдательной эквивалентности полон и завершается.
  - **субтермовое разделение работы**: если `eval = eval' ∘ π`, то число различных подзадач на `s` ≤ `|π(s)|` — дерево вызовов сворачивается в DAG без изменения AST (x² = (−x)² на корнях единицы). — `subterm_collapse_card`
- [MDLSearchOrder.lean](Hagi/Theory/MDLSearchOrder.lean) — MDL-порядок перебора оптимальнен (Крафт-приор `p_k = 2^{-L_k}`).
  - **выигрыш Левина от переноса разделения работы из кода в семантику**: при `ΔL = L_fft − L_sup` битах разницы AST приор короче растёт в `2^ΔL` раз (`ΔL = 20` ⇒ `> 10^6`). — `one_div_two_pow`, `levin_rank_boost_of_ast_gap`, `levin_rank_boost_20`, `levin_rank_boost_ratio`
- [BennettHoldout.lean](Hagi/Theory/BennettHoldout.lean) — ψ-Бернстайна e^M − 1 − M ≤ M²/(2(1 − M/3)) на 0 ≤ M < 3 (из ряда: M^{k+2}/(k+2)! ≤ (M²/2)(M/3)^k, т.к. 2·3^k ≤ (k+2)!; геометрическая сумма) — замена эмпирического радиуса строгим при известной σ²; для независимых координат с λ·(X_i − μ_i) ≤ M и бюджетом дисперсии Σ_v p_i(v)·(λ(X_i(v) − μ_i))² ≤ σ²: Σ_v p_i(v)·e^{λ(X_i(v) − μ_i)} ≤ e^{M²/(2(1−M/3))}, MGF координат и сумм — `bennett_psi_le`, `exp_tail_hasSum`, `two_mul_three_pow_le_factorial`, `coord_mgf_bennett`, `sum_mgf_bennett`, `bennett_chernoff`, `anytime_stop_window`
- [BennettOneSided.lean](Hagi/Theory/BennettOneSided.lean) — при x ≤ M: e^x − 1 − x ≤ (x/M)²·(e^M − 1 − M); односторонний Bennett при M₊ ≤ R; точное приращение CE при сдвиге логитов на η равно логарифму производящей функции момента; ΔCE ≤ η(μ − d_y) + Var/M₊²·(e^{ηM₊} − 1 − ηM₊); у мажоранты g(η) есть корень η_root > 0, g(η) < 0 на (0, η_root), минимизатор η* стационарен, но Δ* может быть > 0; границы CE и мажоранты по батчу; шаг с g < 0 есть HonestTransition. — `bennett_exp_le, mgf_bennett_one_sided, ce_eta_eq_log_mgf, ce_eta_plus_eq_log_mgf, ce_eta_le_bennett, exists_root, majorant_neg_between_roots, eta_star_stationary, batch_ce_le_bennett, batch_majorant_le, bennett_honest_step`
- [JVPStep.lean](Hagi/Theory/JVPStep.lean) — логиты вдоль θ + ε•u имеют производную f′u; (f(θ+εu) − fθ)/ε → f′u; при L-липшицевой f′: ‖f(θ+εu) − fθ − ε•f′u‖ ≤ L·ε²·‖u‖²; для линейного слоя разность точна при любом ε. — `direction_deriv, direction_tendsto, direction_fd_error, direction_fd_exact_linear`

- [ProcrustesTransfer.lean](Hagi/Theory/ProcrustesTransfer.lean) — Procrustes-перенос ключей ẑ_B = μ_B + s·R(z_A − μ_A): масштаб наименьших квадратов lsScale u v = ⟪u,v⟫/‖u‖² при u ≠ 0 — единственный минимизатор невязки ‖v − s•u‖², минимум ‖v‖² − ⟪u,v⟫²/‖u‖² ≥ 0. — `ls_scale_min`, `residual_min_value`, `ls_residual_nonneg`
  при u ≠ 0: |lsScale u v| ≤ ‖v‖/‖u‖ (масштаб не раздувает норму сильнее отношения норм); при v = c•u масштаб равен c и невязка 0. — `ls_scale_norm_le`, `procrustes_exact`
  при |1 − 2η| > 0 и линейной изометрии f: autoGate η k (f t) (f θ) = autoGate η k t θ — выравнивание ключей изометрией не меняет вердикт warm/cold-гейта. — `keySwap_gate_invariant`
  если f_AB z = f_HB (f_AH z) для всех z, то ‖z_B − f_AB z_A‖ = ‖z_B − f_HB (f_AH z_A)‖ (нулевой цикл-дрейф через hub). — `chain_zero_drift`

## Hagi/Deployment/

- вес маршрута w непрерывен, канареечный разгон 0 → 1, утечка линейна по w; e-процесс следит за вредом (Ville — посылки). — `cascade_leak_router_linear`

## Hagi/Math/Foundations/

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

- для a < b и x ∈ [a, b] доказана хордовая оценка e^x ≤ ((b − x)/(b − a))·e^a + ((x − a)/(b − a))·e^b; имеется форма для e^(r·x). — `exp_chord_ab`, `exp_chord_r`

- для любого вещественного M доказано ln(cosh(M)) ≤ M²/2. — `log_cosh_le`

## Hagi/Math/Info/

- для положительно полуопределённой матрицы A энтропия не превосходит Σ_i negMulLog(Re(A_ii)); на PSD-состояниях энтропия вогнута. — `entropy_le_diagonal`, `concaveOn_entropy`

- для распределений вероятностей p, q на непустом конечном множестве ι и посылки hbridge, отождествляющей энтропию неотрицательной диагонали с shannon: H(p) − H(q) ≤ ½·TV·ln|ι| + (1 + ½·TV)·h₂((½·TV)/(1 + ½·TV)), где tvHalf = ½·TV(p,q), h₂ — двоичная энтропия. — `discrete_fannes_coupling`

- введены конечные klDef, ceDef, entDef, tvDef и softDef. При p(v) ≠ 0 KL выражается как ceDef(q, p) − ceDef(q, q), а ceDef(q, q) = entDef(q). — `klDef_eq_ceDef_sub`, `ceDef_self`

## Hagi/External/

- во внутреннем пространстве доказано ‖a − b‖² = ‖a‖² + ‖b‖² − 2⟪a, b⟫. — `grad_dist_polarization`

- на любом непустом конечном типе существует индекс, максимизирующий заданную вещественную функцию. — `gittins_index_max`

- из meanCE < logV следует 0 < logV − meanCE. Теорема фиксирует только этот арифметический зазор, а не эмпирическое превосходство всего обучения. — `merge_init_head_start`

## Hagi/External/Flywheel/

- [CoherenceCharacterization.lean](Hagi/External/Flywheel/CoherenceCharacterization.lean) — для любой матрицы N ранга не более 1 доказано ‖A − A₁‖ ≤ ‖A − N‖ (A₁ — усеченный SVD ранга 1) в норме соответствующего операторного инстанса. — `trunc1_spectral_optimal_aux`
- [CourantFischer.lean](Hagi/External/Flywheel/CourantFischer.lean) — для эрмитовой A и k > 0 head-подпространство достигает rayleighInf ≥ λ_{k−1}, а всякое k-мерное ненулевое подпространство имеет rayleighInf ≤ λ_{k−1}. — `courantFischer_maxMin_bounds`
- [EckartYoungLower.lean](Hagi/External/Flywheel/EckartYoungLower.lean) — для любой B с rank B ≤ k доказано Σᵢ σ_{≥k}(A, i)² ≤ ‖A − B‖² (хвост сингулярных значений) — общая нижняя граница Эккарта–Юнга в хвостовой форме, замыкающая. — `eckart_young_lower_bound`
- [FrobeniusNorm.lean](Hagi/External/Flywheel/FrobeniusNorm.lean) — ‖A‖² = Re(trace(Aᴴ·A)); инвариантность нормы при левом умножении на унитарную матрицу. — `frobenius_norm_sq_eq_trace`, `frobenius_norm_unitary_mul`
- [MDLRank.lean](Hagi/External/Flywheel/MDLRank.lean) — при λ·c > 0, k* < n, σ_{k*}² ≤ λ·c и стартовом условии k* = 0 ∨ λ·c < σ_{k*−1}² выбранный k* минимизирует mdlJ(A, λ, c) по всем k. — `mdlJ_first_order`
- [NegDiagRank.lean](Hagi/External/Flywheel/NegDiagRank.lean) — если Mᵢᵢ < 0, Mᵢⱼ ≥ 0 при i ≠ j и все строчные суммы строго отрицательны, то ядро M·x тривиально (max-|x| аргумент, самодостаточно). — `neg_diag_pos_off_diag_kernel_trivial`
- [MatrixNormRelations.lean](Hagi/External/Flywheel/MatrixNormRelations.lean) — при непустых внутренних размерностях изменение одного сомножителя имеет точную норму, соответственно ‖B − B'‖·‖C‖ и ‖B‖·‖C − C'‖. — `kronecker_perturbation_single_factor_B
- [NormSupport.lean](Hagi/External/Flywheel/NormSupport.lean) — для комплексной матрицы A квадрат евклидовой нормы A·x ограничен (ΣᵢΣⱼ‖Aᵢⱼ‖²)·‖x‖²; следствие без квадратов. — `mulVec_eucl_norm_sq_le`, `mulVec_eucl_norm_le`
- [SVD.lean](Hagi/External/Flywheel/SVD.lean) — для непустого конечного индекса и эрмитовой H спектральный радиус и операторная норма равны sup |λ| по собственным значениям. — `hermitian_spectralRadius_eq_sup_abs_eigenvalues`, `l2_opNorm_hermitian_eq_sup_abs_eigenvalues`
- [SpectralNormGap.lean](Hagi/External/Flywheel/SpectralNormGap.lean) — спектральная норма внешнего произведения ограничена ‖u‖·‖v‖. — `outerProduct_spectral_norm_le`
- [TruncatedSVDRank1.lean](Hagi/External/Flywheel/TruncatedSVDRank1.lean) — если rank A ≤ 1 и индекс k имеет k ≥ 1, то сингулярное значение № k матрицы A равно 0. — `singularValues₀_eq_zero_of_rank_le_one`
- [WeylInequality.lean](Hagi/External/Flywheel/WeylInequality.lean) — если rank B ≤ r и i + r < n, сингулярное значение A № (i + r) не превосходит сингулярного значения A + B № i. — `thompson_interlacing`

- GDN2Spectral.lean (Hagi/External/MemT) — **критический баг rowSumNorm**: сумма |a_ij|, не операторная норма; rowSumNorm_vacuous_identity (для U = 0 равна card d ⇒ условия сжатия gdn2_horizon/gdn2_perturbation/gdn2_stabilizes вакуозны при d ≥ 2). Исправление: specNorm (спектральная норма через toEuclideanCLM), specNorm_mul_le, specNorm_mulVec_le, projector_dot_sq, specNorm_projector_le_one (≤ 1 независимо от d при U Uᵀ = 1), specNorm_forget_decay_le. maxHeartbeats 1000000 (EuclideanSpace-instance).
## Hagi/External/MemT/

- Обозначим q = (максимальная строчная сумма норм)·(1 − UᵀU) · (максимальная строчная сумма норм) D и b = (максимальная строчная сумма норм)(Uᵀ·diag(ω·V)). При 0 < q < 1 и любом ε > 0 существует T, после которого норма памяти не превышает b/(1 − q) + ε. — `gdn2_stabilizes`

- разность двух траекторий с разными начальными памятями ограничена qᵗ·(максимальная строчная сумма норм)(M₁ − M₂) при любом t; дополнительных условий на q это утверждение не требует. — `gdn2_forgets_initial`

- при 0 < q < 1 память, начатая с нуля, ограничена b·(1 − qᵗ)/(1 − q). — `gdn2_reset_bound`

## Hagi/Benchmarks/

- после t полушагов энергия E_a(x_t) = (1/4ᵗ)·E_a(x) (E_a(x) = a·x²). — `quadE_qhalf`

- если 2a·x ≠ 0 (градиент E_a в x) и n ≥ 1, то E_a(x_{n}) < E_a(x). — `quad_loop_horizon`

- [QuadraticEndToEnd.lean](Hagi/Benchmarks/QuadraticEndToEnd.lean) — при 0 < η < 1 и x ≠ a шаг qStep строго уменьшает qLoss(a). — `qStep_descent`
- [QuarticWitness.lean](Hagi/Benchmarks/QuarticWitness.lean) — построенные два шага дают qE(w₂) < qE(w₀), сохраняют «qFloor выполнен для qMeasured w₂» и удовлетворяют явному бюджетному условию 0 ≤ 9 ∧ 9 ≤ 10 − 1. — `quartic_two_steps`

- [TernaryProbe.lean](Hagi/Benchmarks/TernaryProbe.lean) — при level > 0, σmax > 0 и |t| ≤ σmax ошибка насыщающего тернарного квантования сдвинутой кубической энергии ограничена вычисленным бюджетом шага. — `ternaryCubicShift_abs_error_le_stepBudget`
- [TernaryWitness.lean](Hagi/Unified/TernaryWitness.lean) — при s > 0 и «aᵢ в диапазоне» для всех i энергия E_a(quantOpt(s, a)) не превосходит |k|·s²/8. — `quantOpt_energy_bound`

## Hagi/Research/

- [SchellingCandidateSelection.lean](Hagi/Research/SchellingCandidateSelection.lean) — допустимость контроллера a в усиленной задаче эквивалентна конъюнкции исходной допустимости a ∈ feasible(p, M, C) и. — `mem_feasible_withStructuralConstraint`
- [SchellingMarkovRouting.lean](Hagi/Research/SchellingMarkovRouting.lean) — для ядра K, согласованного со смежностью допустимого графа, из каждой верхней вершины s существуют нижняя. — `walkHistory_support_of_mem_feasible_withStructuralConstraint_of_adjSupported`

- [PPT.lean](Hagi/Research/PPT.lean) — если ядро K не выходит из S, а π стационарно, то существование y₀ ∉ S с 0 < π(y₀) невозможно. — `truncation_bias`
- [PPTCanonical.lean](Hagi/Research/PPTCanonical.lean) — на конечном непустом измеримом пространстве с измеримыми одноэлементными множествами для неотрицательной нормированной π вероятность события. — `discovery_prob_stationary_identity`

- [Ceilings.lean](Hagi/Research/Ceilings.lean) — норма композиции непрерывных линейных операторов не превосходит произведения норм; при q ≥ 0 и ‖T‖ ≤ q для всех слоёв даёт. — `gain_product_bound`, `gain_stack_ceiling`
- [ChainUnification.lean](Hagi/Research/ChainUnification.lean) — если E_dev = E_aligned, G_cap = η_p·η_o·η_s·E_dev, а E_aligned и α_align ненулевые, то η_p·η_o·η_s = α_trunc·α_safe·α_cap. — `training_core_is_measurement_tail`

- [RecursiveSelfDevelopment.lean](Hagi/Research/RecursiveSelfDevelopment.lean) — из ρD + βC − ξ ≤ D' и (1 − ρ)D + δ_O ≤ βC − ξ следует D + δ_O ≤ D'; при C ≤ C', D ≥ 0, δ_O > 0 дополнительно даёт D' > 0. — `opportunity_renewal`, `recursive_self_development`
- [RoundViability.lean](Hagi/Research/RoundViability.lean) — при devEnergy(dev) = 0 и GainOp доказано ρD − ξ ≤ D' и η·devEnergy(dev) = 0; импликативная форма. — `round_exhausted`, `cycle_criterion`
- [RsiCriterion.lean](Hagi/Research/RsiCriterion.lean) — из ρD(t) + βC(t) − ξ(t) ≤ D(t+1) и строгого ξ(t) + (1 − ρ)D(t) < βC(t) следует D(t) < D(t+1). — `rsi_step_growth`

- [ConditionalInformation.lean](Hagi/Research/ConditionalInformation.lean) — Для строго положительной нормированной p на X × (Z × Y) и условной положительной нормированной ссылки q : X → Y → ℝ условная взаимная информация равна ожидаемому логарифму отношения к референсной KL-дивергенции. — `conditionalMutualInformation_eq_expected_log_ratio_sub_reference_kl`
- [CrossModalGap.lean](Hagi/Research/CrossModalGap.lean) — Для непустых конечных X, Y и строго положительной нормированной p : X × Y → ℝ crossModalGap = klDef(p, margX(p)·margY(p)); неотрицательность. — `crossModalGap_eq_kl`, `crossModalGap_nonneg`
- [OmniInvariant.lean](Hagi/Research/OmniInvariant.lean) — На непустых конечных Y1, Y2 для положительной нормированной p: omniStep(C, gIntra, gCross, cComp, cRisk) = C + gIntra + gCross − cComp − cRisk. — `omniStep`
- [OmniState.lean](Hagi/Research/OmniState.lean) — driftTube(ρ, e, d0, t) = ρᵗ·d0 + e·(1 − ρᵗ)/(1 − ρ) при ρ ≠ 1; при 0 ≤ ρ < 1, 0 ≤ e, d0 предел ограничен d0 + e/(1 − ρ), а аддитивный член. — `driftTube_closed`, `drift_limit`, `drift_zero`

- [Schelling.lean](Hagi/Research/Schelling.lean) — localCompatibleDegree считает соседей w с k ≤ compatibility(v, w), а locallySatisfied требует не менее min(k, degree(v)) таких соседей. Нулевой порог и изолированная вершина. — `localCompatibleDegree`, `locallySatisfied`
- [SchellingPercolation.lean](Hagi/Research/SchellingPercolation.lean) — при G ≤ G' локальная удовлетворённость сохраняется только с дополнительной посылкой k ≤ degree(v); без неё квота min(k, degree) может вырасти при. — `locallySatisfied_mono_of_le`

- при s ≥ 0, F > 0, 0 < k < F + s новое F·(1 − k/(F + s)) строго меньше F и неотрицательно; точное отношение соседних приростов. — `cycle_decay_mono`, `cycle_decay_ratio`

- при положительных F, k, s, b, Cm, Cr и √F·(k·Cr) < b·Cm·s индекс rank-канала строго больше movement-индекса. — `channel_switch`

- при посылках h_emp_lip, h_emp_disp_step, a, s ≥ 0 и dispP(0) = 0 доказано dispL(t) ≤ Lam²·s·Σ_{i<t} aⁱ. — `seed_only_disp_bound`

- любой маршрут графа поддерживается однородным historyLaw для supportedRoutingKernel, если его первая вершина принадлежит носителю начального PMF. — `historyLaw_walk_support`

- На конечной решётке определены openAt, openGraph, crossing и равномерная по всем конфигурациям затравки вероятность R. card_Ω равен M^(L·L), а crossing_mono и R_monotone доказывают монотонность по порогу на одном пространстве затравок. — `crossing_mono`, `R_monotone`

- Для чётной затравки на решётке 2×2 доказано отсутствие crossing при пороге 1 и наличие при пороге 2; упаковка примера и строгий скачок R(2, rowTop, rowBot, 1) < R(2, rowTop, rowBot, 2). — `parity_not_crossing1`, `parity_crossing2`, `R_strict_jump`

- Все результаты конечны; бесконечный перколяционный порог и асимптотический закон критической точности здесь не выводятся.

## Hagi/Research/Legacy/

- [HAGICertWitness.lean](Hagi/Research/Legacy/HAGICertWitness.lean) — построены последовательности состояний и числовых параметров, для которых выполнен HAGICert(…, T). Это свидетель совместимости формального контракта на конкретных. — `hagicert_nonvacuous`
- [Nonvacuity.lean](Hagi/Research/Legacy/Nonvacuity.lean) — для midpoint-логитов доказано точное CE(mid) = (CE(z₁) + CE(z₂))/2 − jensenGap(z₁, z₂), а также неотрицательность зазора. — `merge_energy_bridge`
- [NonvacuityHorizon.lean](Hagi/Research/Legacy/NonvacuityHorizon.lean) — при γ ≠ 0 параметрическая траектория одновременно удовлетворяет шагу C(t+1) = C(t) + γ·F(t) и насыщению C(t+1) = C(t) + σ·(C* − C(t)). — `sat_step_laws`

- при 0 ≤ λ, 0 ≤ ν, 0 ≤ epsQ и CorePremises(S, S', epsQ, w) потенциал после перехода не превосходит исходного минус verify.decrease, плюс λ·verify.riskSpend + ν·epsQ. — `master_hagi_core_comparator`

- Та же теорема доказывает точное бюджетное равенство budget(S'.toGrowthState) = budget(S.toGrowthState) − budgetSpend(verify(S.toGrowthState)); все условия CorePremises остаются посылками.

- для любых вещественных a и w : {0..4} → ℝ построены квадратичные состояния, удовлетворяющие CorePremises(quadGen(a), quadGen'(a), 0, w). — `quad_core_premises`

- ‖fderiv(quadE(a), 0)‖ ≤ 1 + |a|; проверено соответствующее неравенство для квантованного скалярного шага с тем же коэффициентом. — `quad_kappa_at0`, `quad_conj13`

- на горизонте 2 фактические поля траектории удовлетворяют CertifiedHAGIInvariant при alpha = 1; capability проходит 1 → 2 → 4, бюджет 100 → 98 → 96. — `certified_invariant_advance_witness`

- если уже доказана граница |H(p) − H(q)| ≤ τ·ln(|V| − 1) + h₂(τ), а также 0 ≤ τ ≤ 1/2, τ ≤ √(kl/2) ≤ 1/2, ln(|V| − 1) ≥ 0 и монотонность binEnt на данном отрезке, то получается та же граница с √(kl/2) вместо τ. — `entropy_continuity_pinsker`

- пакет посылок Trunc(S, λ, ν, Qtarget, Emin, T) заменяет стадийные, бюджетные и нижние энергетические предпосылки; при отдельных SafeQP-окнах и усечённых законах роста он даёт тот же CertifiedHAGIInvariant. — `masterhagi_trunc_of_assumptions`

- для [0,1]-наблюдений, n, eps > 0, alpha, gamma, C0 > 0, rho ≥ 0, начального конуса, принятого моста от средних к γ·D(t) ≤ G(t) и усечённых законов C(t+1) = C(t) + G(t), D', верхнего (1 + alpha) и β-порога выполняется вероятностная импликация: из всех margins ΣX + 2n·eps ≤ ΣY для t < T следует C0·(1 + alpha)ᵀ ≤ C(T) с нижней оценкой вероятности 1 − 2T·e^(−2n·eps²). — `certified_gainprod_takeoff`

- выводят квадратичный joint и квантованный compress из дифференцируемости, ограничений производной и операциональных равенств энергий, а не из свободно назначенных полей. — `core_premises_joint_operational`, `core_premises_compress_operational`

- при заданных границах сертификации стадий, κ·D(t) ≤ E_raw, производственной динамике, начальном конусе kC0 ≤ D0, неотрицательных C, D и условиях связывания коэффициентов получается C0·(1 + (β⁴κ)k)ᵀ ≤ C(T). — `grand_synthesis_weak`

- если LearningKernel даёт capability' ≤ energy' и energy' = energy − growEnergy, а дополнительно growGain ≤ capability' − capability и capability ≥ 0, то growEnergy ≤ energy − growGain. — `grow_premise_derived`

- три конкретных перехода удовлетворяют CertifiedTransition при сумме стадийных рисков как пределе. — `wTraj_certified_family`

- эта непустая траектория с capability 1 → 8 и budget 100 → 94 реализует LinkedHAGIInvariant на горизонте 3 при alpha = 1. — `linkedHAGI_witness`

MasterHAGICore оставлены — живые потребители (MasterHAGICoreOperational_v2, nonvacuity-witness в Hagi/Research/Legacy/Nonvacuity.lean).

- [MasterHAGICoupled.lean](Hagi/Research/Legacy/MasterHAGICoupled.lean) — CoupledHAGIInvariant связывает канал capability непосредственно с состояниями и содержит отдельные неотрицательные spend/risk, векторный probe-floor и бюджетную бухгалтерию.

- при merge-выигрыше G ≥ 0, 0 < L, 0 ≤ eta ≤ 1/L, dnorm² ≤ inner, квадратичной joint-оценке, κ, s, dnormq ≥ 0, dnormq ≤ 1/2 и compress-Lipschitz оценке получается E4 ≤ Emean − (G + eta·dnorm²/2 − κs/2). — `macro_step_decrease`

- при нижней энергии Emin, E(t+1) ≤ E(t) − eta(t)·dn(t)²/2, etamin > 0, eta(t) ≥ etamin, eps > 0 и dn(t)² ≥ eps² горизонт удовлетворяет n ≤ 2(E0 − Emin)/(etamin·eps²). — `safeqp_eps_critical`

- при FullCycleRefinement, alpha, gamma > 0, rho ≥ 0, положительной начальной capability, начальном конусе, γ·D(t) ≤ growGain(t), производственной динамике, потолке (1 + alpha) и β-пороге для t < T capability(S0)·(1 + alpha)ᵀ ≤ capability(S_T). — `state_capability_takeoff`

- из γ·D ≤ Graw и Graw − G ≤ p следует γ·D − p ≤ G. — `quantized_net_gain`

- при kC ≤ D, gamma ≥ 0, γ·D ≤ Graw, Graw − G ≤ p и margin p ≤ gamma·(D − kC) доказывается γ·k·C ≤ G. — `quantized_cone_gain`

- если |w(i) − q(i)| ≤ s/2, то Σᵢ(w(i) − q(i))² ≤ n·(s/2)²; при s, κ ≥ 0 и dE ≤ κ·√Σ(w − q)² получается dE ≤ κ·√n·s/2. Lipschitz-условие остаётся h_emp_-посылкой. — `quant_residual_norm`, `quant_energy_bridge`

## scripts/bench_bridge.py

- Режимы: certified snap-GD (drop>0 COMMIT / HOLD), `forgetA=0` bit-exact asserts, drift-детект, EB-телеметрия, негативы.
- `--mode universal-loop`: линейных законов на реальном корпусе нет (0/113); Lean: `universal_loop_corpus_mono`.
- `--mode self-compress-loop`: `params ≤ 2·K·d`; Lean: `selfCompressParams`, `self_compress_params_bounded`, `self_compress_loop_sound`.
- `--mode distill`: `distillAdapter`, `constant_distill_exact` (CE кластеров 0 бит-в-бит); контраст `symbolic_storage_cheaper`.
- `--mode mini-hagi-v3`: Lean `v3_assembly_sound`.
- `--mode adapter-transfer`, `--mode adapter-transfer-auto` (probe-A/B гейт с rollback): Lean `gate_char`, `auto_transfer_gate_sound` ([AutoTransferGate.lean:80](Hagi/Theory/AutoTransferGate.lean), [AutoTransferGate.lean:139](Hagi/Theory/AutoTransferGate.lean)).
- `--mode band-check`: Lean `softDef_shift`, `bandDescribes_of_pointwise`, `bernoulliBandDescribes` ([TrainerBenchmark.lean:140](Hagi/Theory/TrainerBenchmark.lean), [TrainerBenchmark.lean:155](Hagi/Theory/TrainerBenchmark.lean), [TrainerBenchmark.lean:169](Hagi/Theory/TrainerBenchmark.lean)).
- `--mode transfer-gate-certified` (bench_bridge.py:12442, :12450): warm допустим ⟺ `start_gap = f(θA) − f(0) ≤ n·nlBudget`; `L = 2·trace(H̄)`, `G` — измеренный `max ‖grad‖²` (посылка). Sufficient ≠ iff: adversarial — quad-iff cold, smooth-гейт допускает warm.
- auto-LR (bench_bridge.py:12170): `γ = 1/(2·trace(H̄))` по `nl_drop_optimal`; телеметрия `steps_drop_vs_bound`.
- `--mode generate-hier` (bench_bridge.py:13051): `hier_span`; `--cost-regime` (bench_bridge.py:13150): `cost_regime_w`.
- growth gate (bench_bridge.py:5862, :5882): G² — сумма квадратов fd-градиентов, L — выборочная кривизна (proxy); при L = 0 → GROW fail-closed. — `growth_gate_measure`
- `--gate-test` (bench_bridge.py:5952): 6 синтетик STAY/GROW.
- `--mode certified-warmup-sim` (`certified_warmup_sim_run`): certified warm-up против plain Adam на adapter-grow.

### Hagi/Optimization/PolarExpressCert.lean — 3mm-форма

- **Идея.** Квинтика шага `X⁵ = (X·Xᵀ)·((X·Xᵀ)·X)` — три умножения вместо четырёх (чистая ассоциативность).
- **Статус.** DERIVED.
- **Формулы.**
  - `X·Xᵀ·(X·Xᵀ·X) = X·(XᵀX)·(XᵀX)`. — `polar_3mm_eq`
  - `(XᵀX)² = Xᵀ·(X·Xᵀ)·X`. — `polar_3mm_gram`

### Hagi/Optimization/Momentum.lean — антикогерентный сброс

- **Идея.** Шаг `−(g + μ·m)` идёт против градиента ⇔ `μ·⟨m,g⟩ ≤ −‖g‖²`; сброс `m ← g` восстанавливает спуск.
- **Статус.** DERIVED.
- **Формулы.**
  - `⟨−(g + μm), g⟩ ≥ 0 ⇔ μ·m·g ≤ −g²`. — `anti_coherent_reset`
  - после сброса: `⟨−(g + μg), g⟩ = −(1+μ)·g²`. — `anti_coherent_reset_descends`

### Hagi/Probability/Optimality.lean — определение оптимальности и критерий U = L

- **Идея.** «Оптимальная архитектура» должна быть определена, прежде чем доказываться: конфигурация оптимальна на классе задач `𝒞` при бюджете `B`, если (а) она в бюджете, (б) её дефицит на каждой задаче класса `≤ L` (верхняя граница), (в) `L` — нижняя граница: любая конфигурация того же бюджета проигрывает `≥ L` на какой-то задаче. Критерий U = L даёт минимакс-доминирование (`optimal_minimax`); определение конструктивно, без sup.
- **Статус.** DERIVED (определение; U = L для точечных источников; `skip_optimal_on` — U = L = δ для bigram-скипа на однозадачном классе с adversarial-конкурентами; для полной HAGI_v2-конфигурации — не доказан; алгоритм обучения — `bayesDisc_minimax`: байесовский риск a²/2 для всех алгоритмов в дискретной модели; для линейных — `sgd_minimax_linear`, `bayesT_minimax_linear`).
- **Формулы.**
  - дефицит `D : Config → Task → ℝ`, верхняя граница `UpperBound`, нижняя `LowerBound`, оптимальность `IsOptimal`. — `Deficit`, `UpperBound`, `LowerBound`, `IsOptimal`
  - оптимальная конфигурация минимаксно доминирует: для любой другой конфигурации того же бюджета найдётся задача, где оптимальная не хуже. — `optimal_minimax`
  - дефицит оптимальной `≤ L` на каждой задаче. — `optimal_le_lower`
  - нижняя граница достигается на каждой конфигурации бюджета. — `lower_attained`
  - две оптимальные конфигурации ограничены `L` на каждой задаче. — `optimal_same_bound`
  - нижняя граница по допустимым конфигурациям. — `LowerBoundOn`, `IsOptimalOn`
  - **инстанциация 1**: на классе точечных источников `δ_v` дефицит `KL(δ_v‖q) = −ln q v`; равномерный предиктор `u = 1/|V|` даёт `ln|V|` на каждом `v`, а любой допустимый `q` проигрывает `≥ ln|V|` на каком-то `v₀` (`minimax_single_lower`) — **равномерный предиктор оптимален** (U = L = ln|V|). — `pointDeficit`, `pointDeficit_eq`, `uniform_optimal_point`
  - **нижняя граница по классу аппроксимантов** (LowerBoundOn-инстанс для bigram-скипа): если у источника есть строка `x₀` с `p(x₀)·(Σ_y p(y|x₀)·|Δ|/2)² ≥ τ` для любого допустимого `q` (маргинал сохранён, `|Δ| ≤ 1`), то `KL(p‖q) ≥ τ/4` для всех таких `q` — `L = τ/4` не зависит от `q`. — `lower_bound_on_approximants`
  - **верхняя граница для аппроксиманта с равномерной невязкой**: при сохранённом маргинале и `|Δ_xy| ≤ δ` всюду `KL(p‖q) ≤ δ` (chain rule + `kl_le_of_logit_frob`). — `upper_bound_of_row_residual`
  - **честный статус U = L для скипа**: верх `δ` и низ `τ/4` для конкурентов с adversarial-строкой `τ ≥ 4δ` доказаны, но `IsOptimalOn` требует `L ≤ KL(p‖q*)` и для самой `q*` — то есть задачу с дефицитом ровно `δ`; в общем случае доказано только `U ≤ δ` и `L = τ/4` по подклассу конкурентов, `U = L` для HAGI_v2-конфигурации **не доказан**. — parked (см. NOTES)
  - **относительная оптимальность** `IsOptimalUpTo` (конкуренты проигрывают ≥ L; без `L ≤ D config`): `IsOptimalOn` ⇒ `IsOptimalUpTo`. — `IsOptimalUpTo`, `IsOptimalOn.toUpTo`
  - **первая теорема оптимальности для bigram-скипа** `skip_optimal_up_to`: на классе аппроксимантов (маргинал `p₀` сохранён, `|Δ| ≤ 1`) с adversarial-строкой `≥ 4δ` у каждого конкурента, аппроксимант с равномерной `|Δ| ≤ δ` даёт дефицит `≤ δ` на `p₀`, а каждый конкурент — `≥ δ` (через `lower_bound_exists_row`). Посылка adversarial — условие на класс, не на алгоритм; `IsOptimalOn` (U = L) здесь недостижим. — `lower_bound_exists_row`, `skip_optimal_up_to`
  - **задача с дефицитом ровно `δ`**: `klPair ε = KL((½+ε, ½−ε)‖u)` непрерывна на `[0, ½]` (через `Real.negMulLog`), `0` в нуле, `ln 2` на конце ⇒ для любого `δ ≤ ln 2` найдётся `ε` с `klPair ε = δ` (IVT). — `klPair`, `klPair_zero`, `klPair_half`, `klPair_eq`, `continuousOn_klPair`, `exists_klPair_eq`, `klDef_pair_eq_klPair`
  - **абсолютная оптимальность скипа `IsOptimalOn`** (однозадачный класс `{p₀}`): если аппроксимант имеет дефицит ровно `δ` на `p₀` (достижимо по IVT), а каждый конкурент — adversarial-строку `≥ 4δ`, то `U = L = δ`. — `skip_optimal_on`
  - **оптимальность на семействе задач** (общая условная таблица, тот же маргинал): верх `δ` равномерно по семейству (невязка аппроксиманта зависит только от условных), низ `δ` на `p₀` ⇒ `IsOptimalOn` с `L = δ` при `KL(p₀‖qOpt) = δ`. — `skip_optimal_on_family`
  - **модельный минимакс для алгоритма обучения**: одномерная квадратичная, один шумный градиент `g = −θt + ξ`, класс линейных оценок `θ₁ = b·g`; дефицит `(1+b)²θt² + b²σ² ≥ θt²σ²/(θt²+σ²)` для всех `b`, равенство при `b* = −θt²/(θt²+σ²)` — U = L в классе линейных оценок, оптимальный learning rate. — `sgdDeficit`, `sgdDeficit_eq`, `sgd_lower`, `sgd_optimal_step`, `sgd_minimax_linear`
  - **байесовский риск с приором** (`E θt = 0`, `E θt² = σ₀²`): `(1+b)²σ₀² + b²σ² ≥ σ₀²σ²/(σ₀²+σ²)` для всех `b`, равенство при `b* = −σ₀²/(σ₀²+σ²)` — совпадает с гауссовым байесовским риском; U = L в классе линейных оценок с приором. — `bayesDeficit`, `bayes_lower`, `bayes_optimal_step`, `bayes_minimax_linear`
  - **многошаговый байесовский риск (скорость `1/T`)**: после `T` наблюдений линейная оценка `b·ḡ` имеет риск `(1+b)²σ₀² + b²σ²/T ≥ σ₀²(σ²/T)/(σ₀² + σ²/T) = σ₀²σ²/(Tσ₀² + σ²)`, равенство при `b* = −σ₀²/(σ₀² + σ²/T)`; риск монотонно убывает по `T`. U = L в классе линейных оценок. — `bayesTDeficit`, `quad_min_identity`, `bayesT_lower`, `bayesT_optimal_step`, `bayesT_minimax_linear`, `bayesT_risk_eq`, `bayesT_risk_mono`
  - **дискретный байесовский риск для всех алгоритмов**: `θt, ξ ∈ {±a}`, `g = −θt + ξ`; при `g = 0` (вер. ½) `θt` неразличим ⇒ любой `A` имеет `E[(A(g) − θt)²] ≥ a²/2`, достигается `bayesDiscOpt` (восстановление на `±2a`, `0` на `0`). Совпадает с гауссовым риском при `σ₀ = σ = a`. — `bayesDisc`, `bayesDisc_eq`, `bayesDisc_lower`, `bayesDiscOpt`, `bayesDisc_opt`, `bayesDisc_minimax`
  - **многошаговый дискретный байесовский риск для всех алгоритмов (T = 3)**: два исхода `(a, ξ≡a)` и `(−a, ξ≡−a)` дают одинаковое наблюдение `g ≡ 0` ⇒ любой `A` имеет риск `≥ a²/8 = a²/2^T` (экспоненциальная скорость); лемма `two_le_sum_of_nonneg` выделяет два слагаемых неотрицательной суммы. достигается `bayesDiscTOpt` (первый ненулевой `g_i ⇒ θt = −g_i/2`) ⇒ минимакс для всех алгоритмов. — `bayesDiscT`, `two_le_sum_of_nonneg`, `bayesDiscT_lower`, `bayesDiscTOpt`, `obsVal`, `obsVal_eq`, `bayesDiscTOpt_recovery`, `all_zero_iff`, `bayesDiscT_opt`, `bayesDiscT_minimax`, и как `IsOptimalOn` (U = L): `disc_optimal_on`, `discT_optimal_on`
  - **Le Cam two-point, общая форма без распределений**: если `p x₀ ≥ α` и `q x₀ ≥ α`, то любой `A` имеет `∑ p (A−θ₀)² + ∑ q (A−θ₁)² ≥ α (θ₁−θ₀)²/2` — общий корень дискретных минимаксов. — `single_le_sum_of_nonneg`, `leCam_two_point`; проверка общности: `bayesDisc_lower'` — пере-доказательство через Le Cam (`gOf`, `X = Fin 3`, веса 1). Нормированная версия (ответ в `V → ℝ`): `α‖θ₁−θ₀‖²/2` при общей точке; из неё выведен `bayesCatT_lower'` (категориальный minimax — тоже Le Cam). — `sqNorm`, `leCam_two_point_norm`, `catLoss_eq_sqNorm`, `sqNorm_orth`, `bayesCatT_lower'`; много общих точек: `(∑_{x∈S} α x)(θ₁−θ₀)²/2 ≤ риски` — измельчение сетки не портит границу (дискретизация непрерывного Le Cam). — `leCam_point`, `leCam_multi_point`, `leCam_grid_refine` (измельчение сетки `S ⊆ S'`, `α ≤ α'` не уменьшает границу — дискретный аналог предельного перехода)
  - **категориальный риск для всех алгоритмов** (словарь `V`, 3 наблюдения, шум-замена с вер. ½): исходы `(v₁, все шумовые = v₂)` и `(v₂, все точные)` дают одно наблюдение ⇒ любой `A` имеет риск `≥ 1/(|V|·(2|V|)³)` — экспоненциальная скорость по числу наблюдений (для словаря HAGI_v2 класс восстанавливается точно с вер. `1 − 2^{−T}`). — `catLoss`, `catObs`, `bayesCatT`, `catLoss_eq`, `bayesCatT_lower`
### Hagi/Probability/ZeroFailureCert.lean — нижняя граница по ёмкости (no-free-lunch)

- **Идея.** Любое семейство из `M` внутренних бернуллиевских предикторов проигрывает ≥ `1/(4(M+1)²)` на каком-то источнике: `ε`-калибровка на всём классе требует `M ≥ 1/(2√ε) − 1` предикторов на контекст. Первая нижняя граница в дереве — ёмкость DERIVED из цели, не FREE.
- **Статус.** DERIVED.
- **Формулы.**
  - `1 ≤ |↑j − ↑j'|` для различных `j, j' : Fin (n+1)`. — `cast_dist`
  - `bern c`, `∑ bern c = 1`, `TV(bern c, bern d) = |c − d|`. — `bern`, `bern_pos`, `bern_sum`, `tv_bern`
  - для любых `M` и `q : Fin M → ℝ` из `(0,1)` найдётся `c ∈ (0,1)` с `1/(4(M+1)²) ≤ KL(bern c ‖ bern (q i))` для всех `i`. — `nfl_bernoulli_count`
  - по контекстам: если на каждом из `N` контекстов есть `M` предикторов, найдётся источник `c : Ctx → (0,1)` с суммарным дефицитом `≥ N/(4(M+1)²)` против любого выбора предиктора по контексту; при бюджете `B` (`N·M ≤ B`) — `≥ N/(4(B/N+1)²)`: `ε`-калибровка на всех контекстах стоит `≥ N·(1/(2√ε) − 1)`. — `nfl_context_count`
  - на любом алфавите `|V| ≥ 2`: разрез сохраняет KL-проигрыш (`KL(Bern(p(A)) ‖ Bern(q(A))) ≤ KL(p‖q)`), поэтому `M` строго положительных распределений на `V` проигрывают ≥ `1/(4(M+1)²)` на некотором `p` — константа не зависит от `|V|`. — `kl_push_bool`, `nfl_alphabet_count`
  - бюджет: при общем бюджете `B` распределений на `N` контекстах (`N·M ≤ B`) найдётся источник с дефицитом `≥ N²/(4(B+N)²)` — квадратичный рост по `N = |V|^k`: `ε`-калибровка на k-марковском классе требует объёма, растущего как `|V|^k`. — `nfl_budget`
  - по числу шагов (вычислительная): если дефицит убывает за шаг не более чем на `δ` (`p t − δ ≤ p (t+1)`), то для уменьшения на `G` нужно `T ≥ G/δ`; `δ` ограничен устойчивостью шага ⇒ `T ≥ G/δ_max` — DERIVED. — `steps_lower_bound`
  - клип логитов замораживает хвост: `min(max y (−c)) c` вне `[−c, c]` имеет производную `0`, поэтому на позициях с `|logit| > c` эффективный спуск `δ = 0` и по `steps_lower_bound` (`T ≥ G/δ`) они не исправляются обучением — клип только на инференсе (HAGI_v2 4657eab). — `clip_deriv_zero_right`, `clip_deriv_zero_left`, `clip_freezes_tail`
  - верхняя граница дефицита через логиты (мост к Eckart–Young): если `ln(p/q) ≤ |Δ| ≤ δ` и `Δ² ≤ δ²`, то `KL(p‖q) ≤ δ`; для PMI-скипа ранга `r` невязка `ΔPMI` ограничена хвостом сингулярных чисел (`eckart_young_frobenius`) — дефицит bigram-скипа модельный (ранг), не NFL. — `kl_le_of_log_ratio`, `entry_sq_le_frobSq`, `kl_le_of_logit_frob`
  - нижняя граница max-невязки: для матрицы `m×n` найдётся элемент с `A i j² ≥ ‖A‖_F²/(mn)` (среднее по строкам, затем по столбцам) — кирпич для нижней KL-границы низкоранговых аппроксимантов (Eckart–Young: `‖Δ‖_F ≥ σ_{r+1}`). — `entry_sq_ge_frob_div`
  - точечный источник на плохой ячейке: если `ln p − ln q ≥ δ` в `(x₀, y₀)`, то `KL(δ_{(x₀,y₀)}‖q) = −ln q ≥ δ − ln p` — нижняя KL-граница для аппроксиманта с недооценкой в ячейке. — `kl_point_ge_of_residual`
  - **структурная нижняя граница недооценивающего аппроксиманта**: если `Δ = ln p − ln q ≥ 0` всюду и `‖Δ‖_F ≥ σ`, то найдётся ячейка с точечным источником, у которого `KL ≥ σ/√(card X · card Y) − ln p` (для `SVD_r(PMI)` в роли `σ` — хвост `σ_{r+1}` по Eckart–Young). Ограничение: верно при недооценке (`q ≤ p`); переоценённые ячейки точечный тест не ловит. — `entry_sq_ge_frob_div'`, `kl_lower_of_frob_residual'`
  - Пинскер в квадрате: `KL(p‖q) ≥ ¼·‖p−q‖₁²`. — `kl_ge_quarter_l1_sq`
  - хорда экспоненты на `[0,1]`: `1 − e^{−Δ} ≥ Δ/2` (выпуклость, `2 < e`). — `one_sub_exp_neg_ge_half`
  - **взвешенная невязка**: при `|ln p − ln q| ≤ 1` имеем `|p − q| ≥ p·|ln p − ln q|/2` — мост от KL-хвоста по строке к `p`-взвешенной невязке логитов (ловит редкие контексты, в отличие от равномерной сетки). — `abs_sub_ge_half_log_ratio`
  - **строчная нижняя граница скипа**: при `|Δ_y| ≤ 1` в строке `KL(p(·|x)‖q(·|x)) ≥ ¼·(Σ_y p(y|x)·|Δ_y|/2)²` — `p`-взвешенная невязка логитов; структурная нижняя граница для `SVD_r(PMI)`-скипа (в отличие от равномерной `σ/√(mn)` ловит редкие контексты с большим `p`-взвешенным хвостом). — `kl_row_lower_weighted`
  - **условный скип с сохранением маргинала**: `KL(p‖q) = Σ_x p(x)·KL(строка)` (`klDef_chain`, маргинальный член = 0) ⇒ `KL ≥ ¼·Σ_x p(x)·(Σ_y p(y|x)·|Δ_xy|/2)²` при `|Δ| ≤ 1` — структурная нижняя граница `SVD_r(PMI)`-скипа, взвешенная по массе контекста. — `kl_cond_skip_lower_weighted`
  - DPI без строгой положительности: для `0 ≤ ρ, γ` с `support ρ ⊆ support γ` pushforward вдоль `T` не увеличивает KL (нули `ρ` дают `0` с обеих сторон); закрывает парковку indep_gap_push_le (parked) (зазор независимого предиктора на `(X, T(Y))` ≤ зазора на `(X, Y)` даже при несюръективном `T`). — `fiber_le`, `kl_push_le_nonneg`
  - **DPI для зазора**: `mutualGap (pushSnd T p) ≤ mutualGap p` для неотрицательного `p` — произведение маргиналов коммутирует с pushforward, поэтому зазор независимого предиктора на `(X, T(Y))` не больше зазора на `(X, Y)` даже при несюръективном `T` (парковка закрыта). — `marg1`, `marg2`, `pushSnd`, `marg1_pushSnd`, `marg2_pushSnd`, `fiber_pushSnd`, `mutualGap`, `indepProd_pushSnd`, `mutual_gap_pushSnd_le`
  - выбор ранга скипа — DERIVED: `tail r = sqrt(Σ_{r≤i≤R} σ i²)` монотонно по `r`; если `tail rmax ≤ ε`, существует минимальный `r` с `tail r ≤ ε` — ранг PMI-скипа функция `ε_target` и спектра, а не FREE = 8 (измерено в HAGI_v2: tail₈ 0.9–1.2 nat, tail₁₆ 0.6–1.0). — `tail_sqrt_mono`, `rank_select_exists`
  - **точное U = L для одного предиктора**: для любого `q` найдётся `v₀` с `ln|V| ≤ −ln q v₀` (вырожденный источник даёт `KL ≥ ln|V|`), а равномерный `u` даёт `KL(p‖u) = ln|V| − H(p) ≤ ln|V|`: minimax по одному предиктору равен ровно `ln|V|` (первое совпадение верхней и нижней границы в дереве). — `minimax_single_lower`, `ent_nonneg'`, `minimax_single_upper`
  - Дженсен для равномерного на части: `KL(U_A ‖ q) ≥ −ln q(A)` (`log_sum_ineq_on`) — информационное содержание выбора части не меньше логарифма её q-массы. — `kl_uniform_ge`
  - массы разбиения: для дизъюнктного покрытия `A j` и любого распределения `q` сумма `q(A_j)` по частям равна 1. — `sum_mass_partition`
  - Дженсен по предикторам: `(1/M) Σ −ln q_i(A) ≥ −ln((1/M) Σ q_i(A))` — средний дефицит не меньше дефицита средней массы. — `jensen_avg_mass`
  - **minimax по `M` предикторам**: для разбиения алфавита на `M` непустых частей найдётся часть `j` со средним по предикторам дефицитом `≥ ln M` — `M` предикторов не могут быть совместно калиброваны на всём симплексе лучше `ln M` в среднем (с `nfl_budget`: ёмкость растёт, а дефицит ограничен снизу логарифмом числа частей). — `minimax_partition_avg`
  - следствие: если `M` предикторов на каждой равномерной части разбиения имеют дефицит `≤ ε`, то `ln M ≤ ε` — совместная калибровка на всех частях ограничивает их число сверху `e^ε`. — `calib_partition_bound`
  - **второй U = L (вырожденный класс)**: если `M` квази-вырожденных предикторов дают каждой точке массу `≥ c/M`, то на `δ_{v_j}` средний дефицит `≤ ln(M/c)`; с нижней `ln M` minimax ∈ `[ln M, ln(M/c)]` и при `c → 1` — точное совпадение. — `degenerate_avg_upper`
