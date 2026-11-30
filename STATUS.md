# STATUS — доказанные результаты по файлам

Главная теорема каждого Lean-файла корневого замыкания `Hagi.lean` словами: утверждение, существенные условия, граница утверждения. Формулировки — в исходниках; этот файл их не заменяет.

Три уровня результатов:

1. **Математическая база** — безусловные конечные утверждения.
2. **Условные сертификаты** — свойства шага или траектории из явно перечисленных посылок.
3. **Мосты** — связывают посылки сертификатов с конкретными моделями.

Вне корневого замыкания (собираются целью `Hagi.Research` / `Hagi.Benchmarks`): `Hagi/Research/` — исследовательские модели, `Hagi/Research/Legacy/` — архив, `Hagi/Benchmarks/` — демонстрационные свидетели.

## Hagi/Architecture/

- [AlignedMerge.lean](Hagi/Architecture/AlignedMerge.lean) — `frobSubord`: для вещественной матрицы `M` и вектора `w` выполняется `(M *ᵥ w) ⬝ᵥ (M *ᵥ w) ≤ frobSq M · (w ⬝ᵥ w)`.
- [Configuration.lean](Hagi/Architecture/Configuration.lean) — `config_storage_beats_dense`: при `N · r < d` и `0 < d` хранение `(N · r) · d` параметров строго дешевле `d · d`.
- [CortexFiber.lean](Hagi/Architecture/CortexFiber.lean) — `fiberCross`: из `Uᵀ · V = 0` следует `(U *ᵥ z) ⬝ᵥ (V *ᵥ w) = 0`.
- [ManifoldHyperConn.lean](Hagi/Architecture/ManifoldHyperConn.lean) — `IsRowStochastic` / `IsDoublyStochastic`: premise-form гипотезы (неотрицательные элементы, суммы строк = 1, суммы столбцов = 1); Sinkhorn-балансировка не нужна и не утверждается.
- [FactorRank.lean](Hagi/Architecture/FactorRank.lean) — `nonnegFactorization M k` означает точное разложение `M = W · H` с поэлементно неотрицательными `W`, `H`; `nonnegRank M` задаёт наименьшую допустимую внутреннюю размерность.
- [FactorizedMerge.lean](Hagi/Architecture/FactorizedMerge.lean) — `factorized_error_bound`: на конечном непустом `ι`, если для каждого `i` выполнено `‖R i - (W i - C)‖ ≤ δ i`, то `‖fullMerge W - (C + meanResidual R)‖` не превосходит среднего
- [Heterarchy.lean](Hagi/Architecture/Heterarchy.lean) — `no_global_ranking`: обращение доминирования `a` над `b` в одном контексте и `b` над `a` в другом несовместимо ни с одним `RankingConsistent`.
- [LiveDelta.lean](Hagi/Architecture/LiveDelta.lean) — `block_rank_le`: ранг низкорангового блока `Aᵀ · B` не превосходит `Fintype.card r`.
- [OrthoInjection.lean](Hagi/Architecture/OrthoInjection.lean) — `fiberSplitOrtho`: при `IsOrthoCol U` остаток проекции удовлетворяет `Uᵀ · (A - U · (Uᵀ · A)) = 0`.
- [ResidualSplit.lean](Hagi/Architecture/ResidualSplit.lean) — `residual_gate_two_sided`: по определению `ResidualGateOn η E C P ↔ η · E - C - P > 0`.

- `projI U = U·Uᵀ`, `projR U = 1 − U·Uᵀ`; `projI_add_projR`
  (P_I + P_R = 1 exactly), `projI_idem`/`projR_idem`
  (idempotence under `IsOrthoCol U`).

## Hagi/Audit/

- при положительных `Bn`, `t0`, `c`, `B` и `B^2 = Bn · t0 / c` выполняется `c · B + Bn · t0 / B = 2 · √(c · Bn · t0)`. — формализация: `amgm_equality`

- при `0 < c`, `0 < B`, `0 ≤ Bn`, `0 ≤ t0` равенство в этой оценке обратно влечёт `B^2 = Bn · t0 / c`. — формализация: `amgm_uniqueness`

- при `0 < B`, неотрицательных `Bn`, `t0`, `c` величина `(1 + Bn / B) · (t0 + c · B)` не меньше `t0 + c · Bn + 2 · √(c · Bn · t0)`. — формализация: `batch_T_min`

## Hagi/Optimization/

- для вероятностного `p`, потерь `0 ≤ l i ≤ 1` и `0 ≤ eta ≤ 1` сумма `Σ_i p i · e^(-eta · l i)` не превосходит `1 - eta · Σ_i p i · l i + eta ^ 2 / 2`. — формализация: `hedge_step`

- если `0 ≤ 1 + u t` для всех `t`, то `∏ t < T, (1 + u t) ≤ e^(∑ t < T, u t)`. — формализация: `hedge_telescope`

- при `0 < K`, `0 < eta` и посылке hsurv выполняется `A - Lstar ≤ Real.log K / eta + eta · T / 2`. — формализация: `router_regret_bound`

- [OptimizerVariants.lean](Hagi/Optimization/OptimizerVariants.lean) — `acc_mono`: `adagradAcc g t ≤ adagradAcc g (t+1)`.
- [EF21Quantizer.lean](Hagi/Optimization/EF21Quantizer.lean) — `IsContractive`: контракт контрактного компрессора `‖C u − u‖₂² ≤ (1−α)²‖u‖₂²` на plain-носителе `n → ℝ` (суммы квадратов явно). Доказанные инстансы: identity (α=1), нулевой компрессор

- [Checkpoint.lean](Hagi/Optimization/Checkpoint.lean) — `ckpt_mem_floor`: для вещественных `0 < k n` `2*√n ≤ k+n/k`.
- [ComputeScaling.lean](Hagi/Optimization/ComputeScaling.lean) — `compute_scaling_lower_bound`: при `0 < a b m n` `(√a+√b)^2/(m+n) ≤ a/m+b/n`; `compute_scaling_bound_attained` достигает равенства при `m=√a*s`, `n=√b*s`, `0 < s`.
- [DREAM.lean](Hagi/Optimization/DREAM.lean) — `dream_tau_extrapolation`: если `nu = (2*tau+1)-1/2`, то `‖dreamY s-s.x‖ = (2*tau+1/2)*‖s.x-s.xPrev‖`.
- [DirectionPacking.lean](Hagi/Optimization/DirectionPacking.lean) — `welch_bound_core`: для единичных `u : Fin M → F` в конечномерном вещественном пространстве с `OrthonormalBasis (Fin d)`, `2 ≤ M`, `0 < d` и `|⟪u i,u k⟫| ≤ μ` для `i≠k`
- [GraphDistanceRouting.lean](Hagi/Optimization/GraphDistanceRouting.lean) — Если в конечном графе `G` каждая вершина достигает target, то носитель нецелевой строки ядра кратчайшего пути равен `shorterNeighborFinset`; `dist_add_one_eq_of_mem_support` доказывает
- [InexactContraction.lean](Hagi/Optimization/InexactContraction.lean) — `inexact_contraction_halt`: при `0 < q < 1`, `0 ≤ ε`, `x(k+1)≤q*x k+ε`, `0 < B`, `x0≤B` и `q^K < (τ-ε/(1-q))/B` доказано `x K < τ`.
- [LRSchedule.lean](Hagi/Optimization/LRSchedule.lean) — Для непустого конечного индекса `polyWeights C eps` неотрицательны и суммируются в `1`. При `0 < eps` и `C u < C w` теорема `polyWeights_strict_mono` даёт

- [Momentum.lean](Hagi/Optimization/Momentum.lean) — `momentum_floor`: при `0 < q`, `0 ≤ β δ`, `q+β<1` и `e(k+1)≤q*e k+β*e(k-1)+δ` ошибка ограничена полом `δ/(1-q-β)` плюс затухающий член с `momentumRate q β`.
- [MomentumHB.lean](Hagi/Optimization/MomentumHB.lean) — `hb_discriminant_interval`: при `0 < β < 1` и `(1-√β)^2 ≤ η*μ ≤ (1+√β)^2` дискриминант неположителен; `hb_root_modulus` для корня `λ²-tλ+β=0` с `0 < β` и дискриминантом `≤0` даёт
- [NeuronAlloc.lean](Hagi/Optimization/NeuronAlloc.lean) — `neuron_alloc_lower_bound`: для положительных `c i n i N` и `Σn=N` `(Σ√c i)^2/N ≤ Σ(c i/n i)`.
- [PLConvergence.lean](Hagi/Optimization/PLConvergence.lean) — `pl_linear_convergence`: при `0 < L`, `0 < μ ≤ L`, `Estar≤E t`, `E(t+1)≤E t-G t/(2L)` и `2μ*(E t-Estar)≤G t` `E t-Estar≤(1-μ/L)^t*(E0-Estar)`.
- [RobbinsMonro.lean](Hagi/Optimization/RobbinsMonro.lean) — `robbins_monro_decay`: при `0 ≤ x 0`, `0 ≤ η k ≤ 1`, рекурсии `x (k+1) ≤ (1-η k)*x k` и `Tendsto (fun n => ∑ k ∈ range n, η k) atTop atTop` для любого `ε > 0` найдётся `T`, после которого

- [SphericalDamping.lean](Hagi/Optimization/SphericalDamping.lean) — `chordal_residual_eq`: для единичных `u v` выполнено `1 - ⟪u,v⟫ = (1/2)*‖u-v‖^2`.
- [SubspaceGrowth.lean](Hagi/Optimization/SubspaceGrowth.lean) — `projResidual u v = v - Σ_i ⟪u i,v⟫ • u i`. Для единичного попарно ортогонального семейства остаток ортогонален каждому `u i`, выполнено `projResidual_self_inner`, а `projResidual_le_norm`

- если `0 < δ`, `C(k+1)≤C k-δ` и — формализация: `adaptive_cycle_expansions`
  `0 ≤ C j` для всех индексов, то для любого `N`
  `(N : ℝ) ≤ C 0/δ`.

- `routingKernelSupported` (Hagi/Optimization/PercolationPath.lean:39): носитель строки ядра — ровно рёбра графа `∀ a b, b ∈ (K a).support ↔ G.Adj a b`; `historyLaw_walk_pos` (Hagi/Optimization/PercolationPath.lean:75): для поддержанного ядра `K`, walk `w` и старта в носителе `0 < historyLaw initial (fun _ => K) w.length w.length (walkVertex w)`.
- `vacantGraph` (Hagi/Optimization/PercolationPath.lean:106): решётка `grid L = Fin (L+1) × Fin (L+1)`, соседство Манхэттена, сайт открыт ⟺ `ω c ≠ q`; `crosses_pos` (Hagi/Optimization/PercolationPath.lean:125): пересечение связной компоненты от отмеченного верхнего множества до нижнего + поддержанное ядро ⇒ `∃ a b w, top a ∧ bottom b ∧ 0 < historyLaw (PMF.pure a) (fun _ => K) w.length w.length (walkVertex w)`.
- Мост к оптимизации: путь спуска = перколяция ландшафта. `kernelDescentPath` (Hagi/Optimization/PercolationPath.lean:204) — траектория с шагами в носителе `K` и строгим убыванием `f`; `descentPath_apply_pos` (Hagi/Optimization/PercolationPath.lean:238): при `0 < T` ⇒ `∃ ω, 0 < historyLaw (PMF.pure a) (fun _ => K) T T ω ∧ (строгий спуск) ∧ f b < f a`; `descentPath_drop` (Hagi/Optimization/PercolationPath.lean:178): `descentPath f T a b` и `0 < T` ⇒ `f b < f a`.
- `exists_descentGraph_edge_of_useful_step` (Hagi/Optimization/PercolationPath.lean:230): сертифицированный первый шаг `f (a + η•d) < f a` — ребро `descentGraph f (fun x => x + η•d)`. Ядро с точной строгой поддержкой нетотально на конечном `V` (нет бесконечного спуска), поэтому поддержка односторонняя (`supportedDescentKernel`, `descentKernelFullSupport`, `descentOrStayKernel`); вероятности попадания в точку и порога перколяции нет. Код-мост: next (графовой маршрутизации в HAGI_v2 @ca52eb4 нет).

## Hagi/Autonomy/

- [Insight.lean](Hagi/Autonomy/Insight.lean) — `tldr_two_tier_safety`: если `B.mulVec x = 0`, то `(A · B).mulVec x = 0`; если дополнительно `kl ≤ ⟪dW, F dW⟫_ℝ / 2` и `⟪dW, F dW⟫_ℝ ≤ 2 · eps`, то `kl ≤ eps`.
- [ParetoController.lean](Hagi/Autonomy/ParetoController.lean) — `pareto_validity`: при `0 < omega i` для всех координат из `0 < dirTau u omega a` следует `0 < u a i`.
- [SupervisorSafety.lean](Hagi/Autonomy/SupervisorSafety.lean) — `capacity_member_mono`: при положительных `A`, `N`, α, `b1`, `b2` и `b1 < b2` член `capMember A b N alpha` строго убывает по `b`.
- [SupervisorViability.lean](Hagi/Autonomy/SupervisorViability.lean) — `halving_mistake_bound`: если список примеров `L` реализуем некоторой гипотезой из конечного `H`, то `2 ^ mistakeCount H L ≤ H.card`.
- [TTTStability.lean](Hagi/Autonomy/TTTStability.lean) — `ttt_bibo`: из `abs W ≤ 1` следует `abs (W ^ T · x) ≤ abs x` для любого натурального `T`.

## Hagi/Budget/

- [AnytimeCondensation.lean](Hagi/Budget/AnytimeCondensation.lean) — `pointwise_upper_band`: при `0 < T`, если ни для одного `v` не существует `t < T` с `μ + u ≤ g v`, то `g v < μ + u`.
- [BatchCap.lean](Hagi/Budget/BatchCap.lean) — `sfo_global_min`: при `0 ≤ X`, `0 < c`, `0 ≤ Y` и `Y / c < s` точка `criticalS c Y` минимизирует `sfoCost X c Y` по таким `s`.
- [BitAlloc.lean](Hagi/Budget/BitAlloc.lean) — `distill_chain_telescoping`: из `S k ≤ E k + delta k` для `k ≤ n` и `E (k + 1) ≤ S k` для `k < n` следует `S n ≤ E 0 + ∑ k ∈ Finset.range (n + 1), delta k`.
- [BitAllocTermination.lean](Hagi/Budget/BitAllocTermination.lean) — `error_chain_descends`: если ошибка строго убывает на каждом соседнем шаге, то она строго убывает между любыми временами `m < k`.

- [DesignOpt.lean](Hagi/Budget/DesignOpt.lean) — `spectral_tail_mono`: при `m ≤ m'` конечная сумма `(sigma j)^2` по индексам `j ≥ m'` не превосходит суммы по `j ≥ m`.
- [ElementQuant.lean](Hagi/Budget/ElementQuant.lean) — `factor_quant_go`: если `‖dE - AB‖ = tail`, `‖AB - QAB‖ = qerr` и `tail + qerr < qdirect`, то `‖dE - QAB‖ < qdirect`.
- [JointCost.lean](Hagi/Budget/JointCost.lean) — `nsIter_block_le`: при `2 ≤ N`, `0 < h` и `0 ≤ r ≤ h` стоимость `N · nsIter h h + 3 · nsIter r (N · h)` не превосходит `nsIter (N · h) (N · h)`.
- [RankBudget.lean](Hagi/Budget/RankBudget.lean) — `rankResidual_equalized`: при `0 < c j`, `0 < κ j`, `0 < lam`, равенстве `c j · κ j · e^(-κ j · rstar j) = lam · (m j + n j)` и одинаковой взвешенной стоимости распределений суммарный
- [ThermoCondensation.lean](Hagi/Budget/ThermoCondensation.lean) — `inv_fact_mono`: `1 / (k + 1)! ≤ 1 / k!` для натурального `k`.
- [TokenWeightBias.lean](Hagi/Budget/TokenWeightBias.lean) — `token_weight_decomposition`: при `0 < Σ_i T i` токенно-взвешенное среднее `g` равно обычному среднему плюс выборочной ковариации `T` и `g`, делённой на среднее `T`.
- [WaterFilling.lean](Hagi/Budget/WaterFilling.lean) — `exists_balanced_allocation`: для `0 ≤ c l` и любого натурального `B` существует натуральное распределение `f` с `Σ_l f l ≤ B`, при котором
- [WeightedExpAlloc.lean](Hagi/Budget/WeightedExpAlloc.lean) — `weightedExpAllocation_budget`: на конечном непустом `ι` при `0 < κ i` и `0 < w i` построенное распределение точно удовлетворяет `Σ_i w i · weightedExpAllocation c κ w B i = B`.

- Побитное распределение + закон ошибки по стадиям + изо-Фробениус чувствительность + пересертификация собраны в один шаговый сертификат (композиция, без новой математики).

## Hagi/Cert/

- при `0 ≤ eps`, `|GammaHat k - Gamma k| ≤ eps` и `2 · eps < GammaHat i - GammaHat j` следует `Gamma j < Gamma i`. — формализация: `argmax_pair_certified`

- если sel максимизирует Γ̂ и отделён от каждого другого варианта больше чем на `2 · eps`, то sel максимизирует истинный Γ. — формализация: `argmax_select_certified`

- при `0 < eps` и `0 < delta < 2 · eps` существуют две разные истинные функции с противоположными максимумами, обе согласованные с одной `eps`-точной оценкой. — формализация: `tie_ambiguity`

- [Core.lean](Hagi/Cert/Core.lean) — `SystemMetrics` (objective/risk/budget/task как функции состояния), `StepObligations` (отдельная структура с floor), `FloorsKept`
- [Empirical.lean](Hagi/Cert/Empirical.lean) — `Empirical P` — типизированная обёртка эмпирических посылок : поля measuredLaw/tolerance

- `zeroFloorObligations` и `floorsKept_zeroFloor` — тривиальные obligations (floor 0), держатся при неотрицательном objective.

- положительный drop + реальный спуск + сохранённые уровни budget/risk (нулевой расход) + floors → канонический `CertStep`; `holdTransition`: FloorsKept → `TransitionStep` через `HoldStep.id`. — формализация: `descentCertStep`

- `Hagi.Cert.CertStepGen` — общее ядро сертифицированного шага: общий индекс задач `TaskId : Type*` остаток риска — ПОЛЕ
  riskRem с законом расщепления risk_split (0-пиннинг невозможен по построению), свёрнутый δ-бюджет на явном
  носителе deltaLevel.

- Мосты: `Hagi.Cert.certStep_to_gen` (вложение `CertStep`), `Hagi.Cert.CertStepGen.toCertStep`
  (проекция обратно, δ-канал отбрасывается),

## Hagi/Challenge/

- для цепочки `StepCert`, согласованных drops и spends, начального `FloorKept` и `0 ≤ b 0`, при `1 ≤ n` доказаны `obj (f n) < obj (f 0)` и `∑ t < n, drops t ≤ obj (f 0) - obj (f n)`. — формализация: `master_hagi_challenge_v3`

- На конечном состоянии сохраняются `FloorKept`, `0 ≤ b n` и `b n ≤ b 0 - ∑ t < n, spends t`.

## Hagi/Contracts/

- [BatchRangeBF16Cert.lean](Hagi/Contracts/BatchRangeBF16Cert.lean) — точное выражение `2·batchAlignment²/batchLogitRangeSquare`; по-логитная bf16-ошибка — ПОСЫЛКА, универсального утверждения об
- [BatchCEAlignmentBudget.lean](Hagi/Contracts/BatchCEAlignmentBudget.lean) — `batchLogitRangeSquare_le_rangeCurvature_mul_alignment` — без посылок, острая средняя `batchLogitRangeSquare X θ y ≤ rangeCurvature X · batchAlignment X θ y` (транзитивность
- [BatchCEBestResidual.lean](Hagi/Contracts/BatchCEBestResidual.lean) — `exists_alignment_le_fixedAlignmentCesaro`: при `0 < T` найдётся `t : Fin T`, чьё `batchAlignment` не превосходит среднее Чезаро за префикс.
- [BatchCEGrowth.lean](Hagi/Contracts/BatchCEGrowth.lean) — `growthObjective_iteratedQuarantinedGrowStep_antitone`: цель `growthObjective` на точной последовательности итераций `quarantinedGrowStep` не возрастает.
- [BatchCEBudgetGuard.lean](Hagi/Contracts/BatchCEBudgetGuard.lean) — `batchLogitCertifiedDrop` — острый сертифицированный residual `if batchLogitRangeSquare = 0 then 0 else 2·A²/R'` (ns `BatchCETrajectory`, `[Nonempty V]`)
- [BatchCETrajectory.lean](Hagi/Contracts/BatchCETrajectory.lean) — `fixedBatchObjective_sum_certifiedDrop_le_telescope`: при непустом `V` сумма `batchCertifiedDrop` по префиксу не превосходит точную разность между начальной CE и CE после `T` фактических
- [CEStepCertificate.lean](Hagi/Contracts/CEStepCertificate.lean) — `coreParameters_ceTrainStep`: фактические параметры после `State.trainStep` совпадают с параметрами безопасного шага по категориальной CE.
- [LogicChoiceCert.lean](Hagi/Contracts/LogicChoiceCert.lean) — : выбор маски как CE-задача — 16 масок решётки Венна суть классы (`Fintype (Fin 4 → Bool)`), лог-линейная
- [EMTrajectory.lean](Hagi/Contracts/EMTrajectory.lean) — `changingEMPath_nll_antitone`: при `∀ t a i, 0 < observationEvidence (c t a i).1 (c t a i).2 (y i)`, сохранении текущих пар (условие hKeep) и включении носителей текущих постериоров в
- [GatedCEStepCertificate.lean](Hagi/Contracts/GatedCEStepCertificate.lean) — `gatedCEObjective_gatedCETrainStep_lt`: при непустом `V` и `0 < gatedAlignment X (coreParameters S) t` фактический `gatedCETrainStep` строго уменьшает целевую CE с гейтингом
- [GatedCETrajectory.lean](Hagi/Contracts/GatedCETrajectory.lean) — `fixedGatedAlignment_sq_tendsto_zero_uniform`: при непустом `V` квадрат текущего `fixedGatedAlignment` для фиксированных входных данных стремится к нулю.
- [GatedCEGradientNorm.lean](Hagi/Contracts/GatedCEGradientNorm.lean) — `gatedGrad` отождествляет градиент гейтированного одноцелевого CE с `-gatedDirection`; `gatedGrad_ofLp` даёт покоординатное равенство с `gatedResidualTranspose` без предположений сверх
- [GatePipeline.lean](Hagi/Contracts/GatePipeline.lean) — ГЕЙТ-ТЕОРЕМА — пайплайн Python-гейта как он реально используется, в ОДНОМ Lean-модуле (состав: rescale → δ-расписание → union → P(false commit) ≤ δ).

- [GuardedLogitTrajectory.lean](Hagi/Contracts/GuardedLogitTrajectory.lean) — `guardedLogitPath_logitCE_antitone` и `guardedLogitPath_logitCE_tendsto_ciInf`: для фиксированного скалярного защищённого контроллера CE не возрастает и сходится к своей точной нижней грани.
- [HadamardTernaryBridge.lean](Hagi/Contracts/HadamardTernaryBridge.lean) — `hadamard_satTail_zero_of_l2_bound`: при `s > 0`, `0 ≤ μ ≤ 1`, оценке `‖x‖₂ ≤ s·√(2^k)` и посылке μ-некогерентности `‖Hx‖∞ ≤ μ·‖x‖₂/√(2^k)` каждая координата ортонормального Адамара-образа
- [LogitGrad.lean](Hagi/Contracts/LogitGrad.lean) — `logitGrad z N c v = smax (z c) v − N c v`: строчный носитель логит-градиента CE; обобщает форму ceResidual на произвольные суб-вероятностные `N` (one-hot или частоты).

- формальный audit ledger — Lean-мост Python
  HoeffdingAudit: alpha spending, disjoint cursors
  (proposal-independent slices как полуинтервалы [lo,hi) на ℕ),
  old-task harm, rejected consumption, repeat-task floors, final
  test untouched.

- квадратный n×n комплексный матричный вид логит-градиента — формализация: `logitGradM`
  (вещественные записи коэрцированы) — носитель, требуемый Flywheel
  SVD API.

- при посылке `rank Δ ≤ k` всякое достижимое — формализация: `gradient_bottleneck_bound`
  логит-обновление `Δ` оставляет Frobenius-остаток не меньше
  квадратичного хвоста сингулярных чисел `logitGradM` за `k` — прямое
  следствие `eckart_young_lower_bound`. Вывод «голова ранга D ⇒
  ранг обновлений ≤ 2D» и нетривиальность хвоста (Prop A.5) отложены
  и не утверждаются; при `k ≥ n` оценка тривиальна.

- `meanPrediction` при заданном θ усредняет по supplied batch отдельные
  `softDef (ceLogits ...)`; `empiricalTarget` так же усредняет
  `(Pi.single (y b) 1 : Fin n → ℝ)`. Это средние вероятностей и one-hot
  меток, а не среднее параметров или logits.

- `budgetedParetoStepContract` для `[Fintype V]` и `0≤opRisk` переводит
  реальный `budgetedParetoBatchTrainStep` в обычный `StepContract`.
  Для его successor `T` поле `StepContract.decrease` равно старому минус
  новому `batchCEObjective`, `StepContract.riskCost = T.saf.risk-S.saf.risk`,
  а `StepContract.budgetSpend = S.res.budget-T.res.budget`.

- `budgetedParetoStepCert` возвращает существующий `StepCert` для реального
  `T = budgetedParetoBatchTrainStep X y S opCost opRisk write`.
  Требуются положительный `batchRangeSquare`, `0≤opRisk`, `opRisk≤riskLim`,
  исходный `FloorHeld S floor` и полная активная guard-посылка: nonnegative affordable opCost и CE non-regression для каждого supplied sample на каноническом
  `batchTrainStep`. Строительство использует существующий
  `batchTrainStepCert` и accepted equality, а не новый guard или record cast.

- при `0 < κ` и общей оценке `∑ t < T, 2 · f t / κ ≤ A` для каждого `T` следует `∑ t < T, f t ≤ κ · A / 2`. — формализация: `sum_le_of_sum_two_mul_div_le`

- при дополнительном `0 ≤ f t` последовательность `f` суммируема и `∑' t, f t ≤ κ · A / 2`. — формализация: `summable_and_tsum_le_of_sum_two_mul_div_le`

- при `0 < T` найдётся `t < T` с `f t ≤ κ · A / (2 · T)`; это оценка некоторого элемента префикса, а не всех поздних элементов. — формализация: `exists_le_of_sum_two_mul_div_le`

- `energy (trainStep S u) = energy S - (2 · u.eta · (Σ_i S.model.weights i · u.grad i) - u.eta ^ 2 · (Σ_i u.grad i ^ 2))`. — формализация: `trainStep_actualDescent`

- при `0 < u.eta` и `2 · (Σ_i S.model.weights i · u.grad i) > u.eta · (Σ_i u.grad i ^ 2)` строит `CertStep` с положительным фактическим уменьшением энергии. — формализация: `trainStepMinimalCert`

- при дополнительных ограничениях риска, стоимости, исходного `FloorHeld` и бюджета строит полный `StepCert`; сохранение качества использует неизменность `evaluate` при параметрическом шаге. — формализация: `trainStepCert`

- Мост спектральной идентификации `selP_conjTranspose_mul_selP`
  (ортонормированные столбцы row-селектора) → `embedded_gram_eq`
  (Gram-матрицы встроенного и прямоугольного совпадают) →
  `embedded_eigenvalues₀_eq` (перенос спектра через
  `sort_roots_charpoly_eq_eigenvalues₀`: равные матрицы — равные
  charpoly — равные отсортированные спектры) →
  `embedded_singularValues_eq_rect` (square singularValues₀
  встроенной = Rectangular.singularValues на Fin(min)).

- Детерминированная формализация «средней» контракции квантайзера блоков после Адамара: среднее — энергетическая посылка, не вероятностное усреднение.

- sparsity-certified inference: спектральная маска + compute-доля (упаковка существующих ингредиентов).

- total compute to quality = (шаги до ε) × (FLOP на шаг) — композиция на ядре `Hagi.Cert.CertStepGen`.
- точная бюджетная идентичность `budget(t n) = budget(t 0) − Σ spends`. — формализация: `budget_telescope_gen`

- cached attention: per-token work `t+1` против полного re-attend; cached выход точно равен полной рекомпутации.

- Сколько сэмплов сертифицируют, что выбранная energy-модель оптимальна по population PL-risk.

- при `A = U·Sigma·Vᴴ` ошибка усечённого приближения `approxK` равна спектральному хвосту. — формализация: `truncated_svd_error_eq_tail`

Код: lm.py:978-1008 — 8 раундов permutation-срезов по 32, per-batch certified drop.

| теорема | формулировка | file:line |
|---|---|---|
| `batch_telescope_fixed`, `fixedBatch_telescope` | `f(t+1) ≤ f t − d t ⇒ f T + Σ d ≤ f 0` (obj = `step` LogitGrowth.lean:62; `fixedBatchState` BatchCETrajectory/FixedBatch.lean:288; родня `fixedBatchObjective_sum_certifiedDrop_le_telescope` :368) | Hagi/Contracts/BatchGlobalTelescope.lean:46, :62 |
| `ebGap`, `centeredSample`, `centeredSample_snoc`, `azumaSum_centeredSample`, `batch_drop_generalizes` | iid-выборка n ⇒ `P[mean δ < Σ q δ + ebGap] ≥ 1 − α` (`empirical_bernstein_mean_bound` EmpiricalBernstein.lean:286; `azumaSum` Azuma.lean:169) | Hagi/Contracts/BatchGlobalTelescope.lean:76, :82, :89, :98, :122 |
| `certified_batch_drop_global` | dropB ≤ фактического drop ⇒ `obj_G θ' ≤ obj_G θ − dropB + ebGap` с вероятностью ≥ `1 − α` | Hagi/Contracts/BatchGlobalTelescope.lean:178 |
| `roundDens`, `roundP`, `roundP_isProb`, `round_marginal`, `rounds_union` | независимые раунды; union bound `1 − Σ eps ≤ P[∀ i, A i]` (`prodPq_union_finset` CertifiedEstimator.lean:563) | Hagi/Contracts/BatchGlobalTelescope.lean:229, :234, :237, :252, :300 |
| `rounds_telescope`, `roundGood`, `certified_rounds_union` | k раундов: `obj k ≤ obj 0 − Σ dropB + k·ebGap(α/k)` | Hagi/Contracts/BatchGlobalTelescope.lean:341, :353, :367 |

- Не доказано: консервативность выборки без возвращения относительно iid-EB; независимость раундов от обновления θ — модель, граница условная.
- [HadamardRotateInvariant.lean](Hagi/Contracts/HadamardRotateInvariant.lean) — `rotate_mul_transpose`: для ортогональной `H` выполнено `(X·H)·(Wᵀ·H)ᵀ = X·W` — обратный поворот квантованных весов не нужен; `frob_sq_inv` — норма Фробениуса инвариантна; `rotate_mul_transpose_gen` (любой конечный индекс) и `hadamard_rotate_mul_transpose` (Сильвестр, точно при `2^k`); `two_stage_error_split` — при повороте только первой стадии ошибка = ошибка без поворота + несогласование `X·Q₁ − (XH)·Q₁(WᵀH)ᵀ`; `two_stage_rot_both` — поворот обеих стадий согласован: `(XH)·Ãᵀ = X·(H·Ãᵀ)`, `W − H·Ãᵀ = H·(WᵀH − Ã)ᵀ`.
- при повороте обеих стадий ‖W − H·Ãᵀ‖²_F = ‖WᵀH − Ã‖²_F. — формализация: `two_stage_rot_both_frob`

## Hagi/Core/

- [Ambig.lean](Hagi/Core/Ambig.lean) — `lse_shift`: `lse (fun v => z v + c) = lse z + c`.
- [Attention.lean](Hagi/Core/Attention.lean) — `attention_error_damped_sum`: при `0 ≤ p i` норма ошибки взвешенного выхода не превосходит `Σ_i p i · ‖e i‖`.
- [BlockDiag.lean](Hagi/Core/BlockDiag.lean) — `blockDiagonal'_mulVec_apply`: блок `k` действия `blockDiagonal' M` на стекованный вектор равен `M k *ᵥ` соответствующему срезу вектора.
- [Concat.lean](Hagi/Core/Concat.lean) — `lse_mean_le_mean_lse`: для непустого `k`, `N ≠ 0` и `N` семейств логитов `lse` их поэлементного среднего не превосходит среднего отдельных `lse`.
- [Element.lean](Hagi/Core/Element.lean) — `delta_rank_le`: ранг `A · B` с внутренним типом `r` не превосходит `Fintype.card r`.
- [ErrorProp.lean](Hagi/Core/ErrorProp.lean) — `propagate_bound`: при `0 ≤ α`, `‖J_l‖ ≤ α` и `‖r_l‖ ≤ ρ` норма ошибки после `L` шагов не превосходит `α ^ L · ‖δ₀‖ + (∑ i < L, α ^ i) · ρ`.
- [F3Root.lean](Hagi/Core/F3Root.lean) — `root_invariance`: `(vi + u)^2 - (vj + u)^2 = (vi^2 - vj^2) + 2 · u · (vi - vj)`.
- [FrobOuter.lean](Hagi/Core/FrobOuter.lean) — `frobSq_outerSum`: для ортонормальных семейств `u`, `v` квадрат Фробениусовой нормы `outerSum s σ u v` равен `∑ i ∈ s, (σ i)^2`.
- [Hadamard.lean](Hagi/Core/Hadamard.lean) — `hadamardReal_mul_transpose`: `hadamardReal k · (hadamardReal k)ᵀ = (2 ^ k : ℝ) • 1`.
- [Kronecker.lean](Hagi/Core/Kronecker.lean) — `conjTranspose_kronecker_mul`: из `Aᴴ · A = 1` и `Bᴴ · B = 1` следует `(A ⊗ₖ B)ᴴ · (A ⊗ₖ B) = 1`.
- [Lift.lean](Hagi/Core/Lift.lean) — `parentPreservingQ_mul_transpose`: матрица `parentPreservingQ` ортогональна, то есть `Q · Qᵀ = 1`.
- [Merge.lean](Hagi/Core/Merge.lean) — `head_prerotation`: при `Q · Qᵀ = 1` выполняется `(W · Qᵀ) *ᵥ (Q *ᵥ x) = W *ᵥ x`.
- [Mix.lean](Hagi/Core/Mix.lean) — `mixed_invisible`: если для каждого `b` выполнено `Σ_a Q a b • W a = W b`, то `mixedLogits Q W h = plainLogits W h`.
- [NonlinearStep0.lean](Hagi/Core/NonlinearStep0.lean) — `perBlock_gauge_equiv`: если каждый поблочный модуль коммутирует со своим гейджем, то `PerBlockLayer` удовлетворяет `GaugeEquiv`.
- [RealF3Ortho.lean](Hagi/Core/RealF3Ortho.lean) — `dftPow_mul_conjTranspose`: комплексная матрица `dftPow k` унитарна, `dftPow k · (dftPow k)ᴴ = 1`.
- [Ridge.lean](Hagi/Core/Ridge.lean) — `ridge_optimal`: при `0 ≤ lam` всякое `w₀`, удовлетворяющее `ridgeNormalEq X y lam w₀`, является глобальным минимизатором `ridge X y lam`: для любого `w` выполняется
- [RoPEMoments.lean](Hagi/Core/RoPEMoments.lean) — `rope_score_delta`: при `m ≤ n` поворотный скор равен `pairInner x (rotVec θ (n - m) y)`; `rope_translation_shift` сохраняет его при общем сдвиге позиций.
- [RootContrast.lean](Hagi/Core/RootContrast.lean) — `filter_partition_sum`: суммы `s j^2` по индексам `j < r` и `r ≤ j` внутри `range m` вместе равны полной сумме.
- [Select.lean](Hagi/Core/Select.lean) — `meanBound_greedy`: если `newcomer ≤ mean`, то `(N · mean + newcomer) / (N + 1) ≤ mean`.

## Hagi/Data/

- [BoolVenn.lean](Hagi/Data/BoolVenn.lean) — Булевозначная решётка Венна для 16 функций двух переменных : `atomIdx`/`vennBool` — маска как таблица истинности; `venn_universal` — каждая `Bool → Bool → Bool`
- [BytePatch.lean](Hagi/Data/BytePatch.lean) — `seg_length`: длина сегмента `seg s a b` равна `b - a` в натуральной арифметике.
- [DBridge.lean](Hagi/Data/DBridge.lean) — `dQuad_nonneg`: при `0 ≤ pW v` и `Σ_v pW v = 1` квадрат взвешенного среднего `d` не превосходит взвешенного второго момента.
- [DField.lean](Hagi/Data/DField.lean) — `kl_product`: для строго положительных `p1`, `q1`, `p2`, `q2` и нормированных `p1`, `p2` KL продуктовых распределений равно `klDef p1 q1 + klDef p2 q2`.
- [DataMixing.lean](Hagi/Data/DataMixing.lean) — `mixing_loss_convex`: при `0 ≤ K` функция `rho ↦ mixingLoss K c rho` выпукла на всём пространстве пропорций.
- [Distill.lean](Hagi/Data/Distill.lean) — `kl_eq_ce_gap`: для строго положительных `q`, `p` выполняется `klDef q p = crossEntropy q p - crossEntropy q q`.

- для строго положительной нормированной `q` и строго положительного `x` сумма `Σ_i q i · ln(x i)` не превосходит `ln(Σ_i q i · x i)`. — формализация: `log_weighted_jensen`

- для строго положительных нормированных `q`, `p` выполняется `Σ_i q i · f i ≤ Σ_i q i · ln(q i / p i) + ln(Σ_i p i · e^(f i))`; вероятностный шаг PAC-Bayes здесь не доказывается. — формализация: `gibbs_variational`

- преобразование Жегалкина/Мёбиуса как рекурсивная «бабочка» по последней координате, `T f = (T f₀, T f₀ ⊕ T f₁)`, на таблицах истинности `(Fin n → Bool) → Bool`. — формализация: `anfTransform`

## Hagi/Probability/

- при `0 < a ≤ b` выполняется `log b - log a ≤ (b - a) / a`. — формализация: `log_sub_le_div`

- для положительных `a`, `b` справедливо `|log a - log b| ≤ |a - b| / min a b`. — формализация: `abs_log_sub_le`

- при `0 < delta ≤ 1` и `delta ≤ p v, q v ≤ 1` для всех `v` выполняется `|H(p) - H(q)| ≤ (2 / delta + 2 · ln(1 / delta)) · TV(p, q)`; полная граница Фаннеса с сингулярным членом не доказывается. — формализация: `entropy_lipschitz_smooth`

- на конечном непустом `V` сумма `Σ_v e^(-(ℓ v) / T)` при `T → +∞` стремится к `Fintype.card V`. — формализация: `partition_hot_limit`

- для двухуровневой системы с `0 < ε` средняя энергия `ε / (1 + e^(ε / T))` строго возрастает при `0 < T₁ < T₂`. — формализация: `two_level_meanEnergy_strictMono`

- если `0 ≤ ℓ v`, то при `T → 0⁺` сумма статистических весов стремится к числу состояний с `ℓ v = 0`. — формализация: `partition_cold_limit`

- [AdaptiveSuccess.lean](Hagi/Probability/AdaptiveSuccess.lean) — `adaptive_success_count_floor`: на конечном независимом произведении, для `X i v ∈ [0,1]`, общего пола `SuccessFloor p X p0`, `n > 0` и `t > 0` вероятность события
- [Azuma.lean](Hagi/Probability/Azuma.lean) — `hoeffding_lemma_prefix` ограничивает MGF условно центрированной величины с `-c ≤ X ≤ c` через `e^(lam^2*c^2/2)`. `azuma_mgf` по префиксным условным средним даёт
- [ThermoBridge.lean](Hagi/Probability/ThermoBridge.lean) — `snr_realized` записывает SNR как квадрат среднего, делённый на дисперсию batchMean; `snr_linear` даёт точное `snr g B = B · snr g 1`.
- [PMFBridge.lean](Hagi/Probability/PMFBridge.lean) — `probAccept_eq_bernPoly` доказывает равенство двух явных сумм `probAccept` и `bernPoly`; `binomWeight` содержит биномиальные веса `choose n j · p^j · (1-p)^(n-j)`.
- [CertifiedEstimator.lean](Hagi/Probability/CertifiedEstimator.lean) — Для независимых `X i ∈ [0,1]` доказаны `hoeffding_chernoff`, оптимизированный `hoeffding_tail` и `hoeffding_two_sided`: односторонний хвост суммы центрирований имеет границу
- [ChernoffCGF.lean](Hagi/Probability/ChernoffCGF.lean) — `cgf_centering` для положительных `q` даёт `log ∑q*e^(c*g) = c*μ + log ∑q*e^(c*(g-μ))`; нормировка `q` в этой алгебраической формуле не требуется.

- [ConditionalSuccess.lean](Hagi/Probability/ConditionalSuccess.lean) — `success_count_lower` и `success_count_lower_p0`: при `0 < delta < 1`, измеримости, значениях `S t ∈ [0,1]` и `iIndepFun S μ` сумма успехов с вероятностью не меньше `1-delta` ограничена
- [EntropyConvexity.lean](Hagi/Probability/EntropyConvexity.lean) — `log_sum_ineq` для положительных `a b` даёт `sum(a)*ln(sum(a)/sum(b)) ≤ ∑a*ln(a/b)`; `kl_convex_first` доказывает выпуклость KL по первому аргументу при `0 < lam < 1` и положительных
- [ExpChord.lean](Hagi/Probability/ExpChord.lean) — `exp_chord` — псевдоним `Hagi.Foundations.exp_chord_r`; `hoeffding_chord_mgf` для положительного нормированного `q` и `a ≤ g ≤ b`, `a < b`, ограничивает центрированный MGF хордой между `a`
- [FiniteBayes.lean](Hagi/Probability/FiniteBayes.lean) — `observationEvidence_eq_sum` вычисляет свидетельство наблюдения как `Σ_x p₀ x · K x y`; `posterior_apply` при `0 < observationEvidence` нормирует `p₀ x · K x y` этим свидетельством, а
- [FiniteEM.lean](Hagi/Probability/FiniteEM.lean) — Центральное разложение выражает `ceDef q (jointMass model) - entDef q` как `-log evidence + KL(q, posterior)` при положительном свидетельстве наблюдения и `q.support ⊆ posterior.support`
- [FiniteFamilyConfidence.lean](Hagi/Probability/FiniteFamilyConfidence.lean) — `finite_family_upper_confidence`: для заранее фиксированного конечного семейства и независимых `[0,1]`-выборок все истинные средние одновременно не превосходят выборочные средние плюс `eps`
- [FiniteLogScore.lean](Hagi/Probability/FiniteLogScore.lean) — При неотрицательных нормированных `p q` и поддержке `0 < p x → 0 < q x` доказаны `klDef_nonneg_of_support` и `klDef_eq_zero_iff_of_support`: `klDef p q ≥ 0`, а равенство нулю эквивалентно
- [FiniteMultiEM.lean](Hagi/Probability/FiniteMultiEM.lean) — `total_negativeLogEvidence_drop_eq` при положительных свидетельствах наблюдения и включениях поддержек старых апостериорных законов в новые раскладывает суммарное убывание отрицательного
- [Freedman.lean](Hagi/Probability/Freedman.lean) — `freedman_lemma_prefix`: при `|X| ≤ b`, нулевом условном среднем, `∑q*X^2 ≤ sig` и `lam ≥ 0` MGF не превосходит `e^(lam^2*sig*e^(lam*b)/2)`. `freedman_mgf` итерирует эту границу по
- [GibbsCooling.lean](Hagi/Probability/GibbsCooling.lean) — `gibbs_concentration`: при `T > 0` и зазоре `E vstar + δ ≤ E v` для всех `v ≠ vstar` доля Гиббса минимизатора не меньше `1 - card(univ.erase vstar)*e^(-δ/T)`. формулировка
- [KLSBridge.lean](Hagi/Probability/KLSBridge.lean) — `gradCovBound`: для неотрицательной нормированной `q`, `C ≥ 0`, из посылки Пуанкаре для каждого направления и оценки чувствительности `(sens a x)^2 ≤ L^2*sqN a` следует
- [LinkedFlip.lean](Hagi/Probability/LinkedFlip.lean) — `linkedChannel_apply` представляет переход как `(ν.map (eventMask neighbors)) (x ^^^ y)`. Для `ν = pure none` канал оставляет `x` на месте, а для `pure (some a)` применяет
- [MarkovPathSupport.lean](Hagi/Probability/MarkovPathSupport.lean) — `historyLaw_support_of_path`: если начальная точка принадлежит поддержке `initial` и первые `k ≤ T` переходы принадлежат поддержкам ядер, существует полная история в поддержке
- [MomentBounds.lean](Hagi/Probability/MomentBounds.lean) — Для положительного нормированного `q` и `a ≤ g ≤ b` доказаны `popoviciu_var`: `Var(g) ≤ (b-a)^2/4`, `popoviciu_abs_dev`: среднее абсолютного отклонения не превышает `(b-a)/2`, а также
- [NoiseTemperature.lean](Hagi/Probability/NoiseTemperature.lean) — При непустом `Fin b` теорема `batchMean_unbiased` доказывает равенство среднего batchMean исходному `popMean`; `batch_variance_eq` даёт точное
- [RankedStopRouting.lean](Hagi/Probability/RankedStopRouting.lean) — Если каждый поддерживаемый нетерминальный переход выполняет `R a b` и строго увеличивает rank, терминальные строки являются `PMF.pure a`, `rank a ≤ B` и `B ≤ T`, то
- [SphericalAngle.lean](Hagi/Probability/SphericalAngle.lean) — `sphericalAngle_add_two` при `n > 0` даёт `Ω(n+2) = (2π/n)*Ω n`; `sphericalAngle_even_geo` и `sphericalAngle_odd_geo` ограничивают чётную ветвь от `8` и нечётную от `9` геометрическими
- [StationaryFlatness.lean](Hagi/Probability/StationaryFlatness.lean) — `tail_sum_identity`: для натуральнозначного `X ≤ M` на конечном вероятностном пространстве `expectNat q X = ∑_{k<M} probGe q X (k+1)`.

-: единый concentration-API для Hoeffding-семейства
  средних хвостов: `concConfidence ε n = e^(−2nε²)` — канонический
  односторонний [0,1] confidence; `concConfidenceTwoSided ε n =
  2·exp(−2nε²)`; парный радиус `concRadius δ n = sqrt(log(1/δ)/(2n))`
  с двойственностью `concRadius_valid`; `concConfidence_pm1_rescale` —
  [−1,1]-форма гейта `e^(−nη²/2)` есть `concConfidence (η/2) n`
  (радиус на [−1,1] удваивается).

- `freedman_tail_two_sided`, `eb_radius_algebra`, `empirical_bernstein_bound`, `empirical_bernstein_mean_bound`: EB-confidence как дополнение Freedman — σ̂-подстановка + аддитивный член (Maurer–Pontil).

## Hagi/Dynamics/

- [EndpointContraction.lean](Hagi/Dynamics/EndpointContraction.lean) — `endpoint_bivariate_bound`: при `0 ≤ κ < 1`, `0 ≤ β` и `x (t + 1) ≤ κ · x t + β · c t` выполняется `x T ≤ κ^T · x 0 + β · ∑ i < T, κ^i · c (T - 1 - i)`.
- [GrowthBridge.lean](Hagi/Dynamics/GrowthBridge.lean) — `capability_exp_growth_floor`: при `0 < alpha`, `0 ≤ C 0`, `C (t + 1) ≥ C t · (1 + alpha)^(s t)` и `N ≤ ∑ t < T, s t` выполняется `C T ≥ C 0 · (1 + alpha)^N`.

- при `δC,δL > 0` переход `S → S` — формализация: `idle_not_productive`
  не удовлетворяет предикату `Productive`.

- `CertifiedTransitionV3` несовместим с равенством — формализация: `ctv3_idle_contra`
  энергии до и после перехода; `productive_of_ctv3` получает `Productive`
  при фактическом спаде не меньше `δL > 0`.

- при `0 ≤ e t + delta t` свойство `BudgetAlive e delta eps (T + 1)` влечёт `BudgetAlive e delta eps T`. — формализация: `budget_consumed`

## Hagi/Energy/

- [EntropyProduction.lean](Hagi/Energy/EntropyProduction.lean) — `exp_neg_entropyProduction`: при `0 < p x` и `0 < q x` выполняется `e^(-entropyProduction p q x) = q x / p x`.
- [FreeEnergy.lean](Hagi/Energy/FreeEnergy.lean) — `free_energy_gap`: при строго положительных `q`, `p` и `Σ_v q v = 1` выражение `Σ_v q v · ((-tau) · ln(p v) + C) + tau · Σ_v q v · ln(q v)` равно `tau · klDef q p + C`.
- [Landauer.lean](Hagi/Energy/Landauer.lean) — `landauer_sandwich`: для положительных нормированных wPre, wPost, `0 < cUnit` и посылок `cUnit · klDef wPost wPre ≤ dissipation` и `dissipation ≤ kappa · s · quantErr` следует

- [SingleCellDescent.lean](Hagi/Energy/SingleCellDescent.lean) — дискретное одно-клеточное ядро — точная дельта энергии переноса ОДНОЙ клетки.
- [EnergyCoordinateStep.lean](Hagi/Energy/EnergyCoordinateStep.lean) — координатная минимизация как ТОЧНЫЙ KL-сертификат — безопасная дискретная альтернатива Эйлеровым шагам непрерывного потока.

- [PoEBound.lean](Hagi/Energy/PoEBound.lean) — `poe_logZ_second_order`: для конечных `V` (непустого) и `K`, весов `w i ≥ 0` с суммой 1 и границы `R i` на размах `z i − Σₗ w l·z l` доказано
- [PreNorm.lean](Hagi/Energy/PreNorm.lean) — `var_recursion`: для вещественных `x b s` при условии перекрёстного зануления `x · b = 0` доказано точное `(x + s*b)^2 = x^2 + s^2*b^2`; общая «независимость ветвей» в утверждение не входит.
- [Quantizer.lean](Hagi/Energy/Quantizer.lean) — `gridQ_error` и `gridQ_idem`: при `Δ > 0` ближайший узел `gridQ Δ x = Δ·round(x/Δ)` отличается от `x` не более чем на `Δ/2`, а повторное квантование не меняет узел.
- [STEStep.lean](Hagi/Energy/STEStep.lean) — `tern_distortion_round`: для нормированного `x ∈ [-1,1]` округление `tern x` имеет ошибку `|x − tern x| ≤ 1/2`.
- [Ternary.lean](Hagi/Energy/Ternary.lean) — `tritEncode_injective`: кодирование пяти тритов в base-3 инъективно; используемое арифметическое условие — `3^5 ≤ 2^8`.

- Дискретная парная энергия:
  `pairwiseEnergy B K x = Σ B i (x i) + (1/2)·pairwiseInteractionSum K x`
  на конечных переменных/доменах; КОНВЕНЦИЯ: ordered-pair сумма
  Σ_{j≠i}, 1/2 вне её, симметрия K НЕ предполагается.

- непрерывная часть, разделённая на.
  (1) алгебраические тождества и (2) supplied-trajectory теорему —
  БЕЗ какого-либо ODE-existence API.

## Hagi/Ensemble/

- [MergePrice.lean](Hagi/Ensemble/MergePrice.lean) — `merge_price_quad`: при `M − Wi = −dev` квадратичная модель `QuadModel xs Wi M` точно равна `sigmaPrice xs dev`.
- [GapLaw.lean](Hagi/Ensemble/GapLaw.lean) — `twoGap_nonneg`: для строго положительного `p` с суммой 1 зазор `twoGap p d` неотрицателен; `twoGap_zero_iff` утверждает равенство нулю тогда и только тогда, когда `d u = c` для некоторой
- [Hoeffding.lean](Hagi/Ensemble/Hoeffding.lean) — `twoGap_bounded`: для вероятностных `p`, `M > 0` и условия `|d u − d v| ≤ M` доказано `Hagi.twoGap p d ≤ M^2/4`.
- [PolicyCompatibility.lean](Hagi/Ensemble/PolicyCompatibility.lean) — `integration_rejects_far_teacher`: если `Dmax < Dpolicy`, то `MOPDApproved twoGap price Dpolicy Dmax` ложен независимо от величин `twoGap` и price.
- [QFormerBridge.lean](Hagi/Ensemble/QFormerBridge.lean) — `punctured_unbiased`: для неотрицательных весов `W b` с маргиналиями `Σ_{b:b i=t} W b = p` при `t=true` и `1−p` при `t=false` доказано `Σ_b W b*puncturedSum x b = p*Σ_i x i`.
- [SigmaKernel.lean](Hagi/Ensemble/SigmaKernel.lean) — `quad_form_factorization`: для `Σ = Aᵀ*A` доказано `v ⬝ᵥ (Σ.mulVec v) = (A.mulVec v) ⬝ᵥ (A.mulVec v)`; `quad_form_zero_iff` даёт равенство нулю ровно при `A.mulVec v = 0`.
- [UniformCert.lean](Hagi/Ensemble/UniformCert.lean) — `two_sided_good_point`: для положительных нормированных `w`, ограниченных центрированных `d k` и `2*card K*e^(−2ε²/(b−a)^2) < 1` существует `v`, для которого `|d k v| < ε` при всех `k`.

## Hagi/Growth/

- при `α≥0`, `γ>0`, `ρ≥0`, `C t>0`, начальном конусе, капе `C(t+1)≤(1+α)C t`, динамике `D`, пороге на `β`, шаге `C(t+1)=C t+G t` и `γD≤G` доказано одновременно `(1+α)^T*C0 ≤ C T` и `C T ≤ (1+α)^T*C0`. — формализация: `cone_exact_exponential`

- из `C(t+1)=C t+G t`, `b*(1−σ)^t≤G t` для `t<T` и `0<σ≤1` следует `C T ≥ C0 + b*(1−(1−σ)^T)/σ`. — формализация: `band_guaranteed_growth_range`

- при `b≥0`, `0<σ<1`, `C0≤Cstar`, `σ*(Cstar−C0)<b` и `ln(1−σ*(Cstar−C0)/b)/ln(1−σ)≤T` доказано достижение `Cstar≤C T`. — формализация: `time_to_target_log`

- [FiberNecessity.lean](Hagi/Growth/FiberNecessity.lean) — `configs_injective_on_separated` и `used_configs_lower_bound`: если разделённые задачи обслуживаются своими конфигурациями, отображение конфигураций инъективно на семействе и
- [GainDecomposition.lean](Hagi/Growth/GainDecomposition.lean) — `merge_is_mean`: из разложения `mergeDecomp W M dev` следует `N • M=ΣW`.
- [GainRenewal.lean](Hagi/Growth/GainRenewal.lean) — `gain_renewal_recurrence`: при `γ>0`, `ρ≥0`, равенстве gain-канала по смыслу двух оценок `γD≤G≤γD` и `D(t+1)≥ρD t+inj−ξ` доказано `ρG t+γ*(inj−ξ)≤G(t+1)`.
- [GammaDeficit.lean](Hagi/Growth/GammaDeficit.lean) — `gamma_min_for_target`: при `α,γ,Cstar>0`, верхнем gain-законе, `D≤Dbar`, gate и существовании момента достижения `Cstar≤C t` необходимо `α*Cstar≤γ*Dbar`.
- [Grow.lean](Hagi/Growth/Grow.lean) — `newBound`: точно `(N*M+c)/(N+1)=M−certifiedGain N M c`; `certifiedGain_positive` при `c<M` даёт положительный прирост и строго меньшую новую границу.
- [IntegrationOrder.lean](Hagi/Growth/IntegrationOrder.lean) — `sum_perm_invariant`: сумма конечного семейства выигрышей инвариантна относительно любой перестановки.
- [NoiseDisentangle.lean](Hagi/Growth/NoiseDisentangle.lean) — `orthogonal_noise_averaging`: для ненулевого `N`, попарно ортогональных `n i` с `‖n i‖²=σ²` среднее имеет квадрат нормы ровно `σ²/N`.
- [PlasticityLedger.lean](Hagi/Growth/PlasticityLedger.lean) — `kl_le_log_card`: для `IsProbs P`, строго положительных `P i v` и `famMix P v` каждое `KL(P i‖famMix P)≤ln(card I)`.

- [SelfDevelopment.lean](Hagi/Growth/SelfDevelopment.lean) — `self_development_find`: при наличии безопасного `a₀` с `G a₀>0` существует безопасный `a'` с `0<G a'` и `G a₀≤G a'`.
- [StateBinding.lean](Hagi/Growth/StateBinding.lean) — `capability_geometric_growth_state`: при `0<α`, `0<γ`, `0≤ρ`, положительной начальной capability, начальном конусе, полевых законах шага, gain- и frontier-динамики, капе и пороге на `β`
- [Takeoff.lean](Hagi/Growth/Takeoff.lean) — `elasticity_chain`: если `(1+e t)*x t≤x(t+1)` и `1+e t>0` на `range T`, то `x0*∏_{t<T}(1+e t)≤x T`.
- [Thermostat.lean](Hagi/Growth/Thermostat.lean) — `thermostat_stop`: при `0<α<1`, `T0,δ>0`, `0<θ<1` и `t≥⌈ln(δ/(T0*ln(1/θ)))/log α⌉` доказано `e^(−δ/(T0*α^t))≤θ`.

- при `0<σ≤1` и нижнем PL-шаге для любого `ε>0` найдётся `T`, после которого `Cstar−ε≤C t`. — формализация: `saturation_limit`

- при `σ≤1`, верхнем PL-шаге и `C0≤Cstar` доказано `(1−σ)^t*(Cstar−C0)≤Cstar−C t`. — формализация: `pl_gap_geometric_lo`

- при `γ,k>0`, `σ≤1`, точном cone-шаге, обеих PL-оценках, `ConeRatio` и `C0≤Cstar` доказана двусторонняя полоса `C0*(1+γ*k)^T≤C T≤Cstar−(1−σ)^T*(Cstar−C0)`. — формализация: `geometric_band_with_saturation`

- при `alpha > 0`, — формализация: `capability_geometric_of_local`
  `capability(t+1) = capability t + growGain t` и
  `alpha·capability t ≤ growGain t` для всех `t` получается
  `capability 0·(1+alpha)^T ≤ capability T`.

- `pointEffect` и `causalEffect` неотрицательны; нулевое изменение выхода
  на всём выбранном наборе даёт нулевой эффект, а существование точки с
  положительным эффектом делает средний эффект положительным.

- для неотрицательных весов сумма живой и пассивной массы — формализация: `mass_split`
  равна полной массе.

## Hagi/Generalization/

- при `lam,nu,ε_Q≥0`, посылках `h_emp_fit`, ограничении прироста риска величиной budget и `h_emp_G : Qgen S−ε_Q≤Qgen S'` потенциал удовлетворяет `Φ'≤Φ−ε_E+lam*budget+nu*ε_Q`. — формализация: `generalization_safe_step`

- условия `ModeDrop`, `h_emp_G` и строгое `ε_Q<ε_Qmode` несовместимы. — формализация: `modeDrop_rejected`

- при строго положительных весах скаляризации глобальный argmin не равен строго доминируемому checkpoint. — формализация: `selector_skips_dominated`

## Hagi/Geometry/

- `dihedral_angle_ge_pi_div_three` и `dihedral_angle_lt_pi_div_two`: при `x≥2` выполнено `π/3≤arccos(1/x)`, а при `x>1` — `arccos(1/x)<π/2`.

- для `n≥2` и `K=n(n+1)/2` доказано `(π/3)*K ≤ K*arccos(1/n) < (π/2)*K`. — формализация: `euclid_sum_bounds`

## Hagi/Information/

- если каждая задача из `SepSeparated good tasks` допускает подходящий ответ через некоторое состояние `S`, то `tasks.card≤card S`. — формализация: `separated_needs_capacity`

- в аналогичной модели с `encode : A→Q` и `card Q≤2^B` получается `tasks.card≤2^B`. Отдельная `bits_floor` доказывает лишь неотрицательность `logb 2 (card S)` для непустого конечного `S`, а не оценку взаимной информации. — формализация: `router_capacity_bound`

- при `N>0` и `0<devEnergyF dev` существует `k`, для которого `devEnergyF dev/N≤dev k ⬝ᵥ dev k`. — формализация: `recoverable_avg`

## Hagi/Learning/

- [FOOF.lean](Hagi/Learning/FOOF.lean) — `foof_normal_eq`: при обратимости `regCov X lam` определённый `foofW V X lam` удовлетворяет `foofW*regCov=V*Xᵀ`.
- [HRCN.lean](Hagi/Learning/HRCN.lean) — `domainTerm_gauge_shift`: при ненулевом знаменателе сдвиг значений `vs i` на `ws i • b` меняет доменный вклад ровно на `charProjR w b`.
- [HadamardProjectors.lean](Hagi/Learning/HadamardProjectors.lean) — `charProjR_idem`: `charProjR w (charProjR w v)=charProjR w v`.
- [RCDL.lean](Hagi/Learning/RCDL.lean) — `dual_apply`: для `dualW W0 xs vs` доказана поточечная формула `(W0*q)i+Σ_t dotProduct(xs t)q*vs t i`.
- [SpectralBudget.lean](Hagi/Learning/SpectralBudget.lean) — `spectral_budget`: если для каждого `w` квадрат доменной ошибки не превосходит `delta²*‖charProjR w v‖²`, `delta≥0`, то `‖v−Q‖²≤delta²*‖v‖²` в форме скалярного произведения `⬝ᵥ`.
- [TernaryPert.lean](Hagi/Learning/TernaryPert.lean) — `frob_submul`: для конечной вещественной матрицы `E` выходная норма ограничена `√(frobSq E)*eunorm x`; основа — `cs_dotProduct`.
- [ToyTrajectory.lean](Hagi/Learning/ToyTrajectory.lean) — `honest_step_cert`: при `0<eta<2`, `cost≤s.budget` и `lossS a s>0` существуют положительный drop и соответствующий `StepCertT`.
- [TrainingTransition.lean](Hagi/Learning/TrainingTransition.lean) — `taskStep_identity`: энергия после шага равна `taskEnergy S−(2η−T*η²)/2*Σ_j taskGrad S j²`.

- CE смеси распределений не хуже взвешенного среднего CE компонент (Jensen); логит-смесь и смесь распределений — разные объекты.

- `auditSpendChain`, `auditSpendChain_delta_split`: цепочка из m принятых адаптаций, адаптация k тратит срез δₖ на задачу tsk k; `∑ spent = ∑ spent₀ + ∑ₖ δₖ`. Контракт контроля забывания старых задач — не доказан.

## Hagi/Model/

- `switch_floor` и `switch_floor_eq_iff`: при `n>0` и `ΣP=1` выполнено `1/n≤ΣPᵢ²`, с равенством ровно при `P i=1/n` для всех `i`; неотрицательность `P` для этой квадратичной формулировки не требуется.

- если `A*ᵥx=0`, то `(W+B*A)*ᵥx=W*ᵥx`. — формализация: `lora_kernel_preserved`

- `ReZero.rezero_perturb_bound`: для `rezeroStep` доказано `‖rezeroStep x fx alpha−x‖≤|alpha|*‖fx‖`; нулевой коэффициент оставляет `x` неподвижным.

- На конечном носителе уровней `k` стоимость задана как
  `adaptiveCost c M = Σ_l c l · M l ^ 2`. При `0 ≤ c l`, `0 ≤ M l`,
  `0 ≤ L`, `0 < r` и поточечном условии `M l ≤ L / r`
  `adaptive_le_static` доказывает
  `adaptiveCost c M ≤ Σ_l c l · (L / r) ^ 2`.

- при тех же условиях, если дополнительно — формализация: `adaptive_lt_of_strict`
  `0 < c l₀` и `M l₀ < L / r`, неравенство стоимостей строгое.

- [AlignmentRisk.lean](Hagi/Model/AlignmentRisk.lean) — Для непустого конечного `V` и строго положительных нормированных `p q : V → ℝ`, `0 ≤ c` и односторонней посылки `risk ≤ c · ((1/2) · Σ_v |p v - q v|)` `kl_budget_risk_bound` даёт
- [Attention.lean](Hagi/Model/Attention.lean) — `gqa_kv_ratio`: при `1 ≤ T`, `1 ≤ d`, `n_kv < n_h` отношение стоимостей KV-кэшей равно `(n_kv : ℝ) / n_h`, а `gqa_kv_lt` делает его строго меньшим единицы. `mla_cache_saving` даёт
- [AttentionSpend.lean](Hagi/Model/AttentionSpend.lean) — `hybrid_ratio`: при положительных `T n n_h d` `hybridAttnCost T w n_kv d / denseAttnCost T n n_h d = ((2*w+1 : ℝ)/n) · ((n_kv : ℝ)/n_h)`. При `2*w+1 < n` и `n_kv < n_h` отношение строго
- [BYOL.lean](Hagi/Model/BYOL.lean) — Для `bl u v = 1 - cosS u v` при посылке `CSCarrier u v`, то есть `|cosS u v| ≤ 1`, `bl_bounds` даёт `0 ≤ bl u v ≤ 2`; `bl_zero_at_perfect` превращает `cosS u v = 1` в `bl u v = 0`.

- [CEExpansion.lean](Hagi/Model/CEExpansion.lean) — `ceLogits_expandedParameters`: новый логит равен `ceLogits X θ v + Z v · gamma`; поэтому при `gamma = 0` `ceOneHot_expandedParameters_zero` сохраняет CE при произвольной новой координате
- [CEGradient.lean](Hagi/Model/CEGradient.lean) — На непустом конечном `V` и `EuclideanSpace ℝ (Fin d)` `fderiv_ceOneHot_mulVec` вычисляет направленную производную CE как `Σ_v (softDef (X*ᵥθ) v - oneHot t v) · (X*ᵥh) v`, то есть действие

- [CEPadding.lean](Hagi/Model/CEPadding.lean) — Для любого `d` `d ≤ paddedDimension d`, `paddedLogicalBits d = 16*((d+4)/5)`; `unpadVector (padVector w) = w`.
- [CEQuantized.lean](Hagi/Model/CEQuantized.lean) — На непустом конечном `V` `ceOneHot_le_of_abs_sub_le`: если `∀ v, |z v-y v| ≤ r`, то `ceOneHot t z ≤ ceOneHot t y + 2*r`.
- [CEStorageBound.lean](Hagi/Model/CEStorageBound.lean) — `card_jointCode_le_payload`: `card (JointCode G) ≤ 2^(groupPayloadBits G)`; `log_card_jointCode_le_payload` даёт ту же границу для `log₂ card`.
- [CertifiedTransition.lean](Hagi/Model/CertifiedTransition.lean) — `certifiedTransition_of_advance` при `0 ≤ u.gap`, `0 ≤ u.sp.eta` и `u.sp.kappa*u.sp.s < 2*u.eff.growGain` связывает сертификат с конкретной парой `S : GrowthState X` и `advance S u`.
- [ComputeOptimal.lean](Hagi/Model/ComputeOptimal.lean) — При `0 < A B C` `chinchilla_optimum` задаёт `Nstar = √(A*C/B) > 0` и доказывает `chinchillaLoss A B C Nstar = 2*√(A*B/C)`, а также глобальную нижнюю границу этого значения для
- [ConsolidationMirror.lean](Hagi/Model/ConsolidationMirror.lean) — На непустом конечном `V`, при `0 < T`, строго положительном нормированном `ρ₀`, `grow_gain_from_mirror` равен разность потерь приора и шага Гиббса
- [CycleCertificate.lean](Hagi/Model/CycleCertificate.lean) — `cycle_certificate_composition`: один `CycleCertificate T C Φ B` даёт `C T = C 0 + Σ gain`, `Φ T ≤ Φ 0 - Σ drop + Σ risk` и `B T = B 0 - Σ spend`.

- [DiffAttention.lean](Hagi/Model/DiffAttention.lean) — `sm_shift`: `sm (fun j => x j + c) i = sm x i`; общий аддитивный сдвиг логитов не меняет softmax-веса.
- [DistillCert.lean](Hagi/Model/DistillCert.lean) — Для `DistillCert` на `Fin n → ℝ`, с `0 < delta`, `0 ≤ lip`, `0 ≤ dist2 ≤ dbound` и `dist2^2 = ∑(teacher-student)^2`, `quant_L2` доказывает `∑(quantStudent-student)^2 ≤ n*(delta/2)^2`.
- [GDNBridge.lean](Hagi/Model/GDNBridge.lean) — `gdn_onehot_interp`: one-hot Gated DeltaNet-обновление равно `colInterp S i v g β`; записываемый столбец интерполируется между затухшим состоянием и `v` с коэффициентом `β`.

- [Generative.lean](Hagi/Model/Generative.lean) — DDPM: `alphaBar_succ` задаёт рекуррентность произведения. При `0 ≤ β i ≤ 1` `alphaBar_mono` доказывает невозрастание, а если `0 < b < 1`, `b ≤ β i ≤ 1`, то `alphaBar_exp_bound` даёт
- [Grokfast.lean](Hagi/Model/Grokfast.lean) — `decompose`: `gLow + gHigh = g`; `amp_recompose` переписывает усиленное направление как `(1+lam)*gLow + gHigh`.
- [HNet.lean](Hagi/Model/HNet.lean) — `hier_seq_shorten`: при `1 < r`, `0 < T` выполнено `0 < T/r < T`; `hier_attn_saving` даёт `c*(T/r)^2 = c*T^2/r^2`, а `hier_attn_saving_lt` при `0 < c` делает экономию строгой.
- [HNet2.lean](Hagi/Model/HNet2.lean) — `hier2_compression_product`: при `r1 r2 ≠ 0` `hier2Positions T r1 r2 = T/r1/r2`; при `0 ≤ T`, `1 ≤ r1`, `1 ≤ r2` `hier2_positions_le` даёт неравенство `hier2Positions ≤ T`.
- [HypothesisCompetition.lean](Hagi/Model/HypothesisCompetition.lean) — При `0 < K`, `T ≠ 0` `dhcWeights_pos` и `dhcWeights_sum_one` доказывают строгую положительность и нормировку DHC-весов; `dhcWeights_mono` при `0 < T` сохраняет порядок активаций.

- [LabelSmoothing.lean](Hagi/Model/LabelSmoothing.lean) — При `0 ≤ ε` на непустом конечном `K` `ls_pointwise_dist` даёт точное равенство `|lsTarget q ε i-q i| = ε*|q i-1/card K|`; для нормированной неотрицательной `q` `ls_l1_bound` ограничивает
- [LayerNorm.lean](Hagi/Model/LayerNorm.lean) — `ln_scale_invariant`: для `0 < c` `lnVec (c • x) = lnVec x`.
- [LogitPSV.lean](Hagi/Model/LogitPSV.lean) — Для непустого конечного `k` и строго положительных весов `p` с суммой `1` `logitPSV_gap_nonneg` доказывает `0 ≤ twoGap p (biasedScore base sigma ∘ eps)`.

- [MambaSSM.lean](Hagi/Model/MambaSSM.lean) — `ssm_linear_cost_lt`: при `0 < c κ` и `κ < T` `c*T*κ < c*T*T`.
- [MeasuredEffects.lean](Hagi/Model/MeasuredEffects.lean) — Для `MS`, содержащего способность, бюджет и типизированные эффекты, `trainStep_measured` отождествляет эффекты шага с `measure S batch`, а `trainStep_budget_balance` даёт
- [MeasurementCert.lean](Hagi/Model/MeasurementCert.lean) — Для `StepMeasurement`, чьё поле hband содержит `claimed ∈ [measured-delta, measured+delta]`, `claimed_pos_of_signal` из `delta < measured` получает `0 < claimed`.
- [Memory.lean](Hagi/Model/Memory.lean) — `wt_saving`: для вещественных `m n` с `0 < m*n` `wtParams m n < untiedParams m n`.
- [Mixup.lean](Hagi/Model/Mixup.lean) — `mixLabel_dist`: при `0 ≤ lam ≤ 1` и двух неотрицательных нормированных `y₁ y₂ : K → ℝ` смесь также неотрицательна и нормирована.
- [ModeConnectivity.lean](Hagi/Model/ModeConnectivity.lean) — Для квадратичной `energy a` на `Fin n → ℝ` и `0 ≤ lam ≤ 1` `linear_no_barrier` ограничивает энергию линейного пути величиной `max (energy a w1) (energy a w2)`.
- [ModelSoup.lean](Hagi/Model/ModelSoup.lean) — `soup_mem`: на непустом конечном `K`, при `0 ≤ w i`, `Σw=1` и `c ≤ x i ≤ d` `c ≤ soup w x ≤ d`.
- [ModernHopfield.lean](Hagi/Model/ModernHopfield.lean) — `hopfield_concentration`: при `0 ≤ Delta` и разделении `s iStar ≥ s i + Delta` для всех `i ≠ iStar` softmax-вес лучшего паттерна не менее `1/(1+(K-1)*e^(-Delta))`.
- [MuPScaling.lean](Hagi/Model/MuPScaling.lean) — `muP_width_invariant`: при `0 ≤ eta`, `0 ≤ c` и строчных нормах `≤ c` абсолютное обновление каждого выхода не превышает `eta*c*√(∑x j^2)` без множителя ширины.
- [NeuralComputer.lean](Hagi/Model/NeuralComputer.lean) — Для `S : NCState`, `u : NCInput` `nc_cpu_frozen` и `nc_base_frozen` сохраняют соответственно параметры CPU и тритарную базу.

- [NormAct.lean](Hagi/Model/NormAct.lean) — PreNorm: `preNorm_step_bound` ограничивает шаг суммой норм; `preNorm_depth_bound` при `‖fs t‖ ≤ B` даёт `‖x_L‖ ≤ ‖x0‖ + L*B`.
- [Perceiver.lean](Hagi/Model/Perceiver.lean) — `perceiver_cost_ratio_lt`: при `1 ≤ n`, `2*m ≤ n` `perceiverCost n m / attnCost n < 1`.
- [QuantizedAdvance.lean](Hagi/Model/QuantizedAdvance.lean) — `advanceQ_quantized`: для `S : GrowthState X` `(advanceQ S u q).params = q(S.params-u.sp.eta • u.stepDir)`.

- [RMSNorm.lean](Hagi/Model/RMSNorm.lean) — `rn_scale_invariant`: для `0 < c` `rnVec (c • x) = rnVec x`.
- [RVCore.lean](Hagi/Model/RVCore.lean) — `wordAdd_spec`: `(wordAdd a b).toNat = (a.toNat+b.toNat) % 2^32`; `wordSub_spec` задаёт оборачивающуюся разность по тому же модулю, а `wordAnd_spec` использует `Nat.land`.
- [ReferenceMachine.lean](Hagi/Model/ReferenceMachine.lean) — Для `a w : Fin n → ℝ` `jointStep_energy` даёт `energy a (jointStep a w eta) = (1-eta)^2*energy a w`; `jointStep_energy_decrease` при `0 < eta < 2`, `a ≠ w` делает спад строгим.
- [Residual.lean](Hagi/Model/Residual.lean) — Для нормированного `X`, `‖f t x‖ ≤ eps` и `0 ≤ eps` `res_bounded_drift` даёт `‖resStream f x0 T-x0‖ ≤ T*eps`.
- при |a_i − b_i| ≤ d для всех i получается ‖softmax(a) − softmax(b)‖₁ ≤ 2·(e^{2d} − 1) (для d ≤ ½: ≤ 3.44·d); опора: Σ e^{b_j} ≤ e^d·Σ e^{a_j} и Σ|p − q| = 2·Σ_{q ≤ p}(p − q). — формализация: `softDef_l1_lipschitz`
- ‖softmax(a) − softmax(b)‖₂ ≤ 2·(e^{2‖a − b‖₂} − 1) — без посылок (следствие ℓ₁-оценки и Σx² ≤ (Σ|x|)²); константа 1 не доказана. — формализация: `softDef_l2_lipschitz`
- [Routing.lean](Hagi/Model/Routing.lean) — `softDef_odds`: точное обновление шансов softmax при произвольном сдвиге скоров `a⁺j/a⁺k = (aj/ak)·e^(Δsj−Δsk)` — без приближений первого порядка.

- [Sidon.lean](Hagi/Model/Sidon.lean) — `sidon_pair_diff_injective`: для Sidon-`S`, `t i ∈ S`, `StrictMono t`, `i<j`, `k<l` равенство `t j-t i = t l-t k` влечёт `i=k`, `j=l`.
- [SoftmaxStep.lean](Hagi/Model/SoftmaxStep.lean) — Для одномерной `logitCE` `logitCE_deriv` даёт производную `-1/(1+exp w)`, а `grad_lipschitz` — глобальный коэффициент `1/4`.

- [SourceMixture.lean](Hagi/Model/SourceMixture.lean) — `mixture_sum_one`: если `Σλ=1` и каждый источник нормирован, смесь нормирована; `mixture_nonneg` дополнительно требует `0 ≤ λ`, `0 ≤ p s x`.
- [SpecDecoding.lean](Hagi/Model/SpecDecoding.lean) — `anchor_eq_ema`: `anchorSeq α x n = ema (1-α) x n`; `anchor_stable` при `0 ≤ α ≤ 1` и всех `x t ∈ [lo,hi]` сохраняет всю якорную траекторию в `[lo,hi]`.

- `batchMeanDirection_eq_neg_meanResidualTranspose` отождествляет среднее
  собственных отрицательных направлений с `−meanResidualTranspose X θ y`;
  `batchMeanAction_common` даёт среднее действие `−batchAlignment X θ y`.
  При `0 < batchRangeSquare X θ y` `batchLoss_safeStep_lt` строго снижает
  арифметическое среднее CE на заданном конечном батче.

- Для `Blocks m = Fin 3 → Fin m → ℝ` `global_eq_mean_blocks` доказывает
  `(globalRms x)^2 = (∑ b : Fin 3, (blockRms (x b))^2) / 3`.

- если `blockRms (x b₁) = blockRms (x b₂)` для — формализация: `equal_blocks_global`
  всех блоков `b₁ b₂ : Fin 3`, то `globalNorm x = blockNorm x`.

- `ceBound_mul_joint_normalizedCE` восстанавливает исходный one-hot CE
  умножением нормированной потери на положительный `ceBound X`;
  `sample_budget_normalized_eq_raw` даёт точное преобразование бюджета
  при `B ≠ 0`, `eps ≠ 0`.

- полный кандидат — формализация: `shortcutScales_eq_fast_of_coupledPenalty_eq_zero`
  fast с нулевым `coupledPenalty` возвращается без изменений; при
  ненулевом штрафе используется точный `selectedCoupledScales`.

- в обеих ветвях значение — формализация: `shortcutScales_score_eq_selectedCoupled`
  `coupledPenalty` равно значению на полном связанном минимизаторе; это
  равенство оценок, а не равенство выбранных кодов или исходного CE.

- Для конечного непустого `V` и любого `0 ≤ η`
  `ceOneHot_next_le` доказывает
  `CE(next η) ≤ CE θ - η*ceAlignment X θ t +
  (η*ceStepRange X θ t)^2/8`; направление —
  отрицательный транспонированный softmax-остаток.

- Для эквивалентности `(Fin G × Fin 5) ≃ Fin (5*G)` и непустого `V`
  `ceOneHot_joint_le_blockPenalties` доказывает
  `CE(jointParameters e w scales) ≤ CE w + Σ_g blockPenalty e X w g (scales g)`.

- каждый избранный код минимизирует — формализация: `selectedGroupScales_spec`
  `blockPenalty` среди полного конечного семейства из 255 кодов.
  При `2 ≤ G` независимый локальный поиск использует строго меньше
  математических вычислений оценки, чем полное число совместных кандидатов.

- Для непустого конечного `V`, `HasFDerivAt f J θ`,
  `A = -(fderiv CE(f) θ d)`, диапазона `(J d)u-(J d)v ≤ R` и остатка
  `‖f w-f θ-J(w-θ)‖ ≤ ρ*‖w-θ‖^2` на `closedBall θ r`
  `ceOneHot_local_line_majorize_of_jacobian_remainder` при `0 ≤ η` и
  `η*‖d‖ ≤ r` даёт
  `CE(f(θ+ηd)) ≤ CE(fθ) - η*A + η^2*(R^2/8 + 2*ρ*‖d‖^2)`.

- `selectedCoupledScales_spec` минимизирует `coupledPenalty` по всему
  пространству функций `Fin G → DyadicScaleCode`;
  `selectedCoupledScales_le_selectedGroupScales_total` сравнивает этот
  минимум с суммой раздельных блочных штрафов, не упорядочивая исходный CE.

- на истории пар «банк кодов — метка» с — формализация: `raw_bank_freedman_confidence`
  непустым конечным типом меток, при `0 < r`, `0 ≤ V`, вероятность того, что
  условная граница дисперсии `V` влечёт одновременное
  `|historyAdditive ...| < r` для всех `m` моделей, не менее
  `1 - 2*m*e^(-r^2/(4*(V + ceBound X*r)))`.

- `ramStore`/`ramLoad` — протокольный API поверх
  GDNRAM-носителя; `ram_store_load_roundtrip` — store→load по
  тому же адресу возвращает значение в точности (упаковка
  идеального one-hot roundtrip), `ram_store_isolation` — load по
  другому адресу не затронут записью (one-hot независимость
  слотов, режим lag-1).

- Для непустого конечного `V` производная CE вдоль
  `gatedDirection X θ t` в нуле равна `-gatedAlignment X θ t`
  (`hasDerivAt_gatedLineObjective`).

- При `0 < gatedAlignment X θ t`
  `exists_gated_ceOneHot_descent` даёт существование `η > 0` со строгим
  локальным снижением фактического CE управляемой модели; явный размер
  шага в этой теореме не вычисляется.

- NT-Xent: `nt2_nonneg`, `nt2_anti`, `nt2_zero_margin` и `nt2_le_log2`
  для `nt2 m = ln(1+e^(-m))` дают неотрицательность, строгое убывание
  по марже, значение `log 2` при `m=0` и верхнюю границу `log 2` при
  `0 ≤ m`.

- если `S.params = w` для — формализация: `machine_param_bridge`
  `S : GrowthState (EuclideanSpace ℝ (Fin n))`, то параметры `advance`
  равны `jointStepE a w eta`; `0 < eta` входит в построение входных данных.

- нелинейная лемма о спуске — при — формализация: `ceOneHot_nonlinear_descent_le`
  посылках мажоризатора Якобиана (оструктуренный остаток
  `‖f w-f θ-J(w-θ)‖ ≤ ρ*‖w-θ‖^2` на шаре `r`, диапазон `(J d) ≤ R`,
  `η*‖d‖ ≤ r`) `CE(f(θ+ηd)) ≤ CE(fθ) - η*A +
  (nonlinearCurvature R ρ ‖d‖^2 / 2)*η^2`, где составная кривизна
  `nonlinearCurvature R ρ dn = R^2/4 + 4*ρ*dn` (без отброшенных
  перекрёстных членов).

- GRPO: `groupAdv_sum_zero` при `0 < n` даёт нулевую сумму, а
  `groupAdv_sq_min` доказывает оптимальность среднего как baseline. При
  `0 < sigma` и явном `∑(r-mean)^2 = sigma^2*n` `groupAdv_std_unit`
  даёт `∑A_i^2 = n` для стандартизованных преимуществ.

- RLHF: `rlhf_penalty_floor` для строго положительных нормированных
  `q p` и `0 ≤ β` доказывает, что вычитание `β*klDef q p` не увеличивает
  ожидаемую награду.

- `z = reconstruct R k + (z-reconstruct R k)`; — формализация: `residual_sum_split`
  `refine_geometric` при `0 ≤ D 0`, `0 ≤ rho k` и
  `D(k+1) ≤ rho k*D k` для `k<K` даёт
  `D K ≤ (∏k<K,rho k)*D 0`.

- при `0 ≤ rho k ≤ ρ < 1`, `eps k ≤ ε`, — формализация: `error_budget_uniform`
  `0 ≤ ε`, `D(k+1) ≤ rho k*D k+eps k` и `0 ≤ D k`
  `D K ≤ ρ^K*D 0 + ε*(1-ρ^K)/(1-ρ)`.

- parametric softmax-head core: оси CE-семейства (gated, tanh,
  packed, grouped/joint scale, padding, held-out confidence, batch
  descent) становятся конфигурацией — `LogitMap` (ident/tanh;
  `LogitMap.apply` — единственная точка рекурсии), `Reduction` с
  весами, `HeadConfig`; функционал `headCE` определён рекурсией по
  конфигурации, `headLoss` — агрегация по reduction. SSOT остаётся
  `Hagi.ceOneHot`: существующие утверждения — инстансы при
  `LogitMap.ident` (`headCE_ident` — определительное равенство);
  ни одно утверждение существующих модулей не меняется. Scale/quantizer
  ось сознательно НЕ конструктор (меняет константы штрафов, не
  функционал).

- `advance_energy_drop` для `S : GrowthState X` и свежего `StageInput X`
  при законах роста/слияния/совместного шага/сжатия даёт
  `compressEnergy ≤ S.energy - (growGain + gap +
  (η*⟪grad,d⟫ - L*η^2*‖d‖^2/2) - κ*s*quantErr)`;
  посылки включают `0 ≤ gap`, `0 < L`, `η ≤ 1/L`,
  `‖d‖^2 ≤ ⟪grad,d⟫` и соответствующие неравенства энергии.

- Для модели `x ↦ ![Real.tanh x, 0]` на `Fin 2`
  `ceOneHot_tanh_step_le` доказывает
  `CE(![tanh(2/33),0]) ≤ CE(![0,0]) - 1/66`; локальная оценка остатка
  имеет радиус `1` и коэффициент `2`.

- `ceOneHot_tanh_step_lt` делает спуск строгим; равенство фактического
  спада величине `1/66` не утверждается.

- residual-шаг `(1+μ)`-липшицев при `μ`-липшицевой ветви `f`. — формализация: `resStep_lipschitz`
- `residual_transfer_le`, `residual_transfer_descent`, `residual_transfer_descent_strict`: сертифицированный спуск головы `δ` (посылка hdrop) переносится через один residual-блок с утечкой `Lc·μ·‖dx‖`; `μ=0` — нулевая утечка.
- Стек `resStack`: `stackGain = ∏(1+μᵢ)`, `stackGain_ge_one`, `resStack_bounds`, `resStack_lipschitz`, `resStack_leak_le` (`‖G(x+dx)−G x−dx‖ ≤ (∏(1+μᵢ)−1)·‖dx‖`), `resStack_transfer_descent` и `resStack_transfer_descent_strict` — перенос спуска через весь стек.
- Не доказано: attention-якобианы, RoPE-точность, GDN RAM-звено, RMSNorm-константы (следующие четыре файла закрывают их посылками).

- softmax-взвешенная композиция `Σ_i p i • v i x`; веса `p` — посылка (фиксированное распределение). — формализация: `attnBranch`
- отклонение ветви при возмущении ограничено максимальным откликом value-отображений (инстанция `Hagi.Core.attention_error_damped`). `attn_branch_lipschitz`: равномерное демпфирование μatt даёт `LipschitzWith μatt`. `attn_norm_branch_lipschitz`: pre-norm (посылка μn) ∘ ветвь даёт `LipschitzWith (μn·μatt)`. — формализация: `attn_branch_damped`
- один attention-блок (pre-norm + ветвь + residual) — утечка `Lc·(μn·μatt)·‖dx‖`. — формализация: `attention_block_transfer`
- Стек: `AttnBlock`, `attnBlockList`, `attnStack`, `attnGain = ∏(1+μnᵢ·μattᵢ)`, `attnBlockList_lipschitz`, `attention_stack_transfer_descent`, `attention_stack_transfer_descent_strict`.
- Не доказано: softmax-карта весов (p от x через QKᵀ) — посылка; Lipschitz RMSNorm — посылка μn; полный forward/backward FastArch3.

- `pairInner (rotVec θ m x) (rotVec θ m y) = pairInner x y`; `rot_norm` — случай `y = x`. — формализация: `rope_pair_inner`
- `toEuc`/`fromEuc`: транспорт `Fin d → ℝ × ℝ` в `EuclideanSpace ℝ (Fin d ⊕ Fin d)` с `‖toEuc x‖² = pairInner x x` (`toEuc_norm_sq`).
- `rotEuc = toEuc ∘ rotVec ∘ fromEuc` — изометрия, `‖R a − R b‖ = ‖a − b‖`. — формализация: `rope_isometry`
- `rope_block_transfer` / `rope_block_post_transfer`: пре/пост-композиция с изометрией сохраняет константу Липшица. `attention_block_rope_transfer`: RoPE-обёрнутый pre-norm attention-блок — та же утечка при `μn·μatt`.
- Стек: `attnRopeBlockList`, `attnRopeStack`, `attnRopeGain = attnGain` (`attnRopeGain_eq`), `attnRopeBlockList_lipschitz`, `attention_rope_stack_transfer_descent`.
- Не доказано: матричная ортогональность `RᵀR = I` и операторная норма; полный FastArch3.

- Носитель `rnVec x i = x i / sqrt (ms x)` (без ε-пола, без аффинного веса). `msE`/`rnEuc`/`rnEpsEuc` на `EuclideanSpace ℝ (Fin n)`, `norm_eq_sqrt`: `‖x‖ = √n·√(msE x)`.
- `rnEuc_not_lipschitz_with` (n ≥ 2): чистый носитель НЕ липшицев глобально. На области `{z | r ≤ ‖z‖}` — `rn_lipschitz_region` с константой `2√n/r`.
- ε-полный носитель `rnEpsEuc ε x i = x i / sqrt (msE x + ε)` глобально `(2/√ε)`-липшицев (`rnEpsEuc_lipschitz`), через `msE_abs_sub_le`.
- `residual_transfer_le_pointwise`; `attention_block_transfer_rmsnorm`: блок с константой `Lc·((2√n/r)·μatt)` (посылки области на обоих концах шага). `attention_stack_transfer_rmsnorm_eps`: стек с μn(ε) = 2/√ε.
- Не доказано: аффинный вес g в носителе; softmax — посылка; полный FastArch3 certificate.

- GDN-блок здесь — mixing-ветвь `gdnMix M x = toLp 2 (M *ᵥ ofLp x)` с GDN-гейтом в посылке (μg-липшицев пред-гейт).
- `IsDoublyStochastic M ⇒ LipschitzWith 1 (gdnMix M)` (через `doublyStochastic_sq_le`, `gdnMix_norm_sub_le`). `gdn_branch_lipschitz`; `gdn_block_transfer`: утечка `Lc·μg·‖dx‖`. — формализация: `gdnMix_lipschitz`
- Стек: `GdnBlock`, `gdnBlockList`, `gdnStack`, `gdnGain = ∏(1+μgᵢ)`, `gdn_stack_transfer_descent`.
- Гибрид: `HybBlock` (конструкторы att | gdn), `hybBlockList`, `hybStack`, `hybGain`, `hybBlockList_lipschitz`, `hybrid_stack_transfer_descent` — стек из attention- и GDN-блоков спускается с произведением gain.
- Не доказано: GDNBridge RAM-чтение/запись и GDN2 memory update как state-сжатия; нелинейный гейт; Sinkhorn (`IsDoublyStochastic` — посылка).

- `FA3Block n ι` (`att a R` — attention-блок с RoPE-обёрткой, посылка изометрии; `gdn g`), `FastArch3Spec`, `fa3BlockList`, `fa3Stack`, `fa3Gain = ∏(1+μᵢ)`, `fa3BlockList_lipschitz`, `fa3Objective`.
- параметрический SoftmaxHead поверх гибридного стека — сертифицированный спуск головы δ (посылка, инстанцируется `ceOneHot_next_le_param`) + Lc-липшицева потеря головы ⇒ утечка `Lc·(∏(1+μᵢ)−1)·‖dx‖`. `fastarch3_transfer_descent_strict`: при `δ >` утечке — строгое убывание end-to-end objective. — формализация: `fastarch3_transfer_descent`

Код: hagi/selfmodel.py:35-60 — Frank-Wolfe по симплексу над нормированными градиентами, `gamma = 2/(2+t)`.

| теорема | формулировка | file:line |
|---|---|---|
| `mgdaCodeDirection`, `SimplexWeights`, `mgdaCodeDirection_mem_convexHull` | смесь кода `d = alpha @ G` на симплексе ∈ convex hull | Hagi/Model/BatchCEDescentMgdaCode.lean:44, :49, :91 |
| `MgdaStationary`, `inner_le_of_mem_convexHull_range`, `mgda_norm_sq_le_of_stationary` | ε-стационарная смесь ⇒ `‖d‖² − 2ε ≤ ‖c‖²` для всех `c` из hull | Hagi/Model/BatchCEDescentMgdaCode.lean:54, :60, :102 |
| `mgda_eq_of_stationary`, `batchGradientMinimizer_eq_mgdaCodeDirection_of_stationary` | `ε = 0` ⇒ смесь = min-norm точке hull; инстанс канона `batchGradientMinimizer` (BatchCEDescent.lean:362; потребитель `evaluatedBatchMinimumNormPath_floor_kept_and_objective_lt` FixedBatch.lean:147) | Hagi/Model/BatchCEDescentMgdaCode.lean:126, :146 |

- Точно на остановке, приближённо `(2ε)` по допуску. Witness: α = (1/2, 1/2) = `segmentMinNorm` e0 e1 (ProjectionDescent.lean:75); негативы [2,−1], [1,0]. Не доказано: код решает на `g/‖g‖`, канон — на raw (моста нет); скорость `O(1/k)`.
- при a, b, T, s > 0, n ≥ 1, |n − s| ≤ 1 и a·T·s³ = 2·b·T²: цена целочисленного ratio переплачивает не больше `b·T²·(2n + s)/(n²·s³)`. — формализация: `hnet_ratio_round_gap`

## Hagi/Model/EnergyReasoning/

- псевдоправдоподобие как локальная условная CE на каноническом
  Prelude-стержне. Логиты `conditionalLogit B K y i a = −pairwiseEnergy B K
  (update y i a)`, условные `conditionalDist = softDef` от них,
  цель `pseudolikelihoodObjective = (Σ ceOneHot (y i) z_i)/|ι|`.

## Hagi/Model/Logic/

- Точная нейро-символьная голова : атомы Венна как
  ReLU-нейроны `vAtom` на {−1,+1}-входах — ровно один активен
  (`vAtoms_sum_one`, `vAtoms_mem`); голова `vennHead` линейна по атомам
  с {0,1}-маской (`vennHead_mem`).

- 64-случайный мост: на знаковых входах голова — формализация: `vennHead_exact`
  вычисляет значение истинности маски `Hagi.Data.BoolVenn` (16 масок ×
  4 входа).

## Hagi/Numerics/

- для нормированной `p` — формализация: `ce_grad_sum_zero`
  `Σ(softDef z-p)=0`; `distill_grad_self_zero` обнуляет остаток при
  `zS=zT`.

- Если `univ.erase t` непуст, `margin_rest_sum` даёт
  `Σ_{j≠t}e^(z j-z t)=e^(-logitMargin z t)`, а `ce_loss_margin`
  переписывает CE как `ln(1+e^(-logitMargin z t))`.

## Hagi/Planning/

- (удаление zero-consumer дубликатов): forward-thinking
  формы `A − L* ≤ log K/eta + eta*T/2` — `router_regret_bound`
  (Hagi/Optimization/MirrorHedge.lean).

- при пошаговой ошибке прогноза не более `ε` на `k < K` и `L`-липшицевости каждой `V k` на `k ≤ K` разность `∑ V k (oh k) - ∑ V k (o k)` не превышает `K*L*ε`. Доказана односторонняя, а не абсолютная, оценка. — формализация: `imagination_compounding`

- из `|Vhat π₁ - V π₁| ≤ ε` и `θ ≤ Vhat π₁` следует `θ - ε ≤ V π₁`. `branching_avoids_detectable_failure` использует одностороннюю ошибку `Vhat - V ≤ ε` и посылку `θ < Vhat π` для исполняемых планов; `branching_dominates_linear` затем отделяет заведомо плохой `π₁` от исполняемого `πb`. — формализация: `adaptive_first_sufficient`

## Hagi/Pretraining/

- [Dust.lean](Hagi/Pretraining/Dust.lean) — `hcDelta` вычисляет среднее `signR (u i) · signR (u j)` по булеву кубу как `if i = j then 1 else 0`. `esUnbiased` при `σ ≠ 0` доказывает точное равенство среднего симметричной разности
- [ProbeError.lean](Hagi/Pretraining/ProbeError.lean) — `fd_probe_error`: при `σ > 0` и модельной гладкости с константой `L` абсолютная ошибка прямой разности не превышает `(L/2)*σ*‖v‖^2`; `linear_probe_exact` даёт точность для аффинной функции.
- [RobustnessLaw.lean](Hagi/Pretraining/RobustnessLaw.lean) — `robust_interpolation_lipschitz_floor`: интерполяция точек с `L`-липшицевой функцией влечёт `|y(i+1)-y i| ≤ L*|x(i+1)-x i|`. `no_lipschitz_interpolator_of_steep` исключает такую функцию при
- [Speedrun.lean](Hagi/Pretraining/Speedrun.lean) — `cePartition_move` точно вычисляет изменение суммы экспонент при сдвиге одного логита. При положительной исходной сумме `ceLogit_move_change` выражает изменение CE как целевой член
- [SyntheticPretrain.lean](Hagi/Pretraining/SyntheticPretrain.lean) — `time_to_capability_correct`: при достижимости порога и монотонности `C` индекс `TimeToCapability` является первым с `τ ≤ C`, до него `C < τ`, а после него порог сохраняется.

## Hagi/Runtime/

- [BF16Delta.lean](Hagi/Runtime/BF16Delta.lean) — `Code` и `decode` задают все конечные BF16-коды с точным значением в `ℚ`, включая signed zeros и subnormals. `exists_IsNearest` строит ближайший код для каждого рационального аргумента без
- [ControllerGates.lean](Hagi/Runtime/ControllerGates.lean) — `logitRange_scale` при `tau > 0` даёт линейное масштабирование диапазона, `variance_gate_contract` при `tau ≥ 1` — сокращение квадратичной величины `range^2/8`, а `variance_gate_normalize`
- [TernaryExact.lean](Hagi/Runtime/TernaryExact.lean) — `qTern_error_in` при `s > 0` ограничивает ошибку внутри диапазона через `s/2`, а `qTern_error_out` вне его даёт точное `|x - qTern s x| = |x| - s`. `ternary_split_bound` разлагает полную

## Hagi/Sparsity/

- для ортонормированного семейства `v`, `tol ≥ 0` и строгого условия `∑_{i∈sᶜ} c i^2 < tol^2` норма разности полной и сохранённой сумм строго меньше tol. — формализация: `sparse_step0`

- Оценка не зависит от числа отброшенных индексов: вся их совместная энергия уже учтена в посылке htail.

## Hagi/Spectral/

- если строки `R` линейно независимы и `OrthRows M R`, то ранг `stackRows M R` равен `M.rank + Fintype.card k`. — формализация: `rank_orthogonal_growth`

- если каждая новая строка `u j` ортогональна каждой `g i`, то любой `d` из линейной оболочки `u` также ортогонален всем `g i`. — формализация: `span_growth_zero_interference`

## Hagi/StatMech/Hopfield/

- [CharPatterns.lean](Hagi/StatMech/Hopfield/CharPatterns.lean) — `charEnergy_eq` доказывает `charEnergy v = dotProduct v v / 2` через полный набор характеров.
- [Concentration.lean](Hagi/StatMech/Hopfield/Concentration.lean) — `eunorm_spins` равен `sqrt N`, а `energy_le_frob` при `NeZero N` ограничивает энергию любой конфигурации через `frobSq J / 2`.
- [LowerBound.lean](Hagi/StatMech/Hopfield/LowerBound.lean) — `exists_max_energy` при `N > 0` доказывает существование спиновой конфигурации с максимальной энергией; `partition_ge_witness` для любого `sigma₀` даёт `e^(beta*energy sigma₀) ≤ partition`.
- [Model.lean](Hagi/StatMech/Hopfield/Model.lean) — В конечном объёме определены спины `Fin N → Bool`, энергия `energy N K J σ`, статистическая сумма и плотность свободной энергии; термодинамический предел не вводится.
- [SubMemory.lean](Hagi/StatMech/Hopfield/SubMemory.lean) — `subsetEnergy_eq` выражает энергию подмножества как `(∑_{w∈S} dotProduct (charProjR w v) (charProjR w v))/2`.

## Hagi/State/

objective = energy, risk = riskOf, budget = budgetOf, TaskId = Unit)

- [Transition.lean](Hagi/State/Transition.lean) — `trainStep_quality_unchanged` и `trainStep_evaluate_unchanged` оставляют качество и его покомпонентное значение неизменными. `trainStep_energy_identity` даёт точный квадратичный закон

- для истории пар `(v,x)` плотная свёртка — формализация: `descentFold_eq_effective`
  `W₀+Σ outerProd(v,x)` точно равна эффективным весам представления
  `fromHistory W₀ hist`.

- число сохраняемых элементов блоков равно — формализация: `history_storage_cost`
  `hist.length·(|m|+|n|)`.

## Hagi/Step/

- [ArmijoAcceptance.lean](Hagi/Step/ArmijoAcceptance.lean) — `armijo_sufficient_decrease`: из направленности `⟪g,d⟫ ≤ -c1*‖d‖^2`, `c1 > 0`, `alpha > 0` и квадратичной гладкости следует `J(alpha•d) ≤ J 0 - (c1 - L*alpha/2)*alpha*‖d‖^2`.
- [BatchBudget.lean](Hagi/Step/BatchBudget.lean) — `noiseEps_sq` при `m > 0`, `sigma ≥ 0`, `0 < delta ≤ card K` вычисляет `noiseEps^2 = sigma^2*‖d‖^2*(2*ln(card K/delta)/m)`.
- [CPUFreeze.lean](Hagi/Step/CPUFreeze.lean) — `cpu_frozen` по определению `safeStep` возвращает нулевую CPU-компоненту обновления.
- [CausalFilter.lean](Hagi/Step/CausalFilter.lean) — `gqa_shared_score` при `Km q = Kv (g.kvOf q)` доказывает равенство оценок внимания GQA и MHA; сюръективная группировка `GQA` даёт `gqa_cache_card : card KV ≤ card Q`.
- [Compound.lean](Hagi/Step/Compound.lean) — `compound_c_stabilizes` при `α > 0`, `D,J ≥ 0`, `D < G0`, `ε > 0`, измеренных оценках `c t ≤ α*G t + J`, `G t ≤ D + (G0-D)*a^t` и `a^1 ≤ ε/(α*(G0-D))` ограничивает именно `c 1` через
- [Dominate.lean](Hagi/Step/Dominate.lean) — `domination_decompose` раскладывает `⟪gi,d⟫` на компоненту вдоль `gs` и остаток. При положительных нормах, `‖d‖*‖gs‖/2 ≤ ⟪d,gs⟫` и `⟪gi,gs⟫ ≤ -‖gi‖*‖gs‖/4` теорема `domination_regression`
- [FrobeniusLMO.lean](Hagi/Step/FrobeniusLMO.lean) — `sgd_stable_step`: при `G ≠ 0`, `eta > 0`, `lam > 0`, квадратичной верхней оценке и `eta < 2*⟪G,G⟫/(lam*‖G‖^2)` получается `L' < L`.
- [GPM.lean](Hagi/Step/GPM.lean) — `gpm_zero_forgetting`: при `gpmOrth ΔW xs` для любого `W` и каждого старого входа `(W+ΔW)*ᵥxs k = W*ᵥxs k`.
- [GradCentralization.lean](Hagi/Step/GradCentralization.lean) — `gc_zero_sum` доказывает нулевую сумму центрированного градиента; `gc_pythagoras` даёт `∑g^2 = ∑(gc g)^2 + card V*(popMean g)^2`.
- [GradClip.lean](Hagi/Step/GradClip.lean) — `clip_norm_le` при `R ≥ 0` даёт `‖clip R g‖ ≤ R`; `clip_eq_of_le` оставляет `g` на месте при `‖g‖ ≤ R`, а `clip_idem` доказывает идемпотентность при `R ≥ 0`.
- [HybridState.lean](Hagi/Step/HybridState.lean) — `stale_momentum_bias`: если `slot = g0`, существует bias, для которого `slot = gt + bias` и `‖bias‖ = ‖g0-gt‖`; доказана только эта одношаговая алгебра.
- [Joint.lean](Hagi/Step/Joint.lean) — `jointStep_conflict_regression`: при `L > 0`, `g ≠ 0`, `gc ⬝ᵥ g < 0`, двусторонней квадратичной посылке `-L*‖v‖² ≤ vᵀHc v ≤ L*‖v‖²` и `0 < lr < 2*|gc ⬝ᵥ g|/(L*‖g‖²)` приращение `quadIncr`
- [JointPreserve.lean](Hagi/Step/JointPreserve.lean) — `diversity_noncollapse` фиксирует верхнюю траекторную оценку через стартовое разнообразие и геометрическую сумму инъекций; сама по себе она не даёт положительного нижнего порога.
- [LazyAdam.lean](Hagi/Step/LazyAdam.lean) — `lazyDecay_exact` вычисляет `d`-кратную итерацию `x ↦ beta2*x` как `beta2^d*v0`; `dense_m_decay` даёт аналогичную формулу траектории момента.
- [LiveDeltaSafe.lean](Hagi/Step/LiveDeltaSafe.lean) — `safe_update_window`: при `L i > 0`, `eps i ≥ 0`, `eta ≥ 0`, `d ≠ 0`, квадратичной посылке `h_lipline` и `eta ≤ safeqpEtaMax g eps L d` доказано `dL i ≤ eps i` для всех защищаемых целей.
- [MDLThreeCurrency.lean](Hagi/Step/MDLThreeCurrency.lean) — `mdlObjective_delta` раскладывает изменение цели в изменение ошибки предсказания плюс `λ` на изменение длины описания.
- [Muon.lean](Hagi/Step/Muon.lean) — `muon_step_bound` и квадратичный `muonDir_norm_sq_le`: если `‖P z‖ ≤ ‖z‖` для всех `z`, то `muonDir P g` не увеличивает норму и квадрат нормы.
- [NCEExact.lean](Hagi/Step/NCEExact.lean) — `nce_decomposition`: при `0 < p v → 0 < q v` на поддержке `p` выполнено `log p = log q + ln(p/q)`; `nce_correction_pos` доказывает положительность этой коррекции.
- [NewtonSchulzMatrix.lean](Hagi/Step/NewtonSchulzMatrix.lean) — `newton_polar_scalar_error` при `x > 0` даёт точное `newtonStep x - 1 = (x-1)^2/(2*x)`; одновременно `newtonStep x ≥ 1`. На ветви `x ≥ 1` доказаны `newton_step_descent` и оценка ошибки
- [NoisyPL.lean](Hagi/Step/NoisyPL.lean) — `variable_telescope`: если `0 ≤ c t ≤ c0 < 1`, `d ≥ 0`, `e 0 ≤ e₀` и `e(t+1) ≤ c t*e t + d`, то `e t ≤ (∏_{k<t}c k)*e₀ + d/(1-c0)`.
- [PreconditionerDescent.lean](Hagi/Step/PreconditionerDescent.lean) — `preconditioned_descent`: при `L ≥ 0`, `mu > 0`, `alpha > 0`, `alpha < 2*mu/L`, коэрцитивности `mu*‖u‖² ≤ ⟪g,u⟫` и квадратичной гладкости получается оценка с множителем
- [ProjectionDescent.lean](Hagi/Step/ProjectionDescent.lean) — `min_dist_to_vi`: для выпуклого `C`, `ds ∈ C` и минимальности `dist ds g0` среди всех `d ∈ C` выполнено `⟪g0-ds,w-ds⟫ ≤ 0` для всех `w ∈ C`.
- [RiemannNewtonPolar.lean](Hagi/Step/RiemannNewtonPolar.lean) — `radial_tangential_curvature`: при `r > 0`, глобальных `HasDerivAt φ (g x) x` и `HasDerivAt g (gg x) x` производная по `s` от `deriv (fun s' => φ (sqrt(r^2+s'^2))) s` в нуле равна `g r/r`.
- [RobustDescent.lean](Hagi/Step/RobustDescent.lean) — `biased_norm_upper` и `biased_inner_lower`: из `‖ĝ-g‖ ≤ m` следуют `‖ĝ‖ ≤ ‖g‖+m` и `(‖g‖²-m²)/2 ≤ ⟪g,ĝ⟫`.
- [SNRWeights.lean](Hagi/Step/SNRWeights.lean) — `uniform_is_mean` переписывает сумму `(1/r)*(dev i)^2` как `(∑dev i^2)/r`; условие `r > 0` в самом тождестве не требуется из-за тотализации деления Lean.

- [SafeQPStep.lean](Hagi/Step/SafeQPStep.lean) — `safeqp_eta_max_conflict_free`: при `L i > 0`, `eps i ≥ 0`, `0 ≤ eta`, `d ≠ 0`, `⟪g i,d⟫ ≥ 0` и линейной оценке `dL i ≤ −eta⟪g i,d⟫ + L i·eta²‖d‖²/2` условие
- [SignSGD.lean](Hagi/Step/SignSGD.lean) — `sign_inner_nonneg`: для каждого конечного `g` `Σᵢ sign(gᵢ)gᵢ = Σᵢ |gᵢ| ≥ 0`.
- [Upgrades.lean](Hagi/Step/Upgrades.lean) — `skip_bound`: если `p = softmaxW s` — распределение и масса `δ` пропущенного множества меньше `1`, после удаления этого множества и перенормировки сумма абсолютных изменений весов не
- [WarmupSchedule.lean](Hagi/Step/WarmupSchedule.lean) — `warmup_eta_monotone`: при `c ≥ 0`, `ρ,Kρ > 0` и `0 < Δ' ≤ Δ` выполняется `warmupEta(Δ) ≤ warmupEta(Δ')`.
- [WeightDecay.lean](Hagi/Step/WeightDecay.lean) — `wd_norm_bound`: при `λ > 0`, `0 ≤ eta λ ≤ 1`, `‖g t‖ ≤ G` и рекуррентности `w(t+1) = (1−etaλ)w(t) − eta·g(t)` для всех `t` выполняется `‖w t‖ ≤ max(‖w 0‖,G/λ)`.

- Минибатч-оценка `ĝᵢ = gᵢ + m⁻¹Σⱼ ξᵢⱼ` имеет точную проекцию
  `⟪ĝᵢ,d⟫ = ⟪gᵢ,d⟫ + m⁻¹Σⱼ⟪ξᵢⱼ,d⟫`.
  При фиксированном `d ≠ 0`, `σ > 0`, `0 < δ < 1` и измеримых, центрированных,
  независимых по `j < m` проекциях с `‖ξᵢⱼ‖ ≤ σ`,
  `stochastic_safeQP_feasibility` переносит оценочные ограничения
  `−eps i ≤ ⟪ĝᵢ,d⟫` в истинные `−(eps i + noiseEps) ≤ ⟪gᵢ,d⟫`
  с вероятностью не менее `1 − δ`.

| теорема | формулировка | file:line |
|---|---|---|
| `ema_one_unbiased` | `m̂₁ = g₁` | Hagi/Step/AdamDirection.lean:67 |
| `adam_first_step_dot_nonneg`, `adam_first_step_dot_pos` | `d_i = g_i/(abs(g_i)+eps)`: `⟨g,d⟩ ≥ 0`; `> 0` при `g ≠ 0` | Hagi/Step/AdamDirection.lean:74, :85 |
| `adam_coord_sign_flip_neg`, `ema_sign_flip_negative`, `adam_step_not_always_descent` | контрпример шага 2 (β₁ = 9/10, g₁ = 1, g₂ = −1/10) ⇒ `⟨g₂,d₂⟩ < 0` | Hagi/Step/AdamDirection.lean:106, :125, :116 |

- Шаг кода принимается измерённым гейтом `backtrackAccept` ⇒ h1 для Adam-шага требует `backtrackAccept`.
- [GPMFreeRatio.lean](Hagi/Step/GPMFreeRatio.lean) — `rhoFree U g = ‖projOut U g‖²/‖g‖²` — доля градиента в свободном подпространстве GPM; `rhoFree_le_iff_lost`: ρ ≤ τ ⇔ проекция выбрасывает ≥ (1−τ)‖g‖²; `rhoFree_eq_one_of_orth` — после точного роста градиент в новых координатах имеет ρ = 1; `dot_projOut_self`, `signal_share_le` — сигнал шага ⟨g, Pg⟩ = ‖Pg‖², τ — допустимая доля потери сигнала; `rhoFree_matrix_eq` — матричный ρ = взвешенное среднее столбцовых ρ (совпадает с кодом).

## Hagi/System/

- при `lam,nu ≥ 0`, согласованной цепочке — формализация: `cycle_certificate_sound`
  сертификатов и условии
  `lam(Rgrow+Rmerge+Rjoint) + nu·epsQ ≤
    gap + eta·inner − L·eta²dnorm²/2 − κqerr`,
  конечный потенциал `E + lam·R + nu·max(0,qTarget−q)` не превышает начального.

- Определение `joint` задаёт именно `params' = params − eta·stepDir`,
  `energy' = effects.jointEnergy`,
  `protectedRisk' = protectedRisk + effects.jointRisk` и
  `budget' = budget − effects.jointCost`; `potential S = energy + protectedRisk`.

- [StepCertificate.lean](Hagi/System/StepCertificate.lean) — `stepCertificate_base`: базовая часть сертификата, построенного по состоянию и `epsG ≥ 0`, совпадает с `verify S`.
- [UnifiedStep.lean](Hagi/System/UnifiedStep.lean) — `unified_step_budget`: при `Δ,Tt > 0` гиббсовы веса дают ожидаемую потерю не выше `m + Tt·log|ι|` для некоторой нижней границы `m` всех потерь, а ошибка `gridQ` композитного обновления не

## Hagi/Unified/

- при `w t ≥ 0` и `Σt w t = 1` взвешенная — формализация: `merge_stage_linked`
  categorical CE среднего логита не превосходит взвешенного среднего CE
  отдельных логитов.

- `stitchedMaster w E = Σ i, w i • E i`; `stitching_master_supermartingale`:
  a finite family of supermartingales with nonnegative weights stitches
  into a supermartingale (Finset-induction, Mathlib canon
  Mathlib Supermartingale.add / Supermartingale.smul_nonneg; the
  empty case is gated by
  `[Nonempty k]` — the zero-process certificate needs an unavailable
  norm instance on the bare Pi type).

- `stitchedMasterCountable w E t = ∑' k, w k · E k t` — счётное
  (tsum) сшивание мастером; веса на ℕ с посылкой `Summable w`
  (load-bearing: без неё junk-tsum опровергает теорему,
  контрпример w = (3/2)^k с E ≡ 2^{-k} задокументирован в шапке
  модуля).

- μ[M₀] = ∑' w k · μ[E k 0] — — формализация: `stitching_countable_initial_mass`
  счётный аналог `stitching_master_initial_mass`; tsum/integral
  interchange через Mathlib-леммы integral_tsum и
  ofReal_integral_norm_eq_lintegral_enorm (ennreal-кастинг —
  вся счётная бухгалтерия).

- если начальный `FloorKept` и `0 ≤ b 0` даны, а каждое — формализация: `certified_loop`
  звено — `StepCert`, то сумма `(certs t).trans.objectiveDrop` не превосходит фактического
  убывания `obj(f 0)−obj(f n)`, финальное качество удовлетворяет floor,
  `b n ≥ 0` и `b n ≤ b 0 − Σ budgetSpend`.

- `certified_loop_all` сохраняет компонентный floor на каждом `t ≤ n`;
  `certified_loop_strict` при `n ≥ 1` дополнительно даёт
  `obj(f n) < obj(f 0)`.

- [CertifiedTrajectory.lean](Hagi/Unified/CertifiedTrajectory.lean) — `certified_progress_honest`: при `decrease = claimed`, `Φ(t+1) ≤ Φt − decrease + riskCost`, `Φ_min ≤ Φt` для всех `t ≤ T` и заданном интервале `measured−δ ≤ claimed ≤ measured+δ`
- [CommitGate.lean](Hagi/Unified/CommitGate.lean) — `commitProductive`: активный `gate c` влечёт `commitV c < c.V`; `holdSafe` даёт точное равенство `holdV c = c.V`.

- [DerivAlong.lean](Hagi/Unified/DerivAlong.lean) — `ceStepLogitRange_sq_le_featureMass_sq_norm_sq` — острая по-примерная `ceStepLogitRange² ≤ 4·featureAbsSum²·‖ceDirection‖²`; `ceStepLogitQuad_le_engine`
- [DescentCore.lean](Hagi/Unified/DescentCore.lean) — `descent_drop`: в `Objective` с `L > 0` и заданной descent-леммой, если `‖dir‖² ≤ ⟪grad x,dir⟫` и `0 < eta ≤ 1/L`, то `f(x−eta·dir) ≤ f x − eta(1−L·eta/2)‖dir‖²`.
- [DescentCoreDiag.lean](Hagi/Unified/DescentCoreDiag.lean) — `diag_descent_eq`: для `diagE a y x = ½Σᵢaᵢ(xᵢ−yᵢ)²` доказано точное разложение `E(x+d) = E x + ⟪a∘(x−y),d⟫ + ½Σᵢaᵢdᵢ²`.
- [DescentCoreQuad.lean](Hagi/Unified/DescentCoreQuad.lean) — `quad_eta_identity`: для `quadE a w = ½Σᵢ(wᵢ−aᵢ)²` и градиента `w−a` выполняется `quadE(w−eta·grad) = (1−eta)²quadE a w` (мост над `Hagi.Foundations.quad_eta_identity` из
- [Distillation.lean](Hagi/Unified/Distillation.lean) — `soft_dial_max` и `soft_dial_zero`: `softProb x → 1` при `x→+∞` и `softProb x → 1/2` при `x→0`.

- [LinkedProjects.lean](Hagi/Unified/LinkedProjects.lean) — `value_iteration_via_contraction`: при `0 < gamma < 1`, `eps ≥ 0` и `V(k+1)−Vstar(k+1) ≤ gamma(Vk−Vstar k)+eps` получается для всех `k`
- [LinkedQVec.lean](Hagi/Unified/LinkedQVec.lean) — `floor_preserved`: если начальное и каждое состояние списка удовлетворяют `FloorKept`, последнее состояние тоже сохраняет покомпонентный floor.

- [LiveDeltaCycle.lean](Hagi/Unified/LiveDeltaCycle.lean) — `live_delta_cycle`: при SafeQP-окне в фактор-пространстве, `L i > 0`, `eps i ≥ 0`, `eta ≥ 0`, `d ≠ 0`, заданной линейной оценке, принятом динамическом аудите и допустимом масштабе базы
- [Liveness.lean](Hagi/Unified/Liveness.lean) — `liveness_merge`: если `p` строго положительно и нормировано, а отклонения `d` не являются общим константным вектором, то `twoGap p d > 0`.
- [LogitCert.lean](Hagi/Unified/LogitCert.lean) — `logitCE_strictAnti`: скалярная `logitCE` строго антитонна.

- [LoopInstances.lean](Hagi/Unified/LoopInstances.lean) — `quadCert_hits_optimum`: на квадратичной цели шаг `x−quadGrad a x` даёт `quadE = 0`.
- [MachineProto.lean](Hagi/Unified/MachineProto.lean) — `machineProto_gap`: вычисленный `machineGap a w eta` равен `(machineProto a).loss w − (machineProto a).loss(jointStep a w eta)`, так что величина шага берётся из функции весов.

- [NCStepCert.lean](Hagi/Unified/NCStepCert.lean) — `nc_loop_horizon`: при положительных gains, допустимых риске и бюджете, покомпонентном начальном floor и `n ≥ 1` энергия траектории строго убывает, а `S.cpu` остаётся исходным.
- [NegativeTests.lean](Hagi/Unified/NegativeTests.lean) — `risk_limit_respected`: любой `StepCert` даёт `riskSpend ≤ riskLim` непосредственно из своей структуры.
- [CandidateConfig.lean](Hagi/Unified/CandidateConfig.lean) — `CandidateConfig`: кандидатная конфигурация — все параметры вычисляются как функции целей; глобальная оптимальность НЕ доказана и не заявляется.

- [RateTheory.lean](Hagi/Unified/RateTheory.lean) — `pl_linear`: если `κ ≥ 0`, `μ > 0`, `2κμ < 1`, `Estar ≤ obj(f t)`, `2μ(obj−Estar) ≤ gsqr`, `κ·gsqr ≤ drops` и `obj(t+1) ≤ obj t−drops`, то `obj(f n)−Estar ≤ (1−2κμ)^n(obj(f 0)−Estar)`.
- [RecursiveClean.lean](Hagi/Unified/RecursiveClean.lean) — `clean_neuron_of_conditions`: из структуры `CleanCertificate`, положительной внесетевой массы вне корня и непустого множества рёбер следует `branchLocality ≤ εA`, `timeConsistency = 1` и

- [SignComp.lean](Hagi/Unified/SignComp.lean) — `signStepCert`: на квадратичной цели, если `quadGrad a x ≠ 0`, `0 < eta ≤ 1`, начальный floor и `signCommCost k ≤ riskLim`, строится полный `StepCert` для знакового шага; поле
- [SignDescent.lean](Hagi/Unified/SignDescent.lean) — `sign_descent`: масштабированный знаковый шаг `signScale(grad)·sign(grad)` наследует `descent_drop`: при `0 < eta ≤ 1/L` `f(x−eta·dir) ≤ f x−eta(1−L eta/2)‖dir‖²`.

- при `L ≥ 1`, `k < n` и `2w+1 < n` — формализация: `hybrid_cost_lt`
  `hybridCost L k w < denseCost L n`.

- при тех же условиях отношение стоимостей — формализация: `hybrid_ratio_le`
  не превосходит `(k/n)·((2w+1)/n)`. Стоимости — заданные модельные формулы,
  а не измеренные аппаратные затраты.

- монитор `holds p`, условие — формализация: `premises_give_smooth`
  `dnorm² ≤ inner` и отдельно принятая квадратичная модель hsmooth
  дают `E2 ≤ E1 − eta·dnorm²/2`; монитор сам модель не доказывает.

- при `holds p` и `s ≥ 0` доказана только — формализация: `premises_lip_witness`
  `0 ≤ κ·s·dnorm`, а не требуемая липшицева оценка энергии.

- если вычислимый список — формализация: `finiteSelection_cost_eq_minimumResource`
  содержит все действия, выбранная стоимость совпадает со стоимостью
  математического минимума в cast-модели; совпадение самих действий при равных
  стоимостях не утверждается.

- число вызовов отношения равно — формализация: `selectionReport_comparisons`
  `admitted.length − 1` и не превосходит длины исходного списка.
  Это логические вызовы, не инструкции процессора или время.

- Частные результаты показывают, что фильтрованный выбор реально является
  `List.argmin` по memory-first стоимости среди допущенных элементов списка.

- сертификат содержит строгое фактическое убывание — формализация: `honest_actual_drop`
  `obj s' < obj s` и `objectiveDrop > 0`, а не только положительность
  числового показателя.

- два связанных перехода дают — формализация: `honest_telescope`
  `obj s2 ≤ obj s0 − (drop1+drop2)`.

- из квадратичной оценки `E`, `frobDot G ΔW ≤ −ε` — формализация: `microstep_cert`
  и GPM-ортогональности следует
  `E(W+ΔW) ≤ E W − ε + L/2·frobSq ΔW` и
  `(W+ΔW)x_k = W x_k` для каждого защищаемого входа.

- если дополнительно `L/2·frobSq ΔW < ε`, — формализация: `microstep_net_drop`
  энергия строго убывает при сохранении всех этих действий на входах.

- `quadE_eq_energy` и `quadGrad_eq_grad`: квадратичная энергия и градиент
  вычислительной машины совпадают с соответствующими определениями
  `DescentCoreQuad`.

- на этой модели шаг с `eta=1` обнуляет энергию. — формализация: `machine_one_step_zero`

- при — формализация: `trajectory_convergence`
  `Φ(t+1) ≤ Φt−decrease+riskCost` и `Φ_min ≤ Φt` для всех `t ≤ T`
  получается `Σdecrease ≤ Φ0−Φ_min+ΣriskCost`.

- `chain_budget` и `chain_risk` доказывают, что составной контракт
  содержит соответственно суммы бюджетных и рисковых затрат звеньев.

- `TransitionCert` содержит фактический `obj(step s) < obj s` и
  `risk(step s) ≤ risk s + riskLim`; `of_ctv3` строит его из V3-перехода
  для `energy` и `St.protectedRisk`.

- для фактической цепочки `x(t+1)=step(x t)` — формализация: `certs_telescope`
  при `T > 0` цель строго убывает, а `risk(x T) ≤ risk(x0)+T·riskLim`.
- при 0 ≤ μ и ⟨g_old, g_new⟩ ≤ 0 момент m = μ·g_old + g_new даёт ⟨g_new, m⟩ ≤ ‖g_new‖²; при μ·⟨g_old, g_new⟩ < −‖g_new‖² — ⟨g_new, m⟩ < 0 (шаг вдоль момента идёт вверх); reset m = g_new даёт ‖g_new‖². — формализация: `momentum_cross_domain`
- для нестеровского вектора шага v = (1+μ)·g + μ²·g_old (код HAGI_v2): тяга ⟨g, v⟩ = (1+μ)‖g‖² + μ²⟨g_old, g⟩; если reset не сработал (μ·⟨g_old, g⟩ ≥ −‖g‖², 0 ≤ μ), то тяга ≥ ‖g‖²; после reset (v = (1+μ)g) тяга ровно (1+μ)‖g‖². — формализация: `momentum_nesterov_pull_of_no_reset`
- SAM: если локальная острота samW(x) − f(x) ≤ sharp и шаг убывает samW на δ, то f(x') ≤ f(x) − (δ − sharp); при плоском минимуме — ровно δ. — формализация: `sam_descent_bridge`

## Hagi/Semantics/

- для перехода с `u.stepDir ≠ 0` — формализация: `advance_params_ne`
  канонические `S.params` действительно различаются; положительность шага
  закреплена типом входного перехода.

- законный инъективный проектор toW переносит это различие — формализация: `bridge_update`
  на `canonWeights`; `idProj` доказывает существование такого проектора
  на `Fin d → ℝ`.

- при `0 < eta < 2`, `eta ≠ 1`, `a ≠ w` — формализация: `fs_two_steps_productive`
  и `s.weights = w` два последовательных `funStepJoint` строго убывают
  энергию на каждом шаге. Условие `eta ≠ 1` гарантирует ненулевой остаток
  после первого шага.

- `fs_energy_after` вычисляет энергию преемника из его новых весов,
  а не копирует старое значение.

- `RamWriteCert` требует `post = Matrix.updateRow pre address value`,
  чтение по address возвращает value, посторонние адреса неизменны,
  повторная запись идемпотентна.

- `CertifiedMemoryWrite` добавляет фактический `admit c`;
  `certified_gain_margin` извлекает из него
  `lamM·Δcost + lamR·Δrisk + ε_cert ≤ gain`.

## Hagi/Training/

- для фактических `S(t+1)=advance(S t,u t)`, — формализация: `ctv2_family_telescope`
  сертификатов `CertifiedTransitionV2`, grow/merge-оценок, `0 < L`,
  `eta ≤ 1/L`, `‖stepDir‖² ≤ inner`, квадратичного joint и
  `compressEnergy−jointEnergy ≤ κ·s·quantErr`
  получается `Σ stepDrop(u t) ≤ energy(S0) − energy(S T)`.

- `measured_honest` и `measured_lower`: зависимый сертификат связывает
  измерение `m`, фактический спуск `C.drop` и ошибку `d` неравенствами
  `drop−d ≤ m ≤ obj(s)−obj(step s)+d`, а `drop > 0` входит в сертификат.

- по исполненной цепочке из `n` шагов — формализация: `telescope_measured`
  `Σm ≤ obj(s)−obj(traj step s n) + Σd`, и все шаговые `(cs t).drop` положительны.

две definitions.

- `next S eta`: сохраняет все каналы `S`, кроме замены `S.weights`
  на `growthStep S.weights eta`.

- при `0 < eta < 2` и `Σᵢ S.weightsᵢ² ≠ 0` — формализация: `stepCert`
  создаёт `CertStep` с `drop = (1−(1−eta)²)growthQuad S.weights`.
  Его поля `CertStep.drop_pos` и `CertStep.actual` содержат доказательства положительности
  и фактического неравенства, но не являются отдельными top-level теоремами.

- при `λ > 0`, `ρ ≥ 0`, — формализация: `delta_pos_of_dominates`
  `logS−logR ≤ ρ` и `cS−cR > ρ/λ`
  разность `loglik−λ·complexity` строго положительна.

- для индикаторов `zⱼ∈[0,1]`, — формализация: `piR_lower_of_certified`
  `k ≤ N`, `N > 0` и первых `k` единиц получается `k/N ≤ piR z N`.

- Интерфейсный слой над `Hagi.Cert.CertStepGen`: `StepProposal`
  (следующее состояние + канонический сертификат CertStepGen —
  носитель неотделим от доказательства), `StepProvider`
  (init + оракул `step : s → Option (StepProposal …)`); провайдер —
  ЗНАЧЕНИЕ (выбор провайдера — решение политики, не typeclass),
  none = сертифицированного продвижения нет (прогресс и hold
  разделены — `HoldStep`).

## Hagi/Theory/

- при `e(t+1)=d t+e t−comp(d t+e t)`, — формализация: `ef_iterate_shadow`
  рекуррентностях сжатой и полной траекторий с общим началом
  получается точное `xC n−xF n = eta·(e n−e 0)`.

- квадрат нормы несжатого остатка порогового — формализация: `thrComp_barrier`
  компрессора ограничен `|k|·τ²`.

- остаток — формализация: `quotientResidual_gauge_invariant`
  `r_G(z) = inf_φ‖Tz−e^{iφ}z‖` не меняется при фазовом вращении.

- если `Tz = rot φ₀ z`, то `r_G(z)=0`; — формализация: `relativeEquilibrium_residual_zero`
  `relativeEquilibrium_orbit` дополнительно даёт `T^k z = rot(kφ₀) z`.

- `seq_dev_exact` при `s ≠ 1` даёт точное решение скалярной модели
  `x_t−c/(1−s) = s^t·(x₀−c/(1−s))`.

- `step_params`, `step_energy` и `step_capability`: вычисленный преемник имеет
  `params' = next(S.params,eta)`, `energy' = logitCE(params')`, а при
  `capability = −logitCE(params)` и `capability' = −logitCE(params')`.
  Так прирост capability — тот же CE-спуск, без второго учёта каналов.

  TwoDomainConfidence + HoldoutWithoutReplacement + AnytimeHoldoutStop
 .

- для фиксированной до дров модели — формализация: `holdout_concentration`
  `f : Ω → [0,1]`, k > 0: `P[|holdoutMean − popMean| ≥ ε] ≤ 2exp(−2kε²)`;
  `selection_bias_*` — негатив: выбор модели ПОСЛЕ просмотра holdout
  ломает несмещённость.

  (бюджет как premise-канал, ns `Hagi.Theory`) + VerticalCapstone
  (ns `Hagi.Unified`).

- `cfmPsi`/`cfmOtField`/`cfmSigma`: OT-условный путь и замкнутый
  conditional VF (equations 20–22 статьи Flow Matching), честно
  дискретно — на конечном словаре `V`.

- `cfmSampleLoss` + `cfmSampleLoss_eq_sqDiff`: per-sample CFM loss
  === инстанциация `sqDiffObjective` на паре
  (v t (ψ_t x₀), otField) — мост definitional (rfl).

- `RebuildSystem`/`Rebuildable`: контракт — интерпретируемость
  как description-length bound (iWSP rebuild bottleneck, arXiv
  2611.18114): сертификат = существование описания d бюджетом ≤ B,
  чей rebuild R(d) сохраняет качество в пределах ε по лоссу ℓ.

- adapter snap: `adapter_snap_bound` (Lipschitz-оценка адаптера `h = B·A·x`), `adapter_snap_cycle_sound` (телескоп цикла: admission-вклад 0 + certified fd-шаги + snap `q/2^k`).
- rank-adaptive: `rankScore`, `rankSelect`, `rank_select_deterministic`, `rank_select_sound`.
- SVD-«матрёшка»: `adapter_stack_rank_bound` (`rank(Π(I+E_i)−I) ≤ Σ rank E_i`), `cs_row`, `adapter_merge_error_bound` (Frobenius-хвост × Lipschitz ⇒ certified ε-окрестность merge).

- `wd_compl_annihilates`, `wd_proj_preserves`, `naive_decay_leak`: непроецируемый weight decay рушит GPM-память (строгая утечка), проецируемый сохраняет точно.
- шаг в дополнении + projected decay ⇒ `W·P` неизменно. — формализация: `wd_gpm_step_sound`

- `oe_classes_partition`, `oe_search_complete`: первый представитель каждого класса наблюдательно-эквивалентных программ достигается поиском — дедупликация не теряет решение (полнота относительно проб). `oe_search_terminates`.

- `ce_pointwise_of_prob_one`, `ce_covered_zero`, `ce_split`, `ce_total_eq_residual`, `exact_gate_sound`, `exact_gate_rejects_zero`, `ceOneHot_eq_zero_of_softmaxP_eq_one`: символьные эксперты с `p = 1` дают точечный log-loss 0; общий CE = CE остатка.

- композиция инвариантов certified-компонентов одного прогона (без новых фактов). — формализация: `full_loop_sound`
- `coverage_append_monotone`, `iterative_loop_sound`: в итеративном цикле покрытие монотонно растёт.

- `bankUpdate`, `warmTransfer`, `bankBatch`, `adapter_bank_isolation` (_obj): обновление слота j не трогает слот i точно. `warm_transfer_sound`: forgetA = 0 копией + certified-обучаемость warm-init. `bank_composition`. Качество transfer — эмпирика, не теорема.

- суммарная p̂-анти-монотонность при фиксированном числителе и вложенных стенах одной банки. `band_mix_counterex`, `phat_total_not_anti_mono`: контрпример при смешении доменов. — формализация: `sum_phat_anti_mono_single_domain`

| теорема | формулировка | file:line |
|---|---|---|
| `snap_preserves_objective_bound`, `snap_denominator_reset`, `grow_snap_cycle_sound` | certified snap `q/2^k` на границе grow снимает экспоненциальный рост знаменателей | Hagi/Theory/GrowSnap.lean:81, :119, :145 |
| `snap_err_bound` | `\|obj g − obj f\| ≤ L·d·2^-(k+1)` | Hagi/Theory/GrowSnap.lean:215 |
| `snapAdmissible`, `snapK`, `snap_k_admissible`, `snap_k_min`, `snap_k_lt_violates` | k* = минимальное k с `err(k*) ≤ ε`; любое допустимое `k ≥ k*`; `k < k*` ⇒ err строго > ε | Hagi/Theory/GrowSnap.lean:190, :287, :293, :301, :308 |
| `snap_k_eq_ceil` | при `L·d > ε`: `k* = ⌈log₂(L·d/ε)⌉ − 1` | Hagi/Theory/GrowSnap.lean:342 |
| `snapBits`, `snap_bits_err_tradeoff`, `snap_optimal_k` | биты = `d·(k+1)`; k* даёт certified `err ≤ ε` и минимальные биты | Hagi/Theory/GrowSnap.lean:185, :392, :401 |

| теорема | формулировка | file:line |
|---|---|---|
| `neg_transfer_char`, `warm_better_char`, `transfer_boundary` | квадратичная obj, равный бюджет: warm хуже cold ⟺ `2⟪θ,t⟫ < ‖θ‖²` | Hagi/Theory/NegativeTransfer.lean:117, :127, :137 |
| `neg_transfer_adversarial`, `gd_run_dist`, `warm_better_budget` | `t = −c•θ` ⇒ adversarial; бюджет не размывает границу | Hagi/Theory/NegativeTransfer.lean:150, :176, :191 |
| `smooth_obj_transfer_bound`, `sufficient_negative_transfer` | L-smooth obj + GD равным бюджетом ⇒ `f z − n·nlBudget γ L G ≤ f (nlRun n γ grad z) ≤ f z`; стартовый запас > `n·nlBudget` ⇒ warm строго хуже. `G` — binder вдоль траектории | Hagi/Theory/NegativeTransfer.lean:386, :406 |
| `nlDrop`, `nl_drop_bound`, `nlDrop_le_optimal`, `nl_drop_optimal` | `drop = γG² − Lγ²G²/2 ≤ G²/(2L)`, равенство при `γ* = 1/L` | Hagi/Theory/NegativeTransfer.lean:434, :443, :467, :481 |
| `growthGate`, `growth_gate_stay_char` | grow ⟺ `potential_bound > c_add` (равенство → stay) | Hagi/Theory/NegativeTransfer.lean:570, :576 |
| `nl_drop_step_eq`, `nl_drop_total` | в квадратичной модели n шагов уменьшают obj ≤ `n·G²/(2L)` | Hagi/Theory/NegativeTransfer.lean:604, :616 |
| `growth_gate_sound` | `n·G²/(2L) ≤ c_add` ⟹ любое n-шаговое дообучение выигрывает ≤ c_add (stay сертифицирован, grow — нет) | Hagi/Theory/NegativeTransfer.lean:673 |

Условная граница достаточная, не необходимая. Потенциал-модель квадратичная; для L-smooth потолок шире.

- `tritPack`, `tritUnpack`, `tritPack_lt_243`, `trit_roundtrip`, `tritPack_injective`: биекция 5 тритов ↔ байт (`3^5 = 243 ≤ 2^8`).

- `master_theorem_v3` (Hagi/Theory/MasterTheoremV3.lean:83), контракт посылок `OptimizerPremises` (:428): 5 гарантий машины v3 (params-бюджет, zero-forgetting, coverage-монотонность, obj-телескоп, transfer-граница) — конъюнкция делегатов.
- `hagi_master_v31` (:128) = (1)–(8); `hagi_master_v32` (:187) = +(9)(10); `hagi_master_v33` (Hagi/Theory/MasterTheoremV3.lean:252) = +(11); `hagi_master_v34` (:323) = +(12)(13)(14); `hagi_master_v35` (Hagi/Theory/MasterTheoremV3.lean:458) = v3.4 + (O1)–(O7). Каждый клоз — делегат к доказанной теореме, гипотезы дословно.

| # | клоз | делегат |
|---|---|---|
| (1) | params-бюджет ≤ 2·k·dd | `self_compress_loop_sound` |
| (2) | zero-forgetting per-task адаптеров | `adapter_per_task_sound` (AdapterGrowth.lean:579) |
| (3) | certified obj-телескоп ≤ o0 + Σ bounds | — |
| (4) | монотонность покрытия | `iterative_loop_sound` |
| (5) | точный iff-transfer (квадр) | `neg_transfer_char` |
| (6) | snap `k* = ⌈log₂(L·d/ε)⌉−1` | `snap_optimal_k` |
| (7) | каждый байт прочитан окном `covStarts` | `covStarts_covers` |
| (8) | smooth sufficient-transfer: `f z − n·nlBudget ≤ f (nlRun n γ grad z) ≤ f z` | `sufficient_negative_transfer` |
| (9) | guaranteed drop при `γ* = 1/L` равен `G²/(2L)` | `nl_drop_optimal` |
| (10) | любой `i < nB` покрыт окном `hierStarts` при `0 < B`, `0 < s' ≤ w`, любое n | `hier_covers_any_n` |
| (11) | `(hierStarts nB B w w).length = ⌈nB/w⌉` (`0 < w`, `w ∣ B`) — floor любого покрытия | `hier_optimal` |
| (12) | growth first step: `a<0`, `R>0`, `stepEps<2a²/R²` ⇒ `∃ η>0`, `CE_t(L(bη η)) < fOld` | `first_step_strict_improves` |
| (13) | Adam first step: `g≠0`, `eps>0` ⇒ `⟨g, adamDir g g² eps⟩ > 0` | `adam_first_step_dot_pos` |
| (14) | holdout two-way: `\|Θ\|≤N`, `ln(2N/δ) ≤ 2k(ε/B)²` ⇒ `P≥1−δ` [гейт принял ⇒ `pop_new ≤ pop_old + 2ε − margin`] | `holdout_gate_two_way_delta` |
| (O7) | контракт `OptimizerPremises` (MasterTheoremV3.lean:428) | сама структура |
| (O1) | `∇_{W1} CE` одного входа rank-one (`g ⊗ x`); батч: `D CE[Δ] = −⟨Σ_t g_t⊗x_t, Δ⟩` | `w1_grad_rank_one`, `batch_directional_derivative` |
| (O2) | smooth step: `γ* = 1/S_batch`, drop `= ‖D‖²/(2·S_batch)`; вдоль любого d: `γ* = a/(L‖d‖²)` | `w1BatchCE_optimal_step_drop`, `dir_drop_optimal` |
| (O3) | Muon optimality: `⟨G,Δ⟩ ≤ Σσ` на изометриях (`ΔᵀΔ = 1`, `ΔΔᵀ = 1`), максимум достигается | `muon_step_optimal_in_isometry_group`, `wide_step_optimal'` |
| (O4) | NS approximation: `σ₀ ∈ [1/2,1] ⇒ σ₃ ≥ 39/40`; `⟨G, ns_k G⟩ = Σ σ i·ns_seq k (σ i)` | `ns_sigma_min_three`, `muon_alignment_exact`, `wide_alignment_exact'` |
| (O5) | descent certificate: `∃ η>0`, CE строго убывает после `W1 − η·ns_k(Ĝ)`, слой любой формы (один вход, батч) | `muon_step_useful_w1_rect'`, `muon_step_useful_w1_rect_batch'` |
| (O6) | momentum: `⟨G,m⟩ ≥ (1−μ)‖G‖² − μ‖G‖‖m_prev‖`; `⟨G,Xₖ⟩ ≥ ‖m‖_F − ‖G−m‖_F‖Xₖ‖_F` | `momentum_align_cs`, `momentum_align_ge_grad`, `muon_momentum_bound` |

Условия (O1)–(O6): `S_batch > 0`, равные маски до/после шага, вне kink, `G ≠ 0`; прочие посылки — дословно посылки делегатов. Mean-форма батча (`w1MeanCE_optimal_step_drop`) в v3.5 не входит.

- `fact_append_preserves`, `fact_lookup_monotone`: append-only история фактов. Идемпотентности append нет.

- `rangeWrap lo c x m ∈ [lo, lo+m)`; `rangeWrap_fixed_point`: `c % m = 0` не двигает. — формализация: `rangeWrap_inrange`

- `selectW_spec`, `selectW_occam_minimal`, `selectW_budget_bound`: «self-CE elbow» — наименьшее W с `CE ≤ best·(1+tol)`; ≤ maxW окон.

- `consolidate_prompt_empty`, `remember_preserves_pages` (append-only), `learn_from_dialog_archives`. Top-k ранжирование не монотонно — теоремы нет.

| теорема | формулировка | file:line |
|---|---|---|
| `covStarts_covers` | окна k с шагом k (+ суффикс-окно) покрывают каждый байт `[0, n)` | Hagi/Theory/CoverageReading.lean:54 |
| `covStarts_trunc_uncovered_zero` | граница: усечение `windows[-max_span:]` при окон > m отбрасывает старт 0 | Hagi/Theory/CoverageReading.lean:130 |
| `covStartsStep`, `covStarts_eq_step`, `covStartsStep_covers`, `covStartsStep_len_le`, `covStartsStep_adaptive_covers` | старты с шагом s: покрытие точно при `0 < s ≤ w`; окон ≤ `(n−w)/s + 2`; при `(n−w)/s+2 ≤ m` усечение не срабатывает | Hagi/Theory/CoverageReading.lean:171, :178, :184, :220, :233 |
| `hierBlockLen`, `hierStarts`, `hier_covers_any_n`, `hier_peak_window_budget` | 2 уровня (блоки B × `covStartsStep`): покрытие любого n; peak ≤ m окон в блоке при `s = w`, `B = w·(m−1)` | Hagi/Theory/CoverageReading.lean:268, :273, :282, :314 |
| `covStartsStep_len_tiling`, `hier_blocks_sum_tiling`, `hier_total_formula`, `hier_total_min`, `hier_total_floor`, `hier_optimal` | total ≤ `⌈n/B⌉·((B−w)/s+2)`; при `s = w`, `w ∣ B` total `= ⌈n/w⌉`, независимо от B; floor любого покрытия ≥ `⌈n/w⌉` | Hagi/Theory/CoverageReading.lean:352, :387, :438, :460, :494, :531 |
| `ceil_div_anti`, `windowCost_fixed_mono`, `windowCost_linear_bounds`, `windowCost_linear_near_const`, `windowCost_hier` | `totalCost(w) = ⌈n/w⌉·c(w)`: `c(w)=c` — монотонно, оптимум w_max; `c(w)=c·w` — total ∈ `[c·n, c·(n+w))` | Hagi/Theory/CoverageReading.lean:553, :575, :584, :600, :611 |
| `mixedCost_relax_min`, `mixedCost_relax_min_eq`, `mixedCost_lower` | `c(w) = a + c·w²`: непрерывный минимум при `w = √(a/c)`; дискретно `⌈n/w⌉(a+c·w²) ≥ 2n√(a·c)` | Hagi/Theory/CoverageReading.lean:628, :648, :673 |

- Правило: `c(w)=a+c·w^α` ⇒ `w* = (a/(c·(α−1)))^(1/α)`; общий `α>1` и чистая `c·w^α` — вне Lean.

| теорема | формулировка | file:line |
|---|---|---|
| `slot`, `slot_mono`, `slot_last` | oldest-first: `slot k p j = p + j`, query-слот `k−1` = байт `p+k−1` | Hagi/Theory/CoverageReading.lean:707, :716, :720 |
| `slotRev`, `slotRev_first`, `slotRev_last` | реверс: слот 0 = новейший байт | Hagi/Theory/CoverageReading.lean:712, :732, :726 |
| `padSlot`, `padSlot_tail`, `padSlot_last`, `padSlot_full` | generation-путь: левый паддинг + `slot` со сдвигом; `n = k` ⇒ окно = `slot k p` | Hagi/Theory/CoverageReading.lean:741, :746, :754, :763 |

- `covStarts` (:45) — про начала окон, с порядком слотов не пересекается. Инвариант только порядка (смежность цели — не Lean-утверждение).

Код: `h = h + relu(a@W1+b1)@Wo`, `Wo = 0` (lm.py:581-601), `_maybe_grow` (unified.py:383-440), `_certified_finite_step` (lm.py:826).

| теорема | формулировка | file:line |
|---|---|---|
| `identityBlock`, `trunk_function_preserving`, `lmLogits_grow_identity` (→ `lmLogits` LMCompose.lean:214), `function_preserving_growth` | trunk ++ [identity-блок] = старый trunk ⇒ те же логиты (шаг 0). Также: `zero_init_identity` (NonlinearStep0.lean:104), `adapter_neutral_B` (AdapterGrowth.lean:101) | Hagi/Theory/FunctionPreservingGrowth.lean:136, :165, :175, :199 |
| `warmup_telescope`, `warmup_safe`, `warmup_strict` | h0 (старт = fOld) + h1 (каждый шаг `obj' ≤ obj − drop`) ⇒ `obj n ≤ fOld − Σ drop` | Hagi/Theory/FunctionPreservingGrowth.lean:287, :302, :317 |
| `uncertified_step_can_worsen` | без h1 один шаг растёт obj (негатив) | Hagi/Theory/FunctionPreservingGrowth.lean:334 |
| `post_warmup_growth_safe`, `post_warmup_growth_safe_of_certified` | + rollback-гейт (`guardedStep` RollbackGate.lean:86): при любом вердикте `obj ≤ fOld` | Hagi/Theory/FunctionPreservingGrowth.lean:351, :370 |
| `stepEps`, `CertifiedFiniteStep`, `warmup_h1_of_certified_steps`, `warmup_safe_of_certified_steps`, `post_warmup_growth_safe_of_certified_steps` | контракт COMMIT (`drop > 1e-12 ∧ obj' ≤ obj − drop`) ∨ HOLD ⇒ h1 ⇒ `warmup_safe` и rollback-композиция | Hagi/Theory/FunctionPreservingGrowth.lean:394, :401, :409, :425, :436 |
| `uncertified_step_not_certified`, `batch_drop_not_global` | негативы: растущий шаг не проходит контракт; drop на batch ≠ drop на другом functional | Hagi/Theory/FunctionPreservingGrowth.lean:449, :463 |
| `certified_step_block_of_range`, `block_step_certified_of_range_bound`, `block_step_commit_of_range_bound`, `block_range_bound_violated_not_certified` | range-лемма о логитах (`lse_shift_upper` PoEBound.lean:161) не зависит от носителя ⇒ шаг certified при range ≤ r | Hagi/Theory/FunctionPreservingGrowth.lean:490, :506, :520, :535 |
| `linDrop`, `useful_first_step`, `useful_first_step_pos`, `useful_eta_le`, `exists_useful_eta`, `first_step_useful_certified`, `first_step_strict_improves`, `no_signal_no_drop` | линейный по η шаг: `drop_max = 2a²/R²` при `η* = −4a/R²`; `a < 0 ∧ 2a²/R² > stepEps` ⇒ COMMIT и `CE < fOld`; `a = 0` ⇒ `drop ≤ 0` | Hagi/Theory/FunctionPreservingGrowth.lean:578, :583, :589, :596, :619, :640, :675, :628 |
| `chainGrad`, `chain_linear`, `useful_of_adam_first` | `∇(CE∘L) = Jᵀ∇CE`; Adam-first `g ≠ 0` ⇒ `a < 0` ⇒ COMMIT на линейном носителе | Hagi/Theory/FunctionPreservingGrowth.lean:712, :720, :745 |
| `useful_step_of_fderiv`, `useful_of_adam_first_fderiv`, `reluL`, `reluMask`, `reluJacLin`, `reluJac`, `hasFDerivAt_relu`, `hasFDerivAt_reluL`, `useful_of_adam_first_relu` | `fderiv d = −c < 0` ⇒ `∃ η > 0` строгого убывания (`fderiv_ceOneHot_comp_apply` CEGradient.lean:170; `smax_pos` PoEBound.lean:101, `softDef_sum_one` InfoCore.lean:114); Adam-first по b1 relu-блоку вне kink — без certified-величины drop | Hagi/Theory/FunctionPreservingGrowth.lean:809, :864, :892, :896, :913, :925, :899, :936, :981 |

- Не доказано: глобальная достижимость «выразительный блок ⇒ drop ≥ δ»; certified drop для нелинейного носителя `b1` и `W1`; в коде warm-up — голый Adam (unified.py:423-433), h1 условен; L-smooth блока; holdout-гейт — измерение; унификации depth- и width-роста нет.

Слой `W1 : ι → δ → ℝ`, один вход `x : δ → ℝ`, pre-activation `w1Pre x W1 i = Σ_j W1 i j · x j`. Код: `_block_add` lm.py:586, lm.py:594.

| теорема | формулировка | file:line |
|---|---|---|
| `w1Pre`, `w1L`, `w1PreCLM`, `w1Jac`, `w1Jac_apply`, `w1Entry` | `w1L W1 b wo x = reluL (W1ᵀx) b wo`; `W1 ↦ W1ᵀx` непрерывно линейно; якобиан `J·Δ v = Σ_i mask i·(Δᵀx) i·wo i v`; `J v (i,j) = mask i·wo i v·x j` | Hagi/Theory/FirstLayerGrad.lean:49, :54, :59, :72, :77, :114 |
| `hasFDerivAt_w1L` | вне kink (`w1Pre x W1 i + b i ≠ 0`) `w1L · b wo x` дифференцируема по матрице, производная `w1Jac` | Hagi/Theory/FirstLayerGrad.lean:87 |
| `w1_grad_rank_one` | `chainGrad w1Entry p y (i,j) = g i · x j`, `g i = Σ_v (y v − p v)·mask i·wo i v` | Hagi/Theory/FirstLayerGrad.lean:123 |
| `w1_directional_derivative` | `⟨p − y, J·Δ⟩ = −Σ_{ij} (g i · x j)·Δ i j` | Hagi/Theory/FirstLayerGrad.lean:140 |
| `useful_of_adam_first_w1` | вне kink, `g ≠ 0` ⇒ `∃ η > 0`, `CE_t (w1L (W1 + η•d)) < CE_t (w1L W1)` | Hagi/Theory/FirstLayerGrad.lean:167 |
| `w1_rank_one_step_eq_bias` | `ΔW1 = (c/Σx²)•(u ⊗ x)` для одного входа равно сдвигу bias `b + c • u` | Hagi/Theory/FirstLayerGrad.lean:188 |

- Не доказано: certified-величина drop по `W1` в этом файле (закрыт внутри области активации: `w1CE_drop_of_step`, `w1CE_optimal_step_drop`, FirstLayerLip.lean:339/:392); оптимум `ΔW1` по норме Фробениуса; kink вне носителя.

Батч `x : τ → δ → ℝ`, `batchGrad g x i j = Σ_t g t i · x t j`, `fdot G Δ = Σ_{ij} G i j·Δ i j`, `frobSq A = Σ_{ij} A i j²`. Код: `W1 -= (cos_lr · 0.7) · newton_schulz_orthogonalize(m1, iters=3)` core.py:1755; лосс — среднее CE по батчу (lm.py:688).

| теорема | формулировка | file:line |
|---|---|---|
| `batchGrad`, `fdot`, `frobSq`, `rowGrad`, `r1`, `colComb` | носители: батч-градиент, спаривание, квадрат нормы, `u ⊗ v`, `Gᵀ u` | Hagi/Theory/BatchRankOne.lean:48, :52, :55, :58, :166, :170 |
| `batch_directional_derivative` | `Σ_t⟨p_t − y_t, J_t·Δ⟩ = −Σ_{ij} (batchGrad g x i j)·Δ i j` | Hagi/Theory/BatchRankOne.lean:65 |
| `frobSq_nonneg`, `fdot_sq_le`, `frob_inner_abs_le`, `frob_inner_le` | Коши–Шварц: `⟨G,Δ⟩² ≤ ‖G‖²_F·‖Δ‖²_F` | Hagi/Theory/BatchRankOne.lean:93, :99, :107, :114 |
| `frob_step_le` | `frobSq Δ ≤ R²` ⇒ `−R·‖G‖_F ≤ ⟨G, Δ⟩` | Hagi/Theory/BatchRankOne.lean:120 |
| `sgd_step_attains` | `G ≠ 0` ⇒ `Δ = −(R/‖G‖_F)•G` допустим и `⟨G, Δ⟩ = −R·‖G‖_F` — SGD-направление оптимально в шаре Фробениуса | Hagi/Theory/BatchRankOne.lean:136 |
| `rank_one_inner` | `⟨G, u ⊗ v⟩ = ⟨v, Gᵀu⟩` | Hagi/Theory/BatchRankOne.lean:176 |
| `rank_one_le` | `⟨G, u ⊗ v⟩ ≤ ‖v‖·‖Gᵀu‖` и `‖Gᵀu‖² ≤ ‖u‖²·‖G‖²_F` | Hagi/Theory/BatchRankOne.lean:184 |
| `rank_one_best_v` | `Gᵀu ≠ 0` ⇒ `v = Gᵀu/‖Gᵀu‖` даёт `⟨G, u ⊗ v⟩ = ‖Gᵀu‖` | Hagi/Theory/BatchRankOne.lean:209 |

- Батч здесь — сумма по `τ` без деления на размер. Спектральный аналог T2 (max `⟨G,Δ⟩` при `‖Δ‖_2 ≤ 1` равен `σ_max(G)`) — MuonSpectral; в репо есть только диагональное ядро `muon_alignment_optimal` и `spectral_norm_le_frobenius_norm`. Гладкость батча — `w1BatchCE_descent_lemma` (FirstLayerLipBatch.lean:113).

Квадратный слой, `smax G` = наибольшее сингулярное число, норма — операторная `l2`.

| теорема | формулировка | file:line |
|---|---|---|
| `fdot`, `r1`, `smax`, `Unit`, `smax_nonneg` | Frobenius-спаривание; rank-one `u ⊗ v`; наибольшее сингулярное число; `σ_max ≥ 0` (`fdot` из MuonSpectral.lean:46) | Hagi/Theory/MuonSpectral.lean:46, :49, :53, :58, :61 |
| `sum_sq_mulVec`, `ortho_preserves_sq`, `smax_svd` | `‖M v‖² = Σ_i v i·(Mᵀ(M v)) i`; ортогональная `M` сохраняет норму; явный SVD `G = U·Σ·Vᵀ` | Hagi/Theory/MuonSpectral.lean:69, :89, :95 |
| `rank_one_inner` | `⟨G, u ⊗ v⟩ = Σ_i u i·(G v) i` | Hagi/Theory/MuonSpectral.lean:81 |
| `rank_one_norm_bound` | `‖G v‖² ≤ σ_max(G)²·‖v‖²` | Hagi/Theory/MuonSpectral.lean:118 |
| `rank_one_inner_le` | единичные `u`, `v` ⇒ `⟨G, u ⊗ v⟩ ≤ σ_max(G)` | Hagi/Theory/MuonSpectral.lean:156 |
| `rank_one_spectral_norm` | единичные `u`, `v` ⇒ `‖u ⊗ v‖₂ = 1` | Hagi/Theory/MuonSpectral.lean:179 |
| `rank_one_attains` | топ-пара `(u₁, v₁)` единична и `⟨G, u₁ ⊗ v₁⟩ = σ_max(G)` | Hagi/Theory/MuonSpectral.lean:231 |
| `rank_one_spectral_step_optimal` | всякий rank-one шаг с единичными `u`, `v` имеет норму 1 и `⟨G, Δ⟩ ≤ σ_max(G)`; граница достигается | Hagi/Theory/MuonSpectral.lean:289 |
| `l2_opNorm_mul_orth`, `l2_opNorm_diagonal_abs`, `l2_opNorm_diagonal_nonneg` | `YᵀY = 1 ⇒ ‖Y X‖₂ = ‖X‖₂`; `‖diag σ‖₂ = max_i abs(σ i)` | Hagi/Theory/MuonSpectral.lean:297, :306, :327 |
| `smax_eq_opNorm` | `smax G = ‖G‖₂` | Hagi/Theory/MuonSpectral.lean:333 |
| `smax_le_frobenius` | `σ_max(G) ≤ ‖G‖_F` | Hagi/Theory/MuonSpectral.lean:354 |
| `opNorm_mulVec_le` | `‖G v‖₂ ≤ σ_max(G)·‖v‖₂` в EuclideanSpace | Hagi/Theory/MuonSpectral.lean:383 |

- Доказан rank-one срез спектрального оптимума. Полный шаг Muon (`max ⟨G, Δ⟩` по шару `‖Δ‖₂ ≤ 1` равен `σ_max`) требует дуальности спектральной/ядерной норм — в пине Mathlib её нет.

`Isometry Δ` = `ΔᵀΔ = 1`, `ssum G = Σ_i σ i` (ядерная норма). Идея: `⟨G, Δ⟩ = Σ_i σ i·(UᵀΔV) i i`, `Q = UᵀΔV` — изометрия, `Q i i ≤ 1`.

| теорема | формулировка | file:line |
|---|---|---|
| `Isometry`, `ssum`, `ssum_nonneg`, `ssum_eq` | носители | Hagi/Theory/MuonIsometry.lean:50, :53, :56, :59 |
| `isometry_diag_le_one` | `QᵀQ = 1 ⇒ Q i i ≤ 1` | Hagi/Theory/MuonIsometry.lean:65 |
| `fdot_eq_trace`, `inner_eq_sigma_weighted_diag` | `⟨G, Δ⟩ = tr(GᵀΔ) = Σ_i σ i·(UᵀΔV) i i` для `G = U·Σ·Vᵀ` | Hagi/Theory/MuonIsometry.lean:85, :93 |
| `isometry_conj` | `UᵀΔV` — изометрия | Hagi/Theory/MuonIsometry.lean:115 |
| `isometry_inner_le_ssum` | `ΔᵀΔ = 1 ⇒ ⟨G, Δ⟩ ≤ ssum G` | Hagi/Theory/MuonIsometry.lean:128 |
| `uv_transpose_isometry`, `uv_transpose_attains_ssum` | `U Vᵀ` — изометрия и `⟨G, U Vᵀ⟩ = ssum G` | Hagi/Theory/MuonIsometry.lean:146, :156 |
| `muon_step_optimal_in_isometry_group` | max по изометриям `⟨G, Δ⟩ = ssum G`, оптимум `U Vᵀ` | Hagi/Theory/MuonIsometry.lean:175 |

- Максимум доказан на группе изометрий (квадратный вещественный слой), не на всём шаре `‖Δ‖₂ ≤ 1`. Формула «идеальный Newton–Schulz = `U Vᵀ`» не формализована; связь с обновлением `W1` — см. MuonDescentW1Rect.

`Y = ns_step X = (1/2)·X(3I − XᵀX)`: `σ ← ns_p σ = σ(3 − σ²)/2`, дефект `d = 1 − σ` сжимается как `d ← d²(3 − d)/2`. Код: `X = 0.5 · (3.0 · I_m - X @ X.T) @ X` core.py:1363, нормировка Frobenius core.py:1353, `iters=3` core.py:1755.

| теорема | формулировка | file:line |
|---|---|---|
| `ns_p`, `ns_seq`, `ns_step` | шаг `t(3 − t²)/2`; k-я итерация; матричный шаг | Hagi/Theory/NewtonSchulzSigma.lean:42, :45, :148 |
| `ns_quadratic_invariant` | `0 ≤ t ≤ 1 ⇒ t ≤ ns_p t ≤ 1` | Hagi/Theory/NewtonSchulzSigma.lean:51 |
| `ns_seq_bounds` | `0 ≤ t ≤ 1 ⇒ t ≤ ns_seq k t ≤ 1` | Hagi/Theory/NewtonSchulzSigma.lean:62 |
| `ns_defect_contraction` | `t ≤ 1 ⇒ 1 − ns_p t ≤ (3/2)·(1 − t)²` | Hagi/Theory/NewtonSchulzSigma.lean:73 |
| `ns_defect_bound` | `0 ≤ d₀ ≤ 1/2 ⇒ 1 − ns_seq k (1 − d₀) ≤ (2/3)·(3/4)^(2^k)` | Hagi/Theory/NewtonSchulzSigma.lean:83 |
| `ns_p_mono`, `ns_seq_mono` | монотонность на `[0, 1]` | Hagi/Theory/NewtonSchulzSigma.lean:105, :115 |
| `ns_sigma_min_three` | `1/2 ≤ σ₀ ≤ 1 ⇒ 39/40 ≤ ns_seq 3 σ₀` | Hagi/Theory/NewtonSchulzSigma.lean:126 |
| `ns_shift_mulVec`, `ns_step_eigenvalue` | `XᵀX v = μ•v ⇒ (YᵀY) v = (μ·((3 − μ)/2)²)•v` | Hagi/Theory/NewtonSchulzSigma.lean:152, :163 |
| `ns_step_eigenvalue_sigma` | `XᵀX v = σ²•v ⇒ (YᵀY) v = (ns_p σ)²•v` | Hagi/Theory/NewtonSchulzSigma.lean:200 |

- `σ₀ ≥ 1/2` — гипотеза (после Frobenius-нормировки доказано лишь `σ₀ ≤ 1`); при `σ₀ < 1/2` три итерации сингулярные числа не поднимают. Мост к `⟨G, Δ_k⟩` — через MuonAlignment, не через `σ_min`.

Шаг кода — правое умножение на симметричный множитель, поэтому `X_k = U·diag(ns_seq k ∘ σ)·Vᵀ` и `⟨G, X_k⟩ = Σ_i σ i·ns_seq k (σ i)`. Заменяет ложный в общем виде мост «`σ_min(Δ) ≥ 1 − ε ⇒ ⟨G, Δ⟩ ≥ (1 − ε)·ssum G`» (поворот на 90° даёт `⟨G, Δ⟩ = 0`).

| теорема | формулировка | file:line |
|---|---|---|
| `ns_step_svd` | `X = U·diag τ·Vᵀ, UᵀU = VᵀV = 1 ⇒ ns_step X = U·diag (ns_p∘τ)·Vᵀ` | Hagi/Theory/MuonAlignment.lean:45 |
| `ns_iter` | k итераций шага кода `ns_step^[k] X` | Hagi/Theory/MuonAlignment.lean:86 |
| `ns_iter_svd` | `G = U·diag σ·Vᵀ ⇒ ns_iter k G = U·diag (ns_seq k∘σ)·Vᵀ` | Hagi/Theory/MuonAlignment.lean:91 |
| `muon_alignment_exact` | `⟨G, ns_iter k G⟩ = Σ_i σ i·ns_seq k (σ i)` | Hagi/Theory/MuonAlignment.lean:104 |
| `kept` | носитель `{i \| 1/2 ≤ σ i ≤ 1}` | Hagi/Theory/MuonAlignment.lean:125 |
| `muon_near_optimal` | `∀ i, σ i ≤ 1 ⇒ (39/40)·Σ_{i∈kept} σ i ≤ ⟨G, ns_iter 3 G⟩` | Hagi/Theory/MuonAlignment.lean:131 |
| `muon_alignment_ge_gradient` | `∀ i, σ i ≤ 1 ⇒ ⟨G, G⟩ ≤ ⟨G, ns_iter k G⟩` | Hagi/Theory/MuonAlignment.lean:162 |

- Для нормированного градиента гипотеза `σ i ≤ 1` снята (`normed_sigma_le_one` в MuonDescent). Учтена только масса `σ ≥ 1/2`; её доля — величина данных. Носитель — квадратный вещественный `G`; прямоугольный — MuonWide.

`Ĝ = G/‖G‖_F`. Код: `G / (G.norm + eps)` core.py:1353, итерация core.py:1363, обновление core.py:1755.

| теорема | формулировка | file:line |
|---|---|---|
| `smax_smul` | `smax (c • G) = \|c\|·smax G` | Hagi/Theory/MuonDescent.lean:105 |
| `sigma_le_smax` | `σ i ≤ smax G` | Hagi/Theory/MuonDescent.lean:115 |
| `normed_sigma_le_one` | `G ≠ 0 ⇒ ∀ i, σ i (G/‖G‖_F) ≤ 1` | Hagi/Theory/MuonDescent.lean:122 |
| `muon_step_inner_ge_frob` | `G ≠ 0 ⇒ 1 ≤ ⟨Ĝ, ns_iter k Ĝ⟩ ∧ ‖G‖_F ≤ ⟨G, ns_iter k Ĝ⟩` | Hagi/Theory/MuonDescent.lean:136 |
| `normed_near_optimal` | `G ≠ 0 ⇒ (39/40)·Σ_{kept(Ĝ)} σ ≤ ⟨Ĝ, ns_iter 3 Ĝ⟩` | Hagi/Theory/MuonDescent.lean:156 |
| `useful_of_neg_fderiv` | `HasFDerivAt f φ x`, `φ d < 0 ⇒ ∃ η > 0, f (x + η•d) < f x` | Hagi/Theory/MuonDescent.lean:164 |
| `muon_step_useful` | `HasFDerivAt f φ W`, `∀ Δ, φ Δ = ⟨g, Δ⟩`, `g ≠ 0 ⇒ ∃ η > 0, f (W − η•ns_iter k Ĝ) < f W` | Hagi/Theory/MuonDescent.lean:176 |
| `muon_vs_sign_first_order` | `G ≠ 0 ⇒ ‖G‖_F ≤ ⟨G, ns_iter k Ĝ⟩ ∧ ‖G‖_F ≤ ⟨G, sign G⟩` | Hagi/Theory/MuonDescent.lean:196 |

- `spectral_norm_eq_max_singularValue` (Hagi/External/Flywheel/MatrixNormRelations.lean:328, комплексный случай). Существование `η` локальное (без величины шага); `η = cos_lr·0.7`, momentum-буфер `m1`, липшицева оценка и сходимость — вне теории. Сравнение «на единицу нормы шага» Muon vs sign не доказано. Связь `φ Δ = ⟨g, Δ⟩` для слоя `W1` — MuonDescentW1.

Носитель — функциональный `n → n → ℝ`, `f = CE_t ∘ w1L`.

| теорема | формулировка | file:line |
|---|---|---|
| `fdot_neg_of` | `⟨−A, Δ⟩ = −Σ A i j·Δ i j` | Hagi/Theory/MuonDescentW1.lean:56 |
| `w1_fderiv_apply` | вне kink: `f'(W1)[Δ] = ⟨G, Δ⟩`, `G = −(g ⊗ x)` | Hagi/Theory/MuonDescentW1.lean:65 |
| `w1Grad_ne` | `g ≠ 0`, `x ≠ 0 ⇒ G ≠ 0` | Hagi/Theory/MuonDescentW1.lean:79 |
| `muon_step_useful_w1` | вне kink, `g ≠ 0`, `x ≠ 0 ⇒ ∃ η > 0`, `CE_t (w1L (W1 − η·ns_iter k Ĝ)) < CE_t (w1L W1)` | Hagi/Theory/MuonDescentW1.lean:104 |
| `w1Batch_fderiv_apply` | по батчу: `f'(W1)[Δ] = ⟨G, Δ⟩`, `G = −Σ_t g_t ⊗ x_t` | Hagi/Theory/MuonDescentW1.lean:156 |
| `muon_step_useful_w1_batch` | вне kink, `G ≠ 0 ⇒ ∃ η > 0`, сумма CE по батчу строго убывает вдоль `W1 − η·ns_iter k Ĝ` | Hagi/Theory/MuonDescentW1.lean:193 |

- Ни в одной теореме файла нет посылки «дифференциал равен спариванию». В батче `G ≠ 0` — посылка; доказано для суммы CE (mean отличается положительным множителем). Прямоугольный слой — MuonDescentW1Rect.

Итог: для слоя `W1 : ι → δ → ℝ` любой формы, вне kink, `G ≠ 0`, любого `k` шаг кода `W1 − η·wide_iter k Ĝ` строго спускает CE (один вход и сумма по батчу) — `muon_step_useful_w1_rect'`, `muon_step_useful_w1_rect_batch'`. Шаг — `wide_iter k Ĝ` (MuonWide) на `Matrix ι δ ℝ`.

| теорема | формулировка | file:line |
|---|---|---|
| `w1GradR` | `G = −(g ⊗ x)` на `Matrix ι δ ℝ` | Hagi/Theory/MuonDescentW1Rect.lean:47 |
| `fdot_wide_neg_of` | `⟨−A, Δ⟩ = −Σ A i j·Δ i j` | Hagi/Theory/MuonDescentW1Rect.lean:55 |
| `w1_fderiv_apply_R` | вне kink: `f'(W1)[Δ] = ⟨G, Δ⟩`, `G = −(g ⊗ x)`, `f = CE_t ∘ w1L` | Hagi/Theory/MuonDescentW1Rect.lean:63 |
| `w1GradR_ne` | `g ≠ 0`, `x ≠ 0 ⇒ G ≠ 0` | Hagi/Theory/MuonDescentW1Rect.lean:77 |
| `w1StepR` | `d = wide_iter k Ĝ` как элемент носителя `ι → δ → ℝ` | Hagi/Theory/MuonDescentW1Rect.lean:100 |
| `fdot_wide_w1StepR_pos` | `G ≠ 0`, `card ι ≤ card δ ⇒ 0 < ⟨G, wide_iter k Ĝ⟩` | Hagi/Theory/MuonDescentW1Rect.lean:105 |
| `muon_step_rect_of_fderiv` | ядро: `f'(W1)[Δ] = ⟨G, Δ⟩`, `G ≠ 0`, `card ι ≤ card δ ⇒ ∃ η > 0`, `f (W1 − η·d) < f W1` | Hagi/Theory/MuonDescentW1Rect.lean:113 |
| `muon_step_useful_w1_rect` | вне kink, `g ≠ 0`, `x ≠ 0`, `card ι ≤ card δ ⇒ ∃ η > 0`, `CE_t (w1L (W1 − η·wide_iter k Ĝ)) < CE_t (w1L W1)` | Hagi/Theory/MuonDescentW1Rect.lean:134 |
| `w1BatchObjR`, `w1BatchGradR` | батч-лосс и `G = −Σ_t g_t ⊗ x_t` на `Matrix ι δ ℝ` | Hagi/Theory/MuonDescentW1Rect.lean:154/:158 |
| `w1Batch_fderiv_apply_R` | по батчу: `f'(W1)[Δ] = ⟨G, Δ⟩`, `G = −Σ_t g_t ⊗ x_t` | Hagi/Theory/MuonDescentW1Rect.lean:166 |
| `muon_step_useful_w1_rect_batch` | вне kink, `G ≠ 0`, `card ι ≤ card δ ⇒ ∃ η > 0`, сумма CE по батчу строго убывает вдоль `W1 − η·wide_iter k Ĝ` | Hagi/Theory/MuonDescentW1Rect.lean:203 |
| `fdot_transpose` | `⟨Gᵀ, Hᵀ⟩ = ⟨G, H⟩` | Hagi/Theory/MuonDescentW1Rect.lean:248 |
| `wfrobSq_transpose`, `wnormed_transpose` | `‖Gᵀ‖_F = ‖G‖_F`; `wnormed Gᵀ = (wnormed G)ᵀ` | Hagi/Theory/MuonDescentW1Rect.lean:256/:264 |
| `tall_alignment_ge_gradient` | высокий `G` (`card n ≤ card m`), `G ≠ 0 ⇒ ‖G‖_F ≤ ⟨G, wide_iter k Ĝ⟩` | Hagi/Theory/MuonDescentW1Rect.lean:276 |
| `alignment_ge_gradient_any` | `G` любой формы, `G ≠ 0 ⇒ ‖G‖_F ≤ ⟨G, wide_iter k Ĝ⟩` | Hagi/Theory/MuonDescentW1Rect.lean:300 |
| `fdot_wide_w1StepR_pos'` | `G ≠ 0 ⇒ 0 < ⟨G, wide_iter k Ĝ⟩` (без посылки размерности) | Hagi/Theory/MuonDescentW1Rect.lean:314 |
| `w1StepR_eq_code_ns` | шаг теоремы = вывод кода `code_ns` (core.py:1358–1361 транспонирует) | Hagi/Theory/MuonDescentW1Rect.lean:321 |
| `muon_step_rect_of_fderiv'` | ядро без посылки размерности: `f'(W1)[Δ] = ⟨G, Δ⟩`, `G ≠ 0 ⇒ ∃ η > 0`, `f (W1 − η·d) < f W1` | Hagi/Theory/MuonDescentW1Rect.lean:328 |
| `muon_step_useful_w1_rect'` | вне kink, `g ≠ 0`, `x ≠ 0`, слой любой формы ⇒ `∃ η > 0`, CE_t строго убывает вдоль `W1 − η·wide_iter k Ĝ` | Hagi/Theory/MuonDescentW1Rect.lean:348 |
| `muon_step_useful_w1_rect_batch'` | вне kink, `G ≠ 0`, слой любой формы ⇒ `∃ η > 0`, сумма CE по батчу строго убывает | Hagi/Theory/MuonDescentW1Rect.lean:369 |

- Версии без штриха сохраняют посылку `card ι ≤ card δ`; высокий слой сведён к широкой через `fdot_transpose`, `wnormed_transpose`, `wide_iter_transpose`.
- В батче `G ≠ 0` — посылка; для Muon-шага доказана сумма CE (mean-версия есть только для plain batch-gradient шага: `w1MeanCE_optimal_step_drop`, `w1BatchCE_descent_lemma`, `w1BatchCE_dir_optimal_step_drop`, MomentumAlign.lean:261). Момент `m1` — граница через невязку `G − m1` (`muon_momentum_bound`, MomentumAlign.lean:419). `η` только существует; momentum `m1`, `iters = 3` — вне теории. Оптимум доказан на строчных изометриях, не на шаре.

| теорема | формулировка | file:line |
|---|---|---|
| `trit5_unshift`, `trit5_roundtrip`, `trit5Pack_lt_243`, `int4_roundtrip`, `exists_best_mse_scale` | BitAlloc: `unpack ∘ pack = id` (5 тритов < 243; int4-пара < 256); ∃ минимизатор MSE на конечном списке. Родитель pack — `trit_roundtrip`, `tritPack_injective` (TritCodec.lean:117, :132) | Hagi/Theory/NadyaOptimal.lean:72, :79, :87, :98, :126 |
| `cosine_sched_bounds`, `cosine_sched_start`, `cosine_sched_end`, `cosine_sched_mono`, `muon_step_norm_bound` | HybridMuon: `3/20 ≤ sched ≤ 1`, `sched 0 = 1`, `sched T = 3/20`, монотонно; `‖шаг Muon‖ ≤ a·c` при `‖orth‖ ≤ c` | Hagi/Theory/NadyaOptimal.lean:143, :151, :157, :166, :201 |
| `paired_mean_dev_bound`, `paired_lcb_false_grow_bound` | LCB-гейт: paired Hoeffding (`holdout_concentration` Statistics.lean:177); `P[ложный GROW] ≤ 2·e^(−2k(r/2B)²)` при `popMean d ≤ 0` | Hagi/Theory/NadyaOptimal.lean:221, :270 |
| `idealLen_eq_zero_of_prob_one`, `bypass_reaches_compression_limit` | EXACT_BYPASS: `q = 1` на носителе `p` ⇒ `ceBits = expLen = entBits = 0` (`ce_covered_zero` ExactBypass.lean:70 ↔ `idealLen_self_bounds` ArchiverCodeLength.lean:208) | Hagi/Theory/NadyaOptimal.lean:294, :304 |

- Уже есть, не дублировано: auto_transfer_gate = `warm_better_char` (NegativeTransfer.lean:127) + `auto_transfer_gate_sound` (AutoTransferGate.lean:139); best-snapshot peeking = `holdout_gate_two_way_delta`.
- Не формализовано: радиус LCB `z·σ̂/√n` случаен (в теореме детерминированный r); iid-holdout; list-level `_pack_int4`; список кандидатов `_best_mse_ternary`; полярная норма c — гипотеза; momentum/weight decay Muon; float32 ≠ ℝ.

| теорема | формулировка | file:line |
|---|---|---|
| `rmsOut`, `rmsMs_pad`, `rmsnorm_scale_inv`, `padTo`, `sum_pad`, `sum_pad_scale`, `eq_padTo`, `mulvec_rowPad`, `matPadS`, `mulvec_matPadS`, `padTo_castLE` | padding-леммы; rmsnorm gain ×√(d0/d1), eps ×(d0/d1) ⇒ первые d0 координат равны старым точно | Hagi/Theory/WidthGrowth.lean:42, :46, :96, :125, :129, :164, :171, :190, :206, :210, :233 |
| `rotIdx`, `rotMate`, `rotV`, `rotV_smul`, `rotary_old_pairs_unchanged` | rotary: padTo-вектор × padTo-таблицы cos/sin ⇒ старые пары `(2i, 2i+1)` без изменения, новые — 0 | Hagi/Theory/WidthGrowth.lean:240, :244, :250, :256, :266 |
| `attn_score_scale_preserved`, `attn_out_pad`, `h1_pad`, `wlogits_width_preserved` | `(K·Q)/√hd1` = старому при `W_q × qScale`; композиция: `logits_new(padTo v, padTo c) = logits_old(v, c)` — width-рост function-preserving (`nh = 1`) | Hagi/Theory/WidthGrowth.lean:329, :359, :375, :597 |
| `WParams`, `qScale`, `WGrowth`, `wX0`, `wN1`, `wQ`, `wK`, `wV`, `wKr`, `wQr`, `wScore`, `wW`, `wAttn`, `wH1`, `wN2`, `wG`, `wU`, `wSw` (`swish` NormAct.lean:166), `wH2`, `wLogits` | носитель: параметры, правило роста (нулевые `matPadS`-блоки, компенсация нормировок, gain ×√(d0/d1)), одноголовый forward | Hagi/Theory/WidthGrowth.lean:412, :452, :458–:541, :548 |

- Гипотезы `WGrowth`: `nh > 1`, нечётная ширина, клип сигмоиды `[−20, 20]`, пулинг/emb/alibi; float32 ≠ ℝ; с depth-ростом носители разные.

Код: hagi/lm.py:1286-1324 (`R`, `C = kappa(R)*Var`).

| теорема | формулировка | file:line | код |
|---|---|---|---|
| `ceDispRange`, `ceDispRange_nonneg`, `ce_direction_range` | точный диапазон направленного логит-смещения (sup' − inf') | Hagi/Theory/AdaptiveMajorizer.lean:1156, :1165, :1178 | lm.py:1286, :1293 |
| `ceAdaptiveCurvRange`, `ceOneHot_next_le_adaptive_range` | `ceOneHot_next_le_adaptive_tight` (:764) на точном диапазоне | Hagi/Theory/AdaptiveMajorizer.lean:1202, :1214 | lm.py:1287-1300 |
| `kappaClamp`, `kappaClamp_eq_kappa`, `ceAdaptiveCurvCode` | множитель кода (1/2 ниже 1e-5, иначе `kappa(min R 50)`); на окне `(1e-5, 50]` равен точному | Hagi/Theory/AdaptiveMajorizer.lean:1395, :1413, :1400 | lm.py:1298-1300 |
| `ce_adaptive_code_drop` | CE после шага ≤ текущего − `(eta·A − eta²·C)`, `eta ∈ [0,1]`, `C` кода, диапазон в окне (без привязки eta к `A/2C`) | Hagi/Theory/AdaptiveMajorizer.lean:1429 | lm.py:1313-1324 |
| `ce_range_code_drop` | `eta ≥ 0`: `eta·A − eta²·R²/8` ветки range без unit-cap (`ceOneHot_next_le` CEDescent.lean:282) | Hagi/Theory/AdaptiveMajorizer.lean:1453 | lm.py:1314, :1323-1324 |
| `adaptive_claim_scaled`, `adaptive_claim_scaled_bounds` | claim в точке `s·A/2C = (2s − s²)·A²/4C ∈ [s², 1]·A²/4C`; `s = 0.05 → 39/400` | Hagi/Theory/AdaptiveMajorizer.lean:1469, :1481 | — |

- Сертификат реального кода — `ce_range_code_drop` (adaptive-ветка может не браться). Вне окна `(1e-5, 50]` `C` кода занижен, claim не сертифицирован (код полагается на post-step rollback lm.py:1337-1344); теорема — о точном смещении, код строит majorizer на JVP.

Код: unified.py:408-455 (rollback `q.copy_(s0)` :450, бюджет 6).

| теорема | формулировка | file:line |
|---|---|---|
| `stepValue`, `stepValue_retrain`, `stepValue_rollback` | раунд: принятый шаг = кандидат, откаченный = прежнее значение точно | Hagi/Theory/RepairForgetting.lean:42, :46, :52 |
| `RepairRun`, `acceptedCount`, `accepted_le_budget` | отношение «старт → финал»; #принятых ≤ r | Hagi/Theory/RepairForgetting.lean:61, :69, :93 |
| `repair_drop_bound`, `repair_sound` | `z ≤ v − tol·(#принятых)`; gate не растёт, линейная граница, бюджет | Hagi/Theory/RepairForgetting.lean:78, :105 |

- Точный мост потока управления. Нет геометрической границы (принимается любое улучшение > 1e-4); gate — выборочная CE, не популяционное забывание; Repair пишет в общий trunk ⇒ клоз (2) `master_theorem_v3` не инстанцируется (`adapter_per_task_sound` AdapterGrowth.lean:579, `gpm_multi_zero_forgetting` Continual.lean:145).

| теорема | формулировка | file:line |
|---|---|---|
| `expLen`, `entBits`, `ceBits` | `E_p[len]`, `H(p)` и CE в битах | Hagi/Theory/ArchiverCodeLength.lean:35, :38, :41 |
| `codelength_ge_entropy_of_kraft`, `codelength_ge_entropy_of_uniquelyDecodable` | Kraft ⇒ `H(p) ≤ E[len]`; Kraft из uniquely decodable (`ceDef_self_le_of_support` FiniteLogScore.lean:168) | Hagi/Theory/ArchiverCodeLength.lean:55, :106 |
| `idealLen`, `idealLen_kraft`, `idealLen_ge_entropy`, `idealLen_le_ce_add_one` | `len = ⌈−log₂ p̂⌉₊`: Kraft, `H(p) ≤ E[len] ≤ ceBits + 1` | Hagi/Theory/ArchiverCodeLength.lean:129, :150, :157, :164 |
| `ceBits_eq_entBits_add_kl`, `idealLen_self_bounds` | `CE = H + KL/log 2` (`klDef_eq_ceDef_sub_of_support` FiniteLogScore.lean:97); при `p̂ = p`: `H ≤ E[len] ≤ H + 1` | Hagi/Theory/ArchiverCodeLength.lean:194, :208 |

- Сэндвич: `H(p) ≤ E_p[len] ≤ H(p) + KL(p‖p̂)/log 2 + 1` — для идеального кодера. Не доказано: lossless round-trip range coder (только тесты); `o(1)` на поток у range coder; stored-mode и заголовок.

Код: unified.py:536-543 (первые ≤ 512 окон последних 10% домена), peeking :563-567, гейт :577.

| теорема | формулировка | file:line |
|---|---|---|
| `holdout_gate_two_way`, `two_sided_union_budget`, `holdout_gate_two_way_delta` | потери ∈ `[0,B]`, k iid: `1 − \|Θ\|·2·e^(−2k(ε/B)²) ≤ P[гейт принял ⇒ pop_new ≤ pop_old + 2ε − margin]`; `\|Θ\| ≤ N ⇒ P ≥ 1 − δ`; union bound покрывает peeking | Hagi/Theory/HoldoutGateTwoWay.lean:52, :89, :109 |

- Опора: `holdout_uniform_codebook` (Statistics.lean:292), `prodPq_compl`, `prodPq_mono` (CertifiedEstimator.lean:103, :119). `block_admission_sound` (BlockAdmission.lean:315, `RiskChannel` CertCEHoldout.lean:58) популяции не даёт. `anytime_catoni` (Statistics.lean:394) и `gibbs_variational` (PACBayes.lean:99) не подходят (peeking по гипотезам, не по размеру выборки).
- iid holdout — модель (код — связный срез); нормировка CE на `ceBound` (CEHeldout.lean:200) не формализована; при k = 512 `ε ≈ 0.12·B ≫ margin 1e-4`.

Код: selfmodel.py:78-180 guarded_optimizer_step.

| теорема | формулировка | file:line |
|---|---|---|
| `btScale`, `backtrack_scale_halves`, `backtrack_trials_bounded` | масштаб bt-й пробы `(1/2)^bt`; `btScale 8 = 1/256`; ровно 9 проб | Hagi/Theory/RollbackGate.lean:244, :270, :282 |
| `backtrackAccept`, `backtrack_accept_drop` | приём: `worst ≤ max_task_regression ∧ wb − wa > total_bound` (НЕ Armijo) ⇒ `drop = wb − wa − errBound ≥ 0` | Hagi/Theory/RollbackGate.lean:252, :261 |

- Также: `rollback_state_params` (:105), `rollback_gate_sound` (:100). h1 для warm-up не закрыт (warm-up — голый Adam); obj в предикате — holdout-лосс; связь с `GateCert` (Unified/CommitGate.lean:37) не формализована.

| теорема | формулировка | file:line |
|---|---|---|
| `benchResidualBlock`, `benchResidual_zero` | `γ = 0` маскирует любую внутреннюю h (сильнее кода: нулевой гейт vs `Wo = 0`) | Hagi/Theory/GrowTrunkBlock.lean:85, :94 |
| `grow_block_bench_sound`, `grow_block_obj_invariant`, `grow_blocks_repeat_sound` | глубина 2 → 3 сохраняет функцию и любой функционал точно; повтор ≤ `MAX_BLOCKS = 2` | Hagi/Theory/GrowTrunkBlock.lean:123, :134, :148 |

- Код: lm.py:589-601, unified.py:381 (`CertifiedBlock`/`lmTrunk` LMCompose.lean:113, :135). Гейт `_maybe_grow` (`growthGate` NegativeTransfer.lean:570, `growth_gate_sound` :673) сертифицирует только ветку stay; c_add в коде — эвристика. `nl_obj_le_start` (NegativeTransfer.lean:322) — GD-носитель, Adam в него не вписан.

`parNorm W1 = √(Σᵢⱼ W1 i j²)`, `w1CE t b wo x W1 = ceOneHot t (w1L W1 b wo x)`. Гессиан lse: `lse_descent` (CEGlobalConvergence.lean:406).

| теорема | формулировка | file:line |
|---|---|---|
| `parNorm`, `w1CE`, `parDiff`, `parNorm_sq_parDiff`, `parNorm_sq` | носители: `parDiff W1 V1 = V1 − W1`; `parNorm f ^ 2 = Σ f i j²` | Hagi/Theory/FirstLayerLip.lean:52, :56, :61, :65, :71 |
| `row_sq_le`, `sum_mul_sq_le` | Коши–Шварц: `Σᵢ (Δᵢ·x)² ≤ ‖Δ‖_F²‖x‖²` | Hagi/Theory/FirstLayerLip.lean:76, :91 |
| `w1Logits_sq_le` | глобально: `Σ_v (w1L W1 − w1L V1) v² ≤ ‖wo‖_F²·‖W1 − V1‖_F²·‖x‖₂²` | Hagi/Theory/FirstLayerLip.lean:111 |
| `w1CE_lipschitz_param` | `\|w1CE W1 − w1CE V1\| ≤ 2·‖wo‖_F·‖W1 − V1‖_F·‖x‖₂` глобально; спуск из неё не следует | Hagi/Theory/FirstLayerLip.lean:182 |
| `w1L_eq_add_jac_of_mask_eq` | внутри области активации логиты линейны по `Δ`: `w1L V1 v = w1L W1 v + w1Jac Δ v` | Hagi/Theory/FirstLayerLip.lean:218 |
| `w1CE_descent_lemma` | гладкость внутри области активации, `S = ‖wo‖_F²·‖x‖₂²`: `CE V1 ≤ CE W1 − Σᵢⱼ (gᵢxⱼ)Δᵢⱼ + S/2·‖Δ‖_F²` | Hagi/Theory/FirstLayerLip.lean:258 |
| `w1DescentDir` | направление спуска `D (i,j) = gᵢ·xⱼ` | Hagi/Theory/FirstLayerLip.lean:329 |
| `w1CE_drop_of_step` | шаг `W1 + γ•D` внутри области: `CE' ≤ CE − nlDrop γ S ‖D‖_F` | Hagi/Theory/FirstLayerLip.lean:339 |
| `w1CE_optimal_step_drop` | `S > 0`: `γ* = 1/S`, certified drop `‖D‖²/(2S)` | Hagi/Theory/FirstLayerLip.lean:392 |

- Глобальной гладкости по `W1` нет (relu kink); один вход (батч — FirstLayerLipBatch); теорема — про `γ·∇`, Adam-шаг нормирован; L_dir certified-шага (denom) — диапазонная кривизна (`ce_range_code_drop`, AdaptiveMajorizer.lean:1453); код не логирует `‖wo‖_F`, `‖x‖₂`.

`X : Matrix m n ℝ`, `G = U·diag σ·Vᵀ`, `U : m×m`, `V : n×m`, `UᵀU = VᵀV = 1`. Ключевая алгебра: `(3I − XXᵀ)X = X(3I − XᵀX)`. Код: core.py:1349 (транспонирование core.py:1358), итерация core.py:1363, `iters=3` core.py:1755.

| теорема | формулировка | file:line |
|---|---|---|
| `code_step` | строка кода core.py:1363: `(1/2)•((3•1 − XXᵀ)X)` | Hagi/Theory/MuonWide.lean:47 |
| `code_step_eq_ns_step` | `code_step X = NewtonSchulzSigma.ns_step X` | Hagi/Theory/MuonWide.lean:52 |
| `ns_step_wide_svd` | `X = U·diag τ·Vᵀ, UᵀU = VᵀV = 1 ⇒ ns_step X = U·diag (ns_p∘τ)·Vᵀ` | Hagi/Theory/MuonWide.lean:61 |
| `wide_iter` | k итераций кодового шага `ns_step^[k] X` | Hagi/Theory/MuonWide.lean:112 |
| `ns_iter_wide_svd` | `G = U·diag σ·Vᵀ ⇒ wide_iter k G = U·diag (ns_seq k∘σ)·Vᵀ` | Hagi/Theory/MuonWide.lean:116 |
| `fdot_wide` | `⟨G, Y⟩ = Σ_i Σ_j G i j·Y i j` на `m×n` | Hagi/Theory/MuonWide.lean:131 |
| `wide_alignment_exact` | `⟨G, wide_iter k G⟩ = Σ_i σ i·ns_seq k (σ i)` | Hagi/Theory/MuonWide.lean:163 |
| `wide_alignment_ge_gradient` | `0 ≤ σ i ≤ 1 ⇒ ⟨G, G⟩ ≤ ⟨G, wide_iter k G⟩` | Hagi/Theory/MuonWide.lean:178 |
| `wide_row_isometry` | `UUᵀ = VᵀV = 1 ⇒ (UVᵀ)(UVᵀ)ᵀ = 1` | Hagi/Theory/MuonWide.lean:193 |
| `wide_inner_le_sigma_sum` | `ΔΔᵀ = 1, σ ≥ 0 ⇒ ⟨G, Δ⟩ ≤ Σ σ i` | Hagi/Theory/MuonWide.lean:210 |
| `wide_step_optimal` | граница + достижимость на `Δ = U Vᵀ` | Hagi/Theory/MuonWide.lean:245 |
| `ns_step_transpose` | `ns_step Xᵀ = (ns_step X)ᵀ` для любых форм | Hagi/Theory/MuonWide.lean:261 |
| `wide_iter_transpose` | `wide_iter k Xᵀ = (wide_iter k X)ᵀ` | Hagi/Theory/MuonWide.lean:268 |
| `code_ns_eq_wide_iter` | `code_ns k G = wide_iter k G` для любой формы `G : m×n` | Hagi/Theory/MuonWide.lean:286 |

- Носители: `fdot_wide_eq_trace`, `wide_inner_eq_sigma_weighted_diag`, `col_sq_eq_one`. Гипотеза разложения `G = U·diag σ·Vᵀ` снята в WideSVD (`wide_iter_svd'`, `wide_alignment_exact'`, `wide_step_optimal'`).
- Оптимум доказан на строчных изометриях `ΔΔᵀ = 1`, не на всём шаре. Проверка `norm < 1e-12` (core.py:1355) не формализована.

Вывод (pad-to-square): `Ĝ = [G; 0] : n×n`, квадратный SVD, `zeros_outside_leading`, `G = K·V₀ᵀ`, квадратный SVD `K` ⇒ `G = U·diag σ·(V₀W)ᵀ`.

| теорема | формулировка | file:line |
|---|---|---|
| `padSquare` | `Ĝ = [G; 0] : n×n` | Hagi/Theory/WideSVD.lean:53 |
| `padSquare_transpose_mul_self` | `ĜᵀĜ = GᵀG` | Hagi/Theory/WideSVD.lean:66 |
| `enum`, `eigenvalues_enum` | нумерация `n ≃ Fin (card n)`, согласованная с `IsHermitian.eigenvalues` | Hagi/Theory/WideSVD.lean:83/:87 |
| `leadingEmbedding` | первые `card m` индексов типа `n` | Hagi/Theory/WideSVD.lean:92 |
| `zeros_outside_leading` | антонатонный `σ`, #ненулевых ≤ card m ⇒ `σ = 0` вне первых `card m` | Hagi/Theory/WideSVD.lean:119 |
| `sum_leading` | `f = 0` вне `range e ⇒ Σ_j f (e j) = Σ_c f c` | Hagi/Theory/WideSVD.lean:135 |
| `exists_wide_svd` | `card m ≤ card n ⇒ ∃ U σ V, UᵀU = VᵀV = 1 ∧ σ ≥ 0 ∧ G = U·diag σ·Vᵀ` | Hagi/Theory/WideSVD.lean:155 |
| `wide_iter_svd'` | `∃ U σ V, … ∧ wide_iter k G = U·diag (ns_seq k∘σ)·Vᵀ` | Hagi/Theory/WideSVD.lean:306 |
| `wide_alignment_exact'` | `∃ σ ≥ 0, ⟨G, wide_iter k G⟩ = Σ σ i·ns_seq k (σ i)` | Hagi/Theory/WideSVD.lean:306 |
| `wide_step_optimal'` | `∃ σ ≥ 0, P, PPᵀ = 1, ⟨G, P⟩ = Σ σ i ∧ ∀ ΔΔᵀ = 1, ⟨G, Δ⟩ ≤ Σ σ i` | Hagi/Theory/WideSVD.lean:317 |
| `wfrobSq`, `wnormed` | `‖G‖_F²` и `Ĝ = G/‖G‖_F` для `m×n` | Hagi/Theory/WideSVD.lean:332/:335 |
| `wfrobSq_eq_sum_sigma_sq` | `G = U·diag σ·Vᵀ, изометрии ⇒ ‖G‖_F² = Σ σ i²` | Hagi/Theory/WideSVD.lean:372 |
| `wnormed_sigma_le_one` | `G ≠ 0, Ĝ = U·diag σ·Vᵀ ⇒ 0 ≤ σ i² ≤ 1` | Hagi/Theory/WideSVD.lean:391 |
| `wnormed_inner_eq_one` | `⟨Ĝ, Ĝ⟩ = 1` | Hagi/Theory/WideSVD.lean:405 |
| `wide_alignment_ge_gradient'` | `⟨Ĝ, Ĝ⟩ ≤ ⟨Ĝ, wide_iter k Ĝ⟩ ∧ ‖G‖_F ≤ ⟨G, wide_iter k Ĝ⟩` без гипотез | Hagi/Theory/WideSVD.lean:418 |
| `muon_step_useful_wide` | `f'(W) = ⟨G, ·⟩`, `G ≠ 0 ⇒ ∃ η > 0, f (W − η·wide_iter k Ĝ) < f W` | Hagi/Theory/WideSVD.lean:446 |

- Порядок `σ` не утверждается. S1/S3 — только широкая форма; высокая сводится транспонированием (`code_ns_eq_wide_iter`). Сертификат `muon_step_useful_wide` — на координатном носителе; мост к слою `W1` — MuonDescentW1Rect. Пустой `m` разобран (`IsEmpty m`).

Сумма CE по входам `x : τ → δ → ℝ`, направление — батч-градиент, норма — `parNorm`. Код: lm.py:586; лосс `ce(reduction="mean")` lm.py:299.

| теорема | формулировка | file:line |
|---|---|---|
| `w1BatchCE`, `xMaxSq`, `S_batch`, `w1BatchDescentDir` | `w1BatchCE = Σ_t w1CE (y t) b wo (x t) W1`; `xMaxSq x = max_t ‖x t‖₂²`; `S_batch wo x = ‖wo‖_F²·Σ_t ‖x t‖₂²`; `D_batch i j = Σ_t gₜ i·x t j` | Hagi/Theory/FirstLayerLipBatch.lean:44, :50, :56, :61 |
| `w1BatchDescentDir_eq` | `w1BatchDescentDir = −w1BatchGradR` — мост к Muon-батчу | Hagi/Theory/FirstLayerLipBatch.lean:70 |
| `sum_xMaxSq_le`, `S_batch_le_max` | `S_batch ≤ B·‖wo‖_F²·max_t ‖x t‖₂²` | Hagi/Theory/FirstLayerLipBatch.lean:77, :86 |
| `w1BatchCE_eq` | `w1BatchCE = w1BatchObjR` | Hagi/Theory/FirstLayerLipBatch.lean:95 |
| `sum_sq_smul`, `parNorm_sq_smul` | `parNorm (c • D)² = c²·parNorm D²` | Hagi/Theory/FirstLayerLipBatch.lean:101, :236 |
| `w1BatchCE_descent_lemma` | гладкость суммы CE по батчу внутри области активации каждого входа: `CE_batch V1 ≤ CE_batch W1 − Σᵢⱼ D_batch i j·Δ i j + S_batch/2·‖Δ‖_F²` | Hagi/Theory/FirstLayerLipBatch.lean:113 |
| `w1BatchCE_drop_of_step` | шаг `W1 + γ•D_batch`: `CE_batch' ≤ CE_batch − nlDrop γ S_batch ‖D_batch‖_F` | Hagi/Theory/FirstLayerLipBatch.lean:186 |
| `w1BatchCE_optimal_step_drop` | `S_batch > 0`: `γ*_batch = 1/S_batch`, drop `‖D_batch‖²/(2S_batch)` | Hagi/Theory/FirstLayerLipBatch.lean:218 |
| `w1MeanCE_optimal_step_drop` | mean CE: `B > 0`, шаг `W1 + (B/S_batch)•(D_batch/B)`, `γ*_mean = B/S_batch` | Hagi/Theory/FirstLayerLipBatch.lean:247 |

- сумма констант по входам, не максимум; глобальной гладкости нет (kink); шаг — plain batch gradient (код применяет Muon/Adam к momentum `m1`). — формализация: `S_batch`

Код: `m1 = 0.85·m1 + 0.15·grad` (core.py:1754), `W1 -= (cos_lr · 0.7) · newton_schulz_orthogonalize(m1, iters=3)` (core.py:1755).

| теорема | формулировка | file:line |
|---|---|---|
| `dir_drop_of_step` | `L`-smooth ⇒ `f (z + γ•d) ≤ f z − (γ·a − L·γ²·‖d‖²/2)`, `a = −⟪grad z, d⟫`, любое `d` | Hagi/Theory/MomentumAlign.lean:71 |
| `dir_drop_le_optimal` | `γ·a − L·γ²·D²/2 ≤ a²/(2L·D²)` | Hagi/Theory/MomentumAlign.lean:89 |
| `dir_drop_is_nlDrop` | при `d = −c•grad` drop `= nlDrop (cγ) L ‖g‖` | Hagi/Theory/MomentumAlign.lean:103 |
| `dir_drop_optimal` | `d ≠ 0`: `γ* = a/(L‖d‖²)`, `f (z + γ*•d) ≤ f z − a²/(2L‖d‖²)` | Hagi/Theory/MomentumAlign.lean:112 |
| `mom` | `mom μ mPrev G = μ•mPrev + (1−μ)•G` | Hagi/Theory/MomentumAlign.lean:136 |
| `momentum_align` | `⟪G, mom μ mPrev G⟫ = (1−μ)‖G‖² + μ⟪G, mPrev⟫` | Hagi/Theory/MomentumAlign.lean:140 |
| `momentum_align_cs` | `(1−μ)‖G‖² − \|μ\|·‖G‖·‖mPrev‖ ≤ ⟪G,m⟫` всегда | Hagi/Theory/MomentumAlign.lean:149 |
| `momentum_align_ge` | `0 ≤ μ`, `0 ≤ ⟪G,mPrev⟫ ⇒ (1−μ)‖G‖² ≤ ⟪G,m⟫` | Hagi/Theory/MomentumAlign.lean:169 |
| `momentum_align_ge_grad` | `0 ≤ μ`, `‖G‖² ≤ ⟪G,mPrev⟫ ⇒ ‖G‖² ≤ ⟪G,m⟫` | Hagi/Theory/MomentumAlign.lean:179 |
| `momentum_residual` | `G − mom μ mPrev G = μ•(G − mPrev)` | Hagi/Theory/MomentumAlign.lean:187 |
| `momentum_dir_drop` | дифференциал `⟪G,·⟫`, шаг вдоль `m ≠ 0` с `γ* = −⟪G,m⟫/(L‖m‖²)` даёт drop `⟪G,m⟫²/(2L‖m‖²)` | Hagi/Theory/MomentumAlign.lean:196 |
| `momentum_dir_drop_le_gd` | certified drop вдоль `m` ≤ `‖G‖²/(2L)` | Hagi/Theory/MomentumAlign.lean:207 |
| `w1BatchCE_dir_drop_of_step` | шаг `W1 + γ•d` (маски равны): `CE_batch' ≤ CE_batch − (γ·a − S_batch·γ²·‖d‖²/2)` | Hagi/Theory/MomentumAlign.lean:230 |
| `w1BatchCE_dir_optimal_step_drop` | `S_batch > 0`, `d ≠ 0`: `γ* = a/(S_batch‖d‖²)`, drop `a²/(2·S_batch·‖d‖²)` | Hagi/Theory/MomentumAlign.lean:261 |
| `parNorm_eq_sqrt_wfrobSq`, `fdot_wide_add_left`, `wfrobSq_neg`, `fdot_wide_comm`, `fdot_wide_self` | технические: одна норма; линейность; `‖−A‖_F = ‖A‖_F`; симметрия; `⟨A,A⟩ = ‖A‖_F²` | Hagi/Theory/MomentumAlign.lean:311, :317, :323, :328, :333 |
| `wfrob_cauchy`, `wfrob_abs_cauchy` | `\|⟨A,B⟩\| ≤ ‖A‖_F‖B‖_F` | Hagi/Theory/MomentumAlign.lean:340, :359 |
| `wfrob_triangle` | `‖A+B‖_F ≤ ‖A‖_F + ‖B‖_F` | Hagi/Theory/MomentumAlign.lean:370 |
| `momStep`, `momStep_apply` | `momStep m k = ns_k (m/‖m‖_F)`; `momStep m k i j = w1StepR m k i j` | Hagi/Theory/MomentumAlign.lean:388, :391 |
| `momStep_norm_ge_one` | `m ≠ 0 ⇒ 1 ≤ ‖ns_k m̂‖_F` | Hagi/Theory/MomentumAlign.lean:396 |
| `muon_momentum_bound` | `m ≠ 0`, `X = ns_k m̂`: `‖m‖_F − ‖G−m‖_F·‖X‖_F ≤ ⟨G, X⟩` | Hagi/Theory/MomentumAlign.lean:419 |
| `muon_momentum_third` | `‖G−m‖_F·‖X‖_F ≤ ‖m‖_F/2 ⇒ ‖G‖_F/3 ≤ ⟨G, X⟩` | Hagi/Theory/MomentumAlign.lean:442 |
| `wfdot_mom_align` | матричная форма `momentum_align` | Hagi/Theory/MomentumAlign.lean:482 |

- Безусловное `(1−μ)‖G‖² ≤ ⟪G,m⟫` неверно (`m_prev = −G`); `‖G‖²` — только при `⟪G,m_prev⟫ ≥ ‖G‖²`; «`‖G‖/2`-следствие» ложно — верно `‖G‖/3`. Знак `⟨G−m, X⟩` неизвестен; условие `muon_momentum_third` код не проверяет; `μ = 0.85` не выводится.
- [BennettOneSided.lean](Hagi/Theory/BennettOneSided.lean) — `bennett_exp_le` (x ≤ M ⇒ e^x − 1 − x ≤ (x/M)²(e^M − 1 − M)), `mgf_bennett_one_sided` (односторонний Bennett, `M₊ ≤ R`); `ce_eta_eq_log_mgf` / `ce_eta_plus_eq_log_mgf` — точное приращение CE при сдвиге логитов; `ce_eta_le_bennett` — ΔCE ≤ η(μ − d_y) + Var/M₊²·(e^{ηM₊} − 1 − ηM₊); `exists_root` — корень `η_root > 0` мажоранты g, `majorant_neg_between_roots` — g < 0 на `(0, η_root)`, `eta_star_stationary` — η* минимизирует границу, но Δ* может быть > 0; `batch_ce_le_bennett`, `batch_majorant_le`; `bennett_honest_step` — шаг с g < 0 есть `HonestTransition`.
- [JVPStep.lean](Hagi/Theory/JVPStep.lean) — `direction_deriv` (логиты вдоль θ + ε•u имеют производную f' u), `direction_tendsto` ((f(θ+εu) − fθ)/ε → f' u), `direction_fd_error` (‖f(θ+εu) − fθ − ε•f'u‖ ≤ L·ε²·‖u‖² при L-липшицевой f'), `direction_fd_exact_linear` (для линейного слоя разность точна при любом ε).

## Hagi/Deployment/

- Вес маршрута `w` непрерывен, канареечный разгон 0→1, утечка линейна по `w` (`cascade_leak_router_linear`); e-процесс следит за вредом (Ville — посылки).

## Hagi/Math/Foundations/

- [ConeTakeoff.lean](Hagi/Math/Foundations/ConeTakeoff.lean) — `geometric_growth_from_cone`: если `γ,k≥0`, на `range T` выполнен шаг `C(t+1)=C t+γD t`, а на `range (T+1)` — конус `k*C t≤D t`, то `C0*(1+γ*k)^T ≤ C T`.
- [GrowthBand.lean](Hagi/Math/Foundations/GrowthBand.lean) — `growth_band_iter`: при `0≤αmin≤αmax` и двустороннем шаге `(1+αmin)C t≤C(t+1)≤(1+αmax)C t` доказаны обе границы `(1+αmin)^T*C0≤C T≤(1+αmax)^T*C0`.
- [Hoeffding.lean](Hagi/Math/Foundations/Hoeffding.lean) — `bern_mgf_bound`: для `0≤θ≤1` и любого `s` доказано `1−θ+θ*exp s ≤ e^(θ*s+s²/8)`.
- [MesoScale.lean](Hagi/Math/Foundations/MesoScale.lean) — `macro_collapse`: для неотрицательных `A,L` с оценками `A ℓ≤a0*ℓ^p`, `L ℓ≤L0*ℓ^(−q)` и `p<q` доказано `A ℓ*L ℓ → 0` при `ℓ→∞`.
- [Ortho.lean](Hagi/Math/Foundations/Ortho.lean) — `ortho_norm_sq`: для ортонормального семейства `v` на конечном `ι` доказано `‖Σᵢ c i•v i‖²=Σᵢ(c i)²`; имеется и вариант по произвольному `Finset`.
- [Potential.lean](Hagi/Math/Foundations/Potential.lean) — `hagiPotential_penalty_drop`: при `epsQ≥0` и `q−epsQ≤q'` доказано `max 0 (qTarget−q') ≤ max 0 (qTarget−q)+epsQ`.
- [QuadEta.lean](Hagi/Math/Foundations/QuadEta.lean) — `quad_eta_identity`: для `quadLossAt a w = ½‖w−a‖²` градиентный шаг даёт точное `E(w−η∇E)= (1−η)²*E(w)`.
- [Recurrence.lean](Hagi/Math/Foundations/Recurrence.lean) — `recurrence_upper`: при `0≤ρ<1` и `x(t+1)≤ρ*x t+c` для `t<T` доказано `x T≤ρ^T*x0+c*(1−ρ^T)/(1−ρ)`.
- [StageCalculus.lean](Hagi/Math/Foundations/StageCalculus.lean) — `compress_stage`: при `κ,s≥0`, `h_emp_dist : dnorm≤1/2` и `h_emp_lip : E3−E2pre≤κ*s*dnorm` следует `E3−E2pre≤κ*s/2`.
- [Telescope.lean](Hagi/Math/Foundations/Telescope.lean) — `lyapunov_telescope_fin`: если `E(t+1)≤E t−eps` для всех `t<k`, то `E k≤E0−k*eps`.

- для `a<b` и `x∈[a,b]` доказана хордовая оценка `exp x ≤ ((b−x)/(b−a))*exp a + ((x−a)/(b−a))*exp b`; `exp_chord_r` — форма для `e^(r*x)`. — формализация: `exp_chord_ab`

- для любого вещественного `M` доказано `ln(cosh M) ≤ M²/2`. — формализация: `log_cosh_le`

## Hagi/Math/Info/

- для положительно полуопределённой `A` энтропия не превосходит `Σᵢ negMulLog(Re(A i i))`; `concaveOn_entropy` доказывает вогнутость энтропии на PSD-состояниях. — формализация: `entropy_le_diagonal`

- для вероятностных `p,q` на непустом конечном `ι` и посылки hbridge, отождествляющей энтропию неотрицательной диагонали с `shannon`, доказано `shannon p−shannon q≤tvHalf*ln(card ι)+(1+tvHalf)*binEntropy(tvHalf/(1+tvHalf))`. — формализация: `discrete_fannes_coupling`

- Введены конечные `klDef`, `ceDef`, `entDef`, `tvDef` и `softDef`. При `p v ≠ 0` тождество `klDef_eq_ceDef_sub` выражает KL как `ceDef q p - ceDef q q`, а `ceDef_self` даёт `ceDef q q = entDef q`.

## Hagi/External/

- во внутреннем пространстве доказано `‖a−b‖² = ‖a‖²+‖b‖²−2⟪a,b⟫`. — формализация: `grad_dist_polarization`

- на любом непустом конечном типе существует индекс, максимизирующий заданную вещественную функцию idx. — формализация: `gittins_index_max`

- из `meanCE < logV` следует `0 < logV − meanCE`. Теорема фиксирует только этот арифметический зазор, а не эмпирическое превосходство всего обучения. — формализация: `merge_init_head_start`

## Hagi/External/Flywheel/

- [CoherenceCharacterization.lean](Hagi/External/Flywheel/CoherenceCharacterization.lean) — `trunc1_spectral_optimal_aux`: для любой матрицы `N` ранга не более 1 доказано `‖A−truncatedSVD A 1‖ ≤ ‖A−N‖` в норме соответствующего операторного инстанса.
- [CourantFischer.lean](Hagi/External/Flywheel/CourantFischer.lean) — `courantFischer_maxMin_bounds`: для эрмитовой `A` и `k>0` head-подпространство достигает `rayleighInf ≥ λ_{k−1}`, а всякое `k`-мерное ненулевое подпространство имеет `rayleighInf ≤ λ_{k−1}`.
- [EckartYoungLower.lean](Hagi/External/Flywheel/EckartYoungLower.lean) — `eckart_young_lower_bound`: для любой `B` с `rank B ≤ k` доказано `Σ_i (truncatedSingularValues_tail A k i)² ≤ ‖A−B‖²` — общая нижняя граница Эккарта–Юнга в хвостовой форме, замыкающая
- [FrobeniusNorm.lean](Hagi/External/Flywheel/FrobeniusNorm.lean) — `frobenius_norm_sq_eq_trace`: доказано `‖A‖² = Re(trace(Aᴴ*A))`; `frobenius_norm_unitary_mul` даёт инвариантность нормы при левом умножении на унитарную матрицу.
- [MDLRank.lean](Hagi/External/Flywheel/MDLRank.lean) — `mdlJ_first_order`: при `lam*c>0`, `kstar < card n`, `σ_{kstar}² ≤ lam*c` и стартовом условии `kstar=0 ∨ lam*c < σ_{kstar−1}²` выбранный `k*` минимизирует `mdlJ A lam c` по всем `k`.
- [NegDiagRank.lean](Hagi/External/Flywheel/NegDiagRank.lean) — `neg_diag_pos_off_diag_kernel_trivial`: если `M i i < 0`, `M i j ≥ 0` при `i ≠ j` и все строчные суммы строго отрицательны, то ядро `M *ᵥ` тривиально (max-|x| аргумент, самодостаточно).
- [MatrixNormRelations.lean](Hagi/External/Flywheel/MatrixNormRelations.lean) — `kronecker_perturbation_single_factor_B` и `…_C`: при непустых внутренних размерностях изменение одного сомножителя имеет точную норму, соответственно `‖B−B'‖*‖C‖` и `‖B‖*‖C−C'‖`.
- [NormSupport.lean](Hagi/External/Flywheel/NormSupport.lean) — `mulVec_eucl_norm_sq_le`: для комплексной матрицы квадрат евклидовой нормы `A*x` ограничен `(ΣᵢΣⱼ‖A i j‖²)*‖x‖²`; `mulVec_eucl_norm_le` — следствие без квадратов.
- [SVD.lean](Hagi/External/Flywheel/SVD.lean) — `hermitian_spectralRadius_eq_sup_abs_eigenvalues` и `l2_opNorm_hermitian_eq_sup_abs_eigenvalues`: для непустого конечного индекса и эрмитовой `H` спектральный радиус и операторная норма
- [SpectralNormGap.lean](Hagi/External/Flywheel/SpectralNormGap.lean) — `outerProduct_spectral_norm_le`: спектральная норма внешнего произведения ограничена `‖u‖*‖v‖`.
- [TruncatedSVDRank1.lean](Hagi/External/Flywheel/TruncatedSVDRank1.lean) — `singularValues₀_eq_zero_of_rank_le_one`: если `rank A ≤ 1` и индекс `k` имеет `k.val ≥ 1`, то `singularValues₀ A k = 0`.
- [WeylInequality.lean](Hagi/External/Flywheel/WeylInequality.lean) — `thompson_interlacing`: если `rank B ≤ r` и `i.val+r < card n`, элемент `singularValues₀ A` с индексом `i+r` не превосходит `singularValues₀ (A+B)` с индексом `i`.

## Hagi/External/MemT/

- Обозначим `q = rowSumNorm(1−Uᵀ*U) · rowSumNorm D` и `b = rowSumNorm(Uᵀ*(diagonal ω*V))`. `gdn2_stabilizes`: при `0<q<1` и любом `ε>0` существует `T`, после которого норма памяти не превышает `b/(1−q)+ε`.

- разность двух траекторий с разными начальными памятями ограничена `q^t*rowSumNorm(M₁−M₂)` при любом `t`; дополнительных условий на `q` это утверждение не требует. — формализация: `gdn2_forgets_initial`

- при `0<q<1` память, начатая с нуля, ограничена `b*(1−q^t)/(1−q)`. — формализация: `gdn2_reset_bound`

## Hagi/Benchmarks/

- после `t` полушагов энергия равна `quadE a (qhalf a x t) = (1/4^t)*quadE a x`. — формализация: `quadE_qhalf`

- если `quadGrad a x ≠ 0` и `n ≥ 1`, то `quadE a (qhalf a x n) < quadE a x`. — формализация: `quad_loop_horizon`

- [QuadraticEndToEnd.lean](Hagi/Benchmarks/QuadraticEndToEnd.lean) — `qStep_descent`: при `0 < eta < 1` и `x ≠ a` шаг `qStep` строго уменьшает `qLoss a`.
- [QuarticWitness.lean](Hagi/Benchmarks/QuarticWitness.lean) — `quartic_two_steps`: построенные два шага дают `qE w2 < qE w0`, сохраняют `FloorKept qMeasured w2 qFloor` и удовлетворяют явному бюджетному условию `0 ≤ 9 ∧ 9 ≤ 10−1`.

- [TernaryProbe.lean](Hagi/Benchmarks/TernaryProbe.lean) — `ternaryCubicShift_abs_error_le_stepBudget`: при `level,σmax > 0` и `|t| ≤ σmax` ошибка насыщающего тернарного квантования сдвинутой кубической энергии ограничена вычисленным
- [TernaryWitness.lean](Hagi/Benchmarks/TernaryWitness.lean) — `quantOpt_energy_bound`: при `s > 0` и `ternInRange s (a i)` для всех `i` энергия `quadE a (quantOpt s a)` не превосходит `|k|·s²/8`.

## Hagi/Research/

- [SchellingCandidateSelection.lean](Hagi/Research/SchellingCandidateSelection.lean) — `mem_feasible_withStructuralConstraint`: допустимость контроллера `a` в усиленной задаче эквивалентна конъюнкции исходной допустимости `a ∈ feasible p M C` и
- [SchellingMarkovRouting.lean](Hagi/Research/SchellingMarkovRouting.lean) — `walkHistory_support_of_mem_feasible_withStructuralConstraint_of_adjSupported`: для ядра `K`, согласованного со смежностью допустимого графа, из каждой верхней вершины `s` существуют нижняя

- [PPT.lean](Hagi/Research/PPT.lean) — `truncation_bias`: если ядро `K` не выходит из `S`, а `pi` стационарно, то существование `y₀ ∉ S` с `0 < pi y₀` невозможно.
- [PPTCanonical.lean](Hagi/Research/PPTCanonical.lean) — `discovery_prob_stationary_identity`: на конечном непустом измеримом пространстве с измеримыми одноэлементными множествами для неотрицательной нормированной `pi` вероятность события

- [Ceilings.lean](Hagi/Research/Ceilings.lean) — `gain_product_bound`: норма композиции непрерывных линейных операторов не превосходит произведения норм; `gain_stack_ceiling` при `q≥0` и `‖T‖≤q` для всех слоёв даёт
- [ChainUnification.lean](Hagi/Research/ChainUnification.lean) — `training_core_is_measurement_tail`: если `E_dev=E_aligned`, `G_cap=η_p*η_o*η_s*E_dev`, а E_aligned и `α_align` ненулевые, то `η_p*η_o*η_s=α_trunc*α_safe*α_cap`.

- [RecursiveSelfDevelopment.lean](Hagi/Research/RecursiveSelfDevelopment.lean) — `opportunity_renewal`: из `ρD+βC−ξ≤D'` и `(1−ρ)D+δ_O≤βC−ξ` следует `D+δ_O≤D'`; `recursive_self_development` при `C≤C'`, `D≥0`, `δ_O>0` дополнительно даёт `D'>0`.
- [RoundViability.lean](Hagi/Research/RoundViability.lean) — `round_exhausted`: при `devEnergy dev=0` и `GainOp` доказаны `ρD−ξ≤D'` и `η*devEnergy dev=0`; `cycle_criterion` — импликативная форма.
- [RsiCriterion.lean](Hagi/Research/RsiCriterion.lean) — `rsi_step_growth`: из `ρD t+βC t−ξ t≤D(t+1)` и строгого `ξ t+(1−ρ)D t<βC t` следует `D t<D(t+1)`.

- [ConditionalInformation.lean](Hagi/Research/ConditionalInformation.lean) — Для строго положительной нормированной `p` на `X×(Z×Y)` и условной положительной нормированной ссылки `q : X→Y→ℝ` `conditionalMutualInformation_eq_expected_log_ratio_sub_reference_kl` равна
- [CrossModalGap.lean](Hagi/Research/CrossModalGap.lean) — Для непустых конечных `X Y` и строго положительной нормированной `p : X×Y→ℝ` `crossModalGap_eq_kl` равна `klDef p (margX p · margY p)`; `crossModalGap_nonneg` доказывает неотрицательность.
- [OmniInvariant.lean](Hagi/Research/OmniInvariant.lean) — На непустых конечных `Y1 Y2`, для положительной нормированной `p`, `omniStep C gIntra gCross cComp cRisk = C+gIntra+gCross-cComp-cRisk`.
- [OmniState.lean](Hagi/Research/OmniState.lean) — `driftTube_closed`: при `ρ ≠ 1` `driftTube ρ e d0 t = ρ^t*d0 + e*(1-ρ^t)/(1-ρ)`; `drift_limit` при `0 ≤ ρ < 1`, `0 ≤ e d0` ограничивает его `d0 + e/(1-ρ)`, а `drift_zero` убирает аддитивный

- [Schelling.lean](Hagi/Research/Schelling.lean) — `localCompatibleDegree` считает соседей `w` с `k ≤ compatibility v w`, а `locallySatisfied` требует не менее `min k (G.degree v)` таких соседей. Нулевой порог и изолированная вершина
- [SchellingPercolation.lean](Hagi/Research/SchellingPercolation.lean) — `locallySatisfied_mono_of_le`: при `G ≤ G'` локальная удовлетворённость сохраняется только с дополнительной посылкой `k ≤ G.degree v`; без неё квота `min k degree` может вырасти при

- при `s≥0`, `F>0`, `0<k<F+s` новое `F*(1−k/(F+s))` строго меньше `F` и неотрицательно; `cycle_decay_ratio` даёт точное отношение соседних приростов. — формализация: `cycle_decay_mono`

- при положительных `F,k,s,b,Cm,Cr` и `√F*(k*Cr)<b*Cm*s` индекс rank-канала строго больше movement-индекса. — формализация: `channel_switch`

- при посылках `h_emp_lip`, `h_emp_disp_step`, `a,s≥0` и `dispP 0=0` доказано `dispL t≤Lam²*s*Σ_{i<t}a^i`. — формализация: `seed_only_disp_bound`

- любой маршрут графа поддерживается однородным — формализация: `historyLaw_walk_support`
  `historyLaw` для `supportedRoutingKernel`, если его первая вершина
  принадлежит носителю начального PMF.

- На конечной решётке определены `openAt`, `openGraph`, `crossing` и равномерная по всем конфигурациям затравки вероятность `R`. `card_Ω` равен `M^(L*L)`, а `crossing_mono` и `R_monotone` доказывают монотонность по порогу на одном пространстве затравок.

- Для чётной затравки на решётке `2×2` доказаны `parity_not_crossing1` и `parity_crossing2`; `emergence_jump_witness` упаковывает этот пример, а `R_strict_jump` даёт строгое `R 2 rowTop rowBot 1 < R 2 rowTop rowBot 2`.

- Все результаты конечны; бесконечный перколяционный порог и асимптотический закон критической точности здесь не выводятся.

## Hagi/Research/Legacy/

- [HAGICertWitness.lean](Hagi/Research/Legacy/HAGICertWitness.lean) — `hagicert_nonvacuous`: построены последовательности состояний и числовые параметры, для которых выполнен `HAGICert … T`. Это свидетель совместимости формального контракта на конкретных
- [Nonvacuity.lean](Hagi/Research/Legacy/Nonvacuity.lean) — `merge_energy_bridge`: для midpoint-логитов доказано точное `CE(mid) = (CE(z₁)+CE(z₂))/2 − jensenGap z₁ z₂`, а также неотрицательность зазора.
- [NonvacuityHorizon.lean](Hagi/Research/Legacy/NonvacuityHorizon.lean) — `sat_step_laws`: при `γ ≠ 0` параметрическая траектория одновременно удовлетворяет шагу `C(t+1)=C(t)+γ*F(t)` и насыщению `C(t+1)=C(t)+σ*(Cstar−C(t))`.

- при `0 ≤ lam`, `0 ≤ nu`, `0 ≤ epsQ` и `CorePremises S S' epsQ w` потенциал после перехода не превосходит исходного минус `verify.decrease`, плюс `lam · verify.riskSpend + nu · epsQ`. — формализация: `master_hagi_core_comparator`

- Та же теорема доказывает точное бюджетное равенство `S'.toGrowthState.budget = S.toGrowthState.budget - (verify S.toGrowthState).budgetSpend`; все условия `CorePremises` остаются посылками.

- для любых `a : ℝ` и `w : Fin 5 → ℝ` построены квадратичные состояния, удовлетворяющие `CorePremises (quadGen a) (quadGen' a) 0 w`. — формализация: `quad_core_premises`

- `quad_kappa_at0` даёт `‖fderiv ℝ (quadE a) 0‖ ≤ 1+|a|`; `quad_conj13` проверяет соответствующее неравенство для квантованного скалярного шага с тем же коэффициентом.

- на горизонте `2` фактические поля — формализация: `certified_invariant_advance_witness`
  траектории удовлетворяют `CertifiedHAGIInvariant` с `alpha=1`;
  capability проходит `1→2→4`, бюджет `100→98→96`.

- если уже доказана граница — формализация: `entropy_continuity_pinsker`
  `|H(p)−H(q)| ≤ τ ln(|V|−1) + h₂(τ)`, а также `0 ≤ τ ≤ 1/2`,
  `τ ≤ √(kl/2) ≤ 1/2`, `ln(|V|−1) ≥ 0` и монотонность `binEnt`
  на данном отрезке, то получается та же граница с `√(kl/2)` вместо `τ`.

- пакет `Trunc S lam nu Qtarget Emin T` — формализация: `masterhagi_trunc_of_assumptions`
  заменяет стадийные, бюджетные и нижние энергетические предпосылки;
  при отдельных SafeQP-окнах и усечённых законах роста он даёт тот же
  `CertifiedHAGIInvariant`.

- для `[0,1]`-наблюдений, `n,eps > 0`, — формализация: `certified_gainprod_takeoff`
  `alpha,gamma,C0 > 0`, `rho ≥ 0`, начального конуса, принятого моста
  от средних к `γD t ≤ G t` и усечённых законов
  `C(t+1)=C t+G t`, `D'`, верхнего `(1+alpha)` и β-порога
  выполняется вероятностная импликация:
  из всех margins `ΣX + 2n eps ≤ ΣY` для `t < T`
  следует `C0(1+alpha)^T ≤ C T` с нижней оценкой вероятности
  `1 − 2T·e^(−2n·eps²)`.

- `core_premises_joint_operational` и `core_premises_compress_operational`
  выводят квадратичный joint и квантованный compress из дифференцируемости,
  ограничений производной и операциональных равенств энергий, а не из
  свободно назначенных полей.

- при заданных границах сертификации стадий, — формализация: `grand_synthesis_weak`
  `κD t ≤ E_raw`, производственной динамике, начальном конусе
  `kC0 ≤ D0`, неотрицательных `C,D` и условиях связывания коэффициентов
  получается `C0(1+(beta⁴κ)k)^T ≤ C T`.

- если `LearningKernel` даёт — формализация: `grow_premise_derived`
  `capability' ≤ energy'` и `energy' = energy−growEnergy`, а дополнительно
  `growGain ≤ capability'−capability` и `capability ≥ 0`, то
  `growEnergy ≤ energy−growGain`.

- три конкретных перехода удовлетворяют — формализация: `wTraj_certified_family`
  `CertifiedTransition` при сумме стадийных рисков как пределе.

- эта непустая траектория с `capability 1→8` и — формализация: `linkedHAGI_witness`
  `budget 100→94` реализует `LinkedHAGIInvariant` на горизонте `3`
  с `alpha=1`.

  `MasterHAGICore` оставлены — живые потребители
  (`MasterHAGICoreOperational_v2`, nonvacuity-witness в
  `Hagi/Research/Legacy/Nonvacuity.lean`).

- [MasterHAGICoupled.lean](Hagi/Research/Legacy/MasterHAGICoupled.lean) — `CoupledHAGIInvariant` связывает канал capability непосредственно с состояниями и содержит отдельные неотрицательные spend/risk, векторный probe-floor и бюджетную бухгалтерию.

- при merge-выигрыше `G ≥ 0`, `0 < L`, — формализация: `macro_step_decrease`
  `0 ≤ eta ≤ 1/L`, `dnorm² ≤ inner`, квадратичной joint-оценке,
  `κ,s,dnormq ≥ 0`, `dnormq ≤ 1/2` и compress-Lipschitz оценке
  получается `E4 ≤ Emean − (G + eta·dnorm²/2 − κs/2)`.

- при нижней энергии Emin, — формализация: `safeqp_eps_critical`
  `E(t+1) ≤ E t−eta t·dn t²/2`, `etamin > 0`,
  `eta t ≥ etamin`, `eps > 0` и `dn t² ≥ eps²`
  горизонт удовлетворяет `n ≤ 2(E0−Emin)/(etamin·eps²)`.

- при `FullCycleRefinement`, — формализация: `state_capability_takeoff`
  `alpha,gamma > 0`, `rho ≥ 0`, положительной начальной capability,
  начальном конусе, `γD t ≤ growGain t`, производственной динамике,
  потолке `(1+alpha)` и β-пороге для `t < T`
  `capability(S0)·(1+alpha)^T ≤ capability(S T)`.

- из `gamma·D ≤ Graw` и `Graw−G ≤ p` — формализация: `quantized_net_gain`
  следует `gamma·D−p ≤ G`.

- при `kC ≤ D`, `gamma ≥ 0`, — формализация: `quantized_cone_gain`
  `gamma·D ≤ Graw`, `Graw−G ≤ p` и margin
  `p ≤ gamma(D−kC)` доказывается `gamma·k·C ≤ G`.

- `quant_residual_norm` и `quant_energy_bridge`: если
  `|w i−q i| ≤ s/2`, то `Σᵢ(w i−q i)² ≤ n(s/2)²`;
  при `s,κ ≥ 0` и `dE ≤ κ√Σ(w−q)²` получается `dE ≤ κ√n·s/2`.
  Lipschitz-условие остаётся `h_emp_`-посылкой.

## scripts/bench_bridge.py

- Режимы: certified snap-GD (drop>0 COMMIT / HOLD), `forgetA=0` bit-exact asserts, drift-детект, EB-телеметрия, негативы.
- `--mode universal-loop`: линейных законов на реальном корпусе нет (0/113); Lean: `universal_loop_corpus_mono`.
- `--mode self-compress-loop`: `params ≤ 2·K·d`; Lean: `selfCompressParams`, `self_compress_params_bounded`, `self_compress_loop_sound`.
- `--mode distill`: `distillAdapter`, `constant_distill_exact` (CE кластеров 0 бит-в-бит); контраст `symbolic_storage_cheaper`.
- `--mode mini-hagi-v3`: Lean `v3_assembly_sound`.
- `--mode adapter-transfer`, `--mode adapter-transfer-auto` (probe-A/B гейт с rollback): Lean `gate_char`, `auto_transfer_gate_sound` (Hagi/Theory/AutoTransferGate.lean:80, :139).
- `--mode band-check`: Lean `softDef_shift`, `bandDescribes_of_pointwise`, `bernoulliBandDescribes` (Hagi/Theory/TrainerBenchmark.lean:140, :155, :169).
- `--mode transfer-gate-certified` (bench_bridge.py:12442, :12450): warm допустим ⟺ `start_gap = f(θA) − f(0) ≤ n·nlBudget`; `L = 2·trace(H̄)`, `G` — измеренный `max ‖grad‖²` (посылка). Sufficient ≠ iff: adversarial — quad-iff cold, smooth-гейт допускает warm.
- auto-LR (bench_bridge.py:12170): `γ = 1/(2·trace(H̄))` по `nl_drop_optimal`; телеметрия `steps_drop_vs_bound`.
- `--mode generate-hier` (bench_bridge.py:13051): `hier_span`; `--cost-regime` (bench_bridge.py:13150): `cost_regime_w`.
- growth gate (bench_bridge.py:5862, :5882): `growth_gate_measure` — `G²` сумма квадратов fd-градиентов, `L` — выборка кривизны (proxy), `L=0` → GROW fail-closed.
- `--gate-test` (bench_bridge.py:5952): 6 синтетик STAY/GROW.
- `--mode certified-warmup-sim` (`certified_warmup_sim_run`): certified warm-up против plain Adam на adapter-grow.
