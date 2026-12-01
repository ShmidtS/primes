# RELATED — соответствие HAGI внешним Lean-проектам (обзор 2026-10)

Топ приоритетов исследования + соответствие файлов HAGI.

- **Проект**: [FormalSLT](https://github.com/Robby955/FormalSLT) ([Reservoir](https://reservoir.lean-lang.org/@Robby955/formal-slt)); **Фокус**: finite-sample learning theory, confidence sequences, e-processes; **Соответствие в HAGI**: Unified/AnytimeMartingale (Ville, e-process), Unified/StitchingEProcess (конечное сшивание master e-processes), Theory/Statistics (time-uniform Catoni `anytime_catoni`); **Действие**: сшивание доказано; заимствовать счётную технику при необходимости, без подмены monitoring-risk гарантией остановки
- **Проект**: [TorchLean](https://github.com/lean-dojo/TorchLean); **Фокус**: spec→exec→verify, FloatLib/ATen trust boundaries, CROWN/IBP; **Соответствие в HAGI**: Model/CertifiedTransition (execution cert), Energy/Quantizer; **Действие**: связать вычисление с сертификатом; внешнее GPU-исполнение не считать Lean-доказательством
- **Проект**: LeanAgent; **Фокус**: continual learning, forgetting; **Соответствие в HAGI**: State/MemoryCycle; **Действие**: идеи консолидации памяти
- **Проект**: ArtificialTheorems; **Фокус**: SGD conv., Robbins-Siegmund, spec/proof split; **Соответствие в HAGI**: Optimization/RobbinsMonro, Benchmarks/QuadraticEndToEnd; **Действие**: паттерн разделения спецификации
- **Проект**: [Qwenputer](https://github.com/divagr18/Qwenputer); **Фокус**: exact CPU in weights, GDN state as memory, frozen computed layers; **Соответствие в HAGI**: Model/RVCore, Model/GDNBridge, Model/NeuralComputer, Step/CPUFreeze, Unified/NCStepCert (NC внутри certified_loop); **Действие**: заимствовать bignum-композицию и инварианты GDN-адресации; не приписывать HAGI внешние benchmark-результаты
- **Проект**: Cartesia From-Tokens-to-Bytes I/II; **Фокус**: byte-level H-Nets, multi-stage dynamic chunking, compression product; **Соответствие в HAGI**: Model/HNet, Model/HNet2 (two-stage product + beats-dense), Data/BytePatch, Model/AdaptiveChunking; **Действие**: формализовать packing-инварианты и in-context tokenization
- **Проект**: LeanForControl; **Фокус**: Lyapunov, устойчивость; **Соответствие в HAGI**: Growth/LinearCone (PerronCone, ConeDynamics, GrowthDynamics), Unified/StepContract; **Действие**: сопоставление конусов Ляпунова
- **Проект**: lean4-mlir (brettkoonce); **Фокус**: Lean-spec → MLIR/StableHLO → GPU; backward = Jacobian-transpose по ℝ, 0 проектных аксиом; TRUST.md-модель доверия; **Соответствие в HAGI**: Model/ReferenceMachine + Model/MachineBridge (n-мерный end-to-end мост машина↔состояние); AssumptionScan; **Действие**: будущий нижайзер эталонной машины: ReferenceMachine как spec, их верифицированный путь как исполнение с доверенным ℝ→Float32 барьером

## Рабочие мосты (theorem-level, `Hagi/Unified/LinkedProjects.lean`)

Package-level интеграция в эти доказательства не добавлена: у внешних
проектов другие toolchain/pin (FormalSLT, например, указывает Lean
4.32.2, HAGI — Lean 4.36.0 и локальный Mathlib-pin). Связь — только на
уровне теорем и локальных адаптеров, не executive-compatibility claim.

- **ArtificialTheorems RL/ValueIterationComplete** →
  `value_iteration_via_contraction`: точная и приближённая value
  iteration — частный случай единого ядра
  `inexact_contraction_bound` (‖V_k − V*‖ ≤ γ^k·‖V_0 − V*‖ +
  ε(1−γ^k)/(1−γ)); их SGD/Robbins–Siegmund соседствует с
  Optimization/RobbinsMonro и Unified/RateTheory.
- **FormalSLT** anytime-PAC-Bayes master e-processes: конечное
  сшивание доказано (Unified/StitchingEProcess: master
  Σ wᵏ•Eᵏ над конечным семейством с priors Σ ≤ 1 — Ville
  time-uniform контроль). Остающийся gap: счётный master над
  каталогом стратегий (tsum-замыкание) и конструкции per-strategy
  e-processes.
- **TorchLean** spec→exec→verify: аналог исполнительного слоя —
  ReferenceMachine/MachineBridge; принцип «одно определение и
  учится, и доказывается» — целевой формат для StageSemantics
  (исполняемые эффекты стадий). Внешний LibTorch/CUDA backend
  остаётся trust boundary по документации самого TorchLean.

Ссылки FormalSLT, TorchLean, Qwenputer проверены через
Reservoir/GitHub API. Позиционирование HAGI — объединённая теория
сертифицированного адаптивного обучения с явными trust boundaries;
это не заявка на доказанную уникальность или универсальную
оптимальность модели.
