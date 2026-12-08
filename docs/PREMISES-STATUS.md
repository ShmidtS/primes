# PREMISES-STATUS — открытые посылки и маршруты их разрядки

> Назначение: перечень посылок Hagi, которые ещё открыты (не доказаны в Lean), с классом, блокируемыми файлами и условием разрядки.
> Источник истины: `scripts/assumptions.lock` (проверка AssumptionScan против кода) и `scripts/premise_registry.toml` (типизированный реестр, PremiseRegistry); регенерируется/сверяется скриптами, вручную не правится.

Полный бюджет: 106 h_emp-binders по 36 файлам + 11 operational + 11 unprefixed.

## Классификация

- **PROVEN-NOW (1)**: `h_emp_var` — разряжен: для S ∈ [0,1] второй
  момент ≤ 1 (S² ≤ 1, Σq = 1), дисперсия ≤ 1/4 по Поповичи.
  Безпосылочная строго более сильная форма доказана:
  `Hagi.Probability.adaptive_success_freedman_adaptive`
  (Freedman.lean, через `popoviciu_var_le`). Legacy-binder в
  `adaptive_success_freedman` оставлен ради стабильности statement
  (потребителей нет); см. `resolved_by` в premise_registry.toml.
- **PARTIAL (2)**: `h_emp_fiber`, `h_emp_dist` — разряжены НА
  КАНОНИЧЕСКОМ identity-сэмплере конечного носителя
  (`Hagi.Discovery.discovery_prob_stationary_identity`,
  PPTCanonical.lean). Для runtime PPT-цепей остаются внешними.
- **STILL-EXTERNAL (остальные)**: эмпирика (замеры), модельные
  регуляризации (fit-законы), физика (Landauer), аппроксимации.
- **DEAD (0)**: scan PASS ⇒ каждый binder lock существует в коде.

## Открытые премисы

- **Премис**: h_emp_01; **Класс**: Empirical; **Файлы (блокируемые пакеты теорем)**: Probability/ConditionalSuccess; Dynamics/GrowthBridge; Research/Legacy/MasterHAGI; **Что нужно для доказательства**: внешний base-rate успеха: стат. замер испытаний
- **Премис**: h_emp_indep; **Класс**: Empirical; **Файлы (блокируемые пакеты теорем)**: те же 3 файла; **Что нужно для доказательства**: независимость событий успеха: схема сэмплирования
- **Премис**: h_emp_meas; **Класс**: Empirical; **Файлы (блокируемые пакеты теорем)**: те же 3 файла; **Что нужно для доказательства**: измеримость события: конструкция измеримого носителя данных
- **Премис**: h_emp_p; **Класс**: Empirical; **Файлы (блокируемые пакеты теорем)**: те же 3 файла; **Что нужно для доказательства**: оценка p из частот: внешний датасет
- **Премис**: h_emp_attsmooth; **Класс**: Model; **Файлы (блокируемые пакеты теорем)**: Pretraining/ProbeError; **Что нужно для доказательства**: липшицевость attention: доказать из параметров архитектуры
- **Премис**: h_emp_cooling; **Класс**: Empirical; **Файлы (блокируемые пакеты теорем)**: Energy/Landauer; **Что нужно для доказательства**: физический закон охлаждения (термодинамика)
- **Премис**: h_emp_credit; **Класс**: Empirical; **Файлы (блокируемые пакеты теорем)**: Energy/Landauer; **Что нужно для доказательства**: учёт энергобаланса credit-assignment (замер)
- **Премис**: h_emp_landauer; **Класс**: Empirical; **Файлы (блокируемые пакеты теорем)**: Energy/Landauer; **Что нужно для доказательства**: предел Ландауэра (физическая константа)
- **Премис**: h_emp_memwrite; **Класс**: Empirical; **Файлы (блокируемые пакеты теорем)**: Energy/Landauer; Research/Legacy/AdvanceWitness; **Что нужно для доказательства**: энергия записи (замер устройства)
- **Премис**: h_emp_finite_time; **Класс**: Model; **Файлы (блокируемые пакеты теорем)**: Energy/Landauer; **Что нужно для доказательства**: конкретный горизонт: фиксация параметра T
- **Премис**: h_emp_res; **Класс**: Empirical; **Файлы (блокируемые пакеты теорем)**: Energy/STEStep; **Что нужно для доказательства**: residual статистика straight-through (замер)
- **Премис**: h_emp_scaling; **Класс**: Approximation; **Файлы (блокируемые пакеты теорем)**: Ensemble/PolicyCompatibility; **Что нужно для доказательства**: скейлинг-закон совместимости (fit)
- **Премис**: h_emp_G; **Класс**: Empirical; **Файлы (блокируемые пакеты теорем)**: Generalization/ModeState; Research/Legacy/CorePremisesDerived, MasterHAGI; **Что нужно для доказательства**: измеренная граница прироста
- **Премис**: h_emp_fit; **Класс**: Empirical; **Файлы (блокируемые пакеты теорем)**: Generalization/ModeState; **Что нужно для доказательства**: residual-статистика fit'а модового состояния
- **Премис**: h_emp_frontier_scaling; **Класс**: Approximation; **Файлы (блокируемые пакеты теорем)**: Growth/GainRenewal; **Что нужно для доказательства**: степенной закон фронтера (fit данных)
- **Премис**: h_emp_pl; **Класс**: Approximation; **Файлы (блокируемые пакеты теорем)**: Growth/Grow; **Что нужно для доказательства**: power-law аппроксимация роста
- **Премис**: h_emp_disp_step; **Класс**: Empirical; **Файлы (блокируемые пакеты теорем)**: Research/SeedOnly; **Что нужно для доказательства**: замер дисперсии шага
- **Премис**: h_emp_cone; **Класс**: Model; **Файлы (блокируемые пакеты теорем)**: Growth/Takeoff; Research/Legacy/ArchitectureTheorem; **Что нужно для доказательства**: включение в конус роста из динамики модели
- **Премис**: h_emp_cone0; **Класс**: Model; **Файлы (блокируемые пакеты теорем)**: Takeoff; ArchitectureTheorem; Assumptions; MasterHAGITrunc; Nonvacuity; StateTakeoff; **Что нужно для доказательства**: начальное состояние в конусе: стартовые условия прогона
- **Премис**: h_emp_step; **Класс**: Empirical; **Файлы (блокируемые пакеты теорем)**: Takeoff; ArchitectureTheorem; Assumptions; MasterHAGITrunc; **Что нужно для доказательства**: измеренный одношаговый закон роста
- **Премис**: h_emp_dyn; **Класс**: Empirical; **Файлы (блокируемые пакеты теорем)**: ModeState; LinearCone; Takeoff; 5 legacy-файлов; **Что нужно для доказательства**: измеренный закон динамики (частично: h_emp_dyn_explicit — proven-обёртка)
- **Премис**: h_emp_gain_prod; **Класс**: Empirical; **Файлы (блокируемые пакеты теорем)**: Assumptions; MasterHAGITrunc; Nonvacuity; StateTakeoff; **Что нужно для доказательства**: произведение приростов (частично: h_emp_gain_geometric — proven)
- **Премис**: h_emp_C_cap; **Класс**: Model; **Файлы (блокируемые пакеты теорем)**: Assumptions; MasterHAGITrunc; Nonvacuity; StateTakeoff; **Что нужно для доказательства**: граница capability (аргумент масштабирования)
- **Премис**: h_emp_beta; **Класс**: Model; **Файлы (блокируемые пакеты теорем)**: те же 4 legacy-файла; **Что нужно для доказательства**: интерполяционный параметр easing
- **Премис**: h_emp_conc; **Класс**: Model; **Файлы (блокируемые пакеты теорем)**: Research/Legacy/TopLevel; **Что нужно для доказательства**: вогнутость целевого функционала модели
- **Премис**: h_emp_grow; **Класс**: Model; **Файлы (блокируемые пакеты теорем)**: CorePremisesDerived; MasterHAGI; System/GrowthState; **Что нужно для доказательства**: карта роста (модельная): вывод из h_emp_dyn-типа законов
- **Премис**: h_emp_quad; **Класс**: Model; **Файлы (блокируемые пакеты теорем)**: Research/Legacy/RecursiveGrowth; **Что нужно для доказательства**: квадратичность локальной аппроксимации
- **Премис**: h_emp_merge; **Класс**: Mathematical (partial: flat-concat + весь выпуклый класс разряжены); **Файлы (блокируемые пакеты теорем)**: StageCalculus; CorePremisesDerived; MasterHAGI; RecursiveGrowth; GrowthState; **Что нужно для доказательства**: алгебра merge-закона; РАЗРЯЖЕНА для two-expert flat-concat (h_emp_merge_of_bridge, Nonvacuity) и для ВСЕГО класса конечных выпуклых комбинаций (h_emp_merge_of_bridgeW, Nonvacuity: точное равенство merge_energy_bridgeW со взвешенным jensen-зазором через lse_weighted_le, InfoCore; покрывает α-микширование и N-экспертное среднее); вне выпуклого класса (Hadamard / блочно-диагональные) — внешний
- **Премис**: h_emp_dist; **Класс**: Model (partial); **Файлы (блокируемые пакеты теорем)**: StageCalculus; MasterHAGI; RecursiveGrowth; PPT; GrowthState; **Что нужно для доказательства**: регулярность распределения; точечно-массная форма уже разряжена (PPTCanonical)
- **Премис**: h_emp_lip; **Класс**: Model (partial: градиентная модель разряжена); **Файлы (блокируемые пакеты теорем)**: StageCalculus; MasterHAGI; RecursiveGrowth; TopLevel; SeedOnly; TernaryExact; GrowthState; **Что нужно для доказательства**: липшицевость: РАЗРЯЖЕНА на модели κ = sup‖∇E‖ (lip_energy_from_gradient + discharge_premise_h_emp_lip_euclidean); внешний — измеренный κ (как rn_lipschitz_region в RMSNormTransfer)
- **Премис**: h_emp_smooth; **Класс**: Model (partial: L-гладкий градиент разряжен); **Файлы (блокируемые пакеты теорем)**: 8 файлов (StageCalculus…SafeQPStep); **Что нужно для доказательства**: гладкость: РАЗРЯЖЕНА на модели L-гладкого градиента (joint_emp_smooth_derived — точная форма joint_stage); внешний — измеренный L
- **Премис**: h_emp_gate; **Класс**: Empirical; **Файлы (блокируемые пакеты теорем)**: Pretraining/SyntheticPretrain; **Что нужно для доказательства**: статистика активации гейта (замер probe)
- **Премис**: h_emp_gap; **Класс**: Empirical; **Файлы (блокируемые пакеты теорем)**: Step/Compound; **Что нужно для доказательства**: наблюдаемый suboptimality gap (трейс обучения)
- **Премис**: h_emp_c; **Класс**: Model; **Файлы (блокируемые пакеты теорем)**: Step/Compound; **Что нужно для доказательства**: масштабная константа модели
- **Премис**: h_emp_decay; **Класс**: Model; **Файлы (блокируемые пакеты теорем)**: Step/Compound; **Что нужно для доказательства**: закон убывания модели
- **Премис**: h_emp_fiber; **Класс**: Empirical (partial); **Файлы (блокируемые пакеты теорем)**: Research/PPT; **Что нужно для доказательства**: измеримость волокон сэмплера; identity-сэмплер разряжен (PPTCanonical); runtime-цепь — внешняя
- **Премис**: h_emp_second; **Класс**: Empirical; **Файлы (блокируемые пакеты теорем)**: Autonomy/Insight; **Что нужно для доказательства**: второй момент (внешний замер)
- **Премис**: h_emp_noise_bound; **Класс**: Empirical; **Файлы (блокируемые пакеты теорем)**: Step/SafeQP; Unified/AnytimeMartingale; **Что нужно для доказательства**: норма шума стохастического оракула (замер)
- **Премис**: h_emp_noise_indep; **Класс**: Empirical; **Файлы (блокируемые пакеты теорем)**: те же 2; **Что нужно для доказательства**: независимость шума по шагам
- **Премис**: h_emp_noise_meas; **Класс**: Empirical; **Файлы (блокируемые пакеты теорем)**: те же 2; **Что нужно для доказательства**: измеримость шума
- **Премис**: h_emp_noise_zero; **Класс**: Empirical; **Файлы (блокируемые пакеты теорем)**: те же 2; **Что нужно для доказательства**: несмещённость оракула (калибровка residual)

## Operational (execution links, 11)

Не доказуемы внутри формализма по определению — связывают теоремы с
фактическим исполнением (реальный спуск/шаг/сэмпл рантайма):
`hActualDescent, h_descent, h_exec, h_step_descent, hdescent,
hdescent', hexec, hexecb, hsample,
hybrid_stack_transfer_descent(_strict)`. Доказательство = сертификация
конкретного рантайма (execution certificate), не математика.

## Unprefixed эмпирические (per-file, shrink-only)

- MasterHAGI.lean: h_step, h_gain_prod, h_dyn, h_C_cap, hβ — legacy
  контракт мастера (см. docstring MasterHAGI 84–92).
- ModeState.lean: h_C_cap, hβ_eased — ease-контракт модового состояния.

## Открытые маршруты разрядки

1. `h_emp_lip`/`h_emp_smooth` разряжены на уровне моделей
   (κ = sup‖∇E‖, L-гладкость градиента); следующий уровень — явные
   константы для КОНКРЕТНЫХ архитектур (RoPE/нелинейные стеки) по
   образцу rn_lipschitz_region (RMSNormTransfer).
2. `h_emp_merge` разряжен для two-expert flat-concat и для всего
   класса конечных выпуклых комбинаций (lse_weighted_le,
   merge_energy_bridgeW / h_emp_merge_of_bridgeW). Следующий
   уровень — merge-закон для блочно-диагональных / Hadamard-операторов
   (см. [Nonvacuity.lean:267](Hagi/Research/Legacy/Nonvacuity.lean)).
3. Runtime-PPT: инициализация/смешивание цепи → разрядка
   h_emp_fiber/h_emp_dist до уровня canonical.
4. `h_emp_quad`: PSD-мажоризация F (dL ≤ ⟪dW, F dW⟫) — готового
   моста нет, кандидат на отдельную работу.
