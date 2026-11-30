# Алгоритмы архитектуры и обучения

Цель — конечный проверяемый по шагам рецепт: качество на заданных данных, явная
цена представления и ресурсные ограничения. Это не универсальный рецепт
оптимальной сети. Различаем три уровня: операция над моделью, конечный
математический сертификат, измеряемая посылка внешнего цикла. Стоимость всегда
относится к указанной модели, а не к железу.

## Рецепт: один цикл обучения по шагам

Каждый шаг: что вычислить (формула), при каком условии принять, где формализация.
Символы: W — параметры, t — целевой токен, z — логиты, ℓ_t = ln Σ_v e^{z(v)} − z(t) —
CE, ḡ — средний градиент батча, B — бюджет стоимости шага.

| № | Шаг | Формула / условие | Формализация |
| --- | --- | --- | --- |
| 0 | Представление | W = C + R (ядро + остатки); суммарная ошибка ‖W − S‖ ≤ e_shared + e_spectral + e_rank + e_quant + e_routing | §1 |
| 1 | Выбор батча | propensity q_b ∝ |ℓ_b| — несмещённая оценка ḡ с минимальной MSE | §4 |
| 2 | Направление и размер шага | D = −ḡ, A = ‖ḡ‖², R'² — размах логитов батча; η = 4A/R'² (range) или односторонний Bennett: g(η) < 0, η ≤ η_root | §3.2, §3.9, §3.11 |
| 3 | Если per-sample guard не пускает | D = 0 → hold; иначе сертифицированный D, min-norm или QP-проекция η_max | §3.2–3.3 |
| 4 | Кандидат | построить θ' = θ + η·D; измерить CE каждого примера, риск opRisk, стоимость opCost | §9 |
| 5 | Гейт шага | принять ⇔ 0 ≤ opCost ≤ B ∧ CE по примерам не растёт ∧ 0 ≤ opRisk; иначе hold | §3.6, §9 |
| 6 | Сертификат принятого шага | падение ≥ 2A²/R'² (или −g(η) по Bennett); BF16-гард 4·eps < 2A²/R'² | §3.7, §3.11, §12 |
| 7 | Запись | шаг → CertStep, hold → HoldStep; тратится δ; телескоп по траектории даёт гарантию на всём цикле | §11 |
| 8 | Оптимизатор | только с доказанным контрактом (sign/Lion/SAM/HeavyBall, EF21-Muon) | §5, §13 |
| 9 | Рост | если доля градиента в свободном подпространстве ρ = ‖P_⊥g‖²/‖g‖² ≤ τ — расширить; после точного роста ρ = 1 | §3.13 |
| 10 | Сжатие | ternary/grid + per-block scale + residual VQ; при повороте Адамара — обе стадии в повёрнутых координатах; все ошибки складываются | §6, §6.8, §15 |
| 11 | Выбор архитектуры | по счётной модели (исполняемый путь) или контракту минимального ресурса; качество — anytime-конфиденс на новых данных, не на том же CE-чеке | §8, §14 |
| 12 | Символьная голова | булева маска (Венна/ANF) — точное исполнение, выбор под гвардом | §17 |
| 13 | Конфликт переменных | energy-контур: осадить латент z, жадный спуск по полю под гвардом 2ε, стоп по разделению валидности | §18–§26 |

Граница результата — §10; карта теории — §27. Группы: архитектура и
представление (§1, §6–§8, §15); loss и сертифицированный шаг (§2, §3, §11, §12);
данные и batch (§4, §14); оптимизаторы (§5, §13); квантование и память (§6, §15);
исполнение (§9, §16); energy-based reasoning (§18–§26); теория (§27).

## 1. Архитектура: общее ядро и маршрутизируемые остатки

Формализация: [FactorizedMerge.lean](Hagi/Architecture/FactorizedMerge.lean),
[MergePrice.lean](Hagi/Ensemble/MergePrice.lean), [JointCost.lean](Hagi/Budget/JointCost.lean),
[ControllerGates.lean](Hagi/Runtime/ControllerGates.lean), [InfoCore.lean](Hagi/Math/Info/InfoCore.lean).

Объекты: N экспертов Wᵢ, общее ядро C, остатки Rᵢ.

1. Декомпозиция: Wᵢ = C + Rᵢ точно; тогда вычисление «ядро + остаток маршрута» возвращает
   исходного эксперта. Храним один C и малые остатки, а не копию сети на route.
2. Усреднённый merge: W̄ = C + meanᵢ Rᵢ. Если каждый остаток приближён с ошибкой
   ‖Rᵢ − (Wᵢ − C)‖ ≤ δᵢ, то ошибка merge ≤ meanᵢ δᵢ. Усреднение параметров ≠ среднее логитов.
3. Ансамбль логитов: CE(t, (1/N)·Σₐ zₐ) ≤ (1/N)·Σₐ CE(t, zₐ) — точечная мажоранта
   среднего логита, не больше.
4. Смесь матриц при фиксированном router точна; при смене весов w → w' добавляется
   drift-бюджет (зависит от ‖w − w'‖).
5. Бюджет ошибки — ошибки складываются до сжатия, а не «экономия качества»:
   ‖W − S‖ ≤ e_shared + e_spectral + e_rank + e_quant + e_routing.
6. Нормализация размаха: если 0 < R̄ ≤ range(f), берём τ = range(f)/R̄; тогда
   range(f/τ) = R̄ и контрактный член равен R̄²/8. Это масштабирование логитов, не
   доказанное снижение CE и не физическая температура router.
7. Выбор формы по счётной модели (стоимость, не wall-clock):
   - общее ядро + остатки выгодно при N ≥ 2 и N·r·(V + d) ≤ (N − 1)·V·d:
     тогда V·d + N·r·(V + d) ≤ N·V·d;
   - block-diagonal + rank-r mixer при h > 0, N ≥ 2, 3r < (N − 1)·h — меньше dense;
   - одна активная конфигурация при c + r ≤ d: multiply-adds (c + r)·d против N·d².
   Все пять членов ошибки проверяются на модели; из неравенств параметров они не следуют.

## 2. Предиктор и loss: конечная log-linear one-hot CE

Формализация: [CEDescent.lean](Hagi/Model/CEDescent.lean), [CEGradient.lean](Hagi/Model/CEGradient.lean),
[InfoCore.lean](Hagi/Math/Info/InfoCore.lean), [CEHeldout.lean](Hagi/Model/CEHeldout.lean).

1. Логиты: z(v) = ⟨x_v, θ⟩, x(v) — строка X для токена v.
2. Функция потерь на целевом t: ℓ_t(θ) = ln Σ_v e^{z(v)} − z(t).
3. Остаток и градиент: r(v) = softmax(z)(v) − [v = t], g_j = Σ_v r(v)·X(v, j).
   Градиент — directional Fréchet form именно этой log-linear CE; для другого logit map
   нужен его настоящий Jacobian.
4. Информационный смысл: для p = δ_t, q = softmax(z) выполнено ℓ_t = KL(p‖q);
   нули q вне цели допускаются, поэтому применимы результаты о неотрицательности KL.
   Это точечное соответствие, не утверждение о held-out качестве.
5. Loss выбирается на supplied finite examples; held-out качество из формулы не следует;
   при усреднении параметров midpoint-CE оценивается только pointwise.

## 3. Направление и сертифицированный размер шага

Формализация: [CEDescent.lean](Hagi/Model/CEDescent.lean), [BatchCEDescent.lean](Hagi/Model/BatchCEDescent.lean),
[BatchCEAlignmentBudget.lean](Hagi/Contracts/BatchCEAlignmentBudget.lean),
[ProjectionDescent.lean](Hagi/Step/ProjectionDescent.lean), [SafeQP.lean](Hagi/Step/SafeQP.lean),
[SafeQPStep.lean](Hagi/Step/SafeQPStep.lean), [ControllerGates.lean](Hagi/Runtime/ControllerGates.lean).

Обозначения: g — градиент CE (§2, шаг 3), ⟨·,·⟩ — скалярное произведение,
range(u) = Σ_v |z_u(v)| — размах сдвига логитов по направлению u, η — размер шага.

### 3.1 Один пример: безопасный шаг

1. Направление D = −g; выравнивание A = ‖g‖²; размах R = range(D).
2. Размер шага: η = 4A/R², если R > 0, иначе η = 0.
3. Кандидат: θ' = θ + η·D.
4. Гарантия (квадратичная мажоранта): CE(θ') ≤ CE(θ) − η·A + (η·R)²/8.
   Подстановка η = 4A/R²: CE(θ') ≤ CE(θ) − 2A²/R², строго при A > 0.
5. При R = 0 логиты не меняются — шаг нулевой. Глобальный минимум и сходимость
   параметров шаг не обещает.

### 3.2 Батч: одно общее направление

1. Средний градиент ḡ = (1/B)·Σ_b g_b; D̄ = −ḡ; Ā = ‖ḡ‖².
2. Средний квадрат размаха Q̄ = (1/B)·Σ_b range(D̄ по примеру b)².
3. η = 4Ā/Q̄ (нуль при Q̄ = 0); θ' = θ + η·D̄.
4. Гарантия для средней CE: L(θ') ≤ L(θ) − η·Ā + η²·Q̄/8 ≤ L(θ) − 2Ā²/Q̄.
5. Если градиенты примеров противоположны и D̄ = 0 — hold.
6. Своё направление D: допускается, если для каждого примера ⟨g_b, D⟩ < 0
   (локальный margin); иначе параметры не меняются.
7. Запас по траектории: если Q̄_t ≤ K·Ā_t (K — контрактованная кривизна), то
   Σ_t Ā_t ≤ ((K + 1)/2)·L₀, поэтому Ā_t → 0 и средний градиент → 0.
   Доказан предел только общего среднего градиента на фиксированном батче;
  отдельные градиенты при смешанных целях могут оставаться ненулевыми.

### 3.3 Per-sample guard: min-norm и SafeQP

1. Min-norm: точка минимальной нормы в выпуклой оболочке {g_b}. Для двух
   градиентов — явная проекция: u = g₁ − g₀, τ = min(1, max(0, −⟨g₀, u⟩/‖u‖²)),
   ω = g₀ + τ·u; шаг по −ω.
2. SafeQP: ближайшая к g₀ точка множества {d | ∀i ⟨g_i, d⟩ ≥ −ε_i}, ε_i ≥ 0;
   существует и единственна. Исполняемым QP это не называется.
3. Размер шага для направления d при квадратичной модели
   ΔL_i ≤ −η⟨g_i, d⟩ + L_i·η²·‖d‖²/2:
   η ≤ min(1, min_i 2(ε_i + ⟨g_i, d⟩)/(L_i·‖d‖²)) ⇒ ΔL_i ≤ ε_i.
4. Если известна только норма шага R ≤ ‖x‖ — точная проекция (R/‖x‖)·x.

### 3.4 Joint potential: что получает сертификат шага

Формализация: [DerivAlong.lean](Hagi/Unified/DerivAlong.lean), [GrowthState.lean](Hagi/System/GrowthState.lean).

Посылки (состояние S, цель t): направление = −g, градиент = направление; L > 0 —
«кривизна», L = (Σ|x|)²; 0 ≤ η ≤ 1/L; energy(S) = CE(θ); joint energy = CE(θ').

1. θ' = θ − η·stepDir; ⟨stepDir, g⟩ = ‖stepDir‖² = A.
2. Одношаговая мажоранта: CE(θ') ≤ CE(θ) − η·A + (η·R)²/8, R² ≤ 4A²‖D‖² ⇒
   (η·R)²/8 ≤ A²·η²·‖D‖²/2.
3. Итог для потенциала Φ: Φ(joint S) − Φ(S) ≤ −gainJoint + riskJoint, где
   gainJoint = η·‖stepDir‖²/2. Деления на направление нет, D ≠ 0 не требуется.
4. Контроль: X = I₂, t = 0, θ = 0, η = 1/4, A = 2, L = 4: D = (1/2, −1/2),
   R = 2, gainJoint = 1/16; фактическое падение CE = softplus(0) − softplus(−1/4) ≥ 1/16.
   (Сертификат §3.1 дал бы 1/2, но требует η = 4A/R² > 1/L.) При повторяющихся строках
   возможен D = 0 — только невозрастание потенциала.
Это не утверждение об оптимальной smoothness, сходимости или PL-условии.

### 3.5 Identity features: предел средней вероятности

Формализация: [BatchCEAlignmentBudget.lean](Hagi/Contracts/BatchCEAlignmentBudget.lean),
[IdentityMomentConvergence.lean](Hagi/Contracts/IdentityMomentConvergence.lean).

1. X_b = 1 (identity), B > 0, траектория §3.2. Средняя предсказанная вероятность
   минус эмпирическая цель = средний остаток (координатно).
2. Так как средний градиент → 0 (§3.2, шаг 7): meanPrediction(θ_t) → (1/B)·Σ_b δ_{y_b}.
3. B = 1: softmax(θ_t) → δ_{y₀}.
Контрпример: две identity-строки с метками [0, 1], θ = 0: средняя предсказанная
вероятность = цель = (1/2, 1/2), средний остаток нулевой, но оба отдельных градиента
ненулевые и CE = ln 2. Совпадение маргиналов ≠ нулевая CE ≠ верные индивидуальные прогнозы.

### 3.6 Гейт шага: бюджет, риск, CE по примерам

Формализация: [BudgetedParetoStepContract.lean](Hagi/Contracts/BudgetedParetoStepContract.lean),
[StepContract.lean](Hagi/Unified/StepContract.lean), [FixedBatch.lean](Hagi/Contracts/BatchCETrajectory/FixedBatch.lean).

Состояние S (параметры, бюджет res.budget, риск saf.risk, качество), кандидат T = шаг §3.2.
Посылка: риск шага opRisk ≥ 0 (guard риск не проверяет — нужна даже для пустого батча).

1. Три дельты: decrease = L(S) − L(T); riskCost = T.risk − S.risk;
   budgetSpend = S.budget − T.budget.
2. Guard активен ⇔ 0 ≤ opCost ≤ S.budget и CE не растёт ни на одном примере.
3. Если guard активен: decrease ≥ 0, riskCost = opRisk ≥ 0, budgetSpend = opCost ≥ 0.
4. Иначе: вернуть S, все три дельты = 0 (hold — допустимый шаг).
5. Контроль: два примера одной метки, drop > 0, бюджет 2, opCost = 1/2, opRisk = 1/4 →
   остаток 3/2, spend 1/2, riskCost 1/4; opCost = −1 или 3 → hold; на смешанном батче
   асимметричное CE-veto → hold.
Адаптер не выбирает оптимальное действие и не доказывает descent на смешанном батче,
сходимость или обобщение.

### 3.7 Строгий сертификат принятого шага

Формализация: [BudgetedParetoStepCert.lean](Hagi/Contracts/BudgetedParetoStepCert.lean),
[CertifiedLoop.lean](Hagi/Unified/CertifiedLoop.lean), [HonestTransition.lean](Hagi/Unified/HonestTransition.lean).

Посылки: размах Q̄ > 0; 0 ≤ opRisk ≤ riskLim; пол S.floor сохранён; guard §3.6 полностью активен.

1. Траты: budgetSpend = opCost, riskSpend = opRisk.
2. objectiveDrop > 0 — строгое падение средней CE на батче (actualDescent).
3. Новый бюджет = S.budget − opCost ≥ 0.
4. Пол качества сохранён на T (stored quality не меняется; это не новое измерение).
5. Контроль: два примера `Fin 2` → drop > 0, бюджет 2 → 3/2, риск 0 → 1/4;
   opCost = 3 → affordability ложна → только hold §3.6.
Strictness относится к средней CE, не к каждому примеру; riskLim ограничивает риск
одного шага. CE → 0, сходимость, обобщение, нелинейный backbone не следуют.

### 3.8 Размах вместо суммы по словарю

Формализация: [CEDescent.lean](Hagi/Model/CEDescent.lean).

Вторая константа сдвига логитов по направлению D — диапазон, а не сумма модулей:

```
R' = sup_v z_D(v) − inf_v z_D(v)  ≤  R = 2·Σ_v |z_D(v)|.
```

1. Для любого η ≥ 0: CE(θ + η·D) ≤ CE(θ) − η·A + (η·R')²/8
   (квадратичный член r²/8 — тот же, аргумент — диапазон).
2. Сертифицированный шаг η = 4A/R'² (нуль при R' = 0): CE(θ') ≤ CE(θ) − 2A²/R'²,
   строго при R' > 0.
3. Со старым сертификатом: R' ≤ R ⇒ новый шаг не меньше старого, остаток 2A²/R'² ≥ 2A²/R²;
   выигрыш в размере шага — до V². Так как Σ_v r(v) = 0 (r — остаток), R' = 0 ⇔ R = 0:
   ни один режим старого сертификата не теряется.
4. Контроль (identity, два класса): R = 2 против R' = 1; шаг 1/2 против 2;
   остаток 1/8 против 1/2.
Область — только certified descent: одношаговая верхняя оценка и размер шага.

### 3.9 Батч: размах вместо словарной суммы

Формализация: [BatchCEDescentLogitRange.lean](Hagi/Model/BatchCEDescentLogitRange.lean).
Механика §3.8, батч-специфика:

1. Для направления D (любого, не только D̄): R' = sup_v z_D(v) − inf_v z_D(v);
   R̄'² = (1/B)·Σ_b R'_b² — среднее квадратов диапазонов.
2. Один пример: CE(θ + η·D) ≤ CE(θ) + η·⟨g, D⟩ + (η·R')²/8.
3. Батч: L(θ + η·D) ≤ L(θ) − η·A + η²·R̄'²/8, A = ‖ḡ‖².
4. η = 4A/R̄'² (нуль при R̄'² = 0): L(θ') ≤ L(θ) − 2A²/R̄'², строго при R̄'² > 0.
5. Сосуществование с §3.2: R̄'² ≤ Q̄ ⇒ шаг не меньше; при R̄'² = 0 шаг тотально нулевой.
6. Контроль (V = 2, X = [[1, 1], [−1, 1]], D = e₂, логиты (1, −1)):
   словарная сумма 4 против диапазона 2; квадраты 16 против 4 — выигрыш до 4×.

### 3.10 Гейтированный CE: норма градиента и траекторный запас

Формализация: [GatedCEGradientNorm.lean](Hagi/Contracts/GatedCEGradientNorm.lean).

1. Forward с tanh-гейтом; градиент CE = −(транспонированный остаток через якобиан sech²),
   без предположений сверх конечности словаря.
2. ‖∇L‖² = A (выравнивание гейтированного направления).
3. Безопасный шаг η = A/(2C), C(X) = 1 + 2Q + (2U)²/8; точное падение A²/(4C).
4. Траекторный запас — четвёртая степень нормы градиента:
   Σ_{s<T} ‖∇L(θ_s)⁴ ≤ 4·C(X)·L₀.
Квадратичная форма Σ‖∇L‖² ≤ const·L₀ этим не доказана (нужна оценка
кривизны через A); эмпирических посылок нет.

### 3.11 Односторонний Bennett: корень мажоранты вместо размаха

Формализация: [BennettOneSided.lean](Hagi/Theory/BennettOneSided.lean).
Измерения: `scripts/ab_asym_bennett.py`, `scripts/ab_bennett_newton.py`.

Сдвиг логитов на η по направлению u; d_v — сдвиг логита v, p = softmax(z), μ = Σ_v p_v d_v.

1. Точное приращение CE: ΔCE = η·(μ − d_t) + ln Σ_v p_v·e^{η(d_v − μ)}.
2. Односторонний Bennett (M₊ = max_v d_v − μ ≤ R = max d − min d, V = Var_p(d)):
   ΔCE ≤ g(η) = −η·A + (V/M₊²)·(e^{η·M₊} − 1 − η·M₊), A = η-независимый член спуска.
3. Выигрыш гарантированного падения над range-правилом §3.8: медиана 2.6–4.6×.
4. η* = ln(1 + A·M₊/V)/M₊ минимизирует g, но g(η*) может быть > 0 (0.386 при A = M₊ = V = 1)
   — η* не является сертификатом.
5. Сертифицированный шаг — любое η с g(η) < 0: корень η_root ∈ (0, 8A/V) существует,
   g строго выпукла (g'' = V·e^{ηM₊} > 0), g < 0 на (0, η_root).
6. Применение: бисекция на (0, 8A/V); η = min(η*, η_root); шаг с g(η) < 0 — честный переход.

### 3.12 Перенос направления на ствол: JVP и конечная разность

Формализация: [JVPStep.lean](Hagi/Theory/JVPStep.lean), [BatchCEDescent.lean](Hagi/Model/BatchCEDescent.lean).

1. Логиты f вдоль луча θ + ε·u имеют производную f'·u; (f(θ + εu) − f(θ))/ε → f'·u.
2. Ошибка разности: ‖f(θ + εu) − f(θ) − ε·f'u‖ ≤ L·ε²·‖u‖², если f' L-липшицева вдоль луча.
3. Для линейного слоя разность точна при любом ε ≠ 0 — направление на ствол считается
   одним forward без обратного прохода.
4. Связь с §3.11: для линейных логитов производная CE вдоль θ + ηu равна directional action,
   поэтому A = −⟨g, u⟩ — это производная функции потерь.

### 3.13 Триггер роста: доля градиента в свободном подпространстве

Формализация: [GPMFreeRatio.lean](Hagi/Step/GPMFreeRatio.lean). Пусть U — базис
защищённого (сохраняющего старые задачи) подпространства, P = I − UUᵀ — проектор на
свободное. Определим

```
ρ = ‖P g‖² / ‖g‖²  ∈ [0, 1].
```

Свойства: ρ ≤ τ ⇔ проекция выбрасывает ≥ (1 − τ)·‖g‖² градиента (то есть шаг
сохраняет ≤ τ долю сигнала: ⟨g, Pg⟩ = ‖Pg‖²); ρ = 1, если g ⊥ U; для матрицы
G (столбцы g_j) матричный ρ равна среднему столбцовых ρ_j с весами ‖g_j‖².
Применение: расти, когда ρ ≤ τ — иначе шаг по g теряет больше τ сигнала.

## 4. Выбор примеров: supported inverse-propensity MSE

Формализация: [BatchCEDescentResidualNorm.lean](Hagi/Model/BatchCEDescentResidualNorm.lean),
[MirrorHedgeMWU.lean](Hagi/Probability/MirrorHedgeMWU.lean),
[BatchCEDescentStochastic.lean](Hagi/Model/BatchCEDescentStochastic.lean).

### 4.1 Какой пример выбрать

Градиенты g_b примеров фиксированы; один draw b ~ q оценивает средний градиент как
ĝ = g_b/(B·q_b). Условие support: q_b > 0 или g_b = 0 — тогда оценка несмещённа покоординатно.

1. Оптимальное q при известных нормах ℓ_b = ‖g_b‖: q_b = ℓ_b / Σ_i ℓ_i.
   MSE(ĝ) = ((Σℓ)² − Σℓ²)/B² — минимум среди всех supported q.
2. Если нормы не вычислены: F_b = Σ строк ‖x‖ (по признакам, без backward) даёт ‖g_b‖ ≤ F_b;
   q_b = F_b/ΣF сохраняет несмещённость и даёт MSE ≤ ((ΣF)² − ‖Σg‖²)/B².
   Это верхняя огибающая, не оракул по фактическим градиентам. RNG, обобщение и FLOPs не обещаются.

### 4.2 Один стохастический шаг

Шаг θ' = θ − η·ĝ по одному draw; m = средний градиент; cfc = 4·Σ_b featureAbsSum(X_b)².

1. E[L(θ')] ≤ L(θ) − η·‖m‖² + (η²/8)·cfc·E[‖ĝ‖²] (0 < B, η ≥ 0, несмещённость).
2. Точное разложение: E[‖ĝ‖²] = MSE(ĝ) + ‖m‖².
3. Через признаки: E[L] ≤ L − η·‖m‖² + (η²/8)·cfc·(ΣF)²/B².
4. Спуск в ожидании: если 0 < η и η·cfc·V̂ < 8‖m‖², то E[L] < L.
Член спуска — несмещённость + линейность; кривизна — глобальная мажоранта §3.9 без window-посылок.
Это одношаговое утверждение об ожидании; концентрация сюда не входит.

## 5. Оптимизатор: выбирать по доказанному контракту

Формализация: [SignDescent.lean](Hagi/Unified/SignDescent.lean), [OptimizerVariants.lean](Hagi/Optimization/OptimizerVariants.lean),
[MomentumHB.lean](Hagi/Optimization/MomentumHB.lean), [PercolationPath.lean](Hagi/Optimization/PercolationPath.lean).

Основной путь — шаг §3.2; sign/Lion/SAM/HeavyBall не заменяют его CE-сертификат,
а применяются только внутри своего контракта:

1. Нормализованный sign: s = (Σ|g_i|)/k, D_i = s·sgn(g_i). Для цели с L-Lipschitz-градиентом
   и η ≤ 1/L: f(x − ηD) ≤ f(x) − η(1 − Lη/2)·‖D‖². Без нормализации вывода нет.
2. Lion: сырой η·sign(m) ограничен только по норме (η²·d). Для спуска нужна когерентность
   градиента с моментом — тогда п.1 с той же нормализацией.
3. SAM: ρ-ball sup-loss — не готовый update. Точка x' принимается, только если доказаны
   локальная острота sharp и SAM-drop δ > sharp: f(x') ≤ f(x) − (δ − sharp).
3a. Нестеров-Muon с антикогерентным reset (живой код HAGI_v2, `optimal_lm.py`): буфер
   buf ← μ·g_old + g, шаг v = g + μ·buf = (1+μ)·g + μ²·g_old; reset buf ← g при
   μ·⟨g_old, g⟩ < −‖g‖². Тяга ⟨g, v⟩ = (1+μ)‖g‖² + μ²⟨g_old, g⟩. Ветка БЕЗ reset
   (μ·⟨g_old, g⟩ ≥ −‖g‖², μ ≥ 0): тяга ≥ ‖g‖² — при любом ‖g_old‖. Ветка reset:
   тяга ровно (1+μ)‖g‖². Контроль: μ = 0 ⇒ v = g, тяга ‖g‖². НЕ следует: убывание CE
   (нужен шаг η ≤ 1/L и нормировка orth) — теорема о тяге до ортогонализации.
4. HeavyBall — только квадратичная модель с 0 < μ ≤ λ ≤ L: β = ((√L − √μ)/(√L + √μ))²,
   η = 4/(√L + √μ)². Это модальная оценка (|root|² = β), не траекторная C·β^(t/2):
   при кратном корне есть Jordan-фактор.
5. Percolation path (вероятностный путь): ядро K не ведёт вверх ⇒ любая траектория
   убывания имеет положительную массу истории. Это масса траектории, не вероятность
   попадания и не порог перколяции; потребителя в HAGI_v2 нет.

## 6. Квантование и распределение памяти/битов

Формализация: [Quantizer.lean](Hagi/Energy/Quantizer.lean), [Ternary.lean](Hagi/Energy/Ternary.lean),
[TernaryExact.lean](Hagi/Runtime/TernaryExact.lean), [CEGroupedScale.lean](Hagi/Model/CEGroupedScale.lean),
[BitAlloc.lean](Hagi/Budget/BitAlloc.lean), [BitAllocTermination.lean](Hagi/Budget/BitAllocTermination.lean),
[BF16Delta.lean](Hagi/Runtime/BF16Delta.lean).

### 6.1 Grid и ternary

1. Grid с шагом Δ: q_i = Δ·round(x_i/Δ), ошибка ≤ Δ/2 на вес; Σ_i (x_i − q_i)² ≤ n·(Δ/2)².
2. Ternary со шкалой s: q = s·round_ternary(x/s) с насыщением:
   Σ(w − q)² ≤ n·(s/2)² + satTail(s, w). Хвост насыщения обязателен; в границу
   энергии переводится только при отдельной Lipschitz-посылке dE ≤ κ·‖w − q‖.
3. Формат: пять тритов в байт, инъективно; это формат, не гарантия ABI/heap.
4. Оптимальная шкала при фиксированном паттерне q: s₀ = (Σq_i x_i)/(Σq_i²) — минимум
   квадратичной ошибки по вещественным s; не minimax и не оптимизация паттерна.

### 6.2 Per-block scale и перенос битов

1. Блоки по пять весов; штраф блока — минимум двух доказанных score по 255 кодам:
   CE(после квантования) ≤ CE(до) + Σ_g penalty_g. Поиск — 255·G вызовов вместо 255^G
   присваиваний; исполняемый селектор — конечный foldl-argmin по 255 кодам.
2. Перенос бита из слоя k в слой j (e_l(b) = c_l/2^b): делаем, если j ≠ k, 2e_k < e_j,
   f_k > 0 — ошибка строго падает; цепь конечна при фиксированном бюджете.
3. Стоп: если ни одного строгого улучшения нет, то для донора f_k ≠ 0:
   e_j(f_j) ≤ 2·e_k(f_k). Полный непрерывный n-слойный алгоритм отсюда не выводим.
4. Если c_i/2^{f_i} одинаковы для всех i и Σf = B, то f минимизирует Σ c_i/2^{f_i}
   среди всех g с той же суммой. Применять только при уже найденном выравнивающем f.

### 6.3 BF16: delta-read под гвардом

1. Код BF16 (знак, exponent 0..254, fraction) декодируется точно в ℚ, включая
   signed zero и subnormals; это не packed layout.
2. Guard (одинаковый binade, неотрицательные знаки, ненулевой exponent): точная разность
   decode(new) − decode(anchor) в коде. Рецепт: delta = nearest(decode new − decode anchor);
   readback = nearest(decode delta + decode anchor); вне guard читать decode(new) напрямую.
3. FTZ при subnormal delta ломает nearest-посылку: для anchor 2^127 и new = 129/128
   восстановление даёт нуль — (new − anchor) + anchor нельзя подставлять вместо fallback.
Не доказаны packed storage, FTZ, физическая экономия памяти и held-out CE. Гард шага — §12.2.

### 6.4 Low-rank: предел и горлышко градиента

Формализация: [EckartYoungLower.lean](Hagi/External/Flywheel/EckartYoungLower.lean),
[FrobeniusNorm.lean](Hagi/External/Flywheel/FrobeniusNorm.lean), [NegDiagRank.lean](Hagi/External/Flywheel/NegDiagRank.lean),
[LogitGrad.lean](Hagi/Contracts/LogitGrad.lean), [GradientBottleneck.lean](Hagi/Contracts/GradientBottleneck.lean).

1. Любая замена B ранга ≤ k оставляет ошибку ‖W − B‖_F ≥ квадратичный хвост сингулярных
   чисел W за k. Бюджет e_rank — фундаментальный предел, не артефакт алгоритма.
2. Знаковые матрицы обновлений (diag < 0, вне диагонали ≥ 0) со строго отрицательными
   строчными суммами инъективны. Слабая версия (суммы ≤ 0) ложна — лапласиан убивает константу.
3. Строка логит-градиента = softmax − эмпирическое распределение следующего токена N:
   сумма по строке 0; вне цели строго положительно; в цели строго отрицательно (словарь
   нетривиален); |row|₁ ≤ 2 для суб-вероятностного N.
4. Горлышко: всякое достижимое обновление логитов Δ ранга ≤ k оставляет остаток
   ‖G − Δ‖_F ≥ хвост сингулярных чисел матрицы логит-градиента за k.
   «Голова ранга D ⇒ обновления ранга ≤ 2D» — посылка, не вывод.

### 6.5 Динамика маршрутизации

Формализация: [Routing.lean](Hagi/Model/Routing.lean), [MirrorHedge.lean](Hagi/Optimization/MirrorHedge.lean).

1. Ratchet (точно): a⁺_j/a⁺_k = (a_j/a_k)·e^{Δs_j − Δs_k}. Сдвиг скоров Δs = c·a (c > 0)
   за один шаг строго повышает шансы более внимательного ключа (фактор e^{c(a_j − a_k)}).
2. Сторона значений: A⁺_j = A_j + η·a_j·‖δ‖² (монотонно по a_j). Только один шаг;
   итерируемый экспоненциальный рост не утверждается.
3. Deadlock-свидетель: три ключа, скор = ln внимания — полезный ключ получает ровно
   ε = 1/10, его вклад в градиент запроса ≤ ε·M.
4. Анти-лок-ин (exponential weights, потери ≥ 0): нормированный вес любого ключа
   ≥ (1/K)·e^{−η·Σℓ} — роутер не может навсегда shut out ключ с ограниченными потерями.

### 6.6 Адамар-некогерентность ↔ тернарная квантизация

Формализация: [HadamardTernaryBridge.lean](Hagi/Contracts/HadamardTernaryBridge.lean).
Мотивация — QuIP# (Thm 4.1); μ-некогерентность — всегда ПОСЫЛКА.

1. Адамар не подавляет ∞-норму универсально: для x = (2, 2) ‖Hx‖∞ = ‖x‖₂ = 2√2 > 3/2 —
   насыщение тернарной сетки при s = 1.
2. Если ‖x‖₂ ≤ s·√d и ‖Hx‖∞ ≤ μ·‖x‖₂/√d (0 ≤ μ ≤ 1), то каждая координата Hx в |y| ≤ 3s/2:
   хвост насыщения равен нулю, Σ(ошибки)² ≤ d·(s/2)² — чистое полу-шаговое округление.
3. До квантования логиты инвариантны точно: (W·Hᵀ)·(H·x) = W·x; после — приближённо.
4. Если сырые веса — Адамар-образ некогерентного источника и все в диапазоне,
   штраф блока ≤ 2·featureAbsSum·√5·lvl/2. Post-quantization логит-гарантий нет.

### 6.7 MDL: три валюты

Формализация: [MDLThreeCurrency.lean](Hagi/Step/MDLThreeCurrency.lean).
Счёт 16-бит упакованных блоков состояния ≠ длина кода данных ≠ функция потерь;
коллапс двойного учёта возможен только при явном проверяемом равенстве (λ_M ≠ 0).

### 6.8 Двухстадийная квантизация с поворотом: согласование

Формализация: [HadamardRotateInvariant.lean](Hagi/Contracts/HadamardRotateInvariant.lean).

1. Для ортогональной H (Сильвестр — точно при d = 2^k): (X·H)·(Wᵀ·H)ᵀ = X·W — обратный
   поворот квантованных весов не нужен; норма Фробениуса инвариантна.
2. Поворот только первой стадии при двух стадиях ломает согласование: ошибка = ошибка
   без поворота + X·Q₁ − (XH)·Q₁·(WᵀH)ᵀ. Измерено в коде: +3.55 → +4.15 nat.
3. Согласованный вариант: вторая стадия квантует повёрнутый остаток WᵀH − Q₁; тогда
   (XH)·Ãᵀ = X·(H·Ãᵀ) и W − H·Ãᵀ = H·(WᵀH − Ã)ᵀ — ошибка весов равна ошибке в
   повёрнутых координатах. Критерий применимости — некогерентность (cohSq), не норма.

## 7. HNet: стартовый ratio и lossless-чанки

Формализация: [HNet.lean](Hagi/Model/HNet.lean), [AdaptiveChunking.lean](Hagi/Model/AdaptiveChunking.lean).

### 7.1 Стартовое соотношение width/depth

Цена соотношения r: C(r) = a·T·r + b·T²/r² (pooling + latent attention).

1. Оптимум: s = (2bT/a)^{1/3}; тогда C(s) ≤ C(r) для всех r > 0, равенство только при r = s.
   Разложение: C(r) − C(s) = b·T²·(r − s)²·(2r + s)/(r²·s³) ≥ 0.
2. Целочисленный кандидат n с |n − s| ≤ 1 (⌈s⌉ или round s) переплачивает не больше
   b·T²·(2n + s)/(n²·s³) — ошибка округления входит квадратично, как и вся цена отклонения.
3. s — стартовое соотношение для этой cost-модели; learned chunking, runtime argmin и
   качество обучения не следуют.

### 7.2 Фиксированная ширина чанков с крышкой

Вход xs длины L, ширина width, capacity (число чанков), r > 0 — цена чанка.

1. Если L ≤ capacity·width — разбиение на ⌊L/width⌋ чанков width + хвост; иначе отказ (none).
   Пустой вход → `[]`; непустой вход не даёт `[]` (отказ ≠ zero-cost).
2. guarantees: число чанков ≤ capacity; конкатенация = xs; пустых чанков нет;
   floor-вариант: число чанков ≤ L/r.
3. Стоимость (c_l ≥ 0 на уровнях, M = число чанков): cost ≤ Σ_l c_l·⌊L/r⌋² ≤ Σ_l c_l·(L/r)².
Это детерминированное разбиение, не learned router; FLOPs/RAM/CE не следуют.

### 7.3 Границы по предикату

Предикат boundary : α → Bool; true на следующем токене начинает новый чанк.

1. Число чанков = 0 для пустого, иначе 1 + (число true в хвосте); вход сохраняется; пустых нет.
2. Крышка: some chunks ⇔ chunks = boundaryChunks и |chunks| ≤ capacity; отказ нельзя
   превратить в пустой успех. Пример: всегда false → один чанк; всегда true → по токену.
3. Цена: |chunks| ≤ L/r ⇒ cost ≤ Σ_l c_l·(L/r)², строго < при c_l0 > 0 и |chunks| < L/r.
4. Previous/current: пары (a, a) :: zip xs (tail xs); маршрут — по парам, восстановление —
   второй компонент (первый — dummy seed). Пример θ(p) = p.1 + 1 ≠ p.2: [0,1,3,4,10] →
   [[0,1],[3,4],[10]].
5. Heads: head каждого чанка; число heads = числу чанков; первый head — первый токен
   всегда (forced first head, как p₁ = 1 в H-Net); каждый не-первый head на границе.
θ — supplied предикат, через параметры модели не обучается. Отношение к H-Net (paper v2,
eq. 4: Q(cur)/K(prev), ≥ 0.5; код: Q(prev)/K(cur), > 0.5) этими семантиками не подменяется;
learned/differentiable/causal router, encoder, runtime и качество не доказаны.

## 8. Выбор архитектуры и оценка качества

Формализация: [Controller.lean](Hagi/Unified/ParetoExecution/Controller.lean), [CertifiedArgmax.lean](Hagi/Cert/CertifiedArgmax.lean),
[ProductiveTransition.lean](Hagi/Dynamics/ProductiveTransition.lean), [CEHeldout.lean](Hagi/Model/CEHeldout.lean),
[CertifiedEstimator.lean](Hagi/Probability/CertifiedEstimator.lean), [CEMarkovConfidence.lean](Hagi/Model/CEMarkovConfidence.lean).

### 8.1 Минимум ресурса при полу качества

1. Кандидат — действие с настоящим step, safety, памятью и числом операций (контур выбора, не слой).
2. Селектор: memory-first лексикографический минимум (memory, operations) среди eligible;
   пол проверяется на successor. Пустое семейство — нет свидетеля.
3. Исполняемый guard: фильтр списка по Bool-admission + argmin по resourceCost; ничего
   не выбирается, только если все guards false. При полном списке стоимость = математический
   минимум (integer-cast модель), это не raw CE на ℝ.
4. Ошибка оценки ≤ eps: консервативный пол floor + eps даёт истинный пол; cost-min — только
   среди certified family.

### 8.2 Certified argmax

Для оценок Γ̂ с |Γ̂_k − Γ_k| ≤ eps, Γ̂_sel = max, разрыв 2·eps < Γ̂_sel − Γ̂_k для всех k ≠ sel:
sel — истинный argmax. Без разрыва argmax не объявляется. Для отношения Γ/K дополнительно
K > 0 и Σ_a alloc_a·K(idx_a) ≤ B (максимум отношения доказан, Γ ≥ 0, allocations ≥ 0).

### 8.3 Held-out confidence

1. Fixed-family finite-product: lower confidence для raw-CE gap; множитель 61965^G вакуозен
   при умеренных G — любая anytime-конфиденс 1 − δ доминирует. G-free замена — §14.
2. Subgaussian gate (CGF-условие на центрированные значения, σ² > 0, α ∈ (0,1)):
   порог μ + √(2σ²·ln(T/α)); вероятность хотя бы одного достижения за T значений ≤ α.

### 8.4 Префиксная Freedman-confidence для банка raw CE

Банк кодов i ∈ Fin m; F_i(k, a, b) = CE декодированного кода на батче b ~ K(k, a);
μ_i = E F_i; g_i = F_i − μ_i; v_i = E g_i²; |g_i| ≤ ceBound.

1. Для всех i и всех префиксов j ≤ T одновременно: если накопленная дисперсия ≤ V, то
   |Σ g_i| < r с вероятностью ≥ 1 − 2m(T + 1)·e^{−r²/(4(V + ceBound·r))}.
   Это per-member Freedman + union bound; коэффициент не оптимален; при m = 0 вакуум.
2. Селектор на зафиксированной истории: baseline b, выбранный σ(ω), префикс τ(ω) ≤ T;
   A_i, M_i — суммы raw CE и условные средние. Если confidence-событие выполнено и
   2r < A_b − A_σ, то M_b − M_σ > 0 (наблюдённый разрыв реален). τ = 0 — не улучшение.
Это аудит на заданном ядре, не произвольный stopping time и не строгий StepCert.

## 9. Исполнение: guards, router, перенос спуска через стек

Формализация: [BatchCEBudgetGuard.lean](Hagi/Contracts/BatchCEBudgetGuard.lean), [GrowthState.lean](Hagi/System/GrowthState.lean),
[CertifiedLoop.lean](Hagi/Unified/CertifiedLoop.lean), [MirrorHedge.lean](Hagi/Optimization/MirrorHedge.lean),
[GibbsCore.lean](Hagi/Probability/GibbsCore.lean), [Thermostat.lean](Hagi/Growth/Thermostat.lean),
[BackboneTransfer.lean](Hagi/Model/BackboneTransfer.lean), [ErrorProp.lean](Hagi/Core/ErrorProp.lean),
[AttentionTransfer.lean](Hagi/Model/AttentionTransfer.lean), [RoPETransfer.lean](Hagi/Model/RoPETransfer.lean),
[RMSNormTransfer.lean](Hagi/Model/RMSNormTransfer.lean), [GDNTransfer.lean](Hagi/Model/GDNTransfer.lean),
[FastArch3Transfer.lean](Hagi/Model/FastArch3Transfer.lean), [GDNBridge.lean](Hagi/Model/GDNBridge.lean),
[RamProtocol.lean](Hagi/Model/RamProtocol.lean).

### 9.1 Commit / hold

1. Сначала вычислить successor, затем commit: принимается только при 0 ≤ opCost ≤ budget
   и CE не растёт ни на одном примере; иначе вернуть S. Post-energy проверяется на
   настоящем successor, не принимается автоматически.
2. Общее состояние: θ' = θ − η·stepDir при 0 < L, 0 ≤ η ≤ 1/L, alignment, явная
   smoothness-посылка и измеренная joint energy ⇒ Φ(S') − Φ(S) ≤ −η‖stepDir‖²/2 + risk.
   Protected risk не заменяется gain.

### 9.2 Router и охлаждение

1. Hedge: w_{t+1,i} = w_{t,i}·e^{−η·l_{t,i}}; при 0 < η ≤ 1, l ∈ [0, 1]:
   A_T − L_T(i) ≤ ln(K)/η + η·T/2 для любого эксперта (regret-bounded router, не снижение CE).
2. Gibbs: w = softmax(−L/T), Σw_i·L_i ≤ m + T·ln K (m — минимум). Охлаждение T_t = T₀·α^t,
   0 < α < 1: stop-bound через e^{−δ/T_t}; только конечная energy family.

### 9.3 Перенос спуска головы через стек

Голова даёт падение δ при возмущении dx; потеря головы L_c-липшицева:
L(x + dx) ≤ L(x) − δ + L_c·λ·‖dx‖, строго при L_c·λ·‖dx‖ < δ. Утечка λ:

1. Residual-блок с μ-липшицевой f: λ = μ. Стек: λ = Π(1 + μ_i) − 1 (без дифференцируемости).
2. Attention-блок: λ = μ_n·μ_att (pre-norm × value-карты; QKᵀ — посылка). Якорь μ_att = 0.3,
   μ_res = 0.2: λ = 1.3·1.2 − 1 = 0.56.
3. RoPE — изометрия: ‖Ra − Rb‖ = ‖a − b‖, λ не меняется.
4. RMSNorm: без ε не липшицев глобально; на ‖z‖ ≥ r: μ = 2√n/r; с ε: глобально 2/√ε.
5. GDN: mixing дважды стохастической матрицей — Lipschitz 1; гейт — посылка μ_g.
   Гибридный стек att|gdn: λ = Π(1 + μ_i) − 1 (якорь 3/10, 2/10 ⇒ 14/25).
6. FastArch3 (SoftmaxHead + attention/RoPE/RMSNorm/GDN): tanh-гейт μ_g = 1, ident-head
   L_c = 2; якорь утечки 0.872, drop 0.5 > 0.5·0.872·‖dx‖.
Граница: certificate для FastArch3-формы под посылками P1–P9, не про обученные веса;
softmax-map не разряжен; полный forward/backward certificate не заявлен.

### 9.4 RAM-протокол

GDN lag-1: ключ t−1 → значение t (чтение по другому адресу возвращает старую строку; hit =
записанное значение). Store/load: roundtrip и изоляция слотов. Stutter-нормализация
(схлопывание дублей) идемпотентна и сохраняет первое чтение. Рецепт: для GDN-RAM — lag-1.

## 10. Сборка рецепта и граница результата

Порядок цикла — таблица «Рецепт» в начале. Минимизируются отдельно: supplied-batch CE,
MSE оценщика, ошибка квантования, declared resources, HNet cost. Доказанной совместной или
глобально оптимальной архитектуры/тренировки, held-out преимущества и физической экономии
FLOP/time нет: исполняемые определения, конечные сертификаты и измеряемые посылки не смешиваются.

## 11. Каноническое ядро сертификации

Формализация: [Core.lean](Hagi/Cert/Core.lean), [StepGen.lean](Hagi/Cert/StepGen.lean), [Empirical.lean](Hagi/Cert/Empirical.lean),
[Adapters.lean](Hagi/Cert/Adapters.lean), [Views.lean](Hagi/State/Views.lean), [StepProvider.lean](Hagi/Training/StepProvider.lean),
[HonestTransition.lean](Hagi/Unified/HonestTransition.lean). Ядро не зависит от остальной библиотеки.

### 11.1 CertStep, HoldStep, телескоп

1. Метрики состояния M: objective, risk, budget (S → ℝ), тег задачи. Обязательства — пол floor(t) ≤ M.objective.
2. Progress-шаг (CertStep): drop > 0; objective' ≤ objective − drop;
   budget' = budget − budgetSpend ≥ 0; risk' = risk − riskSpend ≥ 0; полы сохранены.
3. Hold (s' = s, полы сохранены) всегда доступен. Переход = progress | hold.
4. Композиция: drop'ы и spend'ы складываются; телескоп по n шагам:
   M.objective(t n) ≤ M.objective(t 0) − Σ_j drop_j.
5. Обобщение (StepGen): произвольный индекс задач, остаток риска как поле, свёрнутый δ-канал;
   CertStep вкладывается. Мост от HonestTransition: CertStep с остатком риска 0 или свободным.

### 11.2 Четвёртый ресурс δ и эмпирические посылки

1. δ — пошаговый бюджет вероятности ложного коммита: deltaLevel' = deltaLevel − δ ≥ 0;
   телескоп Σ_j δ_j ≤ L₀ (посылка 0 ≤ L₀ явная).
2. Empirical P — типизированная обёртка эмпирической посылки (измеренный закон, tolerance ≥ 0,
   modelRef, premise); предъявить P обязательно, заместительного пути для голых гипотез нет.

### 11.3 Состояние с буферами оптимизатора

Носитель = core + opt (m, v, t). Hold на нём: s' = s покрывает буферы точно; шаг, сохраняющий
веса, но прокатывающий momentum, HoldStep'ом быть не может. Lift на core-метрики — при
оптимизатор-независимом objective (посылка явная).

### 11.4 View TrainState

objective = energy, risk = riskOf, budget = budgetOf; спецификации — rfl. Телескоп на этом
носителе — [Ctv2Telescope.lean](Hagi/Training/Ctv2Telescope.lean): шаг с StepCert ⇒ шаг с TC-посылками,
семейство шагов ⇒ телескоп (`tc_step_of_stepcert`, `ctv2_family_telescope`).

## 12. Острый range-шаг в потребителях и BF16-гард

Формализация: [BatchCEBudgetGuard.lean](Hagi/Contracts/BatchCEBudgetGuard.lean), [BatchCEAlignmentBudget.lean](Hagi/Contracts/BatchCEAlignmentBudget.lean),
[DerivAlong.lean](Hagi/Unified/DerivAlong.lean), [BatchRangeBF16Cert.lean](Hagi/Contracts/BatchRangeBF16Cert.lean),
[BF16Delta.lean](Hagi/Runtime/BF16Delta.lean), [CEQuantized.lean](Hagi/Model/CEQuantized.lean).

### 12.1 Сертифицированный drop

Обозначения: A = ‖ḡ‖², R'² — средний квадрат диапазона (§3.9), K — контрактованная кривизна.

1. drop' = 2A²/R'² (нуль при R'² = 0) ≥ 0; при R'² > 0 старый drop ≤ drop' и 2A/(K + 1) ≤ drop'.
2. R'² ≤ K·A без посылок; для одного примера R'² ≤ 4·(Σ|X|)²·‖D‖² ⇒ (ηR')²/8 ≤ (Σ|X|)²·η²‖D‖²/2;
   jointEnergy ≤ E − η⟨g, D⟩ + (ηR')²/8.
3. Константа (K + 1)/2 телескопа §3.2 не сужается: из R' ≤ R более острая кривизна не выводится.
4. Guard/AlignmentBudget переключены на острый drop; ParetoStepContract/Cert — нет (их η от
   batchSafeStep; переключение = новая пара train-step + репликация guard-веток). Моста
   drop ≤ drop' между разными исполненными шагами нет. 0 < R'² ⇒ 0 < A без посылок.

### 12.2 BF16-гард

1. Перптурбация логитов: если |logits_bf16(v) − logits'(v)| ≤ eps для всех v, то потеря
   сдвигается ≤ 2·eps (2-липшиевость one-hot CE).
2. Гейт: 4·eps < 2A²/R'² ⇒ batchLoss(θ_bf16) ≤ batchLoss(θ) − (drop' − 2·eps) < batchLoss(θ).
3. Откуда eps: для нормального x (2⁻¹²⁶ ≤ |x| ≤ 2¹²⁷) nearest-код даёт |decode c − x| ≤ 2⁻⁸·|x|
   (fraction 128 ⇒ 8 значащих бит); пертурбация ≤ 2⁻⁸·M; гейт 4·2⁻⁸·M < drop'.
   Рациональность логитов — посылка; нужен FP32-мастер весов.
4. Контрпример универсальности: round-trip теряет весь апдейт 129/128 относительно 2¹²⁷;
   θ_bf16 = (1, 2) на identity строго увеличивает потерю.

### 12.3 Переход в Cert/Core

objective = истинный batchLoss; risk/budget = остатки (риск-остаток = лимит − защищённый риск).
Progress: гейт активен и риск-остаток − операционный риск ≥ 0, drop = drop' − 2eps; иначе hold.
Операционный риск остаётся символическим до появления потребителя.

## 13. Оптимизатор с компрессией обратной связи: EF21-Muon

Формализация: [EF21Scale.lean](Hagi/Optimization/EF21Scale.lean), [EF21Quantizer.lean](Hagi/Optimization/EF21Quantizer.lean),
[NewtonSchulzMatrix.lean](Hagi/Step/NewtonSchulzMatrix.lean), [Muon.lean](Hagi/Step/Muon.lean).

1. Контрактивная компрессия C: ‖C u − u‖ ≤ (1 − α)‖u‖ (identity α = 1, zero α = 0, scaling α = c).
   Тогда ‖v + C(g − v) − g‖ ≤ (1 − α)‖g − v‖.
2. Ляпунов-спуск при η ≤ 1/(2L): f' ≤ f − (η/2)(1 − 2Lη)‖g‖² + (η/2)(1 + 2Lη)δ², δ = ‖g − v‖.
3. PL-линейная скорость: gate c₂·c·δ < 2μc₁, cap ⇒ ρ = 1 − 2μc₁ + c₂cδ ∈ [0, 1).
4. Инстансы: TopK и тернарная проекция — только α = 0 (для α > 0 контрактивность опровергнута:
   u = s/2 округляется в 0). Аддитивный контракт ‖C u − u‖ ≤ (1 − α)‖u‖ + ε переносится через
   Markov-обновление и даёт одношаговый спуск; полу-шаговый бюджет ‖Qu − u‖ ≤ √n·s/2 при in-range.
5. Newton–Schulz (скаляр): 1 − φ(t) ≤ (3/2)(1 − t)² для сингулярных значений в (0, √3);
   матрично: диагональная контракция, ортогональная эквивариантность, спектральная контракция при
   SVD-посылке. Без SVD-посылки шаг Muon — гипотеза. mHC: Sinkhorn не нужен, M дважды стохастическая — посылка.
   DS-стек с нулевым residual не усиливает ошибку: ‖propagate δ₀‖ ≤ ‖δ₀‖.

## 14. Anytime-сшивание e-процессов, гейт-конвейер, аудит-леджер

Формализация: [StitchingEProcess.lean](Hagi/Unified/StitchingEProcess.lean), [CountableStitching.lean](Hagi/Unified/CountableStitching.lean),
[GatePipeline.lean](Hagi/Contracts/GatePipeline.lean), [AuditLedger.lean](Hagi/Contracts/AuditLedger.lean).

### 14.1 Сшивание e-процессов

1. Master M_t = Σ_k w_k·E_k^t — супермартингал; μ[M₀] = Σw_k·μ[E_k0].
2. Если Σw ≤ 1 и μ[E_k0] ≤ 1: Pr[∃t ≤ n, M_t ≥ 1/δ] ≤ δ равномерно по n (Ville).
3. Счётное сшивание: w_k = 2^{−(k+1)}, Σ = 1; посылка Summable w — load-bearing.
4. Эмпирическая дисперсия Фридмана: при предсказуемой дисперсии V ≤ c² экспонента
   e^{−r²/(4(V + B·r))} ≤ e^{−r²/(4(c² + B·r))} — форма §8.4 применима с эмпирическим V.

### 14.2 Gate pipeline

1. Hoeffding: X ∈ [−1, 1] ⇒ P(|ΣX − Σμ| ≥ nη) ≤ 2e^{−nη²/2}.
2. δ-расписание: Σ_{k<K} 6/(π²k²) ≤ 1; по этажам β_k = δ·6/(π²(k+1)²)/(1 + m), Σβ ≤ δ.
3. Ложный commit: P(Bad_k) ≤ β_k ⇒ P(нет ложного commit) ≥ 1 − δ.
4. Anytime-гейт: если ∀t F_t ⊆ {δ⁻¹ ≤ M_t}, то P(∃t ≤ n, F_t) ≤ δ для всех n.
5. Фиксированный радиус негоден: n = 512, δ = 1/20, k = 10, m = 8 ⇒ r > 0.14.
Рекомендация: anytime-гейт с адаптивным n и эмпирической дисперсией вместо фиксированного n.

### 14.3 Audit ledger

Леджер: δ_total, потоки [lo, hi), полы задач, spent(α на задачу), rejected, финальный тест.
1. Трата α уменьшает remaining ровно на α; Σspent ≤ δ_total; потоки не пересекаются.
2. P(Bad_t) ≤ spent_t ⇒ P(нет ложного вреда старым задачам) ≥ 1 − δ_total.
3. Хвост 2e^{−2nε²} ≤ spent_t покрыт бюджетом; финальный тест не покрыт никаким потоком,
   пока флаг не переключён (касание переключает флаг и ломает изоляцию).

## 15. Каскадные границы ошибки и ранговые бюджеты

Формализация: [GradientBottleneck.lean](Hagi/Contracts/GradientBottleneck.lean), [GradientBottleneckIdentification.lean](Hagi/Contracts/GradientBottleneckIdentification.lean),
[FactorRank.lean](Hagi/Architecture/FactorRank.lean), [ErrorProp.lean](Hagi/Core/ErrorProp.lean), [CascadeLeak.lean](Hagi/Architecture/CascadeLeak.lean),
[IsoFrobCascade.lean](Hagi/Architecture/IsoFrobCascade.lean), [IsoFrobAlloc.lean](Hagi/Budget/IsoFrobAlloc.lean), [SafeQPStep.lean](Hagi/Step/SafeQPStep.lean),
[ResidualVQ.lean](Hagi/Budget/ResidualVQ.lean).

### 15.1 Прямоугольный bottleneck и decoupling

1. rank B ≤ k ⇒ Σ хвост сингулярных чисел A за k (прямоугольный) ≤ ‖A − B‖²_F.
2. P_I = UUᵀ, P_R = I − UUᵀ, P_I + P_R = 1; rank(A·Bᵀ) ≤ r.
3. UᵀΔ = 0 ⇒ I-координаты не тронуты точно; при c < d существует v ≠ 0 с Uᵀv = 0 — ёмкость R-направлений реальна.
4. Ранг головы D ⇒ rank Δ ≤ 2D — посылка. При k = 0 оценка вырождается в ‖A‖² ≤ ‖A − B‖².

### 15.2 Спектральная идентификация Eckart–Young

Хвост встроенной квадратной матрицы = спектр прямоугольных сингулярных значений; k < rank A ⇒ σ_k > 0;
хвост-сумма = Σ (истинный прямоугольный хвост)². Мост к LinearMap.singularValues Mathlib не закреплён.

### 15.3 Утечка каскада для projected-адаптеров

1. propagate(S, x) − propagate(S, y) = propagateLin(S, x − y); ‖propagateLin S δ‖ ≤ G·‖δ‖,
   G = Π_m ‖J_m‖; если все ‖p‖ ≤ 1, то G ≤ 1.
2. Адаптер ε = ΔR·(P_R x): ‖net(W + wΔR, x) − net(W, x)‖ ≤ |w|·L_stack·‖ΔR‖·‖P_R x‖.
   Утечка линейна по router-весу w (точно): убивают её только router (w → 0) или rank-capture (ρ_tail → 0).
3. Изоляция в одну сторону: Uᵀ·A_orth = 0 защищает инъекцию, но не readback Uᵀh; защита readback
   требует гейтинга или посылки UᵀΔ = 0.

### 15.4 Изотропно-фробениусовы чувствительности и SafeQP

1. Точно: Σ_i ‖J·e_i‖² = ‖J‖²_F; iso = ‖J‖²_F/d ≤ ‖J‖²_op; каскадная энергия ≤ G².
2. Точно: ‖M + ηW‖²_F = ‖M‖²_F + 2η⟨M, W⟩_F + η²‖W‖²_F.
3. Линейного приёмного теста для билинейных шагов недостаточно: ∀tol ∃η — тест проходит, а drift η²‖W‖² > tol.
   Второй порядок: (L/2)η²‖d‖² − eps ≤ η⟨g, d⟩ ⇒ ΔL ≤ eps. Предобусловливание d = QᵀQg: ⟨g, d⟩ ≥ 0.
4. Аллокация: чувствительность слоя iso·hScale; closed-form экспоненциальная аллокация оптимальна.
Мотивация: изотропная калибровка дала MSE 2.2e-5 против 2.5e-5 uniform.

### 15.5 Произведение квантованных факторов: ResidualVQ

1. Точно: (A + E_A)(B + E_B) − AB = E_A·B + A·E_B + E_A·E_B; ‖AB‖²_F ≤ ‖A‖²_F‖B‖²_F.
2. Относительные ошибки e, f факторов ⇒ ошибка произведения ≤ (e + f + ef)²; при e = f экспонента ≥ 2e.
   Произведение никогда не квантуется «дешевле» суммы ошибок факторов.
3. Две стадии: W − (R₁ + R₂) = (W − R₁) − R₂ точно; ошибка ≤ ε₂, сертификат ≤ ε₁ + ε₂;
   BF16-head на сетке 2⁻⁸: итог ≤ ε₁ + 2⁻⁸·ε₁.
Рецепт: биты на фактор — по закону (e + f + ef)²; произведение — через резидуальную вторую стадию.
Мотивация: одностадийное 3.2-бит роняет нелинейные адаптеры до ~50 %, двухстадийное возвращает 94 %+.

## 16. Исполняемый путь против spec-селекторов

Критерий изоляции — existence-witness (Classical.choose) в def, а не флаг noncomputable
(над ℝ почти всё noncomputable лишь потому, что ℝ классический). Choose-селекторы —
математические контракты, потребляемые только теоремами.

Исполняемый путь: шаг η = 4A/R'² или 0 ([BatchCEDescentLogitRange.lean](Hagi/Model/BatchCEDescentLogitRange.lean));
направление при B = 2: g₀ + τ(g₁ − g₀) ([ProjectionDescent.lean](Hagi/Step/ProjectionDescent.lean));
bound QP-шага ([SafeQPStep.lean](Hagi/Step/SafeQPStep.lean)); дискретный выбор — Bool guard + argmin
([Controller.lean](Hagi/Unified/ParetoExecution/Controller.lean)); кодек dyadic 16-бит; поблочный scale-селектор (§6.2).

Spec-only: min-norm над convex hull ([BatchCEDescent.lean](Hagi/Model/BatchCEDescent.lean)); SafeQP как теорема
([SafeQP.lean](Hagi/Step/SafeQP.lean)); robust-селектор — исполняется как finiteSelection с полом q_floor + eps;
точные конечные селекторы над dyadic-кодами ([CEGroupedScale.lean](Hagi/Model/CEGroupedScale.lean),
[CEJointScale.lean](Hagi/Model/CEJointScale.lean)). Joint-селектор (255^G присваиваний) — проблема стоимости,
не конструктивности; исполняемая форма — поблочный суррогат, 255·G вызовов.

## 17. Нейро-символьный слой: булева голова Венна и ANF

Формализация: [BoolVenn.lean](Hagi/Data/BoolVenn.lean), [VennHead.lean](Hagi/Model/Logic/VennHead.lean),
[LogicChoiceCert.lean](Hagi/Contracts/LogicChoiceCert.lean), [VennPacking.lean](Hagi/Runtime/VennPacking.lean),
[AnfTransform.lean](Hagi/Data/AnfTransform.lean).

Все 16 булевых функций двух переменных — маски на 4 атомах решётки Венна; слой — 4 ReLU + линейная
голова с {0,1}-весами. Реальный масштаб — n ≤ 4–5 входов; «логика вообще» не заявлена.

1. Голова точна на таблице истинности (64 случая); логиты [f, 1 − f] с зазором 1 — certified argmax при 2eps < 1;
   тернарная квантизация {0,1}-весов тождественна (штраф 0).
2. Обучение выбора маски: 16 классов, лог-линейная голова по атомным признакам; спуск — машина §3.9
   с certified drop 2A²/R'². Сертификат покрывает спуск choice-CE и точное исполнение выбранной маски,
   но не правильность выбора (exact ≠ true).
3. Упаковка: 16×4 трита = 13 байт flat (12 невозможно: 3^64 > 2^96); dyadic с масштабом на блок — 26 байт,
   общий масштаб — 14 байт. Счёт — ⌈n/5⌉; потоковый кодировщик не инстанцирован.
4. Адамар H₄: спектр маски; (1/2)·H ортонормальна.
5. CE-пол на single-атом батчах: вероятность любой маски ≤ 1/8 ⇒ средний CE ≥ ln 8 (инфимум ровен);
   minimax против adversary-маски — ln 16. Скоуп — лог-линейная single-atom голова.
6. Композиция: sum = XOR, carry = AND, borrow = ¬x∧y; (2·AND + XOR) mod 4 = (x + y) mod 4. Полный
   трёхвходовой сумматор вне двухпеременной решётки.
7. ANF/Möbius: бабочка — инволюция; коэффициент c_S = ⊕_{x ⊆ S} f(x) в ZMod 2; roundtrip для всех n.
   Композиция f(g, h): S-опорные g, h дают S-опорную композицию для любого f.
8. Dispatch: ровно один применимый → его значение; ни одного → default; оба с разногласием → abstain
   (точное совпадение диапазонов; чтение-подмножество отвергнуто). Priority-версия: первый применимый,
   поздние кандидаты не определяют результат. Сквозная эквивалентность Python V3 не заявлена.

## 18. Энергетический контур: парная энергия, mean-field, PL

Формализация: [PairwiseCategorical.lean](Hagi/Energy/PairwiseCategorical.lean),
[Core.lean](Hagi/Model/EnergyReasoning/Pseudolikelihood/Core.lean), [EnergyCoordinateStep.lean](Hagi/Energy/EnergyCoordinateStep.lean).

Третий контур HAGI (нейро-стек | символьная голова | energy-движок для конфликтов переменных).
H = (1/2)·Σ_i Σ_{j≠i} K_ij(x_i, x_j), симметрия K не предполагается; F(δ_x) = H(x) точно при любом β.
Знак: CRAM — exp(−E/T) (низкая энергия = высокий логит); Hopfield — exp(βE) с H = −E; мост — только явный адаптер.

1. Точная декомпозиция: F(p) = E_{∏p_i}[H] + (1/β)·ΣΣ p·ln p.
2. Псевдоправдоподобие J = (1/|ι|)·Σ_i −ln q_i(y_i) — почленно средняя условная CE ⇒ применим
   инструментарий §2–§3; J ≥ 0.
3. Mean-field шаг: обновление одной координаты i меняет полную свободную энергию ровно на
   одно-клеточную разность S(hz, 0, q_i) − S(hz, 0, p_i) — чистая линейность. Локальное поле
   h_i(a) = B_i(a) + (1/2)·Σ_{j≠i} Σ_b (K_ij(a, b) + K_ji(b, a))·p_j(b). Якорь (Fin 2 × Bool, асимметричная K):
   hz = 6 и 3/2, дельта = дельта одно-клеточной = 4.5.
4. При β > 0 гиббсовское обновление координаты не увеличивает F (дельта = (1/β)·KL ≥ 0), строго
   убывает при p_i ≠ q_i.
Граница: фон заморожен, один шаг одной координаты, сходимость не заявлена.

## 19. CRAM: дискретное ядро и непрерывная функция Ляпунова

Формализация: [SingleCellDescent.lean](Hagi/Energy/SingleCellDescent.lean), [EnergyCoordinateStep.lean](Hagi/Energy/EnergyCoordinateStep.lean),
[EnergyFlow.lean](Hagi/Energy/EnergyFlow.lean), [Pseudolikelihood.lean](Hagi/Model/EnergyReasoning/Pseudolikelihood.lean),
[Core.lean](Hagi/Model/EnergyReasoning/Pseudolikelihood/Core.lean).

### 19.1 Ход одной клетки

1. Дельта переноса клетки i в состояние a — разность симметризованных полей; при симметричной K
   сворачивается в L_i(a) − L_i(y_i), L_i(a) = B_i(a) + Σ_{j≠i} K_ij(a, y_j).
2. Жадный ход не увеличивает энергию; строго убывает при положительной марже.
3. IsCoordinateMinimum / IsGlobalMinimum / IsValidSolution не смешиваются (доказано только
   global → coordinate; обратные — контрпримеры).
4. KL-сертификат мягкого обновления: F(p) − F(q_i) = (1/β)·KL(p_i‖q_i), q_i = softmax(−βh_i).

### 19.2 Непрерывная функция Ляпунова

По кривой v(t), удовлетворяющей CRAM ODE u = −(v + localMeanField p)/τ: dE/dt = −τβ·Σ_i Var_{p_i}(u_i) ≤ 0.
Имя — невозрастание; существование решения ODE и шаги Эйлера не покрываются.

### 19.3 Разреженное локальное поле

1. N(i) без само-соседств; связь поддержана на N (j ∉ N i ⇒ K_ij = 0) ⇒ sparse-поле = плотное.
2. Работа: n·|α|² против Σ_{i}|N(i)|·|α|²; строго меньше при собственном подмножестве соседей.
   Якорь: клетка с 2 соседями из 3 — 8 < 12. Что произвольный K допускает малое N — не теорема.

### 19.4 Устойчивость к шуму полей

1. |L̂ − L| ≤ ε ⇒ |Δ̂ − Δ| ≤ 2ε (точна). 2ε < L̂(y_i) − L̂(a) ⇒ истинная энергия строго убывает;
   stall ниже пола 2ε возможен.
2. BF16: ε = 2⁻⁸·max_b|L_i(b)|; гвард принимает при марже > 2⁻⁷·max|L|.
3. При пустой окрестности обновление латента точно за один шаг.

### 19.5 Терминация и фокусная политика

1. На конечном пространстве строго улучшающаяся траектория имеет длину ≤ |{H(x)}|; бесконечной
   убывающей цепи нет, rate не заявляется.
2. Терминальное состояние — координатный минимум (≠ глобальный ≠ валидное решение, §23).
3. Негативный аудит: фокусный вес «несогласие клетки» нарушает INVARANCE §22 (вес клетки 3 → 0
   после её хода) — стационарность фокусного сэмплера не сертифицирована.

## 20. Латентное энергетическое поле: выпуклость, сжатие, неподвижная точка

E_z = (m/2)·Σz² − (1/2)·Σ_i z_i·Σ_{j∈N i} z_j − z_G (m > Δ, симметричная смежность).

1. Диагональное доминирование: ((m − Δ)/2)·‖w‖² ≤ Q(w); при m = Δ полуопределена, при m < Δ
   принимает отрицательные значения.
2. Строгая выпуклость (Bregman-chord): Q(λa + (1−λ)b) = λQ(a) + (1−λ)Q(b) − λ(1−λ)Q(a − b);
   неподвижная точка ⟺ нулевой градиент; минимум единственный.
3. Обновление z_i ← (Σ_{j∈N i} z_j + [i = G])/m — сжатие с фактором Δ/m < 1 ⇒ существование (Банах)
   и ‖z^k − z*‖ ≤ (Δ/m)^k·‖z⁰ − z*‖; толеранс задаёт горизонт осаждения.
4. Двухфазный протокол: фаза 1 — осадить z до ε_z; фаза 2 — заморозить z в bias и запустить
   видимый CRAM-спуск §19.1. Совместные (z, p)-обновления запрещены.
5. Носитель z*: z* ≥ 0; z*_G ≥ 1/m; достижимость за k шагов ⇒ z*_i ≥ (1/m)^{k+1} > 0;
   z*_i ≤ 1/(m − Δ); на замкнутом по соседям множестве без цели z* = 0. Якорь Fin 4 (m = 3, G = 0):
   z* = (21, 8, 3, 1)/55.

## 21. PL → локально-полевая CE с β и свободными клетками

Формализация: [CRAM.lean](Hagi/Model/EnergyReasoning/Pseudolikelihood/CRAM.lean).

1. При симметричной K: −H(y^{i←a}) = −L_i(a) + C_i(y); softmax(−βH) = softmax(−βL_i) для любого β.
2. J_PL = среднее по свободным клеткам CE(y_i; −β·L_i) — PL обучает ровно CE на −β·L_i.
3. Градиент (chain rule): dJ = Σ_v (q_v − [v = t])·(−β·L' h); по B — аффинно.
4. Параметризация K̃ → (K̃ + K̃ᵀ)/2 сохраняет симметрию.
Граница: K-градиент не утверждается; сходимости нет — формула, не сертификат.

## 22. Heat-bath ядро Гиббс-поиска: обратимость, стационарность, смешивание

Формализация: [Core.lean](Hagi/Model/EnergyReasoning/Pseudolikelihood/Core.lean), [Pseudolikelihood.lean](Hagi/Model/EnergyReasoning/Pseudolikelihood.lean).

### 22.1 Ядро и обратимость

1. Вес значения a в клетке i: softmax(−L_i/T); ядро двигает только клетку i (клампы — не само).
2. При симметричной K и T ≠ 0 ядро обратимо относительно e^{−E/T}; строки суммируются в 1 ⇒
   стационарность. Стационарность ≠ монотонность: при T > 0 худшее значение имеет положительный вес.
3. Фокусная смесь Q = Σ_i w_i(y)·Q_i сохраняет меру при двух посылках: SUPPORT (Q_i двигает
   только свою клетку) и INVARIANCE (w_i(y^{i←a}) = w_i(y)). Безусловная версия ложна.
   Веса, обнулённые на данных клетках, сохраняют givens.

### 22.2 Doeblin-миноризация и геометрическое смешивание

1. Row-stochastic ядро с entrywise-полом c: TV(μK, νK) ≤ (1 − |S|·c)·TV(μ, ν) — остро.
2. При разбросе полей |L_i(a) − L_i(b)| ≤ M каждый вес ≥ e^{−M/T}/|α| ⇒ c = e^{−M/T}/|α|.
3. TV(μKⁿ, π̂) ≤ (1 − c)ⁿ; n ≥ ln(1/e)/ln(1 − c) шагов достаточно для TV ≤ e.
Границы: пол без посылки носителя ложен при |ι| ≥ 2; ирредуцибильность, spectral gap, cutoff
и фокусная смесь вне INVARIANCE (§19.5) не заявлены.

## 23. Сертифицированная остановка и разделение валидности

1. Два сертификата: EnergyStop (E(y) ≤ τ) — эффективность (порог — эвристика); ValidityCertificate
   (givens сохранены, ограничения выполнены) — продакшн.
2. Разделение: если ∀y' E(y') ≤ τ ⇒ валиден, то EnergyStop ⇒ ValidityCertificate; вся нагрузка
   на посылке. Свидетель провала: нуль-энергетическая невалидная доска.
3. Penalty-энергии: конечная сумма неотрицательных штрафов, каждый ненулевой ≥ p_min, нулевые дают
   валидность ⇒ E < p_min ⇒ валидность. Раскраска: K_ij(a, b) = [(i,j) ∈ E ∧ a = b];
   E ≤ τ < 1 ⇒ givens сохранены и раскраска правильная (p_min = 1, family-optimal).
Выученные энергии такой сепарации не имеют — приём только через независимый валидатор.

## 24. Типизированные CRAM-переходы в Cert-ядро

Носитель CRAMState: problem, board, latent, searchBudget, computeBudget, riskRem, deltaRem.
Полярность: UtilityFloor | LossCeiling (потолок потерь c ⇔ пол −c для негативной цели).

1. Обучение: measured-drop J(new) ≤ J(old) − drop + ресурсные законы (градиентного доказательства нет).
2. Энерго-десцент: положительная локально-полевая маржа ⇒ строгий спуск; маржа списывается из riskRem.
3. Эксплорация: легальный переход ядра, клампы сохранены, поиск потребляется строго (десцент не утверждается).
4. Продукция: ValidityCertificate согласован с доской.
5. Мост: при явном чтении метрик (objective = энергия, budget = computeBudget, risk = riskRem)
   десцент-шаг есть канонический CertStep (§11); телескоп применим. Hold — полное равенство состояния.

## 25. Attention-связь латента с видимым полем

L_ij(a, b) = κ_ij·w_ij·f(a, b) + κ_ji·w_ji·f(b, a), w = attentionWeights(z) (softmax по строке).

1. Симметрия по построению (верхний треугольник): L_ij(a, b) = L_ji(b, a) без симметрии κ, w.
2. Ограниченность: 0 ≤ κ ≤ κ_max, |f| ≤ f_max ⇒ |L| ≤ 2κ_max·f_max (константа 2 точна).
3. K(z) при замороженном z: локальное поле определено, ход в минимизатор не увеличивает энергию.
4. Возмущение: |w₁ − w₂| ≤ δ ⇒ поле сдвигается ≤ |S_i|·2κ_max·f_max·δ; при ‖z − z*‖ ≤ η и
   softmax-Липшиц L_sm: ε = |S_i|·2κ_max·f_max·L_sm·η; гвард 2ε < маржа ⇒ строгий спуск
   истинной энергии (рецепт §19.4). Липшиц для этого носителя — посылка.
Совместной (z, y)-теоремы нет.

## 26. Чередующиеся (z, y)-раунды

Joint-спуск запрещён (§20); чередуем z-фазу → y-фазу с потолками.

1. Раунд: z-фаза с ошибкой |w(z_t) − w(z*)| ≤ L_sm·η_t, числовая ошибка ε, гвард
   2(ε + |S_i|·2κ_max·f_max·L_sm·η_t) < маржа ⇒ строгое падение видимой энергии на истинном ядре z*.
2. z-фаза за один шаг: ‖z⁺ − z*‖ ≤ (Δ/m)·‖z − z*‖; потолки η_t ≤ q·η_{t−1} (суммируемость — гипотеза).
3. Слэк с геометрическим затуханием: частичные суммы ≤ slack₀·m/(m − Δ).
4. Телескоп: E(y_N) ≤ E(y_0) − Σ_{t<N} d_t ≤ E(y_0) − E_min (пол — гипотеза).
5. На конечном пространстве строго убывающие раунды терминистируют (длина ≤ |образа E|).
Всё premise-form; аналитическая сходимость и безусловная совместная теорема открыты.
Оценка L_sm из §26.1: если разброс скоров по координатам ограничен, |s_i(a) − s_i(b)| ≤ M,
то ‖softmax(a) − softmax(b)‖₁ ≤ 2·(e^{2M} − 1); при M ≤ ½ это ≤ 2(e − 1)·2M ≈ 3.44·M.
Не следует: евклидова (ℓ₂) константа 1 (открыта; путь — Baillon–Haddad, NOTES).

Формализация: [SoftmaxLipschitz.lean](Hagi/Information/SoftmaxLipschitz.lean)
1. Σ_j e^{b_j} ≤ e^d·Σ_j e^{a_j} → при |a_j − b_j| ≤ d ∀j → суммы отличаются не более чем
   на e^d → пример: a = (0, d), b = (0, 0): Σ e^a = 1 + e^d ≤ e^d·2. Не следует: ничего о
   знаке разности.
2. p_i ≤ e^{2d}·q_i → там же → по-координатная оценка вероятностей → пример: a = (d, 0),
   b = (0, 0), d = ln 2: p = (2/3, 1/3), q = (1/2, 1/2), p₁ = 2/3 ≤ 2·1/2 = 1. Не следует:
   p_i ≥ e^{−2d}·q_i (нужна симметричная посылка; она есть — применить к паре (b, a)).
3. Σ|p_i − q_i| = 2·Σ_{q_i ≤ p_i}(p_i − q_i) → для единичных сумм p, q → разница двух
   распределений считается по одной стороне → пример: p = (1, 0), q = (0, 1): 2 = 2·1.
4. Σ|p_i − q_i| ≤ 2(e^{2d} − 1) → |a_i − b_i| ≤ d ∀i → локальная Lipschitz-оценка в ℓ₁
   → контрольный пример: d = 0 ⇒ 0. Не следует: глобальная константа без ограничения d
   (ложно: a = (T, 0), b = (0, T) даёт ‖p − q‖₁ = 2 при любом d-разбросе с d = T).
5. √(Σ(p_i − q_i)²) ≤ 2·(e^{2·√(Σ(a_i − b_i)²)} − 1) → без посылок → ℓ₂-оценка через
   d = ‖a − b‖₂ и Σx_i² ≤ (Σ|x_i|)² → контроль: a = b ⇒ 0. Не следует: константа 1
   (ℓ₂ ≤ ℓ₂), для неё нужен Baillon–Haddad — открыто.

## 27. Каноны Theory

Семейные теории — в канон-модулях (одно понятие описано один раз); отдельные файлы — теорема-мост или bench.

| Канон-модуль | Семейство |
| --- | --- |
| [Continual.lean](Hagi/Theory/Continual.lean) | GPM continual: точное нулевое забывание, накопление, rank-trunc/A-GEM trade-off. |
| [Statistics.lean](Hagi/Theory/Statistics.lean) | Holdout/anytime: честный holdout, anytime e-process (Catoni × Ville), перенос между доменами. |
| [SelfEdit.lean](Hagi/Theory/SelfEdit.lean) | Adopt-gate (строгая монотонность + конечность ⇒ терминация). |
| [Compression.lean](Hagi/Theory/Compression.lean) | EF-телескоп, EF21 в шаге, certified ternary jump. |
| [MergeQuant.lean](Hagi/Theory/MergeQuant.lean) | Fisher-квантование (water-filling, анизотропия) + merge-гейт. |
| [Softmax.lean](Hagi/Theory/Softmax.lean) | Рациональный exp-сэндвич, certified softmax/CE, certified prediction. |
| [SafeStep.lean](Hagi/Theory/SafeStep.lean) | Центральный стохастический safe step с Freedman-радиусом: accept/refuse. |
| [MasterTheorem.lean](Hagi/Theory/MasterTheorem.lean) | Траекторная теорема certified-or-refuse + бюджет. |
| [FullPipeline.lean](Hagi/Theory/FullPipeline.lean) | Шестифазный certified-цикл на одной цели. |
| [BlockLipschitz.lean](Hagi/Theory/BlockLipschitz.lean) | Выведенные lip/causal константы атомов (RMSNorm, MLP, attention). |
| [BennettOneSided.lean](Hagi/Theory/BennettOneSided.lean) | Односторонний Bennett, корень мажоранты, честный шаг (§3.11). |
| [JVPStep.lean](Hagi/Theory/JVPStep.lean) | Перенос направления на ствол через JVP (§3.12). |

Statement-канон с карточками (γ* = 1/L, иерархические окна, growth gate) — [PALOMAR-CARDS.md](docs/PALOMAR-CARDS.md),
карточки 9–14; носители — [CoverageReading.lean](Hagi/Theory/CoverageReading.lean), [NegativeTransfer.lean](Hagi/Theory/NegativeTransfer.lean).

Отдельные мосты: [MasterEF.lean](Hagi/Theory/MasterEF.lean), [CEChain.lean](Hagi/Theory/CEChain.lean),
[BlockAdmission.lean](Hagi/Theory/BlockAdmission.lean), [FunctionPreservingGrowth.lean](Hagi/Theory/FunctionPreservingGrowth.lean),
[GrowTrunkBlock.lean](Hagi/Theory/GrowTrunkBlock.lean), [ProvenTrunk.lean](Hagi/Theory/ProvenTrunk.lean),
[HadamardIncoherence.lean](Hagi/Theory/HadamardIncoherence.lean), [AdaptiveMajorizer.lean](Hagi/Theory/AdaptiveMajorizer.lean),
[AnytimeHoldoutStop.lean](Hagi/Theory/AnytimeHoldoutStop.lean), [CertifyThenCommit.lean](Hagi/Theory/CertifyThenCommit.lean),
[OnlinePL.lean](Hagi/Theory/OnlinePL.lean), [MDLPrune.lean](Hagi/Theory/MDLPrune.lean), [FlowMatching.lean](Hagi/Theory/FlowMatching.lean),
[Interpretability.lean](Hagi/Theory/Interpretability.lean), [GaugeQuotient.lean](Hagi/Theory/GaugeQuotient.lean), [LogitGrowth.lean](Hagi/Theory/LogitGrowth.lean).
Bench-мосты: [CertCEHoldout.lean](Hagi/Theory/CertCEHoldout.lean), [CertSandwichBench.lean](Hagi/Theory/CertSandwichBench.lean),
[MiniHagi.lean](Hagi/Theory/MiniHagi.lean), [MiniHagi2.lean](Hagi/Theory/MiniHagi2.lean), [TrainerBenchmark.lean](Hagi/Theory/TrainerBenchmark.lean).

### 27a. Мосты HAGI_v2

| Мост | Суть |
| --- | --- |
| [GrowSnap.lean](Hagi/Theory/GrowSnap.lean) | snap-политика grow: сброс знаменателей на границе уровня. |
| [RollbackGate.lean](Hagi/Theory/RollbackGate.lean) | exact pre-step rollback: no-commit probe на копии. |
| [WeightDecayLeak.lean](Hagi/Theory/WeightDecayLeak.lean) | projected decay сохраняет GPM-память точно, naive — строгая утечка. |
| [EmpiricalBernstein.lean](Hagi/Probability/EmpiricalBernstein.lean) | EB-радиус: подстановка σ̂ + аддитивный член поверки. |
| [OEComplete.lean](Hagi/Theory/OEComplete.lean) | OE-дедупликация поиска не теряет решение. |
| [ExactBypass.lean](Hagi/Theory/ExactBypass.lean) | p = 1 ⇒ вклад покрытия в CE ровно 0; гейт отвергает p = 0. |
| [MiniHagiLoop.lean](Hagi/Theory/MiniHagiLoop.lean) | композиционная обёртка certified-цикла. |
| [AdapterGrowth.lean](Hagi/Theory/AdapterGrowth.lean) | механика роста адаптеров (snap-цикл, rank-adaptive, SVD-merge). |
| [AdapterBank.lean](Hagi/Theory/AdapterBank.lean) | изоляция слотов банка; warm-transfer = копия. |
| [NegativeTransfer.lean](Hagi/Theory/NegativeTransfer.lean) | точная iff-граница warm хуже cold. |
| [TritCodec.lean](Hagi/Theory/TritCodec.lean) | биекция 5 тритов ↔ байт (3⁵ = 243 ≤ 2⁸). |
| [MasterTheoremV3.lean](Hagi/Theory/MasterTheoremV3.lean) | лестница v3 → v3.5: конъюнкция делегатов. |
| [AutoTransferGate.lean](Hagi/Theory/AutoTransferGate.lean) | probe-A/B гейт warm/cold — граница NegativeTransfer в H-метрике. |
| [FactLedger.lean](Hagi/Theory/FactLedger.lean) | append-only факт-леджер: preserves + monotone. |
| [RangeWrap.lean](Hagi/Theory/RangeWrap.lean) | замкнутость mod-wrap в [lo, lo + m). |
| [AdaptiveContext.lean](Hagi/Theory/AdaptiveContext.lean) | self-CE elbow: наименьшее W с CE ≤ best·(1 + tol). |
| [KnowledgeConsolidation.lean](Hagi/Theory/KnowledgeConsolidation.lean) | remember/consolidate: append-only память, graceful degradation. |

Bench-паттерн (`scripts/bench_bridge.py`): append-блок + choice + dispatch; certified snap-GD с
drop > 0 → COMMIT/HOLD; forgetA = 0 bit-exact; drift-детект на замороженной копии; EB-телеметрия;
негативы wrong-const/HOLD; witness-lean; аксиомы только propext/Quot.sound/Classical.choice.
Режимы: mini-hagi-loop(-2), universal-loop(-nl), self-compress-loop, distill, mini-hagi-v3,
adapter-transfer(-auto), band-check, adapter-snap-grow, adapter-rank-adaptive, adapter-merge.
