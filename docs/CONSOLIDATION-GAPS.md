# CONSOLIDATION-GAPS — карта остатков формализация memory-consolidation HAGI_v2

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

- **Механизм**: memory/remember/consolidate/learn_from_dialog (prompt-сборка, append-only, архивация-до-ingest); **Код-якорь (HAGI_v2)**: hagi/unified.py:330-358; **Формализовано?**: Да — `Hagi/Theory/KnowledgeConsolidation.lean` (3 теоремы, membership-уровень); **Сложность**: (done)
- **Механизм**: Hybrid retrieval: FTS5-bm25 candidate set → gemma-cosine rerank (+ fallback полный cosine-sweep на rare-token); **Код-якорь (HAGI_v2)**: hagi/memory_store/__init__.py:55-80; **Формализовано?**: Нет; pin: top-k ранжирование НЕ монотонно — теорема про top-k опущена; **Сложность**: med
- **Механизм**: Incremental embedding-индекс (страницы после первого запроса эмбеддятся лениво; fix про «stale semantic index»); **Код-якорь (HAGI_v2)**: hagi/memory_store/__init__.py:24-54; **Формализовано?**: Нет; **Сложность**: low
- **Механизм**: Replay budget-split: fresh + cumulative replay всех доменов, replay_cap = total budget, per_domain = budget/n_past, floor 8000 байт; **Код-якорь (HAGI_v2)**: hagi/unified.py:93-113; **Формализовано?**: Нет; **Сложность**: med
- **Механизм**: Forgetting-метрика: per-domain CE на собственном holdout после cumulative-тренировки (evolve_step); **Код-якорь (HAGI_v2)**: hagi/unified.py:565-595; **Формализовано?**: Нет (CE над NN-выходами); **Сложность**: high
- **Механизм**: Anti-forgetting gate (P0 fix): incumbent CE измеряется ДО weight-обновлений; деплой-лог = CE последнего repeat, не min; **Код-якорь (HAGI_v2)**: hagi/unified.py:142-146, 155-158; **Формализовано?**: Нет (порядок измерение→обновление формализуем как state-monotonicity, но сам CE — high); **Сложность**: med
- **Механизм**: Semantic distill ALWAYS ON: gemma-учитель → cosine-align hidden LM на фрагментах (SemanticDistillHead.align_step); **Код-якорь (HAGI_v2)**: hagi/lm.py:68-140; scripts/restore_domains.py:42-43; scripts/neuro_symbolic_cycle.py:152-190; **Формализовано?**: Частично смежное: topk-бюджет/хвосты (Hagi/Data/Distill.lean), quant-сертификат + consolidation_bound (Hagi/Model/DistillCert.lean); сам align-цикл — нет; **Сложность**: high
- **Механизм**: Warm-start адаптера best-домена (ce ≤ 0.5, identity в B=0); **Код-якорь (HAGI_v2)**: hagi/unified.py:174-186; **Формализовано?**: Да — `warm_transfer_sound` (sufficient-transfer gate); **Сложность**: (done)
- **Механизм**: Полный хронологический контекст отдельно от retrieval; **Код-якорь (HAGI_v2)**: hagi/pipeline.py:140; **Формализовано?**: Нет (тривиально-составной); **Сложность**: low

Итого гэпов: 7 — low 2, med 3, high 2.

Рекомендация порядка: low-гэпы (incremental-index membership,
chronological-context composition) — следующие по канону моста;
med (replay budget-split как ℕ-модель, pre/post-измерение как
state-монотонность) — после; high (CE-метрика, cosine-align) —
отложены до появления Real/float-слоя.
