# UPSTREAM-SVD — подготовка вклада Flywheel SVD в Mathlib

> Назначение: паспорт подготовки пакета `Hagi/External/Flywheel/` к предложению в Mathlib: инвентарь, карта зависимостей, кандидаты, приоритеты, чек-лист.
> Источник истины: сам каталог Hagi/External/Flywheel/ и локальный чекаут Mathlib rev fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (= scripts/mathlib-rev.txt); проверки отсутствия в Mathlib — rg по чекауту, перед подачей PR перепроверять на свежем master.

Паспорт подготовки пакета `Hagi/External/Flywheel/` к предложению
в Mathlib. Проверка отсутствия выполнена rg по локальному
чекбауту Mathlib rev fc4f59e577feb1a4956671bc04ac18aaaf8cd842
(= scripts/mathlib-rev.txt, 2026-11); перед подачей PR перепроверить
на свежем master.

на свежем master.

Лицензия: файл LICENSE репо — Apache 2.0; заголовки Flywheel:
«Copyright (c) 2025 FLYWHEEL … Released under Apache 2.0 …
Authors: Aleksandar Markovski». Совместимо с Mathlib (Apache 2.0);
при upstream сохранять авторство + стандартный Mathlib-header.

## 1. Инвентарь (22 SVD-модуля, Hagi/External/Flywheel/)

- **#**: 1; **Модуль**: SVD.lean; **Роль / главный decl**: hub: реэкспорт SVD-семейства
- **#**: 2; **Модуль**: SVDCore.lean; **Роль / главный decl**: `svd_decomposition` :565 (ℂ, n×n, существование A = U Σ V*)
- **#**: 3; **Модуль**: SVDReal.lean; **Роль / главный decl**: `svd_decomposition` :352 (ℝ-вариант)
- **#**: 4; **Модуль**: SVDDiagonal.lean; **Роль / главный decl**: структура диагонального ядра Σ
- **#**: 5; **Модуль**: SVDEigenvalues.lean; **Роль / главный decl**: сингулярные числа через спектр A*A
- **#**: 6; **Модуль**: SVDRectangular.lean; **Роль / главный decl**: hub прямоугольного семейства
- **#**: 7; **Модуль**: SVDRectangularDecomposition.lean; **Роль / главный decl**: `svd_decomposition_rectangular` :541 (m×n)
- **#**: 8; **Модуль**: SVDRectangularOrdering.lean; **Роль / главный decl**: убывание сингулярных чисел
- **#**: 9; **Модуль**: SVDRectangularNorms.lean; **Роль / главный decl**: нормы через σ
- **#**: 10; **Модуль**: SVDRectangularCoherence.lean; **Роль / главный decl**: coherence-инварианты
- **#**: 11; **Модуль**: SVDTruncated.lean; **Роль / главный decl**: rank-k усечение
- **#**: 12; **Модуль**: TruncatedSVDRank1.lean; **Роль / главный decl**: rank-1 хвост
- **#**: 13; **Модуль**: EckartYoungLower.lean; **Роль / главный decl**: `eckart_young_lower_bound` :45
- **#**: 14; **Модуль**: CourantFischer.lean; **Роль / главный decl**: `courantFischer_maxMin_bounds` :950, `courantFischer_minMax_bounds` :1090
- **#**: 15; **Модуль**: WeylInequality.lean; **Роль / главный decl**: `weyl_eigenvalue_bounds` :374, `weyl_singularValue_perturbation` :774
- **#**: 16; **Модуль**: SpectralNormGap.lean; **Роль / главный decl**: щели спектральной нормы
- **#**: 17; **Модуль**: CoherenceCharacterization.lean; **Роль / главный decl**: характеризация coherence
- **#**: 18; **Модуль**: FrobeniusNorm.lean; **Роль / главный decl**: Frobenius-норма, связь с σ
- **#**: 19; **Модуль**: MatrixNormRelations.lean; **Роль / главный decl**: соотношения матричных норм
- **#**: 20; **Модуль**: MDLRank.lean; **Роль / главный decl**: MDL-ранговые оценки
- **#**: 21; **Модуль**: NormSupport.lean; **Роль / главный decl**: support-леммы о нормах
- **#**: 22; **Модуль**: NegDiagRank.lean; **Роль / главный decl**: ранг с отрицательной диагональю (сервисный)

## 2. Зависимость-карта

- **Внутри Flywheel**: только `import Mathlib.*` +
  intra-Flywheel импорты (rg "^import" — проверено). Ни одного
  импорта `Hagi.*`-внутренностей → каталог самодостаточен,
  upstream-извлечение = вырезание каталога с правкой импорт-путей.
- **Обратные потребители в Hagi** (rg -l "Hagi.External.Flywheel"
  вне External/, проверено): `Hagi/Contracts/TruncatedSVDTail.lean`,
  `Hagi/Contracts/GradientBottleneck.lean`,
  `Hagi/Contracts/GradientBottleneckIdentification.lean`,
  `Hagi/Contracts/SparseInferenceCert.lean`,
  `Hagi/Pretraining/ProbeError.lean`. Связи рвутся при извлечении,
  заменить на Mathlib-импорт после лендинга. Справочно:
  `Hagi/Step/Muon.lean` / `NewtonSchulzMatrix.lean` / `GPMRelaxed`
  упоминают SVD идейно, без импорта Flywheel.
- **Внутренние слои пакета**: NormSupport → SVDCore →
  SVDEigenvalues/SVDDiagonal → SVDReal → SVDRectangular* →
  SVDTruncated/TruncatedSVDRank1; CourantFischer →
  WeylInequality → FrobeniusNorm → EckartYoungLower.

## 3. README-паспорта кандидатов (8)

Формат: statement; Mathlib-совместимость; лицензия-заметка.

1. **svd_decomposition (SVDCore :565, ℂ / SVDReal :352, ℝ)** —
   существование SVD для квадратной матрицы. Совместимость:
   Mathlib API линейно-отображенческий
   (`LinearMap.singularValues`, Analysis/InnerProductSpace/
   SingularValues.lean); нужен мост `Matrix ↔ LinearMap.toMatrix`
   или переформулировка statement в Matrix-терминах. Лицензия:
   Apache 2.0, Markovski — ок.
2. **svd_decomposition_rectangular (SVDRectangularDecomposition
   :541)** — m×n вариант; та же совместимость-заметка.
3. **eckart_young_lower_bound (EckartYoungLower :45)** —
   оптимальность rank-k усечения в Frobenius-норме; зависит от
   FrobeniusNorm + SVDCore. Требует полный Frobenius (не
   спектральную норму) — комментарий в источнике (:1125).
4. **courantFischer_maxMin/minMax_bounds (:950/:1090)** —
   вариационная характеризация эрмитовых собственных чисел.
5. **weyl_eigenvalue_bounds (:374)** — устойчивость спектра
   эрмитовых матриц.
6. **weyl_singularValue_perturbation (:774)** — устойчивость
   сингулярных чисел.
7. **SVDRectangularOrdering** — antitone-порядок σ (в Mathlib
   есть antitone для LinearMap-версии — сверить дублирование!).
8. **FrobeniusNorm / MatrixNormRelations** — norm-слой; кандидат
   на слияние с Mathlib.Analysis.Matrix.Normed.

## 4. Приоритет-ранг (топ-3 + обоснование отсутствия)

Проверка на rev fc4f59e: в Mathlib ЕСТЬ только
`Analysis/InnerProductSpace/SingularValues.lean` — def
`singularValues` (LinearMap → ℕ→₀ℝ) + базовые свойства
(nonneg/antitone/support/zero-iff). rg -ni "Eckart" по Mathlib/ —
0 файлов; "courant|minmax" в Matrix/Spectral.lean и InnerProductSpace/
Spectrum.lean — 0; "weyl"-хиты только RootSystem/Cartan (группы
Вейля, не матричное неравенство Вейля).

1. **svd_decomposition (ℝ+ℂ)** — в Mathlib НЕТ теоремы
   существования SVD-разложения (ни матричной, ни LinearMap):
   def singularValues есть, разложения нет. Естественное
   достраивание к существующему API. Наибольшая ценность,
   наибольший объём (тянет SVDCore/SVDEigenvalues/SVDDiagonal).
2. **eckart_young_lower_bound** — каноничный результат, в Mathlib
   отсутствует целиком; малый дифф поверх (1); пакуется одним PR
   с FrobeniusNorm.
3. **weyl_singularValue_perturbation** — устойчивость SVD,
   отсутствует; самодостаточен после CourantFischer (кандидат 4,
   следующий эшелон).

## 5. Чек-лист дальнейших шагов

1. Перепроверить отсутствие на свежем Mathlib master
   (`rg -ni "singular value|Eckart|CourantFischer|Weyl"`).
2. Переписать statements в LinearMap-API (или мост Matrix↔LinMap).
3. Mathlib style-проход (naming, docstrings).
4. Разбить на PR-серию: NormSupport → SVDCore → rectangular →
   CourantFischer → Weyl → EckartYoung.
5. Заменить внутренние Hagi-импорты Flywheel на Mathlib после
   лендинга (строки §2).
