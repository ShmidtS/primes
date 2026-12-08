# PROPOSAL 7 — сертифицированный прогрев выросшего блока через `_certified_finite_step` (семантика HOLD) вместо простого Adam

> Назначение: чтобы каждый шаг прогрева был сертифицированным, что делает train-objective ≤ fOld доказанным при любом вердикте гейта.
> Источник истины: код HAGI_v2 (hagi/unified.py, hagi/lm.py) и доказательства модуля `Hagi/Theory/FunctionPreservingGrowth.lean`.

## Постановка

### Контекст

Сейчас (hagi/unified.py:423-436): после `m.grow()` новый блок
прогревается голым `torch.optim.Adam` (2 эпохи, ≤ ~300
шагов/эпоху, lr 3e-3, ствол заморожен) и сохраняется, если CE на holdout не
ухудшился. Доказано в primes: ЕСЛИ каждый шаг прогрева сертифицирован
(obj убывает на неотрицательную величину снижения), ТО train-objective ≤ fOld
при любом вердикте гейта. Сегодня эта посылка — гипотеза: ничто в прогреве её
не проверяет. В кодовой базе уже есть сертифицированный шаг:
`ByteLM._certified_finite_step` (hagi/lm.py:826-879).

## Формулы и якоря Lean

Контракт кода и якоря Lean

Точный контракт `_certified_finite_step(self, ctx, nxt, lr_scale=1.0,
max_backtracks=12) -> float` (hagi/lm.py:826; строка def):

- Работает только с ЖИВЫМИ параметрами ствола `(emb, W1, b1, W2, b2)`
  (`q` исключено); делает снимок.
- Направление: `−∇ CE(full_logits(ctx)[:, -1, :], nxt)` на этом батче.
- Если `‖d‖² ≤ 1e-24` → вернуть `0.0` (HOLD, параметры не тронуты).
- Размер шага: `eta = lr_scale · 4·A/r2`, `A = ‖d‖²`, `r2` = среднее по
  батчу `range(jvp tangent)²` из одного `torch.autograd.functional.jvp`
  (fallback `1.0`, если JVP бросает исключение или `r2 ≤ 1e-24`).
- Цикл `range(max_backtracks + 1)` = 13 проб: восстановить снимок,
  `θ ← θ + eta·d`, вычислить `logits1`; `upper = finite_displacement_ce_upper(logits0, logits1, nxt)`;
  `drop = −upper`; если `drop > 1e-12` → вернуть `drop` (COMMIT, параметры
  остаются в пробной точке); иначе `eta *= 0.5`.
- После цикла: восстановить снимок, вернуть `0.0` (HOLD, точный откат).
- Вызывающий сегодня: одно место, `hagi/lm.py:999` (цикл дообучения
  байтовой LM, 8 раундов × батчи по 32; оценки НЕ телескопируются через
  батчи). Из `unified.py` не вызывается вовсе.

На чём стоит сертификация (`finite_displacement_ce_upper`,
hagi/lm.py:235-248): лемма log-sum-exp о размахе
`CE(z+d) − CE(z) ≤ ⟨softmax(z) − onehot(y), d⟩ + range(d)²/8`, применённая к
РЕАЛЬНОМУ конечному смещению логитов — линейность по θ не предполагается; JVP
лишь предлагает `eta`.

Якоря Lean (все с аксиомами `[propext, Classical.choice, Quot.sound]`):

- `stepEps` — порог приёмки `1e-12`;
- `CertifiedFiniteStep obj θ θ' drop` — контракт как абстрактный предикат:
  COMMIT (`stepEps < drop ∧ obj θ' ≤ obj θ − drop`) ∨ HOLD (`θ' = θ ∧ drop = 0`);
- `warmup_h1_of_certified_steps` — каждый шаг траектории порождён
  сертифицированным шагом ⇒ h1: `∀ t, obj (θ (t+1)) ≤ obj (θ t) − drop t ∧ 0 ≤ drop t`;
- `warmup_safe_of_certified_steps` — при тождественном старте `obj (θ 0) = fOld` ⇒ `obj (θ n) ≤ fOld` (`warmup_safe`);
- `post_warmup_growth_safe_of_certified_steps` — то же через гейт отката `_maybe_grow`, для ОБОИХ вердиктов (`post_warmup_growth_safe_of_certified`);
- `uncertified_step_not_certified` — ОТРИЦАТЕЛЬНАЯ: обычный шаг, растящий obj, не удовлетворяет контракту ни при каком `drop`;
- `batch_drop_not_global` — ОТРИЦАТЕЛЬНАЯ: шаг, сертифицированный на батчной целевой функции `obj_b` (снижение 1/2), может растить другую целевую функцию `obj` на 1 — по-батчевые снижения не телескопируются на другую функциональную.

Почему абстрактная форма отличается от текста кода: код возвращает float и
мутирует параметры; предикат называет те же два выхода. `obj θ' ≤ obj θ − drop` —
это в точности `CE_after ≤ CE_before − drop`, то есть `drop = −upper` при `upper ≥ CE_after − CE_before`.

## Ссылки на код

Минимальный diff на Python (в `hagi/unified.py::_maybe_grow`)

Механизм скопирован из `_certified_finite_step`; полная замена цикла Adam в
unified.py:423-433 (ещё не запускался — предложение):

```python
from hagi.lm import finite_displacement_ce_upper

def _certified_block_step(m, blk, Xo, yo, eta0, max_backtracks=12):
    """_certified_finite_step mechanism on the NEW block only (trunk
    frozen), certified on the fixed objective CE(Xo, yo). Returns the
    certified drop (> 1e-12 = COMMIT) or 0.0 (HOLD, exact rollback)."""
    import torch as t
    params = [blk["W1"], blk["b1"], blk["Wo"]]
    snap = [q.detach().clone() for q in params]
    with t.no_grad():
        z0 = m.logits(Xo).detach()
    g = t.autograd.grad(t.nn.functional.cross_entropy(m.logits(Xo), yo), params)
    direction = [gi.detach() for gi in g]
    A = float(sum(d.square().sum() for d in direction))
    if A <= 1e-24:
        return 0.0                                   # HOLD
    eta = eta0
    for _ in range(max_backtracks + 1):
        with t.no_grad():
            for q, old in zip(params, snap):
                q.copy_(old)
            for q, d in zip(params, direction):
                q.add_(eta * d)
            z1 = m.logits(Xo).detach()
        drop = -float(finite_displacement_ce_upper(z0, z1, yo))
        if drop > 1e-12:
            return drop                              # COMMIT
        eta *= 0.5
    with t.no_grad():
        for q, old in zip(params, snap):
            q.copy_(old)
    return 0.0                                       # HOLD
```

Вызывающий код вместо `opt = ...; for _ in range(2): ...`:

```python
    # Xo, yo = batch(_np.arange(m.k, min(cut, m.k + 2048)))   # FIXED objective
    # ledger, holds, eta0 = {"commits": 0, "total_drop": 0.0}, 0, 3e-3
    # for _ in range(600):
    #     d = _certified_block_step(m, blk, Xo, yo, eta0)
    #     holds = holds + 1 if d == 0.0 else 0
    #     if d == 0.0 and holds >= 2: break
    #     ledger["commits"] += d > 0.0; ledger["total_drop"] += d
```

Требуемые свойства, каждое соответствует посылке теоремы:

1. `z0 = m.logits(Xo).detach()` до пробного хода; `z1` после.
2. `upper = finite_displacement_ce_upper(z0, z1, yo)` (импорт из
   `hagi.lm`); `drop = -upper`.
3. `drop > 1e-12` → COMMIT (оставить пробную точку, вернуть `drop`); иначе
   `eta *= 0.5`; после 13 проб восстановить `snap` и вернуть `0.0`.
4. Предложение `eta`: вариант с JVP требует функциональной
   `logits_from_block_params`, которой сегодня НЕТ
   (`_rope_logits_from_params` покрывает только параметры ствола, lm.py:806-824);
   diff стартует с `eta0 = 3e-3` и полагается на backtracking
   (13 проб = множитель вплоть до 1/4096).
5. **Целевая функция**: `(Xo, yo)` должны быть ОДНИМ ФИКСИРОВАННЫМ обучающим
   набором батчей на весь прогрев — например, первые 2048 окон из 90 %
   обучающего разреза (детерминированные позиции, не `rng.choice`). Батчи,
   выбираемые на каждом шаге из разных мини-батчей, дают по-батчевые
   сертификаты, которые НЕ телескопируются (`batch_drop_not_global`; сам код
   говорит об этом в lm.py:1002-1005).
   Батчи, переразыгрываемые на каждом шаге через `rng.choice` — как в текущем
   цикле, — этому НЕ удовлетворяют.
6. **Цикл**: заменить цикл Adam на 2 эпохи до N сертифицированных шагов
   (предлагается N = 600, текущая граница); останавливаться раньше, если шаг
   HOLD дважды подряд (вдоль −∇ прогресс невозможен). Вернуть ledger
   `{"steps", "commits", "total_drop", "obj_start", "obj_end"}`.
7. **Гейт без изменений**: сохранить `after > before → m.blocks.pop()` (holdout).
   Теорема — о train-objective; гейт holdout остаётся измеренным,
   недоказанным фильтром сверху.

При 1–7 выполненный прогрев — в буквальном смысле траектория
`CertifiedFiniteStep` с `obj = CE(Xo, yo)`, `θ` = параметры блока, `n` = число
шагов; `h0` выполняется, потому что `Wo = 0` на шаге 0 делает блок
тождеством (якоря `function_preserving_growth`,
`lmLogits_grow_identity`), так что `obj (θ 0) = fOld` на ЛЮБОМ батче.

### Что это даёт (и во что обходится)

Даёт:

- obj ≤ fOld теперь СЕРТИФИЦИРОВАНО, а не гипотетично: `warmup_safe`
  + `warmup_h1_of_certified_steps` на выполненном цикле, для
  каждого вердикта гейта holdout.
- Настоящая семантика HOLD: шаг, который нельзя сертифицировать, оставляет
  параметры ровно там, где они были (восстановление снимка) — никакого молчаливого
  подъёма, какой возможен у простого Adam.
- Снижение в ledger: прогрев отчитывается сертифицированными снижениями
  (сумма ≥ 0), которые потребляет телескоп.

Стоимость (структурная, НЕ измерена — см. границы):

- На пробу: один forward по `(Xo, yo)` для `z1`, один для `z0` на шаг
  (переиспользуется между пробами), плюс `finite_displacement_ce_upper` (один
  softmax, поэлементно). При предложении `eta` через JVP: один лишний JVP
  на шаг (`torch.autograd.functional.jvp`) — JVP лишь эвристика размера шага;
  одного backtracking достаточно для корректности, так что JVP можно
  пропустить ценой большего числа проб с делением.
- Целевая функция должна быть фиксированной `(Xo, yo)` на каждом шаге;
  больший фиксированный набор стоит пропорционально больше forward-вычислений
  на шаг.

### Критерий проверки

На каждом шаге прогрева логировать `real_drop = obj_before − obj_after`
(перевычисленное в float64 на `(Xo, yo)`) рядом с возвращённым `drop`.
Принимать перенос iff:

- `real_drop ≥ drop − 1e-6` на КАЖДОМ шаге полного прогона;
- шаги HOLD оставляют параметры бит-в-бит теми же (`torch.equal` до/после);
- `obj_end ≤ obj_start` для всего прогрева при каждом вызове `_maybe_grow`
  (train objective), независимо от вердикта holdout;
- распределение вердиктов holdout и частота роста сообщаются (ожидается сдвиг —
  сообщить, без целевого значения).

## Границы

- (1) Корректность в float: лемма о размахе — точная арифметика; код
  вычисляет её в float32. Проверка корректности во время выполнения — цикл
  (e), ровно как для существующего `_certified_finite_step`.
- (2) Предложение `eta`: путь через JVP требует функциональной логиты-по-параметрам-блока;
  сегодня её нет, diff fallback-ит к backtracking от
  фиксированного начального `eta`. Теореме это безразлично (она читает только
  выходы COMMIT/HOLD).
- (3) Одна целевая функция: сертификат — только на `CE(Xo, yo)`. Никаких
  утверждений о полном обучающем распределении, holdout или других батчах
  (`batch_drop_not_global`). Сам fOld — та же целевая функция на шаге 0.
- (4) Рост ФУНКЦИИ после шага 0 не сохраняется (вердикт прежний):
  теорема оценивает train-objective, а не расстояние между функциями.
- (5) Гейт holdout остаётся измеренной веткой — ACCEPT не теорема.
- (6) Простой Adam часто спускается быстрее по астрономическому времени, чем
  сертифицированный шаг; предложение меняет скорость на обязательство
  доказательства. Достаточно ли часто происходит рост при сертифицированных
  шагах — ЭМПИРИЧЕСКИЙ вопрос для агента HAGI_v2 (проверка (e)).
- (7) Якоря заморожены в primes; перепроверить перед переносом.

## Статус и условия повторного одобрения

В коде (LIVE).
