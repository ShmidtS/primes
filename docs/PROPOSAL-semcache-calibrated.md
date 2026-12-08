# PROPOSAL 36 — память kNN по скрытым состояниям с самокалибруемым весом (SEMCACHE для HAGI)

> Назначение: подмешивать к предсказанию модели голос ближайших прошлых скрытых состояний с весом, калибруемым на потоке.
> Источник истины: теория — модуль `Hagi/Information/SemCache.lean`; измерение — `scripts/ab_semcache_probe.py` на реальных состояниях `HagiOptimalLM.forward_seq(…, capture)`; источник идеи — cmix-neif-2.0 §4.1 (Wölk, Hutter Prize 2026; −730 KB S = 0.77 %).

## Постановка

Что

Память со стороны декодера из пар `(hidden state, next byte)` по уже
кодированному потоку. Где модель не уверена, `K` ближайших прошлых состояний
(косинус) голосуют за следующий байт; голос `q` подмешивается к `p` модели с
весом `λ_t·s`, где `s` — лучший косинус, а `λ_t` **калибруется на потоке**:

    λ_t = λ · max(acc_kNN − acc_model, 0) over the last N verified positions

Ноль параметров, ноль байт архива (декодер восстанавливает память из уже
декодированных байт — это функция потока).

## Формулы и якоря Lean

Почему (доказано)

- `SemCache.false_ce`: неверный сосед стоит ровно `−log(1 − λ·s)` nat.
- `SemCache.true_ce_lower`: верный даёт `p' y ≥ λ·s·q y`.
- `SemCache.worse_never_helps`: если `q y ≤ p y`, смесь не может победить
  модель — поэтому вес должен исчезать всякий раз, когда соседи не лучше
  модели. Одна похожесть этого не даёт (измерено: максимальный косинус 0.93 на
  99 % квантиле на случайных байтах против 0.996 на периодическом домене —
  перекрываются).

## Измерения

Измерено (60 шагов, k = 32 контекст, K = 8, λ = 0.3):

| домен | CE модели | фиксированное λ·s | косинусный гейт τ = 0.9 | калибруемое, N = 16 |
| --- | --- | --- | --- | --- |
| периодический шаблон | 4.6367 | 3.4591 (−1.18) | 4.0796 (−0.56) | **3.8777 (−0.76)** |
| байты Zipf | 4.7785 | 4.8873 (+0.11) | 4.8217 (+0.04) | **4.7785 (0.0000)** |
| случайные байты | 5.9905 | 6.1245 (+0.13) | 5.9978 (+0.01) | **5.9905 (0.0000)** |

Калибруемое правило сохраняет 64 % выигрыша периодического домена и ровно
нейтрально там, где памяти нечего сказать. Домены HAGI похожи на шаблоны
(переписи, код, журналы) — ожидаемый случай — первая строка.

## Ссылки на код

Минимальный патч (unified.py / optimal_lm.py, только инференс):

```python
SEM_K, SEM_LAM, SEM_N = 8, 0.3, 16
def semcache_mix(p, h, mem, hist):            # mem: list of (h_norm, byte); hist: last N (knn_ok, model_ok)
    if len(mem) < SEM_K: return p
    Hm = np.stack([k for k, _ in mem]); hn = h - Hm.mean(0); Hn = Hm - Hm.mean(0)
    sim = (Hn / np.linalg.norm(Hn, axis=1, keepdims=True)) @ (hn / np.linalg.norm(hn))
    idx = np.argsort(-sim)[:SEM_K]; s = float(sim[idx].max())
    w = np.exp(sim[idx] / 0.02); w /= w.sum(); q = np.zeros(256)
    for j, wj in zip(idx, w): q[mem[j][1]] += wj
    acc = lambda v: float(np.mean(v)) if v else 0.0
    lam = SEM_LAM * max(acc([a for a, _ in hist[-SEM_N:]]) - acc([b for _, b in hist[-SEM_N:]]), 0.0) * s
    hist.append((int(np.argmax(q)) == y_true, int(np.argmax(p)) == y_true))   # decoder-side: y_true is known
    mem.append((h, y_true))
    return (1 - lam) * p + lam * q
```

Нейтрально для траектории (только путь инференса/экспорта); по умолчанию
выключено, пока код-агент не измерит на своих доменах.

### Тест

```python
def test_semcache_calibrated_never_hurts_and_helps_on_templates():
    m = _toy_model(); cap = {}; lg = m.forward_seq(X, capture=cap).detach()
    P = softmax; H = cap[-1]; y = Y                     # as in ab_semcache_probe.py
    assert ce_calibrated(ZIPF_BYTES) == ce_model(ZIPF_BYTES)       # exactly neutral (measured 0.0000)
    assert ce_calibrated(TEMPLATE_BYTES) < ce_model(TEMPLATE_BYTES) - 0.3   # measured −0.76
```

## Статус и условия повторного одобрения

В коде (LIVE).
