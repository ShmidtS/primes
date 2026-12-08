# PROPOSAL 29c — отбор строк emb для второй ступени по Фишеру

> Назначение: ранжировать строки emb для второй ступени квантования по частоте токена, умноженной на квадрат нормы остатка.
> Источник истины: код (quantize_model, commit 1b55ac4) и доказательства модуля ResidualVQ.

## Постановка

Изменение: в `quantize_model` (hagi/models/optimal_lm.py, commit 1b55ac4) ранжировать
строки emb для второй ступени по `p_i·‖res_i‖²` вместо `‖res_i‖²`, где `p_i` —
частота токена в обучающих данных. Те же байты, тот же путь кода, тот же
квантователь второй ступени — меняется только скор.

## Формулы и якоря Lean

Почему (доказано в primes, `Hagi/Budget/ResidualVQ.lean`)

- `topk_residual_is_optimal`: для любой неотрицательной построчной оценки `c`
  выбор top-k по `c` максимизирует удалённый скор среди всех множеств из ≤ k
  строк. Значит, вопрос только в том, *какой* скор является loss.
- `ceShift`, `hasDerivAt_ceShift_zero`: сдвиг CE от возмущения одного логита
  равен `log(p·e^d + 1 − p) − q·d`, наклон `p − q`; при усреднении по меткам
  первый порядок исчезает, и остаётся слагаемое Фишера `½·p·(1 − p)·d²`.
  Строка, которую модель редко предсказывает, не может купить CE при любой
  норме остатка.
- Измерено (`scripts/ab_rows2_kstar.py`, 60 шагов, игрушечный домен, реальный
  путь кода EMB_ROWS2): corr(ΔCE на блок, Σ‖res‖²) = 0.008 — скор по норме
  оптимален по MSE, но слеп к CE.

## Измерения

A/B при равных байтах (измерено, тот же скрипт):

| k | CE, скор ‖res‖² (код) | CE, скор p·‖res‖² | выигрыш | пересечение |
| --- | --- | --- | --- | --- |
| 32 | 2.9123 | 2.6509 | −0.2614 nat | 9/32 |
| 64 | 2.7319 | 2.6559 | −0.0760 | 32/64 |
| 128 | 2.6809 | 2.6560 | −0.0249 | 70/128 |

Опорные точки: k = 0 → 3.0326; k = 256 (все строки, скор по норме) → 2.6472.
**32 строки со скором Фишера (320 B) достигают того же, что 256 строк со
скором по норме (2560 B): в 8× меньше байт второй ступени при том же CE
экспорта.**

## Ссылки на код

Патч:

```python
# hagi/models/optimal_lm.py
EMB_FISHER = int(os.environ.get("HAGI_EMB_FISHER", "0"))  # 1 = rank emb rows by token_freq·‖res‖²

def quantize_model(model, bits=4, use_had=True, token_freq=None):
    ...
        if name == "emb" and EMB_ROWS2 > 0:
            res = W - dequant_per_row(par, Q); contrib = (res.astype(np.float64) ** 2).sum(axis=1)
            if EMB_FISHER and token_freq is not None:  # CE buys only rows the model predicts
                contrib = contrib * token_freq[:W.shape[0]]
            rows2 = np.argsort(-contrib)[:min(EMB_ROWS2, W.shape[0])]
    ...
# caller: token_freq = np.bincount(np.frombuffer(data, np.uint8), minlength=256) / len(data)
```

Нейтрально для траектории (только время экспорта); по умолчанию выключено,
пока код-агент не измерит на своём домене.

### Тест

```python
def test_emb_rows2_fisher_beats_norm_at_equal_bytes():
    m = _toy_model(); x, y = _heldout(); emb = m.emb.detach().clone(); FREQ = _token_freq()
    OM.EMB_ROWS2 = 32
    OM.EMB_FISHER = 0; qA, nA = OM.quantize_model(m, bits=2, use_had=False, token_freq=FREQ)
    OM.EMB_FISHER = 1; qB, nB = OM.quantize_model(m, bits=2, use_had=False, token_freq=FREQ)
    OM.EMB_FISHER = 0; OM.EMB_ROWS2 = 0
    assert nA == nB, "score must not change bytes"          # same export size
    OM.dequantize_into(m, qA); cA = ce(m, x, y); m.emb.data.copy_(emb)
    OM.dequantize_into(m, qB); cB = ce(m, x, y); m.emb.data.copy_(emb)
    assert cB < cA, f"Fisher score did not lower CE: {cB:.4f} vs {cA:.4f}"  # measured −0.26 nat
```
Заметьте: MSE деквантованного emb со скором Фишера может быть *хуже* —
целевая функция CE, а не MSE весов; поэтому тест должен утверждать именно CE.

## Статус и условия повторного одобрения

В коде (LIVE).
