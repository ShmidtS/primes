# PROPOSAL 29d — строки второй ступени по счёту Фишера для каждой матрицы (не только emb)

> Назначение: распространить отбор строк второй ступени по Фишеру с emb на все двумерные веса.
> Источник истины: код (forward_seq с capture) и доказательства модуля Hagi/Probability/FisherRowScore.lean.

## Постановка

Обобщает 29c (только emb, в коде a1a3c53/1984f43) на все двумерные веса. В коде
уже есть нужное: `forward_seq(…, capture)` записывает вход каждой
матрицы (`capture[id(W)]`).

## Формулы и якоря Lean

Теория (`Hagi/Probability/FisherRowScore.lean`)

- `rowFisherScore X e = (1/B)·Σ_b (e·x_b)²` — цена CE строки ошибки — это
  средний квадрат вызванной ею ошибки выхода, а не `‖e‖²`.
- `rowFisherScore_eq_zero`: ошибка вдоль направления, которое батч никогда не
  возбуждает, бесплатна.
- `rowFisherScore_diag`: для некоррелированных входов это `Σ_j G_jj·e_j²`.
- При `c i := rowFisherScore X e_i` утверждение `ResidualVQ.topk_residual_is_optimal`
  применимо дословно: top-k по `c` — точный оптимум для этого скора.
- emb — диагональный частный случай (`G_jj = p_j(1 − p_j)`, `ceShift`).

## Измерения

Измерено (`scripts/ab_fisher_rows.py`, 60 шагов, игрушечный домен, равные байты):

| область | k | CE по ‖res‖² | CE по Фишеру | выигрыш |
| --- | --- | --- | --- | --- |
| внутренние матрицы (24×24 каждая) | 8 | 2.4801 | 2.4451 | **−0.035 nat** |
| внутренние матрицы | 4 | 2.5020 | 2.4819 | **−0.020 nat** |
| внутренние матрицы (= все строки) | 32 | 2.3194 | 2.3194 | 0 (выбор не имеет значения) |
| emb (29c, живая книга) | 32 | — | — | −0.55 nat |

Выигрыш меньше, чем для emb, потому что внутренние матрицы имеют ширину 24
строки, а их входы RMS-нормализованы (G ≈ I); выигрыш растёт с шириной и с
анизотропией входа.

## Ссылки на код

Патч (время экспорта, нейтрально для траектории):

```python
def quantize_model(model, bits=4, use_had=True, row_score=None, inputs=None):
    ...  # after par, Q for matrix `name`:
    if STAGE2_ALL and inputs is not None and name in inputs and STAGE2_ROWS.get(name, 0) > 0:
        R = W - dequant_per_row(par, Q); X = inputs[name]                    # (N, in) float64
        contrib = ((R @ X.T) ** 2).mean(1)                                   # rowFisherScore
        idx = np.argsort(-contrib)[:STAGE2_ROWS[name]]                        # top-k by c
        ...  # same stage-two code as emb
# caller: cap = {}; model.forward_seq(x_batch, capture=cap); inputs = {n: cap[id(p)] for n, p in named params}
```

По умолчанию выключено, пока код-агент не измерит на своих доменах; число
строк на матрицу приходит из развёртки в стиле `choose_emb_rows2` (`sweep_ge_argmin`).

### Тест

```python
def test_fisher_rows_beat_norm_at_equal_bytes_internal():
    assert bytes_fisher == bytes_norm
    assert ce_fisher < ce_norm            # measured −0.035 nat at k = 8
```

## Статус и условия повторного одобрения

В коде (LIVE, флаг HAGI_STAGE2_ROWS).
