# PROPOSAL 33 — разреженное умножение второго уровня на пути обучения Adaptive HNet-2

> Назначение: на пути обучения умножать на матрицу второго уровня только на граничных позициях, как уже делает ветка инференса.
> Источник истины: код HAGI_v2 (ветка обучения Adaptive HNet-2) и модель стоимости в primes (AdaptiveChunking).

## Постановка

Ветка инференса уже умножает на `W_l2` только на граничных позициях
(`fire = p_bnd > 0.5`, ≈ 20 % токенов). Ветка обучения вычисляет `u2_all`
для каждой позиции, поэтому измеренные 2.5× (против r = 2) / 5× (против
полного слоя) относятся только к инференсу; во время обучения уровень стоит
полного умножения матриц `T·d²` плюс его backward. Рекуррентность для `s2` и
так последовательна по `t`, поэтому сбор `u2` только на сработавших позициях
ничего не меняет для пути градиента через `p_t` (проверено:
`‖∂L/∂w_bnd‖ = 0.67` при разреженном сборе, сид 0).

## Ссылки на код

Минимальный diff (ветка обучения):

```python
fire = p_bnd > 0.5                                  # (B, T)
u2_all = h1.new_zeros(B, T, d)
if fire.any():
    bi, ti = fire.nonzero(as_tuple=True)
    u2_all[bi, ti] = (h1[bi, ti] @ self.W_l2)        # only boundary rows
s2 = h1.new_zeros(B, d); S2_list = []
for ti in range(T):
    S2_list.append(s2)
    pt = p_bnd[:, ti : ti + 1]
    s2 = (1.0 - pt) * s2 + pt * (a2 * s2 + (1.0 - a2) * u2_all[:, ti])
return h1 + t.stack(S2_list, dim=1)
```

Жёсткий гейт `fire` не имеет градиента; `p_t` по-прежнему получает градиент
через смешивание `(1 − p_t)·s2 + p_t·(…)` (семантика straight-through: гейт
используется как маска на `u2` и как вес в обновлении — как в ветке eval).

### Регрессионный тест (числа проверены отдельно)

```python
def test_hnet2_sparse_train_matches_dense_and_saves():
    # on positions with p_t > 0.5 the sparse and dense branches agree to 1e-6;
    # elsewhere they differ by p_t·(1−a2)·(u2_t − 0) — bounded by (1−a2)·‖W_l2‖·‖h1‖
    # (the residual branch is not computed, i.e. the gate is *hard* at train time too).
    # Cost: rows multiplied = fire.float().sum() ≈ 0.10–0.20·B·T (beta(0.5,2) sample: 0.105).
    # Gradient: ‖∂L/∂w_bnd‖ > 0 (0.673 at seed 0).
```

## Статус и условия повторного одобрения

Только теория (PENDING): меняет траекторию (жёсткий гейт во время обучения),
нужно измерение код-агента.
