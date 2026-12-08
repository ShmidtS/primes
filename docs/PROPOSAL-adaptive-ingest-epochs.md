# PROPOSAL 19 — адаптивные эпохи инджеста: остановка по правилу предельного забывания

> Назначение: заменить фиксированное число эпох на правило остановки для каждого инджеста.
> Источник истины: код (neuro_symbolic_cycle.py) и доказательства модуля `Hagi/Learning/EpochTradeoff.lean`.

## Постановка

**Алгоритм меняется: ДА — `CYCLE_EPOCHS` становится правилом остановки для каждого инджеста.**

`neuro_symbolic_cycle.py` (ec80163) фиксирует `CYCLE_EPOCHS = 4` по измерению
на 3 доменах (2 → 4 эпохи: тот же прирост на новом, вдвое меньший loss на
старых, +68% времени). Оптимум зависит от домена: домен, почти не тревожащий
старые, должен брать меньше эпох; разрушительный — больше.

## Формулы и якоря Lean

- `objective E = cost E + lam·oldReg E`, `cost E = c₀ + E·c₁`,
  `oldReg E = R₀(1 − ρ)^E`.
- `objective_delta`: выигрыш эпохи `E + 1` равен
  `lam·R₀·ρ·(1 − ρ)^E − c₁`.
- `objective_delta_mono`: выигрыш не возрастает (выпуклая целевая функция).
- `stop_condition`: первое `E`, при котором `lam·R₀·ρ·(1 −ρ)^E ≤ c₁`, глобально
  оптимально.

## Измерения

- Измерено: `c₁ = 137 s`, `c₀ = 129 s`; забывание 0.183 → 0.097 за
  2 эпохи ⇒ `R₀(1 − ρ)² / R₀ = 0.53`, `(1 − ρ)² ≈ 0.53`, `ρ ≈ 0.27`.

## Ссылки на код

Минимальный diff (эскиз):

```python
# in the ingest loop, per epoch e:
#   d_old = mean tail CE of old domains after epoch e  (already computed for the gate)
#   R_e = max(0, d_old - d_old_before_ingest)           # residual forgetting
#   gain = LAM * R_e * RHO - C1                         # marginal value of next epoch
#   if gain <= 0 or e >= CYCLE_EPOCHS_MAX: break
# LAM: nat-equivalent weight of one nat of forgetting (suggested 400 s/nat, i.e.
# 1 nat ≈ 3 epochs), RHO = 0.27, C1 = 137 s measured on the box.
```

Все величины, кроме `LAM`, измерены на стенде; `LAM` — единственная
политическая константа (компромисс между временем и забыванием).

## Статус и условия повторного одобрения

Только теория (PENDING); для перехода к коду нужна оценка весового коэффициента на домене код-агента.
