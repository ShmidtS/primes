"""Anytime-верхняя confidence sequence для σ² ограниченной величины d ∈ [−c, c].

Замена `_s2 = var(hist)·(1 + 2/√n) + c²/n` в anytime-стопе `optimal_lm.py:1496`.

Обоснование (Lean, C:\\primes, CI PASS):
  * Hagi.Probability.mgf_chord_bound_neg  — E e^{−λZ} ≤ 1 − m·(1 − e^{−λB})/B,
    Z = d² ∈ [0, B], B = c², m = E Z = σ²;
  * Hagi.Probability.ville_upper_mean_premise — процесс
    X_t = −λ·Z_t + log(1 − m·h⁻) есть супермартингал при любой истории;
  * Hagi.Probability.DiscreteVilleConditional.ville_conditional_log —
    P(∃t: m > U_t(λ)) ≤ δ для всех t одновременно;
  * Hagi.Probability.DiscreteVilleConditional.ville_stop_on_good —
    δ обязан быть разделён между порогом и оценкой дисперсии.

Формула (один узел λ):  U_t = (1 − exp(−(λ·S_t + ln(1/δ'))/t)) / h⁻,
  S_t = Σ Z_i, h⁻ = (1 − e^{−λB})/B, δ' = δ₂·w_k.
Mixture: U_t = min по сетке λ (union bound, веса w_k = 1/K, Σ w_k = 1).
Число узлов K = 12 подобрано: при фиксированном δ₂ меньшее K даёт больший вес на узел
и меньший штраф ln(1/(w_k·δ₂)) — граница УЖЕ. 36 узлов давали 1.31/1.92/3.68 (U/σ² при
p = 0.5/0.05/0.01, n = 512), 12 узлов дают 1.28/1.85/3.45; anytime-покрытие сохраняется
(наихудшее 0.1 % нарушений при p = 0.01 против бюджета 2.5 %; 3 сида × 400 траекторий).

Числа (scripts/ab_mixcs.py): anytime-нарушения ≤ 0.03 % при δ₂ = 2.5 %;
старая формула: нарушения 9–43 % (не убывают с n) на асимметричных разностях.
"""
from __future__ import annotations

import math


def sigma2_upper_cs(hist, delta2: float = 0.025, c: float = 1.0, n_grid: int = 12,
                    lam_lo: float = 2e-3, lam_hi: float = 30.0) -> float:
    """Anytime-верхняя грань для E[d²] по истории `hist` (d_i ∈ [−c, c]).

    P(∃t: σ² > sigma2_upper_cs(hist[:t])) ≤ delta2 — для любой последовательности
    шагов, при условии, что d_i = clip(разность с нулевым средним при H₀).
    """
    t = len(hist)
    if t == 0:
        return c * c
    B = c * c
    S = sum(float(x) * float(x) for x in hist)
    w = 1.0 / n_grid
    L = math.log(1.0 / (w * delta2))
    r = lam_hi / lam_lo
    best = B
    for k in range(n_grid):
        lam = lam_lo * r ** (k / (n_grid - 1)) if n_grid > 1 else lam_lo
        hm = -math.expm1(-lam * B)
        U = (1.0 - math.exp(-(lam * S + L) / t)) / hm * B
        best = min(best, U)
        if U <= 0.0:
            return 0.0
    return min(best, B)


def _lag1_autocorr(hist) -> float:
    x = [float(v) for v in hist]
    n = len(x)
    if n < 8:
        return 0.0
    m = sum(x) / n
    num = sum((x[i] - m) * (i and (x[i - 1] - m) or 0.0) for i in range(1, n))
    den = sum((v - m) * (v - m) for v in x)
    if den <= 0.0:
        return 0.0
    return num / den


def sigma2_upper_cs_ac(hist, delta2: float = 0.025, c: float = 1.0) -> float:
    """Та же граница с поправкой на автокорреляцию окон: t → t_eff = t(1−|ρ̂|)/(1+|ρ̂|).

    ВНИМАНИЕ: эмпирическая поправка, ТЕОРЕМЫ НЕТ. На AR(1)-потоке окон с ρ = 0.9
    без поправки anytime-покрытие нарушается в 0–1.3 % траекторий, при ρ = 0.99 —
    в 1.7–4 % (бюджет 2.5 %). С поправкой: 0 % нарушений, ширина ~2×.
    Использовать только при сильной автокорреляции окон (|ρ| > 0.9).
    """
    t = len(hist)
    if t == 0:
        return c * c
    rho = min(abs(_lag1_autocorr(hist)), 0.999)
    t_eff = max(1.0, t * (1.0 - rho) / (1.0 + rho))
    B = c * c
    S = sum(float(x) * float(x) for x in hist)
    w = 1.0 / 12
    L = math.log(1.0 / (w * delta2))
    best = B
    for k in range(12):
        lam = 2e-3 * (30.0 / 2e-3) ** (k / 11)
        hm = -math.expm1(-lam * B)
        U = (1.0 - math.exp(-(lam * S + L) / t_eff)) / hm * B
        best = min(best, U)
        if U <= 0.0:
            return 0.0
    return min(best, B)


def kappa_from_sigma2(sig2: float, lam: float, c: float = 1.0) -> float:
    """ψ-Бернстайн κ для верхней грани σ² (формула кода, строка 1498)."""
    return lam * lam * sig2 / (2.0 * (1.0 - lam * c / 3.0))
