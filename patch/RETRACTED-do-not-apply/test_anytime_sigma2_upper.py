"""Тесты для patch/anytime_sigma2_upper.py (pytest). Прогон: python -m pytest patch -q"""
# RETRACTED artifact (kept reproducible): the ready diff was removed on retraction; see patch/README.md
import math
import sys
import pathlib

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from anytime_sigma2_upper import sigma2_upper_cs, sigma2_upper_cs_ac, kappa_from_sigma2  # noqa: E402


def test_empty_history_gives_popoviciu_bound():
    assert sigma2_upper_cs([]) == 1.0


def test_upper_bound_is_capped_by_popoviciu():
    assert sigma2_upper_cs([1.0] * 100) == 1.0
    assert sigma2_upper_cs([-1.0] * 100) == 1.0


def test_all_zero_history_is_small_but_positive():
    # без наблюдений ненулевого значения нуль исключить нельзя: граница > 0, но мала
    u = sigma2_upper_cs([0.0] * 500)
    assert 0.0 < u < 0.05


def test_monotone_in_history_length_for_constant_stream():
    # добавление нулей не может увеличить верхнюю грань
    u_prev = math.inf
    for t in (32, 64, 128, 256):
        u = sigma2_upper_cs([1.0] + [0.0] * (t - 1))
        assert u <= u_prev + 1e-12
        u_prev = u


def test_kappa_matches_code_formula():
    lam, c = math.log(1.1), 1.0
    assert abs(kappa_from_sigma2(0.25, lam, c) - lam ** 2 * 0.25 / (2 * (1 - lam * c / 3))) < 1e-15


def test_anytime_coverage_bounded():
    """Anytime-покрытие: доля траекторий, где U_t < σ² хотя бы при одном t,
    не превосходит δ₂ = 2.5 % (измерено <= 0.03 %)."""
    rng = np.random.default_rng(3)
    for p in (0.5, 0.05):
        sig2 = p * (1 - p)
        x = np.where(rng.random((500, 1024)) < p, 1 - p, -p)
        viol = 0
        for row in x:
            hist = []
            bad = False
            for t in range(128, 1025, 128):
                hist = list(row[:t])
                if sigma2_upper_cs(hist) < sig2:
                    bad = True
                    break
            viol += bad
        assert viol / len(x) <= 0.025


def test_old_formula_fails_coverage_on_asymmetric():
    """Регрессия: старая формула кода var·(1+2/√n)+c²/n нарушается на p = 0.05."""
    rng = np.random.default_rng(3)
    p = 0.05
    sig2 = p * (1 - p)
    x = np.where(rng.random((3000, 512)) < p, 1 - p, -p)
    old = np.minimum(x.var(axis=1) * (1 + 2 / math.sqrt(512)) + 1.0 / 512, 1.0)
    assert (old < sig2).mean() > 0.10

def test_lag1_autocorr_estimate():
    rng = np.random.default_rng(1)
    x = np.zeros(4000)
    e = rng.standard_normal(4000)
    for t in range(1, 4000):
        x[t] = 0.8 * x[t - 1] + e[t]
    from anytime_sigma2_upper import _lag1_autocorr
    assert abs(_lag1_autocorr(list(x)) - 0.8) < 0.05


def test_ac_variant_restores_coverage_on_ar1():
    """Эмпирический факт (теоремы нет): на AR(1) ρ = 0.9 с поправкой нарушения
    0 % при ширине ~2× (без поправки 0–1.3 %)."""
    rng = np.random.default_rng(5)
    rho, n, N = 0.9, 512, 150
    e = rng.standard_normal((N, n))
    d = np.zeros((N, n))
    for t in range(1, n):
        d[:, t] = rho * d[:, t - 1] + e[:, t]
    d = np.clip(d / math.sqrt(1 - rho ** 2), -1, 1)
    z = d * d
    sig2 = z.mean()
    viol = 0
    for r in d:
        bad = False
        for t in range(128, n + 1, 128):
            if sigma2_upper_cs_ac(list(r[:t])) < sig2 - 1e-9:
                bad = True
        viol += bad
    assert viol / N <= 0.025

