"""Порог видимости якорного гейта (TO-CODE 20ab).

Односторонний радиус Бернстайна запаса на шум:
    radius(n) = sqrt(2*sig2*L/n) + b*L/n,   L = ln(m/delta)  (Бонферрони по m доменам).
Якорный гейт видит дрейф только если drift > radius(n).  Вместе с доказанным
храповиком (RepairLoop.ratchet_drift_le): дрейф накапливается по <= tau за приём,
значит число приёмов, за которое он пройдёт невидимым от 0 до radius(n), равно
ceil(radius(n)/tau) - 1 (RepairLoop.anchor_gate_not_before с A := radius(n)).

Запуск:  python scripts/anchor_blind_radius.py
"""
import math

DELTA = 0.05          # ANCHOR_ALPHA
M_BONF = 16           # WORST_GATE_BONF
N_WINDOWS = 117       # ~32768 окон / ~280 доменов (docstring _anchor_exceeds)
TOL = 0.25            # допуск WORST_TOL_ROLLBACK


def radius(sig2: float, b: float, n: int, m: int = M_BONF, delta: float = DELTA) -> float:
    """Односторонний радиус Бернстайна при n окнах."""
    L = math.log(m / delta)
    return math.sqrt(2 * sig2 * L / n) + b * L / n


def min_windows(sig2: float, b: float, tol: float = TOL) -> int:
    """Минимальное n, при котором radius(n) <= tol."""
    n = 1
    while radius(sig2, b, n) > tol:
        n += 1
    return n


def invisible_admissions(r: float, tau: float) -> int:
    """Число приёмов, за которое дрейф доходит до r невидимым (ratchet_drift_le)."""
    return max(0, math.ceil(r / tau) - 1)


CASES = {  # имя: (дисперсия, диапазон b) — оценки шума окна
    "unpaired sigma=1.6 b=6": (1.6 ** 2, 6.0),
    "unpaired sigma=1.6 b=24.5": (1.6 ** 2, 24.5),
    "paired sigma=0.5 b=4 (clipped 2c=4)": (0.5 ** 2, 4.0),
}


def main() -> None:
    print(f"L = ln({M_BONF}/{DELTA}) = {math.log(M_BONF / DELTA):.3f}; n = {N_WINDOWS}; tol = {TOL}")
    for name, (sig2, b) in CASES.items():
        r = radius(sig2, b, N_WINDOWS)
        print(f"{name}: radius({N_WINDOWS}) = {r:.3f}; radius<=tol needs n >= {min_windows(sig2, b)}; "
              f"invisible admissions at tau=0.25: {invisible_admissions(r, 0.25)}")


def bonferroni_factor(sig2: float, b: float, n: int, m_fixed: int = M_BONF, m_real: int = 1546,
                      delta: float = DELTA) -> tuple[float, float, float]:
    """Радиус при зафиксированной поправке (m_fixed) против требуемой (m_real).

    Возвращает (r_fixed, r_real, ratio = r_real / r_fixed); по
    RepairLoop.radius_mono_bonferroni радиус монотонен по L, значит ratio >= 1.
    """
    L_fixed = math.log(m_fixed / delta)
    L_real = math.log(m_real / delta)
    r_fixed = math.sqrt(2 * sig2 * L_fixed / n) + b * L_fixed / n
    r_real = math.sqrt(2 * sig2 * L_real / n) + b * L_real / n
    return r_fixed, r_real, r_real / r_fixed


def _bonferroni_report(n: int = N_WINDOWS) -> None:
    print(f"Bonferroni fixed at m={M_BONF} vs real m=1546, n={n}:")
    for name, (sig2, b) in CASES.items():
        rf, rr, k = bonferroni_factor(sig2, b, n)
        print(f"  {name}: radius fixed={rf:.3f} required={rr:.3f} ratio={k:.2f}")


if __name__ == "__main__":
    main()
    _bonferroni_report()
