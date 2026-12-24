"""Prime Information Engine - information geometry of the zeta Gibbs law.

Law: p_beta(n) = n^-beta / zeta(beta) on n >= 1 (beta > 1).  By the Euler product this is the
law of the random integer prod p^K_p with INDEPENDENT geometric exponents, q_p = p^-beta:
    P(K_p = k) = (1 - q_p) q_p^k,     log n = sum_p K_p log p.
Hence every global quantity splits into one local term per prime:
    log Z   = -sum_p log(1 - q_p)
    U       = <log n>     =  sum_p log p / (p^beta - 1)
    S       = sum_p h(q_p),  h(q) = (-q log q - (1-q) log (1-q)) / (1-q)   [geometric entropy]
    I       = Var(log n)  =  sum_p (log p)^2 q_p / (1 - q_p)^2             = (log zeta)''
    C       = beta^2 I.
Each quantity is computed twice - by the Euler product over primes and by mpmath's zeta - and
the two are compared.  The part dropped by cutting the primes at P is bounded analytically:
    sum_{p>P} (log p)^2 p^-beta / (1 - p^-beta)^2  <=  tail_I(P, beta)  (see tail_I).

Research tool.  Numerical, not interval-certified: the cross-check is a consistency test.
Usage: python scripts/prime_information_engine.py [--beta 1.1 2] [--P 100000] [--top 10]
"""
from __future__ import annotations

import argparse
import math

import mpmath as mp

FIRST_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29)


def sieve(limit: int) -> list[int]:
    """Primes up to `limit` (Erathosthenes)."""
    if limit < 2:
        return []
    composite = bytearray(limit + 1)
    for p in range(2, math.isqrt(limit) + 1):
        if not composite[p]:
            composite[p * p:: p] = b"\x01" * ((limit - p * p) // p + 1)
    return [n for n in range(2, limit + 1) if not composite[n]]


def geometric_entropy(q: mp.mpf) -> mp.mpf:
    """Entropy in nats of the geometric law with P(K = k) = (1 - q) q^k, 0 < q < 1."""
    return (-q * mp.log(q) - (1 - q) * mp.log(1 - q)) / (1 - q)


def local_terms(beta: mp.mpf, primes: list[int]) -> dict:
    """Per-prime contributions of `log Z`, `U`, `S`, `I` for the primes in the list."""
    b = mp.mpf(beta)
    lz = [-(q := mp.mpf(p) ** (-b), mp.log(1 - q))[1] for p in primes]
    u = [mp.log(p) / (mp.mpf(p) ** b - 1) for p in primes]
    s = [geometric_entropy(mp.mpf(p) ** (-b)) for p in primes]
    info = [(mp.log(p) ** 2) * mp.mpf(p) ** (-b) / (1 - mp.mpf(p) ** (-b)) ** 2 for p in primes]
    return {"lz": lz, "U": u, "S": s, "I": info}


def tail_I(P: int, beta: mp.mpf) -> mp.mpf:
    """Upper bound of the Fisher information carried by primes > P.

    For p > P: (1 - p^-beta)^-2 <= (1 - 2^-beta)^-2, and primes are a subset of integers, so the
    dropped part is at most (1 - 2^-beta)^-2 * sum_{n > P} (log n)^2 n^-beta.  The summand
    f(x) = (log x)^2 x^-beta DECREASES only from x >= exp(2 / beta) on:
        f'(x) = x^(-beta-1) log x (2 - beta log x),
    so the integral comparison needs P >= exp(2 / beta) (e.g. P >= 7 at beta = 1.05, P >= 4 at
    1.5, P >= 3 at beta >= 2).  With that:
        integral_P^inf f = P^(1-beta) [ (log P)^2 / (b-1) + 2 log P / (b-1)^2 + 2 / (b-1)^3 ].
    Raises if P is below the decreasing range: the bound would then be invalid.
    NOT covered here: explicit tail bounds for S, U and log Z - the script reports them from
    the Euler product only, without a certified remainder.
    """
    b = mp.mpf(beta)
    if mp.log(P) * b < 2:
        raise ValueError(f"tail_I: P={P} is below exp(2/beta)={mp.nstr(mp.e ** (2 / b), 4)}; "
                         "f(x)=(log x)^2 x^-beta is not decreasing on [P, inf)")
    lp = mp.log(P)
    d = b - 1
    integral = mp.mpf(P) ** (1 - b) * (lp**2 / d + 2 * lp / d**2 + 2 / d**3)
    return integral / (1 - mp.mpf(2) ** (-b)) ** 2


def engine(beta: float, P: int) -> dict:
    """All quantities at `beta` with primes up to `P`, plus the independent zeta-based values."""
    mp.mp.dps = 40
    b = mp.mpf(beta)
    primes = sieve(P)
    t = local_terms(b, primes)
    lz_euler = mp.fsum(t["lz"])
    u_euler = mp.fsum(t["U"])
    i_euler = mp.fsum(t["I"])
    z = mp.zeta(b)
    lz_zeta = mp.log(z)
    u_zeta = -mp.diff(lambda x: mp.log(mp.zeta(x)), b)
    i_zeta = mp.diff(lambda x: mp.log(mp.zeta(x)), b, 2)
    top = local_terms(b, list(FIRST_PRIMES))["I"]
    return {
        "beta": b,
        "logZ": (lz_euler, lz_zeta),
        "U": (u_euler, u_zeta),
        "S": mp.fsum(t["S"]),
        "I": (i_euler, i_zeta),
        "C": b**2 * i_zeta,
        "share_first10": mp.fsum(top) / i_zeta,
        "top": sorted(zip(primes, t["I"]), key=lambda kv: -kv[1])[: len(FIRST_PRIMES)],
        # The bound is valid only for P >= exp(2/beta); report it as unavailable otherwise.
        "tail_I": tail_I(P, b) if mp.log(P) * b >= 2 else None,
        "tail_rel": (tail_I(P, b) / i_zeta) if mp.log(P) * b >= 2 else None,
    }


def _fmt(x: mp.mpf, w: int = 10) -> str:
    return mp.nstr(x, w)


def report(betas: list[float], P: int, top: int) -> None:
    print(f"Prime Information Engine  (primes <= {P:,}; mpmath {mp.__version__}; not interval-certified)")
    print("beta    logZ(E)   logZ(z)     U(E)     U(z)      S       I(E)      I(z)      C      "
          "first10%   tail(I)   tail/I   (tail: bound valid only for P >= exp(2/beta); "
          "S, U, logZ have no certified remainder)")
    for beta in betas:
        r = engine(beta, P)
        print(f"{beta:<6} {_fmt(r['logZ'][0])} {_fmt(r['logZ'][1])} {_fmt(r['U'][0])} {_fmt(r['U'][1])} "
              f"{_fmt(r['S'])} {_fmt(r['I'][0])} {_fmt(r['I'][1])} {_fmt(r['C'])} "
              f"{100 * float(r['share_first10']):7.2f}%  {_fmt(r['tail_I'], 3)}  {_fmt(r['tail_rel'], 3)}")
    print("  (E) = Euler product over primes <= P;  (z) = mpmath zeta;  U = <log n>;  "
          "S in nats;  I = Var(log n) = (log zeta)'';  C = beta^2 I")
    r = engine(betas[len(betas) // 2], P)
    print(f"\nTop-{top} primes by Fisher contribution at beta = {betas[len(betas) // 2]}:")
    for p, v in r["top"][:top]:
        print(f"  p = {p:<4} I_p = {_fmt(v, 8)}   share = {100 * float(v / r['I'][1]):6.2f}%")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--beta", nargs="+", type=float, default=[1.05, 1.1, 1.2, 1.5, 2.0, 3.0, 5.0])
    ap.add_argument("--P", type=int, default=100_000)
    ap.add_argument("--top", type=int, default=10)
    a = ap.parse_args()
    report(a.beta, a.P, a.top)
