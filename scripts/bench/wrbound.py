"""Benches семейства `wrbound` (перенесены без изменений из scripts/bench_bridge.py)."""
from fractions import Fraction as F
from bench._common import (
    RD_EPS,
    RD_ETA,
    RD_H,
    RD_NPAR,
    RD_STEPS,
    corpus_abort,
    rd_forward,
    rd_init,
    rd_load_dataset,
    rd_mse,
    rd_snap
)


WR_DELTA = 0.05

def wrbound_run(ledger_path, steps=RD_STEPS):
    import math
    pts = rd_load_dataset(ledger_path)
    if len(pts) < 185:
        corpus_abort(
            f"expected 185+ real points, got {len(pts)}",
            hint="wrbound, N=185 pinned")
    pts = pts[:185]                       # N = 185 pinned
    N, k = len(pts), 37
    train = [(x, y) for i, (_, x, y) in enumerate(pts) if i % 5 != 4]
    hold = [(x, y) for i, (_, x, y) in enumerate(pts) if i % 5 == 4]
    assert len(hold) == k
    cfix = max(sum((abs(v) for v in x), F(0))
               for _, x, _ in pts) + RD_EPS
    # same certified trunk loop as real-data 
    p = rd_init()
    for t in range(steps):
        obj = rd_mse(p, train, cfix)
        gfd = []
        for j in range(RD_NPAR):
            q = list(p)
            q[j] = q[j] + RD_H
            gfd.append((rd_mse(q, train, cfix) - obj) / RD_H)
        cand = [rd_snap(p[j] - RD_ETA * gfd[j])
                for j in range(RD_NPAR)]
        if obj - rd_mse(cand, train, cfix) > 0:
            p = cand
    # per-point losses of the FIXED final model, normalized
    ls = [(rd_forward(p, x, cfix) - y) ** 2 for _, x, y in pts]
    L = max(ls)
    u = [l / L for l in ls]
    mu = sum(u, F(0)) / F(N)
    s2 = sum(((ui - mu) ** 2 for ui in u), F(0)) / F(N)
    fpc = (2 * N - k) / N                  # exact Fraction
    vden = float(s2) * float(fpc)          # sigma^2*(2N-k)/N
    # bisection: eps_* = smallest eps with bound <= delta
    def bis(bound):
        lo, hi = 0.0, 1.0
        for _ in range(200):
            mid = (lo + hi) / 2
            if bound(mid) <= WR_DELTA:
                hi = mid
            else:
                lo = mid
        return hi
    eps_hoe = bis(lambda e: 2 * math.exp(-2 * k * e * e))
    eps_wr = bis(lambda e: 2 * math.exp(
        -k * e * e / (2 * (vden + e))))
    cond = vden + eps_wr <= 0.25           # (d) comparison premise
    # exact check: actual holdout gap vs the wr bound
    hold_mean = sum((u[i] for i in range(N) if i % 5 == 4),
                    F(0)) / F(k)
    gap = abs(hold_mean - mu)
    return {
        "N": N, "k": k, "delta": WR_DELTA,
        "L_max_loss": str(L),
        "mu_normalized": str(mu), "sigma2": str(s2),
        "fpc_factor": str(fpc), "vden": vden,
        "eps_hoeffding": eps_hoe, "eps_wr": eps_wr,
        "wr_le_hoe": eps_wr <= eps_hoe,
        "condition_d_premise": cond,
        "condition_d_value": vden + eps_wr,
        "win_eps_absolute": eps_hoe - eps_wr,
        "win_loss_units": (eps_hoe - eps_wr) * float(L),
        "actual_gap_normalized": str(gap),
        "gap_le_wr_bound": gap <= F(int(eps_wr * 10**9), 10**9),
        "n_train": len(train),
    }
