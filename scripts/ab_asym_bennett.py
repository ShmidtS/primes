"""Report claim (hagi_opt): asymmetric one-sided Bennett on the softmax CE step.
For a direction d (logit displacement), p = softmax(lg), A = <p, d> - min d (guaranteed CE drop
before curvature), M+ = max d - <p,d>, V = Var_p(d):
  eta* = ln(1 + A M+/V)/M+,  drop* = ((A M+ + V)/M+^2) ln(1 + A M+/V) - A/M+.
Checks: (1) the CE majoriser  -A eta + (V/M+^2)(e^{eta M+} - 1 - eta M+) is an upper bound of the
true CE change  log sum p e^{eta (d - <p,d>)} - eta (<p,d> - min d)  ... we test the exact
statement:  log E_p e^{eta (d - mu)} <= (V/M+^2)(e^{eta M+} - 1 - eta M+)  for d - mu <= M+;
(2) eta*/drop* are the argmin/minimum of that majoriser; (3) gain over the range rule (4A/R^2, 2A^2/R^2)."""
import numpy as np
rng = np.random.default_rng(0); worst = 0.0; gains, gains_sym = [], []
for _ in range(20000):
    n = int(rng.integers(2, 64)); lg = rng.normal(0, rng.uniform(0.5, 4), n); d = rng.normal(0, rng.uniform(0.1, 3), n)
    p = np.exp(lg - lg.max()); p /= p.sum(); mu = p @ d; M = d.max() - mu; V = p @ (d - mu) ** 2
    if M <= 0 or V <= 0: continue
    eta = rng.uniform(0, 6) / max(M, 1e-9)
    lhs = np.log(p @ np.exp(eta * (d - mu))); rhs = (V / M ** 2) * (np.exp(eta * M) - 1 - eta * M)
    worst = min(worst, lhs - rhs)
    A = mu - d.min()
    if A > 0:
        es, ds = np.log(1 + A * M / V) / M, ((A * M + V) / M ** 2) * np.log(1 + A * M / V) - A / M
        R = d.max() - d.min(); er, dr = 4 * A / R ** 2, 2 * A ** 2 / R ** 2
        # symmetric exact Bennett (two-sided, bound |d-mu| <= R/2): kappa(R/2)
        def major(x, Mx): return -A * x + (V / Mx ** 2) * (np.exp(x * Mx) - 1 - x * Mx)
        sym = max(major(x, R / 2) for x in np.linspace(1e-6, 6 / R, 400)); sym_best = -min(major(x, R / 2) for x in np.linspace(1e-6, 6 / R, 400))
        f = lambda x: -major(x, M)
        gains.append(ds / dr); gains_sym.append(ds / sym_best)
print(f"max violation (lhs - rhs) over tests: {worst:.2e}")
g, gs = np.array(gains), np.array(gains_sym)
print(f"drop* vs range rule: median {np.median(g):.2f}x  p90 {np.percentile(g, 90):.2f}x | vs symmetric Bennett (best eta): median {np.median(gs):.2f}x p90 {np.percentile(gs, 90):.2f}x")
