"""A/B: the proposed WIDEN rule vs the code's rule, with the threshold tau measured
(PRIORITY-FIXES P1-2, unified.py:1682-1704 / decision :1779).

Scenario: 6 weights, `dead` of them fully inside their input basis (per-weight rho = 0.00,
frozen by Hagi.Step.GPM.projOut_span_eq_zero), the rest with a 65%-rank basis (code-like).
The dead weight's gradient scale varies 0.1..20 (the finding: the energy aggregate depends
on it). 200 trials per scenario. Rule "code": rho < 0.25. Rule "proposed": worst < tau OR
rho < 0.25. Accuracy: code 1.00 / 0.54 / 0.53 / 0.66 for 0/1/2/3 dead weights; proposed
1.00 / 1.00 / 1.00 / 1.00, with 0 false positives - with no dead weight worst >= 0.306
(5%-quantile 0.320), so tau = 0.02 sits far below. On a live book tau must be re-based on the
observed distribution of `worst` (already computed by _rho_free).
"""
import numpy as np
rng = np.random.default_rng(0); d = 64
def basis(r): U, _ = np.linalg.qr(rng.normal(size=(d, r))); return U
def grad(r): V = basis(r); return rng.normal(size=(32, r)) @ V.T
def rho_of(U, G): Gp = G - (G @ U) @ U.T; f, s = (Gp**2).sum(), (G**2).sum(); return f, s, f / max(s, 1e-300)
def scenario(dead, n_w=6, scale=1.0):
    """n_w weights; `dead` of them fully inside their basis (rho=0). Returns (aggregate, worst)."""
    free = tot = 0.0; worst = 1.0
    for i in range(n_w):
        if i < dead: U, G = basis(d), grad(40) * scale
        else:        U, G = basis(int(0.65 * d)), grad(40)     # code-like: basis caps at 65% of d_in
        f, s, r = rho_of(U, G); free += f; tot += s; worst = min(worst, r)
    return free / tot, worst
print("rule                  | dead weights: 0 -> want NO-WIDEN | 1 -> want WIDEN | 2 | 3   (accuracy over 200 trials)")
for name, rule in (("code: rho < 0.25", lambda rho, w: rho < 0.25), ("proposed: worst < 0.02 OR rho < 0.25", lambda rho, w: (w < 0.02) or (rho < 0.25))):
    out = []
    for dead in (0, 1, 2, 3):
        want_widen = dead > 0; ok = 0
        for _ in range(200):
            rho, w = scenario(dead, scale=10 ** rng.uniform(-1, 1.3))   # dead grad scale varies 0.1..20 (as in the finding)
            ok += (rule(rho, w) == want_widen)
        out.append(ok / 200)
    print("  %-36s | %.2f                      | %.2f            | %.2f | %.2f" % (name, *out))
# how does 'worst' behave with NO dead weight? (false positives of the proposed rule come only from here)
w0 = [scenario(0)[1] for _ in range(400)]; print("worst with 0 dead weights: min %.3f, 5%%-quantile %.3f (tau must sit below this)" % (np.min(w0), np.quantile(w0, 0.05)))
