"""A/B: aggregated rho_free can hide a fully frozen weight (PRIORITY-FIXES P1-2).

unified.py:1682-1704 (_rho_free): per 2-d weight, Gp = G - (G U) U^T, f = |Gp|^2, s = |G|^2;
the WIDEN decision (unified.py:1779, WIDEN_RHO = 0.25) uses the ENERGY AGGREGATE
sum(f)/sum(s); the per-weight minimum `worst` is computed but not used in the decision.
Synthetic structure (d_in = 64): one weight whose input basis covers its whole gradient
span (per-weight rho = 0.00: frozen, by Hagi.Step.GPM.projOut_span_eq_zero), three weights
with partial bases (rho 0.85-0.95). Scaling only the frozen weight's gradient changes the
aggregate 0.661 -> 0.007 -> 0.000, i.e. the same "one weight is dead" state is read as
"enough free directions" (no widen) or "saturated" (widen) depending on gradient size.
"""
import numpy as np
rng = np.random.default_rng(0); d = 64
def basis(r): U, _ = np.linalg.qr(rng.normal(size=(d, r))); return U
def grad(r): V = basis(r); return rng.normal(size=(32, r)) @ V.T
print("frozen grad scale | aggregate rho (WIDEN_RHO=0.25) | decision | worst per-weight rho")
for scale in (1.0, 20.0, 200.0):
    free = tot = 0.0; worst = 1.0
    for nm, U, G in (("blocked", basis(d), grad(40)), ("free1", basis(10), grad(40)), ("free2", basis(6), grad(40)), ("free3", basis(4), grad(40))):
        G = G * (scale if nm == "blocked" else 1.0)
        Gp = G - (G @ U) @ U.T; f, s = (Gp**2).sum(), (G**2).sum(); free += f; tot += s; worst = min(worst, f / s)
    rho = free / tot
    print("  x%-5.0f          | %.3f                         | %-8s | %.2f" % (scale, rho, "no widen" if rho >= 0.25 else "WIDEN", worst))
