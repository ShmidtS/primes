"""A/B: SHRINK (_maybe_shrink, unified.py:1616-1680) - verified correct; ARCH_LAMBDA is the
only volume<->quality knob and its value is uncalibrated.

Decision: DROP block i iff gain = price - md - rad > 0 and worst_d <= WORST_TOL (0.25), with
price = ARCH_LAMBDA * (n_blk/n_total)/0.10, ARCH_LAMBDA = 0.10 nat per 10% params
(evolve.py:171), rad = paired_margin_eb_clipped(d, 1.0) with n_states = 1 (no multiplicity
correction for picking the best of K candidates).
REAL paired_margin_eb_clipped.
(1) False DROP for a neutral block: 0/4000 at K = 1, 8, 16 and n = 9, 64 - the Maurer-Pontil
    radius (0.58-4.3 nat) is far too conservative for the missing n_states = K to matter.
(2) Verdicts at n = 256 (rad ~ 0.15): harmful block (-0.2) DROP, useful (+0.2) HOLD,
    small block (5% share, price 0.05) DROP only if removal is not worse than ~+0.05:
    correct. A LARGE block (30% share, price 0.30) is dropped even if removal hurts by up
    to ~+0.11 nat/window: a deliberate trade (30% of size is worth 0.3 nat), whose rate
    ARCH_LAMBDA = 0.10 is not justified anywhere by a quality measurement.
"""
import ast, numpy as np
src = open("C:/HAGI_v2/hagi/base/trunk_ops.py", encoding="utf-8").read(); tree = ast.parse(src); ns = {"np": np, "_np": np}
for n in tree.body:
    if isinstance(n, ast.FunctionDef) and n.name == "paired_margin_eb_clipped": exec(ast.get_source_segment(src, n), ns)
f = ns["paired_margin_eb_clipped"]
rng = np.random.default_rng(0)
# candidate blocks whose removal is NEUTRAL for the model (true mean d = 0): DROP is a false removal
# ce vec over old domains: n windows ~ #domains; try n = 9 (9 trunk domains per THEORY_ALIGNMENT) and n = 64
print("old-domain windows n | candidates K | code radius (n_states=1) | correct (n_states=K) | P(false DROP | code) | P(false DROP | K)  [neutral block, 4000 trials]")
for n in (9, 64):
    for K in (1, 8, 16):
        r1 = f(np.zeros(2), 1.0, n_states=1)[0] if False else None
        # simulate: true d ~ N(0, 0.1) clipped; gain > 0 iff mean(d) + radius < price; with price = 0 the test is mean(d) + rad < 0
        B = 4000; fd_code = 0; fd_K = 0
        for _ in range(B):
            d_all = [np.clip(rng.normal(0, 0.1, size=n), -1, 1) for _ in range(K)]
            g_code = [-(float(np.mean(d)) + f(d, 1.0, n_states=1)[0]) for d in d_all]      # gain with price = 0
            g_K    = [-(float(np.mean(d)) + f(d, 1.0, n_states=max(K, 1))[0]) for d in d_all]
            fd_code += max(g_code) > 0; fd_K += max(g_K) > 0
        rc = f(d_all[0], 1.0, n_states=1)[0]; rK = f(d_all[0], 1.0, n_states=max(K, 1))[0]
        print("  %2d                  | %2d           | %.4f                      | %.4f                 | %.3f                | %.3f" % (n, K, rc, rK, fd_code / B, fd_K / B))
