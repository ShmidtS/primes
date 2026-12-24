"""A/B: WORST_GATE_BONF = 16 feeds n_states of the DECIDING radius (unified.py:2585 -> 2610,
paired_margin_eb_clipped, trunk_ops.py:160-177: L = ln(2*n_states/delta)). With m > 16 anchored
domains the formal level is m*0.05/16 (0.312 at m=100, 1.0 at 320). MEASURED on the real
function with a healthy (zero-drift Gaussian, n=400) domain: the radius is very conservative
(0.205 vs statistic sd ~0.015) -> 0 false alarms in 20000 trials for every m, with the code's
n_states=16 and with the correct n_states=m (0.224-0.286). So P1-3 is a LOSS OF FORMAL
GUARANTEE, not an observed false block on Gaussian data; heavy tails (|d| up to 24.5 nat in
the code's own note) were not tested. Priority lowered to P2: fix is free (K = len(...)), not
urgent.
"""
import ast, numpy as np
src = open("C:/HAGI_v2/hagi/base/trunk_ops.py", encoding="utf-8").read(); tree = ast.parse(src); ns = {"np": np, "_np": np}
for n in tree.body:
    if isinstance(n, ast.FunctionDef) and n.name == "paired_margin_eb_clipped": exec(ast.get_source_segment(src, n), ns)
f = ns["paired_margin_eb_clipped"]
rng = np.random.default_rng(0); d = rng.normal(0, 0.3, size=400)   # healthy domain: no drift, n = 400 windows
print("m anchored domains | code n_states=16: radius | correct n_states=m: radius | level held (m*0.05/16) | false-block prob, healthy model (indep., Monte-Carlo 20000)")
for m in (8, 16, 32, 64, 100, 160, 320):
    r16 = f(d, c=1.0, n_states=16, delta=0.05)[0]; rm = f(d, c=1.0, n_states=m, delta=0.05)[0]
    # empirical per-domain false alarm at the code's radius, under the null (mean 0), via resampling
    # simpler and exact enough: the decision statistic is mean(clip) - tail; under the null it is ~ N(0, sd); P(stat - r < -g0) with g0=0
    stats = []
    for _ in range(20000):
        x = rng.normal(0, 0.3, size=400); stats.append(np.clip(x, -1, 1).mean() - np.maximum(-1 - x, 0).mean())
    stats = np.array(stats); p1 = float((stats < -r16).mean())   # per-domain false alarm with the code's radius
    p1m = float((stats < -rm).mean())
    print("  %3d               | %.4f                | %.4f                 | %.3f                    | per-domain %.4f -> any-of-m ~ %.3f | with correct K: %.4f" % (m, r16, rm, min(1.0, m*0.05/16), p1, 1 - (1 - p1)**m, p1m))
