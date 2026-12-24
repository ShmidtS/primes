"""A/B: the WORST_LONE rule (unified.py:2670) never blocks an intake that harms exactly ONE
domain, in a book with >= 16 anchored domains. The lone case is stored in self._anchor_lone,
which nothing reads (rg: only the assignment at :2670), so the damaged domain is neither
repaired nor reported.

REAL paired_margin_eb (trunk_ops.py:228) with the code's convention: d = CE increase per
window, harm proven <=> mean(d) - radius > 0, n_states=16, delta=0.05. Gaussian windows,
sd=0.3, n=400, 3000 trials. Healthy book: 0 proven (probe validated). One harmed domain:
proven with P=1.000 at drift >= 0.2 nat, yet blocked with P=0.000 (rule needs >= 2 proven);
without the rule it would be 1.000. Two harmed domains: blocked 1.000. Book of 8 (<16,
rule off): blocked 1.000. Price: every intake that ruins one domain by >= 0.2 nat passes.
"""
import ast, numpy as np
src = open("C:/HAGI_v2/hagi/base/trunk_ops.py", encoding="utf-8").read(); tree = ast.parse(src); ns = {"np": np, "_np": np}
for n in tree.body:
    if isinstance(n, ast.FunctionDef) and n.name == "paired_margin_eb": exec(ast.get_source_segment(src, n), ns)
pm = ns["paired_margin_eb"]
rng = np.random.default_rng(0)
def book(m, n_win, harm_domains, delta, sd=0.3):
    """convention of the code: d = post - pre CE INCREASE per window; harm proven <=> mean(d) - paired_margin_eb(d) > 0."""
    out = []
    for j in range(m):
        d = rng.normal(delta if j in harm_domains else 0.0, sd, size=n_win)
        out.append(float(np.mean(d)) - pm(d, n_states=16, delta=0.05))
    return np.array(out)
B = 3000
print("PROBE CHECK healthy book: P(any of 16 domains proven) = %.4f (want ~0)" % np.mean([(book(16, 400, set(), 0.0) > 0).any() for _ in range(B)]))
print("m=16, n=400, sd=0.3; ONE truly harmed domain with drift delta")
print("delta | P(proven on it) | P(block | code: lone rule needs >=2 proven) | P(block | no lone rule)")
for delta in (0.05, 0.1, 0.2, 0.3, 0.5):
    prov = bc = bn = 0
    for _ in range(B):
        s = book(16, 400, {0}, delta); prov += s[0] > 0; bc += (s > 0).sum() >= 2; bn += (s > 0).any()
    print("  %.2f | %.3f             | %.3f                                     | %.3f" % (delta, prov / B, bc / B, bn / B))
