"""A/B: Bonferroni radius with K fixed at 16 while m domains are checked
(HAGI_v2 unified.py:2659-2661; WORST_GATE_BONF = 16 default).

_K = max(1, WORST_GATE_BONF or len(_cat)) = 16, but _cat collects ALL anchored domains,
so the per-domain radius sqrt(2 ln(K/0.05) / n) is built for 16 tests. The union bound then
holds level m*alpha/K, not alpha. Formal: Hagi.Probability.union_bound_undercounted and
union_undercounted_exceeds_nominal. Reproduces the table: level 0.312 at m=100, 0.5 at 160,
1.0 at 320. Whether a live book exceeds 16 anchored domains needs a checkpoint.
"""
import math
K_CODE, ALPHA = 16, 0.05
print("anchored domains m | code K | level actually held | radius: code / correct")
for m in (8, 16, 32, 64, 100, 160, 320, 640):
    Kc = max(1, K_CODE or m)
    held = min(1.0, m * ALPHA / Kc)
    mult = math.sqrt(math.log(Kc / ALPHA) / math.log(m / ALPHA))
    print("  %4d              | %3d    | %.3f                | %.3f" % (m, Kc, held, mult))
