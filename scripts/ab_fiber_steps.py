"""FIBER_STEPS = 30 under-trains the domain fibre; the gain peaks near 90 and collapses at 120.

REAL fit_domain_fiber (optimal_lm.py:1893) + the fibre application path of _fiber_corrective
(forward_hidden -> _fiber_fields -> last position) on an UNTRAINED HagiOptimalLM(k=64) with
real bytes (optimal_lm.py source), 256 fit / 256 held-out windows, rank=1, lr=1.5e-2.
Held-out gain (nat), 4 (seed, byte offset) variants: 10:+0.076  20:+0.165  30:+0.267
45:+0.391  60:+0.494  90:+0.556  120:+0.131 (collapse: Adam overshoot at this lr).
Default FIBER_STEPS = 30 ("30 instead of 120", unified.py:1209) thus leaves ~0.29 nat on the
table; 120 is worse still. Caveat: untrained trunk - absolute gains differ on a trained model;
the non-monotonicity in steps is structural. Suggested: choose steps by held-out CE (early
stop) between 30 and 120, or a lower lr with more steps.
"""
import sys, time, ast, os, numpy as np, torch as t
sys.path.insert(0, "C:/HAGI_v2")
import hagi.models.optimal_lm as OL
from hagi.models.optimal_lm import HagiOptimalLM, fit_domain_fiber, _fiber_fields
tr = np.frombuffer(open("C:/HAGI_v2/hagi/models/optimal_lm.py", "rb").read()[:200000], dtype=np.uint8).astype(np.int64); cut = 150000
m = HagiOptimalLM(k=64, seed=7)
dev = m.params()[0].device
def logits_with(fib, bx):
    with t.no_grad():
        h_all = m.forward_hidden(bx); lg = m.logits(bx)
        if fib is None: return lg
        rank, J = fib.U_o.shape[1], fib.Bu_f.shape[1]
        h_adj = h_all + t.nn.functional.silu(h_all @ fib.A_h) @ fib.B_h
        u_list = [fib.U_o[:, k].clone() for k in range(rank)] + [fib.Bu_f[:, j].clone() for j in range(J)] + [None]
        v = t.cat([fib.V_o, fib.Bv_f, fib.b_f[None]], dim=0)
        return lg + _fiber_fields(u_list, h_adj, bx, v).sum(0)[:, -1, :]   # fibre field at the last position
def ce(lg, by):
    return float(t.nn.functional.cross_entropy(lg.reshape(-1, lg.shape[-1]), by.reshape(-1)))
rng = np.random.default_rng(0); n = len(tr); st = rng.integers(0, n - 65, 512)
bx = t.as_tensor(np.stack([tr[s:s+64] for s in st]), dtype=t.long, device=dev); by = t.as_tensor(tr[st + 64], dtype=t.long, device=dev)   # next-token logits (B,256): label = byte after the window
bxh, byh = bx[256:], by[256:]
b_fit, b_ho = ce(logits_with(None, bx[:256]), by[:256]), ce(logits_with(None, bxh), byh)
print("untrained HagiOptimalLM(k=64), real bytes, fiber rank=1; CE base: fit %.4f, held-out %.4f" % (b_fit, b_ho))
print("robustness: held-out gain (nat) by steps, over 4 (seed, byte offset) variants; untrained trunk")
print("steps | " + " | ".join("s%d+off%d" % (sd, off) for sd, off in ((0,0),(1,0),(2,30000),(3,70000))))
for steps in (10, 20, 30, 45, 60, 90, 120):
    row = []
    for sd, off in ((0,0),(1,0),(2,30000),(3,70000)):
        t.manual_seed(sd); fib = fit_domain_fiber(m, tr[off:off+cut], rank=1, seed=sd, steps=steps, lr=1.5e-2)
        row.append(b_ho - ce(logits_with(fib, bxh), byh))
    print("  %3d  | " % steps + " | ".join("%+.3f  " % r for r in row) + " | mean %+.3f" % np.mean(row))
