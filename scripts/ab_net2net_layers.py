import sys, numpy as np, torch as t
sys.path.insert(0, ".")
from hagi.models.optimal_lm import HagiOptimalLM, grow_width
t.manual_seed(0); m = HagiOptimalLM(); x = t.as_tensor(np.random.default_rng(0).integers(0, 256, (1, 20))).long()
def run():
    c = {}; 
    with t.no_grad(): _ = m.forward_seq(x, capture=c)
    return list(c.values())
A = run(); grow_width(m, delta=8); B = run()
for i, (a, b) in enumerate(zip(A, B)):
    d0 = a.shape[-1]
    err = float((b[..., :d0] - a).abs().max()); tail = float(b[..., d0:].abs().max()) if b.shape[-1] > d0 else 0.0
    print(f"capture#{i}: {tuple(a.shape)}->{tuple(b.shape)}  old-coords max|Δ| {err:.2e}  new coords {tail:.2e}")
