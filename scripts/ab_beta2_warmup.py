"""warmup = 2/(1-beta2) iterations (Ma & Yarats, AAAI 2021): for a horizon T this needs beta2 <= 1 - 2/T.
Sweep beta2 at fixed T on the toy model; report held-out CE.  Run from HAGI_v2's root."""
import sys, numpy as np, torch as t
sys.path.insert(0, ".")
from hagi.models.optimal_lm import HagiOptimalLM, HybridMuonAdamW
def run(beta2, steps=60, wf=None):
    t.manual_seed(0); rng = np.random.default_rng(0); m = HagiOptimalLM()
    tmpl = rng.integers(0, 256, 32); data = np.tile(tmpl, 128)
    for _ in range(200): data[rng.integers(0, len(data))] = rng.integers(0, 256)
    opt = HybridMuonAdamW(*m.matrix_and_vec_params(), lr_muon=0.0, lr_adam=3e-3, momentum=0.0, wd=1e-4, beta2=beta2); opt.names = m.param_names()
    wu = wf if wf is not None else min(steps, 2 / (1 - beta2))
    for s in range(steps):
        sc = (0.2 + 0.8 * (s + 1) / wu) if s < wu else 1.0; opt.set_lr_scale(sc)
        x = t.as_tensor(np.stack([data[i:i + 32] for i in range(0, 2048, 32)])).long(); y = t.as_tensor(np.stack([data[i + 1:i + 33] for i in range(0, 2048, 32)])).long().to(m.device)
        opt.zero_grad(); t.nn.functional.cross_entropy(m.forward_seq(x).reshape(-1, 256), y.reshape(-1)).backward(); opt.step()
    x = t.as_tensor(np.stack([data[i:i + 32] for i in range(3000, 4000, 32)])).long().to(m.device); y = t.as_tensor(np.stack([data[i + 1:i + 33] for i in range(3000, 4000, 32)])).long().to(m.device)
    with t.no_grad(): return float(t.nn.functional.cross_entropy(m.forward_seq(x).reshape(-1, 256), y.reshape(-1)))
T = 60
for b2 in (0.999, 0.99, 0.967, 0.95, 0.9):
    wu = min(T, 2 / (1 - b2))
    print(f"T={T} beta2={b2}: rule warmup = {2/(1-b2):.0f} iters (capped {wu:.0f}) -> CE {run(b2, T, wu):.4f} | no warmup CE {run(b2, T, 1):.4f}")
