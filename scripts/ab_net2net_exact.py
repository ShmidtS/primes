"""Certify HAGI_v2 grow_width numerically: logits before == logits after (Net2Widen.lean says they
must be).  Run from HAGI_v2's root."""
import sys, numpy as np, torch as t
sys.path.insert(0, ".")
from hagi.models.optimal_lm import HagiOptimalLM, grow_width
t.manual_seed(0); m = HagiOptimalLM()
try: m = m.double()
except Exception as e: print("double() failed:", e)
x = t.as_tensor(np.random.default_rng(0).integers(0, 256, (2, 32))).long()
with t.no_grad(): before = m.forward_seq(x).double().clone()
d0 = m.dim; grow_width(m, delta=8); d1 = m.dim
with t.no_grad(): after = m.forward_seq(x).double()
print("dtype", next(m.__dict__[k] for k in m.__dict__ if isinstance(m.__dict__[k], t.Tensor)).dtype); print(f"d {d0}->{d1}: max|Δlogit| = {float((after - before).abs().max()):.3e}  (rel {float((after-before).abs().max()/before.abs().max()):.2e})")
