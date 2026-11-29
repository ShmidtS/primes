"""Net2Widen.lean says grow_width keeps the logits: certify numerically.
  optimal_lm: logits before/after, layer localisation, eps-scaled fix (BUG 49)
  hnet_lm:    logits before/after
Run from HAGI_v2's root:  PYTHONIOENCODING=utf-8 HAGI_OLD_GATE=0 python C:/primes/scripts/ab_net2net.py"""
import sys, numpy as np, torch as t
sys.path.insert(0, ".")
import hagi.models.optimal_lm as om
from hagi.models.hnet_lm import HNetByteLM
rng = np.random.default_rng(0)
def captures(m, x):
    c = {}
    with t.no_grad(): m.forward_seq(x, capture=c)
    return [v.clone() for v in c.values()]
t.manual_seed(0); m = om.HagiOptimalLM(); x = t.as_tensor(rng.integers(0, 256, (2, 32))).long()
with t.no_grad(): b0 = m.forward_seq(x).double().clone(); A = captures(m, x[:1])
om.grow_width(m, delta=8)
with t.no_grad(): b1 = m.forward_seq(x).double()
B = captures(m, x[:1]); old = [float((b[..., :a.shape[-1]] - a).abs().max()) for a, b in zip(A, B)]
print(f"optimal d {m.dim-8}->{m.dim}: max|dlogit| {float((b1-b0).abs().max()):.3e}; per-capture old-coord max|d|: " + " ".join(f"{v:.1e}" for v in old))
t.manual_seed(0); m = om.HagiOptimalLM()
with t.no_grad(): b0 = m.forward_seq(x).double().clone()
om.grow_width(m, delta=8); orig = om.rms_norm; om.rms_norm = lambda x_, g, eps=1e-6: orig(x_, g, eps * (m.dim - 8) / m.dim)
with t.no_grad(): b1 = m.forward_seq(x).double()
om.rms_norm = orig; print(f"optimal with eps scaled: max|dlogit| {float((b1-b0).abs().max()):.3e}")
t.manual_seed(0); h = HNetByteLM(); xh = t.as_tensor(rng.integers(0, 256, (2, h.k))).long()
with t.no_grad(): h0 = h.logits(xh).double().clone()
h2 = h.grow_width(h.dim + 8, h.hidden + 8)
with t.no_grad(): h1 = h.logits(xh).double()
print(f"hnet d {h.dim}->{h2.dim}: max|dlogit| {float((h1-h0).abs().max()):.3e}")
