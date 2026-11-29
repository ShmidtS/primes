import sys, numpy as np, torch as t
sys.path.insert(0, ".")
from hagi.models.optimal_lm import HagiOptimalLM, grow_width, gated_deltanet
t.manual_seed(0); m = HagiOptimalLM(); x = t.as_tensor(np.random.default_rng(0).integers(0, 256, (1, 20))).long()
H = m.n_heads; hd0 = m.dim // H
def gdn_io(mm):
    c = {}
    with t.no_grad(): mm.forward_seq(x, capture=c)
    return c
A = gdn_io(m); grow_width(m, delta=8); B = gdn_io(m)
# pure GDN test with embedded inputs
q = t.randn(1, H, 20, hd0); k = t.randn(1, H, 20, hd0); v = t.randn(1, H, 20, hd0); a = t.rand(1, H, 20) * 0.9 + 0.05; b = t.rand(1, H, 20)
y0, S0 = gated_deltanet(t.nn.functional.normalize(q, -1), t.nn.functional.normalize(k, -1), v, a, b)
hd1 = hd0 + 8 // H
pad = lambda z: t.cat([z, t.zeros(*z.shape[:-1], hd1 - hd0)], -1)
y1, S1 = gated_deltanet(pad(t.nn.functional.normalize(q, -1)), pad(t.nn.functional.normalize(k, -1)), pad(v), a, b)
print("pure GDN: max|Δy| old", float((y1[..., :hd0] - y0).abs().max()), "new", float(y1[..., hd0:].abs().max()), "state new", float(S1[..., hd0:, :].abs().max()), float(S1[..., :, hd0:].abs().max()))
print("use_gdn_norm", getattr(m, "use_gdn_norm", None), "H", H, "hd0", hd0, "hd1", hd1)
# hypothesis: eps not scaled in forward → patch default eps and re-measure logits
import hagi.models.optimal_lm as om
t.manual_seed(0); m2 = HagiOptimalLM(); x2 = t.as_tensor(np.random.default_rng(0).integers(0, 256, (2, 32))).long()
with t.no_grad(): b0 = m2.forward_seq(x2).clone()
grow_width(m2, delta=8)
orig = om.rms_norm
om.rms_norm = lambda x, g, eps=1e-6: orig(x, g, eps * 24 / 32)
with t.no_grad(): b1 = m2.forward_seq(x2)
om.rms_norm = orig
print(f"with eps scaled in forward: max|Δlogit| = {float((b1 - b0).abs().max()):.3e}")
