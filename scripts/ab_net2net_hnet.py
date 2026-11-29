"""Certify HNetByteLM.grow_width numerically (logits before == after). Run from HAGI_v2's root."""
import sys, numpy as np, torch as t
sys.path.insert(0, ".")
from hagi.models.hnet_lm import HNetByteLM
t.manual_seed(0); m = HNetByteLM(); x = t.as_tensor(np.random.default_rng(0).integers(0, 256, (2, 64))).long()
with t.no_grad(): b0 = m.logits(x).double().clone()
d0, h0 = m.dim, m.hidden; m2 = m.grow_width(d0 + 8, h0 + 8)
with t.no_grad(): b1 = m2.logits(x).double()
print(f"hnet d {d0}->{m2.dim} h {h0}->{m2.hidden}: max|dlogit| = {float((b1 - b0).abs().max()):.3e} (max|logit| {float(b0.abs().max()):.2f})")
