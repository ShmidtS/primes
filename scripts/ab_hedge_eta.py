"""PROPOSAL audit item 5: hedge eta vs the MWU premise eta*loss <= 1/2 (MirrorHedgeMWU).
A/B on the real MirrorHedgeStreamPredictor (no model: K = 2 experts), bits/byte for a grid of eta and loss clip.
Run from HAGI_v2's root:  PYTHONIOENCODING=utf-8 HAGI_OLD_GATE=0 python C:/primes/scripts/ab_hedge_eta.py
"""
import sys, math
import numpy as np
sys.path.insert(0, ".")
import hagi.models.optimal_lm as OM
rng = np.random.default_rng(0)
tmpl = rng.integers(0, 256, 32); data = np.tile(tmpl, 128)
for _ in range(200): data[rng.integers(0, len(data))] = rng.integers(0, 256)
text = bytes(data.tolist())
zipf = 1.0 / np.arange(1, 257); zipf /= zipf.sum()
text2 = bytes(rng.choice(256, size=16384, p=zipf).astype(np.uint8).tolist())
def run(txt, eta, clip):
    pr = OM.MirrorHedgeStreamPredictor(model=None, eta=eta); pr.sem_k = 0
    bits = 0.0; viol = 0
    src = pr.predict_probs
    for i, b in enumerate(txt):
        p = src(); pb = max(float(p[b]), 1e-12); bits += -math.log2(pb)
        if eta * min(clip, -math.log(pb)) > 0.5: viol += 1
        pr.update(b)
    return bits / len(txt), viol / len(txt)
for name, txt in (("template", text), ("zipf", text2)):
    for clip in (10.0,):
        for eta in (0.25, 0.1, 0.05, 0.02, 0.01):
            bpb, v = run(txt, eta, clip)
            print(f"[{name} clip={clip}] eta {eta:.2f}: {bpb:.4f} bit/byte | premise eta*loss>1/2 on {100*v:.1f}% of bytes")
