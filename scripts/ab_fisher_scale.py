"""Audit item 4: 2-bit row scale amax/3 vs Fisher-optimal s* = Σw·q / Σq² (fisher_optimal_scale).
Re-quantises emb rows of a trained toy model with both scales, same levels; reports OOS CE and bytes.
Run from HAGI_v2's root:  PYTHONIOENCODING=utf-8 HAGI_OLD_GATE=0 python C:/primes/scripts/ab_fisher_scale.py --steps 60
"""
import argparse, numpy as np, torch as t, toy_common as c
from hagi.models.optimal_lm import quant_per_row, dequant_per_row
OM = c.om; ap = argparse.ArgumentParser(); ap.add_argument("--steps", type=int, default=60); a = ap.parse_args()
m, x, y = c.train(a.steps)
def ce(): return c.ce(m, x, y)
snap = {n: p.detach().clone() for n, p in m.__dict__.items() if isinstance(p, t.nn.Parameter)}
OM.EMB_ROWS2 = "0"; q, nb = OM.quantize_model(m, bits=2, use_had=True); OM.dequantize_into(m, q); ce_amax = ce()
for n, v in snap.items(): getattr(m, n).data.copy_(v)
# Fisher scale per row: iterate q = sign-ish levels at s*, two passes
for name, par in q.items():
    W = getattr(m, name).detach().cpu().numpy().astype(np.float64)
    s_row = par["scales"].astype(np.float64)
    for _ in range(3):
        Q = np.clip(np.round(W / s_row[:, None]), -1, 1)
        num = (W * Q).sum(1); den = (Q * Q).sum(1)
        s_new = np.where(den > 0, num / np.maximum(den, 1e-12), s_row)
        s_row = np.where((np.abs(s_new) > 0) & np.isfinite(s_new), np.abs(s_new), s_row)
    par["scales"] = s_row.astype(par["scales"].dtype)
    par["Q"] = np.clip(np.round(W / s_row[:, None]), -1, 1).astype(par["Q"].dtype)
OM.dequantize_into(m, q); ce_f = ce()
nb_f = sum(p["Q"].size * 2 // 8 + p["scales"].nbytes for p in q.values())
print(f"2-bit: scale amax/3 CE {ce_amax:.4f} ({nb} B) | Fisher s* CE {ce_f:.4f} ({nb_f} B) | gain {ce_amax - ce_f:+.4f} nat, same bytes")
