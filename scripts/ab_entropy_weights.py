"""Entropy-coded weight bytes vs fixed trits5 packing (HAGI_v2 quantize_model, bits=2).
Run from HAGI_v2's root:  PYTHONIOENCODING=utf-8 HAGI_OLD_GATE=0 python C:/primes/scripts/ab_entropy_weights.py --steps 60
"""
import argparse, math, numpy as np, toy_common as c
OM = c.om; ap = argparse.ArgumentParser(); ap.add_argument("--steps", type=int, default=60); a = ap.parse_args()
m, x, y = c.train(a.steps)
OM.EMB_ROWS2 = "0"; q, nb = OM.quantize_model(m, bits=2, use_had=True)
tot_H = 0.0; tot_w = 0; hist_all = np.zeros(256 if False else 16)
for name, par in q.items():
    Q = par["Q"].astype(np.int64); lv = np.unique(Q)
    cnt = np.bincount(Q.ravel() - Q.min(), minlength=int(Q.max() - Q.min() + 1)).astype(np.float64); p = cnt / cnt.sum(); p = p[p > 0]
    H = -(p * np.log2(p)).sum(); tot_H += H * Q.size; tot_w += Q.size
    for v in lv: hist_all[int(v) % 16] += int((Q == v).sum())
print(f"weights {tot_w}, levels per matrix: {sorted(set(int(v) for par in q.values() for v in np.unique(par['Q'])))}")
print(f"global level histogram (share): {np.round(hist_all / hist_all.sum(), 4)}")
print(f"fixed export: {nb} B = {8*nb/tot_w:.3f} bit/weight | entropy-coded lower bound Σ H: {tot_H/8:.0f} B = {tot_H/tot_w:.3f} bit/weight")
sc_bytes = sum(par["scales"].nbytes for par in q.values()); q_bytes = sum(par["Q"].size * 2 // 8 for par in q.values())
print(f"export split: levels {q_bytes} B, scales {sc_bytes} B ({100*sc_bytes/nb:.0f} %), scales dtype {next(iter(q.values()))['scales'].dtype}")
def ce_of(qq):
    OM.dequantize_into(m, qq); return c.ce(m, x, y)
ce32 = ce_of(q)
q16 = {n: {**p, "scales": p["scales"].astype(np.float16)} for n, p in q.items()}
b16 = sum(p["Q"].size * 2 // 8 + p["scales"].nbytes for p in q16.values())
print(f"CE f32 scales {ce32:.4f} ({nb} B) | f16 scales {ce_of(q16):.4f} ({b16} B, {-100*(nb-b16)/nb:.0f} %)")
