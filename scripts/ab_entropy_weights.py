"""Entropy-coded weight bytes vs fixed trits5 packing (HAGI_v2 quantize_model, bits=2).
Run from HAGI_v2's root:  PYTHONIOENCODING=utf-8 HAGI_OLD_GATE=0 python C:/primes/scripts/ab_entropy_weights.py --steps 60
"""
import argparse, sys, math
import numpy as np, torch as t
sys.path.insert(0, ".")
import hagi.models.optimal_lm as OM
from hagi.models.optimal_lm import HagiOptimalLM, HybridMuonAdamW
ap = argparse.ArgumentParser(); ap.add_argument("--steps", type=int, default=60); a = ap.parse_args()
t.manual_seed(0); rng = np.random.default_rng(0); m = HagiOptimalLM()
tmpl = rng.integers(0, 256, 32); data = np.tile(tmpl, 128)
for _ in range(200): data[rng.integers(0, len(data))] = rng.integers(0, 256)
opt = HybridMuonAdamW(*m.matrix_and_vec_params(), lr_muon=0.0, lr_adam=3e-3, momentum=0.0, wd=1e-4); opt.names = m.param_names()
for s in range(a.steps):
    x = t.as_tensor(np.stack([data[i:i + 32] for i in range(0, 2048, 32)])).long(); y = t.as_tensor(np.stack([data[i + 1:i + 33] for i in range(0, 2048, 32)])).long().to(m.device)
    opt.zero_grad(); t.nn.functional.cross_entropy(m.forward_seq(x).reshape(-1, 256), y.reshape(-1)).backward(); opt.step()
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
x = t.as_tensor(np.stack([data[i:i + 32] for i in range(3000, 4000, 32)])).long().to(m.device); y = t.as_tensor(np.stack([data[i + 1:i + 33] for i in range(3000, 4000, 32)])).long().to(m.device)
def ce_of(qq):
    OM.dequantize_into(m, qq)
    with t.no_grad(): return float(t.nn.functional.cross_entropy(m.forward_seq(x).reshape(-1, 256), y.reshape(-1)))
ce32 = ce_of(q)
q16 = {n: {**p, "scales": p["scales"].astype(np.float16)} for n, p in q.items()}
b16 = sum(p["Q"].size * 2 // 8 + p["scales"].nbytes for p in q16.values())
print(f"CE f32 scales {ce32:.4f} ({nb} B) | f16 scales {ce_of(q16):.4f} ({b16} B, {-100*(nb-b16)/nb:.0f} %)")
