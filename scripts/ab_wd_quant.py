"""Weight decay vs quantisation: sweep wd, report fp32 CE, quantised CE, export bytes.
Run from HAGI_v2's root:
    PYTHONIOENCODING=utf-8 HAGI_OLD_GATE=0 python C:/primes/scripts/ab_wd_quant.py --steps 60
"""
import argparse, sys
import numpy as np, torch as t
sys.path.insert(0, ".")
import hagi.models.optimal_lm as OM
from hagi.models.optimal_lm import HagiOptimalLM, HybridMuonAdamW
ap = argparse.ArgumentParser(); ap.add_argument("--steps", type=int, default=60); a = ap.parse_args()
def run(wd, bits):
    t.manual_seed(0); rng = np.random.default_rng(0); m = HagiOptimalLM()
    tmpl = rng.integers(0, 256, 32); data = np.tile(tmpl, 128)
    for _ in range(200): data[rng.integers(0, len(data))] = rng.integers(0, 256)
    opt = HybridMuonAdamW(*m.matrix_and_vec_params(), lr_muon=0.0, lr_adam=3e-3, momentum=0.0, wd=wd); opt.names = m.param_names()
    for s in range(a.steps):
        x = t.as_tensor(np.stack([data[i:i + 32] for i in range(0, 2048, 32)])).long()
        y = t.as_tensor(np.stack([data[i + 1:i + 33] for i in range(0, 2048, 32)])).long().to(m.device)
        opt.zero_grad(); t.nn.functional.cross_entropy(m.forward_seq(x).reshape(-1, 256), y.reshape(-1)).backward(); opt.step()
    x = t.as_tensor(np.stack([data[i:i + 32] for i in range(3000, 4000, 32)])).long().to(m.device)
    y = t.as_tensor(np.stack([data[i + 1:i + 33] for i in range(3000, 4000, 32)])).long().to(m.device)
    with t.no_grad(): ce = float(t.nn.functional.cross_entropy(m.forward_seq(x).reshape(-1, 256), y.reshape(-1)))
    wn = float(np.sqrt(sum(float((p.detach() ** 2).sum()) for p in m.params() if p.ndim == 2)))
    q, nb = OM.quantize_model(m, bits=bits, use_had=True); OM.dequantize_into(m, q)
    with t.no_grad(): ceq = float(t.nn.functional.cross_entropy(m.forward_seq(x).reshape(-1, 256), y.reshape(-1)))
    return ce, ceq, nb, wn
for bits in (2, 4):
    for wd in (0.0, 1e-5, 1e-4, 1e-3, 1e-2):
        ce, ceq, nb, wn = run(wd, bits)
        print(f"bits {bits} wd {wd:.0e}: CE fp32 {ce:.4f} | CE quant {ceq:.4f} (Δ {ceq - ce:+.4f}) | bytes {nb} | ‖W‖_F {wn:.2f}")
