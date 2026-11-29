"""Weight decay vs quantisation: sweep wd; fp32 CE, quantised CE, export bytes.  Run from HAGI_v2's root:
    PYTHONIOENCODING=utf-8 HAGI_OLD_GATE=0 python C:/primes/scripts/ab_wd_quant.py --steps 60"""
import argparse, numpy as np, toy_common as c
ap = argparse.ArgumentParser(); ap.add_argument("--steps", type=int, default=60); a = ap.parse_args()
for bits in (2, 4):
    for wd in (0.0, 1e-5, 1e-4, 1e-3, 1e-2):
        m, Xv, Yv = c.train(a.steps, wd=wd); ce = c.ce(m, Xv, Yv)
        wn = float(np.sqrt(sum(float((p.detach() ** 2).sum()) for p in m.params() if p.ndim == 2)))
        q, nb = c.om.quantize_model(m, bits=bits, use_had=True); c.om.dequantize_into(m, q); ceq = c.ce(m, Xv, Yv)
        print(f"bits {bits} wd {wd:.0e}: CE fp32 {ce:.4f} | CE quant {ceq:.4f} (Δ {ceq - ce:+.4f}) | bytes {nb} | ‖W‖_F {wn:.2f}")
