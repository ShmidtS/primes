"""PROPOSAL 42 probe: does a quantised save/train cycle accumulate error?
Each cycle: quantize_model(bits) -> dequantize_into -> 10 training steps. Compare CE
fp32-continuous vs cycled, and the archive bytes.  Run from HAGI_v2's root:
    PYTHONIOENCODING=utf-8 HAGI_OLD_GATE=0 python C:/primes/scripts/ab_quant_cycles.py --steps 60
"""
import argparse, sys
import numpy as np, torch as t
sys.path.insert(0, ".")
import hagi.models.optimal_lm as OM
from hagi.models.optimal_lm import HagiOptimalLM, HybridMuonAdamW
ap = argparse.ArgumentParser(); ap.add_argument("--steps", type=int, default=60); ap.add_argument("--cycles", type=int, default=3); ap.add_argument("--bits", type=int, default=2); a = ap.parse_args()
rng = np.random.default_rng(0)
tmpl = rng.integers(0, 256, 32); data = np.tile(tmpl, 128)
for _ in range(200): data[rng.integers(0, len(data))] = rng.integers(0, 256)
def mk():
    t.manual_seed(0); m = HagiOptimalLM(); opt = HybridMuonAdamW(*m.matrix_and_vec_params(), lr_muon=0.0, lr_adam=3e-3, momentum=0.0, wd=1e-4); opt.names = m.param_names(); return m, opt
def step(m, opt, s0, n):
    for s in range(s0, s0 + n):
        x = t.as_tensor(np.stack([data[i:i + 32] for i in range(0, 2048, 32)])).long(); y = t.as_tensor(np.stack([data[i + 1:i + 33] for i in range(0, 2048, 32)])).long().to(m.device)
        opt.zero_grad(); t.nn.functional.cross_entropy(m.forward_seq(x).reshape(-1, 256), y.reshape(-1)).backward(); opt.step()
def ce(m):
    x = t.as_tensor(np.stack([data[i:i + 32] for i in range(3000, 4000, 32)])).long().to(m.device); y = t.as_tensor(np.stack([data[i + 1:i + 33] for i in range(3000, 4000, 32)])).long().to(m.device)
    with t.no_grad(): return float(t.nn.functional.cross_entropy(m.forward_seq(x).reshape(-1, 256), y.reshape(-1)))
m, opt = mk(); step(m, opt, 0, a.steps); base = ce(m)
q, nb = OM.quantize_model(m, bits=a.bits, use_had=True); OM.dequantize_into(m, q); q1 = ce(m)
m, opt = mk(); step(m, opt, 0, a.steps - 10 * a.cycles)
for c in range(a.cycles):
    q, nb = OM.quantize_model(m, bits=a.bits, use_had=True); OM.dequantize_into(m, q); step(m, opt, 0, 10)
cyc = ce(m)
print(f"[bits {a.bits}] CE fp32 continuous {base:.4f} | after one quantise {q1:.4f} (+{q1-base:.4f}) | after {a.cycles} quantise->train cycles {cyc:.4f} (+{cyc-base:.4f}) | archive {nb} B")
