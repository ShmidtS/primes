"""AdamMAD (Cheng et al. 2026, Data Sci. Eng.): second moment via mean |g| instead of E[g²].
A/B on the toy HAGI model by text-patching HybridMuonAdamW.step in memory (HAGI_v2 read-only).
Run from HAGI_v2's root."""
import sys, types, numpy as np, torch as t
sys.path.insert(0, ".")
import hagi.models.optimal_lm as om
src = open("hagi/models/hnet_lm.py", encoding="utf-8").read()  # not used; keep import side effects
full = open(om.__file__, encoding="utf-8").read()
def load(patched: bool):
    s = full
    if patched:
        s = s.replace("self.v_v[idx].mul_(b2).add_((1.0 - b2) * g * g)", "self.v_v[idx].mul_(b2).add_((1.0 - b2) * g.abs() * 1.2533)")
        s = s.replace("upd_v = self._proj_out(lr_a * mh / (vh.sqrt() + eps), Ul, Ur)", "upd_v = self._proj_out(lr_a * mh / (vh + eps), Ul, Ur)")
    mod = types.ModuleType("hagi.models.optimal_lm_p" + ("1" if patched else "0")); mod.__file__ = om.__file__
    sys.modules[mod.__name__] = mod; exec(compile(s, om.__file__, "exec"), mod.__dict__); return mod
def run(mod, steps=60):
    t.manual_seed(0); rng = np.random.default_rng(0); m = mod.HagiOptimalLM()
    tmpl = rng.integers(0, 256, 32); data = np.tile(tmpl, 128)
    for _ in range(200): data[rng.integers(0, len(data))] = rng.integers(0, 256)
    opt = mod.HybridMuonAdamW(*m.matrix_and_vec_params(), lr_muon=0.0, lr_adam=3e-3, momentum=0.0, wd=1e-4); opt.names = m.param_names()
    for s in range(steps):
        x = t.as_tensor(np.stack([data[i:i + 32] for i in range(0, 2048, 32)])).long(); y = t.as_tensor(np.stack([data[i + 1:i + 33] for i in range(0, 2048, 32)])).long().to(m.device)
        opt.zero_grad(); t.nn.functional.cross_entropy(m.forward_seq(x).reshape(-1, 256), y.reshape(-1)).backward(); opt.step()
    x = t.as_tensor(np.stack([data[i:i + 32] for i in range(3000, 4000, 32)])).long().to(m.device); y = t.as_tensor(np.stack([data[i + 1:i + 33] for i in range(3000, 4000, 32)])).long().to(m.device)
    with t.no_grad(): return float(t.nn.functional.cross_entropy(m.forward_seq(x).reshape(-1, 256), y.reshape(-1)))
import os
for e in ("1", "0"):
    os.environ["HAGI_EMA"] = e; print(f"HAGI_EMA={e} CE {run(load(False)):.4f}")
