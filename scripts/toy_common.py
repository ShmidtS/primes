"""Toy HAGI run shared by scripts/ab_*.py (import `toy_common`; run from HAGI_v2's root).
Same seed/data/steps everywhere so the numbers in docs stay comparable."""
import sys, numpy as np, torch as t
sys.path.insert(0, ".")
import hagi.models.optimal_lm as om
L = 32  # window
def toy_data(seed=0):
    rng = np.random.default_rng(seed); tmpl = rng.integers(0, 256, 32); data = np.tile(tmpl, 128)
    for _ in range(200): data[rng.integers(0, len(data))] = rng.integers(0, 256)
    return data
def xy(data, a, b):
    xs = np.stack([data[i:i + L] for i in range(a, b, L)]); ys = np.stack([data[i + 1:i + 1 + L] for i in range(a, b, L)])
    return t.as_tensor(xs).long(), t.as_tensor(ys).long()
def ce(m, X, Y):
    with t.no_grad(): return float(t.nn.functional.cross_entropy(m.forward_seq(X.to(m.device)).reshape(-1, 256), Y.to(m.device).reshape(-1)))
def train(steps=60, *, mod=None, lr=3e-3, wd=1e-4, beta2=0.999, opt_kw={}, lr_scale=None, extra_loss=None, data=None):
    """Train a fresh model on the toy; return (model, held-out X, Y). `mod` = patched copy of
    hagi.models.optimal_lm; `lr_scale(step)` → multiplier; `extra_loss(model, step)` → term added to the loss."""
    mod = mod or om; t.manual_seed(0); data = toy_data() if data is None else data; m = mod.HagiOptimalLM()
    opt = mod.HybridMuonAdamW(*m.matrix_and_vec_params(), lr_muon=0.0, lr_adam=lr, momentum=0.0, wd=wd, beta2=beta2, **opt_kw); opt.names = m.param_names()
    X, Y = xy(data, 0, 2048); Xv, Yv = xy(data, 3000, 4000)
    for s in range(steps):
        if lr_scale: opt.set_lr_scale(lr_scale(s))
        opt.zero_grad(); loss = t.nn.functional.cross_entropy(m.forward_seq(X).reshape(-1, 256), Y.to(m.device).reshape(-1))
        if extra_loss: loss = loss + extra_loss(m, s)
        loss.backward(); opt.step()
    return m, Xv, Yv
def run(mod=None, steps=60, **kw):
    """Held-out CE after `train`."""
    m, Xv, Yv = train(steps, mod=mod, **kw); return ce(m, Xv, Yv)
