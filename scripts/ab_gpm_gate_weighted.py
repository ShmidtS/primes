"""A/B: weight-weighted / top-k bases do NOT rescue the frozen gate (PRIORITY-FIXES P0-2).

REAL train_task_ef21_muon_gpu + consolidate_subspace_gpu (gpu.py by path; CUDA). Basis built
from poly features F scaled by |W_old|^p, or from the top-4 |W_old| coordinate rows, vs the
code's basis from F. Six seeds, ratios after training B (A: want ~1, B: want << 1):
code A 1.00 / B 1.00 (frozen); |W|^2: A 4.37 / B 0.72; |W|^4: A 7.88 / B 0.51; top-k rows:
A 7.25 / B 0.56. Fourth independent confirmation: on SHARED features no GPM basis gives
both. Option space for the gate is closed; only the design choice remains.
"""
import importlib.util, numpy as np, torch as t, ast, os, typing
spec = importlib.util.spec_from_file_location("hg", "C:/HAGI_v2/hagi/base/gpu.py"); hg = importlib.util.module_from_spec(spec); spec.loader.exec_module(hg)
src = open("C:/HAGI_v2/hagi/base/gpu.py", encoding="utf-8").read(); tree = ast.parse(src)
ns = {"np": np, "t": t, "os": os, "Any": typing.Any, "Callable": typing.Callable, "_torch": hg._torch}
for n in tree.body:
    if isinstance(n, ast.FunctionDef) and n.name in ("train_task_ef21_muon_gpu", "_newton_schulz_torch"): exec(ast.get_source_segment(src, n), ns)
train = ns["train_task_ef21_muon_gpu"]; cons = hg.consolidate_subspace_gpu
def polyfeats(x):
    n, d = x.shape; fs = [np.ones((n,1))] + [x[:, i:i+1] for i in range(d)]
    for i in range(d):
        for j in range(i, d): fs.append((x[:, i]*x[:, j])[:, None])
    F = np.hstack(fs); return np.pad(F, ((0,0),(0,max(0,16-F.shape[1]))))[:, :16] if F.shape[1] < 16 else F[:, :16]
def mse(F, y, W): return float(np.mean((F @ W - y)**2))
res = {k: [] for k in ("code", "w=|W|^2", "w=|W|^4", "topk rows")}
rng0 = np.random.default_rng(0); n, d = 300, 3
for seed in range(6):
    rng = np.random.default_rng(seed); xA = rng.normal(size=(n, d)); FA = polyfeats(xA); wA = rng.normal(size=(16,1)); yA = FA @ wA + 0.01*rng.normal(size=(n,1))
    xB = rng.normal(size=(n, d)); FB = polyfeats(xB); wB = rng.normal(size=(16,1)); yB = FB @ wB + 0.01*rng.normal(size=(n,1))
    W = np.zeros((16,1)); V = np.zeros((16,1)); W, V, _ = train(W, V, np.zeros((16,0)), FA, yA, steps=15, lr=0.15); a0 = mse(FA, yA, W); bB = mse(FB, yB, W)
    aw = np.abs(W[:, 0])
    for name, U in (("code", cons(FA, np.zeros((16,0)), 0.995)), ("w=|W|^2", cons(FA * (aw**2)[None, :], np.zeros((16,0)), 0.995)), ("w=|W|^4", cons(FA * (aw**4)[None, :], np.zeros((16,0)), 0.995)),
                    ("topk rows", np.eye(16)[:, np.argsort(-aw)[:4]])):
        W2, V2, _ = train(W.copy(), V.copy(), U, FB, yB, steps=15, lr=0.15)
        res[name].append((mse(FA, yA, W2)/a0, mse(FB, yB, W2)/bB))
print("basis rule        | A after / A before (want ~1) | B after / B before (want << 1) | over 6 seeds")
for k, v in res.items():
    v = np.array(v); print("  %-16s | %.2f (max %.2f)             | %.2f (min %.2f)" % (k, v[:,0].mean(), v[:,0].max(), v[:,1].mean(), v[:,1].min()))
