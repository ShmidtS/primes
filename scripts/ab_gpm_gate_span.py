"""A/B: the gate model (hagi/core/neural) cannot learn after its first consolidation.

Executes the REAL `consolidate_subspace_gpu` and `train_task_ef21_muon_gpu` (gpu.py,
imported by path; CUDA required) on poly features cut/padded to 16 columns exactly as
neural.py:667-674 does. The basis U is the right singular subspace of the same F the
gradient g = F^T e is built from, so g is in span U for ANY data and projOut kills it.
Formal: Hagi.Step.GPM.projOut_span_eq_zero.
"""
import importlib.util, numpy as np, torch as t, ast, os
spec = importlib.util.spec_from_file_location("hg", "C:/HAGI_v2/hagi/base/gpu.py"); hg = importlib.util.module_from_spec(spec); spec.loader.exec_module(hg)
f = hg.consolidate_subspace_gpu
# real train function: find the def that contains `proj(`
src = open("C:/HAGI_v2/hagi/base/gpu.py", encoding="utf-8").read(); tree = ast.parse(src)
fn = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and any(isinstance(x, ast.FunctionDef) and x.name == "proj" for x in ast.walk(n)))
print("train fn:", fn.name)
import typing; ns = {"np": np, "t": t, "os": os, "Any": typing.Any, "Callable": typing.Callable}
exec(ast.get_source_segment(src, fn), ns)
for name in ("_newton_schulz_torch",):
    n2 = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == name); exec(ast.get_source_segment(src, n2), ns)
ns["_torch"] = hg._torch; train = ns[fn.name]
def polyfeats(x):
    n, d = x.shape; fs = [np.ones((n,1))] + [x[:, i:i+1] for i in range(d)]
    for i in range(d):
        for j in range(i, d): fs.append((x[:, i]*x[:, j])[:, None])
    F = np.hstack(fs); return np.pad(F, ((0,0),(0,max(0,16-F.shape[1]))))[:, :16] if F.shape[1] < 16 else F[:, :16]
rng = np.random.default_rng(0)
print("arity | basis rank | MSE before | MSE after 15 steps (fresh W, WITH basis) | without basis | grad kept |P g|/|g|")
for d in (2, 4, 5):
    x = rng.normal(size=(300, d)); F = polyfeats(x); w_true = rng.normal(size=(F.shape[1], 1)); y = F @ w_true + 0.01*rng.normal(size=(300,1))
    U = f(F, np.zeros((16, 0)), 0.995)
    W0 = np.zeros((16, 1)); V0 = np.zeros_like(W0)
    m0 = float(np.mean((F @ W0 - y)**2))
    W1, V1, m1 = train(W0.copy(), V0.copy(), U, F, y, steps=15, lr=0.15)
    W2, V2, m2 = train(W0.copy(), V0.copy(), np.zeros((16, 0)), F, y, steps=15, lr=0.15)
    g = F.T @ (F @ W0 - y); gp = g - U @ (U.T @ g)
    print("  %d   | %2d         | %.4f     | %.4f                               | %.4f        | %.3f" % (d, U.shape[1], m0, m1, m2, np.linalg.norm(gp)/np.linalg.norm(g)))
