"""A/B: fix options for the frozen gate model (PRIORITY-FIXES P0-2).

Two tasks A -> B (arity 3, 15 steps each) on the REAL train_task_ef21_muon_gpu and
consolidate_subspace_gpu (gpu.py imported by path; CUDA). Prints MSE on A and B after
training B for: no consolidation / code (U from inputs F) / U from "outputs" /
rank-capped U. Finding: no GPM variant gives both "A kept" and "B learned" because A and
B share row space F. The "outputs" option (an earlier, unmeasured recommendation) loses
both - retracted.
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
rng = np.random.default_rng(0); n, d = 300, 3
def task():
    x = rng.normal(size=(n, d)); F = polyfeats(x); w = rng.normal(size=(16, 1)); return F, F @ w + 0.01*rng.normal(size=(n,1)), w
FA, yA, wA = task(); FB, yB, wB = task()
def run(name, basis_of):
    W = np.zeros((16,1)); V = np.zeros((16,1))
    W, V, _ = train(W, V, np.zeros((16,0)), FA, yA, steps=15, lr=0.15); a0 = mse(FA, yA, W)
    U = basis_of(FA, yA, W)
    W, V, _ = train(W, V, U, FB, yB, steps=15, lr=0.15)
    print("  %-28s | A: %.3f -> %.3f | B: %.3f -> %.3f | rank U %2d" % (name, a0, mse(FA,yA,W), mse(FB,yB,W) + 0, mse(FB,yB,W), U.shape[1]) if False else
          "  %-28s | A after: %.3f (was %.3f) | B after: %.3f (start ~%.1f) | rank U %2d" % (name, mse(FA,yA,W), a0, mse(FB,yB,W), mse(FB,yB,np.zeros((16,1))), U.shape[1]))
b0 = mse(FB, yB, np.zeros((16,1)))
print("MSE on B before any B-training (after A):")
W = np.zeros((16,1)); V = np.zeros((16,1)); W, V, _ = train(W, V, np.zeros((16,0)), FA, yA, steps=15, lr=0.15); print("  %.3f" % mse(FB, yB, W))
run("(v) no consolidation", lambda F, y, W: np.zeros((16,0)))
run("(code) U from inputs F", lambda F, y, W: cons(F, np.zeros((16,0)), 0.995))
run("(a) U from outputs' rows", lambda F, y, W: cons((F @ W).T @ F, np.zeros((16,0)), 0.995))   # 16x16: row space of (F W)^T F ~ directions of W that matter
run("(b) rank cap 65% (inputs)", lambda F, y, W: cons(F, np.zeros((16,0)), 0.995)[:, :int(0.65*16)])
