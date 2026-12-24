"""A/B: disjoint feature blocks let GPM keep A AND learn B (PRIORITY-FIXES P0-2).

REAL train_task_ef21_muon_gpu + consolidate_subspace_gpu (gpu.py by path; CUDA). Two tasks
A -> B on shared poly features: B frozen (65.676). With disjoint 16-column blocks (only
the bias column shared), memory = A's block: A stays 1.251, B 33.06 -> 5.33. Cost: gate
parameters grow linearly with the number of tasks (32 for two instead of 16).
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
xA = rng.normal(size=(n, d)); FA = polyfeats(xA); wA = rng.normal(size=(16,1)); yA = FA @ wA + 0.01*rng.normal(size=(n,1))
xB = rng.normal(size=(n, d)); FB = polyfeats(xB); wB = rng.normal(size=(16,1)); yB = FB @ wB + 0.01*rng.normal(size=(n,1))
W = np.zeros((16,1)); V = np.zeros((16,1)); W, V, _ = train(W, V, np.zeros((16,0)), FA, yA, steps=15, lr=0.15)
a0 = mse(FA, yA, W); b0 = mse(FB, yB, W); print("after A only: A %.3f, B %.3f" % (a0, b0))
# DISJOINT FEATURES: widen to 32 cols, task k uses its own 16-col block (bias shared via col 0 only)
FA2 = np.hstack([FA, np.zeros((n, 16))]); FB2 = np.hstack([np.zeros((n, 16)), FB[:, 1:]]); FB2 = np.pad(FB2, ((0,0),(0,32 - FB2.shape[1]))); FB2[:, 0] = 1.0   # B keeps shared bias col 0, own cols 16..31
W2 = np.vstack([W, np.zeros((16,1))]); V2 = np.vstack([V, np.zeros((16,1))])
U = cons(FA2, np.zeros((32,0)), 0.995)                       # memory = A's block (rank 10)
W2, V2, _ = train(W2, V2, U, FB2, yB, steps=15, lr=0.15)
print("disjoint blocks (32 cols): A %.3f (was %.3f) | B %.3f (before %.3f) | rank U %d" % (mse(FA2, yA, W2), a0, mse(FB2, yB, W2), mse(FB2, yB, np.vstack([W, np.zeros((16,1))])), U.shape[1]))
# cost: params doubled. Alternative with SAME param count: random orthogonal rotation of B's features before A's span is fixed? (not meaningful) -> instead: mask B's gradient to the complement only (code path already does this) and accept.
