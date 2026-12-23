"""A/B: `_fiber_joint_newton` Hessian on the CURRENT HAGI_v2 line
(`E2 - ger(E1, E1)`) vs the exact covariance (`E2 - sum_{b,t} e e^T`).

Executes the real `_fiber_fields` (z_k = s_k[b,t] * v_k[v]) extracted by `ast`
from C:/HAGI_v2 (read-only). Numeric second derivative (reduction="sum", f64)
is the arbiter.

Finding (2026-12-23, HEAD 6378a3c): the raw code Hessian is NOT PSD when the
model is confident: at logit margin 8 its smallest eigenvalue is -65.7 (exact:
+2.0), and one Newton step leaves CE unchanged (0.0923 -> 0.0923) while the
exact Hessian improves it (-> 0.0918). With random logits the defect is nearly
invisible (<= 1e-4 nat) - that is the negative control, not a pass.
"""
import ast, os, torch as t
src = open('C:/HAGI_v2/hagi/models/optimal_lm.py', encoding='utf-8').read()
tree = ast.parse(src); ns = {"t": t, "os": os}
for node in tree.body:
    if isinstance(node, ast.FunctionDef) and node.name in ("_fiber_fields",):
        exec(ast.get_source_segment(src, node), ns)
def run(corr, seed=0):
    global SHARP
    t.manual_seed(seed)
    B, T, V, K, H = 8, 16, 256, 5, 64
    base = t.randn(B, T, 1, dtype=t.double)                 # shared hidden drive -> correlated s_k
    h_adj = corr * base + (1 - corr) ** 0.5 * t.randn(B, T, H, dtype=t.double)
    u_list = [t.randn(H, dtype=t.double) for _ in range(3)] + [t.randn(2000, dtype=t.double), None]
    bx = t.randint(0, 2000, (B, T)); v = t.randn(K, V, dtype=t.double) * 0.3
    zk = ns["_fiber_fields"](u_list, h_adj, bx, v)
    m = SHARP
    lg = (t.randn(B, T, V) * 0.5).double(); top = t.randint(0, V, (B, T))
    lg.scatter_(2, top[:, :, None], float(m)); by = top   # model confident & (mostly) right, varies per position
    p = t.softmax(lg, -1)
    E1 = t.einsum("btv,kbtv->k", p, zk); E2 = t.einsum("btv,ibtv,jbtv->ij", p, zk, zk); e = t.einsum("btv,kbtv->btk", p, zk)
    Hc = E2 - t.ger(E1, E1); He = E2 - t.einsum("bti,btj->ij", e, e)
    ec = t.linalg.eigvalsh(0.5*(Hc+Hc.T)); ee = t.linalg.eigvalsh(0.5*(He+He.T))
    # Newton step quality (full function, 1 step), damping as in code
    def ce(a): return t.nn.functional.cross_entropy((lg + t.einsum("k,kbtv->btv", a, zk)).reshape(-1, V), by.reshape(-1))
    a0 = t.zeros(K, dtype=t.double); Ey = zk.gather(3, by[None,:,:,None].expand(K,-1,-1,1)).reshape(K,-1).sum(-1)
    def damp(M): M = 0.5*(M+M.T); return M + (1e-6*t.diagonal(M).mean().abs().clamp(min=1e-12)+1e-9)*t.eye(K, dtype=t.double)
    out = {}
    for n, M in (("code", Hc), ("exact", He)):
        st = t.linalg.solve(damp(M), E1 - Ey); st = st * min(1.0, 4.0/max(float(st.norm()), 1e-12))
        out[n] = float(ce(a0 - st))
    return float(ce(a0)), out["code"], out["exact"], [round(float(x),1) for x in ec[:2]], [round(float(x),1) for x in ee[:2]]
for SHARP in (2.0, 8.0):
  print("== logit margin", SHARP)
  print("corr  CE0     after 1 Newton step: code     exact   | 2 smallest eig: code        exact")
  for c in (0.0, 0.9):
    r = run(c); print("  %.2f  %.4f   %.4f   %.4f   | %s   %s" % (c, r[0], r[1], r[2], r[3], r[4]))
