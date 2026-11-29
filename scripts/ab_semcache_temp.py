"""SemCache temperature T (HAGI_v2: softmax of cosine sims / 0.02): sweep on the surrogate of
ab_semcache_logmix.py (log mix, λ=0.3, k=8).  Is 0.02 a derived quantity or a free constant?"""
import numpy as np
rng = np.random.default_rng(0)
tmpl = rng.integers(0, 256, 32); data = np.tile(tmpl, 128)
for _ in range(200): data[rng.integers(0, len(data))] = rng.integers(0, 256)
ctx = 16; TEMP = [0.002, 0.005, 0.02, 0.05, 0.1, 0.3, 1.0]
mem_h, mem_b = [], []; res = {T: 0.0 for T in TEMP}; nn = 0
for i in range(2048, len(data) - 1):
    x = data[i - ctx:i].astype(float)
    if len(mem_h) >= 8:
        H = np.stack(mem_h); sims = H @ x / (np.linalg.norm(H, axis=1) * np.linalg.norm(x) + 1e-9)
        idx = np.argpartition(-sims, 7)[:8]
        p = np.exp(-((np.arange(256) - data[i + 1]) % 256) ** 2 / 50.0); p /= p.sum(); lam = 0.3; nn += 1
        for T in TEMP:
            w = np.exp((sims[idx] - sims[idx].max()) / T); w /= w.sum()
            q = np.zeros(256); np.add.at(q, [mem_b[j] for j in idx], w); q = np.maximum(q, 1e-9); q /= q.sum()
            lg = q ** lam * p ** (1 - lam); lg /= lg.sum(); res[T] += -np.log(lg[data[i + 1]])
    mem_h.append(x); mem_b.append(int(data[i + 1]))
print("log-mix CE by T: " + "  ".join(f"T={T}:{v/nn:.4f}" for T, v in res.items()))
