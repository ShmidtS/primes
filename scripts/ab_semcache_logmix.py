"""kNN-LM (Khandelwal et al. 2020) interpolates in log space: p ∝ p_knn^λ·p_lm^(1-λ);
HAGI_v2 SemCache mixes linearly: (1−λ)·mix + λ·q.  Which is better on byte-like
streams with a calibrated λ?  Surrogate: true distribution = noisy template stream;
p_lm = true with temperature error; q = kNN vote from past windows (k = 8, T = 0.02)."""
import numpy as np
rng = np.random.default_rng(0)
tmpl = rng.integers(0, 256, 32); data = np.tile(tmpl, 128)
for _ in range(200): data[rng.integers(0, len(data))] = rng.integers(0, 256)
ctx = 16
def onehot(b):
    e = np.zeros(256); e[b] = 1; return e
mem_h, mem_b = [], []
ce_lin = ce_log = ce_base = 0.0; n = 0
for i in range(2048, len(data) - 1):
    x = data[i - ctx:i].astype(float)
    if len(mem_h) >= 8:
        H = np.stack(mem_h); sims = H @ x / (np.linalg.norm(H, axis=1) * np.linalg.norm(x) + 1e-9)
        idx = np.argpartition(-sims, 7)[:8]; w = np.exp((sims[idx] - sims[idx].max()) / 0.02); w /= w.sum()
        q = np.zeros(256); np.add.at(q, [mem_b[j] for j in idx], w); q = np.maximum(q, 1e-9); q /= q.sum()
        # surrogate LM: peeks at the template with noise (entropy ~1.5 nat) — a weak-ish LM
        p = np.exp(-((np.arange(256) - data[i + 1]) % 256) ** 2 / 50.0); p /= p.sum()
        lam = 0.3
        base = p[data[i + 1]]; lin = (1 - lam) * p + lam * q
        lg = q ** lam * p ** (1 - lam); lg /= lg.sum()
        ce_base += -np.log(base); ce_lin += -np.log(lin[data[i + 1]]); ce_log += -np.log(lg[data[i + 1]]); n += 1
    mem_h.append(x); mem_b.append(int(data[i + 1]))
print(f"n={n}  CE base {ce_base/n:.4f}  linear mix {ce_lin/n:.4f}  log mix {ce_log/n:.4f}")
