"""MixWeights.lean on the real code (HAGI_v2 b0730e8).  Inference: mixture CE as a function of the
neuron weight W on a hold-out stream (neuron p from the trained model, symbolic q from
MirrorHedgeStreamPredictor alone) — convex, argmin is a property of the stream.  Training: neuron
hold-out CE when trained through the mixture vs plain CE, and vs CE with lr·⟨W·p/m⟩.
Run from HAGI_v2's root:  PYTHONIOENCODING=utf-8 HAGI_OLD_GATE=0 python C:/primes/scripts/ab_mix_w.py"""
import os, sys, numpy as np, torch as t, toy_common as c
sys.path.insert(0, "."); from hagi.models.optimal_lm import MirrorHedgeStreamPredictor
data = c.toy_data().tobytes()
def run(W, lr):
    os.environ["HAGI_MIX_W"] = str(W); t.manual_seed(0); m = c.om.HagiOptimalLM()
    r = m.train_optimal(data, epochs=2, batch=16, seq_len=64, lr_adam=lr, holdout=0.15, log_every=0)
    return r["holdout_neuro_ce"], m
_, m = run(1.0, 3e-3)
n = len(data); h0 = int(n * 0.85); seq = data[h0:]; k = m.k
X = t.as_tensor(np.stack([np.frombuffer(seq[i:i + k], np.uint8).astype(np.int64) for i in range(0, len(seq) - k - 1, k)])).long()
with t.no_grad(): P = t.softmax(m.forward_seq(X)[:, -1].float(), -1).cpu().numpy()
y = np.array([seq[i + k] for i in range(0, len(seq) - k - 1, k)])
Pr = MirrorHedgeStreamPredictor(None)
for b in seq[:k]: Pr.update(int(b))
q = []
for j in range(len(y)):
    pq = np.maximum(Pr.predict_probs(), 1e-12); q.append(pq[y[j]] / pq.sum()); Pr.update(int(y[j]))
q = np.array(q); p = P[np.arange(len(y)), y]
print(f"hold-out: neuron CE {-np.log(p).mean():.4f}  symbolic CE {-np.log(q).mean():.4f}  share q<p {np.mean(q < p):.2f}")
Wg = np.linspace(0, 1, 21); F = np.array([-(np.log(np.maximum(W * p + (1 - W) * q, 1e-12))).mean() for W in Wg])
print("inference mixture CE by W: " + " ".join(f"{W:.2f}:{v:.3f}" for W, v in zip(Wg[::5], F[::5])) + f" | argmin W={Wg[F.argmin()]:.2f} CE={F.min():.4f} | convex: {bool((np.diff(F, 2) >= -1e-12).all())}")
for W in (0.6, 0.4):
    f = W * p / (W * p + (1 - W) * q); print(f"training position weight W·p/m at W={W}: mean {f.mean():.3f} median {np.median(f):.3f} min {f.min():.3f}")
for W, lr in ((1.0, 3e-3), (0.6, 3e-3), (0.6, 3e-3 * 0.58), (0.4, 3e-3)):
    nh, _ = run(W, lr); print(f"trained W={W} lr={lr:.1e}: hold-out neuron CE {nh:.4f}")
