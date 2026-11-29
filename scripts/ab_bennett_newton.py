import numpy as np
rng = np.random.default_rng(0)
iters = []
for _ in range(2000):
    B = 16; A = rng.uniform(0.01, 1)
    V = rng.uniform(0.01, 2, B); Mp = np.sqrt(V) * rng.uniform(1, 6)
    f = lambda e: -A + np.mean(V / Mp * (np.exp(e * Mp) - 1))
    df = lambda e: np.mean(V * np.exp(e * Mp))
    e = np.log(1 + A * Mp.min() / V.max()) / Mp.min()
    k = 0
    while abs(f(e)) > 1e-12 * A and k < 50:
        e = max(e - f(e) / df(e), 0); k += 1
    iters.append(k)
    assert abs(f(e)) < 1e-9 * A
print("Newton iterations: median", np.median(iters), "p90", np.percentile(iters, 90), "max", max(iters))
# importance sampling: q_i ∝ ||g_i|| minimises Var of unbiased mean estimate (scalar g)
g = rng.standard_normal(64)
q_opt = np.abs(g) / np.abs(g).sum()
var = lambda q: np.sum(g ** 2 / q) / len(g) ** 2 - g.mean() ** 2
print("Var uniform %.4f  Var q∝|g| %.4f" % (var(np.ones(64) / 64), var(q_opt)))
