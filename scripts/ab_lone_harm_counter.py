import numpy as np
rng = np.random.default_rng(0)
def sim(n_domains, n_intakes, p_harm, rule, B=4000):
    """each intake harms ONE uniformly random domain with prob p_harm (the WORST_LONE case, proven);
    rule 'cumulative': hits += 1, forgotten at >= 2 (the applied code: counter never reset);
    rule 'consecutive' (as the code comment says): reset to 0 on an intake that does not harm this domain."""
    marked = 0
    for _ in range(B):
        hits = np.zeros(n_domains, int); fog = np.zeros(n_domains, bool)
        for _ in range(n_intakes):
            j = rng.integers(n_domains) if rng.random() < p_harm else -1
            if rule == "cumulative":
                if j >= 0: hits[j] += 1
            else:
                hits[:] = 0
                if j >= 0: hits[j] = 1
            fog |= hits >= 2
        marked += fog.sum()
    return marked / B / n_domains
print("fraction of domains marked 'forgotten' (sent to retry) - the harm is random, not persistent")
print("domains | intakes | p_harm/intake | cumulative counter (CODE) | consecutive (comment) | ratio")
for n, N, p in ((50, 36, 0.2), (186, 36, 0.2), (186, 100, 0.2), (186, 36, 0.05), (186, 100, 0.05)):
    a, b = sim(n, N, p, "cumulative"), sim(n, N, p, "consecutive")
    print("  %3d   |  %3d    | %.2f           | %.3f                     | %.4f                 | %.0fx" % (n, N, p, a, b, (a / b) if b > 0 else float("inf")))
