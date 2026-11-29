"""warmup = 2/(1-beta2) iterations (Ma & Yarats, AAAI 2021) => beta2 <= 1 - 2/T for a horizon T.
Sweep beta2 at fixed T on the toy; rule warmup vs none.  Run from HAGI_v2's root."""
import toy_common as c
T = 60
for b2 in (0.999, 0.99, 0.967, 0.95, 0.9):
    wu = min(T, 2 / (1 - b2)); rule = lambda s, wu=wu: 0.2 + 0.8 * (s + 1) / wu if s < wu else 1.0
    print(f"T={T} beta2={b2}: rule warmup {2/(1-b2):.0f} iters (capped {wu:.0f}) -> CE {c.run(c.om, T, beta2=b2, lr_scale=rule):.4f} | no warmup CE {c.run(c.om, T, beta2=b2):.4f}")
