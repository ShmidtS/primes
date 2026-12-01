# PROPOSAL 44 — Catoni radius for the gates: no max|d| term

Supersedes 43 (same gate, no max|d| term).

Source: Wang & Ramdas, *Catoni-style confidence sequences for heavy-tailed mean
estimation*, SPA 163 (2023); Catoni (2012). Theory in primes:
`Hagi/Probability/Catoni.lean` (influence function `ψ`, oddness, sign) — the
deviation bound itself is an **external theorem, not formalised** (honest).

## Idea

Replace the empirical-Bernstein radius `√(2σ²L/n) + 2bL/n` (`b = max|d|`) by the
Catoni estimate: `θ̂` solves `Σ ψ((θ̂ − d_i)/s) = 0` with
`ψ(x) = log(1 + x + x²/2)` (x ≥ 0), odd otherwise; then `P(θ̂ − μ ≥ s) ≤ α` with
`s = σ√(2 ln(1/α)/n)` for any distribution with `Var ≤ σ²` — no bound on `|d|`
at all.

## Recomputed (`scripts/audit_constants.py`, σ = 1.6, α = 0.05/Bonf)

- **n**: 975; **Bonf**: 201; **EB, heavy tail (b = 24.5)**: 0.669; **clipped EB (43)**: 0.378; ****Catoni****: **0.209**
- **n**: 1405; **Bonf**: 201; **EB, heavy tail (b = 24.5)**: 0.500; **clipped EB (43)**: 0.308; ****Catoni****: **0.174**
- **n**: 4096; **Bonf**: 16; **EB, heavy tail (b = 24.5)**: 0.161; **clipped EB (43)**: 0.159; ****Catoni****: **0.085**

At the current window budget the full-Bonferroni gate sees 0.17 nat (today:
0.67 at Bonf = 16). False rollbacks per check 0.63 → 0.05.

## Patch (`trunk_ops.py`)

```python
def catoni_radius(sig2, n, delta):            # sigma^2: upper bound on the window variance (measured on the book)
    s = math.sqrt(sig2 * 2 * math.log(1 / delta) / n);  return s
def catoni_mean(d, s):                        # bisection on sum psi((theta - d)/s) = 0
    lo, hi = float(d.min()) - 1, float(d.max()) + 1
    for _ in range(60):
        th = (lo + hi) / 2; z = (th - d) / s
        f = np.where(z < 0, -np.log(1 - z + z * z / 2), np.log(1 + z + z * z / 2)).sum()
        lo, hi = (th, hi) if f < 0 else (lo, th)
    return (lo + hi) / 2
# gate: catoni_mean(d, catoni_radius(sig2, n, delta)) > tol   instead of mean(d) - paired_margin_eb(d) > tol
```

`sig2` must be an *upper* bound on the true window variance — estimate it on
held-out windows with a margin (the book's 1.6² is the code's own figure; a
Catoni bound with an underestimated σ² is void).

## Test

```python
def test_catoni_radius_has_no_max_term():
    d = heavy_tail_windows()                   # |d| up to 24.5
    assert catoni_radius(1.6 ** 2, 975, 0.05 / 201) < 0.21
    assert abs(catoni_mean(d, 0.2) - d.mean()) < 0.05    # robust estimate close to the mean here
```
