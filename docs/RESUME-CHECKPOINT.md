# Resume checkpoint

Map, not source of truth: git is. Theory map — `docs/UNIFIED-THEORY.md`;
module index — `STATUS.md`; statuses — `docs/PROPOSAL-index.md`; what the code
agent should do — `docs/TO-CODE-AGENT-constants.md`.

## Where

- `C:\primes`: Lean 4.36 / Mathlib. CI = `bash scripts/ci.sh` with
  `export PATH="/c/Users/shmid/lean-toolchains/lean-4.36.0-windows/bin:$PATH"`
  (without it lake fails on Batteries — false BUILD FAIL). Commit only after
  `CI: PASS`; `.tmp/` is scratch (gitignored).
- `C:\HAGI_v2` (reference implementation): READ-ONLY, another agent.
- Registries (palomar-registry, lefttosolve.com) hold combinatorics/number theory;
  no Catoni/EB/hedge/rate-distortion there (checked 2026-11-29) — do not re-search for ML theory.
  Head at last check `3b05d9a`.

## State

- Every commit passes the full battery; Freeze 9741 declarations. Caveat:
  `declarations.lock` is gitignored — on a fresh clone Freeze writes a new lock
  and passes without comparing; the guarantee lives only on this machine.
- Waiting on the code agent: BUG 49 (grow_width eps), 44/43 (gate radius),
  53 (snapshot|ema radius), audit items 3–6. Found by measurement, delivered
  in `TO-CODE-AGENT-constants.md`.

## Rules learned (failures behind them in git)

- A numeric constant in a proposal is a claim: measure against the real
  function before submitting; when a recommendation fails, withdraw it
  explicitly (52, AdamMAD, Fisher scale with I = 1).
- "Accepted" ≠ "wired", and grep is not proof: `rg '\.ema\b'` missed
  `getattr(opt, "ema")` — read the call sites before calling code dead.
- A coded-size loss term pays CE unless the exporter is an entropy coder
  (`CodedSizeQAT.fixed_length_gap`; 37 reverted +0.32 nat).
- Before `write` to a new .lean path: `git ls-tree HEAD <path>`.
- On a revert: log a re-approval condition; do not resubmit blind.
- DocLint R4: no backticked non-Lean names in docstrings; R5: every number is a
  file literal or marked «измерено». Docstrings must not contain `-/`.
- Lean 4.36: `∑ i ∈ S` syntax; `field_simp` closes silently; `mul_le_mul_of_nonneg_right`;
  `Real.sqrt_le_iff` (iff, no args); `Finset.sum_range_add`; `div_lt_div_iff_of_pos_left`.

## Continue

1. New HAGI_v2 commit → read the diff, find the Lean model, probe in `.tmp/`,
   add to the sibling module, CI, commit, check the call site.
2. No new commit → measure the next free constant on the real code
   (`scripts/ab_*.py` on `toy_common.train` — one seed/data/loop, numbers stay
   comparable), formalise only what the measurement supports.
