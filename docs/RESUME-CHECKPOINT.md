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
  Head at last check `497d20e`.

## State

- Every commit passes the full battery; Freeze 9812 declarations. Caveat:
  `declarations.lock` is gitignored — on a fresh clone Freeze writes a new lock
  and passes without comparing; the guarantee lives only on this machine.
- HAGI_v2 head at last check `d9d4376` (CKPT_DIR restore; no theory). Prior `be90e38` (Hedge η 0.25→0.05: restores `mwu_sqrt_bound` premise η·ℓ ≤ 1/2 at clip 10). Prior `750f0c2` (a-priori certified step via endpoint remainder — our batch majorizer; snapshot|EMA by paired radius; worst_growth on Clipped-EB). Prior `7f7cd41` (self-coder: AST einsum→matmul with subprocess autotest + .bak rollback; e2a077b: paired_margin_eb_clipped via our `clip_lower_one_sided`, SemCache zero-pad via `cosSim_zeroPad_invariant`, `_proj_out` side-by-shape fix — certified consistent with `rhoFree` column-basis convention). Prior `3d0e8e4` (Polar-Express X2·(X2·X) factorization, −25 % FLOPs; pure `Matrix.mul_assoc`). Prior `55edeff` (Hadamard via cohSq for `emb` only, per `two_stage_rot_both`; stable window grid; paired-anchor radius 0.517 → 0.0025; HAGI_PAIRED_ANCHOR flag removed = default). Prior `1e2d126`: HAGI_RADIUS=wr heuristic + HAGI_MOMENTUM_RESET, both default off. Live from our theory: paired EB gate,
  MixWeights (54), rho_free growth trigger (57), Hadamard via cohSq only on
  `emb` only (56 LIVE per `two_stage_rot_both`; global rotation withdrawn), two-condition selection (0cfb555, point thresholds).
- Closed by the code agent: BUG 49 (f5c549a), double-counted stage-2 bytes
  (393bd0f), bitwise encoder = decoder (d9678b1).
- Open with the code agent: PAIRED_ANCHOR default + α per domain (13 shifted),
  Bonferroni kept at 16 knowingly (certificate ≤ (m/16)α, a89e1d5), 55 (M₊ and
  the root instead of η*), 58 (JVP step), J₃ gate (81d8a40 logs only), rotated
  stage-2 residual, measurements L / τ / Δ*.
- Parked (classical, plumbing-heavy): Catoni ψ-estimator concentration (44 is
  n* only), Newton-from-above, radius convexity in w (deriv2), Frobenius step of
  `two_stage_rot_both` (`Hᵀ·H = 1` from `H·Hᵀ = 1`).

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
- Hidden declarations pass CI: a docstring without `-/` absorbs the next theorem;
  a nested `namespace X` inside `namespace X` renames everything after it to
  `X.X.*`. After adding theorems, run a probe `#check` from an importing file
  (`.tmp/chk.lean`) — `lake build` of another module does not refresh the olean.
- A recommendation that fails a realistic A/B is withdrawn with the measured
  reason (56 global: +6.8 nat; 56 block-wise: +3.55 → +4.15 with stage 2;
  weighted Bonferroni: weights do not transfer OOS). Theory stays; advice goes.
- When the code agent disputes a hypothesis with a number (ebda232: 501 domains,
  rejections trigger at α/501 too), correct the record — do not average.
- Lean 4.36: `∑ i ∈ S` syntax; `field_simp` closes silently; `mul_le_mul_of_nonneg_right`;
  `Real.sqrt_le_iff` (iff, no args); `Finset.sum_range_add`; `div_lt_div_iff_of_pos_left`.

## Continue

1. New HAGI_v2 commit → read the diff, find the Lean model, probe in `.tmp/`,
   add to the sibling module, CI, commit, check the call site.
2. No new commit → measure the next free constant on the real code
   (`scripts/ab_*.py` on `toy_common.train` — one seed/data/loop, numbers stay
   comparable), formalise only what the measurement supports.
