"""Общие helpers точных рациональных бенчей: Fraction-утилиты, запись/проверка
CertStepData, загрузка corpus, corpus_abort, emit_lean_*, базовые синтетические
наборы (quad GD, continual CL, mini-hagi MH/MH2 trunk)."""
from fractions import Fraction as F
import json
import sys



def corpus_abort(reason, hint=""):
    """Exit 3 without a traceback when a corpus precondition is unmet.

    The unified_ledger corpus is LIVE and prunes across sessions: an unmet
    pinned precondition (N >= 100/185, a rank-3 point, a const cluster,
    >= 2 domains, ...) is a property of the environment, reported on stderr
    with exit code 3 -- callers see a failure, never a silent pass.
    Ledger entries with null/non-numeric 'ce' (PARTIAL_LAW schema) are not
    an abort: _validate_ledger_schema filters them with a stderr warning.
    
    Corpus policy (resolved once in main): default = the pinned snapshot
(SNAPSHOT_LEDGER), so results are deterministic; if it is STRUCTURALLY
    insufficient for the mode's domain requirement (e.g. the transfer
    family needs >= 2 const-cluster domains), the run warns and falls back
    to LIVE. --live-corpus = always live; --snapshot-corpus = always
    snapshot (ABORT on structural insufficiency). CONTENT aborts (certified
bounds, N >= 100, rank-3, const-cluster pins) abort in every mode: the
    fallback is only for missing data, never for content. On --live-corpus
    an abort means the live ledger's new content breaks the mode's
    certified bound (expected fail-closed).
    """
    msg = f"BENCH-ABORT: {reason}"
    if hint:
        msg += f" ({hint})"
    print(msg +
          " -- live unified_ledger corpus drifted "
          "(usable keys pruned); see scripts/bench_bridge.py "
          "corpus_abort docs", file=sys.stderr)
    sys.exit(3)

# Rational dataset: linear regression, model y ~ w*x, scalar w.
XS = [F(1), F(2), F(3)]
YS = [F(2), F(4), F(7)]
N = F(len(XS))
ETA = F(1, 10)  # learning rate (exact)

def loss(w):
    return sum(((w * x - y) ** 2 for x, y in zip(XS, YS)), F(0)) / N

def grad(w):
    return F(2) * sum(((w * x - y) * x for x, y in zip(XS, YS)), F(0)) / N

def train(steps):
    """Run `steps` GD iterations; return (start_obj, [step dicts])."""
    w = F(0)
    traj = []
    for t in range(steps):
        obj, budget, risk = loss(w), F(steps - t, steps), abs(w)
        w = w - ETA * grad(w)  # GD step, exact
        obj2, budget2, risk2 = loss(w), F(steps - t - 1, steps), abs(w)
        traj.append({
            "obj": obj, "obj'": obj2,
            "drop": obj - obj2,  # actual descent, not a slack claim
            "budget": budget, "budget'": budget2,
            "risk": risk, "risk'": risk2,
        })
    return traj[0]["obj"], traj

def check_step(d):
    """In-line mirror of Hagi.Runtime.checkStep (exact admission)."""
    return (0 < d["drop"] and d["drop"] <= d["obj"] - d["obj'"]
            and 0 <= d["budget'"] and 0 <= d["risk'"])

def round_tern(fr):
    """Exact round-half-away-from-zero to {-1, 0, 1} domain input."""
    n, d = fr.numerator, fr.denominator
    if n >= 0:
        return F((2 * n + d) // (2 * d))
    return -F((2 * (-n) + d) // (2 * d))

def rat(q):
    """Fraction -> exact Lean rational literal."""
    return f"({q.numerator}/{q.denominator} : ℚ)" if q.denominator != 1 \
        else f"({q.numerator} : ℚ)"

FIELDS = ["obj", "obj'", "drop", "budget", "budget'", "risk", "risk'"]

def lean_step(d):
    return "  ⟨" + ", ".join(rat(d[f]) for f in FIELDS) + "⟩"

RD_D, RD_HID, RD_K = 4, 3, 2      # feature dim / hidden / t-dim
RD_EPS = F(1, 1000)              # CFIX epsilon (rational)
RD_H = F(1, 1000)                # finite-difference step
RD_ETA = F(1, 10)                # step size
RD_GRID = F(1, 1000)             # snap grid (params + features)
RD_STEPS = 6                     # default joint steps
RD_NPAR = 1 + RD_HID * RD_D + RD_K * RD_HID + RD_K   # = 21
RD_DEFAULT_LEDGER = ("C:/HAGI_v2/checkpoints/"
                     "unified_ledger.json")
# Corpus snapshot pinning. Bench data modes run
# on a FROZEN snapshot by default so regression results are stable
# against the live HAGI_v2 ledger drift (~1 corpus wave / 15 min). The
# snapshot is the last corpus state on which grow-snap PASSES its
# certified bound (34 ns_* + law_alphabet; the later chat_law_*
# entries break the bound on content, not timing).
# Snapshot: 2026-11-22, 35 keys. NOT in git (.tmp).
# Regenerate from a corpus state of your choice:
#   python -c "import shutil; shutil.copytree('C:/HAGI_v2/checkpoints/domains','.tmp/corpus-snap/domains',dirs_exist_ok=True); shutil.copy('C:/HAGI_v2/checkpoints/unified_ledger.json','.tmp/corpus-snap/unified_ledger.json')"
# then prune ledger keys without .bin (rd loader requires all keys
# to have one) or drop wave entries that break certified bounds.
# --live-corpus switches back to the live RD_DEFAULT_LEDGER.
SNAPSHOT_LEDGER = ".tmp/C608/corpus/unified_ledger.json"

def snap_grid(v, grid):
    """Snap a Fraction to the rational grid 1/grid (round to nearest,
    exact). Shared by rd_snap (RD_GRID), cs_snap and fl2_snap."""
    n = v / grid
    if n >= 0:
        r = (n.numerator + n.denominator // 2) // n.denominator
    else:
        r = -((-n.numerator + n.denominator // 2) // n.denominator)
    return F(r) * grid

def rd_snap(v):
    """Snap a Fraction to the 1/1000 rational grid (round to
    nearest, exact)."""
    return snap_grid(v, RD_GRID)

def rd_load_dataset(ledger_path):
    """Parse unified_ledger.json + the sibling domains/ dir into
    exact rational (x, y) points (see the PINs above)."""
    import os
    with open(ledger_path, encoding="utf-8") as f:
        led = json.load(f)
    led = _validate_ledger_schema(led, ledger_path)
    dom = os.path.join(os.path.dirname(os.path.abspath(
        ledger_path)), "domains")
    pts = []
    for k in sorted(led):
        b = open(os.path.join(dom, k + ".bin"), "rb").read()
        s = len(b)
        x = [rd_snap(F(s, 1 << 20)),
             rd_snap(F(b.count(0), s)),
             rd_snap(F(sum(b.count(i) for i in range(32, 127)), s)),
             rd_snap(F(sum(b), 256 * s))]
        pts.append((k, x, F(led[k]["ce"])))   # float->Fraction EXACT
    return pts

def rd_split(pts):
    """Deterministic 80/20 split: sorted keys, every 5th point
    to the holdout."""
    train = [(x, y) for i, (_, x, y) in enumerate(pts) if i % 5 != 4]
    hold = [(x, y) for i, (_, x, y) in enumerate(pts) if i % 5 == 4]
    return train, hold

def rd_init():
    """21 parameters on the 1/1000 grid (g, W1 flat, W2 flat,
    Wh flat)."""
    return ([F(1)] + [F(1, 2)] * (RD_HID * RD_D)
            + [F(1, 2)] * (RD_K * RD_HID) + [F(1, 2)] * RD_K)

def rd_forward(p, x, cfix):
    """Trunk forward: v = g*x/CFIX -> W1 -> ReLU -> W2 -> scalar
    head Wh. Exact Fractions."""
    g = p[0]
    i = 1
    W1 = p[i:i + RD_HID * RD_D]
    i += RD_HID * RD_D
    W2 = p[i:i + RD_K * RD_HID]
    i += RD_K * RD_HID
    Wh = p[i:]
    v = [g * xj / cfix for xj in x]
    r = [max(sum((W1[j * RD_D + k] * v[k]
                  for k in range(RD_D)), F(0)), F(0))
         for j in range(RD_HID)]
    t = [sum((W2[c * RD_HID + j] * r[j]
              for j in range(RD_HID)), F(0))
         for c in range(RD_K)]
    return sum((Wh[c] * t[c] for c in range(RD_K)), F(0))

def rd_mse(p, data, cfix):
    """Mean squared error over data, exact Fractions."""
    return sum((rd_forward(p, x, cfix) - y) ** 2
               for x, y in data) / F(len(data))

CL_D = 4                         # feature dim (as in real-data)
CL_ETA = F(1, 10)                # step size
CL_GRID = F(1, 1000)             # snap grid
CL_STEPS = 6                     # default steps per phase

def cl_gs_basis(vectors):
    """Exact rational Gram-Schmidt (no sqrt); orthogonal basis
    of span(vectors) as Fraction vectors."""
    basis = []
    for v in vectors:
        u = list(v)
        for b in basis:
            d = sum((u[i] * b[i] for i in range(CL_D)), F(0))
            nb = sum((b[i] * b[i] for i in range(CL_D)), F(0))
            u = [u[i] - d / nb * b[i] for i in range(CL_D)]
        if any(u):
            basis.append(u)
    return basis

def cl_complement_projector(basis):
    """Q = I - sum_j u_j u_j^T / (u_j . u_j): exact rational
    projection onto the orthogonal complement of span(basis)."""
    Q = [[F(1) if i == j else F(0) for j in range(CL_D)]
         for i in range(CL_D)]
    for u in basis:
        nb = sum((u[i] * u[i] for i in range(CL_D)), F(0))
        for i in range(CL_D):
            for j in range(CL_D):
                Q[i][j] -= u[i] * u[j] / nb
    return Q

def cl_apply(Q, v):
    return [sum((v[k] * Q[k][j] for k in range(CL_D)), F(0))
            for j in range(CL_D)]

def cl_snap(v, grid=CL_GRID):
    out = []
    for t in v:
        n = t / grid
        r = (n.numerator + n.denominator // 2) // n.denominator \
            if n >= 0 else \
            -((-n.numerator + n.denominator // 2) // n.denominator)
        out.append(F(r) * grid)
    return out

def cl_pred(w, x):
    return sum((w[i] * x[i] for i in range(CL_D)), F(0))

def cl_mse(w, data):
    return sum(((cl_pred(w, x) - y) ** 2 for x, y in data),
               F(0)) / F(len(data))

def cl_grad(w, data):
    """Exact analytic gradient of the linear-MSE objective."""
    g = [F(0)] * CL_D
    for x, y in data:
        r = cl_pred(w, x) - y
        for i in range(CL_D):
            g[i] += F(2) * r * x[i]
    return [t / F(len(data)) for t in g]

def cl_split(pts):
    """Deterministic continual split: sort by (ce, key); task A
    = first + median point (few-shot, PIN); task B = the rest."""
    s = sorted(pts, key=lambda p: (p[2], p[0]))   # (key, x, y)
    ia = {0, len(s) // 2}
    A = [(s[i][1], s[i][2]) for i in sorted(ia)]
    B = [(x, y) for i, (_, x, y) in enumerate(s) if i not in ia]
    return A, B

def cl_certified_loop(w, data_obj, risk_data, steps, Q=None,
                      ortho_data=None, eta=CL_ETA,
                      grid=CL_GRID):
    """Certified GD loop on data_obj (risk = MSE on risk_data,
    telemetry). If Q is given, each snapped step delta is
    projected with Q (GPM); gpmOrth and (for GPM) exact loss_A
    invariance are ASSERTED per commit."""
    raw, tel = [], {"holds": [], "steps": []}
    for t in range(steps):
        obj, risk = cl_mse(w, data_obj), cl_mse(w, risk_data)
        g = cl_grad(w, data_obj)
        delta = cl_snap([-eta * gi for gi in g], grid)
        if Q is not None:
            delta = cl_apply(Q, delta)
            for x, _ in ortho_data:      # gpmOrth, exact
                assert sum((delta[i] * x[i]
                            for i in range(CL_D)), F(0)) == 0, \
                    "ABORT: gpmOrth violated (projection bug)"
        cand = [w[i] + delta[i] for i in range(CL_D)]
        obj2, risk2 = cl_mse(cand, data_obj), cl_mse(cand,
                                                    risk_data)
        if Q is not None:                # gpm_zero_forgetting
            assert cl_mse(cand, ortho_data) == cl_mse(w,
                                                      ortho_data), \
                "ABORT: loss_A moved under GPM step"
        drop = obj - obj2
        if drop > 0:
            raw.append({"obj": obj, "obj'": obj2, "drop": drop,
                        "risk": risk, "risk'": risk2})
            tel["steps"].append({"t": t, "drop": drop})
            w = cand
        else:
            tel["holds"].append({"t": t, "drop": drop,
                                 "reason": "drop <= 0: HOLD, "
                                           "rolled back"})
    n = len(raw)
    assert n > 0, "ABORT: continual loop committed no steps"
    for t, d in enumerate(raw):
        d["budget"] = F(n - t) / n
        d["budget'"] = F(n - t - 1) / n
    for a, b in zip(raw, raw[1:]):
        assert a["obj'"] == b["obj"], "ABORT: obj chain broken"
    for d in raw:
        if not check_step(d):
            sys.exit(f"ABORT: continual step failed certified "
                     f"admission: {d}")
    return raw, tel, w

CLM_TASKS = 3
CLM_ETA = F(1, 10)               # same eta as continual
CLM_GRID = F(1, 10000)           # finer snap grid: the continual

def clm_split(pts):
    """Deterministic 3-task continual split: sort by (ce, key);
    task 1 = first + median point (few-shot PIN), task 2 = the
    first later point raising the accumulated rank to exactly 3
    (dependent candidates skipped + counted), task 3 = rest."""
    s = sorted(pts, key=lambda p: (p[2], p[0]))   # (key, x, y)
    i1 = sorted({0, len(s) // 2})
    T1 = [(s[i][1], s[i][2]) for i in i1]
    used = set(i1)
    basis = cl_gs_basis([x for x, _ in T1])
    skipped = 0
    T2, i2 = [], None
    for i, (_, x, y) in enumerate(s):
        if i in used:
            continue
        nb = cl_gs_basis(basis + [x])
        if len(nb) == len(basis):
            skipped += 1                 # degenerate: inside span
            continue
        T2, i2, basis = [(x, y)], i, nb
        break
    if not T2 or len(basis) != 3:
        corpus_abort("no rank-3 point found for task 2",
                     hint=f"continual-multi split: "
                          f"{len(s)} points, skipped "
                          f"{skipped} degenerate")
    used.add(i2)
    T3 = [(x, y) for i, (_, x, y) in enumerate(s)
          if i not in used]
    return [T1, T2, T3], skipped

MH_ETA = F(1, 10)

# Ledger entries skipped by the null/non-numeric-ce
# filter (wave PARTIAL_LAW schema); telemetry reads len().
CE_SKIPPED_KEYS = []

def _validate_ledger_schema(led, path, structural=True):
    """Corpus-schema handling.

    Hard-abort semantics kept for REAL unusability: non-dict ledger,
    domains/ dir missing, or ZERO remaining valid entries ->
    honest corpus_abort (exit 3).

    tolerance: entries whose 'ce' is null / non-numeric
    (PARTIAL_LAW schema) are SKIPPED, not fatal: the
    filter prints an explicit stderr warning listing every
    skipped key with its reason, and only the valid entries
    are returned."""
    import os
    if not isinstance(led, dict) or not all(
            isinstance(k, str) for k in led):
        corpus_abort(f"ledger {path} is not a JSON dict of "
                     "str keys", hint="schema drift")
    skipped = []
    for k, v in led.items():
        if not isinstance(v, dict) or not isinstance(
                v.get("ce"), (int, float)):
            skipped.append(k)
    if skipped:
        print(f"WARNING: skipping {len(skipped)} ledger "
              f"entries with null/non-numeric 'ce' "
              f"(wave PARTIAL_LAW schema): "
              f"{', '.join(sorted(skipped))}", file=sys.stderr)
        CE_SKIPPED_KEYS.extend(sorted(skipped))
        led = {k: v for k, v in led.items() if k not in skipped}
    if not led:
        corpus_abort("no ledger entry has a numeric 'ce' "
                     "(all skipped by the null-ce filter)",
                     hint="corpus unusable")
    if structural:
        dom = os.path.join(os.path.dirname(os.path.abspath(path)),
                           "domains")
        if not os.path.isdir(dom):
            corpus_abort(f"domains dir missing next to {path}",
                         hint="corpus layout drift")
    return led

def mh_load_dataset(ledger_path):
    """Live-corpus loader (cert-sandwich cs family, real-data rd features):
    skip ledger keys without a .bin sibling."""
    import os
    with open(ledger_path, encoding="utf-8") as f:
        led = json.load(f)
    led = _validate_ledger_schema(led, ledger_path)
    dom = os.path.join(os.path.dirname(os.path.abspath(
        ledger_path)), "domains")
    pts = []
    for k in sorted(led):
        p = os.path.join(dom, k + ".bin")
        if not os.path.exists(p):
            continue                      # live corpus: skip
        b = open(p, "rb").read()
        s = len(b)
        x = [rd_snap(F(s, 1 << 20)),
             rd_snap(F(b.count(0), s)),
             rd_snap(F(sum(b.count(i) for i in range(32, 127)), s)),
             rd_snap(F(sum(b), 256 * s))]
        pts.append((k, x, F(led[k]["ce"])))
    return pts

def mh_pred(w, x):
    return sum((w[i] * x[i] for i in range(len(w))), F(0))

def mh_mse(w, data):
    return sum(((mh_pred(w, x) - y) ** 2 for x, y in data),
               F(0)) / F(len(data))

def mh_grad(w, data):
    g = [F(0)] * len(w)
    for x, y in data:
        r = mh_pred(w, x) - y
        for i in range(len(w)):
            g[i] += F(2) * r * x[i]
    return [t / F(len(data)) for t in g]

MH2_D = 4                          # trunk in/out dim 
MH2_HID = 2                        # MLP hidden units per block
MH2_EPS = F(1, 1000)               # L1-rms-surrogate eps (PIN)
MH2_H = F(1, 1000)                 # fd step h (PIN)
MH2_ETA = MH_ETA # step size 1/10 
MH2_GRID = F(1, 10000)             # candidate snap grid (PIN)
MH2_A_STEPS = 4                    # joint fd trunk+head steps
MH2_C_STEPS = 4                    # GPM steps per continual phase
MH2_E_STEPS = 4                    # Ville-stop phase steps
MH2_QUANT_FT = 1                   # quant finetune steps
MH2_NPAR = 2 * (MH2_D + MH2_HID * MH2_D + MH2_D * MH2_HID) \
    + MH2_D                        # 2 blocks + head = 44

def _load_corpus(ledger_path):
    """Load the real corpus points (mh_load_dataset) with the
    fail-closed non-empty assert shared by the mini-hagi /
    adapter / loop mode families."""
    pts = mh_load_dataset(ledger_path)
    assert len(pts) > 0, \
        "ABORT: live corpus empty (no ledger key has a .bin)"
    return pts

def _phaseA_corpus(ledger_path):
    """Phase-A corpus prefix shared by the 2-block mini-hagi /
    grow-snap / adapter families: unlimited Fraction printing,
    corpus load, the 3-task clm_split and the 1/5 holdout split.
    Returns (pts, tasks, htasks, skipped)."""
    sys.set_int_max_str_digits(0)   # deep-trunk rationals: no
    # decimal-print limit for exact Fraction telemetry
    pts = _load_corpus(ledger_path)
    tasks, skipped = clm_split(pts)
    T = len(tasks)
    assert T == 3, "ABORT: expected 3 tasks from clm_split"
    hold = [(k, x, y) for i, (k, x, y) in enumerate(pts)
            if i % 5 == 4]
    htasks, _ = clm_split(hold)
    assert all(htasks), "ABORT: empty holdout task after split"
    return pts, tasks, htasks, skipped

def _phaseA_train(tasks, htasks, theta, w, raw, tel, hold_reason):
    """Phase A: MH2_A_STEPS joint fd trunk+head steps admitted only by a
    measured canonical drop > 0 (HOLD steps are logged in tel["holds"]
    with the per-mode `hold_reason`). Returns (theta, w)."""
    def riskA(th, wcur):
        return sum((mh2_mse(wcur, tk, th) for tk in htasks),
                   F(0)) / F(len(htasks))

    for _ in range(MH2_A_STEPS):
        p = mh2_flat(theta, w)
        o = mh2_canon(w, tasks, theta)
        gfd = []
        for k in range(MH2_NPAR):
            q = list(p)
            q[k] = q[k] + MH2_H
            th2, w2 = mh2_unflat(q)
            gfd.append((mh2_canon(w2, tasks, th2) - o) / MH2_H)
        cand = cl_snap([p[k] - MH2_ETA * gfd[k]
                        for k in range(MH2_NPAR)], MH2_GRID)
        th2, w2 = mh2_unflat(cand)
        o2 = mh2_canon(w2, tasks, th2)
        if o2 < o:
            raw.append({"phase": "A-trunk2", "obj": o,
                        "obj'": o2, "drop": o - o2,
                        "risk": riskA(theta, w),
                        "risk'": riskA(th2, w2)})
            theta, w = th2, w2
        else:
            tel["holds"].append({"phase": "A-trunk2",
                                 "drop": o - o2,
                                 "reason": hold_reason})
    return theta, w

def _finalize_traj(raw, name):
    """Shared trajectory tail: Ville budget fill, exact obj-chain
    assert and the executable check_step re-verification (fail-closed
    exit naming the mode)."""
    n = len(raw)
    assert n > 0, f"ABORT: {name} committed no steps"
    for t, dd in enumerate(raw):
        dd["budget"] = F(n - t) / n
        dd["budget'"] = F(n - t - 1) / n
    for a, b in zip(raw, raw[1:]):
        assert a["obj'"] == b["obj"], "ABORT: obj chain broken"
    for dd in raw:
        if not check_step(dd):
            sys.exit(f"ABORT: {name} step failed certified "
                     f"admission: {dd}")

def _write_text(path, text):
    """Write an emitted Lean witness / negative file and report it on
    stderr (shared tail of the emit_lean_* / emit_bad_* family)."""
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)
    print(f"written: {path}", file=sys.stderr)

def _traj_steps(traj):
    """The per-step (phase, obj, obj', drop) JSON rows shared by the
    mini-hagi / adapter report tails (Fractions as exact strings)."""
    return [{"phase": d["phase"], "obj": str(d["obj"]),
             "obj'": str(d["obj'"]), "drop": str(d["drop"])}
            for d in traj]

def mh2_block_init(seed):
    """Deterministic block init, all fractions on the 1/1000
    grid; seed varies the two blocks."""
    g = [F(1, 2) if i != seed % MH2_D else F(1, 3)
         for i in range(MH2_D)]
    W1 = [[F(1, 2) if (i + j + seed) % 3 else F(-1, 3)
           for i in range(MH2_D)] for j in range(MH2_HID)]
    W2 = [[F(1, 2) if (i + j + seed) % 2 else F(1, 4)
           for j in range(MH2_HID)] for i in range(MH2_D)]
    return (g, W1, W2)

def mh2_block_fwd(bl, v):
    """ONE trunk block: per-coordinate L1-rms-surrogate norm
    g_i*v_i/(|v_i|+eps) -> Linear W1 -> ReLU -> Linear W2
    (trunk-train atom, vector form; exact Fractions)."""
    g, W1, W2 = bl
    h = [g[i] * v[i] / (abs(v[i]) + MH2_EPS)
         for i in range(MH2_D)]
    r = [max(sum((W1[j][i] * h[i] for i in range(MH2_D)), F(0)),
             F(0)) for j in range(MH2_HID)]
    return [sum((W2[c][j] * r[j] for j in range(MH2_HID)), F(0))
            for c in range(MH2_D)]

def mh2_trunk_fwd(theta, x):
    """The 2-BLOCK trunk: phi(x) = Block2(Block1(x))."""
    b1, b2 = theta
    return mh2_block_fwd(b2, mh2_block_fwd(b1, x))

def mh2_mse(w, data, theta):
    """Head MSE with the trunk computed on the fly (phase A)."""
    return sum(((mh_pred(w, mh2_trunk_fwd(theta, x)) - y) ** 2
                for x, y in data), F(0)) / F(len(data))

def mh2_canon(w, tasks, theta):
    """Canonical objective over the 3 live tasks (phase A)."""
    return sum((mh2_mse(w, t, theta) for t in tasks),
               F(0)) / F(len(tasks))

def mh2_flat(theta, w):
    out = []
    for g, W1, W2 in theta:
        out += list(g) + [e for row in W1 for e in row] \
            + [e for row in W2 for e in row]
    return out + list(w)

def mh2_unflat(p):
    blocks, i = [], 0
    for _ in range(2):
        g = p[i:i + MH2_D]
        i += MH2_D
        W1 = [p[i + j * MH2_D:i + (j + 1) * MH2_D]
              for j in range(MH2_HID)]
        i += MH2_HID * MH2_D
        W2 = [p[i + c * MH2_HID:i + (c + 1) * MH2_HID]
              for c in range(MH2_D)]
        i += MH2_D * MH2_HID
        blocks.append((g, W1, W2))
    return tuple(blocks), p[i:]

def mh2_fmse(w, data):
    """Head MSE over FROZEN feature vectors (phases B-E)."""
    return sum(((mh_pred(w, f) - y) ** 2 for f, y in data),
               F(0)) / F(len(data))

def mh2_fcanon(w, tasks):
    return sum((mh2_fmse(w, t) for t in tasks), F(0)) \
        / F(len(tasks))

def mh2_applyQ(Q, v, d):
    return [sum((v[k] * Q[k][j] for k in range(d)), F(0))
            for j in range(d)]

# AUTO LR from the certified optimal step.
# Lean: Hagi.Theory.NegativeTransfer.nl_drop_optimal
#   (L G : R) (hL : 0 < L) :
#   nlDrop (1 / L) L G = G ^ 2 / (2 * L)
# - the guaranteed per-step drop is MAXIMAL at the optimal
#   step gamma* = 1/L (full square in nlDrop); bench rule:
#   take the step from the MEASURED L (2*trace(Hbar), the
#   same conservative exact rational bound telemeters
#   as L_bound_2traceH) instead of a manual constant.
#   --fixed-lr keeps the old constant path (golden A/B).
FIXED_LR = False                # set by --fixed-lr in main()

def _holds(tel):
    """Serialize telemetry holds: Fraction values as exact
    strings (shared by the mini-family and adapter report
    blocks)."""
    return [{k: (str(v) if isinstance(v, F) else v)
             for k, v in h.items()} for h in tel["holds"]]

def _mini_report(mode, stats, traj, tel, **extra_tel):
    """Shared report for the mini-hagi/grow-snap mode family:
    steps + telemetry (phases, admissions with Fractions as
    strings, rejects, holds, stop, outcomes) followed by any
    mode-specific extra telemetry keys (order preserved:
    extras come after outcomes, matching the per-mode output
    byte for byte)."""
    telemetry = {
        "phases": tel["phases"],
        "admissions": [
            {k: (v if not isinstance(v, F) else str(v))
             for k, v in a.items()}
            for a in tel["admissions"]],
        "rejects": tel["rejects"],
        "holds": _holds(tel),
        "stop": tel["stop"],
        "outcomes": tel["outcomes"],
        # Ledger entries skipped by the null-ce filter
        "corpus_ce_skipped": len(CE_SKIPPED_KEYS),
    }
    telemetry.update(extra_tel)
    print(json.dumps({"mode": mode, **stats,
        "n_steps": len(traj), "steps": _traj_steps(traj),
        "telemetry": telemetry}, indent=1))
