"""CLI of bench_bridge: argument parser (build_parser) and main(argv).

Mode branches are kept verbatim (one `_mode_<name>` function per mode)
so stdout/stderr stay byte-identical to the pre-split script."""
from fractions import Fraction as F
import argparse
import json
import sys
from bench import _common
from bench._common import (CL_STEPS, RD_DEFAULT_LEDGER, RD_STEPS, SNAPSHOT_LEDGER, _holds, _mini_report, _traj_steps, corpus_abort, mh_load_dataset, train)
from bench.adapter_continual import (
    adapter_continual_run,
    emit_lean_adaptercont
)
from bench.adapter_grow import (
    adapter_grow_run,
    emit_lean_adaptergrow
)
from bench.adapter_merge import (
    adapter_merge_run,
    emit_lean_trajmerge
)
from bench.adapter_rank_adaptive import (
    adapter_rank_adaptive_run,
    emit_lean_trajrankadaptive
)
from bench.adapter_snap_grow import (
    adapter_snap_grow_run,
    emit_lean_adaptersnap
)
from bench.adapter_transfer import (ATG_LEDGER, TR_MIN_PTS, adapter_transfer_auto_run, adapter_transfer_run, transfer_gate_certified_run)
from bench.adaptive_span import (
    adaptive_span_run
)
from bench.agem_vs_ranktrunc import (
    AGN_STEPS,
    agn_run,
    emit_lean_agn
)
from bench.band_check import (
    band_check_run
)
from bench.cert_ce import (
    ce_L,
    emit_bad_ce,
    emit_lean_ce,
    train_ce
)
from bench.cert_sandwich import (
    CS_STEPS,
    cert_sandwich_run,
    emit_bad_cs,
    emit_lean_cs
)
from bench.cert_tern import (
    emit_bad_tern,
    emit_hold_tern,
    emit_lean_tern,
    train_tern
)
from bench.certified_warmup_sim import (
    certified_warmup_sim_run
)
from bench.continual import (
    continual_run,
    emit_lean_cont
)
from bench.continual_multi import (
    continual_multi_run,
    emit_lean_contm
)
from bench.distill import (
    distill_run,
    emit_lean_distill
)
from bench.ef21 import (
    EF21_STEPS_DEFAULT,
    emit_bad_ef21,
    emit_lean_ef21,
    train_ef21
)
from bench.full_pipeline import (
    emit_bad_full,
    emit_lean_full,
    full_pipeline_run
)
from bench.generate_hier import (
    cost_regime_w,
    generate_hier_run
)
from bench.grow import (
    GROW_EPS,
    GROW_LAMM,
    GROW_LAMR,
    emit_bad_grow,
    emit_lean_grow,
    grow_run
)
from bench.grow_snap import (
    emit_bad_growsnap,
    emit_lean_gatetest,
    emit_lean_growsnap,
    gate_test_run,
    grow_snap_run,
    lambda_sweep_run
)
from bench.grow_stop import (
    GS_DELTA,
    GS_LAM,
    GS_THRESH,
    emit_bad_grow_stop,
    emit_lean_grow_stop,
    grow_stop_run
)
from bench.hadamard_tern import (
    HT_K,
    ht_L,
    train_ht
)
from bench.hybrid_continual import (
    HYB_STEPS,
    emit_lean_hyb,
    hyb_run
)
from bench.mini_hagi import (
    emit_bad_mini,
    emit_lean_mini,
    mini_hagi_run
)
from bench.mini_hagi2 import (
    emit_bad_mini2,
    emit_lean_mini2,
    mini_hagi2_run
)
from bench.mini_hagi3 import (
    emit_bad_mini3,
    emit_lean_mini3,
    mini_hagi3_run
)
from bench.mini_hagi4 import (
    emit_bad_mini4,
    emit_lean_mini4,
    mini_hagi4_run
)
from bench.mini_hagi5 import (
    emit_bad_mini5,
    emit_lean_mini5,
    mini_hagi5_run
)
from bench.mini_hagi_loop import (
    emit_lean_fullloop,
    mini_hagi_loop_run
)
from bench.mini_hagi_loop2 import (emit_lean_loop2, fl2_snap, mini_hagi_loop2_run)
from bench.mini_hagi_v3 import (
    emit_lean_v3,
    mini_hagi_v3_run
)
from bench.quad import (
    emit_bad,
    emit_lean
)
from bench.real_data import (
    emit_lean_real,
    real_data_run
)
from bench.self_compress_loop import (
    emit_lean_selfcomp,
    self_compress_loop_run
)
from bench.trunk_train import (
    TT_STEPS,
    emit_lean_trunk,
    trunk_train_run,
    tt_flat
)
from bench.universal_loop import (
    emit_lean_universal,
    universal_loop_run
)
from bench.universal_loop_nl import (
    emit_lean_universal_nl,
    universal_loop_nl_run
)
from bench.vs_trainer import (
    SELFLOOP_DEFAULT,
    vs_trainer_run
)
from bench.wrbound import (
    wrbound_run
)



# Modes whose corpus precondition is a STRUCTURAL domain
# requirement (>= 2 const-cluster domains, TR_MIN_PTS points
# each). Only these participate in the snapshot->live fallback
# of the three-level corpus policy; all other corpus_abort
# preconditions (certified bounds, N pins, rank-3, const
# cluster) are CONTENT conditions and stay fail-closed.
DOMAIN_REQ_MODES = frozenset((
    "adapter-transfer",
    "adapter-transfer-auto",
    "transfer-gate-certified",
))
def _snapshot_domain_count():
    """Count const-cluster domains (>= TR_MIN_PTS points
    per snapped ce) in the pinned snapshot -- exactly the
    domain construction the transfer-family modes use, so the
    corpus-resolve point can detect STRUCTURAL insufficiency
    before the mode runs."""
    by_t = {}
    for (_, x, y) in mh_load_dataset(SNAPSHOT_LEDGER):
        by_t.setdefault(fl2_snap(F(str(y))), []).append(x)
    return sum(1 for t in by_t if len(by_t[t]) >= TR_MIN_PTS)


def build_parser():
    """argparse parser with every bench option (source of `--help`)."""
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode",
                    choices=["quad", "cert-ce", "cert-tern",
                             "hadamard-tern", "ef21-step", "grow",
                             "grow-stop", "full-pipeline",
                             "trunk-train", "real-data",
                             "continual", "continual-multi",
                             "wrbound", "cert-sandwich", "mini-hagi",
                             "mini-hagi2", "mini-hagi3",
                             "mini-hagi4", "mini-hagi5",                              "vs-trainer",
                            "band-check",
                             "grow-snap",
                             "adapter-snap-grow",
                             "adapter-rank-adaptive",
                             "adapter-merge",
                             "adapter-grow",
                             "adapter-continual",
                             "agem-vs-ranktrunc",
                             "hybrid-continual",
                             "mini-hagi-loop",
                             "mini-hagi-loop2",
                             "universal-loop",
                             "universal-loop-nl",
                             "self-compress-loop",
                             "distill",
                             "mini-hagi-v3",
                             "adapter-transfer",
                             "adapter-transfer-auto",
                             "transfer-gate-certified",
                             "certified-warmup-sim",
                             "adaptive-span",
                             "generate-hier"],
                    default="quad",
                    help="quad: quadratic GD (default); "
                         "cert-ce: certified CE loop; "
                         "cert-tern: certified ternary "
                         "quantization jump cycle; "
                         "hadamard-tern: Hadamard-gated ternary "
                         "quantization (measured cohSq gate); "
                         "grow: certified block "
                         "admission for LM growth; "
                         "ef21-step: EF21 in-step quantized "
                         "loop; "
                         "full-pipeline: unified 6-phase "
                         "certified cycle (train, EF21, "
                         "hadamard-tern, grow, merge, stop) on ONE "
                         "objective chain; "
                         "trunk-train: certified JOINT "
                         "trunk+head training - nonlinear trunk "
                         "(L1-rms-surrogate norm, W1, ReLU, W2) "
                         "with a linear head, fd-gradient "
                         "grid-snapped steps admitted only by "
                         "measured drop > 0 (guarded rollback); "
                         "real-data: real HAGI_v2 dataset "
                         "(unified_ledger.json ce targets + domain "
                         "file byte features, 184 rational points), "
                         "certified trunk training + train/holdout "
                         "MSE + concentration stats; "
                         "continual: two-task continual bench "
                         "(GPM zero forgetting vs naive GD, real "
                         "unified_ledger data); "
                         "continual-multi: multi-task (T=3) "
                         "continual bench with ACCUMULATED GPM "
                         "subspaces (projection onto the "
                         "complement of the union span of all "
                         "past task inputs; forgetting matrix + "
                         "rank track, naive control arm); "
                         "wrbound: without-replacement holdout "
                         "concentration bench (Freedman-adaptive "
                         "wr-bound vs with-replacement "
                         "Hoeffding on the real trunk model, "
                         "N=185 pinned, k=37); "
                         "cert-sandwich: certified "
                         "sandwich-CE training on the real "
                         "ledger - the z^2/Sum z^2 surrogate "
                         "replaced by the rational sandwich "
                         "certificate (exact Fractions, guarded "
                         "measured-drop steps)"
                         "; mini-hagi: the FULL bench in ONE "
                         "certified run on the real corpus - "
                         "trunk-train, fiber grow, "
                         "continual GPM, ternary "
                         "quant, Ville stop on ONE "
                         "canonical-objective CertStepData "
                         "chain; "
                         "mini-hagi2: the SCALED bench - "
                         "2-block fd-trained trunk, 3 continual "
                         "tasks, 2 fiber grows, GPM, quant, "
                         "Ville stop on ONE canonical-objective "
                         "CertStepData chain (obj = mean MSE "
                         "over the 3 live tasks); "
                         "mini-hagi3: the mini-hagi2 bench with "
                         "the gpm2 dead end ESCAPED by "
                         "rank-trunc relaxed GPM "
                         "rank_trunc_forgetting_bound, "
                         "eps = 1/10 PIN, per-step exact "
                         "forgetting-bound asserts, measured "
                         "canonical drop gate); "
                         "mini-hagi4: grow = adding a WHOLE "
                         "BLOCK to the trunk (depth 2 -> 3): "
                         "residual-zero identity admission) "
                         "function_preserving_admissible, exact "
                         "obj invariance assert), certified fd "
                         "training of the new block, GPM "
                         "continual + Ville stop on ONE canonical "
                         "CertStepData chain; "
                         "vs-trainer: certified "
                         "trainer-benchmark comparison - mini-HAGI "
                         "(sandwich trainer) vs the REAL "
                         "HAGI_v2 trainer on its live "
                         "unified_ledger corpus: certified "
                         "predictions (disjoint sandwich "
                         "intervals) on holdout models, accuracy "
                         "among certified only + live selfloop "
                         "round/COMMIT telemetry")
    ap.add_argument("--gate-test", metavar="PATH",
                    help="Synthetic negative control of the "
                         "growth gate -- 6 exact-Fraction scenarios "
                         "(G, L, n, c_add) with expected decisions; "
                         "STAY instances execute the certified-SKIP "
                         "branch; writes a Lean witness (growthGate "
                         "= bool := by decide; pb <= c_add := by "
                         "norm_num) to PATH. No corpus needed")
    ap.add_argument("--lambda-sweep", action="store_true",
                    help="Lambda calibration -- with --mode "
                         "grow-snap ONLY: full rerun at lam in "
                         "{1/10^4 (PIN), 1/10^3, 1/10^2, 1/10, 1}; "
                         "table lam -> grow/stay counters, honest "
                         "first-stay lam (may be None) + certified "
                         "stay threshold lam* = min(pb/new_params)")
    ap.add_argument("--fixed-lr", action="store_true",
                    help="Keep the OLD constant step "
                         "gamma = 1/10 in the auto-LR modes "
                         "(adapter-transfer-auto, "
                         "transfer-gate-certified) instead of "
                         "the certified auto step gamma* = 1/L "
                         "(nl_drop_optimal) - golden A/B "
                         "comparison path")
    ap.add_argument("--live-corpus", action="store_true",
                    help="Run data modes on the LIVE HAGI_v2 "
                         "ledger (C:/HAGI_v2/checkpoints/...) instead "
                         "of the pinned corpus snapshot; results may "
                         "drift between runs (fail-closed aborts on "
                         "new corpus content are expected); mutually "
                         "exclusive with --snapshot-corpus")
    ap.add_argument("--snapshot-corpus", action="store_true",
                    help="Force the PINNED corpus snapshot even "
                         "when it is structurally insufficient for "
                         "the mode (>= 2 domains) - fail-closed "
                         "corpus_abort, NO live fallback")
    ap.add_argument("--data", metavar="PATH",
                    default=SNAPSHOT_LEDGER,
                    help="real-data: path to unified_ledger.json "
                         "(domains/ dir is resolved as its sibling). "
                         "DEFAULT: pinned corpus snapshot "
                         "(.tmp/C608/corpus) -- stable "
                         "for regressions; use --live-corpus for the "
                         "live HAGI_v2 ledger")
    ap.add_argument("--fix-rank", type=int, default=None,
                    choices=[1, 2],
                    help="adapter-rank-adaptive only: disable "
                         "the rank selector and use a FIXED "
                         "rank per level (comparison arms "
                         "r=1/r=2 of the same code path)")
    ap.add_argument("--grad-steps", type=int, default=None,
                    help="cert-tern: gradient phase steps "
                         "(default 1; grow-stop: base steps, default 2)")
    ap.add_argument("--ft-steps", type=int, default=None,
                    help="cert-tern: finetune phase steps "
                         "(default 1; grow-stop: grown steps, default 1)")
    ap.add_argument("--cost-regime",
                    choices=["fixed", "linear", "mixed"],
                    default=None,
                    help="Generate-hier only -- choose w by "
                         "the WindowTradeoff rule: fixed "
                         "(c(w)=c -> certified w = w_max), "
                         "linear (c(w)=c*w -> w cost-free, "
                         "default 64, near-const corridor), "
                         "mixed (c(w)=a+c*w^alpha -> HONEST "
                         "w* formula, not a Lean theorem)")
    ap.add_argument("--cw-a", type=int, default=1,
                    help="cost-regime mixed: fixed window "
                         "overhead a (default 1)")
    ap.add_argument("--cw-c", type=int, default=1,
                    help="cost-regime: per-window cost "
                         "coefficient c (default 1)")
    ap.add_argument("--cw-alpha", type=int, default=2,
                    help="cost-regime mixed: superlinear "
                         "exponent alpha > 1 (default 2)")
    ap.add_argument("--cw-wmax", type=int, default=256,
                    help="cost-regime: maximal admissible "
                         "window width w_max (default 256)")
    ap.add_argument("--steps", type=int, default=None)
    ap.add_argument("--emit-lean", metavar="PATH")
    ap.add_argument("--corrupt", metavar="PATH")
    ap.add_argument("--hold-demo", metavar="PATH",
                    help="cert-tern: emit the HOLD negative witness "
                         "(a drop=0 identity step the checker "
                         "must reject)")
    ap.add_argument("--selfloop", metavar="PATH",
                    default=SELFLOOP_DEFAULT,
                    help="vs-trainer: path to the live "
                         "experiments/selfloop_result.json")
    return ap


def main(argv=None):
    ap = build_parser()
    args = ap.parse_args(argv)

    _common.FIXED_LR = args.fixed_lr


    # Three-level snapshot-vs-live corpus policy
    #, resolved in ONE point. Default --data is
    # the PINNED snapshot (deterministic regressions);
    # --live-corpus forces the live HAGI_v2 ledger (drifting
    # ~1 wave / 15 min; fail-closed ABORTs on new content
    # expected); --snapshot-corpus forces the snapshot even
    # when it is structurally insufficient for the mode
    # (fail-closed ABORT, no fallback). On the DEFAULT path, a
    # snapshot that STRUCTURALLY lacks data the mode must have
    # (transfer family: >= 2 const-cluster domains) falls back
    # to LIVE with a WARNING (drift possible) instead of
    # aborting. Content aborts (certified bounds etc.) stay
    # ABORT everywhere -- fallback never masks content.
    import os as _os
    if getattr(args, "live_corpus", False) and getattr(
            args, "snapshot_corpus", False):
        ap.error("--live-corpus and --snapshot-corpus are "
                 "mutually exclusive")
    domain_req = args.mode in DOMAIN_REQ_MODES
    if getattr(args, "live_corpus", False):
        args.data = RD_DEFAULT_LEDGER
        print("[telemetry] corpus=LIVE ({}): live HAGI_v2 ledger, "
              "results may DRIFT between runs".format(
                  RD_DEFAULT_LEDGER), file=sys.stderr)
    elif getattr(args, "snapshot_corpus", False):
        args.data = SNAPSHOT_LEDGER
        if domain_req:
            nd = _snapshot_domain_count()
            if nd < 2:
                corpus_abort(
                    f"need >=2 domains, got {nd}",
                    hint=f"{args.mode}: snapshot forced by "
                         "--snapshot-corpus, no fallback")
        print("[telemetry] corpus=SNAPSHOT-FORCED ({}): pinned "
              "corpus snapshot, deterministic, fallback "
              "disabled".format(SNAPSHOT_LEDGER), file=sys.stderr)
    elif (_os.path.abspath(args.data)
            == _os.path.abspath(SNAPSHOT_LEDGER)):
        nd = _snapshot_domain_count() if domain_req else None
        if domain_req and nd < 2:
            print("WARNING: snapshot lacks >=2 domains (got "
                  f"{nd}), falling back to LIVE (drift possible)",
                  file=sys.stderr)
            args.data = RD_DEFAULT_LEDGER
            print("[telemetry] corpus=LIVE-FALLBACK ({}): "
                  "snapshot structurally insufficient, live "
                  "HAGI_v2 ledger, results may DRIFT between "
                  "runs".format(RD_DEFAULT_LEDGER),
                  file=sys.stderr)
        else:
            print("[telemetry] corpus=SNAPSHOT ({}): pinned corpus "
                  "snapshot, deterministic".format(SNAPSHOT_LEDGER),
                  file=sys.stderr)

    # Mode-independent switches first (verbatim order of the original
    # script): --gate-test, then --lambda-sweep (grow-snap only).
    if getattr(args, "gate_test", None):
        _mode_gate_test(args, ap)
        return
    if getattr(args, "lambda_sweep", False):
        _mode_lambda_sweep(args, ap)
        return

    # Mode dispatch: each branch is a verbatim `_mode_<mode>` function.
    fn = globals().get("_mode_" + args.mode.replace("-", "_"))
    if fn is not None:
        fn(args, ap)
        return
    _mode_quad_default(args, ap)


def _mode_gate_test(args, ap):
    """Mode branch `if getattr(args, "gate_test", None):`."""
    tel = gate_test_run()
    emit_lean_gatetest(args.gate_test, tel)
    print(json.dumps({"mode": "gate-test", **tel}, indent=1,
                     default=str))
    return


def _mode_lambda_sweep(args, ap):
    """Mode branch `if getattr(args, "lambda_sweep", False):`."""
    if args.mode != "grow-snap":
        ap.error("--lambda-sweep requires --mode grow-snap")
    rep = lambda_sweep_run(args.data)
    print(json.dumps(rep, indent=1, default=str))
    return


def _mode_vs_trainer(args, ap):
    """Mode branch `if args.mode == "vs-trainer":`."""
    stats, w = vs_trainer_run(args.data, args.selfloop,
                              args.steps or CS_STEPS)
    print(json.dumps(stats, indent=1, default=str))
    return


def _mode_band_check(args, ap):
    """Mode branch `if args.mode == "band-check":`."""
    stats, w = band_check_run(args.data,
                              args.steps or CS_STEPS)
    print(json.dumps(stats, indent=1, default=str))
    return


def _mode_mini_hagi4(args, ap):
    """Mode branch `if args.mode == "mini-hagi4":`."""
    start, traj, tel, stats = mini_hagi4_run(args.data)
    if args.emit_lean:
        emit_lean_mini4(args.emit_lean, start, traj)
    if args.corrupt:
        emit_bad_mini4(args.corrupt, start, traj)
    _mini_report("mini-hagi4", stats, traj, tel,
                 growblock=tel["growblock"])
    return


def _mode_mini_hagi5(args, ap):
    """Mode branch `if args.mode == "mini-hagi5":`."""
    start, traj, tel, stats = mini_hagi5_run(args.data)
    if args.emit_lean:
        emit_lean_mini5(args.emit_lean, start, traj)
    if args.corrupt:
        emit_bad_mini5(args.corrupt, start, traj)
    _mini_report("mini-hagi5", stats, traj, tel,
                 growcycle=tel["growcycle"], budget=tel["budget"])
    return


def _mode_grow_snap(args, ap):
    """Mode branch `if args.mode == "grow-snap":`."""
    start, traj, tel, stats = grow_snap_run(args.data)
    if args.emit_lean:
        emit_lean_growsnap(args.emit_lean, start, traj)
    if args.corrupt:
        emit_bad_growsnap(args.corrupt, start, traj)
    _mini_report("grow-snap", stats, traj, tel,
                 growcycle=tel["growcycle"], snap=tel["snap"],
                 budget=tel["budget"],
                 growthgate=tel["growthgate"],
                 grow_steps_skipped_certified=tel[
                     "grow_steps_skipped_certified"])
    return


def _mode_adapter_rank_adaptive(args, ap):
    """Mode branch `if args.mode == "adapter-rank-adaptive":`."""
    start, traj, tel, stats =             adapter_rank_adaptive_run(args.data,
                                  fix_rank=args.fix_rank)
    if args.emit_lean:
        emit_lean_trajrankadaptive(args.emit_lean, start,
                                   traj, tel)
    print(json.dumps({"mode": "adapter-rank-adaptive",
        **stats,
        "n_steps": len(traj), "steps": _traj_steps(traj),
        "telemetry": {
            "phases": tel["phases"],
            "admissions": tel["admissions"],
            "levels": tel["levels"],
            "rank_select": tel["rank_select"],
            "snap": tel["snap"],
            "budget": tel["budget"],
            "holds": _holds(tel)}}, indent=1))
    return


def _mode_adapter_merge(args, ap):
    """Mode branch `if args.mode == "adapter-merge":`."""
    start, traj, tel, stats = adapter_merge_run(args.data)
    if args.emit_lean:
        emit_lean_trajmerge(args.emit_lean, start, traj,
                            tel, stats)
    print(json.dumps({"mode": "adapter-merge", **stats,
        "n_steps": len(traj), "steps": _traj_steps(traj),
        "telemetry": {
            "phases": tel["phases"],
            "admissions": tel["admissions"],
            "levels": tel["levels"],
            "snap": tel["snap"],
            "merge": tel["merge"],
            "holds": _holds(tel)}}))
    return


def _mode_adapter_snap_grow(args, ap):
    """Mode branch `if args.mode == "adapter-snap-grow":`."""
    start, traj, tel, stats = \
        adapter_snap_grow_run(args.data)
    if args.emit_lean:
        emit_lean_adaptersnap(args.emit_lean, start, traj)
    print(json.dumps({"mode": "adapter-snap-grow", **stats,
        "n_steps": len(traj), "steps": _traj_steps(traj),
        "telemetry": {
            "phases": tel["phases"],
            "admissions": tel["admissions"],
            "levels": tel["levels"],
            "snap": tel["snap"],
            "budget": tel["budget"],
            "holds": _holds(tel)}}, indent=1))
    return


def _mode_adapter_grow(args, ap):
    """Mode branch `if args.mode == "adapter-grow":`."""
    start, traj, tel, stats = adapter_grow_run(args.data)
    if args.emit_lean:
        emit_lean_adaptergrow(args.emit_lean, start, traj)
    print(json.dumps({"mode": "adapter-grow", **stats,
        "n_steps": len(traj), "steps": _traj_steps(traj),
        "telemetry": {
            "phases": tel["phases"],
            "admissions": tel["admissions"],
            "adapters": tel["adapters"],
            "growthgate": tel["growthgate"],
            "grow_steps_skipped_certified":
                tel["grow_steps_skipped_certified"],
            "block_head_to_head": tel["block_head_to_head"],
            "holds": _holds(tel)}}, indent=1))
    return


def _mode_mini_hagi3(args, ap):
    """Mode branch `if args.mode == "mini-hagi3":`."""
    start, traj, tel, stats = mini_hagi3_run(args.data)
    if args.emit_lean:
        emit_lean_mini3(args.emit_lean, start, traj)
    if args.corrupt:
        emit_bad_mini3(args.corrupt, start, traj)
    _mini_report("mini-hagi3", stats, traj, tel,
                 gpm2=tel["gpm2"])
    return


def _mode_mini_hagi2(args, ap):
    """Mode branch `if args.mode == "mini-hagi2":`."""
    start, traj, tel, stats = mini_hagi2_run(args.data)
    if args.emit_lean:
        emit_lean_mini2(args.emit_lean, start, traj)
    if args.corrupt:
        emit_bad_mini2(args.corrupt, start, traj)
    _mini_report("mini-hagi2", stats, traj, tel)
    return


def _mode_mini_hagi(args, ap):
    """Mode branch `if args.mode == "mini-hagi":`."""
    start, traj, tel, stats = mini_hagi_run(args.data)
    if args.emit_lean:
        emit_lean_mini(args.emit_lean, start, traj)
    if args.corrupt:
        emit_bad_mini(args.corrupt, start, traj)
    _mini_report("mini-hagi", stats, traj, tel)
    return


def _mode_wrbound(args, ap):
    """Mode branch `if args.mode == "wrbound":`."""
    res = wrbound_run(
        args.data, args.steps if args.steps is not None
        else RD_STEPS)
    print(json.dumps({"mode": "wrbound",
        "theorem": "Hagi.Theory.HoldoutWithoutReplacement."
                   "holdout_wr_concentration vs "
                   "Hagi.Theory.HoldoutRisk."
                   "holdout_concentration",
        "model": "real-data certified trunk, "
                 "fixed final model), u = sqerr/L in [0,1]",
        **res}, indent=1))
    return


def _mode_continual_multi(args, ap):
    """Mode branch `if args.mode == "continual-multi":`."""
    res = continual_multi_run(
        args.data, args.steps if args.steps is not None
        else CL_STEPS)
    T = res["n_tasks"]
    print(json.dumps({
        "mode": "continual-multi",
        "n_points": res["n_points"],
        "n_tasks": T,
        "task_sizes": res["task_sizes"],
        "degenerate_skips_task2":
            res["degenerate_skips_task2"],
        "rank_track": res["rank_track"],
        "model": "linear head w in Q^4, loss = MSE; "
                 "GPM arm projects each step of phase t+1 "
                 "onto the complement of span(inputs of "
                 "tasks 1..t) (exact rational GS)",
        "theorem": "Hagi.Theory.ContinualMulti."
                   "gpm_multi_zero_forgetting",
        "rank_certificate": "Hagi.Spectral."
                            "rank_orthogonal_growth",
        "forgetting_matrix_gpm": [
            [str(v) if v is not None else None
             for v in row] for row in res["forget_gpm"]],
        "forgetting_matrix_naive": [
            [str(v) if v is not None else None
             for v in row] for row in res["forget_naive"]],
        "forgetting_gpm_all_zero": all(
            v == 0 for row in res["forget_gpm"]
            for v in row if v is not None),
        "after_gpm": [str(v) for v in res["after_gpm"]],
        "after_naive": [str(v) for v in
                        res["after_naive"]],
        "phases_gpm": [{"t": p["t"],
                       "loss_task": str(p["loss_task"]),
                       "all_task_losses": [v for v in
                                           p["all_task_"
                                             "losses"]],
                       "n_steps": p["n_steps"]}
                      for p in res["phases_gpm"]],
        "phases_naive": [{"t": p["t"],
                         "loss_task": str(p["loss_task"]),
                         "n_steps": p["n_steps"]}
                        for p in res["phases_naive"]],
        "holds_gpm": [[{k: str(v) for k, v in h.items()}
                      for h in tel["holds"]]
                     for tel in res["tel"]],
        "trajectories_gpm": [
            [{k: str(v) for k, v in d.items()}
             for d in traj] for traj in res["traj"]],
    }, indent=1))
    if args.emit_lean:
        emit_lean_contm(args.emit_lean, res)
    return


def _mode_agem_vs_ranktrunc(args, ap):
    """Mode branch `if args.mode == "agem-vs-ranktrunc":`."""
    res = agn_run(
        args.data, args.steps if args.steps is not None
        else AGN_STEPS)
    print(json.dumps({
        "mode": "agem-vs-ranktrunc",
        "n_points": res["n_points"],
        "n_taskA": res["n_A"], "n_taskB": res["n_B"],
        "rank_spanA": res["rankA"], "steps": res["steps"],
        "eps_rank_trunc": res["eps"],
        "model": "linear head w in Q^4 (continual scenario), "
                 "same wA / B data / steps / eta / grid "
                 "for both arms; ONLY the step-direction "
                 "mechanism differs",
        "guarantee": "per-arm admission ONLY by MEASURED "
                     "drop > 0 on B (guarded rollback); "
                     "rank-trunc: per-step per-old-input "
                     "assert |delta.x|^2 <= ||delta||^2 * "
                     "sigmaTail^2 (rank_trunc_forgetting_"
                     "bound); A-GEM: per-conflict assert "
                     "d . g_old >= 0 (agem_step_nonneg_"
                     "interf); loss_A drift is MEASURED "
                     "telemetry (snapping may break the "
                     "pre-snap first-order guarantee)",
        "phase1": res["phase1"],
        "arms": {
            "rank_trunc": {k: v for k, v in
                           res["rank_trunc"].items()
                           if k not in ("traj",
                                        "holds_detail")},
            "agem": {k: v for k, v in res["agem"].items()
                     if k not in ("traj", "holds_detail")}},
        "comparison_table": {
            "columns": ["B_progress", "forgetA",
                        "projections", "committed",
                        "holds"],
            "rank_trunc": {
                "B_progress": res["rank_trunc"][
                    "B_progress"],
                "forgetA": res["rank_trunc"]["forgetA"],
                "projections": res["rank_trunc"][
                    "relaxed_steps"],
                "committed": res["rank_trunc"]["committed"],
                "holds": res["rank_trunc"]["holds"]},
            "agem": {
                "B_progress": res["agem"]["B_progress"],
                "forgetA": res["agem"]["forgetA"],
                "projections": res["agem"]["conflicts"],
                "committed": res["agem"]["committed"],
                "holds": res["agem"]["holds"]}},
        "holds_detail": {
            "rank_trunc": res["rank_trunc"][
                "holds_detail"],
            "agem": res["agem"]["holds_detail"]},
        "trajectory_rank_trunc": [
            {k: str(v) for k, v in d.items()}
            for d in res["rank_trunc"]["traj"]],
        "trajectory_agem": [
            {k: str(v) for k, v in d.items()}
            for d in res["agem"]["traj"]],
    }, indent=1))
    if args.emit_lean:
        emit_lean_agn(args.emit_lean, res)
    return


def _mode_hybrid_continual(args, ap):
    """Mode branch `if args.mode == "hybrid-continual":`."""
    res = hyb_run(
        args.data, args.steps if args.steps is not None
        else HYB_STEPS)
    hyb = res["hybrid"]
    pure = res["pure"]
    print(json.dumps({
        "mode": "hybrid-continual",
        "n_points": res["n_points"],
        "n_taskA": res["n_A"], "n_taskB": res["n_B"],
        "rank_spanA": res["rankA"],
        "rank_spanAB": res["rankAB"], "dim": res["dim"],
        "span_full": res["span_full"],
        "steps": res["steps"],
        "eps_rank_trunc": res["eps"],
        "k_rank_trunc": res["k_rank_trunc"],
        "rank_trunc_degenerate": res["rank_trunc_degenerate"],
        "decision_table": {
            "a_span_free": "rank(spanA U B) < dim -> "
                           "full-GPM (exact projection, "
                           "delta . x = 0 per old input)",
            "b_no_conflict": "span exhausted + <g,g_old> >= 0 "
                             "-> A-GEM free step "
                             "(agem_step_nonneg_interf free "
                             "case)",
            "c_conflict": "span exhausted + <g,g_old> < 0 -> "
                          "rank-trunc (per-point bound "
                          "(delta.x)^2 <= ||delta||^2 * "
                          "sigmaTail^2, rank_trunc_forgetting_"
                          "bound)"},
        "model": "linear head w in Q^4 (continual scenario); "
                 "per-step mechanism selected "
                 "DETERMINISTICALLY from the measured state "
                 "(rank vs dim, dot sign - exact Fractions, "
                 "no randomness)",
        "theorem": "Hagi.Theory.HybridContinual."
                   "hybrid_step_sound: the chosen "
                   "branch's guarantee holds with no "
                   "weakening",
        "guarantee": "every step: certified admission by "
                     "MEASURED drop > 0 on B (guarded "
                     "rollback); branch theorems asserted "
                     "in-branch (delta . x = 0 / dot sign / "
                     "per-point bound); loss_A drift is "
                     "MEASURED telemetry",
        "phase1": res["phase1"],
        "hybrid": {k: v for k, v in hyb.items()
                   if k not in ("traj", "holds_detail",
                                "track")},
        "pure_arms": {
            "rank_trunc": {k: v for k, v in
                           pure["rank_trunc"].items()
                           if k not in ("traj",
                                        "holds_detail")},
            "agem": {k: v for k, v in pure["agem"].items()
                     if k not in ("traj", "holds_detail")}},
        "comparison_table": {
            "columns": ["B_progress", "forgetA",
                        "projections", "committed",
                        "holds"],
            "rank_trunc": {
                "B_progress": pure["rank_trunc"][
                    "B_progress"],
                "forgetA": pure["rank_trunc"]["forgetA"],
                "projections": pure["rank_trunc"][
                    "relaxed_steps"],
                "committed": pure["rank_trunc"][
                    "committed"],
                "holds": pure["rank_trunc"]["holds"]},
            "agem": {
                "B_progress": pure["agem"]["B_progress"],
                "forgetA": pure["agem"]["forgetA"],
                "projections": pure["agem"]["conflicts"],
                "committed": pure["agem"]["committed"],
                "holds": pure["agem"]["holds"]},
            "hybrid": {
                "B_progress": hyb["B_progress"],
                "forgetA": hyb["forgetA"],
                "projections": hyb["mech_counts"][
                    "rankTrunc"],
                "free_steps": hyb["mech_counts"][
                    "agemFree"],
                "full_gpm_steps": hyb["mech_counts"][
                    "fullGPM"],
                "committed": hyb["committed"],
                "holds": hyb["holds"]}},
        "holds_detail": hyb["holds_detail"],
        "hybrid_track": hyb["track"],
        "trajectory_hybrid": [
            {k: str(v) for k, v in d.items()}
            for d in hyb["traj"]],
    }, indent=1))
    if args.emit_lean:
        emit_lean_hyb(args.emit_lean, res)
    return


def _mode_mini_hagi_loop(args, ap):
    """Mode branch `if args.mode == "mini-hagi-loop":`."""
    res = mini_hagi_loop_run(args.data)
    tel = res["tel"]
    print(json.dumps({
        "mode": "mini-hagi-loop",
        "n_points": tel["n_points"],
        "phases": [
            {k: (str(v) if not isinstance(v, (int, float, str,
                                              list, dict))
                 else v) for k, v in p.items()}
            for p in tel["phases"]],
        "final": tel["final"],
        "holds": tel["holds"],
        "negatives": tel["negatives"],
    }, indent=1, default=str))
    if args.emit_lean:
        emit_lean_fullloop(args.emit_lean, res)
    return


def _mode_mini_hagi_loop2(args, ap):
    """Mode branch `if args.mode == "mini-hagi-loop2":`."""
    res = mini_hagi_loop2_run(args.data)
    tel = res["tel"]
    print(json.dumps({
        "mode": "mini-hagi-loop2",
        "n_points": tel["n_points"],
        "iterations": [
            {k: (str(v) if not isinstance(v, (int, float, str,
                                              list, dict))
                 else v) for k, v in p.items()}
            for p in tel["iterations"]],
        "final": tel["final"],
        "holds": tel["holds"],
        "negatives": tel["negatives"],
    }, indent=1, default=str))
    if args.emit_lean:
        emit_lean_loop2(args.emit_lean, res)
    return


def _mode_universal_loop(args, ap):
    """Mode branch `if args.mode == "universal-loop":`."""
    res = universal_loop_run(args.data)
    tel = res["tel"]
    print(json.dumps({
        "mode": "universal-loop",
        "n_points": tel["n_points"],
        "n_domains": tel["n_domains"],
        "iterations": [
            {k: (str(v) if not isinstance(v, (int, float, str,
                                              list, dict))
                 else v) for k, v in p.items()}
            for p in tel["iterations"]],
        "final": tel["final"],
        "holds": tel["holds"],
        "negatives": tel["negatives"],
        "c549_stability": tel["c549_stability"],
        "domains": tel["domains"],
    }, indent=1, default=str))
    if args.emit_lean:
        emit_lean_universal(args.emit_lean, res)
    return


def _mode_distill(args, ap):
    """Mode branch `if args.mode == "distill":`."""
    res = distill_run(args.data)
    tel = res["tel"]
    print(json.dumps({
        "mode": "distill",
        "n_points": tel["n_points"],
        "final": tel["final"],
        "ce_before": {k: str(v) for k, v in
                      res["ce_before"].items()},
        "ce_after": {k: str(v) for k, v in
                     res["ce_after"].items()},
        "negatives": tel["negatives"],
    }, indent=1, default=str))
    if args.emit_lean:
        emit_lean_distill(args.emit_lean, res)
    return


def _mode_mini_hagi_v3(args, ap):
    """Mode branch `if args.mode == "mini-hagi-v3":`."""
    res = mini_hagi_v3_run(args.data)
    tel = res["tel"]
    print(json.dumps({
        "mode": "mini-hagi-v3",
        "n_points": tel["n_points"],
        "phases": tel["phases"],
        "iterations": tel["iterations"],
        "final": tel["final"],
        "holds": tel["holds"],
        "negatives": tel["negatives"],
    }, indent=1, default=str))
    if args.emit_lean:
        emit_lean_v3(args.emit_lean, res)
    return


def _mode_adapter_transfer(args, ap):
    """Mode branch `if args.mode == "adapter-transfer":`."""
    res = adapter_transfer_run(args.data)
    tel = res["tel"]
    print(json.dumps({
        "mode": "adapter-transfer",
        "n_points": tel["n_points"],
        "n_domains": tel["n_domains"],
        "domains": tel["domains"],
        "metric": tel["metric"],
        "steps_budget": tel["steps_budget"],
        "pairs": [
            {k: (v if not isinstance(v, dict) else
                 {k2: (v2 if not isinstance(v2, list) else
                       v2[:3] + ["..."] if len(v2) > 6 else v2)
                  for k2, v2 in v.items()})
             for k, v in p.items()}
            for p in tel["pairs"]],
        "forgetA_pair": tel["forgetA_pair"],
        "final": tel["final"],
    }, indent=1, default=str))
    return


def _mode_adapter_transfer_auto(args, ap):
    """Mode branch `if args.mode == "adapter-transfer-auto":`."""
    import os as _os
    ledger = (ATG_LEDGER
              if _os.path.abspath(args.data)
              == _os.path.abspath(RD_DEFAULT_LEDGER)
              else args.data)
    res = adapter_transfer_auto_run(ledger)
    tel = res["tel"]
    print(json.dumps({
        "mode": "adapter-transfer-auto",
        "corpus": tel["corpus"],
        "n_points": tel["n_points"],
        "n_domains": tel["n_domains"],
        "probe_steps": tel["probe_steps"],
        "gate_rule": tel["gate_rule"],
        "steps_budget": tel["steps_budget"],
        "pairs": [
            {k: (v if not isinstance(v, dict) else
                 {k2: (v2 if not isinstance(v2, list) else
                       v2[:3] + ["..."] if len(v2) > 6 else v2)
                  for k2, v2 in v.items()})
             for k, v in p.items()}
            for p in tel["pairs"]],
        "final": tel["final"],
    }, indent=1, default=str))
    return


def _mode_adaptive_span(args, ap):
    """Mode branch `if args.mode == "adaptive-span":`."""
    print(json.dumps(adaptive_span_run(), indent=1))
    return


def _mode_generate_hier(args, ap):
    """Mode branch `if args.mode == "generate-hier":`."""
    if args.cost_regime is None:
        print(json.dumps(generate_hier_run(), indent=1))
        return
    # Certified w-choice telemetry by the rule.
    # Witness cross-check (Lean #eval
    # n = 100000): reads {6250, 1563, 391} and linear-cost
    # {100000, 100032, 100096} for w in {16, 64, 256} --
    # fail-closed pinned asserts (python twin == Lean).
    WITNESS_W = [16, 64, 256]
    WITNESS_READS = [6250, 1563, 391]
    WITNESS_LINEAR = [100000, 100032, 100096]
    for w, wr in zip(WITNESS_W, WITNESS_READS):
        assert (100000 + w - 1) // w == wr, \
            f"ABORT: reads({w}) != Lean witness {wr}"
    for w, wl in zip(WITNESS_W, WITNESS_LINEAR):
        assert w * ((100000 + w - 1) // w) == wl, \
            f"ABORT: linear cost({w}) != witness {wl}"
    cases = [540, 4032, 8128, 100000]
    rows = [cost_regime_w(args.cost_regime, n, args.cw_wmax,
                          a=args.cw_a, c=args.cw_c,
                          alpha=args.cw_alpha)
            for n in cases]
    w100k = next(r for r in rows if r["n"] == 100000)
    cmp_by_w = {e["w"]: e for e in w100k["w_compare"]}
    for w, wr in zip(WITNESS_W, WITNESS_READS):
        assert cmp_by_w[w]["reads"] == wr, \
            "ABORT: reads drift vs witness"
    ok = all(r["regime"] == args.cost_regime for r in rows)
    print(json.dumps({
        "mode": "generate-hier", "cost_regime": args.cost_regime,
        "a": rows[0]["a"], "c": rows[0]["c"],
        "alpha": rows[0]["alpha"], "w_max": args.cw_wmax,
        "witness_check": ("n=100000: reads "
                          "6250/1563/391, linear-cost "
                          "100000/100032/100096 -- pinned "
                          "asserts PASS"),
        "rows": rows, "verdict": "PASS" if ok else "FAIL",
    }, indent=1))
    return


def _mode_certified_warmup_sim(args, ap):
    """Mode branch `if args.mode == "certified-warmup-sim":`."""
    res = certified_warmup_sim_run(args.data) # policy resolves args.data
    print(json.dumps(res, indent=1, sort_keys=True))
    return


def _mode_transfer_gate_certified(args, ap):
    """Mode branch `if args.mode == "transfer-gate-certified":`."""
    import os as _os
    ledger = (ATG_LEDGER
              if _os.path.abspath(args.data)
              == _os.path.abspath(RD_DEFAULT_LEDGER)
              else args.data)
    res = transfer_gate_certified_run(ledger)
    tel = res["tel"]
    print(json.dumps({
        "mode": tel["mode"],
        "corpus": tel["corpus"],
        "n_points": tel["n_points"],
        "n_domains": tel["n_domains"],
        "lr_mode": tel["lr_mode"],
        "gamma_old_constant": tel["gamma_old_constant"],
        "n": tel["n"],
        "gate_rule": tel["gate_rule"],
        "steps_budget": tel["steps_budget"],
        "pairs": [
            {k: (v if not isinstance(v, dict) else
                 {k2: (v2 if not isinstance(v2, list) else
                       v2[:3] + ["..."] if len(v2) > 6 else v2)
                  for k2, v2 in v.items()})
             for k, v in p.items()}
            for p in tel["pairs"]],
        "final": tel["final"],
    }, indent=1, default=str))
    return


def _mode_self_compress_loop(args, ap):
    """Mode branch `if args.mode == "self-compress-loop":`."""
    res = self_compress_loop_run(args.data)
    tel = res["tel"]
    print(json.dumps({
        "mode": "self-compress-loop",
        "n_points": tel["n_points"],
        "phase0": tel["phase0"],
        "iterations": tel["iterations"],
        "final": tel["final"],
        "holds": tel["holds"],
        "negatives": tel["negatives"],
        "matryoshka": tel["matryoshka"],
    }, indent=1, default=str))
    if args.emit_lean:
        emit_lean_selfcomp(args.emit_lean, res)
    return


def _mode_universal_loop_nl(args, ap):
    """Mode branch `if args.mode == "universal-loop-nl":`."""
    res = universal_loop_nl_run(args.data)
    tel = res["tel"]
    print(json.dumps({
        "mode": "universal-loop-nl",
        "n_points": tel["n_points"],
        "n_domains": tel["n_domains"],
        "language": tel["language"],
        "iterations": [
            {k: (str(v) if not isinstance(v, (int, float, str,
                                              list, dict))
                 else v) for k, v in p.items()}
            for p in tel["iterations"]],
        "final": tel["final"],
        "holds": tel["holds"],
        "negatives": tel["negatives"],
        "h_verdict": tel["h_verdict"],
        "residual_after_linear": tel["residual_after_linear"],
        "domains": tel["domains"],
    }, indent=1, default=str))
    if args.emit_lean:
        emit_lean_universal_nl(args.emit_lean, res)
    return


def _mode_adapter_continual(args, ap):
    """Mode branch `if args.mode == "adapter-continual":`."""
    res = adapter_continual_run(args.data)
    print(json.dumps({
        "mode": "adapter-continual",
        "n_points": res["n_points"],
        "n_taskA": res["n_A"], "n_taskB": res["n_B"],
        "params": {"trunk": res["params_trunk"],
                   "adapter": res["params_adapter"]},
        "model": "frozen trunk w (Q^4, phase-0 certified "
                 "on A) + per-task LoRA adapters r=1 on the "
                 "features, linear head; loss = MSE",
        "theorem": "Hagi.Theory.AdapterGrowth."
                   "adapter_per_task_sound: "
                   "structural zero-forgetting -- frozen "
                   "adapter => task output identical, "
                   "no projections/budgets",
        "phase0": {"n_steps": res["trunk"]["steps"],
                   "lossA": str(res["trunk"]["lossA"])},
        "iso": {
            "n_steps_adA": len(res["iso"]["trajA"]),
            "n_steps_adB": len(res["iso"]["trajB"]),
            "lossA_after_adA":
                str(res["iso"]["lossA_after_adA"]),
            "lossA_after_adB":
                str(res["iso"]["lossA_after_adB"]),
            "lossB_after_adB":
                str(res["iso"]["lossB_after_adB"]),
            "forgetA": str(res["iso"]["forgetA"]),
            "forgetA_float":
                float(res["iso"]["forgetA"]),
            "B_progress": str(sum(
                (s_["drop"] for s_ in res["iso"]["trajB"]),
                F(0)))},
        "shared_baseline": {
            "n_steps": len(res["shared"]["trajS"]),
            "forgetA": str(res["shared"]["forgetA"]),
            "forgetA_float":
                float(res["shared"]["forgetA"]),
            "B_progress": str(sum(
                (s_["drop"] for s_ in res["shared"]["trajS"]),
                F(0)))},
        "trunk_neg": {
            "n_steps": len(res["trunk_neg"]["trajN"]),
            "forgetA": str(res["trunk_neg"]["forgetA"]),
            "forgetA_float":
                float(res["trunk_neg"]["forgetA"])},
        "trajectory_iso_adA": [
            {k: str(v) for k, v in d.items()}
            for d in res["iso"]["trajA"]],
        "trajectory_iso_adB": [
            {k: str(v) for k, v in d.items()}
            for d in res["iso"]["trajB"]],
        "trajectory_shared": [
            {k: str(v) for k, v in d.items()}
            for d in res["shared"]["trajS"]],
    }, indent=1))
    if args.emit_lean:
        emit_lean_adaptercont(args.emit_lean, res)
    return


def _mode_continual(args, ap):
    """Mode branch `if args.mode == "continual":`."""
    res = continual_run(
        args.data, args.steps if args.steps is not None
        else CL_STEPS)
    print(json.dumps({
        "mode": "continual",
        "n_points": res["n_points"],
        "n_taskA": res["n_A"], "n_taskB": res["n_B"],
        "rank_spanA": res["rankA"],
        "model": "linear head w in Q^4 (GPM theorem "
                 "setting), loss = MSE",
        "guarantee": "per-step MEASURED drop > 0 + guarded "
                     "rollback; GPM steps "
                     "gpmOrth-exact (asserted per step)",
        "phase1": {
            "lossA_before": str(res["startA"]),
            "lossA_after": str(res["lossA_after1"]),
            "n_steps": len(res["traj1"]),
            "loss_track": [str(d["obj"]) for d in
                           res["traj1"]]
                          + [str(res["traj1"][-1]["obj'"])]},
        "phase2": {
            "lossB_before": str(res["lossB_before2"]),
            "lossB_naive": str(res["lossB_naive"]),
            "lossB_gpm": str(res["lossB_gpm"]),
            "lossA_after_naive": str(res["lossA_naive"]),
            "lossA_after_gpm": str(res["lossA_gpm"]),
            "forgetting_naive": str(res["forget_naive"]),
            "forgetting_gpm": str(res["forget_gpm"]),
            "forgetting_naive_float":
                float(res["forget_naive"]),
            "forgetting_gpm_float":
                float(res["forget_gpm"]),
            "n_steps_naive": len(res["trajN"]),
            "n_steps_gpm": len(res["trajG"])},
        "holds": {
            "phase1": [{k: str(v) for k, v in h.items()}
                       for h in res["tel1"]["holds"]],
            "naive": [{k: str(v) for k, v in h.items()}
                      for h in res["telN"]["holds"]],
            "gpm": [{k: str(v) for k, v in h.items()}
                    for h in res["telG"]["holds"]]},
        "trajectory_phase1": [{k: str(v) for k, v in
                               d.items()}
                              for d in res["traj1"]],
        "trajectory_naive": [{k: str(v) for k, v in
                              d.items()} for d in
                             res["trajN"]],
        "trajectory_gpm": [{k: str(v) for k, v in d.items()}
                           for d in res["trajG"]],
    }, indent=1))
    if args.emit_lean:
        emit_lean_cont(args.emit_lean, res)
    return


def _mode_real_data(args, ap):
    """Mode branch `if args.mode == "real-data":`."""
    start, traj, tel, stats, _ = real_data_run(
        args.data, args.steps if args.steps is not None
        else RD_STEPS)
    print(json.dumps({
        "mode": "real-data",
        "start": str(start),
        "n_steps": len(traj),
        "loss_track": [str(d["obj"]) for d in traj]
                      + [str(traj[-1]["obj'"])],
        "holdout_track": [str(d["risk"]) for d in traj]
                         + [str(traj[-1]["risk'"])],
        "stats": {k: (v if not isinstance(v, dict) else
                      {kk: (str(vv) if isinstance(vv, F)
                            else vv)
                       for kk, vv in v.items()})
                  for k, v in stats.items()},
        "telemetry": {
            "model": tel["model"],
            "steps": [{k: str(v) for k, v in s.items()}
                      for s in tel["steps"]],
            "holds": [{k: str(v) for k, v in h.items()}
                      for h in tel["holds"]],
        },
        "trajectory": [{k: str(v) for k, v in d.items()}
                       for d in traj],
    }, indent=1))
    if args.emit_lean:
        emit_lean_real(args.emit_lean, start, traj,
                       witness_steps=4, full_steps=len(traj))
    return


def _mode_cert_sandwich(args, ap):
    """Mode branch `if args.mode == "cert-sandwich":`."""
    start, traj, tel, stats, wfin = cert_sandwich_run(
        args.data, args.steps if args.steps is not None
        else CS_STEPS)
    print(json.dumps({
        "mode": "cert-sandwich",
        "start": str(start),
        "n_steps": len(traj),
        "cert_track": [s["certCE"] for s in tel["steps"]]
                      + [tel["steps"][-1]["certCE'"]],
        "trueCE_track": [s["trueCE"] for s in tel["steps"]]
                        + [tel["steps"][-1]["trueCE'"]],
        "gapW_track": [s["gapW"] for s in tel["steps"]]
                      + [tel["steps"][-1]["gapW'"]],
        "drop_track": [str(s["drop"]) for s in tel["steps"]],
        "stats": stats,
        "telemetry": {
            "steps": [{k: (str(v) if not isinstance(
                v, float) else v)
                for k, v in s.items()}
                for s in tel["steps"]],
            "holds": [{k: str(v) for k, v in
                       h.items()} for h in tel["holds"]],
        },
        "trajectory": [{k: str(v) for k, v in d.items()}
                       for d in traj],
    }, indent=1))
    if args.emit_lean:
        emit_lean_cs(args.emit_lean, start, traj,
                     witness_steps=2, full_steps=len(traj))
    if args.corrupt:
        emit_bad_cs(args.corrupt, start, traj)
    return


def _mode_trunk_train(args, ap):
    """Mode branch `if args.mode == "trunk-train":`."""
    start, traj, tel, theta = trunk_train_run(
        args.steps if args.steps is not None else TT_STEPS)
    print(json.dumps({
        "mode": "trunk-train",
        "start": str(start),
        "train_loss_final": str(traj[-1]["obj'"]),
        "holdout_final": str(traj[-1]["risk'"]),
        "n_steps": len(traj),
        "loss_track": [str(d["obj"]) for d in traj]
                      + [str(traj[-1]["obj'"])],
        "holdout_track": [str(d["risk"]) for d in traj]
                         + [str(traj[-1]["risk'"])],
        "telemetry": {
            "model": tel["model"],
            "steps": [{k: str(v) for k, v in s.items()}
                      for s in tel["steps"]],
            "holds": [{k: str(v) for k, v in h.items()}
                      for h in tel["holds"]],
        },
        "trajectory": [{k: str(v) for k, v in d.items()}
                       for d in traj],
        "params_final": str(tt_flat(theta)),
    }, indent=1))
    if args.emit_lean:
        emit_lean_trunk(args.emit_lean, start, traj)
    if args.corrupt:
        emit_lean_trunk(args.corrupt, start, traj, bad=True)
    return


def _mode_full_pipeline(args, ap):
    """Mode branch `if args.mode == "full-pipeline":`."""
    start, traj, tel, wfin, featsfin = full_pipeline_run()
    print(json.dumps({
        "mode": "full-pipeline",
        "start": str(start),
        "train_loss_final": str(traj[-1]["obj'"]),
        "holdout_final": str(traj[-1]["risk'"]),
        "n_steps": len(traj),
        "phase_steps": {p: sum(1 for r in traj if r["phase"] == p)
                        for p in dict.fromkeys(r["phase"]
                                               for r in traj)},
        "loss_track": [str(r["obj"]) for r in traj]
                      + [str(traj[-1]["obj'"])],
        "holdout_track": [str(r["risk"]) for r in traj]
                         + [str(traj[-1]["risk'"])],
        "telemetry": {
            "phases": tel["phases"],
            "rejects": [{k: str(v) for k, v in rr.items()}
                        for rr in tel["rejects"]],
            "holds": [{k: str(v) for k, v in hh.items()}
                      for hh in tel["holds"]],
            "admissions": [{k: (str(v) if not isinstance(v, bool)
                                else v) for k, v in aa.items()}
                           for aa in tel["admissions"]],
            "stop": tel.get("stop")},
        "trajectory": [{k: str(v) for k, v in d.items()}
                       for d in traj],
        "weights_final": "[" + ", ".join(map(str, wfin)) + "]",
        "feats_dim": len(featsfin),
    }, indent=1))
    if args.emit_lean:
        emit_lean_full(args.emit_lean, start, traj)
    if args.corrupt:
        emit_bad_full(args.corrupt, start, traj)
    return


def _mode_hadamard_tern(args, ap):
    """Mode branch `if args.mode == "hadamard-tern":`."""
    start, traj, holds, states, jump = train_ht(
        args.grad_steps if args.grad_steps is not None else 1,
        args.ft_steps if args.ft_steps is not None else 1)
    print(json.dumps({
        "mode": "hadamard-tern",
        "K": HT_K,
        "eta": str(F(1) / ht_L()), "L": str(ht_L()),
        "start": str(start),
        "train_loss_final": str(traj[-1]["obj'"]),
        "holdout_final": str(traj[-1]["risk'"]),
        "jump": {k: (str(v) if not isinstance(v, (bool, list))
                     else ([str(t) for t in v]
                           if isinstance(v, list) else v))
                 for k, v in jump.items()},
        "holds": [{k: (str(v) if not isinstance(v, (bool, list))
                       else ([str(t) for t in v]
                             if isinstance(v, list) else v))
                   for k, v in h.items()} for h in holds],
        "trajectory": [{k: str(v) for k, v in d.items()}
                       for d in traj],
        "weights": ["[" + ", ".join(map(str, w)) + "]"
                    for w in states],
    }, indent=1))
    if args.emit_lean:
        emit_lean_tern(args.emit_lean, start, traj)
    if args.corrupt:
        emit_bad_tern(args.corrupt, start, traj)
    return


def _mode_ef21_step(args, ap):
    """Mode branch `if args.mode == "ef21-step":`."""
    steps = args.steps if args.steps is not None             else EF21_STEPS_DEFAULT
    start, traj, rejects, states, stats = train_ef21(steps)
    print(json.dumps({
        "mode": "ef21-step",
        "eta": str(stats["eta"]), "scale": str(stats["scale"]),
        "start": str(start),
        "train_loss_final": str(traj[-1]["obj'"]),
        "holdout_final": str(traj[-1]["risk'"]),
        "stats": {k: (str(v) if not isinstance(v, int)
                      else v) for k, v in stats.items()},
        "rejects": [{k: (str(v) if not isinstance(v, (bool, list))
                         else ([str(t) for t in v]
                               if isinstance(v, list) else v))
                     for k, v in r.items()} for r in rejects],
        "trajectory": [{k: (str(v) if not isinstance(v, list)
                            else [str(t) for t in v])
                        for k, v in d.items()} for d in traj],
        "weights": ["[" + ", ".join(map(str, w)) + "]"
                    for w in states],
    }, indent=1))
    if args.emit_lean:
        emit_lean_ef21(args.emit_lean, start, traj, rejects)
    if args.corrupt:
        emit_bad_ef21(args.corrupt, start, traj)
    return


def _mode_grow_stop(args, ap):
    """Mode branch `if args.mode == "grow-stop":`."""
    gs_base = args.grad_steps if args.grad_steps is not None \
        else 2
    gs_grown = args.ft_steps if args.ft_steps is not None \
        else 1
    start, traj, admissions, h0, stop_rec = grow_stop_run(
        gs_base, gs_grown)
    blocked = next((a for a in admissions
                    if stop_rec is not None and not a["admitted"]),
                   None)
    print(json.dumps({
        "mode": "grow-stop",
        "lam": str(GS_LAM), "delta": str(GS_DELTA),
        "threshold": str(GS_THRESH),
        "holdout_0": str(h0),
        "start": str(start),
        "train_loss_final": str(traj[-1]["obj'"]),
        "holdout_final": str(traj[-1]["risk'"]),
        "stop": {k: str(v) for k, v in stop_rec.items()},
        "admissions": [{k: (str(v) if not isinstance(v, bool)
                            else v) for k, v in a.items()}
                       for a in admissions],
        "trajectory": [{k: str(v) for k, v in d.items()}
                       for d in traj],
    }, indent=1))
    if args.emit_lean:
        emit_lean_grow_stop(args.emit_lean, start, traj,
                            stop_rec, blocked)
    if args.corrupt:
        emit_bad_grow_stop(args.corrupt, start, traj)
    return


def _mode_grow(args, ap):
    """Mode branch `if args.mode == "grow":`."""
    start, traj, admissions, hist = grow_run(
        args.grad_steps if args.grad_steps is not None else 1,
        args.ft_steps if args.ft_steps is not None else 1)
    rej = next((a for a in admissions if not a["admitted"]),
               None)
    print(json.dumps({
        "mode": "grow",
        "lamM": str(GROW_LAMM), "lamR": str(GROW_LAMR),
        "eps_cert": str(GROW_EPS),
        "start": str(start),
        "train_loss_final": str(traj[-1]["obj'"]),
        "holdout_final": str(traj[-1]["risk'"]),
        "admissions": [{k: (str(v) if not isinstance(v, bool)
                            else v) for k, v in a.items()}
                       for a in admissions],
        "trajectory": [{k: str(v) for k, v in d.items()}
                       for d in traj],
        "weights": ["[" + ", ".join(map(str, w)) + "]"
                    for w in hist],
    }, indent=1))
    if args.emit_lean:
        emit_lean_grow(args.emit_lean, start, traj,
                       reject=rej)
    if args.corrupt:
        emit_bad_grow(args.corrupt, start, traj)
    return


def _mode_cert_tern(args, ap):
    """Mode branch `if args.mode == "cert-tern":`."""
    start, traj, holds, states, jump = train_tern(
        args.grad_steps if args.grad_steps is not None else 1,
        args.ft_steps if args.ft_steps is not None else 1)
    print(json.dumps({
        "mode": "cert-tern",
        "eta": str(F(1) / ce_L()), "L": str(ce_L()),
        "start": str(start),
        "train_loss_final": str(traj[-1]["obj'"]),
        "holdout_final": str(traj[-1]["risk'"]),
        "jump": {k: (str(v) if not isinstance(v, (bool, list))
                     else v) for k, v in jump.items()},
        "holds": [{k: (str(v) if not isinstance(v, (bool, list))
                       else v) for k, v in h.items()} for h in holds],
        "trajectory": [{k: str(v) for k, v in d.items()}
                       for d in traj],
        "weights": ["[" + ", ".join(map(str, w)) + "]"
                    for w in states],
    }, indent=1))
    if args.emit_lean:
        emit_lean_tern(args.emit_lean, start, traj)
    if args.corrupt:
        emit_bad_tern(args.corrupt, start, traj)
    if args.hold_demo:
        emit_hold_tern(args.hold_demo, start, traj)
    return


def _mode_cert_ce(args, ap):
    """Mode branch `if args.mode == "cert-ce":`."""
    steps = args.steps if args.steps is not None else 2
    start, traj, states, eta, L = train_ce(steps)
    print(json.dumps({
        "mode": "cert-ce",
        "L": str(L), "eta": str(eta),
        "start": str(start),
        "train_loss_final": str(traj[-1]["obj'"]),
        "holdout_final": str(traj[-1]["risk'"]),
        "trajectory": [{k: str(v) for k, v in d.items()}
                       for d in traj],
        "weights": ["[" + ", ".join(map(str, w)) + "]"
                    for w in states],
    }, indent=1))
    if args.emit_lean:
        emit_lean_ce(args.emit_lean, start, traj)
    if args.corrupt:
        emit_bad_ce(args.corrupt, start, traj)
    return


def _mode_quad_default(args, ap):
    """Mode branch: default quad bench (train + report + optional witnesses); kept verbatim from the original script tail."""
    steps = args.steps if args.steps is not None else 5
    start, traj = train(steps)
    print(json.dumps({"start": str(start), "trajectory":
                      [{k: str(v) for k, v in d.items()} for d in traj]},
                     indent=1))
    if args.emit_lean:
        emit_lean(args.emit_lean, start, traj)
    if args.corrupt:
        emit_bad(args.corrupt, start, traj)
