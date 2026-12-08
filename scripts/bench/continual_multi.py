"""Benches семейства `continual_multi` (перенесены без изменений из scripts/bench_bridge.py)."""
from fractions import Fraction as F
from bench._common import (
    CLM_ETA,
    CLM_GRID,
    CL_D,
    CL_STEPS,
    _write_text,
    cl_certified_loop,
    cl_complement_projector,
    cl_gs_basis,
    cl_mse,
    clm_split,
    corpus_abort,
    lean_step,
    rat,
    rd_load_dataset
)


def continual_multi_run(ledger_path, steps=CL_STEPS):
    """T = 3 sequential phases with ACCUMULATED GPM subspaces,
    naive control arm; per-phase telemetry: loss of the current
    task, losses of ALL previous tasks (forgetting matrix),
    rank track of the accumulated span."""
    pts = rd_load_dataset(ledger_path)
    if len(pts) < 100:
        corpus_abort(
            f"expected 100+ real points, got {len(pts)}",
            hint="continual-multi")
    tasks, skipped2 = clm_split(pts)
    T = len(tasks)
    res = {"n_points": len(pts), "n_tasks": T,
           "task_sizes": [len(t) for t in tasks],
           "degenerate_skips_task2": skipped2}
    rank_track = []
    past_x = []
    for t in range(T):
        r0 = len(past_x)
        past_x = past_x + [x for x, _ in tasks[t]]
        rank_track.append({
            "t": t, "n_inputs_cum": len(past_x),
            "rank_before": len(cl_gs_basis(
                past_x[:-len(tasks[t])])),
            "rank_after": len(cl_gs_basis(past_x)),
            "n_new_indep": len(cl_gs_basis(past_x))
            - len(cl_gs_basis(
                past_x[:-len(tasks[t])]))})
    res["rank_track"] = rank_track
    for arm in ("naive", "gpm"):
        w = [F(0)] * CL_D
        after = []            # loss on task s right after phase s
        forget = [[None] * T for _ in range(T)]
        phases = []
        for t in range(T):
            past_x = [x for s_ in range(t)
                      for x, _ in tasks[s_]]
            if t == 0:
                traj, tel, w = cl_certified_loop(
                    w, tasks[0], tasks[T-1], steps,
                    eta=CLM_ETA, grid=CLM_GRID)
            else:
                basis = cl_gs_basis(past_x)
                assert len(basis) < CL_D, \
                    "ABORT: accumulated span full - " \
                    "complement trivial"
                Q = cl_complement_projector(basis)
                ortho = [p for s_ in range(t) for p in tasks[s_]]
                traj, tel, w = cl_certified_loop(
                    w, tasks[t], tasks[T-1], steps,
                    Q=(Q if arm == "gpm" else None),
                    ortho_data=(ortho if arm == "gpm"
                                else None),
                    eta=CLM_ETA, grid=CLM_GRID)
            after.append(cl_mse(w, tasks[t]))
            # forgetting matrix row: loss of EVERY task s at the
            # end of phase t vs right after phase s
            row = []
            for s_ in range(T):
                ls = cl_mse(w, tasks[s_]) if s_ <= t else None
                if s_ <= t:
                    forget[t][s_] = ls - after[s_]
                row.append(str(ls) if ls is not None else None)
            if arm == "gpm" and t > 0:
                for s_ in range(t):
                    assert cl_mse(w, tasks[s_]) == after[s_], \
                        f"ABORT: task {s_+1} loss moved under " \
                        f"GPM phase {t+1}"
            phases.append({
                "t": t,
                "loss_task": cl_mse(w, tasks[t]),
                "all_task_losses": row,
                "n_steps": len(traj), "w": list(w)})
            if arm == "gpm":
                res.setdefault("traj", []).append(traj)
                res.setdefault("tel", []).append(tel)
        res[f"phases_{arm}"] = phases
        res[f"forget_{arm}"] = forget
        res[f"final_w_{arm}"] = w
        res[f"after_{arm}"] = after
    return res

def emit_lean_contm(path, res, witness_steps=4):
    """Witness: per-phase GPM-arm literal trajectories
    (CertStepData prefixes) + #eval checkTrajectory + valid
    theorems + #check of the multi-task theory and the rank
    certificate; header documents FULL counts honestly."""
    out = ["-- multi-task continual witness (real "
           "unified_ledger data).\n"
           f"-- tasks: {res['task_sizes']} pts; FULL accepted "
           "GPM steps per phase: "
           + ", ".join(str(len(p)) for p in res["phases_gpm"])
           + "; first machine-checked prefixes below.\n"
           "-- GPM phases preserve ALL previous task losses "
           "EXACTLY (Hagi.Theory.ContinualMulti."
           "gpm_multi_zero_forgetting;\n"
           "-- per-step asserts: gpmOrth + exact loss "
           "invariance on every past task point).\n"
           "-- Rank track certificate: Hagi.Spectral."
           "rank_orthogonal_growth (k new orthogonal "
           "independent rows => rank +k exactly).\n"
           "import Hagi.Runtime.CertChecker\n"
           "import Hagi.Theory.Continual\n"
           "import Hagi.Spectral.RankGrowth\n\n"
           "open Hagi.Runtime\n\n"]
    for t, (ph, traj) in enumerate(zip(res["phases_gpm"],
                                       res["traj"])):
        name = f"P{t+1}"
        start = (res["phases_gpm"][t-1]["loss_task"]
                 if t else F(0))
        start = traj[0]["obj"]
        ds = [dict(d) for d in traj[:witness_steps]]
        out.append(f"def benchStartC488{name} : ℚ := "
                   f"{rat(start)}\n\n"
                   f"def benchTrajectoryC488{name} : List "
                   "Hagi.Runtime.CertStepData :=\n"
                   + "[\n" + ",\n".join(lean_step(d) for d in ds)
                   + "\n]\n\n"
                   f"#eval checkTrajectory benchStartC488{name} "
                   f"benchTrajectoryC488{name}\n\n"
                   f"theorem continual_multi_{name.lower()}_valid"
                   " :\n"
                   f"    checkTrajectory benchStartC488{name} "
                   f"benchTrajectoryC488{name} = true := by\n"
                   "  set_option linter.unusedSimpArgs false in\n"
                   "  simp only [checkTrajectory, checkStep, "
                   f"benchStartC488{name}, "
                   f"benchTrajectoryC488{name}, "
                   "Bool.and_eq_true, decide_eq_true_eq]\n"
                   "  norm_num\n\n")
    out.append("#check @Hagi.Theory.ContinualMulti."
               "gpm_multi_zero_forgetting\n"
               "#check @Hagi.Spectral.rank_orthogonal_growth\n")
    _write_text(path, ("".join(out)))
