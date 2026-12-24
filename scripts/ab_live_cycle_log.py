"""Live-book facts from HAGI_v2/checkpoints/cycle.log (the code agent's running instance).

Read-only parse of the intake log. No model needed. Reports, per intake:
  phases  : where the wall time goes (the phase named 'repair' is the timer at unified.py:611
            -> record at :933, i.e. ALL post-processing: _mean_harm_exceeds over every old
            domain, _gate_fiber, _fiber_top_victims, _gpm_protect_candidates, _maybe_shrink,
            _fit_domain_adapter; _repair_forgetting itself is off by default, :1271);
  CE      : book CE after each intake and jumps between intakes, split by whether the intake
            was flagged 'gate unprotected: rolled_back_no_anchor' (unprotected = no anchor);
  mentions: HOLD/DROP/GROW (shrink/widen ever firing), lone, rolled_back.
Usage: python scripts/ab_live_cycle_log.py [path-to-cycle.log]
"""
import re, sys, numpy as np
path = sys.argv[1] if len(sys.argv) > 1 else "C:/HAGI_v2/checkpoints/cycle.log"
d = open(path, encoding="utf-8", errors="replace").read(); lines = d.split("\n")
ph = np.array(re.findall(r"\{'grow': ([\d.]+), 'pre_ce': ([\d.]+), 'train': ([\d.]+), 'adapters': ([\d.]+), 'repair': ([\d.]+), 'neural': ([\d.]+), 'symbolic': ([\d.]+)\}", d), dtype=float)
names = ["grow","pre_ce","train","adapters","repair","neural","symbolic"]; tot = ph.sum(0)
print("intakes with phase breakdown: %d | mean wall per intake %.0f s" % (len(ph), ph.sum(1).mean()))
for i in np.argsort(-tot): print("  %-9s total %7.0f s  share %.2f  mean %4.0f s" % (names[i], tot[i], tot[i] / tot.sum(), ph[:, i].mean()))
print("train/neural = %.2f | 'repair'/train = %.2f | train share of intake = %.2f" % (ph[:,2].sum()/ph[:,5].sum(), ph[:,4].sum()/ph[:,2].sum(), ph[:,2].sum()/ph.sum()))
rows = []; unprot = False
for l in lines:
    if "gate unprotected" in l: unprot = True
    m = re.search(r"\[ns_(\d+)\] neural: .*→ CE ([\d.]+)", l)
    if m: rows.append((int(m.group(1)), float(m.group(2)), unprot)); unprot = False
ce = np.array([r[1] for r in rows]); u = np.array([r[2] for r in rows]); dc = np.diff(ce)
print("\nCE after intake: n=%d first %.3f last %.3f min %.3f max %.3f | jumps >+0.05: %d, >+0.10: %d, <-0.05: %d (of %d), largest +%.3f" % (len(ce), ce[0], ce[-1], ce.min(), ce.max(), (dc>0.05).sum(), (dc>0.10).sum(), (dc<-0.05).sum(), len(dc), dc.max()))
print("jump after PROTECTED intakes  (n=%2d): mean %+.3f, >+0.05: %d" % ((~u[1:]).sum(), dc[~u[1:]].mean(), (dc[~u[1:]]>0.05).sum()))
print("jump after UNPROTECTED intakes(n=%2d): mean %+.3f, >+0.05: %d   ids %s" % (u[1:].sum(), dc[u[1:]].mean() if u[1:].any() else float("nan"), (dc[u[1:]]>0.05).sum(), [r[0] for r in rows if r[2]]))
for k in ["HOLD", "DROP", "GROW", "lone", "rolled_back_no_anchor", "evolve: accepted", "evolve: rejected"]:
    print("  mentions %-24s %d" % (k, d.count(k)))
