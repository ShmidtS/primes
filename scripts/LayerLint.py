#!/usr/bin/env python3
"""LayerLint: import graph must respect layer order.

Layer map by current folder. A module may import only from
STRICTLY LOWER layers. Violations must be listed in
LAYER_EXCEPTIONS (a shrinking allowlist).
"""
import re
import sys
from pathlib import Path

from _shared import MODULE_SUFFIX, lean_files

ROOT = Path(__file__).resolve().parent.parent / "Hagi"
# layer assignment of Hagi/<Folder> (higher = later = may
# import lower).
LAYERS = {
    # Math is the canonical math carrier at layer 0 (Hagi/Math dir;
    # namespaces stay file-declared).
    "Math": 0,
    "Cert": 2,        # canonical certification kernel
    "Information": 1,   # information-theoretic capacity layer
    "Core": 1,           # component algebra (Spec-to-be)
    "Architecture": 2,
    "Data": 2,
    "Energy": 2,
    "Probability": 2,
    "External": 2,
    "Ensemble": 3,
    "Step": 3,
    "Optimization": 3,
    "Runtime": 3,
    "System": 3,   # state layer (GrowthState)
    "State": 3,     # canonical TrainState layer
    "Contracts": 7,  # certificate contracts above Unified/State
    "Challenge": 7,  # capstone consumers above Unified
    "Model": 4,
    "Growth": 4,
    "Budget": 4,
    "Dynamics": 5,
    "Pretraining": 5,
    "Autonomy": 5,
    "Unified": 6,
    # Contracts (7: EProcMonitor reuse) and Unified (6: Ville engine).
    "Training": 8,
    # semantics layer — independent ModelSpec/ObjectiveSpec
    # records and their combinations; above Model (4), below Unified (6).
    "Semantics": 5,
    # theory-chain facade layer — the unified CE
    # chain reusing pieces from Model(4)/Unified(6); nothing imports it
    # from below, so it caps the import DAG like Contracts/Challenge.
    "Theory": 7,
    # StatMech and Learning sit above Model (4) and below Unified (6); System
    # imports Learning.TrainingTransition, so Learning must stay <= System-correct in the
    # import DAG — the two upward edges of Learning are pinned in LAYER_EXCEPTIONS.
    "Learning": 4,
    "StatMech": 5,
    # causal-inference leaf: imports Core/External(2)/Probability(2), nothing imports it.
    "Causality": 3,
}

# known violations, to be removed one by one:
LAYER_EXCEPTIONS = {
    # сокращающийся baseline межпапочных рёбер
    # External/MemT/GDN2 -> Optimization.InexactContraction
    # (внешний остров MemT; кандидат на вынос из дерева после миграции)
    ("External/MemT/GDN2.lean", "Optimization/InexactContraction.lean"),
    # Learning -> higher layers (found when Learning was added to the map):
    # Learning/AdapterBank -> Training/NewNeuronInit (8),
    # Learning/ContinualForgetting -> Contracts/AuditLedger (7). Candidates to move down.
    ("Learning/AdapterBank.lean", "Training/NewNeuronInit.lean"),
    ("Learning/ContinualForgetting.lean", "Contracts/AuditLedger.lean"),
    # System(3) -> Learning(4). TrainingTransition imports Learning/ToyTrajectory, so
    # moving it down into System needs ToyTrajectory moved too — pinned until then.
    ("System/GrowthComputed.lean", "Learning/TrainingTransition.lean"),
    ("System/GrowthState.lean", "Learning/TrainingTransition.lean"),
    ("System/GrowthStateRecompute.lean", "Learning/TrainingTransition.lean"),
    ("System/GrowthStateViews.lean", "Learning/TrainingTransition.lean"),
    
    
    
    
    
}

QUARANTINE = ("Benchmarks", "Research", "Legacy")

IMPORT_RE = re.compile(rf"^import\s+Hagi\.({MODULE_SUFFIX})\s*$", re.M)

def rel(p: Path) -> str:
    return p.relative_to(ROOT).as_posix()

def check_source(src: str, text: str) -> list:
    """Layer violations for one Hagi file (path relative to Hagi/)."""
    folder = src.split("/")[0]
    if "/" not in src and src[:-5] in QUARANTINE:
        return []  # umbrella file of a quarantine folder (Research.lean)
    if folder in QUARANTINE:
        # quarantine is not a layer: isolated by the quarantine-import rule below
        return []
    my = LAYERS.get(folder)
    if my is None:
        # unknown top-level folder: refuse to guess a layer (silent skip hid
        # Learning/StatMech/Causality for the whole project history)
        return [f"{src} (unknown top-level folder '{folder}': add it to LAYERS)"]
    violations = []
    for m in IMPORT_RE.finditer(text):
        segs = m.group(1).split(".")
        tgt = "/".join(segs) + ".lean"
        tfolder = segs[0]
        tl = LAYERS.get(tfolder)
        if tfolder in QUARANTINE and folder not in QUARANTINE:
            # quarantine isolation: a live module must never import a quarantined one
            # (real incident: Theory/Compression -> Benchmarks/TernaryWitness)
            violations.append(f"{src} -> {tgt} (quarantine import from live module)")
            continue
        if tl is None:
            continue
        # правило: импорт только из СТРОГО НИЖНИХ слоёв;
        # внутри своей папки (same folder) допустим DAG
        violates = tl > my or (tl == my and tfolder != folder)
        if violates and (src, tgt) not in LAYER_EXCEPTIONS:
            violations.append(f"{src} -> {tgt} (import layer {tl} >= own {my})")
    return violations

def main() -> int:
    bad = []
    for f in lean_files(ROOT):
        src = rel(f)
        bad += check_source(src, f.read_text(encoding="utf-8"))
    if bad:
        print("LAYERLINT: FAIL")
        for b in bad:
            print("  " + b)
        return 1
    print("LAYERLINT: PASS")
    return 0

if __name__ == "__main__":
    sys.exit(main())
