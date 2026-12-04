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
    # HagiCert/HagiModel/HagiLoop/HagiRecipes have no directory in the
    # tree; their entries are inert until one is created.
    # Math is the canonical math carrier at layer 0 (Hagi/Math dir;
    # namespaces stay file-declared).
    "Math": 0,
    "HagiCert": 1,
    "HagiModel": 2,
    "HagiLoop": 3,
    "HagiRecipes": 4,
    "Prelude": -1,
    "Cert": 2,        # canonical certification kernel
    "Information": 1,   # information-theoretic capacity layer
    "Foundations": 0,
    "Audit": 0,          # de-facto foundations (to be split)
    "Core": 1,           # component algebra (Spec-to-be)
    "Spectral": 1,
    "Sparsity": 1,
    "Depth": 1,
    "Geometry": 1,
    "Planning": 1,
    "Percolation": 1,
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
    "Numerics": 4,
    "Growth": 4,
    "Generalization": 4,
    "Budget": 4,
    "Dynamics": 5,
    "Deployment": 5,
    "Pretraining": 5,
    "Discovery": 5,
    "Autonomy": 5,
    "Omni": 5,
    "Unified": 6,
    "Examples": 7,
    # training layer — macro-loop certificates above
    # Contracts (7: EProcMonitor reuse) and Unified (6: Ville engine).
    "Training": 8,
    # semantics layer — independent ModelSpec/ObjectiveSpec
    # records and their combinations; above Model (4), below Unified (6).
    "Semantics": 5,
    # theory-chain facade layer — the unified CE
    # chain reusing pieces from Model(4)/Unified(6); nothing imports it
    # from below, so it caps the import DAG like Contracts/Challenge.
    "Theory": 7,
}

# known violations, to be removed one by one:
LAYER_EXCEPTIONS = {
    # сокращающийся baseline межпапочных рёбер
    # External/MemT/GDN2 -> Optimization.InexactContraction
    # (внешний остров MemT; кандидат на вынос из дерева после миграции)
    ("External/MemT/GDN2.lean", "Optimization/InexactContraction.lean"),
    
    
    
    
    
}

IMPORT_RE = re.compile(rf"^import\s+Hagi\.({MODULE_SUFFIX})\s*$", re.M)

def rel(p: Path) -> str:
    return p.relative_to(ROOT).as_posix()

def check_source(src: str, text: str) -> list:
    """Layer violations for one Hagi file (path relative to Hagi/)."""
    folder = src.split("/")[0]
    my = LAYERS.get(folder)
    if my is None:
        return []
    violations = []
    for m in IMPORT_RE.finditer(text):
        segs = m.group(1).split(".")
        tgt = "/".join(segs) + ".lean"
        tfolder = segs[0]
        tl = LAYERS.get(tfolder)
        if tfolder in ("Benchmarks", "Research", "Legacy") and folder not in ("Benchmarks", "Research", "Legacy"):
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
