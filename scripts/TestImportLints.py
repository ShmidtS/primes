#!/usr/bin/env python3
"""Negative fixtures for the import-graph linters.
Run `python scripts/TestImportLints.py`: IMPORTLINT-TESTS: PASS / FAIL."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import LayerLint as L  # noqa: E402


def main() -> int:
    if not any("unknown top-level folder" in v for v in
                   L.check_source("Nope/A.lean", "import Hagi.Core.Y")):
        bad.append("LayerLint silently skips an unknown top-level folder")
    bad = []
    # quarantine isolation: a live module importing a quarantined one must fail
    for tgt in ("Hagi.Benchmarks.X", "Hagi.Research.X", "Hagi.Research.Legacy.X"):
        v = L.check_source("Theory/Compression.lean", f"import {tgt}\n")
        if not any("quarantine import" in x for x in v):
            bad.append(f"LayerLint missed quarantine import {tgt} -> {v}")
    # layer inversion still caught
    v = L.check_source("Model/X.lean", "import Hagi.Unified.Y\n")
    if not v:
        bad.append("LayerLint missed layer inversion Model -> Unified")
    # clean live import passes
    v = L.check_source("Theory/X.lean", "import Hagi.Unified.Y\nimport Hagi.Model.Z\n")
    if v:
        bad.append(f"LayerLint false positive on Theory -> Unified/Model: {v}")
    # quarantined module importing its own quarantine is allowed
    v = L.check_source("Benchmarks/X.lean", "import Hagi.Benchmarks.Y\n")
    if v:
        bad.append(f"LayerLint false positive inside quarantine: {v}")
    if bad:
        print("IMPORTLINT-TESTS: FAIL")
        for b in bad:
            print("  " + b)
        return 1
    print("IMPORTLINT-TESTS: PASS (4 hazards caught, 2 clean)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
