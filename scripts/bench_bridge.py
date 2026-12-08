#!/usr/bin/env python3
"""Bench bridge: exact-rational (Fraction) training benches; every step is a
CertStepData record for the Lean checker Hagi.Runtime.CertChecker.
Run `python scripts/bench_bridge.py --mode MODE` (`--help` lists modes and
options); each mode prints one JSON report with its PASS/FAIL verdict.
`--emit-lean PATH` writes a Lean witness (#eval checkTrajectory + norm_num
theorem) that must pass; `--corrupt PATH` a negative control that must fail.

The implementation lives in the package `scripts/bench/` (one module per
bench family, shared helpers in `bench/_common.py`, CLI in `bench/cli.py`).
This file is only the entry point; the package `bench` facade re-exports
every public helper, so `from bench import X` keeps working.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from bench import main  # noqa: E402

if __name__ == "__main__":
    main()
