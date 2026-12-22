#!/usr/bin/env bash
# CI battery: build + full lint suite.
# Rules: build green; triviality 0; axioms clean; docstring names/numbers pass.
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
# Lake 5.0 has no -j flag; unbounded Lean threads per worker exhaust
# memory / stack on Windows ("Stack overflow detected. Aborting", rc=127).
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"

fail=0
step() { echo; echo "=== $1 ==="; }
# gate <NAME> <cmd> <glob on the last output line>: one checker = one line.
# FAIL sets the global flag; the pattern must match the checker's OWN last line.
gate() {
  local out
  out=$(eval "$2" 2>&1 | tail -1)
  echo "$out"
  case "$out" in $3) ;; *) echo "$1: FAIL"; fail=1;; esac
}

step "lake build (default targets: Hagi, Hagi.Benchmarks)"
LAKE_JOBS=32 lake build > .tmp/ci_build.txt 2>&1 && grep -q "Build completed successfully" .tmp/ci_build.txt \
  || { echo "BUILD: FAIL"; tail -5 .tmp/ci_build.txt; fail=1; }

step "lake build Hagi.Research (quarantine: outside default targets, inventory imports it)"
LAKE_JOBS=32 lake build Hagi.Research > .tmp/ci_build_research.txt 2>&1 && grep -q "Build completed successfully" .tmp/ci_build_research.txt \
  || { echo "BUILD RESEARCH: FAIL"; tail -5 .tmp/ci_build_research.txt; fail=1; }

step "AxiomPrintLint (no #print axioms in library code; use scripts/AllAxiomCheck)"
gate AXIOMPRINTLINT "if rg -n '^#print axioms' Hagi; then echo AXIOMPRINTLINT: FAIL; else echo AXIOMPRINTLINT: PASS; fi" "AXIOMPRINTLINT: PASS"

step "WarnLint (compiler-warning budget over the build log: docstring 0, shrinking unused/linewidth)"
gate WARNLINT "python scripts/WarnLint.py" "WARNLINT: PASS*"

step "ReachLint (every module reachable from Hagi.lean root)"
gate REACHLINT "python scripts/ReachLint.py" "REACHLINT: PASS*"

step "TrivialLint (kernel-level: rfl/A=A/premise=conclusion/axioms)"
out=$(lake env lean --run scripts/TrivialLint.lean 2>&1 | tail -1)
echo "$out"; [ "$out" = "LINT: PASS" ] || { echo "TRIVIALLINT: FAIL"; fail=1; }

step "triviality_lint (regex-level)"
python scripts/triviality_lint.py | tail -2 | grep -q "flags: 0" \
  || { echo "TRIVIALITY: FAIL"; fail=1; }

step "Mathlib rev pin (reproducibility gate)"
pinned=$(head -1 scripts/mathlib-rev.txt 2>/dev/null)
tc_pinned=$(sed -n 's/^toolchain //p' scripts/mathlib-rev.txt 2>/dev/null)
tc_actual=$(lean --version 2>/dev/null | sed -n 's/.*commit \([0-9a-f]*\).*/\1/p')
if [ -n "$tc_pinned" ] && [ -n "$tc_actual" ] && [ "$tc_pinned" != "$tc_actual" ]; then
  echo "MATHLIBPIN: FAIL (toolchain pinned=$tc_pinned, actual=$tc_actual)"
  fail=1
elif [ -z "$tc_pinned" ] || [ -z "$tc_actual" ]; then
  echo "MATHLIBPIN: FAIL (toolchain pin unreadable)"
  fail=1
fi
# Mathlib location: `.lake/packages/<name>` (git dependency) or the `dir`/
# `path` entry of lake-manifest.json (path dependency), overridable via
# MATHLIB_DIR — no personal paths in this script. The checked-out HEAD must
# equal the pin; the manifest `rev` is the fallback when no clone exists.
ml_dir=$(python -c "import json;p=[p for p in json.load(open('lake-manifest.json',encoding='utf-8'))['packages'] if p.get('name')=='mathlib'][0];print(p.get('path') or p.get('dir') or '.lake/packages/mathlib')" 2>/dev/null)
ml_dir="${MATHLIB_DIR:-$ml_dir}"
actual=$(git -C "$ml_dir" rev-parse HEAD 2>/dev/null)
if [ -z "$actual" ] || [ "$actual" = "$(git rev-parse HEAD 2>/dev/null)" ]; then
  actual=$(python -c "import json;print([p.get('rev','') for p in json.load(open('lake-manifest.json',encoding='utf-8'))['packages'] if p.get('name')=='mathlib'][0])" 2>/dev/null)
fi
if [ "$pinned" = "$actual" ] && [ -n "$pinned" ]; then
  echo "MATHLIBPIN: PASS ($pinned)"
else
  echo "MATHLIBPIN: FAIL (pinned=${pinned:-unset}, actual=${actual:-unset})"
  fail=1
fi

step "Inventory (regenerate declarations.lock data; never blocks)"
out=$(python scripts/Inventory.py 2>&1 | tail -1)
echo "$out"; case "$out" in INVENTORY:\ wrote*) ;; *) echo "INVENTORY: FAIL"; fail=1;; esac

step "DupLint (exact-duplicate statements, shrinking delta-gate)"
gate DUPLINT "python scripts/DupLint.py" "DUPLINT: PASS*"

step "NsLint (namespace matches folder, shrinking baseline)"
gate NSLINT "python scripts/NsLint.py" "NSLINT: PASS*"

step "namepool (env names for DocLint)"
[ -f scripts/namepool.txt ] || lake env lean --run scripts/NamePool.lean

step "DocLint (docstring names + numbers)"
gate DOCLINT "python scripts/DocLint.py" "DOCLINT: PASS"

step "RootNamespaceLint (no declarations outside Hagi.*, shrinking baseline)"
gate ROOTNSLINT "python scripts/RootNamespaceLint.py" "ROOTNSLINT: PASS*"

step "LayerLint (imports only from lower layers)"
gate LAYERLINT "python scripts/LayerLint.py" "LAYERLINT: PASS"

step "SyntaxGuard (unclosed /-, nested namespace, sorry in live modules)"
gate SYNTAXGUARD "python scripts/SyntaxGuard.py" "SYNTAXGUARD: PASS"
out=$(python scripts/TestSyntaxGuard.py 2>&1 | tail -1); echo "$out"
case "$out" in *"SYNTAXGUARD-TESTS: PASS"*) ;; *) echo "SYNTAXGUARD-TESTS: FAIL"; fail=1;; esac
out=$(python scripts/TestImportLints.py 2>&1 | tail -1); echo "$out"
case "$out" in *"IMPORTLINT-TESTS: PASS"*) ;; *) echo "IMPORTLINT-TESTS: FAIL"; fail=1;; esac

step "AssumptionScan (h_emp premise + primitive registry, lock-gated)"
python scripts/TestAssumptionScan.py || { echo "ASSUMPTIONSCAN: regression FAIL"; fail=1; }

step "MergeModule (source merge tests + Lean fixtures)"
out=$(lake env python scripts/TestMergeModule.py 2>&1)
rc=$?
printf '%s\n' "$out" | tail -20
if [ "$rc" -ne 0 ]; then
  echo "MERGEMODULE: FAIL (exit $rc)"
  fail=1
elif ! printf '%s\n' "$out" | grep -Eq 'MERGEMODULE: PASS \([1-9][0-9]* tests; Lean modes=2\)'; then
  echo "MERGEMODULE: FAIL (missing positive-count Lean modes=2 PASS marker)"
  fail=1
fi

gate ASSUMPTIONSCAN "python scripts/AssumptionScan.py" "ASSUMPTIONSCAN: PASS*"
gate DOCSSTATS "python scripts/DocStatsSync.py" "DOCSSTATS: PASS*"

step "StatusLint (doc identifiers exist in code, baseline-gated)"
gate STATUSLINT "python scripts/StatusLint.py" "STATUSLINT: PASS"

step "DocAnchorCheck (docs' File.lean:N anchors still point at the locked declaration)"
gate DOCANCHORS "python scripts/DocAnchorCheck.py" "DOCANCHORS: PASS*"
python scripts/TestDocAnchorCheck.py -q 2>&1 | tail -1 | grep -q "OK" \
  || { echo "DOCANCHORS: regression FAIL"; fail=1; }

echo
if [ "$fail" -ne 0 ]; then echo "CI: FAIL (early)"; exit 1; fi

step "ChallengeCheck (Comparator-challenges: pinned honest statements)"
out=$(python scripts/ChallengeCheck.py 2>&1 | tail -1)
echo "$out"; case "$out" in CHALLENGE:\ PASS*) ;; *) echo "CHALLENGECHECK: FAIL"; fail=1;; esac

step "StatementDupCheck (no two decls share statement hash)"
out=$(python scripts/StatementDupCheck.py 2>&1 | tail -1)
echo "$out"; case "$out" in STMDUP:\ PASS*) ;; *) fail=1;; esac

step "MachineDiffTest (reference machine differential tests)"
out=$(python scripts/MachineDiffTest.py 2>&1 | tail -1)
echo "$out"; case "$out" in MACHINEDIFF:\ PASS*) ;; *) fail=1;; esac


step "AllAxiomCheck (axioms of ALL Hagi.* theorems)"
out=$(lake env lean --run scripts/AllAxiomCheck.lean 2>/dev/null | tail -1)
echo "$out"; case "$out" in ALLAXIOMS:\ PASS*) ;; *) echo "ALLAXIOMCHECK: FAIL"; fail=1;; esac
python scripts/TestAllAxiomCheck.py | tail -1 | grep -q "ALLAXIOMS: REGRESSION PASS" \
  || { echo "ALLAXIOMS: regression FAIL"; fail=1; }
# Final gate: late-stage failures must affect exit code
if [ "$fail" -eq 0 ]; then echo "CI: PASS"; else echo "CI: FAIL"; exit 1; fi
