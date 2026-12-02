#!/usr/bin/env python3
"""CompressionMetrics: wrapped/depth/unwrapped and PageRank-style I1 for the
Hagi corpus (informational, exit 0). Text-level approximation of §3 of
arXiv:2603.20396 "Compression is all you need" (§3.2 recommends parser-level
tokens for wrapped length; here declarations and references are scanned with
regexes, no .olean dump — documented limitation).

Per declaration (theorem/lemma/def/structure/abbrev/instance/inductive):
  wrapped    = tokens (identifiers) in the declaration body up to the next
               top-level declaration (docstring included, comments stripped).
  refs       = set of *short* Hagi identifiers (len >= 3, to drop local
               binder names like `V`, `s`, `L`) mentioned in the body that are
               declared somewhere in the corpus (same short name).
  depth      = 1 + max(depth of refs), cycles cut at the first revisit.
  unwrapped  = wrapped + sum(unwrapped of refs), memoised, cycles cut.
  I1         = PageRank stationary mass on the mention graph (edges decl ->
               ref; alpha = 0.85; dangling nodes teleport uniformly — the sink
               fix formalised in Hagi.Information.DAGCompression).

Outputs: aggregate table (depth buckets: count, median wrapped, median
log2(unwrapped+1)), top-15 by I1 ("load-bearing"), count of I1 == 0 islands.
Run `python scripts/CompressionMetrics.py` (also scripts/report.sh).
"""
import math
import os
import re
import sys
from collections import defaultdict

from _shared import HAGI_MODULE

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
HAGI = os.path.join(ROOT, 'Hagi')
ALPHA = 0.85
ITER = 200

COMMENT_RE = re.compile(r'/-.*?-/|--[^\n]*', re.S)
STRING_RE = re.compile(r'"(?:[^"\\]|\\.)*"')
TOKEN_RE = re.compile(r'[A-Za-z_][A-Za-z0-9_\'!?]*')
DECL_NAME_RE = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|@\[[^\]]*\]\s*)*(?:theorem|lemma|def|structure|abbrev|instance|inductive)\s+([A-Za-z_][A-Za-z0-9_\'!?]*)', re.M)


def short(full):
    return full.rsplit('.', 1)[-1]


def main():
    # Simpler, robust approach: block = text from one declaration header to the next.
    names = {}  # short -> full (first wins; duplicates reported elsewhere)
    short_count = defaultdict(int)
    blocks = []  # (full, tokens)
    for dirpath, _, fs in os.walk(HAGI):
        for f in sorted(fs):
            if not f.endswith('.lean'):
                continue
            path = os.path.join(dirpath, f)
            raw = open(path, encoding='utf-8').read()
            text = STRING_RE.sub(' ', COMMENT_RE.sub(' ', raw))
            ns = []
            # locate headers with namespace state
            heads = []
            pos = 0
            for m in re.finditer(r'^(namespace\s+([\w.]+)|end\s+([\w.]+)|(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)?(theorem|lemma|def|structure|abbrev|instance|inductive)\s+([A-Za-z_][\w\'!?]*))', text, re.M):
                if m.group(2):
                    # a namespace line is absolute: it may or may not extend the
                    # current one; keep a single accumulated full name
                    ns.append(m.group(2))
                elif m.group(3):
                    # `end Foo` may name only the last component of the namespace
                    if ns and (ns[-1] == m.group(3) or ns[-1].endswith('.' + m.group(3))):
                        ns.pop()
                elif m.group(5):
                    heads.append((m.start(), m.group(5), '.'.join(ns)))
            for i, (st, nm, nsp) in enumerate(heads):
                en = heads[i + 1][0] if i + 1 < len(heads) else len(text)
                full = (nsp + '.' + nm) if nsp else nm
                toks = TOKEN_RE.findall(text[st:en])
                blocks.append((full, toks))
                short_count[nm] += 1
                if len(nm) >= 3:
                    names.setdefault(nm, full)
    wrapped = {}
    refs = {}
    for full, toks in blocks:
        if full in wrapped:
            continue  # first declaration wins (duplicates are a Metrics M2 concern)
        wrapped[full] = len(toks)
        # ambiguous short names (declared more than once) are dropped: we cannot
        # tell which declaration a bare mention refers to (also drops tactic /
        # Mathlib collisions like `omega`, `Finset`, `Matrix` that are redeclared).
        refs[full] = {names[t] for t in toks if t in names and short_count[t] == 1 and names[t] != full}
    # depth / unwrapped with cycle cut
    depth = {}
    un_wrapped = {}

    def visit(n, stack):
        if n in depth and n not in stack:
            return depth[n], un_wrapped[n]
        if n in stack:
            return 0, 0
        stack.add(n)
        d = 0
        u = 0
        for r in refs[n]:
            dr, ur = visit(r, stack)
            d = max(d, dr)
            u += ur
        stack.discard(n)
        depth[n] = d + 1
        un_wrapped[n] = wrapped[n] + u
        return depth[n], un_wrapped[n]

    for n in wrapped:
        visit(n, set())
    # PageRank I1 on mention graph (edges n -> r), sink fix: dangling -> uniform
    nodes = list(wrapped)
    idx = {n: i for i, n in enumerate(nodes)}
    N = len(nodes)
    if N == 0:
        print('COMPRESSION: no declarations')
        return
    edges = defaultdict(list)
    for n in nodes:
        for r in refs[n]:
            edges[idx[r]].append(idx[n])  # incoming to r from n
    pi = [1.0 / N] * N
    dangling = [i for i, n in enumerate(nodes) if not refs[n]]
    for _ in range(ITER):
        new = [0.0] * N
        dmass = sum(pi[i] for i in dangling) / N
        for j in range(N):
            s = sum(pi[i] / len(refs[nodes[i]]) for i in edges[j])
            new[j] = ALPHA * s + (1 - ALPHA) / N + ALPHA * dmass
        s = sum(new)
        pi = [x / s for x in new]
    # aggregates
    buckets = defaultdict(list)
    for n in nodes:
        buckets[min(depth[n], 30) // 5 * 5].append(n)
    print('COMPRESSION METRICS (informational, arXiv:2603.20396 §3 proxy)')
    print(f'  declarations: {N}; depth range: {min(depth.values())}..{max(depth.values())}')
    print('  depth-bucket  count  med-wrapped  med-log2(unwrapped+1)')
    for b in sorted(buckets):
        xs = buckets[b]
        mw = sorted(wrapped[n] for n in xs)[len(xs) // 2]
        mu = sorted(math.log2(un_wrapped[n] + 1) for n in xs)[len(xs) // 2]
        print(f'  {b:>3}-{b+4:<3}      {len(xs):>5}  {mw:>10}  {mu:>10.2f}')
    islands = sum(1 for n in nodes if pi[idx[n]] < 1e-12)
    print(f'  I1 == 0 (no incoming mentions): {islands} ({100*islands/N:.1f}%)')
    top = sorted(nodes, key=lambda n: -pi[idx[n]])[:15]
    print('  top-15 load-bearing by I1:')
    for n in top:
        print(f'    {pi[idx[n]]:.4f}  depth={depth[n]:<3} wrapped={wrapped[n]:<5} log2(unwrapped+1)={math.log2(un_wrapped[n]+1):.2f}  {n}')
    # A_n vs F_n proxy: slope of log2(unwrapped+1) vs depth (median per depth)
    med = {}
    for n in nodes:
        med.setdefault(depth[n], []).append(math.log2(un_wrapped[n] + 1))
    xs = sorted(med)
    ys = [sorted(med[x])[len(med[x]) // 2] for x in xs]
    if len(xs) >= 2:
        mx = sum(xs) / len(xs)
        my = sum(ys) / len(ys)
        num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
        den = sum((x - mx) ** 2 for x in xs)
        slope = num / den if den else float('nan')
        print(f'  slope of median log2(unwrapped+1) vs depth: {slope:.3f} bits/level (paper: ~1 for MathLib)')
    print('  wrapped median by depth (A_n expectation: ~constant):')
    for x in xs[:12]:
        ws = sorted(wrapped[n] for n in nodes if depth[n] == x)
        print(f'    depth {x:<2}: {ws[len(ws)//2]}')


if __name__ == '__main__':
    main()
