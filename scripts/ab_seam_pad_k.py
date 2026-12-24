"""Verify the applied seam fixes (HAGI_v2 84e453a) on real domain bytes, read-only.

Counts, per seam, windows of length k that mix bytes of two domains (false transitions)
and windows touching artificial (separator) bytes. Three separators:
  old        : the 7-byte tag b"\\n\\x00FILE\\x00\\n" (before the fix)
  unified_k  : b"\\n" * k            (unified.py after the fix)
  cycle_pad  : b"\\n"*64 + tag + b"\\n"*64   (neuro_symbolic_cycle.py after the fix; fixed 64, not k)
Usage: python scripts/ab_seam_pad_k.py [dir-with-ns_*.bin]
"""
import sys, os
d = sys.argv[1] if len(sys.argv) > 1 else "C:/HAGI_v2/checkpoints/domains"
ids = sorted(f for f in os.listdir(d) if f.startswith("ns_") and f.endswith(".bin"))
D = [open(os.path.join(d, ids[i]), "rb").read() for i in (0, 1, 2)]
TAG = b"\n\x00FILE\x00\n"
for k in (16, 64, 128, 256):
    for name, sep in (("old 7-byte tag", TAG), ("unified.py: k newlines", b"\n" * k), ("cycle.py: pad64+tag+pad64", b"\n" * 64 + TAG + b"\n" * 64)):
        mixed = art = 0
        for a, b in ((D[0], D[1]), (D[1], D[2])):
            A, S = len(a), len(sep)
            for t in range(len(a) + S + len(b) - k + 1):
                w = range(t, t + k)
                mixed += any(i < A for i in w) and any(i >= A + S for i in w)
                art += any(A <= i < A + S for i in w)
        print("k=%3d | %-24s windows mixing 2 domains per seam: %3d | touching artificial bytes: %4d" % (k, name, mixed, art))
