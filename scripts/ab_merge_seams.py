"""MERGE seams: unified.py:1202-1203, 1557 joins short domains with b"".join(...) and
_windows(source, pos) (unified.py:1024) slices windows by byte position with no seam mask
(rg seam/стык: none). Every window crossing a seam is trained on a transition (last bytes of
A -> first bytes of B) that does not exist in the data; the final window of each chunk gets a
label from B with a context entirely from A.

Exact combinatorics: windows crossing a seam = (c - 1) * min(k, s) out of c*s - k + 1.
share(k=64, 2 x 4096) = 0.008; (k=64, 8 x 8192) = 0.007; micro-domains (k=64, 64 x 1024)
= 0.062; (k=256, 64 x 1024) = 0.247. Fix at zero cost: do not slice windows across seams
(or insert a separator and mask).
"""
def share(k, s, c):
    L = c * s; total = max(0, L - k + 1); bad = (c - 1) * min(k, s)
    return bad / total
print("k  | 2 x 4096 | 8 x 8192 | 64 x 1024   (share of windows trained on a false transition)")
for k in (16, 32, 64, 128, 256):
    print("  %3d | %.3f    | %.3f    | %.3f" % (k, share(k, 4096, 2), share(k, 8192, 8), share(k, 1024, 64)))
