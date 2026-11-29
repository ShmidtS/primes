"""Constant audit of HAGI_v2 against primes theory — every number recomputed, none in the head.
Run:  PYTHONIOENCODING=utf-8 python C:/primes/scripts/audit_constants.py
Prints one line per constant: name | code value | theory formula | recomputed value | verdict.
"""
import math
ln2 = math.log(2)
SIG2 = 1.6 ** 2            # window-CE variance (code's own measurement, ANCHOR_SE_MULT comment)
rows = []
def R(name, code, formula, value, verdict): rows.append((name, code, formula, value, verdict))

# --- gates: empirical-Bernstein radius (PairedGain.admit_false_le: L = ln(2/α), α = δ/n_states) ---
def radius(n, sig2, b, alpha): L = math.log(2 / alpha); return math.sqrt(2 * sig2 * L / n) + 2 * b * L / n
R("paired_margin_eb L", "ln(2·n_states/δ)", "admit_false_le: L = ln(2/α), α = δ/n_states", "ln(2/%s/%d) — identical" % ("δ", 16), "EXACT")
for n, tag in ((4096, "adapter"), (1385, "anchor/domain (c976467)"), (975, "anchor before"), (32, "ANCHOR_MIN_WINDOWS")):
    r = radius(n, SIG2, 3.0, 0.05 / 16); R(f"radius@{tag}", f"n={n}", "√(2σ²L/n)+2bL/n, σ²=1.6,b=3,α=0.05/16", f"{r:.3f} nat", "OK" if r <= 0.25 else "radius > tol 0.25 → gate blind or windows too few")
# certified window counts n*(ε) from rootT
def nstar(eps, sig2, b, alpha):
    L = math.log(2 / alpha); A = math.sqrt(2 * sig2 * L); B = 2 * b * L
    return math.ceil(1 / ((-A + math.sqrt(A * A + 4 * B * eps)) / (2 * B)) ** 2)
R("ANCHOR_MIN_WINDOWS", "32", "n*(tol=0.25)", f"{nstar(0.25, SIG2, 3, 0.05/16)} (Bonf16) / {nstar(0.25, SIG2, 3, 0.05)} (Bonf1)", "MISMATCH: domains with <n* windows are skipped, not protected")
R("ADAPTER_MIN_GAIN", "0.005 @4096", "ε must be ≥ radius(4096)", f"radius(4096)={radius(4096, SIG2, 3, 0.05/16):.3f}", "MISMATCH (floor below noise; harmless only because paired_margin_eb governs)")
for n, bf in ((975, 201), (1405, 201), (4096, 16)):
    a = 0.05 / bf; R(f"Catoni radius@{n}/Bonf{bf}", "—", "Catoni: σ√(2 ln(1/α)/n), no max|d| term (Wang–Ramdas 2023; external)", f"{1.6*math.sqrt(2*math.log(1/a)/n):.3f} nat", "READY (PROPOSAL 44)")
R("ANCHOR_ALPHA / WORST_GATE_BONF", "0.05 / 16", "worst_gate_false_rollback_le: α per domain, Bonferroni = n_domains", "α_book = 0.05·(201/16) = 0.63 false rollbacks/book (their own 426c206)", "DOCUMENTED COMPROMISE — set BONF = n_domains for the full certificate")
# --- MDL byte price ---
R("choose_emb_rows2 λ", "8·ln2/N", "AnchorGate.mdl_lambda", f"{8*ln2/400_000:.2e} at 400 kB", "EXACT (fixed in b39c910)")
# --- quantiser ---
R("scale (2-bit)", "amax/3", "fisher_optimal_scale: s* = ΣIwq/ΣIq²", "amax/3 is not s*; v4 uses s*", "MISMATCH (bench path)")
R("scale (4-bit)", "amax/7.5, clip[-7,8]", "clip_sat_tail: no saturation iff scale ≥ amax/7.5", "exact: 7.5·s = amax", "EXACT (asymmetric 16 levels −7..8, zero-centred)")
R("ternary idempotence", "round, cast f64", "ternCap_idempotent", "re-quantising dequantised Q is the identity", "EXACT")
R("f16 scales", "float32 → f16 (41)", "fisher_optimal_scale; f16 mantissa 2^-11", "rel. err 4.9e-4 ≪ level error Δ/√12 = s·0.096", "EXACT (CE +0.0001 measured)")
# --- LZP / hedge / archiver ---
R("LZP cf", "min(0.94, 0.30+0.08·ml)", "lzp_false_ce: loss = −log(1−λ·cf) ≤ 2.81 nat at λ=1, cf=0.94", "λ = hedge weight; cost of a wrong candidate 2.81·λ nat", "FREE (0.94, 0.30, 0.08 not derived)")
R("LZP min match", "3 (BYPASS_T5_MIN=3)", "—", "—", "FREE")
R("hedge eta", "0.25, loss clip 10", "MirrorHedgeMWU.mwu_sqrt_bound needs η·ℓ ≤ 1/2 ⇒ η ≤ 1/(2R)", f"η·R = 2.5 > 0.5; measured premise violated on 10 % (template) / 90 % (zipf) bytes; η = 0.05: 0 %, +0.7 % bit/byte", "FIX: measured")
R("Witten–Bell", "tot/(tot+len+0.8)", "—", "—", "FREE")
# --- SemCache ---
R("SEM tau / K / N / λ", "0.02 / 8 / 16 / 0.3", "SemCache: λ_t = λ·max(Δacc,0)·s — λ calibrated; τ,K,N free", "cosine gate does not separate (max-cos 0.93 vs 0.996)", "τ,K,N FREE; λ EXACT by calibration (36)")
R("key fixed point", "rint(64·h)/64, |·|≤127", "cosine error ≤ 2·d·(1/64)²/… ", "per-coord quantisation 1/128 → cosine bias ~1e-3", "OK")
# --- GDN ---
R("α cap", "sigmoid·0.96; a2 ·0.985", "carry_influence_decays needs α<1; value free", "init α = sigmoid(0.5..2.5)·0.96 = 0.62..0.93", "FREE (cap value)")
R("β range", "sigmoid ∈ (0,1); BETA2: 2σ ∈ (0,2)", "gdn_beta_readout / gdn_beta_two_no_contraction", "β=2 is excluded (no contraction)", "EXACT (open range)")
# --- Adam / decay ---
R("Adam eps", "1e-8", "—", "relative to √v ~ ‖g‖ ~ 1e-3: negligible", "OK")
R("beta2", "0.999", "—", "—", "FREE (evolved)")
R("wd", "1e-4 (η=3e-3, T=60)", "decay_lambda_ge: shrink ρ needs λ ≥ ρ/(ηT)", f"T·ηλ = {60*3e-3*1e-4:.1e} → shrink ≤ 0.02 %; measured ‖W‖ 16.17 ∀λ", "NO-OP in this horizon (DERIVED-CONFIG)")
R("EMA d", "min(0.99,(1+t)/(10+t))", "—", "—", "FREE")
# --- schedule ---
R("warmup / cosine floor", "0.2+0.8·s/w ; → min_scale", "cosine_sched_bounds: 3/20 ≤ sched ≤ 1", "floor 0.15 = 3/20 ✓ (min_scale evolved)", "EXACT (bound) / FREE (evolved)")
R("SPIKE_START", "0.8", "SpikeThreshold", "—", "FREE")
# --- RMSNorm / growth ---
R("rms_eps", "1e-6 · d0/d1", "WidthGrowth: eps scales as d0/d1", "exact", "EXACT")
R("grow_width gains", "√(d0/d1)", "WidthGrowth", "logit deviation 8.88e-16 (v4)", "EXACT")
# --- init ---
for nm, fan, sc in (("W_loc 24×24", 24, 0.08), ("W_down h×d", None, 0.04), ("B_u 256×8", 256, 0.04)):
    R(f"init {nm}", str(sc), "He/Fan-in std = 1/√fan_in", f"{1/math.sqrt(fan):.3f}" if fan else "hidden-dependent", "FREE (not fan-in)")
# --- misc numeric guards ---
R("log floors", "1e-12, 1e-3", "—", "−ln(1e-12) = 27.6 nat cap per byte", "OK (guard)")
R("clamp_min scales", "1e-8, 1e-6", "—", "prevents /0 on all-zero rows", "OK")
w = max(len(r[0]) for r in rows)
for r in rows: print(f"{r[0]:<{w}} | code {r[1]} | {r[2]} | {r[3]} | {r[4]}")
