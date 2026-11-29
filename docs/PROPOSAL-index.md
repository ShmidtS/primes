# PROPOSAL index

Single source of truth for status. LIVE = wired in HAGI_v2 · READY = theory + test + measurement, waiting for code · PENDING = theory only · UNWIRED = accepted, never called · REVERTED = by the code agent · UNVERIFIED = key not found in the current code, status to be re-established. Numbers and re-approval conditions live in the files; items without a file are one-line notes.

| # | Document | Module | Status | What it changes |
|---|---|---|---|---|
| 2 | [PROPOSAL-tight-kappa.md](PROPOSAL-tight-kappa.md) |  | LIVE (kappa in code) | Tight Bennett κ(R)=(e^R−1−R)/R² curvature for the CE adaptive step: 2.8–6.7× larger certified drops |
| 3 | [PROPOSAL-fisher-quant.md](PROPOSAL-fisher-quant.md) |  | PENDING | Fisher-weighted quantisation: rows by Fisher contribution |
| 4 | [PROPOSAL-joint-step.md](PROPOSAL-joint-step.md) |  | PENDING | Simultaneous trunk+head certified step CE ≤ −2A²/R² + 2·HL·dd with measured trunk displacement |
| 5 | [PROPOSAL-merge-meas.md](PROPOSAL-merge-meas.md) |  | UNVERIFIED (merge keys not found in code) | Measured (δ-gated) expert merge on a rational t-grid for MDL-prune |
| 6 | [PROPOSAL-external-plan.md](PROPOSAL-external-plan.md) |  | LIVE | External plan top-4: projected weight decay, EB gates, water-filling, window step |
| 7 | [PROPOSAL-certified-warmup.md](PROPOSAL-certified-warmup.md) |  | LIVE | Warm-up of a grown block via the certified finite step (COMMIT iff drop > 1e-12) |
| 8 | [PROPOSAL-holdout-size.md](PROPOSAL-holdout-size.md) |  | PENDING | Holdout slice k ≥ ln(2N/δ)/(2(ε/B)²) for a non-trivial growth-gate certificate |
| 9 | [PROPOSAL-muon-guards.md](PROPOSAL-muon-guards.md) |  | UNVERIFIED | Muon guards/telemetry on the growth block: skip if ‖G‖_F ≤ eps, warn on σ_max |
| 10 | [DERIVED-CONFIG.md](DERIVED-CONFIG.md) |  | PENDING | Every training parameter is DERIVED (formula + number) or an HONEST GAP |
| 11 | [PROPOSAL-smoothness-logging.md](PROPOSAL-smoothness-logging.md) |  | UNVERIFIED | Telemetry only: ‖w_o‖_F² per block, max/Σ‖x_t‖² per batch |
| 12 | [PROPOSAL-ef21-adaptive-scale.md](PROPOSAL-ef21-adaptive-scale.md) | EF21Scale | PENDING | Ternary EF21 scale s = ‖m‖_∞/2 per step instead of frozen 0.2·max |
| 13 | [PROPOSAL-paired-gain-eb.md](PROPOSAL-paired-gain-eb.md) | PairedGain | LIVE | Paired-gain lower bound mean − r_EB instead of mean − 2.4·SE at both call sites ; `worst_gate_certified_false_rollback_shifted` (μ_r ≤ tol per domain, false rollback ≤ m·α — matches `WORST_GATE_MARGIN` hypothesis) ; 42b8998 HAGI_PAIRED_ANCH (default off) = the shifted worst-domain gate — the point anchor was measured blind (0.25 on all 397 domains) |
| 14 | [PROPOSAL-lazy-second-moment.md](PROPOSAL-lazy-second-moment.md) | LazyAdam | LIVE (lazy Adam) | Lazy second moment for 2-D tables: dense decay drives rare byte rows to zero |
| 15 | [PROPOSAL-snr-table-lr.md](PROPOSAL-snr-table-lr.md) | AdamSNR | UNVERIFIED | Table-optimizer stationary Adam factor (μ/σ)/√(1+(μ/σ)²) |
| 16 | [PROPOSAL-adam-rel-reset.md](PROPOSAL-adam-rel-reset.md) | AdamRel | UNWIRED | Reset step_count and Adam moments at the start of each new domain |
| 17 | [PROPOSAL-val-windows-step.md](PROPOSAL-val-windows-step.md) | ValWindows | UNWIRED | Window step max(k, n//256) so adjacent windows never share bytes |
| 18 | [PROPOSAL-repair-share-minimax.md](PROPOSAL-repair-share-minimax.md) |  | READY (re-approve on HAGI-Prime v4: −45 % worst residual forgetting) | Repair byte share ∝ √Δ is not minimax; water-filling is; independently confirmed by the hagi_opt report: x_i ∝ (1 − r*/Δ_i)₊² lowers worst residual forgetting 0.2517 → 0.1900 (−24.5 %) |
| 18a | — |  | NOTE | Replay selection by interference (MIR 2019 / GCR 2022) reusing the existing row_score |
| 19 | [PROPOSAL-adaptive-ingest-epochs.md](PROPOSAL-adaptive-ingest-epochs.md) |  | PENDING | Per-ingest stop at lam·R₀·ρ·(1−ρ)^E ≤ c₁ instead of fixed epochs |
| 20 | [PROPOSAL-gate-precheck-windows.md](PROPOSAL-gate-precheck-windows.md) |  | PENDING | Skip building the EB gate when n_windows < N(ε) |
| 21 | [PROPOSAL-delta-budget.md](PROPOSAL-delta-budget.md) |  | PENDING | delta = δ₀/M per check on the current holdout |
| 22 | [PROPOSAL-residual-masking.md](PROPOSAL-residual-masking.md) |  | PENDING | Residual masking of protected rows |
| 23 | [PROPOSAL-archiver-mixture.md](PROPOSAL-archiver-mixture.md) |  | PENDING | Arithmetic coder on a Hedge mixture (model + PPM-3 + zlib) |
| 24 | [PROPOSAL-state-carry.md](PROPOSAL-state-carry.md) |  | LIVE (state carry) | Exact forward across chunk boundaries via carried state |
| 25 | [PROPOSAL-gauge-balance.md](PROPOSAL-gauge-balance.md) |  | UNWIRED | Exact gauge balance of every rank-1 factor and SwiGLU neuron before quantisation |
| 26 | [PROPOSAL-worst-domain-gate.md](PROPOSAL-worst-domain-gate.md) |  | LIVE | Worst-domain rollback gate on by default |
| 27 | [PROPOSAL-asymmetric-grow-init.md](PROPOSAL-asymmetric-grow-init.md) |  | UNVERIFIED | W_down = ε·sign-noise, W_up = zeros: identity kept at step 0 |
| 28 | [PROPOSAL-importance-token-loss.md](PROPOSAL-importance-token-loss.md) |  | PENDING | Token loss with q ∝ importance |
| 29 | [PROPOSAL-mixed-precision-rows.md](PROPOSAL-mixed-precision-rows.md) |  | LIVE (ef61bbb) | Per-row bits by 4× water-filling on Fisher contributions |
| 29c | [PROPOSAL-emb-rows2-fisher.md](PROPOSAL-emb-rows2-fisher.md) |  | LIVE (a1a3c53, 1985f43) | Emb stage-two rows ranked by p_i·‖res_i‖² (Fisher) |
| 29d | [PROPOSAL-fisher-rows-all.md](PROPOSAL-fisher-rows-all.md) |  | LIVE (f97971d, HAGI_STAGE2_ROWS) | Stage-two rows of every matrix ranked by empirical Fisher score |
| 30 | [PROPOSAL-lazy-table-step.md](PROPOSAL-lazy-table-step.md) |  | REVERTED | Moments and step gated by `act` for 2-D tables |
| 31 | — |  | PENDING | Replace fixed margin 2.0 by 2·L_h·b_res₂ with logged per-block bound |
| 33 | [PROPOSAL-hnet2-sparse-train.md](PROPOSAL-hnet2-sparse-train.md) |  | PENDING | Gather W_l2 rows only on boundary positions during training |
| 34 | [PROPOSAL-gate-domain-rotation.md](PROPOSAL-gate-domain-rotation.md) |  | LIVE | Rotate the capped measured set so every old domain is measured |
| 35 | [PROPOSAL-worst-gate-margin.md](PROPOSAL-worst-gate-margin.md) |  | LIVE | Certified growth grow − radius(α/n) > tol |
| 36 | [PROPOSAL-semcache-calibrated.md](PROPOSAL-semcache-calibrated.md) |  | LIVE (f97971d; v4 λ=0.35 → −0.163 nat) | Decoder-side kNN memory over hidden states with self-calibrated weight |
| 37 | [PROPOSAL-qat-coded-size.md](PROPOSAL-qat-coded-size.md) |  | REVERTED (+0.32 nat, bytes unchanged; re-approve only with an entropy coder) | QAT coded-size term on the cool-down |
| 38 | [PROPOSAL-thresholds-as-formulas.md](PROPOSAL-thresholds-as-formulas.md) |  | LIVE (b39c910, 49f0136) | Three constants → formulas: anchor windows = n*(0.25), Bernstein radius, λ = 8ln2/N |
| 39 | — | GDNBridge | LIVE opt-in (d6db7e0, HAGI_GDN_BETA2=1) | GDN write with β = 2σ ∈ (0,2): no contraction at β = 2 |
| 41 | [PROPOSAL-f16-scales.md](PROPOSAL-f16-scales.md) |  | LIVE bench-only (19ce2fe, HAGI_F16_SCALES=1: −24 %) | Scales are 47 % of the export; float16 scales |
| 42 | [PROPOSAL-quantised-save.md](PROPOSAL-quantised-save.md) |  | READY | Quantised save as the working path (MDL pays only below an explicit volume budget) |
| 43 | [PROPOSAL-clipped-eb-radius.md](PROPOSAL-clipped-eb-radius.md) |  | READY | Clip paired differences at c = 3 nat: full Bonferroni 0.67 → 0.39 nat |
| 44 | [PROPOSAL-catoni-radius.md](PROPOSAL-catoni-radius.md) | Catoni | READY (bound external, not formalised) | Catoni radius σ√(2ln(1/α)/n) with no max|d| term: 0.174 nat at 1405 windows, Bonf 201 |
| 45 | — | SpikeQuant | LIVE (spike_k = 3, ad8b41a) | SwiGLU input spiking: ‖q−h‖₂ ≤ ‖h‖₁/(2k√d); spike_k stays BOUNDED |
| 46 | — | SemCache | NOTE (surrogate only; needs their A/B) | Log-space vs linear SemCache interpolation; pointwise claim refuted |
| 47 | — |  | EXT (reference only) | Palomar SGD last-iterate bound (convex β-smooth); not applicable to a non-convex net |
| 48 | — | Net2Widen | LIVE (grow_width) | Net2Net core: zero padding keeps energy, RMSNorm invariant under g·√(d0/d1), eps·d0/d1 |
| 49 | — | Net2Widen | BUG (READY, 1-line fix) | optimal_lm grow_width: rms_norm calls ignore the scaled rms_eps (Δlogit 8.4e-4; 9.5e-7 fixed) |
| 50 | — | SoftmaxTemp | LIVE (T = 0.02) | Neighbour weight 1/(1+e^{−g/T}) ∈ (1−e^{−g/T}, 1): T is FREE |
| 51 | — | Optimizer | REJECTED (measured) | AdamMAD second moment: CE 2.470 vs 2.249 AdamW on the toy |
| 52 | — | Optimizer | WITHDRAWN | Optimizer EMA is read in train_optimal (snapshot|ema selection) |
| 53 | — | DecisionRule | READY (small patch) | snapshot-vs-ema selection without radius: use paired_margin_eb on per-window CE |
| 54 | [Hagi/Information/MixWeights.lean](../Hagi/Information/MixWeights.lean) | MixWeights | LIVE (HAGI_MIX_W b0730e8 off; HAGI_MIX_VAL 91c2eff on) | Weight of the neuron in the mixture with the symbolic part: a training position weighs W·p/m ≤ 1 (→ 0 where the symbolic part is sure, 1 on the residual q = 0) — mixture training is CE with known positions suppressed; for inference Σ−log m is convex, the minimum exists and is unique (boundary 0 or 1 unless the stream mixes p < q and p > q, strict when one side is strict anywhere; mixture as the domain control is blind to the neuron: loss ≤ −log q − log(1−W) for any neuron, degradation visible at most W·Δp/((1−W)·q) — admit on mixture AND neuron (91c2eff); the neuron weight is the exact argmin by golden-section search on the convex F (invariant + 40 iterations = 1e-8) — better than Hedge (exact vs regret-bound); measured on their code: convex, argmin W = 0.20 (CE 0.105 vs 0.107 at W = 0, 0.249 at W = 1; symbolic better on 93 % of positions), position weight 0.58 at W = 0.6 (`scripts/ab_mix_w.py`) ; `mixloss_grad_eq_weighted` (−W/m = (W·p/m)·(−1/p): training the neuron with position weight w = W·p/m *is* the mixture gradient) ; `mixloss_deriv` (d/dW = (q−p)/m), `mixsum_deriv` — EM/M-step stationarity: mean responsibility `W·p/m` equals W |
| 55 | [Hagi/Theory/BennettOneSided.lean](../Hagi/Theory/BennettOneSided.lean) | BennettOneSided | READY for HAGI_v2 (LIVE in hagi_opt report) | One-sided exact Bennett for the CE step: M₊ = max d − ⟨p,d⟩ ≤ R, η* = ln(1 + A·M₊/V)/M₊; core `bennett_exp_le` (x ≤ M ⇒ e^x − 1 − x ≤ (x/M)²(e^M − 1 − M)), `mgf_bennett_one_sided`; measured gain over the range rule median 2.6–4.6× (p90 5–12×), over symmetric Bennett ≈ 1.0× median (`scripts/ab_asym_bennett.py`) ; `eta_star_stationary` (g'(η*) = 0, Δ* may be > 0), `neg_near_zero`, `exists_root` (certified step: ∃ η_root > 0 with g = 0 — Newton from η* inward, clip) ; `ce_eta_eq_log_mgf`, `ce_eta_plus_eq_log_mgf` (exact ΔCE under a logit shift), `ce_eta_le_bennett` (ΔCE ≤ η(μ−d_y) + Var/M₊²·κ(ηM₊) — mgf→CE bridge closed) |
| 56 | [Hagi/Contracts/HadamardRotateInvariant.lean](../Hagi/Contracts/HadamardRotateInvariant.lean) | HadamardRotateInvariant | READY for HAGI_v2 | Rotate rows of `Wᵀ` along the input axis by an orthogonal `H` and the input by the same `H`: `rotate_mul_transpose` `(X·H)·(Wᵀ·H)ᵀ = X·W` — no inverse rotation of the quantised weights; `frob_sq_inv` Frobenius invariant; `rotate_mul_transpose_gen` (any finite index type) + `hadamard_rotate_mul_transpose` (Sylvester, exact at `2^k` widths only) (hagi_opt: 5.36× RAM, +0.0317 nat/B) |
| 57 | [Hagi/Step/GPMFreeRatio.lean](../Hagi/Step/GPMFreeRatio.lean) | GPMFreeRatio | LIVE (f6b6c34, HAGI_WIDEN default off) | Saturation trigger: `rhoFree U g = ‖projOut U g‖²/‖g‖²`; `rhoFree_le_iff_lost` — ρ ≤ τ ↔ GPM projection discards ≥ (1−τ)·‖g‖² (Pythagoras), so training in the protected basis is futile → grow (`Net2Widen`) or open a fiber (`CortexFiber`); replaces the rank-count threshold `0.7·d` by a measured quantity; `dot_projOut_self`, `signal_share_le` (τ = tolerated fraction of gradient signal lost per step); `rhoFree_eq_one_of_orth` (after exact growth the fresh gradient has ρ = 1) ; `rhoFree_matrix_eq` (matrix weight: Frobenius ρ = ‖G_j‖²-weighted mean of column ρ — matches the code's per-matrix rho_free) |
| 58 | [Hagi/Theory/JVPStep.lean](../Hagi/Theory/JVPStep.lean) | JVPStep | READY for HAGI_v2 | Closed for linear logits: `BatchCEDescent.hasDerivAt_ce_along` (A = −dirAction is the loss derivative along u); bridge from the logit Bennett step (55) to trunk weights: `direction_deriv` — logits along `θ + ε•u` have derivative `f' u` at 0; `direction_tendsto` — `(f(θ+εu) − f θ)/ε → f' u` as `ε → 0⁺`, so one extra forward pass yields `d = J u` and `θ ← θ + clip(γ·η*(A,V,M₊ on d))·u` carries the Bennett guarantee up to `o(ε)`; `direction_fd_error` — `‖f(θ+εu) − fθ − ε•f'u‖ ≤ L·ε²·‖u‖²` if `f'` is L-Lipschitz along the ray (hagi_opt: γ ∈ [0.08, 0.20] on mini-batches) |
| 59 | [Hagi/Unified/DecisionRule.lean](../Hagi/Unified/DecisionRule.lean) | DecisionRule | READY for HAGI_v2 | COMMIT on `J₃` is `certified_decision` with `lam * dB := 0` on paired `D = J₃(old) − J₃(new)` per window (μ ≤ 0 ⇒ false COMMIT ≤ α, `admit_false_le_shifted`); the same rule as domain admission, worst-domain rollback, row stage-two, MDL — one threshold rule, no separate 3-currency gate |

