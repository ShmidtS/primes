# HAGI: unified theory map (what is proved, how it connects)

Statement of the goal (Hagi/Unified/IdealModel.lean): an "ideal model under a
budget" is a Pareto point **inside a guarantee class** — not an absolute. The
class is fixed by three things: the per-step risk limit, the quality floor kept
by every step, and the export error δ(bytes). Every certificate below is a
lemma about one component; `IdealModel` is the only place that says what their
conjunction means.

## The one diagram

```
data → windows ──► paired EB gate ──► certified step ──► composed loop ──► export ──► bytes
       ValWindows    PairedGain        CertifiedLoop      CertifiedStepCompose  ResidualVQ  IdealModel
       (step ≥ k)    radius, α/n      StepCert           composed_never_increases  fisher_optimal_scale  Pareto in class
       no overlap    worst gate ≤ m·α risk ≤ n·riskLim   gate ⇒ obj ↓            bit_swap 4×, stages     bytes = last axis

step size (55→58):  logits d = f'u  ── Bennett η* ── root g(η)=0 ── θ ← θ + η·u
                    JVPStep (1 fwd)    M₊ ≤ R        eta_star_stat.   hasDerivAt_ce_along (A = −dirAction)
growth (57):  rhoFree ≤ τ ──► grow_width (Net2Widen) / CortexFiber ──► rho = 1 in fresh coords
              signal_share_le    exact (eps)                 frozen_trunk        rhoFree_eq_one_of_orth
mix (54):     W* = argmin mixsum (golden) ──► w = W·p/m ──► neuron learns only the residual ──► 2-condition admit
              mixsum_min_unique                    mixloss_grad_eq_weighted    mix_gate_blind               admit_two_conditions (shifted)
```

## Components and their exact certificates

Слои (модуль → сертификаты → код HAGI_v2):

- **Measurement** — [PairedGain](Hagi/Probability/PairedGain.lean): `radius` (EB), `admit_false_le`, `admit_false_le_shifted` (μ ≤ g₀), `radius_anti`, `budget_split_radius_bounds`, `clamped_budget_radius_le`, `worst_gate_certified_false_rollback` (≤ m·α), `worst_gate_certified_false_rollback_shifted` (μ_r ≤ tol, ≤ m·α), `admit_two_conditions_false_le` (shifted, ≤ α₁+α₂) — код: `paired_margin_eb`, `WORST_GATE_MARGIN` (4f5dc81, default on, Bonferroni 16)
- **Windows** — [ValWindows](Hagi/Data/ValWindows.lean), [ValCoverage](Hagi/Data/ValCoverage.lean), [ValCost](Hagi/Probability/ValCost.lean): `adjacent_disjoint_iff`, `windows_exist`, `inv_sqrt_convex` — код: `step = max(k, n//w)` (fd040a7)
- **Step** — [CertifiedLoop](Hagi/Unified/CertifiedLoop.lean): `StepCert`, `certified_loop`, `certified_loop_risk` (Σ risk ≤ n·riskLim) — код: HybridMuonAdamW, GPM (3c19a8c default on)
- **Composition** — [CertifiedStepCompose](Hagi/Unified/CertifiedStepCompose.lean): `composed_never_increases`, `composed_gate_false_le` — код: rollback loop
- **Protection** — [GPMProjection](Hagi/Step/GPMProjection.lean), [GPMFreeRatio](Hagi/Step/GPMFreeRatio.lean): `pythagoras_k`, `decay_keeps_protected`, `truncation_loses_old`, `rhoFree_le_iff_lost` (ρ ≤ τ ⇔ projection discards ≥ (1−τ)‖g‖²) — код: GPM bases persist (test_gpm_persist); saturation trigger not wired (57)
- **Growth** — [GaugeBalance](Hagi/Step/GaugeBalance.lean): `dead_loss_const`, `pairGrad_u_at_eps`, `rank1_gauge`, `stock_balance_attained`, `rank1_ntk_gauge_invariant` — код: `grow_depth` (zero block), `grow_width`
- **Optimiser** — [LazyAdam](Hagi/Step/LazyAdam.lean), [AdamSNR](Hagi/Step/AdamSNR.lean), [EF21Scale](Hagi/Optimization/EF21Scale.lean), [RareDecay](Hagi/Step/RareDecay.lean), [PathNorm](Hagi/Step/PathNorm.lean): `lazy_moment_drift`, `return_step_underestimates`, `coupled_decay_fixed_point`, `penalty_eq_path_norm` — код: `act`-gated decay (Muon branch)
- **Export** — ResidualVQ, [GaugeBalance](Hagi/Step/GaugeBalance.lean): `fisher_optimal_scale`, `bit_swap_improves_iff`, `stage2_swap_stationary`, `residualTwoStage_error_le` — код: `quant_per_row(stages)`, `gauge_balance` (unwired)
- **Routing** — [MirrorHedge](Hagi/Optimization/MirrorHedge.lean), [MixtureCoding](Hagi/Information/MixtureCoding.lean), [LzpExpert](Hagi/Information/LzpExpert.lean), [SoftRouterMix](Hagi/Learning/SoftRouterMix.lean): `hedge_eta_sqrt` (√(2T ln K)), `mixCE_le_best_regret`, `lzp_false_ce` — код: MirrorHedge archiver
- **State / TBPTT** — [GDNBridge](Hagi/Model/GDNBridge.lean): `carry_influence_abs_le` (g^T tail) — код: `state_carry`
- **Bypass** — [BypassMinK](Hagi/Theory/BypassMinK.lean), [ResidualMasking](Hagi/Theory/ResidualMasking.lean): `min3/min6_coincidence`, `masked_importance_unbiased`, `bernoulli_prop_le_one` — код: `ExactBypass`
- **Step size** — [BennettOneSided](Hagi/Theory/BennettOneSided.lean), [JVPStep](Hagi/Theory/JVPStep.lean): `mgf_bennett_one_sided`, `ce_eta_le_bennett` (mgf→CE), `exists_root`, `bennett_honest_step` (HonestTransition), `direction_deriv`, `direction_tendsto`, `direction_fd_error` — код: range rule in `ce_adaptive_curv_le_range_tight` (55, 58 not wired)
- **Mix** — [MixWeights](Hagi/Information/MixWeights.lean): `mixsum_min_unique`, `mix_weight_residual`, `mix_gate_blind`, `golden_40_error` — код: `HAGI_MIX_W`/`HAGI_MIX_VAL` LIVE (91c2eff, 1614fa1)
- **Repair** — [RepairShare](Hagi/Unified/RepairShare.lean): `sqrt_share_not_minimax`, `water_filling_exists` — код: not wired (18)
- **Compressed RAM** — [HadamardRotateInvariant](Hagi/Contracts/HadamardRotateInvariant.lean): `rotate_mul_transpose`, `frob_sq_inv` — код: not wired (56)
- **Target** — [IdealModel](Hagi/Unified/IdealModel.lean): `Pareto`, `ideal_is_bytes_minimization` — код: —

## What follows (and what does not)

1. **Within the class, the only improvable axis is bytes.** Risk is bounded by
   the same `n·riskLim` for every program of the class; obj never increases on a
   certified step; export adds δ. Two programs with equal obj and risk differ
   only in bytes → PROPOSAL 29 (same error for fewer bytes) is *the* remaining
   lever. Measured: −1.0 of 2.3 nat for +13 % bytes (emb-only, knee at 128 rows).
2. **Every gate is a measurement statement, not a heuristic.** The worst-domain
   gate as shipped (4f5dc81) is `worst_gate_certified_false_rollback` verbatim;
   the point threshold it replaced trips on noise at 5.8 % per domain (w = 16).
   **Measured blind (42b8998):** a *point anchor* (`post ≤ tol`) passes every
   domain whose drift is anywhere in `[0, tol − pre]` — the tolerance depends on
   the starting point, not on the drift; all 397 domains sat at 0.25. Only the
   *paired* rule (`D̄ − radius > tol` on same-window differences,
   `worst_gate_certified_false_rollback_shifted`) measures the drift; the code
   has it behind `HAGI_PAIRED_ANCHOR` (default off) — it should be the default.
3. **Budget laws are measured, not assumed.** radius(W/m): noise ×√n, bias ×n —
   confirmed by the code agent (0.16 → 0.044 nat, predicted 0.042).
4. **Some "improvements" are provably no-ops at this scale.** Gauge balance
   (25b) and asymmetric grow init (27) are exact identities with no CE effect
   under adaptive per-row scales / 150-step horizons. Keeping them as insurance
   is honest; claiming gains is not.
5. **The bytes axis is learnable.** `CodedSizeQAT.prefixCode_ge_entropy`:
   bytes ≥ H(level histogram) (Kraft + Jensen), so a coded-size loss term
   moves the one improvable axis *during training* — but only with an entropy
   coder: at fixed bits/weight the export collects none of it (`fixed_length_gap`;
   measured on the book: +0.32 nat for −31 % H, bytes unchanged — PROPOSAL 37
   reverted). The theorem and the revert agree.
   Fisher scores (29c/d, `FisherRowScore`) choose *where* to spend the bytes;
   coded-size QAT shrinks *how many* are needed; `BitsBackPerm` recovers
   log₂(n!) of them for free on every growth block.

6. **Every threshold is one rule.** `DecisionRule.certified_decision`: act iff
   `ĝ − radius(n, α) > λ·ΔB`; the probability of certifying an action whose true
   gain is below its byte price is ≤ α (hyp. `μ ≤ λ·ΔB`, the *shifted* form —
   not only `μ = 0`). Gates (ΔB = 0), worst-domain rollback (α/16), stage-two
   rows (ΔB = row bytes), MDL (λ = 8 ln 2 / N), COMMIT on `J₃` (ΔB = 0 on
   paired `J₃(old) − J₃(new)`, 59) are instances. Domain admission with a mixture
   control is two instances AND-ed: `admit_two_conditions_false_le` (shifted,
   false admit ≤ α₁ + α₂) — one condition is blind (`mix_gate_blind`, measured
   2.49 vs 2.19 by the code agent).
   Consequence for the code (DERIVED-CONFIG §3): `ADAPTER_MIN_GAIN = 0.005` and
   `FIBER_MIN_GAIN = 0.01` sit *below* the radius at 4096 windows (0.073), and
   `ANCHOR_MIN_WINDOWS = 32` gives a radius of 1.5–3.0 nat against a tolerance of
   0.25 — they pass empirically, not with a finite-sample guarantee; the
   certified window counts are n*(0.005) = 764 311, n*(0.01) = 193 272,
   n*(0.25) = 463–978.

7. **The step size is a formula on the logit axis, and the axis is reached by
   one forward pass.** The bridge is closed for linear logits
   (`BatchCEDescent.hasDerivAt_ce_along`): CE along `θ + η·u` has derivative
   `dirAction X θ t u` at 0, so the Bennett signal `A = −dirAction` *is* the
   first derivative of the loss with respect to the parameter along `u`; the
   JVP is exact (`direction_fd_error` gives 0, `L = 0`) and the logit guarantee
   transfers verbatim. For the non-linear trunk `L > 0` and the transfer is
   `O(ε²)`. `BennettOneSided`: the one-sided excess `M₊ = max d − ⟨p,d⟩`
   replaces the range `R` (gain over the range rule median 2.6–4.6×, p90 5–12×;
   over symmetric Bennett ≈ 1×, so it is not a domination). `JVPStep`: the
   direction `d = f'u` on the logits is the limit of `(f(θ+εu) − fθ)/ε`, so
   `θ ← θ + clip(γ·η*)·u` carries the logit guarantee up to `o(ε)`; `A ≤ 0 ⇒ η = 0`
   is a free stopping rule.
8. **Growth is triggered by a measured saturation, not a rank count.**
   `GPMFreeRatio.rhoFree_le_iff_lost`: when the free share of the gradient is
   ≤ τ, the GPM projection discards ≥ 1−τ of ‖g‖² — training in the protected
   basis is futile, so grow (`Net2Widen.rms_widen`, needs the eps fix — BUG 49)
   or open a fiber (`CortexFiber.fiberPythagoras`).

## Growth and Ψ₄ runtime certificates (TO-CODE 14l–15k)

Synthesis of the growth chain proved in `Psi4Composition`, `GDN2Spectral`, `GPMFreeRatio`,
`AlignedMerge`, `ProcrustesTransfer`, `Planar2D` (commits 829e384a…b56d6f09).

**Widen (Net2Widen).** Zero-padding commutes with the GDN2 forget operator
(`gdn2_forget_pad_invariant`), so widen preserves the function exactly (gain = 0). But new
parameters cost bits: a lone widen raises Ψ₄ by exactly λ_B·δB (`widen_zero_gain_psi_le`) and
is admissible only as the first half of a composite `widen → opt` with `dE ≥ 2λ_B·δB`
(`widen_opt_nonincreasing`, budget gate 13n). Rollback is exact (`widen_shrink_roundtrip`).
Payback analysis — corrected (15o): a GPM step gives `ΔE ≥ (ρ‖g‖²/2)·η` (linear in ρ, via
`⟨g,Pg⟩ = ‖Pg‖²`), so payback within k steps needs `ρ ≥ 4λ_B·δB/(k·η·gmin²)`; the earlier
quadratic threshold (`widen_payback_iff`) mixed an upper norm bound with a lower descent bound.
With k = 50, η = 1e-3, gmin = 0.5: δB ≈ 0.02 still never pays back (ρ_min > 1), but small
blocks (δB ≤ 1e-4) pay back at ρ_free ≥ 0.03.

**Merger-цикл (dominant strategy).** Clone (δB bits, 14l) → k separate OptEvents → merge.
Merge error ≤ max(E_a, E_b) (`merge_error_le_max`, Jensen with G = ¼‖a−b‖²); admissible when
`|E_a − E_b| ≤ 2λ_B·dB_m` (`merge_admissible`), with gap ≤ gap₀ + Σw·d across domains
(`merge_gap_budget`) and deadline `k ≤ (2λ_B·dB_m − gap₀)/w` (`merge_k_upper`). Success:
`ψ₄(final) ≤ ψ₄(0)` whenever `dB_m ≥ δB` (`merge_cycle_nonincreasing`); failure: rollback by
Net2Shrink keeps the training gain, `ψ₄(s3) ≤ ψ₄(s0)` (`merge_fail_rollback`). Hence the cycle
is **Ψ₄-risk-free** — no budget gate needed, only a FLOPs gate `(T_a+T_b)·Δ_s ≤ T_s·(Δ_a+Δ_b)`
(`merge_cycle_flops_iff`). Alignment: FFN needs Hungarian (`merge_perm_aligned_exact`,
`orthogonal_idempotent_is_perm`); planar/linear layers merge by plain averaging
(`planar_pred_affine`).

**Ψ₄ telescope at runtime.** All four event types (opt, quant, grow, widenOpt) carry a drop
(`mixed_event_drop`); the telescope holds without per-step sign (`psi4_telescope'`), so a
window assert `Σ drop ≥ 0` over W steps gives `ψ₄(iter(t₀+W)) ≤ ψ₄(iter t₀)`
(`window_drop_nonneg`). Inside the window the excursion is bounded by W·λ_B·δB_max
(`window_excursion`); W = D_allow/(λ_B·δB_max).

**What follows for the code.** Replace trunk widen with the merger cycle as the primary growth
mechanism (no `WIDEN_MAX` policing needed beyond 14v's δB filter); log StepProtocol drops by
event type and assert the window sum; bypass layers (cache → planar → model) compose
additively (`bypass_compose_net`, `cache_breakeven`, `cache_ttl`).

**Branch dynamics (15l, 15m, 15n).** projOut is linear in the gradient, so GPM protection is
continuous through a merge (`projOut_avg_norm_le`); on one domain with contraction GD the
branches converge (`branch_gap_contract`), hence a same-domain clone–merge cycle is pointless —
merger is meaningful only across domains or with distinct initialisation. Hierarchical merging
of n branches by a fold keeps the error ≤ max over branches (`mergeList_error_le`), so k clones
are merged in one pass with a single gate on the max gap.

**What is not proved.** The *rate of
divergence across domains* is now bounded (16c, `branch_divergence_lyapunov`): branches that
separated by `d₀` under `λ`-Lipschitz dynamics stay within `G·d₀·e^{λt}` in CE, so the
admissibility tolerance of 14y holds only up to `t* = ln(D/(G·d₀))/λ` — the merger has a
deadline, after which Procrustes re-alignment (14z) is mandatory. The per-domain `λ` is now *measurable* (16f,
`branch_growth_from_secants`, `lambda_hat_horizon`): a running maximum of the secants
`d(t+1)/d(t)` gives `ρ`, and `λ̂ = ln ρ` turns the horizon of 16c into a computable deadline;
`ρ ≤ 1` means the branches contract and the merger has no deadline at all. The *fixed
point of clone–merge cycles* is now characterised (16d, `merge_cycle_eq_avg_step`): with the
merger as a plain average, the cycle is exactly one gradient step on the averaged gradient;
a fixed point is stationary (`ḡ = 0`), and under strong convexity it is the optimum
(`merge_cycle_fixed_point_optimal`) — there are no spurious fixed points. Outside strong
convexity the cycle can stall at a saddle, which is what the do-exploration budget of 15v is
for. Convergence *to a bounded level*
of the merged branch is proved (15z, `merge_branch_ce_bound`): with the risk-free merger of 15i
and the window assert of 15j, `E_T + Σ drop ≤ E_0 + λ_M‖m_0‖² + λ_B B_0 + λ_F F_0` for every
`T` — the merger cannot blow up a branch; convergence *to zero* still needs a positive total
drop.

## Compression, precision and causality certificates (TO-CODE 15s–15x)

Three independent error channels of the runtime are now closed exactly, and one causal
interface is opened.

- **Compressor decoupling (15s).** For a fixed support `S` the EF21 error `Σ_{i∈S}(a_i − s)²`
  is minimised by the mean `s* = Σa_i/|S|` (`ef21_scale_mean_min`), and at `s*` the top-k error
  is `‖a‖² − (Σ_{i<k}a_i)²/k` (`ef21_topk_error_decomp`). Support and scale are therefore
  independent decisions; the runtime's `s = ‖u‖_∞/2` rule couples them and collapses under
  outliers. This is the same decoupling that 14t→15o found for widen payback: the budget gate
  and the step size are separate quantities and mixing them is the error.
- **Precision-aware polar iteration (15t).** Newton–Schulz `σ ↦ σ·p(σ²)` has no overshoot iff
  `s·p(s)² ≤ 1` on `s ∈ (0,1]`. Linear HS `p = (3−s)/2` satisfies it identically
  (`s(3−s)²/4 − 1 = (s−1)²(s−4)/4 ≤ 0`); quadratic QHC overshoots at `s = 4/5`
  (`3481/3125 > 1`) and is safe only for `s ≤ 1/4`. The bf16 failure of late polar steps is
  not a rounding artefact but a deterministic overshoot of the polynomial on the upper edge.
- **Cluster recall (15u).** Double counting gives `Σ_c |{q : c ∈ scanned q}| = nprobe·|Q|`,
  so *some* cluster reaches `nprobe/C` — an average, not a per-item guarantee. IVF recall@1 is
  unbounded below without MIPS-consistency of centroids; `nprobe = C` or a validated
  consistency check is the only closed path.
- **Intervention vs observation (15v).** For `Y = X₁ ⊕ X₂`, `I(X₁;Y) = 0` but after
  `do(X₁ := a)`, `I(X₂;Y) = ln 2`. The exploration budget of `GainRenewal` must price
  `I(·|do) − I(·|obs)`, otherwise XOR-confounded domains receive zero exploration forever.
- **MDL causal fibre (15w).** Structure cost `(d + k)·ln d`; a fibre with `k` edges saves
  `(d(d−1)/2 − k)·ln d`; an edge enters iff `ΔCE ≥ λ·ln d`. This is the BIC rule written as a
  pruning budget, and it composes with 15v: interventions are what make `ΔCE` of an edge
  observable at all.
- **Macro bus (15x).** In the bypass algebra (15g) a verified macro is a bypass with
  `ρ = 0`, `c_p = 0`: it keeps the whole `(1−h)·g_p`. Any runtime check (`c_p > 0`) or
  miss rate (`ρ > 0`) is strictly dominated. The neuro-symbolic boundary is therefore exact:
  *proof replaces check*.

**What follows.** The three runtime channels (compressor, polar step, cluster probe) are each
now a closed inequality with a named constant; the causal interface says *when* exploration
is worth its price. **What is not proved.** Convergence of the MDL-pruned graph to the true
SCM (only the cost of the fibre); the interaction of 15t with 15s inside one bf16 step
(each is proved on its own channel); the gain of `do`-exploration beyond XOR (one-bit
mechanism).

## Audit-response certificates (TO-CODE 16l–17n)

* **OptEvent sign (16l).** The admissible optimisation event lets the DualTrust
  buffer grow to `+ΔE/2` (the former `−ΔE/2` predicate was vacuous at `m = 0`);
  `optEvent_realizable`, and `WidenFlopsEvent` pays both resource axes:
  `gain ≥ λ_B·δB + λ_F·dF` (`widen_flops_psi_drop`, `widen_flops_admissible`).
* **Nonlinear Bennett bracket (16m).** `η_hi = min(A/(V+2C), ln(1+AM/V)/M)`,
  `η_lo = A/(V e^{η_hi M} + 2C)`, `0 < η_lo ≤ η_hi`, `G'(η_lo) ≤ 0 ≤ G'(η_hi)`,
  `G(η_lo) ≤ −A η_lo/4` — the step `η_lo` is certified without bisection.
* **Table 3 on the QR kernel (16n).** `frobSq (p5MatChain steps (QA·C·QBᵀ)) =
  frobSq (p5MatChain steps C)` (`frobSq_chain_isometry`): every frob-certificate
  of Table3MatrixCert transfers to the `r×r` core; no zero-eigenvalue obstruction,
  step-norm bound tightens by `m/r`.
* **Rank-k GDN-2 forgetting (16o).** `‖(I − βUᵀU)y‖² = ‖Py‖² + (1−β)²‖Uy‖² ≤ ‖y‖²`
  for any `k` and `β ∈ [0,2]` (`gdn2_forget_rank_k_sq`, `…_nonexpansive`).
* **Forgetting budget (16p).** A fixed worst-gate tolerance admits `T·tol` of
  forgetting; a geometric `tol₀·ρ^t` schedule admits `tol₀/(1−ρ)` and tends to 0
  (`tol_fixed_cumulative_unbounded`, `tol_decaying_sum_bounded`,
  `tol_decaying_eventually_le`).
* **CE Lipschitz anchor (16r).** `|CE(z+h) − CE(z)| ≤ 2‖h‖_∞` with `Lc` independent
  of vocabulary and context (`lse_lipschitz_inf`, `ce_lipschitz_inf_two`);
  together with `ce_grad_l2_sq_le_two` and `ce_hessian_rayleigh_le_one` the
  `hloss : LipschitzWith Lc loss` premise of AttentionTransfer is `Lc = 2` (√2 in L2).

## Weak spots (true, but narrower than the code needs)

* **`hmean = 0` vs `μ ≤ g₀` — closed.** Every gate now has the *shift*ed EB form:
  `admit_false_le_shifted`, `certified_decision`, `admit_two_conditions_false_le`
  (shifted), `worst_gate_certified_false_rollback_shifted` (μ_r ≤ tol per domain,
  false rollback ≤ m·α). The unshifted lemmas remain as the special case "true
  gain exactly zero"; the code agent's `WORST_GATE_MARGIN` (4f5dc81) implements the
  shifted rule (tol = 0.25), so the certificate now matches the code's hypothesis.
* **JVP transfer: the finite-`ε` error is now quantified** (`direction_fd_error`):
  if `f'` is L-Lipschitz along the ray, `‖f(θ+εu) − fθ − ε f'u‖ ≤ L ε²‖u‖²`; at
  `ε = 1e-3` this is `1e-6·L·‖u‖²` against float32 round-off ~1e-7 relative — the
  finite-difference direction is as accurate as the arithmetic. The value of `L` for the HAGI_v2 trunk is now a
  *computable* estimator (16k, `smoothness_lower_with_noise`): subtract the noise energy,
  `L̂² = (‖Δg‖² − 2σ̂²)/‖Δθ‖²` with `σ̂` from 16b; the naive secant is inflated by
  `√2σ/‖Δθ‖` (`naive_secant_inflated_by_noise`), which is exactly the «планка 2000» artefact.
  Only the *Hessian bound itself* (a property of the trunk) remains a measurement.
* **η* minimises the bound AND certifies descent (corrected, A.1).** `g(η) = −Aη +
  (V/M²)(e^{ηM} − 1 − ηM)`: `g'(η*) = 0` (`eta_star_stationary`) and
  **`g(η*) = A/M − ((AM+V)/M²)·ln(1+AM/V) < 0` for all A, M, V > 0**
  (`majorant_at_eta_star_neg`; at A = M = V = 1: g(η*) = −0.386, η* = 0.693).
  The earlier text read `((AM+V)/M²)·ln(1+AM/V) − A/M = 0.386` as "g(η*) > 0"; that
  quantity is `−g(η*)`, i.e. the **guaranteed drop**, not a rise. `η*` is the global
  minimiser (`eta_star_minimizes_majorant`), `0 < η* < η_root` (`eta_star_lt_root`);
  the root gives `g = 0` — a zero guarantee. `exists_root` and
  `majorant_neg_between_roots` remain valid (every `0 < η < η_root` is certified),
  but the code should take **`η*`** (Newton/bisection on `g' = 0`, or `(1−δ)·η*` for
  the BennettClip safety margin), not the root.
  **The mgf → CE bridge is closed**: `ce_eta_eq_log_mgf` / `ce_eta_plus_eq_log_mgf`
  (exact: ΔCE = η(μ − d_y) + log Σ q e^{η(d−μ)}), `ce_eta_le_bennett`
  (ΔCE ≤ η(μ − d_y) + (Var_q(d)/M₊²)(e^{ηM₊} − 1 − ηM₊) for η ≥ 0). With
  `eta_star_minimizes_majorant` this is a certified descent step on the logits — the
  whole chain `mgf → CE → η* → clip` is formalised end to end.
  `batch_ce_le_bennett` (batch mean of ΔCE ≤ batch mean of the majorants with a
  shared η). **Closed (16g)**: Newton is not needed — bisection on `g'` is formalised:
  `gprime_root_in_bracket` (IVT + strict monotonicity give the unique root inside any
  bracket with `g'(lo) ≤ 0 ≤ g'(hi)`), `bisection_step_invariant` (one step keeps the root
  and halves the bracket), `bisection_length_after` (`(hi − lo)/2ⁿ` after `n` steps).
  Returning the left edge gives `η̂ ≤ η*` with `g(η̂) ≤ 0`, so the step is certified even
  before full convergence.
  `direction_fd_exact_linear`: for a linear layer the finite difference is exact at any
  ε ≠ 0 (the hnet logit layer `ceLogits X w = X·w` is linear, so the JVP into the
  Bennett signal `A = −dirAction` carries zero approximation error; L = 0).
  `bennett_honest_step` packages it as an `HonestTransition` (objectiveDrop = −g(η) > 0,
  actualDescent from `ce_eta_le_bennett`). `StepCert` = `HonestTransition` + `FloorKept`
  + `budgetSpend ≥ 0` — the Bennett step supplies the honest half; the quality floor is
  a separate hypothesis of the code (it is checked by the same paired gate), so the loop
  composes once that check is attached.
* **Bennett gain is distribution-dependent.** Against symmetric Bennett the
  median gain is ≈ 1×; the 6×/44× of the hagi_opt report is their sample. The
  theorem is a bound; which bound is tighter is data.
* **`rhoFree` threshold τ now has a meaning.** `dot_projOut_self` (the projected
  step's signal is ‖Pg‖², since the discarded part is orthogonal to P g) and
  `signal_share_le`: ρ ≤ τ ⇔ the step's first-order CE decrease is at most a
  fraction τ of the full step's. So τ *is* the tolerated signal loss per step
  (τ = 0.25 = "a quarter of the gradient is all we may use"). The Catoni radius
  on `Var(‖g‖²)` no longer needs a measurement (16h, `var_gradnorm_sq_le`): for a clipped
  gradient `Var(‖g‖²) ≤ G²·E‖g‖²`, so `n* = 2G²s·ln(1/α)/tol²` is computable from the clip
  radius and the second-moment EMA (`catoni_n_star_gradnorm`).
* **Hadamard rotation: withdrawn for the live path (ccff82d global; 61b3b89/497d20e block-wise — the −11.8 % A/B was on an unrealistic mode; with ResidualVQ stage 2 the rotation breaks the weight/residual coordinate agreement, +3.55 → +4.15 nat). The theorem is about ONE linear layer; stage 2 lives in the original coordinates (`two_stage_error_split`: error = no-rotation error + mismatch `X·Q₁ − (XH)·Q₁(WᵀH)ᵀ`). The fix is formalised: `two_stage_rot_both` — rotating both stages gives `(XH)·Ãᵀ = X·(H·Ãᵀ)` and `W − H·Ãᵀ = H·(WᵀH − Ã)ᵀ`, i.e. the weight error is the rotated-frame error pushed through the orthogonal H (Frobenius invariance — `two_stage_rot_both_frob`: the weight error norm equals the rotated-frame error, via `frob_sq_inv` and `Matrix.mul_eq_one_comm_of_card_eq` for `Hᵀ·H = 1`). The global claim: The invariant is exact
  (7.6e-16 on 28 matrices), yet with per-row quantisation scales the rotation
  costs +6.8 nat instead of +1.0: `frob_sq_inv` preserves the Frobenius norm but
  says nothing about per-row error stacking under the inverse rotation. The
  hagi_opt 5.36× / +0.03 nat is not reproducible on HAGI_v2's scaler. Keep the
  theorem; drop the recommendation until scales are applied after rotation.
  Why (now formalised, 16i `perRow_error_after_rotation_le`): with per-row scales `|e_ij| ≤ s_i`, the rotated
  error obeys `|(E·H)_ij| ≤ s_i·√n` — each row collects all `n` coordinates with equal
  weights, so the per-row bound grows by `√n` even though the Frobenius norm is invariant.
  Original note: with per-row scales `|e_ij| ≤ s_i`, the un-rotated error
  of output j is `Σ_i X_ij e_ij` (concentrated on the few large rows of X), while
  the rotated one is `Σ_i (XH)_ij e_ij`, and H spreads every row over all k
  coordinates, so `Σ_i |(XH)_ij| ≈ √k · ‖X‖_F/k` for every j — each output now
  collects the quantisation error of *all* rows. Rotation helps only when the
  scale is per rotated row (the hagi_opt scaler) — the theorem about the
  invariant says nothing about this, which is exactly what ccff82d measured.
* **Fisher-equalised Hadamard rotation (new, `FisherRowScore.fisher_eq_rotate_logits` / `rowFisherScore_eq_rotate`)**: with a symmetric invertible `D` (diagonal `d_j² = (1/B)·Σ_b X_bj²`) and orthogonal `H`, `(X·D⁻¹·H)·(Wᵀ·D·H)ᵀ = X·W` exactly — logits unchanged, `D⁻¹` is absorbed by the preceding RMSNorm for free. After equalisation the channel energies of `X·D⁻¹` are all `B`, so for uncorrelated channels `rowFisherScore (X·D⁻¹) e = ‖e‖²` (`rowFisherScore_isotropic` regime): the rotation no longer mixes channels of different energy, which is the mechanism behind the +6.8 nat / 47.8× degradation of the naive rotation on anisotropic inputs. The withdrawal above stands for the *un-equalised* rotation; the equalised form is the one to A/B (`D` per-column RMS of the batch, folded into the previous RMSNorm gain).
* **Hadamard rotation is exact exactly at power-of-two widths.**
  `hadamard_rotate_mul_transpose` instantiates the generic `rotate_mul_transpose_gen`
  with the Sylvester matrix (`hadamardOrthonormal_mul_transpose`), which exists only
  on `Fin k → ZMod 2`. A `grow_width` to a non-power-of-two has no orthogonal
  Sylvester: pad the input axis to the next `2^k` (zeros cost nothing in FWHT) or
  drop the rotation — the code must choose explicitly, not silently.
* **Batch Bennett `min(Bennett, η²ΣR²/8)`** is written down (`batch_majorant_le`);
  the code still takes the range bound only — the min is strictly tighter whenever
  `M₊ < R` (the common case: `M₊/R` median 0.6 in `ab_asym_bennett.py`).
* **After growth the fresh gradient is fully free** (`rhoFree_eq_one_of_orth`):
  a gradient in the new `d₁ − d₀` coordinates has ρ = 1, so GPM does not touch
  it — growth is *sufficient* to unblock a saturated domain; the trigger (57) is
  the necessary part.

## What is not proved (and cannot be, from here)

* That the class has no better program — only that the shipped one attains the
  class bound; in the fractional-budget formulation (scalable certified step) the greedy
  gain/price order is optimal (`fractional_step_optimum`); in the indivisible K-step case the
  greedy plan plus the first rejected item dominates every feasible plan
  (`knapsack_greedy_half`), so greedy or the single best item is within a factor 2 of the optimum. The class parameters are now partly derived: `riskLim* = √(B/(n·D))`
  from damage-vs-certification trade-off (`risklim_optimum`), the δ curve `tol_t` from
  16p/16t/17b, and the quality floor as a schedule `floor_t = q_t − max(δ₀·ρ^t, radius_t)`
  (`floor_relax_budget`); what remains a premise is only that a quality vector exists.
* NTK spectral entropy for a general kernel is formalised in the finite-spectrum form
  (`spectral_entropy_eq`, `uniform_spec_entropy`: `H = log T − (1/T)∑λ log λ`, `H = log r`
  for a uniform spectrum, `log det₊ = r·(log T − H)`); the infinite-width limit `K̄` is not.
* Numeric TBPTT bias is bounded in closed form (`tbptt_tail_partial_le`,
  `tbptt_len_sufficient`: residual `≤ B·γ^L/(1−γ)`, `L ≈ log(ε(1−γ)/B)/log γ`); the
  measured decay `γ` of the shipped GDN is not available to the theory.

## Карта пробелов: memory-consolidation (HAGI_v2)

Источник-код: `C:\HAGI_v2` (READ-ONLY). Наш мост —
`Hagi/Theory/KnowledgeConsolidation.lean` (hagi/unified.py:285-358:
`memory`/`remember`/`consolidate`/`learn_from_dialog` поверх
SQLite/FTS5-архива) — 3 инварианта
(`consolidate_prompt_empty`, `remember_preserves_pages`,
`learn_from_dialog_archives`).

Таблица: что из механизмов consolidation НЕ формализовано (сверено
с репозиторием primes: мост — 3 теоремы, плюс
`warm_transfer_sound`). Каждая строка — rg-факт (файл:строка).
Сложность: low = List/String-композиция уровня моста; med = нужна
новая модель или честный суррогат-инвариант; high = floating/NN-семантика
вне Nat/ℚ-ядра.

- **Механизм**: memory/remember/consolidate/learn_from_dialog (prompt-сборка, append-only, архивация-до-ingest); **Код-якорь (HAGI_v2)**: hagi/unified.py:330-358; **Формализовано?**: Да — `Hagi/Theory/KnowledgeConsolidation.lean` (3 теоремы, membership-уровень); **Сложность**: (done)
- **Механизм**: Hybrid retrieval: FTS5-bm25 candidate set → gemma-cosine rerank (+ fallback полный cosine-sweep на rare-token); **Код-якорь (HAGI_v2)**: hagi/memory_store/__init__.py:55-80; **Формализовано?**: Нет; pin: top-k ранжирование НЕ монотонно — теорема про top-k опущена; **Сложность**: med
- **Механизм**: Incremental embedding-индекс (страницы после первого запроса эмбеддятся лениво; fix про «stale semantic index»); **Код-якорь (HAGI_v2)**: hagi/memory_store/__init__.py:24-54; **Формализовано?**: Нет; **Сложность**: low
- **Механизм**: Replay budget-split: fresh + cumulative replay всех доменов, replay_cap = total budget, per_domain = budget/n_past, floor 8000 байт; **Код-якорь (HAGI_v2)**: hagi/unified.py:93-113; **Формализовано?**: Нет; **Сложность**: med
- **Механизм**: Forgetting-метрика: per-domain CE на собственном holdout после cumulative-тренировки (evolve_step); **Код-якорь (HAGI_v2)**: hagi/unified.py:565-595; **Формализовано?**: Нет (CE над NN-выходами); **Сложность**: high
- **Механизм**: Anti-forgetting gate (P0 fix): incumbent CE измеряется ДО weight-обновлений; деплой-лог = CE последнего repeat, не min; **Код-якорь (HAGI_v2)**: hagi/unified.py:142-146, 155-158; **Формализовано?**: Нет (порядок измерение→обновление формализуем как state-monotonicity, но сам CE — high); **Сложность**: med
- **Механизм**: Semantic distill ALWAYS ON: gemma-учитель → cosine-align hidden LM на фрагментах (SemanticDistillHead.align_step); **Код-якорь (HAGI_v2)**: hagi/lm.py:68-140; scripts/restore_domains.py:42-43; scripts/neuro_symbolic_cycle.py:152-190; **Формализовано?**: Частично смежное: topk-бюджет/хвосты (Hagi/Data/Distill.lean), quant-сертификат + consolidation_bound (Hagi/Model/DistillCert.lean); сам align-цикл — нет; **Сложность**: high
- **Механизм**: Warm-start адаптера best-домена (ce ≤ 0.5, identity в B=0); **Код-якорь (HAGI_v2)**: hagi/unified.py:174-186; **Формализовано?**: Да — `warm_transfer_sound` (sufficient-transfer gate); **Сложность**: (done)
- **Механизм**: Полный хронологический контекст отдельно от retrieval; **Код-якорь (HAGI_v2)**: hagi/pipeline.py:140; **Формализовано?**: Нет (тривиально-составной); **Сложность**: low

Итого гэпов: 7 — low 2, med 3, high 2.

Рекомендация порядка: low-гэпы (incremental-index membership,
chronological-context composition) — следующие по канону моста;
med (replay budget-split как ℕ-модель, pre/post-измерение как
state-монотонность) — после; high (CE-метрика, cosine-align) —
отложены до появления Real/float-слоя.
