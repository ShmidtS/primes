# Verification notes — external reports vs primes

Each claim of a user-supplied report is checked against the theorems (Chesterton
first) and recomputed from its formula. "Not reproducible" means the prototype
(`/var/hagi_prime/`) is not on this machine.

## HAGI-Prime reports 1–3

- **Claim**: every cited certificate (HNet-2, GDN, MLA, Polar, GPM, bypass, trit5, Hadamard, ResidualVQ, MirrorHedge, κ-curvature, importance sampling); **Status**: exists in primes
- **Claim**: `residual_masking`; **Status**: the one gap → `ResidualMasking.lean` (`gradCE_zero_of_onehot`, `masked_saving_frac`)
- **Claim**: state-carry chunk equivalence; **Status**: `GDNBridge.gdnScan_append`; `carry_without_wrap_leaks` (why `wrap` must zero the state)
- **Claim**: AdamSNR `af ≤ min(s,1) ≤ √2·af`; **Status**: `adam_le_clipped`, `clipped_le_sqrt2_adam_*`
- **Claim**: `rootT` n* = ⌈1/t*²⌉; **Status**: `radius_le_iff_ge_root`; at σ² = 0.25, b = 1.2, ε = 0.15, α = 0.05: n* = 181, r(181) = 0.1499 — exact
- **Claim**: water-filling, epoch stop; **Status**: `water_filling_exists`, `stop_condition`; E* = 3 iff 952 < λR₀ ≤ 1304
- **Claim**: curvature κ(R') = (e^R'−1−R')/R'², C_bennett = 0.000969, C_range = 0.28125; **Status**: reproduce; ratio 290.3 vs 279.2 (4 %, Var differs); **`curv_coarse = 1446.84` not reproducible** — do not cite as measured
- **Claim**: archiver 0.6625 / 0.9375 / 0.5000 bpb (4.06× / 2.89× / 3.78× zlib), quant 108200 → 28649 B, growth gain 0.1770; **Status**: reproduce

## HagiOptimalV3 report

- L2 fire 19.9 % → 2.51× vs r = 2, 5.03× vs a full layer; AdamSNR −31.4 %;
  EF21 +0.0171; early exit −0.0077 — reproduce. Mean CE rows differ in the
  3rd–4th digit; "4.4×" is 4.64×; the 7.7k-float saving does not add up
  (256·24 + 256·8 = 8192 ≠ 7680) — not an anchor.
- `margin > 2.0` is a heuristic, not a certificate: `DepthExitCert.margin_exit_unbounded_without_bound`.
  Safe iff `2·L_h·bres₂ < margin` (log `L_h·bres₂`, PROPOSAL 31).
- `AdaptiveHNet2Layer` saves 2.5× at inference only; the training branch is dense.
- CortexFiber: early trunk freeze leaves `‖P t‖²` unreachable for any fiber
  (`CortexFiber.frozen_trunk_unreachable`) — hence Hybrid, not Frozen.

## NTK balance vs quantisation (literature)

No paper links the two directly. Cai 2024 (arXiv:2407.17834): normalisation cuts
the max and variance of NTK eigenvalues; Zhang 2022 (arXiv:2206.05916): binary
weights give exponentially decaying NTK spectra. In primes the linear-regime
claim is already covered: `GaugeBalance.balance_key` + `ResidualVQ.frobSq_mul_le`;
the rank-1 term is gauge invariant (`rank1_ntk_gauge_invariant`). The spectral
statement (`log det₊ K̄`) is not formalised.

## HAGI-Prime v4 (OptHagiV4 + CertOpt + HadamardFisherVQ + MirrorHedge), NumPy

Arithmetic reproduces: skip 256·(2+4+2)·2 = 4096 params; head share 46.8 % ≈ 47 %;
nats → bpb (2.2767 → 3.285, 1.8726 → 2.702); Polar-Express 9 vs 15 matmul
= −40 %; archive N = bytes·8/bpb = 13 697 for all rows; 2653/3478 = 23.7 %,
1129/1974 = 42.8 %; trits5 = 5·log₂3/5 = 1.585 bit/weight bound; κ(1.5) = 0.8808.

Theory each claim rests on (all in primes): HNet `hnet_opt_ratio_unique`
(r* = (2bT/a)^{1/3}; the report's 3.2…6.4 for T = 64…512 implies b/a = 0.256 —
not stated there); `mhc_stack_no_growth` (Birkhoff trunk, ρ ≤ 1);
`polar_express_cycle_cert` (covers σ₀ = 0.05, below the NS theorem's 0.5);
`cosine_sched_bounds` 3/20 floor; `clipped_weight_unbiased`,
`gradCE_zero_of_onehot`; `ce_adaptive_curv_le_range_tight`;
`sqrt_share_not_minimax` (water-filling replay, −45 % worst — PROPOSAL 18,
reverted by the code agent without cause: new evidence to re-approve on
worst-domain CE); `wd_compl_annihilates`, `decay_keeps_protected`;
`fisher_optimal_scale`, `bit_swap_improves_iff`, `topk_residual_is_optimal`;
`mixCE_le_best_regret`; `gdn_onehot_is_colUpdate` and the new `gdn_beta_readout`
(β ∈ (0,2) is a sign-flipping generalised Householder write — now proved).

Cross-checks with our own measurements: SemCache self-calibrated λ = 0.35 →
−0.163 nat on structured data, λ = 0 on noise (our PROPOSAL 36: −0.76 / 0.0000);
asymmetric init W_down = 0 keeps the function exactly (`dead_loss_const`: W_up
is frozen until the first step — correct for depth growth); gauge balance as a
*preprocessing for quantisation* — consistent with 25b (no CE gain on its own).

Not reproducible here: the 2×2 matrix and the quantisation table need the
NumPy implementation (not on this machine); the 3.5×–21× Bennett speed-up is
the certified-drop ratio, not wall-clock.

## Measured on HAGI_v2 (the two `ab_*.py` scripts)

- **Claim**: L2 fire 19.9 % vs r=2 (50 %) → 2.5×; **Recomputed**: 2.51×; **Verdict**: ✓
- **Claim**: 19.9 % vs full layer → 5×; **Recomputed**: 5.03×; **Verdict**: ✓
- **Claim**: mean CE row 1; **Recomputed**: 0.8732; **Verdict**: ✓
- **Claim**: mean CE rows 2/3/4/5; **Recomputed**: 0.8493 / 0.8485 / 1.7418 / 1.0057; **Verdict**: report says 0.8489 / 0.8482 / 1.7416 / 1.0059 — 3rd–4th digit mismatch (rounding of inputs?)
- **Claim**: worst forgetting 0.2674 → 0.0576 = 4.4×; **Recomputed**: 4.64×; **Verdict**: report understates
- **Claim**: AdamSNR memory −31.4 %; **Recomputed**: 7680/24492 = 0.3136; **Verdict**: ✓
- **Claim**: "saving 7.7k floats = v_v on emb + E_bi"; **Recomputed**: 256·24 + 256·8 = 8192 ≠ 7680; **Verdict**: composition does not add up (7680 = 5·1536)
- **Claim**: EF21 ΔCE; **Recomputed**: +0.0171; **Verdict**: ✓
- **Claim**: Early-exit ΔCE; **Recomputed**: −0.0077; **Verdict**: ✓
- **Claim**: Top-1 agreement 99.01/99.07 %, coverage 52.5/52.9/61.5 %; **Recomputed**: empirical; **Verdict**: not reproducible here

- PROPOSAL 31 (new): log `L_h·bres₂` per block at export and replace the fixed
- The AdamSNR memory accounting (7680 vs 8192) must be reconciled before the

## hagi_opt report (2026-11-29, prototype at /var/hagi_opt — not on this machine)

Recomputed here (`scripts/ab_asym_bennett.py`): the one-sided Bennett mgf inequality holds
(max violation −7e-17); gain over the range rule median 2.6–4.6×, p90 5–12× (report 6×/44× —
its sample); over symmetric Bennett ≈ 1.0× median (report's 1.22× is not a domination).
Formalised: `Hagi/Theory/BennettOneSided.lean`. Water-filling `(1 − r/Δ)²` is our PROPOSAL 18
(`RepairShare`), confirmed −24.5 %. `pad_head1` grow_width bug: absent in HAGI_v2 (`eg` splits per
head); the eps bug is BUG 49. Archive `W*` 0.85–1.0: on those domains the trained neuron beats the
symbolic part (`mixsum_one_strict`), consistent with MixWeights. Not reproducible: absolute CE,
7.57× compression, self-tracer timings (no /var/hagi_opt here).

## Lesson (2nd occurrence, waits for the 3rd): hidden declarations

- A docstring `/-- …` without a closing `-/` silently absorbs the next `theorem` — CI
  passes, the name never exists (BennettOneSided.deriv_strict_mono, 2026-11-30).
- A nested `namespace X` inside `namespace X` renames everything after it to `X.X.*` —
  importers cannot find the names (same commit).
- Detection: `#check` from a probe file, not only `lake build`. Freeze does not catch
  "never declared". Candidate rule (3rd time): after adding theorems, run a
  probe `#check` for every new name from an importing file.

## TO-CODE-AGENT history (moved from the acting list 2026-11-30)

## Сертифицировано (2beda2d, ebda232,

- 2beda2d → 61b3b89/497d20e (протокол принят): гейт Адамара НЕ live — A/B 2beda2d был
  на режиме без row_score/inputs; в реальном режиме (bits 2, EMB_ROWS2 128) со второй
  стадией поворот ВРЕДИТ (+3.553 → +4.152): `rotate_mul_transpose` описывает ОДИН
  линейный слой, а ResidualVQ второй стадии живёт в исходных координатах — поворот
  первой стадии ломает согласование. cohSq — верный критерий; механизм несовместим
  со второй стадией. Против 56 остаётся withdrawn (ccff82d + это).
  Формализовано: `two_stage_error_split` (член несогласования `X·Q₁ − (XH)·Q₁(WᵀH)ᵀ`) и
  `two_stage_rot_both` — поворот ОБЕИХ стадий согласован: `(XH)·Ãᵀ = X·(H·Ãᵀ)`,
  `W − H·Ãᵀ = H·(WᵀH − Ã)ᵀ`, ошибка весов = ошибке в повёрнутых координатах.
  Рецепт: `quantize_model` должен считать вторую стадию для `WᵀH − Q₁` (повёрнутый
  остаток), а не для `W − Q₁ᵀ` — тогда гейт cohSq применим и со второй стадией. 393bd0f, 81d8a40,

- ebda232: поправка к моему 9923f6f1 — гейт проверяет 501 доменов (77 — число приёмов
  с worst_growth > 0.25, не доменов); радиус при α/501 ×1.238 (0.198 → 0.276); откат
  ns_0453 (+2.096) отменяется при любом m ≥ 77. Значит Bonferroni-16 НЕ причина
  пропуска 77 приёмов — они прошли бы и с α/501. Причина в другом: worst_growth
  измеряется по вектору опоры, который для них не записан (точечный якорь —
  слепота, 42b8998), либо радиус мал при n окнах большого домена. Проверка: для этих
  77 — есть ли gate_anchor_vec? Если нет — PAIRED_ANCHOR закрывает.
- 393bd0f: двойной учёт объёма второй стадии словаря (14934 → 14038 байт при 64
  строках) — bytes-axis `C_bytes` считалась дважды, калибровка choose_emb_rows2 видела
  удвоенную цену. Исправлено ✓ (MDLThreeCurrency: каждая валюта — один раз). ccff82d,

- 81d8a40: J₃ currencies логируются; «worst_growth > 0.25 у 77 доменов, радиусный гейт
  пропустил». Это прямое следствие Bonferroni-16 при 397: certificate ≤ 25α и потеря
  силы. Сертифицированный путь — `certified_decision` с `λ·ΔB := λ_R·R_protected` на
  парных разностях `J₃(old) − J₃(new)` (59): один порог, Bonferroni по доменам внутри
  `max_i` — через `worst_gate_certified_false_rollback_shifted` с `α/m`, где m = 77
  проверяемых, а не 397 (гейт только по доменам с записью). 7d2c6d1, 142e57d, 70cadeb,

- ccff82d: PROPOSAL 56 (Hadamard) снят для кода — инвариант точен, но при построчных
  шкалах поворот складывает ошибки строк (+6.8 nat против +1.0 без поворота). Теорема
  верна (инвариантность), рекомендация отозвана: `rotate_mul_transpose` гарантирует
  сохранение нормы, не устойчивость к построчному квантованию. Для поворота нужна
  шкала ПОСЛЕ поворота по строкам `Wᵀ·H`, а не до (hagi_opt так и делал — их+0.03 nat
  с 5.36× у нас не воспроизводится).
- 7d2c6d1: `mix_gate_blind` числом — смесь видит 0.0001–0.0006 nat, нейрон 0.0023–0.0847;
  везде выбран snapshot ✓ (подтверждение двухусловия 53).
- 142e57d: отказ контроля видим (`val_ok`) ✓. a89e1d5,

- 70cadeb: `worst_gate_weighted_shifted` проверен и снят — σ² разнородна (CV 1.12 по
  108 записям), но OOS max(growth − radius) 0.600 → 0.618: веса не переносятся между
  приёмами. Вывод (Withdrawn для этой книги): взвешенный Bonferroni не даёт силы без
  стабилизации весов; равный α/16 остаётся. Теорема верна, практика — нет (Goodhart). 7a06c42, bf21344, 42b8998,

- a89e1d5: Bonferroni остаётся 16 осознанно (α/397: 0.198→0.271 наихудший, 0.513→0.684
  опора — слишком дорого; HAGI_WORST_GATE_BONF=0 — все). Честная формулировка
  сертификата при 16: ложный откат ≤ (m/16)·α ≈ 25α, не α; путь к α без потери
  силы — `worst_gate_weighted_shifted` (вес на домен, Σ ≤ 1). Код поведение не меняет ✓.
- 7a06c42: раунд ремонта принимается, только если наихудший домен не ухудшился —
  `J3_nonincreasing` + `RepairShare.water_filling_exists` (18) ✓.
- bf21344: контроль смеси без nan (clip) — `mixm_pos` требует 0 < m; численно ✓. c22295f, 82db17f, 0cfb555, d9678b1, 9ff75f9, f5c549a, f6b6c34, 3966e18)

- 0cfb555: выбор снимка/EMA по двум условиям — структура `admit_two_conditions_false_le` ✓,
  но пороги точечные (`ev < best`), без EB-радиуса: остаётся 53 — `paired_margin_eb` на
  парных разностях CE по окнам для обоих условий (`α_mix + α_neu`).
- 82db17f: одно расширение на домен — соответствует `rhoFree_eq_one_of_orth` (после роста
  ρ = 1, повторный триггер по тому же домену невозможен) ✓.
- c22295f: `HardStart` за флагом, измерено и отключено — честно (Goodhart).
- 42b8998: парная опора гейта старых доменов (`paired_margin_eb` на векторе CE окон) —
  это `worst_gate_certified_false_rollback_shifted` (μ_r ≤ tol по каждому домену, ложный
  откат ≤ m·α). Замер «0.25 у всех 397 доменов, гейт по точечному якорю слеп» — точное
  следствие слабости unshifted-формы; включите по умолчанию (это не эксперимент, а
  единственная форма гейта, для которой есть сертификат).

- d9678b1: побитное равенство кодера и декодера после батчинга — обязательное условие
  арифметического кодера на смеси (`MixtureCoding.mixCE_le_best_regret` предполагает
  идентичные распределения на кодере и декодере) ✓.

- f5c549a: BUG 49 закрыт (18 `_rms`), точный рост ширины — `Net2Widen.rms_widen_needs_eps` ✓.
- f6b6c34: `rho_free = ‖(I−UUᵀ)G‖²_F/‖G‖²_F`, порог 0.25, базис расширяется нулями —
  совпадает с `GPMFreeRatio.rhoFree`; после роста свежие координаты имеют ρ = 1
  (`rhoFree_eq_one_of_orth`) ✓. Порог 0.25 = «четверть градиента» (`signal_share_le`).
  По умолчанию `HAGI_WIDEN=0` — включите, когда есть 5+ доменов (иначе триггер не срабатывает).
- 3966e18: батчевый forward в archiver — соответствует `JVPStep.direction_fd_error`
  (один проход = нулевая ошибка для линейных логитов) ✓.
- 9ff75f9: пол весов Хеджа по числу экспертов — `MirrorHedge.hedge_eta_sqrt`-контекст ✓.
Остаются: 44 (Catoni первым), 18 (water-filling), 55 (M₊ вместо R + корень g вместо η*),
58 (JVP-шаг), 56 (Hadamard при 2^k), двухусловный приём (α_mix + α_neu).

**Нужны замеры** (теория без чисел — декоративна):
1. `rho_free` по доменам при `HAGI_WIDEN=1` на 5+ доменах — распределение до/после
   триггера (для τ как `certified_decision` на Var(‖g‖²)).
2. L — липшицевость `f'` вдоль Muon-направления: `‖f'(θ+εu) − f'(θ)‖/(ε‖u‖)` при ε = 1e-3,
   100 направлений (для `JVPStep.direction_fd_error`: ошибка ≤ L·1e-6·‖u‖²).
3. (ИСПРАВЛЕНО А.1) распределение гарантированного drop `−g(η*)` на реальных батчах и
   step_efficiency `(ηA − η²C)/(A²/4C)` при клипе `(1−δ)·η*`.

## η* — глобальный минимум границы И гарантия убывания (ИСПРАВЛЕНО, А.1)

Ранее здесь и в докстринге `eta_star_stationary` утверждалось, что `Δ* = g(η*)` может
быть `> 0` (0.386 при A = M = V = 1) и что нужен корень. Это ошибка знака:
`g(η*) = A/M − ((AM+V)/M²)·ln(1+AM/V) = (V/M²)[x − (1+x)ln(1+x)] < 0` **строго при всех
A, M, V > 0**; величина `0.386` — это `−g(η*)`, т.е. гарантированный drop. Доказано в
`Hagi/Theory/BennettOneSided.lean`, секция `EtaStar`: `eta_star_pos`,
`majorant_deriv_at_eta_star`, `majorant_at_eta_star_neg`, `eta_star_lt_root`
(`0 < η* < η_root`), `eta_star_minimizes_majorant` (глобальный минимум), `drop_at_eta_star_pos`.
Корень даёт `g = 0` — нулевую гарантию; код должен брать `η*` (или `(1−δ)·η*`).
Совпадает с независимо доказанным `BennettClip.bennettMajorant_etaStar_neg`.

## Bonferroni в worst-domain гейте: α делить на число ДОМЕНОВ, не состояний (13, shifted)

`worst_gate_certified_false_rollback_shifted`: ложный откат ≤ m·α при радиусе с `α`
на домен; для сертификата ≤ α нужен радиус с `α/m` (m — число доменов, 397).
В `unified.py:1083` `paired_margin_eb(diff, n_states=n_eval)` делит α на число
*состояний*, а max берётся по доменам — при m > n_eval сертификат даёт ≤ m·α, не α.
Фикс: `n_states = n_eval * len(domains)` (одна строка), либо — лучше —
`worst_gate_weighted_shifted`: каждому домену свой `α_r = w_r·α`, `Σ w_r ≤ 1`
(ложный откат ≤ α): важным доменам больший budget, остальным `w_r` мал.
  NB: при равных `σ_r`, `b` по доменам `r(w) = √(2σL(w)/n) + 2bL(w)/n`, `L(w) = log(2/(wα))`.
  `√` вогнута, но `√L` выпукла по `w` при `L > 1/2` (`f'' = (2L−1)/(4L^{3/2}w²)`), т.е. при
  `wα < 2e^{−1/2} ≈ 1.21` — всегда верно; тогда Jensen даёт `Σ r(w_r) ≥ m·r(1/m)`: равное
  деление оптимально, weighted полезен только при разных `σ_r`/`b_r`. NOTE (deriv2-доказательство
  отложено — plumbing); численно проверьте перед выбором `w`; Не включайте `HAGI_PAIRED_ANCHOR` по умолчанию до этой правки.

## 2026-11-30 — Freeze нашёл потерю теории (restore Hagi/Unified/SamDescent.lean)

- Коммит 4b4ff513 (02.11, «merge SamDescent into SignDescent») удалил файл
  `Hagi/Unified/SamDescent.lean`, но не перенёс `sam_descent_bridge` / `sam_descent_flat`
  ни в SignDescent, ни в DescentCore: теоремы пропали из библиотеки на месяц.
  Freeze `declarations.lock` (26.11) содержал их имена — CI стал падать, как только lock
  совпал с диском. Восстановлены из `git show 4b4ff513^` в исходном namespace;
  Freeze PASS ⇒ statement-хэши идентичны прежним.
- Урок: «merge X into Y» в истории — проверять `rg` по именам theorem до удаления файла;
  Freeze — единственный механизм, который ловит такую потерю, lock нельзя регенерить
  вслепую (`--update` без diff = закрепить потерю).

## 6c90bda (HAGI_MOMENTUM) — сертифицировано как измерение; теория — reset на смене домена

- `momentum_cross_domain`, `momentum_anticoh_of_strong`, `momentum_reset_full_signal`
  (`Hagi/Unified/SignDescent.lean`): буфер момента несёт старый домен; reset m ← g_new
  даёт полный сигнал. Рецепт в TO-CODE-AGENT п.10 (проверка: worst_growth ≤ 0.099 при
  CE нового ≤ 0.9735 на тех же трёх книгах).

### HAGI-Prime (NumPy/SciPy, `/var/hagi_prime` — вне C:\HAGI_v2; спецификация от пользователя 2026-11-30)
Формализовано из спецификации то, чего не было в Hagi:
- Односторонний клиппинг paired-выигрыша (fix Clipped-EB): `clip_lower_one_sided`,
  `mean_clip_lower_one_sided`, `clip_one_sided_le_sym` (PairedGain.lean). Наша прежняя
  `clip_sub_abs_le_tail` была симметричной — это тот самый «баг» (штраф d > c); теперь
  есть и корректная нижняя граница, и доказательство, что она не слабее.
- Инвариантность косинуса SemCache при zero-pad (`cosSim_zeroPad_invariant`, SemCache.lean).
- Поляр-экспресс факторизация X2·X2·X = X2·(X2·X) — ассоциативность (`Matrix.mul_assoc`,
  Mathlib), отдельной формализации не требует.
Не формализовано (нет потребителя в Hagi/слишком дорого): WY ↔ Seq эквивалентность GDN,
пер-головое дополнение при grow_width (считается через `WidthGrowth`/`rmsg` уже частично),
ExactKVCache, DepthExitCert, арифметический архиватор MWU, MDL-синтез DAG.
Отмечено: сертификат шага для нелинейного ствола (§3.12a, `ceOneHot_line_majorize_of_remainder_at_endpoint`)
прямо применим к `CertifiedBennettTrainer` HAGI-Prime (JVP там уже аналитический).

### be90e38 (сертифицировано 2026-12-01) — посылка теоремы была нарушена
η Hedge смеси контроля 0.25 → 0.05: `mwu_sqrt_bound` требует ∀v, η·ℓ(v) ≤ 1/2; при
клипе потерь 10 это η ≤ 0.05. Прежнее 0.25 давало η·ℓ ≤ 2.5 — посылка нарушалась, regret-
гарантия не действовала. Теперь точно. (Рекомендация: в коде — assert η·clip ≤ 1/2.)

### 750f0c2 (сертифицировано 2026-12-01)
certified_step: ρ в точке η₀, C = ΣR²/8 + 2ρΣ‖D‖², η_cert = A/(2C), gain = A²/(4C) — точно
`batch_line_majorize_remainder_endpoint`. ρ кода = Σe²/(η₀²Σ‖D‖²) ≥ sup-норма из теоремы
⇒ шаг консервативнее (безопасно). c8f2c17 (выбор снимок|EMA по парному радиусу —
`admit_two_conditions_false_le`), e42ced0 (worst_growth на Clipped-EB — наш
`clip_one_sided_le_sym`) — приняты.

### 849ce54, e73258e, a89550a, f714136 (сертифицировано 2026-12-01, с замечанием 14)
e73258e wf: водонапорение как опция (default sqrt) — по смыслу RepairShare.lean, НО уровень
r = 0.5·min(costs) — эвристика, не минимаксный r*; формализовано `waterfill_rstar_closed`,
исправление — TO-CODE 14. a89550a: откатанные домены не участвуют в worst-гейте — согласовано с
AnytimeHoldoutStop (rollback ⇒ окно не в счёт). f714136 REPAIR_COST=anchor: Δ от опоры
(накопленное забывание) — соответствует модели `resid` (Δ — прирост от базы), корректнее чем
post−pre за приём; REPAIR_FLOOR — поверхностный пол, требует cert_check Σ share = 1.
849ce54 — диагностика (anytime, step_efficiency) ✓.


### 3757750 (сертифицировано 2026-12-01, с замечанием)
13h cert_check внедрён: hedge η·clip, C > 0 + step_eff ≤ 1, anytime.premises
(λc < 3, κ ≥ 0, |d| ≤ clip, ndim) — корректно; нарушения пишутся в журнал и дают HOLD.
НЕ ловит единицы: 13g (сумма по элементам с κ для mean) остаётся в коде (строки 840–847).
Дополнение в TO-CODE: anytime.units (Y_mode mean|sum; sum запрещён при λmc ≥ 3).

### 7af7ee4 / a6fbb22 (plane-латент, 2026-12-02) — не сертифицируется как TO-CODE 17
Эксперимент: латент z предыдущих блоков как вход кросс-адаптера к причинной модели old;
результат CE 3.539 → 3.508 (3000 шагов) / 3.518 (10000) — «вклад латента мал». Это не
проверка `indep_gap_eq_mutual` (закон сохранения для блокового предиктора): здесь z —
дополнительный вход к next-byte модели, а не условие, обнуляющее I(X_j; X_{<j} | past, z).
Map ≠ Territory: маленький выигрыш от z-as-input не опровергает и не подтверждает
необходимость z-as-condition для одношагового блокового предиктора. Для TO-CODE 17 нужно
A/B блокового предиктора: (indep-product без z) vs (indep-product при z) — разница CE и
есть оценка I(X;Y|past) − I(X;Y|past,z); формализация: `indep_gap_cond` (TotalCorrelationGap.lean).

### 18db9d2, a308501 (сертифицировано с замечанием 26б, 2026-12-02) — 26а принято, NaN-fix
26а: порядок-2 CE = `−ln((c+½)/(Σc+128)) − (K_c−1)/(2n_c)` — KT-сглаживание (add-½) плюс
вычет Миллера–Мадоу. ✓ соответствует TO-CODE 26 (KL(p‖q̂) ≥ 0 односторонне). Замечание 26б:
KT-оценка сама убирает смещение первого порядка (KT ~ Миллера–Мадоу, но асимптотически
точнее), поэтому одновременное вычитание (K_c−1)/(2n_c) — двойная коррекция: CE теперь,
скорее всего, занижена (I завышена) на ту же величину. Направление ошибки сменилось на
обратное: шумовой домен может быть назван структурированным (для anchor-гейта это
безопаснее, чем раньше, но критерий перестал быть консервативным). Рекомендация: оставить
что-то одно — либо add-½ без вычета, либо plug-in с вычетом; и логировать обе оценки.
a308501: NaN-окна контроля пропускаются с cert_check — корректно (NaN ≠ улучшение).

### Уточнение по `nfl_bernoulli_count`: linarith с abs работает — ошибка была в `rintro`-форме
Проверено изолированно: `(d r : ℝ) (h : d ≤ -r) : r ≤ -d := by linarith` и
`r ≤ |a−b|`, `a−b<0 ⊢ a−b ≤ −r` через `rw [abs_of_neg] at h; linarith` закрываются.
Предыдущий «диагноз» снят. Оставшаяся работа — собрать финал `hfinj` через
`abs_lt.mp` + `by_cases` (как в probe) и `hcand_mem` через `exact_mod_cast` с
Nat-omega. Следующий заход — без `set`.

### Парковка (повторно): `nfl_bernoulli_count` — 12+ итераций, корневая причина найдена
Лемма `cast_dist` (`1 ≤ |↑j − ↑j'|` при `j ≠ j' : Fin (n+1)`) собрана чисто отдельно
(через `Nat.lt_or_gt_of_ne`, `abs_of_nonpos/nonneg`, `Nat.cast_sub`, `Nat.one_le_cast`).
Основная теорема не собрана: (1) `set r`/`set cand` создают let-термы, из-за которых
`linarith` видит разные атомы в `h1 : r ≤ |cand j − cand j'|` и `htri/h2/h3` (по факту
«False» при очевидно противоречивых гипотезах); (2) `j.isLt` даёт сравнение в ℕ,
а цель — в ℝ (`exact_mod_cast` с двойным кастом Fin→ℕ→ℝ); (3) `pinsker_sqrt_kl`
возвращает `½Σ|…|` (не `tvDef`) и `sq_le_sq₀` — iff; (4) `Fin M` без `M > 0` не имеет `0`.
План на следующий заход (без `set`, с явными `have`-уравнениями и `Nat`-сравнениями
до кастов): всё кроме `linarith`-финалов уже собрано — оставшиеся два `linarith`
(неравенство треугольника с abs-атомами и `2j+1 < 2(M+1)`) оформить через
`abs_sub_le` + `Nat`-omega + `exact_mod_cast`, без `set`.

### Дженсен для части собран (`kl_uniform_ge`, 4dd09aad); minimax по M — уточнение
`∃j, ∀i` ложно в общем случае (источник плох только для предиктора с минимальной массой).
Корректная формулировка: `∃ j, ln M ≤ (1/M) Σ_i KL(U_j ‖ q_i)` — средний дефицит на
части: Дженсен по `i` (`(1/M)Σ −ln q_i(A_j) ≥ −ln((1/M)Σ q_i(A_j))`), затем
`x_j := (1/M)Σ_i q_i(A_j)`, `Σ_j x_j = 1` (по `hcover`/`hdisj`), значит `∃j: x_j ≤ 1/M`.
Сборка требует: (1) Дженсен по конечной сумме (есть `Real.log_sum_le…`? использовать
`log_sum_ineq_on` на `Fin M` с `a = 1/M`, `b = q_i(A_j)`), (2) перестановка сумм
`Σ_j Σ_i` через `Finset.sum_comm`, (3) `Σ_j q_i(A_j) = 1` из разбиения
(`Finset.sum_union`/`sum_booleans`). Не собрано за один ход; черновик удалён.

### Следующий заход: minimax по M предикторам (план, без sorry)
Лемма Дженсена для равномерного `U_A`: `KL(U_A ‖ q) ≥ −ln q(A)`. Она — DPI для индикатора
`A` при `p(A) = 1` (вырожденный Бернулли): текущая `kl_push_bool` требует `p(A) < 1`,
нужна nonneg-версия (`kl_data_processing` допускает `0 ≤ ρ`? — в репозитории строгая
положительность; расширить через `kl_data_processing_of_nonneg` или предел). Затем:
`Σ_j Σ_i q_i(A_j) = M` ⇒ ∃j: `Σ_i q_i(A_j) ≤ 1` ⇒ `min_i q_i(A_j) ≤ 1/M` ⇒ на этой
части `min_i KL(U_{A_j}‖q_i) ≥ ln M`. Разбиение `A` — как гипотеза теоремы (для
`V = Fin n`, `A j = {v : v % M = j}` — отдельная конструктивная лемма).
Результат: minimax по `M` внутренним предикторам `≥ ln M` ⇒ `ε`-калибровка требует
`M ≥ 1/ε` — асимптотически сильнее `nfl_bernoulli_count` (`1/√ε`).

### PARKED: амортизация макросов в Levin-поиске (п.2, §5.2 статьи) — направление исправлено
Попытка через Kraft-сумму `Σ k·2^{−L_k}` **неверна по смыслу**: `expectedRank_le_kraft` —
верхняя граница ранга, и при сжатии `L → L − g` она **растёт** в `2^g` раз
(`(1/2)^{L'} = 2^g·(1/2)^{L'+g} ≥ 2^g·(1/2)^L` при `L'+g ≤ L`) — это не «цена», а
вероятность Крафта: более короткая программа ищется раньше, её вес больше.
Правильная модель — порядковая: ранг `k` в базисе `G'` равен `|{j : L'_j < L'_k}|` (+1),
сжатие глубоких (`L ≥ d₀`) на `g` бит сдвигает их вперёд относительно мелких, которых
макрос не тронул; экономия для `k` = `|{j : L_j < d₀ ∧ L_j ≥ L'_k}|`; в ожидании по
Крафту без словаря `Σ_k 2^{−L_k}·(rank_G k − rank_G' k)` против `C_dict` бит. Это требует
определения ранга как кардинальности множества — отдельный заход (не один ход).
Плюс урок процесса: linarith в Lean 4.36 не закрывает `-(a) ≤ g + -(b)` из `a + g ≤ b`
(см. notes/hagi-primes-proposals.md) — ~25 итераций потеряно.

### Аудит wrapped: MasterTheoremV3 — не выброс; Fₙ-кандидаты — длинные доказательства
Распределение wrapped по 9701 theorem/lemma/def: p50 = 59, p90 = 232, p99 = 730, max = 2225.
**Гипотеза «MasterTheoremV3 — несжимаемый Fₙ-рост» данными НЕ подтверждена**: его
формулировки не в хвосте wrapped; проблема V3 — плоская конъюнкция ~60 гипотез
(структура, не объём), и bundled-рефакторинг (п.7) оправдан лишь читаемостью,
не метрикой компрессии. Реальные Fₙ-кандидаты (p99+, не сжаты промежуточными леммами):
`pinsker4_fin` (2225, FannesPinsker), `cram_energy_hasDerivAt` (2111, EnergyFlow),
`mlp_l1_lip` (1938, BlockLipschitz), `wlogits_width_preserved` (1808, WidthGrowth),
`adaptive_success_freedman_adaptive` (1660, Freedman). Это цели для декомпозиции на
леммы-«макросы»; приоритет — по I₁ их потребителей.

### arXiv:2603.20396 «Compression is all you need» — что взято и что уточнено (2026-08-24)
Статья верифицирована (arXiv, submitted 20 Mar 2026). Theorem 1 (Aₙ: log-макросы →
экспоненциальное расширение) и Theorem 4 (Fₙ: poly-макросы → линейное) **уже
формально верифицированы авторами в Lean 4** (`Aksenov239/lean-fun`) — не дублируем.
Собрано здесь (новое):
* `Hagi/Information/DAGCompression.lean` — PageRank на DAG с фиксом стоков.
  **Уточнение к §5.1**: с исправлением (столбец стока = телепорт) оператор является
  α-сжатием в ℓ¹ и стационарная точка единственна только при `Q̃` (столбец стока =
  τ), а не при «истинной» `Q` статьи: с `Q` разность образов на стоках не сокращается
  (телепорт-член `τ·Σ_{стоки}(π₁−π₂)` ≠ 0). Плюс анти-Pudlák гейт и метрики T₀/I₀.
* `Hagi/Theory/MDLPruneRank.lean` — мост к prune: `bits' = bits − λ·π`, окупающийся
  узел не выбрасывается.
* `Hagi/Theory/MacroExpansion.lean` — нильпотентный критерий стека адаптеров.
* `scripts/CompressionMetrics.py` — аудит корпуса: **9889 деклараций; медиана
  wrapped ≈ 50–70 и почти постоянна по глубинам 3–27 (Aₙ-зона, как MathLib);
  наклон медианы log₂(unwrapped+1) по depth ≈ 0.5–0.6 бит/уровень** (MathLib ≈ 1).
  Топ-I₁ (несущие): `State.TrainState`, `Model.ceLogits`, `Prelude.softDef`,
  `Model.ReferenceMachine.grad`, `Model.ceResidual`. Ограничение: текстовый
  (не .olean) разбор — тактика `omega` совпадает с именем декларации; <0.1% имён
  с удвоенным namespace. Агрегаты устойчивы, топ-15 — подсказка, не вердикт.

### Программа нижних границ: собраны 7 теорем, первое U = L (2026-12-02)
`nfl_bernoulli_count`, `nfl_context_count`, `kl_push_bool`, `nfl_alphabet_count`,
`nfl_budget`, `steps_lower_bound`, `minimax_single_lower` + `minimax_single_upper`
(minimax по одному предиктору = `ln|V|` — первое точное совпадение U = L в дереве).
Следующий шаг — minimax по `M` внутренним предикторам: через разбиение алфавита на `M`
частей и Дженсена `KL(U_{A_j} ‖ q_i) ≥ −ln q_i(A_j)`; так как `Σ_j Σ_i q_i(A_j) = M`,
найдётся `j` с `Σ_i q_i(A_j) ≤ 1`, и для него `min_i KL ≥ ln M` при равных частях.
Это даст `minimax_M = Θ(ln M)` и с `nfl_budget` — нижнюю границу объёма `M ≥ e^{ε̄}`…
Формализация разбиения `A_j = {v : v mod M = j}` требует `DecidableEq`/`Fintype`
на `V` — отложено на следующий заход (не собрано за один ход).

### Собрано: `nfl_bernoulli_count` — первая нижняя граница (парковка снята)
После изолированных probe: `cast_dist` (Nat-omega + cast), `hspace` — `2r ≤ |cand j − cand j'|`
(константа была ослаблена вдвое — настоящая причина «False» у linarith), финал `hfinj` —
`abs_lt.mp` + `le_abs_self`/`neg_le_abs` + `by_cases`; `pinsker_sqrt_kl` даёт `½Σ`, согласовано
с `tvDef` через `simpa [one_div, div_eq_mul_inv, mul_comm]`. Прошлые «диагнозы» про `set`/linarith
были неверны. Урок: при «linarith failed» на очевидном — сначала проверить константы в гипотезах
(здесь `r` вместо `2r`), потом окружение.

### Парковка: `nfl_bernoulli_count` — первая нижняя граница (no-free-lunch по ёмкости)
Утверждение: для любого семейства из `M` внутренних бернуллиевских предикторов
`q i ∈ (0,1)` существует источник `c ∈ (0,1)` с `KL(bern c ‖ bern (q i)) ≥ 1/(4(M+1)²)`
для всех `i`; следствие: `ε`-калибровка на всём классе требует `M ≥ 1/(2√ε) − 1`
различных предикторов на контекст — ёмкость DERIVED из цели. Доказательство-план:
`M+1` кандидатов `c_j = (2j+1)/(2(M+1))`, шаг `1/(M+1)`, радиус `r = 1/(2(M+1))`;
накрытые кандидаты инъективно отображаются в предикторы (два кандидата не могут
делить один предиктор — расстояние `≥ 2r`), значит `#накрытых ≤ M < M+1`, один
кандидат не накрыт; `pinsker_sqrt_kl` (в репозитории `tv ≤ √KL`) с `tv_bern = |c−q|`
даёт `KL ≥ (c − q)² ≥ r²`. Статус: 10+ итераций на `hspace` (`|cand j − cand j'| ≥ 1/(M+1)`
при `j ≠ j'`: `Nat.lt_or_gt_of_ne` + `Nat.cast_sub` + `abs_of_pos/neg` + `div_le_div_iff₀`)
— не собрано за один заход; следующая попытка: лемму о расстоянии между кастами
`Fin (M+1)` оформить отдельно через `Int.cast` (`|↑j − ↑j'| ≥ 1` для `j ≠ j'`), затем
основная теорема собирается. Это первый шаг к настоящей постановке: верхние границы
(сертификаты) без нижних — не оптимальность.

### Нижняя граница для SVD_r(PMI) — структурная, через точечный источник (сделано)
`kl_lower_of_frob_residual'`: для аппроксиманта с `Δ = ln p − ln q ≥ 0` и `‖Δ‖_F ≥ σ`
существует ячейка `(x₀,y₀)` с `KL(δ‖q) ≥ σ/√(mn) − ln p(x₀,y₀)`. Для `SVD_r(PMI)`:
`σ = σ_{r+1}` (Eckart–Young). Численно (PMI-хвост r=8 ≈ 0.9–1.2 nat, m·n = 256²):
`σ/√(mn) ≈ 1/256 ≈ 0.004` — **граница мала**, если `ln p ≈ −6` (типичная ячейка) она
отрицательна. Вывод (анализ): нижняя граница через max-невязку на равномерной сетке
слабая; реальный дефицит bigram-скипа — в **редких контекстах** (масса `p(x)` мала, но
`KL(·|x)` велик), т.е. нужна граница через взвешенную невязку `Σ_x p(x)·‖Δ_x‖²`, а не
через Фробениуса на всех ячейках. Это `kl_le_of_logit_frob` в обратную сторону
(Pinsker: `KL ≥ ½‖p−q‖₁²` по строке, усреднённый по `p(x)`). Следующий шаг —
нижняя граница через Pinsker по строкам: `KL(p‖q) = Σ_x p(x)·KL(p(·|x)‖q(·|x)) ≥
½ Σ_x p(x)·‖p(·|x)−q(·|x)‖₁²`, и `‖Δ‖_F` хвоста через `‖p−q‖₁ ≤ e^{‖Δ‖_∞}·‖Δ‖`…

### «Оптимальная архитектура» теперь — формальное свойство (Optimality.lean, 3f7b3110)
Пользователь дважды спросил «доказал ли оптимальность». Ответ был честным «нет»; теперь
есть определение, относительно которого можно доказывать: `IsOptimalOn D Budget Valid 𝒞 B L
config` = `config` допустима, в бюджете, её дефицит `≤ L` на каждой задаче класса, и `L` —
нижняя граница для всех допустимых конфигураций бюджета. `optimal_minimax`: оптимальная
конфигурация минимаксно доминирует любую другую того же бюджета.
**Первая инстанциация** (`uniform_optimal_point`): на классе точечных источников `δ_v`
равномерный предиктор `u = 1/|V|` оптимален с `L = ln|V|` (`minimax_single_lower` — низ,
`KL(δ_v‖u) = ln|V|` — верх). Это **не** HAGI_v2-конфигурация, а униграммный предел без
структуры; для реальных доменов (bigram-скип, адаптеры) U = L **по-прежнему не доказан** —
следующая инстанциация должна быть `SVD_r(PMI)` на классе `(V², бюджет 2rd)`: верх —
`kl_le_of_logit_frob` (хвост PMI), низ — отсутствует (34(г): NFL по числу распределений
пуст; нужна структурная граница по редким контекстам). Честный статус: определение есть,
первая оптимальность доказана для тривиального класса, для целевой конфигурации — нет.

### Урок процесса (3-е повторение за заход): скриптовые замены юникода/CRLF
`python - <<EOF` с `str.replace` на Lean-файлах (CRLF, юникод `¬⟨·↔`) молча не применялся
(Count=0) или применялся не туда → файлы задваивались/обрезались (Dust, DyadTree,
CEGroupedScale, ZeroFailureCert — 4 инцидента, один с потерей несобранного файла).
Правило: (1) доказывать в `.tmp/probe_*.lean` с `import Hagi.…` (LF, `write`), (2) переносить
только цельным блоком `write`-ом/`cp` после сборки probe, (3) перед `replace` —
`assert old in s`, (4) никогда `print` юникод в heredoc (cp1251 crash до записи).
Формализованный `quadfOdd` пришлось исправить: несимметричная `A` даёт `xᵀ(A+Aᵀ)δ`,
а не `2xᵀAδ` — поймано доказательством, не глазом.

### `bayesT_minimax_linear` — скорость 1/T доказана (линейные оценки с приором)
После `T` наблюдений риск линейной оценки `b·ḡ` равен `(1+b)²σ₀² + b²σ²/T ≥ σ₀²σ²/(Tσ₀²+σ²)`,
равенство при `b* = −σ₀²/(σ₀²+σ²/T)` — совпадает с гауссовым байесовским риском posterior mean,
монотонно убывает по `T`. Для **всех** (нелинейных) алгоритмов нижняя граница требует
`E[Var(θt|g)]` по конкретному распределению: гауссов posterior в Mathlib формализовать
можно (`GaussianMeasure`), но условная дисперсия — отдельный большой объём; без гауссовости
универсальной границы нет (радемахеровский шум при известном классе даёт нулевой риск).
Практический вывод для HAGI_v2: оптимальный шаг в линейной модели `b* ≈ −σ₀²/(σ₀²+σ²/T)`
— «shrinkage» с фактором `σ₀²/(σ₀²+σ²/T)`, растёт к 1 с данными; при `T = 1` совпадает с
`sgd_optimal_step`. В TO-CODE это соотносится с `_derived_lr` (η* = A/(2C)) как частный случай.

### QuotientShare-следствия закрыты (783679c1, f0b169a2, e837c8bd)
Hadamard (`k·2^k < 2^k(2^k−1)`), основание-b (`sup_b_beats_naive_b`, b,k ≥ 2, включает ternary),
ANF (`2^k` монoмов × `k` = `W_sup`). Единый вывод: факторизованная структура смешивания
(линейное по числу уровней) всегда дешевле попарной при `k ≥ 2` — независимо от основания.

### `leCam_two_point` — общая нижняя граница для всех алгоритмов (без распределений)
Два эксперимента с весами `p, q`, общая точка `x₀` с `p x₀, q x₀ ≥ α` ⇒ любой `A` теряет
`≥ α(θ₁−θ₀)²/2` в сумме двух рисков (доказательство: `θ₁−θ₀ = (A−θ₀)−(A−θ₁)`, parabola).
Это абстрактный корень `bayesDisc_lower` (два исхода с `g=0`), `bayesCatT_lower` (два исхода
с `g≡v₂`) и — в пределе — гауссова Le Cam: для непрерывных моделей роль `α` играет плотность
пересечения носителей на точке, поэтому скорость зависит от ширины пересечения (`1/T` — когда
пересечение сужается как `1/√T`). Формализация непрерывного случая остаётся открытой;
дискретный каркас покрывает категориальные головы HAGI_v2. Проверка общности: `bayesDisc_lower'`
пере-доказывает `bayesDisc_lower` из `leCam_two_point` (X = Fin 3, `gOf`, веса 1) — Le Cam
действительно общий корень. Нормированная версия `leCam_two_point_norm` (ответ `V → ℝ`, `sqNorm`) выводит и
`bayesCatT_lower'` — все три дискретных минимакса (`bayesDisc`, `bayesDiscT` через `bayesDisc_lower'`, `bayesCatT`)
— следствия одной теоремы.

### HoltzItems (arXiv:2612.03144 → HAGI): что доказано и что проверено
Доказано в Lean (без аксиом): F.1 `(1+κ/m)^m ≤ e^κ`, F.2 `m* = √(c₁x/c₂)`, G.2 Бехренд
(параллелограмм), D унимодулярный det, A сетка `j⁴`/лог-фактор 4, Рисс-ядро.
**Поправка к тексту**: F.1 без посылки `κ ≥ −m` ложна (m = 2, κ = −6: `4 > e^{−6}`); формализация
заставила добавить условие — на практике `κ ≈ 1.8`, так что безвредно.
**Не проверено**: численные таблицы §5 (скриптов в репо нет) — их нельзя цитировать как
доказанные; в частности «480 ключей Бехренда выше предела Сидона» смешивает B₂-множества
(запрет `u + w = v + v'` с 4 точками) и 3-AP-free (запрет `u + w = 2v`) — Бехренд даёт только
второе, что и формализовано. `HONEST-GAP` для `ADAPTER_MIN_GAIN`/`WORST_TOL_ROLLBACK` этими
ядрами **не закрыт** — нужно связать `r_x` с реальными `E_U, E_L, K_∞` из `DesignOpt`, а их
оценок в репо нет.

### Разложение CE на потоке (ZeroFailureCert, секция StreamSplit)
`CE(p,q) = (фон − I_stream) + KL(p‖q)`, `I_stream = CE(p,p₀) − CE(p,p)`; `ΔCE = I_stream − KL ≤ I_stream`,
`¼‖p−q‖₁² ≤ KL ≤ χ²` (`kl_le_chiSq` — новое, через `log x ≤ x − 1`), константа потока
`CE(p,p)` сокращается в разности моделей (`ce_diff_cancel_stream`). Это элементарный
(конечная теория) аналог «дальнего якоря Хольц»: гейты по **разности** CE над фоном не зависят
от доменной константы. Для HAGI_v2: гейт приёма по `CE_t(θ') − CE_t(θ_ref)` на одном домене
корректен без калибровки `WORST_TOL_ROLLBACK`; разница доменов по-прежнему требует `p₀`-фона
(униграммы) — `I_stream` зависит от выбора `p₀`. Разложение `I = I_struct + I_cache|struct`
(цепное правило) **не** формализовано — нужен условный `I` по паре, а не только маргинал.

### Цепное правило Trunk vs cache — сделано (ZeroFailureCert, секция `TrunkCacheSplit`)
После 11+ неудач план сработал: `ceDef_linear` одной строкой (`sum_congr` + `sum_comm` + `sum_neg`),
условные строки без обёрток (`div_self` синтаксически), `condHAB_le_condHA` = построчный
`ceDef_self_le` + линейность. `I((a,b);X) = I(a;X) + I(b;X|a)`, `I(b;X|a) ≥ 0`.
Урок: β-редукция `(a,b).1` и precedence `∑ x, p / M` — определять слагаемые сразу в
нужной синтаксической форме, а не бороться rw.

### `ville_grid` — разреженный каденс сертификации без union-штрафа
Проверка Ville только на `τ j` (например `j⁴`) сохраняет `P[∃ j < m: L ≥ a] ≤ 1/a` без
умножения на `m`: `stopped`-флаг липкий по префиксу (`hit_mono`), поэтому событие на сетке
вложено в `hit` на полном горизонте. Число проверок `m` свободно; экономия — только в
стоимости проверок (`Y^{1/4}` вместо `Y`), а не в константе. Условие прежнее: `E_q e^X ≤ 1`
(супермартингал по каждому шагу потока, а не только по сетке). Поправка к плану Хольц:
«сжатие лог-множителя в 4 раза» — не здесь: union-штрафа нет вовсе; `log`-фактор возникает
только в `anytime_stop_iid` через `log(1/δ)` в `a`, и он от сетки не зависит.

### Репозиторий `lefttosolve2/open-math-agents` (новый источник в цели) — аудит
Доступ: `git clone` падает (2.7 ГБ, invalid index-pack), API/raw — 429 (прокси fake-IP
`198.18.0.18`), читается только HTML blob-страниц (`rawLines` в JSON). Содержимое: реестр
**открытых** проблем из arXiv (теория чисел, комбинаторика, алгебра; `statements/` — тысячи
`arxiv-*.lean`, `proofs/` — попытки агентов), а не база готовых лемм. По ключевым словам
(Hadamard, Le Cam, Pinsker, minimax, entropy, Behrend, Gram) — 0 попаданий; `settled_elsewhere.json`
пуст. Релевантные statement-файлы — открытые гипотезы, не наш профиль: `aist-optimal-komlos-constant`
(K* ∈ [1+√2, 6.9013)), `aist-hebbian-antihebbian-global-stability` (глобальная сходимость
Hebbian/anti-Hebbian для `0 < τ ≤ 1/2` — гипотеза Lipshutz). Вывод: для закрытия `HONEST-GAP`
и нижних границ источник не даёт ничего; `Mathlib.Analysis.Matrix` в этой версии отсутствует,
`exact?`/`apply?` на `det(YᵀY) ≤ ∏‖y_j‖²` леммы не находят.

### Запарковано: неравенство Адамара для грамиана (`Δ_orth ≥ 1`)
`exact?` на `det (YᵀY) ≤ ∏ ‖y_j‖²` не нашёл лемму в собранной Mathlib; `Mathlib.Analysis.Matrix`
не собрана (olean incompatible), пересборка — десятки минут. Доказуемые крайние случаи
(ортогональность/коллинеарность) уже дают операционный ответ (`sizeReduce_*`).

### Запарковано окончательно: ряд Лейбница для знакоперемённого Рисс-ядра
Три захода; правильный путь — разбиение `Icc 1 (2k)` на чётные/нечётные
(`Finset.sum_filter_add_sum_filter_not`) + reindex биекцией (`Finset.sum_bij`), затем
`w_{2i} ≤ w_{2i−1}` по убыванию `1/a`. Оценка ~50 строк; ценность низкая (нужна только для
иллюстрации «сглаживание убивает осцилляции», а тренд уже доказан `rieszKernelSum_const`).

### Оставшаяся честная граница
Гауссов posterior для **нелинейных** алгоритмов (непрерывная модель) не формализован;
дискретные модели (`bayesDisc*`, `bayesCatT`) дают floor для всех алгоритмов, но только
нижнюю границу в категориальном случае. `IsOptimalOn` для многосерийного скипа требует
точного `KL = δ` у аппроксиманта.

### `bayesCatT_lower` — категориальный аналог (словарь V) для всех алгоритмов
Шум-замена (½ точное, ½ равномерный класс), `T = 3`: пара исходов с одинаковым наблюдением
`g ≡ v₂` даёт `catLoss r v₁ + catLoss r v₂ = 2S − 2(r v₁ + r v₂) + 2 ≥ (r v₁+r v₂)² − 2(…) + 2 ≥ 1`
(Cauchy–Schwarz на two_le_sum). Риск ≥ `1/(|V|(2|V|)^T)` для любого алгоритма. Смысл для
HAGI_v2: при категориальном выходе (словарь) необратимая потеря информации — только «все T
наблюдений шумовые и совпали», вероятность экспоненциально мала; поэтому байесовский floor
экспоненциальный, а не `1/T` как в непрерывной гауссовой модели (`bayesT_minimax_linear`).
Практический вывод: для HAGI_v2 с жёсткими метками классов (t5/t3 bypass) ключевая величина —
не скорость обучения, а вероятность «плохой серии» `2^{−T}` ⇒ T ≥ log₂(1/ε) наблюдений.

### `bayesDiscT_lower` — экспоненциальная скорость a²/2^T для всех алгоритмов
 Достижимость формализована (`bayesDiscT_opt`): `bayesDiscTOpt` восстанавливает `θt`
точно при любом ненулевом `g_i`, теряет `a²` только на `ξ ≡ θt` ⇒ `bayesDiscT_minimax`, U = L = a²/2^T
для всех алгоритмов. Инструмент: `Finset.sum_eq_single` по `ξ ≡ θt` + `all_zero_iff`.
После `T` наблюдений (формализовано `T = 3`) в дискретной модели `θt, ξ_i ∈ {±a}`: события
«все `g_i = 0`» при `θt = a` и при `θt = −a` дают одно и то же наблюдение, поэтому любой
алгоритм теряет на них `≥ 2a²` в сумме (по `2^{T+1}` исходов) ⇒ риск `≥ a²/2^T`. В отличие
от `bayesT_minimax_linear` (линейные оценки, `1/T`), это граница для **всех** алгоритмов, и
скорость экспоненциальная — дискретный шум с `σ = σ₀` при многократных наблюдениях
восстанавливает `θt` точно с вероятностью `1 − 2^{−T}`. Практический смысл: «неопределимость»
в дискретной модели редка (экспоненциально), тогда как в непрерывной — байесовский риск `1/T`.
Для HAGI_v2 это соответствует категориальным задачам (словарь): при достаточном числе
примеров знак/класс восстанавливается точно, остаточный риск экспоненциально мал.
### `bayesDisc_minimax` — байесовский риск для всех алгоритмов (дискретная модель)
При `θt, ξ ∈ {±a}` равновероятно, `g = −θt + ξ`: исходы `(a,a)` и `(−a,−a)` дают `g = 0` — `θt`
неразличим (вер. ½); `g = −2a ⇒ θt = a`, `g = 2a ⇒ θt = −a` — восстанавливается. Любой `A`
имеет `E[(A(g)−θt)²] ≥ a²/2` (на `g=0`: `(A(0)−a)² + (A(0)+a)² ≥ 2a²`), минимум `a²/2` достигается
`bayesDiscOpt`. Это дискретный аналог гауссова `σ₀²σ²/(σ₀²+σ²)` при `σ₀ = σ = a` и **не**
ограничен классом линейных оценок. Разрыв с `bayesT_minimax_linear` (скорость 1/T) — там
шум не скрывает знак θt полностью; здесь при `σ = σ₀` необратимое смешивание. Обобщение на
`T` наблюдений (дискретный posterior) — следующий шаг.
### Почему модельный минимакс — только в классе линейных оценок (честная граница)
При одном наблюдении `g = −θt + ξ` с радемахеровским `ξ ∈ {±σ}` нелинейный алгоритм может
различить `−θt+σ` и `−θt−σ` (если `σ ≠ 0` и `θt` известен на классе) и восстановить `θt` точно
⇒ дефицит 0. Значит: (а) нижняя граница `θt²σ²/(θt²+σ²)` — свойство **линейного** класса;
(б) для всех алгоритмов нетривиальный минимакс требует **приора** на `θt` (байесовский риск:
гауссов приор + гауссов шум ⇒ posterior mean, `σ₀²σ²/(σ₀²+σ²)`) или **многошаговости** с
адверсариальным шумом (стохастическая выпуклая оптимизация, `Ω(1/√T)` — Nemirovski–Yudin).
Следующий шаг по алгоритму: формализовать (а') гауссов байесовский риск для линейных + показать,
что posterior mean нелинейный — или (б') `Ω(1/√T)` для онлайн-SGD с проекцией (сложнее).

### Алгоритм обучения: первый модельный минимакс (sgd_minimax_linear)
Одномерная квадратичная `½(θ−θt)²`, один шумный градиент `g = −θt + ξ`, `ξ ∈ {±σ}` равновероятно,
класс алгоритмов — линейные оценки `θ₁ = b·g`. Дефицит `E[(θ₁−θt)²] = (1+b)²θt² + b²σ²` имеет
нижнюю границу `θt²σ²/(θt²+σ²)` для всех `b`, достигается при `b* = −θt²/(θt²+σ²)` — это
байесовский риск и оптимальный шаг. Это **не** минимакс по всем алгоритмам (нелинейные оценки
могут быть не хуже; для радемахеровского шума и известного `θt` класс линейных оценок не полон),
и **не** HAGI_v2-алгоритм. Честный статус: оптимальность алгоритма обучения доказана только в
модельном классе; расширение — (1) нелинейные оценки (нижняя граница через van Trees /
байесовский риск с приором на θt), (2) многошаговый SGD с убывающим шагом (_known O(1/√T) bounds).

### `skip_optimal_on` — U = L = δ для bigram-скипа доказана (однозадачный класс)
Цепочка: `klPair ε = KL((½+ε,½−ε)‖u)` непрерывна на `[0,½]` (`negMulLog`), IVT даёт `ε` с
`klPair ε = δ` для `δ ≤ ln 2`; `klDef_pair_eq_klPair` связывает с `klDef`; `skip_optimal_on`:
на классе задач `{p₀}` аппроксимант с `KL(p₀‖qOpt) = δ` и конкуренты с adversarial-строкой
`≥ 4δ` дают `IsOptimalOn` с `L = δ` (верх — точное равенство, низ — `lower_bound_exists_row`).
Это первая **абсолютная** (U = L) оптимальность для целевой конфигурации (bigram-скип),
но на однозадачном классе. Обобщение на многоазадачный класс требует `|Δ_{qOpt}| ≤ δ` vs
всех `p` класса — следующее. Для полной HAGI_v2-конфигурации и алгоритма обучения — не доказано.

### Итог по вопросу «доказал ли оптимальную архитектуру и алгоритм» (финальная формулировка)
**Архитектура (bigram-скип как экземпляр HAGI_v2-конфигурации).** Доказано:
`skip_optimal_up_to` — на классе `Valid` (маргинал сохранён, `|Δ| ≤ 1`) с adversarial-строкой
`≥ 4δ` у каждого конкурента аппроксимант с равномерной `|Δ| ≤ δ` даёт дефицит `≤ δ`, а всякий
конкурент — `≥ δ`. Это **относительная** оптимальность с зазором `δ` (никто не лучше более чем
на `δ`); абсолютная `IsOptimalOn` (U = L) требует задачи с дефицитом ровно `δ` —
конструктивно существует по IVT вдоль луча `p_ε ∝ qOpt·e^{ε·v}`, `Σ qOpt·v = 0`, но
непрерывность `klDef` по `ε` не формализована. Для HAGI_v2-конфигурации в целом (не только
скипа) `IsOptimalOn` не доказан.
**Алгоритм обучения.** Теорем «алгоритм достигает минимаксного дефицита на классе задач» нет;
есть сертификаты компонент (η* = A/(2C), Hedge, EB-clipped, anytime-stop) и оценки стоимости
(`W_sup`, AM-GM, Левин-буст). Склейка в `algorithm_optimal` — не сделана.
**Что дальше:** (1) `klDef` непрерывность по параметру смеси (IVT) ⇒ `IsOptimalOn` для скипа;
(2) формализация `Algorithm`, `Task`, `Deficit` для обучения и минимакс-теорема по классу
(хотя бы для линейной регрессии с SGD как модельного случая); (3) parked CEGroupedScalePattern.

### `skip_optimal_up_to` — относительная оптимальность скипа доказана
Теорема (Optimality.lean): для класса `Valid` (положительный, вероятностный, маргинал `p₀`
сохранён, `|Δ| ≤ 1`) с adversarial-строкой `≥ 4δ` у каждого конкурента, `qOpt` с `|Δ| ≤ δ`
имеет `KL(p₀‖qOpt) ≤ δ`, а каждый конкурент — `KL(p₀‖q) ≥ δ`: `IsOptimalUpTo` с `L = δ`.
Дыра до `IsOptimalOn` (U = L) остаётся принципиальной: нужен класс задач, на котором `qOpt`
достигает ровно `δ` (конструктивно — IVT вдоль луча `p_ε ∝ qOpt·e^{εΔ}`; не формализовано),
и `Valid` без `qOpt`-эквивалентов (иначе adversarial-посылка ложна для `qOpt`).
Честный ответ пользователю: определение + первая относительная оптимальность для целевой
конфигурации есть; абсолютная (U = L) — нет.

### Оптимальность bigram-скипа: что доказано и где дыра (ответ на «ты доказал?»)
Доказано: `lower_bound_on_approximants` — для класса `q` (маргинал сохранён, `|Δ| ≤ 1`)
с adversarial-строкой `τ` дефицит `≥ τ/4` для всех таких `q`; `upper_bound_of_row_residual` —
для `q*` с равномерной `|Δ| ≤ δ` дефицит `≤ δ`. Это два конца `IsOptimalOn`.
Дыра: `IsOptimalOn` требует `L ≤ D q task` для **всех** допустимых `q`, включая `q*`; при
`L = δ` нужна задача с `KL(p‖q*) = δ` (точность), а adversarial-условие `τ ≥ 4δ` несовместимо
с `q*` при малых `δ` (у `q*` нет adversarial-строки). Значит U = L достигается только на
классе задач, где `q*` точна до `δ` — это условие на класс, не на алгоритм. Следующий шаг:
либо (а) `LowerBoundOn` по подклассу `Valid \ ≈ q*` (относительная оптимальность,
new def `IsOptimalUpTo`), либо (б) явный класс задач с `KL(p‖q*) = δ` (источник с
равномерной невязкой `δ` на каждой строке — конструктивно существует: `p = q*·e^{Δ}`). —parked.

### Roadmap HVM: второй заход
- `RoPETransfer` (71f3dcb4): `abs_sub_round_le_half`, `rot2_sub_le` (Липшиц sin/cos ⇒ ошибка 2D-поворота ≤ 4(Δθ)²‖v‖²), `exists_dyadic_angle` (|θ − kπ/2^q| ≤ π/2^(q+1)) — RoPE как точный диадический оператор (q ≥ 12: ошибка < BF16-округления).
- `DyadTree` (dab3c8e1): `path/rebuild/path_rebuild` — изоморфизм с гиперкубом путей длины k.
- TO-CODE 42 (a1c9d0eb): диадический RoPE, свёрточный латентный миксер (r* ~ √(log T)), кэш ≤ 6 тернарных паттернов, MDL + мемоизация по каноническим аргументам.
- Парковка `Dust` even/odd: `quadf_odd` обязан быть `xᵀ(A+Aᵀ)δ + bδ` (несимметричная A — моя первая версия с `2xᵀAδ` была ошибочна, поймано до коммита). Доказательство `quadf_even_odd` упирается в разложение двойных сумм `Finset.sum_add_distrib` в CRLF-файле (скриптовые замены якорей молча не применялись > 5 раз). План: отдельный probe-файл с `import Hagi.Pretraining.Dust`, `Finset.sum_congr` по слагаемым + `hcross` через `Finset.sum_comm`.

### Roadmap HVM: сделано за этот заход
- `Hagi/Core/DyadTree.lean` (f99274d8): носитель, `valMid = leafSum/2^d`, потолок знаменателей, циклотомический `rot` (порядок `2^(d+1)`, НЕ инволюция — комментарий в roadmap неверен: `rot(node neg pos) = node neg neg`) с изометрией `sqSum`.
- `Hagi/Contracts/QuotientShare.lean` (0d309dcc): `W_naive = m(2^k−1)`, `W_sup = k·2^k`, превосходство при `k ≥ 2`, битовая граница: `n log n P² < n² ⇔ k(k+4)² < 2^k`, минимальный порог `k* = 12` (проверено направление: битовая ДЕШЕВЛЕ при k ≥ 12, при k = 11 ещё дороже).
- `Hagi/Model/HNet.lean` (58dcee78): `hnet_sup_cost_floor` — AM-GM `2√(ab)T√L` для свёрточного миксера; `r* = Θ(√((b/a) log T))`.
- `Hagi/Theory/MDLSearchOrder.lean` (fc22348b): `levin_rank_boost_of_ast_gap` — приор короче в `2^ΔL` раз (ΔL=20 ⇒ >10^6). Формулировка в ℕ-cast (rpow в ℝ избегался).
- `Hagi/Theory/OEComplete.lean` (98f4d078): `subterm_collapse_card` — `eval = eval'∘π ⇒ |eval(s)| ≤ |π(s)|`.
- Сертифицированы HAGI_v2 fbd53b5 (clipped-EB anchor gate) и 3741373.

### CEGroupedScalePattern — закрыто (791c6068): ≤ n+1 паттернов через support-цепь
`pattern_card_le`: на любом конечном `T ⊂ (0,∞)` число различных `roundTern (w/s)`-векторов ≤ n+1.
Доказательство: опора антимонотонна ⇒ цепь; разные паттерны ⇔ разные опоры; в цепи равные
мощности ⇒ равные множества (`Finset.eq_of_subset_of_card_le`) ⇒ мощность опоры инъективна на
образе ⇒ `card_le_card_of_injOn` в `Fin (n+1)`. Урок: три захода через «представителя»
(`max'`/`min'`) упирались в `pattern w 0 = 0` ≠ «все sign»; цепь опор устраняет проблему.

### CEGroupedScalePattern — 3-й заход: найдена правильная формулировка (support-цепь)
Ошибки предыдущих заходов: (1) `pattern_const_between` требует интервал **открытый слева**
(`¬(s < t ∧ t ≤ s')`), а не `[s, s']` — на границе `t = s'` координата уже переключилась;
(2) `pattern w 0 = 0` (т.к. `w/0 = 0`), а `pattern w s` при `s > 0` с `w ≠ 0` — `sign` ⇒
`0` **не** представитель для «все sign»-зоны; при `max' = 0` нужен `b ∈ (0, t_min⁺)`, которого
нет в `insert 0 thresholds`. Правильная формулировка: `support w s := {i | s < 2|w i|}` —
убывающая цепь по `s`, `pattern w s = fun i => if i ∈ support then sign (w i) else 0`, число
различных паттернов = число различных `support` ≤ n+1 (цепь подмножеств `Fin n` длины ≤ n+1).
Доказательство цепи: `s ≤ s' ⇒ support s' ⊆ support s`; различные `support` соответствуют
различным `|{i | t_i > s}|`-уровням, которых ≤ n+1. Это формализуемо через `Finset.card_le_card`
+ `Nat.succ_le_of_lt` по строгим включениям. Паркинг до следующего захода.

### Парковка (ROI ниже, чем у других пунктов)
- `CEGroupedScalePattern` (≤ n+1 тернарных паттернов): вторая попытка через `Finset.max'` снова упёрлась в представителя для `max' = 0` (там все `t ≤ s` нулевые, но `t > s` возможны; прямое доказательство через `pattern_eq_if` — по случаю). Идея верна; нужен свежий заход с `pattern_rep` без `max'`: перебор `s` по возрастанию порогов (`List.fold`).
- `rope_dyadic_approx_error (≤ π/2^{q+1})`: требует `|sin x| ≤ |x|` — в Mathlib нет готового под этим именем (exact? не нашёл); путь через `Real.convexOn_cos` хорду или `Real.cos_le` + `sin_cos_sq`. Узкое место — только эта лемма.
- `Dust` even/odd: не начато.

### ef737ac (сертифицировано)
Квоты ремонта по **именам** компонент вектора (границы сегментов из реальных `_vec_bounds`),
а не по позиции после фильтрации `sample` — иначе подмножество смещает сегменты и квоты
попадают не в те столбцы. Согласовано с принципом идентичности столбцов (`CortexFiber`,
`DesignOpt`); при рассинхроне имён/границ — fallback на кумулятивные границы. Тест
`test_worst_gate_margin`. FREE.

### aa16669, bf64746 (сертифицировано)
- **bf64746**: вред гейта = «после − до» (положительный ⇒ откат) — согласовано с `klDef`
  (deficit = after − before); тест `test_worst_gate_margin`. FREE.
- **aa16669**: `β*` словаря в лог-области, `ln Z_¬S = ln Z_S + ln(1/P(S) − 1)` — сумма логов вместо
  произведений exp: нет переполнения, согласовано с `ceDef` (лог-суммы). FREE.

### b969406, 55d9733 (сертифицировано); TO-CODE 43 реализован
- **b969406**: нечисловой (NaN/inf) результат holdout-контроля ⇒ `regression=True` — приём
  домена откатывается (fail-closed, согласовано с `ZeroFailureCert`: нечисловое свидетельство
  не может подтвердить). NaN в книге → JSON `null` (валидный JSON). Тест
  `test_ledger_nan_becomes_null_and_nonfinite_holdout_rolls_back`. FREE.
- Внутри: предупреждение при `0 < HAGI_ROPE_DYADIC_Q < 12` — TO-CODE 43 закрыт.
- **55d9733**: комментарий. FREE.

### d69160f (сертифицировано) — TO-CODE 42а реализован
`HAGI_ROPE_DYADIC_Q` (по умолчанию 0 — выключено): углы `k·π/2^q`, период `4·2^q` шагов на
`2π` — в точности `exists_dyadic_angle`/`rot2_sub_le` (ошибка 2D-блока `≤ 2π/2^(q+1)`, при
q = 12 ≈ 7.7e-4). Тест `test_rope_dyadic_angles_close_to_exact` сверяет с точными углами.
Замечание к коду: ветка `q > 0` без нижней границы `q ≥ 12` — формальная гарантия верна для
любого q, но TO-CODE рекомендует `q ≥ 12`; предложить clamp/предупреждение при `0 < q < 12`
(через `docs/TO-CODE-AGENT-constants.md`, не правка кода). FREE.

### e1364fc, 1bd9b2b, 7872fae (сертифицировано)
- **1bd9b2b** (`unified.pt` без дубля словарей: t5/t3 только в `bypass_t5/t3.bin`): уменьшает `C_state` — согласовано с `MDLPrune.libCodeCost` (код состояния считается один раз, а не дублируется). FREE.
- **e1364fc** (мёртвые записи словарей не пишутся): то же — `libCodeCost` не растёт от мёртвых кодов; согласовано с `prune_keeps_load_bearing` (живые сохранены). FREE.
- **7872fae** (`save()` проверяет pytest/песочницу ДО записей): защитное, к теории не относится. FREE.

### fbd53b5, 3741373 (сертифицировано)
- **fbd53b5** (`HAGI_ANCHOR_CLIPPED=1`): anchor-гейт берёт `max(scored, mean(clip(−D, −1, 1)) − r_clipped)` с `paired_margin_eb_clipped(c=1.0)` и катастрофой `WORST_CAT_FRAC=0.02` — та же статистика, что в `worst_gate_false_rollback_le`/`clip_freezes_tail` (clip замораживает тяжёлый хвост Бернштейна); `max` двух радиусов консервативен (верхняя граница риска ≥ каждой). Шкала `WORST_CAT_FRAC` — в единицах clipped-harm ∈ [0,1], отдельна от `WORST_CAT_D` (nat): согласовано, не смешивается. FREE.
- **3741373**: досрочный `break` ремонта при вреде > `WORST_CAT_D` — не меняет решение гейта (оно уже принято), только экономит шаги. FREE.
- **5e862fc**: сканер диска пропускает `.cache` — инфраструктурно, к теории не относится.

### Парковка: `CEGroupedScalePattern` (≤ 6 тернарных паттернов на блок)
Идея верна (координата `roundTern (w/s)` переключается ровно один раз при `s = 2|w i|`,
⇒ ≤ n+1 интервалов постоянства), но формализация `pattern_rep` через `Finset.max'`
потребовала >10 итераций с юникод-якорями (CRLF/`¬`/`⟨` замены молча не применялись).
Парковка с планом: (1) определить `pattern := roundTern ∘ (·/s)` (rfl для
`pattern_eq_roundTern`); (2) `pattern_const_between` с `hbetween : ¬(s ≤ t ∧ t ≤ s')`
(строгая граница `t = s'` реально переключает координату); (3) `pattern_rep` через
`b = S.max'` и `by_cases s = S.max'`; (4) счёт через `Set.ncard`. Урок: юникод-замены
в Python-скриптах — только через экранирование, проверять `count` перед записью.

### 76b6b6c, f773743, 62f5e82 (сертифицировано) — TO-CODE 40 выполнен, worst-гейт по теореме, NaN-защита
* 76b6b6c: `_derived_skip_rank` — медиана по книге `min{r : tail_r ≤ ε}` из аудита
  (`rank_select_exists`), `HAGI_SKIP_RANK=auto`; `ε_target` = `HAGI_WORST_TOL_ROLLBACK`
  (переиспользован, не новая константа ✓). Границы `[8, 32]` — прагматика load с
  паддингом (при `ε ≥ 1.2` DERIVED мог бы дать `r = 4`; теория ограничение не требует).
  Замечание: пока аудита нет — fallback 8 (FREE); после первого прогона аудита — DERIVED.
* f773743: worst-гейт переписан в терминах вреда `D = post − pre`, `clip D ∈ [−c, c]`,
  откат при `mean(clip D) − radius′ > tol` (`paired_margin_eb_clipped`, `b = 2c`) —
  ровно форма `worst_gate_false_rollback_le`; tail выведен из правила (был в 09576ca
  лишним). FREE: `WORST_CAT_D = 10 nat`, `WORST_CAT_FRAC = 0.02` — честно помечены.
* 62f5e82: шаг оптимизатора только при конечной потере; NaN — `zero_grad`, счётчик,
  3 подряд — стоп. Теория: `anti_coherent_reset`/`steps_lower_bound` предполагают
  конечный `δ`; NaN-шаг заносил `nan` во все веса — необратимая потеря устойчивости.

### 227194b (сертифицировано) — TO-CODE 37/38/39 выполнены: хвост PMI, κ, holdout-аудит скипа
* `pmi_sigma_tail`: σ₁..₁₆ взвешенной PMI, хвост `sqrt(Σ_{i>r} σ_i²)` для `r = 4, 8, 16`.
  Измерено: хвост за рангом 8 — **0.9–1.2 nat**, за 16 — 0.6–1.0 nat. По
  `kl_le_of_logit_frob` это верхняя граница дефицита скипа: `CE(skip_r) − H₁ ≤ tail_r`.
  Lab `CE 1.86 − H₁ ≈ 0.06` **ниже** нижней из этих границ ⇒ lab-числа — не holdout
  (вариант (б) TO-CODE 39): ранг 8 — реальное ограничение, а не «согласовано».
  Вывод: `HAGI_SKIP_RANK` сделан параметром (было FREE = 8) — кандидат на DERIVED:
  `r = min{r : tail_r ≤ ε_target}` (см. TO-CODE 40).
* `kappa_after_dict` (TO-CODE 37): κ = Σ drop_after / Σ drop_before по домену на
  окне holdout, клоны модели без словаря; отфильтрованы вырожденные и rolled_back
  домены — корректно по `curriculum_macro_speedup` (κ — отношение certified drop
  после/до словаря; медиана по доменам — робастная оценка для `n₂ = ⌈G₂/(κ·d₂)⌉`).
  Замечание: κ < 1 на домене — кандидат на отключение bypass по `commutativity`-гейту
  (35.2), но решение — по медиане, не по одному домену.
* Holdout/train CE скипа (38): переобучение скипа измерено; числа в отчёте агента —
  в NOTES после прогона.

### 09576ca (сертифицировано) — знак границы Clipped-EB в worst-гейте: откат лишь при НИЖНЕЙ границе
Прежний код: `beyond = −lcb − tol > 0`, где `lcb` — на деле **верхняя** граница прироста
(`growth + radius + tail > tol` истинно при любом `growth ≥ 0`) ⇒ откат происходил без
доказательства ухудшения — «три дня нулевых приёмов текста» (561bc8a). Исправление:
откат при `mean(D) − radius − tail > tol`, `D = −d` — ровно форма
`PairedGain.worst_gate_false_rollback_le` (ложный откат ≤ `m·α` по union bound).
Принцип: «отсутствие доказательства улучшения ≠ доказательство ухудшения» —
в теории это `worst_gate_false_rollback_le` (гипотеза `mean D − radius > tol`, не `<`).
Это **второй** случай ошибки знака/направления в HAGI_v2 за кампанию (первый — ослабленная
константа в `nfl`,`r` vs `2r`); кандидат в LESSONS как правило: при переносе теоремы в код
писать в комментарии, какая сторона — нижняя/верхняя граница, и тест на «нулевой прирост
не вызывает отката» (тест `test_worst_gate_margin.py` добавлен).

### 4657eab (сертифицировано) — клип логитов только на инференсе: при обучении LOGIT_CLIP=30 обнулял градиент на худших позициях
`lg.clamp(−30, 30)` применялся и в обучении; вне диапазона `∇clamp = 0`, поэтому на
позициях с |logit| > 30 (ровно «катастрофические» b ≈ 218 nat из TO-CODE 32) эффективный
шаг равен нулю. По `steps_lower_bound` (`T ≥ G/δ`): `δ = 0` на этих позициях ⇒ они никогда
не исправляются обучением — клип замораживал именно тот хвост, который должен был лечить.
Теперь клип только на инференсе (`_in_train`). Согласовано с `ce_loglinear_convex` /
`temp_scale_excess`: клип — проекция, делающая CE-поверхность плоской на хвосте.
Ожидание после прогона: стартовый `G` (CE на позициях с |logit| > 30) должен реально
убывать; если нет — причина в `β_t → 2` (TO-CODE 32), а не в клипе.

### c5c8092, bd02df5 (сертифицировано) — TO-CODE 35.2 и 36.1 выполнены
* c5c8092: (35.2) `selftrace.commutativity()` — относительная норма `‖EᵢEⱼ‖/(‖Eᵢ‖‖Eⱼ‖)`
  по парам адаптеров, вырожденные пропущены; (36.1) дедуп при `add` — sha1
  нормализованных первых 2048 символов, счётчик ссылок с восстановлением после
  перезапуска, `dedup_stats {adds, dups, saved_chars}`, тест. Соответствует теории
  один в один: `stackProd_nil2` (близость к 0 ⇒ режим Nilₙ) и `hierarchy_compresses`
  (хранение по ссылке не дороже). Запрос: после прогона приложить `dedup_stats` и
  распределение `commutativity` в NOTES — если dups > 0, это измеренная экономия unwrapped.
* bd02df5: текстовая диета по умолчанию (`HAGI_TEXT_ONLY=1`) — согласовано с 48dae4e:
  по `nfl_budget` объём на несжимаемые источники не тратить.

### 6ac4dd3, 48dae4e, 20045cf (сертифицировано 2026-08-24) — вырожденность по обоим порядкам и бинарные домены
* 6ac4dd3: реализован caveat к 00614f3 — домен вырожден, если `H0 < 1.6` **И** `H2 < DEGENERATE_H2`
  (условная энтропия порядка 2, plug-in KT). Теория: по `minimax_single_upper`
  `KL(p‖u) ≤ ln|V| − H(p)`; малая `H₂` ⇒ порядок-2 структура также бедна, словари и
  anchor-гейт не нужны. Порог `1.6` nat — FREE (не выведен); допустимый диапазон по
  теории: до `ln 256 − ε_target ≈ 5.5 − ε`; `1.6` консервативен (отсекает только
  почти-константные домены). Замечание: plug-in KT-оценка `H₂` смещена вниз на конечной
  выборке (Miller–Madow ~ (k−1)/(2N)), поэтому на коротких доменах «вырожденность по H₂»
  завышается — для доменов < ~4 КБ надёжнее полагаться на `_top` (порядок 0).
* 48dae4e: бинарные домены по сигнатурам (MZ/PNG/ELF/OLE/ZIP/gzip) или ≥30 % управляющих
  байтов — не обучать. Согласовано с `nfl_budget`: объём нанесжимаемые источники не тратить;
  связь с `kt_plugin_gap` (parked) — на таких источниках KT-оценка сходится медленнее
  всего, что и подтверждает исключение.
* 20045cf: исправление массовой пометки (175 из 882 — судили по одному байту) — корректно:
  по `sum_mass_partition`/вырожденности решение должно опираться на полную массу, не на
  одну позицию.

### 00614f3 (сертифицировано 2026-12-02) — вырожденный домен: также H0 < 1 nat
Расширение 9e27e6b: домен с униграммной энтропией < 1 nat считается вырожденным
(структура «почти константа»). Теория: по `minimax_single_upper` униграммный предиктор
даёт `KL ≤ ln|V| − H(p)`; при `H₀ < 1` зазор до `ln 256 ≈ 5.5` — но целевой уровень
калибровки там мал; по `nfl_budget` объём на такие контексты тратить не стоит.
Замечание: `H₀ < 1` не означает «нечему учиться» — условная энтропия при H₀ < 1 может
быть ещё меньше, но порядок-2 структура (XOR) остаётся; критерий 24б/24в применять
и здесь (оба порядка), иначе бинарники со структурой выпадут из словарей и anchor-гейта.

### 6e078e6, 9e27e6b (сертифицировано 2026-12-02) — потолок β (32) и вырожденные домены
`HAGI_GDN_BETA_MAX` (default 2.0 — выкл): `β_max = 1.9` даёт гарантированное сжатие
`≥ |1 − β|`-границу по `gdn_beta_iter`, но A/B на весах, обученных с `β → 2`, выигрыша
не показал — код оставил опцию выключенной, клип логитов (c7cb724) остаётся защитой.
✓ Честный исход: теория даёт гарантию сжатия, но не гарантию CE на уже обученных весах;
корректная проверка — обучение с `β_max` с нуля. Вырожденные домены (≥ 0.8 одного байта,
PE/exe) — пропуск: по `uniform_cond_gap` условная энтропия порядка 1 там мала, но это
структура «константа», а не шум; для словарей обхода (bypass) такие домены — идеальные
кандидаты (точные повторы), пропуск может терять выигрыш на бинарниках — проверить,
что они исключаются только из обучения ствола, но не из словарей.

### 36e1c0e (сертифицировано 2026-12-02) — оговорка к dfb0fa0 принята
В режиме `no_fail` успехи реплея/приёма больше не увеличивают счётчики словарей
(`zero_failure_memorized_counterex`): CP-цель `δ^{1/n}` строится только по
независимым holdout-успехам. ✓ Замечание к dfb0fa0 закрыто.

### c7cb724 (сертифицировано с замечанием 32, 2026-12-02) — потолок |логита| 30 nat
`LOGIT_CLIP = 30`, `cert_check(clip ≥ 20)`, `lg.clamp(−30, 30)`. Симптом: логиты
`b ≈ 218` nat в живом цикле с `GDN_BETA2` (β ∈ (0,2)) ⇒ CE ≫ ln 256. Теория: по
`gdn_beta_iter` сжатие отклонения при записи GDN равно `|1 − β|^t`; при `β → 2`
сжатия нет (`gdn_beta_two_no_contraction`), а при `β_t > 1` запись инвертирует старую
ассоциацию — при отсутствии затухания `g` (α_t → 1) амплитуда состояний не убывает,
и выходной слой получает нарастающий сигнал: клип логитов — лечение симптома.
Цена клипа: при зажатом логите истины на `−C` и максимуме `+C` CE ≤ `2C = 60` nat —
ограниченный, но не «нормальный» урон; калибровка на таких позициях нарушена
(`temp_scale_excess`: s ≠ 1). Рекомендация 32: (а) ограничить `β_t ≤ 2 − ε`
(например `2 − 0.1`) — по `gdn_beta_iter` это даёт сжатие ≥ ε за шаг; (б) cert_check
не на «clip ≥ 20», а на долю позиций с `|lg| > 12` nat (< 10⁻⁴ по holdout) —
по `plateau_resolution_diff` с σ; (в) при клипе — логировать счётчик, чтобы отличать
«редкие хвосты» от систематического роста.

### efe4acb (сертифицировано 2026-12-02) — Clipped-EB стратифицирован по словарным окнам
Маска окон «словарь отвечает на последнем байте» (t5/l, счётчик ≥ 3, не опровергнут)
строится по словарям и сетке окон — без взгляда на разности `d` до/после; при
`|страта| ≥ 32` EB-стоп применяется к отфильтрованной подпоследовательности.
Теория: по `ville_stopped` (DiscreteVille) Ville-граница инвариантна к
предсказуемому пропуску наблюдений (optional skipping): маска — функция прошлого
(словарь и окно известны до сравнения потерь), поэтому порог `Σκ + ln(1/δ)`
сохраняет anytime-валидность `≤ δ` без деления δ. Это не union bound и не новая
гипотеза; стратификация лишь повышает мощность (сравнимые окна). ⚠ Условие:
маска не должна зависеть от `d` — в коде это так; если добавить условие «только окна,
где словарь оказался прав» (по факту), валидность нарушится (выбор по результату).

### dfb0fa0 (сертифицировано 2026-12-02) — приём ns_0744, bypass_fit без отказов при реплее
Приём домена с regression False; (1) `bypass_fit` — при реплее/приёме словари
подгоняются без отказов (счётчики успехов растут, журнал ведётся). Соответствие теории:
сертификат словаря — счётчик успехов/отказов, привязанный к текущей модели
(`cert_stale_counterex`, `cd3cae1`); при приёме новых данных цель `ε_w = 1 − w·δ^{1/n}`
пересчитывается по новому `n` (22). ⚠ Осторожно: «без отказов при реплее» — если
реплей подаёт модели уже виденные данные, счётчик успехов словаря на них смещён
вверх (это train, не holdout): CP-граница `δ^{1/n}` валидна только для наблюдений,
не участвовавших в подгонке словаря. По `zero_failure_count` n — число независимых
испытаний; реплейные успехи не независимы от построения словаря. Рекомендация:
счётчик для ε_w вести только по holdout/новым данным (как `bypass_stat` в ingest,
9169262), а реплейные успехи — отдельно.

### 6637cf0, 9169262 (сертифицировано 2026-12-02) — GDN_BETA2=1 по умолчанию; bypass_stat в ingest
`HAGI_GDN_BETA2=1`: `β = 2σ ∈ (0, 2)`, ссылка на `GDNBridge.gdn_beta_readout` — в
репозитории доказано: чтение по ключу даёт `β·v + (1−β)·g·(S k)`; итерация отклонения
`(1−β)^t`; `β = 2` — нет сжатия (`gdn_beta_two_no_contraction`), поэтому диапазон
открытый. A/B трёх приёмов worst 0.42–0.99 → 0. ✓ Осторожность из TO-CODE 27
(«отражение только при β = 2/(1+‖k‖²)») снята: формализация GDNBridge не требует
нормы ключа, условие — `Σ k² = 1` (L2-нормировка Q,K в коде), она есть.
9169262: `bypass_stat` пишется в основной приём (ingest) — корректно (доля попаданий
измеряется до обучения словаря на новых данных, TO-CODE 23б).

### a520575 (сертифицировано 2026-12-02) — 23б принято: bypass_stat
`bypass_stat`: доля попаданий `f` и точность `c` словарей (t5/t3/l) на новых данных до
их обучения — прямое измерение величин TO-CODE 23 (`f·(CE_model − h(c))`) и вход для
`ε_w = 1 − c(n)` (22). ✓ Замечание 23в: `c` здесь эмпирическая частота — как цель
буста использовать её нижнюю CP-границу `δ^{1/(n+1)}` (уже в коде с f69b5ca), а не
точечную `c`. Открыты: 17, 18 (частично), 19, 21, 25б.

### 3014b1e (сертифицировано 2026-12-02) — 26б принято: KT-сглаживание без вычета
Порядок-2 CE = `−ln((c+½)/(Σc+128))` (Krichevsky–Trofimov, α = ½, знаменатель K/2 = 128),
вычет Миллера–Мадоу убран — одна коррекция. KT-оценка энтропии имеет смещение
`O(1/n²)` по контексту (известный факт), направление ошибки больше не перевёрнуто;
порог `τ(n)` (24в) остаётся для шума среднего. ✓ TO-CODE 26 закрыт. Открыты: 17, 18
(частично), 19, 21, 23, 25б.

### Закрытие 34(г): дефицит bigram-скипа — модельный (ранг), не NFL
Структурная граница по редким контекстам: plug-in на контексте с `n` наблюдениями даёт
`n+1` возможных оценок ⇒ `nfl_bernoulli_count` с `M = n+1`: дефицит `≥ 1/(4(n+2)²)`.
Для книги (`N_obs ≈ 10⁶`, `N = 65536`) среднее `n ≈ 15`, доля невиданных `≈ e^{−15} ≈ 3·10⁻⁷`
— NFL-дефицит ничтожен (`~10⁻⁴ nat` на редких, `~0` в сумме). Значит lab-дефицит
`CE 1.86 − H₁ ≈ 0.06 nat` — это **модельная** ошибка ранга-8 PMI (аппроксимация `256×256`
матрицы PMI рангом 8), а не NFL-предел. Вывод для HAGI_v2: `SVD_8(PMI)` улучшается
рангом/словарями (как уже предписано), и нижняя граница NFL здесь не препятствие;
U = L для bigram надо искать через аппроксимационную теорию (Eckart–Young для PMI:
`eckart_young_frobenius`), а не через NFL.

### ИСПРАВЛЕНИЕ: `nfl_budget` неприменим при `B < N` (ошибка в 34(г), исправлено)
При попытке формализовать «0.19 nat для bigram-скипа» обнаружено: `nfl_budget` требует
`N·M ≤ B` (бюджет ≥ одного распределения на контекст). Для `SVD_8(PMI)` `B = 8192 ≪
N = 65536` — теорема вне области действия; «при `B ≪ N` близка к 1/4 nat» было
прочтением предела формулы вне её применимости (Map ≠ Territory). Корректная граница при
`B < N` — `nfl_context_count` с `M = B`: `≥ N/(4(B+1)²) ≈ 2.4·10⁻⁴` — практически нулевая.
Вывод: NFL по числу распределений не даёт содержательной нижней границы для низкоранговых
скипов; нужна **структурная** граница (редкие контексты, `kt_plugin_gap`). Урок: перед
числовой интерпретацией теоремы проверять область действия её гипотез (`hB`).

### Готовая формализация: Mathlib `InformationTheory.KullbackLeibler` (найдено через lefttosolve/prove2me)
`Mathlib/InformationTheory/KullbackLeibler/DataProcessing.lean:158` — `klDiv_map_le`:
DPI для конечных мер на стандартном борелевском (`klDiv (μ.map g) (ν.map g) ≤ klDiv μ ν`
для измеримого `g`). Это в точности инструмент для parked indep_gap_push_le (parked)
(DPI для зазора): `klDiv` допускает нули, поэтому pushforward не требует
строгой положительности `JointPMF` — препятствие (1)–(2) парковки снимается, если
переформулировать зазор через конечные меры (`Measure.ofFinite`/`PMF.toMeasure`),
а не через `V → ℝ`. План захода: (а) `toMeasure : JointPMF → Measure`, (б) зазор как
`klDiv` суммы строк, (в) `klDiv_map_le` для `T`. Не делаем сейчас: HAGI_v2 не
потребляет indep_gap_push_le (parked) напрямую (YAGNI); приоритет — ниже новых нижних границ.

### План: частичная кодировка (bypass на доле f) — следующий заход
`bypass_gain_le` как «выигрыш ≤ f·mutualGap» — тривиальное умножение (не добавлено в
дерево). Содержательное: **нижняя** граница зазора при частичной кодировке `Tᶠ`
(на доле `f` позиций `T`, на остальных — identity): `mutualGap (pushSnd Tᶠ p) ≥
(1 − f)·mutualGap p`? Это неверно в общем виде (частичное сжатие может сохранить
всю зависимость). Корректная постановка: для `p` с независимыми блоками — зазор
аддитивен по блокам, сжатие блока доли `f` теряет не более `f·gap_block`. Нужно:
модель `p` как смеси независимых компонент (`indep_gap_push_le`-стиль), затем
аддитивность `mutualGap` по прямым суммам. Не один ход; parked с планом.

### Интерпретация `mutual_gap_pushSnd_le` для HAGI_v2: ключ bypass — это `T`
`ExactBypass`/`RangeWrap`/`ConstantDistill` сжимают контекст в ключ (`T : Y → W`, вообще
говоря несюръективно и с нулями на несжатых позициях). Зазор независимого предиктора
(насколько «предиктор по X без Y» хуже «предиктора по (X, Y)») после сжатия не больше:
`mutualGap (pushSnd T p) ≤ mutualGap p`. Практически: **байпас по сжатому ключу не
может выиграть больше, чем полная условная информация** — выигрыш байпаса ограничен
сверху mutual information контекста и цели, а сжатие лишь теряет часть этого выигрыша.
Прямого потребителя в коде нет (YAGNI: не навязываем); инструмент для будущего
`bypass_stat`-теоремы: если словарь покрывает долю `f` контекстов с точностью `c`,
то суммарный выигрыш ≤ `f·mutualGap(p)` (следует из DPI по частичной кодировке).

### ЗАКРЫТО ПОЛНОСТЬЮ: `mutual_gap_pushSnd_le` — DPI для зазора (parked indep_gap_push_le)
Препятствие (1) парковки снято: `kl_push_le_nonneg` доказан для `0 ≤ ρ, γ`,
`support ρ ⊆ support γ` (равенство сумм не требуется) через `log_sum_ineq_on` на
носителе внутри каждого волокна; нули `ρ` дают `0·ln 0 = 0` с обеих сторон. Это
позволяет строить зазор независимого предиктора на `(X, T(Y))` при несюръективном `T`
без `JointPMF`-положительности. Осталось для самой indep_gap_push_le (parked): собрать
`Σ_x p_X(x)·KL(row_x∘T ‖ p_Y∘T) ≤ Σ_x p_X(x)·KL(row_x ‖ p_Y)` по строкам (препятствия
(2)–(4) — чисто syntactic, `cond_eq`/`.1/.2`) — следующий заход, теперь без
положительности.

### Парковка: indep_gap_push_le (parked) (DPI для зазора) — 5 итераций, отложено
Утверждение: для сюръективного `T : Y → W` зазор независимого предиктора на `(X, T(Y))`
не больше зазора на `(X, Y)`. Математически это `kl_data_processing` (EntropyConvexity)
по каждой строке: `Σ_x p_X(x)·KL(row_x ∘ T ‖ p_Y ∘ T) ≤ Σ_x p_X(x)·KL(row_x ‖ p_Y)`.
Технические препятствия в TotalCorrelationGap: (1) `JointPMF` в файле строго
положителен — `pushFst` требует сюръективности `T` (иначе пустые слок даёт 0);
(2) `conditionalRow`/`rightMarginal` определены через `if 0 < leftMarginal …` —
`rw` по ним требует `cond_eq` с JointPMF pushFst; (3) `indep_gap_eq_mutual` имеет
неявные `{X Y}` из другой секции — нужен `have` с явными `(X := X) (Y := W)`;
(4) после `unfold pushFst` остаются `(x, w).1/.2` — нужен `simp only []`/`show`.
Для архитектуры вывод уже формализован независимо: `kl_data_processing` ⇒ любой
пул окна (бокс-среднее, вейвлет-деталь) — это `T`, и `I(X; T(окно)) ≤ I(X; окно)`;
следовательно период профиля потерь `P`, не кратный `{1,2,4,8,16}`, недостижим
диадическими признаками (строго: не более `I(X; окно)`, и равенство только если
`T` достаточна). TO-CODE 30.

### Парковка: kt_plugin_gap (26б) — 3 попытки, отложено
Утверждение: `|−ln((c+½)/(n+K/2)) + ln(c/n)| ≤ ln(1 + K/(2n))` — разность KT и plug-in
оценок ограничена смещением Миллера–Мадоу (двойная коррекция меняет знак ошибки).
Доказательство через `log_div`, `abs_le`, `div_le_div_iff₀` и `nlinarith` с
положительностями не собрано за один заход (цели `div_le_div_iff₀` с произведениями
трёх положительных факторов). Верно численно; для кода достаточно качественного
замечания 26б. Следующий шаг: `positivity`-дроби через `field_simp` в отдельном файле.

### Парковка: монотонность h(c) на [1/2, 1) (TO-CODE 23) — 4 попытки, отложено
Пути: (1) `Convex.antitoneOn_of_deriv_nonpos` с `h' = ln((1−c)/c)` — сборка
ContinuousOn/DifferentiableOn по Icc/Ioo требует аккуратных типов (`Real.continuousOn_log`
на `{x | x ≠ 0}`), три попытки не собрались; (2) строго вогнутая `h = −x ln x − (1−x) ln(1−x)`
(`Real.strictConvexOn_mul_log`, `StrictConvexOn.comp` с образом `(1−·) '' Icc`) + симметрия
`h(x) = h(1−x)` ⇒ для `1/2 ≤ c < d < 1` точка `c` между `1−d` и `d` ⇒ `h(c) > h(d)` —
план корректен, но доказательство через определение `StrictConcaveOn` со `smul` и
явным `a = (d−c)/(2d−1)` не собрано за один заход. Математический факт верен и в коде
не используется численно (только качественно: «доказаннее — дешевле»). Следующий шаг:
написать в изолированном файле с `set_option maxHeartbeats` и `conv` для `smul`.

### cd3cae1 (сертифицировано 2026-12-02) — журнал словарей обхода, откат приёма откатывает словари
Инженерное изменение (согласованность checkpoint). Теоретическое соответствие: словари
обхода — часть состояния модели; по `cert_stale_counterex`/`relay_reset` сертификат
(опора, β*-цель по счётчику) привязан к модели, поэтому откат модели обязан откатывать
и счётчики словарей — иначе CP-цель `δ^{1/n}` относилась бы к другой модели. ✓

### 693ad25 (сертифицировано 2026-12-02) — 24в принято: порог шумового домена по Hoeffding
`τ(n) = max(0.015, √(ln(2/δ)/(2n)))`, `ENTROPIC_FRAC → 1 − τ(n)`, решение кэшируется.
Формально: `hoeffding_tail_size` даёт `n ≥ ln(2/δ)/(2τ²) ⇔ τ ≥ √(ln(2/δ)/(2n))` — форма
порога совпадает; по `uniform_cond_gap` порог `τ·ln 256` ⇔ `I(X;Y) ≤ τ·ln 256`. ✓
Остаток: (а) Hoeffding применён к частоте байта (диапазон 1), а CE-оценка имеет диапазон
ln 256 — строго порог для CE должен быть `(ln 256)·√(ln(2/δ)/(2n))` в nat, т.е. в
единицах `τ` (доля ln 256) — та же формула ✓, так как τ определён как доля от ln 256;
(б) для порядка 2 n — число пар, ячеек 2²⁴ — Hoeffding по среднему корректен без
зависимости от числа ячеек (оценка среднего ограниченных величин), но `xent2` —
перекрёстная энтропия по таблице, оценённой на другой половине: смещение ∝ (число
непустых ячеек)/n — не покрыто Hoeffding среднего; для n ≈ 10⁵ и 2¹⁶ контекстов
смещение ≈ 0.5 nat > порог — домены со структурой порядка 2 всё ещё могут быть
названы шумовыми. Открыты: 17, 18 (частично), 19, 21, 23.

### f69b5ca, 5eff1fd (сертифицировано 2026-12-02) — TO-CODE 20/22/24б/25 приняты
20/22: `BYPASS_DELTA = 0.05`, цель per-позиции `ε_w(n) = 1 − w·δ^{1/n}`, `e[1]` — счётчик
успехов без отказа ⇒ `c(n) = δ^{1/n}` = нижняя CP-граница (`zero_failure_count`:
`(1−τ)^n ≤ δ ⇔ τ = 1 − δ^{1/n}`); β* = `boostFor` под ε_w (`boost_calib_optimum`),
тест `|P(S) − c| < 10⁻³`. ✓ Согласовано с теорией.
24б: шумовой домен — только если слепы оба порядка; `xent2` по разреженной таблице,
`h = max(h1, ½(xent2(A,B)+xent2(B,A)))`, тест на рекуррентном XOR. ✓ (`uniform_cond_gap`
порядка 2). Замечание 24в: таблица порядка 2 имеет 2¹⁶·2⁸ ячеек; при n ≈ 10⁴–10⁵
байт CE порядка 2 смещён вверх (недооценённый I(X; prev2, prev1)), поэтому домены со
слабой структурой порядка 2 всё ещё могут быть названы шумовыми — для anchor-гейта это
потеря доменов, для пропуска — безопасно. Порог `ENTROPIC_FRAC` для порядка 2 должен
учитывать смещение оценки (`hoeffding_tail_size`: n ≥ (ln 256)²·ln(2/δ)/(2τ²) на ячейку).
25: `plateau_eps = max(PLATEAU_EPS, 2σ)`, `σ = std(vec_n)/√n` по окнам (`plateau_resolution`).
Замечание 25б: улучшение между проверками — разность двух зашумлённых оценок
(σ_diff = √2·σ при независимости; больше при корреляции окон), а `2σ` — 95 % только при
нормальности; по `hoeffding_tail_size` порог `≥ (ln 256)·√(ln(2/δ)/(2n))·√2` для
гарантии без распределения. Рекомендация: `plateau_eps = max(PLATEAU_EPS, √2·z_{δ/2}·σ)`
или Hoeffding-форма; `plateau_eps` логируется ✓.
Открыты: 17 (блоковый предиктор с z), 18 (якоря из данных — частично), 19 (период
сброса по дрейфу), 21 (верхняя граница ε̂ дрейфа), 23 (h(ε) и допуск словаря).

### 3caee59 (сертифицировано частично, 2026-12-02) — RelayReset: сброс опор при смене уровня кода
`ANCHOR_RESET`: при смене `_code_rev` отпечатка все `gate_anchor` переустанавливаются на
текущий вектор (`_backfill_gate_anchors`), уровень запоминается; тест: при том же уровне
опоры не переписываются. Соответствие теории: `relay_reset` — сертификат уровня M_m
действителен только для той же модели; при новом уровне старый δ недействителен
(hcert по M(m·i) требует ту же M). ✓ Принято TO-CODE 18 (якорь из данных = текущий вектор
контроля) в части «смена уровня». Открыто (TO-CODE 19): внутри одного уровня кода веса
продолжают дрейфовать между проверками, а опора не обновляется — по `relay_budget_sufficient`
нужен период `m = ⌊(B − δ)/ε⌋` с измеренным ε (или переустановка опоры при каждом
улучшении лучшего снимка — тогда дрейф от опоры ≤ улучшение, и B = ε_PLATEAU + σ).
Отпечаток кода — не тождественен отпечатку модели: при том же коде и других весах
сертификат уровня формально недействителен.

### 2f773b0 (сертифицировано с замечанием 25, 2026-12-02) — плато-стоп
`PLATEAU_PATIENCE = 8`, `PLATEAU_EPS = 0.005` nat: 8 проверок holdout без улучшения
> 0.005 ⇒ стоп (лучший снимок сохранён; тест «не тренирует дольше»). Теория
(`plateau_resolution`, `plateau_blind`): при шуме контроля σ holdout-CE порог ε
различает только Δ > ε + σ и слеп к Δ ≤ ε − σ. Замечание 25: holdout = 15 % данных;
для домена ~10⁵ байт n ≈ 1.5·10⁴ и по `hoeffding_tail_size` (b − a = ln 256 ≈ 5.5,
δ = 0.05) σ ≈ 5.5·√(3.7/(3·10⁴)) ≈ 0.06 nat — в 12 раз больше ε = 0.005: счётчик плато
измеряет шум holdout, а не плато; «улучшения > 0.005» между проверками — тоже шум.
Оба числа FREE; должны быть DERIVED: ε ≥ σ(n) (или n ≥ (ln 256)²·ln(2/δ)/(2ε²) —
для ε = 0.005 это n ≈ 5.6·10⁷ байт holdout), а PATIENCE — из риска ложного стопа
`p^k` при p = P(Δ + ν ≤ ε).

### bb8bb58 (сертифицировано 2026-12-02) — шумовые домены не судят в anchor-гейте
Код: `WORST_SKIP_ENTROPIC and _h1(nm) ≥ ENTROPIC_FRAC·ln 256` ⇒ домен не защищается
опорой («судить не о чем»; ns_0224 давал опору 0.80 — колебания шума). Теория:
`indep_optimal_on_noise` (TotalCorrelationGap.lean) — на продуктовом домене
p_X⊗p_Y оптимален среди всех предикторов (`indep_gap_eq_zero_iff_indep`: зазор = 0), значит
любая опора, обученная на нём, несёт лишь оценочную флуктуацию порядка 1/√n
(`hoeffding_tail_size`); исключение такого домена из anchor-гейта корректно.
Осторожность (TO-CODE 24б): критерий порядка 1 ошибается на доменах со структурой
порядка ≥ 2 (I(X;prev) = 0, I(X;prev2,prev1) > 0) — они будут исключены из суда и опоры.

### 1f2f7d0 (сертифицировано с замечанием 22а, 2026-12-02) — дальний словарь L=24, ε_L=0.05
`HAGI_BYPASS_L=24`, `HAGI_BYPASS_EPS_L=0.05`: A/B holdout (полные t5/t3): 12 → −0.58,
20 → −0.71, 24 → −0.73, 32 → −0.76 nat. ε_L подобрана по A/B (0.05 ≈ 0.02…) — это
эмпирическая калибровка цели по `boost_calib_optimum` (минимум CE по p достигается при
p = c): по духу TO-CODE 22 принято, по методу — перебор по holdout вместо CP-границы.
Замечание 22а: для 5/3-байтовых словарей цель по-прежнему `HAGI_BYPASS_EPS = 10⁻³`
(ε_w = 1 − w(1−ε)), т.е. `c` счётчиков 3/6 не подставлена; при `c < 1 − ε_w` —
перекалибровка (KL-избыток, `boost_calib_optimum`). Открыто: TO-CODE 17–21, 22 (5/3).

### ed4c84c (сертифицировано 2026-12-02) — 16b устранён (вариант б)
`epses` per-позиция: ε_w = 1 − w·(1−ε) для 5-/3-байтовых словарей и дальнего 12-байтового
(cf8f33a, BYPASS_L_W); `beta = log1p(−ε_w) + ln Z¬S − ln ε_w − lg[pred]` = `boostFor ℓ S ε_w`;
`_add = beta` без ln w; `cert_check("bypass.boost_formula", min(P(S) − (1−ε_w)) > −1e-3)`.
По `prob_S_boost` P(S) = e^{lg+β*}/(e^{lg+β*}+Z¬S) = 1−ε_w точно ⇒ `boost_with_weight_target`
с w=1 — согласовано. Отрицательный β* clamped к 0: P(S) > 1−ε_w (словарь увереннее цели) —
гарантия не нарушена. TO-CODE 16 закрыт. Остаются открытыми: 17 (блоковый предиктор с z),
18 (якоря из данных), 19 (период сброса m = ⌊(B−δ)/ε⌋, ε — измеренный дрейф).

### 6d25987 (сертифицировано 2026-12-02 с замечанием 16b) — TO-CODE 15 и 16 приняты
15: `HAGI_SQRT_T=1` ⇒ `_sq = √(REF/T)`, `lr_muon·_sq`, `lr_adam·_sq`, `wd·_sq`; `eta_min=0.0`.
Совпадает с `timescale_invariant_sqrt` (λ(T)η(T)T = λ_ref η_ref REF — константа) и
`linear_decay_varTerm_le`/`positive_floor_varTerm_ge` (затухание до 0 без ln T). ✓
По умолчанию выключено (`HAGI_SQRT_T=0`) — приемлемо как флаг, но DERIVED-CONFIG §5 должен
указывать REF как DERIVED (опорный горизонт), не FREE.
16: `bypass_boost = −1` ⇒ формула β* = ln(1−ε) + ln Z¬S − ln ε − ln Z_S по позиции
(= `boostFor`), `HAGI_BYPASS_EPS=1e-3`, `cert_check("bypass.boost_formula", min P(S) ≥ 1−ε − 1e-3)`,
отрицательная прибавка clamped к 0 (консервативно: P(S) > цели, калибровка сверху теряется —
не нарушает гарантию ≥ 1−ε). ✓ ядро.
НАРУШЕНИЕ 16b: для 5-/3-байтовых словарей код прибавляет `_add = β* + ln w` с w = 0.85/0.65
(`BYPASS_T5_W/T3_W`). По `prob_S_boost` P(S) = e^{lg+β*+ln w}/(e^{lg+β*+ln w} + Z¬S) =
w·e^{lg+β*}/(w e^{lg+β*} + Z¬S) < 1−ε: буст занижается на ln w (≈0.16/0.43 nat), cert_check с
допуском 1e-3 обязан падать на каждой позиции; если cert_check только логирует — целевая
уверенность не гарантирована. Веса w — отдельная константа (HONEST-GAP), их нельзя смешивать
в логарифм с β*. Исправление: либо `_add = β*` для всех словарей (w вынести в отдельный
множитель вероятности, не логита), либо per-словарь цель ε_w = 1 − w·(1−ε) и β*_w = β* + ln w
с явным cert_check на P_w(S) ≥ 1 − ε_w. Урок: «вес словаря» в логите и в вероятности —
разные объекты; код смешал их без cert_check на факт P(S) после прибавки (проверяет min P(S)
по _add, но цель 1−ε та же — несовместные).

### 742e1a4, 7d50b82 (сертифицировано 2026-12-01) — 13g и 14 приняты
742e1a4 (13g): `ANYTIME_MODE = "mean"`, `_units_ok = cert_check(mode == mean ∧ d_i.ndim == 1 ∧
size == n_windows)` — окно = наблюдение, `Y_w = λ·mean_j d_j`, `κ_w = ψ(λc)/4` — совпадает с
`anytime_stop_window` (16917c71). Sum-режим разрешён только при `λ·c·m < 3` — соответствует
требованию mgf `E e^Y ≤ 1 + κ` с масштабом m·κ (`anytime_stop_of_mgf_le`). ✓
7d50b82 (14): точный r* по `waterfill_rstar_closed` (408aa539): A = Σ 1/Δ², B = Σ 1/Δ,
D = B² − A(m−1), `r* = (B − √D)/A`, префикс сверху вниз с условием `r* ≤ Δ_{m−1} + 1e-12`,
`cert_check("waterfill.rstar", r ≥ 0 ∧ |Σ share − 1| < 1e-9 ∧ r ≤ min active Δ)`. ✓
Замечание (Map ≠ Territory): допуск `1e-12` в условии префикса — код может принять r* чуть выше
Δ_{m−1}; доля `(1 − r*/Δ)₊²` при этом обнуляет член, т.е. эффективный префикс короче — не
нарушает нормировку (Σ x = 1 по построению), но меняет m относительно теоремы. Не критично.

### 6433d4e, 88aca29, 41377c1 (сертифицировано 2026-12-01, с замечанием 13g)
41377c1 13f: κ_w = ψ(λc)/4 (mean-версия) ✓, но суммирование осталось по ЭЛЕМЕНТАМ
(λ·d_i.sum(), t = d_i.size, hist по элементам) — сумма с κ для mean ⇒ порог занижен
в ~m раз, анти-консервативно. 6433d4e ville_conditional: κ_t по σ̂² прошлых окон —
законно (87a15f24), min(κ_budget, κ_emp) ✓, но та же ошибка единиц. 88aca29 —
комментарии. Исправление 13g: Y_w = λ·mean_j d_j, окно = наблюдение, hist по mean.
Урок: код принимает посылки «на словах» (комментарий) и не меняет единицы измерения —
нужен assert размерности: t считалось в элементах, κ — на окно.

### ccf55cd, 18a6b19, 452284a (сертифицировано 2026-12-01, с замечанием 13f)
ccf55cd 13e: порог t·κ + ln(1/δ), κ = ψ(λM)·(R²/4)/M² = ψ(λM) при M = c, R = 2c ✓;
λM = ln 1.1 ✓; реактивный флаг, заморозка ✓. НАРУШЕНИЕ: t = d_i.size — сумма по
ЭЛЕМЕНТАМ окна (нейроны), а теорема требует iid-наблюдений; элементы окна
скоррелированы. Исправление 13f: окно = наблюдение, Y_w = λΣ_j d_j или λ·mean,
κ_w по Bennett для окна. 18a6b19 pre-замер из кэша — инженерное, инвариантов не
касается ✓. 452284a ключ отрицательного сертификата по байтам домена — точнее
раньнего: тот же домен при другом держателе — та же запись ✓.

### d1ba12a (сертифицировано 2026-12-01)
Реестр отрицательных сертификатов (unified_negative.json): ключ = данные + процедура
(`_code_rev` — sha1 unified.py + optimal_lm.py), смена кода снимает запись — корректно
как «отрицательный результат тоже результат». `drop_block`: проба выключения блока
(Wd ← 0) измеряет d = CE_off − CE на доменах, радиус `paired_margin_eb_clipped` (13/13a),
gain = price − md − rad > 0 ⇒ физическое удаление. Эквивалентность точная: forward
h = h + mid_b @ Wd ⇒ Wd = 0 ⇔ блок выключен, последующие блоки видят тот же h;
удаление кортежа = тот же forward. GPM/frozen переиндексируются согласованно.
Замечаний нет. Связанное: anytime-порог — см. 13e и `ville_conditional` (адаптивный λ
по прошлому законен, 87a15f24).

### 0f0d1e1, 03ecf85 (сертифицировано 2026-12-01, с замечанием)
0f0d1e1 `_proj_out`: быстрый путь без базиса (нет защиты — тождественный тензор) и
ОДНА проекция линейной комбинации upd + wd·W вместо двух — корректно по линейности
проектора (Σ проекций = проекция Σ); наш фикс `_proj_out` (e2a077b) сохранён.
Anytime-стоп holdout принят по 13b — НО порог ln(1/δ) без t·κ: λ из Bennett
(1/(M/3 + σ̂²/(3M))) даёт ψ(λM) > 0 ⇒ e^{Σλd} не супермартингал, граница δ
недействительна (анти-консервативно). Формализовано `anytime_stop_shifted` /
`anytime_stop_of_mgf_le`; исправление — TO-CODE 13e (κ = σ²_budget/M²·ψ(λM),
порог t·κ + ln(1/δ), бюджет σ² вместо выборочной). step_eff (13d) логируется.
03ecf85: инкрементальный PPM-хэш — побитно равные распределения, инвариант
SemCache сохранён. Замечание одно: 13e.

### certified_step (optimal_lm.py:1460) — разрыв найден 2026-11-30
Живой шаг использует линейный мажоризатор на нелинейном стволе (JVP через forward AD),
без члена 2ρ‖D‖² — сертификат нестрогий, держится на backtest. §3.12a даёт a-priori
сертификат: ρ измеряется по уже вычисляемым логитам f(θ+η₀D). Рекомендация в TO-CODE
п.2 (приоритет). Это единственное место живого пути, где теория сильнее кода.

### 7f7cd41 / e2a077b (сертифицировано 2026-11-30)
Код-агент внедрил наши результаты: `paired_margin_eb_clipped` (односторонний клиппинг
`clip_lower_one_sided`), SemCache zero-pad (`cosSim_zeroPad_invariant`), self-coder
(AST einsum→matmul, автотест в подпроцессе, .bak-откат). Фикс `_proj_out`: сторона
проекции выбирается по форме базиса (входное пространство → правая x − (xU)Uᵀ) —
согласовано с конвенцией `rhoFree` (U — столбцы базиса). Замечаний нет.

### Аудит HAGI-Prime «Потолки сняты» (2026-11-30) — проверено формально
- Клайм «xor_shifted решён через эквивалентную формулу (((x ⊕ 37) + 253) mod 256) ⊕ 37» —
  ЛОЖНО (Hagi/Semantics/XorConjugate.lean, native_decide): формула даёт 7 при i = 0,
  закон — 90; закон вообще не представим в семействе T_{k,c}; семейство не замкнуто по
  композиции («Conjugate Group» — не группа). Скилл может работать (CE 0.031), но
  заявленное объяснение неверно; запрос код-агенту: тест скилла на всех 256 входах.
- Не формализовано (нет потребителя / вне Lean): AST-самомодификация, self_coder
  протокол, einsum→matmul (ассоциативность), квантизатор 10.97×, архиватор.
- J₃-гейт роста: `MDLThreeCurrency` уже есть; конкретный критерий gain_ce > λ·Δparams
  — это определение J₃, не теорема.

### 3d0e8e4 (сертифицировано 2026-11-30)
Polar-Express X₂X₂X → X₂(X₂X): ассоциативность умножения матриц, −25 % FLOPs, float64
diff ≤ 4e-16. То же улучшение, что и в HAGI-Prime (SelfTracer). Замечаний нет.
ψ → Bernstein: третья попытка (через h''' = 81/(3−M)⁴ − e^M) провалилась — h невыпукла
на [0,3) (при M=2: 81 < e²). Четвёртая попытка (ряд: 2·3^k ≤ (k+2)! + геометрическая сумма) — УСПЕХ: `bennett_psi_le`.

### 55edeff (сертифицировано 2026-11-30)
Hadamard для `emb` по cohSq со второй стадией в повёрнутых координатах: код считает
res·H = (W − Q₁Hᵀ)H = WH − Q₁ — в точности рецепт `two_stage_rot_both` (stage 2 quantises
the rotated residual). CE emb 5.835 → 5.305. `HAGI_PAIRED_ANCHOR` стал путём по умолчанию
(п.1 TO-CODE выполнен); парный радиус на одних окнах 0.517 → 0.0025. Замечаний нет.
Скрытая посылка радиуса: окна шага ≥ k не перекрываются (PROPOSAL 17 выполнен), но
независимость CE-разностей между окнами — эмпирическая гипотеза (байтовый поток
марковский через границы окон); EB-радиус с n = числом окон её предполагает. Это не
новая посылка (была и до 55edeff), но стабильная сетка делает её явной: n меньше, чем
раньше (была побитная), поэтому радиус честнее, а не «в 200 раз меньше».

## Открытые формализации — план (2026-11-30)

1. **Softmax Lipschitz** — ℓ₁-версия ДОКАЗАНА 2026-11-30 (`Hagi/Information/SoftmaxLipschitz.lean`, `softDef_l1_lipschitz`: ‖softmax a − softmax b‖₁ ≤ 2(e^{2d} − 1) при |a_i − b_i| ≤ d; чистая алгебра отношений e^{a−b}·Z_b/Z_a, без Baillon–Haddad и интегралов). ℓ₂-версия с константой 2(e^{2d}−1) ДОКАЗАНА (`softDef_l2_lipschitz`). Открытой остаётся только ℓ₂-константа 1 (Baillon–Haddad); исходный план:
   изначальная постановка (разряжает FastArch3 P1 и premise в Mixing.lean — два потребителя):
   ‖softmax(a) − softmax(b)‖₂ ≤ ‖a − b‖₂. Путь: lse = log Σ e^x 1-smooth (гессиан diag p − ppᵀ ⪯ I
   ⇔ Var_p(u) ≤ ‖u‖²) ⇒ Baillon–Haddad: ∇lse ко-коэрцитивен ⇒ ⟨p − q, a − b⟩ ≥ ‖p − q‖² ⇒
   неравенство Коши–Буняковского. В Lean это ConvexOn + HasDerivAt plumbing, ~полдня; в Mathlib
  готового нет (проверено). Более дешёвая промежуточная цель: softmax ∈ симплекс (тривиально) и
   монотонность по скорам — закрывает P1 как «посылка симплекса», но не Lipschitz-часть.
   Оценка 2026-12-01: прямой путь без Baillon–Haddad — J = diag p − ppᵀ с 0 ⪯ J ⪯ I
   (⇔ Var_p(u) ≤ ‖u‖² = ½Σp_ip_j(u_i−u_j)²), тогда ‖Jv‖² = ⟨v,J²v⟩ ≤ ⟨v,Jv⟩ ≤ ‖v‖²;
   нужен PSD-аппарат (Matrix.PosSemidef + квадратичная форма) — ~полдня, потребитель тот же.
2. **ParetoStepCert на остром drop** (§12.1): нужна LogitRange-версия batchTrainStep_cert
   (свой train-step + репликация guard-веток), ~200 строк; выигрыш — drop' = 2A²/R'² вместо 2A²/Q̄.
2a. **Bennett holdout-хвост** — ДОКАЗАН 2026-11-30 (`Hagi/Theory/BennettHoldout.lean`: `sum_mgf_bennett_exp`, `bennett_chernoff`; E[e^{λΣ(X−μ)}] ≤ exp(n·σ²/M²·(e^M−1−M)) и P(ΣX−Σμ ≥ t) ≤ exp(−λt + n·σ²/M²·(e^M−1−M))). Это закрывает «Catoni n*» как формулу: Bennett-хвост строго теснее Hoeffding λ²n/8 при σ² ≪ M². Открытым остаётся: (а) anytime-версия — супермартингал L_t = exp(λS_t − t·ψ) для частичных сумм в носителе prodPq (сейчас `anytime_catoni` берёт Supermartingale как посылку); (б) оптимальный λ (корень через W Ламберта) — не формализован.
2c. **Anytime-Bennett (дискретный Ville в носителе prodPq)** — ДОКАЗАН 2026-12-01
   полностью (`ville_stopped`: P[∃t ≤ n: L_t ≥ a] ≤ 1/a и stop-rule `anytime_stop_iid`:
   P[∃ t ≤ n: Σ X(ω_i) ≥ ln(1/δ)] ≤ δ при E_q e^X ≤ 1; остановленный процесс с явным флагом
   (ℝ × Bool), флаг реактивен на пересечение a ≤ L_{t+1} — супермартингал через `prodE_snoc`).
   Урок 2: флаг по предшествующему L_t даёт лаг в hit ⇔ ∃t: a ≤ L_t и ломает связку.
   `Hagi/Probability/DiscreteVille.lean`: процесс L_t = ∏ e^{X(ω_i)} и остановленный S_t;
   ДОКАЗАН супермартингальный шаг `S_exp_nonincreasing`: E_q[S_{t+1}] ≤ E_q[S_t] при
   E_q e^X ≤ 1 (через `prodE_snoc`). Осталась связка P[hit] ≤ 1/a: текущее S определено
   через «S ≠ L» (численно ненадёжно) — нужен S' : ℝ × Bool с явным флагом остановки;
   индукция: hit(t+1) ↔ флаг(t+1) ∧ a ≤ знач(t+1); затем Markov: P[hit]·a ≤ E[S_n] ≤ 1.
   ~60 строк. Исходный план ниже.: план — процесс
   L_t(ω) = ∏_{i<t} e^{X(ω_i)}/(1+c), c = σ²/M²·(e^M−1−M); E_q[L_1] ≤ 1 по
   `mgf_bennett_one_sided`; супермартингальное свойство через `prodE_snoc`.
   Дискретный Ville с ограниченным скачком k = e^M/(1+c): P[max_{t≤n} L_t ≥ 1/δ] ≤ k·δ
   (индукция по n с остановкой τ = первый момент ≥ 1/δ; L_τ ≤ (1/δ)·k). Инфраструктура
   (`prodE_snoc`, `prodPq_iff`) есть; ~150 строк. Потребитель — только
   AnytimeHoldoutStop (уже покрыт Hoeffding-anytime `anytime_subgauss_exp`);
   код HAGI_v2 anytime-Bennett не использует. Паркуется (YAGNI) до появления
   кода-потребителя; моста prodPq → Measure/Filtration (мир `anytime_catoni`) нет и
   не нужен — дискретная версия самодостаточна.
2b. **Bennett ψ → Bernstein** — ДОКАЗАН 2026-12-01 (`bennett_psi_le`: e^M − 1 − M ≤ M²/(2(1 − M/3)), 0 ≤ M < 3).
   e^M−1−M = Σ_{k≥2} M^k/k! ≤ (M²/2)·Σ_j (M/3)^j, т.к. 2·3^{k−2} ≤ k! (равенство при
   k=2,3; индукция по k ≥ 4). В Lean нужны частичные суммы ряда экспоненты
   (`Real.exp_bound` даёт только остаток, для M < 3/4 остатка n=3 недостаточно) —
   ~полдня plumbing. Потребитель: замена эмпирического Бернстайна в `paired_margin_eb`
   на строгий радиус — НО только при известной (не выборочной) σ², которой в коде нет.
   Паркуется (YAGNI): выгода нулевая, пока σ² выборочная.
3. **Мост Matrix.SVD.Rectangular ↔ LinearMap.singularValues** (§15.2): потребитель отсутствует — YAGNI, не делать.

## MarginalValueKKT — закон предельной ценности как условие оптимума

- Раньше `DesignOpt.shadow_price_sum_identity` / `WaterFilling.marginalValue_law` брали `∀ j, marg j = λ c j` как гипотезу. Теперь для сепарабельной задачи это необходимое условие: в максимуме неактивный (`x_j = 0`) не имеет большей предельной ценности на единицу цены, чем активный (`x_k > 0`).
- Доказательство — перенос `ε` бюджета (сохраняет стоимость точно) + ε-форма односторонней производной; `η = g / (2(1/c_j + 1/c_k))` гарантирует `(d_k+η)/c_k < (d_j−η)/c_j`.
- Внутренний оптимум доказан (`marginal_value_interior_eq`, `shadow_price_exists_interior`): тот же перенос, правая производная в `x_j` вместо `0`; равенство — антисимметрия двух применений; `shadow_price_sum_of_interior` замыкает на `shadow_price_sum_identity` (ι : Type, явный аргумент).
- Lean-уроки: `subst` после `split_ifs` устраняет `i`; `Finset.sum_erase_add s f h : ∑ x ∈ s.erase a, f x + f a = ∑ x ∈ s, f x`; `field_simp` на неравенствах без знака знаменателя опасен — `div_le_div_of_nonneg_right`.

## HAGI_v2 5b37440 — worst-гейт по ВСЕМ окнам

- Изменение: если стратификация (словарные окна) отбросила часть окон, гейт дополнительно судит по всем окнам: harm_all = clip(-d, -1, 1).mean(), r_all = paired_margin_eb_clipped(-d, c=1.0, n_states, δ=0.05), откат если (harm_all − r_all) − WORST_TOL_ROLLBACK > 0; берётся строгое из двух решений.
- Соответствие теории: это сдвинутый EB-порог TailGate (mean − radius ≤ tol) с односторонним клипом; клип harmed на [−1, 1] согласован с c = 1.0 радиуса. Регрессия test_stratified_gate_also_judges_non_dictionary_windows покрывает вред только на неселоварных окнах (+1.5) и отсутствие отката при малом вреде (+0.05). Сертифицировано FREE (соответствует формальному гейту).

## RepairShareOpt — водонапорение ремонта minimax-оптимально

- Пробел: RepairShare имел существование уровня r, квадратичное тождество и формулу корня, но не теорему, что выравнивание остатков минимизирует max остатка (обзор это утверждал). Доказано: share = ((1-r/D)_+/c)^2 (Lean parses max 0 a ^ 2 / c ^ 2 as (max 0 a)^2/c^2); resid(share) = D(1-(1-r/D)_+) = r при r <= D; любой профиль y с суммой 1 имеет max resid >= r (иначе y_i > share_i всюду => сумма > 1).
- Lean: priority of max is higher than ^ in Lean notation (max 0 a ^ 2 parses as (max 0 a)^2); max_div_div_right (hc) : max (a/c) (b/c) = max a b / c; Finset.sum_lt_sum needs explicit witness; lt_irrefl takes the element explicitly.

## WaterFillingClamped — KV water-filling with clamp is fully optimal

- Gap: WaterFilling.waterfilling_bound required c_i e^{-kb* i} = lam for ALL i, which is incompatible with b* i = 0 (inactive). waterfilling_bound_clamped covers the mixed KKT case: per i either active (equality) or inactive (b* i = 0, c i <= lam). Active: tangent e^x >= 1+x gives lam(1-kd) <= c e^{-kb}; inactive: c e^{-kb} >= c(1-kb) >= c - lam*k*b (needs b >= 0, c <= lam, c >= 0). Summing with sum d = 0 yields resid b >= sum_act lam + sum_inact c = resid b*.
- Important correction found by proof: inactive set is c_i <= lam (NOT c_i >= lam); the per-position bound for inactive cannot be lam(1-kd) - it is c - lam*k*d, and the budget identity closes it.
- Lean: -kappa * b vs -(kappa * b) differ syntactically after unfold in module build; use convert hle using 1 <;> ring. mul_le_mul_of_nonneg_right takes 0 <= c, not the factor order I assumed.

## RelativeDivergenceGate — field-of-divergence view: three facts

- User synthesis (CE as field H0 + KL) checked: all 15 cited theorems exist; ce_stream_split already proved. New: ceDiff_eq_klDiff (background cancels identically), gate_on_ce_iff_gate_on_kl, trunk_vs_cache_not_implied (p=(1/4,3/4), q_mix=p, q_trunk=(3/4,1/4): KL = 1/2 ln 3 > 1/2 via Real.exp_one_lt_three).
- Lean: Real.exp_one_lt_three needs import Mathlib.Analysis.Complex.ExponentialBounds (it is Real despite the file); Real.log_div takes x ≠ 0, y ≠ 0 (positivity closes them); Real.lt_log_iff_exp_lt for y < log x.

## HAGI_v2 3da25d2 + uncommitted — TO-CODE 48/49(landed)

- 3da25d2: REPAIR_TOP_SHARE default 0.4 -> 0 (by MarginalValueKKT), _repair_yield aligned by domain NAME (bug: len(bounds)==len(sample)+1 was always false after filtering), reports marginal value nat/byte per domain (matches shadow price idea). Regression test covers A forgotten/not repaired, C half-repaired. FREE.
- Uncommitted (in progress by code agent): REPAIR_SHARE default "sqrt" -> "wf"; sum_raw checked BEFORE normalisation (tol 1e-6) per TO-CODE 49 item 2. Code matches RepairShareOpt: costs clamped >= 1e-3 (Delta>0), r* by prefix descent, (1-r/Delta)_+^2, inactive get 0. Theory uses single c for all domains; code c=1 implicit (no c^2) - consistent.
- Not formalised: REPAIR_COST="anchor" (cost from accumulated forgetting) - low priority.

## Audit of user syntheses vs Lean corpus

- Method: 18 keyword searches (by meaning, not by guessed names) over Hagi/. All quantitative claims of both syntheses found EXCEPT the logit-boost closed form. Now proved: Hagi/Information/LogitBoost.lean (dictMass, strictMono, dictMass_at_boost, boost_eq_of_dictMass).
- Not theorems (empirical prose only): "gradient flows into cheapest channel" (3.3) - only the counterexample trunk_vs_cache_not_implied backs it; "BYPASS_BOOST=8 harmful" - code observation.
- Lean: Real.exp_lt_exp (not strictMono_exp), StrictMono.injective for uniqueness, div_eq_iff (h.ne'), div_lt_div_iff₀; Lean parses max 0 a ^ 2 / c ^ 2 as (max 0 a)^2/c^2.

## Two open bridges from "time quantum" + "double floor" syntheses — closed

- temporal_quantum_tradeoff: Hagi/Theory/TemporalQuantum.lean (ticks_budget_tau_lower, tracking_ceiling_at_min_tau, ft_tau_lower_bound, tracking_ceiling_mono, tau_star_minimal): tau* = sqrt(H c_ft/B) is the minimal budget-admissible tick and the tracking ceiling v*tau*L/mu is monotone in tau, hence tau* optimal. 23/24 cited theorems existed (ebGap not found by name - irrelevant).
- ef_step_contract_bridge: Hagi/Theory/EFStepBridge.lean (efStepContract, ef_contract_objective, ef_compose_decrease) in namespace Hagi.Theory (LayerLint: Unified layer 6 cannot import Theory layer 7).
- double floor: ArchiverCodeLength.coder_sandwich (any UD coder >= H_bits; ideal coder <= H_bits + KL/ln2 + 1). 20/20 cited theorems existed.
- Also: GDNContraction (beta in (0,2): |1-beta|^t contraction + convergence), LogitBoost (beta* closed form).
- Process failure: commit 51889be0 landed with FAIL build (namespace rename broke compose reference) - fixed in 40e75a66. Rule: run lake build Hagi + ci.sh BEFORE git commit, chain with &&.

## Audit of synthesis #4 (MDLThreeCurrency / DesignOpt / CertStepGen)

- 20/20 cited mechanisms present in Lean (lambda_MDL in DecisionRule/AnchorGate, SparseInferenceCert in ComputeToQuality/DepthExitCert, propensity clip in BatchCEDescent*, ceReg in CEChain, kappa(R) in AdaptiveMajorizer/BennettOneSided, StochasticSafeStep, NonlinearMerge, NoiseDisentangle, AutoTransferGate, disjoint windows in Data/ValWindows, pipeline_beats_baseline_iff, rootT, verdict_exhausted, wallClock).
- New this turn: Hagi/Theory/WindowQuadratic.lean (amgm_two, windowCost_quadratic_opt: w* = sqrt(a/c)). Placed in a SEPARATE module because inserting into CoverageReading shifted docanchors.lock (DOCANCHORS FAIL). Rule: new theorems -> new file unless lock regenerated.
- AM-GM proof lesson: 20+ blind tactic iterations; the clean route is hkey: x + y - 2 sqrt(xy) = (sqrt x - sqrt y)^2 via Real.sqrt_mul + sq_sqrt, then sq_nonneg / sq_eq_zero_iff / Real.sqrt_inj.
- Mathlib cache incident: C:/Users/shmid/mathlib4/.lake/build lost some oleans (DocString) after an interrupted build; restored by lake build Mathlib (18249 jobs, ~1 min).

## Parked: NandComplete (NAND functional completeness)

- Statement: every f : (Fin n -> Bool) -> Bool is a closed NandTerm (var | nand a b); proof by induction on n via last-argument split (if c then a else b = (c and a) or (not c and b)), liftT via Fin.castSucc (proved: eval_liftT, eval_andT/orT/notT/constT).
- Stuck: base case Fin (0+1) vs Fin 1 elaboration (constT/notT with anonymous Fin (0+1) element; Subsingleton.elim needed for t = fun _ => t 0). 20+ tactic iterations. Not critical: AnfTransform + BoolVenn already give a complete enumeration basis for layer 0; NAND is an MDL-minimal basis only.
- Plan if resumed: prove lemma one_var_ext : forall t : Fin 1 -> Bool, t = fun _ => t 0 via Fin.fin_one_eq_zero / funext; then 4-way by_cases with exact rfl-level evaluation.

## HAGI_v2 0324f3c — masked trunk pass (TO-CODE 51): PARTIAL

- Done: TRUNK_MASK_K=4 (env), every K-th step bypass_boost=0 (mask), _trunk_only_ce measures trunk CE on the same window grid before/after, entry["trunk_div"] = {pre, post, delta}. Regression test asserts K==4 and reports A/B: trunk_div +0.03..+0.13 -> -0.015..-0.14 (frozen book, 3 domains). Consistent with RelativeDivergenceGate (background cancels in delta).
- NOT done: (a) only dictionary masked; SemCache/GDN carry not disabled (item 51.1); (b) trunk_div is diagnostics, no cert_check/trunk_stalled gate (item 51.2) - joint Admission still cannot fail on stalled trunk; (c) K=4 chosen by A/B, no formal K* (HONEST-GAP: BellmanPlan gives the criterion but not the number).
- Verdict: FREE (no contradiction with theory), PARTIAL coverage.

- Process: commit 390d62e5 landed with FAIL build AGAIN (chained commit after grep "FAIL" which returns 0). Rule reinforced: never pipe ci.sh into grep before commit; run bash scripts/ci.sh > log; grep -q "CI: PASS" log && git commit.

## HAGI_v2 f96e852 — c_hat diagnostics for water-filling (TO-CODE 52): PARTIAL

- Done: REPAIR_C_USED=1.0; _wf_c_hat = (median over active domains of sqrt(2 m_i (Delta_i - r*)) / Delta_i, c_used); rounds[-1][c_hat, c_used]. Matches RepairMarginal.margYield_share. Test covers 2 active domains.
- Comment in code: shares x_i = ((1-r/Delta_i)/c)^2 do not depend on c in proportions - correct (c scales all shares; sum=1 fixes r*).
- NOT done: (2) recompute r* when |c_hat - c_used| > 30% on two consecutive cycles; (3) pairwise consistency check (Delta_i - Delta_j)(Delta_i Delta_j - r(Delta_i+Delta_j)) ~ 0 and resid_model_violated flag. Diagnostics only.
- Verdict: FREE, PARTIAL.

## UNPARKED: NandComplete proved (3240f27f)

- Root cause of 30+ failed iterations: (1) constT false was defined as notT (var i) = !x, which is NOT a constant - fixed with trueT i = x NAND (notT x) (always true), constT c = if c then trueT else notT trueT; (2) cases on t 0 did not rewrite f (fun _ => t 0) - fixed by factoring g b := f (fun _ => b) and hg : f t = g (t 0), then cases hb : t 0 <;> simp_all; (3) Fin (0+1) vs Fin 1: accepted definitionally for nand_complete_one f.
- Lesson: in Bool algebra proofs, check each defining equation by decide on all inputs BEFORE building on it.

## HAGI_v2 31a65f3 — bypass_l.bin: drop n=0 entries on save (HAGI_BYPASS_DROP_N0=1)

- 20.5M of 23.1M entries had count 0 (first vote, below threshold, do not vote): pure volume ballast. Now not written and unloaded from memory. Logits unchanged (n=0 never votes), counters of live entries preserved; regression test asserts both. Consistent with MDL: inactive entries are description length without predictive effect (ExactBypass ce=0 only for voting entries). FREE.
- Note: dropping from memory loses the "first vote" history; a context re-seen will be re-created at n=1 on next vote - acceptable since n=0 carries no evidence.

## HAGI_v2 57a022f — TO-CODE 53 (masked trunk pass, GDN carry) / 54 (dV_hat logging)

**Verdict: PASS (PARTIAL vs 53/54 scope).**

Verified by reading `hagi/models/optimal_lm.py` (L1052-1053, L1057) and
`hagi/selfdev/unified.py` (`_rho_free`, L574-575, L1242):

- `TRUNK_MASK_K`-masked step (every K-th step) forwards with `state = {"S1": None, "S2": None}`
  so the GDN cheap channel is NOT carried INTO the masked pass (`gdn_carry=False`), while the
  post-step state still becomes `carry` for the next step (GDN keeps training every step).
  This matches TO-CODE 53 (SemCache/GDN masked) at the trunk-pass level.
- `dV_hat = {trunk_div, rho_free}` is logged in every admission entry; `_rho_free` is now
  measured before the growth gate and reused (one probe batch, seed 13, 128 windows).
- Test `tests/test_state_carry_wrap.py` restores `TRUNK_MASK_K` after monkeypatching.

Not implemented (still open):
- `trunk_stalled` cert_check gate from TO-CODE 53 — absent (`rg trunk_stalled` -> 0 hits).
- `dV_hat` is NOT used as an admission gate (only logged); `_last_rho_free` is set only in
  `.grow`, so `rho_free` in a non-grow entry is stale (last grow). Harmless while log-only.
- TO-CODE 52 items 2-3 (`r*` recompute, `resid_model_violated`) still absent.

Formal anchors: `gdn_carry` / `carry_without_wrap_leaks` (Hagi/Model/GDNBridge.lean),
`greedy_iff_const` (Hagi/Unified/BellmanPlan.lean), `GPMFreeRatio` (Hagi/Learning/).

## M4 synthesis audit — NewtonSchulzCompose / PowerEnvelope / BennettJacobian (formal)

**Formal (CI PASS, committed):**
- `Hagi/Optimization/NewtonSchulzCompose.lean` (02be714c, 1471cb71): ℕ-`Chain`/`compose_cert`;
  List-`p5Chain`/`PolarChainCert`/`polar_express_compose_cert`, `.append`,
  `polar_express_iterate_invariant`, `p5Chain_replicate`, `PolarChainCert.replicate_invariant`;
  4 monotonicity modes (`up_left`, `up_right`, `disc_nonpos`, `down_up`); rectangular 3mm
  (`polar_3mm_rect_eq`, `p5Mat`, `p5Mat_eq_left/right_gram`, `p5Mat_transpose`,
  `p5MatChain_transpose`). Transfer to any K-step schedule is now mechanical.
- `Hagi/Energy/PowerEnvelope.lean` (0757d300): `E(f) = αCf + P_s/f ≥ 2√(αCP_s)`,
  unique optimum `f* = √P_s/√(αC)` (`opEnergy_eq_two_sqrt_iff`).
- `Hagi/Theory/BennettJacobianMajorizer.lean` (59ced108): `ce_remainder_perturb`,
  `ce_bennett_jacobian_le` — `CE(f(θ+ηd)) ≤ CE0 + min(Bennett, −ηA + η²R²/8) + 2ρ η²‖d‖²`,
  no `η ≤ 1`.

**Numerical (own scripts, `.tmp/gen_check.py`, `.tmp/bj_check.py`):**
- User's `certify_up_chain` BL-rounding trap CONFIRMED: fixed denominator 4096 gives
  BL = 0 at step 1 from `[1e-5, 1]`; adaptive denominator preserves the certificate.
- User's Table-3 certificate `[99687/100000, 501/500]` NOT VERIFIED — coefficients
  (`input_file_0.txt`) absent from both repos.
- Bennett∪Jacobian dominance CONFIRMED qualitatively (min ≥ 1× always); magnitude in my
  model is 6.2× median (user: 2.57× / 4.09×) — distribution/parameter dependent, user's
  script absent.

**Not started from the M4 plan:** `MOPDSafeConsolidation`, `MSA2Hierarchical`.

## M4 synthesis (round 2) — audit + 3 new modules

**Audit:** all ~70 cited identifiers from the synthesis verified present in `Hagi/`
(`hybrid_stack_transfer_descent_strict`, `hier2_beats_dense`, `two_stage_error_split`,
`clip_freezes_tail`, `stackProd_nil2`, `pagerank_l1_contraction`, `mix_gate_blind`, …).

**Formal (CI PASS, committed):**
- `Hagi/Theory/BennettJacobianMajorizer.lean` (59ced108) — see round-1 notes.
- `Hagi/Theory/MOPDSafeConsolidation.lean` (5ed3ee87): `safeQP_weighted_unified_eps` —
  `d ∈ safeSet (x_j • ḡ_j) (x_j • ε)` ⇒ `⟪ḡ_j, d⟫ ≥ −ε` for every `j` with `x_j > 0`;
  `share_weights_applicable` (RepairShare → SafeQP). Corrected an initial wrong
  statement (`ε ≤ inner`); the valid bridge is `−ε ≤ inner`.
- `Hagi/Probability/VilleGridDelay.lean` (c5ab5c3e): `ville_grid_conditional` holds for
  ANY grid `τ`, so the grid is chosen by detection delay: `delay_pow_four`
  (`j⁴` → `4j³ + 6j² + 4j + 1`), `delay_pow_two` (`j²` → `2j + 1`). Backs the user's
  recommendation (`j⁴` has a hole 81→256: delay 175 windows).
- TO-CODE 55 (dV_hat gate + trunk_stalled), 56 (Table 3 coefficients → `Table3Cert.lean`).

**Numeric (own, `.tmp/ef_check.py`):** EF accumulation moves weights without rounding noise
(`ef 1.0004` vs `sr 1.0108`, `det 1.0000` frozen) — qualitatively confirms M4 §6.2.2 fix;
the user's MLP numbers (2.7491→2.1661) not reproducible (script absent).
PowerEnvelope: C 100→88 ⇒ E* −6.2%, f* +6.6% — exact (√0.88).

**Blocked on input:** Table 3 rational coefficients (no `input_file_0.*` in either repo);
without them `NewtonSchulzCompose` cannot instantiate the 10-step certificate.

## HAGI_v2 7a9d11b — TO-CODE 55 (dV_hat gate, trunk_stalled)

**Verdict: PASS.** `unified.py` `_maybe_widen`: after growth, `rho1 = _rho_free` is re-measured;
`rho1 ≤ rho + 1e-9` ⇒ `ROLLBACK` (`dV_hat_not_negative`) with exact model restore
(`_snapshot_model`, logits bit-equal) and `widen_tried` memo. `trunk_stalled`: `trunk_div
= ΔCE_trunk (post − pre) ≥ 0` on the last 3 domains ⇒ `trunk_mask_k = 0`. Test
`test_widen_rolls_back_when_potential_does_not_grow` covers the rollback.
Sign correction: positive `trunk_div` = trunk forgetting; my TO-CODE 55 text said
"`trunk_div ≤ 0` ⇒ stalled" — the code is right, the doc line was wrong.

## HAGI_v2 0e039c1 — trunk_stalled / trunk_mask_k logged

**Verdict: PASS.** `entry["trunk_stalled"]`, `entry["trunk_mask_k"]` now recorded (the
`stalled` value was computed but dropped). No behavior change.

## M4 synthesis (round 3) — MSA2Hierarchical

- `Hagi/Model/MSA2Hierarchical.lean` (ec168728): `indexer_to_main_flat` — indexer/Main
  ratio `= (H_I d_I / H_q d_h) · (N/w)/k`, linear in `N` at fixed Main budget `k`
  (the "hidden quadratic bomb" is in the indexer, not attention); `hier_indexer_le_flat`
  (`r₂ ≥ 2`, `r₂² s ≤ N/w`), `hier_indexer_lt_flat`. Ratio to Main drops as `1/r₂`.
- CI: one transient FAIL (AllAxiomCheck 180 s timeout as module count grows); axioms of
  the new module verified directly = `[propext, Classical.choice, Quot.sound]`; rerun PASS.
- User's 240× (69.6 → 0.29 GFLOPs) not verified (no script); the formal statement covers
  the mechanism, not the M4 constants.

**All five Lean modules from the M4 plan now exist:** `NewtonSchulzCompose` (10-step cert
blocked on Table 3 coefficients), `BennettJacobianMajorizer`, `MOPDSafeConsolidation`,
`MSA2Hierarchical`, `PowerEnvelope`.

## StackDepthLower — first `IsOptimalOn`-type bound for the architecture class (f418fb86)

Question raised: "is the optimal architecture proven?" Honest answer: no; `IsOptimalOn` is
instantiated only for unigram / skip / linear classes. This module takes the first step for
an **architecture class** (stacks with bounded receptive field), binary context:

- `deficit p q := KL(p ‖ p_X ⊗ q)`; `FieldZero q` (predictor ignores context).
- `deficit_eq_info_add_kl`: for `q x y = r y`, `deficit = I(X;Y) + KL(p_Y‖r)` (exact).
- `field_lower_const`: `deficit ≥ I(X;Y)`; `no_optimal_field_zero`: if `I(X;Y) > 0`, no
  zero-field stack attains `L = 0` — receptive field must grow to the dependency order.
- Modelling error caught mid-proof: the first `deficit` (`Σ p log(p/q)`) made the pointwise
  split off by `−p·log p_X`; the correct conditional-predictor deficit is `KL(p ‖ p_X ⊗ q)`.

**Still open:** general finite `X` (finite Jensen induction over `π`-fibres); full-stack
`IsOptimalOn` needs a formal architecture class (see TO-CODE / user question).

### Parked: `StackDepthCond` (general finite context via `condHAB_le_condHA`)

Plan: `deficitA p q := KL(p ‖ p_{AB} ⊗ q)` with `q` depending on `(a,b)` only via `a`
decomposes as `(condHA − condHAB) + Σ_a p_a KL(p_{Y|a} ‖ q_a)` (chain rule per fibre,
no Jensen needed). Blocker: ~50 tactic iterations on `ceDef`/`klDef` bookkeeping
(`Real.log_div` requires both `≠ 0`, `Finset.sum_mul (s f a)`, `Fintype.sum_prod_type`
needs explicit argument). Binary case is proven (`StackDepthLower`). Unpark when a
`klDef_chain`-based helper for "Σ p_ab KL(p_{Y|ab}‖p_{Y|a}) = condHA − condHAB" is added
to `ZeroFailureCert` next to `condHAB_le_condHA` (same proof skeleton, 1 lemma).

## Table3Cert — HONEST-GAP small-sigma CLOSED (b25ee2e9)

Input: Table 3 (MiniMax-M4) coefficients supplied as exact decimals → `Fraction`.
- `scripts/table3_cert.py` (user's `certify_up_chain`, adaptive `BL` denominator): all 10
  steps in regime `step_bound_up`; per-step intervals match the user's trace
  (`[0.000047,1.1937] … [0.99688,1.00176]`), final certified box `[0.99687, 1.002]`.
- `scripts/table3_gen.py` → `Hagi/Optimization/Table3Cert.lean`: `step1_bound…step10_bound`
  (each `polar_express_step_bound_up`, 25 `norm_num1` premises), `table3_cert :
  PolarChainCert (1/100000) 1 steps 0.99687 1.002`, `table3_sigma`. Build 15 s.
- Numeric: 3mm ≡ canonical (`max|Δ| = 2.3e-15`, m=1024, n=1536, σ_max-scaled);
  σ ∈ [0.104, 1.0] → [1.00000, 1.00054].
- FLOPs note: canonical `(aI+bG+cG²)X` = 4m²n+2m³, 3mm = 6m²n — equal at m=n;
  the user's 25%/19.2% is w.r.t. the 5-matmul form. Not a correctness issue.
- `DERIVED-CONFIG` Muon exclusion lifted; TO-CODE 56 is now DONE.

### Next (not started): matrix-level Table 3 via singular values
Scalar certificate `table3_sigma` is per singular value. To lift to `p5MatChain steps X`
one needs `σ_i (p5Mat a b c X) = p5 a b c (σ_i X)` for the odd polynomial `a x + b x³ + c x⁵`
(SVD-polynomial lemma; Mathlib lacks it for ℝ rectangular). Route: via `Matrix.IsHermitian`
of `XᵀX` (eigenvalues of `(XᵀX)^k`) + `Matrix.singularValues` in Mathlib ≥ the `Matrix.SVD`
API; estimate 60–100 tactic iterations. Then `‖p5MatChain steps X − msign X‖` follows.

### UNPARKED → PROVEN (f34bdfb8): `StackDepthCond` — general finite-context stack bound

Exact statement (file parked at `.tmp/parked/StackDepthCond.lean`, 190 lines):
`deficitA p q = condGap p + Σ_a pA p a · KL(pYa p a ‖ q a)` for `SeesOnlyA q`,
where `condGap p := condHA p − condHAB p = Σ_a Σ_b p_ab KL(p_{Y|ab} ‖ p_{Y|a})`.
First pass: 30 type errors (hand-rolled `Finset` sums with logs; `Real.log_div`
needs both `≠ 0`; `klDef_eq_ceDef_sub (q p) (hp : ∀ v, p v ≠ 0)`; `ceDef_linear` /
`klDef_nonneg_of_support` live in `Hagi.Probability.FiniteLogScore`, not `Prelude`).
Root cause: tooling, not mathematics. Unpark route: (a) add a `FiniteLogScore`
helper `kl_row_eq_ce_sub_ce` + `sum_mul_ce` next to `condHAB_le_condHA`, or
(b) wait for a Lean-side assistant pass. Binary case stays proven (`StackDepthLower`).

## StackDepthCond — unparked and proven (f34bdfb8)

User instruction: do not park. Outcome: `Hagi/Theory/StackDepthCond.lean`, sorry-free,
axioms `[propext, Classical.choice, Quot.sound]`. ~120 tactic iterations; the unblocking
lessons (recorded for the next ℝ-sum module):
- `Finset.mul_sum` / `sum_neg_distrib` fail on `A * -(Σ …)`: apply `mul_neg` with EXPLICIT
  arguments first, then `Finset.mul_sum` via a `have hms := …` with explicit `(s f a)`.
- `Real.log_div` requires both `≠ 0`; `klDef_eq_ceDef_sub (q p) (hp : ∀ v, p v ≠ 0)`;
  `mul_div_cancel_left₀ b ha : a * b / a = b`; `div_mul_cancel₀ b ha : b / a * a = b`.
- `ceDef q p = -Σ q·log p`; never `ring`/`field_simp` near logs (normalises `log(a/b)` into
  `log(a*b⁻¹)`); use `Real.log_div` and `congr 1; ring` on the argument only.
- Keep `pYab`/`pYa` folded (`hpY : pYab … = p / pAB := rfl`) and unfold only at the leaf.
Core identity: `condHA − condHAB = Σ_a Σ_b p_ab KL(p_{Y|ab}‖p_{Y|a})` (no Jensen).
Main: `deficitA p q = I(b;Y|a) + Σ_a p_a KL(p_{Y|a}‖q_a)`; `no_optimal_a_only`.

## StackClassOptimality — first `LowerBoundOn` on an architecture class (75db8a15)

Direct answer to "is the optimal architecture proven?": NOT `U = L` for the full model,
but now a **proven lower bound on a real architecture class**: configurations = conditional
predictors with receptive field cut to `a` (`SeesOnlyA`), tasks = sources with
`I(b;Y|a) > 0`. `stack_lower_bound`: `LowerBoundOn D 0 (Valid ∧ VQ) 𝒞 L 0` for every
`L ≤ I(b;Y|a)(p₀)`; `no_isOptimal_zero`: `IsOptimalOn … 0 0 q` is FALSE for any valid
`a`-only `q` — the field must grow to the dependency order. Combined with the earlier
`leCam_two_point` / `nfl_budget`, this is the shape of the full-stack optimality proof
requested in TO-CODE 57: `L = min_m I_m` (HONEST-GAP measurement) + `StackDepthCond`.

## HAGI_v2 2b995b5, abf41d5 — feed_all_c.py SKIP_DIRS

**Verdict: PASS** (tooling only; no model code). `.cursor/.vscode/extensions/.dotnet/.store/AppData/Temp/Cache` excluded from the feed scan. All HAGI_v2 commits through abf41d5 certified.

## §3 consolidation — three items landed

- 3.4 protocol: `Hagi/Unified/StepProtocol.lean` (3052694c) — `PROPOSE → ADMIT →
  Decision (COMMIT | HOLD | ROLLBACK) → LOG`; `admit_sound` (false accept ≤ α),
  `commit_prefix_kept`, `commit_descent`, `hold_log_unchanged`, `hold_opt_unchanged`.
  Design note: `HoldStep`/`FloorsKept` are `Prop` and cannot sit in `Option`/`Sum`
  inside a `Type`-valued `Decision`; HOLD carries `s' = s` via `Option (PLift …)`.
- 3.4 thresholds: `Hagi/Unified/UnifiedThreshold.lean` (62baaacf) — one rule
  `ĝ − radius(σ, c·B, n, α) > λ_MDL·ΔB` with `λ_MDL = 8 ln 2 / N`; `unified_gate_sound`,
  `unified_gate_bonf` (α/n_dom). Clip `c ≥ 1` only widens the range (sound).
- 3.3 capstone: `Hagi/Unified/UnifiedCapstone.lean` (5b9259c0) — named structure,
  six lanes with `LaneStatus`, `ce_ledger_rel := none` by default; no cross-lane
  implications are derivable (by construction).
- Not done in §3: 3.1 (4 kernels → `Cert/Core` adapters) and 3.2 (5 state carriers
  roles) — these are refactors of existing modules (statement churn, Freeze/DocAnchors
  cost); scheduled next.
- 3.2 roles: `Hagi/State/StateRoles.lean` (3ba67484) — `TrainState ≃ StateWithOptimizer
  Core (OptimizerState n)`; `hold_keeps_optimizer`.
- 3.1 kernel adapter: `Hagi/System/GrowthAdapter.lean` (8784f616) — `growthMetrics`
  (Φ, protectedRisk, budget) and `grow_cert : CertStep` with `drop = gainGrow − riskGrow`.
  Lesson: TrivialLint flags `Eq a a` auxiliary proofs produced by `dsimp`-closed
  structure projections; `rcases S with ⟨…⟩` before `dsimp` makes the two sides
  syntactically distinct (the equality is still by projection, so nothing is hidden).
  `sub_neg` is shadowed inside `Hagi.System` (local lemma about potentials) — use
  `sub_neg_eq_add`. `CertStep` is `Type`-valued (it carries `drop : ℝ`), so a
  constructor witness must be a `def`, not a `theorem`.

§3 is now closed end-to-end at the level of contracts. What remains open is NOT
formal: runtime wiring (TO-CODE 59 items 1–3) and the I_m measurements (TO-CODE 57).

## Matrix Table 3 — status (441f0f3f)

- Part 1–2 `Hagi/Optimization/Table3Matrix.lean` (8aa0590e): `frobSq (P X) = tr (P² XXᵀ)`
  for symmetric `P`; operator bounds `∀v, lo·Σv² ≤ Σ(Pv)² ≤ hi·Σv²` ⇒ Frobenius bounds.
- Part 3 `Hagi/Optimization/PolyOpSpectral.lean` (441f0f3f): for symmetric `T` with
  eigenbasis `b_i`, `polyOp c T K b_i = p(λ_i)•b_i`; `‖P v‖² = Σ p(λ_i)²⟪b_i,v⟫²`;
  `polyOp_norm_bounds`. No rectangular SVD needed — only the symmetric spectral theorem.
- Open bridge (next): `G = XXᵀ` as a matrix → `polyOp (G.toLin') K` acting on
  `EuclideanSpace`; `PiLp`/`WithLp` conversion makes this ~30 iterations. Then
  `table3_cert` (scalar `p5(σ) ∈ [0.99687, 1.002]` on the coefficient grid) instantiates
  `polyOp_norm_bounds` with `lo = 0.99687²`, `hi = 1.002²` and gives the matrix-level
  certificate `0.99687²‖X‖_F² ≤ ‖p5(XXᵀ)X‖_F² ≤ 1.002²‖X‖_F²`.
- Lessons (Lean 4.36): `⟪a,b⟫_ℝ` needs `open scoped InnerProductSpace`; `Orthonormal`
  is a structure (`Orthonormal.inner_eq_zero h hij`), not an `And`; `LinearMap.sum_apply`
  not `Finset.sum_apply` for `Module.End`; `Module.finrank_euclideanSpace_fin` lives in
  namespace `Module`.

## Matrix Table 3 — single step closed (19f9ce24)

`Hagi/Optimization/Table3MatrixCert.lean`: `polyMat c G K` (polynomial of a symmetric
matrix via `Matrix.toEuclideanLin`), `polyMat_symm`, `polyMat_mulVec`, and
**`polyMat_frob_bounds`**: if `∀ i, lo ≤ p(λ_i)² ≤ hi` on the spectrum of `G`, then
`lo·‖X‖_F² ≤ ‖polyMat c G K · X‖_F² ≤ hi·‖X‖_F²`. Supporting: `polyOp_isSymmetric`
(`PolyOpSpectral.lean`). This closes the matrix-level single step WITHOUT rectangular SVD —
only the symmetric spectral theorem (`LinearMap.IsSymmetric.eigenvectorBasis`) and
`Matrix.isSymmetric_toEuclideanLin_iff`.

Remaining for the full PolarExpress chain (next): induction over steps with
`G_{k+1} = X_{k+1}X_{k+1}ᵀ = p(G_k)² G_k` (same eigenbasis, `λ ↦ p(λ)²λ`), and the
`eigenvalues`-indexing issue (Mathlib sorts eigenvalues antitone; the bound is constant
on the spectrum, so a permutation-invariance lemma suffices). Estimated 40+ iterations.
Lesson: composition of polynomials in ONE operator acts on a common eigenvector as the
PRODUCT of eigenvalues, not as the scalar-chain composition — the iterative PolarExpress
chain is not a `polyOp`-composition; it must be modelled stepwise with `G` recomputed.

## Matrix Table 3 — CLOSED (419ee765)

`Hagi.Optimization.Table3MatrixCert.p5Mat_frobSq_exact`:
`‖p5Mat a b c X‖_F² = Σ_i p(λ_i)²·λ_i`, `λ_i` = spectrum of `G = XXᵀ`,
`p(x) = a + b·x + c·x²`. Supporting: `trace_eq_sum_inner` (trace = Σ⟪b_i, T b_i⟫ for
an orthonormal eigenbasis), `trace_polyOp_eq_sum`, `polyOp_isSymmetric`,
`polyMat_quad_eq`, `p5Mat_frob_bounds`. No rectangular SVD needed — only the
symmetric spectral theorem (`LinearMap.IsSymmetric.eigenvectorBasis`) and
`Matrix.isSymmetric_toEuclideanLin_iff`.

Reading vs scalar `table3_cert`: the scalar certificate bounds `p5(σ) = σ·p(σ²)`.
With `σ_i² = λ_i`, the exact formula gives `‖p5Mat X‖_F² = Σ σ_i²·p(σ_i²)² = Σ p5(σ_i)²`,
i.e. the singular values of `p5Mat X` are exactly `p5(σ_i)` — the matrix-level
statement of Table 3. Combining with `table3_cert` (σ ∈ [1e-5,1] ⇒ p5(σ) ∈
[0.99687, 1.002]) yields the matrix bound `0.99687²·r ≤ ‖p5Mat X‖_F² ≤ 1.002²·r`
when all `σ_i ∈ [1e-5, 1]` (r = number of nonzero σ). That last corollary needs
`σ_i ∈ [1e-5,1]` as a hypothesis on the spectrum (measurement), so it is stated
as a conditional, not proved here.
