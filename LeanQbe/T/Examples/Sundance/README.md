# Sundance: Self-Certifying SMT Solver (`LeanQbe/T/Examples/Sundance/`)

Sundance is an SMT-LIB2 solver written in LeanQbe's C0/C0++ frontend and compiled by LeanQbe.
The solver is untrusted: it emits a `CPC1` problem (`PROB`) plus a certificate, and an `UNSAT`
answer is only trusted once a **verified proof checker** accepts that pair. The checker soundness
theorems below are `<= std3`. The same machinery backs the `by sundance` tactic (in the Tier-1
workspace under `tier1/`).

There are two checkers:

- **Unified `CheckCoreExt`** (default): a 401-function module shared with the CPC checker
  (`checkCoreExtMod_len` in
  [`AcCrpLia.lean`](../Cpc/CheckCore/Proofs/Sub/AcCrpLia.lean)). Its Sundance entry point is
  bridged in [`SundanceProcBridge.lean`](../Cpc/CheckCore/Proofs/SundanceProcBridge.lean). Audit
  R69 (`e26611e0c`) cut `33.67 MB` (`-89.7%`) public `.olean` (`37.51 → 3.85 MB`) and `41.79 MB`
  (`-40.1%`) total `.olean` across `Cpc.CheckCore.Proofs` (`congr_eq 210 → 0`, `split-bombs 22 → 0`,
  cold elab `2.80×` faster / [`DagBridges.lean`](../Cpc/CheckCore/Proofs/DagBridges.lean) `5.21×`,
  `0` `CheckCore/Src` edits).
- **Legacy `sundanceCheckModule`** ([`Check/Full.lean`](Check/Full.lean)): 145 functions (checked
  by `NativeSundanceCheck/SBounds.lean`: 59 reused verified sub-checker functions plus 86 Sundance
  orchestrator functions; an older docstring in `CheckCert.lean` still cites 127), certified in
  [`Proofs/CheckCert.lean`](Proofs/CheckCert.lean).

**Hard `PROB.ASSERTS` immutability gate (`8eb42fb15`):** `drv_prob_matches_orig` in
[`Src/Driver.lean`](Src/Driver.lean) (`drv_gate_scpr_core`) and mirrored `prob_matches_orig` in
[`scripts/perf/stage_sundance_static.py`](../../../../scripts/perf/stage_sundance_static.py)
require strict original-vs-emitted `PROB` parity (identical `n_asserts`, `n_lemmas`, `n_dt`,
byte-identical section prefixes, no solver-added DT sorts, only `FUN`/`VAR` added symbols, and
bounded original indices) before stamping `SUND_FLAG_CERT_CHECKED` or `SUND_FLAG_MODEL_CHECKED`.
All solver `arena_add_assert` / `assume_tautology` injection has been removed (zero
`arena_add_assert` calls remain outside `Arena` and `Parser`), with forged-`PROB` negative
regression tests in `SundanceDriverTest`.

## Layout

File and line counts are from `git ls-files` / `wc -l` at `415d4a2c6`.

| Dir | Files / lines | Contents |
| --- | ---: | --- |
| [`Src/`](Src/) | 26 / 41,870 | Solver sources: SMT-LIB2 parser and frontend (`Parser`, `Cnf`), `Driver` (`sundanceSolverMod`, routing plus fail-closed UNSAT/SAT and `drv_prob_matches_orig` gates), `KissatBridge` + `KissatLrat` (Prop / `QF_BV`), `CdclT` + `Egraph` / `Ematch` / `DtQuant` (UF / DT / quantifiers), `LiraSmt2` / `LraSimplex` / `LiraTableau` / `LiraBb` / `FarkasEmit` (arithmetic), `NopCombine` (Nelson-Oppen combination), `BvTheoryElim` / `BvLower` / `ArrayTheory`. Proved facts are well-formedness (`*_wf`), `0` externs, and `0` exits, not functional correctness. |
| [`Check/`](Check/) | 7 / 4,290 | Legacy checker C0 sources (`Full`, `Validate`, `Rules`, `SubBvpLrat`, `SubCcLfk`, shared headers) |
| [`Spec/`](Spec/) | 15 / 2,820 | Semantics extension over `Cpc.SmtLib2` (`SmtExt`), per-step soundness (`StepSound`), per-function FrameCalc contracts (`Spec/Check/*`) |
| [`Proofs/`](Proofs/) | 53 / 62,622 | Legacy checker WP proofs (`Proofs/Check/*`), shared lemmas (`Proofs/Lib/*`), `CheckCert`, `DualArchCert` |
| [`Ref/`](Ref/) | 2 / 722 | Pure wire formats/decoders (`Wire`) and byte fixtures (`Corpus`) |
| [`Tactic/`](Tactic/) | 12 / 12,198 | `by sundance` reified goals & quantifiers (`Form`), inductive datatypes (`Datatype`, `DatatypeSound`), encoder + soundness (`Encode`, `EncodeSound{,Base}`), prefix extension (`Extends`, `ExtendsDecode`), refutation bridges (`Refute`, `RefuteCheckCoreExt{,Base}`, `RefuteWireBridge`) |

## Key theorems

| Theorem | File |
| --- | --- |
| `checkCoreExt_sundance_unsatDt_sound`: a `checkCoreExtSundanceProc` run returning `rc = 1` on bytes that split into problem `p` gives `p.UnsatDt` | [`SundanceProcBridge.lean`](../Cpc/CheckCore/Proofs/SundanceProcBridge.lean) |
| `sundanceCheckModule_ok`, `sundance_check_bytes_unsat_sound`, `sundance_fastinterp_unsat_sound` | [`Proofs/CheckCert.lean`](Proofs/CheckCert.lean) |
| `DualArchCert.realization_unsat_sound`, `DualArchRealization.dual_unsat_sound` | [`Proofs/DualArchCert.lean`](Proofs/DualArchCert.lean) |
| `sundanceCheckX64_unsat_sound` / `sundanceCheckArm64_unsat_sound` (closed `byteSem` realizations) | [`Amd64/Examples/NativeSundanceCheck.lean`](../../Amd64/Examples/NativeSundanceCheck.lean), [`Arm64/Examples/NativeSundanceCheck.lean`](../../Arm64/Examples/NativeSundanceCheck.lean) |
| `tseitin_22_sound`, `subLrat_sound`, and other per-step bridges | [`Spec/StepSound.lean`](Spec/StepSound.lean) |
| `encode_sound`, `sundance_refute`, `checkCoreExt_refute_prefix_sized` | [`Tactic/`](Tactic/) |

## `by sundance` tactic

The entry point is `elab "sundance"` in
[`tier1/SundanceTactic/Tactic.lean`](../../../../tier1/SundanceTactic/Tactic.lean) (`11` `.lean`
files under `tier1/SundanceTactic/`). It negates and preprocesses the goal (`Nat → Int` in
[`Preprocess.lean`](../../../../tier1/SundanceTactic/Preprocess.lean)), reifies `ite`/`dite`/`cond`/`bif`/`max`/`min`
([`IteLemmas.lean`](../../../../tier1/SundanceTactic/IteLemmas.lean)), inductive datatypes
([`Datatypes.lean`](../../../../tier1/SundanceTactic/Datatypes.lean), `SmtDatatype` / `deriving SmtDatatype`),
first-order `∀`/`∃` quantifiers, mixed `QF_UFLIA` (`Goal.lowerUflia`), and `BitVec w` (`QF_BV`/`QF_UFBV`),
encodes the goal to `PROB` bytes, and runs the untrusted solver (`set_option sundance.solver auto|native|interp`;
the native backend is built by `tier1/SundanceTactic/native/build.sh` with LCNF-hoist fix in
[`Solve.lean`](../../../../tier1/SundanceTactic/Solve.lean)). It then runs the verified `401`-function
`CheckCoreExt` checker through `LeanQbe.Attest.runExec` (`set_option sundance.checker auto|interp|native`)
— using closed host-free `@[native_realization]` images on both x86-64 and AArch64
([`Amd64/Examples/NativeCheckCoreExt.lean`](../../Amd64/Examples/NativeCheckCoreExt.lean) &
[`Arm64/Examples/NativeCheckCoreExt.lean`](../../Arm64/Examples/NativeCheckCoreExt.lean), `80+80`
cert shards, wired via [`Tier1/Host/CheckCoreExtX64.lean`](../../../../tier1/Tier1/Host/CheckCoreExtX64.lean) &
[`CheckCoreExtArm64.lean`](../../../../tier1/Tier1/Host/CheckCoreExtArm64.lean)) or pure `Pack64VM` —
and closes the goal with `checkCoreExt_refute_prefix_sized`. Examples and native tests live in
[`tier1/Test/SundanceTacticTest/`](../../../../tier1/Test/SundanceTacticTest/Tactic.lean)
(incl. [`Quant.lean`](../../../../tier1/Test/SundanceTacticTest/Quant.lean),
[`Nat.lean`](../../../../tier1/Test/SundanceTacticTest/Nat.lean),
[`DatatypesTactic.lean`](../../../../tier1/Test/SundanceTacticTest/DatatypesTactic.lean)) and
[`tier1/Test/SundanceTacticNativeTest/Native.lean`](../../../../tier1/Test/SundanceTacticNativeTest/Native.lean).

## Axiom status

- Tier 0 (`<= std3`, `audit_axioms --strict-std3` via `scripts/check.sh`):
  [`sundance_check.txt`](../../../../scripts/headlines.d/sundance_check.txt) (9),
  [`sundance_lib.txt`](../../../../scripts/headlines.d/sundance_lib.txt) (95),
  [`sundance_w1_extra.txt`](../../../../scripts/headlines.d/sundance_w1_extra.txt) (26),
  [`sundance_bytesem.txt`](../../../../scripts/headlines.d/sundance_bytesem.txt) (22), and
  [`checkcore_ext.txt`](../../../../scripts/headlines.d/checkcore_ext.txt) (27).
  `sundance_fastinterp_unsat_sound` is not listed there because it reaches `@[extern]`
  `ByteArrayLE` helpers. Instead, `CheckCert.lean` checks it directly with `Lean.collectAxioms`.
- Tier 1: each `by sundance` proof uses `std3` plus exactly one `runExec` observation axiom
  (`_interp_obs*` or `_native_obs*`), audited from
  [`tier1/sundance.txt`](../../../../scripts/headlines.d/tier1/sundance.txt) with
  `--allow-attest-obs`.

## How to build and check

```bash
scripts/build_bounded.sh LeanQbe.T.Examples.Sundance.Proofs.CheckCert LeanQbeTest.T.SundanceDriverTest
scripts/tier1_check.sh --suite sundance        # by sundance: build, Tier-1 audit, solver parity smoke
python3 -B scripts/perf/sundance_lockstep_diff.py --tier1   # cross-lane lockstep sentinel
scripts/run_py_tests.sh --suite sundance --suite bench_sundance
```

Other tooling:

- [`scripts/sundance/`](../../../../scripts/sundance/): seeded theory fuzzers (`fuzz_bv.py`,
  `fuzz_lira.py`, `fuzz_dt_quant.py`, `fuzz_nelson_oppen.py`), an adversarial certificate fuzzer,
  `ddmin_smt2.py`, the triple-oracle `diff_oracle.py` (`--offline` skips external solvers), and
  `fetch_oracles.sh`.
- [`scripts/perf/stage_sundance_static.py`](../../../../scripts/perf/stage_sundance_static.py)
  and [`bench/sundance/run_devrez.sh`](../../../../bench/sundance/run_devrez.sh): static
  dual-arch DevRez bundles and sweeps (`--tier strat10k|full73k`).
- [`docs/sundance_deviation_ledger.md`](../../../../docs/sundance_deviation_ledger.md): fidelity
  and deviation ledger. Its `strat10k` upstream-parity ratchet allows at most **`419`**
  upstream-solved instances that Sundance misses after landing post-R64 verified DevRez (`9cc1c2e37`,
  `3,383 / 10,000` solved, `2.22×` upstream geomean; ratchet trail `511 -> 471 -> 417 -> 419`).
- [`docs/reports/sundance_fidelity_spec.md`](../../../../docs/reports/sundance_fidelity_spec.md):
  cross-lane fidelity spec (`SUN-ROAD-8`, historical).

## Recent performance and fidelity results

All figures come from the cited commit messages. "so" = solve-only, "se" = solve + emit
certificate, "chk" = checker time.

| Change | Commit | Result |
| --- | --- | --- |
| SUN-PERF-1 | `6681408cb` (merge `15019f602`) | Fixed `ENG_CDCLT` 4x `cap_t` under-allocation in the solve-only dispatchers: `swap_t3` 1040 → 24.8 ms, `swap_t1` 1393 → 60.5 ms. LIRA solve-only/solve-emit parity 18/18. Added the `511 -> 0` ledger ratchet. |
| SUN-PERF-2 | `779f7ec4a` (merge `64b1a03a0`) | O(N) fast mode in verified `SubCcLfk` (C `-O3`): `cpc_scale_scopes_1000` 557.27 → 0.558 ms, `cpc_scale_chain_1000` 560.19 → 0.261 ms, `diamonds.11.5.i.a.u` 800.60 → 25.78 ms. 76/76 certified-UNSAT sweep 2925.65 → 109.44 ms (26.7x). |
| SUN-PERF-3 | `059ea14a0` (merge `a3810d022`) | Single-pass streaming CDCL+LRAT (`Src/KissatLrat.lean`). QF_BOOL (40 UNSAT) (se+chk)/so 2.580x → 1.165x. QF_BV (40 UNSAT) se/so 2.626x → 0.950x and (se+chk)/so 2.883x → 1.184x. Ledger 417 → 398. |
| SUN-FID-1a | `0e2b5eb85` | `THEORY_DT` admitted in `NopCombine`: 54/99 `strat10k` UFDTLIA benchmarks certified UNSAT on the 401-fn `CheckCoreExt`, 0 contradictions. Ledger 471 → 417. |
| SUN-FID-1d | `a18fb8c9c` (merge `aad4e38b0`) | Closed `LiraSmt2` certified-emitter gaps: 65/67 certified (68/70 in the 512 MB cohort), 0 `cert_check_failed`, 0 contradictions. |
| `PROB.ASSERTS` boundary lockdown | `c5c40f027` (merge `8eb42fb15`) | Enforced strict orig-vs-emitted `PROB` parity (`drv_prob_matches_orig` / `prob_matches_orig`), removed all solver `arena_add_assert` injection (closing Audit R64 P1-1 & R66 P1-2), fixed `NopCombine` use-after-realloc, and added 3-lane forged-`PROB` negative tests. 739-instance ASan+UBSan sweep: 225/225 UNSAT ok, 0 errors. |
| SUN-FID-1e-simplex | `20e76caf5` (merge `96dbfb5bd`) | Lazy LRA model materialization (`lra_simplex_check` pure feasibility), sparsest-column simplex pivots (with Bland fallback after `n_rows` pivots), nearest-side-first B&B: +12 certified solves (265 → 277 on 365-instance slow `QF_LIA`/`QF_IDL`/`QF_UFIDL` cohort, 0 `cert_check_failed`, 0 contradictions; interleaved solve-only A/B on 121 mutual instances 1.17x total / 1.24x geomean; ASan+UBSan 10/10 clean). |
| Audit R66 `FarkasEmit` bounds | `7d984322d` (merge `99806918a`) | Closed Audit R66 P1-1 (`farkas_try_emit_ord1` `merge_cols2` sizing + actual `cap_merge` passed to `intern_compact_vid`) and P2-1..3 (`cap_conf`/`cap_hyps`, `u64` `pool_len+add_lits` cap, `emit_bb_step_aux` `split_var`/null bounds) with 72-var ORD1 and C-API ASan+UBSan regressions (0 open P0/P1 across all 17 audits). |
| SUN-FID-1f | `3702c175b` (merge `cc7a48183`) | Incremental two-pointer `lira_row_set_sorted` (`3.19 s → 0.04 s` on `RwMutex`), hash-indexed `lira_intern_slack`, binary max-heap `ws_pick_decision` + blocking-literal watch lists: `+17` certified solves (`212 → 229` on `365`-instance `QF_LIA`/`QF_IDL`/`QF_UFIDL` cohort, `sorted_list 2/8 → 8/8`, `0` cert/model failures, `0` contradictions), `1.84x` total / `1.79x` geomean solve-only speedup (`6.28x` `RwMutex`, `4.07x` `vlsat3`), ASan+UBSan+LSan `16/16` clean. |
| SUN-FID-1c (Audit R64 reconciled) | `32273841f` (merge `07b3a9225`) | Binary VSIDS max-heap + Luby restarts in `CdclT`, verified `STEP_SUB_ART` (`0x0088`) / `STEP_SUB_CC` (`0x0082`) / `PUSH`/`POP` certification for Bool constants & binary `distinct`, fail-closed `UNKNOWN` on uncertifiable `>= 3`-arg `distinct` / term-ITE / arity`> 2` congruence while preserving validated `UFMD` SAT models and `100%` `PROB.ASSERTS` immutability (`0` `CheckCore/Src` edits). |
| Audit R72 OOM cleanup | `9e61e8ba5` (merge `35fbdcb30`) | Per-array `grow_arr` OOM check/writeback in `LiraTableau.lira_intern_slack` and exact per-buffer/`w_init_cap` cleanup in `LiraSmt2.ws_cdcl_aux_sync`/`ws_cdcl_aux_free` (ASan/UBSan fault-injection harness `OOM_ALL_TESTS_PASSED`). |
| Audit R73 hardening | `5f1f75df8` (merge `79364bd3b`) | Fixed `AR_INLINE2` gate arity sizing in `CdclTBase.cdclt_cpcp_encode_gate` (`2,707`-node `QF_UF` solved in `8 MiB` workspace) and hardened all `10` remaining batched `grow_arr` OOM sites across `LiraTableau` (`8`) and `LiraBb` (`2`) (`135`-point ASan/UBSan OOM sweep, `0` leaks). |
| Post-R64 `strat10k` DevRez ratchet | `95bdf8b42` (merge `3462d062d`) | Reconciled `strat10k` DevRez certified sweep (`3,383 / 10,000` solved, `2.22×` upstream geomean, `0` cert/checker/contradictions) and ratcheted ledger `511 -> 419`. |
| PR 347 (`by sundance` + dual-arch native `CheckCoreExt`) | `eeeee2aa3` / `1b1d4aaeb` / `7eee74d58` / `d6cf14788` | Added `ite`/`dite`/`cond`/`bif`/`max`/`min`, `SmtDatatype`, first-order quantifiers (`Quant.lean`), `Nat -> Int` preprocessing, mixed `QF_UFLIA`, `BitVec w`, `Solve.lean` LCNF hoist fix, and `80+80`-shard dual-arch x86-64/AArch64 `NativeCheckCoreExt` + `SundanceTacticNativeTest`. |
