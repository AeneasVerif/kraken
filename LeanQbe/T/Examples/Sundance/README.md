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
  bridged in [`SundanceProcBridge.lean`](../Cpc/CheckCore/Proofs/SundanceProcBridge.lean).
- **Legacy `sundanceCheckModule`** ([`Check/Full.lean`](Check/Full.lean)): 127 functions (59
  reused verified sub-checker functions plus 68 Sundance orchestrator functions), certified in
  [`Proofs/CheckCert.lean`](Proofs/CheckCert.lean).

## Layout

File and line counts are from `git ls-files` / `wc -l` at `9563fa758`.

| Dir | Files / lines | Contents |
| --- | ---: | --- |
| [`Src/`](Src/) | 26 / 40,247 | Solver sources: SMT-LIB2 parser and frontend (`Parser`, `Cnf`), `Driver` (`sundanceSolverMod`, routing plus fail-closed UNSAT/SAT gates), `KissatBridge` + `KissatLrat` (Prop / `QF_BV`), `CdclT` + `Egraph` / `Ematch` / `DtQuant` (UF / DT / quantifiers), `LiraSmt2` / `LraSimplex` / `LiraTableau` / `LiraBb` / `FarkasEmit` (arithmetic), `NopCombine` (Nelson-Oppen combination), `BvTheoryElim` / `BvLower` / `ArrayTheory`. Proved facts are well-formedness (`*_wf`), `0` externs, and `0` exits, not functional correctness. |
| [`Check/`](Check/) | 7 / 4,290 | Legacy checker C0 sources (`Full`, `Validate`, `Rules`, `SubBvpLrat`, `SubCcLfk`, shared headers) |
| [`Spec/`](Spec/) | 15 / 2,820 | Semantics extension over `Cpc.SmtLib2` (`SmtExt`), per-step soundness (`StepSound`), per-function FrameCalc contracts (`Spec/Check/*`) |
| [`Proofs/`](Proofs/) | 53 / 62,615 | Legacy checker WP proofs (`Proofs/Check/*`), shared lemmas (`Proofs/Lib/*`), `CheckCert`, `DualArchCert` |
| [`Ref/`](Ref/) | 2 / 722 | Pure wire formats/decoders (`Wire`) and byte fixtures (`Corpus`) |
| [`Tactic/`](Tactic/) | 8 / 6,940 | `by sundance` reified goals (`Form`), encoder + soundness (`Encode`, `EncodeSound`), prefix extension (`Extends`, `ExtendsDecode`), refutation bridges (`Refute`, `RefuteCheckCoreExt`, `RefuteWireBridge`) |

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
[`tier1/SundanceTactic/Tactic.lean`](../../../../tier1/SundanceTactic/Tactic.lean). It negates the
goal, reifies it, encodes it to `PROB` bytes, and runs the untrusted solver
(`set_option sundance.solver auto|native|interp`; the native backend is built by
`tier1/SundanceTactic/native/build.sh`). It then runs the verified `CheckCoreExt` checker through
`LeanQbe.Attest.runExec` (`set_option sundance.checker auto|interp|native`) and closes the goal
with `checkCoreExt_refute_prefix_sized`. Examples are in
[`tier1/Test/SundanceTacticTest/Tactic.lean`](../../../../tier1/Test/SundanceTacticTest/Tactic.lean).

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
  and deviation ledger. Its `strat10k` upstream-parity ratchet currently allows at most 398
  upstream-solved instances that Sundance misses (`511 -> 471 -> 417 -> 398` so far).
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
