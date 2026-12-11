# Historical Archive (`docs/reports/`)

> **Archive Notice:** Everything in this directory is a **point-in-time snapshot**: early
> untyped-IR / T-track design notes and Wave-2/W3 engineering reports. Each report records the
> base commit it was measured on; paths, module names, function counts, and numbers in it describe
> that commit, not `HEAD`. Reports are kept as historical records and are not maintained.
>
> For current, CI-checked documentation, see:
> - [LeanQbe-README.md](../../LeanQbe-README.md) — current architecture, claims, and benchmarks
> - [docs/claims.d/](../claims.d/) (+ [docs/claims_meta.json](../claims_meta.json)) — machine-checked claim index
> - [docs/framecalc_guide.md](../framecalc_guide.md) — FrameCalc V2 & `FrameCalcExt` user guide
> - [docs/c0_spec_porting_guide.md](../c0_spec_porting_guide.md) — C0 specification & proof guide

## Early design notes

These files start with a `[Historical design note]` banner. Many refer to retired untyped
`LeanQbe/*.lean` modules or to the retired single headline file (scripts/headline.txt), which has
since been split into `scripts/headlines.d/*.txt`.

| Report | Topic |
| --- | --- |
| [core.md](core.md) | Core IR, well-formedness, reification, early mid-end |
| [abi.md](abi.md) | Target signature, function contract, x86-64 instance (prototype) |
| [logic.md](logic.md) | Program logic, notation, Union-Find, LRAT proofs |
| [rega.md](rega.md) | Verified lowering, pipeline, litmus tests (untyped prototype) |
| [kraken.md](kraken.md) | Kraken lemmas, early AArch64 target, pre-vendoring rebase notes |
| [target_design.md](target_design.md) | Target interface design (PHOAS-first checked lowering) |
| [legal.md](legal.md) | Target-parameterized typed-IR legalization |
| [opt.md](opt.md) | Initial typed-IR mid-end passes (`Fold`, `Copy`, `Gvn`, `Dce`, `Opt`) |
| [o_track_benchmarks.md](o_track_benchmarks.md) | Staged typed-IR optimizer and benchmarks |
| [t_rega.md](t_rega.md) | PHOAS-first checked register allocation |
| [spill_flags.md](spill_flags.md) | Spill flag & variant allocator upgrade |
| [t_lrat.md](t_lrat.md) | Untrusted-bytes LRAT checker on `LeanQbe.T` |
| [t8_x64.md](t8_x64.md) / [t9_arm64.md](t9_arm64.md) | x86-64 / AArch64 scalar instruction selection |
| [t10_simd.md](t10_simd.md) | SysV x86-64 SIMD instruction selection |
| [t11b_abi.md](t11b_abi.md) | Target-generic ABI/frame lemmas, SysV / AAPCS64 `FrameTarget` |
| [t12g_driver.md](t12g_driver.md) | Generic PHOAS compiler driver and kernel certificate harness |
| [t12i_native_certs.md](t12i_native_certs.md) | Early native x86-64 / AArch64 kernel certificates |

## Engineering reports (Wave 2 / W3)

| Report | Topic | Base commit (as stated in the report) |
| --- | --- | --- |
| [compiler_8suite_dual_arch_census.md](compiler_8suite_dual_arch_census.md) | 8-suite dual-arch static assembly census | `6f898710a` |
| [devrez6_dual_arch.md](devrez6_dual_arch.md) | DevRez 6 dual-arch native performance & proof overhead | `05e693bb3` |
| [fastinterp_arm64_readiness.md](fastinterp_arm64_readiness.md) | FastInterp Neoverse-V2 readiness & static 8-suite kit | `37596ed12` |
| [fi_superop_8suite_census.md](fi_superop_8suite_census.md) | FastInterp FI-5 dynamic opcode & superop census | `94fd7ccf5` |
| [fi_clang_dispatch_sweep.md](fi_clang_dispatch_sweep.md) | FastInterp FI-6 `Pack64VM` clang dispatch-flag / PGO sweep | `85e13ad97` |
| [isa_diff_fuzz_report.md](isa_diff_fuzz_report.md) | Differential ISA fuzzing of Kraken semantics | `37596ed12` |
| [kissat_bytesem_feasibility.md](kissat_bytesem_feasibility.md) | Feasibility of closed `byteSem` for `KissatFidelity` | `37596ed12` |
| [kissat_fid_compact3_spec.md](kissat_fid_compact3_spec.md) | Kissat 4.0.4 lockstep state-diff census (`FID-COMPACT-3`) | `6f898710a` |
| [lcnf_native_bench_report.md](lcnf_native_bench_report.md) | `LeanLCNF` heap non-vacuity proofs & native benchmark vs Lean 4 | — |
| [sundance_fidelity_spec.md](sundance_fidelity_spec.md) | Sundance cross-lane fidelity & lockstep spec (`SUN-ROAD-8`) | — |
| [vibebv_cli_overview.md](vibebv_cli_overview.md) | `tools/vibebv/` standalone SMT-LIB2 `QF_BV` CLI | — |
| [wasm_sfi_arisca_status.md](wasm_sfi_arisca_status.md) | Wasm SFI proofs & ARiSCA integration status | `67725d5fe` |
| [wasm_sfi_showcase_bench.md](wasm_sfi_showcase_bench.md) | Wasm SFI showcase (LZ4 block codec & CRC32) | — |

## Known drift since these snapshots

- The one-off FastInterp R&D scripts named in the FI-5/FI-6 reports (fi_primary42_ranker.py,
  fi_superop_miner.py, fi_clang_flag_sweep.py, fi_vm_pgo_bench.sh) were moved to a
  scripts/perf/archive/ directory in CONSOL-5 (`27f41bb35`) and deleted in `3f1aeb9d5`.
  CONSOL-5 also retired the legacy c0_suite_runner.c; its 2-lane mode now lives in
  [`fi_suite_runner.c`](../../scripts/perf/fi_suite_runner.c).
- The standalone Lean ISA fuzz runners provisioned in `isa_diff_fuzz_report.md` were retired in
  KRAKEN-SYNC-6 (`435d23459`) in favor of the `krakenrunner_{x64,aarch64,riscv}` executables.
  The `LeanQbeTest/T/IsaDiffFuzz{X64,Arm64}Test.lean` tests remain.
- Function counts quoted in older Sundance/Kissat reports are superseded. For example, the unified
  `CheckCoreExt` checker now has 401 functions (`checkCoreExtMod_len` in
  `LeanQbe/T/Examples/Cpc/CheckCore/Proofs/Sub/AcCrpLia.lean`).
