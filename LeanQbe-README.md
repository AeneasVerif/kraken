# Epistemic Status: Bot Pen, Largely Unreviewed
This repository is intentionally not a message, and not a part of any system of messages, so pay no more attention to it than you must. This codebase is not a place of honor, no highly esteemed deed is commemorated here, and as far as we know nothing valued is here because the bot that wrote it has absolutely no clue what any of this code actually does. At the time the code was written, it either works or it does not - there is no third option - and the danger increases toward the center of whatever module you decide to substantially disturb. You can copy, merge, sell, or do whatever you want with it at your own risk, provided you never leave a trace to track or blame an author, because no human stands behind anything written here. Good luck and godspeed.

# LeanQbe

**LeanQbe** is an experimental, formally verified compiler and proof-checking toolkit written in
**Lean 4**. It compiles a small typed intermediate language modeled on the
[QBE](https://c9x.me/compile/) compiler backend (an SSA — static single-assignment — IR) to
**x86-64** and **AArch64** assembly, plus a separate verified **RV32IM** machine-code backend
(`LeanQbeRv32`). Its machine-level proofs target **Kraken** ([Kraken README](README.md)), a
hand-written Lean model of x86-64, AArch64, and RISC-V (RV32IM/RV64IM) instructions that lives
alongside LeanQbe in this repository.

The project explores a practical question: can you write fast, low-level decision procedures and
proof checkers — such as a SAT solver, an SMT proof checker, a bitvector solver, hardware
equivalence, model-checking, and RTL-to-ISA verification tools, and small tactic checkers for Lean
— prove their soundness in Lean 4, and run them as compiled native code (or in a verified bytecode
interpreter) without trusting an unverified compiler like Clang or GCC?

**What is verified — and what is not.** Core theorems are checked by Lean's kernel using only
Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound` — no `sorry`, no custom
axioms, no `native_decide` or `bv_decide`). Machine-level proofs establish **total correctness and
memory isolation** against Kraken's assembly model: a compiled function terminates, returns an
answer matching its specification, and preserves callee-saved registers and all memory it does not
own, regardless of where code, data, and stack are placed. For several programs, the proof extends
all the way to raw encoded machine bytes checked against vendor ISA tables (`byteSem` `CodeImage`
realizations across core primitives and verified checkers, plus conditional `.text`-only
`obj_sound` with `lm.relocs = []` for larger solvers and checkers; ELF64 container serialization
and linking sit outside proofs). All solver theorems are
**soundness-only**: an "unsatisfiable" or "equivalent" verdict is justified by proof, while
returning "unknown" / running out of fuel is always permitted, and runtime speed is only measured
empirically. See [What Is Verified vs. What Is Not](#what-is-verified-vs-what-is-not) for the full
trusted base and caveats.

```text
  Source Languages                  Verified IR & Proofs                Targets & Execution
  ─────────────────────────────     ────────────────────────────────    ───────────────────────────────
  C0 / C++0 (small C/C++ subsets)   Typed SSA IR                        x86-64 & AArch64 assembly
  MiniRust / MiniRustSpec (MIR)     Weakest-precondition (WP)      ───▶   (Kraken semantics + vendor-
  WebAssembly (sandboxed)      ───▶   separation-logic proofs             table ELF64 / machine bytes)
  First-order Lean (LCNF)           4-stage optimizing compiler         Verified bytecode VM (FastInterp)
  Direct SSA IR                                                         Tier-1 non-circular workspace
                                                                        RV32IM machine bytes (LeanQbeRv32)
```

---

## Try It First

If you are new to the repository, start with the small examples under `examples/` (standalone
packages alongside `tier1/`-hosted native JIT and polynomial-denotation showcases):

- [examples/wordloop](examples/wordloop/README.md) — a ~1,160-line toy language with a program
  logic and verified interpreter; the clearest small introduction to the proof style used here.
- [examples/wordloop_qbe](examples/wordloop_qbe/README.md) — compiles WordLoop soundly into
  LeanQbe's IR and executes the result natively.
- [examples/collatz_onefile](examples/collatz_onefile/CollatzOneFile.lean) — a single Lean file
  that specifies a Collatz checker, proves it correct, compiles it, and runs it inside a proof
  (natively, via the verified interpreter, or by pure Lean kernel reduction).
- [examples/regex_c0](examples/regex_c0/README.md) &
  [examples/poly_denote](examples/poly_denote/README.md) — compact verified C0 checkers for
  regular-expression matching and commutative-ring polynomial normalization.
- [examples/native_cec](examples/native_cec/README.md) — runs the compiled combinational and
  sequential hardware equivalence checkers in-process inside Lean proofs.

---

## Main Components

| Area | What It Does | Status & Entrypoints |
| :--- | :--- | :--- |
| **[Optimizing Compiler & Vendor-Table Assemblers](LeanQbe/T/README.md)** | 4-stage verified compiler (early SSA optimizations, target legalization, loop/memory optimizations including latch-guarded tail duplication and profile-free block layout & branch polarity, verified spill/rematerialization checking with cold-call live-range splitting & graph-coloring register allocation) targeting Linux x86-64 (SysV) and AArch64 (AAPCS64, with post-isel pair fusion, 64-to-32-bit ALU narrowing, 16-byte `.text` hot-loop alignment, and single-instruction `CSINC` lowering), with compositional multi-module linking. Pure-Lean assemblers (`AsmV2`) encode instructions directly against verbatim Intel XED (`296` blocks) and official Arm `ISA_A64_xml` (`173` rows, `19` groups) tables and emit ELF64 `.o` objects. | Closed dual-arch assembly proofs + vendor-ISA `.text` byte encoders ([Core](LeanQbe/Claims/Core/Compiler.lean), [X64](LeanQbe/Claims/X64/Compiler.lean), [Arm64](LeanQbe/Claims/Arm64/Compiler.lean), [X64 AsmV2](LeanQbe/Claims/X64/AsmV2.lean), [Arm64 AsmV2](LeanQbe/Claims/Arm64/AsmV2.lean)) |
| **IR Semantics: Defined Operations, Constant-Time-by-Default, Indirect Calls (`callTable`) \& `SIMD1`** | **Wave 1 (`IR-UB`, `CT`) + Wave 2 (`IC-1..IC-4c`, `CO-1..3`, `LP-4`) are 100% landed**, plus **Phase 3 `SIMD1`**. The IR gives `27` formerly-undefined structural operations defined results and makes out-of-range `fptoui`/`fptosi` *unspecified* rather than undefined (`IR-UB`, `a1fa995f7`). Constant time is the default observation model (`CT-by-default`, `f238e1b04`): `ObsSem.ctDefault` ([CT/Semantics](LeanQbe/T/CT/Semantics.lean)) records memory addresses, branch outcomes, balanced call/return frames (`ObsSem.onRet`), table name and index on indirect calls (`ObsSem.onCallTable` in [WPGen.lean](LeanQbe/T/WPGen.lean) + `LeakEvent.callTable` in [CT/Profile.lean](LeanQbe/T/CT/Profile.lean) / [SemExt/CT.lean](LeanQbe/T/SemExt/CT.lean), closing duplicate-target secret-index leakage in `a83f495c7`), and explicit releases through `OpCode.declassify` ([Ops.lean](LeanQbe/T/Ops.lean)); [SmoothCT](LeanQbe/T/CT/SmoothCT.lean), [Refines](LeanQbe/T/CT/Refines.lean), [PublicFlow](LeanQbe/T/CT/PublicFlow.lean), and [OptPublic](LeanQbe/T/CT/OptPublic.lean) prove noninterference (`Func.smoothCT_noninterference`, `CT.secret_cannot_leak`) and leak refinement (`PassLeakRefines.{refl,renorm,comp,ofRel}`, `Func.optPublic_passLeakRefines`). Indirect calls use bounded function tables (`CallTable`, `Expr.callTable`, `TFlat.callTable` in [IL.lean](LeanQbe/T/IL.lean) / [Flat.lean](LeanQbe/T/Flat.lean); an out-of-bounds index is UB; `Target.TablesOk`) with constant-index devirtualization inside `fold`, `callTable`-aware Theorem B determinism (`Module.relocCheck_sound`), table-preserving legalization, register allocation, block layout, and target-generic `*Tables` top-level drivers, compositional linkers, and certificates (`IC-4a`, `a83f495c7`: `compileModuleTables*`, `LinkedCertTables`, `linkChunksTables_fnSpec*`), **dual-architecture** `.text` trampoline tables — x86-64 8-byte trampolines with pinned `ElfLower` jumps (`IC-4b`: `x64CallTable_spec`, `NativeBridge.x64_tablesOk_of_codeImage` in [Amd64 CodeImageBridge](LeanQbe/T/Amd64/AsmV2/CodeImageBridge.lean)) and AArch64 4-byte trampolines with `ImageCheck` `.ADR` support (`IC-4c`, `4dc9b7750`: `armFrame` `callIdxReg? = some (.reg .X9)`, `tableStride = 4`, `armPostPair_lowerFn_tables_correct`, `arm64_tablesOk_of_codeImage` in [Arm64 CodeImageBridge](LeanQbe/T/Arm64/AsmV2/CodeImageBridge.lean)) — `FastInterp` `Pack64VM` opcode `131`, and C / C++ / QBE text emission ([PrintC](LeanQbe/T/PrintC.lean), [PrintCpp](LeanQbe/T/PrintCpp.lean), [PrintQbe](LeanQbe/T/PrintQbe.lean)). **Phase 3 `SIMD1`** (`0b73b6ba8`) adds `7` total packed-vector `OpCode`s (`pcmpMask`, `vmovemask`, `splat`, `insertLane`, `extractLane`, `perm128`, `permd` in [Ops.lean](LeanQbe/T/Ops.lean), zero new `Ty`/`Expr`/`TFlat` constructors, DOIT/DIT zero-leakage), `v256 → 2× v128` `Legal` splitting (`Legal.legal_v256_to_v128_spec` in [LegalMemLemmas.lean](LeanQbe/T/LegalMemLemmas.lean)), and `v128`/`v256` `Spill`/`Rega` support with conditional `vzeroupper` (`Rega.lowerFn_vzeroupper_spec` in [RegaLemmas4.lean](LeanQbe/T/RegaLemmas4.lean)). | `≤ std3` headlines in `scripts/headlines.d/{ir_next,amd64}.txt` plus dual-arch tests [CtOmnisemanticsTest](LeanQbeTest/T/CtOmnisemanticsTest.lean), [CtOptPublicTest](LeanQbeTest/T/CtOptPublicTest.lean), [CallTableOptTest](LeanQbeTest/T/CallTableOptTest.lean), [CallTableRegaTest](LeanQbeTest/T/CallTableRegaTest.lean), [CallTableLinkTest](LeanQbeTest/T/CallTableLinkTest.lean), [CallTableX64Test](LeanQbeTest/T/CallTableX64Test.lean), [CallTableArm64Test](LeanQbeTest/T/CallTableArm64Test.lean), [CallTableFastInterpPrintCTest](LeanQbeTest/T/CallTableFastInterpPrintCTest.lean), [Simd1VectorIrTest](LeanQbeTest/T/Simd1VectorIrTest.lean), and [Simd1VectorIrArm64Test](LeanQbeTest/T/Simd1VectorIrArm64Test.lean); `PassLeakRefines` covers `OptPublic` and the pass combinators but not yet the main `fold`/`gvn`/`legal`/`rega` pipeline, `RB64` rejects `callTable`, and `FastInterp` treats `SIMD1` ops as unsupported |
| **[C0 & MiniRust Frontends, Separation-Logic Automation](LeanQbe/T/Frontend/C0/README.md)** | Most large verified programs are written in **Extended C0** ([C0.lean](LeanQbe/T/Frontend/C0.lean)) (plus a small **C++0** subset under `Frontend/C0/Cpp/`), a small C-like subset with structs and bitfields verified via the `FrameCalc` separation-logic tactic suite ([guide](docs/framecalc_guide.md)). C0 supports bounded indirect calls through `call_table` and mutually recursive declarations via `c0_decl! (cyclic := true)` (`CO-1`, `LExpr.wp_callTable`, [C0CallTableTest](LeanQbeTest/T/C0CallTableTest.lean)); C++0 adds virtual dispatch (`virtual`, `override`, `final`, `= 0`, virtual destructors, `cpp0::is_a`, `cpp0::dyn_cast`; `Cpp/Obj/{Hierarchy,VTable,ObjLower}`) with slot-indexed `vthunkName` and fail-closed duplicate-definition rejection in `topoSortFnDefs`, lowers function pointers and lambdas to `call_table` (`CO-2` + `CPP-LAM-1`, [CppVirtualBoringTest](LeanQbeTest/T/CppVirtualBoringTest.lean)), and verifies a 4-subsystem polymorphic dispatch demo down to closed dual-arch x86-64 and AArch64 `byteSem` (`CO-3`, `9afb0766e`: [BoringSslDispatchDemoTest](LeanQbeTest/T/BoringSslDispatchDemoTest.lean), [BoringSslDispatchDemoX64Test](LeanQbeTest/T/BoringSslDispatchDemoX64Test.lean), [BoringSslDispatchDemoArm64Test](LeanQbeTest/T/BoringSslDispatchDemoArm64Test.lean)). Separately, **MiniRust** (`8` modules under `LeanQbe/T/Frontend/MiniRust/`, [CompileSound](LeanQbe/T/Frontend/MiniRust/CompileSound.lean)) proves demonic refinement (`compileFunc_sound`, `compileProgram_sound`) for a Rust MIR subset with stack-allocated `&mut` borrowing, enums (`SetDiscriminant`/`Downcast`/`switchInt`), and bounds-checked indexing, realized to closed host-free x86-64 and AArch64 machine bytes across all `4` demo functions ([X64 NativeMiniRust](LeanQbe/T/Amd64/Examples/NativeMiniRust.lean), [Arm64 NativeMiniRust](LeanQbe/T/Arm64/Examples/NativeMiniRust.lean)). Alongside it, **`MiniRustSpec`** (`43` modules under `LeanQbe/T/Frontend/MiniRustSpec/`, including `22` verbatim AeneasBelt `Specr` + `MiniRust` TCB modules in [Upstream/All](LeanQbe/T/Frontend/MiniRustSpec/Upstream/All.lean), shared stepping kit [StepKit](LeanQbe/T/Frontend/MiniRustSpec/StepKit.lean), [BasicMemBridge](LeanQbe/T/Frontend/MiniRustSpec/BasicMemBridge.lean), [AeneasProgramBridge](LeanQbe/T/Frontend/MiniRustSpec/AeneasProgramBridge.lean), [CompileSoundThm](LeanQbe/T/Frontend/MiniRustSpec/CompileSoundThm.lean), [Examples](LeanQbe/T/Frontend/MiniRustSpec/Examples.lean)) embeds unmodified AeneasBelt `MiniRust.Machine.step` / `MiniRust.Machine.new` (`ConcurrentMemory` + `BasicMem X86_64`), proves exact bidirectional operational equivalence (`aeneasCallWp_iff_regFuncWp`) and whole-program `Specr.SafeStepsIO` / `Machine.SafeProgram` compiler soundness (`compileFunc_sound_aeneas`, `compileFunc_sound_safeStepsIO_u64_bin`, currently for `PureLocalScalarFn`), and realizes both `mr_spec_gcd` and the verbatim 7-local Charon `aeneas_gcd` symmetrically to closed host-free x86-64 and AArch64 machine bytes (`{mrSpecGcd,aeneasGcd}_{x64,arm64}_spec`). | C0 takes its formal meaning from the elaborated SSA IR (no independent C99 semantics); MiniRust & `MiniRustSpec` prove MIR-to-IR refinement (`≤ std3`) + symmetric dual-arch `byteSem` realizations ([X64 NativeMiniRustSpec](LeanQbe/T/Amd64/Examples/NativeMiniRustSpec.lean), [Arm64 NativeMiniRustSpec](LeanQbe/T/Arm64/Examples/NativeMiniRustSpec.lean)) |
| **[Verified SAT Solvers (`Kissat` & `Vibesat`)](LeanQbe/T/Examples/Kissat/README.md)** | A `418`-function C0 port of Kissat 4.0.4 proved sound for both SAT and UNSAT results on parsed DIMACS CNF bytes without external proof logging, including verified algorithmic parity with upstream Kissat 4.0.4 across inprocessing, variable elimination, and embedded Kitten sub-solver routines, hot-loop watch prefetching and invariant hoisting, and a 3-tier regression suite (`22` fast lockstep sentinels); intentional deviations from upstream Kissat 4.0.4 — including local fixes to upstream bugs (such as the `kissat_classify` `bigbig` threshold fix from `0.99%` to `99.0%` binary clauses on `> 100k`-clause CNFs), formal memory-safety guards, and non-behavioral prefetch hints — and replicated upstream quirks are documented inline and tracked in the [Kissat deviation ledger](docs/kissat_deviation_ledger.md). Also includes a minimal `59`-function CDCL solver (`KissatPlain`), and *Vibesat* (`438` host functions) extending Kissat with verified GF(2) Gaussian-elimination checking and a verified pigeonhole/cardinality refuter. | Closed dual-arch assembly for Kissat ([X64](LeanQbe/Claims/X64/KissatFidelity.lean), [Arm64](LeanQbe/Claims/Arm64/KissatFidelity.lean)) & `KissatPlain`; IR + guest-parametric assembly for Vibesat ([Core](LeanQbe/Claims/Core/VibesatGf2.lean), [X64](LeanQbe/Claims/X64/Vibesat.lean)) |
| **[Unified SMT Proof Checking (`CheckCoreExt`: `Cpc` & `Sundance`), Self-Certifying Solver & `by sundance` Tactic](LeanQbe/T/Examples/Sundance/README.md)** | A `401`-function shared C0 SMT proof checker (`checkCoreExtMod`, length kernel-checked by `checkCoreExtMod_len`) unifying the CPC and Sundance pipelines (`210` zero-reproof linked sub-checker functions across `LratBytes`, congruence closure, linear Farkas / Bellman-Ford, bitvector polynomials, associative-commutative normalization, `Cutsat` LIA, and commutative-ring polynomials + `191` CheckCore-local validation, rule-dispatch (including `0x0081..0x0088`), and replay functions, packaged as `checkCoreExtSundanceProc` in [SundanceProcBridge](LeanQbe/T/Examples/Cpc/CheckCore/Proofs/SundanceProcBridge.lean)), alongside the `145`-function standalone Sundance `eLRAT+`/`CPC1` checker (`sundanceCheckModule`) with closed dual-arch `byteSem` realizations. The companion self-certifying Sundance solver ([Driver](LeanQbe/T/Examples/Sundance/Src/Driver.lean), [CdclT](LeanQbe/T/Examples/Sundance/Src/CdclT.lean), [ArrayTheory](LeanQbe/T/Examples/Sundance/Src/ArrayTheory.lean), [Cnf](LeanQbe/T/Examples/Sundance/Src/Cnf.lean), [BvTheoryElim](LeanQbe/T/Examples/Sundance/Src/BvTheoryElim.lean)) upgrades `CdclT` + `LRAT` with 2-watched-literals, VSIDS, restarts, and upward Array saturation; adds a `QF_BOOL` pure-clause Tseitin bypass and zero-copy DIMACS streaming; introduces `BvTheoryElim` (`bvTheoryElimFns_wf`, `≤ std3`) for fail-closed certified `QF_ABV` / `QF_UFBV` / `QF_AUFBV` reduction (`RulesArray` + `SUB_CC` + `SUB_ART` UNSAT proofs checked by the verified checker, plus independent `"ABVM"` SAT model validation); enforces a hard `PROB.ASSERTS` immutability gate (`8eb42fb15`: `drv_prob_matches_orig` in [Driver](LeanQbe/T/Examples/Sundance/Src/Driver.lean) and `prob_matches_orig` in [stage_sundance_static.py](scripts/perf/stage_sundance_static.py), zero solver `arena_add_assert` injection remaining outside `Arena`/`Parser`); adds lazy LRA model materialization, sparsest-column simplex pivots, and nearest-side-first B&B (`SUN-FID-1e-simplex`, `96dbfb5bd`: [LraSimplex](LeanQbe/T/Examples/Sundance/Src/LraSimplex.lean), [LiraBb](LeanQbe/T/Examples/Sundance/Src/LiraBb.lean)); and hardens `FarkasEmit` capacity/bounds checks (`99806918a`). The driver checks certificates only with `CheckCoreExt` (no legacy `Sundance.Check` closure); a single-pass streaming CDCL + binary LRAT solver ([KissatLrat](LeanQbe/T/Examples/Sundance/Src/KissatLrat.lean), `SUN-PERF-3`) removes the double solve, `NopCombine` admits `UFDTLIA` (`SUN-FID-1a`), and the `LiraSmt2` certified emitter reaches `65/67` certified on its `SUN-FID-1d` cohort. Built on `CheckCoreExt`, the `tier1/`-hosted **`by sundance`** reflection tactic ([Tactic](tier1/SundanceTactic/Tactic.lean), [Checker](tier1/SundanceTactic/Checker.lean), [Solve](tier1/SundanceTactic/Solve.lean), [RefuteCheckCoreExt](LeanQbe/T/Examples/Sundance/Tactic/RefuteCheckCoreExt.lean)) closes goals in a `Prop` + `Int` LIA + `UF` fragment (`bv_decide`-style) via a persistent `sundance-solve --serve` worker (or interpreter fallback), checks the returned proof with unified `401`-fn `checkCoreExtSundanceProc` via `LeanQbe.Attest.runExec` (`checkCoreExtInterpRealLit` or imported native realization), and closes the goal with `O(\|p\| log \|p\|)` prefix verification (`checkCoreExt_refute_prefix_sized`). Open solver/checker gaps and fail-closed boundaries are tracked in the [Sundance deviation ledger](docs/sundance_deviation_ledger.md). | Closed `≤ std3` QBE-IR `ModuleOk`, `Unsat` / `UnsatDt`, `SundanceProcBridge`, & tactic refutation bridges ([SubLink](LeanQbe/T/Examples/Cpc/CheckCore/Proofs/SubLink.lean), [Sub/AcCrpLia](LeanQbe/T/Examples/Cpc/CheckCore/Proofs/Sub/AcCrpLia.lean), [SubBridges](LeanQbe/T/Examples/Cpc/CheckCore/Proofs/SubBridges.lean), [Sundance CheckCert](LeanQbe/T/Examples/Sundance/Proofs/CheckCert.lean)), plus closed dual-arch `byteSem` realizations for `sundanceCheckModule` ([X64](LeanQbe/T/Amd64/Examples/NativeSundanceCheck.lean), [Arm64](LeanQbe/T/Arm64/Examples/NativeSundanceCheck.lean)) and `≤ std3` `Func.Wf` (`bvTheoryElimFns_wf`, `sundanceSolverMod_wf`) for the untrusted self-certifying solver; `by sundance` adds one `_interp_obs` or `_native_obs` axiom per invocation (no mixed `UF+LIA` reification or `Nat → Int` yet; SAT countermodels are printed but not reconstructed), and assembly certs for `CheckCoreExt` remain future work |
| **[Bitvector Bitblasting](bv_decide_qbe/README.md), [Proof (`LRAT`)](LeanQbe/T/Examples/LratBytes/README.md) & [Algebraic (`ARiSCA`)](LeanQbe/T/Examples/Arisca/README.md) Checkers** | A `64`-function C0 bitblaster linked with Kissat (`482` fns, closed) or with a sandboxed algebraic solver (`114` host fns, guest-parametric) proving unsatisfiability against Lean's standard bitvector semantics (`BVLogicalExpr.Unsat`); a full Binary LRAT unsatisfiability proof checker (RUP, RAT, and clause deletion); and the *ARiSCA* algebraic multiplier checker (pure-Lean verifier, standalone `45`-function C0 checker, and Wasm-sandboxed C++20 solver + C0 checker). | Closed assembly + machine-byte realizations for LRAT & standalone ARiSCA ([X64 LRAT](LeanQbe/Claims/X64/Lrat.lean), [X64 ARiSCA](LeanQbe/Claims/X64/Arisca.lean), [X64 ByteSem](LeanQbe/Claims/X64/ByteSem.lean), [X64 Bitblast](LeanQbe/Claims/X64/Bitblast.lean)) |
| **[Hardware Equivalence & Bounded Model Checking](LeanQbe/T/Examples/Cec/README.md)** | Combinational equivalence checking (`Cec`, `520` functions), AIGER 1.9 hardware circuit equivalence front doors (`CecFrontDoor` `540`/`541` fns, `CecFrontDoor19` `548` fns), hybrid SAT + algebraic equivalence checking (`CecHybrid`, `584` host + materialized `310`-fn Wasm guest), a hardware safety-witness checker (`AigerWitness`, `23` functions, HWMCC format), a `k`-step bounded model checker (`AigerBmc`, `544` functions), inductive-invariant / Wasm-SFI IC3/PDR checkers (`IndInv` `547` fns, `WasmPdr` `583` fns), generic gate-level netlist sequential-equivalence infrastructure (`Cec/Netlist/`: Alur–Henzinger reactive-round semantics, raw structural Verilog AST `<->` elaborated-netlist lowering soundness, an in-kernel `BijectiveRMap 11548` checker, `O(N)` `ByteArray` witness emitters in [NativeWitnessEmit](LeanQbe/T/Examples/Cec/Netlist/NativeWitnessEmit.lean), and the arch-free Tier-0 zero-gap master bridge [SiliconMiterBridge](LeanQbe/T/Examples/Cec/Netlist/SiliconMiterBridge.lean) composing all five native checkers directly into `Baochip1xSiliconCorrectness` + `ByteSpanNetlistSat` without unproved lowering hypotheses), and verified x86-64 `@[native_realization]` checkers & emitters for shard witness/coverage (`ShardCoverNative`, `5` fns), multi-cut AIG substitution & `MulStage1` linkage (`MulCutNative` v2, `40` fns: `aigCutSubstCheckProc` + `mulCutLinkCheckProc`, `miterEquiv_mul1Sub_of_mulCutLinkPosts`), `ElabNetlist → AigerSeq` lowering & `ELAG`-to-`CEC2` miter linkage (`ElabAigNative`, `17` fns), 4-pass `VSP1` raw-Verilog byte-span/hierarchy/clock checking (`VerilogSpanNative`, `15` fns + `O(N)` [SiliconEmit](LeanQbe/T/Examples/Cec/VerilogSpanNative/SiliconEmit.lean)), and unified `36`-fn `WordNetlist → AigerSeq` & modular `ModWordPkg`-to-`CEC2` left-miter checking across all `20` `WordOp`s plus modular calls (`WordAigNative`: `check_word_aig` and `check_mod_word_miter`, `0` scratch bytes, + strashed emitter [ModEmit](LeanQbe/T/Examples/Quartz/Backend/WordAigNative/ModEmit.lean)). | Closed dual-arch assembly across the five core checkers ([Cec](LeanQbe/Claims/X64/Cec.lean), [CecFrontDoor19](LeanQbe/Claims/X64/CecFrontDoor19.lean), [CecHybridGuest](LeanQbe/Claims/X64/CecHybridGuest.lean), [AigerWitness](LeanQbe/Claims/X64/AigerWitness.lean), [AigerBmc](LeanQbe/Claims/X64/AigerBmc.lean)) + IR/FastInterp proofs for `IndInv`/`WasmPdr`, netlist bridges ([SeqBridge](LeanQbe/T/Examples/Cec/Netlist/SeqBridge.lean), [ReactiveSemantics](LeanQbe/T/Examples/Cec/Netlist/ReactiveSemantics.lean), [ReactiveElabSound](LeanQbe/T/Examples/Cec/Netlist/ReactiveElabSound.lean), [RMapBijectivity](LeanQbe/T/Examples/Cec/Netlist/RMapBijectivity.lean), [SiliconMiterBridge](LeanQbe/T/Examples/Cec/Netlist/SiliconMiterBridge.lean)), and x86-64 `byteSem` checkers ([NativeShardCover](LeanQbe/T/Amd64/Examples/NativeShardCover.lean), [NativeMulCut](LeanQbe/T/Amd64/Examples/NativeMulCut.lean), [NativeElabAig](LeanQbe/T/Amd64/Examples/NativeElabAig.lean), [NativeVerilogSpan](LeanQbe/T/Amd64/Examples/NativeVerilogSpan.lean), [WordAigNative](LeanQbe/T/Examples/Quartz/Backend/WordAigNative/Cert.lean), [ModSound](LeanQbe/T/Examples/Quartz/Backend/WordAigNative/ModSound.lean), [NativeWordAig](LeanQbe/T/Amd64/Examples/NativeWordAig.lean)) |
| **[Hardware RTL-to-ISA Verification (`Quartz` / `Bao1x`)](LeanQbe/T/Examples/Quartz/Bao1x/Netlist/README.md)** | Embedded hardware-description framework (`Quartz`, including the unified `36`-fn x86-64 `WordAigNative` + [NativeWordAig](LeanQbe/T/Amd64/Examples/NativeWordAig.lean) image exporting `check_word_aig` and `check_mod_word_miter` with `0` scratch bytes across all `20` `WordOp`s and modular calls, proving `modWordPkg_eq_origProb_left_of_post` (`≤ std3`) in [ModSound](LeanQbe/T/Examples/Quartz/Backend/WordAigNative/ModSound.lean) with strashed witness emission in [ModEmit](LeanQbe/T/Examples/Quartz/Backend/WordAigNative/ModEmit.lean)) and a concrete whole-chip `RV32` verification case study for the `Bao1x` SoC (`11,548` flip-flops across `VexRiscvCore`, `16` cache SRAM wrappers, and `CramAxiSoc`), anchored by an auditor-facing correctness specification ([Baochip1xCorrectnessSpec](LeanQbe/T/Examples/Quartz/Bao1x/Verify/Baochip1xCorrectnessSpec.lean): explicit `SiliconFunctionalPins`, `2,319`-bit connected output projection, non-vacuous `SiliconStepEquiv`, `1,248`-FF ATPG erasure / `412`-FF debug decoupling / `1,210`/`3`/`38` async-reset isolation, whole-chip `18`-SRAM multi-clock bisimulation + `RV32` projection, and universal `transfer_hyperproperty`) and `11` turnkey silicon-level 2-trace security noninterference & 1-trace SoC datasheet theorems over `(siliconStep ⊗ ChipRams18)` ([SiliconDatasheetTheorems](LeanQbe/T/Examples/Quartz/Bao1x/Verify/SiliconDatasheetTheorems.lean): ATPG noninterference, `CoreUser` Hamming-distance separation & sticky lock, JTAG debug idle isolation, AXI4-to-AXI4-Lite adapters, CSR bridge AW/AR mutex, Mailbox FIFO/AbortFSM + physical cut-SRAM zero-RDW, ticktimer, idleSleep `sleepReq`, timers, and `20`-bank IRQ W1C). Split cleanly across two non-circular tiers: `13` pure `≤ std3` Tier-0 modules in `Bao1x/Netlist/` ([CellLibAudit](LeanQbe/T/Examples/Quartz/Bao1x/Netlist/CellLibAudit.lean), `StdCells51`, `StdCellsSeq`, `WholeChipAlign`, the hoisted theorem cores `CecCore`, `AriscaBridge`, `Layer4Core`, and `ZeroGapCore`, and the kernel-checked `62`-module `98,160`-op modular `W2AG` v1 [QuartzWordCerts](LeanQbe/T/Examples/Quartz/Bao1x/Netlist/QuartzWordCerts.lean), `0` `_native_obs`) registered in `LeanQbe.T.Examples.Hub`, paired with `10` Tier-1 JIT-attested modules in `tier1/Bao1xNetlist/` (`238`-LOC pure `≤ std3` [WholeAttest](tier1/Bao1xNetlist/WholeAttest.lean), [WrapperAudit](tier1/Bao1xNetlist/WrapperAudit.lean) verifying all `12` composite sequential wrappers from SHA-256-pinned Verilog, [Sha256Attest](tier1/Bao1xNetlist/Sha256Attest.lean), [Layer4Bridge](tier1/Bao1xNetlist/Layer4Bridge.lean), `JitCecCore`, `AriscaMulBridge`, `ZeroGapBridge`, `Layer4ComposeTest`, `SyntheticCec`, and opt-in `LiveWholeChip`), plus the zero-gap Tier-0 master bridge [SiliconMiterBridge](LeanQbe/T/Examples/Cec/Netlist/SiliconMiterBridge.lean). | `327` root kernel-audited `≤ std3` theorems in `bao1x.txt` ([Baochip1xCorrectnessSpec](LeanQbe/T/Examples/Quartz/Bao1x/Verify/Baochip1xCorrectnessSpec.lean), [SiliconDatasheetTheorems](LeanQbe/T/Examples/Quartz/Bao1x/Verify/SiliconDatasheetTheorems.lean), [Bao1xEndToEnd](LeanQbe/T/Examples/Quartz/Bao1x/Verify/EndToEnd/Bao1xEndToEnd.lean), [Baochip1xRefinesRv32](LeanQbe/T/Examples/Quartz/Bao1x/Verify/Invariants/Baochip1xRefinesRv32.lean), [Baochip1xChipRams18](LeanQbe/T/Examples/Quartz/Bao1x/Verify/Invariants/Baochip1xChipRams18.lean), [AuditCaveats](LeanQbe/T/Examples/Quartz/Bao1x/Verify/AuditCaveats.lean), [CellLibAudit](LeanQbe/T/Examples/Quartz/Bao1x/Netlist/CellLibAudit.lean), [QuartzWordCerts](LeanQbe/T/Examples/Quartz/Bao1x/Netlist/QuartzWordCerts.lean)), plus `28` Tier-1 theorems (`≤ std3 + attest_obs`) in `scripts/headlines.d/tier1/{bao1x,bao1x_oracle_x64}.txt` ([WholeAttest](tier1/Bao1xNetlist/WholeAttest.lean), [WrapperAudit](tier1/Bao1xNetlist/WrapperAudit.lean), [Layer4Bridge](tier1/Bao1xNetlist/Layer4Bridge.lean), [Sha256Attest](tier1/Bao1xNetlist/Sha256Attest.lean)) |
| **RISC-V: `Kraken.RISCV`, [Verified RV32IM Backend (`LeanQbeRv32`)](LeanQbe/T/Rv32/README.md) \& [Bao1x Refinement & End-to-End Silicon Execution](LeanQbe/T/Examples/Quartz/Bao1x/Verify/KrakenRefines/README.md)** | **Milestone 1** (`549ef7293`): `Kraken/RISCV/` (`29` modules, lib `KrakenRISCV`) models RV32IM + RV64IM + Zifencei + RV32C with a kernel-proved codec round trip (`Kraken.RISCV.decode32_encode32` in [Encode.lean](Kraken/RISCV/Encode.lean)), Harvard-style byte-fetching semantics ([ByteSem.lean](Kraken/RISCV/ByteSem.lean): `byte_eventually_sound_at_ra`, compressed 16-bit fetch `byteStep1_of_fetch16`), a parser / printer / delaborator, and the `krakenrunner_riscv` runner ([KrakenRunnerRISCV.lean](KrakenRunnerRISCV.lean)) used by the QEMU differential suite ([Kraken/RISCV/Test](Kraken/RISCV/Test/README.md)). **Milestone 2** (`31734515c`): `LeanQbe/T/Rv32/` (`17` modules, lib `LeanQbeRv32`) compiles flat IR to RV32IM machine bytes and proves `compileRv32_byteSem_sound` ("Connection Theorem 1", [ByteSemBridge.lean](LeanQbe/T/Rv32/ByteSemBridge.lean); store-free modules, with the `Func.wpAligned`-based `compileRv32_byteSem_sound_aligned` lifting that restriction), an independent single-cycle simulation of the Quartz `rv32imFullCore` by Kraken (`OracleRv32im.rv32imFullCore_refines_kraken_riscv` in [OracleRv32im.lean](LeanQbe/T/Rv32/OracleRv32im.lean), for images without `FENCE.I`), and end-to-end runs of compiled programs on that core ([Rv32imEndToEnd.lean](LeanQbe/T/Rv32/Examples/Rv32imEndToEnd.lean): `rv32imFullCore_runs_addMul32_correct`, `rv32imFullCore_runs_sumArray32_correct`, plus non-vacuity runs) whose statements mention no `Kraken.*` constant (enforced by an in-file `run_meta` audit). **Milestone 3** (`65f77603d`, `c3df19f8f` `memEn`-gated `memLrsc`/`memAmo`): `Bao1x/Verify/KrakenRefines/` (`17` modules) proves the live Bao1x datapath equal to Kraken's RV32IM interpreter for every word Kraken decodes (`bao1x_datapath_eq_kraken_rv32im`: all `49` RV32IM + FENCE / FENCE.I + ECALL / EBREAK instructions, with RVC decompression matched by `bao1x_rvcDecomp_of_kraken`), 4-stage pipeline and ICache / DCache invariants, M2 `AxiCrossbar` round trips, and Connection Theorems 2A (`bao1xCore_sound_of_kraken_eventually` in [CoreRefinesKraken.lean](LeanQbe/T/Examples/Quartz/Bao1x/Verify/KrakenRefines/CoreRefinesKraken.lean)) and 2B (`baochip1xQuartz_sound_of_kraken_eventually`, `baochip1xSilicon_sound_of_kraken_eventually`, `baochip1xSilicon_kraken_of_cert` in [Baochip1xRefinesKraken.lean](LeanQbe/T/Examples/Quartz/Bao1x/Verify/KrakenRefines/Baochip1xRefinesKraken.lean)). **Milestone 4** (`69b7dafe9`): `Bao1x/Verify/EndToEnd/` (`8` modules, `11,258` LOC, entrypoint [Bao1xEndToEnd.lean](LeanQbe/T/Examples/Quartz/Bao1x/Verify/EndToEnd/Bao1xEndToEnd.lean)) composes Milestones 2 and 3 into **TCB-free end-to-end Bao1x silicon execution** for LeanQbe-compiled `addMul32` and `sumArray32` (`9` exported `≤ std3` theorems across the `4,625`-FF 3-clock-domain `qVexRiscvCore`, the `11,548`-FF whole-chip Quartz RTL `qBaochip1xSiliconWrap`, any coupled `11,548`-FF synthesized gate-level netlist via `SiliconChipClosedRun` and 1-line `Baochip1xSiliconCorrectness` corollaries `bao1xSilicon_runs_{addMul32,sumArray32}_of_cert`, plus live 41-cycle `kernel_rfl` concrete witness `bao1x_endToEnd_nonvacuity_witness` executing `addMul32(6, 7, 0) = 42` + whole-chip entry + `sumArray32([42])` entry), discharging `CoreStepGuard`/`PipeGhost`/`hNoEbreak` via joint-induction fetch lockstep and enforcing compile-time `TCB_FIREWALL_OK` with `Kraken.RISCV` and the RV32 compiler completely outside the exported TCB. | `24` `≤ std3` headlines in `scripts/headlines.d/riscv.txt` (M1 + M3) plus `11` M3/M4 `≤ std3` headlines in `scripts/headlines.d/bao1x.txt` (`327` total, covering all `9` `Bao1xEndToEnd` theorems + `bao1x_core_exec_addMul32_witness` + `baochip1xSilicon_kraken_of_cert`); `LeanQbeRv32` (M2) and `Kraken.RISCV.Encode` are not in `scripts/check.sh` build targets and are checked by in-file `#guard_msgs in #print axioms` under `lake build LeanQbeRv32 KrakenRISCV` |
| **[WebAssembly SFI Sandboxing](LeanQbe/T/Wasm/README.md)** | Software Fault Isolation (SFI) proving universal host-memory & auxiliary-state isolation at the IR level for every validated freestanding (no-WASI) `.wasm` module (including topological-order acyclicity), plus closed dual-arch assembly safety certificates for sample, bulk-memory (`memory.size`/`grow`/`fill`/`copy`), `47 + 310` ARiSCA Wasm, and `584 + 310` `CecHybridGuest` (`wm.auxBytes = 0`), and a closed `425`-function QBE-IR/`.interp` ARiSCA Wasm package (`shippedAriscaWasmUnit`). Lets untrusted C++/Rust heuristics run inside a sandbox while a verified host checks their output. | Universal IR isolation + closed dual-arch assembly certs ([Core](LeanQbe/Claims/Core/WasmSfi.lean), [X64](LeanQbe/Claims/X64/WasmSfi.lean), [X64 Bulk](LeanQbe/Claims/X64/WasmSfiBulk.lean), [Arm64](LeanQbe/Claims/Arm64/WasmSfi.lean), [Arm64 Bulk](LeanQbe/Claims/Arm64/WasmSfiBulk.lean)); differential conformance tested against V8 |
| **[In-Lean Execution, Tier-1 Workspace & `FastInterp`](LeanQbe/T/FastInterp/README.md)** | A unified `runExec` interface ([ExecConfig.lean](LeanQbe/T/Native/ExecConfig.lean), [LeanQbeAttest.lean](attest/LeanQbeAttest.lean)) runs verified IR procedures in three modes: (1) **native JIT** on Linux x86-64/AArch64 via a `23`-line strict write-or-execute (`W^X`) C loader ([LeanQbeNative.lean](native/LeanQbeNative.lean)), (2) **verified interpreter** (automatic fallback on unsupported or `W^X`-restricted hosts, running purely via verified `interpFlatCallBA` with zero C or CPU-ISA assumptions and arbitrary `.interp` hooks sealed out), or (3) **pure Lean kernel reduction** (zero extra axioms). Tier-1 consumers live in a separate non-circular workspace ([tier1/lakefile.toml](tier1/lakefile.toml): [Tier1.PostKit](tier1/Tier1/PostKit.lean), static [Tier1.Host](tier1/Tier1/Host.lean) + `QbeCompiler`, `tier1/SundanceTactic/` (`by sundance`), `tier1/Bao1xNetlist/` (`10` JIT-attested Bao1x modules), `tier1/Examples/` (`NativeCollatz`, `NativeLrat*`, `NativeLimbs*`, `NativeCec/*`, `PolyDenote/*`, `WasmSfiLz4/*`), and `tier1/Bench/GrindCheckers/*`; `bv_decide_qbe/` depends on (`require`s) `tier1` and `Tier1.Host`, and legacy `examples/_common/` is retired — all gated by [tier1_check.sh](scripts/tier1_check.sh) and firewall rule `[J1]` with zero transitional Tier-0 exclusions). Separately, the standalone fuel-free 8-byte packed-bytecode VM (`Pack64VM`, with `Pack64VMStep` factored alongside `Pack64VMStepSpec` and direct anti-TailMerge dispatch) adds `12`-form verified CISC address-mode folding (including 2-level affine chains), narrow-store truncation elimination, and signed-byte branch normalization (`FuseAmode`), a verified register-based 64-bit IR lowering & symbolic block-optimization pipeline (`RB64`, `checkBlockOpt`), `45` CFG-safe superinstructions, `9` active verified pure-Lean stdlib kernel families under opcode `130` (including 4×-unrolled `LimbAddKernel`, `ScanKernel`, `MemKernel`, and zero-RC `IndirectScanKernel` handlers, after retiring dead `op128`/`op129` legacy kernels; `FastInterp.Hub` exports `163` direct modules), verified `CheckCore`/`Sundance` inlining prepasses, and `callTable` dispatch as opcode `131` (`CallBank.execCallTableKNext`). | Closed machine-byte realizations for Collatz, Binary LRAT, Curve25519 limbs, standalone ARiSCA, dual-arch `NativeSundanceCheck`, x86-64 `shippedAriscaWasmUnit`, native CEC demos, x86-64 `Linarith`, `FiatCrypto` P-256, dual-arch `NativeMiniRust` & `NativeMiniRustSpec`, and x86-64 `NativeHmacHkdf` / `NativeShardCover` / `NativeMulCut` / `NativeElabAig` / `NativeVerilogSpan` / `NativeWordAig`; verified `Pack64VM`, `FuseAmode` & `RB64` ([Entry](LeanQbe/T/FastInterp/Entry.lean), [FuseAmodeLemmas](LeanQbe/T/FastInterp/FuseAmodeLemmas.lean), [SuperOpLemmas](LeanQbe/T/FastInterp/SuperOpLemmas.lean), [Pack64StdKernel](LeanQbe/T/FastInterp/Pack64StdKernel.lean), [BlockOptLemmas](LeanQbe/T/FastInterp/RB64/BlockOptLemmas.lean), [E2ELemmas](LeanQbe/T/FastInterp/RB64/E2ELemmas.lean), [AttestBridge](LeanQbe/T/FastInterp/AttestBridge.lean)) |
| **[Verified `grind` C0 Checkers](LeanQbe/T/Examples/GrindCheckers/README.md)** | Compact verified C0 checkers targeting Lean's `grind` tactic theories: a linear-arithmetic Farkas checker (`17` fns), a direct Bellman-Ford difference-logic solver (`4` fns), an associative-commutative (`AC`, `15` fns) normalizer/checker, a congruence-closure (`CC`, `14` fns) solver, and a `114`-fn Wasm-SFI self-certifying Dual-Simplex solver (`LinarithDirect`) — runnable via `FastInterp` or native JIT. | IR + `FastInterp` + native-interface proofs ([Linarith/Proc.lean](LeanQbe/T/Examples/GrindCheckers/Linarith/Proc.lean), [AC/Proc.lean](LeanQbe/T/Examples/GrindCheckers/AC/Proc.lean), [CC/Proc.lean](LeanQbe/T/Examples/GrindCheckers/CC/Proc.lean), [LinarithDirect/DirectProc.lean](LeanQbe/T/Examples/GrindCheckers/LinarithDirect/DirectProc.lean)) |
| **[First-Order Lean (LCNF) Runtime, Self-Hosting (`SH-1`/`SH-3`) & Verified Kernels](LeanQbe/T/LeanLCNF/README.md)** | An `80`-function pure-C0 runtime (`rtC0CoreMod`), reference-counting checker, and lowering pipeline for Lean's compiler IR (`LCNF`), extended with higher-order closures lowered to `O(1)` `callTable` dispatch (`lowerModuleHo`, `LP-4`) with Perceus RC soundness lifted to `HModuleOk` (`perceus_sound_ho`, `perceus_sound_ho_idx`; verified IR lowering still excludes closures), **Self-Hosting `SH-1`** (`9b5e9e3f8`: `O(N log N)` kernel-reducible [Lower1Fast](LeanQbe/T/LeanLCNF/Lower1Fast.lean) with `≤ std3` binary `Trie`-backed `StrTrie`/`NatMap` and `lowerModule{,Ho}Fast_eq`, `> 37`-param `extra_hi` spilling up to `293` params via `extraSlotOff`, topological `lowerModuleHo` split, table-aware `Driver.compileTFlatFnsWith`/`compileFnsWith`, and `6/6` Wave A1 native x86-64 parity + `0` leaks in [SelfHostWaveA1Test](LeanQbeTest/T/SelfHostWaveA1Test.lean)), and **Self-Hosting `SH-3`** (`1cbe62323`: table-driven `runExtPrim` lowering for `Init`/`Std` + unboxed-`RealWorld` POSIX IO primitives, `123`-fn pure-C0 dynamic-heap IO runtime `rtC0IoMod` in [LcnfC0Io](LeanQbe/T/LeanLCNF/LcnfC0Io.lean) + [lcnf_io_shim.c](test/lcnf/lcnf_io_shim.c) with `19` POSIX host externs leaving `rtC0CoreMod` untouched, `6/6` formerly-blocked cross-module lowering targets closed including `Driver.compileFns` (`6,893` decls), and Wave A3 standalone IO ELF64 binaries `lrat_check_lean`, `aiger_cec_lean`, and `sh3_stress_lean` achieving `3/3` bit-exact CLI parity across `15` invocations vs. `leanc -O3` with `0` leaks in [SelfHostWaveA3IoTest](LeanQbeTest/T/SelfHostWaveA3IoTest.lean)); plus functional-correctness proofs for ChaCha20 (single block), Curve25519 limb arithmetic, Union-Find, `FiatCrypto` NIST P-256 Montgomery mul/sqr (`Func.IsCT` + DOIT), and a `20`-function SHA-256 / HMAC-SHA256 / HKDF-SHA256 suite (`Func.IsCT` + DOIT, x86-64 `byteSem` `hmacHkdfReal`). | Closed dual-arch assembly for `rtC0CoreMod`, composed first-order E2E, and kernels ([Core LCNF](LeanQbe/Claims/Core/Lcnf.lean), [X64 LCNF Core](LeanQbe/Claims/X64/LcnfRuntimeCore.lean), [X64 LCNF Demos](LeanQbe/Claims/X64/LcnfRuntime.lean), [X64 Kernels](LeanQbe/Claims/X64/Kernels.lean), [NativeHmacHkdf](LeanQbe/T/Amd64/Examples/NativeHmacHkdf.lean)); `64` `≤ std3` headlines in `scripts/headlines.d/lcnf.txt` (including `SH-1` `Lower1Fast`/`extraSlotOff` and `SH-3` `rtC0IoMod` `Fn.Wf`/acyclic/ABI checks) |

---

## Dual-Architecture Native Performance (`43629c2d1`, `05e693bb3` \& `d78a3c3b0`)

Measured on dedicated **AMD EPYC Zen 5** (`x86-64`, `AMD EPYC 9B45`) and **Arm Neoverse-V2**
(`AArch64`) servers with `0` solver-vs-solver disagreements across architectures and builds (lower
wall-time ratios are faster):

- **Full-Archive Verified Kissat 4.0.4 (`N = 76,239` CNFs `@ 15.0 s`, commit `43629c2d1`, `418` fns,
  `AsmV2` ELF64 `0` relocations, `loopAlign = true`, `512 MiB` adaptive workspace, `457,434` total
  solver executions, `0` solver-vs-solver disagreements):**
  - *AMD EPYC Zen 5 (`x86-64`):* `C4` (`LeanQbe` native, `292,049 B` solver `.text`) solves
    `63,159 / 76,239` (`82.84%`, `PAR-2 5.418 s`) vs. `63,137` (`5.424 s`) for `C0-direct`
    (`clang -O3`, `+22` solves for `C4`) and `63,239` (`5.388 s`) for upstream Kissat 4.0.4 `C1`
    (`clang -O3`). Overall ratios are `0.9992× W-GM / 1.0075× W-AM` vs. `C1` (`147–227` W–L) and
    `1.0030× W-GM / 0.9940× W-AM` vs. `C0-direct` (`29–7` W–L); on the hardest `5–15 s` bucket
    (`N = 1,345`), `C4` runs at `0.9742× W-GM` vs. `C1` and `0.9870× W-GM` vs. `C0-direct`.
    `C4` matches `C0-direct` bit-for-bit on conflicts, decisions, and search ticks across all
    `63,130 / 63,130` (`100.000%`) mutually solved instances (`C4` vs. `C1` conflicts GM
    `1.0013×`, median `1.0000×`).
  - *Arm Neoverse-V2 (`AArch64`):* `C4` (`LeanQbe` native, `253,428 B` solver `.text`) solves
    `62,493 / 76,239` (`81.97%`, `PAR-2 5.668 s`), solving `+103` more instances than upstream `C1`
    (`62,390`, `5.708 s`) and matching `C0-direct` (`62,490`, `5.663 s`). Overall ratios are
    `0.9761× W-GM / 0.8800× W-AM` vs. `C1` (`276–173` W–L) and `1.0109× W-GM / 1.0146× W-AM` vs.
    `C0-direct` (`48–45` W–L); on the `5–15 s` bucket (`N = 1,201`), `C4` runs at `0.8218× W-GM`
    vs. `C1` (`0.9911× W-GM` vs. `C0-direct`). `C4` matches `C0-direct` bit-for-bit on conflicts,
    decisions, and search ticks across all `62,445 / 62,445` (`100.000%`) mutually solved instances
    (`C4` vs. `C1` conflicts GM `1.0011×`, median `1.0000×`).
- **Full-Archive Pure-Lean `Pack64VM` Bytecode Kissat (`N = 76,239` CNFs, Mode B2 of
  [run_fi_76k_devrez.sh](bench/kissat/run_fi_76k_devrez.sh): `@ 150 s` on `C1`-solved CNFs and
  `@ 15 s` on `C1` timeouts, commit `d78a3c3b0`, AMD EPYC Zen 5):** the verified bytecode VM solves
  `62,954 / 76,239` CNFs (`99.55%` of upstream `C1`'s `63,239`) with `0` solver-vs-solver
  disagreements and `55,732 / 55,732` SAT models verified, at `5.99× W-GM / 9.07× Median / 9.99×
  W-AM` wall time vs. `C1` (`clang -O3` upstream Kissat 4.0.4) and `8.92× W-GM / 9.29× Median` on
  the hardest `5–15 s` bucket, meeting the `< 10×` Goal-2 target on all three aggregates.
- **8-Suite Verified C0 (`LeanQbe` vs. `clang -O3`, `29` workloads, `5×` ABBA medians, + 9th
  `SundanceCheck` C0 gate; commit `05e693bb3`):**
  `0.955×` `Med GM` (`0.809×` `.text`) on AMD EPYC Zen 5 (`BigNum 0.705×`, `Collatz 0.894×`,
  `Bitblast 0.999×`, `Cec 1.004×`, `Kissat 1.006×`; `0.945×` `9`-suite `Med GM` with
  `SundanceCheck 0.870×`); `0.993×` `Med GM` (`0.884×` `.text`, `0` Arm64 `FallNOP` bytes) on Arm
  Neoverse-V2 (`BigNum 0.821×`, `UnionFind 0.912×`, `LRAT 1.018×`, `Bitblast 1.042×`, `Arisca
  1.044×`, `Kissat 1.046×`; `0.981×` `9`-suite `Med GM` with `SundanceCheck 0.886×`).
- **Sundance `dev` 4-Stage Self-Certifying SMT Proof Overhead (`320` SMT2 + `4` CPC1, `56` certified
  UNSAT proofs; commit `05e693bb3`):**
  `162/320` solved identically by `LeanQbe` and `clang -O3` (`0` contradictions, `100%` checked
  SAT models & UNSAT CPCP certificates); standalone `sundance_check_bytes` (`sun_chk_qbe`) median
  check time is `0.021 ms` (`32.69 MB/s`, `9.8%` median share of certified runtime, `1.369×`
  geomean `total_certified / solve_only`) on AMD EPYC Zen 5 and `0.018 ms` (`31.52 MB/s`, `8.5%`
  median share, `1.394×` geomean `total_certified / solve_only`) on Arm Neoverse-V2.
- **Sundance `10k` Dual-Architecture DevRez Sweep (`401`-fn `CheckCoreExt`):** `cert_check_failed`
  went from `178` to `0` (`d6e7ef20a` emitter fixes, `e7ab6607f` checker fixes), `d557add2f` fixed
  `32` OOM realloc `SIGSEGV`s and a `QF_DT` false SAT, and the sweep runs at `1.0106×` W-GM on Zen 5
  and `1.0084×` W-GM on Neoverse-V2.
  `SUN-PERF-1` fixes an `ENG_CDCLT` under-allocation (`swap_t3` `42×`, `swap_t1` `23×` faster),
  `SUN-PERF-2` adds a verified `O(N)` fast mode to `SubCcLfk` (`scopes_1000` `999×`, `chain_1000`
  `2,146×`), and `SUN-PERF-3` cuts `(solve-emit + check) / solve-only` from `2.58×` to `1.165×` on
  `QF_BOOL` and from `2.88×` to `1.184×` on `QF_BV`; `SUN-FID-1e-simplex` (`96dbfb5bd`) adds lazy LRA
  model materialization, sparsest-column simplex pivots, and nearest-side-first B&B (`+12` certified
  solves `265 → 277` on the `365`-instance slow `QF_LIA`/`QF_IDL`/`QF_UFIDL` cohort, `1.24×` geomean
  solve-only speedup, `0` contradictions); remaining upstream-parity gaps are ratcheted
  in [docs/sundance_deviation_ledger.md](docs/sundance_deviation_ledger.md) (`398 / 511` open).
- **Self-Hosting Lean (`LeanLCNF` `SH-1` & `SH-3`, commits `9b5e9e3f8` & `1cbe62323`):** Wave A1
  ([SelfHostWaveA1Test](LeanQbeTest/T/SelfHostWaveA1Test.lean)) compiles `6/6` cross-module Lean 4
  workloads with `rtC0CoreMod` (`0` `lcnf_rt.c` functions) to native x86-64 with `100%` checksum
  parity and `LEAKCHECK ok`, running faster than `leanc -O3` on `cec` (`0.72×`) and `rega`
  (`0.85×`); Wave A3 ([SelfHostWaveA3IoTest](LeanQbeTest/T/SelfHostWaveA3IoTest.lean)) builds `3/3`
  standalone IO ELF64 binaries (`lrat_check_lean`, `aiger_cec_lean`, `sh3_stress_lean`) on the
  `123`-fn pure-C0 dynamic-heap `rtC0IoMod` + POSIX shim with bit-exact CLI parity across `15`
  invocations vs. `leanc -O3` and `0` leaks.

![Verified Kissat Dual-Architecture Survival Curves — Full Archive (N = 76,239)](img/kissat_dual_arch_survival.svg)

Difficulty-bucketed tables, corpus/era breakdowns, and `.text` SHA-256 digests for the `76,239`-CNF
sweep — alongside the earlier `05e693bb3` Suite A (`N = 1,120`) `obj-certified` report
([docs/reports/devrez6_dual_arch.md](docs/reports/devrez6_dual_arch.md)), `64×64` multipliers, CEC
scaling, and Yosys/ABC fuzzing — are in [docs/details_and_claims.md](docs/details_and_claims.md) and
[docs/benchmark_provenance.md](docs/benchmark_provenance.md). *Note on benchmark currency and
caveats:* `C4` and `C0-direct` use a bounded `512 MiB` workspace (`147`/`141` `UNKNOWN` exits on
Zen 5 and `47`/`52` on Neoverse-V2 on very large CNFs where `C1` allocates dynamically); the
`43629c2d1` `C4` binaries were emitted directly through `AsmV2` (`0` relocations) without
re-stamping the `fid_{x64,arm64}_emit_eq` certificates (last refreshed at `05e693bb3`), and later
commits before `HEAD` added further Kissat `InlPolicy` and AArch64 codegen improvements, and the
full-archive `Pack64VM` bytecode sweep above was measured on Zen 5 only.

---

## Quick Verification & Build Commands

Lean builds can be memory-heavy; use [scripts/build_bounded.sh](scripts/build_bounded.sh) to run
`lake build --wfail` inside a memory-capped cgroup.

```bash
# 1. Fast (<1 s) README links, manifest, headlines, sync, and Claims/ hygiene check (no Lean build)
python3 -B scripts/check_readme_claims.py --root . --fast --verify-headlines --check-sync

# 2. Repository preflight (whitespace, 17-rule ISA/module/tier import firewall, hub sync, native TCB guards)
bash scripts/preflight.sh

# 3. Try a small standalone example
(cd examples/wordloop && lake build)
(cd examples/collatz_onefile && lake build && lake lean CollatzOneFile.lean)

# 4. Build all self-contained Claims/ audit hubs (each checks axioms inline via #guard_msgs)
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- \
  LeanQbeClaimsCore LeanQbeClaimsX64 LeanQbeClaimsArm64
```

At `HEAD` (synced to `226a01137`), the codebase tracks `7,276` Lean modules under `LeanQbe/` across `11` hubs
(`scripts/sync_hubs.py --strict --check`, including `163` direct modules in `FastInterp.Hub`, `402`
direct in `LeanLCNF.Hub`, and `1,900` direct in `Examples.Hub`; the
`17` `LeanQbe/T/Rv32/` modules build separately as `LeanQbeRv32`), `157` headline manifests (`6,584`
audited theorems: `147` root `≤ std3` manifests totaling `6,475` — including `327` in `bao1x.txt`
across `Quartz/Bao1x/{Arch,Verify,Netlist}` + `SiliconDatasheetTheorems` + `EndToEnd` + `SeqBridge`, `24` in
`riscv.txt`, `28` in `ir_next.txt`, `64` in `lcnf.txt`, `38` in `cec_netlist_native.txt`, `95` in `sundance_lib.txt`,
`27` in `checkcore_ext.txt`, `22` in `sundance_bytesem.txt`, `26` in `sundance_w1_extra.txt` — and
`10` `tier1/*.txt` manifests totaling `109` audited theorems, including `28` across
`tier1/{bao1x,bao1x_oracle_x64}.txt`), `21` claim-manifest groups (`178`
claims in [docs/claims.d/](docs/claims.d/)), and `17` import-firewall rule groups (`0/17` leaks,
including `[A7]` `RB64` isolation and `[J1]` two-tier JIT/VM non-circularity separating Tier-0
`LeanQbe/` — with zero transitional Tier-0 exclusions — from `LeanQbeAttest` and
[tier1/](tier1/lakefile.toml)) enforced by `scripts/preflight.sh`. All
<!-- count:claims_modules -->79<!-- /count --> self-contained audit modules under `LeanQbe/Claims/`
(`≤ 400` lines each, restating their trusted definitions and checking axioms inline via
`#guard_msgs in #print axioms`) are indexed in [docs/claims.d/](docs/claims.d/). Nine recent
`.olean`-diet and build-speedup merges (`9563fa758..226a01137`) cut public `.olean` bloat across
`FastInterp` fused kernels (`49.10 → 6.20 MB`, `-87.4%`) and slot/rel lemmas (`32.43 → 1.33 MiB`,
`-95.9%`), `OptFlat`/`CondThread`/`LegalWp`/`LegalCheck{2,3b}` (`55.86 → 1.15 MB` combined,
`1.5×–5.3×` faster cold elab), `LowerSound2{b..e}` (`10.07 → 0.25 MB`, `-97.5%`),
`Arm64.{Regs,IselLemmas3{a,}}` (`7.96 → 0.27 MB`, `2.45×` faster), `Hare/Wf` + `MiniRust/Examples`
(`-67.8%` total, `3.0×` faster), and `Cpc/Opcodes` + `ArrSetAuto` meta-split (`-99.84%` facade). See
[docs/details_and_claims.md](docs/details_and_claims.md) for the complete module map, native JIT
showcases (`scripts/native_ci.sh`), CLI compiler flags, and full `audit_axioms` command.

---

## What Is Verified vs. What Is Not

**Trusted Computing Base (assumed, not proved):**
- **CPU semantics:** `Kraken.X64`, `Kraken.AArch64`, and `Kraken.RISCV` are hand-written Lean models
  (differentially tested via [test/kraken_isa/run.sh](test/kraken_isa/run.sh) on the upstream
  `krakenrunner_x64` / `krakenrunner_aarch64` runners and via [Kraken/RISCV/Test](Kraken/RISCV/Test/README.md)
  against QEMU, not formally proved against the Intel, Arm, or RISC-V manuals). `Kraken/AArch64`
  tracks upstream `AeneasVerif/kraken` `d80f8a9a0` (`KRAKEN-SYNC-4`) up to a `5`-line delta,
  `Kraken/X64` keeps a small local delta (`11` files, `+134/−42`, including the `KU-04` AT&T `*`
  indirect `call`/`jmp` syntax), effects are unified in `Kraken.Effects` + `LeanQbe.T.Native.EffectsSem`,
  and `scripts/check_claims_parity.py` enforces X64/Arm64 `Claims/*/Machine.lean` parity with `0`
  allowlist entries. (Notably, RISC-V Milestone 4 [Bao1xEndToEnd.lean](LeanQbe/T/Examples/Quartz/Bao1x/Verify/EndToEnd/Bao1xEndToEnd.lean)
  eliminates `Kraken.RISCV` and the RV32 compiler completely from its `9` exported hardware/silicon
  theorem statements, enforced at compile time by `TCB_FIREWALL_OK`.) Kraken-level ABI predicates assume 64-bit zero-extension of narrow integer arguments
  and omit CPU flags and reserved registers such as `DF`, `MXCSR`, `x18`, and `d8–d15` (which are
  checked statically when producing machine-byte images).
- **Frontends, parsers & OS:** Input parsers (`parseDimacs`, AIGER/RMAP decoders, bitvector wire
  decoders), the C0-to-IR elaborator (C0 has no independent C99 semantics), out-of-kernel Lean
  `LCNF` extraction, C `lcnf_rt_init`, the host linker, OS loader, virtual memory, and flat 64-bit
  memory model are trusted.
- **Lean & execution runtime:** Lean 4's kernel is trusted. Running `runExec` in native mode
  (`.nativeOnly`) trusts `LeanQbeNative`, Kraken, and the host CPU (`_native_obs`). Running
  `.interpOnly` trusts only the Lean compiler and runtime to evaluate `interpFlatCallBA` faithfully
  (`_interp_obs`, same compiler-trust class as `native_decide`, with zero C loader or CPU-ISA
  assumptions — arbitrary `.interp` hooks are permanently sealed out of `LeanQbeAttest`). Pure kernel
  mode (`.kernelOnly`) adds zero extra axioms.

**Scope Limits & Explicit Non-Claims:**
- **Assembly directives vs. raw machine bytes:** Most large certificates (Kissat, bitblaster,
  hybrid CEC, Vibesat, `LCNF` runtime) currently stop at Kraken assembly directives rather than
  fetched machine bytes. Closed byte-fetching realizations currently cover Collatz, Binary LRAT,
  Curve25519 limbs, standalone ARiSCA, dual-arch `NativeSundanceCheck` (`145`-fn standalone
  Sundance checker), the native CEC demos, x86-64 `shippedAriscaWasmUnit`, x86-64 `Linarith`,
  `FiatCrypto` P-256, dual-arch `NativeMiniRust` (all `4` demo functions on x86-64 and AArch64) &
  `NativeMiniRustSpec` (`mr_spec_gcd` and verbatim Charon `aeneas_gcd` on x86-64 and AArch64;
  `MiniRustSpec` currently proves compiler soundness for pure local-scalar functions
  `PureLocalScalarFn` directly against unmodified AeneasBelt `MiniRust.Machine.step` / `SafeStepsIO`
  with `ConcurrentMemory (BasicMem X86_64)`), and x86-64 `NativeHmacHkdf` (SHA-256/HMAC/HKDF), `NativeShardCover`,
  `NativeMulCut` (`40`-fn unit exporting `mul_cut_check` and `mul_cut_link_check`), `NativeElabAig`
  (`ELAG` lowering + `EMAP` miter linkage), `NativeVerilogSpan` (`VSP1` raw-Verilog
  span/hierarchy/clock checking), and `NativeWordAig` (`36`-fn unified x86-64 image exporting
  `check_word_aig` and `check_mod_word_miter` with `0` scratch bytes across all `20` `WordOp`s plus
  modular calls). Closed-module (`lm.relocs = []`) `.text` ELF
  lowering is proved in `AsmV2` (`obj_sound*`), while relocatable objects (`relocs ≠ []`), ELF64
  container serialization (`Asm/Elf64.lean`), C CLI drivers, and linking remain outside those
  proofs.
- **Soundness only:** No solver completeness, termination-with-answer, or performance guarantees are
  proved. Returning "unknown" is always allowed by the specification.
- **Guest-parametric certificates & `.wasm` binary provenance:** `Bitblast + ARiSCA`, `Vibesat`,
  and the generic Wasm host wrappers remain parametric over a validated Wasm guest certificate at
  the assembly level (and all Assembly host-guest certs require `wm.auxBytes = 0`). For the
  canonical `225,273`-byte `.wasm` binary (`guestWmWasmBytes`),
  [GuestWmWasm](LeanQbe/T/Examples/Arisca/Build/GuestWmWasm.lean) and
  [AriscaWasmShipped](LeanQbe/T/Examples/Native/AriscaWasmShipped.lean) kernel-prove (`≤ std3`) both
  core (`decodeWasmBytes`) and normalizing (`decodeNormalizeWasm coreNormCfg`) decoding to the
  `310`-fn `guestWm`, closing `425`-fn `shippedAriscaWasmUnit` at the QBE-IR/`.interp` level.
  Compiling C++20 sources into that `.wasm` via `build_wasm.py` remains outside Lean's kernel, and
  Assembly `Claims/*/AriscaWasm` / `CecHybridGuest` certs state soundness from `guestWm` rather than
  chaining the `guestWmWasmBytes` theorem in `Claims/`.
- **Experimental tactics:**
  - *`bv_decide_qbe` / `arisca_wasm_decide`:* Under default `import BvDecideQbe`, plain `bv_decide_qbe`
    ([BvDecideQbePlugin.lean](bv_decide_qbe/BvDecideQbePlugin.lean)) solves through the sole
    `AsmV2` Kissat shared object (`libkissat_qbe.so`) via `FFI` and mints a per-goal
    `_leanqbe.bv_solve.ax` axiom outside the compiled certificates' kernel cone, while
    `bv_decide_qbe (arisca := true)` has no FFI path and fails closed unless
    `BvDecideQbe.AriscaRunExec` is imported (the legacy `WasmAriscaPilotTactic` is retired to a
    doc-only stub with `0` axioms). Importing
    [BvDecideQbe.AriscaRunExec](bv_decide_qbe/BvDecideQbe/AriscaRunExec.lean) routes
    `arisca_wasm_decide` and `bv_decide_qbe (arisca := true)` through `runExec` over `425`-fn
    `shippedAriscaWasmUnit`: default `.auto` on x86-64 runs the closed `byteSem`
    `@[native_realization]` `shippedAriscaRealX64` natively (`≤ std3` + `_native_obs`, zero
    `AriscaFFI`/hook TCB) and falls back to pure verified `interpFlatCallBA` on hosts without a
    `@[native_realization]`, `.interpOnly` runs pure verified `interpFlatCallBA` (`_interp_obs`),
    and `.kernelOnly` certifies miters `≤ 256` AIG gates via `Cec.verifyBvpFraig` (`≤ std3`, `0`
    extra axioms).
  - *`by sundance` reflection tactic:* Hosted in `tier1/SundanceTactic/`
    ([Tactic.lean](tier1/SundanceTactic/Tactic.lean),
    [Checker.lean](tier1/SundanceTactic/Checker.lean),
    [Solve.lean](tier1/SundanceTactic/Solve.lean)), the tactic reifies goals in a `Prop` + `Int`
    linear arithmetic (`LIA`) + uninterpreted-functions (`UF`) fragment, calls the untrusted
    Sundance solver (via a persistent `sundance-solve --serve` worker or flat-IR interpreter
    fallback), checks the resulting proof via `LeanQbe.Attest.runExec` against the unified
    `401`-fn `CheckCoreExt` checker (`checkCoreExtSundanceProc`, using the pre-encoded interpreter
    realization `checkCoreExtInterpRealLit` or any imported `@[native_realization]`, selectable via
    `sundance.checker`), and closes the goal with `O(|p| log |p|)` prefix verification
    (`checkCoreExt_refute_prefix_sized` in
    [RefuteCheckCoreExt.lean](LeanQbe/T/Examples/Sundance/Tactic/RefuteCheckCoreExt.lean),
    alongside [Refute.lean](LeanQbe/T/Examples/Sundance/Tactic/Refute.lean) and
    [SundanceProcBridge.lean](LeanQbe/T/Examples/Cpc/CheckCore/Proofs/SundanceProcBridge.lean)).
    All core reflection and refutation theorems depend only on `≤ std3`; each tactic invocation
    adds exactly one `runExec` observation axiom (`_interp_obs_*` or `_native_obs_*`, never an
    unverified conclusion axiom). Known gaps: the Lean tactic reifier does not yet cover mixed
    `UF + LIA` theory combination (failing closed as `UNKNOWN`) or `Nat → Int` translation (SAT
    countermodels are only pretty-printed via `sundance.showModel`), and `CheckCoreExt` currently runs via the verified interpreter
    until dual-arch native realizations are built for it. Separately, the self-certifying Sundance
    solver (`Sundance/Src/`, including `CdclT`, `Cnf`, and `BvTheoryElim`) proves IR
    well-formedness (`Func.Wf`, `≤ std3`), while solver heuristics themselves are untrusted for
    soundness: every `UNSAT` verdict is gated fail-closed by the verified proof checker and strict
    original-vs-emitted `PROB.ASSERTS` parity (`drv_prob_matches_orig` / `prob_matches_orig`, zero
    solver `arena_add_assert` injection), and every
    `SAT` verdict by an independent model validator (including `"ABVM"` validation for
    `QF_ABV`/`QF_UFBV`/`QF_AUFBV`).
- **Side-channel \& full-protocol limits:** Constant-time is the IR's default observation model
  (`ObsSem.ctDefault`, including `ObsSem.onCallTable` / `LeakEvent.callTable` for indirect calls), but `PassLeakRefines` is proved only for `OptPublic` and pass combinators,
  not for the main optimization, legalization, and register-allocation passes, so the compiler as a
  whole is not proved to preserve constant time. ChaCha20 (1-block permutation) and Curve25519 limb
  primitives prove functional input/output correctness only — not constant-time execution or full
  X25519 key exchange. Separately, [FiatCrypto/P256/P256ADXSpec.lean](LeanQbe/T/Examples/FiatCrypto/P256/P256ADXSpec.lean)
  proves `Func.IsCT` (`ObsSem.ct` noninterference) and `fnIsDoitSafe` for NIST P-256 Montgomery
  `p256_mul`/`p256_sqr` (without full TLS/ECDH protocol proofs).
- **Platform support:** Native JIT execution supports Linux x86-64 and AArch64; other platforms or
  `W^X`-restricted hosts fall back to the verified interpreter or kernel reduction via `runExec`.
- **Metatheory-only / conditional modules & IR-level boundaries:** `Xed`
  ([T/Examples/Xed/Summary.lean](LeanQbe/T/Examples/Xed/Summary.lean)) is metatheory-only
  (conditional on unproved `XedDb.Wf`, with `47/76` nonterminals mapped to `.noop`), and `ExportCnf`
  ([T/Examples/Kissat/ExportCnfSummary.lean](LeanQbe/T/Examples/Kissat/ExportCnfSummary.lean)) is
  IR-conditional on `hLoaded : kissatSimplifyExportLoadedSpec` (which already embeds
  `cnfOut.Unsat → F0.Unsat`). While the standalone `145`-function Sundance checker has closed
  dual-arch `byteSem` realizations ([X64](LeanQbe/T/Amd64/Examples/NativeSundanceCheck.lean),
  [Arm64](LeanQbe/T/Arm64/Examples/NativeSundanceCheck.lean)), the unified `401`-function SMT
  proof checker (`CheckCoreExt`) is currently verified at the QBE-IR and `@[interp_realization]`
  level without closed Kraken assembly certificates yet. Compiled `Pack64VM` runs rely on `4`
  `@[extern c inline]` little-endian `ByteArray` polyfills
  ([ByteArrayLE.lean](LeanQbe/T/FastInterp/ByteArrayLE.lean), `26` C lines) and an optional
  out-of-kernel computed-goto C rewrite ([opt_pack64_c.py](scripts/opt_pack64_c.py)) for runtime
  speed (kernel proofs see pure-Lean byte loops). In `Quartz/Bao1x`, whole-chip `11,548`-FF
  netlist-to-`Rv32Trace` refinement, closed-loop `18`-SRAM bisimulation
  ([Baochip1xChipRams18.lean](LeanQbe/T/Examples/Quartz/Bao1x/Verify/Invariants/Baochip1xChipRams18.lean)),
  and the master correctness contract
  ([Baochip1xCorrectnessSpec.lean](LeanQbe/T/Examples/Quartz/Bao1x/Verify/Baochip1xCorrectnessSpec.lean))
  and silicon-level datasheet corollaries
  ([SiliconDatasheetTheorems.lean](LeanQbe/T/Examples/Quartz/Bao1x/Verify/SiliconDatasheetTheorems.lean))
  are explicitly parameterized over single-step combinational equivalence (`SiliconStepEquiv`
  guarded by `SiliconFunctionalPins` and `2,319`-bit `projSiliconOut`, discharged without unproved
  lowering hypotheses via Tier-0 [SiliconMiterBridge.lean](LeanQbe/T/Examples/Cec/Netlist/SiliconMiterBridge.lean)
  from verified native checker postconditions), behavioral models for the `18` cut SRAM macros
  ([SramModel.lean](LeanQbe/T/Examples/Quartz/Bao1x/Verify/SramModel.lean)), the standard-cell and
  word-certificate audit modules split across Tier-0 `Bao1x/Netlist/` (`13` pure `≤ std3` modules
  including [CellLibAudit.lean](LeanQbe/T/Examples/Quartz/Bao1x/Netlist/CellLibAudit.lean) and
  `62`-module [QuartzWordCerts.lean](LeanQbe/T/Examples/Quartz/Bao1x/Netlist/QuartzWordCerts.lean))
  and Tier-1 `tier1/Bao1xNetlist/` (`10` modules where the `238`-LOC top-level specification
  [WholeAttest.lean](tier1/Bao1xNetlist/WholeAttest.lean) is pure `≤ std3`, while live native-JIT
  runs in [WrapperAudit.lean](tier1/Bao1xNetlist/WrapperAudit.lean),
  [Layer4Bridge.lean](tier1/Bao1xNetlist/Layer4Bridge.lean),
  [Sha256Attest.lean](tier1/Bao1xNetlist/Sha256Attest.lean), `Layer4ComposeTest`, `SyntheticCec`,
  and opt-in `LiveWholeChip` add narrow `_native_obs` axioms), and `4` documented silicon caveats
  ([AuditCaveats.lean](LeanQbe/T/Examples/Quartz/Bao1x/Verify/AuditCaveats.lean)).

---

## Work in Progress

- **Machine-byte realizations & assembly certificates:** Promoting the `Cec`/`CecFrontDoor` and
  `shippedAriscaWasmUnit` (`shippedAriscaRealX64`) machine-byte realizations into
  `Claims/{X64,Arm64}/ByteSem.lean`, realizing `KissatFidelity` and AArch64
  `shippedAriscaWasmUnit` down to fetched bytes (`@[native_realization]`), and lowering
  `CheckCoreExt` to closed dual-architecture assembly certificates.
- **Certificate refresh:** Refreshing `fid_{x64,arm64}_emit_eq` / `obj_sound` certificates to cover
  post-`05e693bb3` Kissat and compiler improvements.
- **Indirect calls, `SIMD1` \& RISC-V follow-ups:** Both x86-64 (`IC-4b`) and AArch64 (`IC-4c`)
  `callTable` trampoline tables, `*Tables` linkers/certs (`IC-4a`), and RISC-V Milestone 4
  (`Bao1xEndToEnd`) are landed; `RB64` `callTable` support, `FastInterp` support for `SIMD1` ops,
  and wiring `LeanQbeRv32` (M2) theorems into `scripts/check.sh`'s headline audit remain open.
- **Tactics without per-goal conclusion axioms & `by sundance` extensions:** Wiring
  `BvDecideQbe.AriscaRunExec` into default `import BvDecideQbe`, routing Kissat `bv_decide_qbe`
  through `runExec`, adding dual-arch native realizations for unified `401`-fn `CheckCoreExt` so
  `by sundance` can execute it natively, and extending the tactic reifier with mixed `UF + LIA`
  theory combination and `Nat → Int` translation (open solver/checker gaps tracked in
  [docs/sundance_deviation_ledger.md](docs/sundance_deviation_ledger.md)).
- **Determinism & `LCNF` / Self-Hosting coverage:** All `418/418` live Kissat functions are already proved
  address-independent deterministic ([Core/Determinism](LeanQbe/Claims/Core/Determinism.lean),
  noncomputable existential `F`, requiring `64`-byte `workPtr` alignment and `2^40` headroom in
  `DetBuffersOk`); instantiating `hGuestReloc` for `Vibesat`'s `11`-fn Wasm guest, proving full
  `ModuleOk` functional correctness for the `123`-fn dynamic-heap `rtC0IoMod` and higher-order
  closure / IO lowering (beyond `SH-1` `Lower1Fast` equivalence and `SH-3` `Fn.Wf`/acyclic checks),
  and Phase 3 follow-ups remain in progress.

---

## Further Documentation

- [docs/details_and_claims.md](docs/details_and_claims.md) — detailed architecture notes, full
  certificate table, exact stack bounds, all `LeanQbe/Claims/` entrypoints, full reproduction
  commands, and benchmark tables.
- [docs/benchmark_provenance.md](docs/benchmark_provenance.md) — commit pins, methodology, and raw
  benchmark telemetry.
- [docs/claims.d/](docs/claims.d/) & [docs/claims_meta.json](docs/claims_meta.json) —
  machine-checked manifest of all formal claims.
- [docs/kissat_deviation_ledger.md](docs/kissat_deviation_ledger.md) — inline-annotated ledger of
  intentional deviations from upstream Kissat 4.0.4 (local bugfixes, formal memory-safety guards,
  non-behavioral prefetch hints) and replicated upstream quirks.
- [docs/sundance_deviation_ledger.md](docs/sundance_deviation_ledger.md) — ledger of open Sundance
  solver/checker gaps, intentional fail-closed soundness and workspace boundaries, and benchmark
  ground-truth / curation rules.
- [docs/framecalc_guide.md](docs/framecalc_guide.md) &
  [docs/c0_spec_porting_guide.md](docs/c0_spec_porting_guide.md) — writing and verifying C0
  programs with `FrameCalc`.
- [docs/reports/README.md](docs/reports/README.md) — historical design notes and performance
  reports.
- [README.md](README.md) — upstream Kraken assembly-verification framework README.
