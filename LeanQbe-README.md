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
| **IR Semantics: Defined Operations, CT-by-Default, `callTable`, `SIMD1`, `.rodata`, `stackalloc` \& Hybrid Inlining (`exp/ir-next` 100% Landed)** | **100% of `exp/ir-next` is landed and retired** (Wave 1 `IR-UB`/`CT`, Wave 2 `IC-1..IC-4c`/`CO-1..3`/`LP-4`, and Phase 3 `SIMD1`, `RO-1..3`, `SA-1..3`, `SH-1`/`3`/`4`, & `INL-2`). The IR gives `27` formerly-undefined structural operations defined results and makes out-of-range `fptoui`/`fptosi` *unspecified* rather than undefined (`IR-UB`, `a1fa995f7`). Constant time is the default observation model (`CT-by-default`, `f238e1b04`): `ObsSem.ctDefault` ([CT/Semantics](LeanQbe/T/CT/Semantics.lean)) records memory addresses, branch outcomes, balanced call/return frames (`ObsSem.onRet`), table name and index on indirect calls (`ObsSem.onCallTable` in [WPGen.lean](LeanQbe/T/WPGen.lean) + `LeakEvent.callTable` in [CT/Profile.lean](LeanQbe/T/CT/Profile.lean) / [SemExt/CT.lean](LeanQbe/T/SemExt/CT.lean), closing duplicate-target secret-index leakage in `a83f495c7`), and explicit releases through `OpCode.declassify` ([Ops.lean](LeanQbe/T/Ops.lean)); [SmoothCT](LeanQbe/T/CT/SmoothCT.lean), [Refines](LeanQbe/T/CT/Refines.lean), [PublicFlow](LeanQbe/T/CT/PublicFlow.lean), and [OptPublic](LeanQbe/T/CT/OptPublic.lean) prove noninterference (`Func.smoothCT_noninterference`, `CT.secret_cannot_leak`) and leak refinement (`PassLeakRefines.{refl,renorm,comp,ofRel}`, `Func.optPublic_passLeakRefines`). Indirect calls use bounded function tables (`CallTable`, `Expr.callTable`, `TFlat.callTable` in [IL.lean](LeanQbe/T/IL.lean) / [Flat.lean](LeanQbe/T/Flat.lean); `Target.TablesOk`) with `fold` devirtualization, `callTable`-aware Theorem B determinism (`Module.relocCheck_sound`), target-generic `*Tables` drivers/linkers/certs (`IC-4a`, `a83f495c7`), **dual-architecture** `.text` trampoline tables (x86-64 8-byte `IC-4b` in [Amd64 CodeImageBridge](LeanQbe/T/Amd64/AsmV2/CodeImageBridge.lean); AArch64 4-byte `IC-4c`, `4dc9b7750`, in [Arm64 CodeImageBridge](LeanQbe/T/Arm64/AsmV2/CodeImageBridge.lean)), `Pack64VM` opcode `131`, and C/C++/QBE emission ([PrintC](LeanQbe/T/PrintC.lean), [PrintCpp](LeanQbe/T/PrintCpp.lean), [PrintQbe](LeanQbe/T/PrintQbe.lean)). **Phase 3 `SIMD1`** (`0b73b6ba8`) adds `7` total packed-vector `OpCode`s (`pcmpMask`, `vmovemask`, `splat`, `insertLane`, `extractLane`, `perm128`, `permd` in [Ops.lean](LeanQbe/T/Ops.lean), DOIT/DIT zero-leakage), `v256 → 2× v128` `Legal` splitting (`Legal.legal_v256_to_v128_spec` in [LegalMemLemmas.lean](LeanQbe/T/LegalMemLemmas.lean)), and `v128`/`v256` `Spill`/`Rega` with conditional `vzeroupper` (`Rega.lowerFn_vzeroupper_spec` in [RegaLemmas4.lean](LeanQbe/T/RegaLemmas4.lean)). **`.rodata` (`RO-1..3`, `5baedd6bb`, `1729ca707`, `42e883686`)** adds first-class PIC read-only data (`Expr.roAddr`, `TFlat.roAddr`, `Module.rodata` in [Module.lean](LeanQbe/T/Module.lean), [Rodata.lean](LeanQbe/T/Rodata.lean), SLRO `wpRo` / `Func.wpRo_roFrame` / `wpRo_store_rodata_false` / `ModuleOkRo` in [WP.lean](LeanQbe/T/WP.lean) / [RodataLemmas.lean](LeanQbe/T/RodataLemmas.lean), `FlatInterp` SLRO `interpFlatRo_sound`, `PrintC` `static const`), dual-arch PIC codegen (x86-64 `leaq sym(%rip)`, AArch64 `ADRP + ADD :lo12:`), NX `RoCodeImage` `byteSemRo` ([RoSpec.lean](LeanQbe/T/Native/RoSpec.lean), [Amd64 ByteSemRo](LeanQbe/T/Amd64/Native/ByteSemRo.lean), [Arm64 ByteSemRo](LeanQbe/T/Arm64/Native/ByteSemRo.lean): `stepBRo_nx_fault`, `spec_byteSemRo_of_fnSpecRo`) and ELF64 `.rodata` emission, plus C0 `static const` tables and LeanLCNF `Lower1` persistent `m_rc = 0` `PROT_READ`-safe `.rodata` lowering (`RO-3`). **Stackalloc (`SA-1..3`, `4486886b4`, `f8b14fdd7`, `9cc1c2e37`)** adds lexically scoped `Expr.stackalloc` & `TFlat.stackalloc` (Decision D5, `StackAllocOk`, isolated `D = [done]`, `FlatInterp` `interpModuleStack_sound`, dual-arch `x64SpOff`/`armSpOff` slab allocation), C0/C++0 `.memOnly` local struct/array/RAII lowering + `≤ std3` [Frontend/C0/CompileSound.lean](LeanQbe/T/Frontend/C0/CompileSound.lean) (`SA-2`), and `Pack64VM` `stackAddr` secondary opcode `132` + `CallBank.sp` ([RB64/CoreIsa.lean](LeanQbe/T/FastInterp/RB64/CoreIsa.lean) / [CallBank.lean](LeanQbe/T/FastInterp/CallBank.lean), `SA-3`). **Hybrid Inlining (`INL-2`, `c2a2d7d0d`)** adds per-call-site `InlineHint` + callee `FnInlineAttr` 3-level precedence (`InlineHint > FnInlineAttr > InlineTargetProfile` in [IL.lean](LeanQbe/T/IL.lean) / [InlineSitePlan.lean](LeanQbe/T/InlineSitePlan.lean) / [InlineSitePlanLemmas.lean](LeanQbe/T/InlineSitePlanLemmas.lean): `Module.optInlineSiteFor_ok`, `compile_sound_inlineSitePlan`, `≤ std3`). | `≤ std3` headlines in `scripts/headlines.d/{ir_next,amd64}.txt` plus dual-arch tests [CtOmnisemanticsTest](LeanQbeTest/T/CtOmnisemanticsTest.lean), [CtOptPublicTest](LeanQbeTest/T/CtOptPublicTest.lean), [CallTableOptTest](LeanQbeTest/T/CallTableOptTest.lean), [CallTableRegaTest](LeanQbeTest/T/CallTableRegaTest.lean), [CallTableLinkTest](LeanQbeTest/T/CallTableLinkTest.lean), [CallTableX64Test](LeanQbeTest/T/CallTableX64Test.lean), [CallTableArm64Test](LeanQbeTest/T/CallTableArm64Test.lean), [CallTableFastInterpPrintCTest](LeanQbeTest/T/CallTableFastInterpPrintCTest.lean), [Simd1VectorIrTest](LeanQbeTest/T/Simd1VectorIrTest.lean), [Simd1VectorIrArm64Test](LeanQbeTest/T/Simd1VectorIrArm64Test.lean), [RodataCoreRo1Test](LeanQbeTest/T/RodataCoreRo1Test.lean), [RodataDualArchRo2Test](LeanQbeTest/T/RodataDualArchRo2Test.lean), [RodataC0LcnfRo3Test](LeanQbeTest/T/RodataC0LcnfRo3Test.lean), [StackAllocContTest](LeanQbeTest/T/StackAllocContTest.lean), [StackallocC0Sa2Test](LeanQbeTest/T/StackallocC0Sa2Test.lean), [RB64CoreTest](LeanQbeTest/T/FastInterp/RB64CoreTest.lean), and [Inl2CallSiteHintTest](LeanQbeTest/T/Inl2CallSiteHintTest.lean); x64/Arm64 `PassLeakRefines` covers `OptPublic` and pass combinators (not yet `fold`/`gvn`/`legal`/`rega`, whereas RV32IM proves full CT preservation in `CT-3A`), and `RB64` `compileModule` rejects `stackalloc`/`roAddr`/`SIMD1` ops (while `RB64`/`Pack64VM` natively execute `callTable` op `131` & `stackAddr` op `132`) |
| **[C0 & MiniRust Frontends, Separation-Logic Automation](LeanQbe/T/Frontend/C0/README.md)** | Most large verified programs are written in **Extended C0** ([C0.lean](LeanQbe/T/Frontend/C0.lean)) (plus a small **C++0** subset under `Frontend/C0/Cpp/`), a small C-like subset with structs and bitfields verified via the `FrameCalc` separation-logic tactic suite ([guide](docs/framecalc_guide.md)). C0 supports bounded indirect calls through `call_table`, mutually recursive declarations via `c0_decl! (cyclic := true)` (`CO-1`, `LExpr.wp_callTable`, [C0CallTableTest](LeanQbeTest/T/C0CallTableTest.lean)), arbitrary-length `static const` byte/word/bool `.rodata` tables via `(rodata := true)` (`RO-3`, `42e883686`, [RodataC0LcnfRo3Test](LeanQbeTest/T/RodataC0LcnfRo3Test.lean)), and `.memOnly` local structs/fixed-size arrays lowered onto `Expr.stackalloc` with `≤ std3` soundness in [Frontend/C0/CompileSound.lean](LeanQbe/T/Frontend/C0/CompileSound.lean) (`SA-2`, `f8b14fdd7`, [StackallocC0Sa2Test](LeanQbeTest/T/StackallocC0Sa2Test.lean)); C++0 adds virtual dispatch (`virtual`, `override`, `final`, `= 0`, virtual destructors, `cpp0::is_a`, `cpp0::dyn_cast`; `Cpp/Obj/{Hierarchy,VTable,ObjLower}`) with slot-indexed `vthunkName` and fail-closed `topoSortFnDefs`, lowers function pointers and lambdas to `call_table` (`CO-2` + `CPP-LAM-1`, [CppVirtualBoringTest](LeanQbeTest/T/CppVirtualBoringTest.lean)), lowers `.memOnly` RAII ctors/dtors/copy/move/polymorphic stack objects and 1D RAII arrays onto `Expr.stackalloc` (`SA-2`), and verifies a 4-subsystem polymorphic dispatch demo down to closed dual-arch x86-64 and AArch64 `byteSem` (`CO-3`, `9afb0766e`: shared [BoringSslDispatchDemoCommon](LeanQbeTest/T/BoringSslDispatchDemoCommon.lean) factored across [BoringSslDispatchDemoTest](LeanQbeTest/T/BoringSslDispatchDemoTest.lean), [BoringSslDispatchDemoX64Test](LeanQbeTest/T/BoringSslDispatchDemoX64Test.lean), [BoringSslDispatchDemoArm64Test](LeanQbeTest/T/BoringSslDispatchDemoArm64Test.lean), `-4,055` net LOC in `21751a3b8`). Separately, **MiniRust** (`8` modules under `LeanQbe/T/Frontend/MiniRust/`, [CompileSound](LeanQbe/T/Frontend/MiniRust/CompileSound.lean)) proves demonic refinement (`compileFunc_sound`, `compileProgram_sound`) for a Rust MIR subset with stack-allocated `&mut` borrowing, enums (`SetDiscriminant`/`Downcast`/`switchInt`), and bounds-checked indexing, realized to closed host-free x86-64 and AArch64 machine bytes across all `4` demo functions ([X64 NativeMiniRust](LeanQbe/T/Amd64/Examples/NativeMiniRust.lean), [Arm64 NativeMiniRust](LeanQbe/T/Arm64/Examples/NativeMiniRust.lean)). Alongside it, **`MiniRustSpec`** (`44` modules, `30,284` LOC under [LeanQbe/T/Frontend/MiniRustSpec/](LeanQbe/T/Frontend/MiniRustSpec/README.md), completed across Waves 1–5 with `CompileSound.olean` `823 → 10 KB` and `Examples.olean` `-94.3%`, including `22` verbatim AeneasBelt `Specr` + `MiniRust` TCB modules in [Upstream/All](LeanQbe/T/Frontend/MiniRustSpec/Upstream/All.lean), shared [PhoasKit](LeanQbe/T/Frontend/PhoasKit.lean), QBE-free/`WPLemmas`-free [StepKit](LeanQbe/T/Frontend/MiniRustSpec/StepKit.lean) / [ScalarLangKit](LeanQbe/T/Frontend/MiniRustSpec/ScalarLangKit.lean) / [RegSem](LeanQbe/T/Frontend/MiniRustSpec/RegSem.lean), [BasicMemBridge](LeanQbe/T/Frontend/MiniRustSpec/BasicMemBridge.lean), [AeneasProgramBridge](LeanQbe/T/Frontend/MiniRustSpec/AeneasProgramBridge.lean), [CompileSoundThm](LeanQbe/T/Frontend/MiniRustSpec/CompileSoundThm.lean), [Examples](LeanQbe/T/Frontend/MiniRustSpec/Examples.lean)) embeds unmodified AeneasBelt `MiniRust.Machine.step` / `MiniRust.Machine.new` (`ConcurrentMemory` + `BasicMem X86_64`), proves exact bidirectional operational equivalence (`aeneasCallWp_iff_regFuncWp`) and whole-program `Specr.SafeStepsIO` / `Machine.SafeProgram` compiler soundness (`compileFunc_sound_aeneas`, `compileFunc_sound_safeStepsIO_u64_bin`, currently for `PureLocalScalarFn`), and realizes both `mrSpecGcdFn` and the verbatim 7-local Charon `aeneasGcdFn` symmetrically to closed host-free x86-64 and AArch64 machine bytes (`{mrSpecGcd,aeneasGcd}_{x64,arm64}_spec`). | C0 takes its formal meaning from the elaborated SSA IR (no independent C99 semantics; `CompileSound.lean` proves `.memOnly` zero-init & `LFn → TFlatFn` soundness `≤ std3`); MiniRust & `MiniRustSpec` prove MIR-to-IR refinement (`≤ std3`, including `99` `≤ std3` headlines in `scripts/headlines.d/minirust.txt`) + symmetric dual-arch `byteSem` realizations ([X64 NativeMiniRustSpec](LeanQbe/T/Amd64/Examples/NativeMiniRustSpec.lean), [Arm64 NativeMiniRustSpec](LeanQbe/T/Arm64/Examples/NativeMiniRustSpec.lean)) |
| **[Verified SAT Solvers (`Kissat` & `Vibesat`)](LeanQbe/T/Examples/Kissat/README.md)** | A `418`-function C0 port of Kissat 4.0.4 (extended to `462` functions in `kissatCfgModule` with verified `--plain` `cfgIdPlain` 13-option `set_plain_options` preset) proved sound for both SAT and UNSAT results on parsed DIMACS CNF bytes without external proof logging, including verified algorithmic parity with upstream Kissat 4.0.4 across inprocessing, variable elimination, and embedded Kitten sub-solver routines, hot-loop watch prefetching and invariant hoisting, and a 3-tier regression suite (`22` fast lockstep sentinels); intentional deviations from upstream Kissat 4.0.4 — including local fixes to upstream bugs (such as the `kissat_classify` `bigbig` threshold fix from `0.99%` to `99.0%` binary clauses on `> 100k`-clause CNFs), formal memory-safety guards, and non-behavioral prefetch hints — and replicated upstream quirks are documented inline and tracked in the [Kissat deviation ledger](docs/kissat_deviation_ledger.md). Also includes *Vibesat* (`438` host functions) extending Kissat with verified GF(2) Gaussian-elimination checking and a verified pigeonhole/cardinality refuter. | Closed dual-arch assembly for Kissat default & `--plain` ([X64](LeanQbe/Claims/X64/KissatFidelity.lean), [Arm64](LeanQbe/Claims/Arm64/KissatFidelity.lean)); IR + guest-parametric assembly for Vibesat ([Core](LeanQbe/Claims/Core/VibesatGf2.lean), [X64](LeanQbe/Claims/X64/Vibesat.lean)) |
| **[Unified SMT Proof Checking (`CheckCoreExt`: `Cpc` & `Sundance`), Self-Certifying Solver & `by sundance` Tactic](LeanQbe/T/Examples/Sundance/README.md)** | A `401`-function shared C0 SMT proof checker (`checkCoreExtMod`, length kernel-checked by `checkCoreExtMod_len`) unifying the CPC and Sundance pipelines (`210` zero-reproof linked sub-checker functions across `LratBytes`, congruence closure, linear Farkas / Bellman-Ford, bitvector polynomials, associative-commutative normalization, `Cutsat` LIA, and commutative-ring polynomials + `191` CheckCore-local validation, rule-dispatch (including `0x0081..0x0088`), and replay functions, packaged as `checkCoreExtSundanceProc` in [SundanceProcBridge](LeanQbe/T/Examples/Cpc/CheckCore/Proofs/SundanceProcBridge.lean)), with closed dual-arch `byteSem` realizations (`NativeCheckCoreExt`; legacy `Sundance/Check/` and `NativeSundanceCheck` are retired). The companion self-certifying Sundance solver ([Driver](LeanQbe/T/Examples/Sundance/Src/Driver.lean), [CdclT](LeanQbe/T/Examples/Sundance/Src/CdclT.lean), [ArrayTheory](LeanQbe/T/Examples/Sundance/Src/ArrayTheory.lean), [Cnf](LeanQbe/T/Examples/Sundance/Src/Cnf.lean), [BvTheoryElim](LeanQbe/T/Examples/Sundance/Src/BvTheoryElim.lean)) upgrades `CdclT` + `LRAT` with 2-watched-literals, VSIDS, restarts, and upward Array saturation; adds a `QF_BOOL` pure-clause Tseitin bypass and zero-copy DIMACS streaming; introduces `BvTheoryElim` (`bvTheoryElimFns_wf`, `≤ std3`) for fail-closed certified `QF_ABV` / `QF_UFBV` / `QF_AUFBV` reduction (`RulesArray` + `SUB_CC` + `SUB_ART` UNSAT proofs checked by the verified checker, plus independent `"ABVM"` SAT model validation); enforces a hard `PROB.ASSERTS` immutability gate (`8eb42fb15`: `drv_prob_matches_orig` in [Driver](LeanQbe/T/Examples/Sundance/Src/Driver.lean) and `prob_matches_orig` in [stage_sundance_static.py](scripts/perf/stage_sundance_static.py), zero solver `arena_add_assert` injection remaining outside `Arena`/`Parser`); adds lazy LRA model materialization, sparsest-column simplex pivots, and nearest-side-first B&B (`SUN-FID-1e-simplex`, `96dbfb5bd`: [LraSimplex](LeanQbe/T/Examples/Sundance/Src/LraSimplex.lean), [LiraBb](LeanQbe/T/Examples/Sundance/Src/LiraBb.lean)); upgrades the LIRA tableau & SAT engine with incremental two-pointer `lira_row_set_sorted`, hash-indexed `lira_intern_slack`, binary max-heap `ws_pick_decision`, and blocking-literal watch lists (`SUN-FID-1f`, `cc7a48183`: `+17` certified solves `212 → 229`, `sorted_list 2/8 → 8/8`, `1.84×` total / `1.79×` geomean, `6.28×` `RwMutex`, `4.07×` `vlsat3`); reconciles `SUN-FID-1c` (`07b3a9225`) with Audit R64 `PROB.ASSERTS` immutability (binary VSIDS max-heap, Luby restarts, verified `STEP_SUB_ART`/`STEP_SUB_CC`/`PUSH`/`POP` for Bool constants & binary `distinct`, fail-closed `UNKNOWN` on uncertifiable `≥ 3`-arg `distinct`/term-ITE/arity`> 2` congruence while preserving validated `UFMD` SAT models); and hardens `FarkasEmit` bounds (`99806918a`), `LiraTableau`/`LiraSmt2`/`LiraBb` OOM check/writeback & buffer cleanup (Audit R72/R73, `35fbdcb30`, `79364bd3b`), and `CdclTBase.cdclt_cpcp_encode_gate` `AR_INLINE2` arity sizing (`79364bd3b`). The driver checks certificates only with `CheckCoreExt`; a single-pass streaming CDCL + binary LRAT solver ([KissatLrat](LeanQbe/T/Examples/Sundance/Src/KissatLrat.lean), `SUN-PERF-3`) removes the double solve, `NopCombine` admits `UFDTLIA` (`SUN-FID-1a`), and the `LiraSmt2` certified emitter reaches `65/67` certified on its `SUN-FID-1d` cohort. Built on `CheckCoreExt`, the `tier1/`-hosted **`by sundance`** reflection tactic ([Tactic](tier1/SundanceTactic/Tactic.lean), [Checker](tier1/SundanceTactic/Checker.lean), [Solve](tier1/SundanceTactic/Solve.lean), [RefuteCheckCoreExt](LeanQbe/T/Examples/Sundance/Tactic/RefuteCheckCoreExt.lean)) lands 100% of PR 347 (`e1e017114`, `7eee74d58`, `d6cf14788`): it closes goals across `Prop` + `Int` (`LIA`) + `Nat → Int` preprocessing ([Preprocess](tier1/SundanceTactic/Preprocess.lean)) + `ite`/`dite`/`cond`/`bif`/`max`/`min` ([IteLemmas](tier1/SundanceTactic/IteLemmas.lean)) + algebraic datatypes (`SmtDatatype`/`deriving SmtDatatype`, [Datatypes](tier1/SundanceTactic/Datatypes.lean), [Derive](tier1/SundanceTactic/Derive.lean)) + `BitVec w` (`QF_BV`/`QF_UFBV`) + mixed `QF_UFLIA` (`Goal.lowerUflia`) + first-order quantifiers (`∀`/`∃`, [Quant](tier1/Test/SundanceTacticTest/Quant.lean)), calls a persistent `sundance-solve --serve` worker (or interpreter fallback with the LCNF hoist fix `@[noinline] solveInterpIO` in [Solve](tier1/SundanceTactic/Solve.lean)), checks the returned proof with unified `401`-fn `checkCoreExtSundanceProc` via `LeanQbe.Attest.runExec` (`checkCoreExtInterpRealLit` or dual-arch `55+59`-local-shard `NativeCheckCoreExt` realizations imported via [CheckCoreExtX64](tier1/Tier1/Host/CheckCoreExtX64.lean) / [CheckCoreExtArm64](tier1/Tier1/Host/CheckCoreExtArm64.lean), tested in [SundanceTacticNativeTest](tier1/Test/SundanceTacticNativeTest/Native.lean)), and closes the goal with `O(\|p\| log \|p\|)` prefix verification (`checkCoreExt_refute_prefix_sized`). Open solver/checker gaps and fail-closed boundaries are tracked in the [Sundance deviation ledger](docs/sundance_deviation_ledger.md). | Closed `≤ std3` QBE-IR `ModuleOk`, `Unsat` / `UnsatDt`, `SundanceProcBridge`, & tactic refutation bridges ([SubLink](LeanQbe/T/Examples/Cpc/CheckCore/Proofs/SubLink.lean), [Sub/AcCrpLia](LeanQbe/T/Examples/Cpc/CheckCore/Proofs/Sub/AcCrpLia.lean), [SubBridges](LeanQbe/T/Examples/Cpc/CheckCore/Proofs/SubBridges.lean), [SundanceProcBridge](LeanQbe/T/Examples/Cpc/CheckCore/Proofs/SundanceProcBridge.lean)), closed dual-arch `byteSem` realizations and concrete accepting/rejecting `Returns` witnesses for unified `401`-fn `CheckCoreExt` (`55 + 59` local cert shards under `LeanQbe/T/{Amd64,Arm64}/Examples/NativeCheckCoreExt/` wired into `Tier1.Host.CheckCoreExt{X64,Arm64}`), and `≤ std3` `Func.Wf` (`bvTheoryElimFns_wf`, `sundanceSolverMod_wf`) for the untrusted self-certifying solver; `by sundance` adds one `_interp_obs` or `_native_obs` axiom per invocation (SAT countermodels are printed via `sundance.showModel`, not reconstructed as proof objects) |
| **[Bitvector Bitblasting](bv_decide_qbe/README.md), [Proof (`LRAT`)](LeanQbe/T/Examples/LratBytes/README.md) & [Algebraic (`ARiSCA`)](LeanQbe/T/Examples/Arisca/README.md) Checkers** | A `64`-function C0 bitblaster linked with Kissat (`482` fns, closed) or with a sandboxed algebraic solver (`114` host fns, guest-parametric) proving unsatisfiability against Lean's standard bitvector semantics (`BVLogicalExpr.Unsat`); a full Binary LRAT unsatisfiability proof checker (RUP, RAT, and clause deletion); and the *ARiSCA* algebraic multiplier checker (pure-Lean verifier, standalone `45`-function C0 checker, and Wasm-sandboxed C++20 solver + C0 checker, with `52` `WasmGuestS00..S25` oracle modules consolidated onto shared `OracleDecoder` in `784cffa9b`, `-7,228` net LOC). | Closed assembly + machine-byte realizations for LRAT & standalone ARiSCA ([X64 LRAT](LeanQbe/Claims/X64/Lrat.lean), [X64 ARiSCA](LeanQbe/Claims/X64/Arisca.lean), [X64 ByteSem](LeanQbe/Claims/X64/ByteSem.lean), [X64 Bitblast](LeanQbe/Claims/X64/Bitblast.lean)) |
| **[Hardware Equivalence & Bounded Model Checking](LeanQbe/T/Examples/Cec/README.md)** | Combinational equivalence checking (`Cec`, `520` functions), AIGER 1.9 hardware circuit equivalence front doors (`CecFrontDoor` `540`/`541` fns, `CecFrontDoor19` `548` fns), hybrid SAT + algebraic equivalence checking (`CecHybrid`, `584` host + materialized `310`-fn Wasm guest), a hardware safety-witness checker (`AigerWitness`, `23` functions, HWMCC format), a `k`-step bounded model checker (`AigerBmc`, `544` functions), inductive-invariant / Wasm-SFI IC3/PDR checkers (`IndInv` `547` fns, `WasmPdr` `583` fns), generic gate-level netlist sequential-equivalence infrastructure (`Cec/Netlist/`: Alur–Henzinger reactive-round semantics, raw structural Verilog AST `<->` elaborated-netlist lowering soundness, an in-kernel `BijectiveRMap 11548` checker, `O(N)` `ByteArray` witness emitters in [NativeWitnessEmit](LeanQbe/T/Examples/Cec/Netlist/NativeWitnessEmit.lean), and the Bao1x-decoupled arch-free Tier-0 master silicon-miter bridge [SiliconMiterBridge](LeanQbe/T/Examples/Cec/Netlist/SiliconMiterBridge.lean) composing `AigToBvp1` and the five native checkers without an abstract `FrontEndLowering` parameter), and verified x86-64 `@[native_realization]` checkers & emitters for shard witness/coverage (`ShardCoverNative`, `5` fns), multi-cut AIG substitution & `MulStage1` linkage (`MulCutNative` v2, `40` fns: `aigCutSubstCheckProc` + `mulCutLinkCheckProc`, `miterEquiv_mul1Sub_of_mulCutLinkPosts`, `-45.4%` pub `.olean` in `ed13e9864`), `ElabNetlist → AigerSeq` lowering & `ELAG`-to-`CEC2` miter linkage (`ElabAigNative`, `17` fns), 4-pass `VSP1` contiguous byte-span partitioning and `ELAG` structural-consistency checking (`VerilogSpanNative`, `15` fns + `O(N)` [SiliconEmit](LeanQbe/T/Examples/Cec/VerilogSpanNative/SiliconEmit.lean); does not parse Verilog cell semantics, leaving the Lean netlist elaborator in the TCB; `-27.7%` pub `.olean` across `ElabAigNative`/`VerilogSpanNative` in `2674c151d`), and **`24`-fn** modular `ModWordPkg`-to-`CEC2` left-miter checking across all `20` `WordOp`s plus modular calls (`WordAigNative`: `wordAigAllUnit` exporting `check_mod_word_miter` only with `0` scratch bytes + strashed emitter [ModEmit](LeanQbe/T/Examples/Quartz/Backend/WordAigNative/ModEmit.lean), after `292ee50ab` pruned the unused flat-v1 `check_word_aig` checker for `-7,323` net LOC and `-38.59 MiB` `.private` and `b6be8e7ff` rewrote its 22-arm matchers). | Closed dual-arch assembly across the five core checkers ([Cec](LeanQbe/Claims/X64/Cec.lean), [CecFrontDoor19](LeanQbe/Claims/X64/CecFrontDoor19.lean), [CecHybridGuest](LeanQbe/Claims/X64/CecHybridGuest.lean), [AigerWitness](LeanQbe/Claims/X64/AigerWitness.lean), [AigerBmc](LeanQbe/Claims/X64/AigerBmc.lean)) + IR/FastInterp proofs for `IndInv`/`WasmPdr`, netlist bridges ([SeqBridge](LeanQbe/T/Examples/Cec/Netlist/SeqBridge.lean), [ReactiveSemantics](LeanQbe/T/Examples/Cec/Netlist/ReactiveSemantics.lean), [ReactiveElabSound](LeanQbe/T/Examples/Cec/Netlist/ReactiveElabSound.lean), [RMapBijectivity](LeanQbe/T/Examples/Cec/Netlist/RMapBijectivity.lean), [SiliconMiterBridge](LeanQbe/T/Examples/Cec/Netlist/SiliconMiterBridge.lean)), and x86-64 `byteSem` checkers (`49` `≤ std3` headlines in `scripts/headlines.d/cec_netlist_native.txt`: [NativeShardCover](LeanQbe/T/Amd64/Examples/NativeShardCover.lean), [NativeMulCut](LeanQbe/T/Amd64/Examples/NativeMulCut.lean), [NativeElabAig](LeanQbe/T/Amd64/Examples/NativeElabAig.lean), [NativeVerilogSpan](LeanQbe/T/Amd64/Examples/NativeVerilogSpan.lean), [WordAigNative](LeanQbe/T/Examples/Quartz/Backend/WordAigNative/Cert.lean), [ModSound](LeanQbe/T/Examples/Quartz/Backend/WordAigNative/ModSound.lean), [NativeWordAig](LeanQbe/T/Amd64/Examples/NativeWordAig.lean)) |
| **[Hardware RTL-to-ISA Verification (`Quartz` / `Bao1x` & `BIO`)](LeanQbe/T/Examples/Quartz/Bao1x/README.md)** | Embedded hardware-description framework (`Quartz`, including the **`24`-fn** modular x86-64 `WordAigNative` + [NativeWordAig](LeanQbe/T/Amd64/Examples/NativeWordAig.lean) image exporting `check_mod_word_miter` only with `0` scratch bytes across all `20` `WordOp`s and modular calls, proving `modWordPkg_eq_origProb_left_of_post` (`≤ std3`) in [ModSound](LeanQbe/T/Examples/Quartz/Backend/WordAigNative/ModSound.lean) with strashed witness emission in [ModEmit](LeanQbe/T/Examples/Quartz/Backend/WordAigNative/ModEmit.lean)), a whole-chip `RV32` verification case study for the `Bao1x` main SoC (`11,548` flip-flops across `VexRiscvCore`, `16` cache SRAM wrappers, and `CramAxiSoc`), anchored by an auditor-facing correctness specification ([Baochip1xCorrectnessSpec](LeanQbe/T/Examples/Quartz/Bao1x/Verify/Baochip1xCorrectnessSpec.lean): explicit `SiliconFunctionalPins`, `2,319`-bit connected output projection, non-vacuous `SiliconStepEquiv`, `1,248`-FF ATPG erasure / `412`-FF debug decoupling / `1,210`/`3`/`38` async-reset isolation, whole-chip `18`-SRAM multi-clock bisimulation + `RV32` projection, and universal `transfer_hyperproperty`) and `11` silicon-level 2-trace security noninterference & 1-trace SoC datasheet theorems over `(siliconStep ⊗ ChipRams18)` ([SiliconDatasheetTheorems](LeanQbe/T/Examples/Quartz/Bao1x/Verify/SiliconDatasheetTheorems.lean): ATPG noninterference, `CoreUser` Hamming-distance separation & sticky lock, JTAG debug idle isolation, AXI4-to-AXI4-Lite adapters, CSR bridge AW/AR mutex, Mailbox FIFO/AbortFSM + physical cut-SRAM zero-RDW, ticktimer, idleSleep `sleepReq`, timers, and `20`-bank IRQ W1C). Split cleanly across two non-circular tiers: **`14`** pure `≤ std3` Tier-0 modules in `Bao1x/Netlist/` ([CellLibAudit](LeanQbe/T/Examples/Quartz/Bao1x/Netlist/CellLibAudit.lean), `StdCells51`, `StdCellsSeq`, `WholeChipAlign`, [SiliconMiterBao1x](LeanQbe/T/Examples/Quartz/Bao1x/Netlist/SiliconMiterBao1x.lean) specializing `Cec.Netlist.SiliconMiterBridge`, the hoisted theorem cores `CecCore`, `AriscaBridge`, `Layer4Core`, and `ZeroGapCore`, and the kernel-checked `62`-module `98,160`-op modular `W2AG` v1 [QuartzWordCerts](LeanQbe/T/Examples/Quartz/Bao1x/Netlist/QuartzWordCerts.lean), `0` `_native_obs`) registered in `LeanQbe.T.Examples.Hub`, paired with `10` Tier-1 JIT-attested modules in `tier1/Bao1xNetlist/` (`234`-LOC pure `≤ std3` [WholeAttest](tier1/Bao1xNetlist/WholeAttest.lean), [WrapperAudit](tier1/Bao1xNetlist/WrapperAudit.lean) verifying all `12` composite sequential wrappers from SHA-256-pinned Verilog, [Sha256Attest](tier1/Bao1xNetlist/Sha256Attest.lean), `JitCecCore`, `AriscaMulBridge`, `ZeroGapBridge`, `Layer4ComposeTest`, `AuditObsNegativeTest`, `SyntheticCec`, and opt-in `LiveWholeChip`), plus the Tier-0 master bridge [SiliconMiterBridge](LeanQbe/T/Examples/Cec/Netlist/SiliconMiterBridge.lean). Separately, the [BIO (`bio_bdma`)](LeanQbe/T/Examples/Quartz/Bao1x/Bio/README.md) coprocessor effort (`118` Tier-0 `.lean` files, `115,971` LOC + `16` Tier-1 files, `10,701` LOC in [tier1/Bao1xBioNetlist/](tier1/Bao1xBioNetlist/README.md)) models `11,849`-FF `qBioBdma`, `BioMachine` on `Kraken.RISCV`, single-core multi-cycle `qPicoRv32 ⊑ stepCore` with wait-state stuttering and `CoreSliceBridge`, subsystem and top-level `qBioBdma` datasheet/security theorems (`Verify/Datasheet/` and `Verify/Top/`), symbolic firmware proofs, Batch 1 + Batch 2 per-module CEC (`150` modules = `9,439` FF via QBE-IR in `IO`), standalone 4× `33×33→64` multiplier closure (`BioMulAriscaLive`), and opt-in `47/47`-shard whole-block `BioLiveWholeBlock` (`13,146` outputs, `≤ std3` + `111` pinned `_native_obs` across `8` x86-64 images, `0` `hMulCut`, `sramtrm[2:0]` unconstrained); four-core `qBioBdma ⊑ BioSystem` refinement is not proved. Building on both subsystems, [Verify/FiveCore/](LeanQbe/T/Examples/Quartz/Bao1x/Verify/FiveCore/README.md) (`77` Tier-0 `.lean` files, `107,632` LOC) composes a zero-hypothesis continuous `22.3M+`-step POR execution of `v0.10.0` `boot0` (`pc = 0x6000_0000`, RFC 8032 Ed25519ph slot-3 verification and developer secret wipe), a `1,056`-B `SignatureInFlash` VexRiscv Stage-1 loader, a conservative asynchronous AMBA bus model (`AmbaBus`, explicit `A1`–`A6` assumptions), and four BIO cores (`fiveCoreSpec`) with a `23,397`-FF dual-silicon transfer bridge, alongside `OssBus/` universal refinement of public open-source BIO-simulation buses against `AmbaBus` and opt-in Yosys `0.65` netlist equivalence in [tier1/Bao1xOssBusNetlist/](tier1/Bao1xOssBusNetlist/README.md) (`24` `.lean` files, `7,273` LOC; `19/20` netlists = `37,049` FFs across all `9/9` BIO ports + `8/8` linked mutants + live chained `ElabAigWire` non-vacuity across `5` x86-64 images, `118` pinned `_native_obs`). | **`333`** root kernel-audited `≤ std3` theorems in `bao1x.txt` ([Baochip1xCorrectnessSpec](LeanQbe/T/Examples/Quartz/Bao1x/Verify/Baochip1xCorrectnessSpec.lean), [SiliconDatasheetTheorems](LeanQbe/T/Examples/Quartz/Bao1x/Verify/SiliconDatasheetTheorems.lean), [Bao1xEndToEnd](LeanQbe/T/Examples/Quartz/Bao1x/Verify/EndToEnd/Bao1xEndToEnd.lean), [Bao1xCtRefinesKraken](LeanQbe/T/Examples/Quartz/Bao1x/Verify/KrakenRefines/Bao1xCtRefinesKraken.lean), [Bao1xCtConcreteWitness](LeanQbe/T/Examples/Quartz/Bao1x/Verify/EndToEnd/Bao1xCtConcreteWitness.lean), [Bao1xCtEndToEnd](LeanQbe/T/Examples/Quartz/Bao1x/Verify/EndToEnd/Bao1xCtEndToEnd.lean), [Baochip1xRefinesRv32](LeanQbe/T/Examples/Quartz/Bao1x/Verify/Invariants/Baochip1xRefinesRv32.lean), [Baochip1xChipRams18](LeanQbe/T/Examples/Quartz/Bao1x/Verify/Invariants/Baochip1xChipRams18.lean), [AuditCaveats](LeanQbe/T/Examples/Quartz/Bao1x/Verify/AuditCaveats.lean), [CellLibAudit](LeanQbe/T/Examples/Quartz/Bao1x/Netlist/CellLibAudit.lean), [SiliconMiterBao1x](LeanQbe/T/Examples/Quartz/Bao1x/Netlist/SiliconMiterBao1x.lean), [QuartzWordCerts](LeanQbe/T/Examples/Quartz/Bao1x/Netlist/QuartzWordCerts.lean)) + `175` in `bao1x_boot0.txt` ([Boot0 README](LeanQbe/T/Examples/Quartz/Bao1x/Verify/Boot0/README.md), [Bao1xBoot0EndToEnd](LeanQbe/T/Examples/Quartz/Bao1x/Verify/Boot0/Bao1xBoot0EndToEnd.lean)) + `50` in `bao1x_mmode.txt` ([Bao1xBoot0SiliconRefines](LeanQbe/T/Examples/Quartz/Bao1x/Verify/KrakenRefines/MMode/Bao1xBoot0SiliconRefines.lean)) + `1,010` across `3` `bio_*.txt` manifests ([BIO README](LeanQbe/T/Examples/Quartz/Bao1x/Bio/README.md)) + `85` in `bao1x_fivecore.txt` + `86` in `bao1x_ossbus.txt` ([FiveCore README](LeanQbe/T/Examples/Quartz/Bao1x/Verify/FiveCore/README.md), [FiveCoreBoot0RealTrace](LeanQbe/T/Examples/Quartz/Bao1x/Verify/FiveCore/FiveCoreBoot0RealTrace.lean), [FiveCoreSummary](LeanQbe/T/Examples/Quartz/Bao1x/Verify/FiveCore/FiveCoreSummary.lean), [RefinesAmbaBus](LeanQbe/T/Examples/Quartz/Bao1x/Verify/FiveCore/OssBus/RefinesAmbaBus.lean)), plus **`29`** Tier-1 theorems (`≤ std3 + attest_obs`) in `scripts/headlines.d/tier1/{bao1x,bao1x_oracle_x64}.txt` ([WholeAttest](tier1/Bao1xNetlist/WholeAttest.lean), [WrapperAudit](tier1/Bao1xNetlist/WrapperAudit.lean), [Sha256Attest](tier1/Bao1xNetlist/Sha256Attest.lean)) |
| **RISC-V: `Kraken.RISCV` (`CT-1` + M-mode), [Verified RV32IM Backend (`LeanQbeRv32`, `CT-3A`)](LeanQbe/T/Rv32/README.md) \& [Bao1x Refinement, Constant-Time `CT-2`/`CT-3` & End-to-End Silicon Execution](LeanQbe/T/Examples/Quartz/Bao1x/Verify/KrakenRefines/README.md)** | **Milestone 1 + Constant-Time `CT-1` + Unified M-mode/`MmioSem`** (`549ef7293`, `2e72fa85f`, `193b5257d`, `dcf2ed6ae`, Audit R77 `6ccc63db1`): `Kraken/RISCV/` (`35` modules, lib `KrakenRISCV`, `0` `import all`, scanned by firewall `[J1-b]`) models RV32IM + RV64IM + Zifencei + RV32C + M-mode/Zicsr traps + [MmioSem.lean](Kraken/RISCV/MmioSem.lean) (`MmioEvent`, 12 new parser ops, `SC_W` `lrRes` CT events, `Monotonicity.olean` `3.13 MB → 329 KB` `-89.5%`) with a kernel-proved codec round trip (`Kraken.RISCV.decode32_encode32` in [Encode.lean](Kraken/RISCV/Encode.lean)), Harvard byte-fetching semantics ([ByteSem.lean](Kraken/RISCV/ByteSem.lean): `byte_eventually_sound_at_ra`, `byteStep1_of_fetch16`), parser/printer/delaborator, `krakenrunner_riscv` QEMU differential suite ([Kraken/RISCV/Test](Kraken/RISCV/Test/README.md)), and **`CT-1`** Zkt constant-time omnisemantics ([CT.lean](Kraken/RISCV/CT.lean), [CTByteSem.lean](Kraken/RISCV/CTByteSem.lean), [CTTheory.lean](Kraken/RISCV/CTTheory.lean), [CTTests.lean](Kraken/RISCV/CTTests.lean), [Examples/ConstantTime.lean](Kraken/RISCV/Examples/ConstantTime.lean): 3-bit `CtProfile` `serialShiftEarlyOutMul ⊑ zkt ⊑ bao1x`, PLDI 2025 `ct.pdf` theory, absorbing-exit noninterference). **Milestone 2 + `CT-3A`** (`31734515c`, `19531d227`, `390dc5455`, `91f1db4e7` `CompileDefs.olean` `-76.5%`): `LeanQbe/T/Rv32/` (`24` modules, lib `LeanQbeRv32`) compiles flat IR to RV32IM machine bytes (`compileRv32_byteSem_sound` / `compileRv32_byteSem_sound_aligned` in [ByteSemBridge.lean](LeanQbe/T/Rv32/ByteSemBridge.lean)), simulates Quartz `rv32imFullCore` (`OracleRv32im`, [Rv32imEndToEnd.lean](LeanQbe/T/Rv32/Examples/Rv32imEndToEnd.lean)), and proves constant-time-preserving compilation down to `byteStepCT .rv32im .zkt` ([CtIselBase.lean](LeanQbe/T/Rv32/CtIselBase.lean), [CtIselProof.lean](LeanQbe/T/Rv32/CtIselProof.lean), [CtCompileBase.lean](LeanQbe/T/Rv32/CtCompileBase.lean), [CtCompileProof.lean](LeanQbe/T/Rv32/CtCompileProof.lean): `compileRv32_byteSemCT_sound_framed`, `compileRv32_admitsLeakTransformRel`, `compileRv32_preserves_isSmoothCT`, `compileRv32_smoothCT_noninterference_operational_total`, plus `ct_memequal32` in [CtMemEqual32Spec.lean](LeanQbe/T/Rv32/Examples/CtMemEqual32Spec.lean)). **Milestone 3 + `CT-2`** (`65f77603d`, `c3df19f8f`, `21f77d55a`, `a1921e80d`): `Bao1x/Verify/KrakenRefines/` (`26` direct modules = `17` M3 + `9` `CT-2`, `39,991` LOC, plus `7` `MMode/` modules, `14,700` LOC) proves `49`-instr `bao1x_datapath_eq_kraken_rv32im`, `bao1x_rvcDecomp_of_kraken`, cache/crossbar invariants, Connection Theorems 2A (`CoreRefinesKraken`) and 2B (`Baochip1xRefinesKraken`), and whole-chip / silicon constant-time refinement (`Bao1xCtCoreRefines`, [Bao1xCtRefinesKraken.lean](LeanQbe/T/Examples/Quartz/Bao1x/Verify/KrakenRefines/Bao1xCtRefinesKraken.lean): `bao1x{Core,VexCore}_ct_refines_kraken_zkt`, `baochip1xQuartz_ct_refines_kraken_zkt`, `baochip1xSilicon_ct_of_cert`). **Milestone 4 + `CT-3`/`CT-3B`** (`69b7dafe9`, `21f77d55a`, `71df9ef57`): `Bao1x/Verify/EndToEnd/` (`32` modules, `29,372` LOC) composes M2/`CT-3A` and M3/`CT-2` into Bao1x silicon execution theorems depending only on `≤ std3` and the hardware/SRAM model ([Bao1xEndToEnd.lean](LeanQbe/T/Examples/Quartz/Bao1x/Verify/EndToEnd/Bao1xEndToEnd.lean): `9` exported `≤ std3` theorems across `4,625`-FF `qVexRiscvCore`, `11,548`-FF `qBaochip1xSiliconWrap`, and coupled `SiliconChipClosedRun`) and `≤ std3` end-to-end silicon constant-time proofs ([Bao1xCtEndToEnd.lean](LeanQbe/T/Examples/Quartz/Bao1x/Verify/EndToEnd/Bao1xCtEndToEnd.lean): `6` exported `≤ std3` theorems for `ct_memequal32` and `addMul32` across VexCore, Quartz RTL, and `SiliconChipClosedRun` with [Bao1xCtMemEqualPolicy.lean](LeanQbe/T/Examples/Quartz/Bao1x/Verify/EndToEnd/Bao1xCtMemEqualPolicy.lean) discharging guards, `19` two-secret equal-cycle concrete witness shards in [Bao1xCtConcreteWitness.lean](LeanQbe/T/Examples/Quartz/Bao1x/Verify/EndToEnd/Bao1xCtConcreteWitness.lean), and compile-time `TCB_FIREWALL_OK` with `Kraken.RISCV` and the RV32 compiler outside the exported TCB). | **`62`** `≤ std3` headlines in `scripts/headlines.d/riscv.txt` (`14` `Kraken.*` M1/`CT-1` + `29` `LeanQbe.T.Rv32` M2/`CT-3A` + `19` `KrakenRefines` M3) plus **`23`** M3/M4/`CT-2`/`CT-3` `≤ std3` headlines in `scripts/headlines.d/bao1x.txt` (`333` total, covering `Bao1xEndToEnd` `9` + `Bao1xCt*` `12` + `baochip1xSilicon_kraken_of_cert` + `bao1x_core_exec_addMul32_witness`), **all built and audited by `scripts/check.sh`** (`KrakenRISCV`, `LeanQbeRv32`, `riscv.txt`, `bao1x.txt`) |
| **[WebAssembly SFI Sandboxing](LeanQbe/T/Wasm/README.md)** | Software Fault Isolation (SFI) proving universal host-memory & auxiliary-state isolation at the IR level for every validated freestanding (no-WASI) `.wasm` module (including topological-order acyclicity), plus closed dual-arch assembly safety certificates for sample, bulk-memory (`memory.size`/`grow`/`fill`/`copy`), `47 + 310` ARiSCA Wasm, and `584 + 310` `CecHybridGuest` (`wm.auxBytes = 0`), and a closed `425`-function QBE-IR/`.interp` ARiSCA Wasm package (`shippedAriscaWasmUnit`). Lets untrusted C++/Rust heuristics run inside a sandbox while a verified host checks their output. | Universal IR isolation + closed dual-arch assembly certs ([Core](LeanQbe/Claims/Core/WasmSfi.lean), [X64](LeanQbe/Claims/X64/WasmSfi.lean), [X64 Bulk](LeanQbe/Claims/X64/WasmSfiBulk.lean), [Arm64](LeanQbe/Claims/Arm64/WasmSfi.lean), [Arm64 Bulk](LeanQbe/Claims/Arm64/WasmSfiBulk.lean)); differential conformance tested against V8 |
| **[In-Lean Execution, Tier-1 Workspace & `FastInterp`](LeanQbe/T/FastInterp/README.md)** | A unified `runExec` interface ([ExecConfig.lean](LeanQbe/T/Native/ExecConfig.lean), [LeanQbeAttest.lean](attest/LeanQbeAttest.lean)) runs verified IR procedures in three modes: (1) **native JIT** on Linux x86-64/AArch64 via a `23`-line strict write-or-execute (`W^X`) C loader ([LeanQbeNative.lean](native/LeanQbeNative.lean)), (2) **verified interpreter** (automatic fallback on unsupported or `W^X`-restricted hosts, running purely via verified `interpFlatCallBA` with zero C or CPU-ISA assumptions and arbitrary `.interp` hooks sealed out), or (3) **pure Lean kernel reduction** (zero extra axioms). Tier-1 consumers live in a separate non-circular workspace ([tier1/lakefile.toml](tier1/lakefile.toml): [Tier1.PostKit](tier1/Tier1/PostKit.lean), static [Tier1.Host](tier1/Tier1/Host.lean) + `QbeCompiler` + `CheckCoreExt{X64,Arm64}`, `tier1/SundanceTactic/` (`by sundance`), `tier1/Bao1xNetlist/` (`10` JIT-attested Bao1x modules), `tier1/Bao1xBioNetlist/` (`16` BIO Tier-1 modules), `tier1/Bao1xOssBusNetlist/` (`24` open-source BIO-bus Tier-1 modules), `tier1/Examples/` (`NativeCollatz`, `NativeLrat*`, `NativeLimbs*`, `NativeCec/*`, `PolyDenote/*`, `WasmSfiLz4/*`), [SundanceTacticNativeTest](tier1/Test/SundanceTacticNativeTest/Native.lean), and `tier1/Bench/GrindCheckers/*`; `bv_decide_qbe/` depends on (`require`s) `tier1` and `Tier1.Host`, and legacy `examples/_common/` is retired — all gated by [tier1_check.sh](scripts/tier1_check.sh) and firewall rule `[J1]` with zero transitional Tier-0 exclusions). Separately, the standalone fuel-free 8-byte packed-bytecode VM (`Pack64VM`, with `Pack64VMStep` factored alongside `Pack64VMStepSpec` and direct anti-TailMerge dispatch) adds `12`-form verified CISC address-mode folding (including 2-level affine chains), narrow-store truncation elimination, and signed-byte branch normalization (`FuseAmode`), a verified register-based 64-bit IR lowering & symbolic block-optimization pipeline (`RB64`, `checkBlockOpt`), `45` CFG-safe superinstructions, `9` active verified pure-Lean stdlib kernel families under opcode `130` (including 4×-unrolled `LimbAddKernel`, `ScanKernel`, `MemKernel`, and zero-RC `IndirectScanKernel` handlers, after retiring dead `op128`/`op129` legacy kernels; `FastInterp.Hub` exports `170` direct modules), verified `CheckCore`/`Sundance` inlining prepasses, `callTable` dispatch as opcode `131` (`CallBank.execCallTableKNext`), and **`SA-3` `stackAddr`** support (`stackAddr` secondary opcode `132`, `CallBank.sp`, [RB64/CoreIsa](LeanQbe/T/FastInterp/RB64/CoreIsa.lean)/[CallBank](LeanQbe/T/FastInterp/CallBank.lean) with `flat_arms = 162`, `runtime_args = 6 ≤ 6`, `STRADDLE_64B=NO`), alongside `0` remaining `LeanQbe*` simp-bomb hits across all `8,244` files (`ccf59eb95`). | Closed machine-byte realizations for Collatz, Binary LRAT, Curve25519 limbs, standalone ARiSCA, dual-arch `80+80`-shard `NativeCheckCoreExt`, x86-64 `shippedAriscaWasmUnit`, native CEC demos, x86-64 `Linarith`, `FiatCrypto` P-256, dual-arch `NativeMiniRust`, `NativeMiniRustSpec`, and x86-64 `NativeHmacHkdf` / `NativeShardCover` / `NativeMulCut` / `NativeElabAig` / `NativeVerilogSpan` / **`24`-fn `NativeWordAig`**; verified `Pack64VM` & native `RB64S` ([Entry](LeanQbe/T/FastInterp/Entry.lean), [SuperOpLemmas](LeanQbe/T/FastInterp/SuperOpLemmas.lean), [Pack64StdKernel](LeanQbe/T/FastInterp/Pack64StdKernel.lean), [SlotAllocLemmas](LeanQbe/T/FastInterp/RB64/SlotAllocLemmas.lean), [BlockOptLemmas](LeanQbe/T/FastInterp/RB64/BlockOptLemmas.lean), [E2ELemmas](LeanQbe/T/FastInterp/RB64/E2ELemmas.lean), [AttestBridge](LeanQbe/T/FastInterp/AttestBridge.lean)) |
| **[Verified `grind` C0 Checkers](LeanQbe/T/Examples/GrindCheckers/README.md)** | Compact verified C0 checkers targeting Lean's `grind` tactic theories: a linear-arithmetic Farkas checker (`17` fns), a direct Bellman-Ford difference-logic solver (`4` fns), an associative-commutative (`AC`, `15` fns) normalizer/checker, a congruence-closure (`CC`, `14` fns) solver, and a `114`-fn Wasm-SFI self-certifying Dual-Simplex solver (`LinarithDirect`) — runnable via `FastInterp` or native JIT. | IR + `FastInterp` + native-interface proofs ([Linarith/Proc.lean](LeanQbe/T/Examples/GrindCheckers/Linarith/Proc.lean), [AC/Proc.lean](LeanQbe/T/Examples/GrindCheckers/AC/Proc.lean), [CC/Proc.lean](LeanQbe/T/Examples/GrindCheckers/CC/Proc.lean), [LinarithDirect/DirectProc.lean](LeanQbe/T/Examples/GrindCheckers/LinarithDirect/DirectProc.lean)) |
| **[First-Order Lean (LCNF) Runtime, Self-Hosting (`SH-1`/`3`/`4`), `.rodata` (`RO-3`) & Verified Kernels](LeanQbe/T/LeanLCNF/README.md)** | An `80`-function pure-C0 runtime (`rtC0CoreMod`), reference-counting checker, and lowering pipeline for Lean's compiler IR (`LCNF`; with `99` `Runtime/Spec` micro-files & `L2eHelpers` consolidated in Wave-0 `98b685f85`, `-100` `.olean` modules, `-2,964` net LOC), extended with higher-order closures lowered to `O(1)` `callTable` dispatch (`lowerModuleHo`, `LP-4`) with Perceus RC soundness lifted to `HModuleOk` (`perceus_sound_ho`, `perceus_sound_ho_idx`; verified IR lowering still excludes closures), **`RO-3`** (`42e883686`: `Lower1` persistent `m_rc = 0` `PROT_READ`-safe `.rodata` lowering via `rodataOfString`/`rodataOfBigNat`/`lowerModule{,Ho}Ro`, `incRefRo`/`decRefJRo`, SLRO `lExprToTFlat_func_soundRo`, `0` string startup allocs), **Self-Hosting `SH-1`** (`9b5e9e3f8`: `O(N log N)` kernel-reducible [Lower1Fast](LeanQbe/T/LeanLCNF/Lower1Fast.lean) with `≤ std3` binary `Trie`-backed `StrTrie`/`NatMap` and `lowerModule{,Ho}Fast_eq`, `> 37`-param `extra_hi` spilling up to `293` params via `extraSlotOff`, topological `lowerModuleHo` split, table-aware `Driver.compileTFlatFnsWith`/`compileFnsWith`, and `6/6` Wave A1 native x86-64 parity + `0` leaks in [SelfHostWaveA1Test](LeanQbeTest/T/SelfHostWaveA1Test.lean)), **`SH-3`** (`1cbe62323`: table-driven `runExtPrim` lowering for `Init`/`Std` + unboxed-`RealWorld` POSIX IO primitives, `123`-fn pure-C0 dynamic-heap IO runtime `rtC0IoMod` in [LcnfC0Io](LeanQbe/T/LeanLCNF/LcnfC0Io.lean) + [lcnf_io_shim.c](test/lcnf/lcnf_io_shim.c) with `19` POSIX host externs leaving `rtC0CoreMod` untouched, `6/6` formerly-blocked cross-module lowering targets closed including `Driver.compileFns`, and Wave A3 `3/3` standalone IO ELF64 binaries with `15/15` bit-exact CLI parity + `0` leaks in [SelfHostWaveA3IoTest](LeanQbeTest/T/SelfHostWaveA3IoTest.lean)), and **`SH-4`** (`e966b2088`, + `fix/r71-sh3-sh4-shim` `4fa66efab`: `65,536`-slot `globalSlotOff`, `152`-fn pure-C0 `rtC0SelfHostMod` [`rtC0IoMod` + `27`-fn `SoftFloat` + `2`-fn `rtSh4Ext`, `0` `libleanshared`/`libgmp`/`libm`], standalone self-hosted LeanQbe compiler ELF64 binary `leanqbe_selfhost_cli` compiling `18,402` decls → `39,730` `TFlatFn`s across `28` ELF64 shards with `26/26` bit-exact CLI parity + live execution + `0` leaks at `1.264×` wall-time vs. `leanc -O3` in [SelfHostWaveB1CompilerTest](LeanQbeTest/T/SelfHostWaveB1CompilerTest.lean), plus hardened `lcnf_io_shim.c` bounds/NULL/tag checks and ASan/UBSan test); plus functional-correctness proofs for ChaCha20 (single block), Curve25519 limb arithmetic, Union-Find, `FiatCrypto` NIST P-256 Montgomery mul/sqr (`Func.IsCT` + DOIT), and a `20`-function SHA-256 / HMAC-SHA256 / HKDF-SHA256 suite (`Func.IsCT` + DOIT, x86-64 `byteSem` `hmacHkdfReal`). | Closed dual-arch assembly for `rtC0CoreMod`, composed first-order E2E, and kernels ([Core LCNF](LeanQbe/Claims/Core/Lcnf.lean), [X64 LCNF Core](LeanQbe/Claims/X64/LcnfRuntimeCore.lean), [X64 LCNF Demos](LeanQbe/Claims/X64/LcnfRuntime.lean), [X64 Kernels](LeanQbe/Claims/X64/Kernels.lean), [NativeHmacHkdf](LeanQbe/T/Amd64/Examples/NativeHmacHkdf.lean)); `71` `≤ std3` headlines in `scripts/headlines.d/lcnf.txt` (including `SH-1` `Lower1Fast`/`extraSlotOff`, `SH-3` `rtC0IoMod`, and `SH-4` `globalSlotOff`/`rtC0SelfHostMod` `Fn.Wf`/acyclic/ABI checks) |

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
  `@ 15 s` on `C1` timeouts, commit `21f77d55a` / `ee2495589` post-`IC-3`/`SA-3`, AMD EPYC Zen 5):**
  the verified bytecode VM solves `62,988 / 76,239` CNFs (`99.60%` of upstream `C1`'s `63,239`,
  `55,758` SAT + `7,230` UNSAT, `PAR-2 = 8.4386 s`) with `0` solver-vs-solver disagreements and
  `55,758 / 55,758` SAT models verified (`0` crashes / `0` OOM retries), at `5.7658× W-GM / 8.9182×
  Median / 9.5278× W-AM` wall time vs. `C1` (`clang -O3` upstream Kissat 4.0.4) and `8.58× W-GM /
  8.97× Median` on the hardest `5–15 s` bucket, meeting the `< 10×` Goal-2 target across all three
  aggregates.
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
  SAT models & UNSAT CPCP certificates); standalone `cpc_check_sundance_core_bytes` (`sun_chk_qbe`) median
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
  solve-only speedup, `0` contradictions); `SUN-FID-1f` (`cc7a48183`) adds incremental two-pointer
  `lira_row_set_sorted` (`3.19 s → 0.04 s` on `RwMutex`), hash-indexed `lira_intern_slack`, and
  binary max-heap `ws_pick_decision` + blocking-literal watch lists (`+17` certified solves
  `212 → 229`, `sorted_list 2/8 → 8/8`, `1.84×` total / `1.79×` geomean, `6.28×` `RwMutex`, `4.07×`
  `vlsat3`); `SUN-FID-1c` (`07b3a9225`) reconciles `QF_UF` VSIDS/Luby + `STEP_SUB_ART`/`STEP_SUB_CC`
  certification with Audit R64 `PROB.ASSERTS` immutability; and Audit R72/R73 (`35fbdcb30`,
  `79364bd3b`) harden OOM cleanup and `AR_INLINE2` gate arity sizing (`0` leaks across `135`-point
  ASan/UBSan sweep); in the post-landing `strat10k` DevRez certified sweep (`9cc1c2e37` /
  `3462d062d`, `10,000` instances across `41` logics `@ 10.0 s` on AMD EPYC Zen 5), `sun_qbe_x64`
  solves `3,383 / 10,000` (`1,704` SAT + `1,679` certified UNSAT, `2.22×` upstream Sundance's
  `1,527`, `1.3717×` UNSAT `(se+chk_qbe)/so` and `1.2740×` across all `3,383` solved, `0`
  contradictions, `0` `cert_check_failed`), ratcheting the remaining upstream-parity gap in
  [docs/sundance_deviation_ledger.md](docs/sundance_deviation_ledger.md) from `511` down to
  `419` strictly `PROB.ASSERTS`-clean instances.
- **Self-Hosting Lean (`LeanLCNF` `SH-1`, `SH-3` & `SH-4`, commits `9b5e9e3f8`, `1cbe62323` &
  `e966b2088`):** Wave A1 ([SelfHostWaveA1Test](LeanQbeTest/T/SelfHostWaveA1Test.lean)) compiles
  `6/6` cross-module Lean 4 workloads with `rtC0CoreMod` (`0` `lcnf_rt.c` functions) to native
  x86-64 with `100%` checksum parity and `LEAKCHECK ok`, running faster than `leanc -O3` on `cec`
  (`0.72×`) and `rega` (`0.85×`); Wave A3
  ([SelfHostWaveA3IoTest](LeanQbeTest/T/SelfHostWaveA3IoTest.lean)) builds `3/3` standalone IO ELF64
  binaries (`lrat_check_lean`, `aiger_cec_lean`, `sh3_stress_lean`) on the `123`-fn pure-C0
  dynamic-heap `rtC0IoMod` + POSIX shim with bit-exact CLI parity across `15` invocations vs.
  `leanc -O3` and `0` leaks; and **Wave B1 (`SH-4`**,
  [SelfHostWaveB1CompilerTest](LeanQbeTest/T/SelfHostWaveB1CompilerTest.lean)) compiles LeanQbe's
  full multi-frontend x86-64 compiler (`18,402` decls → `39,730` `TFlatFn`s across `28` ELF64
  shards, `9,465` globals via `65,536`-slot `globalSlotOff`) on the `152`-fn pure-C0
  `rtC0SelfHostMod` (`0` `libleanshared`/`libgmp`/`libm`) into standalone native ELF64 binary
  `leanqbe_selfhost_cli`, achieving `26/26` bit-exact CLI parity (ELF64/ATT/C99/QBE-IL) + live
  execution of emitted objects + `0` leaks at **`1.264×`** wall-time vs. `leanc -O3`.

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

At `HEAD` (synced to `415d4a2c6`), the codebase tracks `7,416` Lean modules under `LeanQbe/` across `11` hubs
(`scripts/sync_hubs.py --strict --check`, including `696` direct in `CoreHub`, `48` direct in
`Frontend.C0.Hub`, `170` direct in `FastInterp.Hub`, `302` direct in `LeanLCNF.Hub`, and `1,954`
direct in `Examples.Hub`; the `24` `LeanQbe/T/Rv32/` modules build separately as `LeanQbeRv32` and
`35` `Kraken/RISCV/` modules build as `KrakenRISCV`, both checked by `scripts/check.sh`),
`157` headline manifests (`6,781` audited theorems: `147` root `≤ std3` manifests totaling `6,671`
— including `333` in `bao1x.txt` across `Quartz/Bao1x/{Arch,Verify,Netlist}` +
`SiliconDatasheetTheorems` + `EndToEnd` + `SeqBridge` + `Bao1xCt*`, `175` in `bao1x_boot0.txt`,
`50` in `bao1x_mmode.txt`, `62` in `riscv.txt`, `99` in `minirust.txt`, `28` in `ir_next.txt`, `71` in `lcnf.txt`, `49` in
`cec_netlist_native.txt`, `77` in `sundance_lib.txt`, `28` in `checkcore_ext.txt`, and `27` in
`sundance_bytesem.txt` — and `10` `tier1/*.txt` manifests totaling `110` audited theorems, including
`29` across `tier1/{bao1x,bao1x_oracle_x64}.txt`), `21` claim-manifest groups (`177`
claims in [docs/claims.d/](docs/claims.d/)), and `17` import-firewall rule groups (`0/17` leaks,
including `[A7]` `RB64` isolation and `[J1]` two-tier JIT/VM non-circularity separating Tier-0
`LeanQbe/` — with zero transitional Tier-0 exclusions, and `[J1-b]` forbidden-token scanning
covering `Kraken/RISCV/` — from `LeanQbeAttest` and
[tier1/](tier1/lakefile.toml)) enforced by `scripts/preflight.sh`. All
<!-- count:claims_modules -->77<!-- /count --> self-contained audit modules under `LeanQbe/Claims/`
(`≤ 400` lines each, restating their trusted definitions and checking axioms inline via
`#guard_msgs in #print axioms`) are indexed in [docs/claims.d/](docs/claims.d/). Repo-wide
`.olean`-diet, consolidation, and hygiene merges (`9563fa758..415d4a2c6`) eliminated all remaining
`LeanQbe*` simp-bomb hits (`0` across `8,244` files in `ccf59eb95`) and cut public/private `.olean`
and boilerplate bloat across `FastInterp` fused kernels (`49.10 → 6.20 MB`, `-87.4%`), slot/rel lemmas
(`32.43 → 1.33 MiB`, `-95.9%`), and MemKernels/Float64/FuseLive (`24.28 → 6.30 MiB`, `-74.0%`,
`535d1ea44`), `Cpc.CheckCore.Proofs` (`37.51 → 3.85 MB`, `-89.7%`, `2.80×` faster cold elab /
`DagBridges 5.21×`, `e26611e0c`), `Rv32`/`Bao1x` (`SumArray32Spec`/`DecodeBridge`/`DecodeDatapath`:
`13.30 → 0.43 MB`, `-96.74%`, `ab4c561b7`; `CompileDefs`: `7.07 → 1.66 MB`, `-76.5%`, `91f1db4e7`;
`Kraken.RISCV.Monotonicity`: `3.13 MB → 329 KB`, `-89.5%`, `6ccc63db1`; `WordAigNative` flat-v1 prune:
`-7,323` net LOC / `-38.59 MiB` `.private`, `292ee50ab`, + 22-arm matcher rewrite `-3.34 MB` `.private`,
`b6be8e7ff`; `MulCutNative` `-45.4%` pub `.olean`, `ed13e9864`; `ElabAigNative`/`VerilogSpanNative`
`-27.7%` pub `.olean`, `2674c151d`), `MiniRustSpec` (`-11.4 MB` pub `.olean`, `c991fa736`; Waves 1–5
`CompileSound.olean` `823 → 10 KB`, `Examples.olean` `-94.3%`), `OptFlat`/`CondThread`/`LegalWp`/`LegalCheck{2,3b}`
(`55.86 → 1.15 MB` combined; plus `CondThreadOptLemmas` `7.09 → 0.71 MiB`, `-89.94%`, `97ef7584b`),
`Det.RelocBoundary` (`6.319 → 0.382 MB`, `-93.9%`, `333fddbc4`), `LowerSound2{b..e}`
(`10.07 → 0.25 MB`, `-97.5%`), `Arm64.{Regs,IselLemmas3{a,}}` (`7.96 → 0.27 MB`), `LeanLCNF`
`Runtime/Spec` micro-file collapse (`-100` `.olean` modules, `-2,964` net LOC, `98b685f85`),
Arisca `WasmGuestS00..S25` `OracleDecoder` (`-7,228` net LOC, `784cffa9b`), `BoringSslDispatchDemoCommon`
(`-4,055` net LOC, `21751a3b8`), `129` duplicate CPC corpus fixtures removed (`-4,904` LOC, `6aedb4238`),
`scripts/` & `tools/cec` kits (`-1,712` net LOC, `dee2dca91`), and arch-neutral ISA kits
`ByteSemRoCommon`/`NativeBridgeCommon`/`CtSemCommon` (`-1,541` ISA LOC, `314da47a1`). See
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
  and `CT-3` [Bao1xCtEndToEnd.lean](LeanQbe/T/Examples/Quartz/Bao1x/Verify/EndToEnd/Bao1xCtEndToEnd.lean)
  eliminate `Kraken.RISCV` and the RV32 compiler completely from all `15` (`9 + 6`) exported
  hardware/silicon theorem statements, enforced at compile time by `TCB_FIREWALL_OK`.) Kraken-level ABI predicates assume 64-bit zero-extension of narrow integer arguments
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
  Curve25519 limbs, standalone ARiSCA, dual-arch `80+80`-shard `NativeCheckCoreExt` (`401`-fn
  unified `CheckCoreExt` SMT proof checker), the native CEC demos, x86-64 `shippedAriscaWasmUnit`,
  x86-64 `Linarith`,
  `FiatCrypto` P-256, dual-arch `NativeMiniRust` (all `4` demo functions on x86-64 and AArch64) &
  `NativeMiniRustSpec` (`mr_spec_gcd` and verbatim Charon `aeneas_gcd` on x86-64 and AArch64;
  `MiniRustSpec` currently proves compiler soundness for pure local-scalar functions
  `PureLocalScalarFn` directly against unmodified AeneasBelt `MiniRust.Machine.step` / `SafeStepsIO`
  with `ConcurrentMemory (BasicMem X86_64)`), and x86-64 `NativeHmacHkdf` (SHA-256/HMAC/HKDF), `NativeShardCover`,
  `NativeMulCut` (`40`-fn unit exporting `mul_cut_check` and `mul_cut_link_check`), `NativeElabAig`
  (`ELAG` lowering + `EMAP` miter linkage), `NativeVerilogSpan` (`VSP1` contiguous byte-span
  partitioning and `ELAG` structural-consistency checking; does not parse Verilog cell semantics), and `NativeWordAig` (`24`-fn modular x86-64 image exporting
  `check_mod_word_miter` only with `0` scratch bytes across `ModWordPkg`, after pruning unused
  flat-v1 `check_word_aig` in `292ee50ab`). Closed-module (`lm.relocs = []`) `.text` ELF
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
    ([BvDecideQbePlugin.lean](bv_decide_qbe/BvDecideQbePlugin.lean),
    [BvSolveRunExec.lean](bv_decide_qbe/BvDecideQbe/BvSolveRunExec.lean)) routes through
    `LeanQbe.Attest.probeExec` / `runExec` over the closed `483`-fn `bvSolveBufUnit` (`zero`
    `libkissat_qbe.so`, `zero` `@[extern]` solver shims, `zero` `_leanqbe.bv_solve.ax` axioms):
    default `.auto` executes the closed `byteSem` `@[native_realization]`s
    `bvSolveReal{X64,Arm64}` natively on x86-64 / Arm64 (`≤ std3` + `_native_obs`) and falls back
    to pure verified `interpFlatCallBA` on hosts without a `@[native_realization]`, while
    `bv_decide_qbe (arisca := true)` fails closed unless `BvDecideQbe.AriscaRunExec` is imported
    (the legacy `WasmAriscaPilotTactic` is retired to a doc-only stub with `0` axioms). Importing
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
    [Solve.lean](tier1/SundanceTactic/Solve.lean),
    [Preprocess.lean](tier1/SundanceTactic/Preprocess.lean),
    [IteLemmas.lean](tier1/SundanceTactic/IteLemmas.lean),
    [Datatypes.lean](tier1/SundanceTactic/Datatypes.lean),
    [Derive.lean](tier1/SundanceTactic/Derive.lean)), the tactic closes goals across `Prop` + `Int`
    (`LIA`) + `Nat → Int` preprocessing + `ite`/`dite`/`cond`/`bif`/`max`/`min` + algebraic datatypes
    (`SmtDatatype`) + `BitVec w` (`QF_BV`/`QF_UFBV`) + mixed `QF_UFLIA` (`Goal.lowerUflia`) +
    first-order quantifiers (`∀`/`∃`), calls the untrusted Sundance solver (via a persistent
    `sundance-solve --serve` worker or flat-IR interpreter fallback with `@[noinline] solveInterpIO`),
    checks the resulting proof via `LeanQbe.Attest.runExec` against the unified `401`-fn
    `CheckCoreExt` checker (`checkCoreExtSundanceProc`, using either `checkCoreExtInterpRealLit`
    or dual-arch `80+80`-shard `NativeCheckCoreExt` realizations imported via
    [CheckCoreExtX64](tier1/Tier1/Host/CheckCoreExtX64.lean) /
    [CheckCoreExtArm64](tier1/Tier1/Host/CheckCoreExtArm64.lean), selectable via `sundance.checker`),
    and closes the goal with `O(|p| log |p|)` prefix verification
    (`checkCoreExt_refute_prefix_sized` in
    [RefuteCheckCoreExt.lean](LeanQbe/T/Examples/Sundance/Tactic/RefuteCheckCoreExt.lean) and
    [SundanceProcBridge.lean](LeanQbe/T/Examples/Cpc/CheckCore/Proofs/SundanceProcBridge.lean)).
    All core reflection and refutation theorems depend only on `≤ std3`; each tactic invocation
    adds exactly one `runExec` observation axiom (`_interp_obs_*` or `_native_obs_*`, never an
    unverified conclusion axiom). Known gaps: SAT countermodels are printed via `sundance.showModel`
    rather than reconstructed as proof objects, and unsupported higher-order or mixed cross-theory
    subgoals fail closed without discharging the goal. Separately, the self-certifying Sundance
    solver (`Sundance/Src/`, including `CdclT`, `Cnf`, and `BvTheoryElim`) proves IR
    well-formedness (`Func.Wf`, `≤ std3`), while solver heuristics themselves are untrusted for
    soundness: every `UNSAT` verdict is gated fail-closed by the verified proof checker and strict
    original-vs-emitted `PROB.ASSERTS` parity (`drv_prob_matches_orig` / `prob_matches_orig`, zero
    solver `arena_add_assert` injection), and every
    `SAT` verdict by an independent model validator (including `"ABVM"` validation for
    `QF_ABV`/`QF_UFBV`/`QF_AUFBV`).
- **Side-channel \& full-protocol limits:** Constant-time is the IR's default observation model
  (`ObsSem.ctDefault`, including `ObsSem.onCallTable` / `LeakEvent.callTable` for indirect calls).
  For the **RV32IM backend (`LeanQbeRv32` `CT-3A`, `19531d227`)**, end-to-end constant-time
  preservation is proved from `TFlat` down to `Kraken.RISCV.CT.byteStepCT .rv32im .zkt`
  (`compileRv32_byteSemCT_sound_framed`, `compileRv32_preserves_isSmoothCT`,
  `compileRv32_smoothCT_noninterference_operational_total` in
  [CtCompileProof.lean](LeanQbe/T/Rv32/CtCompileProof.lean)). On x86-64 and AArch64, however,
  `PassLeakRefines` is proved only for `OptPublic` and pass combinators, not for the main
  optimization, legalization, and register-allocation passes, so the x86-64/AArch64 compiler as a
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
  `cnfOut.Unsat → F0.Unsat`). The unified `401`-function `CheckCoreExt` SMT proof checker has
  dual-arch `80+80`-shard closed `byteSem` `@[native_realization]`s
  ([X64](LeanQbe/T/Amd64/Examples/NativeCheckCoreExt.lean),
  [Arm64](LeanQbe/T/Arm64/Examples/NativeCheckCoreExt.lean), wired into `Tier1.Host`) exporting
  `cpc_check_sundance_core_bytes` and `cpc_check_phase1_core_bytes` (legacy `Sundance/Check/`
  and `NativeSundanceCheck` are retired), though its monolithic `Claims/{X64,Arm64}` assembly
  wrapper remains future work. Compiled `Pack64VM` runs rely on `4`
  `@[extern c inline]` little-endian `ByteArray` polyfills
  ([ByteArrayLE.lean](LeanQbe/T/FastInterp/ByteArrayLE.lean), `26` C lines) over unmodified
  `leanc`-emitted C (plus [fi_pack64_rt.c](scripts/perf/fi_pack64_rt.c) for static ELF bundles;
  kernel proofs see pure-Lean byte loops). In `Quartz/Bao1x`, whole-chip `11,548`-FF
  netlist-to-`Rv32Trace` refinement, closed-loop `18`-SRAM bisimulation
  ([Baochip1xChipRams18.lean](LeanQbe/T/Examples/Quartz/Bao1x/Verify/Invariants/Baochip1xChipRams18.lean)),
  and the master correctness contract
  ([Baochip1xCorrectnessSpec.lean](LeanQbe/T/Examples/Quartz/Bao1x/Verify/Baochip1xCorrectnessSpec.lean))
  and silicon-level datasheet corollaries
  ([SiliconDatasheetTheorems.lean](LeanQbe/T/Examples/Quartz/Bao1x/Verify/SiliconDatasheetTheorems.lean))
  are explicitly parameterized over single-step combinational equivalence (`SiliconStepEquiv`
  guarded by `SiliconFunctionalPins` and `2,319`-bit `projSiliconOut`, discharged without an
  abstract `FrontEndLowering` parameter via Tier-0 [SiliconMiterBridge.lean](LeanQbe/T/Examples/Cec/Netlist/SiliconMiterBridge.lean)
  from verified native checker postconditions — noting that `VSP1` (`ByteSpanNetlistSat`) checks
  contiguous byte-span partitioning of the SHA-256-pinned netlist bytes and `ELAG` structural
  consistency rather than parsing Verilog cell semantics, so the Lean netlist elaborator (`Parser`,
  `Hier`, `ClockTrace`, `Elab`, `D-MB-CDN` async-clear override, `tieUndrivenModOutputs`, CTS clock
  aliasing, `emitElabAigWitness`) remains in the TCB alongside Lean's kernel and `_native_obs` for
  the `8` verified x86-64 images), behavioral models for the `18` cut SRAM macros
  ([SramModel.lean](LeanQbe/T/Examples/Quartz/Bao1x/Verify/SramModel.lean)), the standard-cell and
  word-certificate audit modules split across Tier-0 `Bao1x/Netlist/` (`14` pure `≤ std3` modules
  including [CellLibAudit.lean](LeanQbe/T/Examples/Quartz/Bao1x/Netlist/CellLibAudit.lean),
  [SiliconMiterBao1x.lean](LeanQbe/T/Examples/Quartz/Bao1x/Netlist/SiliconMiterBao1x.lean), and
  `62`-module [QuartzWordCerts.lean](LeanQbe/T/Examples/Quartz/Bao1x/Netlist/QuartzWordCerts.lean))
  and Tier-1 `tier1/Bao1xNetlist/` (`10` modules where the `234`-LOC top-level specification
  [WholeAttest.lean](tier1/Bao1xNetlist/WholeAttest.lean) is pure `≤ std3`, while live native-JIT
  runs in [WrapperAudit.lean](tier1/Bao1xNetlist/WrapperAudit.lean),
  [ZeroGapBridge.lean](tier1/Bao1xNetlist/ZeroGapBridge.lean),
  [Sha256Attest.lean](tier1/Bao1xNetlist/Sha256Attest.lean), `Layer4ComposeTest`, `SyntheticCec`,
  and opt-in `LiveWholeChip` add narrow `_native_obs` axioms), and `4` documented silicon caveats
  ([AuditCaveats.lean](LeanQbe/T/Examples/Quartz/Bao1x/Verify/AuditCaveats.lean)). The companion
  `11,849`-FF `BIO` (`bio_bdma`) subsystem shares the same `VSP1` / netlist-elaborator TCB, cuts
  redacted `CM7AAB_DW_640` and `4 × bioram1kx32` SRAM macros, and does not prove four-core
  `qBioBdma ⊑ BioSystem` refinement.

---

## Work in Progress

- **Machine-byte realizations & assembly certificates:** Promoting the `Cec`/`CecFrontDoor` and
  `shippedAriscaWasmUnit` (`shippedAriscaRealX64`) machine-byte realizations into
  `Claims/{X64,Arm64}/ByteSem.lean`, realizing `KissatFidelity` and AArch64
  `shippedAriscaWasmUnit` down to fetched bytes (`@[native_realization]`), and packaging a single
  monolithic `Claims/{X64,Arm64}` summary module for `CheckCoreExt` alongside its `80+80`-shard
  dual-arch `@[native_realization]`s.
- **Certificate refresh:** Refreshing `fid_{x64,arm64}_emit_eq` / `obj_sound` certificates to cover
  post-`05e693bb3` Kissat and compiler improvements.
- **Post-`exp/ir-next` & RISC-V follow-ups:** **100% of `exp/ir-next` is now landed and retired**
  (`IC-1..4c`, `CO-1..3`, `LP-4`, `SIMD1`, `RO-1..3`, `SA-1..3`, `SH-1`/`3`/`4`, `INL-2`), and
  RISC-V M1–M4 + `CT-1`/`CT-2`/`CT-3`/`CT-3A`/`CT-3B` + M-mode/`MmioSem` are landed and
  audited in `scripts/check.sh` (`riscv.txt` + `bao1x.txt`); `RB64` support for
  `callTable`/`stackalloc`/`roAddr`, `FastInterp` support for `roAddr` and `SIMD1` ops, and x86-64 /
  AArch64 end-to-end `PassLeakRefines` remain open.
- **Tactics without per-goal conclusion axioms & `by sundance` extensions:** Wiring
  `BvDecideQbe.AriscaRunExec` into default `import BvDecideQbe`, routing Kissat `bv_decide_qbe`
  through `runExec`, and adding proof-reconstructed SAT countermodels / additional verified
  `CheckCoreExt` proof rules to ratchet `419 → < 150` in
  [docs/sundance_deviation_ledger.md](docs/sundance_deviation_ledger.md) (PR 347's `by sundance`
  extensions — `ite`, `SmtDatatype`, quantifiers, `Nat → Int`, mixed `QF_UFLIA`, `BitVec`,
  and dual-arch `NativeCheckCoreExt` — are all landed).
- **Determinism & `LCNF` / Self-Hosting coverage:** All `418/418` live Kissat functions are already proved
  address-independent deterministic ([Core/Determinism](LeanQbe/Claims/Core/Determinism.lean),
  noncomputable existential `F`, requiring `64`-byte `workPtr` alignment and `2^40` headroom in
  `DetBuffersOk`); instantiating `hGuestReloc` for `Vibesat`'s `11`-fn Wasm guest and proving full
  `ModuleOk` functional correctness for the `123`-fn `rtC0IoMod` / `152`-fn `rtC0SelfHostMod`
  dynamic-heap runtimes and higher-order closure / IO lowering (beyond `SH-1` `Lower1Fast`
  equivalence, `RO-3` `lExprToTFlat_func_soundRo`, and `SH-3`/`SH-4` `Fn.Wf`/acyclic/ABI checks)
  remain in progress.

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
