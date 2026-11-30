# LeanQbe.T

**LeanQbe.T** is a formally verified optimizing compiler written in Lean 4, inspired by the
[QBE](https://c9x.me/compile/) compiler backend. It compiles a typed Static Single Assignment (SSA)
intermediate representation—fed by extended C0, WebAssembly, Lean compiler IR (`LCNF`), and
Bedrock2 frontends—to **SysV x86-64** and **AAPCS64 AArch64** machine code, emitted either as
assembly text or directly as ELF64 relocatable objects via pure-Lean assemblers (plus QBE IL and
C++20 printers).

Machine-code correctness is stated against **Kraken** ([README.md](README.md)), which provides
hand-written separation-logic semantics for x86-64 (`Kraken.X64`) and AArch64 (`Kraken.AArch64`) at
the assembly-instruction level. Verified theorems in `LeanQbe` depend only on Lean 4's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`, written `≤ std3`), with no `sorry`,
no custom axioms, and no native-code reflection tactics (`native_decide`, `bv_decide`,
`ofReduceBool`). Two experimental decision tactics (`bv_decide_qbe` and `arisca_wasm_decide`)
deliberately invoke compiled native code via per-goal axioms; their trust boundaries are detailed
below.

```text
  Frontends                        Typed SSA IR & WP Logic                Backends & Assembly
  ─────────────────────────────    ───────────────────────────────────    ──────────────────────────
  Extended C0 + FrameCalc          ┌─────────────────────────────────┐    ┌────────────────────────┐
  WebAssembly (SFI sandbox)   ───▶ │ PHOAS / First-Order SSA IR      │───▶│ SysV x86-64 (+AVX2/512)│
  Lean LCNF + C0 runtime           │ Separation-logic WP (Mem 64)    │    │ AAPCS64 AArch64        │
  Bedrock2 (CFG recovery)          │ earlyOpt → legal → mid/lateOpt  │    │ Pure-Lean ELF64 .o /   │
                                   │ → spill → rega → LinkedCert     │    │ JitImage / QBE / C++20 │
                                   └─────────────────────────────────┘    └────────────────────────┘
                                                                                      │
                                                                                      ▼
                                                                          Kraken.X64 / Kraken.AArch64
```

---

## How Verification Works

### Typed SSA IR and Weakest-Precondition Semantics

Programs have two equivalent representations: a typed parametric higher-order abstract syntax
(PHOAS) IR ([IL.lean](LeanQbe/T/IL.lean)) for reasoning, and a first-order de Bruijn flat IR
([Flat.lean](LeanQbe/T/Flat.lean)) for fast compilation. [WP.lean](LeanQbe/T/WP.lean) defines
total-correctness weakest preconditions (`Func.wp`, `ModuleOk`) over 64-bit byte-addressed memory
(`Mem 64`) and separation-logic assertions (`⋆`, `region`, `array`, `cell`, `bytes`), tracking
normal return postconditions (`Post`), abnormal exits (`XPost`), and untouched caller memory (`R`).

### Compiler Pipeline and Compositional Linking

The verified compiler `compile` / `compileModule` ([Main.lean](LeanQbe/T/Main.lean)) and its
flat-IR counterpart ([MainFlat.lean](LeanQbe/T/MainFlat.lean); exact parity proved by
`compileFlatFn_eq_compileFn` and `compileModule_of_compileModuleFlat` in
[MainFlatLemmas.lean](LeanQbe/T/MainFlatLemmas.lean)) run six stages:

1. **Early optimization (`Func.earlyOpt`):** constant folding, algebraic simplification, copy
   propagation, global value numbering, branch/select simplification, zero-trip loop peeling, and
   dead-code and unused-parameter pruning.
2. **Legalization ([Legal.lean](LeanQbe/T/Legal.lean)):** rewrites constants, widths, and
   addressing modes to match each architecture's `LegalTarget` contract.
3. **Mid-stage and late optimization:** constant-division strength reduction, redundant load
   forwarding, range/bitwidth propagation, address-range elimination, loop-invariant code motion,
   bottom-tested loop rotation, conditional threading, tail duplication, and epilogue merging.
4. **Spilling, register allocation, and instruction selection:** untrusted heuristics suggest
   spills, rematerializations, and loop promotions that verified checkers validate before use;
   graph-coloring general-purpose and vector allocation plus ABI frame lowering emit `Kraken.X64`
   (scalar + AVX2/AVX-512) or `Kraken.AArch64` instructions.
5. **Compositional certificate linking:** [MainCertCore.lean](LeanQbe/T/MainCertCore.lean) and
   [MainCertSeg.lean](LeanQbe/T/MainCertSeg.lean) package compiled modules into kernel-checked
   `LinkedCert` and `SegChunks` artifacts that link across modules, strongly connected components
   (SCCs), and least fixed points ([MainLink.lean](LeanQbe/T/MainLink.lean),
   [LinkScc.lean](LeanQbe/T/LinkScc.lean)) without recompiling already-certified subsystems.
6. **Pure-Lean assembly and object emission:** described in
   [Verified Assemblers, Intel XED, and JIT/AOT Execution](#verified-assemblers-intel-xed-and-jitaot-execution).

### Layout Polymorphism, Binary Layouts, and Audit Files

Kraken parameterizes execution by a `Kraken.Host`: an abstract assignment of positive byte sizes to
directives and unique addresses to labels. All core compiler, SAT, Bitblast, LRAT, ARiSCA,
WebAssembly, and systems-kernel machine-code soundness theorems are **layout-polymorphic over an
arbitrary `Kraken.Host`** (requiring only that the compiled directives appear contiguously in
`Host.prog` with unique labels). Concrete in-Lean non-vacuity witnesses instantiate these theorems
on a uniform 4-byte layout (`cert.host`), while `binary_layout_{x64,arm64}!`
([BinaryLayout.lean](LeanQbe/T/BinaryLayout.lean),
[BinaryLayoutElab.lean](LeanQbe/T/BinaryLayoutElab.lean),
[MainCertBinaryHost.lean](LeanQbe/T/MainCertBinaryHost.lean)) instantiates them directly on the
ELF `.text` layout of compiled `.so` libraries.

One current exception: the `LeanLCNF` end-to-end and runtime certificates
(`lean_fn_compiled_{acyclic,loop,scc}` in [Sem/E2E.lean](LeanQbe/T/LeanLCNF/Sem/E2E.lean),
`rtC0Core_all_fnSpec*` in [LcnfC0FullCertX64.lean](LeanQbe/T/Amd64/LcnfC0FullCertX64.lean) /
[LcnfC0FullCertArm64.lean](LeanQbe/T/Arm64/LcnfC0FullCertArm64.lean), and `pilotX64_*_fnSpec` in
[LcnfC0FfiPilotCertX64.lean](LeanQbeTest/T/LcnfC0FfiPilotCertX64.lean)) are currently stated over
`cert.host` rather than an arbitrary `Kraken.Host`.

Top-level machine-code theorems live under `LeanQbe/T/{Amd64,Arm64}/`. Auditor-oriented claim
presentations with inline restated TCB definitions live under `LeanQbe/Claims/{Core,X64,Arm64}/`
([LeanQbeClaimsCore.lean](LeanQbeClaimsCore.lean), [LeanQbeClaimsX64.lean](LeanQbeClaimsX64.lean),
[LeanQbeClaimsArm64.lean](LeanQbeClaimsArm64.lean)), machine-checked against
[claims_manifest.json](docs/claims_manifest.json) by
[check_readme_claims.py](scripts/check_readme_claims.py). Files under `LeanQbeTest/T/` serve two
distinct roles: some (`CompilerAudit*`, `WorkloadsAudit*`, `LratAudit*`, `KissatPlainAudit*`,
`Bootstrap0Audit`) restate full theorem signatures directly, while others
(`KissatFidelityParamAudit*`, `BitblastPlanFidelityAudit*`, `WasmAriscaFullAudit*`,
`WasmVibesatAudit*`) are `#print axioms` audit drivers verifying that the underlying theorem files
depend only on `≤ std3`.

---

## Frontends and Interoperability

- **Extended C0 and `FrameCalc` ([Frontend/C0.lean](LeanQbe/T/Frontend/C0.lean)):** A C-like
  imperative frontend supporting `#include`, `#define`, `offsetof`, `_Static_assert`, SysV LP64
  structs and bitfields, and static PHOAS templates (`c0_fn_template!`, `#unroll` in
  [Template/Elab.lean](LeanQbe/T/Frontend/C0/Template/Elab.lean)). The C0-to-SSA elaborator is
  untrusted—C0 programs take their formal semantics from the elaborated SSA IR (there is no
  independent C99 semantics)—with proved SSA well-formedness (`TFlatFn.toFn_wf` in
  [ToFlat.lean](LeanQbe/T/Frontend/C0/ToFlat.lean)). Proofs over C0 modules use symbolic stepping
  ([C0Step.lean](LeanQbe/T/Logic/C0Step.lean)), unaligned-byte and slab-layout lemmas
  ([BytesUnaligned.lean](LeanQbe/T/Logic/BytesUnaligned.lean),
  [SlabLayout.lean](LeanQbe/T/Logic/SlabLayout.lean),
  [SlabChain.lean](LeanQbe/T/Logic/SlabChain.lean)), and the `FrameCalc` separation-logic tactic
  suite ([FrameCalc.lean](LeanQbe/T/Logic/FrameCalc.lean), [guide](docs/framecalc_guide.md)).
- **WebAssembly SFI Sandbox ([Wasm/Hub.lean](LeanQbe/T/Wasm/Hub.lean)):** Decodes, normalizes
  ([Wasm/Normalize.lean](LeanQbe/T/Wasm/Normalize.lean)), validates, and compiles freestanding
  (zero-WASI, i.e., no system-interface imports) WebAssembly modules—including bulk memory and
  mutual recursion—to x86-64 and AArch64 under strict bounds-checked memory semantics.
  `wasm_preserves_host_mem` ([Claims/Core/WasmSfi.lean](LeanQbe/Claims/Core/WasmSfi.lean);
  implementation in [Wasm/Safety.lean](LeanQbe/T/Wasm/Safety.lean),
  [Wasm/BulkSafety.lean](LeanQbe/T/Wasm/BulkSafety.lean)) proves **Software Fault Isolation (SFI)
  memory safety and host-memory preservation** at the IR `Env.semScc` level: a validated guest
  cannot corrupt host memory outside its linear-memory slice, grows memory monotonically, avoids
  out-of-bounds/UB traps, and returns cleanly. It does *not* prove functional conformance to the
  WebAssembly specification; functional behavior is tested differentially against Node.js V8
  ([run_wast_diff.py](test/wasm_spec/run_wast_diff.py), with tracked divergences in
  [xfail_baseline.json](test/wasm_spec/xfail_baseline.json)). This lets an untrusted Wasm proof
  generator or oracle execute in-process alongside a verified C0 checker.
- **Lean `LCNF` Compiler and Pure-C0 Runtime ([LeanLCNF/Hub.lean](LeanQbe/T/LeanLCNF/Hub.lean)):**
  Pairs a verified pure-C0 runtime (`rtC0CoreMod`, `80` functions, `≤ 272 B` stack bound,
  `lcnf_panic` exit, floating-point ops external;
  [LcnfC0Full.lean](LeanQbe/T/LeanLCNF/LcnfC0Full.lean)) with pure (`Sem/P`) and heap/reference-counted
  (`Sem/H`) semantics connected by Perceus reference-counting soundness (`perceus_sound` in
  [Sem/Perceus.lean](LeanQbe/T/LeanLCNF/Sem/Perceus.lean)) and SSA lowering soundness
  (`lowerModule_moduleOk` in [Sem/LowerSound4.lean](LeanQbe/T/LeanLCNF/Sem/LowerSound4.lean)) on
  the first-order fragment (`inFirstOrderFragment = true`). End-to-end compilation theorems
  (`lean_fn_compiled_{acyclic,loop,scc}`) are demonstrated on five bounded `Nat`/list/tree
  functions (`addNat`, `factAcc`, `listSum`, `treeSum`, `treeSize`), alongside a zero-axiom C0 FFI
  bridge ([LcnfC0Ffi.lean](LeanQbe/T/LeanLCNF/LcnfC0Ffi.lean)). Extraction from Lean
  (`lcnf_of_lean!`) is out-of-kernel, and compiled `LCNF`/runtime theorems currently target
  `cert.host`.
- **Bedrock2 and `Xcap` Interoperability:** Witness-checked control-flow graph recovery and
  contification from `BedrockWord` to LeanQbe's SSA IR
  ([CfgRecovery.lean](LeanQbe/T/Unified/CfgRecovery.lean),
  [CfgRecoveryProof.lean](LeanQbe/T/Unified/CfgRecoveryProof.lean),
  [CfgContify.lean](LeanQbe/T/Unified/CfgContify.lean)), plus bidirectional `FnSpec` ↔ `Xcap.cptr`
  bridges for externally verified assembly ([Xcap/Bridge.lean](LeanQbe/T/Xcap/Bridge.lean)).

---

## Verified Assemblers, Intel XED, and JIT/AOT Execution

Pure-Lean assemblers for x86-64 ([Amd64/Asm/Lower.lean](LeanQbe/T/Amd64/Asm/Lower.lean)) and
AArch64 ([Arm64/Asm/Lower.lean](LeanQbe/T/Arm64/Asm/Lower.lean)) lower Kraken directives to encoded
bytes with proved encode/decode round-trips and lowering soundness (`LowerSound`), and write ELF64
`.o` files ([Amd64/Asm/EmitElf.lean](LeanQbe/T/Amd64/Asm/EmitElf.lean),
[Arm64/Asm/EmitElf.lean](LeanQbe/T/Arm64/Asm/EmitElf.lean),
[Elf64.lean](LeanQbe/T/Asm/Elf64.lean)) and deterministic `.a` archives
([Ar.lean](LeanQbe/T/Asm/Ar.lean)).

- **`LayoutBridge`** ([Amd64/Asm/LayoutBridge.lean](LeanQbe/T/Amd64/Asm/LayoutBridge.lean),
  [Arm64/Asm/LayoutBridge.lean](LeanQbe/T/Arm64/Asm/LayoutBridge.lean)): `linkedCert_assembled_sound`
  builds the concrete assembled layout (variable-length `1..15` B on x86-64; fixed `4` B plus
  literal pool on AArch64) and lifts any closed `LinkedCert` / `LinkedCertScc` onto the emitted
  bytes without re-proving the program.
- **`JitBridge`** ([Amd64/Asm/JitBridge.lean](LeanQbe/T/Amd64/Asm/JitBridge.lean),
  [Arm64/Asm/JitBridge.lean](LeanQbe/T/Arm64/Asm/JitBridge.lean)): `JitExecSpec.eventually_returns`
  lifts a `LinkedCert` to a relocation-free `JitImage` ([JitImage.lean](LeanQbe/T/Asm/JitImage.lean))
  mapped at any non-wrapping base address, assuming documented runtime obligations (image
  integrity, read-execute mapping fidelity, non-wrapping address range, ABI setup, buffer
  disjointness, and hardware semantics).
- **Current scope and production gap:** Both bridges currently require **closed modules**
  (`ext₀ = []`, and `exits = []` on x86-64), **`loopAlign = false`** (no in-assembler alignment
  NOP insertion), and **`bindDefinedGlobalsLocally = false`**, relative to each assembler's own
  decoder (`M0DecodeRel` / `Arm64DecodeRel`). Production `bv_decide_qbe` `.o` emission
  ([emit_obj_x64.lean](bv_decide_qbe/c/emit_obj_x64.lean),
  [emit_obj_arm64.lean](bv_decide_qbe/c/emit_obj_arm64.lean)) enables `loopAlign = true` on x86-64
  and `bindDefinedGlobalsLocally = true` on both ISAs, so no byte-level bridge theorem covers those
  production `.o` bytes yet.
- **Intel XED `v2026.08.23` datafile specification:** Vendored unmodified under
  [third_party/xed-v2026.08.23/README.md](third_party/xed-v2026.08.23/README.md).
  [Xed/Spec.lean](LeanQbe/T/Examples/Xed/Spec.lean) proves parse/print round-trips for all vendored
  datafiles; [Xed/Db.lean](LeanQbe/T/Examples/Xed/Db.lean) lowers them to a decode database; and
  [Db/Semantics.lean](LeanQbe/T/Examples/Xed/Db/Semantics.lean) defines declarative decoding
  (`XedDb.Decodes`) with prefix-freedom, a sound computable decoder (`decodeOne?_sound`), and
  determinism/completeness (`decodes_deterministic`, `decodeOne?_complete`) assuming pairwise form
  disjointness (`XedDb.Wf db`). Prefix and operand spine evaluation is currently hand-written in
  `Db/Semantics.lean`. Kernel tests ([XedDbD1KernelTest.lean](LeanQbeTest/T/XedDbD1KernelTest.lean))
  verify concrete decodes and static metadata invariants (`checkDbWfStatic`) on three small
  instruction shards (full `XedDb.Wf` disjointness is not yet proved), while
  [XedDbD1Test.lean](LeanQbeTest/T/XedDbD1Test.lean) runs the decoder on the full database in IO.
  Connecting `XedDb.Decodes` to the x86-64 assembler (`XedMatchesKraken`) is in progress.

---

## Verified Applications and Experimental Tactics

### Systems Kernels and Binary LRAT Checker

Dual-arch layout-polymorphic proofs with concrete machine-code witnesses cover **ChaCha20** with an
RFC 8439 test vector ([ChaCha.lean](LeanQbe/T/Examples/ChaCha.lean)), **Curve25519** field/limb
arithmetic primitives (`mul4x4`, `addMod25519`, `subMod25519`;
[Bignum.lean](LeanQbe/T/Examples/Bignum.lean)), **Union-Find**
([UnionFind.lean](LeanQbe/T/Examples/UnionFind.lean)), and an untrusted-bytes DIMACS plus binary
Linear Resolution Asymmetric Tautology (**LRAT**) proof checker (`lrat_check_bytes` in
[LratBytes.lean](LeanQbe/T/Examples/LratBytes.lean), with a parser-free `ValidDimacsCnf` corollary
and concrete accepting and rejecting witnesses in
[LratAuditX64.lean](LeanQbeTest/T/LratAuditX64.lean) and
[LratAuditArm64.lean](LeanQbeTest/T/LratAuditArm64.lean)).

### Verified SAT Solvers (Kissat 4.0.4, `KissatPlain`, and `ExportCnf`)

| Solver | Entry Point | Scope Proved (`≤ std3`) | Machine-Code Artifacts |
| :--- | :--- | :--- | :--- |
| **Kissat 4.0.4 (`KissatFidelity`)** | `kissat_solve_bytes` (`421` C0 fns) | **UNSAT soundness** (`ret = 20 → ∃ cnf, parseDimacs bytes = some cnf ∧ cnf.Unsat`), framing (`XPost := False`), concrete accepting UNSAT non-vacuity (`ret = 20`). SAT models are checked at runtime ([kissat_verify.h](test/kissat/kissat_verify.h)). | Layout-polymorphic dual-arch theorems in [Amd64/KissatFidelity.lean](LeanQbe/T/Amd64/KissatFidelity.lean) (`1,784 B` stack) and [Arm64/KissatFidelity.lean](LeanQbe/T/Arm64/KissatFidelity.lean) (`1,520 B` stack), backed by segmented `LinkedCert`s in `Kissat/Build/{Amd64,Arm64}/Full.lean`. |
| **Minimal CDCL (`KissatPlain`)** | `kissat_solve_bytes` | **Dual SAT + UNSAT soundness** (`ret = 20 → Unsat`, `ret = 10 → ∃ α, Sat α`) for a minimal conflict-driven clause learning (CDCL) solver, framing, and concrete accepting SAT and UNSAT non-vacuity. | Dual-arch `LinkedCert`s (`≤ 2,048 B` stack) restated in [KissatPlainAuditX64.lean](LeanQbeTest/T/KissatPlainAuditX64.lean) and [KissatPlainAuditArm64.lean](LeanQbeTest/T/KissatPlainAuditArm64.lean). |
| **Simplified-CNF Exporter (`ExportCnf`)** | `kissat_simplify_export_bytes` (`12` C0 fns, `4` Kissat externs) | Parseable DIMACS output, **UNSAT preservation** (`cnfOut.Unsat → F0.Unsat`, not equisatisfiability), and `Mem 64` non-vacuity. | IR-level `ModuleOk` + WP proofs ([ExportCnfEntry.lean](LeanQbe/T/Examples/Kissat/ExportCnfEntry.lean), [ExportCnfEntryProof.lean](LeanQbe/T/Examples/Kissat/ExportCnfEntryProof.lean)); not yet linked into a closed `LinkedCert`. |

#### Compiler Performance: Kissat 4.0.4 vs. `clang -O3` / `clang++ -O3`

To assess how a verified optimizing backend compares against a production C/C++ compiler, we
benchmark four statically linked Clang 21 (`-O3`) and `LeanQbe.T` pipelines across the
**`76,239`-CNF** archive (`15 s` timeout, commit `e618f7d0`, zero within- or cross-ISA
disagreements, zero search-conflict differences across the three C0-derived builds): **Upstream C**
(original C Kissat 4.0.4 via `clang -O3`), **Extracted C0** (our C0 source extracted to C99 with
`-fwrapv -fno-strict-aliasing` via `clang -O3`), **Lowered IR** (the exact lowered `LeanQbe.T` IR
printed to C++20 via `clang++ -O3`, isolating backend codegen from frontend/IR effects), and
**`LeanQbe.T`** (our verified backend). Standalone CLI benchmark binaries are built with
`--allow-uncertified` and do not yet carry a standalone emission-equality proof tying CLI output to
`fullCert` (unlike `kbCert` below).

![Verified Kissat Dual-Architecture 4-Way Survival Curves — Full Archive (N = 76,239)](img/kissat_dual_arch_survival_76239.svg)

| Architecture (`N = 76,239`, `@15 s`) | Pipeline | Solved (`%`) | SAT / UNSAT | PAR-2 | vs. Lowered IR (`W-GM / W-AM`) | vs. Extracted C0 (`W-GM / W-AM`) | vs. Upstream C (`W-GM / W-AM`) | Solver `.text` |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **x86-64** (AMD EPYC Zen 5) | Upstream C (`clang -O3`) | `63,335` (`83.07%`) | `55,927 / 7,408` | `5.403 s` | — | — | `1.0000× W-GM / 1.0000× W-AM` | — |
| | Extracted C0 (`clang -O3`) | `63,117` (`82.79%`) | `55,775 / 7,342` | `5.474 s` | `0.9736× W-GM / 0.9668× W-AM` | `1.0000× W-GM / 1.0000× W-AM` | `0.9968× W-GM / 1.0584× W-AM` | `329.1 KB` |
| | Lowered IR (`clang++ -O3`) | `63,065` (`82.72%`) | `55,743 / 7,322` | `5.495 s` | `1.0000× W-GM / 1.0000× W-AM` | `1.0272× W-GM / 1.0344× W-AM` | `1.0235× W-GM / 1.0864× W-AM` | `279.8 KB` |
| | **`LeanQbe.T`** | `63,067` (`82.72%`) | `55,742 / 7,325` | `5.496 s` | `1.0049× W-GM / 1.0041× W-AM` | `1.0323× W-GM / 1.0389× W-AM` | `1.0287× W-GM / 1.0933× W-AM` | `359.3 KB` |
| **AArch64** (Arm Neoverse-V2) | Upstream C (`clang -O3`) | `62,921` (`82.53%`) | `55,654 / 7,267` | `5.537 s` | — | — | `1.0000× W-GM / 1.0000× W-AM` | — |
| | Extracted C0 (`clang -O3`) | `62,974` (`82.60%`) | `55,691 / 7,283` | `5.521 s` | `0.9647× W-GM / 0.9138× W-AM` | `1.0000× W-GM / 1.0000× W-AM` | `0.9731× W-GM / 0.9929× W-AM` | `329.8 KB` |
| | Lowered IR (`clang++ -O3`) | `62,791` (`82.36%`) | `55,561 / 7,230` | `5.585 s` | `1.0000× W-GM / 1.0000× W-AM` | `1.0366× W-GM / 1.0944× W-AM` | `1.0073× W-GM / 1.0608× W-AM` | `238.1 KB` |
| | **`LeanQbe.T`** | `62,888` (`82.49%`) | `55,635 / 7,253` | `5.551 s` | `0.9852× W-GM / 0.9550× W-AM` | `1.0213× W-GM / 1.0446× W-AM` | `0.9935× W-GM / 1.0309× W-AM` | `313.8 KB` |

*Metrics: **PAR-2** scores timeouts at twice the limit (`30 s`); **W-GM** is the geometric mean of
per-instance wall-time ratios on commonly solved instances (`20 ms` floor); **W-AM** is the total
wall-time ratio (lower is faster). Raw data lives on `refs/heads/artifacts` under `bench/results/`
([plot_dual_arch_survival.py](bench/kissat/plot_dual_arch_survival.py),
[run_4way_stage1.py](bench/kissat/run_4way_stage1.py)); the companion `1,207`-CNF `@30 s` plot is
at [kissat_dual_arch_survival.svg](img/kissat_dual_arch_survival.svg).*

On identical lowered IR, `LeanQbe.T` is faster than `clang++ -O3` on Arm Neoverse-V2
(`0.9852× W-GM / 0.9550× W-AM`, `+97` solved) and within `0.5%` on AMD EPYC Zen 5
(`1.0049× W-GM / 1.0041× W-AM`). Relative to upstream C (`clang -O3`), `LeanQbe.T` runs at
`0.9935× W-GM / 1.0309× W-AM` on Arm Neoverse-V2 and `1.0287× W-GM / 1.0933× W-AM` on AMD EPYC
Zen 5; slowdowns on harder non-SATLIB instances (`1.0766× W-GM / 1.1122× W-AM` x86-64,
`1.0368× W-GM / 1.0426× W-AM` Arm Neoverse-V2) come mainly from bounded variable addition on large
formulas and inner-loop propagation spills on x86-64.

### Verified Bitblaster and Experimental `bv_decide_qbe`

[Bitblast/Src/Full.lean](LeanQbe/T/Examples/Bitblast/Src/Full.lean) and
[Bitblast/Proofs/Full.lean](LeanQbe/T/Examples/Bitblast/Proofs/Full.lean) verify a `64`-function C0
bitblaster (`bv_solve_bytes`) against Lean's `Std.Tactic.BVDecide.BVLogicalExpr.Unsat` (`≤ std3`),
with an in-Lean interpreter bridge in [BvDecideBridge.lean](LeanQbe/T/Examples/BvDecideBridge.lean).
Two modular dual-arch certificates compose it without recompiling Kissat or ARiSCA:

- **`kbCert` (`Kissat + Bitblast`, `485` functions = `421` Kissat + `64` Bitblast) — end-to-end UNSAT verified:**
  [Amd64/BitblastPlanFidelity.lean](LeanQbe/T/Amd64/BitblastPlanFidelity.lean) and
  [Arm64/BitblastPlanFidelity.lean](LeanQbe/T/Arm64/BitblastPlanFidelity.lean) prove
  layout-polymorphic UNSAT soundness (`kb_x64_unsat_of_host` / `kb_arm64_unsat_of_host`,
  `≤ 2,048 B` stack), kernel-checked emission equality (`kb_x64_emit_eq` / `kb_arm64_emit_eq`), and
  unconditional accepting non-vacuity (`kb_x64_nv_unsat_run` / `kb_arm64_nv_unsat_run`).
  [so_layout_audit.sh](bv_decide_qbe/scripts/so_layout_audit.sh) instantiates
  `binary_layout_{x64,arm64}!` on `libkissat_qbe.so` and cross-checks `.text` against `llvm-mc`.
- **`baCert` (`Bitblast + ARiSCA`, `114` functions) — IR/WP proofs landed; dual-arch machine-code linking in progress:**
  [ArtSolver.lean](LeanQbe/T/Examples/Bitblast/Src/ArtSolver.lean) consolidates the front door onto
  `4` C0 functions (`bv_solve_bytes_arisca` + `3` helpers) in `baHostMod` (`114` functions +
  `wasmGuestExtern`), with `FrameCalc` WP proofs (`Proofs.ArtSolver.cert` in
  [Proofs/ArtSolver.lean](LeanQbe/T/Examples/Bitblast/Proofs/ArtSolver.lean), `baHostMod_ok`,
  target-generic `linked_certScc_bv_arisca_fnSpec`, and concrete `bv_solve_bytes_arisca_nv` in
  [Proofs/AriscaFull.lean](LeanQbe/T/Examples/Bitblast/Proofs/AriscaFull.lean)). Existing
  dual-arch `baCert` modules ([Amd64/BitblastAriscaCert.lean](LeanQbe/T/Amd64/BitblastAriscaCert.lean),
  [Arm64/BitblastAriscaCert.lean](LeanQbe/T/Arm64/BitblastAriscaCert.lean)) still link the legacy
  `6`-function bridge (`compilation_only` in [claims_manifest.json](docs/claims_manifest.json));
  re-targeting `baCert` onto `baHostMod` for closed dual-arch machine-code soundness is in progress.

**Experimental `bv_decide_qbe` tactic:** The Lake package under `bv_decide_qbe/`
([BvDecideQbePlugin.lean](bv_decide_qbe/BvDecideQbePlugin.lean)) runs `bv_solve_bytes` + Kissat
in-process (plus a zero-new-trust `bv_cut_qbe` helper), with `upstream` and `enhanced` presets
(nested `*` associativity-commutativity normalization in
[AC.lean](bv_decide_qbe/BvDecideQbe/Normalize/AC.lean) and batched uninterpreted-function / array
refinement in [Cegar.lean](bv_decide_qbe/BvDecideQbe/Cegar.lean)). Across the `59` applicable
upstream Lean 4 `bv_decide` tests
([run_upstream_suite.py](bv_decide_qbe/scripts/run_upstream_suite.py)), it passes **`59/59`** in
both presets (`0.881× W-GM / 0.914× W-AM` in `upstream`, `0.894× W-GM / 0.882× W-AM` in `enhanced`
vs. upstream `bv_decide`).

- **Toolchain and execution modes:** Solver objects are written by `EmitElf`, archived by
  [Ar.lean](LeanQbe/T/Asm/Ar.lean), and linked by Lean's bundled toolchain—no host `cc`, GNU `as`,
  or host `ar` is used, and no `.s` files are produced. FFI bindings are header-free
  `@[extern c inline]` stubs compiled by Lean's bundled `clang`
  ([FFI.lean](bv_decide_qbe/BvDecideQbe/FFI.lean),
  [AriscaFFI.lean](bv_decide_qbe/BvDecideQbe/AriscaFFI.lean),
  [JitRaw.lean](bv_decide_qbe/BvDecideQbe/JitRaw.lean)); there are no C FFI shim files in
  `bv_decide_qbe/c/`. Alongside the default linked `.aot` backend, an opt-in `.jit` backend maps a
  relocation-free solver object into a write-xor-execute (W^X) region and matches `.aot` on parity
  tests ([JitE2ETest.lean](bv_decide_qbe/BvDecideQbeTest/JitE2ETest.lean)); live JIT execution is
  tested on x86-64 Linux, while AArch64 Linux and macOS paths compile and were source-reviewed.
- **Trust boundary:** The Lean kernel does not re-run the solver. On UNSAT,
  [Prover.lean](bv_decide_qbe/BvDecideQbe/Prover.lean) mints a per-goal axiom
  (`_leanqbe.bv_solve.ax`) asserting the UNSAT conclusion directly rather than an
  execution-observation axiom composed in the kernel with `kb_{x64,arm64}_unsat_of_host` or
  `JitBridge` (zero axioms on SAT). Byte packing is kernel-proved in
  [FFIProof.lean](bv_decide_qbe/BvDecideQbe/FFIProof.lean). The opt-in `.jit` loader in `FFI.lean`
  resolves `kissat_solver.o` strictly beside the loaded `libkissat_qbe` library and checks
  relocation-free ELF64 structure and `.text` parity against `libkissat_qbe.so` on Linux before
  mapping RX, but still executes `loopAlign = true` (x86-64) / `bindDefinedGlobalsLocally = true`
  production bytes outside `JitBridge`.

### ARiSCA Algebraic Checker, Wasm Sandboxing, and Vibesat

- **Standalone ARiSCA checker (`45` C0 functions):**
  [ArtCore.lean](LeanQbe/T/Examples/Arisca/ArtCore.lean),
  [ArtSound.lean](LeanQbe/T/Examples/Arisca/ArtSound.lean), and
  [ArtSoundB.lean](LeanQbe/T/Examples/Arisca/ArtSoundB.lean) verify an Algebraic Rewriting Trace
  (ART v1/v1.5) checker for unsigned/signed multipliers and `w`-bit And-Inverter Graph (AIGER)
  miters (`1 ≤ w ≤ 128`). [Amd64/Arisca.lean](LeanQbe/T/Amd64/Arisca.lean) and
  [Arm64/Arisca.lean](LeanQbe/T/Arm64/Arisca.lean) prove layout-polymorphic dual-arch soundness
  (`check_bytes_x64_correct` / `check_bytes_arm64_correct`, `704 B` x86-64 / `672 B` AArch64
  stack). Machine-code non-vacuity (`x64_nonvacuous` / `arm64_nonvacuous`) currently exercises a
  rejecting input (`[0, 0, 0, 0]`), proving precondition satisfiability and termination rather than
  an unconditional accepting (`20`) machine-code run (`ArtSound.checkArt_sound` is proved in
  kernel).
- **Wasm-sandboxed proof generation (`AriscaCertWasmFull`):**
  [Amd64/AriscaCertWasmFull.lean](LeanQbe/T/Amd64/AriscaCertWasmFull.lean) and
  [Arm64/AriscaCertWasmFull.lean](LeanQbe/T/Arm64/AriscaCertWasmFull.lean) relink the frozen
  `45`-function checker with `2` host wrappers into **`47`-function host-only `LinkedCert`s**
  (`ariscaX64WasmFullCert` / `ariscaArm64WasmFullCert`, `≤ 32,768 B` stack), with **parametric**
  machine-code theorems (`ariscaX64WasmFull_bytes_eventually` /
  `ariscaArm64WasmFull_bytes_eventually`) covering any acyclic `T/Wasm/`-compiled guest with stack
  bound `≤ 30,720 B`. The concrete freestanding C++20 certificate generator (`arisca_certgen_cpp`,
  [build_wasm.py](LeanQbe/T/Examples/Arisca/WasmGuestFull/build_wasm.py)) is checked via `#eval`
  compile guards ([WasmAriscaFullCompileGuardX64.lean](LeanQbeTest/T/WasmAriscaFullCompileGuardX64.lean),
  [WasmAriscaFullCompileGuardArm64.lean](LeanQbeTest/T/WasmAriscaFullCompileGuardArm64.lean))
  rather than materialized inside a kernel `LinkedCert`.

  On the `619`-circuit `64×64` `Multiplier-Benchmark` suite (`310` unsigned, `309` signed; AMD EPYC
  Zen 5, `10,000 s` two-tier protocol matching the ARiSCA paper's `10^4 s` timeout, `128 GiB`
  `RLIMIT_AS` for upstream Rust vs. `3,968 MiB` Wasm32 cap + `8,192 MiB` C0 checker work buffer;
  `0` C0 rejections and `0` host OOMs):

  | Configuration (`@ 10,000 s`) | Solved (`U / S`) | `PAR-2` | `bp16-*` | C0 Verified | vs. Paper-Exact Wall (`W-GM / W-AM`) |
  | :--- | :---: | :---: | :---: | :---: | :---: |
  | Upstream Rust HEAD (`ba259cd`, `9`T, `128 GiB`) | `576/619` (`288 / 288`) | `1,419.67 s` | `0/36` | `0` | — |
  | Upstream Rust paper-exact (`-e adder`, `7`T, `128 GiB`) | `583/619` (`292 / 291`) | `1,206.53 s` | `1/36` | `0` | `1.000× W-GM / 1.000× W-AM` |
  | **LeanQbe Wasm32-SFI + C0** (`1`T `.checked`, `3,968 MiB`) | **`586/619`** (`293 / 293`) | `1,095.25 s` | `22/36` | **`586/586` (`100%`)** | **`7.350× W-GM / 1.179× W-AM`** (`n = 564`) |
  | **LeanQbe Native C++20 + C0** (`1`T) | **`594/619`** (`297 / 297`) | **`862.49 s`** | **`24/36`** | **`594/594` (`100%`)** | **`9.465× W-GM / 0.748× W-AM`*** (`n = 570`) |

  *\* `0.748× W-AM` on `n = 570` reflects `6` newly solved `bp8` instances (`1,840–3,733 s` in
  `1`-thread sequential fallback vs. `7`-thread parallel `Worker4`); in total CPU-seconds,
  `Native + C0` uses `51.670× W-GM / 3.809× W-AM` less CPU time (`40.337× W-GM / 5.805× W-AM` for
  `Wasm32 + C0`). At `300 s`, `Wasm32 + C0` solves `574/619` (`8.046× W-GM / 1.733× W-AM`) and
  `Native + C0` solves `582/619` (`10.319× W-GM / 1.950× W-AM`) vs. `565/619` for upstream HEAD;
  same-host strict `.checked` Wasm-SFI end-to-end overhead vs. `Native + C0` is `1.353× W-GM /
  1.323× W-AM` (`n = 586`). A subsequent guest parity and Wasm32 compaction update (`fc15debf`) is
  currently completing its `10,000 s` full re-run—already reaching `598/619` at `1,200 s` under
  Wasm32's `4 GiB` ceiling, leaving at most `14–18` `64×64` multipliers above the Wasm32 memory cap.*

- **Experimental `arisca_wasm_decide` tactic:**
  [WasmAriscaPilotTactic.lean](LeanQbeTest/T/WasmAriscaPilotTactic.lean) pairs `BVExpr` DAG
  reflection and verified bitblasting
  ([WasmAriscaBVCore.lean](LeanQbeTest/T/WasmAriscaBVCore.lean),
  [WasmAriscaBVBlast.lean](LeanQbeTest/T/WasmAriscaBVBlast.lean)) with in-process Wasm-ARiSCA
  execution ([WasmAriscaBVFfi.lean](LeanQbeTest/T/WasmAriscaBVFfi.lean)). On an `80`-problem
  algebraic bitvector benchmark ([WasmAriscaBenchTest.lean](LeanQbeTest/T/WasmAriscaBenchTest.lean),
  [run_wasm_tactic_bench.py](bench/arisca/run_wasm_tactic_bench.py)), it solves `80/80` vs. `56/80`
  for `bv_decide` (`PAR-2 1.36 s` vs. `7.86 s` at `12 s` timeout; `0.626× W-GM / 0.318× W-AM`
  all-winsorized), including all `24/24` wide multiplier/multiply-accumulate problems unsolved by
  `bv_decide`. *Trust boundary:* mints a per-goal conclusion axiom (`_leanqbe.arisca_wasm.*`) and
  invokes `python3` and host `cc` at tactic time via
  [WasmAriscaFullFfi.c](LeanQbeTest/T/WasmAriscaFullFfi.c) (building in a `0700` per-user cache
  under `$XDG_CACHE_HOME/leanqbe/arisca_wasm_full` or `~/.cache/leanqbe/arisca_wasm_full`).
- **Vibesat GF(2) and Wasm `XorGauss`:**
  [Vibesat/Proof/XorF2.lean](LeanQbe/T/Examples/Vibesat/Proof/XorF2.lean) proves pure-Lean GF(2)
  packed `u64`-row elimination (`≤ std3`),
  [WasmVibesatPilotTest.lean](LeanQbeTest/T/WasmVibesatPilotTest.lean) proves Wasm SFI safety
  (`valid_wasm_semScc`) for the zero-WASI `XorGauss` guest, and
  [Vibesat/Proof/Full.lean](LeanQbe/T/Examples/Vibesat/Proof/Full.lean) /
  [Claims/Core/VibesatGf2.lean](LeanQbe/Claims/Core/VibesatGf2.lean) prove `436`-function host C0
  `ModuleOk` (`vibesatHostModule_ok`), IR UNSAT soundness (`vibesat_solve_bytes_unsat`), and
  concrete `Mem 64` non-vacuity (`vibesat_unsat_nv`) across
  [Vibesat/Src/XorGaussWasm.lean](LeanQbe/T/Examples/Vibesat/Src/XorGaussWasm.lean) and
  [Vibesat/Src/Search.lean](LeanQbe/T/Examples/Vibesat/Src/Search.lean). Dual-arch machine-code
  certificates ([Claims/X64/Vibesat.lean](LeanQbe/Claims/X64/Vibesat.lean) /
  [Vibesat/Link/Amd64.lean](LeanQbe/T/Examples/Vibesat/Link/Amd64.lean), `1,768 B` host +
  `≤ 1,048 B` guest; [Claims/Arm64/Vibesat.lean](LeanQbe/Claims/Arm64/Vibesat.lean) /
  [Vibesat/Link/Arm64.lean](LeanQbe/T/Examples/Vibesat/Link/Arm64.lean), `1,536 B` host +
  `≤ 864 B` guest) establish arbitrary-`Host` `FnSpec` composition
  (`vibesat_{x64,arm64}_linked{_certScc,}_fnSpec`) and closed `vibesatClosedHost` UNSAT soundness
  with concrete accepting `20#64` witnesses (`vibesat_{x64,arm64}_solve_bytes_unsat`,
  `vibesat_{x64,arm64}_run_unsat`) parametric over any validated acyclic `T/Wasm/` guest within
  the stack bound. In benchmarks, the isolated Wasm kernel runs at `2.41× W-GM` (x86-64) /
  `2.04× W-GM` (Arm Neoverse-V2) of native C++ and gives a `143× W-AM` end-to-end speedup on
  XOR-heavy CNF benchmarks over Kissat alone.

### Combinational Equivalence Checking (`Cec/`)

[Cec/Src/Module.lean](LeanQbe/T/Examples/Cec/Src/Module.lean) implements a zero-LRAT
Combinational Equivalence Checker (`CEC2`/`CEH2`) built over Kitten and Kissat (`cecCoreModule`,
`35` C0 functions with `12` externs linking `Bitblast.Src.{Aig,Tseitin}` and `Kissat.Src`), paired
with a pure executable model ([Cec/Model/Checker.lean](LeanQbe/T/Examples/Cec/Model/Checker.lean))
and interpreter/model tests ([CecModelTest.lean](LeanQbeTest/T/CecModelTest.lean),
[CecSrcTest.lean](LeanQbeTest/T/CecSrcTest.lean)). All `35/35` C0 functions are WP-proved under
`FrameCalc` across `Header` (`6`), `AigStrash` (`4`), `ConeSat` (`13`), and `Driver` (`12`)
([Proofs/Header.lean](LeanQbe/T/Examples/Cec/Proofs/Header.lean),
[Proofs/AigStrash.lean](LeanQbe/T/Examples/Cec/Proofs/AigStrash.lean),
[Proofs/ConeSat.lean](LeanQbe/T/Examples/Cec/Proofs/ConeSat.lean),
[Proofs/Driver.lean](LeanQbe/T/Examples/Cec/Proofs/Driver.lean)); closed module-level linking,
ARiSCA cut-cone hybrid mode, and dual-arch machine-code certificates are in progress.

---

## Trusted Computing Base and Known Boundaries

- **Proved inside Lean's kernel (`≤ std3`):** C0 SSA well-formedness, WP proofs (`ModuleOk`), SSA
  optimization, legalization, spilling, register allocation, instruction selection, pure-Lean
  assembly round-trips and `LayoutBridge`/`JitBridge` (under the constraints above), compositional
  linking, Wasm SFI host-memory isolation, and machine-code soundness for the systems kernels,
  LRAT, `KissatPlain`, `KissatFidelity` (UNSAT), `kbCert` (Bitblast + Kissat UNSAT), standalone
  ARiSCA, and parametric Wasm-ARiSCA and Wasm-Vibesat hosts.
- **Kraken ISA semantics:** `Kraken.X64` and `Kraken.AArch64` are hand-written models outside the
  kernel, differentially tested by [test/kraken_isa/run.sh](test/kraken_isa/run.sh)
  ([README](test/kraken_isa/README.md)) against native x86-64 hardware, `qemu-aarch64`, Intel
  manual probes, AST print/parse round-trips, and GNU `as` vs. `llvm-mc` encoding parity.
  Differential testing is not a formal proof against Intel or Arm architectural specifications.
- **Unverified components and open gaps:**
  - *Frontends & format specs:* the C0-to-SSA elaborator, out-of-kernel `LCNF` extraction
    (`lcnf_of_lean!`, external floats, unmodeled `lcnf_panic`), and input parsers (`parseDimacs`,
    `parseAig`, `BVProg.parse`).
  - *Assembly, linking, & OS:* on `.s` paths, assembly printing and the host assembler; on
    `--emit=obj` / `bv_decide_qbe`, each assembler's own decoder as reference, relocation
    resolution, and the production-flag gap (`loopAlign = true` on x86-64,
    `bindDefinedGlobalsLocally = true`) vs. `LayoutBridge`/`JitBridge`; in all cases, the linker,
    OS loader, and flat `Mem 64` vs. virtual memory, signals, and stack limits (proved stack
    bounds: `1,784 B`/`1,520 B` Kissat 4.0.4, `704 B`/`672 B` ARiSCA checker, `≤ 2,048 B` `kbCert`,
    `≤ 272 B` `LCNF` runtime).
  - *Wrappers & experimental tactics:* [kissat_cli.c](bench/kissat/kissat_cli.c), runtime SAT
    checking for full-fidelity Kissat ([kissat_verify.h](test/kissat/kissat_verify.h)), uncertified
    CLI flags, `bv_decide_qbe`'s inline-C FFI stubs, per-goal conclusion axiom, and `.jit` loader
    obligations, and `arisca_wasm_decide`'s per-goal conclusion axiom and tactic-time C build.

---

## Work in Progress

- **Stage-0 Bootstrapping (`LeanQbeBootstrap0`):**
  [Mod0.lean](LeanQbe/T/Bootstrap0/Mod0.lean), [Cert.lean](LeanQbe/T/Bootstrap0/Cert.lean), and
  [Sound0.lean](LeanQbe/T/Bootstrap0/Sound0.lean) compile a Lean-extracted Stage-0 compiler into a
  syntactic SysV x86-64 `LinkedCert` (`≤ 1,136 B` stack, linked with `rtC0CoreCert`), with
  separate scalar soundness and codec checks in
  [Bootstrap0Audit.lean](LeanQbeBootstrap0Test/Bootstrap0Audit.lean). Extraction is out-of-kernel and
  no self-hosted semantic fixpoint is proved.
- **Clean-Slate Table-Driven Assemblers, Intel XED, and Portable JIT:** Proving full `XedDb.Wf`
  disjointness and connecting `XedDb.Decodes` to `LayoutBridge` / `JitBridge` and `Kraken.X64`
  (`XedMatchesKraken`); alongside ongoing work on minimal table-driven assemblers—x86-64 backed
  verbatim by Intel XED and AArch64 backed by Arm's `ISA_A64_xml`—and a portable zero-dependency
  native execution boundary with WP-gated observation axioms (Linux x86-64/AArch64; macOS
  currently unsupported).
- **Per-Function `FrameCalc` Cutover (`1,138` vs. `465`):** Bitblast, ARiSCA, LeanLCNF C0 Runtime,
  `LratBytes`, and `Cec` are cut over to per-function `FrameCalc` `Spec/`/`Proofs/` modules
  (`1,138` `Spec/`/`Proofs/` modules vs. `465` remaining legacy/compatibility modules tracked by
  [c0_layout.py](scripts/c0_layout.py)), with active C0 migration remaining in Kissat and Vibesat.
- **Pending Machine-Code Links (`baCert` and `Cec/`):** Dual-arch `LinkedCert` migration for
  `baHostMod` (`4`-function `ArtSolver` + `bv_solve_bytes_arisca`) onto `baCert`, and closed
  `Kissat + Bitblast + Cec` module linking, ARiSCA cut-cone hybrid mode (`CutArtOracle`), and
  dual-arch machine-code certificates for `Cec/`.

---

## Building, Testing, and Contributor Workflow

Use [scripts/build_bounded.sh](scripts/build_bounded.sh) for Lean builds (runs `lake build --wfail`
under a `systemd` memory-capped cgroup; umbrella builds require `--allow-broad`).

```bash
# Fast preflight: whitespace, ISA import firewall, hub sync, changed-.lean hygiene
bash scripts/preflight.sh

# Build a specific audit target or the architecture-independent core library
scripts/build_bounded.sh -j 1 -m 18G -t 600 -- LeanQbeTest.T.CompilerAuditSpec
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- LeanQbeCore

# Build native CLI drivers and emit assembly or ELF64 relocatable objects
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- leanqbe leanqbe-arm64
.lake/build/bin/leanqbe --list
.lake/build/bin/leanqbe --emit=obj -o /tmp/uf.o uf_bench
.lake/build/bin/leanqbe-arm64 --emit=obj -o /tmp/uf_arm64.o uf_bench

# Build native Kissat binaries (also supports --arch arm64)
timeout 600 bash bench/kissat/build_solver.sh --module Plain
timeout 600 bash bench/kissat/build_solver.sh --module KissatFidelity --allow-uncertified

# Full or auto-scoped verification gate (builds, axiom audit, headlines, differential tests)
timeout 3600 bash scripts/check.sh
timeout 120 env CHECK_SCOPE=auto CHECK_BASE=HEAD~1 bash scripts/check.sh
```

**Repository hygiene** ([scripts/preflight.sh](scripts/preflight.sh),
[scripts/check.sh](scripts/check.sh)):
- Verified `.olean` theorems must stay `≤ std3` (`!isUnsafe`), with no `sorry`, non-meta `axiom`,
  `@[implemented_by]`, `@[extern]`, or native reflection tactics.
- Generic `LeanQbe/T/` must never import `Kraken.X64` or `Kraken.AArch64`, and
  [LeanQbeAmd64.lean](LeanQbeAmd64.lean) / [LeanQbeArm64.lean](LeanQbeArm64.lean) must remain
  disjoint (`scripts/check_firewall.py --require-isa`). Run
  `python3 -B scripts/sync_hubs.py --root .` after adding or removing `LeanQbe/T/` modules.
- No `import all`; keep `.lean` files under `2,500` lines and `≤ 100` columns; run tests under an
  explicit `timeout`.

---

## Repository and Audit Map

| Area | Primary Sources & Top-Level Theorems | Audits & Key Test Suites |
| :--- | :--- | :--- |
| **Kraken ISA Base** | `Kraken/` ([README.md](README.md)) | [test/kraken_isa/run.sh](test/kraken_isa/run.sh), [KrakenIsaRoundTripX64Test.lean](LeanQbeTest/T/KrakenIsaRoundTripX64Test.lean), [KrakenIsaRoundTripArm64Test.lean](LeanQbeTest/T/KrakenIsaRoundTripArm64Test.lean) |
| **Compiler Core & Linking** | [Main.lean](LeanQbe/T/Main.lean), [MainFlatLemmas.lean](LeanQbe/T/MainFlatLemmas.lean), [MainCertCore.lean](LeanQbe/T/MainCertCore.lean), [MainCertSeg.lean](LeanQbe/T/MainCertSeg.lean), [LinkScc.lean](LeanQbe/T/LinkScc.lean), [BinaryLayout.lean](LeanQbe/T/BinaryLayout.lean) | Restated: [CompilerAuditSpec.lean](LeanQbeTest/T/CompilerAuditSpec.lean), [CompilerAuditX64.lean](LeanQbeTest/T/CompilerAuditX64.lean), [CompilerAuditArm64.lean](LeanQbeTest/T/CompilerAuditArm64.lean); [test/run.sh](test/run.sh), [test/arm64/run.sh](test/arm64/run.sh), [test/binary_layout/run.sh](test/binary_layout/run.sh) |
| **Assemblers, ELF, & JIT** | [Amd64/Asm/LayoutBridge.lean](LeanQbe/T/Amd64/Asm/LayoutBridge.lean), [Arm64/Asm/LayoutBridge.lean](LeanQbe/T/Arm64/Asm/LayoutBridge.lean), [Amd64/Asm/JitBridge.lean](LeanQbe/T/Amd64/Asm/JitBridge.lean), [Arm64/Asm/JitBridge.lean](LeanQbe/T/Arm64/Asm/JitBridge.lean), [Elf64.lean](LeanQbe/T/Asm/Elf64.lean), [Ar.lean](LeanQbe/T/Asm/Ar.lean), [JitImage.lean](LeanQbe/T/Asm/JitImage.lean) | [Amd64LayoutBridgeTest.lean](LeanQbeTest/T/Amd64LayoutBridgeTest.lean), [Arm64LayoutBridgeTest.lean](LeanQbeTest/T/Arm64LayoutBridgeTest.lean), [JitBridgeX64Test.lean](LeanQbeTest/T/JitBridgeX64Test.lean), [JitBridgeArm64Test.lean](LeanQbeTest/T/JitBridgeArm64Test.lean), [ObjEmitDiffTest.lean](LeanQbeTest/T/ObjEmitDiffTest.lean) |
| **Intel XED `v2026.08.23`** | [Xed/Spec.lean](LeanQbe/T/Examples/Xed/Spec.lean), [Xed/Db.lean](LeanQbe/T/Examples/Xed/Db.lean), [Db/Semantics.lean](LeanQbe/T/Examples/Xed/Db/Semantics.lean), `third_party/xed-v2026.08.23/` | [XedSpecD0Test.lean](LeanQbeTest/T/XedSpecD0Test.lean), [XedDbD1KernelTest.lean](LeanQbeTest/T/XedDbD1KernelTest.lean), [XedDbD1Test.lean](LeanQbeTest/T/XedDbD1Test.lean) |
| **C0 Frontend & `FrameCalc`** | [Frontend/C0.lean](LeanQbe/T/Frontend/C0.lean), [ToFlat.lean](LeanQbe/T/Frontend/C0/ToFlat.lean), [C0Step.lean](LeanQbe/T/Logic/C0Step.lean), [FrameCalc.lean](LeanQbe/T/Logic/FrameCalc.lean), [Template/Elab.lean](LeanQbe/T/Frontend/C0/Template/Elab.lean) | [C0LogicAudit.lean](LeanQbeTest/T/C0LogicAudit.lean), [C0ProtoLayoutBytesTest.lean](LeanQbeTest/T/C0ProtoLayoutBytesTest.lean), [test/c0/run.sh](test/c0/run.sh), [test/cpp/run.sh](test/cpp/run.sh) |
| **WebAssembly SFI** | [Wasm/Safety.lean](LeanQbe/T/Wasm/Safety.lean), [Wasm/BulkSafety.lean](LeanQbe/T/Wasm/BulkSafety.lean), [Wasm/Normalize.lean](LeanQbe/T/Wasm/Normalize.lean) | [WasmAuditSpec.lean](LeanQbeTest/T/WasmAuditSpec.lean), [WasmAuditX64.lean](LeanQbeTest/T/WasmAuditX64.lean), [WasmAuditArm64.lean](LeanQbeTest/T/WasmAuditArm64.lean), [run_wast_diff.py](test/wasm_spec/run_wast_diff.py) |
| **Lean `LCNF` & C0 Runtime** | [LcnfC0Full.lean](LeanQbe/T/LeanLCNF/LcnfC0Full.lean), [Sem/Perceus.lean](LeanQbe/T/LeanLCNF/Sem/Perceus.lean), [Sem/E2E.lean](LeanQbe/T/LeanLCNF/Sem/E2E.lean), [LcnfC0Ffi.lean](LeanQbe/T/LeanLCNF/LcnfC0Ffi.lean) | [LcnfAudit.lean](LeanQbeTest/T/LcnfAudit.lean), [LcnfE2EDemos.lean](LeanQbeTest/T/LcnfE2EDemos.lean), [LcnfE2ECertX64.lean](LeanQbeTest/T/LcnfE2ECertX64.lean), [LcnfE2ECertArm64.lean](LeanQbeTest/T/LcnfE2ECertArm64.lean), [test/lcnf/run.sh](test/lcnf/run.sh), [test/lcnf/run_c0rt.sh](test/lcnf/run_c0rt.sh) |
| **Bedrock2 & `Xcap`** | [CfgRecovery.lean](LeanQbe/T/Unified/CfgRecovery.lean), [CfgRecoveryProof.lean](LeanQbe/T/Unified/CfgRecoveryProof.lean), [Xcap/Bridge.lean](LeanQbe/T/Xcap/Bridge.lean) | [BedrockCfgRecoveryTest.lean](LeanQbeTest/T/BedrockCfgRecoveryTest.lean), [XcapBridgeX64Test.lean](LeanQbeTest/T/XcapBridgeX64Test.lean), [XcapBridgeArm64Test.lean](LeanQbeTest/T/XcapBridgeArm64Test.lean) |
| **Kernels & LRAT** | [ChaCha.lean](LeanQbe/T/Examples/ChaCha.lean), [Bignum.lean](LeanQbe/T/Examples/Bignum.lean), [UnionFind.lean](LeanQbe/T/Examples/UnionFind.lean), [LratBytes.lean](LeanQbe/T/Examples/LratBytes.lean), [LratBytes/Proofs/Prog.lean](LeanQbe/T/Examples/LratBytes/Proofs/Prog.lean) | Restated: [WorkloadsAuditSpec.lean](LeanQbeTest/T/WorkloadsAuditSpec.lean), [WorkloadsAuditX64.lean](LeanQbeTest/T/WorkloadsAuditX64.lean), [WorkloadsAuditArm64.lean](LeanQbeTest/T/WorkloadsAuditArm64.lean), [LratAuditSpec.lean](LeanQbeTest/T/LratAuditSpec.lean), [LratAuditX64.lean](LeanQbeTest/T/LratAuditX64.lean), [LratAuditArm64.lean](LeanQbeTest/T/LratAuditArm64.lean); [test/t_lrat/run.sh](test/t_lrat/run.sh) |
| **Kissat, `Plain`, `ExportCnf`** | [Amd64/KissatFidelity.lean](LeanQbe/T/Amd64/KissatFidelity.lean), [Arm64/KissatFidelity.lean](LeanQbe/T/Arm64/KissatFidelity.lean), [Src/Full.lean](LeanQbe/T/Examples/Kissat/Src/Full.lean), [Proof/Full.lean](LeanQbe/T/Examples/Kissat/Proof/Full.lean), [Plain.lean](LeanQbe/T/Examples/Kissat/Plain.lean), [ExportCnfEntry.lean](LeanQbe/T/Examples/Kissat/ExportCnfEntry.lean) | Restated: [KissatPlainAuditX64.lean](LeanQbeTest/T/KissatPlainAuditX64.lean), [KissatPlainAuditArm64.lean](LeanQbeTest/T/KissatPlainAuditArm64.lean); axiom drivers: [KissatFidelityParamAuditX64.lean](LeanQbeTest/T/KissatFidelityParamAuditX64.lean), [KissatFidelityParamAuditArm64.lean](LeanQbeTest/T/KissatFidelityParamAuditArm64.lean); [test/kissat/run.sh](test/kissat/run.sh), [test/kissat/test_cli_solver.sh](test/kissat/test_cli_solver.sh) |
| **Bitblaster & `bv_decide_qbe`** | [Amd64/BitblastPlanFidelity.lean](LeanQbe/T/Amd64/BitblastPlanFidelity.lean), [Arm64/BitblastPlanFidelity.lean](LeanQbe/T/Arm64/BitblastPlanFidelity.lean), [Amd64/BitblastAriscaCert.lean](LeanQbe/T/Amd64/BitblastAriscaCert.lean), [Arm64/BitblastAriscaCert.lean](LeanQbe/T/Arm64/BitblastAriscaCert.lean), [Proofs/ArtSolver.lean](LeanQbe/T/Examples/Bitblast/Proofs/ArtSolver.lean), [Proofs/AriscaFull.lean](LeanQbe/T/Examples/Bitblast/Proofs/AriscaFull.lean), [BvDecideQbePlugin.lean](bv_decide_qbe/BvDecideQbePlugin.lean) | Axiom drivers: [BitblastPlanFidelityAuditX64.lean](LeanQbeTest/T/BitblastPlanFidelityAuditX64.lean), [BitblastPlanFidelityAuditArm64.lean](LeanQbeTest/T/BitblastPlanFidelityAuditArm64.lean); [bv_decide_qbe/scripts/check.sh](bv_decide_qbe/scripts/check.sh), [so_layout_audit.sh](bv_decide_qbe/scripts/so_layout_audit.sh) |
| **ARiSCA & Vibesat** | [Amd64/Arisca.lean](LeanQbe/T/Amd64/Arisca.lean), [Arm64/Arisca.lean](LeanQbe/T/Arm64/Arisca.lean), [Amd64/AriscaCertWasmFull.lean](LeanQbe/T/Amd64/AriscaCertWasmFull.lean), [Arm64/AriscaCertWasmFull.lean](LeanQbe/T/Arm64/AriscaCertWasmFull.lean), [Claims/X64/Arisca.lean](LeanQbe/Claims/X64/Arisca.lean), [Claims/Arm64/Arisca.lean](LeanQbe/Claims/Arm64/Arisca.lean), [Vibesat/Proof/Full.lean](LeanQbe/T/Examples/Vibesat/Proof/Full.lean), [Vibesat/Link/Amd64.lean](LeanQbe/T/Examples/Vibesat/Link/Amd64.lean), [Vibesat/Link/Arm64.lean](LeanQbe/T/Examples/Vibesat/Link/Arm64.lean), [Claims/Core/VibesatGf2.lean](LeanQbe/Claims/Core/VibesatGf2.lean), [Claims/X64/Vibesat.lean](LeanQbe/Claims/X64/Vibesat.lean), [Claims/Arm64/Vibesat.lean](LeanQbe/Claims/Arm64/Vibesat.lean) | Axiom drivers: [WasmAriscaFullAuditX64.lean](LeanQbeTest/T/WasmAriscaFullAuditX64.lean), [WasmAriscaFullAuditArm64.lean](LeanQbeTest/T/WasmAriscaFullAuditArm64.lean), [WasmVibesatAuditSpec.lean](LeanQbeTest/T/WasmVibesatAuditSpec.lean), [WasmVibesatAuditX64.lean](LeanQbeTest/T/WasmVibesatAuditX64.lean), [WasmVibesatAuditArm64.lean](LeanQbeTest/T/WasmVibesatAuditArm64.lean); compile guards: [WasmAriscaFullCompileGuardX64.lean](LeanQbeTest/T/WasmAriscaFullCompileGuardX64.lean), [WasmAriscaFullCompileGuardArm64.lean](LeanQbeTest/T/WasmAriscaFullCompileGuardArm64.lean); [test/binary_layout/run_arisca_full.sh](test/binary_layout/run_arisca_full.sh), [WasmVibesatPilotTest.lean](LeanQbeTest/T/WasmVibesatPilotTest.lean) |
| **CEC v2 (`Cec/`)** | [Cec/Src/Module.lean](LeanQbe/T/Examples/Cec/Src/Module.lean), [Cec/Model/Checker.lean](LeanQbe/T/Examples/Cec/Model/Checker.lean), [Proofs/Header.lean](LeanQbe/T/Examples/Cec/Proofs/Header.lean), [Proofs/AigStrash.lean](LeanQbe/T/Examples/Cec/Proofs/AigStrash.lean), [Proofs/ConeSat.lean](LeanQbe/T/Examples/Cec/Proofs/ConeSat.lean), [Proofs/Driver.lean](LeanQbe/T/Examples/Cec/Proofs/Driver.lean) | [CecModelTest.lean](LeanQbeTest/T/CecModelTest.lean), [CecSrcTest.lean](LeanQbeTest/T/CecSrcTest.lean), [test/cec/run_smoke.sh](test/cec/run_smoke.sh) |
| **Stage-0 Bootstrap & CLI** | [Mod0.lean](LeanQbe/T/Bootstrap0/Mod0.lean), [Cert.lean](LeanQbe/T/Bootstrap0/Cert.lean), [Main.lean](Main.lean), [MainArm64.lean](MainArm64.lean), [Driver.lean](LeanQbe/T/Driver.lean) | Restated: [Bootstrap0Audit.lean](LeanQbeBootstrap0Test/Bootstrap0Audit.lean); [test/bootstrap0/run_stage_c_native.sh](test/bootstrap0/run_stage_c_native.sh) |

### Claims Presentation Index (`LeanQbe/Claims/`)

Self-contained auditor entrypoints (`≤ 400` lines each, inline restated TCB definitions, `≤ std3`,
cross-checked against [claims_manifest.json](docs/claims_manifest.json) by
[check_readme_claims.py](scripts/check_readme_claims.py)):

| Scope | Umbrella Hub | Claim Modules |
| :--- | :--- | :--- |
| **Arch-Free Core (`Core/`)** | [LeanQbeClaimsCore.lean](LeanQbeClaimsCore.lean) | [Compiler.lean](LeanQbe/Claims/Core/Compiler.lean), [ExportCnf.lean](LeanQbe/Claims/Core/ExportCnf.lean), [Lcnf.lean](LeanQbe/Claims/Core/Lcnf.lean), [VibesatGf2.lean](LeanQbe/Claims/Core/VibesatGf2.lean), [WasmSfi.lean](LeanQbe/Claims/Core/WasmSfi.lean), [Xed.lean](LeanQbe/Claims/Core/Xed.lean) |
| **SysV x86-64 (`X64/`)** | [LeanQbeClaimsX64.lean](LeanQbeClaimsX64.lean) | [Compiler.lean](LeanQbe/Claims/X64/Compiler.lean), [AsmAndJit.lean](LeanQbe/Claims/X64/AsmAndJit.lean), [KissatFidelity.lean](LeanQbe/Claims/X64/KissatFidelity.lean), [KissatPlain.lean](LeanQbe/Claims/X64/KissatPlain.lean), [Bitblast.lean](LeanQbe/Claims/X64/Bitblast.lean), [Lrat.lean](LeanQbe/Claims/X64/Lrat.lean), [Arisca.lean](LeanQbe/Claims/X64/Arisca.lean), [Vibesat.lean](LeanQbe/Claims/X64/Vibesat.lean), [LcnfRuntime.lean](LeanQbe/Claims/X64/LcnfRuntime.lean), [Kernels.lean](LeanQbe/Claims/X64/Kernels.lean), [Bootstrap0.lean](LeanQbe/Claims/X64/Bootstrap0.lean) |
| **AAPCS64 Arm64 (`Arm64/`)** | [LeanQbeClaimsArm64.lean](LeanQbeClaimsArm64.lean) | [Compiler.lean](LeanQbe/Claims/Arm64/Compiler.lean), [AsmAndJit.lean](LeanQbe/Claims/Arm64/AsmAndJit.lean), [KissatFidelity.lean](LeanQbe/Claims/Arm64/KissatFidelity.lean), [KissatPlain.lean](LeanQbe/Claims/Arm64/KissatPlain.lean), [Bitblast.lean](LeanQbe/Claims/Arm64/Bitblast.lean), [Lrat.lean](LeanQbe/Claims/Arm64/Lrat.lean), [Arisca.lean](LeanQbe/Claims/Arm64/Arisca.lean), [Vibesat.lean](LeanQbe/Claims/Arm64/Vibesat.lean), [LcnfRuntime.lean](LeanQbe/Claims/Arm64/LcnfRuntime.lean), [Kernels.lean](LeanQbe/Claims/Arm64/Kernels.lean) |
