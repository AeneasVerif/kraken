# Epistemic Status: Bot Pen, Largely Unreviewed
This repository is intentionally not a message, and not a part of any system of messages, so pay no more attention to it than you must. This codebase is not a place of honor, no highly esteemed deed is commemorated here, and as far as we know nothing valued is here because the bot that wrote it has absolutely no clue what any of this code actually does. At the time the code was written, it either works or it does not - there is no third option - and the danger increases toward the center of whatever module you decide to substantially disturb. You can copy, merge, sell, or do whatever you want with it at your own risk, provided you never leave a trace to track or blame an author, because no human stands behind anything written here. Good luck and godspeed.

# LeanQbe

**LeanQbe** is an experimental, formally verified compiler and proof-checking toolkit written in
**Lean 4**. It compiles a small typed intermediate language modeled on the
[QBE](https://c9x.me/compile/) compiler backend (an SSA — static single-assignment — IR) to
**x86-64** and **AArch64** assembly. Its machine-level proofs target **Kraken**
([Kraken README](README.md)), a hand-written Lean model of x86-64 and AArch64 assembly instructions
that lives alongside LeanQbe in this repository.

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
  C0 (small C-like subset)          Typed SSA IR                        x86-64 & AArch64 assembly
  WebAssembly (sandboxed)      ───▶ Weakest-precondition (WP)      ───▶   (Kraken semantics + vendor-
  First-order Lean (LCNF)           separation-logic proofs               table ELF64 / machine bytes)
  Direct SSA IR                     4-stage optimizing compiler         Verified bytecode VM (FastInterp)
```

---

## Try It First

If you are new to the repository, start with the small standalone packages under `examples/`:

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
| **[Optimizing Compiler & Vendor-Table Assemblers](LeanQbe/T/README.md)** | 4-stage verified compiler (early SSA optimizations, target legalization, loop/memory optimizations including latch-guarded tail duplication and profile-free block layout & branch polarity, verified spill/rematerialization checking with cold-call live-range splitting & graph-coloring register allocation) targeting Linux x86-64 (SysV) and AArch64 (AAPCS64, with post-isel pair fusion and 64-to-32-bit ALU narrowing), with compositional multi-module linking. Pure-Lean assemblers (`AsmV2`) encode instructions directly against verbatim Intel XED (`296` blocks) and official Arm `ISA_A64_xml` (`173` rows, `19` groups) tables and emit ELF64 `.o` objects. | Closed dual-arch assembly proofs + vendor-ISA `.text` byte encoders ([Core](LeanQbe/Claims/Core/Compiler.lean), [X64](LeanQbe/Claims/X64/Compiler.lean), [Arm64](LeanQbe/Claims/Arm64/Compiler.lean), [X64 AsmV2](LeanQbe/Claims/X64/AsmV2.lean), [Arm64 AsmV2](LeanQbe/Claims/Arm64/AsmV2.lean)) |
| **[C0 Frontend & Separation-Logic Automation](LeanQbe/T/Frontend/C0/README.md)** | Most large verified programs are written in **Extended C0** ([C0.lean](LeanQbe/T/Frontend/C0.lean)) (plus a small **C++0** subset under `Frontend/C0/Cpp/`), a small C-like subset with structs and bitfields, and verified using a separation-logic tactic suite (`FrameCalc`, [guide](docs/framecalc_guide.md)). | C0 takes its formal meaning from the elaborated SSA IR (no independent C99 semantics) |
| **[Verified SAT Solvers (`Kissat` & `Vibesat`)](LeanQbe/T/Examples/Kissat/README.md)** | A `418`-function C0 port of Kissat 4.0.4 proved sound for both SAT and UNSAT results on parsed DIMACS CNF bytes without external proof logging, including verified algorithmic parity with upstream Kissat 4.0.4 across inprocessing, variable elimination, and embedded Kitten sub-solver routines, hot-loop watch prefetching and invariant hoisting, and a 3-tier regression suite (`22` fast lockstep sentinels); intentional deviations from upstream Kissat 4.0.4 (local fixes to upstream bugs, formal memory-safety guards, and non-behavioral prefetch hints) and replicated upstream quirks are documented inline and tracked in the [Kissat deviation ledger](docs/kissat_deviation_ledger.md). Also includes a minimal `59`-function CDCL solver (`KissatPlain`), and *Vibesat* (`438` host functions) extending Kissat with verified GF(2) Gaussian-elimination checking and a verified pigeonhole/cardinality refuter. | Closed dual-arch assembly for Kissat ([X64](LeanQbe/Claims/X64/KissatFidelity.lean), [Arm64](LeanQbe/Claims/Arm64/KissatFidelity.lean)) & `KissatPlain`; IR + guest-parametric assembly for Vibesat ([Core](LeanQbe/Claims/Core/VibesatGf2.lean), [X64](LeanQbe/Claims/X64/Vibesat.lean)) |
| **Unified SMT Proof Checking (`CheckCoreExt`: `Cpc` & `Sundance`) & `by sundance` Tactic** | A `292`-function shared C0 SMT proof checker (`checkCoreExtMod`) unifying the CPC and Sundance pipelines (`147` zero-reproof linked sub-checker functions across `LratBytes`, congruence closure, linear Farkas / Bellman-Ford, bitvector polynomials, associative-commutative normalization, `Cutsat` LIA, and commutative-ring polynomials + `145` core validation, `0x0081..0x0088` dispatch, and replay functions, packaged as `checkCoreExtSundanceProc` in [SundanceProcBridge](LeanQbe/T/Examples/Cpc/CheckCore/Proofs/SundanceProcBridge.lean)), alongside the `145`-function standalone Sundance `eLRAT+`/`CPC1` checker (`sundanceCheckModule`) with closed dual-arch `byteSem` realizations. The standalone **`by sundance`** reflection tactic ([Tactic](sundance_tactic/SundanceTactic/Tactic.lean), [Checker](sundance_tactic/SundanceTactic/Checker.lean), [Refute](LeanQbe/T/Examples/Sundance/Tactic/Refute.lean), [RefuteCheckCoreExt](LeanQbe/T/Examples/Sundance/Tactic/RefuteCheckCoreExt.lean)) closes goals in a `Prop` + `Int` LIA + `UF` fragment (`bv_decide`-style) by running the untrusted Sundance solver and checking the returned proof via `LeanQbe.Attest.runExec` (pre-encoded interpreter fast path or x86-64 native realization). Open solver/checker gaps and fail-closed boundaries are tracked in the [Sundance deviation ledger](docs/sundance_deviation_ledger.md). | Closed `≤ std3` QBE-IR `ModuleOk`, `Unsat` / `UnsatDt`, `SundanceProcBridge`, & tactic refutation bridges ([SubLink](LeanQbe/T/Examples/Cpc/CheckCore/Proofs/SubLink.lean), [Sub/AcCrpLia](LeanQbe/T/Examples/Cpc/CheckCore/Proofs/Sub/AcCrpLia.lean), [SubBridges](LeanQbe/T/Examples/Cpc/CheckCore/Proofs/SubBridges.lean), [Sundance CheckCert](LeanQbe/T/Examples/Sundance/Proofs/CheckCert.lean)), plus closed dual-arch `byteSem` realizations for `sundanceCheckModule` ([X64](LeanQbe/T/Amd64/Examples/NativeSundanceCheck.lean), [Arm64](LeanQbe/T/Arm64/Examples/NativeSundanceCheck.lean)); `by sundance` adds one `_interp_obs` or `_native_obs` axiom per invocation (no mixed `UF+LIA` combination, `Nat → Int`, or countermodels yet), and assembly certs for `CheckCoreExt` remain future work |
| **[Bitvector Bitblasting](bv_decide_qbe/README.md), [Proof (`LRAT`)](LeanQbe/T/Examples/LratBytes/README.md) & [Algebraic (`ARiSCA`)](LeanQbe/T/Examples/Arisca/README.md) Checkers** | A `64`-function C0 bitblaster linked with Kissat (`482` fns, closed) or with a sandboxed algebraic solver (`114` host fns, guest-parametric) proving unsatisfiability against Lean's standard bitvector semantics (`BVLogicalExpr.Unsat`); a full Binary LRAT unsatisfiability proof checker (RUP, RAT, and clause deletion); and the *ARiSCA* algebraic multiplier checker (pure-Lean verifier, standalone `45`-function C0 checker, and Wasm-sandboxed C++20 solver + C0 checker). | Closed assembly + machine-byte realizations for LRAT & standalone ARiSCA ([X64 LRAT](LeanQbe/Claims/X64/Lrat.lean), [X64 ARiSCA](LeanQbe/Claims/X64/Arisca.lean), [X64 ByteSem](LeanQbe/Claims/X64/ByteSem.lean), [X64 Bitblast](LeanQbe/Claims/X64/Bitblast.lean)) |
| **[Hardware Equivalence & Bounded Model Checking](LeanQbe/T/Examples/Cec/README.md)** | Combinational equivalence checking (`Cec`, `520` functions), AIGER 1.9 hardware circuit equivalence front doors (`CecFrontDoor` `540`/`541` fns, `CecFrontDoor19` `548` fns), hybrid SAT + algebraic equivalence checking (`CecHybrid`, `584` host + materialized `310`-fn Wasm guest), a hardware safety-witness checker (`AigerWitness`, `23` functions, HWMCC format), a `k`-step bounded model checker (`AigerBmc`, `544` functions), inductive-invariant / Wasm-SFI IC3/PDR checkers (`IndInv` `547` fns, `WasmPdr` `583` fns), generic gate-level netlist sequential-equivalence infrastructure (`Cec/Netlist/`: Alur–Henzinger reactive-round semantics, raw structural Verilog AST `<->` elaborated-netlist lowering soundness, an in-kernel `BijectiveRMap 11548` checker, and `O(N)` `ByteArray` witness emitters in [NativeWitnessEmit](LeanQbe/T/Examples/Cec/Netlist/NativeWitnessEmit.lean)), and verified x86-64 `@[native_realization]` checkers & emitters for shard witness/coverage (`ShardCoverNative`), AIG sub-circuit cut/substitution (`MulCutNative`), `ElabNetlist → AigerSeq` lowering (`ElabAigNative`), and `WordNetlist → AigerSeq` lowering across all `20` `WordOp`s (`WordAigNative`). | Closed dual-arch assembly across the five core checkers ([Cec](LeanQbe/Claims/X64/Cec.lean), [CecFrontDoor19](LeanQbe/Claims/X64/CecFrontDoor19.lean), [CecHybridGuest](LeanQbe/Claims/X64/CecHybridGuest.lean), [AigerWitness](LeanQbe/Claims/X64/AigerWitness.lean), [AigerBmc](LeanQbe/Claims/X64/AigerBmc.lean)) + IR/FastInterp proofs for `IndInv`/`WasmPdr`, netlist bridges ([SeqBridge](LeanQbe/T/Examples/Cec/Netlist/SeqBridge.lean), [ReactiveSemantics](LeanQbe/T/Examples/Cec/Netlist/ReactiveSemantics.lean), [ReactiveElabSound](LeanQbe/T/Examples/Cec/Netlist/ReactiveElabSound.lean), [RMapBijectivity](LeanQbe/T/Examples/Cec/Netlist/RMapBijectivity.lean)), and x86-64 `byteSem` checkers ([NativeShardCover](LeanQbe/T/Amd64/Examples/NativeShardCover.lean), [NativeMulCut](LeanQbe/T/Amd64/Examples/NativeMulCut.lean), [NativeElabAig](LeanQbe/T/Amd64/Examples/NativeElabAig.lean), [Emit](LeanQbe/T/Examples/Cec/ElabAigNative/Emit.lean), [WordAigNative](LeanQbe/T/Examples/Quartz/Backend/WordAigNative/Cert.lean), [NativeWordAig](LeanQbe/T/Amd64/Examples/NativeWordAig.lean)) |
| **Hardware RTL-to-ISA Verification (`Quartz` / `Bao1x`)** | Embedded hardware-description framework (`Quartz`, including the verified `21`-fn x86-64 `WordNetlist → AigerSeq` lowering checker `WordAigNative` + [NativeWordAig](LeanQbe/T/Amd64/Examples/NativeWordAig.lean) covering all `20` `WordOp`s) and a concrete whole-chip `RV32` verification case study for the `Bao1x` SoC organized in a 3-directory `Bao1x/{Arch,Verify,Netlist}` layout (`11,548` flip-flops across `VexRiscvCore`, `16` cache SRAM wrappers, and `CramAxiSoc`), proving whole-chip multi-cycle refinement (`qBaochip1xSiliconWrap` → `qVexRiscvCore` → `Rv32Trace`) and closed-loop bisimulation + `RV32` projection over all `18` behavioral cut SRAMs (`16` cache + `2` mailbox) across all `5` clock domains ([Baochip1xChipRams18](LeanQbe/T/Examples/Quartz/Bao1x/Verify/Invariants/Baochip1xChipRams18.lean)). Paired with the nested `Bao1x/Netlist/` standard-cell TCB & zero-CLI JIT-CEC sub-package: a crisp `291`-LOC auditor-facing specification ([WholeAttest](LeanQbe/T/Examples/Quartz/Bao1x/Netlist/WholeAttest.lean), `0` `MetaM`/`NativeObs`, exposing `Baochip1xSiliconCert`) separated from Layer-4 witness stitching and `MetaM` builders ([Layer4Bridge](LeanQbe/T/Examples/Quartz/Bao1x/Netlist/Layer4Bridge.lean)), live verified x86-64 SHA-256 artifact attestation via `NativeHmacHkdf`, kernel-checked `BijectiveRMap 11548`, and self-contained live x86-64 composition in `Layer4ComposeTest`. | `249` root kernel-audited `≤ std3` theorems in `bao1x.txt` ([Baochip1xRefinesRv32](LeanQbe/T/Examples/Quartz/Bao1x/Verify/Invariants/Baochip1xRefinesRv32.lean), [Baochip1xChipRams18](LeanQbe/T/Examples/Quartz/Bao1x/Verify/Invariants/Baochip1xChipRams18.lean), [AuditCaveats](LeanQbe/T/Examples/Quartz/Bao1x/Verify/AuditCaveats.lean)), plus `#guard_msgs ≤ std3` TCB & attestation theorems in `Bao1x/Netlist/` ([WholeAttest](LeanQbe/T/Examples/Quartz/Bao1x/Netlist/WholeAttest.lean), [Layer4Bridge](LeanQbe/T/Examples/Quartz/Bao1x/Netlist/Layer4Bridge.lean), [Sha256Attest](LeanQbe/T/Examples/Quartz/Bao1x/Netlist/Sha256Attest.lean), [Layer4ComposeTest](LeanQbe/T/Examples/Quartz/Bao1x/Netlist/Layer4ComposeTest.lean)) |
| **[WebAssembly SFI Sandboxing](LeanQbe/T/Wasm/README.md)** | Software Fault Isolation (SFI) proving universal host-memory & auxiliary-state isolation at the IR level for every validated freestanding (no-WASI) `.wasm` module (including topological-order acyclicity), plus closed dual-arch assembly safety certificates for sample, bulk-memory (`memory.size`/`grow`/`fill`/`copy`), `47 + 310` ARiSCA Wasm, and `584 + 310` `CecHybridGuest` (`wm.auxBytes = 0`), and a closed `425`-function QBE-IR/`.interp` ARiSCA Wasm package (`shippedAriscaWasmUnit`). Lets untrusted C++/Rust heuristics run inside a sandbox while a verified host checks their output. | Universal IR isolation + closed dual-arch assembly certs ([Core](LeanQbe/Claims/Core/WasmSfi.lean), [X64](LeanQbe/Claims/X64/WasmSfi.lean), [X64 Bulk](LeanQbe/Claims/X64/WasmSfiBulk.lean), [Arm64](LeanQbe/Claims/Arm64/WasmSfi.lean), [Arm64 Bulk](LeanQbe/Claims/Arm64/WasmSfiBulk.lean)); differential conformance tested against V8 |
| **[In-Lean Execution & Verified Bytecode VM (`FastInterp`)](LeanQbe/T/FastInterp/README.md)** | A unified `runExec` interface ([ExecConfig.lean](LeanQbe/T/Native/ExecConfig.lean), [LeanQbeAttest.lean](attest/LeanQbeAttest.lean)) runs verified IR procedures in three modes: (1) **native JIT** on Linux x86-64/AArch64 via a `23`-line strict write-or-execute (`W^X`) C loader ([LeanQbeNative.lean](native/LeanQbeNative.lean)), (2) **verified interpreter** (automatic fallback on unsupported or `W^X`-restricted hosts, running purely via verified `interpFlatCallBA` with zero C or CPU-ISA assumptions and arbitrary `.interp` hooks sealed out), or (3) **pure Lean kernel reduction** (zero extra axioms). Separately, the standalone fuel-free 8-byte packed-bytecode VM (`Pack64VM`) adds verified CISC address-mode folding and dead narrow-store truncation elimination (`FuseAmode`), a verified register-based 64-bit IR lowering & symbolic block-optimization pipeline (`RB64`, `checkBlockOpt` with address-mode fusion), `45` CFG-safe superinstructions (including `13` solver-focused opcodes `143..155` and branchless comparisons), and `10` verified pure-Lean stdlib loop-kernel families under opcode `130` (including watch-list scan/compaction and memory/array loops). | Closed machine-byte realizations for Collatz, Binary LRAT, Curve25519 limbs, standalone ARiSCA, dual-arch `NativeSundanceCheck`, x86-64 `shippedAriscaWasmUnit`, native CEC demos, x86-64 `Linarith`, `FiatCrypto` P-256, and x86-64 `NativeHmacHkdf` / `NativeShardCover` / `NativeMulCut` / `NativeElabAig` / `NativeWordAig`; verified `Pack64VM`, `FuseAmode` & `RB64` ([Entry](LeanQbe/T/FastInterp/Entry.lean), [FuseAmodeLemmas](LeanQbe/T/FastInterp/FuseAmodeLemmas.lean), [SuperOpLemmas](LeanQbe/T/FastInterp/SuperOpLemmas.lean), [Pack64StdKernel](LeanQbe/T/FastInterp/Pack64StdKernel.lean), [BlockOptLemmas](LeanQbe/T/FastInterp/RB64/BlockOptLemmas.lean), [E2ELemmas](LeanQbe/T/FastInterp/RB64/E2ELemmas.lean), [AttestBridge](LeanQbe/T/FastInterp/AttestBridge.lean)) |
| **[Verified `grind` C0 Checkers](LeanQbe/T/Examples/GrindCheckers/README.md)** | Compact verified C0 checkers targeting Lean's `grind` tactic theories: a linear-arithmetic Farkas checker (`17` fns), a direct Bellman-Ford difference-logic solver (`4` fns), an associative-commutative (`AC`, `15` fns) normalizer/checker, a congruence-closure (`CC`, `14` fns) solver, and a `114`-fn Wasm-SFI self-certifying Dual-Simplex solver (`LinarithDirect`) — runnable via `FastInterp` or native JIT. | IR + `FastInterp` + native-interface proofs ([Linarith/Proc.lean](LeanQbe/T/Examples/GrindCheckers/Linarith/Proc.lean), [AC/Proc.lean](LeanQbe/T/Examples/GrindCheckers/AC/Proc.lean), [CC/Proc.lean](LeanQbe/T/Examples/GrindCheckers/CC/Proc.lean), [LinarithDirect/DirectProc.lean](LeanQbe/T/Examples/GrindCheckers/LinarithDirect/DirectProc.lean)) |
| **[First-Order Lean (LCNF) Runtime & Verified Kernels](LeanQbe/T/LeanLCNF/README.md)** | An `80`-function pure-C0 runtime, reference-counting checker, and lowering pipeline for Lean's first-order compiler IR (`LCNF`); plus functional-correctness proofs for ChaCha20 (single block), Curve25519 limb arithmetic, Union-Find, `FiatCrypto` NIST P-256 Montgomery mul/sqr (`Func.IsCT` + DOIT), and a `20`-function SHA-256 / HMAC-SHA256 / HKDF-SHA256 suite (`Func.IsCT` + DOIT, x86-64 `byteSem` `hmacHkdfReal`). | Closed dual-arch assembly for runtime, composed first-order E2E, and kernels ([Core LCNF](LeanQbe/Claims/Core/Lcnf.lean), [X64 LCNF Core](LeanQbe/Claims/X64/LcnfRuntimeCore.lean), [X64 LCNF Demos](LeanQbe/Claims/X64/LcnfRuntime.lean), [X64 Kernels](LeanQbe/Claims/X64/Kernels.lean), [NativeHmacHkdf](LeanQbe/T/Amd64/Examples/NativeHmacHkdf.lean)) |

---

## Dual-Architecture Native Performance (`05e693bb3`)

Measured on dedicated **AMD EPYC Zen 5** (`x86-64`, `AMD EPYC 9B45`) and **Arm Neoverse-V2**
(`AArch64`) servers with `0` parity errors, `0` cross-solver or cross-ISA disagreements, and
`102/102` 48-key Kissat telemetry parity across both ISAs (lower ratios are faster):

- **8-Suite Verified C0 (`LeanQbe` vs. `clang -O3`, `29` workloads, `5×` ABBA medians, + 9th `SundanceCheck` C0 gate):**
  `0.955×` `Med GM` (`0.809×` `.text`) on AMD EPYC Zen 5 (`BigNum 0.705×`, `Collatz 0.894×`,
  `Bitblast 0.999×`, `Cec 1.004×`, `Kissat 1.006×`; `0.945×` `9`-suite `Med GM` with
  `SundanceCheck 0.870×`); `0.993×` `Med GM` (`0.884×` `.text`, `0` Arm64 `FallNOP` bytes) on Arm
  Neoverse-V2 (`BigNum 0.821×`, `UnionFind 0.912×`, `LRAT 1.018×`, `Bitblast 1.042×`, `Arisca
  1.044×`, `Kissat 1.046×`; `0.981×` `9`-suite `Med GM` with `SundanceCheck 0.886×`).
- **Kissat 4.0.4 (`obj-certified`, `418` fns, `relocs = []`, `512 MiB` adaptive workspace):**
  - *Suite A Reconciled (`N = 1,120 @ 30.0 s`):* on AMD EPYC Zen 5, `C4 obj-certified` (`305,169 B`
    `.text`) solves `1,070/1,120` (`PAR-2 4.258 s`, `+26` solves vs. `644fdcc59`), matching
    `C0-direct` (`clang -O3`, `1,070`, `4.259 s`) at `1.0038× W-GM / 0.9991× W-AM` (`1.0062× W-GM /
    1.0446× W-AM` vs. upstream Kissat 4.0.4 `C1`, `1,075`, `4.037 s`). On Arm Neoverse-V2,
    `C4 obj-certified` (`267,044 B` `.text`) solves `1,069/1,120` (`PAR-2 4.631 s`, `+29` solves vs.
    `644fdcc59`), surpassing `C1` (`1,068`, `4.794 s`) at `0.9349× W-GM / 0.9393× W-AM` (`1.0498×
    W-GM / 1.0503× W-AM` vs. `C0-direct`).
  - *107-CNF `3×` Median Suite (`@ 30.0 s`):* `C4 obj-certified` solves `102/107` on both ISAs
    (`C4_obj_bm` `103/107`, `PAR-2 3.173 s` on Zen 5) — `1.0009× W-GM / 0.9867× W-AM` vs.
    `C0-direct` and `1.0014× W-GM / 0.9830× W-AM` vs. `C1` on AMD EPYC Zen 5 (`PAR-2 3.458 s`);
    `1.0161× W-GM / 1.0262× W-AM` vs. `C0-direct` and `0.9791× W-GM / 0.9056× W-AM` vs. `C1`
    (`101/107`, `PAR-2 3.832 s`) on Arm Neoverse-V2.
- **Sundance `dev` 4-Stage Self-Certifying SMT Proof Overhead (`320` SMT2 + `4` CPC1, `56` certified UNSAT proofs):**
  `162/320` solved identically by `LeanQbe` and `clang -O3` (`0` contradictions, `100%` checked
  SAT models & UNSAT CPCP certificates); standalone `sundance_check_bytes` (`sun_chk_qbe`) median
  check time is `0.021 ms` (`32.69 MB/s`, `9.8%` median share of certified runtime, `1.369×`
  geomean `total_certified / solve_only`) on AMD EPYC Zen 5 and `0.018 ms` (`31.52 MB/s`, `8.5%`
  median share, `1.394×` geomean `total_certified / solve_only`) on Arm Neoverse-V2.

![Verified Kissat Dual-Architecture Survival Curves (N = 1,120)](img/kissat_dual_arch_survival.svg)

Full per-suite, per-bucket, and 4-stage proof-overhead tables and certified `.text` SHA-256 digests
are in [docs/reports/devrez6_dual_arch.md](docs/reports/devrez6_dual_arch.md); historical tables
(`76,239`-CNF archive, `64×64` multipliers, CEC scaling, and Yosys/ABC fuzzing) are in
[docs/details_and_claims.md](docs/details_and_claims.md) and
[docs/benchmark_provenance.md](docs/benchmark_provenance.md). *Note on benchmark currency:* the
native numbers and survival curves above reflect commit `05e693bb3`; subsequent commits landed the
remaining Kissat 4.0.4 inprocessing and embedded-Kitten parity fixes, additional x86-64/AArch64
compiler optimizations, and `Pack64VM` superinstruction and stdlib-kernel speedups, and updated
full-archive (`76,239`-CNF) dual-architecture native and bytecode measurements are pending.

---

## Quick Verification & Build Commands

Lean builds can be memory-heavy; use [scripts/build_bounded.sh](scripts/build_bounded.sh) to run
`lake build --wfail` inside a memory-capped cgroup.

```bash
# 1. Fast (<1 s) README links, manifest, headlines, sync, and Claims/ hygiene check (no Lean build)
python3 -B scripts/check_readme_claims.py --root . --fast --verify-headlines --check-sync

# 2. Repository preflight (whitespace, 16-rule ISA/module import firewall, hub sync, native TCB guards)
bash scripts/preflight.sh

# 3. Try a small standalone example
(cd examples/wordloop && lake build)
(cd examples/collatz_onefile && lake build && lake lean CollatzOneFile.lean)

# 4. Build all self-contained Claims/ audit hubs (each checks axioms inline via #guard_msgs)
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- \
  LeanQbeClaimsCore LeanQbeClaimsX64 LeanQbeClaimsArm64
```

At `HEAD`, the codebase tracks `7,117` Lean modules under `LeanQbe/` across `11` hubs
(`scripts/sync_hubs.py --strict --check`), `144` headline manifests (`6,255` kernel-audited
`≤ std3` theorems, including `249` for `Quartz/Bao1x` + `SeqBridge`, `38` for generic
`Cec/Netlist` reactive semantics and native netlist/word-level checkers, `95` in
`sundance_lib.txt`, `23` in `checkcore_ext.txt`, and `22` in `sundance_bytesem.txt`), `21`
claim-manifest groups (`178` claims in [docs/claims.d/](docs/claims.d/)), and `16` import-firewall
rule groups (`0/16` leaks, including `RB64` isolation from `Pack64VM` internals) enforced by
`scripts/preflight.sh`. All <!-- count:claims_modules -->79<!-- /count --> self-contained audit
modules under `LeanQbe/Claims/` (`≤ 400` lines each, restating their trusted definitions and
checking axioms inline via `#guard_msgs in #print axioms`) are indexed in
[docs/claims.d/](docs/claims.d/). See [docs/details_and_claims.md](docs/details_and_claims.md)
for the complete module map, native JIT showcases (`scripts/native_ci.sh`), CLI compiler flags,
and full `audit_axioms` command.

---

## What Is Verified vs. What Is Not

**Trusted Computing Base (assumed, not proved):**
- **CPU semantics:** `Kraken.X64` and `Kraken.AArch64` are hand-written Lean models (differentially
  tested via [test/kraken_isa/run.sh](test/kraken_isa/run.sh), not formally proved against Intel or
  Arm manuals). Kraken-level ABI predicates assume 64-bit zero-extension of narrow integer arguments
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
  `FiatCrypto` P-256, and x86-64 `NativeHmacHkdf` (SHA-256/HMAC/HKDF), `NativeShardCover`,
  `NativeMulCut`, `NativeElabAig`, and `NativeWordAig` (`WordNetlist → AigerSeq`, all `20`
  `WordOp`s). Closed-module (`lm.relocs = []`) `.text` ELF lowering is proved in `AsmV2`
  (`obj_sound*`), while relocatable objects (`relocs ≠ []`), ELF64 container serialization
  (`Asm/Elf64.lean`), C CLI drivers, and linking remain outside those proofs.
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
  - *`bv_decide_qbe` / `arisca_wasm_decide`:* Under default `import BvDecideQbe`, `bv_decide_qbe`
    ([BvDecideQbePlugin.lean](bv_decide_qbe/BvDecideQbePlugin.lean)) and
    `bv_decide_qbe (arisca := true)` dispatch through `FFI`/`AriscaFFI` and mint per-goal
    `_leanqbe.bv_solve.ax` axioms outside the compiled certificates' kernel cone (legacy
    `LeanQbeTest.T.WasmAriscaPilotTactic` mints `_leanqbe.arisca_wasm.ax_*`). Importing
    [BvDecideQbe.AriscaRunExec](bv_decide_qbe/BvDecideQbe/AriscaRunExec.lean) routes
    `arisca_wasm_decide` and `bv_decide_qbe (arisca := true)` through `runExec` over `425`-fn
    `shippedAriscaWasmUnit`: default `.auto` on x86-64 runs the closed `byteSem`
    `@[native_realization]` `shippedAriscaRealX64` natively (`≤ std3` + `_native_obs`, zero
    `AriscaFFI`/hook TCB) and falls back to pure verified `interpFlatCallBA` on hosts without a
    `@[native_realization]`, `.interpOnly` runs pure verified `interpFlatCallBA` (`_interp_obs`),
    and `.kernelOnly` certifies miters `≤ 256` AIG gates via `Cec.verifyBvpFraig` (`≤ std3`, `0`
    extra axioms).
  - *`by sundance` reflection tactic:* The standalone sub-package `sundance_tactic/`
    ([Tactic.lean](sundance_tactic/SundanceTactic/Tactic.lean),
    [Checker.lean](sundance_tactic/SundanceTactic/Checker.lean)) reifies goals in a `Prop` +
    `Int` linear arithmetic (`LIA`) + uninterpreted-functions (`UF`) fragment, calls the untrusted
    Sundance solver, checks the resulting proof via `LeanQbe.Attest.runExec` against the verified
    `145`-fn Sundance checker (`sundanceProc`, choosing between the pre-encoded interpreter fast
    path `sundanceInterpRealLit` below `8,192` B and the x86-64 `byteSem` realization
    `sundanceCheckRealX64` for larger proofs, or explicitly via `sundance.checker`), and closes
    the goal via [Refute.lean](LeanQbe/T/Examples/Sundance/Tactic/Refute.lean). All core
    reflection and refutation theorems (`encode_sound`, `sundance_refute_sized`, and the unified
    `292`-fn `CheckCoreExt` refutation bridge
    [RefuteCheckCoreExt.lean](LeanQbe/T/Examples/Sundance/Tactic/RefuteCheckCoreExt.lean) +
    [SundanceProcBridge.lean](LeanQbe/T/Examples/Cpc/CheckCore/Proofs/SundanceProcBridge.lean))
    depend only on `≤ std3`; each tactic invocation adds exactly one `runExec` observation axiom
    (`_interp_obs_*` or `_native_obs_*`, never an unverified conclusion axiom). Known gaps: no
    mixed `UF + LIA` theory combination yet (such goals fail closed as `UNKNOWN`), no `Nat → Int`
    translation, no countermodels on satisfiable goals, and the tactic currently runs the `145`-fn
    `sundanceProc` rather than unified `292`-fn `checkCoreExtSundanceProc`.
- **Side-channel & full-protocol limits:** ChaCha20 (1-block permutation) and Curve25519 limb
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
  [Arm64](LeanQbe/T/Arm64/Examples/NativeSundanceCheck.lean)), the unified `292`-function SMT
  proof checker (`CheckCoreExt`) is currently verified at the QBE-IR and `@[interp_realization]`
  level without closed Kraken assembly certificates yet. Compiled `Pack64VM` runs rely on `4`
  `@[extern c inline]` little-endian `ByteArray` polyfills
  ([ByteArrayLE.lean](LeanQbe/T/FastInterp/ByteArrayLE.lean), `26` C lines) and an optional
  out-of-kernel computed-goto C rewrite ([opt_pack64_c.py](scripts/opt_pack64_c.py)) for runtime
  speed (kernel proofs see pure-Lean byte loops). In `Quartz/Bao1x`, whole-chip `11,548`-FF
  netlist-to-`Rv32Trace` refinement and closed-loop `18`-SRAM bisimulation
  ([Baochip1xChipRams18.lean](LeanQbe/T/Examples/Quartz/Bao1x/Verify/Invariants/Baochip1xChipRams18.lean))
  are explicitly conditional on single-step combinational equivalence (`SingleStepEquiv`),
  behavioral models for the `18` cut SRAM macros
  ([SramModel.lean](LeanQbe/T/Examples/Quartz/Bao1x/Verify/SramModel.lean)), the standard-cell and
  artifact audit modules under `Bao1x/Netlist/` (in the 3-directory `Bao1x/{Arch,Verify,Netlist}`
  layout, where the `291`-LOC auditor specification
  [WholeAttest.lean](LeanQbe/T/Examples/Quartz/Bao1x/Netlist/WholeAttest.lean) is pure `≤ std3`
  with zero `MetaM`/`NativeObs`, while live native-JIT runs in
  [Layer4Bridge.lean](LeanQbe/T/Examples/Quartz/Bao1x/Netlist/Layer4Bridge.lean),
  `Sha256Attest`, and `Layer4ComposeTest` add narrow `_native_obs` axioms), and `4` documented
  silicon caveats ([AuditCaveats.lean](LeanQbe/T/Examples/Quartz/Bao1x/Verify/AuditCaveats.lean)).

---

## Work in Progress

- **Machine-byte realizations & assembly certificates:** Promoting the `Cec`/`CecFrontDoor` and
  `shippedAriscaWasmUnit` (`shippedAriscaRealX64`) machine-byte realizations into
  `Claims/{X64,Arm64}/ByteSem.lean`, realizing `KissatFidelity` and AArch64
  `shippedAriscaWasmUnit` down to fetched bytes (`@[native_realization]`), and lowering
  `CheckCoreExt` to closed dual-architecture assembly certificates.
- **Full-archive benchmark refresh:** Updating full-archive (`76,239`-CNF) dual-architecture
  native and `Pack64VM` bytecode survival curves and tables after recent Kissat parity,
  compiler, and bytecode VM optimizations.
- **Tactics without per-goal conclusion axioms & `by sundance` extensions:** Wiring
  `BvDecideQbe.AriscaRunExec` into default `import BvDecideQbe`, retiring legacy
  `WasmAriscaPilotTactic`, routing Kissat `bv_decide_qbe` through `runExec`, switching
  `by sundance` onto a native realization of unified `292`-fn `CheckCoreExt`, and adding mixed
  `UF + LIA` theory combination, `Nat → Int` translation, and countermodels (open solver/checker
  gaps tracked in [docs/sundance_deviation_ledger.md](docs/sundance_deviation_ledger.md)).
- **Determinism & `LCNF` coverage:** All `418/418` live Kissat functions are already proved
  address-independent deterministic ([Core/Determinism](LeanQbe/Claims/Core/Determinism.lean),
  noncomputable existential `F`, requiring `64`-byte `workPtr` alignment and `2^40` headroom in
  `DetBuffersOk`); instantiating `hGuestReloc` for `Vibesat`'s `11`-fn Wasm guest and adding
  heap-allocating non-vacuity runs for `LeanLCNF` remain in progress.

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
