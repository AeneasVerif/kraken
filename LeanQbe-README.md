# Epistemic Status: Bot Pen, Largely Unreviewed
This repository is intentionally not a message, and not a part of any system of messages, so pay no more attention to it than you must. This codebase is not a place of honor, no highly esteemed deed is commemorated here, and as far as we know nothing valued is here because the bot that wrote it has absolutely no clue what any of this code actually does. At the time the code was written, it either works or it does not - there is no third option - and the danger increases toward the center of whatever module you decide to substantially disturb. You can copy, merge, sell, or do whatever you want with it at your own risk, provided you never leave a trace to track or blame an author, because no human stands behind anything written here. Good luck and godspeed.

# LeanQbe.T

**LeanQbe.T** is an optimizing compiler, written and proved correct in Lean 4, for a typed SSA
intermediate representation modeled on [QBE](https://c9x.me/compile/). It targets **x86-64**
(SysV) and **AArch64** (AAPCS64), and LeanQbe uses it to build verified programs: a Kissat 4.0.4
SAT solver, a bitvector bitblaster, LRAT and algebraic-multiplier proof checkers, a combinational
equivalence checker, and a WebAssembly sandbox. Source programs are written in an extended C0
dialect, in WebAssembly, in first-order Lean (`LCNF`), or directly in the IR.

All theorems depend only on Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`, written `≤ std3`): no `sorry`, no custom axioms, no `native_decide`/`bv_decide`.

**What "verified" means here.** Machine-level theorems are stated against **Kraken**
([Kraken README](README.md)), a hand-written model of x86-64 and AArch64 assembly: the program
terminates, returns the specified result, and preserves callee-saved registers and all memory it
does not own, for *every* placement of code, data, and stack. For `Collatz`, full-RAT `LratBytes`,
`Curve25519Limbs`, standalone `Arisca`, and the in-process `Cec` / `CecFrontDoor` native demos,
the proof additionally reaches the encoded machine bytes, executed by a byte-fetching model
(`byteSem`). Specifications are **soundness-only** (no solver completeness or CDCL progress
proofs; performance and solve rates are measured empirically), and C0 programs take their formal
meaning from the elaborated SSA IR rather than an independent C99 semantics. The remaining trusted
base (Kraken's ISA model, input parsers, the C0 elaborator, linker and OS loader) is listed under
[Explicit Non-Claims](#explicit-non-claims--known-limitations).

### Try It First

- [examples/collatz_onefile](examples/collatz_onefile/CollatzOneFile.lean) — one file: specify a
  Collatz checker, prove it, compile it, and run the compiled code from inside a proof
  (native, verified interpreter, or pure kernel reduction).
- [examples/native_cec](examples/native_cec/README.md) — in-process verified combinational and
  sequential equivalence checking (`556`-fn `Cec` & `576`-fn `CecFrontDoor` / `577`-fn
  `NativeCecFd`) executed natively via `runExec` (with verified QBE interpreter fallback).
- [examples/wordloop](examples/wordloop/README.md) — a small (~800-line core) toy language with a
  program logic and a verified interpreter: one style of language formalization, end to end.
- [examples/wordloop_qbe](examples/wordloop_qbe/README.md) — WordLoop compiled soundly to
  `LeanQbe.T` and executed natively.

```text
  Frontends                        Typed SSA IR & WP Logic                Backends & Assembly
  ─────────────────────────────    ───────────────────────────────────    ──────────────────────────
  Extended C0 + FrameCalc          ┌─────────────────────────────────┐    ┌────────────────────────┐
  WebAssembly (SFI sandbox)   ───▶ │ PHOAS / First-Order SSA IR      │───▶│ SysV x86-64            │
  Lean LCNF (first-order)          │ Separation-logic WP (Mem 64)    │    │ AAPCS64 AArch64        │
  Direct QBE SSA IR                │ earlyOpt → legal → mid/lateOpt  │    │ Pure-Lean ELF64 .o /   │
                                   │ → spill → rega → LinkedCert     │    │ X64 & Arm64 AsmV2      │
                                   └─────────────────────────────────┘    └────────────────────────┘
                                                                                      │
                                                                                      ▼
                                                                          Kraken.X64 / Kraken.AArch64
                                                                          (Assembly directive WP)
```

### Verification Levels Used Throughout This Document

Claims in this document and [docs/claims.d/](docs/claims.d/) (with [docs/claims_meta.json](docs/claims_meta.json)) use two levels:

| Level | Meaning | Where LeanQbe Stands |
| :---: | :--- | :--- |
| **`QBE`** | Typed QBE/SSA IR semantics, specifications, and pure mathematical/IR proofs (`Func.wp`, `ModuleOk`, `Env.semScc`) | Universal Wasm SFI IR isolation, `Vibesat` host `ModuleOk` & GF(2) theory, `LCNF` Perceus/lowering IR proofs, flat-to-PHOAS IR parity, `ExportCnf` (`ir_conditional`) |
| **`Assembly`** | Target x86-64 / AArch64 assembly & machine-code certificates (`Eventually (step1 Host.exe)`, `FnSpec`, byte-image bridges, and vendor-ISA encoders/decoders) | Closed dual-arch compiler, Kissat, `kbCert`, standalone ARiSCA, `Cec`, `CecFrontDoor`, full Binary LRAT (`RUP + RAT + deletion`), Wasm SFI certs, algorithmic kernels, `LcnfRuntime` (runtime & composed E2E `∀ Host`), `X64`/`Arm64` `AsmV2` vendor-table assemblers + `Native.{Spec,Portable}` & `runExec` bridges; guest-parametric `baCert`, Wasm-ARiSCA, `CecHybrid`, and Vibesat; plus non-end-to-end `Xed` (`metatheory_only`) |

Within **`Assembly`**, most `Claims/` execution theorems govern symbolic Kraken assembly directives
(`step1 Host.exe`), while `AsmV2` grounds the encoded bytes in verbatim vendor ISA tables. Closed
host-free `byteSem` realizations (the byte-fetching step `stepB`, with `abiClean` checking
`DF`/`MXCSR`/`x18`/`d8–d15`) cover `Collatz`, full-RAT `LratBytes`, `Curve25519Limbs`, and
standalone `Arisca` in `Claims/{X64,Arm64}/ByteSem.lean`, as well as the `556`-fn `Cec` and
`577`-fn `CecFrontDoor` native-execution images (`examples/native_cec`). The remaining flagship
`Claims/` certificates (`KissatFidelity`, `kbCert`, `baCert`, `AriscaCertWasmFull`, `CecHybrid`,
`Vibesat`, `LcnfRuntime`) currently stop at Kraken directives (with conditional `.o` `.text`
`obj_sound` refinement for `KissatFidelity` and `CecFrontDoor`).

---

## Strongest Verified Artifacts

The table below summarizes LeanQbe's most mature verified artifacts (`≤ std3`), explicitly
distinguishing **Assembly (closed `∀ Host`)**, **Assembly (guest-parametric)**,
**Assembly (vendor-ISA `AsmV2`)**, and **QBE** IR-level claims.

| Artifact | Level & Status | Targets | Headline Property Proved (`≤ std3`) | Claims Entrypoint |
| :--- | :--- | :---: | :--- | :--- |
| **Optimizing SSA Compiler & Linker** | **Assembly** — closed (`∀ Host`) | Core, x86-64, Arm64 | Total-correctness preservation from `Func.wp` to `FnSpec` across all 4 compiler stages + compositional multi-chunk/SCC linking | [Core/Compiler](LeanQbe/Claims/Core/Compiler.lean), [X64/Compiler](LeanQbe/Claims/X64/Compiler.lean), [Arm64/Compiler](LeanQbe/Claims/Arm64/Compiler.lean) |
| **Verified Kissat 4.0.4 (`KissatFidelity`)** | **Assembly** — closed (`∀ Host`) | x86-64, Arm64 | `454`-fn C0 CDCL solver (`1,816 B` / `1,600 B` stack): total termination, **dual SAT + UNSAT** (`20 → Unsat`, `10 → ∃ α, Sat α`) on parsed DIMACS bytes, framing, kernel `emit_eq`, conditional `.o` `.text` `obj_sound_aligned`, unit, `PHP(3,2)`, genuine CDCL (`3v8c`) & SAT witnesses | [X64/KissatFidelity](LeanQbe/Claims/X64/KissatFidelity.lean), [Arm64/KissatFidelity](LeanQbe/Claims/Arm64/KissatFidelity.lean) |
| **Minimal CDCL Solver (`KissatPlain`)** | **Assembly** — closed (`∀ Host`) | x86-64, Arm64 | `59`-fn CDCL solver (`≤ 2,048 B` stack): dual **SAT + UNSAT** soundness (`20 → Unsat`, `10 → ∃ α, Sat α`), concrete SAT & UNSAT witnesses | [X64/KissatPlain](LeanQbe/Claims/X64/KissatPlain.lean), [Arm64/KissatPlain](LeanQbe/Claims/Arm64/KissatPlain.lean) |
| **Bitblaster + Kissat (`kbCert`)** | **Assembly** — closed (`∀ Host`) | x86-64, Arm64 | `518` fns (`454` Kissat + `64` Bitblast, `≤ 2,048 B` stack): `ret = 20 → BVLogicalExpr.Unsat` (Lean `Std` semantics), kernel `emit_eq`, trivial, absorption & genuine CDCL (`bv2XorTwice`) UNSAT witnesses | [X64/Bitblast](LeanQbe/Claims/X64/Bitblast.lean), [Arm64/Bitblast](LeanQbe/Claims/Arm64/Bitblast.lean) |
| **Bitblaster + ARiSCA (`baCert`)** | **Assembly** — guest-parametric (`∀ Host`, `0` `ModuleOk`) | x86-64, Arm64 | `114`-fn host (`≤ 32,768 B` proved) + any validated acyclic `.wasm` guest (`≤ 30,720 B`): `ret = 20 → BVLogicalExpr.Unsat`, kernel `emit_eq`, termination/framing witness | [X64/Bitblast](LeanQbe/Claims/X64/Bitblast.lean), [Arm64/Bitblast](LeanQbe/Claims/Arm64/Bitblast.lean) |
| **ARiSCA Algebraic Checker** | **Assembly** — closed (standalone + `byteSem` + `WasmGuest`) + guest-parametric (Wasm host) | Core, x86-64, Arm64 | Pure-Lean `checkArt_sound` (`4×4`/`8×8` Booth kernel witnesses); `45`-fn C0 checker (`704 B` / `672 B` stack), `byteSem` `Realization` (`20#64` / `0#64` `Returns`), cert-opaque multiplier corollaries; `47`-fn Wasm host (`≤ 32,768 B`) + materialized `310`-fn C++20 `WasmGuest` (`6,352 B` x86-64 / `5,440 B` Arm64 guest stack) | [Core/Arisca](LeanQbe/Claims/Core/Arisca.lean), [X64/Arisca](LeanQbe/Claims/X64/Arisca.lean), [Arm64/Arisca](LeanQbe/Claims/Arm64/Arisca.lean), [X64/ByteSem](LeanQbe/Claims/X64/ByteSem.lean), [Arm64/ByteSem](LeanQbe/Claims/Arm64/ByteSem.lean) |
| **Full Binary LRAT Checker (`LratBytes`)** | **Assembly** — closed (`∀ Host`) + `AsmV2` closed `Realization` | x86-64, Arm64 | Untrusted-bytes full Binary LRAT (`RUP + RAT + deletion`, `≤ 2,048 B` stack): unconditional termination, `ret = 1 → cnf.Unsat`, parser-free `ValidDimacsCnf` corollary, RUP+del & non-RUP RAT accept + reject witnesses | [X64/Lrat](LeanQbe/Claims/X64/Lrat.lean), [Arm64/Lrat](LeanQbe/Claims/Arm64/Lrat.lean) |
| **WebAssembly SFI Sandbox (`WasmSfi`)** | **QBE** universal + **Assembly** closed (`∀ Host`) | Core, x86-64, Arm64 | Universal host-memory & aux-state isolation for all validated freestanding `.wasm` modules (`Env.semScc`, status `∈ {0, 1, 2}`); closed `3`-chunk + `4`-chunk bulk-memory (`memory.size`/`grow`/`fill`/`copy`) dual-arch Assembly safety certs | [Core/WasmSfi](LeanQbe/Claims/Core/WasmSfi.lean), [X64/WasmSfi](LeanQbe/Claims/X64/WasmSfi.lean), [Arm64/WasmSfi](LeanQbe/Claims/Arm64/WasmSfi.lean), [X64/WasmSfiBulk](LeanQbe/Claims/X64/WasmSfiBulk.lean), [Arm64/WasmSfiBulk](LeanQbe/Claims/Arm64/WasmSfiBulk.lean) |
| **Zero-LRAT CEC v2 (`Cec` & `CecHybrid`)** | **Assembly** — closed (`∀ Host`, `Cec`) + guest-parametric (`∀ Host`, `0` `ModuleOk`, `CecHybrid`) | Core, x86-64, Arm64 | `556`-fn Kitten+Kissat `cecCert` (`2,120 B` / `1,904 B` stack; `20 → MiterEquiv`, `10 → MiterNonEquiv`, accept, CEX, Tier-1 Kitten & Tier-2 Kissat `xor6` witnesses) + `620`-fn Hybrid Kitten+Kissat+ARiSCA (`31,120 B` host stack + any validated `.wasm` guest `≤ 30,720 B`, kernel `emit_eq`) | [Core/Cec](LeanQbe/Claims/Core/Cec.lean), [X64/Cec](LeanQbe/Claims/X64/Cec.lean), [Arm64/Cec](LeanQbe/Claims/Arm64/Cec.lean), [Core/CecHybrid](LeanQbe/Claims/Core/CecHybrid.lean), [X64/CecHybrid](LeanQbe/Claims/X64/CecHybrid.lean), [Arm64/CecHybrid](LeanQbe/Claims/Arm64/CecHybrid.lean) |
| **AIGER+RMAP1 CEC Front Door (`CecFrontDoor`)** | **Assembly** — closed (`∀ Host`) | Core, x86-64, Arm64 | `576`-fn AIGER 1.9 + `RMAP1` front door (`2,168 B` / `1,952 B` stack; `20 → TraceEquiv` under `rm.toRegCorr` assuming matching initial states, `10 → MiterNonEquiv`, kernel `emit_eq`, conditional `.o` `.text` `obj_sound`, `L=0`/`L=1` witnesses) | [Core/CecFrontDoor](LeanQbe/Claims/Core/CecFrontDoor.lean), [X64/CecFrontDoor](LeanQbe/Claims/X64/CecFrontDoor.lean), [Arm64/CecFrontDoor](LeanQbe/Claims/Arm64/CecFrontDoor.lean) |
| **Vendor-ISA Assemblers (`AsmV2`)** | **Assembly** — vendor-ISA encoder/decoder + closed `byteSem` `Realization` | x86-64, Arm64 | `Amd64/AsmV2` (`292` verbatim Intel XED blocks, `XedKrakenDecodeRel`) & `Arm64/AsmV2` (`148` Arm `ISA_A64_xml` rows), host-free `byteSem` (`stepB`/`ByteSteps`) + `abiClean`-checked `Collatz` / `LratBytes` / `Curve25519Limbs` / `Arisca` realizations | [X64/AsmV2](LeanQbe/Claims/X64/AsmV2.lean), [Arm64/AsmV2](LeanQbe/Claims/Arm64/AsmV2.lean), [X64/ByteSem](LeanQbe/Claims/X64/ByteSem.lean), [Arm64/ByteSem](LeanQbe/Claims/Arm64/ByteSem.lean) |
| **WP-Guarded Native Execution & `runExec`** | **Assembly** — host-free `byteSem` + `.interp` / `.kernelOnly` + `Std3Guard` | Core, x86-64, Arm64 | W^X loader (`LeanQbeNative`), unified `runExec` + `0`-axiom `probeExec` dispatching `.auto` JIT (`byteSem`), verified QBE interpreter (`.interp` / W^X fallback / `host/none`), and `.kernelOnly` (`≤ std3`), plus `NatBytes` & `Std3Guard` | [ExecConfig](LeanQbe/T/Native/ExecConfig.lean), [Portable](LeanQbe/T/Native/Portable.lean), [Std3Guard](LeanQbe/T/Native/Std3Guard.lean) |
| **Vibesat GF(2) + `VXG1` Verifier** | **QBE** host `ModuleOk` + **Assembly** guest-parametric | Core, x86-64, Arm64 | `472`-fn host `ModuleOk` & dual **SAT + UNSAT** soundness (`20 → Unsat`, `10 → ∃ α, Sat α`), `VXG1` verifier WP + accepting `3v8c` witness, dual-arch parametric host certs (`1,864 B` / `1,648 B` host stack) | [Core/VibesatGf2](LeanQbe/Claims/Core/VibesatGf2.lean), [X64/Vibesat](LeanQbe/Claims/X64/Vibesat.lean), [Arm64/Vibesat](LeanQbe/Claims/Arm64/Vibesat.lean) |
| **Lean `LCNF` Runtime & First-Order Pipeline** | **QBE** pipeline + **Assembly** — closed (`∀ Host`) | Core, x86-64, Arm64 | `80`-fn pure-C0 runtime (`≤ 272 B` stack, `∀ Host`), Perceus RC checker (`≤` monotonicity), first-order lowering, composed `lean_fn_compiled_{x64,arm64}` (`∀ Host`), `5` E2E specs + `cert.host` non-allocating runs | [Core/Lcnf](LeanQbe/Claims/Core/Lcnf.lean), [X64/LcnfRuntime](LeanQbe/Claims/X64/LcnfRuntime.lean), [Arm64/LcnfRuntime](LeanQbe/Claims/Arm64/LcnfRuntime.lean) |
| **Systems & Crypto Kernels** | **Assembly** — closed (`∀ Host`) | x86-64, Arm64 | ChaCha20 single-block permutation (RFC 8439 vector), Curve25519 primitives (`mul4x4`, `addMod25519`, `subMod25519`), Union-Find per-op triples (functional only; no CT claim) | [X64/Kernels](LeanQbe/Claims/X64/Kernels.lean), [Arm64/Kernels](LeanQbe/Claims/Arm64/Kernels.lean) |

---

## Core Architecture: Compiler, Frontends & Assemblers

### Typed SSA IR, Separation-Logic WP & Compositional Linking

Programs have two equivalent representations: a typed PHOAS IR ([IL.lean](LeanQbe/T/IL.lean)) for
reasoning and a first-order de Bruijn flat IR ([Flat.lean](LeanQbe/T/Flat.lean)) for fast
compilation, linked by exact compilation parity (`compileModuleFlat_eq` in
[Claims/Core/Compiler.lean](LeanQbe/Claims/Core/Compiler.lean)).
[WP.lean](LeanQbe/T/WP.lean) defines total-correctness weakest preconditions (`Func.wp`,
`ModuleOk`) over 64-bit byte-addressed memory (`Mem 64`) and separation-logic assertions (`⋆`,
`region`, `bytes`, `cell64`, restated in
[Claims/Core/MachineModel.lean](LeanQbe/Claims/Core/MachineModel.lean)).

The verified compiler ([Main.lean](LeanQbe/T/Main.lean), [MainFlat.lean](LeanQbe/T/MainFlat.lean))
runs four proved stages—(1) early SSA optimization (`Func.earlyOpt`), (2) target legalization
([Legal.lean](LeanQbe/T/Legal.lean)), (3) mid/late optimization (division strength reduction, load
forwarding, range propagation, LICM, loop rotation, conditional threading, tail duplication), and
(4) verified spill/rematerialization checking, graph-coloring allocation, and SysV x86-64
(scalar + 128-bit `v4i32` SIMD for ChaCha20, plus experimental `.s`-only AVX2/AVX-512; `AsmV2`
and the solver/checker certificates are scalar) or AAPCS64 AArch64 instruction selection.
Multi-module and recursive SCC artifacts compose without recompilation via `LinkedCert` and
`SegChunks` ([MainCertCore.lean](LeanQbe/T/MainCertCore.lean),
[MainCertSeg.lean](LeanQbe/T/MainCertSeg.lean), [LinkScc.lean](LeanQbe/T/LinkScc.lean)).

Most large verified applications are written in **Extended C0**
([Frontend/C0.lean](LeanQbe/T/Frontend/C0.lean)), supporting SysV LP64 structs and bitfields, and
verified with the **`FrameCalc`** separation-logic tactic suite
([FrameCalc.lean](LeanQbe/T/Logic/FrameCalc.lean), [guide](docs/framecalc_guide.md)). C0 has no
independent C99 semantics: programs take their formal meaning from the elaborated SSA IR (with
proved SSA well-formedness in [ToFlat.lean](LeanQbe/T/Frontend/C0/ToFlat.lean)).

### Pure-Lean Assemblers & Vendor-ISA Assemblers (`Amd64/AsmV2` & `Arm64/AsmV2`)

- **Clean-slate vendor-ISA assemblers (`Amd64/AsmV2` & `Arm64/AsmV2`):**
  - **x86-64 ([Claims/X64/AsmV2.lean](LeanQbe/Claims/X64/AsmV2.lean)):** Grounded directly in `292`
    verbatim Intel XED blocks (`XedKrakenDecodeRel`, `CodeBlobRefinesProg`), providing zero-reproof
    `LinkedCert`/`LinkedCertScc` lifting onto operational `CodeImage.Spec` and a closed
    `LratBytes` `Realization` (`lratX64_spec`, `0` `hbuild` hypotheses, relocation-free `CodeImage`).
  - **AArch64 ([Claims/Arm64/AsmV2.lean](LeanQbe/Claims/Arm64/AsmV2.lean)):** Grounded directly in
    `148` official Arm `ISA_A64_xml` `<regdiagram>` rows across `17` pairwise-disjoint groups
    ([ArmXmlSpec.lean](LeanQbe/T/Arm64/AsmV2/ArmXmlSpec.lean)), with direct `ArmMatchesKraken`
    correspondence ([ArmMatchesKraken.lean](LeanQbe/T/Arm64/AsmV2/ArmMatchesKraken.lean)) auditing
    `TBZ`/`TBNZ` width erasure, `LDRB`/`STRB` `S`-bit scaling, `DecodeBitMasks` logical immediates,
    and `SP`/`XZR` disambiguation, zero-reproof `LinkedCert` lifting (`lratArm64_spec`, `0`
    `hbuild`), and `100%` byte-for-byte parity in [Arm64AsmV2Test.lean](LeanQbeTest/T/Arm64AsmV2Test.lean) against
    `aarch64-linux-gnu-as` and `llvm-objdump` across all `148/148` rows and **`8,935` compiled
    instructions** (`7,991` default across `16` programs including `KissatPlain` and `LratBytes` +
    `944` `RelaxChoices` NOP-padded instructions).
- **ELF64 emission (`AsmV2/ElfLower`):** Pure-Lean assemblers emit ELF64 `.o` objects
  ([Elf64.lean](LeanQbe/T/Asm/Elf64.lean)) packed into `.a` archives via toolchain `llvm-ar`,
  routing both x86-64 and AArch64 ELF64 emission directly through
  [Amd64/AsmV2](LeanQbe/Claims/X64/AsmV2.lean) and
  [Arm64/AsmV2](LeanQbe/Claims/Arm64/AsmV2.lean).

---

## Verified SAT Solvers (`KissatFidelity` & `KissatPlain`)

- **`KissatFidelity` (`454` C0 functions):** [Claims/X64/KissatFidelity.lean](LeanQbe/Claims/X64/KissatFidelity.lean)
  (`1,816 B` stack) and [Claims/Arm64/KissatFidelity.lean](LeanQbe/Claims/Arm64/KissatFidelity.lean)
  (`1,600 B` stack) prove layout-polymorphic **Assembly** (Kraken directive-level) **dual SAT +
  UNSAT soundness**: `kissat_solve_bytes` terminates on all inputs and fuels, restores callee-saved
  registers and heap framing, returns `ret ∈ {0, 10, 20}`, and guarantees both `ret = 20 → ∃ cnf,
  parseDimacs bytes = some cnf ∧ cnf.Unsat` and `ret = 10 → ∃ cnf α, parseDimacs bytes = some cnf ∧
  cnf.Sat α` (verified in-solver via `kissat_check_model`, with shared DIMACS TCB restated and
  round-tripped in [Claims/Core/Dimacs.lean](LeanQbe/Claims/Core/Dimacs.lean)). Concrete witnesses
  on both ISAs prove `ret = 20` on `(x1) ∧ (¬x1)` (`run_unsat`), on `PHP(3,2)` (`run_unsat_php`,
  via `kissat_lucky`), and on a `3`-variable/`8`-clause formula exercising genuine CDCL search
  (`run_unsat_cdcl`: `conflicts = 5`, `decisions = 3`, `learned_lits = 2`, `inconsistent = 1`),
  plus a concrete SAT witness (`run_sat`, `ret = 10`). `fid_{x64,arm64}_emit_eq` and conditional
  `fid_{x64,arm64}_obj_sound_aligned` (`loopAlign = true`, alongside `fid_{x64,arm64}_obj_sound`
  for `loopAlign = false`, `relocs = []`) tie `--emit obj-certified` directly to `fullCert`. Under
  LeanQbe's Zero-LRAT design, Kissat does not emit LRAT proofs for `LratBytes`.
- **`KissatPlain` (`59` functions):** [Claims/X64/KissatPlain.lean](LeanQbe/Claims/X64/KissatPlain.lean)
  and [Claims/Arm64/KissatPlain.lean](LeanQbe/Claims/Arm64/KissatPlain.lean) prove layout-polymorphic
  **Assembly** **dual SAT + UNSAT soundness** (`ret = 20 → cnf.Unsat`, `ret = 10 → ∃ α, cnf.Sat α`,
  `≤ 2,048 B` stack) with concrete accepting SAT (`(x1)`) and UNSAT (`(x1) ∧ (¬x1)`) witnesses on
  both ISAs.

### Dual-Architecture `obj-certified` Benchmark (Suite A, `N = 1,207 @ 30.0 s`)

At `eb5b9fc43` (`454`-fn Kissat V2), we benchmarked upstream Kissat 4.0.4 (`C1`, `clang -O3`),
same-source `C0-direct` (`clang -O3`), and `LeanQbe.T obj-certified` (`--emit obj-certified`,
linking the certified ELF64 `.text` array matching `fid_{x64,arm64}_emit_eq` and conditional
`fid_{x64,arm64}_obj_sound{,_aligned}`) with `loopAlign = false` and `loopAlign = true` across
Suite A (`N = 1,207 @ 30.0 s`: Stage 1 `140 × 3` medians + Stage 3 `1,067 × 1`). Across all runs on
both architectures, there were `0` cross-solver or cross-ISA disagreements, `0` model errors,
`100%` 36-key algorithmic parity (`1,148/1,148` for `C0-direct == obj` and `1,149/1,149` for
`obj == aligned` on AMD EPYC Zen 5; `1,145/1,145` on Arm Neoverse-V2), and `0` non-NOP instruction
differences between `loopAlign = false` and `loopAlign = true` (`99,986` on x86-64, `90,742` on
AArch64):

| Architecture (`N = 1,207`, `@ 30.0 s`) | Pipeline | Solved (`%`) | UNSAT | `PAR-2` | vs. `C1` (`W-GM`) | vs. `C0-direct` (`W-GM`) | Solver `.text` |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **x86-64** (AMD EPYC Zen 5) | `C1` (upstream 4.0.4 `clang -O3`) | `1,162` (`96.27%`) | `604` | `3.863 s` | `1.0000×` | `0.9681×` | `1,006,845 B` *(bin)* |
| | `C0-direct` (`clang -O3`) | `1,149` (`95.19%`) | `603` | `4.640 s` | `1.0329×` | `1.0000×` | `360,792 B` |
| | `LeanQbe.T obj-certified` (`loopAlign=false`) | `1,149` (`95.19%`) | `603` | `4.672 s` | `1.0669×` | `1.0344×` | `400,633 B` |
| | **`LeanQbe.T obj-certified` (`loopAlign=true`)** | **`1,150`** (`95.28%`) | **`604`** | **`4.634 s`** | **`1.0558×`** | **`1.0235×`** | `408,881 B` |
| **AArch64** (Arm Neoverse-V2) | `C1` (upstream 4.0.4 `clang -O3`) | `1,154` (`95.61%`) | `598` | `4.468 s` | `1.0000×` | `1.0743×` | `769,128 B` *(bin)* |
| | `C0-direct` (`clang -O3`) | `1,146` (`94.95%`) | `603` | `4.917 s` | `0.9308×` | `1.0000×` | `356,272 B` |
| | `LeanQbe.T obj-certified` (`loopAlign=false`) | `1,145` (`94.86%`) | `602` | `5.028 s` | `1.0006×` | `1.0746×` | `363,168 B` |
| | **`LeanQbe.T obj-certified` (`loopAlign=true`)** | `1,145` (`94.86%`) | **`602`** (`+4`) | `5.017 s` | **`0.9954×`** | **`1.0691×`** | `374,576 B` |

Verified `loopAlign = true` improves `obj-certified` by `-1.05%` (`0.9895× W-GM`) on AMD EPYC
Zen 5 (`1.0558×` vs. `C1`, `1.0235×` vs. `C0-direct`, tying `C1` on UNSAT `604/638`) and `-0.51%`
(`0.9949× W-GM`) on Arm Neoverse-V2, reaching **`0.9954× W-GM` vs. `C1`** (faster than upstream
Kissat 4.0.4 `clang -O3`) with **`+4` UNSAT solves** (`602` vs. `598`).

### Historical Compiler Comparison (`76,239`-CNF Archive, `@ 15 s`, `.s` `--allow-uncertified`)

To compare `LeanQbe.T`'s verified backend with Clang 21 (`-O3`) at full archive scale, we
benchmarked four statically linked Kissat 4.0.4 builds on `76,239` CNFs (`15 s` timeout, commit
`e618f7d0`) with zero answer disagreements across builds and ISAs. These historical binaries used
`--allow-uncertified` `.s` emission rather than `--emit obj-certified`. Commit pins and raw data:
[benchmark_provenance.md](docs/benchmark_provenance.md).

![Verified Kissat Dual-Architecture 4-Way Survival Curves — Full Archive (N = 76,239)](img/kissat_dual_arch_survival_76239.svg)

| Architecture (`N = 76,239`, `@ 15 s`) | Pipeline | Solved (`%`) | SAT / UNSAT | `PAR-2` | vs. Lowered IR (`W-GM / W-AM`) | vs. Extracted C0 (`W-GM / W-AM`) | vs. Upstream C (`W-GM / W-AM`) | Solver `.text` |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **x86-64** (AMD EPYC Zen 5) | Upstream C (`clang -O3`) | `63,335` (`83.07%`) | `55,927 / 7,408` | `5.403 s` | — | — | `1.0000× W-GM / 1.0000× W-AM` | — |
| | Extracted C0 (`clang -O3`) | `63,117` (`82.79%`) | `55,775 / 7,342` | `5.474 s` | `0.9736× W-GM / 0.9668× W-AM` | `1.0000× W-GM / 1.0000× W-AM` | `0.9968× W-GM / 1.0584× W-AM` | `329.1 KB` |
| | Lowered IR (`clang++ -O3`) | `63,065` (`82.72%`) | `55,743 / 7,322` | `5.495 s` | `1.0000× W-GM / 1.0000× W-AM` | `1.0272× W-GM / 1.0344× W-AM` | `1.0235× W-GM / 1.0864× W-AM` | `279.8 KB` |
| | **`LeanQbe.T`** | `63,067` (`82.72%`) | `55,742 / 7,325` | `5.496 s` | `1.0049× W-GM / 1.0041× W-AM` | `1.0323× W-GM / 1.0389× W-AM` | `1.0287× W-GM / 1.0933× W-AM` | `359.3 KB` |
| **AArch64** (Arm Neoverse-V2) | Upstream C (`clang -O3`) | `62,921` (`82.53%`) | `55,654 / 7,267` | `5.537 s` | — | — | `1.0000× W-GM / 1.0000× W-AM` | — |
| | Extracted C0 (`clang -O3`) | `62,974` (`82.60%`) | `55,691 / 7,283` | `5.521 s` | `0.9647× W-GM / 0.9138× W-AM` | `1.0000× W-GM / 1.0000× W-AM` | `0.9731× W-GM / 0.9929× W-AM` | `329.8 KB` |
| | Lowered IR (`clang++ -O3`) | `62,791` (`82.36%`) | `55,561 / 7,230` | `5.585 s` | `1.0000× W-GM / 1.0000× W-AM` | `1.0366× W-GM / 1.0944× W-AM` | `1.0073× W-GM / 1.0608× W-AM` | `238.1 KB` |
| | **`LeanQbe.T`** | `62,888` (`82.49%`) | `55,635 / 7,253` | `5.551 s` | `0.9852× W-GM / 0.9550× W-AM` | `1.0213× W-GM / 1.0446× W-AM` | `0.9935× W-GM / 1.0309× W-AM` | `313.8 KB` |

*Metrics: **`PAR-2`** penalizes timeouts at `2×` limit (`30 s`); **`W-GM`** is the geometric mean
of per-instance wall-time ratios on commonly solved instances (`20 ms` floor); **`W-AM`** is the
total wall-time ratio (lower is faster). Harnesses:
[run_4way_stage1.py](bench/kissat/run_4way_stage1.py),
[plot_dual_arch_survival.py](bench/kissat/plot_dual_arch_survival.py).*

---

## Verified Bitblasting (`kbCert`, `baCert`, & `bv_decide_qbe`)

A verified `64`-function C0 bitblaster (`bv_solve_bytes`,
[Claims/Core/Bitblast.lean](LeanQbe/Claims/Core/Bitblast.lean)) targets Lean's standard
`Std.Tactic.BVDecide.BVLogicalExpr.Unsat` (zero private bitvector semantics) and links modularly
without recompiling Kissat or ARiSCA:

- **`kbCert` (`Kissat + Bitblast`, `518` fns, closed Assembly):**
  [Claims/X64/Bitblast.lean](LeanQbe/Claims/X64/Bitblast.lean) and
  [Claims/Arm64/Bitblast.lean](LeanQbe/Claims/Arm64/Bitblast.lean) prove layout-polymorphic UNSAT
  soundness (`kb_{x64,arm64}_unsat_of_host`, `≤ 2,048 B` stack), kernel directive emission equality
  (`kb_{x64,arm64}_emit_eq`), and concrete accepting non-vacuity (`kb_{x64,arm64}_nv_unsat_run` on
  `BCONST false`, plus `kb_{x64,arm64}_nv_absorp_run` and genuine CDCL `kb_{x64,arm64}_nv_cdcl_run`
  on `bv2XorTwice` in [Claims/X64/BitblastKb.lean](LeanQbe/Claims/X64/BitblastKb.lean) and
  [Claims/Arm64/BitblastKb.lean](LeanQbe/Claims/Arm64/BitblastKb.lean)).
- **`baCert` (`Bitblast + ARiSCA + WasmFull`, `114` fns, guest-parametric Assembly, `0` `ModuleOk`
  hypotheses):** Dual-arch zero-recompilation certificates link `arisca{X64,Arm64}WasmFullCert` +
  Bitblast Core + `ArtSolver` (`≤ 32,768 B` proved stack bound on both ISAs), proving
  `ba_{x64,arm64}_unsat_eventually`, kernel `ba_{x64,arm64}_emit_eq`, and `ba_{x64,arm64}_unsat_nv`
  (termination and framing on `nvMiterProgBytes`, without asserting `rax = 20`) parametric over
  any validated acyclic `.wasm` guest `LinkedCertScc` (`≤ 30,720 B` stack).
- **Experimental `bv_decide_qbe` tactic ([BvDecideQbePlugin.lean](bv_decide_qbe/BvDecideQbePlugin.lean)):**
  Passes **`59/59`** applicable upstream Lean 4 `bv_decide` tests
  ([run_upstream_suite.py](bv_decide_qbe/scripts/run_upstream_suite.py); default `arisca := false`)
  in both `upstream` (`0.881× W-GM / 0.914× W-AM`) and `enhanced` (`0.894× W-GM / 0.882× W-AM`,
  lower is faster) presets vs. upstream `bv_decide`, using pure-Lean ELF64 `.o` + `.a` emission (no
  host `cc`/`as`/`ar`) and optionally dispatching algebraic miters (`bv_decide_qbe.arisca`) to
  bundled **`libarisca_qbe.so`** (`baCert` host + `T/Wasm`-lowered `arisca_wasm_solve_aig` guest,
  reusable zero-copy `WasmArena` FFI in
  [AriscaFFI.lean](bv_decide_qbe/BvDecideQbe/AriscaFFI.lean), audited live via
  [so_layout_audit.sh](bv_decide_qbe/scripts/so_layout_audit.sh) `--arisca` and
  [AriscaTest.lean](bv_decide_qbe/BvDecideQbeTest/AriscaTest.lean)). *Trust boundary:* mints a
  per-goal conclusion axiom (`_leanqbe.bv_solve.ax`) outside `kbCert`/`baCert`'s kernel cone; `.aot`
  omits binary digest checks; ELF64 serialization, linking, and relocatable (`relocs ≠ []`) objects
  sit outside closed `AsmV2` hypotheses (closed `relocs = []` lowering with `loopAlign = true` and
  `bindDefinedGlobalsLocally = true` is proved sound via `lowerDirectives_closed_sound_aligned` in
  `Amd64/AsmV2` and `lowerDirectives_closed_sound` in `Arm64/AsmV2`).

---

## ARiSCA Algebraic Verifier & WebAssembly SFI Sandboxing

### Verified Checker & Wasm Isolation

- **Pure-Lean kernel verifier (`Claims/Core/Arisca.lean`):** Proves `checkArt_sound` in `ℤ / 2^|O|`
  (`BitVec g.outs.length`) alongside `decide +kernel` witnesses verifying a `4×4` unsigned array
  multiplier, an `8×8` signed radix-4 Booth multiplier (`25` `FLIP` ops), and mutant rejection.
- **Standalone C0 ARiSCA checker (`45` fns, closed Assembly):**
  [Claims/X64/Arisca.lean](LeanQbe/Claims/X64/Arisca.lean) (`704 B` stack) and
  [Claims/Arm64/Arisca.lean](LeanQbe/Claims/Arm64/Arisca.lean) (`672 B` stack) prove
  layout-polymorphic soundness (`check_bytes_{x64,arm64}_correct`, where the claim kind
  `wordAt artBytes 2` is read from the certificate), certificate-opaque unsigned (`spec = 0`) and
  signed (`spec = 1`) multiplier corollaries fixing that word by hypothesis with `AigRep.outs_wf`
  (`g.I % 2 = 0`, `1 ≤ |O| ≤ 128`), plus **both** unconditional accepting (`20#64` on a `2×2`
  unsigned multiplier) and unconditional rejecting (`0#64` on `[0,0,0,0]`) witnesses on both ISAs.
  [Claims/X64/ByteSem.lean](LeanQbe/Claims/X64/ByteSem.lean) and
  [Claims/Arm64/ByteSem.lean](LeanQbe/Claims/Arm64/ByteSem.lean) lift the standalone `45`-fn
  checker onto closed host-free `byteSem` (`Realization byteSem ariscaUnit` via chunked
  `ImageCheck`, `abiClean` checked, plus `ByteSteps` accept `20#64` & reject `0#64` `Returns`
  witnesses).
- **WebAssembly SFI (`Claims/{Core,X64,Arm64}/WasmSfi.lean`, `Claims/{X64,Arm64}/WasmSfiBulk.lean`):**
  [Claims/Core/WasmSfi.lean](LeanQbe/Claims/Core/WasmSfi.lean) proves universal **QBE** IR
  host-memory & isolated aux-state isolation for **every** validated freestanding (zero-WASI)
  `.wasm` module (`wasm_preserves_host_mem`, `wasm_preserves_host_mem_state`,
  `lowerModule_state_moduleOk`, `decodeAndLowerWasm_semScc`,
  `decodeNormalizeAndLowerWasm_semScc`, `decodeNormalizeAndLowerWasm_state_semScc`, plus concrete
  status-`0` and status-`1` witnesses; [OrderAcyclic.lean](LeanQbe/T/Wasm/OrderAcyclic.lean) adds
  universal syntactic topological-order acyclicity `lowerModule_order_checkAcyclic`).
  [Claims/X64/WasmSfi.lean](LeanQbe/Claims/X64/WasmSfi.lean) and
  [Claims/Arm64/WasmSfi.lean](LeanQbe/Claims/Arm64/WasmSfi.lean) prove closed arbitrary-`Host`
  **Assembly** SFI safety (including out-of-bounds calls) for a `3`-function multi-chunk Wasm
  guest, while [Claims/X64/WasmSfiBulk.lean](LeanQbe/Claims/X64/WasmSfiBulk.lean) and
  [Claims/Arm64/WasmSfiBulk.lean](LeanQbe/Claims/Arm64/WasmSfiBulk.lean) prove closed static-oracle
  arbitrary-`Host` **Assembly** safety for `4` bulk-memory & growth operations (`memory.size`,
  `memory.grow`, `memory.fill`, `memory.copy`, plus adversarial `u32` wraparound OOB). SFI proves
  memory safety and host isolation, *not* functional conformance to the Wasm specification (which
  is tested differentially against V8 in [run_wast_diff.py](test/wasm_spec/run_wast_diff.py)).
- **Wasm-sandboxed ARiSCA host & materialized `WasmGuest` (`AriscaCertWasmFull`,
  `AriscaCertWasmGuest`, & `Native.AriscaWasmShipped`):** Links the `45`-fn checker with `2` host
  wrappers (`≤ 32,768 B` stack) parametrically over any validated acyclic `.wasm` guest
  (`≤ 30,720 B` stack). The `310`-fn C++20 `WasmGuest` certificate (`guest{X64,Arm64}CertScc`) is
  materialized on both x86-64 (`6,352 B` guest stack) and Arm64 (`5,440 B` guest stack) in
  [Claims/X64/AriscaWasm.lean](LeanQbe/Claims/X64/AriscaWasm.lean) and
  [Claims/Arm64/AriscaWasm.lean](LeanQbe/Claims/Arm64/AriscaWasm.lean) (discharging the guest
  hypotheses on `guestWm`; correspondence to the shipped `.wasm` binary comes from `build_wasm.py`,
  not a kernel proof), and [AriscaWasmShipped.lean](LeanQbe/T/Examples/Native/AriscaWasmShipped.lean)
  packages the real `310`-fn `guestWm` + `115`-fn `baNativeHostMod` into the closed arch-free
  `425`-fn `shippedAriscaWasmUnit` (`QbeUnit`, `QbeCallSpec`, `NativeProc`, and
  `@[interp_realization]` `shippedAriscaInterpReal`, `0` guest hypotheses), while Assembly `baCert`
  and `Vibesat` remain guest-parametric (see
  [wasm_sfi_arisca_status.md](docs/reports/wasm_sfi_arisca_status.md)).

### `619`-Circuit `64×64` Multiplier Benchmark (`@ 10,000 s`, AMD EPYC Zen 5)

Observed end-to-end runs on the `619`-circuit `64×64` `Multiplier-Benchmark` suite (`310` unsigned,
`309` signed; `10,000 s` timeout matching the ARiSCA paper; `128 GiB` `RLIMIT_AS` for upstream
Rust vs. strict `.checked` `3,968 MiB` Wasm32 linear-memory cap + `8,192 MiB` C0 work buffer):

| Configuration (`@ 10,000 s`, AMD EPYC Zen 5) | Solved (`U / S`) | `PAR-2` | `bp16-*` | C0 Checked (`rc = 20`) | vs. Paper-Exact Wall (`W-GM / W-AM`) | vs. Paper-Exact CPU (`W-GM / W-AM`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| Upstream Rust HEAD (`9`T, `128 GiB`) | `576/619` (`288 / 288`) | `1,419.67 s` | `0/36` | `0` | — | — |
| Upstream Rust paper-exact (`7`T `-e adder`, `128 GiB`) | `583/619` (`292 / 291`) | `1,206.53 s` | `1/36` | `0` | `1.000× W-GM / 1.000× W-AM` | `1.000× W-GM / 1.000× W-AM` |
| **LeanQbe Wasm32-SFI + C0** (`1`T, `< 4 GiB` `.checked`) | **`604/619`** (`303 / 301`) | **`543.36 s`** | `24/36` | **`604/604`** | **`6.820× W-GM / 0.727× W-AM`** (`n = 580`) | **`37.640× W-GM / 3.689× W-AM`** |
| **LeanQbe Native C++20 + C0** (`1`T) | **`605/619`** (`304 / 301`) | **`498.91 s`** | `24/36` | **`605/605`** | **`9.184× W-GM / 0.909× W-AM`** (`n = 581`) | **`50.301× W-GM / 4.640× W-AM`** |

*Higher ratios are faster (`upstream / LeanQbe`). Only **one circuit** (`unsigned/multgen/bp8-ct-ks`)
separates strict `< 4 GiB` Wasm32-SFI (`604/619`) from Native (`605/619`); same-host Wasm32
overhead vs. Native is `1.357× W-GM / 1.360× W-AM` (`n = 604`). `W-AM < 1.0×` on wall time
reflects `5` hard `bp8-*-ks` circuits solved sequentially on `1` thread vs. `7`-thread upstream
parallelism (`3.689×–4.640× W-AM` faster in CPU-seconds). In Native mode, one circuit
(`signed/genmul/sp-dt-csf`) was rejected by the C0 checker (`rc = 0`) and is counted strictly as
unsolved. On an `80`-problem algebraic bitvector suite
([run_wasm_tactic_bench.py](bench/arisca/run_wasm_tactic_bench.py)), the experimental
`arisca_wasm_decide` tactic solves `80/80` vs. `56/80` for `bv_decide` (`PAR-2 1.36 s` vs.
`7.86 s` at `12 s`; `0.626× W-GM / 0.318× W-AM`, lower is faster), minting a per-goal tactic axiom
and invoking host `python3`/`cc` on cache miss.*

---

## Proof Checking & Equivalence Checking (`LratBytes`, `Cec`, & `Vibesat`)

- **Full Binary LRAT checker (`LratBytes`, closed Assembly):**
  [Claims/X64/Lrat.lean](LeanQbe/Claims/X64/Lrat.lean) and
  [Claims/Arm64/Lrat.lean](LeanQbe/Claims/Arm64/Lrat.lean) compile a raw QBE-IR untrusted-bytes
  full Binary LRAT (`RUP + RAT + deletion`) checker (`≤ 2,048 B` stack) proving unconditional
  termination, layout-polymorphic UNSAT soundness (`ret = 1 → ∃ cnf, parseDimacs bytes = some cnf
  ∧ cnf.Unsat`), a parser-free `ValidDimacsCnf` corollary, and concrete RUP+del (`1#64`) and
  reject (`0#64`) witnesses on both ISAs—paired with closed zero-`hbuild` `Realization`s and
  non-RUP RAT `Returns` witnesses in [X64/AsmV2](LeanQbe/Claims/X64/AsmV2.lean) and
  [Arm64/AsmV2](LeanQbe/Claims/Arm64/AsmV2.lean).
- **Zero-LRAT Equivalence Checking (`Cec`, `CecFrontDoor`, & `CecHybrid`, QBE & Assembly):**
  - **Closed dual-arch `Cec` (Assembly):** [Claims/X64/Cec.lean](LeanQbe/Claims/X64/Cec.lean)
    (`2,120 B` stack) and [Claims/Arm64/Cec.lean](LeanQbe/Claims/Arm64/Cec.lean) (`1,904 B` stack)
    lift the `556`-function Kitten+Kissat checker ([Claims/Core/Cec.lean](LeanQbe/Claims/Core/Cec.lean),
    `0` externs, `0` `ModuleOk` hypotheses) to layout-polymorphic Kraken **Assembly** (`FnSpec`),
    kernel `emit_eq`, proving equivalence (`ret = 20 → MiterEquiv`) and non-equivalence
    (`ret = 10 → MiterNonEquiv`) soundness alongside concrete `20#64` accept, `10#64` CEX,
    Tier-1 Kitten (`2`-PI/`2`-gate), and Tier-2 Kissat (`xor6`) witnesses on both ISAs.
  - **AIGER 1.9 + `RMAP1` Front Door (`CecFrontDoor`, QBE & Assembly):**
    [Claims/Core/CecFrontDoor.lean](LeanQbe/Claims/Core/CecFrontDoor.lean),
    [Claims/X64/CecFrontDoor.lean](LeanQbe/Claims/X64/CecFrontDoor.lean) (`2,168 B` stack), and
    [Claims/Arm64/CecFrontDoor.lean](LeanQbe/Claims/Arm64/CecFrontDoor.lean) (`1,952 B` stack,
    `≤ 2,048 B`) link a `20`-fn C0 AIGER 1.9 + `RMAP1` front door onto the `556`-fn CEC kernel
    (`576` fns, `0` externs, `0` `ModuleOk` hypotheses), proving arbitrary-`Host` `FnSpec`, kernel
    `emit_eq`, conditional `.o` `.text` `obj_sound` (`loopAlign = false`, `relocs = []`), and
    concrete `L = 0` accept (`20#64`), `L = 0` CEX (`10#64`), and `L = 1` sequential accept
    (`20#64`) witnesses (`cec_pair_cli`). *Scope caveats:* sequential `20#64 → TraceEquiv` assumes
    matching initial latch states under `rm.toRegCorr` (latch reset values are parsed by
    `parseAigerSeq` but not checked by `buildStepMiterProb`), `rm.piConsts` input assumptions form
    part of the specification, and `10#64` witnesses step-miter non-equivalence.
  - **Hybrid `CecHybrid` (QBE & Assembly):** [Claims/Core/CecHybrid.lean](LeanQbe/Claims/Core/CecHybrid.lean),
    [Claims/X64/CecHybrid.lean](LeanQbe/Claims/X64/CecHybrid.lean), and
    [Claims/Arm64/CecHybrid.lean](LeanQbe/Claims/Arm64/CecHybrid.lean) verify all `53/53` hybrid C0
    functions (`39` core + `14` `ArtBridge`) and link them with Bitblast+ARiSCA and deduplicated
    Kissat into a `620`-function module (`0` `ModuleOk` hypotheses, `0` LRAT externs, sole extern
    `arisca_wasm_solve_aig`), proving guest-parametric **QBE** and **Assembly** soundness over any
    `decodeNormalizeAndLowerWasm`-validated `.wasm` guest `LinkedCertScc` (`≤ 30,720 B` stack,
    `31,120 B` host stack bound `≤ 34,816 B`), kernel `emit_eq`, and `768 B` **QBE** slab witnesses.
  - **Measured CEC v2 Capabilities & Limits:**
    - *Parametric adder scaling (`bv_decide_qbe.cec`, `8..4096` bits):* Across `13` verified
      `BitVec w` hardware adder families (`<= std3`), the compiled CEC checker (`libcec_qbe.so`)
      solved `9/9` adder pairs cleanly through `w = 512`, `6/9` at `w = 1024`, and `3` pairs up
      to `w = 4096`, and caught `15/15` mutated carry and rare-Trojan bugs up to `w = 2048` (used
      as a non-minting pre-filter that delegates `UNSAT` theorem certification to
      `Kissat`/`ARiSCA`; per-pair timings in
      [benchmark_provenance.md](docs/benchmark_provenance.md)).
    - *Yosys / ABC logic-optimizer fuzzing:* Differential CEC fuzzing found 2 soundness bugs in
      Yosys 0.65 (`opt_muxtree`, `wreduce; arith_tree`), both fixed upstream; a follow-up campaign
      of ~5,900 evaluations found no further bugs and no disagreement with `yosys-abc cec`
      ([details](docs/benchmark_provenance.md)).
    - *Mid-circuit wide (`16–32b`) & MAC-fused Hybrid CEC:* Automatic cut-cone hybrid CEC
      (`libcec_qbe` + ARiSCA) achieved `240/240` (`100%`) across MAC fusion pipelines (`med
      668.7 ms`), `20/21` head-to-head passes (`med 1.86 s`) vs. `0/21` for pure SAT and `0/21` for
      `yosys-abc &cec`, and `0/112` adversarial false accepts (`112/112` caught). On the broader
      `184`-benchmark Yosys/ABC multiplier-CEC suite, pre-ART sweeping, minimal-frontier DAG
      detection, and outer XOR peeling (`tools/cec/`) solve **`98/184`** with `12/12` bug-mutant
      detection and `0` false accepts; structural gaps remain on heavy whole-netlist resynthesis
      and LUT4 technology mapping.
- **Vibesat GF(2) (`Claims/Core/VibesatGf2.lean`, `Claims/{X64,Arm64}/Vibesat.lean`):** Proves
  **QBE** `472`-function host `ModuleOk` with **dual SAT + UNSAT soundness** (`20 → Unsat`,
  `10 → ∃ cnf α, Sat α`), `VXG1` witness-verifier WP soundness (`vibesat_verify_vxg1_wp`) with
  concrete accepting witnesses (`vibesat_verify_vxg1_accept_nv`, `vibesat_commit_vxg1_accept_nv` on
  `3v8c + 212 B VXG1`), and dual-arch **Assembly** guest-parametric host certificates (`1,864 B`
  x86-64 / `1,648 B` Arm64 host stack, `vibesat_{x64,arm64}_run_unsat`) carrying `12–16`
  undischarged guest hypotheses (`12` for arbitrary `Host`, `16` on `vibesatClosedHost`).

---

## WP-Guarded Native Execution, Verified Interpreter & Kernel Reduction

LeanQbe includes a minimal, mechanism-agnostic execution stack designed to replace ad-hoc
conclusion axioms with WP-verified execution observations across native JIT, a compiled verified
QBE interpreter, and pure Lean kernel reduction:

- **Zero-dependency native loader (`native/`, `LeanQbeNative`):**
  [LeanQbeNative.lean](native/LeanQbeNative.lean) imports `Init` only and exposes `7` `private`
  `@[extern c inline]` primitives totaling **`23` lines of C** (`≤ 40` CI cap enforced by
  [native/check.sh](native/check.sh), zero `import all LeanQbeNative` repo-wide; **`0` unguarded
  in-process C JIT primitives** remain outside this gated boundary and the AOT `.so` FFI boundary).
  Code is loaded under strict W^X (`mmap RW → memcpy → mprotect RX → icache flush`), inputs are
  copied into fresh zeroed private arenas (zero Lean objects enter machine code), and Linux
  x86-64/AArch64 are supported (non-Linux or W^X-restricted hosts fall back automatically when using
  `runExec`).
- **Sound operational `Native.{Spec,Portable}` & closed dual-arch realizations:**
  [Spec.lean](LeanQbe/T/Native/Spec.lean) and [Portable.lean](LeanQbe/T/Native/Portable.lean) pair
  arch-free `NativeProc` (`QbeUnit`, `QbeCallSpec`) and separated read-only inputs / mutable scratch
  buffers (`ScratchSpec`) with an operational `mayReturn` relation (`wp_sound`, `wp_total`,
  `domOk_consistent`), eliminating out-of-domain `False`-equivalence while staying sound under
  nondeterminism. The vendor-ISA `AsmV2` bridges
  ([Amd64/AsmV2/NativeBridge.lean](LeanQbe/T/Amd64/AsmV2/NativeBridge.lean),
  [Arm64/AsmV2/NativeBridge.lean](LeanQbe/T/Arm64/AsmV2/NativeBridge.lean); claims in
  [X64/AsmV2](LeanQbe/Claims/X64/AsmV2.lean), [Arm64/AsmV2](LeanQbe/Claims/Arm64/AsmV2.lean),
  [X64/ByteSem](LeanQbe/Claims/X64/ByteSem.lean), [Arm64/ByteSem](LeanQbe/Claims/Arm64/ByteSem.lean))
  and `{Amd64,Arm64}/Native/Realize.lean` produce closed, host-free dual-arch
  `Realization byteSem`s (`0` `hbuild`, no `host` parameter in `Realization`, `abiClean` enforced
  at realization for `DF`/`MXCSR`/`x18`/`d8–d15`, shrinking Assumption A1 to `CPU = byteSem`)
  for `Collatz`, full-RAT `LratBytes` (with host-free `ByteSteps` RUP+del `1#64`, non-RUP RAT
  `1#64`, and reject `0#64` operational witnesses), multi-entry Curve25519 limb arithmetic
  (`Curve25519Limbs`: `mul4x4_limbs`, `addMod25519_limbs`, `subMod25519_limbs`), standalone
  `45`-fn `Arisca` (`arisca_check_bytes`: `ByteSteps` `20#64` accept + `0#64` reject), and (under
  `LeanQbe/T/{Amd64,Arm64}/Examples/NativeCec{,Fd}.lean`) the `556`-fn `Cec` and `577`-fn
  `CecFrontDoor` checkers.
- **Unified `runExec` & Verified QBE Interpreter (`attest/`, `ExecConfig`):**
  [LeanQbeAttest.lean](attest/LeanQbeAttest.lean) (`134` code lines `≤ 150`, `1` `.axiomDecl` site,
  `0` `evalExpr`/`evalConst`) and [ExecConfig.lean](LeanQbe/T/Native/ExecConfig.lean) expose
  mechanism-agnostic **`LeanQbe.Attest.runExec`** (and a `0`-axiom **`probeExec`** companion for
  Stage-1 search/CEGAR, plus backward-compatible `runAttested`) supporting three modes under one
  interface:
  1. **Native JIT (`.auto` / `.nativeOnly`):** Discovers `@[native_realization]` images for Linux
     x86-64/AArch64 pinned to `LeanQbe.T.{Amd64,Arm64}.Native.ByteSem.byteSem`, minting `_native_obs`.
  2. **Compiled Verified QBE Interpreter (`.interpOnly` / automatic fallback):** On `host/none`
     (`LEANQBE_NATIVE_HOST=none`), `MemoryDenyWriteExecute=yes` (`W^X` denied), or
     `-Dleanqbe.exec.policy=interp`, [Interp.lean](LeanQbe/T/Native/Interp.lean) executes the
     verified flat-IR interpreter with `0` C and `0` ISA assumptions (`0.23–14.02 ms` on
     Curve25519 / `LratBytes` / Collatz), minting `_interp_obs` (which trusts the Lean compiler and
     runtime to evaluate `interpFlatCallBA` faithfully, the same compiler-trust class as
     `native_decide`). Alongside it, the verified compiled bytecode interpreter
     ([FastInterp/Entry.lean](LeanQbe/T/FastInterp/Entry.lean)) reaches `9.34× C` on Kissat
     (`≤ std3`, zero C/unsafe).
  3. **Pure Kernel Reduction (`.kernelOnly`):** Evaluates inside the Lean 4 kernel with **`0` extra
     axioms** (`≤ std3`, verified on `Collatz(27)` in CI).
- **Portable Showcases & 5-Mode CI (`examples/native_{collatz,lrat,limbs,cec}`):**
  [examples/native_collatz](examples/native_collatz/CollatzDemo.lean),
  [examples/native_lrat](examples/native_lrat/LratDemo.lean),
  [examples/native_limbs](examples/native_limbs/Curve25519LimbsDemo.lean), and
  [examples/native_cec](examples/native_cec/README.md) (`556`-fn combinational `NativeCecDemo` /
  `NativeCecCircuitDemo` + `577`-fn AIGER+`RMAP1` `NativeCecFdDemo` + `NativeCecInterpDemo`) are
  arch-free (`0` `LeanQbeNative` or target-ISA imports in demos) and select `host/{x64,arm64,none}`
  at build time. [scripts/native_ci.sh](scripts/native_ci.sh) verifies `collatz`/`lrat`/`limbs`
  across `.auto` native JIT, `-Dleanqbe.exec.policy=interp`, live `MemoryDenyWriteExecute=yes` W^X
  fallback, `host/none`, `.kernelOnly` (`Collatz(27)` `≤ std3`), and `4K`/`64K` page-size
  portability; [examples/native_cec/check.sh](examples/native_cec/check.sh) checks the native and
  `host/none` interpreter CEC demos.
- **`NatBytes` (`SizedBytes`) & Reusable `Std3Guard`:** [NatBytes.lean](LeanQbe/T/Native/NatBytes.lean) encodes
  byte blobs as length-sentineled `Nat` literals (`littleEndian bs + 2^(8*L)`): `1` kernel `Expr`
  node, `1.00×` `.olean` footprint, `O(1)`-heartbeat kernel length/sentinel check
  `(n >>> (8*L)) == 1`, `SizedBytes` wire format, and a verified pure-Lean `O(N log N)` codec
  making no GMP assumptions on either x86-64 or AArch64. [Std3Guard.lean](LeanQbe/T/Native/Std3Guard.lean)
  provides `assert_std3` / `#assert_std3`, `ensureStd3ClosedOfType`, and `Std3Session` (verified
  against adversarial tactic (`fail_if_success`) and programmatic (`expectReject`) negative tests in
  [Std3GuardTest.lean](LeanQbeTest/T/Std3GuardTest.lean), rejecting FVars, MVars, `sorryAx`,
  `nativeEqTrue`, `unsafe`, and `@[implemented_by]` split-brain attacks before execution).

---

## Lean `LCNF` Runtime & Algorithmic Kernels

- **Lean `LCNF` Compiler & Pure-C0 Runtime ([Claims/Core/Lcnf.lean](LeanQbe/Claims/Core/Lcnf.lean),
  [Claims/X64/LcnfRuntime.lean](LeanQbe/Claims/X64/LcnfRuntime.lean),
  [Claims/Arm64/LcnfRuntime.lean](LeanQbe/Claims/Arm64/LcnfRuntime.lean)):** Pairs an `80`-function
  pure-C0 runtime (`≤ 272 B` stack, `lcnf_panic` exit) with Perceus RC checker soundness
  (`perceus_sound`, `HandlesRcSound` `≤` monotonicity, no leak freedom) and first-order SSA lowering (`inFirstOrderFragment`,
  excluding `reset`/`reuse`/`isShared`). Both the `80`-fn runtime (`rtC0Core*_all_fnSpec`) and
  composed first-order E2E (`lean_fn_compiled_{x64,arm64}`), as well as the `5` Arm64 `e2e*`
  pipeline theorems (and `LcnfC0E2ECertX64` on x86-64), target **arbitrary `[hh : Host]`**; only the
  concrete non-allocating demo runs (`rt = 0#64`, `0` heap allocation) and the `5` hand-proved x64
  demos bind `cert.host`. `lcnf_of_lean!` extraction is out-of-kernel, `3` float ops remain
  external, and C `lcnf_rt_init` is unverified.
- **Algorithmic & Crypto Kernels ([Claims/X64/Kernels.lean](LeanQbe/Claims/X64/Kernels.lean),
  [Claims/Arm64/Kernels.lean](LeanQbe/Claims/Arm64/Kernels.lean)):** Closed layout-polymorphic
  **Assembly** functional correctness for a **ChaCha20 single-block permutation** (checked against
  RFC 8439 §2.3.2), **Curve25519 arithmetic primitives** (unreduced `4×4→8`-limb `mul4x4`,
  `addMod25519`, `subMod25519`—not full X25519 scalar multiplication), and **Union-Find**
  per-operation triples (`find`, `union`). **No constant-time or side-channel security is claimed.**

---

## Quick-Start Verification & Reproducibility

Use [scripts/build_bounded.sh](scripts/build_bounded.sh) for memory-bounded Lean builds (`lake
build --wfail` under a cgroup).

```bash
# 1. Fast README link, denylist, manifest & Claims/ hygiene verification (<1 s)
python3 -B scripts/check_readme_claims.py --root . --fast --verify-headlines

# 2. Repository preflight (whitespace, ISA firewall, hub sync, Claims & native TCB guards)
bash scripts/preflight.sh
bash native/check.sh --static-only

# 3. Build audit_axioms, all Claims/ modules (via the three LeanQbeClaims* hubs), and the
#    remaining LeanQbe/T/ & LeanQbeTest/T/ modules indexed in docs/claims.d/*.json; then run
#    the compiled axiom & binder audit (`lake env` sets `LEAN_PATH` for `initSearchPath`)
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- \
  audit_axioms LeanQbeClaimsCore LeanQbeClaimsX64 LeanQbeClaimsArm64 \
  LeanQbe.T.Amd64.LcnfC0E2ECertX64 \
  LeanQbe.T.Examples.Kissat.ExportCnfSummary LeanQbe.T.Examples.Xed.Summary \
  LeanQbeTest.T.KissatPlainAuditX64 LeanQbeTest.T.WasmAuditX64 \
  LeanQbeTest.T.WasmAuditArm64 LeanQbeTest.T.WorkloadsAuditX64 LeanQbeTest.T.WorkloadsAuditArm64
python3 -B scripts/check_readme_claims.py --root . --export-manifest /tmp/claims_manifest.json
timeout 300 lake env .lake/build/bin/audit_axioms --check-binders /tmp/claims_manifest.json

# 4. Run the unified runExec showcases (`Collatz`, full-RAT `LratBytes`, `Curve25519Limbs`, `Cec`)
#    across .auto native JIT, verified interpreter, W^X fallback, host/none, and .kernelOnly
timeout 300 bash -c 'cd examples/native_collatz && lake build && lake lean CollatzDemo.lean'
timeout 300 bash -c 'cd examples/native_lrat && lake build && lake lean LratDemo.lean'
timeout 300 bash -c 'cd examples/native_limbs && lake build && lake lean Curve25519LimbsDemo.lean'
timeout 600 bash -c 'cd examples/native_cec && bash check.sh'
timeout 600 bash scripts/native_ci.sh

# 4b. Newcomer examples (each is a standalone Lake package; see their READMEs)
timeout 600 bash -c 'cd examples/collatz_onefile && lake build && lake lean CollatzOneFile.lean'
timeout 600 bash -c 'cd examples/wordloop && lake build'
timeout 600 bash -c 'cd examples/wordloop_qbe && lake build'

# 5. Build native CLI compilers and emit ELF64 relocatable objects
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- leanqbe leanqbe-arm64
.lake/build/bin/leanqbe --emit=obj -o /tmp/uf.o uf_bench
.lake/build/bin/leanqbe-arm64 --emit=obj -o /tmp/uf_arm64.o uf_bench

# 6. Full or auto-scoped verification gate (builds, audit_axioms, differential tests)
timeout 3600 bash scripts/check.sh
```

### Auditor Entrypoint Map (`LeanQbe/Claims/`, <!-- count:claims_modules -->79<!-- /count --> Modules)

Every module below is `≤ 400` lines, restates its TCB definitions in `section KeyDefinitions`, and
enforces `≤ std3` inline via `#guard_msgs in #print axioms`. All
<!-- count:claims_modules -->79<!-- /count --> `LeanQbe/Claims/` modules (`19` Core = `18` +
`Determinism`, `30` X64, `30` Arm64) are indexed directly in
[docs/claims.d/](docs/claims.d/) (and [docs/claims_meta.json](docs/claims_meta.json); alongside `MainLink`, `LeanLCNF.Sem.E2E`,
`LcnfC0E2ECertX64`, `2` `T/` dev summaries, and `5` `LeanQbeTest/T/` audit modules across `144`
claim entries):

| Scope | Hub | Claim Modules |
| :--- | :--- | :--- |
| **Arch-Free Core (`18`)** | [LeanQbeClaimsCore.lean](LeanQbeClaimsCore.lean) | [MachineModel](LeanQbe/Claims/Core/MachineModel.lean), [Dimacs](LeanQbe/Claims/Core/Dimacs.lean), [Bitblast](LeanQbe/Claims/Core/Bitblast.lean), [Arisca](LeanQbe/Claims/Core/Arisca.lean), [AriscaWitnesses](LeanQbe/Claims/Core/AriscaWitnesses.lean), [Compiler](LeanQbe/Claims/Core/Compiler.lean), [WasmSfi](LeanQbe/Claims/Core/WasmSfi.lean), [CecDefs](LeanQbe/Claims/Core/CecDefs.lean), [Cec](LeanQbe/Claims/Core/Cec.lean), [CecFrontDoor](LeanQbe/Claims/Core/CecFrontDoor.lean), [CecFrontDoor19](LeanQbe/Claims/Core/CecFrontDoor19.lean), [CecHybridDefs](LeanQbe/Claims/Core/CecHybridDefs.lean), [CecHybrid](LeanQbe/Claims/Core/CecHybrid.lean), [AigerWitness](LeanQbe/Claims/Core/AigerWitness.lean), [AigerBmc](LeanQbe/Claims/Core/AigerBmc.lean), [VibesatGf2Defs](LeanQbe/Claims/Core/VibesatGf2Defs.lean), [VibesatGf2](LeanQbe/Claims/Core/VibesatGf2.lean), [Lcnf](LeanQbe/Claims/Core/Lcnf.lean) |
| **SysV x86-64 (`29`)** | [LeanQbeClaimsX64.lean](LeanQbeClaimsX64.lean) | [Machine](LeanQbe/Claims/X64/Machine.lean), [Compiler](LeanQbe/Claims/X64/Compiler.lean), [AsmV2](LeanQbe/Claims/X64/AsmV2.lean), [ByteSem](LeanQbe/Claims/X64/ByteSem.lean), [KissatFidelity](LeanQbe/Claims/X64/KissatFidelity.lean), [KissatFidelityNv](LeanQbe/Claims/X64/KissatFidelityNv.lean), [KissatPlain](LeanQbe/Claims/X64/KissatPlain.lean), [Bitblast](LeanQbe/Claims/X64/Bitblast.lean), [BitblastArisca](LeanQbe/Claims/X64/BitblastArisca.lean), [BitblastKb](LeanQbe/Claims/X64/BitblastKb.lean), [Arisca](LeanQbe/Claims/X64/Arisca.lean), [AriscaWasm](LeanQbe/Claims/X64/AriscaWasm.lean), [Lrat](LeanQbe/Claims/X64/Lrat.lean), [Cec](LeanQbe/Claims/X64/Cec.lean), [CecFrontDoor](LeanQbe/Claims/X64/CecFrontDoor.lean), [CecFrontDoorNv](LeanQbe/Claims/X64/CecFrontDoorNv.lean), [CecFrontDoor19](LeanQbe/Claims/X64/CecFrontDoor19.lean), [AigerWitness](LeanQbe/Claims/X64/AigerWitness.lean), [AigerBmc](LeanQbe/Claims/X64/AigerBmc.lean), [CecHybrid](LeanQbe/Claims/X64/CecHybrid.lean), [CecHybridGuest](LeanQbe/Claims/X64/CecHybridGuest.lean), [WasmSfi](LeanQbe/Claims/X64/WasmSfi.lean), [WasmSfiBulk](LeanQbe/Claims/X64/WasmSfiBulk.lean), [Vibesat](LeanQbe/Claims/X64/Vibesat.lean), [VibesatClosed](LeanQbe/Claims/X64/VibesatClosed.lean), [LcnfRuntime](LeanQbe/Claims/X64/LcnfRuntime.lean), [LcnfRuntimeCore](LeanQbe/Claims/X64/LcnfRuntimeCore.lean), [Kernels](LeanQbe/Claims/X64/Kernels.lean), [DeterminismVibesat](LeanQbe/Claims/X64/DeterminismVibesat.lean) |
| **AAPCS64 Arm64 (`29`)** | [LeanQbeClaimsArm64.lean](LeanQbeClaimsArm64.lean) | [Machine](LeanQbe/Claims/Arm64/Machine.lean), [Compiler](LeanQbe/Claims/Arm64/Compiler.lean), [AsmV2](LeanQbe/Claims/Arm64/AsmV2.lean), [ByteSem](LeanQbe/Claims/Arm64/ByteSem.lean), [KissatFidelity](LeanQbe/Claims/Arm64/KissatFidelity.lean), [KissatFidelityNv](LeanQbe/Claims/Arm64/KissatFidelityNv.lean), [KissatPlain](LeanQbe/Claims/Arm64/KissatPlain.lean), [Bitblast](LeanQbe/Claims/Arm64/Bitblast.lean), [BitblastArisca](LeanQbe/Claims/Arm64/BitblastArisca.lean), [BitblastKb](LeanQbe/Claims/Arm64/BitblastKb.lean), [Arisca](LeanQbe/Claims/Arm64/Arisca.lean), [AriscaWasm](LeanQbe/Claims/Arm64/AriscaWasm.lean), [Lrat](LeanQbe/Claims/Arm64/Lrat.lean), [Cec](LeanQbe/Claims/Arm64/Cec.lean), [CecFrontDoor](LeanQbe/Claims/Arm64/CecFrontDoor.lean), [CecFrontDoorNv](LeanQbe/Claims/Arm64/CecFrontDoorNv.lean), [CecFrontDoor19](LeanQbe/Claims/Arm64/CecFrontDoor19.lean), [AigerWitness](LeanQbe/Claims/Arm64/AigerWitness.lean), [AigerBmc](LeanQbe/Claims/Arm64/AigerBmc.lean), [CecHybrid](LeanQbe/Claims/Arm64/CecHybrid.lean), [CecHybridGuest](LeanQbe/Claims/Arm64/CecHybridGuest.lean), [WasmSfi](LeanQbe/Claims/Arm64/WasmSfi.lean), [WasmSfiBulk](LeanQbe/Claims/Arm64/WasmSfiBulk.lean), [Vibesat](LeanQbe/Claims/Arm64/Vibesat.lean), [VibesatClosed](LeanQbe/Claims/Arm64/VibesatClosed.lean), [LcnfRuntime](LeanQbe/Claims/Arm64/LcnfRuntime.lean), [LcnfRuntimeCore](LeanQbe/Claims/Arm64/LcnfRuntimeCore.lean), [Kernels](LeanQbe/Claims/Arm64/Kernels.lean), [DeterminismVibesat](LeanQbe/Claims/Arm64/DeterminismVibesat.lean) |
| **Determinism (`3`, Core+X64+Arm64)** | [Core](LeanQbeClaimsCore.lean), [X64](LeanQbeClaimsX64.lean), [Arm64](LeanQbeClaimsArm64.lean) | [Core/Determinism](LeanQbe/Claims/Core/Determinism.lean), [X64/Determinism](LeanQbe/Claims/X64/Determinism.lean), [Arm64/Determinism](LeanQbe/Claims/Arm64/Determinism.lean) |

---

## Explicit Non-Claims & Known Limitations

- **ISA semantics, assembly, linking & OS TCB:** `Kraken.X64` and `Kraken.AArch64` are hand-written
  models outside the kernel (differentially tested via [test/kraken_isa/run.sh](test/kraken_isa/run.sh),
  not proved against Intel/Arm architectural specs). Except for the `byteSem` realizations
  (`Collatz`, `LratBytes`, `Curve25519Limbs`, standalone `Arisca`, and the native `Cec` /
  `CecFrontDoor` demo images), execution theorems govern Kraken
  assembly directives (`step1 Host.exe`), not fetched bytes. The host linker, OS loader, virtual
  memory/signals, and the flat `Mem 64` abstraction remain trusted. Kraken-level ABI predicates
  require 64-bit zero-extension of sub-64-bit integer arguments (`AbiGprHolds`, stricter than the
  C ABIs) and do not model `DF`, `MXCSR`, `x18`, or `d8–d15`; the `byteSem` realizations enforce
  these via `abiClean`.
- **Frontends, decoders & production flags:** The C0-to-SSA elaborator (C0 has no independent C99
  semantics), out-of-kernel `LCNF` extraction (`lcnf_of_lean!`), C `lcnf_rt_init`, and input
  decoders (`parseDimacs`, `parseAig`, `BVProg.parse`, `parseAigerSeq`, `parseRMap`) are trusted
  specifications. Closed-module (`relocs = []`) ELF lowering is proved sound for both
  `loopAlign = false` and `loopAlign = true` (with `bindDefinedGlobalsLocally = true`) via
  `lowerDirectives_closed_sound_aligned` (`Amd64/AsmV2`) and `lowerDirectives_closed_sound`
  (`Arm64/AsmV2`), whereas relocatable (`relocs ≠ []`) objects, `emitElf64`, and linking remain
  outside closed `AsmV2` hypotheses; `libcec_qbe.so` is compiled from hintless `cecCoreFns` rather
  than `Cec` `EmitData`.
- **Scoped / parametric claims:**
  - Specifications are **soundness-only** (no solver completeness or CDCL progress proofs; solver
    performance and solve rates are measured empirically). `KissatFidelity` (`454` fns) proves dual
    SAT + UNSAT soundness (`ret = 20 → Unsat`, `ret = 10 → ∃ α, Sat α`, Zero-LRAT without invoking
    `LratBytes`; `ret = 0` carries no verdict), with witnesses covering unit forcing, `PHP(3,2)`,
    genuine CDCL (`3v8c`), and SAT; `kbCert` witnesses cover `BCONST false`, `bv1Absorp`, and CDCL
    `bv2XorTwice`.
  - `LratBytes` proves UNSAT-soundness only (`ret = 1` certifies UNSAT across RUP+RAT+deletion; `ret = 0` rejects without claiming completeness).
  - `baCert`, `CecHybrid` (host-parametric; closed `310`-fn `WasmGuest` composition lives in
    [Claims/X64/CecHybridGuest.lean](LeanQbe/Claims/X64/CecHybridGuest.lean) and
    [Claims/Arm64/CecHybridGuest.lean](LeanQbe/Claims/Arm64/CecHybridGuest.lean)), and `Vibesat`
    (plus the generic `AriscaCertWasmFull` host wrapper) remain **guest-parametric** at the Assembly
    level. The `310`-fn C++20 `WasmGuest` certificate is materialized on both x86-64 (`6,352 B`
    guest stack) and Arm64 (`5,440 B` guest stack) in
    [Claims/X64/AriscaWasm.lean](LeanQbe/Claims/X64/AriscaWasm.lean) and
    [Claims/Arm64/AriscaWasm.lean](LeanQbe/Claims/Arm64/AriscaWasm.lean) (`guestWm` provenance
    from the shipped `.wasm` binary comes from `build_wasm.py`, not a kernel proof).
  - Experimental tactics `bv_decide_qbe` and `arisca_wasm_decide` mint per-goal conclusion axioms
    outside the compiled certificates' kernel cone; `runExec`'s `.interpOnly` mode (`_interp_obs`)
    trusts the Lean compiler and runtime to evaluate `interpFlatCallBA` faithfully.
  - Crypto kernels (`ChaCha20` 1-block permutation, `Curve25519` primitives) prove functional I/O
    correctness only—no constant-time or side-channel security is claimed.
  - `LeanQbeNative` (`native/`) native JIT supports Linux x86-64 and AArch64; non-Linux hosts or
    W^X-restricted environments use the verified interpreter (`.interp` / `host/none`) or
    `.kernelOnly` via `runExec`.
- **Metatheory-only / conditional modules (not end-to-end verified):**
  - `Xed` ([T/Examples/Xed/Summary.lean](LeanQbe/T/Examples/Xed/Summary.lean)) is
    **metatheory-only** (abstract x86-64 decoder properties conditional on unproved `XedDb.Wf db`;
    zero concrete `LoweredXedDb` databases discharge `Wf`).
  - `ExportCnf` ([T/Examples/Kissat/ExportCnfSummary.lean](LeanQbe/T/Examples/Kissat/ExportCnfSummary.lean))
    is **QBE IR-conditional** on an external assumption carrying the UNSAT-preservation conclusion.

---

## Work in Progress

- **Bytes for the flagship certificates:** promoting the `Cec`/`CecFrontDoor` `byteSem`
  realizations into `Claims/{X64,Arm64}/ByteSem.lean` and realizing `KissatFidelity` on host-free
  `byteSem`.
- **Remaining relocatability coverage:** extending the landed determinism & relocatability
  claims ([Core/Determinism](LeanQbe/Claims/Core/Determinism.lean),
  [X64/Determinism](LeanQbe/Claims/X64/Determinism.lean),
  [Arm64/Determinism](LeanQbe/Claims/Arm64/Determinism.lean)) to full `454/454` Kissat `DetReloc`
  (from `453/454`) and native `byteSem` execution.
- **Tactics without conclusion axioms:** routing `bv_decide_qbe` / `arisca_wasm_decide` through
  `runExec` (`Native.Spec` + `Std3Guard`), and materializing the remaining shipped Wasm guests as
  kernel certificates (`baCert`, `CecHybrid`, `Vibesat`).
- **Allocating `LCNF` runs:** heap-allocating non-vacuity runs for `LeanLCNF` (`rt ≠ 0`).
