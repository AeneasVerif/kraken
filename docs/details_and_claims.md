# LeanQbe Technical Details, Claims & Benchmarks

Detailed architecture notes, certificate inventory, verification commands, benchmark tables, and the
complete auditor entrypoint map supporting [LeanQbe-README.md](../LeanQbe-README.md).

---

## Verification Levels

Claims in this document and [claims.d/](claims.d/) (with [claims_meta.json](claims_meta.json)) use
two levels:

| Level | Meaning | Where LeanQbe Stands |
| :---: | :--- | :--- |
| **`QBE`** | Typed QBE/SSA IR semantics, specifications, and pure mathematical/IR proofs (`Func.wp`, `ModuleOk`, `Env.semScc`) | Universal Wasm SFI IR isolation, unified `401`-fn `CheckCoreExt` (`Cpc`/`Sundance`) SMT proof checker (`Unsat`/`UnsatDt`, `SundanceProcBridge`) & `by sundance` reflection proofs (`Sundance/Tactic/{DatatypeSound,Refute,RefuteCheckCoreExt}`) plus `Func.Wf` for the self-certifying Sundance solver (`bvTheoryElimFns_wf`, `sundanceSolverMod_wf`), `MiniRust` v2 MIR-to-QBE refinement (`compileFunc_sound`, `compileProgram_sound`) & `MiniRustSpec` (`44` modules incl. `Frontend/PhoasKit`, `StepKit`, `WPLemmas`-free `RegSem`, `ScalarLangKit`, `22` verbatim AeneasBelt `Upstream/` TCB modules, `aeneasCallWp_iff_regFuncWp`, `compileFunc_sound_aeneas`, `compileFunc_sound_safeStepsIO_u64_bin` for `PureLocalScalarFn`, `99/99` `minirust.txt`), `Kraken.RISCV` + `LeanQbeRv32` + `Quartz/Bao1x` whole-chip `11,548`-FF `RV32` refinement, correctness spec, `11` turnkey silicon datasheet/noninterference theorems, M3/M4 (`9` `Bao1xEndToEnd` theorems), and **`CT-1`/`CT-2`/`CT-3`/`CT-3A`/`CT-3B`** constant-time proofs (`Bao1xCtRefinesKraken` + `Bao1xCtEndToEnd` `6` TCB-free CT theorems + `2` two-secret equal-cycle witnesses; `339/339` `bao1x.txt`, `62/62` `riscv.txt`), & `Cec/Netlist` (`SeqBridge`, `ReactiveSemantics`, `ReactiveElabSound`, `RMapBijectivity`, `NativeWitnessEmit`, `AigToBvp1`, zero-gap `SiliconMiterBridge` + `SiliconMiterBao1x`) + `ShardCoverNative`/`MulCutNative` v2 (`aigCutSubstCheckProc` + `mulCutLinkCheckProc`)/`ElabAigNative` (`Emit`)/`VerilogSpanNative` (`SiliconEmit`)/`24`-fn `WordAigNative` (`check_mod_word_miter` only, `modWordPkg_eq_origProb_left_of_post`, `ModEmit`), `Vibesat` host `ModuleOk` & GF(2)/cardinality theory, `LCNF` Perceus/lowering IR proofs, flat-to-PHOAS IR parity, `GrindCheckers` (`LFK1`, `ORD1`, `AC`, `CC`, `Cutsat`, `CommRing`, `WasmHost`, `LinarithDirect`), `IndInv`/`WasmPdr`, `FastInterp` (`FuseAmode` 2-level affine CISC address-mode folding, narrow-store truncation elimination & `jsgt8`/`jslt8` normalization, `Pack64VM` superops & `9` active opcode-`130` stdlib kernel families, `RB64` `checkBlockOpt`/lowering, `CheckCoreFiPrepass`/`SundanceFiPrepass`), `ExportCnf` (`ir_conditional`) |
| **`Assembly`** | Target x86-64 / AArch64 assembly & machine-code certificates (`Eventually (step1 Host.exe)`, `FnSpec`, byte-image bridges, and vendor-ISA encoders/decoders) | Closed dual-arch compiler, `KissatFidelity`, `KissatPlain`, `kbCert`, standalone ARiSCA, `Cec`, `CecFrontDoor`, `CecFrontDoor19`, `CecHybridGuest`, `AigerWitness`, `AigerBmc`, full Binary LRAT (`RUP + RAT + deletion`), Wasm SFI certs, algorithmic kernels, `LcnfRuntime` (runtime & composed E2E `∀ Host`), `X64`/`Arm64` `AsmV2` vendor-table assemblers + `Native.{Spec,Portable}` & `runExec` bridges (incl. dual-arch `NativeCheckCoreExt` `80+80` shards, dual-arch `NativeSundanceCheck`, dual-arch `NativeMiniRust` & `NativeMiniRustSpec`, x86-64 `NativeHmacHkdf`, `NativeShardCover`, `NativeMulCut`, `NativeElabAig`, `NativeVerilogSpan`, **`24`-fn `NativeWordAig`**); guest-parametric `baCert`, Wasm-ARiSCA host, `CecHybrid` host, and `Vibesat`; plus non-end-to-end `Xed` (`metatheory_only`) |

Within **`Assembly`**, most `Claims/` execution theorems govern symbolic Kraken assembly directives
(`step1 Host.exe`), while `AsmV2` grounds the encoded bytes in verbatim vendor ISA tables. Closed
host-free `byteSem` realizations (the byte-fetching step `stepB`, with `abiClean` checking
`DF`/`MXCSR`/`x18`/`d8–d15`) cover `Collatz`, full-RAT `LratBytes`, `Curve25519Limbs`, and
standalone `Arisca` in `Claims/{X64,Arm64}/ByteSem.lean`, dual-arch `401`-fn
`NativeCheckCoreExt` ([X64](../LeanQbe/T/Amd64/Examples/NativeCheckCoreExt.lean),
[Arm64](../LeanQbe/T/Arm64/Examples/NativeCheckCoreExt.lean), `80+80` cert shards), dual-arch `145`-fn
`NativeSundanceCheck` ([X64](../LeanQbe/T/Amd64/Examples/NativeSundanceCheck.lean),
[Arm64](../LeanQbe/T/Arm64/Examples/NativeSundanceCheck.lean)), the `520`-fn `Cec` and `541`-fn
`CecFrontDoor` native-execution images ([examples/native_cec](../examples/native_cec/README.md)),
x86-64 `shippedAriscaWasmUnit`, x86-64 `GrindCheckers.Linarith`
([NativeGrindLinarith.lean](../LeanQbe/T/Amd64/Examples/NativeGrindLinarith.lean)), dual-arch
`FiatCrypto` P-256 (`P256Cert`), dual-arch `NativeMiniRust`
([X64](../LeanQbe/T/Amd64/Examples/NativeMiniRust.lean),
[Arm64](../LeanQbe/T/Arm64/Examples/NativeMiniRust.lean)) & `NativeMiniRustSpec`
([X64](../LeanQbe/T/Amd64/Examples/NativeMiniRustSpec.lean),
[Arm64](../LeanQbe/T/Arm64/Examples/NativeMiniRustSpec.lean)), and x86-64
`NativeHmacHkdf` (SHA-256/HMAC/HKDF), `NativeShardCover`, `NativeMulCut` (`40`-fn `mul_cut_check`
+ `mul_cut_link_check`), `NativeElabAig`
(`ELAG` lowering + `EMAP` miter linkage), `NativeVerilogSpan` (`VSP1` raw-Verilog span checking),
and `NativeWordAig` (**`24`-fn** modular image exporting `check_mod_word_miter` only after `292ee50ab`
pruned flat-v1 `check_word_aig` for `-7,323` net LOC and `-38.59 MiB` `.private`)
([NativeHmacHkdf.lean](../LeanQbe/T/Amd64/Examples/NativeHmacHkdf.lean),
[NativeShardCover.lean](../LeanQbe/T/Amd64/Examples/NativeShardCover.lean),
[NativeMulCut.lean](../LeanQbe/T/Amd64/Examples/NativeMulCut.lean),
[NativeElabAig.lean](../LeanQbe/T/Amd64/Examples/NativeElabAig.lean),
[NativeVerilogSpan.lean](../LeanQbe/T/Amd64/Examples/NativeVerilogSpan.lean),
[NativeWordAig.lean](../LeanQbe/T/Amd64/Examples/NativeWordAig.lean)). The remaining
flagship `Claims/` certificates (`KissatFidelity`, `kbCert`, `baCert`, `AriscaCertWasmFull`,
`CecHybrid`, `CecHybridGuest`, `AigerWitness`, `AigerBmc`, `Vibesat`, `LcnfRuntime`) currently stop
at Kraken directives (with conditional `.o` `.text` `obj_sound` refinement for `KissatFidelity`,
`CecFrontDoor`, `CecFrontDoor19`, `AigerWitness`, and `AigerBmc`, `lm.relocs = []`).

---

## Verified Artifacts & Certificates Summary

All core theorems depend only on Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`, written `≤ std3`).

| Artifact | Level & Status | Targets | Headline Property Proved (`≤ std3`) | Claims Entrypoint |
| :--- | :--- | :---: | :--- | :--- |
| **Optimizing SSA Compiler & Linker** | **Assembly** — closed (`∀ Host`) | Core, x86-64, Arm64 | Total-correctness preservation from `Func.wp` to `FnSpec` across all 4 compiler stages + compositional multi-chunk/SCC linking | [Core/Compiler](../LeanQbe/Claims/Core/Compiler.lean), [X64/Compiler](../LeanQbe/Claims/X64/Compiler.lean), [Arm64/Compiler](../LeanQbe/Claims/Arm64/Compiler.lean) |
| **Verified Kissat 4.0.4 (`KissatFidelity`)** | **Assembly** — closed (`∀ Host`) | x86-64, Arm64 | `418`-fn C0 CDCL solver (`1,768 B` / `1,600 B` stack): total termination, **dual SAT + UNSAT** (`20 → Unsat`, `10 → ∃ α, Sat α`) on parsed DIMACS bytes, framing, kernel `emit_eq`, conditional `.o` `.text` `obj_sound_aligned` (`lm.relocs = []`), unit, `PHP(3,2)`, genuine CDCL (`3v8c`) & SAT witnesses; intentional deviations (incl. local `kissat_classify` `bigbig` `0.99% → 99.0%` fix) tracked in [kissat_deviation_ledger.md](kissat_deviation_ledger.md) | [X64/KissatFidelity](../LeanQbe/Claims/X64/KissatFidelity.lean), [Arm64/KissatFidelity](../LeanQbe/Claims/Arm64/KissatFidelity.lean) |
| **Minimal CDCL Solver (`KissatPlain`)** | **Assembly** — closed (`∀ Host`) | x86-64, Arm64 | `59`-fn CDCL solver (`≤ 2,048 B` stack): dual **SAT + UNSAT** soundness (`20 → Unsat`, `10 → ∃ α, Sat α`), concrete SAT & UNSAT witnesses | [X64/KissatPlain](../LeanQbe/Claims/X64/KissatPlain.lean), [Arm64/KissatPlain](../LeanQbe/Claims/Arm64/KissatPlain.lean) |
| **Unified SMT Proof Checker (`CheckCoreExt`: `Cpc` & `Sundance`), Self-Certifying Solver & `by sundance` Tactic** | **QBE** (`CheckCoreExt` + tactic refutation `≤ std3`; solver `Func.Wf` `≤ std3`) + **Assembly** (`byteSem` dual-arch `CheckCoreExt` & `sundanceCheckModule`) | Core, x86-64, Arm64 | `401`-fn shared C0 checker (`210`-fn zero-reproof `SubLink` across `10` sub-checker engines + `191` CheckCore validation, `0x0081..0x0088` `SubDispatch`, & replay fns; `0` externs): `cpc_check_phase1_core_bytes` (`1 → Prob.Unsat`), `cpc_check_sundance_core_bytes` (`1 → Prob.UnsatDt`), `checkCoreExtSundanceProc`, & dual-arch `byteSem` `NativeCheckCoreExt` (`80+80` cert shards, PR 347); alongside `145`-fn standalone `sundanceCheckModule` (`NativeSundanceCheck`), self-certifying solver upgrades (`CdclT` + `LRAT` 2WL/VSIDS/restarts, `QF_BOOL` bypass, `BvTheoryElim` `bvTheoryElimFns_wf` `≤ std3`, `PROB.ASSERTS` gate), and the `tier1/`-hosted `by sundance` tactic (PR 347 100% landed: `ite`/`dite`/`cond`/`bif`/`max`/`min`, `SmtDatatype`/`DatatypeSound`, `∀`/`∃` quantifiers, `Nat → Int` preprocessing, mixed `QF_UFLIA`, `BitVec w`, `Solve.lean` LCNF hoist fix, dual-arch `Tier1.Host.CheckCoreExt{X64,Arm64}`, `O(\|p\| log \|p\|)` `checkCoreExt_refute_prefix_sized` `≤ std3`, `1` `_interp_obs`/`_native_obs` axiom per invocation; open gaps in [sundance_deviation_ledger.md](sundance_deviation_ledger.md)) | [SubLink](../LeanQbe/T/Examples/Cpc/CheckCore/Proofs/SubLink.lean), [Sub/AcCrpLia](../LeanQbe/T/Examples/Cpc/CheckCore/Proofs/Sub/AcCrpLia.lean), [SubBridges](../LeanQbe/T/Examples/Cpc/CheckCore/Proofs/SubBridges.lean), [SundanceProcBridge](../LeanQbe/T/Examples/Cpc/CheckCore/Proofs/SundanceProcBridge.lean), [BvTheoryElim](../LeanQbe/T/Examples/Sundance/Src/BvTheoryElim.lean), [DatatypeSound](../LeanQbe/T/Examples/Sundance/Tactic/DatatypeSound.lean), [RefuteCheckCoreExt](../LeanQbe/T/Examples/Sundance/Tactic/RefuteCheckCoreExt.lean), [X64 NativeCheckCoreExt](../LeanQbe/T/Amd64/Examples/NativeCheckCoreExt.lean), [Arm64 NativeCheckCoreExt](../LeanQbe/T/Arm64/Examples/NativeCheckCoreExt.lean), [X64 NativeSundanceCheck](../LeanQbe/T/Amd64/Examples/NativeSundanceCheck.lean), [Arm64 NativeSundanceCheck](../LeanQbe/T/Arm64/Examples/NativeSundanceCheck.lean) |
| **Verified `MiniRust` & `MiniRustSpec` Frontends** | **QBE** (MIR-to-IR refinement) + **Assembly** (`byteSem` x86-64 & Arm64) | Core, x86-64, Arm64 | `MiniRust` (`8` modules: `MrITree`/`MrMem`, stack `&mut` borrowing, enums `SetDiscriminant`/`Downcast`/`switchInt`, bounds-checked indexing; `compileFunc_sound`, `compileProgram_sound` `≤ std3`, closed dual-arch `byteSem` for all `4` demos in `NativeMiniRust`); plus `MiniRustSpec` (`44` modules — Waves 1–5 complete with `Frontend/PhoasKit`, `StepKit`, `WPLemmas`-free `RegSem`, `ScalarLangKit`, `CompileSound.olean 823 → 10 KB`, `Examples.olean -94.3%`, `22` verbatim AeneasBelt `Upstream/` TCB modules, `aeneasCallWp_iff_regFuncWp`, `compileFunc_sound_aeneas` & `compileFunc_sound_safeStepsIO_u64_bin` for `PureLocalScalarFn`, `99/99` `minirust.txt`, symmetric dual-arch `byteSem` `{mrSpecGcd,aeneasGcd}_{x64,arm64}_spec`) | [CompileSound](../LeanQbe/T/Frontend/MiniRust/CompileSound.lean), [X64 NativeMiniRust](../LeanQbe/T/Amd64/Examples/NativeMiniRust.lean), [Arm64 NativeMiniRust](../LeanQbe/T/Arm64/Examples/NativeMiniRust.lean), [RegSem](../LeanQbe/T/Frontend/MiniRustSpec/RegSem.lean), [BasicMemBridge](../LeanQbe/T/Frontend/MiniRustSpec/BasicMemBridge.lean), [X64 NativeMiniRustSpec](../LeanQbe/T/Amd64/Examples/NativeMiniRustSpec.lean), [Arm64 NativeMiniRustSpec](../LeanQbe/T/Arm64/Examples/NativeMiniRustSpec.lean) |
| **Bitblaster + Kissat (`kbCert`)** | **Assembly** — closed (`∀ Host`) | x86-64, Arm64 | `482` fns (`418` Kissat + `64` Bitblast, `≤ 2,048 B` stack): `ret = 20 → BVLogicalExpr.Unsat` (Lean `Std` semantics), kernel `emit_eq`, trivial, absorption & genuine CDCL (`bv2XorTwice`) UNSAT witnesses | [X64/Bitblast](../LeanQbe/Claims/X64/Bitblast.lean), [Arm64/Bitblast](../LeanQbe/Claims/Arm64/Bitblast.lean) |
| **Bitblaster + ARiSCA (`baCert`)** | **Assembly** — guest-parametric (`∀ Host`, `0` `ModuleOk`) | x86-64, Arm64 | `114`-fn host (`≤ 32,768 B` proved) + any validated acyclic `.wasm` guest (`wm.auxBytes = 0`, `≤ 30,720 B`): `ret = 20 → BVLogicalExpr.Unsat`, kernel `emit_eq`, termination/framing witness | [X64/BitblastArisca](../LeanQbe/Claims/X64/BitblastArisca.lean), [Arm64/BitblastArisca](../LeanQbe/Claims/Arm64/BitblastArisca.lean) |
| **ARiSCA Algebraic Checker** | **Assembly** — closed (standalone + `byteSem` + `WasmGuest`) + guest-parametric (Wasm host) + **QBE** (`shippedAriscaWasmUnit`) | Core, x86-64, Arm64 | Pure-Lean `checkArt_sound` (`4×4`/`8×8` Booth kernel witnesses); `45`-fn C0 checker (`800 B` / `720 B` stack), `byteSem` `Realization` (`20#64` / `0#64` `Returns`), cert-opaque multiplier corollaries; `47`-fn Wasm host (`≤ 32,768 B`) + materialized `310`-fn C++20 `WasmGuest` (`6,352 B` x86-64 / `5,440 B` Arm64 guest stack, `wm.auxBytes = 0`); kernel `.wasm → guestWm` (`coreNormCfg`) + closed `425`-fn QBE-IR/`.interp` `shippedAriscaWasmUnit` | [Core/Arisca](../LeanQbe/Claims/Core/Arisca.lean), [X64/Arisca](../LeanQbe/Claims/X64/Arisca.lean), [Arm64/Arisca](../LeanQbe/Claims/Arm64/Arisca.lean), [X64/AriscaWasm](../LeanQbe/Claims/X64/AriscaWasm.lean), [Arm64/AriscaWasm](../LeanQbe/Claims/Arm64/AriscaWasm.lean), [X64/ByteSem](../LeanQbe/Claims/X64/ByteSem.lean), [Arm64/ByteSem](../LeanQbe/Claims/Arm64/ByteSem.lean) |
| **Full Binary LRAT Checker (`LratBytes`)** | **Assembly** — closed (`∀ Host`) + `AsmV2` closed `Realization` | x86-64, Arm64 | Untrusted-bytes full Binary LRAT (`RUP + RAT + deletion`, `≤ 2,048 B` stack): unconditional termination, `ret = 1 → cnf.Unsat`, parser-free `ValidDimacsCnf` corollary, RUP+del & non-RUP RAT accept + reject witnesses | [X64/Lrat](../LeanQbe/Claims/X64/Lrat.lean), [Arm64/Lrat](../LeanQbe/Claims/Arm64/Lrat.lean) |
| **WebAssembly SFI Sandbox (`WasmSfi`)** | **QBE** universal + **Assembly** closed (`∀ Host`) | Core, x86-64, Arm64 | Universal host-memory & aux-state isolation for all validated freestanding `.wasm` modules (`Env.semScc`, status `∈ {0, 1, 2}`); closed `3`-chunk + `4`-chunk bulk-memory (`memory.size`/`grow`/`fill`/`copy`) dual-arch Assembly safety certs (`wm.auxBytes = 0` on host-guest Assembly certs) | [Core/WasmSfi](../LeanQbe/Claims/Core/WasmSfi.lean), [X64/WasmSfi](../LeanQbe/Claims/X64/WasmSfi.lean), [X64/WasmSfiBulk](../LeanQbe/Claims/X64/WasmSfiBulk.lean), [Arm64/WasmSfi](../LeanQbe/Claims/Arm64/WasmSfi.lean), [Arm64/WasmSfiBulk](../LeanQbe/Claims/Arm64/WasmSfiBulk.lean) |
| **Zero-LRAT CEC v2 (`Cec`, `CecHybrid`, `CecHybridGuest`)** | **Assembly** — closed (`∀ Host`, `Cec` + `CecHybridGuest`) + guest-parametric (`CecHybrid`) | Core, x86-64, Arm64 | `520`-fn Kitten+Kissat `cecCert` (`2,072 B` / `1,904 B` stack; `20 → MiterEquiv`, `10 → MiterNonEquiv`); `584`-fn Hybrid Kitten+Kissat+ARiSCA (`31,120 B` host stack) both guest-parametric and closed with the `310`-fn C++20 `WasmGuest` (`6,352 B` / `5,440 B` guest stack, `wm.auxBytes = 0`); plus QBE/`FastInterp` `547`-fn `IndInv` & `583`-fn Wasm-SFI `WasmPdr` | [Core/Cec](../LeanQbe/Claims/Core/Cec.lean), [X64/Cec](../LeanQbe/Claims/X64/Cec.lean), [Arm64/Cec](../LeanQbe/Claims/Arm64/Cec.lean), [X64/CecHybrid](../LeanQbe/Claims/X64/CecHybrid.lean), [Arm64/CecHybrid](../LeanQbe/Claims/Arm64/CecHybrid.lean), [X64/CecHybridGuest](../LeanQbe/Claims/X64/CecHybridGuest.lean), [Arm64/CecHybridGuest](../LeanQbe/Claims/Arm64/CecHybridGuest.lean) |
| **AIGER+RMAP1 CEC Front Doors (`CecFrontDoor` & `CecFrontDoor19`)** | **Assembly** — closed (`∀ Host`) | Core, x86-64, Arm64 | `540`-fn (`541` `cecFdUnit`) `CecFrontDoor` & `548`-fn AIGER 1.9 `CecFrontDoor19` (`2,120 B` / `1,952 B` stack; `CecFrontDoor19` enforces `ResetCompat` via `fd19_check_resets`, `20 → TraceEquiv`, `10 → MiterNonEquiv`, `emit_eq`, conditional `.o` `.text` `obj_sound` with `lm.relocs = []`) | [Core/CecFrontDoor](../LeanQbe/Claims/Core/CecFrontDoor.lean), [Core/CecFrontDoor19](../LeanQbe/Claims/Core/CecFrontDoor19.lean), [X64/CecFrontDoor19](../LeanQbe/Claims/X64/CecFrontDoor19.lean), [Arm64/CecFrontDoor19](../LeanQbe/Claims/Arm64/CecFrontDoor19.lean) |
| **HWMCC Witness & `k`-Step BMC (`AigerWitness` & `AigerBmc`)** | **Assembly** — closed (`∀ Host`) | Core, x86-64, Arm64 | `23`-fn standalone safety-witness checker (`192 B` / `192 B` stack; `10 → BadReachableAt`) and `544`-fn AIGER 1.9 `k`-step bounded model checker (`2,104 B` / `1,936 B` stack; `20 → SafeUpTo`, `10 → ∃ t ≤ k, BadReachableAt`), both with `emit_eq` & conditional `.text` `obj_sound` (`lm.relocs = []`) | [Core/AigerWitness](../LeanQbe/Claims/Core/AigerWitness.lean), [X64/AigerWitness](../LeanQbe/Claims/X64/AigerWitness.lean), [Arm64/AigerWitness](../LeanQbe/Claims/Arm64/AigerWitness.lean), [Core/AigerBmc](../LeanQbe/Claims/Core/AigerBmc.lean), [X64/AigerBmc](../LeanQbe/Claims/X64/AigerBmc.lean), [Arm64/AigerBmc](../LeanQbe/Claims/Arm64/AigerBmc.lean) |
| **Hardware RTL-to-ISA & RISC-V Verification (`Quartz / Bao1x` + `Kraken.RISCV` + `LeanQbeRv32`, `CT-1`/`CT-2`/`CT-3`/`CT-3A`)** | **QBE / RV32** — `339` root `bao1x.txt` (`≤ std3`) + `62` `riscv.txt` (`≤ std3`, CI-wired) + `49` `cec_netlist_native.txt` (`≤ std3`) + `29` Tier-1 `tier1/Bao1xNetlist/` (`≤ std3 + attest_obs`) | Core, x86-64, RISC-V | `Kraken.RISCV` (`35` modules: M-mode + U-mode + `MmioSem`, Audit R77 fixes, `CT-1`), `LeanQbeRv32` (`24` modules: `compileRv32_byteSem_sound` + `CT-3A` `ct_memequal32`), auditor-facing `Baochip1xCorrectnessSpec` & `11` turnkey silicon datasheet/noninterference theorems (`SiliconDatasheetTheorems`), `Bao1x/Verify/{KrakenRefines,EndToEnd}` (`26 + 33` modules: M3/M4 `9` `Bao1xEndToEnd`, **`CT-2`** `Bao1xCtRefinesKraken`, **`CT-3B`** `Bao1xCtMemEqualPolicy` + `19` equal-cycle witness shards, and **`CT-3`** `Bao1xCtEndToEnd` exporting **`6` 100% TCB-free `≤ std3` CT theorems**, `TCB_FIREWALL_OK`), `14` pure `≤ std3` Tier-0 `.lean` modules in `Bao1x/Netlist/` (incl. `SiliconMiterBao1x` & `62`-module `QuartzWordCerts`) + `10` Tier-1 modules in `tier1/Bao1xNetlist/` (`238`-LOC `WholeAttest`, `WrapperAudit`, `Sha256Attest`, `Layer4Bridge`, `ZeroGapBridge`, `LiveWholeChip`), decoupled chip-agnostic `SiliconMiterBridge`, and x86-64 `byteSem` checkers `NativeShardCover`, `NativeMulCut`, `NativeElabAig`, `NativeVerilogSpan`, and **`24`-fn** modular `NativeWordAig` (`check_mod_word_miter` only, `-7,323` net LOC) | [Baochip1xCorrectnessSpec](../LeanQbe/T/Examples/Quartz/Bao1x/Verify/Baochip1xCorrectnessSpec.lean), [SiliconDatasheetTheorems](../LeanQbe/T/Examples/Quartz/Bao1x/Verify/SiliconDatasheetTheorems.lean), [Bao1xCtRefinesKraken](../LeanQbe/T/Examples/Quartz/Bao1x/Verify/KrakenRefines/Bao1xCtRefinesKraken.lean), [Bao1xCtEndToEnd](../LeanQbe/T/Examples/Quartz/Bao1x/Verify/EndToEnd/Bao1xCtEndToEnd.lean), [CtCompileProof](../LeanQbe/T/Rv32/CtCompileProof.lean), [MmioSem](../Kraken/RISCV/MmioSem.lean), [SiliconMiterBridge](../LeanQbe/T/Examples/Cec/Netlist/SiliconMiterBridge.lean), [SiliconMiterBao1x](../LeanQbe/T/Examples/Quartz/Bao1x/Netlist/SiliconMiterBao1x.lean), [WholeAttest](../tier1/Bao1xNetlist/WholeAttest.lean), [NativeWordAig](../LeanQbe/T/Amd64/Examples/NativeWordAig.lean) |
| **Vendor-ISA Assemblers (`AsmV2`)** | **Assembly** — vendor-ISA encoder/decoder + closed `byteSem` `Realization` | x86-64, Arm64 | `Amd64/AsmV2` (`296` verbatim Intel XED blocks, `XedKrakenDecodeRel`) & `Arm64/AsmV2` (`173` Arm `ISA_A64_xml` rows across `19` groups), host-free `byteSem` (`stepB`/`ByteSteps`) + `abiClean`-checked `Collatz` / `LratBytes` / `Curve25519Limbs` / `Arisca` realizations | [X64/AsmV2](../LeanQbe/Claims/X64/AsmV2.lean), [Arm64/AsmV2](../LeanQbe/Claims/Arm64/AsmV2.lean), [X64/ByteSem](../LeanQbe/Claims/X64/ByteSem.lean), [Arm64/ByteSem](../LeanQbe/Claims/Arm64/ByteSem.lean) |
| **WP-Guarded Native Execution, Tier-1 Workspace & `FastInterp`** | **Assembly** (`byteSem`) + **QBE** (`Pack64VM` + `RB64`) + `Std3Guard` + Tier-1 non-circularity (`[J1]`) | Core, x86-64, Arm64 | `23`-line W^X loader (`LeanQbeNative`), `runExec` + `0`-axiom `probeExec` dispatching `.auto` JIT (`byteSem`), verified flat-IR `interpFlatCallBA` (arbitrary `.interp` hooks sealed out), and `.kernelOnly` (`≤ std3`); non-circular `tier1/` workspace (`Tier1.PostKit`, static `Tier1.Host` + `QbeCompiler`, `tier1/SundanceTactic/`, `tier1/Bao1xNetlist/`, `tier1/Examples/` [`NativeCollatz`, `NativeLrat*`, `NativeLimbs*`, `NativeCec/*`, `PolyDenote/*`, `WasmSfiLz4/*`], and `tier1/Bench/GrindCheckers/*`; `bv_decide_qbe/` depends on (`require`s) `tier1` & `Tier1.Host`, and `examples/_common/` is retired — gated by `scripts/tier1_check.sh` & `[J1]` with zero transitional Tier-0 exclusions); plus `Pack64VM` (`Pack64VMStep`/`Pack64VMStepSpec` anti-TailMerge dispatch, 2-level affine `FuseAmode` + `jsgt8`/`jslt8` normalization, `45` CFG-safe superops, `9` active opcode-`130` stdlib kernel families incl. 4×-unrolled `LimbAddKernel`, `ScanKernel`, `MemKernel`, and zero-RC `IndirectScanKernel` handlers, `FastInterp.Hub` `160` direct modules, `RB64` `checkBlockOpt` + `truncSt4` + amode fusion, `CheckCore`/`Sundance` inlining prepasses, `[A7]` isolated), `NatBytes`, & `Std3Guard` | [ExecConfig](../LeanQbe/T/Native/ExecConfig.lean), [Tier1.PostKit](../tier1/Tier1/PostKit.lean), [Tier1.Host](../tier1/Tier1/Host.lean), [FuseAmodeLemmas](../LeanQbe/T/FastInterp/FuseAmodeLemmas.lean), [SuperOpLemmas](../LeanQbe/T/FastInterp/SuperOpLemmas.lean), [Pack64StdKernel](../LeanQbe/T/FastInterp/Pack64StdKernel.lean), [RB64/BlockOptLemmas](../LeanQbe/T/FastInterp/RB64/BlockOptLemmas.lean), [RB64/E2ELemmas](../LeanQbe/T/FastInterp/RB64/E2ELemmas.lean) |
| **Verified `grind` C0 Checkers (`Linarith`, `Order`, `AC`, `CC`, `WasmHost`, `LinarithDirect`)** | **QBE** (`ModuleOk` + `NativeProc` + `FastInterp`) + x86-64 `byteSem` (`Linarith`/`Order` + test-scoped `AC`/`CC`/`LinarithDirect`) | Core, x86-64 | Verified C0 Farkas checker (`LFK1`, `17` fns), Bellman-Ford solver (`ORD1`, `4` fns), AC normalizer/checker (`AC01`, `15` fns), congruence closure (`CC01`, `14` fns), reusable `1`-fn TOCTOU `WasmHost`, and `114`-fn Wasm-SFI `LinarithDirect` (`LFK1-Direct`), bridging to `Init.Grind` | [Linarith/Proc](../LeanQbe/T/Examples/GrindCheckers/Linarith/Proc.lean), [NativeGrindLinarith](../LeanQbe/T/Amd64/Examples/NativeGrindLinarith.lean), [AC/Proc](../LeanQbe/T/Examples/GrindCheckers/AC/Proc.lean), [CC/Proc](../LeanQbe/T/Examples/GrindCheckers/CC/Proc.lean), [DirectProc](../LeanQbe/T/Examples/GrindCheckers/LinarithDirect/DirectProc.lean) |
| **Vibesat GF(2) + Cardinality Refuter** | **QBE** host `ModuleOk` + **Assembly** guest-parametric | Core, x86-64, Arm64 | `438`-fn host `ModuleOk` (`413` Kissat leaves + `18` `XorGaussWasm` + `2` P4 AMO-clique pigeonhole cardinality refuter + `5` search), dual **SAT + UNSAT**, `VXG1` verifier WP + accepting `3v8c` witness, dual-arch parametric host certs (`1,816 B` / `1,648 B` host stack, `wm.auxBytes = 0`) | [Core/VibesatGf2](../LeanQbe/Claims/Core/VibesatGf2.lean), [X64/Vibesat](../LeanQbe/Claims/X64/Vibesat.lean), [Arm64/Vibesat](../LeanQbe/Claims/Arm64/Vibesat.lean), [Vibesat/Proofs/Cardinality](../LeanQbe/T/Examples/Vibesat/Proofs/Cardinality.lean) |
| **Lean `LCNF` Runtime & First-Order Pipeline** | **QBE** pipeline + **Assembly** — closed (`∀ Host`) | Core, x86-64, Arm64 | `80`-fn pure-C0 runtime (`≤ 312 B` / `≤ 256 B` stack, `∀ Host`), Perceus RC checker (`≤` monotonicity), first-order lowering, composed `lean_fn_compiled_{x64,arm64}` (`∀ Host`), `5` E2E specs, `cert.host` non-allocating runs, plus heap-allocating zero-leak NV runs in `LcnfE2EHeapNvTest` | [Core/Lcnf](../LeanQbe/Claims/Core/Lcnf.lean), [X64/LcnfRuntimeCore](../LeanQbe/Claims/X64/LcnfRuntimeCore.lean), [X64/LcnfRuntime](../LeanQbe/Claims/X64/LcnfRuntime.lean), [Arm64/LcnfRuntimeCore](../LeanQbe/Claims/Arm64/LcnfRuntimeCore.lean), [Arm64/LcnfRuntime](../LeanQbe/Claims/Arm64/LcnfRuntime.lean) |
| **Systems & Crypto Kernels** | **Assembly** — closed (`∀ Host`) + `byteSem` | x86-64, Arm64 | ChaCha20 single-block permutation (RFC 8439 vector), Curve25519 primitives (`mul4x4`, `addMod25519`, `subMod25519`), Union-Find per-op triples (functional only; no CT claim); separately `FiatCrypto/P256` (`P256ADX` / `P256ADXSpec`) proves `Func.IsCT` + `fnIsDoitSafe` for NIST P-256 `p256_mul`/`p256_sqr`, and `NativeHmacHkdf` (`hmacHkdfReal`) realizes `20`-fn SHA-256 / HMAC-SHA256 / HKDF-SHA256 (`Func.IsCT` + DOIT) on x86-64 `byteSem` | [X64/Kernels](../LeanQbe/Claims/X64/Kernels.lean), [Arm64/Kernels](../LeanQbe/Claims/Arm64/Kernels.lean), [P256ADX](../LeanQbe/T/Examples/FiatCrypto/P256/P256ADX.lean), [P256ADXSpec](../LeanQbe/T/Examples/FiatCrypto/P256/P256ADXSpec.lean), [NativeHmacHkdf](../LeanQbe/T/Amd64/Examples/NativeHmacHkdf.lean) |

---

## Core Architecture Details

### Typed SSA IR, Separation-Logic WP & Compositional Linking

Programs have two equivalent representations: a typed PHOAS IR ([IL.lean](../LeanQbe/T/IL.lean)) for
reasoning and a first-order de Bruijn flat IR ([Flat.lean](../LeanQbe/T/Flat.lean)) for fast
compilation, linked by exact compilation parity (`compileModuleFlat_eq` in
[Claims/Core/Compiler.lean](../LeanQbe/Claims/Core/Compiler.lean)).
[WP.lean](../LeanQbe/T/WP.lean) defines total-correctness weakest preconditions (`Func.wp`,
`ModuleOk`) over 64-bit byte-addressed memory (`Mem 64`) and separation-logic assertions (`⋆`,
`region`, `bytes`, `cell64`, restated in
[Claims/Core/MachineModel.lean](../LeanQbe/Claims/Core/MachineModel.lean)).

The verified compiler ([Main.lean](../LeanQbe/T/Main.lean), [MainFlat.lean](../LeanQbe/T/MainFlat.lean))
runs four proved stages:
1. Early SSA optimization (`Func.earlyOpt`),
2. Target legalization ([Legal.lean](../LeanQbe/T/Legal.lean)),
3. Mid/late optimization (division strength reduction, load forwarding, range propagation, LICM,
   generalized loop rotation, affine/iota `u32 → u64` store widening `ZeroPeelAffine`, conditional
   threading, latch-guarded tail duplication (`TailDup`), profile-free `BlockLayout` & guard
   polarity, and a generic multi-C0 inline cost model), and
4. Verified spill/rematerialization checking (including cold-arm spill sinking, cold-call
   `SpillRemat` live-range splitting across hot loops, and `zext32` elision), graph-coloring
   register allocation, and SysV x86-64 (scalar + 128-bit `v4i32` SIMD for ChaCha20, plus
   experimental `.s`-only AVX2/AVX-512; `AsmV2` and solver/checker certificates are scalar) or
   AAPCS64 AArch64 instruction selection (including unscaled `LDUR`/`STUR`, shift-add multiplies,
   large-immediate `CCMP`, staged 3-chunk constants, and post-isel `IselPair` duplicate-`ADD` →
   `LDP` fusion, rebasing, and 64→32-bit ALU narrowing).

Multi-module and recursive SCC artifacts compose without recompilation via `LinkedCert` and
`SegChunks` ([MainCertCore.lean](../LeanQbe/T/MainCertCore.lean),
[MainCertSeg.lean](../LeanQbe/T/MainCertSeg.lean), [LinkScc.lean](../LeanQbe/T/LinkScc.lean)).

Most large verified applications are written in **Extended C0**
([Frontend/C0.lean](../LeanQbe/T/Frontend/C0.lean)), supporting SysV LP64 structs and bitfields, and
verified with the **`FrameCalc`** separation-logic tactic suite
([FrameCalc.lean](../LeanQbe/T/Logic/FrameCalc.lean), [guide](framecalc_guide.md)). C0 has no
independent C99 semantics: programs take their formal meaning from the elaborated SSA IR (with
proved SSA well-formedness in [ToFlat.lean](../LeanQbe/T/Frontend/C0/ToFlat.lean)).

### Pure-Lean Vendor-ISA Assemblers (`Amd64/AsmV2` & `Arm64/AsmV2`)

- **x86-64 ([Claims/X64/AsmV2.lean](../LeanQbe/Claims/X64/AsmV2.lean)):** Grounded directly in
  `296` verbatim Intel XED blocks (`XedKrakenDecodeRel`, `CodeBlobRefinesProg`), providing
  zero-reproof `LinkedCert`/`LinkedCertScc` lifting onto operational `CodeImage.Spec` and a closed
  `LratBytes` `Realization` (`lratX64_spec`, `0` `hbuild` hypotheses, relocation-free `CodeImage`).
- **AArch64 ([Claims/Arm64/AsmV2.lean](../LeanQbe/Claims/Arm64/AsmV2.lean)):** Grounded directly in
  `173` official Arm `ISA_A64_xml` `<regdiagram>` rows across `19` pairwise-disjoint groups
  ([ArmXmlSpec.lean](../LeanQbe/T/Arm64/AsmV2/ArmXmlSpec.lean)), with direct `ArmMatchesKraken`
  correspondence ([ArmMatchesKraken.lean](../LeanQbe/T/Arm64/AsmV2/ArmMatchesKraken.lean)) auditing
  `TBZ`/`TBNZ` width erasure, `LDRB`/`STRB` `S`-bit scaling, `DecodeBitMasks` logical immediates,
  and `SP`/`XZR` disambiguation, zero-reproof `LinkedCert` lifting (`lratArm64_spec`, `0`
  `hbuild`), and `100%` byte-for-byte parity in
  [Arm64AsmV2Test.lean](../LeanQbeTest/T/Arm64AsmV2Test.lean) against `aarch64-linux-gnu-as` and
  `llvm-objdump` across all `173/173` rows and **`8,935` compiled instructions** (`7,991` default
  across `16` programs including `KissatPlain` and `LratBytes` + `944` `RelaxChoices` NOP-padded
  instructions).
- **ELF64 emission (`AsmV2/ElfLower`):** Pure-Lean assemblers emit ELF64 `.o` objects
  ([Elf64.lean](../LeanQbe/T/Asm/Elf64.lean)) packed into `.a` archives via toolchain `llvm-ar`,
  routing both x86-64 and AArch64 ELF64 emission directly through
  [Amd64/AsmV2](../LeanQbe/Claims/X64/AsmV2.lean) and
  [Arm64/AsmV2](../LeanQbe/Claims/Arm64/AsmV2.lean).

---

## Verified SAT Solvers & Benchmarks

- **`KissatFidelity` (`418` live C0 functions; trimmed from `454` at `37596ed12`):**
  [Claims/X64/KissatFidelity.lean](../LeanQbe/Claims/X64/KissatFidelity.lean) (`1,768 B` stack) and
  [Claims/Arm64/KissatFidelity.lean](../LeanQbe/Claims/Arm64/KissatFidelity.lean) (`1,600 B` stack)
  prove layout-polymorphic **Assembly** (Kraken directive-level) **dual SAT + UNSAT soundness**:
  `kissat_solve_bytes` terminates on all inputs and fuels, restores callee-saved registers and heap
  framing, returns `ret ∈ {0, 10, 20}`, and guarantees both `ret = 20 → ∃ cnf, parseDimacs bytes =
  some cnf ∧ cnf.Unsat` and `ret = 10 → ∃ cnf α, parseDimacs bytes = some cnf ∧ cnf.Sat α`
  (verified in-solver via `kissat_check_model`, with shared DIMACS TCB restated and round-tripped
  in [Claims/Core/Dimacs.lean](../LeanQbe/Claims/Core/Dimacs.lean)). Concrete witnesses on both
  ISAs prove `ret = 20` on `(x1) ∧ (¬x1)` (`run_unsat`), on `PHP(3,2)` (`run_unsat_php`, via
  `kissat_lucky`), and on a `3`-variable/`8`-clause formula exercising genuine CDCL search
  (`run_unsat_cdcl`: `conflicts = 5`, `decisions = 3`, `learned_lits = 2`, `inconsistent = 1`),
  plus a concrete SAT witness (`run_sat`, `ret = 10`). `fid_{x64,arm64}_emit_eq` and conditional
  `fid_{x64,arm64}_obj_sound_aligned` (`loopAlign = true`, alongside `fid_{x64,arm64}_obj_sound`
  for `loopAlign = false`, `relocs = []`) tie `--emit obj-certified` directly to `fullCert`. Under
  LeanQbe's Zero-LRAT design, Kissat does not emit LRAT proofs for `LratBytes`. Following `05e693bb3`,
  additional verified (`≤ std3`) changes closed the remaining Kissat 4.0.4 inprocessing and
  embedded-Kitten parity discrepancies (Factor step caps, Vivify delay accounting, Kitten/Sweep,
  Congruence, Substitute deferred deactivation, BVE `hlen` reload, and 7 embedded-Kitten fixes in
  `Definition`), added a 3-tier anti-degradation suite (`22` fast Tier-1 lockstep sentinels), and
  landed verified hot-loop optimizations in `PropSearch` (1-watch-ahead prefetch and hoisted
  `clits`), `Backtrack`/`Deduce`/`Minimize`, and `kitten_propagate`. Intentional deviations from
  upstream Kissat 4.0.4 — including local fixes to upstream bugs (such as the `kissat_classify`
  `bigbig` threshold fix from `0.99%` to `99.0%` binary clauses on `> 100k`-clause CNFs), formal
  memory-safety guards, and non-behavioral prefetch hints — as well as replicated upstream quirks
  are annotated inline in `Kissat/Src/*.lean` and tracked in
  [kissat_deviation_ledger.md](kissat_deviation_ledger.md).
- **`KissatPlain` (`59` functions):**
  [Claims/X64/KissatPlain.lean](../LeanQbe/Claims/X64/KissatPlain.lean) and
  [Claims/Arm64/KissatPlain.lean](../LeanQbe/Claims/Arm64/KissatPlain.lean) prove
  layout-polymorphic **Assembly** **dual SAT + UNSAT soundness** (`≤ 2,048 B` stack) with concrete
  accepting SAT and UNSAT witnesses on both ISAs.
- **`Vibesat` GF(2) + Cardinality Refuter:**
  [Claims/Core/VibesatGf2.lean](../LeanQbe/Claims/Core/VibesatGf2.lean),
  [Claims/X64/Vibesat.lean](../LeanQbe/Claims/X64/Vibesat.lean),
  [Claims/Arm64/Vibesat.lean](../LeanQbe/Claims/Arm64/Vibesat.lean), and
  [Vibesat/Proofs/Cardinality.lean](../LeanQbe/T/Examples/Vibesat/Proofs/Cardinality.lean) prove
  **QBE** host `ModuleOk` (`438` host functions: `413` Kissat leaves, `18` `XorGaussWasm`, `2` P4
  AMO-clique pigeonhole cardinality refuter, `5` search) with dual SAT + UNSAT soundness, `VXG1`
  witness-verifier WP soundness (`vibesat_verify_vxg1_wp`) with accepting `3v8c + 212 B VXG1`
  witnesses, and dual-arch **Assembly** guest-parametric host certificates (`1,816 B` / `1,648 B`
  host stack, carrying `12–16` undischarged guest hypotheses).

### Full-Archive Dual-Architecture Native Kissat Benchmark (`43629c2d1`, `N = 76,239 @ 15.0 s`)

At commit `43629c2d1` (`418`-fn `kissatModule` + `kissatInlPolicy` after closing the remaining
Kissat 4.0.4 inprocessing and embedded-Kitten fidelity gaps and landing post-`05e693bb3` x86-64 and
AArch64 compiler optimizations), we benchmarked three static ELF64 Kissat 4.0.4 binaries across the
entire **`76,239`-CNF** archive (`@ 15.0 s` per-CNF timeout, `512 MiB` adaptive workspace with
`MADV_NOHUGEPAGE < 64 MiB`, LPT-ordered, paired round-robin interleaved on pinned physical cores) on
dedicated **AMD EPYC Zen 5** (`x86-64`, `AMD EPYC 9B45`) and **Arm Neoverse-V2** (`AArch64`)
servers: upstream Kissat 4.0.4 (`C1`, `clang -O3`), same-source `C0-direct` (`clang -O3`,
unverified), and `C4` (`LeanQbe` native `AsmV2` ELF64 `.o`, `0` relocations, `loopAlign = true`,
passing `22/22` fast Tier-1 fidelity sentinels). Across all **`457,434`** solver executions
(`76,239 × 3 × 2`), there were **`0` solver-vs-solver disagreements** and `0` I/O errors (`2`
`smt_hw_sv` archive metadata hints disagreed with all three solvers, which agreed identically on both
ISAs). `C4` matched `C0-direct` bit-for-bit on conflicts, decisions, and search ticks across all
**`63,130 / 63,130` (`100.000%`)** mutual solves on AMD EPYC Zen 5 and **`62,445 / 62,445`
(`100.000%`)** on Arm Neoverse-V2; against upstream `C1`, `C4` achieved `61,832 / 63,012` exact
conflict parity (conflicts GM `1.0013×`, median `1.0000×`) on Zen 5 and `61,374 / 62,217`
(conflicts GM `1.0011×`, median `1.0000×`) on Neoverse-V2. *(Note: the `43629c2d1` `C4` binaries
were emitted directly via `AsmV2` without re-stamping `fid_{x64,arm64}_emit_eq` certificates, which
were last refreshed at `05e693bb3`; subsequent commits before `HEAD` added further Kissat `InlPolicy`
and AArch64 codegen improvements. Full difficulty-bucket, corpus, and era tables plus `.text`
SHA-256 digests are in [benchmark_provenance.md](benchmark_provenance.md).)*

![Verified Kissat Dual-Architecture Survival Curves — Full Archive (N = 76,239)](../img/kissat_dual_arch_survival.svg)

| Architecture (`N = 76,239`, `@ 15.0 s`) | Pipeline | Solved (`%`) | SAT / UNSAT / TO / UNK | `PAR-2` | vs. `C1` (`W-GM / W-AM / W–L`) | vs. `C0-direct` (`W-GM / W-AM / W–L`) | Solver `.text` |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **x86-64** (AMD EPYC Zen 5) | `C1` (upstream 4.0.4 `clang -O3`) | `63,239` (`82.95%`) | `55,897 / 7,342 / 12,992 / 0` | `5.388 s` | `1.0000× / 1.0000× / 0–0` | `1.0038× / 0.9874× / 234–132` | `1,008,161 B` *(bin)* |
| | `C0-direct` (`clang -O3`) | `63,137` (`82.81%`) | `55,870 / 7,267 / 12,961 / 141` | `5.424 s` | `0.9962× / 1.0127× / 132–234` | `1.0000× / 1.0000× / 0–0` | `791,869 B` *(bin)* |
| | **`C4` (`LeanQbe` native)** | **`63,159`** (`82.84%`) | `55,892 / 7,267 / 12,933 / 147` | **`5.418 s`** | **`0.9992× / 1.0075× / 147–227`** | **`1.0030× / 0.9940× / 29–7`** | **`292,049 B`** |
| **AArch64** (Arm Neoverse-V2) | `C1` (upstream 4.0.4 `clang -O3`) | `62,390` (`81.83%`) | `55,327 / 7,063 / 13,841 / 0` | `5.708 s` | `1.0000× / 1.0000× / 0–0` | `1.0350× / 1.1415× / 143–243` | `712,536 B` *(bin)* |
| | `C0-direct` (`clang -O3`) | `62,490` (`81.97%`) | `55,432 / 7,058 / 13,697 / 52` | `5.663 s` | `0.9662× / 0.8761× / 243–143` | `1.0000× / 1.0000× / 0–0` | `560,120 B` *(bin)* |
| | **`C4` (`LeanQbe` native)** | **`62,493`** (`81.97%`) | `55,423 / 7,070 / 13,699 / 47` | **`5.668 s`** | **`0.9761× / 0.8800× / 276–173`** | **`1.0109× / 1.0146× / 48–45`** | **`253,428 B`** |

*Hard-bucket ratios (`C1` solve time):* on AMD EPYC Zen 5, `C4` runs at `0.9742× W-GM / 0.9824× W-AM`
vs. `C1` and `0.9870× W-GM / 0.9878× W-AM` vs. `C0-direct` on `5–15 s` (`N = 1,345`, `1,204` vs.
`1,195` solved for `C4` vs. `C0-direct`), and `0.9909× W-GM / 0.9911× W-AM` vs. `C0-direct` on
`1–5 s` (`N = 1,973`). On Arm Neoverse-V2, `C4` runs at `0.8218× W-GM / 0.8287× W-AM` vs. `C1`
(`0.9911× W-GM / 0.9913× W-AM` vs. `C0-direct`) on `5–15 s` (`N = 1,201`) and `0.9184× W-GM /
0.9439× W-AM` vs. `C1` on `1–5 s` (`N = 2,524`). `C1` also recorded `8` parser/input errors where
`C0-direct`/`C4` exited cleanly as `UNKNOWN`, and `C0-direct`/`C4` recorded `141`/`147` (Zen 5) and
`52`/`47` (Neoverse-V2) `UNKNOWN` exits on instances exceeding the `512 MiB` bounded workspace.

### Prior `obj-certified`, 8+1-Suite C0, & Sundance Proof-Overhead Benchmarks (`05e693bb3`)

At `05e693bb3` (`418`-fn Kissat with refreshed dual-arch certs and `512 MiB` adaptive workspace),
we benchmarked upstream Kissat 4.0.4 (`C1`, `clang -O3`), same-source `C0-direct` (`clang -O3`),
and `LeanQbe.T obj-certified` (`FEmitData` + `AsmV2` ELF64 `.o` matching `fid_{x64,arm64}_emit_eq`
and conditional `fid_{x64,arm64}_obj_sound{,_aligned}`, `relocs = []`) with `loopAlign = false` and
`loopAlign = true` on dedicated **AMD EPYC Zen 5** (`x86-64`, `AMD EPYC 9B45`) and **Arm
Neoverse-V2** (`AArch64`) servers. Across all runs on both architectures, there were `0`
cross-solver or cross-ISA disagreements, `0` model errors, `100%` 48-key telemetry parity
(`102/102` on both ISAs in the `107`-CNF `3×` median suite), `0` Arm64 `FallNOP` bytes across all
`9` C0 suites, and verbatim `.text` containment in all static ELF64 binaries. Full tables and
per-bucket breakdowns are in [reports/devrez6_dual_arch.md](reports/devrez6_dual_arch.md);
provenance and `.text` SHA-256 digests are in [benchmark_provenance.md](benchmark_provenance.md).

| Architecture (`N = 1,120`, `@ 30.0 s`) | Pipeline | Solved (`%`) | SAT / UNSAT | `PAR-2` | vs. `C1` (`W-GM / W-AM`) | vs. `C0-direct` (`W-GM / W-AM`) | Solver `.text` |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **x86-64** (AMD EPYC Zen 5) | `C1` (upstream 4.0.4 `clang -O3`) | `1,075` (`95.98%`) | `525 / 550` | `4.037 s` | `1.0000× / 1.0000×` | `0.9977× / 0.9564×` | `1,008,161 B` *(bin)* |
| | `C0-direct` (`clang -O3`) | `1,070` (`95.54%`) | `522 / 548` | `4.259 s` | `1.0024× / 1.0456×` | `1.0000× / 1.0000×` | `297,376 B` |
| | `LeanQbe.T obj-certified` (`loopAlign=false`) | `1,069` (`95.45%`) | `522 / 547` | `4.311 s` | `1.0195× / 1.0582×` | `1.0174× / 1.0157×` | `293,903 B` |
| | **`LeanQbe.T obj-certified` (`loopAlign=true`)** | **`1,070`** (`95.54%`) | `522 / 548` | **`4.258 s`** | **`1.0062× / 1.0446×`** | **`1.0038× / 0.9991×`** | `305,169 B` |
| **AArch64** (Arm Neoverse-V2) | `C1` (upstream 4.0.4 `clang -O3`) | `1,068` (`95.36%`) | `521 / 547` | `4.794 s` | `1.0000× / 1.0000×` | `1.1228× / 1.1177×` | `712,536 B` *(bin)* |
| | `C0-direct` (`clang -O3`) | `1,069` (`95.45%`) | `522 / 547` | `4.540 s` | `0.8908× / 0.8947×` | `1.0000× / 1.0000×` | `239,192 B` |
| | `LeanQbe.T obj-certified` (`loopAlign=false`) | `1,069` (`95.45%`) | `522 / 547` | `4.634 s` | `0.9364× / 0.9417×` | `1.0513× / 1.0518×` | `264,356 B` |
| | **`LeanQbe.T obj-certified` (`loopAlign=true`)** | **`1,069`** (`95.45%`) | `522 / 547` | **`4.631 s`** | **`0.9349× / 0.9393×`** | **`1.0498× / 1.0503×`** | `267,044 B` |

- *107-CNF `3×` Median Suite (`@ 30.0 s`, `102/102` 48-key parity):* On AMD EPYC Zen 5,
  `C4_obj_cli` (`loopAlign=true`) solves `102/107` (`PAR-2 3.458 s`) at `1.0014× W-GM / 0.9830×
  W-AM` vs. `C1` (`102/107`, `3.469 s`) and `1.0009× W-GM / 0.9867× W-AM` vs. `C0direct_cli`
  (`102/107`, `3.467 s`), while `C4_obj_bm` (`512 MiB` adaptive) solves `103/107` (`PAR-2 3.173 s`).
  On Arm Neoverse-V2, `C4_obj_cli` (`loopAlign=true`) solves `102/107` (`PAR-2 3.481 s`) at
  `0.9791× W-GM / 0.9056× W-AM` vs. `C1` (`101/107`, `3.832 s`) and `1.0161× W-GM / 1.0262× W-AM`
  vs. `C0direct_cli` (`102/107`, `3.463 s`).
- *8-Suite + 9th `SundanceCheck` Verified C0 (`LeanQbe` vs. `clang -O3`, `29`/`31` workloads, `5×`
  ABBA medians, `100%` parity):* `0.955×` `8`-suite `Med GM` (`0.809×` `.text`; `0.945×` `9`-suite
  `Med GM` with `SundanceCheck 0.870×`) on AMD EPYC Zen 5 (`Collatz 0.894×`, `LRAT 1.047×`,
  `UnionFind 1.019×`, `BigNum 0.705×`, `Arisca 1.015×`, `Bitblast 0.999×`, `Cec 1.004×`,
  `Kissat 1.006×`); `0.993×` `8`-suite `Med GM` (`0.884×` `.text`, `0` `FallNOP` bytes; `0.981×`
  `9`-suite `Med GM` with `SundanceCheck 0.886×`) on Arm Neoverse-V2 (`Collatz 1.033×`,
  `LRAT 1.018×`, `UnionFind 0.912×`, `BigNum 0.821×`, `Arisca 1.044×`, `Bitblast 1.042×`,
  `Cec 1.055×`, `Kissat 1.046×`).
- *Sundance `dev` 4-Stage Self-Certifying SMT Proof Overhead (`320` SMT2 + `4` CPC1, `56` certified
  UNSAT proofs):* `162/320` (`106` SAT, `56` UNSAT) solved identically by `sun_qbe` and `sun_c0`
  across both ISAs (`0` contradictions, `56/56` UNSAT CPCP certificates verified); standalone
  `sun_chk_qbe` median check time is `0.021 ms` (`32.69 MB/s`, `9.8%` median share, `1.369×`
  geomean `total_certified / solve_only`) on AMD EPYC Zen 5 and `0.018 ms` (`31.52 MB/s`, `8.5%`
  median share, `1.394×` geomean) on Arm Neoverse-V2. Full provenance in
  [benchmark_provenance.md](benchmark_provenance.md).

### Historical Compiler Comparison (`76,239`-CNF Archive, `@ 15 s`, `.s` `--allow-uncertified`)

To compare `LeanQbe.T`'s verified backend with Clang 21 (`-O3`) at full archive scale, we
benchmarked four statically linked Kissat 4.0.4 builds on `76,239` CNFs (`15 s` timeout, commit
`e618f7d0`) with zero answer disagreements across builds and ISAs. These historical binaries used
`--allow-uncertified` `.s` emission rather than `--emit obj-certified`. Commit pins and raw data:
[benchmark_provenance.md](benchmark_provenance.md).

![Verified Kissat Dual-Architecture 4-Way Survival Curves — Full Archive (N = 76,239)](../img/kissat_dual_arch_survival_76239.svg)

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
[run_4way_stage1.py](../bench/kissat/run_4way_stage1.py),
[plot_dual_arch_survival.py](../bench/kissat/plot_dual_arch_survival.py).*

---

## Bitblasting, ARiSCA, Wasm SFI & Hardware Verification

### Verified Bitblasting (`kbCert`, `baCert`, & `bv_decide_qbe`)

A verified `64`-function C0 bitblaster (`bv_solve_bytes`,
[Claims/Core/Bitblast.lean](../LeanQbe/Claims/Core/Bitblast.lean)) targets Lean's standard
`Std.Tactic.BVDecide.BVLogicalExpr.Unsat` and links modularly without recompiling Kissat or ARiSCA:

- **`kbCert` (`Kissat + Bitblast`, `482` fns = `418` Kissat + `64` Bitblast, closed Assembly):**
  [Claims/X64/Bitblast.lean](../LeanQbe/Claims/X64/Bitblast.lean),
  [Claims/Arm64/Bitblast.lean](../LeanQbe/Claims/Arm64/Bitblast.lean),
  [Claims/X64/BitblastKb.lean](../LeanQbe/Claims/X64/BitblastKb.lean), and
  [Claims/Arm64/BitblastKb.lean](../LeanQbe/Claims/Arm64/BitblastKb.lean) prove layout-polymorphic
  UNSAT soundness (`≤ 2,048 B` stack), kernel directive emission equality, and concrete accepting
  non-vacuity witnesses (`BCONST false`, `bv1Absorp`, and genuine CDCL `bv2XorTwice`).
- **`baCert` (`Bitblast + ARiSCA + WasmFull`, `114` fns, guest-parametric Assembly, `0` `ModuleOk`
  hypotheses):** [Claims/X64/BitblastArisca.lean](../LeanQbe/Claims/X64/BitblastArisca.lean) and
  [Claims/Arm64/BitblastArisca.lean](../LeanQbe/Claims/Arm64/BitblastArisca.lean) link
  `arisca{X64,Arm64}WasmFullCert` + Bitblast Core + `ArtSolver` (`≤ 32,768 B` host stack)
  parametrically over any validated acyclic `.wasm` guest `LinkedCertScc` (`wm.auxBytes = 0`,
  `≤ 30,720 B` stack).
- **Experimental `bv_decide_qbe` tactic
  ([BvDecideQbePlugin.lean](../bv_decide_qbe/BvDecideQbePlugin.lean)):** Passes `59/59` applicable
  upstream Lean 4 `bv_decide` tests
  ([run_upstream_suite.py](../bv_decide_qbe/scripts/run_upstream_suite.py), default `arisca := false`)
  and optionally dispatches algebraic miters (`bv_decide_qbe.arisca`) to bundled `libarisca_qbe.so`
  ([AriscaFFI.lean](../bv_decide_qbe/BvDecideQbe/AriscaFFI.lean), audited live via
  [so_layout_audit.sh](../bv_decide_qbe/scripts/so_layout_audit.sh) `--arisca` and
  [AriscaTest.lean](../bv_decide_qbe/BvDecideQbeTest/AriscaTest.lean)). *Trust boundary:* under
  default `import BvDecideQbe`, `bv_decide_qbe` and `bv_decide_qbe (arisca := true)` mint a
  per-goal conclusion axiom (`_leanqbe.bv_solve.ax`) outside `kbCert`/`baCert`'s kernel cone.
  Importing [BvDecideQbe.AriscaRunExec](../bv_decide_qbe/BvDecideQbe/AriscaRunExec.lean) activates
  `runExec`-backed `arisca_wasm_decide` and `bv_decide_qbe (arisca := true)` over `425`-fn
  `shippedAriscaWasmUnit`: default `.auto` on x86-64 runs the closed `byteSem`
  `@[native_realization]` `shippedAriscaRealX64` natively (`≤ std3` + `_native_obs`, zero
  `AriscaFFI`/hook TCB) and falls back to pure verified `interpFlatCallBA` on hosts without a
  `@[native_realization]`, `.interpOnly` runs pure verified `interpFlatCallBA` (`_interp_obs`),
  and `.kernelOnly` certifies miters `≤ 256` AIG gates via `Cec.verifyBvpFraig` (`≤ std3`, `0`
  extra axioms). `.aot` omits binary digest checks; ELF64 serialization, linking, and relocatable
  (`relocs ≠ []`) objects sit outside closed `AsmV2` hypotheses.

### ARiSCA Algebraic Verifier & WebAssembly SFI

- **Pure-Lean & Standalone C0 ARiSCA Checker:**
  [Claims/Core/Arisca.lean](../LeanQbe/Claims/Core/Arisca.lean) proves `checkArt_sound` in
  `ℤ / 2^|O|` (`4×4` unsigned and `8×8` signed radix-4 Booth kernel witnesses in
  [Claims/Core/AriscaWitnesses.lean](../LeanQbe/Claims/Core/AriscaWitnesses.lean)).
  [Claims/X64/Arisca.lean](../LeanQbe/Claims/X64/Arisca.lean) (`800 B` stack) and
  [Claims/Arm64/Arisca.lean](../LeanQbe/Claims/Arm64/Arisca.lean) (`720 B` stack) prove closed
  Assembly soundness for the `45`-fn C0 checker (`check_bytes_{x64,arm64}_correct`, cert-opaque
  unsigned/signed multiplier corollaries, accept `20#64` + reject `0#64` witnesses), lifted onto
  host-free `byteSem` in [Claims/X64/ByteSem.lean](../LeanQbe/Claims/X64/ByteSem.lean) and
  [Claims/Arm64/ByteSem.lean](../LeanQbe/Claims/Arm64/ByteSem.lean).
- **WebAssembly SFI (`Claims/{Core,X64,Arm64}/WasmSfi.lean`):**
  [Claims/Core/WasmSfi.lean](../LeanQbe/Claims/Core/WasmSfi.lean) proves universal **QBE** IR
  host-memory isolation for every validated freestanding `.wasm` module (`wasm_preserves_host_mem`,
  `decodeAndLowerWasm_semScc`, `decodeNormalizeAndLowerWasm_semScc`), paired with closed `3`-chunk
  dual-arch Assembly safety certs in [Claims/X64/WasmSfi.lean](../LeanQbe/Claims/X64/WasmSfi.lean)
  and [Claims/Arm64/WasmSfi.lean](../LeanQbe/Claims/Arm64/WasmSfi.lean). SFI proves memory safety
  and host isolation, not full Wasm specification conformance (tested differentially against V8 in
  [run_wast_diff.py](../test/wasm_spec/run_wast_diff.py)).
- **Wasm-sandboxed ARiSCA host & materialized `WasmGuest`:**
  [Claims/X64/AriscaWasm.lean](../LeanQbe/Claims/X64/AriscaWasm.lean) and
  [Claims/Arm64/AriscaWasm.lean](../LeanQbe/Claims/Arm64/AriscaWasm.lean) provide the `47`-fn Wasm
  host wrapper (`≤ 32,768 B` stack) and the materialized `310`-fn C++20 `WasmGuest` certificate
  (`6,352 B` x86-64 / `5,440 B` Arm64 guest stack, `wm.auxBytes = 0`). For the canonical
  `225,273`-byte `.wasm` binary (`guestWmWasmBytes`),
  [GuestWmWasm.lean](../LeanQbe/T/Examples/Arisca/Build/GuestWmWasm.lean) and
  [AriscaWasmShipped.lean](../LeanQbe/T/Examples/Native/AriscaWasmShipped.lean) kernel-prove
  (`≤ std3`) both `decodeWasmBytes` and `decodeNormalizeWasm coreNormCfg` to `310`-fn `guestWm`
  (closing `425`-fn `shippedAriscaWasmUnit` at QBE-IR/`.interp`); compiling C++20 via
  `build_wasm.py` remains outside Lean's kernel, and Assembly `Claims/*/AriscaWasm` certs state
  soundness starting from `guestWm` rather than chaining the `guestWmWasmBytes` theorem in `Claims/`.

#### `619`-Circuit `64×64` Multiplier Benchmark (`@ 10,000 s`, AMD EPYC Zen 5)

Observed end-to-end runs on the `619`-circuit `64×64` `Multiplier-Benchmark` suite (`310` unsigned,
`309` signed; `10,000 s` timeout matching the ARiSCA paper; `128 GiB` `RLIMIT_AS` for upstream
Rust vs. strict `.checked` `3,968 MiB` Wasm32 linear-memory cap + `8,192 MiB` C0 work buffer):

| Configuration (`@ 10,000 s`, AMD EPYC Zen 5) | Solved (`U / S`) | `PAR-2` | `bp16-*` | C0 Checked (`rc = 20`) | vs. Paper-Exact Wall (`W-GM / W-AM`) | vs. Paper-Exact CPU (`W-GM / W-AM`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| Upstream Rust HEAD (`9`T, `128 GiB`) | `576/619` (`288 / 288`) | `1,419.67 s` | `0/36` | `0` | — | — |
| Upstream Rust paper-exact (`7`T `-e adder`, `128 GiB`) | `583/619` (`292 / 291`) | `1,206.53 s` | `1/36` | `0` | `1.000× W-GM / 1.000× W-AM` | `1.000× W-GM / 1.000× W-AM` |
| **LeanQbe Wasm32-SFI + C0** (`1`T, `< 4 GiB` `.checked`) | **`604/619`** (`303 / 301`) | **`543.36 s`** | `24/36` | **`604/604`** | **`6.820× W-GM / 0.727× W-AM`** (`n = 580`) | **`37.640× W-GM / 3.689× W-AM`** |
| **LeanQbe Native C++20 + C0** (`1`T) | **`605/619`** (`304 / 301`) | **`498.91 s`** | `24/36` | **`605/605`** | **`9.184× W-GM / 0.909× W-AM`** (`n = 581`) | **`50.301× W-GM / 4.640× W-AM`** |

*Higher ratios are faster (`upstream / LeanQbe`). Same-host Wasm32 overhead vs. Native is
`1.357× W-GM / 1.360× W-AM` (`n = 604`). In Native mode, one circuit (`signed/genmul/sp-dt-csf`)
was rejected by the C0 checker (`rc = 0`) and counted as unsolved. On an `80`-problem algebraic
bitvector suite ([run_wasm_tactic_bench.py](../bench/arisca/run_wasm_tactic_bench.py)), the
experimental legacy pilot `arisca_wasm_decide` tactic (`WasmAriscaPilotTactic`) solves `80/80` vs.
`56/80` for `bv_decide` (`PAR-2 1.36 s` vs. `7.86 s` at `12 s`; `0.626× W-GM / 0.318× W-AM`, lower
is faster), minting a per-goal `_leanqbe.arisca_wasm.ax_*` axiom and invoking host `python3`/`cc`
on cache miss (separately, importing `BvDecideQbe.AriscaRunExec` activates the `runExec`-backed
variant described above).*

### Proof Checking, CEC v2, & AIGER 1.9 Model Checking

- **Full Binary LRAT (`LratBytes`):** [Claims/X64/Lrat.lean](../LeanQbe/Claims/X64/Lrat.lean) and
  [Claims/Arm64/Lrat.lean](../LeanQbe/Claims/Arm64/Lrat.lean) prove unconditional termination,
  UNSAT soundness (`ret = 1 → ∃ cnf, parseDimacs bytes = some cnf ∧ cnf.Unsat`, `≤ 2,048 B` stack),
  a parser-free `ValidDimacsCnf` corollary, and RUP+del (`1#64`) + reject (`0#64`) witnesses,
  paired with closed zero-`hbuild` `Realization`s and non-RUP RAT `Returns` witnesses in
  [X64/AsmV2](../LeanQbe/Claims/X64/AsmV2.lean) and [Arm64/AsmV2](../LeanQbe/Claims/Arm64/AsmV2.lean).
- **Zero-LRAT CEC v2 (`Cec`, `CecFrontDoor`, `CecFrontDoor19`, `CecHybrid`, `CecHybridGuest`, `IndInv`/`WasmPdr`):**
  - `Cec` (`520` fns; `2,072 B` x86-64 / `1,904 B` Arm64 stack): closed dual-arch Assembly
    `FnSpec`, `emit_eq`, `20 → MiterEquiv`, `10 → MiterNonEquiv`, Tier-1 Kitten & Tier-2 Kissat
    witnesses.
  - `CecFrontDoor` (`540` fns; `541` in `cecFdUnit`) & `CecFrontDoor19` (`548` fns, `2,120 B` /
    `1,952 B` stack): AIGER 1.9 + `RMAP1` front doors linking onto `Cec` (`20 → TraceEquiv`,
    `10 → MiterNonEquiv`, `emit_eq`, conditional `.o` `.text` `obj_sound` with `lm.relocs = []`).
    `CecFrontDoor19` enforces `ResetCompat` via `fd19_check_resets`, whereas earlier `CecFrontDoor`
    assumes matching initial latch states under `rm.toRegCorr`.
  - `CecHybrid` (`584` host fns, `31,120 B` host stack): guest-parametric Kitten+Kissat+ARiSCA
    certificates in `Claims/{X64,Arm64}/CecHybrid.lean`, plus closed composition with the `310`-fn
    C++20 `WasmGuest` (`6,352 B` / `5,440 B` guest stack, `wm.auxBytes = 0`) in
    `Claims/{X64,Arm64}/CecHybridGuest.lean`.
  - `AigerWitness` (`23` fns, `192 B` / `192 B` stack) & `AigerBmc` (`544` fns, `2,104 B` /
    `1,936 B` stack): standalone HWMCC safety-witness checker (`10 → BadReachableAt`) and `k`-step
    bounded model checker (`20 → SafeUpTo`, `10 → ∃ t ≤ k, BadReachableAt`, `emit_eq`, conditional
    `.text` `obj_sound` with `lm.relocs = []`).
  - `IndInv` (`547` fns) & `WasmPdr` (`583` fns = `35`-fn Wasm-SFI C++20 IC3/PDR guest + `547` host
    + `1` wrapper; [WasmPdr/Bridge.lean](../LeanQbe/T/Examples/Cec/IndInv/WasmPdr/Bridge.lean)):
    unbounded AIGER safety (`SafeAlways`) at QBE-IR / Wasm-SFI / `FastInterp` level.
  - **Gate-level netlist semantics & verified x86-64 native checkers (`Cec/Netlist/`, `ShardCoverNative`, `MulCutNative`, `ElabAigNative`, `VerilogSpanNative`, `WordAigNative`):**
    [ReactiveSemantics.lean](../LeanQbe/T/Examples/Cec/Netlist/ReactiveSemantics.lean) formalizes
    Alur–Henzinger reactive-round semantics for single- and multi-clock `ElabNetlist` and raw
    `NetlistModule` with AIG-lowering soundness;
    [ReactiveElabSound.lean](../LeanQbe/T/Examples/Cec/Netlist/ReactiveElabSound.lean) bridges raw
    structural Verilog AST rounds to elaborated netlists (with decidable structural validator
    `checkElabMatchesRaw` and a parsed 2-gate + 1-DFF Verilog witness);
    [RMapBijectivity.lean](../LeanQbe/T/Examples/Cec/Netlist/RMapBijectivity.lean) proves
    `BijectiveRMap` directly in Lean's kernel via `PackedPerm16k` and `rfl` (scaling to `11,548`
    flip-flops); and
    [NativeWitnessEmit.lean](../LeanQbe/T/Examples/Cec/Netlist/NativeWitnessEmit.lean) &
    [AigToBvp1.lean](../LeanQbe/T/Examples/Cec/Seq/AigToBvp1.lean) (`52d0cc7b2`) provide
    chip-agnostic `O(N)` `ByteArray` wire/witness emitters (`encodeCecProbBA`,
    `buildFullMiterAndTrimShards`, `buildMulCutWitnessFromAigerSeq`) for `ShardCoverNative` and
    `MulCutNative`; and
    [SiliconMiterBridge.lean](../LeanQbe/T/Examples/Cec/Netlist/SiliconMiterBridge.lean) provides
    the arch-free, solver-free, chip-agnostic Tier-0 master composition bridge
    (`qSeqSiliconStepEquiv_of_zero_gap_posts`, `baochip1xSiliconCorrectness_of_zero_gap_posts` via
    [SiliconMiterBao1x.lean](../LeanQbe/T/Examples/Quartz/Bao1x/Netlist/SiliconMiterBao1x.lean),
    `≤ std3`) uniting all five verified native checkers directly into `Baochip1xSiliconCorrectness`
    and `ByteSpanNetlistSat` without unproved lowering hypotheses. Five compact arch-free QBE-IR
    checkers with closed x86-64 `byteSem`
    `@[native_realization]` images accelerate netlist and word-level hardware verification via
    `runExec`: `Cec/ShardCoverNative`
    ([Cert.lean](../LeanQbe/T/Examples/Cec/ShardCoverNative/Cert.lean)) +
    [NativeShardCover.lean](../LeanQbe/T/Amd64/Examples/NativeShardCover.lean) (`5`-fn COI-trim
    witness and mask-coverage checker), `Cec/MulCutNative` v2
    ([Cert.lean](../LeanQbe/T/Examples/Cec/MulCutNative/Cert.lean)) +
    [NativeMulCut.lean](../LeanQbe/T/Amd64/Examples/NativeMulCut.lean) (`40`-fn unit exporting both
    AIG sub-circuit cut/substitution checker `aigCutSubstCheckProc` and `MulStage1` linkage checker
    `mulCutLinkCheckProc`, proving `miterEquiv_mul1Sub_of_mulCutLinkPosts` `≤ std3`, R2 `-45.4%` pub
    `.olean` diet), `Cec/ElabAigNative`
    ([Cert.lean](../LeanQbe/T/Examples/Cec/ElabAigNative/Cert.lean),
    [Emit.lean](../LeanQbe/T/Examples/Cec/ElabAigNative/Emit.lean)) +
    [NativeElabAig.lean](../LeanQbe/T/Amd64/Examples/NativeElabAig.lean) (`17`-fn linear-pass
    `ElabNetlist → AigerSeq` `ELAG` v1 lowering checker and `EMAP` v1 `ELAG`-to-`CEC2` miter-linkage
    checker `elabToMiterCheckProc`), `Cec/VerilogSpanNative`
    ([Cert.lean](../LeanQbe/T/Examples/Cec/VerilogSpanNative/Cert.lean),
    [SiliconEmit.lean](../LeanQbe/T/Examples/Cec/VerilogSpanNative/SiliconEmit.lean)) +
    [NativeVerilogSpan.lean](../LeanQbe/T/Amd64/Examples/NativeVerilogSpan.lean) (`15`-fn `4,965 B`
    4-pass `VSP1` raw-Verilog byte-span/hierarchy/ELAG/clock checker and chip-agnostic `O(N)`
    witness emitter), and `Quartz/Backend/WordAigNative`
    ([Cert.lean](../LeanQbe/T/Examples/Quartz/Backend/WordAigNative/Cert.lean),
    [ModSound.lean](../LeanQbe/T/Examples/Quartz/Backend/WordAigNative/ModSound.lean),
    [ModEmit.lean](../LeanQbe/T/Examples/Quartz/Backend/WordAigNative/ModEmit.lean)) +
    [NativeWordAig.lean](../LeanQbe/T/Amd64/Examples/NativeWordAig.lean) (`24`-fn `0`-scratch-byte
    modular x86-64 image exporting `check_mod_word_miter` only across all `20` Quartz `WordOp`s plus
    modular calls — after `292ee50ab` pruned unused flat-v1 `check_word_aig` for `-7,323` net LOC
    and `-38.59 MiB` `.private` — proving `modWordPkg_eq_origProb_left_of_post` (`≤ std3`) by
    composing `flattenModQSeq_sound` and `modWordToMiterCheckProc` to close
    `QSeqModule.stepFn → origProb.outs[*].1`, paired with strashed runtime `MWW1` witness emission
    `buildBaochipModWordToMiterWitnessBA`).
  - *Measured CEC capabilities:* Parametric adder scaling through `w = 4096` (`9/9` through
    `w = 512`, `15/15` mutated carry/Trojan bugs caught), differential Yosys/ABC fuzzing (caught 2
    real soundness bugs in Yosys 0.65, both fixed upstream; ~5,956 follow-up checks with 0
    disagreements), and hybrid multiplier CEC (`240/240` MAC fusion, `98/184` on the broader
    Yosys/ABC multiplier-CEC suite with `12/12` bug-mutant detection and `0` false accepts).
    Details in [benchmark_provenance.md](benchmark_provenance.md).

---

## WP-Guarded Native Execution, `FastInterp`, `grind` Checkers, `LCNF` & Kernels

- **Native loader & attestation (`native/`, `attest/`, `Native/`):**
  - [LeanQbeNative.lean](../native/LeanQbeNative.lean) imports `Init` only and exposes `7` `private`
    `@[extern c inline]` primitives totaling `23` lines of C (`≤ 40` CI cap enforced by
    [native/check.sh](../native/check.sh), zero `import all LeanQbeNative` repo-wide).
  - [LeanQbeAttest.lean](../attest/LeanQbeAttest.lean) (`148` code lines `≤ 150`, `1` `.axiomDecl`
    site, `0` `evalExpr`/`evalConst`) and [ExecConfig.lean](../LeanQbe/T/Native/ExecConfig.lean)
    expose `LeanQbe.Attest.runExec` (`.auto` / `.nativeOnly` / `.interpOnly` / `.kernelOnly`) and
    `0`-axiom `probeExec` (arbitrary `.interp` hooks are permanently sealed out of `LeanQbeAttest`).
  - [NatBytes.lean](../LeanQbe/T/Native/NatBytes.lean) encodes byte blobs as length-sentineled `Nat`
    literals (`littleEndian bs + 2^(8*L)`). [Std3Guard.lean](../LeanQbe/T/Native/Std3Guard.lean)
    provides `assert_std3` / `Std3Session` (adversarially tested in
    [Std3GuardTest.lean](../LeanQbeTest/T/Std3GuardTest.lean)).
  - Non-circular Tier-1 workspace ([tier1/lakefile.toml](../tier1/lakefile.toml)): separates
    Tier-1 proof automation and native-execution consumers from Tier-0 `LeanQbe/` (enforced by
    firewall rule `[J1]` — with zero transitional Tier-0 exclusions — and
    [scripts/tier1_check.sh](../scripts/tier1_check.sh) with tiered
    `audit_axioms --allow-attest-obs`), hosting shared proof-assembly helpers
    ([Tier1.PostKit](../tier1/Tier1/PostKit.lean)), static host realization bundles
    ([Tier1.Host](../tier1/Tier1/Host.lean)) + `Tier1.Host.QbeCompiler`, `tier1/SundanceTactic/`
    (`by sundance` + `Tier1.Host.CheckCoreExt{X64,Arm64}`), `tier1/Bao1xNetlist/` (`10`
    JIT-attested Bao1x modules), `tier1/Examples/`
    (`NativeCollatz`, `NativeLrat*`, `NativeLimbs*`, `NativeCec/*`, `PolyDenote/*`, `WasmSfiLz4/*`),
    and `tier1/Bench/GrindCheckers/*`; `bv_decide_qbe/` depends on (`require`s) `tier1` and
    `Tier1.Host`, and legacy `examples/_common/` is permanently retired.
  - Verified bytecode interpreter [FastInterp/Entry.lean](../LeanQbe/T/FastInterp/Entry.lean) +
    packed 8-byte VM [Pack64VM.lean](../LeanQbe/T/FastInterp/Pack64VM.lean) (with
    [Pack64VMStep.lean](../LeanQbe/T/FastInterp/Pack64VMStep.lean) factored alongside
    [Pack64VMStepSpec.lean](../LeanQbe/T/FastInterp/Pack64VMStepSpec.lean) and direct anti-TailMerge
    dispatch) + direct single-call bridge `pack64InterpHook`
    ([AttestBridge.lean](../LeanQbe/T/FastInterp/AttestBridge.lean) proves `Pack64` equal to
    `interpFlatCallBA` in Lean with `0` extra axioms): includes verified block-local `12`-form CISC
    address-mode folding (including 2-level affine chains), narrow-store truncation elimination
    (`trunc32 → st4*`, `trunc8 → st1*`), and signed-byte branch normalization (`jsgt8`/`jslt8`) in
    [FuseAmode.lean](../LeanQbe/T/FastInterp/FuseAmode.lean) /
    [FuseAmodeLemmas.lean](../LeanQbe/T/FastInterp/FuseAmodeLemmas.lean), `45` verified CFG-safe
    superinstructions ([SuperOpSpec.lean](../LeanQbe/T/FastInterp/SuperOpSpec.lean),
    [SuperOpLemmas.lean](../LeanQbe/T/FastInterp/SuperOpLemmas.lean),
    [Pack64SuperChainLemmas2.lean](../LeanQbe/T/FastInterp/Pack64SuperChainLemmas2.lean): `32` base
    + `13` solver-hot opcodes `143..155` spanning `6` families and branchless comparisons), `9`
    active verified pure-Lean stdlib kernel families dispatched via opcode `130`
    ([Pack64StdKernel.lean](../LeanQbe/T/FastInterp/Pack64StdKernel.lean), including 4×-unrolled
    `LimbAddKernel` carry chains, Kissat-hot `ScanKernel`/`MemKernel` scans and copies, and zero-RC
    `IndirectScanKernel` handlers, after retiring dead `op128`/`op129` legacy kernels;
    `FastInterp.Hub` tracks `166` direct modules), verified `CheckCoreFiPrepass` /
    `SundanceFiPrepass` static inlining plans, and the `[A7]`-isolated `RB64` register-based 64-bit
    IR compiler with symbolic block optimization
    ([BlockOptLemmas.lean](../LeanQbe/T/FastInterp/RB64/BlockOptLemmas.lean), `checkBlockOpt` +
    `truncSt4` + `jsgt8`/`jslt8` + full `12`-form address-mode fusion) and end-to-end lowering
    ([E2ELemmas.lean](../LeanQbe/T/FastInterp/RB64/E2ELemmas.lean)). Compiled `Pack64VM` runs still
    rely on `4` `@[extern c inline]` `ByteArrayLE` polyfills (`26` C lines) over unmodified
    `leanc`-emitted C (plus [fi_pack64_rt.c](../scripts/perf/fi_pack64_rt.c) for static ELF
    bundles; the legacy `opt_pack64_c.py` C-rewriter stack has been retired; historical Clang
    dispatch sweep in [fi_clang_dispatch_sweep.md](reports/fi_clang_dispatch_sweep.md)).
- **Unified SMT Proof Checking (`CheckCoreExt`: `Cpc` & `Sundance`) & `by sundance` Tactic:**
  [CheckCore/Proofs/SubLink.lean](../LeanQbe/T/Examples/Cpc/CheckCore/Proofs/SubLink.lean) composes
  `10` already-verified C0 sub-checker engines (`210` functions in `sharedSubCheckerFns`: `LcnfC0BigNum`,
  `lratBytesModule`, `cc_module`, `lfkCore`, `ordC0_module`, `bvpoly_module`, `ac_module`,
  `Cutsat` LIA, and `CommRing` BV64/Int + `bbCoreModule` `63`-fn Bitblast core) with zero re-proofs
  (`sharedSubCheckersMod_ok`),
  [Sub/AcCrpLia.lean](../LeanQbe/T/Examples/Cpc/CheckCore/Proofs/Sub/AcCrpLia.lean) +
  [SubBridges.lean](../LeanQbe/T/Examples/Cpc/CheckCore/Proofs/SubBridges.lean) prove whole-module
  `ModuleOk` (`checkCoreExtModule_ok`, **`401` fns = `210` linked + `191` CheckCore-local**),
  `0x0081..0x0088` `SubDispatch`, and byte-entry soundness (`cpc_check_phase1_core_bytes_unsat` →
  `Prob.Unsat`, `cpc_check_sundance_core_bytes_unsatDt` → `Prob.UnsatDt`),
  [SundanceProcBridge.lean](../LeanQbe/T/Examples/Cpc/CheckCore/Proofs/SundanceProcBridge.lean)
  packages `cpc_check_sundance_core_bytes` as `checkCoreExtSundanceProc` (`≤ std3`, consistency,
  totality, and `Prob.UnsatDt` soundness), and dual-arch x86-64/AArch64 `byteSem`
  `@[native_realization]` images (`80+80` cert shards, PR 347) realize `CheckCoreExt` natively in
  [X64 NativeCheckCoreExt](../LeanQbe/T/Amd64/Examples/NativeCheckCoreExt.lean) and
  [Arm64 NativeCheckCoreExt](../LeanQbe/T/Arm64/Examples/NativeCheckCoreExt.lean). Alongside
  it, the standalone `145`-fn Sundance checker
  ([Sundance/Proofs/CheckCert.lean](../LeanQbe/T/Examples/Sundance/Proofs/CheckCert.lean)) has
  closed host-free dual-arch `byteSem` `@[native_realization]`s
  ([X64 NativeSundanceCheck](../LeanQbe/T/Amd64/Examples/NativeSundanceCheck.lean),
  [Arm64 NativeSundanceCheck](../LeanQbe/T/Arm64/Examples/NativeSundanceCheck.lean)) with accepting
  and rejecting `ByteSteps` `Returns` witnesses (`≤ std3`). In the companion self-certifying
  Sundance solver (`Sundance/Src/`), [CdclT.lean](../LeanQbe/T/Examples/Sundance/Src/CdclT.lean)
  and [ArrayTheory.lean](../LeanQbe/T/Examples/Sundance/Src/ArrayTheory.lean) upgrade `CdclT` +
  `LRAT` with 2-watched-literals, VSIDS, geometric restarts, and upward Array saturation;
  [Cnf.lean](../LeanQbe/T/Examples/Sundance/Src/Cnf.lean) and
  [KissatBridge.lean](../LeanQbe/T/Examples/Sundance/Src/KissatBridge.lean) add a `QF_BOOL`
  pure-clause Tseitin bypass and zero-copy DIMACS streaming; and
  [BvTheoryElim.lean](../LeanQbe/T/Examples/Sundance/Src/BvTheoryElim.lean) (`bvTheoryElimFns_wf`,
  `≤ std3`) adds fail-closed certified `QF_ABV` / `QF_UFBV` / `QF_AUFBV` theory reduction
  (`RulesArray` + `SUB_CC` + `SUB_ART` UNSAT proofs checked by the verified checker and independent
  `"ABVM"` SAT model validation wired into
  [Driver.lean](../LeanQbe/T/Examples/Sundance/Src/Driver.lean); the solver heuristics themselves
  are untrusted for soundness). Built on `CheckCoreExt`, the `tier1/`-hosted **`by sundance`**
  reflection tactic (`tier1/SundanceTactic/`:
  [Tactic.lean](../tier1/SundanceTactic/Tactic.lean),
  [Reify.lean](../tier1/SundanceTactic/Reify.lean),
  [Solve.lean](../tier1/SundanceTactic/Solve.lean),
  [Preprocess.lean](../tier1/SundanceTactic/Preprocess.lean),
  [IteLemmas.lean](../tier1/SundanceTactic/IteLemmas.lean),
  [Datatypes.lean](../tier1/SundanceTactic/Datatypes.lean),
  [Checker.lean](../tier1/SundanceTactic/Checker.lean), wired to
  [Tier1.Host.CheckCoreExtX64](../tier1/Tier1/Host/CheckCoreExtX64.lean) &
  [Arm64](../tier1/Tier1/Host/CheckCoreExtArm64.lean) and verified in
  [SundanceTacticNativeTest](../tier1/Test/SundanceTacticNativeTest/Native.lean)) closes goals
  across `Prop`, `Int` linear arithmetic (`LIA`), `Nat → Int` preprocessing,
  `ite`/`dite`/`cond`/`bif`/`max`/`min`, algebraic datatypes (`SmtDatatype`/`deriving SmtDatatype`),
  first-order quantifiers (`∀`/`∃`, [Quant.lean](../tier1/Test/SundanceTacticTest/Quant.lean)),
  mixed `QF_UFLIA` (`Goal.lowerUflia`), and `BitVec w` (`QF_BV`/`QF_UFBV`) by invoking the untrusted
  Sundance solver (via persistent `sundance-solve --serve` with `@[noinline] solveInterpIO` LCNF
  hoist fix or flat-IR interpreter fallback), checking the returned proof via `LeanQbe.Attest.runExec`
  against unified **`401`-fn** `checkCoreExtSundanceProc` (`NativeCheckCoreExt` or
  `checkCoreExtInterpRealLit`, selectable via `sundance.checker`), and closing the goal via
  `O(|p| log |p|)` prefix-checked `checkCoreExt_refute_prefix_sized`. Core reflection and
  refutation soundness theorems in
  [Sundance/Tactic/Refute.lean](../LeanQbe/T/Examples/Sundance/Tactic/Refute.lean)
  (`sundance_refute`, `sundance_refute_sized`),
  [Sundance/Tactic/DatatypeSound.lean](../LeanQbe/T/Examples/Sundance/Tactic/DatatypeSound.lean), and
  [Sundance/Tactic/RefuteCheckCoreExt.lean](../LeanQbe/T/Examples/Sundance/Tactic/RefuteCheckCoreExt.lean)
  (`checkCoreExt_refute`, `checkCoreExt_refute_sized`, `checkCoreExt_refute_prefix_sized`) depend
  strictly on `≤ std3`, while each tactic invocation adds one `_interp_obs` or `_native_obs`
  observation axiom. SAT countermodels are pretty-printed (`sundance.showModel`) rather than
  reconstructed; open solver/checker gaps, fail-closed boundaries, and the post-R64 `strat10k`
  DevRez ratchet (`511 -> 419`, `3,383 / 10,000` solved at `9cc1c2e37`) are tracked in
  [sundance_deviation_ledger.md](sundance_deviation_ledger.md).
- **Verified `MiniRust` & `MiniRustSpec` Frontends (`LeanQbe/T/Frontend/{MiniRust,MiniRustSpec}/`):**
  - `MiniRust` (`8` modules: [CompileSound.lean](../LeanQbe/T/Frontend/MiniRust/CompileSound.lean),
    `Syntax`, `Layout`, `Sem`, `Compile`, `CompileWf`, `CompileSoundOps`, `Examples`) proves
    end-to-end demonic refinement (`compileFunc_sound`, `compileProgram_sound`, `≤ std3`) from an
    AeneasBelt-compatible Rust MIR subset (`MrITree`/`MrMem`, stack-allocated `&mut` borrowing,
    enums with `SetDiscriminant`/`Downcast`/`switchInt`, and bounds-checked indexing) to
    `LeanQbe.T.WP` / `ModuleOk`, realized symmetrically to closed host-free x86-64 and AArch64
    `byteSem` machine code for all `4` verified functions (`mr_checked_add`, `mr_sum_array`,
    `mr_mut_ref_swap`, `mr_option_add`) in
    [X64 NativeMiniRust.lean](../LeanQbe/T/Amd64/Examples/NativeMiniRust.lean) and
    [Arm64 NativeMiniRust.lean](../LeanQbe/T/Arm64/Examples/NativeMiniRust.lean).
  - `MiniRustSpec` (`44` modules under [LeanQbe/T/Frontend/MiniRustSpec/](../LeanQbe/T/Frontend/MiniRustSpec/README.md), including `22` verbatim
    AeneasBelt `Specr` + `MiniRust` TCB modules under `Upstream/`:
    [Upstream/All.lean](../LeanQbe/T/Frontend/MiniRustSpec/Upstream/All.lean),
    [Upstream/Lang/LangStep.lean](../LeanQbe/T/Frontend/MiniRustSpec/Upstream/Lang/LangStep.lean),
    [Upstream/Lang/Machine.lean](../LeanQbe/T/Frontend/MiniRustSpec/Upstream/Lang/Machine.lean),
    [StepKit.lean](../LeanQbe/T/Frontend/MiniRustSpec/StepKit.lean),
    [RegSem.lean](../LeanQbe/T/Frontend/MiniRustSpec/RegSem.lean),
    [ScalarLangKit.lean](../LeanQbe/T/Frontend/MiniRustSpec/ScalarLangKit.lean),
    [CompileSoundThm.lean](../LeanQbe/T/Frontend/MiniRustSpec/CompileSoundThm.lean),
    [AeneasProgramBridge.lean](../LeanQbe/T/Frontend/MiniRustSpec/AeneasProgramBridge.lean),
    [BasicMemBridge.lean](../LeanQbe/T/Frontend/MiniRustSpec/BasicMemBridge.lean),
    [Examples.lean](../LeanQbe/T/Frontend/MiniRustSpec/Examples.lean), and supporting equivalence
    shards) embeds the unmodified AeneasBelt `MiniRust.Machine.step` / `MiniRust.Machine.new`
    (`ConcurrentMemory` + `BasicMem X86_64`) operational semantics, proves exact bidirectional
    source equivalence (`aeneasCallWp_iff_regFuncWp`) and whole-program `Specr.SafeStepsIO` /
    `MiniRust.Machine.SafeProgram` compiler soundness (`compileFunc_sound_aeneas`,
    `compileFunc_sound_safeStepsIO_u64_bin`, `≤ std3`, currently for `PureLocalScalarFn`), and
    realizes both Euclidean `mr_spec_gcd` and the verbatim 7-local Charon `aeneas_gcd`
    symmetrically to closed host-free x86-64 and AArch64 `byteSem` machine code
    (`{mrSpecGcd,aeneasGcd}_x64_spec` in
    [X64 NativeMiniRustSpec.lean](../LeanQbe/T/Amd64/Examples/NativeMiniRustSpec.lean),
    `{mrSpecGcd,aeneasGcd}_arm64_spec` in
    [Arm64 NativeMiniRustSpec.lean](../LeanQbe/T/Arm64/Examples/NativeMiniRustSpec.lean)).
- **Hardware RTL-to-ISA Verification (`Quartz / Bao1x`):**
  Organized in a 3-directory `Bao1x/{Arch,Verify,Netlist}` Tier-0 layout paired with Tier-1
  `tier1/Bao1xNetlist/`:
  [Baochip1xCorrectnessSpec.lean](../LeanQbe/T/Examples/Quartz/Bao1x/Verify/Baochip1xCorrectnessSpec.lean)
  (`≤ std3`, zero AIG/CEC/SAT/QBE imports) states the auditor-facing whole-chip silicon correctness
  contract (`SiliconFunctionalPins`, `2,319`-bit connected output projection `projSiliconOut`,
  non-vacuous `SiliconStepEquiv`, `1,248`-FF ATPG erasure, `412`-FF debug decoupling,
  `1,210`/`3`/`38` async-reset partition, `18`-SRAM multi-clock bisimulation + `RV32` refinement,
  and universal `transfer_hyperproperty`), instantiated directly in
  [SiliconDatasheetTheorems.lean](../LeanQbe/T/Examples/Quartz/Bao1x/Verify/SiliconDatasheetTheorems.lean)
  (`≤ std3`, `+12` headlines in `bao1x.txt`) to prove `transfer_state_inv_silicon` and `11` turnkey
  silicon-level 2-trace security noninterference & 1-trace SoC datasheet theorems directly over
  physical `(siliconStep ⊗ ChipRams18)` silicon runs (ATPG noninterference, `CoreUser`
  Hamming-distance separation & sticky lock, JTAG debug idle isolation, AXI4-to-AXI4-Lite adapters,
  CSR bridge AW/AR mutex, Mailbox FIFO/AbortFSM + physical cut-SRAM zero-RDW, ticktimer, idleSleep
  `sleepReq`, `cramsocTimer`/`d11cTime`, and `20`-bank `irqarray0..19` W1C). Furthermore,
  [Bao1xCtRefinesKraken.lean](../LeanQbe/T/Examples/Quartz/Bao1x/Verify/KrakenRefines/Bao1xCtRefinesKraken.lean)
  (`CT-2`, `9` `Bao1xCt*` modules in `KrakenRefines/`) and
  [Bao1xCtEndToEnd.lean](../LeanQbe/T/Examples/Quartz/Bao1x/Verify/EndToEnd/Bao1xCtEndToEnd.lean)
  (`CT-3`/`CT-3B`, `25` `Bao1xCt*` modules in `EndToEnd/` incl. `Bao1xCtMemEqualPolicy` and `19`
  equal-cycle two-secret `Bao1xCtWitness*` shards) extend M3/M4 to **`6` 100% TCB-free
  constant-time + functional correctness theorems** (`ct_memequal32` & `addMul32` across
  `qVexRiscvCore`, `qBaochip1xSiliconWrap`, and coupled `11,548`-FF silicon netlists +
  `41`/`242`-cycle concrete witnesses, `TCB_FIREWALL_OK`, `0` `Kraken.*`/compiler leakage), on top
  of M3/M4 functional execution (`9` `Bao1xEndToEnd` theorems), M1/`CT-1` + unified M-mode &
  [MmioSem](../Kraken/RISCV/MmioSem.lean) (Audit R77 fixes), and M2/`CT-3A` (`LeanQbeRv32` `24`
  modules, `62/62` `riscv.txt` wired in `scripts/check.sh`). The standard-cell TCB
  and word-level certificates are split across two non-circular tiers: `14` pure `≤ std3` Tier-0
  `.lean` modules in `LeanQbe/T/Examples/Quartz/Bao1x/Netlist/` (`StdCells51`, `StdCellsSeq`,
  [CellLibAudit.lean](../LeanQbe/T/Examples/Quartz/Bao1x/Netlist/CellLibAudit.lean),
  `WholeChipAlign`, [SiliconMiterBao1x.lean](../LeanQbe/T/Examples/Quartz/Bao1x/Netlist/SiliconMiterBao1x.lean),
  and the `62`-module `98,160`-op modular `W2AG` v1
  [QuartzWordCerts.lean](../LeanQbe/T/Examples/Quartz/Bao1x/Netlist/QuartzWordCerts.lean) +
  `Codec`/`Soc`/`VexComb`/`VexSeq`, `baochip1xModWordPkg_{wf,sound}`, `0` `_native_obs`, registered
  in `LeanQbe.T.Examples.Hub`, `+21` headlines in `bao1x.txt`) and `10` Tier-1 JIT-attested modules
  in `tier1/Bao1xNetlist/` (`29` audited theorems in
  `scripts/headlines.d/tier1/{bao1x,bao1x_oracle_x64}.txt`, `≤ std3 + attest_obs`):
  [WholeAttest.lean](../tier1/Bao1xNetlist/WholeAttest.lean) (`238` LOC, pure `≤ std3`) wires
  `Baochip1xWholeShardPlan`, `CellLibAuditBundle`, and
  [WrapperAudit.lean](../tier1/Bao1xNetlist/WrapperAudit.lean) (in-kernel parsing and
  `RawNetlistReactiveRound` truth-table verification of all `12` composite sequential wrappers
  directly from SHA-256-pinned Verilog sources, including byte-level async-vs-sync clear
  separation) into `Baochip1xSiliconCert`, separated from the internal Layer-4 witness stitching
  and `MetaM` builders in [ZeroGapBridge.lean](../tier1/Bao1xNetlist/ZeroGapBridge.lean)
  (`baochip1x_silicon_correctness_native_layer4`, `declareLiveWholeChipCertNativeLayer4`),
  [Sha256Attest.lean](../tier1/Bao1xNetlist/Sha256Attest.lean), `JitCecCore`, `AriscaMulBridge`,
  [ZeroGapBridge.lean](../tier1/Bao1xNetlist/ZeroGapBridge.lean),
  [Layer4ComposeTest.lean](../tier1/Bao1xNetlist/Layer4ComposeTest.lean), `SyntheticCec`, and opt-in
  [LiveWholeChip.lean](../tier1/Bao1xNetlist/LiveWholeChip.lean). Meanwhile, generic netlist
  infrastructure in `LeanQbe/T/Examples/Cec/Netlist/` — including the decoupled chip-agnostic
  Tier-0 master bridge
  [SiliconMiterBridge.lean](../LeanQbe/T/Examples/Cec/Netlist/SiliconMiterBridge.lean)
  (`baochip1xSiliconCorrectness_of_zero_gap_posts` via `SiliconMiterBao1x`, `≤ std3`) — and the
  **`24`-fn** verified x86-64 modular `ModWordPkg`-to-`CEC2` left-miter checker in
  `Quartz/Backend/WordAigNative`
  ([Cert.lean](../LeanQbe/T/Examples/Quartz/Backend/WordAigNative/Cert.lean),
  [ModSound.lean](../LeanQbe/T/Examples/Quartz/Backend/WordAigNative/ModSound.lean):
  `modWordPkg_eq_origProb_left_of_post` `≤ std3`,
  [ModEmit.lean](../LeanQbe/T/Examples/Quartz/Backend/WordAigNative/ModEmit.lean)) +
  [NativeWordAig.lean](../LeanQbe/T/Amd64/Examples/NativeWordAig.lean) (`check_mod_word_miter`
  only after `292ee50ab` pruned flat-v1 `check_word_aig` for `-7,323` net LOC and `-38.59 MiB`
  `.private`) compose with `MulCutNative`
  v2 (`mulCutLinkCheckProc`), `ShardCoverNative`, `ElabAigNative`, and `VerilogSpanNative`.
  [Baochip1xRefinesRv32.lean](../LeanQbe/T/Examples/Quartz/Bao1x/Verify/Invariants/Baochip1xRefinesRv32.lean)
  and
  [Baochip1xChipRams18.lean](../LeanQbe/T/Examples/Quartz/Bao1x/Verify/Invariants/Baochip1xChipRams18.lean)
  prove whole-chip `11,548`-FF (`4,625` `VexRiscvCore` + `1,120` `VexCacheSrams` + `5,803`
  `CramAxiSoc`) refinement (`baochip1x_refines_rv32_dispatch`,
  `baochip1x_netlistTrace_refines_rv32_of_dispatch`) and closed-loop multi-clock bisimulation +
  `RV32` projection coupling all `18` behavioral cut SRAM macros (`16` cache + `2` `1024×32`
  mailbox) across all `5` clock domains (`netlistWithChipRams18_bisim_siliconWrap`,
  `netlistWithChipRams18_bisim_functional`, `netlistWithChipRams18_refines_rv32`; **`339`** audited
  root `≤ std3` theorems in `scripts/headlines.d/bao1x.txt` plus **`62`** RISC-V `≤ std3` theorems
  in `scripts/headlines.d/riscv.txt`, **`49`** generic netlist & native checker theorems in
  `scripts/headlines.d/cec_netlist_native.txt`, and **`29`** Tier-1 theorems in
  `scripts/headlines.d/tier1/{bao1x,bao1x_oracle_x64}.txt`), parameterized explicitly over
  `SiliconStepEquiv`, `18` cut SRAM behavioral models (`SramModel.lean`), and `4` confirmed silicon
  caveats (`NoAesMemStall`, `NoIoAtomics`, `TlbSingleHitDiscipline`, `SiliconCsrSemantics` in
  [AuditCaveats.lean](../LeanQbe/T/Examples/Quartz/Bao1x/Verify/AuditCaveats.lean)).
- **Verified `grind` C0 checkers (`LeanQbe/T/Examples/GrindCheckers/`):**
  - `Linarith` ([Linarith/Proc.lean](../LeanQbe/T/Examples/GrindCheckers/Linarith/Proc.lean),
    x86-64 native realization in
    [NativeGrindLinarith.lean](../LeanQbe/T/Amd64/Examples/NativeGrindLinarith.lean)): verified C0
    Farkas checker (`LFK1`, `17` fns: `10` C0 + `7` `LcnfC0BigNum`) and direct Bellman-Ford
    difference-logic solver (`ORD1`, `4` fns).
  - `AC` ([AC/Proc.lean](../LeanQbe/T/Examples/GrindCheckers/AC/Proc.lean)): verified `15`-fn C0
    direct associative-commutative normalizer (mode 0, no certificate) and rewrite-chain checker
    (mode 1), plus `CC` ([CC/Proc.lean](../LeanQbe/T/Examples/GrindCheckers/CC/Proc.lean), `14`-fn
    direct multi-sorted congruence closure), reusable `1`-fn TOCTOU `WasmHost`
    ([WasmHost/HostProgram.lean](../LeanQbe/T/Examples/GrindCheckers/WasmHost/HostProgram.lean)),
    and `114`-fn Wasm-SFI self-certifying `LinarithDirect`
    ([LinarithDirect/DirectProc.lean](../LeanQbe/T/Examples/GrindCheckers/LinarithDirect/DirectProc.lean)),
    packaged as `NativeProc` and `FastInterp` `Verified6` with 4-way benchmark harness
    ([BenchHarness.lean](../LeanQbe/T/Examples/GrindCheckers/BenchHarness.lean)).
- **Lean `LCNF` Runtime & Pipeline:**
  [Claims/Core/Lcnf.lean](../LeanQbe/Claims/Core/Lcnf.lean),
  [Claims/X64/LcnfRuntimeCore.lean](../LeanQbe/Claims/X64/LcnfRuntimeCore.lean),
  [Claims/X64/LcnfRuntime.lean](../LeanQbe/Claims/X64/LcnfRuntime.lean),
  [Claims/Arm64/LcnfRuntimeCore.lean](../LeanQbe/Claims/Arm64/LcnfRuntimeCore.lean), and
  [Claims/Arm64/LcnfRuntime.lean](../LeanQbe/Claims/Arm64/LcnfRuntime.lean) pair an `80`-fn
  pure-C0 runtime (`≤ 312 B` / `≤ 256 B` stack, `∀ Host`) with Perceus RC checker soundness (`perceus_sound`,
  `≤` monotonicity; exact empty-heap reclamation for exclusive ranked graphs proved in
  `LcnfE2EHeapNvTest.lean`) and first-order SSA lowering (`inFirstOrderFragment`, excluding
  `reset`/`reuse`/`isShared`). Both the runtime and composed first-order E2E
  (`lean_fn_compiled_{x64,arm64}`) target arbitrary `[hh : Host]`; `Claims/*/LcnfRuntime.lean`
  concrete non-allocating demo runs (`rt = 0#64`) and `5` hand-proved x64 demos bind `cert.host`.
  `lcnf_of_lean!` extraction is out-of-kernel, `3` float ops remain external, and C `lcnf_rt_init`
  is unverified.
- **Systems & Crypto Kernels:**
  [Claims/X64/Kernels.lean](../LeanQbe/Claims/X64/Kernels.lean) and
  [Claims/Arm64/Kernels.lean](../LeanQbe/Claims/Arm64/Kernels.lean) prove closed layout-polymorphic
  **Assembly** functional correctness for ChaCha20 single-block permutation (RFC 8439 §2.3.2),
  Curve25519 arithmetic primitives (`mul4x4`, `addMod25519`, `subMod25519`, not full X25519), and
  Union-Find (`find`, `union`), with no constant-time or side-channel claim. Separately,
  [FiatCrypto/P256/P256ADX.lean](../LeanQbe/T/Examples/FiatCrypto/P256/P256ADX.lean) and
  [FiatCrypto/P256/P256ADXSpec.lean](../LeanQbe/T/Examples/FiatCrypto/P256/P256ADXSpec.lean)
  prove `Func.IsCT` (`ObsSem.ct` noninterference) and `fnIsDoitSafe` for NIST P-256 Montgomery
  `p256_mul`/`p256_sqr` (without full TLS/ECDH protocol proofs), and
  [NativeHmacHkdf.lean](../LeanQbe/T/Amd64/Examples/NativeHmacHkdf.lean) (`hmacHkdfReal`) provides
  a closed host-free x86-64 `byteSem` `@[native_realization]` for the `20`-fn `Func.IsCT` + DOIT
  SHA-256 / HMAC-SHA256 / HKDF-SHA256 suite (`sha256_hash`, `hmac_sha256`, `hmac_sha256_verify`,
  `hkdf_extract_sha256`, `hkdf_expand_sha256`).

---

## Full Verification & Reproducibility Commands

Use [scripts/build_bounded.sh](../scripts/build_bounded.sh) for memory-bounded Lean builds
(`lake build --wfail` under a cgroup).

```bash
# 1. Fast README link, denylist, manifest, headlines, sync & Claims/ hygiene verification (<1 s)
python3 -B scripts/check_readme_claims.py --root . --fast --verify-headlines --check-sync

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

# 4. Run the Tier-1 runExec showcases (`Collatz`, full-RAT `LratBytes`, `Curve25519Limbs`, `Cec`,
#    `PolyDenote`/`PolyNorm`, and `by sundance`) via `tier1/` and `native_ci.sh`
timeout 600 bash scripts/tier1_check.sh --suite examples
timeout 600 bash -c 'cd tier1 && lake build --wfail NativeExamplesCore NativeExamplesX64 NativeCecX64 NativeCecInterpDemo PolyDenote PolyNorm'
timeout 600 bash scripts/native_ci.sh

# 4b. Standalone newcomer examples (independent Lake packages; see their READMEs)
timeout 600 bash -c 'cd examples/collatz_onefile && lake build && lake lean CollatzOneFile.lean'
timeout 600 bash -c 'cd examples/wordloop && lake build'
timeout 600 bash -c 'cd examples/wordloop_qbe && lake build'
timeout 600 bash -c 'cd examples/regex_c0 && lake build'

# 5. Build native CLI compilers and emit ELF64 relocatable objects
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- leanqbe leanqbe-arm64
.lake/build/bin/leanqbe --emit=obj -o /tmp/uf.o uf_bench
.lake/build/bin/leanqbe-arm64 --emit=obj -o /tmp/uf_arm64.o uf_bench

# 6. Full or auto-scoped verification gate (builds, audit_axioms, differential tests)
timeout 3600 bash scripts/check.sh
```

---

## Auditor Entrypoint Map (`LeanQbe/Claims/`, 79 Modules)

Every module below is `≤ 400` lines, restates its TCB definitions in `section KeyDefinitions`, and
enforces `≤ std3` inline via `#guard_msgs in #print axioms`. All `79` `LeanQbe/Claims/` modules
(`19` Core = `18` + `Determinism`, `30` X64, `30` Arm64) are indexed in [claims.d/](claims.d/)
(`21` group files, `178` formal claims, synced with `158` `scripts/headlines.d/` manifests /
`6,752` audited theorems across `7,424` tracked Lean modules and `0/17` firewall leaks incl.
`[J1]` two-tier non-circularity + `0` repo-wide simp-bomb hits across `8,244` files, alongside
`MainLink`, `LeanLCNF.Sem.E2E`, `LcnfC0E2ECertX64`, `CheckCoreExt`, `Sundance/Tactic`,
`Frontend/PhoasKit`, `MiniRust`, `MiniRustSpec`, `tier1/`, `FastInterp`/`RB64`, `Kraken.RISCV`
M-mode/`MmioSem`/`CT-1`, `LeanQbeRv32` (`CT-3A`), `Quartz/Bao1x` (`M3`/`M4` + `CT-2`/`CT-3`),
`Cec/Netlist` (`SiliconMiterBridge`), `Native{CheckCoreExt,SundanceCheck,MiniRust,MiniRustSpec,HmacHkdf,ShardCover,MulCut,ElabAig,VerilogSpan,WordAig}`,
`2` `T/` dev summaries, and `5` `LeanQbeTest/T/` audit modules):

| Scope | Hub | Claim Modules |
| :--- | :--- | :--- |
| **Arch-Free Core (`18`)** | [LeanQbeClaimsCore.lean](../LeanQbeClaimsCore.lean) | [MachineModel](../LeanQbe/Claims/Core/MachineModel.lean), [Dimacs](../LeanQbe/Claims/Core/Dimacs.lean), [Bitblast](../LeanQbe/Claims/Core/Bitblast.lean), [Arisca](../LeanQbe/Claims/Core/Arisca.lean), [AriscaWitnesses](../LeanQbe/Claims/Core/AriscaWitnesses.lean), [Compiler](../LeanQbe/Claims/Core/Compiler.lean), [WasmSfi](../LeanQbe/Claims/Core/WasmSfi.lean), [CecDefs](../LeanQbe/Claims/Core/CecDefs.lean), [Cec](../LeanQbe/Claims/Core/Cec.lean), [CecFrontDoor](../LeanQbe/Claims/Core/CecFrontDoor.lean), [CecFrontDoor19](../LeanQbe/Claims/Core/CecFrontDoor19.lean), [CecHybridDefs](../LeanQbe/Claims/Core/CecHybridDefs.lean), [CecHybrid](../LeanQbe/Claims/Core/CecHybrid.lean), [AigerWitness](../LeanQbe/Claims/Core/AigerWitness.lean), [AigerBmc](../LeanQbe/Claims/Core/AigerBmc.lean), [VibesatGf2Defs](../LeanQbe/Claims/Core/VibesatGf2Defs.lean), [VibesatGf2](../LeanQbe/Claims/Core/VibesatGf2.lean), [Lcnf](../LeanQbe/Claims/Core/Lcnf.lean) |
| **SysV x86-64 (`29`)** | [LeanQbeClaimsX64.lean](../LeanQbeClaimsX64.lean) | [Machine](../LeanQbe/Claims/X64/Machine.lean), [Compiler](../LeanQbe/Claims/X64/Compiler.lean), [AsmV2](../LeanQbe/Claims/X64/AsmV2.lean), [ByteSem](../LeanQbe/Claims/X64/ByteSem.lean), [KissatFidelity](../LeanQbe/Claims/X64/KissatFidelity.lean), [KissatFidelityNv](../LeanQbe/Claims/X64/KissatFidelityNv.lean), [KissatPlain](../LeanQbe/Claims/X64/KissatPlain.lean), [Bitblast](../LeanQbe/Claims/X64/Bitblast.lean), [BitblastArisca](../LeanQbe/Claims/X64/BitblastArisca.lean), [BitblastKb](../LeanQbe/Claims/X64/BitblastKb.lean), [Arisca](../LeanQbe/Claims/X64/Arisca.lean), [AriscaWasm](../LeanQbe/Claims/X64/AriscaWasm.lean), [Lrat](../LeanQbe/Claims/X64/Lrat.lean), [Cec](../LeanQbe/Claims/X64/Cec.lean), [CecFrontDoor](../LeanQbe/Claims/X64/CecFrontDoor.lean), [CecFrontDoorNv](../LeanQbe/Claims/X64/CecFrontDoorNv.lean), [CecFrontDoor19](../LeanQbe/Claims/X64/CecFrontDoor19.lean), [AigerWitness](../LeanQbe/Claims/X64/AigerWitness.lean), [AigerBmc](../LeanQbe/Claims/X64/AigerBmc.lean), [CecHybrid](../LeanQbe/Claims/X64/CecHybrid.lean), [CecHybridGuest](../LeanQbe/Claims/X64/CecHybridGuest.lean), [WasmSfi](../LeanQbe/Claims/X64/WasmSfi.lean), [WasmSfiBulk](../LeanQbe/Claims/X64/WasmSfiBulk.lean), [Vibesat](../LeanQbe/Claims/X64/Vibesat.lean), [VibesatClosed](../LeanQbe/Claims/X64/VibesatClosed.lean), [LcnfRuntime](../LeanQbe/Claims/X64/LcnfRuntime.lean), [LcnfRuntimeCore](../LeanQbe/Claims/X64/LcnfRuntimeCore.lean), [Kernels](../LeanQbe/Claims/X64/Kernels.lean), [DeterminismVibesat](../LeanQbe/Claims/X64/DeterminismVibesat.lean) |
| **AAPCS64 Arm64 (`29`)** | [LeanQbeClaimsArm64.lean](../LeanQbeClaimsArm64.lean) | [Machine](../LeanQbe/Claims/Arm64/Machine.lean), [Compiler](../LeanQbe/Claims/Arm64/Compiler.lean), [AsmV2](../LeanQbe/Claims/Arm64/AsmV2.lean), [ByteSem](../LeanQbe/Claims/Arm64/ByteSem.lean), [KissatFidelity](../LeanQbe/Claims/Arm64/KissatFidelity.lean), [KissatFidelityNv](../LeanQbe/Claims/Arm64/KissatFidelityNv.lean), [KissatPlain](../LeanQbe/Claims/Arm64/KissatPlain.lean), [Bitblast](../LeanQbe/Claims/Arm64/Bitblast.lean), [BitblastArisca](../LeanQbe/Claims/Arm64/BitblastArisca.lean), [BitblastKb](../LeanQbe/Claims/Arm64/BitblastKb.lean), [Arisca](../LeanQbe/Claims/Arm64/Arisca.lean), [AriscaWasm](../LeanQbe/Claims/Arm64/AriscaWasm.lean), [Lrat](../LeanQbe/Claims/Arm64/Lrat.lean), [Cec](../LeanQbe/Claims/Arm64/Cec.lean), [CecFrontDoor](../LeanQbe/Claims/Arm64/CecFrontDoor.lean), [CecFrontDoorNv](../LeanQbe/Claims/Arm64/CecFrontDoorNv.lean), [CecFrontDoor19](../LeanQbe/Claims/Arm64/CecFrontDoor19.lean), [AigerWitness](../LeanQbe/Claims/Arm64/AigerWitness.lean), [AigerBmc](../LeanQbe/Claims/Arm64/AigerBmc.lean), [CecHybrid](../LeanQbe/Claims/Arm64/CecHybrid.lean), [CecHybridGuest](../LeanQbe/Claims/Arm64/CecHybridGuest.lean), [WasmSfi](../LeanQbe/Claims/Arm64/WasmSfi.lean), [WasmSfiBulk](../LeanQbe/Claims/Arm64/WasmSfiBulk.lean), [Vibesat](../LeanQbe/Claims/Arm64/Vibesat.lean), [VibesatClosed](../LeanQbe/Claims/Arm64/VibesatClosed.lean), [LcnfRuntime](../LeanQbe/Claims/Arm64/LcnfRuntime.lean), [LcnfRuntimeCore](../LeanQbe/Claims/Arm64/LcnfRuntimeCore.lean), [Kernels](../LeanQbe/Claims/Arm64/Kernels.lean), [DeterminismVibesat](../LeanQbe/Claims/Arm64/DeterminismVibesat.lean) |
| **Determinism (`3`, Core+X64+Arm64)** | [Core](../LeanQbeClaimsCore.lean), [X64](../LeanQbeClaimsX64.lean), [Arm64](../LeanQbeClaimsArm64.lean) | [Core/Determinism](../LeanQbe/Claims/Core/Determinism.lean), [X64/Determinism](../LeanQbe/Claims/X64/Determinism.lean), [Arm64/Determinism](../LeanQbe/Claims/Arm64/Determinism.lean) |
