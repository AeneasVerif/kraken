# Optimizing Compiler & Vendor-Table Assemblers (`LeanQbe.T` & `AsmV2`)

**`LeanQbe.T`** is LeanQbe's formally verified, target-parameterized optimizing compiler from a
typed QBE-inspired SSA IR to Linux **x86-64** (SysV) and **AArch64** (AAPCS64), paired with
pure-Lean vendor-table assemblers (**`AsmV2`**) grounded in Intel XED and Arm `ISA_A64_xml` tables.

Programs share two equivalent representations — typed PHOAS IR ([`IL.lean`](IL.lean)) for
weakest-precondition separation-logic proofs ([`WP.lean`](WP.lean)) and first-order de Bruijn flat
IR ([`Flat.lean`](Flat.lean)) for fast lowering (`compileModuleFlat_eq`) — compiled in four proved
stages plus pure-Lean assembly:

1. **Early SSA optimization ([`Opt.lean`](Opt.lean), [`MainFlat.lean`](MainFlat.lean)):**
   `fold → canon → copy → gvn → copy → fold → ifOpt → simplifyGroupFast → peelFast 24 →
   zeroPeelWith (peelBudget := 24) → copy → fold → dceP` (with optional module inlining via
   `Module.optInline` / `inline_seg!` / `inline_mod!` and hybrid per-call-site `InlineHint` /
   callee `FnInlineAttr` / `InlineTargetProfile` inlining via [`InlineSitePlan.lean`](InlineSitePlan.lean),
   `INL-2`).
2. **Target legalization ([`Legal.lean`](Legal.lean), [`LegalFlat.lean`](LegalFlat.lean)):**
   Lowers source types and operations to each target's `LegalTarget` (`x64LegalTarget`: `[8, 16,
   32, 64]` scalar + `[128, 256, 512]` packed `i32`/`f32` SIMD; `armLegalTarget`: `[8, 16, 32, 64]`
   scalar only, `VReg := Empty`), gated by
   `supportsSource`.
3. **Late mid-end optimization ([`Opt.lean`](Opt.lean), [`Main.lean`](Main.lean), [`MainFlat.lean`](MainFlat.lean)):**
   `divConst`, `memLoad`, `loadGather`, `assumeBits`, `ifOptBits`, `simplifyGroupFast`,
   `assumeElim`, `deadLoadElim`, `copyWiden`, `addrRangeOpt`, `gvn`, `licm`, `dceP`, `loopRotate`,
   `condThreadLateOpt` (`pathCondOpt` + `condThreadPass`, with optional `CrossPlan` oracle hints),
   `tailDup`, `lateTailClean`, and `mergeRets`. Configurable via `OptConfig` (`-O0`–`-O3`,
   `--opt-flags`) and `PassCfg` (`.full`, `.ctSafe`, `.legalOnly`, `.zeroPass`).
4. **Untrusted-hint register allocation, checked lowering, isel, & layout ([`Rega.lean`](Rega.lean), [`Spill.lean`](Spill.lean), [`BlockLayout.lean`](BlockLayout.lean)):**
   An untrusted priority graph-coloring allocator (`Live` / `Spill`) emits `I.Hints` (or precomputed
   offline oracles) completely outside the TCB; verified `Rega.lowerFn` / `Rega.lowerFlatFn` checks
   every hint and lowers to SysV x86-64 or AAPCS64 Kraken directives (`GprIsa`/`VecIsa`/`FrameIsa`),
   followed by verified `Isa.postPair?` passes (profile-free `BlockLayout` on x86-64; `BlockLayout`
   + `IselPair` `STR`/`LDR` → `STP`/`LDP` fusion on AArch64) and compositional acyclic/cyclic-SCC
   module linking ([`MainLink.lean`](MainLink.lean), [`LinkLfp.lean`](LinkLfp.lean)).
5. **Vendor-table machine-code assemblers (`AsmV2`):**
   [`Amd64/AsmV2/`](Amd64/AsmV2/) encodes x86-64 against **`296`** verbatim Intel XED `v2026.08.23`
   blocks (`18` chunks, [`XedSubsetText.lean`](Amd64/AsmV2/XedSubsetText.lean)); [`Arm64/AsmV2/`](Arm64/AsmV2/)
   encodes AArch64 against **`173`** official Arm `ISA_A64_xml` `<regdiagram>` rows across **`19`**
   disjoint groups ([`ArmXmlSpec.lean`](Arm64/AsmV2/ArmXmlSpec.lean)) plus 8B-aligned literal pools,
   emitting non-ELF `CodeImage`s or ELF64 `ET_REL` `.o` objects ([`Asm/Elf64.lean`](Asm/Elf64.lean)).
   *(Older docstrings in `Claims/*/AsmV2.lean` & `ArmXmlSpec.lean` still cite pre-expansion `292`
   XED blocks and `148`/`158` Arm XML rows / `17` groups before `prefetch`/`NOP`/`ADR`/`LDP`-pre-post/
   `LDUR` additions.)*

**IR semantics, CT-by-default, `callTable`, `SIMD1`, `.rodata`, `stackalloc`, and hybrid inlining (`exp/ir-next` 100% landed).**
**100% of `exp/ir-next` is landed and retired** (Wave 1 `IR-UB`/`CT`, Wave 2 `IC-1..IC-4c`/`CO-1..3`/`LP-4`,
and Phase 3 `SIMD1`, `RO-1..3`, `SA-1..3`, `SH-1`/`3`/`4`, & `INL-2`). The IR gives `27`
formerly-undefined structural operations defined results and makes out-of-range `fptoui`/`fptosi`
unspecified (`IR-UB`). Constant time is the default observation model:
[`CT/Semantics.lean`](CT/Semantics.lean) (`ObsSem.ctDefault`) records addresses, branch outcomes,
call/return frames (`ObsSem.onRet`), indirect-call table name and index (`ObsSem.onCallTable` in
[`WPGen.lean`](WPGen.lean) + `LeakEvent.callTable` in [`CT/Profile.lean`](CT/Profile.lean) /
[`SemExt/CT.lean`](SemExt/CT.lean), closing duplicate-target secret-index leakage in `a83f495c7`),
and explicit `OpCode.declassify` releases, with noninterference and pass leak refinement in
[`CT/SmoothCT.lean`](CT/SmoothCT.lean), [`CT/Refines.lean`](CT/Refines.lean),
[`CT/PublicFlow.lean`](CT/PublicFlow.lean), and [`CT/OptPublic.lean`](CT/OptPublic.lean). Indirect
calls use bounded function tables (`CallTable`, `Expr.callTable` in [`IL.lean`](IL.lean),
`TFlat.callTable` in [`Flat.lean`](Flat.lean), `Target.TablesOk`): `fold` devirtualizes constant
indices, `Fn.legal_tables_spec`, `Rega.lowerFn_tables_correct`, and
`BlockLayout.layoutDirs_lowerFn_tables_correct` carry tables through legalization, register
allocation, and layout, target-generic `*Tables` top-level drivers, compositional linkers, and
certificates (`IC-4a`, `a83f495c7`: `compileModuleTables*`, `LinkedCertTables`,
`linkChunksTables_fnSpec*`, [`CallTableLinkTest`](../../LeanQbeTest/T/CallTableLinkTest.lean)) lift
multi-chunk and cyclic-SCC modules with tables, and **both backends** emit `.text` trampoline
tables — x86-64 8-byte trampolines (`jmp rel32` + `nop`) with pinned `ElfLower` jumps (`IC-4b`:
`x64CallTable_spec`, `NativeBridge.x64_tablesOk_of_codeImage` in
[`Amd64/AsmV2/CodeImageBridge.lean`](Amd64/AsmV2/CodeImageBridge.lean)), and AArch64 4-byte
trampolines (`IC-4c`, `4dc9b7750`: `armFrame` `callIdxReg? = some (.reg .X9)`, `tableStride = 4`,
`[adr x16, tbl; add x16, x16, x9, lsl #2; blr x16]` + `[b f]`, `ImageCheck.instrLabel?` `.ADR` arm,
`armPostPair_lowerFn_tables_correct`, `arm64_tablesOk_of_codeImage` in
[`Arm64/AsmV2/CodeImageBridge.lean`](Arm64/AsmV2/CodeImageBridge.lean), and
[`CallTableArm64Test`](../../LeanQbeTest/T/CallTableArm64Test.lean) down to host-free
`Arm64.Native.byteSem`). `Driver.compileTFlatFnsWith` / `compileFnsWith` (`SH-1`, `9b5e9e3f8`)
wire table-aware lowering through the standalone driver. **Phase 3 `SIMD1`** (`0b73b6ba8`) adds
`7` total packed-vector `OpCode`s (`pcmpMask`, `vmovemask`, `splat`, `insertLane`, `extractLane`,
`perm128`, `permd` in [`Ops.lean`](Ops.lean), zero new `Ty`/`Expr`/`TFlat` constructors, DOIT/DIT
zero-leakage in [`CT/Profile.lean`](CT/Profile.lean)), `v256 → 2× v128` `Legal` splitting
(`Legal.legal_v256_to_v128_spec` in [`LegalMemLemmas.lean`](LegalMemLemmas.lean)), and
`v128`/`v256` `Spill`/`Rega` support (`.vec` loop-latch coalescing, `.w128`/`.w256` slot plocs,
`Pend.vDf`, `DefFact.vecConst`, and conditional `vzeroupper` proved by `Rega.lowerFn_vzeroupper_spec`
in [`RegaLemmas4.lean`](RegaLemmas4.lean); tested by
[`Simd1VectorIrTest`](../../LeanQbeTest/T/Simd1VectorIrTest.lean) and
[`Simd1VectorIrArm64Test`](../../LeanQbeTest/T/Simd1VectorIrArm64Test.lean)).
**First-class PIC `.rodata` (`RO-1..3`, `5baedd6bb`, `1729ca707`, `42e883686`)** adds
`Expr.roAddr`, `TFlat.roAddr`, defaulted `Module.rodata` ([`Module.lean`](Module.lean)),
`RodataItem`/`RodataDef`/`RoState`/`packRodata` ([`Rodata.lean`](Rodata.lean)), SLRO semantics
`wpRo` / `Func.wpRo_roFrame` / `wpRo_store_rodata_false` / `wp_iff_wpRo_empty` / `ModuleOkRo`
([`WP.lean`](WP.lean), [`RodataLemmas.lean`](RodataLemmas.lean), [`ModuleLink.lean`](ModuleLink.lean)),
`FlatInterp` SLRO `interpFlatRo_sound`, `PrintC` `static const`, dual-arch PIC codegen (x86-64
`leaq sym(%rip)` & AArch64 `ADRP + ADD :lo12:`), NX `RoCodeImage` `byteSemRo`
([`Native/RoSpec.lean`](Native/RoSpec.lean), [`Amd64/Native/ByteSemRo.lean`](Amd64/Native/ByteSemRo.lean),
[`Arm64/Native/ByteSemRo.lean`](Arm64/Native/ByteSemRo.lean): `stepBRo_nx_fault`,
`spec_byteSemRo_of_fnSpecRo`, `x64RoHostOfBuild_loaded`, `arm64RoHostOfBuild_loaded`), ELF64 `.rodata`
emission (`toElf64InputRo`/`assembleDirectivesToElf64Ro`), and C0/LeanLCNF `.rodata` lowering
([`RodataCoreRo1Test`](../../LeanQbeTest/T/RodataCoreRo1Test.lean),
[`RodataDualArchRo2Test`](../../LeanQbeTest/T/RodataDualArchRo2Test.lean),
[`RodataC0LcnfRo3Test`](../../LeanQbeTest/T/RodataC0LcnfRo3Test.lean)).
**Lexically scoped `stackalloc` (`SA-1..3`, `4486886b4`, `f8b14fdd7`, `9cc1c2e37`)** adds
`Expr.stackalloc` & `TFlat.stackalloc` (Decision D5: `StackAllocOk`, isolated body label context
`D = [done]`, `wp`/`wpRo` separation-logic rules, `FlatInterp` `interpModuleStack_sound`,
`Hints.{allocBytes,slabBaseSlot,slabSlots}`, and dual-arch `x64SpOff`/`armSpOff` slab lowering in
[`StackAllocContTest`](../../LeanQbeTest/T/StackAllocContTest.lean)), C0/C++0 `.memOnly` local
struct/array/RAII lowering (`SA-2`, [`Frontend/C0/CompileSound.lean`](Frontend/C0/CompileSound.lean)),
and `Pack64VM` `stackAddr` opcode `132` + `CallBank.sp` (`SA-3`,
[`FastInterp/CompileStackSound.lean`](FastInterp/CompileStackSound.lean)).
**Hybrid Inlining (`INL-2`, `c2a2d7d0d`)** threads per-call-site `InlineHint` (`.auto`|`.inline`|
`.noinline`|`.alwaysInline`) and callee `FnInlineAttr` across PHOAS/`TFlat`/legalization/passes/codecs
with the 3-level precedence lattice `InlineHint > FnInlineAttr > InlineTargetProfile`
([`InlineSitePlan.lean`](InlineSitePlan.lean), [`InlineSitePlanLemmas.lean`](InlineSitePlanLemmas.lean):
`Module.optInlineSiteFor_ok`, `compile_sound_inlineSitePlan`,
[`Inl2CallSiteHintTest`](../../LeanQbeTest/T/Inl2CallSiteHintTest.lean)).

---

## All Ways to Use It

| Mode | Entrypoint / Macro / CLI | Target / Runtime | Formal Guarantee |
| :--- | :--- | :--- | :--- |
| **1. Standalone CLI compilers** | `leanqbe`, `leanqbe-arm64`, [`tools/leanqbe_run/leanqbe_run.py`](../../tools/leanqbe_run/leanqbe_run.py) | Linux x86-64 / AArch64 (`.s`, `AsmV2` ELF64 `.o`, `.c`/`.h`, `--il`) | Uses verified `MainFlat` + `Rega` + `AsmV2` codegen; live CLI driver, `Spill`, relocs, & ELF serialization sit outside per-binary kernel certs |
| **2. Staged / in-Lean certified compilation** | `inline_seg!`, `seg_cert!`, `fn_cert!`, `linked_seg_cert!` ([`MainCertSegElab.lean`](MainCertSegElab.lean)), `compile_linked_budget_scc!` ([`MainCertScc.lean`](MainCertScc.lean)) | Kernel-checked `SegChunks` / `LinkedCert` / `LinkedCertScc` | Arbitrary-`Host` Kraken assembly soundness (`T.FnSpec`, `≤ std3`, `0` `sorry`) with O(#chunks) linking & `[H1]` untrusted-hint isolation |
| **3. In-Lean machine-code execution** | `qbe_realize` ([`Amd64`](Amd64/Native/RealizeElab.lean)/[`Arm64`](Arm64/Native/RealizeElab.lean) `RealizeElab`), `LeanQbe.Attest.runExec` ([`ExecConfig.lean`](Native/ExecConfig.lean)), `examples/native_*` | Linux x86-64 / AArch64 `byteSem` JIT (`W^X` C loader), `.interpOnly`, or `.kernelOnly` | Host-free `byteSem` `Realization` (`stepB` / `ByteSteps`, `abiClean`, `≤ std3`); `runExec` mints 1 narrow observation axiom (`.kernelOnly`: `0`) |
| **4. Pure-Lean `Claims/` audit & ISA validation** | [`scripts/build_bounded.sh`](../../scripts/build_bounded.sh) on `Claims.{Core,X64,Arm64}.*`, [`test/kraken_isa/run.sh`](../../test/kraken_isa/run.sh), [`test/asm_elf64/`](../../test/asm_elf64/) | Lean 4 kernel (`#guard_msgs`), native x64 CPU, LLVM MC, GNU `as` | Kernel-checked compiler, `AsmV2`, `byteSem`, & determinism theorems (`≤ std3`), plus differential ISA & assembler parity checks |

### 1. Standalone CLI Compilers (`leanqbe`, `leanqbe-arm64`, `tools/leanqbe_run/`)

The two arch-isolated binaries [`Main.lean`](../../Main.lean) (`leanqbe`) and
[`MainArm64.lean`](../../MainArm64.lean) (`leanqbe-arm64`) expose `19` built-in CLI names (`17`
distinct programs; `uf`, `unionfind`, and `uf_bench` alias `ufFns` in
[`Examples/Programs.lean`](Examples/Programs.lean)), `-O0`–`-O3`, `--opt-flags=<spec>`,
`--no-loop-align`, `--emit={asm,obj,c99,h}`, and `--il` via [`Driver.lean`](Driver.lean).
[`tools/leanqbe_run/leanqbe_run.py`](../../tools/leanqbe_run/README.md) wraps external `.qbe`/`.tqbe`,
`.c0`, `.wasm`, and `.lean` inputs:

```bash
# Build native CLI compilers (default Lake targets) and inspect built-ins
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- leanqbe leanqbe-arm64
.lake/build/bin/leanqbe --list
.lake/build/bin/leanqbe       --emit=obj -o /tmp/uf_x64.o   uf_bench
.lake/build/bin/leanqbe-arm64 --emit=obj -o /tmp/uf_arm64.o uf_bench
.lake/build/bin/leanqbe -O2 --no-loop-align lrat_bytes > /tmp/lrat.s

# Unified CLI for external .c0, .qbe, .wasm, or .lean inputs (asm or AsmV2 ELF64 .o)
python3 -B tools/leanqbe_run/leanqbe_run.py compile --arch x64   --format asm sumto
python3 -B tools/leanqbe_run/leanqbe_run.py compile --arch arm64 --format elf \
  examples/regex_c0/c/rxm.c0 -o /tmp/rxm_arm64.o

# Differential ELF64 .text/reloc/symtab & link+exec suites against GAS and llvm-mc
python3 -B test/asm_elf64/verify_x64_m0.py
python3 -B test/asm_elf64/verify_arm64_m0.py
```

### 2. Staged / In-Lean Certified Compilation (`MainCert*`)

Large multi-hundred-function modules compile in parallel shards via [`MainCertSegElab.lean`](MainCertSegElab.lean)
and [`MainCertScc.lean`](MainCertScc.lean), reading precomputed offline hints (generated by
`gen_oracle_{x64,arm64}` / [`scripts/regen_all_certs.py`](../../scripts/regen_all_certs.py)) or
`(hints := live)` (requiring `meta import LeanQbe.T.MainHints`) and linking in `O(#chunks)` kernel
time without re-evaluating `compileModule`:

- **Acyclic subsystems & whole modules:** `inline_seg!` (materialized `InlSeg`), `seg_cert!`
  (subsystem `SegChunks`), `fn_cert!` (isolated heavy function `SegChunks`), and `linked_seg_cert!`
  (closed `LinkedCert` + `exportedExt`).
- **Mixed acyclic + cyclic recursive SCCs:** `compile_linked_budget_scc!` emits a `LinkedCertScc`
  combining `.acyc` and `.recBudgetSCC` chunks (`Env.semScc` / `link_scc_static`).

```bash
# Fast (<1 s) dual-arch oracle, CrossOracle, DetReloc & KissatFidelityObj parity check
python3 -B scripts/regen_all_certs.py --check
```

### 3. In-Lean Machine-Code Execution (`AsmV2` + `byteSem` + `runExec`)

`qbe_realize U exports [...]` ([`Amd64/Native/RealizeElab.lean`](Amd64/Native/RealizeElab.lean),
[`Arm64/Native/RealizeElab.lean`](Arm64/Native/RealizeElab.lean)) compiles a `QbeUnit` via
`linked_seg_cert!`, encodes a relocation-free `CodeImage` via `x64_native_image` /
`arm64_image_check`, proves `abiClean` and relocation/literal cleanliness by kernel `t_kernel_rfl`,
and registers `@[native_realization]` `<U>Real : Realization byteSem U`. Proofs invoke the image
through `LeanQbe.Attest.runExec` (`.auto` native JIT, `.interpOnly` verified VM fallback, or
`0`-axiom `.kernelOnly`):

```bash
# Run standalone native JIT + W^X / host=none / .kernelOnly showcases
(cd tier1 && lake build --wfail NativeExamplesCore NativeExamplesX64)
(cd tier1 && lake lean Examples/NativeCollatzX64.lean)
(cd tier1 && lake lean Examples/NativeLratX64.lean)
(cd tier1 && lake lean Examples/NativeLimbsX64.lean)
bash scripts/tier1_check.sh --suite examples
(cd examples/collatz_onefile && lake build --wfail && lake lean CollatzOneFile.lean)
timeout 600 bash scripts/native_ci.sh
```

### 4. Pure-Lean `Claims/` Verification & Differential ISA Validation

```bash
# Build all Compiler, MachineModel, AsmV2, ByteSem, and Determinism Claims/ hubs (inline #guard_msgs)
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- \
  LeanQbe.Claims.Core.Compiler LeanQbe.Claims.Core.MachineModel LeanQbe.Claims.Core.Determinism \
  LeanQbe.Claims.X64.Compiler LeanQbe.Claims.X64.Machine LeanQbe.Claims.X64.AsmV2 \
  LeanQbe.Claims.X64.ByteSem LeanQbe.Claims.X64.Determinism \
  LeanQbe.Claims.Arm64.Compiler LeanQbe.Claims.Arm64.Machine LeanQbe.Claims.Arm64.AsmV2 \
  LeanQbe.Claims.Arm64.ByteSem LeanQbe.Claims.Arm64.Determinism

# Build AsmV2 & differential ISA Lean tests, then run the Kraken ISA validation suite
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- \
  LeanQbeTest.T.Amd64AsmV2Test LeanQbeTest.T.Arm64AsmV2Test \
  LeanQbeTest.T.IsaDiffFuzzX64Test LeanQbeTest.T.IsaDiffFuzzArm64Test
timeout 900  bash test/kraken_isa/run.sh diff-fuzz
timeout 2400 bash test/kraken_isa/run.sh all
```

---

## Proven Guarantees by Usage Mode

Every theorem below is kernel-checked using only Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`, written `≤ std3`; `0` `sorry`, `0` custom axioms).

| Layer / Mode | Level | Headline Theorems & `Claims/` Entrypoints | What Is Proved |
| :--- | :---: | :--- | :--- |
| **Core Compiler & Machine Model** | **Assembly** (`∀ Host`) + **QBE** | [`Core/Compiler`](../Claims/Core/Compiler.lean) (`compileModule_sound`, `compileFlatFn_eq_compileFn`, `compileModuleFlat_eq`), [`Core/MachineModel`](../Claims/Core/MachineModel.lean) (`Eventually_iff`, `Eventually_least`, `AbiGprHolds_bits_def`, `link_scc_static`, `link_scc_static_of_scc`, `fnSpec_iff_forall_targetSafe_cptr`), [`MainLink`](MainLink.lean) (`linkCompiled{,List}_fnSpec`) | Target-generic total-correctness preservation (`Func.wp → Target.FnSpec`) across all 4 compiler stages, bit-for-bit flat-vs-PHOAS parity, multi-chunk & cyclic-SCC linear stack-bound linking, and exact XCAP `TargetSafe` equivalence |
| **Indirect Calls (`callTable`), CT-by-Default, `SIMD1`, `.rodata`, `stackalloc` \& `INL-2`** | **Assembly** (x86-64 + AArch64, `byteSemRo`) + **QBE** | [`MainLink`](MainLink.lean) (`compileModuleTables*`), [`MainCertProof`](MainCertProof.lean) (`LinkedCertTables.fnSpec*`), [`MainLinkScc`](MainLinkScc.lean) (`linkChunksTables_fnSpec*`), [`RegaLemmas4`](RegaLemmas4.lean) (`Rega.lowerFn_tables_correct`, `Rega.lowerFn_vzeroupper_spec`), [`LegalMemLemmas`](LegalMemLemmas.lean) (`Fn.legal_tables_spec`, `Legal.legal_v256_to_v128_spec`), [`BlockLayoutTarget`](BlockLayoutTarget.lean) (`layoutDirs_lowerFn_tables_correct`, `layoutDirs_lowerFn_tables_ro_correct`), [`RodataLemmas`](RodataLemmas.lean) (`wp_iff_wpRo_empty`, `wpRo_roFrame`, `wpRo_store_rodata_false`), [`Native/RoSpec`](Native/RoSpec.lean), [`Amd64/Native/ByteSemRo`](Amd64/Native/ByteSemRo.lean) & [`Arm64/Native/ByteSemRo`](Arm64/Native/ByteSemRo.lean) (`stepBRo_nx_fault`, `spec_byteSemRo_of_fnSpecRo`), [`Amd64/AsmV2/CodeImageBridge`](Amd64/AsmV2/CodeImageBridge.lean) (`x64_tablesOk_of_codeImage`), [`Arm64/AsmV2/CodeImageBridge`](Arm64/AsmV2/CodeImageBridge.lean) (`arm64_tablesOk_of_codeImage`), [`InlineSitePlanLemmas`](InlineSitePlanLemmas.lean) (`Module.optInlineSiteFor_ok`, `compile_sound_inlineSitePlan`), [`Det/RelocLockstep`](Det/RelocLockstep.lean) (`Module.relocCheck_sound`), [`CT/SmoothCT`](CT/SmoothCT.lean) (`Func.smoothCT_noninterference`, `CT.secret_cannot_leak`), [`CT/OptPublic`](CT/OptPublic.lean) (`Func.optPublic_passLeakRefines`) | Dual-arch `callTable` lowering & `CodeImage` `TablesOk`, `callTable`-aware Theorem B determinism, `ObsSem.onCallTable`/`LeakEvent.callTable` CT noninterference, `SIMD1` `v256 → 2× v128` + `vzeroupper`, SLRO `.rodata` + dual-arch NX `byteSemRo`, lexically scoped `stackalloc` (`wp`/`wpRo`/`FlatInterp`/dual-arch `spOff`), and 3-level `InlineHint > FnInlineAttr > InlineTargetProfile` hybrid inlining; headlines in `scripts/headlines.d/{ir_next,amd64}.txt` |
| **x86-64 & AArch64 Backends (`step1`)** | **Assembly** (`∀ Host`) | [`X64/Compiler`](../Claims/X64/Compiler.lean) (`compile_x64_sound`, `linkedCert_x64_fnSpec`, `x64_{gprSpec,vecSpec,frameSpec,labelClean}`, `x64SupportsOp_parity`), [`Arm64/Compiler`](../Claims/Arm64/Compiler.lean) (`compile_arm64_sound`, `linkedCert_arm64_fnSpec`, `armGprSpec`, `arm_frameSpec`, `armLabelClean`), [`X64/Machine`](../Claims/X64/Machine.lean) & [`Arm64/Machine`](../Claims/Arm64/Machine.lean), plus `isEven`/`recSum`/`tracer` specs & concrete witnesses | SysV (`rsp+8 ≡ 0 (16)`, `rbx/rbp/r12–r15`) & AAPCS64 (`SP % 16 = 0`, `X30 = ra`, `X19–X29`) ABI/frame preservation (requiring 64-bit zero-extended sub-64-bit args in `AbiGprHolds`, with `DF`/`MXCSR`/`x18`/`d8–d15` checked statically at `byteSem` via `abiClean`), verified GPR/SIMD isel, label uniqueness, and non-vacuous mutual-recursion, exit-path, and heap-mutation runs |
| **Untrusted-Hint `[H1]` Firewall & Layout** | **Assembly** + CI guard | [`RegaLemmas`](RegaLemmas.lean) (`lowerFn_correct`, `lowerFn_labelsUnique`), [`BlockLayoutLemmas`](BlockLayoutLemmas.lean) (`layoutDirs_labelsUnique`), [`Main.lean`](Main.lean) (`PostPairOk`), [`scripts/check_firewall.py`](../../scripts/check_firewall.py) (`check_h1_hints_firewall`) | `Live`/`LiveW62`/`Spill` (and `MainHints`/`MainSplice`) sit **100% outside the TCB**: faulty hints can only cause lowering rejection; CI statically forbids transitive `Live`/`Spill` imports in `Build/*`, `MainCert*`, & `Claims/*` (`12` shrink-only grandfathered legacy `Claims/` files) |
| **Address-Independent Determinism** | **QBE** & **Assembly** (`∀ Host`) | [`Core/Determinism`](../Claims/Core/Determinism.lean) (`kissat_reloc_checked_420`, `{kissat,bv,vibesat}_solve_bytes_det_ir`, `vibesat_reloc_extendRegions`), [`X64/Determinism`](../Claims/X64/Determinism.lean) & [`Arm64/Determinism`](../Claims/Arm64/Determinism.lean) (`{kissat,bv}_solve_bytes_det_{x64,arm64}`) | Existence of a noncomputable (`Classical.choose`) pure buffer-address-free function `F` predicting return code, SAT model, and masked scalar workspace bytes across all valid `DetBuffersOk` buffer placements (`workPtr % 64 = 0`, `2^40` headroom) and arbitrary `Host` embeddings (`kissat_reloc_checked_420` covers `411` phase fns + `6` entry + `init_ptrs` = all `418/418` live Kissat fns; `vibesat_solve_bytes_det_ir` leaves `hGuestReloc` uninstantiated on any concrete Wasm guest) |
| **Vendor-Table `AsmV2` & `byteSem` (`stepB`)** | **Assembly** (host-free `stepB`) | [`X64/AsmV2`](../Claims/X64/AsmV2.lean) & [`Arm64/AsmV2`](../Claims/Arm64/AsmV2.lean) (`assemble{X64,Arm64}CodeImage_spec`, `*HostOfBuild_loaded`, `*_linkedCert{,Scc}_native_spec`, `lrat{X64,Arm64}_{spec,returns_accept,returns_rat_accept,returns_reject,consistent}`), [`X64/ByteSem`](../Claims/X64/ByteSem.lean) & [`Arm64/ByteSem`](../Claims/Arm64/ByteSem.lean) (`byteSem_mayReturn_def`, `arisca*_byteSem_*`), [`Amd64`](Amd64/AsmV2/ElfLowerSound.lean) `lowerDirectives_closed_sound{,_aligned}` / [`Arm64`](Arm64/AsmV2/ElfLower.lean) `lowerDirectives_closed_sound` (w/ `loopAlign`) | Zero-reproof lifting of any closed `LinkedCert`/`LinkedCertScc` onto fetched-byte `stepB`/`ByteSteps` semantics (`XedKrakenDecodeRel` / `ArmXmlKrakenDecodeRel` + `Arm64PoolSound`, `abiClean` checked) and closed-module (`lm.relocs = []`) `.text` byte refinement (`loopAlign = false` and `true`) |
| **Standalone CLI & `runExec` Runtime** | **Mixed** | [`Driver.lean`](Driver.lean), [`LeanQbeAttest.lean`](../../attest/LeanQbeAttest.lean), [`LeanQbeNative.lean`](../../native/LeanQbeNative.lean) | `runExec` mints 1 narrow observation axiom per accepting run (`.kernelOnly`: `0`; `.interpOnly` trusts Lean compiler/runtime to evaluate `interpFlatCallBA`, with zero C/ISA TCB and arbitrary `.interp` hooks sealed); standalone CLI `.s`/`.o` binaries carry no automatic per-binary `emit_eq` unless linked through certified `Build/` `EmitData` |

### Trusted Computing Base & Explicit Non-Claims

- **Kraken ISA models vs. physical silicon:** `Kraken.X64` and `Kraken.AArch64` are hand-written
  Lean models validated by differential fuzzing against native x86-64 silicon, LLVM MC, GNU `as`,
  and vendor specs — not formally proved against Intel SDM or Arm ASL. `XedSpec`, `ArmXmlSpec`,
  and `XedMatchesKraken`/`ArmMatchesKraken` are trusted definitions of `AsmV2`.
- **ABI & register assumptions:** `AbiGprHolds` requires 64-bit zero-extension of sub-64-bit integer
  arguments/returns. Kraken-level `Restored` omits `DF`/`MXCSR` (x64) and `x18`/`d8–d15` (Arm64);
  `byteSem` realizations rule out instructions touching those registers statically via `abiClean`
  ([`Amd64`](Amd64/Native/AbiClean.lean) / [`Arm64`](Arm64/Native/AbiClean.lean) `AbiClean.lean`).
  AArch64 `CodeImage`s embed a readable literal pool inside `.text` (incompatible with XOM).
- **`loopAlign`, relocatable objects, ELF64 serialization, & linking:** `byteSem` `CodeImage`s are
  non-ELF, relocation-free (`relocs = []`), and require `alignLoopHeaders = false` on x86-64
  (`assembleX64CodeImage_spec`). `AsmV2/ElfLower` proves `.text` byte refinement only when
  `lm.relocs = []` (covering both `loopAlign = false` and Option-A `.nop`-padded `loopAlign = true`);
  relocatable objects (`relocs ≠ []`), ELF64 container serialization ([`Asm/Elf64.lean`](Asm/Elf64.lean)),
  `Driver.lean` / `leanqbe_run.py`, host linkers (`ld`/`lld`), and OS `mmap`/`mprotect`/icache sit
  outside the formal proofs.
- **Indirect calls, `.rodata`, `stackalloc`, \& constant time:** `callTable` (`IC-4b`/`IC-4c`),
  PIC `.rodata` (`RO-1..3`), and lexically scoped `stackalloc` (`SA-1..3`) all lower on both x86-64
  and AArch64, with `ObsSem.onCallTable` + `LeakEvent.callTable` preventing duplicate-target index
  leakage in CT semantics; `FastInterp.compileStack` handles `stackalloc` (opcode `132`) while
  rejecting `roAddr`, `RB64` still rejects `callTable`/`stackalloc`/`roAddr`, `PrintQbe` supports
  at most one return value for table calls, and while the RV32IM backend (`Rv32/CtCompileProof.lean`
  `CT-3A` + Bao1x `CT-2`/`CT-3` end-to-end silicon) proves end-to-end CT preservation, x86-64/AArch64 `PassLeakRefines` is proved only for
  `OptPublic` and pass combinators (not `fold`, `gvn`, legalization, or register allocation).
- **Floating-point, SIMD, & syscall scope:** Scalar floating-point is unsupported (`Ty.float` fails
  `Isa.isLegalTy`/`hasBank`; only 128-bit packed `f32` `fadd`/`fsub` exist on x64 `IselVec`, and
  `abiClean` rejects SSE FP `addps`/`subps` on `byteSem`). `SIMD1` (`0b73b6ba8`) adds `7` total
  packed-vector `OpCode`s, `v256 → 2× v128` legalization, and `v128`/`v256` `Spill`/`Rega` with
  conditional `vzeroupper`, while `Amd64/AsmV2/Codec` still excludes `AvxOperation` and high-byte
  `%ah..%dh`, `Arm64/AsmV2/Encode` is scalar-only (`armLegalTarget`, `VReg := Empty`) and excludes
  `BFM`/`BIC_s`/`BICS_s`/`EON_s`, and `FastInterp` treats vector ops as unsupported. The IR has no
  syscalls, threads, exceptions, or heap allocator — all memory enters as caller-provided flat byte
  buffers or declared `exit`s.
- **Execution runtime & Lean kernel:** Lean 4's kernel is trusted everywhere; `runExec` native JIT
  (`.nativeOnly`) additionally trusts the `23`-line `W^X` C loader ([`native/LeanQbeNative.lean`](../../native/LeanQbeNative.lean)),
  Kraken, and the host CPU; `.interpOnly` trusts Lean's compiler/runtime (`interpFlatCallBA`,
  zero C/ISA TCB, arbitrary `.interp` hooks permanently sealed out of `LeanQbeAttest`); `.kernelOnly`
  adds `0` extra axioms.

---

## Relevant Performance Metrics

Performance is empirical only (not formally proved). Full raw tables and methodology live in
[`compiler_8suite_dual_arch_census.md`](../../docs/reports/compiler_8suite_dual_arch_census.md),
[`fastinterp_arm64_readiness.md`](../../docs/reports/fastinterp_arm64_readiness.md),
[`isa_diff_fuzz_report.md`](../../docs/reports/isa_diff_fuzz_report.md),
[`docs/details_and_claims.md`](../../docs/details_and_claims.md), and
[`docs/benchmark_provenance.md`](../../docs/benchmark_provenance.md).

### 1. 8-Suite Dual-Arch `.text` Census (`6f898710a`) & x86-64 Native Runtime (`37596ed12`) vs. `clang -O3`

Static `.text` compares `656` matched functions across all 8 verified suites (`default` loop
alignment); x86-64 runtime is pinned `ABCCBA` across `29` workloads (`174/174` parity, `0` diffs;
Neoverse-V2 8-suite staging uses `stage_c0_8suite_static.py --arch aarch64`):

| Suite | Matched Fns | x64 `.text` (`QBE / clang`) | x64 Ratio (Insns) | AArch64 `.text` (`QBE / clang`) | AArch64 Ratio (Insns) | x64 Runtime (`QBE / clang`) |
| :--- | ---: | :---: | :---: | :---: | :---: | :---: |
| **Collatz** | `2` | `268 / 192 B` | `1.396×` (`1.264×`) | `276 / 204 B` | `1.353×` (`1.157×`) | **`0.984×`** (`collatz_sweep`) |
| **LRAT** | `8` | `4,720 / 5,058 B` | **`0.933×`** (`0.921×`) | `4,532 / 5,328 B` | **`0.851×`** (`0.782×`) | `1.114×` (`lrat_chain ×50`) |
| **UnionFind** | `3` | `819 / 1,584 B` | **`0.517×`** (`0.602×`) | `776 / 1,340 B` | **`0.579×`** (`0.495×`) | **`0.994×`** (`call`, `inline`) |
| **BigNum** | `38` | `17,337 / 31,690 B` | **`0.547×`** (`0.580×`) | `18,096 / 22,740 B` | **`0.796×`** (`0.739×`) | `1.014×` (`4` limb ops) |
| **Arisca** | `46` | `34,697 / 32,676 B` | `1.062×` (`0.979×`) | `29,288 / 29,844 B` | **`0.981×`** (`0.945×`) | `1.070×` (`u_array_16 ×20`) |
| **Bitblast** | `65` | `30,604 / 28,671 B` | `1.067×` (`1.011×`) | `30,696 / 24,064 B` | `1.276×` (`1.224×`) | `1.044×` (`bv_mul_dist5`) |
| **Cec** | `40` | `12,169 / 11,042 B` | `1.102×` (`1.066×`) | `12,304 / 9,564 B` | `1.286×` (`1.214×`) | `1.088×` (`cec_mul5_fraig ×5`) |
| **Kissat** | `454` | `378,049 / 313,170 B` | `1.207×` (`1.196×`) | `344,496 / 252,360 B` | `1.365×` (`1.306×`) | `1.101×` (`18` CNFs) |
| **Sum / 8-Suite Geomean** | **`656`** | `478,663 / 424,083 B` | **`0.929×`** (**`0.920×`**) | `440,464 / 345,444 B` | **`1.019×`** (**`0.940×`**) | **`1.050×`** (`174/174` OK) |

*Flag ablation (`6f898710a`):* `--no-loop-align` cuts `-10,975 B` on x86-64 (`.text` GM **`0.877×`**)
and `-15,512 B` of `19,344 B` alignment NOPs on AArch64 (`.text` GM **`0.958×`**, matching active
insns `0.939×`), whereas disabling `merge-rets` inflates `.text` by `+34,474 B` (x64) / `+53,176 B` (A64).

### 2. Kissat 4.0.4 Dual-Arch Native Hardware Runtime (`AMD EPYC Zen 5` & `Arm Neoverse-V2`)

| Benchmark & Commit | Target CPU | LeanQbe Pipeline | Solved (`%`) | `PAR-2` | vs. `C0-direct` (`clang -O3`, W-GM) | vs. Upstream `C1` (W-GM) | Solver `.text` |
| :--- | :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| **Suite A** (`N = 1,207 @ 30 s`, `eb5b9fc43`) | EPYC Zen 5 (x64) | `obj-certified` (`loopAlign=true`) | `1,150` (`95.28%`) | `4.634 s` | **`1.0235×`** | `1.0558×` | `408,881 B` |
| **Suite A** (`N = 1,207 @ 30 s`, `eb5b9fc43`) | Neoverse-V2 (A64) | `obj-certified` (`loopAlign=true`) | `1,145` (`94.86%`) | `5.017 s` | **`1.0691×`** | **`0.9954×`** | `374,576 B` |
| **B7 Gate** (`N = 1,207 @ 30 s`, `4f358198b`) | Zen 5 / Neoverse-V2 | `obj-certified` (`loopAlign=false`) | `1,149` / `1,146` | `4.638` / `4.975 s` | `obj / .s`: `+0.92%` / **`-0.20%`** | `1.0805×` / `1.0190×` | `370,368` / `332,096 B` |
| **Full Archive** (`N = 76,239 @ 15 s`, `e618f7d0`) | Zen 5 / Neoverse-V2 | `.s` (`--allow-uncertified`) | `63,067` / `62,888` | `5.496` / `5.551 s` | `1.0323×` / **`1.0213×`** | `1.0287×` / **`0.9935×`** | `359.3` / `313.8 KB` |

*Parity:* `0` cross-solver/cross-ISA disagreements across all runs; `100%` 36-key algorithmic
parity on Suite A (`eb5b9fc43`, `4f358198b`), `0` non-NOP diffs between `loopAlign=false` and
`loopAlign=true` (`99,986` x64 / `90,742` Arm64 insns at `eb5b9fc43`), and `0` non-NOP diffs
between `.s` and `obj-certified` (`92,541` / `82,976` at `4f358198b`).

### 3. Kraken ISA Differential Fuzzing & `AsmV2` Parity Coverage (`37596ed12`)

- **Wave-2 differential ISA fuzzing (`test/kraken_isa/wave2_diff_fuzz.py --seed 2026`):** **`15,956`**
  checks with **`0` divergences** and **`0` Kraken semantic bugs** — `5,677` x86-64 differential
  (`5,593` live CPU + `1,512` `AsmV2` `.byte` HW) + `3,230` AArch64 differential (Kraken + LLVM MC +
  `ISA_A64_xml` + behavioral model) + `2,845` Lean x64 + `4,204` Lean Arm64 AST/`AsmV2`/`ByteSem` checks.
- **Full `test/kraken_isa/run.sh all`:** Tier-1 x86-64 straight-line **`41,822 / 41,822`** agree
  (`41,418` live CPU, `404` AVX-512F skipped on non-AVX512 EPYC 7B13; `178/178` §1.1 coverage;
  `291/291` Intel SDM definedness probes, `0` mismatches), **`34/34`** x86-64 branch programs,
  Tier-2 dual-assembler (`19/19` stripped x64 parity; `899/903` x64 & `1,012/1,012` Arm64
  disasm→Kraken × `4` vectors, `0` unexpected gaps), plus `KrakenIsaRoundTrip{X64,Arm64}Test`.
  *(Tier-1 AArch64 QEMU is skipped when `qemu-aarch64` is absent.)*
- **`AsmV2` parity:** `Amd64AsmV2Test` verifies verbatim containment of all `296` Intel XED blocks
  in `third_party/xed-v2026.08.23/dgen/all-dec-instructions.txt` plus `objdump`/`llvm-objdump`
  disassembly (`KissatPlain`, `Bitblast+ARiSCA`, `LratBytes`); `Arm64AsmV2Test` checks `100%`
  byte-for-byte parity vs. `aarch64-linux-gnu-as` & `llvm-objdump` across all `armXmlTable` rows
  and `8,935` compiled insns (`7,991` across `16` programs + `944` `RelaxChoices` NOP-padded; [`docs/details_and_claims.md`](../../docs/details_and_claims.md)).

---

## Layout & Further Reading

*Build-speedup, `.olean` diet, & Wave-0/1 consolidation (`9563fa758..415d4a2c6`):* Diet PRs across the core compiler,
`FastInterp`, `CheckCore.Proofs`, and `Rv32`/`Bao1x` cut public `.olean` sizes and cold elaboration
time while enforcing `0` simp-bombs repo-wide across `8,244` files (`ccf59eb95`): `LegalCheck2` + `LegalCheck3b` (`12.20 → 0.26 MB`,
`-97.88%`, `4.09×` faster, `ac402e425`), `OptFlatBranchLemmas{,0}` + `LegalWpBaseLemmas` +
`OptFlatLoopLemmas2` (`24.99 → 0.45 MB`, `-98.21%`, `5.33×` faster, `0b1d35ddc`),
`CondThreadOptLemmas` (`7.09 → 0.71 MiB`, `-89.94%`, `97ef7584b`) + `OptFlat{PathCond,Cfg}Lemmas` (`1.52×`
faster, `a2a489bce`), `Det.RelocBoundary` (`-93.9%`, `333fddbc4`), `Arm64.{Regs,IselLemmas3{a,}}` (`7.96 → 0.27 MB`, `-96.56%`, `2.45×` faster,
`f5bafefeb`), `FastInterp` MemKernels/Float64/FuseLive/Wave-4 (`24.28 → 6.30 MiB`, `-74.0%`, `535d1ea44`; `-17.25 MB`, `-90.9%`, `1d22a7947`),
`Cpc.CheckCore.Proofs` (`37.51 → 3.85 MB`, `-89.7%`, `2.80×` faster / `DagBridges 5.21×`, `e26611e0c`),
and `Rv32`/`Bao1x` (`SumArray32Spec`/`DecodeBridge`/`DecodeDatapath` `13.30 → 0.43 MB`, `-96.74%`, `ab4c561b7`; `CompileDefs -76.5%`, `91f1db4e7`; `Core.olean.private -50.5%`, `8d0ae5baf`), plus Wave-1 `314da47a1` (`ByteSemRoCommon`, `NativeBridgeCommon`, `CtSemCommon`, `-1,541` ISA LOC) and shared [`OracleDecoder`](OracleDecoder.lean) (`784cffa9b`, `-7,228` LOC), with `RegaLabClean` (`~103 KB`, label names split into
`RegaLabNames`) and `LegalCheck3a` (`~85 KB`) preserved through `SIMD1`, `RO-1..3`, `SA-1..3`, and
`INL-2`.

| Path | Contents |
| :--- | :--- |
| [`LeanQbe/T/`](.) (`315` root `.lean` files, `308,654` LOC) | Core IR (`IL`, `Flat`, `WP`, `Rodata*`, `OracleDecoder`), `Target`, staged mid-end (`Opt*`, `Inline*`, `Legal*`, `Main`, `MainFlat`), checked `Rega*` + untrusted `Live*`/`Spill*`/`MainHints`, `BlockLayout*`, compositional certs (`MainLink*`, `MainCert*`, `MainCertLayoutStaged`, `LinkLfp`), and CLI `Driver` |
| [`Amd64/`](Amd64/) (`1,083` `.lean` files) & [`Arm64/`](Arm64/) (`575` `.lean` files) | Target `Isa`/`Targ`/`Frame`/`Isel*`/`BlockLayout` backends, `AsmV2/` (`33` x64 XED + `10` Arm64 XML modules), `Native/` (`15` x64 + `12` Arm64: `ByteSem*`, `ByteSemRo`, `AbiClean`, `Realize*`), and arch-specific `Examples/` realizations & certs (incl. `80+80`-shard `NativeCheckCoreExt` & `24`-fn `NativeWordAig`) |
| [`Asm/`](Asm/) (`3`), [`Native/`](Native/) (`28`), [`Det/`](Det/) (`24`), [`Xcap/`](Xcap/) (`4`), [`CT/`](CT/) (`6`) | Shared `CodeBlob` / `Elf64` / `EmitElf` serializers, `CodeImage` / `RoSpec` / `NativeProc` / `ExecConfig` / `InterpVM` / `Std3Guard` + `{ByteSemRo,NativeBridge,CtSem}Common`, address-independent `DetReloc`, XCAP `TargetSafe` bridges, and CT-by-default semantics |
| [`Rv32/`](Rv32/README.md) (`24`, lib `LeanQbeRv32`, wired in `scripts/check.sh`) | Verified RV32IM backend to `Kraken.RISCV` machine bytes (`compileRv32_byteSem_sound`), `CT-3A` constant-time-preserving compiler proof (`compileRv32_preserves_isSmoothCT` + `ct_memequal32`), Quartz `rv32imFullCore` oracle bridge, and end-to-end functional (`Bao1xEndToEnd`) + constant-time (`CT-2` `Bao1xCtRefinesKraken` & `CT-3` `Bao1xCtEndToEnd`) Bao1x silicon execution |
| [`Main.lean`](../../Main.lean), [`MainArm64.lean`](../../MainArm64.lean), [`tools/leanqbe_run/`](../../tools/leanqbe_run/README.md) | Standalone `leanqbe` / `leanqbe-arm64` CLI binaries and unified multi-frontend Python driver |
| [`test/kraken_isa/`](../../test/kraken_isa/README.md), [`test/asm_elf64/`](../../test/asm_elf64/), [`examples/native_collatz/`](../../examples/native_collatz/README.md) | Kraken ISA differential-fuzzing suite, ELF64 GAS/LLVM link+exec tests, and `runExec` `byteSem` showcases |

**Further reading:** [LeanQbe-README.md](../../LeanQbe-README.md) · [Kissat/README.md](Examples/Kissat/README.md) ·
[bv_decide_qbe/README.md](../../bv_decide_qbe/README.md) · [LratBytes/README.md](Examples/LratBytes/README.md) ·
[Arisca/README.md](Examples/Arisca/README.md) · [Cec/README.md](Examples/Cec/README.md) ·
[docs/details_and_claims.md](../../docs/details_and_claims.md) · [docs/benchmark_provenance.md](../../docs/benchmark_provenance.md) ·
`docs/claims.d/` ([core_compiler](../../docs/claims.d/core_compiler.json), [amd64_backend](../../docs/claims.d/amd64_backend.json),
[arm64_backend](../../docs/claims.d/arm64_backend.json), [amd64_asm_v2](../../docs/claims.d/amd64_asm_v2.json),
[arm64_asm_v2](../../docs/claims.d/arm64_asm_v2.json)) · [compiler_8suite_dual_arch_census.md](../../docs/reports/compiler_8suite_dual_arch_census.md) ·
[isa_diff_fuzz_report.md](../../docs/reports/isa_diff_fuzz_report.md).
