# In-Lean Execution & Verified Bytecode VM (`FastInterp` & `runExec`)

This subsystem provides two cleanly separated execution layers for verified LeanQbe IR programs:

1. **Verified Pure-Bytecode VM ([`LeanQbe/T/FastInterp/`](.), `145` `.lean` files — `143` library modules re-exported by [`Hub.lean`](Hub.lean) plus [`Hub.lean`](Hub.lean) and [`BenchMain.lean`](BenchMain.lean); `159,835` `.lean` LOC):**
   A **100% pure-bytecode** compiler and fuel-free interpreter (`Pack64VM`) with **zero JIT, zero
   native codegen of input programs, zero `unsafe`, zero `partial`, zero `sorry`, and zero custom
   axioms** (`≤ std3`). Input modules run strictly as data through four verified stages:
   - **IR pre-pass & single-pass `RB64` compiler ([`IrPrepass.lean`](IrPrepass.lean), [`RB64/Compile.lean`](RB64/Compile.lean), [`RB64.lean`](RB64.lean), [`ParallelCompile.lean`](ParallelCompile.lean)):**
     Pure `TFlat` optimizations (`fiPrepass`: prefetch stripping, gated `loopRotate` at
     `fiGrpDepth ≤ 14`, guarded `condThread`) feed the no-backpatch single-pass `QbeToRB64`
     compiler (`compile` / `compileFlat` / `compilePar`) targeting `RB64` with deterministic
     `Task.spawn` parallel wrappers (`fiPrepassPar`, `compileModulePar`, `RB64.slotAllocPar`,
     `RB64.optProgPar`) carrying `{ ys // ys = spec }` subtype witnesses (`≤ std3`).
   - **Translation-validated `RB64S` slot allocation & symbolic block optimization ([`RB64/SlotAlloc.lean`](RB64/SlotAlloc.lean), [`RB64/SlotAllocCopyProp.lean`](RB64/SlotAllocCopyProp.lean), [`RB64/BlockOpt.lean`](RB64/BlockOpt.lean), [`SuperOpSpec.lean`](SuperOpSpec.lean)):**
     Untrusted backward-liveness, union-find web-coloring, copy/constant-propagation, and block
     optimization heuristics sit outside the TCB and are checked per-function by decidable Boolean
     validators (`RB64.checkFnSlotAlloc`, `RB64.checkCopyPropCertFast`, `RB64.checkProgOpt`,
     `verifyScan`, `verifySuperWords`) with fail-safe identity fallback.
   - **Packed 8-byte fuel-free VM (`Pack64VM`) & pure-Lean stdlib kernels ([`Pack64.lean`](Pack64.lean), [`Pack64VMStep.lean`](Pack64VMStep.lean), [`Pack64VM.lean`](Pack64VM.lean), [`CallBank.lean`](CallBank.lean), [`Entry.lean`](Entry.lean), [`Pack64StdKernel.lean`](Pack64StdKernel.lean), [`MemKernel.lean`](MemKernel.lean), [`LimbAddKernel.lean`](LimbAddKernel.lean), [`ScanKernel.lean`](ScanKernel.lean), [`Pack64Float64.lean`](Pack64Float64.lean)):**
     `packProg` packs instructions into 8-byte little-endian words decoded into a flat
     `256`-constructor `PackOp` single-match dispatch (superinstructions, the unified stdlib kernel
     opcode `130`, indirect `callTable` dispatch at opcode `131`, `stackAddr` secondary opcode `132`,
     `select` at `136`, and scaled / displaced loads and stores at `137..142`) with
     `62` mined CFG-safe superinstructions (`SuperOpSpec.superTable`, `31` primary/base + `31`
     extended opcodes `143..173`), a deduplicated 64-bit constant pool, pre-scaled
     `pcByte = pc * 8`, and a single-bundle `CallBank` (unzeroed recycled frame reuse, flat depth `≤ 16,384`
     plus overflow list, and appended `CallBank.sp` for `stackalloc` without adding hot-loop
     register arguments), validated at runtime by `checkPacked`. `runPackedSafe` executes fuel-free
     from a `VM.SafeHalts` certificate derived from `Func.wp` (`Verified6` / `Verified (Sig)`),
     dispatching all `10` verified pure-Lean stdlib kernel families (`MemKernel`, `LimbAddKernel`,
     `ScanKernel`, `Leb128Kernel`, `MemBitKernel`, `IndirectScanKernel`, `SortShiftKernel`,
     `Pack64Float64`, `AddMulKernel`, and `MemSoaKernel` via [`Pack64StdKernel.lean`](Pack64StdKernel.lean))
     under opcode `130`; the legacy opcode-`128` `LimbKernel` and opcode-`129` `NatDivKernel` /
     `NatGcdKernel` handlers were purged (`PACK64-TRIM-1/2`). `callTable` resolves a bounds-checked
     table index through `CallBank.execCallTableKNext` (`IC-3`, compiled & verified in `RB64` and
     tested by [`CallTableFastInterpPrintCTest`](../../../LeanQbeTest/T/CallTableFastInterpPrintCTest.lean)),
     and **`SA-3` `stackAddr`** secondary opcode `132` (`packArm132` + `CallBank.sp`, verified across
     [`RB64/CoreIsa.lean`](RB64/CoreIsa.lean) / [`CallBankLemmas.lean`](CallBankLemmas.lean), tested by
     [`RB64CoreTest`](../../../LeanQbeTest/T/FastInterp/RB64CoreTest.lean)).
     *(Kernel proofs see pure-Lean byte loops everywhere; only [`ByteArrayLE.lean`](ByteArrayLE.lean)
     adds `4` `@[extern c inline]` LE load/store polyfills (`26` C lines) for compiled runtime speed.)*
2. **Unified In-Lean Execution (`runExec` / `runExecBatch` & `probeExec` / `probeExecBatch`) ([`LeanQbe/T/Native/`](../Native/), [`attest/LeanQbeAttest.lean`](../../../attest/LeanQbeAttest.lean), [`native/LeanQbeNative.lean`](../../../native/LeanQbeNative.lean)):**
   Runs verified arch-free `NativeProc` procedures inside Lean tactics across four `ExecPolicy`
   modes — `.auto` (native JIT with fail-closed security checks and seamless `.interp` fallback when
   unsupported/unregistered or `W^X`-denied), `.nativeOnly`, `.interpOnly`, and `0`-axiom
   `.kernelOnly` — through a single `138/150`-line attestation gate (`1` `.axiomDecl` site) guarded by
   [`Std3GuardElab.lean`](../Native/Std3GuardElab.lean). `runExecBatch` and `0`-axiom
   `probeExecBatch` use `Std.Mutex`-synchronized caches (`loaded`, `loadedFlat`)
   and a 3-phase lock-free pipeline: single-threaded `MetaM` verification + `1` hoisted `Code.load`,
   parallel `IO.asTask` worker execution (`runParallelIO`), and sequential `MetaM` axiom minting.
   Native JIT loads host-free `byteSem` `CodeImage`s via [`LeanQbeNative.lean`](../../../native/LeanQbeNative.lean)
   (`Init`-only, `23/40` C lines, strict `W^X` `mmap`/`mprotect`); `.interp` executes purely via
   verified `interpFlatCallBA` (arbitrary `runExec` `.interp` hooks are permanently sealed out),
   while standalone verified `Pack64VM` execution lives directly in [`AttestBridge.lean`](AttestBridge.lean).

---

## All Usage Modes

| Mode | Entrypoint / API / CLI | Target / Runtime | Formal Guarantee |
| :--- | :--- | :--- | :--- |
| **1. Standalone pure-Lean `FastInterp`** | [`Entry.lean`](Entry.lean) (`Verified6`, `Verified`, `runFastInterpPacked*`), [`SolverInstances.lean`](../Examples/FastInterp/SolverInstances.lean), [`fastinterp_bench`](BenchMain.lean) | Pure-bytecode `Pack64VM` (compiled Lean or static `fi_pack64` ELF) | Fuel-free total correctness (`≤ std3`, `0` custom axioms, `0` `unsafe`/`partial`) conditional on `ModuleOk`, `Func.wp`, runtime `FastInterp.compile = .ok P`, & `hFit < USize.size` |
| **2. In-Lean tactic execution (`runExec` / `runExecBatch`)** | [`LeanQbeAttest.lean`](../../../attest/LeanQbeAttest.lean) (`runExec`, `runExecBatch`), [`ExecConfig.lean`](../Native/ExecConfig.lean), `qbe_realize` ([x64](../Amd64/Native/RealizeElab.lean)/[arm64](../Arm64/Native/RealizeElab.lean)) | `.kernelOnly` (kernel), `.interpOnly` (`interpFlatCallBA`), `.auto`/`.nativeOnly` (Linux x86-64/AArch64 `W^X` JIT) | `.kernelOnly`: `≤ std3`, `0` extra axioms; `.interpOnly`: `std3` + `1` `_interp_obs` (`0` C/ISA TCB, arbitrary `.interp` hooks sealed); native: `std3` + `1` `_native_obs` (`byteSem`) |
| **3. Zero-axiom witness / CEGAR probing (`probeExec*`)** | [`LeanQbeAttest.lean`](../../../attest/LeanQbeAttest.lean) (`probeExec`, `probeExecBatch`) with `ProbeSlices` | Same native / `.interp` / `.kernelOnly` backends with dynamic `(scratchIdx, off, len)` reads | **`0` axioms minted** (returns `ExecResult` only; rejects out-of-bounds slices and `.kernelOnly` slice mismatches) |
| **4. Sharded tests, TCB guards, & 3-lane staging** | [`LeanQbeTest/T/FastInterp/`](../../../LeanQbeTest/T/FastInterp/) (`36` shards), [`native/check.sh`](../../../native/check.sh), [`check_pack64_vm.py`](../../../scripts/check_pack64_vm.py), [`stage_fi_8suite_static.py`](../../../scripts/perf/stage_fi_8suite_static.py) | Lean kernel (`#guard_msgs`), `native_test`, `attest/Test/`, static x86-64 / AArch64 3-lane bundles | Static TCB caps, `W^X` fallback tests, switch-cliff & disasm guards, `100%` `clang -O3` / LeanQbe / `FastInterp` parity checks |

### 1. Pure-Lean `FastInterp` Verification & Standalone Execution (`Pack64` / `fastinterp_bench`)

Given any verified `ModuleOk Γ M` (`M.externs = []`) and base-0 `Spec6At` contract (or general
`SpecAt Sig`), `Verified6.ofSpec` / `Verified6.ofPrepass` (which runs native `RB64S`
`compileModule ≫ slotAlloc ≫ optProg ≫ toFI` internally) + `.pack64`
builds a proof-carrying bundle with zero kernel evaluation of `compile`, executed fuel-free via
`runFastInterpPackedRc`, `runFastInterpPacked`, or zero-copy `runFastInterpPackedCheckedWith`.
[`fastinterp_bench`](BenchMain.lean) packages all `8` verified C0 suites (`collatz`, `uf`, `lrat`,
`arisca`, `bv`, `cec`, `bignum`, `kissat`, plus `profile` and `self-test`):

```bash
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- fastinterp_bench
.lake/build/bin/fastinterp_bench self-test
.lake/build/bin/fastinterp_bench kissat --work-mib 4 --check-model input.cnf
.lake/build/bin/fastinterp_bench profile lrat
```

### 2. In-Lean Tactic Execution (`runExec` / `runExecBatch` & `ExecConfig` Options)

An arch-free `NativeProc` ([`Portable.lean`](../Native/Portable.lean)) is realized once per target
with `qbe_realize U exports [...]` (`@[native_realization]`) or `@[interp_realization]`
(`InterpRealization.ofUnit` / `.ofFnChunks`), then invoked from tactics via `LeanQbe.Attest.runExec`
or parallel `runExecBatch` (returning `Array (ExecResult × Expr)`). Configure policy, fuel, and
worker concurrency via Lean options or per-call `ExecConfig` (`policy`, `interpFuel`, `maxJobs`,
`realizations`, `interpRealizations`):

- `leanqbe.exec.policy`: `"auto"` *(default)*, `"native"` / `"nativeOnly"`, `"interp"` /
  `"interpOnly"`, or `"kernel"` / `"kernelOnly"`.
- `leanqbe.exec.interpFuel`: step fuel for `.interp` / `.kernelOnly` *(default `100000000`)*.
- `leanqbe.exec.jobs`: max concurrent `IO.asTask` workers for `runExecBatch` / `probeExecBatch`
  *(default `16`)*.
- Direct single-call `Pack64VM` execution (`runExec`-free, `0` axioms): `FastInterp.AttestBridge.pack64InterpHook`
  after `registerFastInterpUnit` ([`AttestBridge.lean`](AttestBridge.lean)).

```bash
# Run standalone runExec showcases (native JIT, forced .interp, host/none, and .kernelOnly)
(cd examples/collatz_onefile && lake build --wfail && lake lean CollatzOneFile.lean)
(cd examples/collatz_onefile && lake env lean -Dleanqbe.exec.policy=interp CollatzOneFile.lean)
(cd tier1 && lake build --wfail NativeExamplesCore NativeExamplesX64)
(cd tier1 && lake lean Examples/NativeCollatzX64.lean)
(cd tier1 && lake lean Examples/NativeLratX64.lean)
(cd tier1 && lake lean Examples/NativeLimbsX64.lean)
bash scripts/tier1_check.sh --suite examples
```

### 3. Zero-Axiom Witness Discovery (`probeExec` / `probeExecBatch`)

`probeExec proc inputs reads cfg` and `probeExecBatch proc batch reads cfg` run the exact same
`Std3Guard`-checked native or `.interp` pipeline (with dynamic scratch read slices
`reads : ProbeSlices := Array (Nat × Nat × Nat)` validated by `kCheckProbes`), returning `ExecResult`
with **`0` minted axioms** — ideal for Stage-1 parallel search/CEGAR before Stage-2 attested
certification via `runExec` / `runExecBatch`.

### 4. Sharded `FastInterp` Tests, `native/check.sh`, & 3-Lane Staging

```bash
# Static TCB + Pack64VM switch-cliff guards (<2 s, also run by scripts/preflight.sh)
bash native/check.sh --static-only
python3 -B scripts/check_pack64_vm.py --root .

# Full native/ + attest/ dynamic suite (TEXTREL/GNU_STACK, live MemoryDenyWriteExecute W^X fallback)
timeout 600 bash native/check.sh --full
timeout 600 bash scripts/native_ci.sh

# Build representative FastInterp shards + Std3Guard + callTable + parallel ShardCover tests
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- \
  LeanQbeTest.T.FastInterp.Pack64.Axioms LeanQbeTest.T.FastInterp.RB64SlotAllocTest \
  LeanQbeTest.T.FastInterp.RB64BlockOptTest LeanQbeTest.T.FastInterp.RB64CompileSoundTest \
  LeanQbeTest.T.FastInterp.RB64CoreTest LeanQbeTest.T.FastInterpMemKernelTest \
  LeanQbeTest.T.FastInterpWireAll6KernelsTest LeanQbeTest.T.CallTableFastInterpPrintCTest \
  LeanQbeTest.T.Std3GuardTest LeanQbeTest.T.CecShardCoverTest

# Stage zero-dependency static 3-lane (clang / LeanQbe / Pack64VM) 8-suite benchmark bundle
python3 -B scripts/perf/stage_fi_8suite_static.py --arch x86_64 --suites all --out-dir /tmp/fi_8suite
```

---

## Proven Guarantees, TCB & Explicit Non-Claims

Every kernel proof below is checked with only Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`, written `≤ std3`; `0` `sorry`).

| Layer / Mode | Axioms Minted | Key Theorems & Guards | Exact Trusted Computing Base (TCB) |
| :--- | :---: | :--- | :--- |
| **Pure `FastInterp` (`RB64S` + `Pack64VM` + `Entry`)** | `0` (`≤ std3`) | [`Entry`](Entry.lean) (`compile_sound`, `runFastInterpPacked_eq`, `runFastInterpPackedRc_post`), [`RB64/SlotAllocLemmas`](RB64/SlotAllocLemmas.lean) (`slotAlloc_sound`), [`RB64/BlockOptLemmas`](RB64/BlockOptLemmas.lean) (`checkProgOpt_sound`, `optProg_sound`), [`RB64/E2ELemmas`](RB64/E2ELemmas.lean) (`compileModule_sound`, `qbe_to_optRB64_toFI_sound`), [`IrPrepassLemmas`](IrPrepassLemmas.lean) (`fiPrepass_ok`), [`VMLemmas`](VMLemmas.lean) (`stepSafe_eq_dstep`, `vm_refines`), [`Pack64Lemmas`](Pack64Lemmas.lean) (`pack_checkPacked_sound`, `runPackedSafe_eq_runSafe_u64`), [`Pack64StdKernelLemmas`](Pack64StdKernelLemmas.lean) (`stepPackLimbStd_sound`), [`MemKernelLemmas`](MemKernelLemmas.lean) (`checkMemSideTable_sound`), [`LimbAddKernelLemmas`](LimbAddKernelLemmas.lean), [`ScanKernelLemmas`](ScanKernelLemmas.lean), [`Pack64Float64Lemmas`](Pack64Float64Lemmas.lean), [`SolverInstances`](../Examples/FastInterp/SolverInstances.lean) | Lean 4 kernel (`≤ std3` proofs see pure-Lean definitions; `Verified6` bundles are conditional on runtime `FastInterp.compile = .ok P` and `hFit < USize.size`). Compiled runtime execution trusts Lean's compiler/runtime + `4` `@[extern c inline]` LE polyfills (`26` C lines) in [`ByteArrayLE.lean`](ByteArrayLE.lean) over unmodified `leanc` C (+ [`fi_pack64_rt.c`](../../../scripts/perf/fi_pack64_rt.c) for static ELF bundles) |
| **`runExec` `.kernelOnly`** | **`0`** (`≤ std3`) | [`Interp`](../Native/Interp.lean) (`interpModule_returns`, `interpModule_exists_returns`), verified inline by `#assert_std3` ([`Std3Guard`](../Native/Std3Guard.lean)) | Lean 4 kernel + `QbeUnit`/`NativeProc`/`Func.wp`/`interpFlatCallKernel` definitions only (**zero** Lean compiler/runtime, C, or CPU-ISA trust) |
| **`runExec` `.interpOnly`** *(or `.auto` fallback)* | `1` (`_interp_obs`) | [`InterpCodec`](../Native/InterpCodec.lean) (`decodeFlatModule_encodeModuleToNat`, `InterpRealization.returns`), [`Interp`](../Native/Interp.lean) (`interpFlatCallBA_eq_interpFlatCall`, `interpFlatCall_returns`), [`AttestBridge`](AttestBridge.lean) (`pack64_opt_eq_interpFlatCallBA_of_func`) | `std3` + `1` narrow `_interp_obs` axiom + [`LeanQbeAttest.lean`](../../../attest/LeanQbeAttest.lean) (`138/150` code lines) + `TCB_RUNTIME_ENCODE` (`28/40` code lines in [`ExecConfigElab.lean`](../Native/ExecConfigElab.lean)) + [`Std3GuardElab.lean`](../Native/Std3GuardElab.lean) (`450/480` code lines) + `12` pure `Native/` runtime files (`0` `@[extern]`/`unsafe`) + Lean compiler/runtime (**zero C loader, CPU-ISA, or hook trust** — arbitrary `.interp` hooks are permanently sealed out of `LeanQbeAttest` and forbidden repo-wide by `native/check.sh`). Standalone [`AttestBridge`](AttestBridge.lean) (`pack64InterpHook`, `0` axioms) can be invoked directly outside `runExec` and adds `Pack64VM` + `ByteArrayLE` to compiled runtime trust |
| **`runExec` `.auto` (native) / `.nativeOnly`** | `1` (`_native_obs`) | [`Portable`](../Native/Portable.lean) (`Realization.returns`, `NativeProc.post_of_returns`), [`X64/ByteSem`](../../Claims/X64/ByteSem.lean), [`Arm64/ByteSem`](../../Claims/Arm64/ByteSem.lean), `qbe_realize` (`abiClean`, `noBareRelLabelProg`) | All `.interpOnly` TCB (minus `Interp*`) **plus** [`LeanQbeNative.lean`](../../../native/LeanQbeNative.lean) (`23/40` C lines, `7` `private` externs), OS `mmap`/`mprotect`/W^X/icache, physical CPU, and pinned `byteSem` (`Kraken.{X64,AArch64}` + Intel XED / Arm XML tables) |
| **`probeExec` / `probeExecBatch`** | **`0`** | `kCheckProbes`, `Std3Guard.ensureStd3ClosedOfTypeIn`, `verifyReal` / `kInterpTarget` | Same execution stack as `runExec`, but **never mints an axiom** (results cannot directly close Lean proof goals without a separate verified checker) |

### Static CI Guards & Explicit Non-Claims

- **Static CI guards enforced on every [`preflight.sh`](../../../scripts/preflight.sh) run:**
  - [`native/check.sh`](../../../native/check.sh) (`--static-only`): enforces `LeanQbeNative.lean`
    (`Init`-only, `7` `private` `@[extern c inline]`, `23 ≤ 40` C lines, `0 %:`, `0` RC ops, `0`
    `import all LeanQbeNative` repo-wide), `LeanQbeAttest.lean` (`138 ≤ 150` code lines, `1`
    `.axiomDecl` site, `0` `evalExpr`/`evalConst`/`@[extern]`/`import all`, repo-wide `.axiomDecl`
    [`7` files] and `axiomInfo` [`3` files] allowlists), `TCB_RUNTIME_ENCODE` (`7` helpers,
    `35 ≤ 40` code lines), `Std3GuardElab.lean` (`Lean`-only, `450 ≤ 480` code lines), `12` pure
    `Native/` runtime files (`0` `@[extern]`/`@[implemented_by]`/`unsafe`/`Lean` meta imports), and
    `VerifiedKernelTest` hex FNV-1a parity (`x64=5038B@4429`, `arm64=4164B@3680`). Full
    `native/check.sh` additionally checks `TEXTREL=0`, `GNU_STACK=RW`, live
    `MemoryDenyWriteExecute=yes` W^X denial + `.auto → .interp` fallback, and downstream dual-require
    builds.
  - [`scripts/check_pack64_vm.py`](../../../scripts/check_pack64_vm.py): enforces flat single-match
    `PackOp` dispatch in `Pack64VMStep.stepPacked` (unique `.op<N>` arms in `0..255`, currently `162`
    arms, at most `1` wildcard, `≤ 6` runtime C arguments, no two-tier `stepPackSecondary`); on built
    `.c.o` objects it enforces a single opcode `jmp *` jump table (`.rodata ≥ 0x200` / `0x400`), a
    non-straddling 64-byte `runPackedLoop` dispatch header (`STRADDLE_64B=NO`), and zero forbidden
    out-of-line calls (`Mem`/`Frame`/`ByteArrayLE`/`uget`/`uset`) inside hot VM symbols.
- **No JIT inside `FastInterp` (unmodified `leanc` C):** `Pack64VM` never generates native code for
  input programs. Canonical execution compiles the unmodified `leanc`-generated C directly
  (`-O3 -flto=thin -fno-semantic-interposition`, enforced by
  [`check_fi_raw_gate.py`](../../../scripts/perf/check_fi_raw_gate.py) and
  [`check_pack64_vm.py`](../../../scripts/check_pack64_vm.py), alongside
  [`fi_pack64_rt.c`](../../../scripts/perf/fi_pack64_rt.c) for static ELF bundles; the legacy
  `opt_pack64_c.py` C rewriter has been retired).
- **Supported `FastInterp` fragment exclusions & unwired kernels:** `Module.fiSupported` requires
  `M.externs = []`, unique function names, well-scoped `TFlat`, and scalar `≤ 64`-bit types (`bool`,
  `.bits n` with `n ≤ 64`, memory widths `1/2/4/8` B). It excludes `.float`, `.pair`/SIMD vectors,
  `ternlog`, `fshl`/`fshr`, `cls`, `rbit`, `blend`, `urem0`/`srem0`, `SIMD1` packed-vector ops
  (`0b73b6ba8`), `.roAddr` (`RO-1`), and extern calls; `.exit` lowers to `.trap` (`XPost := False`).
  `FastInterp.compile` (backed by native `RB64` / `FrontendCommon.lean`) accepts and verifies
  indirect `callTable` (opcode `131`), while rejecting `.stackalloc` and `.roAddr` (the VM-level
  `stackAddr` secondary opcode `132` + `CallBank.sp` ISA/lowering remains verified in
  `RB64/CoreIsa.lean` and `CallBankLemmas.lean`, tested in `RB64CoreTest`). The `10` active
  verified pure-Lean stdlib kernel families (`MemKernel`, `LimbAddKernel`, `ScanKernel`,
  `Leb128Kernel`, `MemBitKernel`, `IndirectScanKernel`, `SortShiftKernel`, `Pack64Float64`,
  `AddMulKernel`, `MemSoaKernel`) dispatch through opcode `130` in `Pack64VMStep`.
- **Total fuel-free vs. partial fuel-bounded termination:** `FastInterp`'s `runFastInterp*` and
  `runPackedSafe` are fuel-free and total *only* given a `Func.wp` termination certificate
  (`VM.SafeHalts`). By contrast, `Native/Interp.lean` (`runExec` `.interpOnly` and `.kernelOnly`)
  is fuel-bounded (`leanqbe.exec.interpFuel`): `interpFlatCall_returns` is partial correctness
  (`.outOfFuel` throws with `0` minted axioms; `interpModule_exists_returns` proves existence of
  sufficient fuel without computing a tight bound).
- **Platform, fail-closed `.auto`, & hook scope:** `LeanQbeNative` supports Linux x86-64 and
  AArch64 only (`macOS` and Windows fail cleanly in `Code.load` and fall back to `.interp` under
  `.auto`; `MAP_JIT` hooks remain reserved pending hardware CI). Under `.auto`, any security,
  `Std3Guard`, pin-origin, `isDefEq`, export, `CodeImage.ofNat`, or arch mismatch error rejects
  loudly without falling back. `runExec` `.interpOnly` / fallback runs pure verified
  `interpFlatCallBA` (`setInterpHook` is permanently sealed out); `AttestBridge.pack64InterpHook`
  can still be called directly for `0`-axiom single-call `Pack64VM` runs (`Std3GuardElab` permits pure `Init.*` helpers and `17`
  module-pinned `Std.Tactic.BVDecide` hash-cons overrides while rejecting all `unsafe`, non-`Init`
  `@[extern]`/`@[implemented_by]`, `sorryAx`, and custom axioms.

---

## Grounded Metrics & Verification Commands

- **Live counts, `.olean` diet, & static TCB budgets:**
  - `LeanQbe/T/FastInterp/`: **`145`** `.lean` files (`159,835` `.lean` LOC; `146` total w/ README);
    `LeanQbe/T/Examples/FastInterp/`: **`32`** `.lean` files (`14,998` LOC, wiring `7` base-0 solver
    suites in `SolverInstances` + `VibesatFi`, `BigNumFiPrepass`, `BenchCollatz`, plus
    `WasmShowcase` & `GrindCheckers`).
  - **`.olean` diet wave (`db0fff18f`, `36025088d`, `535d1ea44`, `1d22a7947`, `ccf59eb95`):** `perf/r63-fastinterp-kernels-olean-diet` cut
    `42.90 MB` (`-87.4%`) public `.olean` (`49.10 → 6.20 MB`, `-97.5%` `RlzMB`, `0` split/simp
    bombs, `176/176` API parity) across `7` fused-kernel modules; `perf/r68-fastinterp-slot-rel-diet`
    cut `31.10 MiB` (`-95.90%`) public `.olean` (`32.43 → 1.33 MiB`, `-97.46%` `.ir`, `congr_eq`
    `430 → 6`, cold elab `1.72×` faster) across `5` non-kernel lemma modules (`SlotAllocLemmas`,
    `SlotAllocSpecLemmas`, `RelLemmas`, `CallBankLiveLemmas`, `CleanJmpLemmas`); `perf/r69-fastinterp-memkernels-diet` (`535d1ea44`) cut `17.98 MiB` (`-74.0%`) public `.olean`
    (`24.28 → 6.30 MiB`; `FuseLiveLemmas -96.8%`, `Pack64Float64Lemmas -97.3%`, `RlzMB -98.0%`,
    `congr_eq 188 → 0`, `split-bombs 13 → 0`) across `6` modules (`FuseLiveLemmas`, `MemBitKernel`,
    `MemBitKernelBase`, `MemKernel`, `MemSoaKernel`, `Pack64Float64Lemmas`); R70 Wave-4 (`1d22a7947`) cut `17.25 MB` (`-90.9%`) public `.olean` across `CleanJmpThreadLemmas`, `FuseAmodeFoldLemmas`, `FuseStepLemmas`, `OpBridgeLemmas`, and `Pack64` (subsequently retired alongside the legacy FI compiler when `RB64S` became the sole verified frontend); and `ccf59eb95` cleared remaining `Instr.wf` simp bombs (`0` simp-bombs repo-wide).
  - `LeanQbe/T/Native/`: **`29`** `.lean` files (`16,703` LOC, incl. `RoSpec.lean` plus Wave-1 `314da47a1` shared `ByteSemRoCommon.lean` & `CtSemCommon.lean`, `AbiCleanCommon`, `ByteSemCommon`, `RealizeCommonElab`); `attest/`: **`10`** `.lean` files
    (`LeanQbeAttest.lean`: `138/150` code lines, `1` `.axiomDecl` site); `native/`: **`4`** `.lean`
    files (`LeanQbeNative.lean`: `23/40` C lines, `7` `private` externs).
  - Closed library `@[native_realization]` modules: **`25`** on x86-64 (`18` top-level `Native*.lean`
    including `Collatz`, `LratBytes`, `Curve25519Limbs`, `AriscaCheck`, `AriscaWasm`, `Cec`, `CecFd`,
    `GrindLinarith`, `SundanceCheck`, `CheckCoreExt`, `MiniRust`, `MiniRustSpec`, `HmacHkdf`, `ShardCover`, `MulCut`,
    `ElabAig`, `VerilogSpan`, `24`-fn `WordAig` + `7` `FiatCrypto/Native*.lean`) and **`17`** on AArch64 (`10`
    top-level + `7` `FiatCrypto/Native*.lean`).
  - Tests: **`36`** sharded files (`11,473` LOC) in [`LeanQbeTest/T/FastInterp/`](../../../LeanQbeTest/T/FastInterp/)
    (`BvArisca` `3`, `CecHybrid` `3`, `IrPrepass` `4`, `Pack64` `7`, `Parallel` `2`,
    `VM` `2`, plus `15` top-level files including `BsHarness`, `CopyFillLeb0Test`, `ScanLimbKernelTest`,
    `ScanU64AndNzTest`, `Leb128KernelTest`, `MemBitKernelTest`, and `9` `RB64*Test` shards) + `17`
    root `FastInterp*Test.lean` aggregators/suites + [`CallTableFastInterpPrintCTest.lean`](../../../LeanQbeTest/T/CallTableFastInterpPrintCTest.lean) + `8` `attest/Test/` + `3` `native/Test/` + `7`
    `Native*Test.lean` + [`Std3GuardTest.lean`](../../../LeanQbeTest/T/Std3GuardTest.lean) +
    [`CecShardCoverTest.lean`](../../../LeanQbeTest/T/CecShardCoverTest.lean).
- **Empirical performance (not formally proved; cited from committed reports):**
  - **x86-64 3-lane 8-suite smoke (`37596ed12`, [`fastinterp_arm64_readiness.md`](../../../docs/reports/fastinterp_arm64_readiness.md)):**
    One generic static ELF `bin/fi_pack64` (`0` dynamic deps) executing `9` `checkPacked`-validated
    `.p64` files (`dirty_ok = true` on `9/9`) across `29` workloads (`174/174` `ABCCBA` parity, `0`
    diffs) measures **`15.345×`** geomean vs. `clang -O3` (**`14.612×`** vs. LeanQbe native; Kissat
    18-CNF `13.143×`, Collatz `7.848×`, BigNum `13.329×` with `5` `LimbKernel`s, CEC `15.769×`).
  - **Generic `Pack64VM.c` Clang dispatch sweep (`85e13ad97`, [`fi_clang_dispatch_sweep.md`](../../../docs/reports/fi_clang_dispatch_sweep.md)):**
    Portable `td_p12_i20` cuts 8-suite slowdown `-5.09%` (`20.220× → 19.191×` vs. C; Kissat `-4.78%`);
    generic synthetic PGO + `td_p12_i20` cuts `-6.64%` (`18.876×`, Kissat `14.262×`), all passing
    `check_pack64_vm.py`.
  - **Full `76,239`-CNF `Pack64VM` Zen 5 DevRez (`2735a082a`, post-`IC-3`/`SA-3` at `21f77d55a`):** **`62,988 / 76,239`** CNFs solved (`99.60%` of upstream `C1`'s `63,239`, **`55,758 / 55,758`** SAT models verified, **`0`** disagreements, **`0`** crashes), **`5.7658×` W-GM / `8.92×` Median / `9.53×` W-AM** vs. `C1`.
  - **Parallel `runExecBatch` (`841dbf47d`):** `5.76×` `16`-worker speedup with `0` races in
    `CecShardCoverTest` over `Std.Mutex` + `runParallelIO`.

---

## Layout & Further Reading

| Path | Contents |
| :--- | :--- |
| [`LeanQbe/T/FastInterp/`](.) (`145` `.lean` files, `159,835` LOC) | `Instr`, `Descr`, `Word*`, `Mem*`, `Frame*`, `ByteArrayLE`, `FrontendCommon`, `IrPrepass*`, `FuseLive*`, `SlotAllocHeuristics`, `SuperOp*`, `CallBank*`, `VM*`, `MemKernel*`, `MemSoaKernel*`, `MemBitKernel*`, `LimbAddKernel*`, `ScanKernel*`, `Leb128Kernel*`, `IndirectScanKernel*`, `SortShiftKernel*`, `AddMulKernel*`, `Pack64*`, `RB64/`, `ParallelCompile`, `Entry`, `DetBridgeLemmas`, `AttestBridge`, `BenchProfile`, `BenchMain`, `Hub` |
| [`LeanQbe/T/Native/`](../Native/) (`29` files, `16,703` LOC) & [`Examples/FastInterp/`](../Examples/FastInterp/) (`32` files, `14,998` LOC) | `Spec`, `RoSpec`, `Portable`, `Arena`, `Image`, `VerifiedImage`, `Machine`, `CertBridge`, `CtMem`, `CtTrace`, `NatBytes`, `{AbiClean,ByteSem,ByteSemRo,CtSem}Common`, `RealizeCommonElab`, `Interp{,VM,Arena*,Codec*}`, `ExecConfig{,Elab}`, `Std3Guard{,Elab,Syntax}`; `SolverInstances`, `Kit*`, `VibesatFi*`, `BigNumFiPrepass` |
| [`attest/`](../../../attest/) (`10` `.lean` files) & [`native/`](../../../native/) (`4` `.lean` files) | `LeanQbeAttest.lean` (`138/150` code lines), `LeanQbeNative.lean` (`23/40` C lines), `native/check.sh`, and `11` security/portability tests (`8` `attest/Test/` + `3` `native/Test/`) |
| [`LeanQbeTest/T/FastInterp/`](../../../LeanQbeTest/T/FastInterp/) (`36` shards, `11,473` LOC) & [`bench/fastinterp/`](../../../bench/fastinterp/) (`6` files) | Sharded soundness/axiom/parity tests, [`solvers.sh`](../../../bench/fastinterp/solvers.sh), and [`stage_fi_8suite_static.py`](../../../scripts/perf/stage_fi_8suite_static.py) / [`fi_pack64_rt.c`](../../../scripts/perf/fi_pack64_rt.c) |

**Further reading:** [LeanQbe-README.md](../../../LeanQbe-README.md) ·
[LeanQbe/T/README.md](../README.md) · [Frontend/C0/README.md](../Frontend/C0/README.md) ·
[Wasm/README.md](../Wasm/README.md) · [Cec/README.md](../Examples/Cec/README.md) ·
[examples/collatz_onefile](../../../examples/collatz_onefile/README.md) ·
[examples/native_collatz](../../../examples/native_collatz/README.md) ·
[examples/native_lrat](../../../examples/native_lrat/README.md) ·
[examples/native_limbs](../../../examples/native_limbs/README.md) ·
[examples/native_cec](../../../examples/native_cec/README.md) ·
[docs/details_and_claims.md](../../../docs/details_and_claims.md) ·
[docs/benchmark_provenance.md](../../../docs/benchmark_provenance.md) ·
[fastinterp_arm64_readiness.md](../../../docs/reports/fastinterp_arm64_readiness.md) ·
[fi_clang_dispatch_sweep.md](../../../docs/reports/fi_clang_dispatch_sweep.md) ·
[fi_superop_8suite_census.md](../../../docs/reports/fi_superop_8suite_census.md).
