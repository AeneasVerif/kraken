# First-Order Lean (LCNF) Runtime & Verified Kernels

This component pairs two subsystems indexed together in [`LeanQbe-README.md`](../../../LeanQbe-README.md):

1. **`LeanQbe.T.LeanLCNF` ([`LeanQbe/T/LeanLCNF/`](.), `310` files: `303` `.lean` modules [`219,378` LOC] + `6` C0 sources [`2,504` LOC] + `README.md`, `302` direct modules re-exported by [`Hub.lean`](Hub.lean)):**
   An extraction, Perceus reference-counting verification, SSA lowering, and pure-[Extended C0](../Frontend/C0/README.md)
   runtime pipeline compiling Lean 4's final compiler IR (`Decl .impure`) to **x86-64** and **AArch64**:
   - **Impure `LCNF` extraction, total `O(N log N)` lowering, `.rodata` (`RO-3`), & Self-Hosting (`SH-1` / `SH-3` / `SH-4`) ([`Basic.lean`](Basic.lean), [`BasicElab.lean`](BasicElab.lean), [`FromIRElab.lean`](FromIRElab.lean), [`LExprSem.lean`](LExprSem.lean), [`Lower.lean`](Lower.lean), [`Lower1.lean`](Lower1.lean), [`Lower1Fast.lean`](Lower1Fast.lean), [`C0Extern.lean`](C0Extern.lean), [`C0ExternElab.lean`](C0ExternElab.lean)):**
     `lcnf_of_lean!` reads `Lean.Compiler.LCNF.Decl .impure` from `impureExt` (`getLocalImpureDecl?`), discovers
     transitive `fap`/`pap` callees, synthesizes `_boxed` wrappers from persisted impure signatures, drops
     `persistent` RC ops (matching `EmitC`), and splices kernel `LcModule`s (`lcnf_of_lean_with_exts!` checks `@&`
     borrow parity for `C0Extern`s; `lcnf_ir_of_lean!` walks cross-module `Lean.IR.Decl`s, auto-enqueues
     `IO.FS.Stream.ofHandle` and `String.Internal.*Impl` closures, and disambiguates ASCII-punctuation `mangleLc`
     collisions via `FromIRElab.disambiguateMangledDecls`). Kernel-reducible
     `lowerModule` / `lowerModuleWithExts` lowers `LcModule` into named SSA (`LExpr`, `lExprToTFlat_func_sound`) and
     scope-checked `TFlatFn` (`tflatFnsToFns_wf`), passing `(rt : i64)` + `5` register args (`rt->extra_args[0..31]`
     at offsets `0..248`, plus `SH-1` overflow `extra_hi[0..255]` at `33,688..` via `extraSlotOff` for `> 37` up to
     `293` params while preserving `LcnfC0Rt.sizeof = 33,672` and `LcnfC0FullRt.sizeof = 33,688`), inline `2 * n + 1`
     scalar/fixnum fast paths, inline `m_rc` updates + cold `lcnf_dec_ref_cold`, `O(1)` self-tail `loop1` headers,
     once-cell globals extended to `65,536` slots via `SH-4` `globalSlotOff` (`0..4095` at `256..33016`,
     `globals_hi[0..61439]` at `35736..`, `globalSlotOff_of_{lt,ge}`), and `lcnf_apply_k` closure dispatchers; `lowerModuleHo` ([`Lower1.lean`](Lower1.lean),
     `LP-4`, topologically split around `lcnf_apply_k` in `SH-1`) lowers closure application to `O(1)` `callTable`
     dispatch (`applyTbl`) over per-arity saturation thunks and shared panic stubs, coinciding with `lowerModule` on
     closure-free modules (`lowerModuleHo_eq_lowerModule_of_no_closures`). **`RO-3`** (`42e883686`) adds `PROT_READ`-safe
     `incRefRo`/`decRefJRo` (zero stores on `m_rc = 0` in [`Lower.lean`](Lower.lean)), kernel-reducible
     `rodataOfString` (`m_rc = 0`, `tag = 249`), `rodataOfBigNat` (`m_rc = 0`, `tag = 250`), `classifyClosedCode`,
     and `lowerModuleRo`/`lowerModuleHoRo` in [`Lower1.lean`](Lower1.lean) with SLRO `LExpr.wpRo` /
     `lExprToTFlat_func_soundRo` ([`LExprSem.lean`](LExprSem.lean)), verified to dual-arch NX `byteSemRo` with `0`
     string startup allocs in [`RodataC0LcnfRo3Test.lean`](../../../LeanQbeTest/T/RodataC0LcnfRo3Test.lean).
     **`SH-1`** (`9b5e9e3f8`) adds total
     kernel-reducible `O(N log N)` [`Lower1Fast.lean`](Lower1Fast.lean) backed by `≤ std3` binary `LeanQbe.T.Trie`
     (`StrTrie`/`NatMap`, zero `panicCore` closure; `lowerModuleFast_eq`, `lowerModuleHoFast_eq`), table-aware
     `Driver.compileTFlatFnsWith`/`compileFnsWith`, and Wave A1 native x86-64 parity (`6/6` PASS + `LEAKCHECK ok` in
     [`SelfHostWaveA1Test.lean`](../../../LeanQbeTest/T/SelfHostWaveA1Test.lean)). **`SH-3`** (`1cbe62323`) adds
     table-driven `extPrimSpec?` / irreducible `runExtPrim` lowering in [`Lower.lean`](Lower.lean) for `Init`/`Std` and
     unboxed-`RealWorld` POSIX IO primitives, closing `6/6` formerly-blocked cross-module lowering targets and building
     `3/3` standalone IO ELF64 binaries (`lrat_check_lean`, `aiger_cec_lean`, `sh3_stress_lean`) with bit-exact CLI
     parity across `15` invocations vs. `leanc -O3` and `0` leaks ([`SelfHostWaveA3IoTest.lean`](../../../LeanQbeTest/T/SelfHostWaveA3IoTest.lean)).
     **`SH-4`** (`e966b2088`, + Audit R71/R70 hardening `4fa66efab`) assembles the `152`-fn pure-C0 `rtC0SelfHostMod`
     and compiles LeanQbe's full multi-frontend x86-64 compiler (`18,402` decls → `39,730` `TFlatFn`s across `28`
     ELF64 shards, `9,465` globals, `0` `libleanshared`/`libgmp`/`libm`) into standalone native ELF64 binary
     `leanqbe_selfhost_cli` (`26/26` bit-exact CLI parity + live execution + `0` leaks at `1.264×` wall-time vs.
     `leanc -O3` in [`SelfHostWaveB1CompilerTest.lean`](../../../LeanQbeTest/T/SelfHostWaveB1CompilerTest.lean)), with
     hardened host-shim bounds/NULL/tag checks ([`test_lcnf_io_shim_bounds.c`](../../../test/lcnf/test_lcnf_io_shim_bounds.c)).
   - **3-tier semantics, Perceus RC checker, & E2E bridges ([`Sem/`](Sem/), `66` `.lean` files, `77,945` LOC):**
     [`Sem/P.lean`](Sem/P.lean) (pure RC-erased `PWp` + resource `PRWp`), [`Sem/H.lean`](Sem/H.lean) / [`Sem/HPrim.lean`](Sem/HPrim.lean)
     (heap `HWp`, `HInv`, `ValRep`), decidable λRC ownership checker [`Sem/RcCheck.lean`](Sem/RcCheck.lean) +
     [`Sem/Perceus.lean`](Sem/Perceus.lean) (`perceus_sound{,_idx}` lifting `PModuleOk` → `HModuleOk`, and `perceus_sound_ho{,_idx}` for higher-order closures, with
     `HandlesRcSound` + `CallPreserve`; Audit R72 `67539039a` cut `11.49 MB` [`-84.5%`] pub `.olean` and `30 → 0` split-bombs across `Perceus1`, `LowerSoundMut*`, `Sound`, `SimpValue`), [`Sem/LowerSound0.lean`](Sem/LowerSound0.lean)–[`Sem/LowerSound4.lean`](Sem/LowerSound4.lean)
     (`lowerModule_moduleOk{,_idx}`, `lowerModule_semScc`; `LowerSound2{b..e}` public `.olean` cut `10.07 → 0.25 MB`, `-97.5%` in `d5597156b`, preserved at `65 KB`/`82 KB` for `2c`/`2d` under `SH-4`/`RO-3`), and [`Sem/E2E.lean`](Sem/E2E.lean) (`PEnc`, `encDeclSpec`,
     target-generic `lean_fn_compiled_{acyclic,loop,scc,acyclic_bigNat}`, and `F3` `lean_fn_compiled_exts_{rtFfi,c0RtFfi,c0RtFfi_scc}`),
     automated by `lcnf_sim` / `lcnf_res_sim` ([`Sem/Tactic.lean`](Sem/Tactic.lean)).
   - **Verified pure-C0 runtimes (`rtC0CoreMod`, `SH-3` `rtC0IoMod`, & `SH-4` `rtC0SelfHostMod`) & GMP-competitive `BigNum` ([`Runtime/`](Runtime/), `158` `.lean` files [`65,678` LOC] after Wave-0 `98b685f85` collapsed `99` `Runtime/Spec` micro-files & `L2eHelpers` [`-100` `.olean` modules, `-2,964` net LOC]; [`LcnfC0Full.lean`](LcnfC0Full.lean), [`LcnfC0Io.lean`](LcnfC0Io.lean)):**
     Closed `80`-function `rtC0CoreMod` (`0` externs, `exits = ["lcnf_panic"]`, `35/38` `Lower.rtCalls`, unified
     `33,688 B` `LcnfC0FullRt` slab, stack `≤ 328 B` on x86-64 / `≤ 272 B` on AArch64): `R0` ([`LcnfC0Rt.lean`](LcnfC0Rt.lean),
     `5` fns: 64-class freelist/bump `lcnf_alloc`, `lcnf_free_obj`, iterative worklist DFS `lcnf_dec_ref_cold` &
     `lcnf_mark_persistent`, `lcnf_clo_under`), `R1` ([`LcnfC0BigNum.lean`](LcnfC0BigNum.lean), `34` fns: `Nat`/`Int`
     `MPZ` with 4×-unrolled `bn_add`/`bn_sub`, inline `4×4` `mul4x4`, 4× `mul_1_u4`/`addmul_1_u4`, fused
     `bn_sqr_basecase`, zero-scratch Möller-Granlund `inv21` `bn_divmod`, and 63-bit Lehmer + Stein `bn_nat_gcd`),
     `R2` ([`LcnfC0Containers.lean`](LcnfC0Containers.lean) / [`lcnf_c0_containers.c`](c0/lcnf_c0_containers.c), `22`
     fns: COW `Array` & `ByteArray`), and `R2b` ([`LcnfC0Strings.lean`](LcnfC0Strings.lean) /
     [`lcnf_c0_strings.c`](c0/lcnf_c0_strings.c), `19` fns: UTF-8 `String`, `Char`, `String.Pos.Raw`,
     `lcnf_nat_to_str`), plus `15` zero-exit C0 FFI adapters (`ffiMod` → `95`-fn `rtC0WithFfiMod` in
     [`LcnfC0Ffi.lean`](LcnfC0Ffi.lean)). Alongside it (leaving `rtC0CoreMod` and `Claims/*` untouched),
     **`SH-3`** adds the `123`-function pure-C0 dynamic-heap IO runtime `rtC0IoMod` (`19` POSIX host externs;
     [`LcnfC0Io.lean`](LcnfC0Io.lean), [`Runtime/Io/Program.lean`](Runtime/Io/Program.lean),
     [`c0/lcnf_c0_rt.h`](c0/lcnf_c0_rt.h), [`c0/lcnf_c0_r0_dyn.c`](c0/lcnf_c0_r0_dyn.c), [`c0/lcnf_c0_sh3_ext.c`](c0/lcnf_c0_sh3_ext.c),
     [`c0/lcnf_c0_io_prim.c`](c0/lcnf_c0_io_prim.c), paired with POSIX host shim
     [`test/lcnf/lcnf_io_shim.c`](../../../test/lcnf/lcnf_io_shim.c)), and **`SH-4`** extends it to the `152`-function
     pure-C0 **`rtC0SelfHostMod`** (`rtC0IoMod` + `27`-fn IEEE-754 `Runtime.SoftFloat.softFloatMod` + `2`-fn
     `rtSh4Ext` in [`c0/lcnf_c0_sh3_ext.c`](c0/lcnf_c0_sh3_ext.c), covering `38/38` `Lower.rtCalls`, `31/31`
     `sh3RtCalls`, and `2/2` `sh4RtCalls` with `0` `libleanshared`/`libgmp`/`libm`). *(A stale docstring in
     `LcnfC0Full.lean` cites `25` R2b fns; live `rtR2bMod` has `19`.)*
2. **Standalone Verified Algorithmic & Crypto Kernels ([`X64/Kernels`](../../Claims/X64/Kernels.lean), [`Arm64/Kernels`](../../Claims/Arm64/Kernels.lean), [`NativeCurve25519Limbs`](../Amd64/Examples/NativeCurve25519Limbs.lean)):**
   Closed dual-arch Kraken assembly (`step1`, `∀ Host`) proofs for **ChaCha20** single-block
   permutation ([`ChaCha.lean`](../Examples/ChaCha.lean), RFC 8439 §2.3.2; `v4i32` SSE2 SIMD on
   x86-64, scalar GPRs on AArch64), **Curve25519** 256-bit limb arithmetic
   ([`Bignum.lean`](../Examples/Bignum.lean): `mul4x4`, `addMod25519`, `subMod25519` mod
   `p25519 = 2^255 - 19`), and **Union-Find** ([`UnionFind.lean`](../Examples/UnionFind.lean):
   `find`, `union`, `unionInline`), **plus** closed dual-arch host-free **`byteSem` (`stepB`)**
   `CodeImage` realizations (`curve25519Real`) for all three Curve25519 limb kernels
   ([`examples/native_limbs/`](../../../examples/native_limbs/README.md)).

---

## All Usage Modes

| Mode | Entrypoint / Macro / Script | Target / Runtime | Formal Guarantee |
| :--- | :--- | :--- | :--- |
| **1. First-order `LeanLCNF` E2E & `F3` FFI** | `lcnf_of_lean!`, `splice_lcnf_tflat{,_scc}!`, `lcnf_of_lean_with_exts!`, [`E2EDemos.lean`](E2EDemos.lean), [`Sem/E2E.lean`](Sem/E2E.lean) | Dual-arch `LinkedCert{,Scc}` (`step1`, `∀ Host`) + `rtC0CoreMod` (`80` fns) / `rtC0WithFfiMod` (`95` fns) | `lean_fn_compiled_{acyclic,loop,scc,acyclic_bigNat}` & `lean_fn_compiled_exts_*` (`≤ std3`, `0` hand-written Tier-H/T WP) |
| **2. `LcnfC0BigNum` & `FastInterp` `Pack64VM`** | [`LcnfC0BigNum.lean`](LcnfC0BigNum.lean), [`BigNumFiPrepass.lean`](../Examples/FastInterp/BigNumFiPrepass.lean) (`bignumFiOpt_verified6`), [`fastinterp_bench`](../FastInterp/BenchMain.lean) | Dual-arch Kraken Assembly (`rtC0CoreCert`), `FastInterp` (`LimbKernel` + `NatDivKernel`), [`GrindCheckers`](../Examples/GrindCheckers/README.md) `LFK1` | Full multi-limb functional specs + fuel-free `Pack64VM` `BignumFiPost` (`≤ std3`, `5/5` macro-kernels preserved; conditional on runtime `compile = .ok P` and `hFit < USize.size`) |
| **3. Standalone verified kernels & `byteSem` JIT** | [`X64/Kernels`](../../Claims/X64/Kernels.lean), [`Arm64/Kernels`](../../Claims/Arm64/Kernels.lean), `qbe_realize curve25519Unit` ([x64](../Amd64/Examples/NativeCurve25519Limbs.lean)/[arm64](../Arm64/Examples/NativeCurve25519Limbs.lean)), [`examples/native_limbs/`](../../../examples/native_limbs/README.md) | Dual-arch Kraken `step1` (`ChaCha20`, `Curve25519`, `UnionFind`) + dual-arch `byteSem` JIT / `.interp` / `.kernelOnly` (`Curve25519Limbs`) | `∀ Host` `step1` + `abiClean` host-free `byteSem` (`≤ std3`; `runExec` mints `1` obs axiom unless `.kernelOnly`) |
| **4. `PrintC`/`PrintCpp`, `SH-1`/`3`/`4` self-hosting, `RO-3`, & `lean -c` diff parity** | [`Lower1Fast.lean`](Lower1Fast.lean), [`LcnfC0Io.lean`](LcnfC0Io.lean), [`SelfHostWaveA1Test`](../../../LeanQbeTest/T/SelfHostWaveA1Test.lean), [`SelfHostWaveA3IoTest`](../../../LeanQbeTest/T/SelfHostWaveA3IoTest.lean), [`SelfHostWaveB1CompilerTest`](../../../LeanQbeTest/T/SelfHostWaveB1CompilerTest.lean), [`RodataC0LcnfRo3Test`](../../../LeanQbeTest/T/RodataC0LcnfRo3Test.lean), [`test/lcnf/run.sh`](../../../test/lcnf/run.sh), [`run_c0rt.sh`](../../../test/lcnf/run_c0rt.sh) | Native x86-64 (`rtC0CoreMod` Wave A1, `123`-fn `rtC0IoMod` Wave A3, `152`-fn `rtC0SelfHostMod` Wave B1 `leanqbe_selfhost_cli`), AArch64 (`qemu-aarch64`), `PrintCpp` ASan/UBSan vs. `leanc -O2`/`-O3` | `Lower1Fast` exact equivalence (`lowerModule{,Ho}Fast_eq`), `extraSlotOff`/`globalSlotOff` bounds, SLRO `lExprToTFlat_func_soundRo`, and `rtC0IoMod`/`rtC0SelfHostMod` `Fn.Wf`/acyclic/ABI/signature checks (`≤ std3`, in `scripts/headlines.d/lcnf.txt`); C99/C++20 emission, dynamic-heap IO/self-host runtime behavior, and higher-order/FBIP execution are differential-tested only |

### 1. Extracting & Proving First-Order Lean 4 Functions (`lcnf_of_lean!`, `E2EDemos`, `C0Extern`)

In [`E2EDemos.lean`](E2EDemos.lean) and [`LcnfE2EHeapNvTest.lean`](../../../LeanQbeTest/T/LcnfE2EHeapNvTest.lean),
first-order Lean functions extract via `lcnf_of_lean!`, splice kernel-checked `TFlatFn`s via
`splice_lcnf_tflat!` (acyclic/self-tail) or `splice_lcnf_tflat_scc!` + `lcnf_lower_thm!` (recursive
`.recBudgetSCC`), discharge Tier-P value (`PModuleOk{,Idx}`) and arena/worklist resource
(`PResOk{,Idx}`) goals by symbolic evaluation (`lcnf_sim`, `lcnf_res_sim`), and link against
pre-verified `rtC0CoreCert` / `rtC0CoreArm64Cert` (`O(#chunks)` kernel check, zero runtime
recompilation) via [`LcnfC0LinkKit.lean`](LcnfC0LinkKit.lean). Three-tier `F3` FFI
(`lcnf_of_lean_with_exts!` + `linkC0RtWithFfiCert` in [`LcnfC0ExternF3Common.lean`](../../../LeanQbeTest/T/LcnfC0ExternF3Common.lean))
additionally links zero-exit pure-C0 kernels (`weakenNoExit`) + `95`-fn `rtC0WithFfiMod`
(`passRt := true/false`, `c0Void := true`) with `@&` borrow-checked Lean callers. Hand-proved Tier-T
demos also cover [`LcnfC0RecDemo.lean`](LcnfC0RecDemo.lean), [`LcnfC0TreeDemo.lean`](LcnfC0TreeDemo.lean),
[`LcnfC0LoopDemo.lean`](LcnfC0LoopDemo.lean), [`LcnfC0ArrayDemo.lean`](LcnfC0ArrayDemo.lean), and
2-function mutual recursion in [`LcnfC0MutRecDemo.lean`](LcnfC0MutRecDemo.lean).

### 2. Verified `LcnfC0BigNum` Kernels & `FastInterp` `Pack64VM`

[`LcnfC0BigNum.lean`](LcnfC0BigNum.lean) (`rtR1Mod`, `34` acyclic C0 fns, zero `__uint128_t` /
`malloc`, caller-supplied `rt->scratch`) backs both `LeanLCNF` (`lcnf_nat_slow` ops `1..19`,
`lcnf_int_op` ops `1..16`) and standalone C0 consumers (`7` `bn_*` primitives linked into
[`GrindCheckers`](../Examples/GrindCheckers/README.md) `LFK1`). [`BigNumFiPrepass.lean`](../Examples/FastInterp/BigNumFiPrepass.lean)
wraps `rtC0CoreMod` into `81`-fn `bignumFiMod` with topological inlining (`bignumFiPlan` →
`bignumFiOptMod`), preserving all `5/5` [`FastInterp`](../FastInterp/README.md) `LimbKernel`
(opcode `128`) and `NatDivKernel` (opcode `129`, `bn_divmod`) recognitions across `compile`,
`slotAlloc`, and `fuse` ([`BigNumGmpP1Test.lean`](../../../LeanQbeTest/T/BigNumGmpP1Test.lean),
[`BigNumGmpP2Test.lean`](../../../LeanQbeTest/T/BigNumGmpP2Test.lean)):

```bash
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- fastinterp_bench
.lake/build/bin/fastinterp_bench self-test
.lake/build/bin/fastinterp_bench profile bignum
```

### 3. Standalone Verified Kernels & In-Lean `byteSem` Execution (`examples/native_limbs`)

`curve25519Unit` (`6` functions: `mul4x4`, `addMod25519`, `subMod25519`, and `*_limbs` `SizedBytes`
wrappers) is realized once per target via `qbe_realize` into one shared `CodeImage` in
[`Amd64/Examples/NativeCurve25519Limbs.lean`](../Amd64/Examples/NativeCurve25519Limbs.lean) and
[`Arm64/Examples/NativeCurve25519Limbs.lean`](../Arm64/Examples/NativeCurve25519Limbs.lean), runnable
via `LeanQbe.Attest.runExec` (`.auto` `W^X` JIT, `.interpOnly`, or `0`-axiom `.kernelOnly`):

```bash
(cd examples/native_limbs && lake build --wfail && lake lean Curve25519LimbsDemo.lean)
(cd examples/native_limbs && lake env lean -Dleanqbe.exec.policy=interp Curve25519LimbsDemo.lean)
```

### 4. `PrintC` / `PrintCpp` Emission & Differential Parity vs. `lean -c` (`test/lcnf/`)

[`PrintC.lean`](../PrintC.lean) + [`tqbe_rt.h`](../Runtime/tqbe_rt.h) and [`PrintCpp.lean`](../PrintCpp.lean)
emit wrapping-safe C99/C++20 for both `rtC0CoreMod` and lowered `LcModule`s (`LcnfC0*Test`,
`LcnfAudit`). [`test/lcnf/run.sh`](../../../test/lcnf/run.sh) and [`test/lcnf/run_c0rt.sh`](../../../test/lcnf/run_c0rt.sh)
extract [`Demo.lean`](Demo.lean) (`RBNode` FBIP, `mergeSort` closures, `dpll`, `6`-arg `ExprVM`) and
[`Coverage.lean`](Coverage.lean) (`String`/UTF-8, `BigNat`, `Array`/`ByteArray`, `Float`, `Int`,
`Int64`, `USize`, non-ASCII closure names) verbatim into `lean -c` (`leanc -O2`) and check bit-exact
output + `live == persistent` zero-leak parity across x86-64, AArch64 QEMU, `PrintCpp` ASan+UBSan,
`100,000`-iter `__int128` `lcnf_int_op` fuzzing, and the compiled `80`-fn `rt_c0_{x64,arm64}.o` lane:

```bash
timeout 1200 bash test/lcnf/run.sh
timeout 900  bash test/lcnf/run_c0rt.sh
```

---

## Proven Guarantees, TCB & Explicit Non-Claims

Every kernel theorem below uses only Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`, written `≤ std3`; `0` `sorry`, `0` custom axioms, `0` `unsafe`).

| Layer / Artifact | Level | Stack / Heap Bound | Headline Theorems & Entrypoints | What Is Proved |
| :--- | :---: | :---: | :--- | :--- |
| **Perceus RC, Phase-1 lowering, & `80`-fn C0 runtime** | **QBE** (`≤ std3`) | `33,688 B` `LcnfC0FullRt` | [`Core/Lcnf`](../../Claims/Core/Lcnf.lean) (`perceus_sound`, `lowerModule_moduleOk`, `rtC0CoreMod_moduleOk`), [`Runtime/Proofs/Full`](Runtime/Proofs/Full.lean) (`nv_full_*`), [`Runtime/Proofs/Ffi`](Runtime/Proofs/Ffi.lean) (`rtC0WithFfiMod_moduleOk`) | `RcCheck` refines `PModuleOk` → `HModuleOk` (`HandlesRcSound`, `CallPreserve`); Phase-1 lowering + `80`-fn `rtC0CoreMod` (`35/38` `rtCalls`, `0` ext) & `95`-fn `rtC0WithFfiMod` satisfy `ModuleOk` |
| **Dual-arch runtime (`80` / `95` fns) & composed E2E** | **Assembly** (`step1`, `∀ Host`) | `≤ 328 B` x86-64 / `≤ 272 B` Arm64 across all `80` / `95` fns | [`X64/LcnfRuntimeCore`](../../Claims/X64/LcnfRuntimeCore.lean), [`Arm64/LcnfRuntimeCore`](../../Claims/Arm64/LcnfRuntimeCore.lean) (`rtC0Core{,Arm64}_{all,alloc,nat_slow,nat_to_str}_fnSpec`, `lean_fn_compiled_{x64,arm64}`), [`LcnfC0FfiCertX64`](../Amd64/LcnfC0FfiCertX64.lean), [`LcnfC0FfiCertArm64`](../Arm64/LcnfC0FfiCertArm64.lean), [`Sem/E2E`](Sem/E2E.lean) (`lean_fn_compiled_{acyclic,loop,scc,acyclic_bigNat}`) | SysV / AAPCS64 `FnSpec` on any `Host` containing `cert.code` (`lcnf_panic` defined) for all `80` core + `15` FFI runtime fns and any lowered acyclic, loop, big-`Nat`, or `.recBudgetSCC` first-order `LcDecl` |
| **Dual-arch `5` E2E certs, `5` demos, & `F3` `C0Extern`** | **Assembly** (`step1`, `∀ Host` / `cert.host`) | `≤ 2,048 B` (`MutRec` `1,144 B`) | [`LcnfC0E2ECertX64`](../Amd64/LcnfC0E2ECertX64.lean), [`Arm64/LcnfRuntime`](../../Claims/Arm64/LcnfRuntime.lean) (`e2e{AddNat,FactAcc,ListSum,TreeSum,TreeSize}*_fnSpec`), [`X64/LcnfRuntime`](../../Claims/X64/LcnfRuntime.lean), [`LcnfC0MutRecDemoCertArm64`](../Arm64/LcnfC0MutRecDemoCertArm64.lean), [`LcnfC0ExternF3Test`](../../../LeanQbeTest/T/LcnfC0ExternF3Test.lean), [`LcnfC0ExternF3Arm64Test`](../../../LeanQbeTest/T/LcnfC0ExternF3Arm64Test.lean) | Arbitrary-host `FnSpec` for `5` extracted E2E fns + `97`-fn 3-tier `F3` `C0Extern` (`weakenNoExit`), plus `cert.host` `FnSpec`s and concrete runs for `RecDemo`, `TreeDemo`, `FactLoop`, `ArrayDemo` COW, & 2-fn `MutRecDemo` |
| **Heap-allocating zero-leak non-vacuity (`25/25 ≤ std3`)** | **Assembly** (`step1`) + **QBE** | `34,264 B` `nvEmptyMem` (`objs = [] → []`) | [`LcnfE2EHeapNvTest.lean`](../../../LeanQbeTest/T/LcnfE2EHeapNvTest.lean) (`decColdRel_ranked_nil`, `mkList_4_x64_run`, `mkTree_2_1_x64_run`, `arrFull_x64_run`, `baFull_x64_run`, `bigMul_2pow80_x64_run`, `listSum_compiled`) | Ranked exclusive `rc = 1#32` graphs cascade under `lcnf_dec_ref_cold` to **`objs' = []`** (`lcnfHeap [] = emp`); concrete x86-64 runs from empty heap allocate, fold, and Perceus-reclaim `List`, `NvTree`, `Array`, `ByteArray`, & `2^80` `MPZ` |
| **GMP-parity `BigNum` (`P1`/`P2`) & `Pack64VM`** | **QBE** (`≤ std3`) | Caller `rt->scratch` (`0` scratch in `divmod`) | [`Runtime/Proofs/BigNum`](Runtime/Proofs/BigNum.lean) (`bn_{add,sub,mul,mul_sqr,divmod,nat_gcd}_sound`), [`BigNumGmpP1Test`](../../../LeanQbeTest/T/BigNumGmpP1Test.lean), [`BigNumGmpP2Test`](../../../LeanQbeTest/T/BigNumGmpP2Test.lean), [`BigNumFiPrepass`](../Examples/FastInterp/BigNumFiPrepass.lean) (`bignumFiOpt_verified6`) | Exact multi-limb `Nat`/`Int` functional specs across 4× `add`/`sub`/`mul`, `mul4x4`, `sqr_basecase`, Möller-Granlund `inv21` `bn_divmod`, and Lehmer `bn_nat_gcd`, plus fuel-free `Pack64VM` soundness (conditional on runtime `compile = .ok P` & `hFit < USize.size`) |
| **Self-Hosting `SH-1`/`3`/`4` & `.rodata` `RO-3`** | **QBE** (`≤ std3`) + NX `byteSemRo` | `extra_hi[0..255]` (`≤ 293` params), `globals_hi[0..61439]` (`65,536` slots) / dynamic `mmap` heap | [`Lower1Fast`](Lower1Fast.lean) (`lowerModule{,Ho}Fast_eq`), [`Lower`](Lower.lean) (`extraSlotOff_of_{lt,ge}`, `globalSlotOff_of_{lt,ge}`), [`LExprSem`](LExprSem.lean) (`lExprToTFlat_func_soundRo`), [`LcnfC0Io`](LcnfC0Io.lean) (`rtC0{Io,SelfHost}Mod_{fns_wf,checkAcyclic,namesNodup,sysv_args_le_6,rtCalls_sigs_match}`), [`SelfHostWaveA1Test`](../../../LeanQbeTest/T/SelfHostWaveA1Test.lean), [`SelfHostWaveA3IoTest`](../../../LeanQbeTest/T/SelfHostWaveA3IoTest.lean), [`SelfHostWaveB1CompilerTest`](../../../LeanQbeTest/T/SelfHostWaveB1CompilerTest.lean), [`RodataC0LcnfRo3Test`](../../../LeanQbeTest/T/RodataC0LcnfRo3Test.lean) | Exact `O(N log N)` lowering equivalence to `Lower1`, `> 37`-param & `65,536`-global slot-offset bounds preserving `LcnfC0FullRt.sizeof = 33,688`, SLRO `m_rc = 0` `.rodata` lowering (`lExprToTFlat_func_soundRo`), and `123`-fn `rtC0IoMod` / `152`-fn `rtC0SelfHostMod` well-formedness/acyclicity/SysV-ABI/runtime-signature checks (`71` total `≤ std3` headlines in `scripts/headlines.d/lcnf.txt`); full `ModuleOk` functional proofs cover `80`-fn `rtC0CoreMod` / `95`-fn `rtC0WithFfiMod`, not `rtC0IoMod`/`rtC0SelfHostMod` or `runExtPrim` IO lowering yet |
| **Verified Kernels (`ChaCha20`, `Curve25519`, `UnionFind`)** | **Assembly** (`∀ Host` `step1` + `byteSem`) | `≤ 2,048 B` (`byteSem`) | [`X64/Kernels`](../../Claims/X64/Kernels.lean), [`Arm64/Kernels`](../../Claims/Arm64/Kernels.lean) (`chacha20Block_*_correct`, `rfc8439_vector_*_nonvacuous`, `{mul4x4,addMod25519,subMod25519}_*_correct`, `{find,union,unionInline}_*_correct`), [`NativeCurve25519Limbs`](../Amd64/Examples/NativeCurve25519Limbs.lean) ([Arm64](../Arm64/Examples/NativeCurve25519Limbs.lean)) | Dual-arch `∀ Host` `step1` correctness + concrete RFC 8439 / limb / UF witnesses, **plus** closed dual-arch host-free `byteSem` (`stepB`, `abiClean`) `CodeImage.Spec` & totality for `mul4x4_limbs`, `addMod25519_limbs`, and `subMod25519_limbs` |

### Trusted Computing Base & Explicit Non-Claims

- **Out-of-kernel `lcnf_of_lean!` extraction boundary:** `readLcModule` ([`BasicElab.lean`](BasicElab.lean)),
  `readLcModuleWithExts` ([`C0ExternElab.lean`](C0ExternElab.lean)), and `readLcModuleIR` ([`FromIRElab.lean`](FromIRElab.lean))
  run in `CoreM` outside Lean's kernel, translating `Lean.Compiler.LCNF.Decl .impure` (`impureExt`) or `Lean.IR.Decl`
  into kernel `LcModule` constants (`Basic.lean`) and dropping `persistent` `inc`/`dec` annotations. Formal proofs
  begin at the spliced `LcModule` + user `PEnc` / `HSpec` specification; equivalence to Lean's meta-level LCNF
  pipeline is validated empirically against `lean -c` in [`test/lcnf/run.sh`](../../../test/lcnf/run.sh).
- **Verified first-order fragment restrictions (`inFirstOrderFragment{,Exts}` at `HEAD`):**
  Although `Lower1.lowerModule` lowers full `LcModule`s (`Fn.Wf` proved in [`LcnfAudit.lean`](../../../LeanQbeTest/T/LcnfAudit.lean))
  and `RcCheck`/`Perceus` model `isShared`/`oset`/`reset`/`reuse`, **verified IR lowering**
  ([`Sem/LowerSound0.lean`](Sem/LowerSound0.lean)) explicitly excludes: (1) **higher-order closures & indirect calls**
  (`LcVal.pap`, `LcVal.ap`, `lcnf_apply_k`, `lcnf_clo_under`; `LP-4` proves Perceus RC soundness for
  closures via `perceus_sound_ho{,_idx}` but not `lowerModuleHo` closure lowering), (2) **FBIP in-place mutation & constructor recycling**
  (`reset`, `reuse`, `isShared`, `oset`, `uset`, `sset`, `setTag`, `del`), and (3) **non-`Nat` once-cells & `Float`
  externs** (`.lit (.str _)` and `0`-arg non-scalar closed constants are excluded, whereas big-`Nat` once-cells `≥ 2^63`
  **are** proved under `allowBigNat = true` via `OnceCellGlobalsOk` in [`LowerSound3aOnce.lean`](Sem/LowerSound3aOnce.lean);
  `3` float calls `lcnf_float_{bin,un,of_sci}` remain external to `rtC0CoreMod`; `inFirstOrder` caps functions at `≤ 37`
  params, `C0Extern.wf` caps C0 callees at `≤ 6` register args with `0` `lcnf_panic` exits before `weakenNoExit`, and
  `.recBudgetSCC` bounds finite recursion depth `D`).
- **Perceus `HandlesRcSound` (`≤`) vs. `decColdRel_ranked_nil` (`objs' = []`):** `RcCheck` verifies Lean's emitted RC
  annotations (not an RC insertion pass), and generic `perceus_sound` proves `HandlesRcSound` (`1 ≤ o.rc.toNat ≤
  extRefs + childRefs` — memory safety and frame preservation, not universal cycle/leak freedom). Exact empty-heap
  reclamation (`objs' = []`, `lcnfHeap [] = emp`) is proved for exclusive acyclic ranked object graphs via
  `decColdRel_ranked_nil` and instantiated on concrete `x86-64` runs in [`LcnfE2EHeapNvTest.lean`](../../../LeanQbeTest/T/LcnfE2EHeapNvTest.lean).
  *(Older notes in `LeanQbe-README.md` WIP, `Claims/*/LcnfRuntime*.lean`, and [`docs/details_and_claims.md`](../../../docs/details_and_claims.md)
  predate `ee0b31883` and mention `rt = 0#64` non-allocating runs only.)*
- **Kraken `step1` directives vs. `byteSem` (`stepB`) & host shims:** Because `rtC0CoreMod` exits via external
  `rtExitSyms = ["lcnf_panic"]`, all `LeanLCNF` runtime/E2E/demo/`F3` certificates (and `ChaCha20`/`UnionFind`) govern
  Kraken assembly directives (`step1`), not relocation-free `byteSem` `CodeImage`s (`stepB`), and `LcnfC0E2ECert*` /
  `LcnfC0FfiCert*` use `(hints := live)` (unlike offline-oracle `rtC0CoreCert`). Closed dual-arch `byteSem` (`stepB`)
  realizations cover the `6`-fn `Curve25519Limbs` unit (`runExec` mints `1` obs axiom unless `.kernelOnly`). Host C
  shims ([`lcnf_c0rt_shim.c`](../../../test/lcnf/lcnf_c0rt_shim.c), `lcnf_rt.c`), `PrintC`/`PrintCpp`, Extended C0
  syntax-to-IR elaboration, `Kraken.{X64,AArch64}`, and `XedSpec`/`ArmXmlSpec` remain trusted or unverified.
- **No side-channel or full-protocol security claims:** `ChaCha20` (1-block permutation), `Curve25519` limbs (`mul4x4`
  unreduced 512-bit, no X25519 scalar ladder), `UnionFind` (per-op triples), and `LcnfC0BigNum` prove functional I/O
  correctness only — **not** constant-time execution.

---

## Grounded Metrics, Benchmarks & Verification Commands

All timings below are empirical only (not formally proved), cited from committed pinned benchmarks
at `HEAD` (not re-run on this docs-only branch):

### 1. Verified `LeanLCNF → LeanQbe` (`rtC0CoreMod`) vs. `lean -c` (`clang 23 -O3`) (`ee0b31883`, [`lcnf_native_bench_report.md`](../../../docs/reports/lcnf_native_bench_report.md))

`6` verbatim first-order Lean 4 kernels ([`BenchKernels.lean`](../../../bench/lcnf/BenchKernels.lean)),
`7` kept interleaved single-core rounds on `AMD EPYC 7B13` (`6/6` exact 64-bit checksum parity, `0`
leaks across `5,570,526` dynamic allocations with `5,439,387` = **`97.6%`** served from `LcnfC0Rt`'s
O(1) size-class freelists):

| Workload | `Lean4` (`clang -O3`) `p25` | `LeanQbe-x64` `p25` | **`p25` Ratio (`Qbe / Lean4`)** | Matched `.text` (`Qbe / Lean4`) | Heap `allocs` (`reused`) |
| :--- | ---: | ---: | :---: | :---: | ---: |
| **`bignat_lucas`** (`2,000` steps × `200`, `~1,390`-bit `MPZ`) | `87.030 ms` | `49.981 ms` | **`0.574×`** (**`1.74×` faster**) | `1,616 / 1,435 B` (`1.126×`) | `767,728` (`99.99%`) |
| **`ast_eval`** (`depth = 16`, `131k`-node AST × `10`) | `18.049 ms` | `18.459 ms` | **`1.023×`** | `1,216 / 809 B` (`1.503×`) | `1,310,710` (`90.0%`) |
| **`byte_parser`** (`32,768` LEB128 packets × `20`) | `23.590 ms` | `35.681 ms` | `1.513×` | `3,112 / 2,571 B` (`1.210×`) | `1,310,722` (`100.0%`) |
| **`list_pipeline`** (`n = 40,000` × `10`, no FBIP reuse) | `11.334 ms` | `23.787 ms` | `2.099×` | `1,856 / 1,709 B` (`1.086×`) | `1,067,268` (`100.0%`) |
| **`array_stencil`** (`65,536` boxed `UInt64` × `16`) | `11.249 ms` | `24.245 ms` | `2.155×` | `1,856 / 2,002 B` (**`0.927×`**) | `1,114,098` (`100.0%`) |
| **`collatz_sweep`** (`800k` unboxed seeds, no `cmov`) | `91.531 ms` | `209.575 ms` | `2.290×` | `736 / 729 B` (`1.010×`) | `0` (`—`) |
| **Geomean / Whole-Object `.text`** | `244.391 ms` (sum) | `365.837 ms` (sum) | **`1.448×` `p25`** (`1.473×` med) | **`0.819×` whole `.o`** (`10,440 / 12,742 B`; `1.130×` matched GM) | **`5,570,526`** (`0` live exit; `rt_c0_x64.o` = **`20,131 B`**) |

- **Self-Hosting Wave A1 (`9b5e9e3f8`), Wave A3 (`1cbe62323`), & Wave B1 (`e966b2088`) native parity vs. `leanc -O3`:**
  - *Wave A1 (`SH-1`, [`SelfHostWaveA1Test.lean`](../../../LeanQbeTest/T/SelfHostWaveA1Test.lean)):*
    Compiles `6/6` cross-module Lean 4 kernels (`Dimacs.parseDimacs`, `LRAT.check`,
    `Cec.Seq.parseAiger19`, `Cec.Model.cecCheckWith`, `Rega.lowerFlatFn`, and `64`-/`96`-param
    spilling) with `rtC0CoreMod` (`80` pure-C0 fns, `0` `lcnf_rt.c` fns) to native x86-64:
    `6/6` bit-exact checksum parity + `LEAKCHECK ok`, running faster than `leanc -O3` on `cec`
    (`0.72×`) and `rega` (`0.85×`).
  - *Wave A3 (`SH-3`, [`SelfHostWaveA3IoTest.lean`](../../../LeanQbeTest/T/SelfHostWaveA3IoTest.lean)):*
    Closes `6/6` formerly-blocked cross-module lowering targets (`parseLRATProof`, `serializeElf64`,
    `lowerDirectives`, `ppTModule`, `lowerModule`, `Driver.compileFns` `6,893` decls) and builds
    `3/3` standalone IO ELF64 binaries (`lrat_check_lean`, `aiger_cec_lean`, `sh3_stress_lean`) on
    `123`-fn `rtC0IoMod` + `lcnf_io_shim.c`: bit-exact `stdout`/`stderr`/`--out`/exit-code parity
    across `15` CLI invocations vs. `leanc -O3` with `0` leaks (`> 64 MiB` multi-chunk `mmap`
    growth, `20,000`-deep dynamic DFS worklist doubling).
  - *Wave B1 (`SH-4`, [`SelfHostWaveB1CompilerTest.lean`](../../../LeanQbeTest/T/SelfHostWaveB1CompilerTest.lean), hardened in `4fa66efab`):*
    Compiles LeanQbe's full multi-frontend x86-64 compiler (`18,402` decls → `39,730` `TFlatFn`s
    across `28` ELF64 shards, `9,465` globals using `globals_hi`) on `152`-fn pure-C0
    `rtC0SelfHostMod` (`0` `libleanshared`/`libgmp`/`libm`) into standalone native ELF64 binary
    `leanqbe_selfhost_cli`: **`26/26`** bit-exact ELF64/ATT/C99/QBE-IL CLI parity vs. `leanc -O3` +
    live execution of emitted LRAT/Kissat/C0 ELF64 objects + `0` leaks at **`1.264×`** wall-time vs.
    `leanc -O3`.

### 2. `LcnfC0BigNum` vs. GMP 6.3.0 (`ea9134388`, `baa9375fb`) & Dual-Arch Kernel Census (`6f898710a`, `37596ed12`)

- **Pinned 13-round x86-64 `LcnfC0BigNum` vs. `libgmp.so.10` (`29/29` bit-exact limb parity):**
  - `bn_divmod` (`8/4..128/64` limbs, Möller-Granlund `inv21`): **`1.02×–1.34×` GMP** (`30.2×–118.1×` speedup over shift-subtract).
  - `bn_nat_gcd` (`n = 4..64` limbs, 63-bit Lehmer + Stein): **`1.25×–2.18×` GMP** (`93.8×–3,579.2×` speedup).
  - `bn_mul` (`n = 4..64` limbs, inline `mul4x4` + 4× `mul_1`/`addmul_1`): **`1.09×–1.90×` GMP**; `bn_sqr_basecase`: **`1.10×–1.67×` GMP** (`sqr_32` `1.27×`, `sqr_64` `1.38×`); 4× `bn_add` / `bn_sub`: **`1.12×–1.65×` GMP**.
- **8-suite dual-arch `.text` & 3-lane runtime ([`T/README.md`](../README.md), [`FastInterp/README.md`](../FastInterp/README.md)):**
  `BigNum` (`38` matched fns) compiles to **`0.547×`** x64 `.text` (`17,337 / 31,690 B`) and
  **`0.796×`** AArch64 `.text` (`18,096 / 22,740 B`) vs. `clang -O3`, running at **`1.014×`** x64
  native (`13.329×` in verified `FastInterp Pack64VM` with `5` `LimbKernel`s); `UnionFind` (`3` fns)
  compiles to **`0.517×`** / **`0.579×`** `.text` and runs at **`0.994×`** x64 native vs. `clang -O3`.

### 3. Verification Commands

```bash
# 1. Build Core, X64, and Arm64 LCNF + Kernels Claims/ hubs (inline #guard_msgs axiom checks)
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- \
  LeanQbe.Claims.Core.Lcnf \
  LeanQbe.Claims.X64.LcnfRuntimeCore LeanQbe.Claims.X64.LcnfRuntime LeanQbe.Claims.X64.Kernels \
  LeanQbe.Claims.Arm64.LcnfRuntimeCore LeanQbe.Claims.Arm64.LcnfRuntime LeanQbe.Claims.Arm64.Kernels

# 2. Build zero-leak heap NV (25/25 <= std3), GMP P1/P2 BigNum, F3 C0Extern, P1-03, & Curve25519 byteSem
scripts/build_bounded.sh -j 2 -m 18G -t 1200 -- \
  LeanQbeTest.T.LcnfE2EHeapNvTest LeanQbeTest.T.BigNumGmpP1Test LeanQbeTest.T.BigNumGmpP2Test \
  LeanQbeTest.T.LcnfC0ExternF3Test LeanQbeTest.T.LcnfC0ExternF3Arm64Test \
  LeanQbeTest.T.LcnfP103CoverageTest LeanQbeTest.T.LcnfAudit \
  LeanQbe.T.Amd64.Examples.NativeCurve25519Limbs LeanQbe.T.Arm64.Examples.NativeCurve25519Limbs

# 3. Run pinned 6-workload native LeanLCNF vs. Lean 4 (clang -O3) benchmark (use --quick for ~25s smoke)
bash bench/lcnf/run_lcnf_vs_lean_bench.sh --rounds 7
```

---

## Layout & Further Reading

| Path | Contents |
| :--- | :--- |
| [`LeanQbe/T/LeanLCNF/`](.) (`41` root `.lean`, `22,959` LOC; [`c0/`](c0/) `6` `.c`, `2,504` LOC) | `Basic{,Elab}`, `FromIRElab`, `LExprSem`, `Lower{,1,1Fast}`, `C0Extern{,Elab}`, `LcnfC0{Rt,BigNum,Containers,Strings,Full,FullFlat,Ffi,Io,LinkKit,CertCommon}`, `E2EDemos`, `LcnfC0{,Rec,Tree,Loop,Array,MutRec}Demo*`, `Demo`, `Coverage`, `Hub` |
| [`Sem/`](Sem/) (`66` `.lean`, `77,945` LOC) & [`Runtime/`](Runtime/) (`158` `.lean`, `65,678` LOC) | `Sem`: `P*`, `H*`, `ValRep`, `RcCheck`, `Perceus*`, `LowerSound*`, `Tactic`, `E2E`; `Runtime`: [`Ref/`](Runtime/Ref/) (`1`), [`Io/`](Runtime/Io/) (`1`), `SoftFloat/` (`4`), [`Spec/`](Runtime/Spec/) (`8` consolidated specs), [`Proofs/`](Runtime/Proofs/) (`143`, `framecalc.check true`, `0` `maxHeartbeats`) |
| `Amd64/Lcnf*` (`24` `.lean`, `2,441` LOC) & `Arm64/Lcnf*` (`24` `.lean`, `2,506` LOC) | Sharded static-oracle [`LcnfC0FullCertX64`](../Amd64/LcnfC0FullCertX64.lean) / [`Arm64`](../Arm64/LcnfC0FullCertArm64.lean), `LcnfC0FfiCert*`, `LcnfC0E2ECert*`, and `5` dual-arch `LcnfC0*DemoCert*` modules |
| [`X64/Kernels`](../../Claims/X64/Kernels.lean), [`Arm64/Kernels`](../../Claims/Arm64/Kernels.lean), & listed `Examples/` kernels (`15` `.lean`, `2,724` LOC) | Dual-arch [`ChaCha`](../Examples/ChaCha.lean), [`Bignum`](../Examples/Bignum.lean) (`Curve25519`), [`UnionFind`](../Examples/UnionFind.lean), `NativeCurve25519Limbs`, [`WorkloadsAuditX64`](../../../LeanQbeTest/T/WorkloadsAuditX64.lean) / [`Arm64`](../../../LeanQbeTest/T/WorkloadsAuditArm64.lean), and [`examples/native_limbs/`](../../../examples/native_limbs/README.md) |
| `LeanQbeTest/T/*Lcnf*` (`54` `.lean`, `19,639` LOC; plus `BigNumGmpP{1,2}Test`, `SelfHostWaveA{1,3Io}*`, `SelfHostWaveB1Compiler*`, & `RodataC0LcnfRo3*`), [`test/lcnf/`](../../../test/lcnf/) (`14`), [`bench/lcnf/`](../../../bench/lcnf/) (`4`) | [`LcnfE2EHeapNvTest`](../../../LeanQbeTest/T/LcnfE2EHeapNvTest.lean), `BigNumGmpP{1,2}Test`, `LcnfC0ExternF3*`, `LcnfP103CoverageTest`, [`SelfHostWaveA1Test`](../../../LeanQbeTest/T/SelfHostWaveA1Test.lean), [`SelfHostWaveA3IoTest`](../../../LeanQbeTest/T/SelfHostWaveA3IoTest.lean), [`SelfHostWaveB1CompilerTest`](../../../LeanQbeTest/T/SelfHostWaveB1CompilerTest.lean), [`RodataC0LcnfRo3Test`](../../../LeanQbeTest/T/RodataC0LcnfRo3Test.lean), `run.sh` / `run_c0rt.sh` `lean -c` parity suite, `lcnf_io_shim.c`, `test_lcnf_io_shim_bounds.c`, and `run_lcnf_vs_lean_bench.sh` |

**Further reading:** [LeanQbe-README.md](../../../LeanQbe-README.md) · [LeanQbe/T/README.md](../README.md) ·
[Frontend/C0/README.md](../Frontend/C0/README.md) · [FastInterp/README.md](../FastInterp/README.md) ·
[Wasm/README.md](../Wasm/README.md) · [GrindCheckers/README.md](../Examples/GrindCheckers/README.md) ·
[lcnf_native_bench_report.md](../../../docs/reports/lcnf_native_bench_report.md) ·
[docs/details_and_claims.md](../../../docs/details_and_claims.md) · [docs/benchmark_provenance.md](../../../docs/benchmark_provenance.md) ·
`docs/claims.d/` ([lcnf](../../../docs/claims.d/lcnf.json), [kernels](../../../docs/claims.d/kernels.json)).
