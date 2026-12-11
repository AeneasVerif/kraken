# Extended C0 Frontend & `FrameCalc` Separation-Logic Automation

Most large verified programs in LeanQbe are written in **Extended C0** ([`C0.lean`](../C0.lean)) —
a C99-inspired imperative subset embedded directly in Lean 4 — and proved sound against mathematical
specifications using **`FrameCalc`** ([`FrameCalc.lean`](../../Logic/FrameCalc.lean)), a
`SymM`/`GrindTacticM` separation-logic framing, repacking, and symbolic weakest-precondition
(`Func.wp`) tactic engine.

- **Extended C0 pipeline ([`LeanQbe/T/Frontend/C0/`](.)):** [`Syntax.lean`](Syntax.lean) →
  [`Lexer.lean`](Lexer.lean) (macros, `#if`/`#ifdef`, scoped `#include`, `#pragma c0_*`) →
  [`Parser.lean`](Parser.lean) → [`Layout.lean`](Layout.lean) (SysV LP64 structs, unions, LSB-first
  bitfields, fixed arrays, trailing `T arr[]`, `sizeof`/`offsetof`/`_Static_assert`) →
  [`LowerBase.lean`](LowerBase.lean) / [`Lower.lean`](Lower.lean) / [`LowerSwitch.lean`](LowerSwitch.lean)
  (shape-stable SSA/join-point lowering, OPT-12 balanced `.ult` switch bisection for `K ≥ 8` cases,
  inline `static const` tables (`RO-3` arbitrary-length `.rodata` tables via `(rodata := true)` +
  [`RodataModule.lean`](RodataModule.lean)), `.memOnly` local struct & fixed-size array lowering
  onto `Expr.stackalloc` (`SA-2`, `f8b14fdd7`, [`CompileSound.lean`](CompileSound.lean)),
  multi-return tuples `C0_RET2..4`/`C0_TIE2..4`, and wrapping
  intrinsics matching [`c0.h`](c0.h)) → [`Elab.lean`](Elab.lean) (direct PHOAS `LeanQbe.T.Fn`
  elaboration) or [`ToFlat.lean`](ToFlat.lean) (scope-checked `TFlatFn`). The elaborated SSA IR
  also emits wrapping-safe pure C99 via [`PrintC.lean`](../../PrintC.lean) +
  [`tqbe_rt.h`](../../Runtime/tqbe_rt.h) (and C++20 via [`PrintCpp.lean`](../../PrintCpp.lean)).
- **C++0 frontend ([`Cpp/`](Cpp/), `29` `.lean` files, `32,560` LOC):** A small C++0 subset
  (`Syntax`, `Lexer`, `Parser`, `Mangle`, `ConstRef`, `ClassRaii`, `ClassRaiiLower`, `EmitC0`,
  `ElabCore`, [`CoreElab.lean`](Cpp/CoreElab.lean), plus templates / monomorphization, move
  semantics, lambdas, and function pointers) exposing `cpp0_core_{header,decl,record_bytes,decl_and_record_bytes}!`
  and `#cpp0_core_desugar`, desugaring namespaces, `const` references, and value/RAII classes into
  Extended C0 (taking its formal meaning from the elaborated SSA IR, just like Extended C0). Tier-2
  objects ([`Obj/Hierarchy.lean`](Cpp/Obj/Hierarchy.lean), [`Obj/VTable.lean`](Cpp/Obj/VTable.lean),
  [`Obj/ObjLower.lean`](Cpp/Obj/ObjLower.lean)) add `virtual` / `override` / `final` / pure `= 0`
  methods, virtual destructors, and `cpp0::is_a` / `cpp0::dyn_cast`, with slot-indexed `vthunkName`
  (`<Sub>__<k>__<slotKey>__vthunk`) and fail-closed `topoSortFnDefs` rejecting duplicate function
  definitions (Audit R67 P1-1, `9afb0766e`), lowering vtables and function pointers / lambdas
  ([`FnPtrLower.lean`](Cpp/FnPtrLower.lean), [`LambdaDesugar.lean`](Cpp/LambdaDesugar.lean)) to C0
  `call_table` (`CO-2` + `CPP-LAM-1`, [`CppVirtualBoringTest`](../../../../LeanQbeTest/T/CppVirtualBoringTest.lean))
  and lowering `.memOnly` ctors, dtors, copy/move, polymorphic stack objects, 1D RAII arrays, and
  dangling-reference checks onto `Expr.stackalloc` (`SA-2`, `f8b14fdd7`,
  [`StackallocC0Sa2Test`](../../../../LeanQbeTest/T/StackallocC0Sa2Test.lean)),
  and verifying a 4-subsystem polymorphic dispatch demo down to closed dual-arch x86-64 and AArch64
  `byteSem` (`CO-3` Wave-2 finale, `9afb0766e`: [`BoringSslDispatchDemoTest`](../../../../LeanQbeTest/T/BoringSslDispatchDemoTest.lean),
  [`BoringSslDispatchDemoX64Test`](../../../../LeanQbeTest/T/BoringSslDispatchDemoX64Test.lean),
  [`BoringSslDispatchDemoArm64Test`](../../../../LeanQbeTest/T/BoringSslDispatchDemoArm64Test.lean),
  deduplicated via `BoringSslDispatchDemoCommon` `-4,055` net LOC in `21751a3b8`).
- **Sibling Rust MIR frontends ([`../MiniRust/`](../MiniRust/), `8` `.lean` files, `9,182` LOC; [`../MiniRustSpec/`](../MiniRustSpec/), `44` `.lean` files, `30,284` LOC; shared [`../PhoasKit.lean`](../PhoasKit.lean)):**
  `MiniRust` ([`CompileSound.lean`](../MiniRust/CompileSound.lean)) proves demonic refinement
  (`compileFunc_sound`, `compileProgram_sound`) for a Rust MIR subset with stack-allocated `&mut`
  borrowing, enums, and bounds-checked indexing down to closed dual-arch x86-64/AArch64 `byteSem`
  ([X64 NativeMiniRust](../../Amd64/Examples/NativeMiniRust.lean),
  [Arm64 NativeMiniRust](../../Arm64/Examples/NativeMiniRust.lean)). Alongside it, **`MiniRustSpec`**
  (`c991fa736`) embeds **`22` verbatim AeneasBelt** `Specr` + `MiniRust` operational TCB modules in
  [`../MiniRustSpec/Upstream/All.lean`](../MiniRustSpec/Upstream/All.lean), proves exact
  bidirectional operational equivalence (`aeneasCallWp_iff_regFuncWp` in
  [`BasicMemBridge.lean`](../MiniRustSpec/BasicMemBridge.lean)) and whole-program
  `Specr.SafeStepsIO` / `MiniRust.Machine.SafeProgram` compiler soundness
  (`safeStepsIO_of_aeneasCallWp_u64_bin`, `safeProgram_of_aeneasCallWp_u64_bin` in
  [`AeneasProgramBridge.lean`](../MiniRustSpec/AeneasProgramBridge.lean); `compileFunc_sound_aeneas`,
  `compileFunc_sound_safeStepsIO_u64_bin` in [`BasicMemBridge.lean`](../MiniRustSpec/BasicMemBridge.lean)),
  and realizes both `mrSpecGcdFn` and the verbatim 7-local Charon `aeneasGcdFn` symmetrically to
  closed x86-64 and AArch64 `byteSem` ([X64 NativeMiniRustSpec](../../Amd64/Examples/NativeMiniRustSpec.lean),
  [Arm64 NativeMiniRustSpec](../../Arm64/Examples/NativeMiniRustSpec.lean); Waves 1–5 landed
  [`PhoasKit`](../PhoasKit.lean), [`StepKit`](../MiniRustSpec/StepKit.lean),
  [`ScalarLangKit`](../MiniRustSpec/ScalarLangKit.lean), `WPLemmas`-free
  [`RegSem`](../MiniRustSpec/RegSem.lean), `CompileSound.olean 823 -> 10 KB`, `Examples.olean -94.3%`,
  and `99/99` [`minirust.txt`](../../../../scripts/headlines.d/minirust.txt) `<= std3` headlines).
- **`FrameCalc` engine ([`FrameCalc/`](../../Logic/FrameCalc/), [`FrameCalcExt/`](../../Logic/FrameCalcExt/)):**
  Runs AC heap framing (`framecalc`/`fframe`), record/array/byte slicing with automatic repacking,
  and symbolic C0 `wp` stepping (`fstep`/`fsteps`/`fsteps_nogrp`/`fcall`/`fcall!`/`fcall_tbl`) inside a single
  persistent `sym =>` Grind E-graph and `Sym` hash-consing table. Paired with
  [`RecordBytesElab.lean`](RecordBytesElab.lean) (`c0_record_bytes!`), [`TailrecLoop.lean`](../../Logic/TailrecLoop.lean)
  (`floop`/`floop_tailrec`), [`WnfTactics.lean`](../../Logic/FrameCalc/WnfTactics.lean) (`wnf`),
  [`C0Switch.lean`](../../Logic/C0Switch.lean) (`c0_switch_dispatch`), [`C0Grind.lean`](../../Logic/C0Grind.lean)
  (`c0_grind`/`c0_bv_bit_grind`), and [`FrameCalcExt/`](../../Logic/FrameCalcExt/) (`c0_subexpr`,
  `fwhile`/`fjoin`, `flist`), it scales to 144-field structs and 41-array bundles under Lean's
  default `maxHeartbeats` (`200,000`) with `≤ std3` axioms.

---

## All Ways to Use It

| Mode | Entrypoint / Macro / Script | Target / Runtime | Formal Guarantee |
| :--- | :--- | :--- | :--- |
| **1. Define C0 modules & struct views in Lean** | `c0_header!`, `c0_decl!`, `c0_file!`, `c0_record_bytes!`, `c0_header_record_bytes!`, `c0_rodata_blob!`, `ProjectElab` | Kernel `LeanQbe.T.Fn`/`Module` + bijective `S.At`/`@[fc_bytes]` | `Func.Wf` (`emitWf := true`/`c0_wf_of_reify`/`TFlatFn.toFn_wf`), exact `S.toBytes`/`S.fromBytes` bijection (`≤ std3`); C0 syntax-to-IR meaning is unproved |
| **2. Emit UBSan-clean C99 (`PrintC` + `c0.h`)** | [`PrintC.lean`](../../PrintC.lean) (`ppModule`, `ppTModule`, `ppHeader`), `leanqbe --emit=c99\|h`, [`test/c0/run.sh`](../../../../test/c0/run.sh), [`run_fuzz_ubsan.sh`](../../../../test/c0/run_fuzz_ubsan.sh), [`build_c0_direct.sh`](../../../../bench/kissat/build_c0_direct.sh) | Host `gcc`/`clang -O3` + strict UBSan/ASan (`tqbe_rt.h` or `c0.h`) | **Unverified** (differential fuzzing, sanitizer auditing, & `clang -O3` baselines only) |
| **3. Compile to x86-64 / AArch64 / `FastInterp` / `runExec`** | `leanqbe`, `leanqbe-arm64`, [`leanqbe_run.py`](../../../../tools/leanqbe_run/README.md), `linked_seg_cert!`, `qbe_realize` → [`runExec`](../../Native/ExecConfig.lean), [`fastinterp_bench`](../../FastInterp/BenchMain.lean) | Linux x86-64 / AArch64 (`.s`, `AsmV2` ELF64 `.o`, `byteSem` JIT), `Pack64VM`, `.kernelOnly` | Verified IR → Kraken Assembly (`FnSpec`, `∀ Host`), `byteSem` `Realization`, or fuel-free `Pack64VM` (`≤ std3`; `runExec` mints 1 obs axiom unless `.kernelOnly`) |
| **4. Prove `ModuleOk` WP specs with `FrameCalc`** | `sym => fsteps`, `fsteps_nogrp`, `framecalc`, `fcall`/`fcall!`, `floop`, `wnf`, `c0_switch_dispatch`, `c0_grind`, `FrameCalcExt` | Lean 4 kernel (`Func.wp`, `ModuleOk`, `set_option framecalc.check true`) | Every tactic emits a kernel-checked term (`≤ std3`, `0` `sorry`, `0` `native_decide`/`bv_decide`); `R7` enforces per-step `framecalc.check true` |
| **5. Standalone C0 walkthroughs** | [`examples/regex_c0/`](../../../../examples/regex_c0/README.md), [`examples/poly_denote/`](../../../../examples/poly_denote/README.md) | Native JIT (`qbe_realize`), `.interp`, `.kernelOnly`, C99 diff | End-to-end `ModuleOk` + `QbeUnit` + `NativeProc` soundness against `RE.lang` / `CommRing` (`≤ std3`; `regex_c0!`/`poly_c0!` mint 1 obs axiom; `poly_c0` uses `0`) |

### 1. Defining Verified C0 Modules & Struct Views in Lean

[`Elab.lean`](Elab.lean), [`RecordBytesElab.lean`](RecordBytesElab.lean), [`BlobElab.lean`](BlobElab.lean),
[`LayoutElab.lean`](LayoutElab.lean), and [`ProjectElab.lean`](ProjectElab.lean) expose the command surface:

- **Headers, modules, & diagnostics:** `c0_header! "my.h" "..."` registers headers for `#include`.
  `c0_decl! [(opts)] [pfx] "..."` and `c0_file! [(opts)] [pfx] "path.c0"` elaborate acyclic,
  callees-first C0 into `<fn>_body : Func as rs`, `<fn> : Fn`, optional `<fn>_wf`, `<pfx>_fns`, and
  `<pfx>_module`, with options `(wf, prune_inline, flattenElseIf, balancedSwitch, cyclic, rodata)`
  (default `balancedSwitch := true`; `cyclic := true` admits mutually recursive modules whose cycles
  go through bounded `call_table`s, checked by `LinkRec.checkCyclic`; `rodata := true` enables
  `RO-3` arbitrary-length `static const` byte/word/bool `.rodata` tables with `&tbl`/`&tbl[i]`,
  array-to-pointer decay, `sizeof`, and compile-time read-only write rejection). Bounded indirect
  calls use C0 `call_table` declarations and call sites, lowered to IR `Expr.callTable` and stepped
  in proofs with `fcall_tbl` (`CO-1`, [`C0CallTableTest`](../../../../LeanQbeTest/T/C0CallTableTest.lean)).
  Local fixed-size arrays and `.memOnly` local structs/RAII objects lower onto lexically scoped
  `Expr.stackalloc` (`SA-2`, [`CompileSound.lean`](CompileSound.lean),
  [`StackallocC0Sa2Test`](../../../../LeanQbeTest/T/StackallocC0Sa2Test.lean)). `c0_export_consts!` exports `enum`/`#define` constants; `#c0_shape`
  prints join/loop parameter shapes; `#c0_audit` prints `#pragma c0_upstream`/`@fidelity`/loop-bound
  audits. Large suites (`Kissat`, `Cec`, `Bitblast`, `Arisca`) wrap `ProjectElab.elabProjectC0` in
  thin `*/Src/HeaderElab.lean` shims (`kissat_c0!`, `cec_c0!`, `bv_c0!`, `arisca_c0!`) so `Src/`
  stays `FlatLemmas`-free.
- **Bijective byte views & `.rodata` tables:** `c0_record_bytes!`, `c0_header_record_bytes!`, and
  `c0_decl_and_record_bytes!` generate `structure S` (scalars, `f64` as `BitVec 64`, nested
  structs/unions, `C0Arr Elem N`, packed bitfield slots `_bf_<off>`, explicit `_pad<k>`), `S.sizeof`,
  canonical `@[reducible] S.At`, balanced-tree `S.toBytes`/`S.fromBytes`, `S.of_region{_frame}`, and
  `@[fc_bytes]` slice/update rules (native `{ s with ... }` for `≤ 8` slots; compact 2-arg
  `S.set_<path>` for `> 8` slots, avoiding `O(N·K²)` blowups on 144-field headers; legacy cell-level
  footprints live in `c0_layout_lemmas!`/`c0_decl_and_layout!`). Large constant tables use
  `c0_rodata_blob! [(ty := u8|u16|u32|u64)] Name <hex|ByteArray>` (`O(1)` `.olean` length/read
  lemmas), small inline `static const T tbl[N]` (`total_bits ≤ 64` or `N ≤ 16`) lowers without
  global memory via [`ConstTableElab.lean`](ConstTableElab.lean), and `(rodata := true)` (`RO-3`,
  `42e883686`) lowers arbitrary-length `static const` byte/word/bool tables into `LModule.rodata` /
  `Expr.roAddr` via [`RodataModule.lean`](RodataModule.lean) (`RoDataImage.toRodataDef`, dual-arch
  NX `byteSemRo` verified in [`RodataC0LcnfRo3Test`](../../../../LeanQbeTest/T/RodataC0LcnfRo3Test.lean)).

### 2. Emitting UBSan-Clean C99 (`PrintC` + `c0.h`) & Differential Fuzzing

[`PrintC.lean`](../../PrintC.lean) prints any PHOAS `LeanQbe.T` `Fn`/`Module` (`ppFn`, `ppModule`,
`ppTModule`, `ppHeader`, `ppTHeader`) to standalone C99 + `extern "C"` headers using
[`tqbe_rt.h`](../../Runtime/tqbe_rt.h) with unsigned wrapping and `memcpy` bit-casts so emitted C99
passes `-Wall -Wextra -Werror -Wpedantic -fsanitize=undefined,address,signed-integer-overflow,shift -fno-sanitize-recover=all`
**without** `-fwrapv` or `-fno-strict-aliasing`. Separately, raw C0 sources compile directly against
[`c0.h`](c0.h) (`bench/kissat/build_c0_direct.sh`, [`C0_DIRECT.md`](../../../../bench/kissat/C0_DIRECT.md))
for `clang -O3` speed baselines and sanitizer checks:

```bash
# Emit wrapping-safe C99 + header via leanqbe CLI
.lake/build/bin/leanqbe --emit=c99 --header /tmp/uf.h -o /tmp/uf.c uf_bench
# Layout parity, D2 C++20/C99 diff, PrintC strict-UBSan, 111 probes (+ C0_STRICT_UB=1), & fuzzer
bash test/c0/run.sh && C0_STRICT_UB=1 bash test/c0/run.sh && bash test/c/run.sh
bash test/c0/run_fuzz_ubsan.sh
```

### 3. Compiling C0 to x86-64, AArch64, `FastInterp`, or `runExec`

Elaborated C0 modules plug directly into the verified [`LeanQbe.T`](../../README.md) compiler,
vendor-table `AsmV2` ELF64 emitters, `runExec` (`byteSem` JIT / `.interpOnly` / `.kernelOnly`), and
fuel-free `FastInterp` `Pack64VM` (`fastinterp_bench`):

```bash
# Compile standalone .c0 to x86-64/AArch64 asm or AsmV2 ELF64 .o, or run scalar .c0 in InterpVM
python3 -B tools/leanqbe_run/leanqbe_run.py compile --arch x64   --format asm examples/regex_c0/c/rxm.c0
python3 -B tools/leanqbe_run/leanqbe_run.py compile --arch arm64 --format elf \
  examples/regex_c0/c/rxm.c0 -o /tmp/rxm_arm64.o
.lake/build/bin/fastinterp_bench kissat --work-mib 4 --check-model input.cnf
```

### 4. Proving `ModuleOk` WP Specs with `FrameCalc`

Standard C0 proof files (`Proofs/<Sub>/<fn>.lean`) import `LeanQbe.T.Logic.FrameCalc`, `Std.C0`, and
`C0Stepper`, enable `open scoped LeanQbe.T.FC` and `set_option framecalc.check true`, abstract direct
callees via `(hCallee : Γ.Has "g" gSpec)`, and step inside one persistent `sym =>` session:

- **Stepping & framing:** `sym => fsteps` (straight-line ops/loads/stores/small branches),
  `fsteps_nogrp` (stops before `Expr.group`), `framecalc`/`fframe` (`using h`, `[r, → r, ← r, -r]`),
  `fcall`/`fcall!`, `fc_unfold`, `fold_pk`, `fcarve` (Kissat `ArrSet`), and `kframe`
  ([`KStep.lean`](../../Logic/FrameCalc/KStep.lean)) for Kraken assembly proofs.
- **Control flow & word/bit automation:** `floop`/`floop_tailrec` ([`TailrecLoop.lean`](../../Logic/TailrecLoop.lean)),
  `c0_switch_dispatch` ([`C0Switch.lean`](../../Logic/C0Switch.lean), `O(K)` OPT-12 `.ult` switch
  dispatch), `wnf` ([`WnfTactics.lean`](../../Logic/FrameCalc/WnfTactics.lean), interval + bounded
  `grind` word normal form), `c0_grind`/`c0_bv_bit_grind` ([`C0Grind.lean`](../../Logic/C0Grind.lean),
  spatial-pruning `grind` + kernel bitfield automation), and precompiled `FrameCalcExt` tactics
  (`c0_subexpr`/`fsplit_wp` in [`SubExpr.lean`](../../Logic/FrameCalcExt/SubExpr.lean),
  `fwhile`/`fwhile_break`/`fjoin*` in [`LoopTactic.lean`](../../Logic/FrameCalcExt/LoopTactic.lean),
  `flist` in [`ListSimp.lean`](../../Logic/FrameCalcExt/ListSimp.lean)).

```bash
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- LeanQbeTest.T.C0LogicAudit \
  LeanQbeTest.T.C0GrindTest LeanQbeTest.T.FrameCalc.PerfTest LeanQbeTest.T.FrameCalc.RecordKissatScaleTest
bash scripts/preflight.sh
```

### 5. Standalone Walkthroughs (`examples/regex_c0/` & `examples/poly_denote/`)

[`examples/regex_c0/`](../../../../examples/regex_c0/README.md) is the cleanest end-to-end C0
blueprint: a `10`-function Antimirov-derivative matcher in [`c/rxm.c0`](../../../../examples/regex_c0/c/rxm.c0)
+ `c/rx.h` elaborated via `c0_file!`, with `RxCtx` byte views, per-function `Proofs/*.lean`
(`rx_<fn>_wp`), `rxModule_ok` (`QbeUnit`), `qbe_realize`, the `regex_c0!` tactic (`runExec` native
JIT or `.interp`), and `c/cli_match.c` C99 differential testing.
[`examples/poly_denote/`](../../../../examples/poly_denote/README.md) mirrors this on a `5`-function
(`65`-LOC) C0 commutative-ring normalizer with `0`-axiom `.kernelOnly` (`poly_c0`) and `runExec`
(`poly_c0!`):

```bash
(cd examples/regex_c0    && lake build --wfail && lake lean RegexC0Demo.lean)
(cd examples/poly_denote && lake build --wfail)
```

---

## Proven Guarantees by Usage Mode & Honest TCB

Every theorem in LeanQbe's WP logic, `ToFlat`, `ProjectElab`, `ConstTableElab`, `BlobElab`,
`RecordBytesElab`, `FrameCalc`, and `C0LogicAudit` is kernel-checked with only Lean's three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`, written `≤ std3`; `0` `sorry`, `0`
`native_decide`/`bv_decide`).

| Layer / Mechanism | Assurance | Key Theorems / Checks | What Is Guaranteed |
| :--- | :---: | :--- | :--- |
| **C0 Elaboration, `SA-2` Stackalloc, & Helpers** | **QBE** (`≤ std3`) | [`CompileSound.lean`](CompileSound.lean) (`emitZeroMemLExpr_wp`, `memOnly_frame_non_alias`, `reclaim_memOnly_frame`, `memOnly_stackalloc_zero_wp`, `lFnToTFlatFn_sound`, `lModuleToTFlatFns_sound`), [`ToFlat.lean`](ToFlat.lean) (`TFlatFn.toFn_wf`, `tflatFnsToFns_wf`), [`ProjectElab.lean`](ProjectElab.lean) (`c0_wf_of_reify`), [`ConstTableElab.lean`](ConstTableElab.lean) (`packBvList_get`), [`BlobElab.lean`](BlobElab.lean) (`hexDecodeExact_toList_length`), [`RecordBytesElab.lean`](RecordBytesElab.lean) (`S.fromBytes_toBytes`, `S.toBytes_fromBytes`, `S.of_region_frame`) | Kernel-checked PHOAS `Func.Wf`, `.memOnly` `Expr.stackalloc` zero-init/non-aliasing/reclaim & `LFn → TFlatFn` soundness, bit-packed const-table & `.rodata` soundness, `O(1)` rodata length/load lemmas, and exact struct/union/bitfield byte bijections |
| **WP Logic & `FrameCalc`** | **QBE** (`≤ std3`, proof-producing) | [`C0LogicAudit.lean`](../../../../LeanQbeTest/T/C0LogicAudit.lean) (`wp_mono`, `wp_call_of_spec`, `wp_loop_group`, `wp_join_group`, `Env.ofTable_moduleOk`), [`TailrecLoop.lean`](../../Logic/TailrecLoop.lean) (`wp_loop_tailrec*`), `framecalc.check true` | Every tactic step emits a kernel-checked term (`0` extra axioms); `framecalc.check true` runs `Lean.Kernel.check` + `isDefEqGuarded` at each helper |
| **Static Purity & Incrementality Firewalls** | **CI guard** (`<1 s`) | [`check_firewall.py`](../../../../scripts/check_firewall.py) (`[D1]`, `[D2]`, `[P-Ref]`, `[P-Spec]`), [`c0_layout.py`](../../../../scripts/c0_layout.py) (`R1–R11`), [`preflight.sh`](../../../../scripts/preflight.sh), [`check.sh`](../../../../scripts/check.sh) | **`[D1]`** bans direct/transitive proof/spec/lemma imports in `Kissat/Src/*` (`[D2]` bans spurious printer/legal meta imports); **`[P-Ref]`** keeps `<scope>/Ref/*` free of C0/Kraken/tactics/proofs; **`[P-Spec]`** + `R1–R11` enforce 1:1 `Spec`/`Proofs` per C fn, `framecalc.check true` (`R7`), one-way hubs (`R9`), & shrink-only legacy LOC (`R10`/`R11`) across all `7` C0 scopes |
| **Compiled Targets & `FastInterp`** | **Assembly** (`∀ Host`/`byteSem`) + **QBE** VM | [`Core/Compiler`](../../../Claims/Core/Compiler.lean) (`compileModule_sound`), [`Core/MachineModel`](../../../Claims/Core/MachineModel.lean) | Any `ModuleOk` proven with `FrameCalc` lifts to Kraken Assembly, `AsmV2` `byteSem`, or `Pack64VM` with zero re-proving |
| **`PrintC` C99 & `C0-direct`** | **Unverified** (fuzzed) | [`test/c0/run.sh`](../../../../test/c0/run.sh), [`test/c0/run_fuzz_ubsan.sh`](../../../../test/c0/run_fuzz_ubsan.sh), [`test/c/run.sh`](../../../../test/c/run.sh) | No formal proof relates `PrintC` or `C0-direct` to `Func.wp`; validated by strict UBSan/ASan differential tests and fuzzing |

### Honest TCB & Explicit Non-Claims

- **C0 elaborator trust boundary (subtle but crucial):** Extended C0 has **no independent formalized
  C99 semantics**. `Lexer`/`Parser`/`Layout`/`Lower`/`Elab` are untrusted metaprograms that elaborate
  C0 text into explicit kernel `LeanQbe.T.Fn` SSA IR definitions. All `FrameCalc` WP proofs
  (`ModuleOk`) and all downstream compiler/assembly/`FastInterp` theorems verify **that elaborated
  IR** directly against the mathematical spec (`parseDimacs`, `BVLogicalExpr.Unsat`, `RE.lang`).
  Consequently, a parser/elaborator bug **can never break the soundness of a compiled binary
  relative to its proved Lean IR specification** (wrong IR fails the WP proof). An elaborator bug
  could only cause a silent mismatch between a human's reading of the C0 syntax (or `clang`'s
  `C0-direct` build of it) and the IR that Lean actually verified and compiled.
- **`PrintC` wrapping-safe C99 vs. C99 UB:** `PrintC` + [`tqbe_rt.h`](../../Runtime/tqbe_rt.h)
  lowers QBE IR ops to unsigned two's-complement arithmetic and `memcpy` bit-casts (trapping via
  `__builtin_trap()` on IR UB/halt), avoiding C99 signed-overflow, shift, and strict-aliasing UB
  even without `-fwrapv`. Raw C0 compiled directly as C99 (`C0-direct` with `c0.h`) can trigger C99
  UB on wrapping signed ops or wide shifts unless built with `-fwrapv -fno-strict-aliasing` (shown
  by `7` `WRAPV_INTENTIONAL` probes in `test/c0/run.sh` under `C0_STRICT_UB=1`), and GCC's
  `> 32`-bit bitfield extension differs from C0/Clang without explicit casts ([`c0.h`](c0.h)).
- **Explicit language & ABI non-claims:**
  - **No built-in dynamic `malloc`:** All memory enters as caller-supplied flat byte buffers (or is
    managed by an explicit verified C0 allocator such as `LeanLCNF/Runtime`'s `lcnf_alloc`).
  - **Calling convention & acyclicity:** Multi-return C0 functions obey dual-arch register-only
    bounds (`≤ 6` args, `≤ 7` return regs, no `f64` in multi-return tuples; `checkMultiRetAbi` in
    [`LowerBase.lean`](LowerBase.lean)), and `c0_decl!`/`c0_file!` enforce **acyclic,
    callees-first** modules by default (`checkLModuleAcyclic` rejects direct/mutual recursion, forward calls,
    and recursive `static inline` helpers); `(cyclic := true)` instead admits mutually recursive
    modules whose cycles pass through `call_table`s (`LinkRec.ModuleRecOk`), while other cyclic
    SCCs live at the IR/Wasm/LCNF linker level via `Env.semScc`.
  - **Rejected C features & no pointer-casting UB:** Local fixed-size arrays and `.memOnly` local
    structs/RAII objects lower onto lexically scoped `Expr.stackalloc` (`SA-2`, `CompileSound.lean`),
    while mutable globals, `static`/`extern` locals, by-value aggregate ABI params/returns `> 8` B,
    and raw function pointers remain unsupported (indirect calls go only through bounded
    `call_table`s). Pointer
    reinterpretation in proofs requires explicit byte-slice/union/`ArrayView` bridges; scalar `f64`
    is unsupported by verified `AsmV2`/`byteSem` codegen (verified C0 uses `u64` bits/soft-float).
  - **Shared downstream TCB:** Lean 4's kernel, `Kraken.{X64,AArch64}`, `XedSpec`/`ArmXmlSpec`, and
    `runExec`/`FastInterp` runtimes remain trusted downstream.

---

## Relevant Metrics

### 1. Live Extended C0 Verified Corpus (at `HEAD`)

| Suite / Package | C0 Functions (`HEAD`) | `FrameCalc` Proofs (`check true`) | Notable C0 / `FrameCalc` Features Exercised |
| :--- | :--- | :---: | :--- |
| **[`Kissat`](../../Examples/Kissat/README.md) & `KissatPlain`** | `418` live (`41` mods, `19,213` fn-body LOC) + `59` Plain | `748` (`742`) | `144`-field `FullHdr` (`c0_header_record_bytes!`), `41`-array `ArrSet` (`fcarve`), `canonAddr`, `normIdx`, `foldPk` |
| **`Vibesat`** | `438` host (`413` Kissat + `25` GF(2)/card/search) | `41` (`41`) | Wasm extern boundary (`vibesat_wasm_xorgauss`), `VXG1` & AMO-clique C0 verifiers |
| **[`Cec`](../../Examples/Cec/README.md) family** | `39` core + `14` ArtBridge + `20` FD + `28` FD19 + `23` Witness + `24` BMC + `27` `IndInv` (`584` live host `CecHybrid`) | `109` (`109`) | `CecCtx` record view, hash-table strash loops (`floop`), `fcall`, AIGER 1.9 / `RMAP1` / inductive-invariant parsers |
| **[`Bitblast`](../../../../bv_decide_qbe/README.md)** | `64` (`7` mods, `1,675` fn-body LOC) | `56` (`56`) | `22`-field `BVHdr` record view, `32`-opcode `BVP1` validator/bitblaster, modular `fcall` composition |
| **[`ARiSCA`](../../Examples/Arisca/README.md)** | `45` standalone (`1,730` fn-body LOC; `47` WasmFull host) | `65` (`65`) | `776 B` `ArCtx` header, `1..128`-bit algebraic polynomial checker, pure `Spec/` (`0` `Src/` imports) |
| **`LeanLCNF/Runtime`** | `80` core (`5` Rt + `34` BigNum + `22` Containers + `19` Strings) + `15` Ffi | `104` (`104`) | `33,688 B` `LcnfC0FullRt`, `c0_file!`, Möller-Granlund/Lehmer `BigNum` ([`Core/Lcnf`](../../../Claims/Core/Lcnf.lean)) |
| **`GrindCheckers`** | `44` (`15` [`AC`](../../Examples/GrindCheckers/AC/Program.lean) + `14` [`CC`](../../Examples/GrindCheckers/CC/Program.lean) + `10` [`Linarith`](../../Examples/GrindCheckers/Linarith/LfkProgram.lean) + `4` [`Order`](../../Examples/GrindCheckers/Linarith/OrderProgram.lean) + `1` [`WasmHost`](../../Examples/GrindCheckers/WasmHost/HostProgram.lean)) | `12` (`7`) | `c0_umul128`/`c0_addc64` 128-bit fast path + `7` linked `BigNum` fns, `NativeProc` & `FastInterp` |
| **Standalone & Tests** | `10` [`regex_c0`](../../../../examples/regex_c0/README.md) + `5` [`poly_denote`](../../../../examples/poly_denote/README.md) + `9` Bedrock2 ports | `57` tests + `2/2` Kraken `FrameLemmas` | Direct-IR [`LratBytes`](../../Examples/LratBytes/README.md) also uses `FrameCalc` in `10` (`10`) files; **`0` `maxHeartbeats` overrides** across all `FrameCalc` proof files under `LeanQbe/` |

### 2. C99 Strict-UBSan Fuzzing & `FrameCalc` Automation Stats

- **C0 ↔ C99 strict-UBSan & differential fuzzing (configured gates on `HEAD`, not re-run on this
  docs-only branch):** [`test/c0/run.sh`](../../../../test/c0/run.sh) tests `111` adversarial probes
  (`87` accepted across `1,146` `//T` cases, `24` expected rejections), C99/C11 layout parity, D2
  C++20/C99 fixtures, and `16` Intel XED v2026.08.23 ILD vectors; under `C0_STRICT_UB=1`, strict
  UBSan catches all `7` `WRAPV_INTENTIONAL` raw-C99 probes while `PrintC` passes all `87/87` without
  `-fwrapv`. [`test/c0/run_fuzz_ubsan.sh`](../../../../test/c0/run_fuzz_ubsan.sh) runs `libFuzzer` /
  GCC `trace-pc` differential fuzzing (`C0_FUZZ_RUNS=4000` on `fuzz_c0_diff.c`, `≥ 80%`
  `llvm-cov`/`gcov` line coverage gate), replays `51/51` `KissatC0Test` cases + `KISSAT_FUZZ_RUNS=600`
  strict-UBSan runs (`fuzz_kissat_v2.c`), and checks `-Wpedantic` `PrintC` Kissat SAT/UNSAT.
- **`FrameCalc` measured scaling ([`docs/framecalc_guide.md`](../../../../docs/framecalc_guide.md),
  `framecalc.check true`, `fc_budget` = `1,000` raw hb vs. `200,000` default `maxHeartbeats`):**
  On `PerfTest.lean` (`2.35 s` wall / `783 MB` RSS across all 6 tests), pure AC framing scales from
  `14 ms` elab / `1 ms` kernel (`n = 10`) to `87 ms` / `22 ms` (`n = 40`, `FC.share` cuts objects
  `4×` from `134k` to `32.7k`), and E-graph address framing scales from `151 ms` / `7 ms` (`n = 10`)
  to `767 ms` / `44 ms` (`n = 40`). `PlainHdr` (`93` slots) `64` sequential `fsteps_nogrp` fits in
  `fc_budget 15,000` (`~234`/step), `FullHdr` (`144` fields) `4 → 16` stores fit in `fc_budget
  4,600 → 23,500`, `Amd64/FrameLemmas.lean` (`980` LOC) checks in `2.04 s` (`1,043 MB` RSS), and
  `framecalc.check true` adds `~2–13%` overhead on well-factored proofs (`1,428` files under
  `LeanQbe/` referencing `FrameCalc`, `1,413` with `set_option framecalc.check true`, and `0`
  `maxHeartbeats` overrides across `FrameCalc` proof files).

---

## Layout & Further Reading

| Path | Contents |
| :--- | :--- |
| [`LeanQbe/T/Frontend/C0/`](.) (`51` total / `48` `.lean` files, `48,419` `.lean` LOC) & [`../C0.lean`](../C0.lean) | `Syntax`, `Lexer`, `Parser`, `Layout`, `Lower{Base,,Switch}`, `Elab`, `ProjectElab`, `ToFlat`, `CompileSound` (`SA-2`), `RodataModule` (`RO-3`), `RecordBytes{,Spec}Elab`, `LayoutElab`, `ConstTableElab`, `BlobElab`, `Hub`, [`c0.h`](c0.h), plus [`Cpp/`](Cpp/) (`29` `.lean` files, `32,560` LOC: C++0 subset frontend) |
| [`../MiniRust/`](../MiniRust/) (`8` `.lean`, `9,182` LOC), [`../MiniRustSpec/`](../MiniRustSpec/) (`44` `.lean`, `30,284` LOC), & [`../PhoasKit.lean`](../PhoasKit.lean) | Rust MIR frontends: `MiniRust` (`CompileSound`) & verbatim AeneasBelt `MiniRustSpec` (`22` `Upstream/` modules, `StepKit`, `ScalarLangKit`, `RegSem`, `BasicMemBridge`, `AeneasProgramBridge`, `CompileSoundThm`, `Examples`; `99/99` `minirust.txt`) |
| [`../../PrintC.lean`](../../PrintC.lean) (`1,669` LOC), [`../../PrintCpp.lean`](../../PrintCpp.lean) (`697` LOC), [`../../Runtime/tqbe_rt.h`](../../Runtime/tqbe_rt.h) (`2,550` LOC) | Untrusted wrapping-safe C99 & C++20 emitters and UB-free C99 runtime header |
| [`../../Logic/FrameCalc/`](../../Logic/FrameCalc/) (`53` `.lean` files, `24,682` LOC), [`../../Logic/FrameCalcExt/`](../../Logic/FrameCalcExt/) (`13` files, `4,807` LOC), & companions | Framing/repacking engine (`AC`, `Match`, `Rules`, `Session`, `FastProp`, `Repack`, `C0Stepper`, `WnfTactics`, `KStep`), `22` `Std/*` modules, `FrameCalcExt/{SubExpr,LoopTactic,ListSimp}`, [`C0Switch.lean`](../../Logic/C0Switch.lean) (`1,144` LOC), and thin post-R66 meta-split facades [`TailrecLoop.lean`](../../Logic/TailrecLoop.lean) (`15` LOC) & [`C0Grind.lean`](../../Logic/C0Grind.lean) (`14` LOC) |
| [`test/c0/`](../../../../test/c0/) (`124` files), [`test/c/run.sh`](../../../../test/c/run.sh), [`LeanQbeTest/T/FrameCalc/`](../../../../LeanQbeTest/T/FrameCalc/) (`57` files), [`C0LogicAudit.lean`](../../../../LeanQbeTest/T/C0LogicAudit.lean) | `111` differential probes, `libFuzzer`/`trace-pc` UBSan harness, `9` Bedrock2 C0 ports, `PerfTest`/`Record*ScaleTest` budgets, and `≤ std3` logic audit |
| [`examples/regex_c0/`](../../../../examples/regex_c0/README.md) & [`examples/poly_denote/`](../../../../examples/poly_denote/README.md) | Self-contained verified C0 tactic packages (`regex_c0!`, `poly_c0`/`poly_c0!`) |

**Further reading:** [LeanQbe-README.md](../../../../LeanQbe-README.md) ·
[LeanQbe/T/README.md](../../README.md) · [docs/framecalc_guide.md](../../../../docs/framecalc_guide.md) ·
[docs/c0_spec_porting_guide.md](../../../../docs/c0_spec_porting_guide.md) ·
[docs/details_and_claims.md](../../../../docs/details_and_claims.md) ·
[Kissat/README.md](../../Examples/Kissat/README.md) · [Cec/README.md](../../Examples/Cec/README.md) ·
[bv_decide_qbe/README.md](../../../../bv_decide_qbe/README.md) ·
[Arisca/README.md](../../Examples/Arisca/README.md) · [LratBytes/README.md](../../Examples/LratBytes/README.md).
