# Bitvector Bitblasting (`Bitblast`), `bv_decide_qbe`, & `VibeBV`

This component verifies bitvector unsatisfiability against Lean's standard `Std.Tactic.BVDecide`
semantics (`BVLogicalExpr.Unsat`) across three layers:

- **`Bitblast` C0 kernel (`LeanQbe/T/Examples/Bitblast/`):** A `64`-function acyclic C0 bitblaster
  across `7` source modules ([`Src/Full.lean`](../LeanQbe/T/Examples/Bitblast/Src/Full.lean), `1,675`
  function-body C0 LOC; `0` exits, `0` `PatchModule` layers) sharing one `128`-byte `BVHdr`
  ([`Src/Header.lean`](../LeanQbe/T/Examples/Bitblast/Src/Header.lean)). It validates and bitblasts
  all `32` opcodes of the `BVP1` binary wire format (`22` `BVExpr` ops `0..21`, `10`
  predicate/Boolean ops `22..31`, [`Ref/BVProg.lean`](../LeanQbe/T/Examples/Bitblast/Ref/BVProg.lean))
  into an AIG and links modularly without recompiling its backends into:
  - **`Bitblast + Kissat` (`KLinked.kbCert`, closed Assembly):** `482` live functions (`418`
    [`Kissat`](../LeanQbe/T/Examples/Kissat/README.md) + `64` `Bitblast`; `0` externs), taking
    `(prog_ptr, prog_len, work_ptr, work_cap, fuel) -> {0, 10, 20}` (`20` = UNSAT, `10` = SAT,
    `0` = UNKNOWN/OOM/invalid/timeout). *(Kissat was trimmed from `454` to `418` live functions at
    `37596ed12`; older `Claims/` docstrings and `SolverInstances.lean` comments still mention
    `518`/`519`.)*
  - **`Bitblast + ARiSCA + WasmFull` (`ALinked.baCert`, guest-parametric Assembly):** `114` host
    functions (`47` WasmFull ARiSCA + `63` shared `bbCoreFns` + `4`
    [`Src/ArtSolver.lean`](../LeanQbe/T/Examples/Bitblast/Src/ArtSolver.lean) bridge fns; `1` Wasm
    guest extern `arisca_wasm_solve_aig`) handling `1..128`-bit miters (`¬(lhs = rhs)`) via
    `(prog_ptr, prog_len, vm_ctx, fuel, work_ptr, work_cap) -> {0, 20}`.
- **`bv_decide_qbe` Lean 4 tactic plugin (`bv_decide_qbe/`):** A slimmed Wave-1 Lake package
  ([`lakefile.lean`](lakefile.lean)) providing `bv_decide_qbe`, `bv_decide_qbe_upstream`,
  `bv_decide_qbe_push`, `arisca_wasm_decide`, `cec_decide`, and `bv_cut_qbe`. ARiSCA and CEC
  dispatch route exclusively through `LeanQbe.Attest.runExec` (`shippedAriscaWasmUnit`,
  `ariscaUnit`, and `cecUnit` over `Tier1.Host.{AriscaWasmX64,AriscaCheckX64,AriscaCheckArm64,CecX64,CecArm64}`
  with `.interp` fallback), keeping only the single `AsmV2`-emitted ELF64 library
  `libkissat_qbe.so` (`bv_solve_bytes`, zero `.c` FFI shim files) until `NativeBvSolve` lands.
- **`VibeBV` standalone SMT-LIB2 `QF_BV` CLI ([`tools/vibebv/`](../tools/vibebv/README.md)):** A
  zero-external-dependency Python + C99 command-line front door translating SMT-LIB 2.6 `QF_BV`
  into `BVP1` and dispatching to `bv_solve_bytes` and `bv_solve_bytes_arisca`.

---

## All Ways to Use It

| Mode | Entrypoint / Script | Target / Runtime | Formal Guarantee |
| :--- | :--- | :--- | :--- |
| **1. In-Lean tactic plugin** | `import BvDecideQbe` ([`BvDecideQbe.lean`](BvDecideQbe.lean), [`scripts/check.sh`](scripts/check.sh)); optional `import BvDecideQbe.AriscaRunExec` / `import BvDecideQbe.CecFFI` | Linux x86-64 / AArch64 (`libkissat_qbe` + `LeanQbe.Attest.runExec`) | **Experimental:** default `import BvDecideQbe` (`bv_solve_bytes`) mints `_leanqbe.bv_solve.ax` outside `kbCert`'s kernel cone; `AriscaRunExec` & `CecFFI` route ARiSCA & CEC exclusively through `runExec` (`.auto` = host `@[native_realization]` `_native_obs` or pure verified `interpFlatCallBA` `_interp_obs` fallback; `.kernelOnly` & `cec_decide` `≤ 256` gates = `Cec.verifyBvpFraig` `≤ std3`, `0` custom axioms); pure `bv_cut_qbe` ring steps are `≤ std3` |
| **2. Standalone SMT-LIB2 `QF_BV` CLI** | [`tools/vibebv/vibebv.py`](../tools/vibebv/vibebv.py), [`build_vibebv_cli.sh`](../tools/vibebv/build_vibebv_cli.sh) | Linux x86-64 / AArch64 (`ctypes` `.so` or `vibebv_bvp1_cli`) | Verified `BVP1` IR lowered via `Driver.compileFnFlatWith` + `AsmV2.emitElf64` (untrusted Python parser & C runner; SAT models independently checked against SMT-LIB2 AST) |
| **3. Native ELF64 `.o` & 8-suite bench** | [`c/EmitX64.lean`](c/EmitX64.lean), [`c/EmitArm64.lean`](c/EmitArm64.lean) (via [`c/EmitCommon.lean`](c/EmitCommon.lean)), [`stage_c0_8suite_static.py`](../scripts/perf/stage_c0_8suite_static.py) | Linux x86-64 / AArch64 (`AsmV2` ELF64 `.o` / static `bv_qbe`) | `EmitX64.lean` / `EmitArm64.lean` (`--target kissat|arisca|arisca_guest|cec`) compile `KEmitData` / `AEmitData` matching `kb_*_emit_eq` / `ba_*_emit_eq` (`loopAlign = false`, `bindDefinedGlobalsLocally = true`; ELF64 container serialization & relocations sit outside proofs); `stage_c0_8suite_static.py` benchmarks live `optInline` `.s` |
| **4. Verified bytecode VM (`FastInterp`)** | `fastinterp_bench bv` ([`BenchMain.lean`](../LeanQbe/T/FastInterp/BenchMain.lean)) or [`stage_fi_8suite_static.py`](../scripts/perf/stage_fi_8suite_static.py) | Pure-Lean `Pack64VM` (`483`-fn `bv.p64`) | Fuel-free QBE-IR + VM UNSAT soundness (`≤ std3`), zero C/CPU-ISA assumptions on the solver binary |
| **5. In-Lean `Claims/` audit & `NativeProc`** | [`scripts/build_bounded.sh`](../scripts/build_bounded.sh), `audit_axioms`, [`Native/BvSolve.lean`](../LeanQbe/T/Examples/Native/BvSolve.lean) | Lean 4 kernel (`Claims.{Core,X64,Arm64}.Bitblast*`) | Kernel-checked `Claims/` theorems (`≤ std3`, `0` `sorry`); arch-free `NativeProc` & closed `425`-fn QBE-IR `AriscaWasmShipped` |

### 1. In-Lean Tactic Plugin (`bv_decide_qbe`)

Import [`BvDecideQbe`](BvDecideQbe.lean) (which loads [`BvDecideQbePlugin`](BvDecideQbePlugin.lean)
without importing `Lean.*` `.olean`s into user files). Tactics accept upstream `BVDecideConfig`
fields (`timeout`, `acNf`, `uf`, etc.) plus [`QbeConfig`](BvDecideQbe/Config.lean) overrides
(`mode`, `autoAcNf`, `extraNormalize`, `simCex`, `ringDispatch`, `arisca`, `ariscaProbeMs`,
`cec`, `solverVariant`) and ambient options (`bv_decide_qbe.{mode,autoAcNf,arisca,cec}`):

```lean
import BvDecideQbe

example (x y : BitVec 32) : ((x ^^^ y) + ((x &&& y) <<< 1#32)) = (x + y) := by
  bv_decide_qbe                                        -- default .enhanced mode (Kissat)

example (x y : BitVec 64) : x * y = y * x := by
  bv_decide_qbe (arisca := true) (ariscaProbeMs := some 0) -acNf  -- Wasm-ARiSCA miter path

example (x : BitVec 64) (s : BitVec 6) :
    x * (1#64 <<< s.zeroExtend 64) = x <<< s.zeroExtend 64 := by
  bv_cut_qbe                                           -- cutpoint / NormalizeRules / ring dispatch
```

Additional entrypoints: `bv_decide_qbe_upstream` (disables enhancements, keeping verified Kissat
only), `bv_decide_qbe_push` (inside `grind =>` / `sym =>`), and `cec_decide` (`bv_decide_qbe (cec := true)`,
replaying `FraigStep` proofs in-kernel when `aigGates ≤ 256`).

```bash
# Full 8-step plugin verification (token scan, lake build, .o/.a/.so .text parity, TEXTREL=0,
# ASan/UBSan c_det_test.c, FfiTest, EncodeCexTest, UnitTest, CutTest, AriscaTest, CecTest)
bash bv_decide_qbe/scripts/check.sh

# Live-.so binary_layout + mnemonic parity audit on libkissat_qbe.so (or set BVDQ_SO_AUDIT=1 on check.sh)
bash bv_decide_qbe/scripts/so_layout_audit.sh

# Head-to-head upstream Lean 4 bv_decide compatibility & timing suite
python3 -B bv_decide_qbe/scripts/run_upstream_suite.py
```

### 2. Standalone SMT-LIB2 `QF_BV` CLI (`tools/vibebv/`)

[`tools/vibebv/vibebv.py`](../tools/vibebv/vibebv.py) lowers SMT-LIB 2.6 `QF_BV` (including
incremental `push`/`pop`/`get-model`/`get-value` and SMT-LIB 2.6 `bvudiv x 0 = ~0` masking over
Lean `BitVec`'s `x / 0 = 0`) into `BVP1` and caches native ELF64 artifacts in `/tmp`:

```bash
# Solve an SMT-LIB2 file (auto tries ARiSCA on 1..128-bit mul miters, then Kissat)
python3 -B tools/vibebv/vibebv.py problem.smt2 --mode auto --model --stats
python3 -B tools/vibebv/vibebv.py problem.smt2 --mode arisca --json

# Build native BVP1 runner & shared library directly (x64 or arm64; optional --no-arisca)
bash tools/vibebv/build_vibebv_cli.sh --arch x64 -o /tmp/vibebv_bvp1_cli --shared /tmp/libvibebv_qbe.so
python3 -B tools/vibebv/smt2_to_bvp1.py problem.smt2 -o /tmp/problem.bvp1
/tmp/vibebv_bvp1_cli /tmp/problem.bvp1 --mode auto --dump-model

# Differential tests & 61-problem latency table (see tools/vibebv/README.md for full option table)
python3 -B -m unittest tools/vibebv/test_vibebv.py
python3 -B tools/vibebv/test_vibebv.py --bench-table
```

### 3. Native ELF64 `.o` Emission & 8-Suite Benchmark

```bash
# Emit AsmV2 ELF64 .o matching KEmitData (0 relocs for Kissat)
(cd bv_decide_qbe && LEAN_NUM_THREADS=2 lake build kissat_obj)

# Stage zero-dependency static clang -O3 vs LeanQbe benchmark bundle for Bitblast (wk/bv_mul_dist5.bvp)
python3 -B scripts/perf/stage_c0_8suite_static.py --arch x86_64 --suites Bitblast --out-dir /tmp/c0_bv
/tmp/c0_bv/bin/c0_suite_runner --manifest /tmp/c0_bv/workloads.tsv --out /tmp/c0_bv/res.jsonl --rounds 5
```

### 4. Verified Bytecode Interpreter (`FastInterp` `Pack64VM`)

`FastInterp` executes the `483`-function base-0 wrapped module `bvFiConcreteMod` (`482`-fn
`kbPlanLinkedMod kissatUnsatPkg` + `bv_solve_fi`, [`BvFi.lean`](../LeanQbe/T/Examples/FastInterp/BvFi.lean))
in a proved fuel-free bytecode VM without compiling the solver to native code:

```bash
# Build and run fastinterp_bench directly on a BVP1 file (or built-in BCONST false without --prog)
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- fastinterp_bench
.lake/build/bin/fastinterp_bench bv --prog /tmp/problem.bvp1 --work-bytes 4194304

# Or stage a zero-dependency static 3-lane bundle (clang -O3, LeanQbe native, Pack64VM bv.p64)
python3 -B scripts/perf/stage_fi_8suite_static.py --arch x86_64 --suites Bitblast --out-dir /tmp/fi_bv
```

### 5. In-Lean `Claims/` Audit & Kernel Verification

```bash
# Build all Bitblast & Determinism Claims/ audit hubs (axioms checked inline via #guard_msgs)
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- \
  LeanQbe.Claims.Core.Bitblast LeanQbe.Claims.Core.Determinism \
  LeanQbe.Claims.X64.Bitblast LeanQbe.Claims.X64.BitblastKb \
  LeanQbe.Claims.X64.BitblastArisca LeanQbe.Claims.X64.Determinism \
  LeanQbe.Claims.Arm64.Bitblast LeanQbe.Claims.Arm64.BitblastKb \
  LeanQbe.Claims.Arm64.BitblastArisca LeanQbe.Claims.Arm64.Determinism

# Build arch-free FastInterp, DetReloc, and NativeProc unit tests
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- \
  LeanQbeTest.T.FastInterpBvTest LeanQbeTest.T.FastInterpBvAriscaTest \
  LeanQbeTest.T.BitblastDetRelocTest LeanQbeTest.T.NativeBvSolveSpecTest
```

---

## Proven Guarantees by Usage Mode

Every Lean theorem in `LeanQbe/Claims/` and `FastInterp/` is kernel-checked using only Lean's
three standard axioms (`propext`, `Classical.choice`, `Quot.sound`; `0` `sorry`, `0` custom axioms).

| Mode / Artifact | Level | Stack Bound (`x64 / arm64`) | Headline Theorems & `Claims/` Entrypoints | What Is Proved |
| :--- | :---: | :---: | :--- | :--- |
| **Core `BVP1` & Reflection** | **QBE** (arch-free) | — | [`Core/Bitblast`](../LeanQbe/Claims/Core/Bitblast.lean) (`parse_def`, `BVLogicalExpr.Unsat_def`, `parse_wordsToBytesLE`, `unsat_of_verifyBVExprWith`, `parse_sampleFalse_accept`, `parse_truncated_reject`) | Word-to-byte `BVP1` decoder refinement (`BVProg.parse`), `Std` `BVLogicalExpr.Unsat` semantics, solver-parametric reflection bridge, concrete accept & truncated-input reject witnesses |
| **`Bitblast + Kissat` (`kbCert`)** | **Assembly** (closed, `∀ Host`) | `≤ 2,048 B` / `≤ 2,048 B` | [`X64/Bitblast`](../LeanQbe/Claims/X64/Bitblast.lean), [`Arm64/Bitblast`](../LeanQbe/Claims/Arm64/Bitblast.lean) (`kb_*_legalSigAll`, `kb_*_bound_le`, `kb_*_emit_eq`, `kb_*_fnSpec`, `kb_*_unsat_of_host`, `kb_*_nv_unsat_run`); [`X64/BitblastKb`](../LeanQbe/Claims/X64/BitblastKb.lean), [`Arm64/BitblastKb`](../LeanQbe/Claims/Arm64/BitblastKb.lean) (`kb_*_nv_absorp_run`, `kb_*_nv_cdcl_run`) | Total termination, callee-saved & heap framing, `ret = 20 → ∀ prog, BVProg.parse = some prog → prog.Unsat`, trivial-UNSAT completeness, kernel `compileModule` equality, and concrete `BCONST false`, `bv1Absorp`, and genuine CDCL (`bv2XorTwice`: `conflicts=4, decisions=3, learned_lits=4, search_ticks=39`) witnesses |
| **`Bitblast + ARiSCA` (`baCert`)** | **Assembly** (guest-parametric, `∀ Host`) + **QBE** (closed) | `≤ 32,768 B` (`30,992 B` host; guest `≤ 30,720 B`) | [`X64/BitblastArisca`](../LeanQbe/Claims/X64/BitblastArisca.lean), [`Arm64/BitblastArisca`](../LeanQbe/Claims/Arm64/BitblastArisca.lean) (`ba_*_legalSigAll`, `ba_*_bound_le`, `ba_*_emit_eq`, `ba_*_linked_certScc_fnSpec`, `ba_*_unsat_eventually`, `ba_*_terminates_nv`); [`AriscaWasmShipped`](../LeanQbe/T/Examples/Native/AriscaWasmShipped.lean) (`shippedAriscaWasmUnit`, `425` fns) | Host `ModuleOk` discharged (`0` `ModuleOk` hyps), `WasmMemInv` preservation, `ret = 20 → prog.Unsat` for any validated acyclic `.wasm` guest `LinkedCertScc` (`wm.auxBytes = 0`, `≤ 30,720 B` stack); QBE-IR `AriscaWasmShipped` closes all guest hyps for the `310`-fn C++20 guest |
| **Determinism (`Bitblast + Kissat`)** | **QBE** + **Assembly** (`∀ Host`) | `≤ 2,048 B` / `≤ 2,048 B` | [`Core/Determinism`](../LeanQbe/Claims/Core/Determinism.lean) (`bv_solve_bytes_det_ir`), [`X64/Determinism`](../LeanQbe/Claims/X64/Determinism.lean), [`Arm64/Determinism`](../LeanQbe/Claims/Arm64/Determinism.lean) (`bv_solve_bytes_det_{x64,arm64}`, `bv_solve_bytes_zero_work_det_{x64,arm64}`) | Existence of a noncomputable pure buffer-address-independent `F(progBytes, workInit, fuel)` predicting return code, `bvTrivialSatMagic`, and `extractSolverModel` across all `DetBuffersOk` placements (`workPtr % 64 = 0`, `2^40` headroom) |
| **`FastInterp` (`Pack64VM`)** | **QBE** + VM soundness | Heap-allocated VM frames | [`SolverInstances`](../LeanQbe/T/Examples/FastInterp/SolverInstances.lean) (`bvFi_verified6`, `bvFi_runFastInterpRc_unsat`, `bvFi_runFastInterpPackedRc_unsat`, `bvAriscaFi_runFastInterpPackedRc_unsat`), [`BvFiDet`](../LeanQbe/T/Examples/FastInterp/BvFiDet.lean) (`bvFi_eq_native_zero_work`) | Fuel-free `Pack64VM` UNSAT soundness (`rc = 20 → prog.Unsat`, conditional on runtime `FastInterp.compile = .ok P` and `hFit < USize.size`), `detOutcome` agreement, and native-vs-VM equivalence (`BvAriscaFi` stays guest-parametric in `pkg : AriscaWasmGuestPkg`) |
| **`bv_decide_qbe` tactic** | **Experimental** (mixed) | Host stack | [`FastParse`](BvDecideQbe/FastParse.lean) (`unsat_of_bv_solve_packed`), [`FFIProof`](BvDecideQbe/FFIProof.lean) (`packWordsArrayU32LE_toList_packed`), [`AriscaRunExec`](BvDecideQbe/AriscaRunExec.lean), [`CecFFI`](BvDecideQbe/CecFFI.lean) | `FastParse` & `FFIProof` are `≤ std3`; `cec_decide` (`≤ 256` gates) & pure `bv_cut_qbe` ring proofs are `≤ std3`; ARiSCA (`AriscaRunExec`) and large-miter CEC (`CecFFI`) certify via `LeanQbe.Attest.runExec` (`≤ std3 + LeanQbeAttest`); Kissat (`bv_solve_bytes`) mints `_leanqbe.bv_solve.ax` (see TCB below) |
| **`VibeBV` CLI (`tools/vibebv/`)** | **Untrusted front door** + verified IR | Host stack | None beyond the compiled `BVP1` kernels | `bv_validate` rejects malformed `BVP1` fail-closed; `vibebv.py` independently checks SAT models against the SMT-LIB2 AST |

### Trusted Computing Base & Explicit Non-Claims

- **Per-goal axioms & `runExec` trust boundaries:** Under default `import BvDecideQbe`,
  `bv_decide_qbe` (Kissat `bv_solve_bytes` via `libkissat_qbe.so`) mints a per-goal conclusion
  axiom `_leanqbe.bv_solve.ax` in [`FFI.lean`](BvDecideQbe/FFI.lean) outside `kbCert`'s kernel
  cone (`libkissat_qbe.so` is the sole native C-ABI `.so` in `bv_decide_qbe/`). Importing
  [`BvDecideQbe.CecFFI`](BvDecideQbe/CecFFI.lean) and/or
  [`BvDecideQbe.AriscaRunExec`](BvDecideQbe/AriscaRunExec.lean) routes `cec_decide`,
  `bv_decide_qbe (cec := true)`, `arisca_wasm_decide`, `bv_decide_qbe (arisca := true)`, and
  `checkBvpAriscaCertWithStats` exclusively through `LeanQbe.Attest.runExec` over closed `cecUnit`
  (`520` fns), `shippedAriscaWasmUnit` (`425` fns), and `ariscaUnit` (`45` fns): default `.auto`
  runs closed `byteSem` `@[native_realization]`s natively (`cecRealX64`/`cecRealArm64`,
  `ariscaReal` x64/arm64, `shippedAriscaRealX64` x64; `≤ std3` + `_native_obs`) and falls back to
  pure verified `interpFlatCallBA` on hosts without a `@[native_realization]` (`_interp_obs`),
  `.interpOnly` runs pure verified `interpFlatCallBA` (`_interp_obs`), and `.kernelOnly` (plus
  `cec_decide` on miters `≤ 256` AIG gates) certifies via `Cec.verifyBvpFraig` (`≤ std3`, `0`
  extra axioms).
- **Kraken directives (`step1`) vs. fetched machine bytes (`stepB`):** Both `kbCert` and `baCert`
  stop at symbolic Kraken assembly directives (`step1 Host.exe`), not closed `ByteSem` (`stepB`).
  In `bv_decide_qbe`, [`c/EmitX64.lean`](c/EmitX64.lean) and
  [`c/EmitArm64.lean`](c/EmitArm64.lean) (via [`c/EmitCommon.lean`](c/EmitCommon.lean)) pass
  `loopAlign = false` and `bindDefinedGlobalsLocally = true` to `AsmV2.lowerDirectives`; `obj_sound`
  covers `.text` only (`lm.relocs = []`), while ELF64 container serialization (`Asm/Elf64.lean`),
  relocations, and linking sit outside proofs, and `.aot` artifacts omit runtime binary digest checks.
- **Guest-parametric Assembly & `.wasm` binary provenance for `Bitblast + ARiSCA`:**
  `Claims/{X64,Arm64}/BitblastArisca.lean` carry `10` undischarged guest hypotheses
  (`docs/claims.d/bitblast_arisca_cert.json`, including `wm.auxBytes = 0` and acyclic guest) and
  `ba_*_terminates_nv` proves termination/framing without asserting `ret = 20#64` over an abstract
  guest. For the canonical `225,273`-byte `.wasm` binary (`guestWmWasmBytes`),
  [`GuestWmWasm.lean`](../LeanQbe/T/Examples/Arisca/Build/GuestWmWasm.lean) and
  [`AriscaWasmShipped.lean`](../LeanQbe/T/Examples/Native/AriscaWasmShipped.lean) kernel-prove
  (`≤ std3`) both core (`decodeWasmBytes`) and normalizing (`decodeNormalizeWasm coreNormCfg`)
  decoding to the `310`-fn `guestWm`, closing `shippedAriscaWasmUnit` (`425` fns) at the QBE-IR /
  `.interp` level (not Assembly/`byteSem`). Compiling C++20 into that `.wasm` via `build_wasm.py`
  remains outside Lean's kernel, and Assembly `Claims/*/BitblastArisca` theorems do not chain the
  `guestWmWasmBytes` theorem.
- **UNSAT-only Bitblast contracts & soundness-only solvers:** Returning `0` (`UNKNOWN`) is always
  allowed, and speed/completeness are unproved. Unlike standalone `KissatFidelity` (dual SAT + UNSAT),
  `bvSolveBytesSpec`, `bvSolveBytesAriscaSpec`, and `BvFiPost` prove **UNSAT soundness (`20 → prog.Unsat`)
  only**; SAT models (`10`) are checked at runtime (`evalEfficient` in `bv_decide_qbe`, Python reference
  evaluator in `tools/vibebv/`).
- **`tools/vibebv/` front door & `build_vibebv_cli.sh`:** `smt2_to_bvp1.py` and `vibebv_bvp1_cli.c`
  are unverified (a bug in SMT-LIB2-to-`BVP1` lowering could change formula meaning on `unsat`, though
  `sat` models are checked against the original AST). Moreover, `build_vibebv_cli.sh` compiles the
  verified IR via `Driver.compileFnFlatWith { copyWiden := false }` rather than the pre-checked
  `KEmitData`/`AEmitData` oracle hints used by `kb_*_emit_eq` and `ba_*_emit_eq`.
- **Shared TCB:** `BVProg.parse`, `Std.Tactic.BVDecide` semantics, C0-to-IR elaboration,
  `Kraken.{X64,AArch64}` ISA models, Lean's kernel, and (for `FastInterp` CLI/staged bundles) Lean's
  compiler/runtime plus `fi_pack64_rt.c` are trusted.

---

## Relevant Performance Metrics

Performance is empirical only (not formally proved). Full raw tables and provenance live in
[`docs/benchmark_provenance.md`](../docs/benchmark_provenance.md),
[`docs/reports/compiler_8suite_dual_arch_census.md`](../docs/reports/compiler_8suite_dual_arch_census.md),
[`docs/reports/fastinterp_arm64_readiness.md`](../docs/reports/fastinterp_arm64_readiness.md), and
[`docs/reports/vibebv_cli_overview.md`](../docs/reports/vibebv_cli_overview.md).

### 1. Native Code Size & Runtime (`Bitblast` 8-Suite Census & `bv_mul_dist5`)

- **Dual-arch static `.text` census (`6f898710a`, `65` matched fns = `64` Bitblast + `bv_solve_fi`):**
  - **x86-64:** LeanQbe `30,604 B` (`8,072` active insns) vs. `clang -O3` `28,671 B` (`7,987` insns)
    = **`1.067×` `.text` / `1.011×` insns** (driven by `bv_read_u32` byte-gather in `bv_validate_node`,
    `+1,456 B`; excluding `bv_validate_node` gives `1.017×`).
  - **AArch64:** LeanQbe `30,696 B` (`7,361` active insns) vs. `clang -O3` `24,064 B` (`6,016` insns)
    = **`1.276×` `.text` / `1.224×` insns**.
- **3-lane x86-64 `bv_mul_dist5` smoke run (`37596ed12`, `bv.p64` `483` fns / `68,877` insns / `563,472 B`,
  `6/6` `rc = 20` parity):** `LeanQbe / clang -O3 = 1.044×`, `FastInterp / clang -O3 = 14.658×`,
  `FastInterp / LeanQbe = 14.034×`.

### 2. Standalone `tools/vibebv/` 61-Problem `QF_BV` Differential Suite (`x86_64`)

Measured via `python3 -B tools/vibebv/test_vibebv.py --bench-table` (`16` SAT + `45` UNSAT, widths
`1..128` bits, `6.80 s` total wall time, `100%` verdict parity against the reference evaluator):

| Category | Cases | SAT / UNSAT | Avg Encode (ms) | Avg Solve (ms) | Max Solve (ms) | Notes |
| :--- | ---: | :---: | ---: | ---: | ---: | :--- |
| `arith` | 8 | 2 / 6 | 0.359 | 4.314 | 20.050 | Add/sub/neg & linear equations |
| `div` | 11 | 3 / 8 | 0.297 | 12.111 | 59.713 | Unsigned/signed div/rem/mod incl. `/ 0` & `INT_MIN / -1` |
| `shift` | 8 | 2 / 6 | 0.226 | 0.443 | 1.036 | Logical/arith shifts & rotates |
| `slice` | 8 | 1 / 7 | 0.220 | 0.237 | 0.651 | `extract`, `concat`, `repeat`, extensions |
| `cmp_bool` | 8 | 3 / 5 | 0.249 | 1.364 | 5.391 | Predicates, `ite`, Boolean connectives |
| `bitwise` | 5 | 1 / 4 | 0.272 | 2.353 | 7.696 | Bitwise identities & `bvcomp` |
| `dag` | 6 | 2 / 4 | 0.781 | 227.020 | 1,339.838 | Shared `let`-DAG stress cases |
| `mul_arisca` | 7 | 2 / 5 | 0.300 | 742.062 | 2,204.359 | `8`b Kissat comm; `16..64`b ARiSCA miters; `16/32`b SAT Kissat fallback |

### 3. Experimental `bv_decide_qbe` Tactic Benchmarks

- **Upstream Lean 4 `bv_decide` suite (`ae853589`, `59/59` applicable tests, `arisca := false`):**
  `0.881× W-GM / 0.914× W-AM` (`upstream` preset) and `0.894× W-GM / 0.882× W-AM` (`enhanced`
  preset) vs. upstream `bv_decide` (lower is faster; [`run_upstream_suite.py`](scripts/run_upstream_suite.py)).
- **Parametric adder scaling (`bv_decide_qbe.cec`, [`AdderBench.lean`](BvDecideQbeTest/AdderBench.lean),
  `13` adder families, `8..4096` bits):** `9/9` pairs through `w = 512` (`0 ms–11.90 s`), `6/9` at
  `w = 1024`, `3` pairs (`RCA==BK` `8.95 s`, `CLA==CSel` `9.74 s`, `BKSkip==CLA` `10.34 s`) up to
  `w = 4096` (`8,192` PIs, up to `89,022` AIG gates), and `15/15` mutated carry/Trojan bugs caught up
  to `w = 2048` (`0 ms–3.88 s`).

---

## Layout & Further Reading

| Directory | Contents |
| :--- | :--- |
| [`bv_decide_qbe/`](.) | Tactic package: [`BvDecideQbe.lean`](BvDecideQbe.lean), [`BvDecideQbePlugin.lean`](BvDecideQbePlugin.lean), `BvDecideQbe/` (`47` `.lean` files: `27` top-level `Config`, `Syntax`, `Tactic`, `TacticImpl`, `Prover`, `Cegar`, `Cut`, `CutCore`, `FFI`, `FFIUtil`, `FFIProof`, `AriscaFFI` (extern-free facade), `AriscaRunExec*`, `AriscaCheckInterp`, `CecFFI`, `CecEncode`, `CecHints`, `CecInterp`, `FastCecBlast{,Core}`, `InterpFast`, `FastParse`, `Encode`, `Counterexample`, `Normalize*`, plus `CecInterp/` (`19`) and `Normalize/AC`), `host/{x64,arm64,none}/` (`3` `@[native_realization]` host shims), `c/` (`3` Lean `AsmV2` ELF/asm emitters: `EmitCommon.lean`, `EmitX64.lean`, `EmitArm64.lean`; `0` `.c` files), `scripts/` (`8` audit/benchmark scripts), `BvDecideQbeTest/` (`19` files: `18` `.lean` + `c_det_test.c`) |
| [`LeanQbe/T/Examples/Bitblast/`](../LeanQbe/T/Examples/Bitblast/) | Verified C0 bitblaster: `Src/` (`12` files: `64`-fn `Full` = `Validate` `4` + `Aig` `11` + `Tseitin` `8` + `OpsCore` `13` + `OpsShiftMul` `12` + `OpsDivCpop` `9` + `Driver` `7`, plus `Split` & `ArtSolver`), `Ref/` (`4` `BVP1` spec files), `Spec/` (`94`), `Proofs/` (`107`), `Build/` (`42` x64/Arm64 linked certs & oracles), `NvCdcl/` (`21`), `DetReloc/` (`11`) |
| [`tools/vibebv/`](../tools/vibebv/) | Standalone SMT-LIB2 `QF_BV` CLI (`7` files: `vibebv.py`, `smt2_to_bvp1.py`, `build_vibebv_cli.sh`, `vibebv_bvp1_cli.c`, `test_vibebv.py`, `README.md`, `__init__.py`) |

**Further reading:**
- [LeanQbe-README.md](../LeanQbe-README.md) — repository overview and top-level TCB summary.
- [LeanQbe/T/Examples/Kissat/README.md](../LeanQbe/T/Examples/Kissat/README.md) — underlying `418`-function verified SAT solver.
- [tools/vibebv/README.md](../tools/vibebv/README.md) — full `VibeBV` CLI option & SMT-LIB2 `QF_BV` reference.
- [docs/details_and_claims.md](../docs/details_and_claims.md) & [docs/benchmark_provenance.md](../docs/benchmark_provenance.md) — full certificate table and raw benchmark provenance.
- [docs/claims.d/](../docs/claims.d/) — machine-checked claim manifests (`bitblast_plan_fidelity.json`, `bitblast_arisca_cert.json`).
