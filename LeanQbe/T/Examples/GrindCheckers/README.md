# Verified `grind` C0 Checkers & Wasm-SFI Direct Solvers (`LeanQbe.T.Examples.GrindCheckers`)

This component builds formally verified, byte-level decision procedures and proof checkers targeting
Lean 4's `Init.Grind` theories ([`LeanQbe/T/Examples/GrindCheckers/`](.), `37` files: `33` `.lean`
modules [`19,847` LOC], `3` Wasm-guest C++20/Python files [`2,272` LOC], plus this `README.md`, re-exported by
[`Hub.lean`](../Hub.lean)). Every checker shares the same core architecture: compact little-endian
binary wire formats encoded as `SizedBytes` ([`NatBytes.lean`](../../Native/NatBytes.lean), `O(1)`
sentinel length check) with linear `O(|prob|)` kernel denotations built strictly from primitive
recursors (`Nat.rec`, `Bool.rec`, `List.rec`) and bit-ops (`Nat.shiftRight`, `Nat.land`,
`Nat.blt`) so proof certificates (`cert`) are **never** denoted by Lean's kernel.

Two complementary paradigms are merged at `HEAD`:

1. **Verified C0 Proof Checkers & Direct C0 Solvers (zero Wasm):** Pure acyclic
   [Extended C0](../../Frontend/C0/README.md) (`≤ 6` args, `0` externs after linking, `0` `malloc`),
   proved sound with `FrameCalc` (`ModuleOk`, `≤ std3`), packaged as arch-free `QbeUnit`s /
   `NativeProc`s + fuel-free [`FastInterp`](../../FastInterp/README.md) `Verified6` bundles:
   - **`Linarith` (`LFK1` Farkas checker & `ORD1` direct Bellman-Ford solver, [`Linarith/`](Linarith/), `10` `.lean` files, `6,920` LOC):**
     - `LFK1` (`lfk_check_bytes`, magic `0x314B464C`, [`LfkProgram.lean`](Linarith/LfkProgram.lean)):
       `17`-function acyclic module (`10` `lfk_*` C0 fns + `7` linked
       [`LcnfC0BigNum`](../../LeanLCNF/LcnfC0BigNum.lean) primitives `bn_{trim,copy,zero,cmp_fixed,cmp,add,mul}`).
       Mode `0` runs an overflow-checked `i64`/`i128` fast path (`c0_umul128`/`c0_addc64`) with
       transparent fallback to arbitrary-precision multi-limb `LcnfC0BigNum` (accelerated by
       `FastInterp.LimbKernel` on `bn_add`); Mode `1` checks multi-limb Farkas certificates directly.
       Bridges to `Lean.Grind.Linarith` (`[IntModule α] [OrderedAdd α]`).
     - `ORD1` (`order_check_unsat_bytes`, magic `0x3144524F`, [`OrderProgram.lean`](Linarith/OrderProgram.lean)):
       `4`-function direct Bellman-Ford negative-cycle solver (**no certificate**) over
       `x_u ≤ x_v + Int.cast k` with overflow-checked `i64` relaxation, bridging to
       `Lean.Grind.Order` (`[Ring α] [OrderedRing α]`).
   - **`AC` (`AC01` direct normalizer & rewrite-chain checker, [`AC/`](AC/), `8` `.lean` files, `4,550` LOC):**
     `15`-function pure `u32`/`u64` module (`ac_check_bytes`, magic `0x31304341`,
     [`AC/Program.lean`](AC/Program.lean), `0` BigNum). Mode `0` (`AC_NORM_EQ`, empty `cert`) runs
     direct `O(n log n)` RPN flatten + optional identity erasure + bottom-up merge sort + optional
     duplicate erasure covering `Assoc`, `AC`, `ACD`, `ACI`, and `ACDI` (`Init.Grind.AC`); Mode `1`
     (`AC_CHAIN_CERT`) checks opaque multi-step framed rewrite/superposition chains.
   - **`CC` (`CC01` direct multi-sorted congruence closure, [`CC/`](CC/), `6` `.lean` files, `4,363` LOC):**
     `14`-function pure `u32`/`u64` direct solver (`cc_solve_bytes`, magic `0x31304343`,
     [`CC/Program.lean`](CC/Program.lean), **empty `cert`**). Runs bounded path-halving Union-Find,
     union-by-size, parent `use_list`s, separate-chaining signature hashing, and worklist closure
     over topologically ordered multi-sorted `ATOM`/`APP1`/`APP2` term DAGs (`Sorts : Nat → Type u`),
     certifying goal equality (`n_diseqs = 0`) or disequality refutation (`n_diseqs > 0`).
2. **Paradigm-C Direct Wasm-SFI Solvers (`WasmHost` + `LinarithDirect`):** Untrusted C++20 solvers
   compile to freestanding `wasm32`, lower via [`LeanQbe.T.Wasm`](../../Wasm/README.md) SFI with
   **`0` solver WP proof LOC**, and run inside a verified TOCTOU-free C0 host wrapper whose verified
   C0 checker re-verifies every synthesized certificate against the untouched host problem buffer:
   - **`WasmHost` ([`WasmHost/`](WasmHost/), `5` `.lean` files, `2,303` LOC):** One reusable
     `1`-function polymorphic C0 wrapper (`grind_wasm_solve_and_check_bytes`,
     [`HostProgram.lean`](WasmHost/HostProgram.lean)) taking `(prob, aux, work)` (**zero certificate
     from Lean**; optional 8-byte LE fuel in `aux`, default `100,000,000`), separating `vm_ctx`,
     `wasm_mem` (`128 KiB..1 GiB`), host `prob`, and `checker_work` via `⋆` (`WasmMemInv`), plus
     generic `GrindWasmHyps` 3-way `ModuleOk` composition ([`HostCompose.lean`](WasmHost/HostCompose.lean))
     and zero-`unsafe` `materialize_wasm_mod!` / `materialize_flat_mod!` helpers
     ([`WasmElab.lean`](WasmHost/WasmElab.lean), [`FlatElab.lean`](WasmHost/FlatElab.lean)).
   - **`LinarithDirect` (`LFK1-Direct`, [`LinarithDirect/`](LinarithDirect/), `3` `.lean` + `3` guest files, `3,501` LOC):**
     Freestanding, zero-recursion, zero-bulk-memory, `max_params ≤ 4` C++20 Dutertre-de Moura
     dense-tableau Dual Simplex with exact 64-bit `Rat` + `24`-limb (`768`-bit) `BigUInt` bump pool
     ([`simplex_core.hpp`](LinarithDirect/WasmGuest/simplex_core.hpp),
     [`simplex_wasm_guest.cpp`](LinarithDirect/WasmGuest/simplex_wasm_guest.cpp)), compiled to a
     deterministic `10,921 B` 0-WASI `.wasm` (`95` raw → `96` normalized fns in
     [`GuestBytes.lean`](LinarithDirect/GuestBytes.lean)) and linked with `17`-fn `lfkModule` +
     `1`-fn `WasmHost` into the `114`-function self-contained `lfkDirectMod` / `lfkDirectFlat.mod`
     ([`DirectProc.lean`](LinarithDirect/DirectProc.lean), [`DirectFlat.lean`](LinarithDirect/DirectFlat.lean)).

*(Note: older docstrings in `LfkProgram.lean`, `AC/Program.lean`, and `CC/Program.lean` cite
`9`/`14`/`8` fns; live C0 sources define `10` `lfk_*`, `15` `ac_*`, and `14` `cc_*` functions.)*

---

## All Usage Modes

| Mode | Entrypoint / API / Script | Target / Runtime | Formal Guarantee |
| :--- | :--- | :--- | :--- |
| **1. In-Lean attested execution (`runExec` / `runAttested`)** | [`LeanQbeAttest.lean`](../../../../attest/LeanQbeAttest.lean) (`runExec`, `runExecBatch`, `runAttested`) on `lfkProc`, `orderProc`, `acProc`, `ccProc`, `lfkDirectProc`/`lfkDirectFlatProc` | `.kernelOnly` (kernel), `.interpOnly` (`Interp` / `Pack64` hook), `.auto`/`.nativeOnly` (Linux x86-64 `W^X` JIT) | `.kernelOnly`: `0` extra axioms (`≤ std3`); `.interpOnly`: `std3` + `1` `_interp_obs`; x86-64 JIT: `std3` + `1` `_native_obs` (`byteSem`) |
| **2. Zero-axiom probing (`probeExec*`)** | [`LeanQbeAttest.lean`](../../../../attest/LeanQbeAttest.lean) (`probeExec`, `probeExecBatch`) with `ProbeSlices` | Same native / `.interp` / `.kernelOnly` backends | **`0` axioms minted** (returns `ExecResult` only; unattested search/filtering) |
| **3. Standalone pure-Lean `FastInterp` (`Pack64VM`)** | `lfk_unsat_sound_fastinterp`, `order_neg_cycle_sound_fastinterp`, `acVerified6`, `ccVerified6`, `lfkDirectVerified6` | Fuel-free `Pack64VM` (`SlotAlloc` + `Fuse` + `LimbKernel`) | Fuel-free total soundness (`≤ std3`, `0` custom axioms in Lean kernel; zero C/CPU-ISA TCB) |
| **4. Paradigm-C Wasm guest rebuild & ASan/UBSan test** | [`build_wasm.py`](LinarithDirect/WasmGuest/build_wasm.py) (`--test-native`, `--verify-deterministic`) + [`WasmHost/`](WasmHost/) | Host `clang++` + `wasm-ld` → `GuestBytes.lean` | Untrusted guest build; SFI isolation & `lfk_check_bytes` soundness proved in kernel (`0` solver WP LOC) |
| **5. Regression tests & 4-way pinned benchmarks** | `LeanQbeTest.T.Grind*`, [`run_4way_grind_bench.py`](../../../../bench/grind_checkers/run_4way_grind_bench.py), [`run_cc_bench.sh`](../../../../bench/grind_checkers/run_cc_bench.sh), [`run_linarith_direct_bench.sh`](../../../../bench/grind_checkers/run_linarith_direct_bench.sh) | Lean kernel (`assert_std3`), `Pack64`, x86-64 JIT, `clang -O3` | Kernel `assert_std3` + `collectAxioms` checks on all headline theorems; benchmarks are empirical only |

### 1. In-Lean Execution (`runExec` / `probeExec` & Closed x86-64 `Realization`s)

All five procedures expose arch-free `NativeProc`s and `@[interp_realization]`s
(`lfkInterpReal`, `orderInterpReal`, `acInterpReal`, `ccInterpReal`, `lfkDirectInterpReal`) for
[`LeanQbe.Attest.runExec`](../../../../attest/LeanQbeAttest.lean) (`.auto`, `.nativeOnly`,
`.interpOnly`, `.kernelOnly`; configured via `leanqbe.exec.policy` and [`ExecConfig.lean`](../../Native/ExecConfig.lean))
and `0`-axiom `probeExec` / `probeExecBatch`. Closed host-free x86-64 `byteSem` `@[native_realization]`s
are available for every checker: `lfkReal` and `orderReal` in library module
[`NativeGrindLinarith.lean`](../../Amd64/Examples/NativeGrindLinarith.lean), plus test-scoped
`acReal` ([`GrindCheckersACX64.lean`](../../../../LeanQbeTest/T/GrindCheckersACX64.lean)), `ccReal`
([`GrindDirectCCTest.lean`](../../../../LeanQbeTest/T/GrindDirectCCTest.lean)), and `lfkDirectReal`
(realizing `lfkDirectFlatUnit`/`lfkDirectFlatProc` in [`GrindDirectLinarithTest.lean`](../../../../LeanQbeTest/T/GrindDirectLinarithTest.lean);
`lfkDirectInterpReal` covers `lfkDirectUnit`/`lfkDirectProc`). Installing
`AttestBridge.pack64InterpHook` ([`AttestBridge.lean`](../../FastInterp/AttestBridge.lean))
accelerates single-call `.interpOnly` runs through verified `Pack64VM`.

### 2. Building & Auditing All Checkers and `assert_std3` Test Suites

```bash
# Build all arch-free GrindCheckers modules + closed x86-64 NativeGrindLinarith
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- \
  LeanQbe.T.Examples.GrindCheckers.Linarith.Norm \
  LeanQbe.T.Examples.GrindCheckers.AC.Proc \
  LeanQbe.T.Examples.GrindCheckers.CC.Proc \
  LeanQbe.T.Examples.GrindCheckers.LinarithDirect.DirectFlat \
  LeanQbe.T.Examples.GrindCheckers.BenchHarness \
  LeanQbe.T.Amd64.Examples.NativeGrindLinarith

# Build & run all end-to-end FastInterp, x86-64 byteSem, open-term, and assert_std3 test suites
scripts/build_bounded.sh -j 2 -m 18G -t 900 -- \
  LeanQbeTest.T.GrindLinarithTest \
  LeanQbeTest.T.GrindCheckersACX64Test \
  LeanQbeTest.T.GrindDirectCCTest \
  LeanQbeTest.T.GrindDirectLinarithTest
```

### 3. Rebuilding & Testing the Untrusted `LinarithDirect` C++20 Wasm32 Guest

```bash
# Run native C++20 ASan+UBSan Dual-Simplex suite (28 test cases, incl. 3-/4-limb BigNum & SAT)
python3 -B LeanQbe/T/Examples/GrindCheckers/LinarithDirect/WasmGuest/build_wasm.py --test-native

# Recompile freestanding 0-WASI wasm32 guest and check build determinism (writes only /tmp)
python3 -B LeanQbe/T/Examples/GrindCheckers/LinarithDirect/WasmGuest/build_wasm.py \
  --verify-deterministic --no-emit-lean
```

### 4. Reproducible 4-Way Pinned Benchmarks (`grind` vs. `FastInterp` vs. x86-64 JIT vs. `clang -O3`)

[`BenchHarness.lean`](BenchHarness.lean) (`M3`-clean, arch-free) and
[`bench/grind_checkers/`](../../../../bench/grind_checkers/) provide single-core `taskset`-pinned
4-way harnesses timing tactic + C++ kernel `Environment.addDeclCore`, verified `FastInterp Pack64`,
`LeanQbeNative` W^X JIT (`runAttested` / `Code.run`), and C99 `-O3` reference ceilings:

```bash
python3 -B bench/grind_checkers/run_4way_grind_bench.py --standalone lfk    # LFK1 + ORD1 (G1)
python3 -B bench/grind_checkers/run_4way_grind_bench.py --standalone ac     # AC01 (G3)
bash bench/grind_checkers/run_cc_bench.sh                                   # CC01 (CC1)
bash bench/grind_checkers/run_linarith_direct_bench.sh                      # LFK1-Direct (Meta+Kernel)
python3 -B bench/grind_checkers/run_4way_grind_bench.py --suite lrat        # Attest Pack64 hook vs InterpVM
```

---

## Proven Guarantees, TCB & Explicit Non-Claims

Every theorem listed below is kernel-checked using only Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`, written `≤ std3`; `0` `sorry`, `0` custom axioms, `0` `unsafe`;
[`WasmHost/HostProofs.lean:289`](WasmHost/HostProofs.lean#L289) uses `set_option maxHeartbeats 800000 in`,
with `0` overrides elsewhere in `GrindCheckers/`). Note that `FastInterp` `Verified6` bundles are
conditional on runtime compilation succeeding (`FastInterp.compile = .ok P`) and `hFit < USize.size`.

### 1. Proven Soundness Guarantees by Checker (`≤ std3`)

| Checker / Format | Functions (`HEAD`) | Realizations & Execution | Headline Theorems & Bridges |
| :--- | :--- | :--- | :--- |
| **`Linarith` (`LFK1`, `0x314B464C`)** | `17` (`10` C0 + `7` `LcnfC0BigNum`, `0` ext) | `lfkInterpReal`, `lfkReal` ([`NativeGrindLinarith`](../../Amd64/Examples/NativeGrindLinarith.lean)), `Pack64` + `LimbKernel` | `lfkModule_ok`, `lfk_callSpec{,_canon3Buf}`, `farkas_unsat_sound`, `lfk_unsat_sound`, `lfk_unsat_sound_fastinterp`, `lfkX64_spec` → `hypsHoldK ctx prob.n → False` in `[IntModule α] [OrderedAdd α]` |
| **`Order` (`ORD1`, `0x3144524F`)** | `4` C0 (`0` ext, no cert) | `orderInterpReal`, `orderReal` ([`NativeGrindLinarith`](../../Amd64/Examples/NativeGrindLinarith.lean)), `Pack64` | `orderModule_ok`, `order_callSpec{,_canon3Buf}`, `bellman_ford_unsat_sound`, `order_neg_cycle_sound{,_fastinterp}`, `orderX64_spec` → `orderHypsHoldK ctx prob.n → False` in `[Ring α] [OrderedRing α]` |
| **`AC` (`AC01`, `0x31304341`)** | `15` C0 (`0` ext, `0` BigNum) | `acInterpReal`, `acVerified6`, test `acReal` ([`GrindCheckersACX64`](../../../../LeanQbeTest/T/GrindCheckersACX64.lean)) | `acModule_ok`, `ac_callSpec`, `ac_spec6At`, `ac_norm_{eq,a,ac,acd,aci,acdi}_sound`, `ac_chain{,_unsat}_sound`, `ac_fastinterp_{sound,norm_eq_sound,chain_sound}`, `ac_x64_{spec,consistent,exists_returns}` → `Init.Grind.AC` |
| **`CC` (`CC01`, `0x31304343`)** | `14` C0 (`0` ext, empty cert) | `ccInterpReal`, `ccVerified6`, test `ccReal` ([`GrindDirectCCTest`](../../../../LeanQbeTest/T/GrindDirectCCTest.lean)) | `ccModule_ok`, `cc_callSpec`, `cc_spec6At`, `cc_eq{,_typed,_typed_shared}_sound`, `cc_diseq_sound`, `cc_fastinterp_{eq,eq_typed,diseq_unsat}_sound`, `cc_x64_{spec,eq_sound,diseq_sound}` → `Sorts : Nat → Type u` |
| **`WasmHost` (generic TOCTOU kit)** | `1` C0 wrapper (`2` ext before link) | Parametric over any acyclic `WModule` + verified `CheckerBytesSpec` C0 checker | `grind_wasm_host_wp`, `mkGrindWasmHostMod_ok`, `grindWasmLinkedMod_ok` (`0` solver WP LOC via `T.Wasm.lowerModule_moduleOk`), `grindWasm_callSpec{,_canon3Buf}`, `grindWasm_spec6At`, `grindWasm_fastinterp_rc_sound` |
| **`LinarithDirect` (`LFK1-Direct`)** | `114` (`96` Wasm + `17` `lfk` + `1` host, `0` ext) | `lfkDirectInterpReal`, `lfkDirectVerified6`, test `lfkDirectReal` (`25` shards, `1,448 B` x64 stack, [`GrindDirectLinarithTest`](../../../../LeanQbeTest/T/GrindDirectLinarithTest.lean)) | `simplexWMod_{valid,acyclic}`, `lfkDirectHyps`, `lfkDirectFlatMod_ok`, `lfk_direct_unsat_sound`, `lfk_direct_fastinterp_sound`, `lfk_direct_x64_{spec,sound}`, `test_lfk_direct_open_term` → `hypsHoldK ctx prob.n → False` *(conditional on uninstantiated hypothesis `hObs : lfkDirectPost ...`; discharging `hObs` requires `runAttested` or `FastInterp`)* |

### 2. Exact Trusted Computing Base (TCB) per Execution Mode

| Execution Mode | Axioms Minted | Exact Trusted Computing Base (TCB) |
| :--- | :---: | :--- |
| **`runExec` `.kernelOnly`** | **`0`** (`≤ std3`) | Lean 4 kernel + `QbeUnit`/`NativeProc`/`Func.wp`/`interpFlatCallKernel` + wire denotations (`hypsHoldK`, `orderHypsHoldK`, `denoteGoalLhsK`/`RhsK`). **Zero** Lean compiler/runtime, C, or CPU-ISA trust (fuel-bounded; practical for small inputs) |
| **Standalone `FastInterp` (`runFastInterpPacked*`)** | **`0`** (`≤ std3`) | Lean 4 kernel (`0` custom axioms for all `*_fastinterp_*` theorems) + wire denotations; compiled execution trusts Lean compiler/runtime + `ByteArrayLE` (`4` `@[extern c inline]` polyfills, `26` C lines in [`ByteArrayLE.lean`](../../FastInterp/ByteArrayLE.lean)) + out-of-kernel `opt_pack64_c.py` C rewrite. **Zero** C loader or CPU-ISA trust |
| **`runExec` `.interpOnly`** *(or `.auto` fallback)* | **`1`** (`_interp_obs`) | `std3` + `1` narrow `_interp_obs` axiom + [`LeanQbeAttest.lean`](../../../../attest/LeanQbeAttest.lean) (`150/150` code lines, `1` `.axiomDecl` site) + [`Std3GuardElab.lean`](../../Native/Std3GuardElab.lean) + pure `Native/` interpreter + Lean compiler/runtime. **Zero** C loader or CPU-ISA trust when no `InterpHook` is installed; note that `LeanQbe.Attest.setInterpHook` is **trust-bearing** (`LeanQbeAttest` trusts any installed hook's `(rc, outs)` verbatim without re-running `interpFlatCallBA`, so installing `pack64InterpHook` adds `Pack64VM` + `ByteArrayLE` to the `_interp_obs` TCB) |
| **`runExec` `.nativeOnly` / `.auto` (x86-64 JIT)** | **`1`** (`_native_obs`) | All `.interpOnly` attestation TCB (minus `Interp*`) **plus** [`LeanQbeNative.lean`](../../../../native/LeanQbeNative.lean) (`23/40` C lines, strict `W^X` `mmap`/`mprotect`), OS/physical x86-64 CPU, and pinned `Amd64.Native.byteSem` (`Kraken.X64` + Intel XED tables) |
| **`probeExec` / `probeExecBatch`** | **`0`** | Same execution stack as `runExec`, but **never mints an axiom** (results cannot close Lean proof goals without a separate verified checker) |

### 3. Explicit Non-Claims & Scope Limits

- **Not yet integrated into Lean core `grind`:** These modules are standalone verified checkers,
  direct solvers, open-term soundness bridges, and benchmarks under `LeanQbe/T/Examples/GrindCheckers/`.
  They are **not** wired into Lean 4's core `grind` tactic driver, and only specific `O(1)`
  hypothesis normalization helpers exist in [`Linarith/Norm.lean`](Linarith/Norm.lean) today.
- **Unmerged `grind` theories at `HEAD`:** Although [`BenchHarness.lean`](BenchHarness.lean) and
  [`run_4way_grind_bench.py`](../../../../bench/grind_checkers/run_4way_grind_bench.py) already carry
  problem generators for `G2` (`CommRing`), `G4` (`Cutsat`/LIA), and `G5` (`Field`), **`CommRing`,
  `Cutsat`, and `Field`/`NormNum` checkers are NOT merged at `HEAD`** — only `Linarith`/`Order`
  (`G1`), `AC` (`G3`), `CC` (`CC1`), and `WasmHost` + `LinarithDirect` (`LFK1-Direct`) exist today.
- **Soundness only — no completeness, liveness, or performance proof:** Returning `rc = 0`
  (reject / `UNKNOWN` / insufficient scratch / overflow / Wasm trap or OOF) is always permitted.
  `ORD1` fails closed on `i64` relaxation overflow; `LFK1` checks finite `i64` problem coefficients
  with arbitrary-precision Farkas weights; `CC01` covers ground multi-sorted `ATOM`/`APP1`/`APP2`
  DAGs (uncurried n-ary terms require currying); `simplex_core.hpp` caps exact `BigUInt` promotion
  at `24` limbs (`768` bits) and `200,000` pivots, failing closed to `rc = 0` on exhaustion.
- **x86-64 `byteSem` only, test-scoped certs, & no `Claims/` hubs yet:** Only `lfkReal`/`orderReal`
  reside in library module [`NativeGrindLinarith.lean`](../../Amd64/Examples/NativeGrindLinarith.lean);
  `acReal`, `ccReal`, and `lfkDirectReal` currently live in `LeanQbeTest/T/`, all `5` x86-64 certs
  use `(hints := live)`, and no AArch64 `NativeGrind*` realizations or `LeanQbe/Claims/` audit hubs
  exist yet (AArch64 and other hosts execute via verified `FastInterp` / `.interpOnly` / `.kernelOnly`).
- **Wasm guest provenance (`LinarithDirect`):** `materialize_wasm_mod!` ([`WasmElab.lean`](WasmHost/WasmElab.lean))
  decodes `simplexWasmBytes` in `MetaM` and kernel-proves `validateModule simplexWMod = true` and
  `wasmAcyclic simplexWMod = true` (`≤ std3`), without a separate kernel binary-decode equality
  `decodeNormalizeWasm ... = .ok simplexWMod`. Because `lfk_direct_*_sound` relies solely on SFI
  isolation of `simplexWMod` and the verified `lfk_check_bytes` checker against untouched host
  `prob`, bugs in `clang++`, `wasm-ld`, `build_wasm.py`, or `decodeNormalizeWasm` can only trigger
  safe `rc = 0` rejection — never an unsound proof of `False`.
- **Shared TCB:** Extended C0 has no independent C99 semantics (proofs verify the elaborated SSA IR
  directly); wire denotations (`hypsHoldK`, `orderHypsHoldK`, `denoteGoal*K`), Lean's kernel,
  `Kraken.X64`/XED, and the untrusted C99 benchmark baselines (`lfk_order_ref.c`, `ac_bench.c`,
  `cc_bench.c`) sit outside the proofs.

---

## Grounded Metrics & Empirical Benchmarks

All timings below are **empirical only** (not formally proved), cited directly from the single-core
pinned benchmark runs recorded in the listed merge commits at `HEAD` (not re-run on this docs-only
branch):

| Suite / Commit | Workload | `grind` Baseline | Verified `FastInterp` (`Pack64`) | Verified x86-64 JIT (`byteSem`) | Notes / Verification |
| :--- | :--- | :---: | :---: | :---: | :--- |
| **`LinarithDirect`** (`b0bbc007b` / `d94eba6d1`, [`run_linarith_direct_bench.sh`](../../../../bench/grind_checkers/run_linarith_direct_bench.sh), CPU 0, Meta+Kernel) | `Linarith_20` / `35` / `50` | `137.06 ms` / `3,348.04 ms` / **`TIMEOUT >45 s`** | `19.90 ms` (**`6.9×`**) / `26.74 ms` (**`125.2×`**) / `169.02 ms` (**`>266×`**) | `6.61 ms` (**`20.7×`**) / `12.23 ms` (**`273.7×`**) / `32.82 ms` (**`>1,371×`**) | `0` Lean Meta solver time, `0` cert from Lean; `lin_bigchain3_85` (3-limb BigNum): `864.43 ms → 126.69 ms` JIT (**`6.8×`**); SAT cases `rc = 0`; `16/16 ≤ std3` |
| **`Linarith` & `Order`** (`5cead70b3` / `32708d079`, [`run_4way_grind_bench.py`](../../../../bench/grind_checkers/run_4way_grind_bench.py) `--standalone lfk`) | `LFK1` + `ORD1` scaling | Kernel replay | Verified `Pack64` (+ `LimbKernel`) | Up to **`233×`** vs. `grind` *(headline in `5cead70b3`)* | `LimbKernel` auto-recognizes `bn_add` in `lfkUnit.mod`; `28` headlines `≤ std3` |
| **`AC`** (`7166a2cab` / `edd4ea08f`, [`run_4way_grind_bench.py`](../../../../bench/grind_checkers/run_4way_grind_bench.py) `--standalone ac`) | `ACNorm_n` + `ACChain` | Kernel replay | Up to **`150.9×`** E2E vs. `grind` | Up to **`151.4×`** E2E vs. `grind` | `47×–151×` range (`7166a2cab`); pure `u32`/`u64`, `0` BigNum; `24/24 ≤ std3` |
| **`CC`** (`430717746` / `b3191fdf0`, [`run_cc_bench.sh`](../../../../bench/grind_checkers/run_cc_bench.sh)) | `Diamond_10`; `EufChain_500`, `BinLadder_500`, `Diamond_50` | Kernel / Tac+K (`grind` fails on `500`/`50`) | Verified `Pack64` parity | **`4.5×`** E2E vs. `grind` K (**`6.5×`** Tac+K) on `Diamond_10`; **`<0.09 ms`** JIT on `500`/`50` | Empty `cert`; `18/18 ≤ std3` |
| **`AttestBridge` `Pack64` hook** (`e9ec84936` / `05aa77604`, [`run_4way_grind_bench.py`](../../../../bench/grind_checkers/run_4way_grind_bench.py)) | `LratBytes` `16..192`c baseline | — | **`61×–82×`** vs. legacy `InterpVM` | — | Drop-in `.interp` speedup via `pack64InterpHook` |

- **Live artifact footprint at `HEAD`:** `44` pure-C0 functions (`10` `Lfk` + `4` `Order` + `15` `AC`
  + `14` `CC` + `1` `WasmHost`) + `7` reused `LcnfC0BigNum` functions + `96` normalized Wasm guest
  functions. `simplex_guest.wasm` is `10,921 B` (`95` raw → `96` normalized fns, `28/28` native
  ASan+UBSan tests); `lfkDirectCert` compiles `114` fns into `13,367` x86-64 directives and a
  `47,658 B` `byteSem` image (`1,448 B` entry stack bound in [`Sigs.lean`](../../../../LeanQbeTest/T/GrindDirectLinarith/Sigs.lean))
  with **`0` solver WP LOC** (`343` glue/proof LOC in `DirectProc` + `DirectFlat`).

---

## Layout & Further Reading

| Path | Contents |
| :--- | :--- |
| [`Linarith/`](Linarith/) (`10` `.lean`, `6,920` LOC) & [`NativeGrindLinarith.lean`](../../Amd64/Examples/NativeGrindLinarith.lean) (`106` LOC) | `Wire`, `Bytes`, `LfkProgram`, `LfkProofs{,I128,Bn}`, `OrderProgram`, `OrderProofs`, `Proc`, `Norm`, and closed x86-64 `lfkReal`/`orderReal` |
| [`AC/`](AC/) (`8` `.lean`, `4,550` LOC) & [`CC/`](CC/) (`6` `.lean`, `4,363` LOC) | `AC`: `Wire`, `Bytes`, `Elab`, `Program` (`15` fns), `Proofs1..3`, `Proc`; `CC`: `Wire`, `Program` (`14` fns), `Proofs1..3`, `Proc` |
| [`WasmHost/`](WasmHost/) (`5` `.lean`, `2,303` LOC) & [`LinarithDirect/`](LinarithDirect/) (`6` files, `3,501` LOC) | Reusable TOCTOU wrapper (`HostProgram`, `HostProofs`, `HostCompose`, `WasmElab`, `FlatElab`), C++20 Dual-Simplex Wasm guest (`WasmGuest/{simplex_core.hpp,simplex_wasm_guest.cpp,build_wasm.py}`), `GuestBytes`, `DirectProc`, `DirectFlat` |
| [`BenchHarness.lean`](BenchHarness.lean) (`482` LOC) & [`bench/grind_checkers/`](../../../../bench/grind_checkers/) (`14` files, `5,472` LOC) | Shared `G1..G5` problem generators & timing harness, `run_4way_grind_bench.py`, `run_cc_bench.sh`, `run_linarith_direct_bench.sh`, `{BenchExec,BenchKernel,AcBench,AcFiBench,CcBench,CcFiBench}.lean`, and C99 refs |
| `LeanQbeTest/T/Grind*` (`31` `.lean`, `2,551` LOC) | [`GrindLinarithTest`](../../../../LeanQbeTest/T/GrindLinarithTest.lean), [`GrindCheckersACX64{,Test}`](../../../../LeanQbeTest/T/GrindCheckersACX64.lean), [`GrindDirectCCTest`](../../../../LeanQbeTest/T/GrindDirectCCTest.lean), [`GrindDirectLinarithTest`](../../../../LeanQbeTest/T/GrindDirectLinarithTest.lean), and [`GrindDirectLinarith/`](../../../../LeanQbeTest/T/GrindDirectLinarith/) (`Sigs` + `25` `CertS00..24` shards) |

**Further reading:** [LeanQbe-README.md](../../../../LeanQbe-README.md) ·
[LeanQbe/T/README.md](../../README.md) · [Frontend/C0/README.md](../../Frontend/C0/README.md) ·
[Wasm/README.md](../../Wasm/README.md) · [FastInterp/README.md](../../FastInterp/README.md) ·
[Arisca/README.md](../Arisca/README.md) · [Cec/README.md](../Cec/README.md) ·
[LratBytes/README.md](../LratBytes/README.md) · [docs/details_and_claims.md](../../../../docs/details_and_claims.md) ·
[docs/benchmark_provenance.md](../../../../docs/benchmark_provenance.md).
