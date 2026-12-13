# LeanKernel Port & Verified Kernel-Reduction Acceleration (`LeanQbe/T/Examples/LeanKernel`)

This directory contains two related components targeting Lean `4.37.0-nightly-2026-11-08`
(LP64 Linux on x86-64 and AArch64):

1. **LeanKernel Port (`Runtime/`, `Core/`, `Env/`):** an Extended C0 port of the core Lean 4
   kernel data structures and reduction routines, matching upstream `lean.h` object layouts and
   verified with `FrameCalc` separation-logic weakest preconditions (`<= std3` axioms, `0`
   `sorry`).
2. **Kernel Reduction Acceleration (`Accel/`):** a verified bytecode VM (`CoreVM`), verified
   AArch64 and x86-64 JIT backends (`JitA64/`, `JitX64/`), a read-only Lean kernel hook
   (`Accel/Hook/`), and a swapped-`leanchecker` test harness (`test/lean_kernel/`) that
   accelerates ground `runSafeLqb0` reductions inside `type_checker::whnf_core` while preserving
   definitional soundness (`Kernel_accel ⊆ Kernel_0`).

---

## 1. Directory Layout

### Kernel Port (`Runtime/`, `Core/`, `Env/`)
- **`Runtime/` (`14` files):** Lean `4.37.0` LP64 `lean_object` headers and reference counting
  (`LeanObj.lean`, `ObjectRef.lean`: persistent `m_rc == 0`, ST `> 0`, and sticky/MT `< 0`),
  GMP/multi-limb `Nat` bridge (`MpzBridge.lean`), growable buffers (`Buffer.lean`), `RbMap`
  (`RbMap.lean`), `HashMap` (`HashMap.lean`), specs (`Spec.lean`), proofs (`Proofs*.lean`), and
  closed certificate (`Cert.lean`).
- **`Core/` (`16` files):** `Name.lean`, `Level.lean`, `Expr.lean` (matching Lean `4.37.0`
  64-bit `Expr.Data` layout), `ExprEq.lean`, `Abstract.lean`, `Instantiate.lean`,
  `Replace.lean`, specs (`Spec.lean`), proofs (`Proofs*.lean`), and closed certificate
  (`Cert.lean`).
- **`Env/` (`7` files):** `Decl.lean` (`ConstantInfo` variants `0..7`), `Environment.lean`
  (currently backed by an internal C0 `RbMap`), `WhnfCore.lean` (iterative, fuel-bounded
  βδιζ `whnf_core`, `unfold_definition`, `is_def_eq_core`, 15 `Nat.*` literal reductions, and
  `String` literal-to-ctor conversion), specs/proofs/certificate (`Spec.lean`, `Proofs*.lean`,
  `Cert.lean`).

### Kernel Acceleration (`Accel/`)
- **Shared specification & front door (`Accel/*.lean`):**
  - `Lqb0.lean`: 64-bit word-aligned `LQB0` / `"LQBA"` (`0x4142514C`) wire format (`30` opcodes,
    `6`-register ABI `(inPtr, inLen, outPtr, outLen, scrPtr, scrLen) -> rc`), `SizedBytes`
    (`encodeBytesNat`), and `FlatMod0` decoder/encoder.
  - `InterpSpec.lean`: pure-`Nat` / `List` reference interpreter (`stepMod0`, `runSteps`,
    `runSafeMod0`, `runSafeLqb0`).
  - `EvalFuelFree.lean`: constructive fuel search (`evalFuelFree`), definitional proof
    irrelevance (`evalFuelFree_irrel`), and propositional bridge (`evalFuelFree_eq_of_runSafe`).
  - `SfiWrap.lean`: unconditional inline software fault isolation (`sfiWrap`) inserting bounds
    and recursion-depth checks so native execution cannot fault or exceed bounds.
  - `Det.lean`: `Lqb0.Wp` weakest-precondition semantics and singleton determinism
    (`soundOutcome_det`, `soundInterp_det`, `evalFuelFree_eq_soundOutcome`), decoupling the
    reference interpreter from any verified VM or JIT backend.
  - `FromRB64*.lean`: lowering from LeanQbe's `FastInterp.RB64` IR into `LQB0` with soundness
    proofs (`compileQbeToLqb0_sound_acyclic`, `compileQbeToLqb0_evalFuelFree_acyclic`).
  - `Proofs.lean`, `Cert.lean`: `S0` soundness proofs and closed certificate.
- **Verified VM (`Accel/CoreVM/`, `8` files):** closed C0 interpreter (`lqb0_validate_mod`,
  `lqb0_exec`, `lqb0_load_le`) refined against `InterpSpec.runSafeLqb0` (`0` externs, `0`
  syscalls, `0` stackalloc).
- **Read-only kernel hook (`Accel/Hook/`, `14` files):**
  - `Codec.lean`: `lk_accel_hook.h` matching `lean.h` LP64 layouts and read-only `lean_object*`
    / `Mpz` / `Nat` / `String` / `SizedBytes` primitives (`0` refcount mutations, `m_rc == 0`
    safe), plus `C0MultiHeap` marshalers used by `LK-3c` tests.
  - `EnvPinned.lean`: read-only `Name` / `Level` / `Expr` equality (with `MData` transparency),
    `ConstMap` (`PHashMap` + `ImportedTree` / `ConstTrie`) lookup, and `lk_ro_verify_env_pinned`.
  - `Dispatch.lean`: `lk_ro_extract_nat_lit`, `lk_ro_recognize_trigger`, `lk_hook_prepare_ro`,
    and `lk_hook_eval_ro` (wiring directly into `CoreVM.lqb0_exec`).
  - `Spec.lean`, `SpecEnv.lean`, `Proofs*.lean`, `Cert.lean`: read-only separation-logic specs
    (`Eq m_ro` preserved unchanged), `WP` proofs, tamper-rejection theorems over
    `SpecEnv.roVerifyEnvPinnedPure`, concrete `Mem 64` non-vacuity witness
    (`nv_lk_hook_eval_ro_sat`), and `#assert_std3` guards.
- **Verified JIT backends (`Accel/JitCommon/`, `4` files; `Accel/SfiWrapC0/`, `4` files;
  `Accel/JitA64/`, `16` files; `Accel/JitX64/`, `17` files):**
  - `JitCommon/` provides the arch-parametric fuel-metered 6-register JIT ABI (`jitAbiFuel`,
    purely structural `jitFuelDomTotal`, total 3-way `JitExecRel3`), `JitEmitMeta` Stage T2
    contract (`JitEmitMetaRelOf`), and `JitBackend` unconditional reflection
    (`emitC0_meta_returns_ok_reflect`).
  - `SfiWrapC0/` provides the shared strictly-linear `O(total_words)` `15`-function C0 `LQBA`
    validator and `sfiWrap` materializer (`sfi_materialize_mod`) reused by both JIT emitters.
  - `JitA64/` contains the verified `LQBA -> AArch64` lowering (`Lower.lean`, `Proofs*.lean`,
    `Cert.lean`) and the `30`-function C0 byte emitter (`jita64_emit`, unified 6-arg Stage T2 ABI).
  - `JitX64/` contains the verified `LQBA -> x86-64` lowering (`Lower.lean`, `Proofs*.lean`,
    `Cert.lean`), the `31`-function C0 byte emitter (`jit_x64_emit_lqb0`, unified 6-arg Stage T2
    ABI with `work_cap_bytes` and 32B `JitEmitMeta` readback in `work_ptr[0..3]`), and its closed
    SysV x86-64 `qbe_realize` certificate (`EmitC0X64SegCert.lean`, `EmitC0X64Real.lean`,
    `EmitC0Cert.lean`).

### Tooling & Test Suites
- **`test/lean_kernel/build_swapped_toolchain.sh`:** builds an isolated copy of the active Lean
  sysroot whose `bin/leanchecker` is statically relinked with `ld.lld --wrap=` around
  `lean::type_checker::whnf_core` (plus stats counters), compiling `lkHookDispatchMod` and the
  build-time pinned-environment DAG.
- **`test/lean_kernel/run_lk_test_matrix.py`:** runs Stage T0 (10 hostile rejection and corner
  checks) and Stage T1 (9 positive replay, shadow-differential, and warmed benchmark checks),
  writing `test/lean_kernel/STAGE_T0_T1_REPORT.md`.
- **`LeanQbeTest/T/Lk*.lean`:** Lean-side unit, dual-arch, ABI oracle, differential, and
  `#assert_std3` suites (`Lk2a*`, `Lk2b*`, `Lk2c*`, `LkS0AccelTest`, `LkS1HookTest`,
  `LkM1CoreVm*`, `LkM2JitA64Test`, `LkM2JitX64Test`, `LkM2cJitA64EmitC0Arm64*`,
  `LkM2dJitX64EmitC0X64Test`).

---

## 2. Semantics & Determinism Justification (`Kernel_accel ⊆ Kernel_0`)

The acceleration hook does not add new axioms or change Lean's typing rules. It only accelerates
definitional reduction (`whnf_core`) of closed ground applications of `runSafeLqb0`:

```lean
runSafeLqb0 (prog inBuf scrLen fuel : Nat) : Res (Nat × Nat)
```

- **Why `runSafeLqb0` rather than `evalFuelFree` is hooked:** `evalFuelFree` passes an opaque
  theorem (`fuelAcc : Acc fuelStepRel 0`) to `Acc.rec`. Lean's upstream kernel (`Kernel_0`) does
  not unfold `thmInfo`, so `evalFuelFree ... = res` does not reduce definitionally by `rfl`.
  By contrast, `runSafeLqb0` is a transparent `def` that reduces by `rfl` in `Kernel_0`.
  Hooking `runSafeLqb0` preserves literal inclusion `Kernel_accel ⊆ Kernel_0`, and proofs that
  want a fuel-free statement compose propositionally via:
  ```lean
  evalFuelFree_eq_of_runSafe :
    runSafeLqb0 prog inBuf scrLen (2 ^ e) = .ok res →
    ∀ h, evalFuelFree prog inBuf scrLen h = res
  ```
- **Determinism bridge (`Accel/Det.lean`):** `runSafeLqb0` is linked to weakest-precondition
  semantics (`Lqb0.Wp` / `CallSpec`). Any verified runner (whether `CoreVM.lqb0_exec` or native
  code emitted by `Jit{X64,A64}`) that satisfies `CallSpec` must agree on the unique result
  (`soundOutcome_det` / `soundInterp_det`), without requiring a lockstep bisimulation against
  Lean's kernel reducer.
- **Fail-closed fallback:** whenever a term does not match, is not ground, fails `EnvPinned`,
  fails module validation, runs out of fuel, or traps, the hook returns control to vanilla
  `whnf_core`.

---

## 3. Trigger Recognition (`lk_ro_recognize_trigger`) & `EnvPinned`

### `lk_ro_recognize_trigger(expr_o, rsl_name, out)` (`Accel/Hook/Dispatch.lean`)
A strictly read-only, `0`-stackalloc C0 function that inspects a Lean `Expr` pointer (`expr_o`)
without modifying `m_rc` or any heap memory (safe for persistent `m_rc == 0`, ST, and MT
objects), and populates a caller-owned `LkHookTrigger` struct:

1. **Zero-init & fail-closed output:** checks `out != NULL`, clears all fields of `*out`
   (`kind = LK_TRIG_NONE`, all payload fields `0`).
2. **Outer `Expr.app` check:** verifies `expr_o` is a non-null, even-aligned heap pointer with
   `m_tag == LK_H_EXPR_APP` (`5`). Otherwise returns `LK_HOOK_ERR_NOT_TRIGGER` (`1`).
3. **Groundness check (`Expr.Data`):** calls `lk_ro_expr_is_ground(expr_o)`, which reads the
   64-bit `Expr.Data` word at `o + 8 + num_objs * 8` and checks:
   ```c
   (data & 0xFFFFFF0000000000ULL) == 0ULL
   ```
   Bits `40..63` pack `hasFVar` (40), `hasExprMVar` (41), `hasLevelMVar` (42), `hasLevelParam`
   (43), and `looseBVarRange` (44..63); `Proofs.exprDataIsGround_iff` proves this mask equals
   zero iff all four flags are false and `looseBVarRange == 0`. If non-zero, returns
   `LK_HOOK_ERR_NON_GROUND` (`2`).
4. **Exact 4-argument application spine:** peels four nested `LK_H_EXPR_APP` nodes (`a3`, `a2`,
   `a1`, `a0`) and verifies the head is `LK_H_EXPR_CONST` (`4`) with an empty universe-level
   list (`LK_H_LIST_NIL == 1ULL`) and name equal to `rsl_name` via `lk_ro_name_eq`. Any
   mismatch returns `LK_HOOK_ERR_NOT_TRIGGER` (`1`).
5. **Literal extraction:** calls `lk_ro_extract_nat_lit` on each of `a0..a3` (requiring
   `Expr.lit` tag `9` wrapping `Literal.natVal` tag `0`, yielding raw `Nat` object pointers
   `prog_nat`, `inbuf_nat`, `scr_nat`, `fuel_nat`). Any failure clears `*out` and returns
   `LK_HOOK_ERR_BAD_NAT` (`4`).
6. **`u64` & bounds decoding:** converts `scr_nat` and `fuel_nat` via `lk_ro_nat_to_u64` (valid
   small scalar `< 2^63` or canonical 1-limb `LkHookMpz`), and enforces
   `scr_len <= LK_LQB0_MAX_ARENA_LEN` (`256 MiB`). `prog_nat` and `inbuf_nat` remain arbitrary-size
   `Nat` object pointers (later decoded by `lk_ro_sized_bytes_copy`). On success, sets
   `out->kind = LK_TRIG_RUN_SAFE_LQB0` (`1`) and returns `LK_HOOK_ERR_OK` (`0`).

`lk_ro_recognize_trigger` assumes the host has already normalized the 4 arguments to `Nat`
literals (in the shim, this happens only after the O(1) spine check, groundness check, and
cached `EnvPinned` check succeed).

### `lk_hook_prepare_ro` & Axiom / Environment Pinning (`EnvPinned`)
`lk_hook_prepare_ro(env, expr_o, cfg, wl, trig)` runs `lk_ro_recognize_trigger` followed by
`lk_ro_verify_env_pinned(env, cfg->pins, cfg->num_pins, wl)`.

How axioms and definitions are checked:
- **Inside `runSafeLqb0`'s transitive closure (`579` pinned constants):**
  `runSafeLqb0` depends on only two standard axioms: `[propext, Classical.choice]`. Its closed
  transitive dependency graph (seeded with `runSafeLqb0`, `Nat`, `Prod`, `Res` and walking
  `defn.all`, `induct.{all,ctors}`, `ctor.induct`, and `rec.rules[].{ctor,rhs}`) consists of
  `2` axioms (`propext`, `Classical.choice`), `116` theorems, `321` safe `defn`s, `49`
  `induct`s, `72` `ctor`s, and `19` `rec`s (`0` `opaque`/`quot`).
  - At build time, `build_swapped_toolchain.sh` rejects unsafe/non-safe declarations and emits
    the exact expected `ConstantInfo` DAG into `lk_trusted_pins.c`.
  - At runtime, `lk_ro_verify_env_pinned` checks every pin in `env` (`map₂` local `PHashMap`
    first, then `map₁.tree` `ImportedTree`, failing closed on missing entries or unforced
    `Thunk`s):
    - `LK_PIN_KIND_DEFN`: requires `LK_CINFO_DEFN`, `safety == safe`, and exact structural match
      on `ConstantVal`, `value`, `ReducibilityHints`, and `all` (cannot be shadowed by an axiom
      or modified in value/hints).
    - `LK_PIN_KIND_INDUCT` / `CTOR` / `REC`: requires exact tag, `isUnsafe == 0`, constructors,
      and recursor rules.
    - `LK_PIN_KIND_THM_OR_STUB`: accepts `thmInfo` (tag `2`) or a safe `axiomInfo` stub (tag
      `0`, `isUnsafe == 0`, used by Lean's module system for pruned theorems) with exact
      `ConstantVal.{name, levelParams, type}`.
- **Outside `runSafeLqb0` (the user module being checked):**
  The hook does not check the user module's axioms. It only evaluates a closed definitional
  reduction of `runSafeLqb0` and returns a constructor expression `Res.ok (Prod.mk rc out)`.
  Any `sorryAx` or custom axiom in the user's proof term remains visible to Lean's kernel,
  `#print axioms`, and `#assert_std3`.

---

## 4. Kernel Integration Design (`try_reduce_accel`)

The kernel integration is designed as a single optional hook in `type_checker::whnf_core` so
that neither upstream `src/kernel/*.cpp` nor the `LeanKernel/{Runtime,Core,Env,TypeChecker}/`
port needs `Accel/` dependencies or OS syscalls (`mmap`/`mprotect`):

```cpp
// Single touchpoint in type_checker::whnf_core (pure kernel default: g_accel_hook == nullptr)
using accel_hook_fn = bool (*)(type_checker & tc, expr const & e, expr & out);
inline accel_hook_fn g_accel_hook = nullptr;

expr type_checker::whnf_core(expr const & e, bool cheap_rec, bool cheap_proj) {
    if (g_accel_hook && is_app(e)) {
        expr accel_res;
        if (g_accel_hook(*this, e, accel_res))
            return accel_res;
    }
    // ... unchanged whnf_core ...
}
```

Outside the kernel, one self-contained glue TU connects that hook to the verified `Accel/`
libraries:

1. **Fast O(1) pre-filter** (stripping `MData` on the 4-arg `App` spine) + **O(1) groundness
   check** (`lk_ro_expr_is_ground`) before any `tc.whnf` call.
2. **Per-`ConstMap` verified LRU cache** (mutex-protected, retaining a reference to `ConstMap`
   to prevent pointer-reuse ABA): on cache miss, forces lazy `ImportedTree` thunks along pinned
   paths via `lean_thunk_get` + acquire fence, verifies every pin through
   `lean_environment_find` (covering `ImportedConsts.cache?` `LookupCache` parity), and runs
   verified `lk_ro_verify_env_pinned`.
3. **Argument normalization** (`lk_normalize_nat_arg`, O(1) fast path for existing `Nat`
   literals / `Nat.zero`, else `tc.whnf`) under C++ RAII (`LkInHookGuard`, `LkExprRet`,
   heap-backed TLS buffers with `< 1024 B` stack frame in `__wrap_whnf_core` checked by
   `objdump`).
4. **Verified execution backend (1-function swap):**
   - **Stage T1 (implemented today in `build_swapped_toolchain.sh`):** invokes `lk_hook_eval_ro`
     -> verified `CoreVM.lqb0_exec` (growing `work_buf` on `LK_HOOK_ERR_BUF_OVERFLOW` up to
     `maxArenaLen + 1 MiB`), and builds `Res.ok (Prod.mk rc out)` via O(N) GMP `__gmpz_import`.
   - **Stage T2 (verified unified emitters ready for `W^X` drop-in):** replaces `CoreVM.lqb0_exec`
     with the verified unified 6-arg Stage T2 C0 emitters (`jit_x64_emit_lqb0` on x86-64,
     `jita64_emit` on AArch64, both returning `rc ∈ {0, 1, 2, 3}` and 32B `JitEmitMeta`
     `[totalBytes, effOutLen, effMaxDepth, validHeader]` in `work_ptr[0..3]`) + a ~25–30 line
     `W^X` trampoline (`mmap(RW)` -> emit -> `mprotect(RX)` [+ `__builtin___clear_cache` on
     AArch64] -> fuel-metered 6-arg C ABI call with dirty-arena tail zeroing, cached by program
     bytes).

Until the optional hook is wired directly into `LK-3c` (or proposed upstream), Stage T1 uses
`ld.lld --wrap=_ZN4lean12type_checker9whnf_coreERKNS_4exprEbb` with a non-trivial 8-byte C++
return wrapper `LkExprRet` via `__asm__` symbol aliases (matching both x86-64 SysV `%rdi` and
AArch64 AAPCS64 `x8` `sret` conventions, with zero libstdc++ runtime symbol dependencies).

---

## 5. Current Status, TCB Boundaries, & Open Gaps

### Implemented & Verified on `main`
- **`Runtime/` (`LK-2a`), `Core/` (`LK-2b`), `Env/` (`LK-2c`):** compiled and verified
  (`<= std3`, `0` `sorry`), with live `<lean/lean.h>` / `libleanshared` ABI checks.
- **`Accel/` S0, `CoreVM` (M1), `FromRB64`, `Hook` (S1):** closed `WP` proofs (`<= std3`),
  `14` tamper-rejection theorems over `SpecEnv.roVerifyEnvPinnedPure`, concrete `Mem 64`
  non-vacuity witness (`nv_lk_hook_eval_ro_sat`), and `LkS1HookTest` 4-way differential parity
  (`FlatInterp`, unfused/fused `RB64`, `PrintC` ASan+UBSan, `PrintCpp`).
- **Stage T0 & T1 (`test/lean_kernel/`):** `10/10` hostile rejection & corner checks (including
  unconfounded tampered `runSafeLqb0` on a valid program, forged wrong RHS with `hook_hits >= 1`,
  forged legacy magic on swapped `leanchecker`, 32-byte multi-limb parity, and 70 KiB `work_buf`
  growth) and `9/9` positive replay/shadow checks (including structural `lk_ro_expr_eq` +
  `is_def_eq` shadow parity on `LkS1HookTest`). See `test/lean_kernel/STAGE_T0_T1_REPORT.md`.
- **Verified JIT backends:** both `JitA64` (`Lower` + `30`-fn `EmitC0` + AAPCS64 realization) and
  `JitX64` (`Lower` + `31`-fn `EmitC0` + SysV x86-64 `qbe_realize` realization) are verified on the
  unified Stage T2 `SfiWrapC0` + `JitEmitMeta` + fuel-metered 6-arg ABI (`<= std3`, `0` cross-ISA
  imports, unconditional two-stage `emitC0_meta_returns_ok_reflect`, closed hypothesis-free E2E
  witnesses).

### Open Gaps & Explicit TCB Notes
- **Kernel port completion (`LK-3a..3c`):** `TypeChecker` (`infer_type`, `is_def_eq`, full
  `whnf`), `Env/UpstreamEnv.lean` (adapting `Env/` from its internal C0 `RbMap` to real Lean
  `ConstMap`), `Inductive`, `Quotient`, and full `libleancpp.a` object swap-in are not yet
  implemented.
- **Stage T2 host wiring:** the `W^X` JIT runner has not yet been wired into
  `build_swapped_toolchain.sh` / `leanchecker`.
- **Stage T1 compilation TCB:** `build_swapped_toolchain.sh` currently emits `lk_hook.c` /
  `lk_hook.h` via untrusted `PrintC` and compiles them with the host C compiler (`cc -O2`),
  rather than linking verified LeanQbe-emitted native objects. The C++ host shim
  (`lk_kernel_shim.cpp`), the pin generator (`lk_trusted_pins.c`), and the planned ~25-line
  `W^X` trampoline are outside the Lean kernel proof.
- **Build-time axiom allowlist check:** the pin generator in `build_swapped_toolchain.sh`
  currently rejects `isUnsafe` on `.axiomInfo` and the closure contains only `propext` and
  `Classical.choice`; adding an explicit `nm ∈ {propext, Classical.choice, Quot.sound}` check
  in the generator is a small remaining hardening item.
- **Benchmark scope:** on `LkS1HookTest` (`T1-2`), warmed alternating runs measure `7.007s`
  upstream vs `6.816s` swapped (`1.03x`), because `LkS1HookTest` contains only 3 tiny 4-byte
  `runSafeLqb0` calls and is dominated by `.olean` loading and 101 other proofs. Larger
  computations (e.g., `T0-10`, 70 KiB output in `1.84s` total) reflect the reduction speedup
  directly.

---

## 6. Build & Test Commands

```bash
# Build verified hook certificate and Lean-side S1 suite
scripts/build_bounded.sh -j 2 -m 24G LeanQbe.T.Examples.LeanKernel.Accel.Hook.Cert --wfail
scripts/build_bounded.sh -j 2 -m 24G LeanQbeTest.T.LkS1HookTest --wfail

# Build and smoke-test swapped leanchecker (Init.Prelude + live runSafeLqb0 trigger)
bash test/lean_kernel/build_swapped_toolchain.sh --mode smoke

# Run full Stage T0 (hostile gate) + Stage T1 (replay, shadow parity, benchmark) matrix
python3 test/lean_kernel/run_lk_test_matrix.py
```
