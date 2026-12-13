# LeanKernel Port & Verified Kernel-Reduction Acceleration (`LeanQbe/T/Examples/LeanKernel`)

This directory contains two related components targeting Lean `4.37.0-nightly-2026-11-08`
(LP64 Linux on x86-64 and AArch64):

1. **LeanKernel Port (`Spec/`, `Runtime/`, `Core/`, `Env/`, `TypeChecker/`):** a 2-layer
   declarative CIC specification (`Spec/`) plus an Extended C0 / C++0 port of core Lean 4 kernel
   data structures, `UpstreamEnv` (`ConstMap`) bridge, `LocalCtx` / `NameGen`, reduction routines,
   and an optional native-acceleration hook for `type_checker::whnf_core`, matching upstream
   `lean.h` object layouts and verified with `FrameCalc` separation-logic weakest preconditions
   (`<= std3` axioms, `0` `sorry`).
2. **Kernel Reduction Acceleration (`Accel/`):** a verified bytecode VM (`CoreVM`), verified
   Mode-S SFI-wrapped JIT backends (`JitA64/`, `JitX64/`), verified Mode-V zero-SFI, zero-fuel
   `Wp`-driven JIT backends (`JitWp/`, `JitWpA64/`, `JitWpX64/`), a read-only Lean kernel hook and
   `<= std3` proof gate (`Accel/Hook/`), verified dual-arch ELF64 native realizations
   (`lk_wp_hook.o` + `jit_wp_emit.o`), and a swapped-`leanchecker` test harness
   (`test/lean_kernel/`) that accelerates ground `runSafeLqb0` and proof-gated `runSafeLqb0Wp`
   reductions inside `type_checker::whnf_core` while preserving definitional soundness
   (`Kernel_accel ⊆ Kernel_0`).

---

## 1. Directory Layout (`211` `.lean` files)

### Declarative Specification & Kernel Port (`Spec/`, `Runtime/`, `Core/`, `Env/`, `TypeChecker/`)
- **`Spec/` (`11` files):** 2-layer declarative CIC specification (`0` `sorry`, `<= std3`, `0`
  `import Lean`):
  - **Layer 1A** (`VName.lean`, `VLevel.lean`, `VExpr.lean`, `VDecl.lean`, `VEnv.lean`,
    `Quot.lean`, `Inductive.lean`, `Typing.lean`): pure declarative CIC environment/typing/def-eq
    judgments (`VEnv.WF`, `VEnv.WFStd3`, `VInductDecl.WF`, `QuotPrecond`, structural metatheory).
  - **Layer 1B** (`TrExpr.lean`, `TrEnv.lean`) & **`Cert.lean`**: translation bridge relating
    kernel `Core`/`Env` ASTs and all 7 `AddLkDecl` transitions (`AddAxiom`, `AddDefn`, `AddThm`,
    `AddOpaque`, `AddMutual`, `AddQuot`, `AddInduct`) to `VEnv.WF`/`VEnv.WFStd3`, with concrete
    non-vacuity witnesses (`Eq`, `Quot`, `Nat`, `Bool`, `Prod`, `PUnit`, `False`, `True`, `id`,
    `TrExprS`/`TrProj`/`TrEnvStd3`).
- **`Runtime/` (`24` files):** Lean `4.37.0` LP64 `lean_object` headers and 5-band sequential
  reference counting (`LeanObj.lean`, `ObjectRef.lean`: persistent `m_rc == 0`, ST `> 0`, and
  sticky/MT `< 0`, two-zone `H_heap ∪ H_persist`), GMP/multi-limb `Nat` bridge (`MpzBridge.lean`),
  growable buffers (`Buffer.lean`), C++0 containers (`ContainersCpp.lean`), `RbMap`
  (`RbMap.lean`), `HashMap` (`HashMap.lean`), specs (`Spec.lean`), proofs (`Proofs*.lean`), and
  closed `174`-function WP certificate (`Cert.lean`).
- **`Core/` (`22` files):** `Name.lean`, `Level.lean`, `Expr.lean` (matching Lean `4.37.0`
  64-bit `Expr.Data` layout), `ExprEq.lean`, `ExprMap.lean`, `ForEach.lean`, `Abstract.lean`,
  `Instantiate.lean`, `Replace.lean`, specs (`Spec.lean`), proofs (`Proofs*.lean`), and closed
  `164`-function WP certificate (`Cert.lean`).
- **`Env/` (`16` files):** `Decl.lean` (`ConstantInfo` variants `0..7`), `UpstreamEnv.lean`
  (read-only `ConstMap` / `PersistentHashMap` / `ImportedTree` / `ConstTrie` traversal +
  `lk_up_import_obj` DAG ingress copier sharing `m_rc == 0` persistent objects zero-copy),
  `Environment.lean` (open-addressed linear-probing hash table `LkEnvEntry *entries` over
  `C0MultiHeap` + `UpstreamEnv.lean` `ConstMap` fallback), `WhnfCore.lean` & `WhnfLit.lean`
  (iterative, fuel-bounded βδιζ `whnf_core`, `unfold_definition`, `is_def_eq_core`, `Nat.*`
  literal reductions, and `String` literal-to-ctor conversion), specs/proofs (`Spec.lean`,
  `Proofs*.lean`, `CertSegs.lean`), and closed `235`-function WP certificate (`Cert.lean`).
- **`TypeChecker/` (`8` files):** self-contained C++0 `type_checker::whnf_core`
  native-acceleration hook (`AccelHook.lean`, `Spec.lean`, `Proofs.lean`, `ProofsAccelExt.lean`,
  `MutationTest.lean`, `Cert.lean` — `138`-fn `lkTcHelpersMod` / `142`-fn `lkTcFullMod` with
  `LkConstSafeStd3`) plus upstream-faithful `LocalCtx` & `NameGenerator` (`LocalCtx.lean`,
  `LocalCtxProofs.lean`, `<= std3`, `0` ISA imports).

### Kernel Acceleration (`Accel/`)
- **Shared specification & front door (`Accel/*.lean`, `8` files; legacy `FromRB64*` lockstep
  cross-translator retired, `-4,073` LOC):**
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
    reference interpreter from any verified VM or JIT backend (superseding `FromRB64*`).
  - `WpTrigger.lean`: `CallSafeWithin`, 5-arg `Kernel_0`-reducible `runSafeLqb0Wp`, and 4-arg
    fuel-free `evalWpLqb0`, with `rfl` proof irrelevance (`runSafeLqb0Wp_irrel`,
    `evalWpLqb0_irrel`) and fuel-free `SoundInterp` agreement
    (`runSafeLqb0Wp_eq_ok_of_soundInterp`, `evalWpLqb0_eq_soundInterp`,
    `evalWpLqb0_det_between`).
  - `Proofs.lean`, `Cert.lean`: `S0` soundness proofs and closed certificate.
- **Verified VM (`Accel/CoreVM/`, `8` files):** closed C0 interpreter (`lqb0_validate_mod`,
  `lqb0_exec`, `lqb0_load_le`) refined against `InterpSpec.runSafeLqb0` (`0` externs, `0`
  syscalls, `0` stackalloc).
- **Read-only kernel hook, `<= std3` proof gate, & dual-arch realizations (`Accel/Hook/`,
  `40` files):**
  - `Codec.lean`: `lk_accel_hook.h` matching `lean.h` LP64 layouts and read-only `lean_object*`
    / `Mpz` / `Nat` / `String` / `SizedBytes` primitives (`0` refcount mutations, `m_rc == 0`
    safe), plus `C0MultiHeap` marshalers used by `LK-3c` tests.
  - `EnvPinned.lean`: read-only `Name` / `Level` / `Expr` equality (with `MData` transparency),
    `ConstMap` (`PHashMap` + `ImportedTree` / `ConstTrie`) lookup, and `lk_ro_verify_env_pinned`.
  - `Dispatch.lean`: `lk_ro_extract_nat_lit`, `lk_ro_recognize_trigger`, `lk_hook_prepare_ro`,
    and `lk_hook_eval_ro` (`54`-function `lkHookDispatchMod`, wiring into `CoreVM.lqb0_exec`).
  - `ProofGate.lean`, `ProofGateSpec.lean`, `ProofGateCoreProofs.lean`, `ProofGateProofs.lean`:
    `lk_proof_gate.h` and `14` strictly read-only C0 functions implementing
    `lk_ro_check_expr_std3` (`CollectAxioms`-parity declaration/axiom traversal, `Quot`
    whitelist, `Expr.Data` child flag checks, structural `fvar`/`mvar` rejection).
  - `DispatchWp.lean`, `DispatchWpProofs.lean`, `DispatchWpCert.lean`: `3` read-only `Wp`-trigger
    functions (`lk_ro_fill_wp_base`, `lk_ro_recognize_wp_trigger`, `lk_hook_prepare_wp_ro`),
    forming the closed `71`-function `lkWpHookMod` (`ModuleOk`, `ModuleNoStackAlloc`,
    `LinkedCertScc` lifting, and `Mem 64` non-vacuity witnesses).
  - `DispatchWpX64{Bounds,SegS0..S5,SegCert,Real}.lean` &
    `DispatchWpA64{Bounds,SegS0..S5,SegCert,Real}.lean`: sharded host-free SysV x86-64 and
    AAPCS64 AArch64 `qbe_realize` artifacts (`lkWpHookX64Real`, `lkWpHookA64Real`, both
    `#assert_std3`-guarded) emitting the verified `lk_wp_hook.o` ELF64 object.
  - `Spec.lean`, `SpecEnv.lean`, `Proofs*.lean`, `Cert.lean`: read-only separation-logic specs
    (`Eq m_ro` preserved unchanged), `WP` proofs, tamper-rejection theorems over
    `SpecEnv.roVerifyEnvPinnedPure`, concrete `Mem 64` non-vacuity witness
    (`nv_lk_hook_eval_ro_sat`), and `#assert_std3` guards.
- **Mode-S SFI-wrapped JIT backends (`Accel/JitCommon/`, `4` files; `Accel/SfiWrapC0/`, `4` files;
  `Accel/JitA64/`, `16` files; `Accel/JitX64/`, `17` files):**
  - `JitCommon/` provides the arch-parametric fuel-metered 6-register JIT ABI (`jitAbiFuel`,
    structural `jitFuelDomTotal`, total 3-way `JitExecRel3`), `JitEmitMeta` contract
    (`JitEmitMetaRelOf`), and `JitBackend` reflection (`emitC0_meta_returns_ok_reflect`).
  - `SfiWrapC0/` provides the shared strictly-linear `O(total_words)` `15`-function C0 `LQBA`
    validator and `sfiWrap` materializer (`sfi_materialize_mod`) reused by both Mode-S emitters.
  - `JitA64/` contains the verified Mode-S `LQBA -> AArch64` lowering (`Lower.lean`,
    `Proofs*.lean`, `Cert.lean`) and `30`-function C0 byte emitter (`jita64_emit`).
  - `JitX64/` contains the verified Mode-S `LQBA -> x86-64` lowering (`Lower.lean`,
    `Proofs*.lean`, `Cert.lean`), `31`-function C0 byte emitter (`jit_x64_emit_lqb0`), and its
    closed SysV x86-64 `qbe_realize` certificate (`EmitC0X64SegCert.lean`, `EmitC0X64Real.lean`,
    `EmitC0Cert.lean`).
- **Mode-V zero-SFI, zero-fuel `Wp`-driven JIT backends (`Accel/JitWp/`, `2` files;
  `Accel/JitWpA64/`, `16` files; `Accel/JitWpX64/`, `15` files):**
  - `JitWp/` (`Spec.lean`, `Cert.lean`): arch-free `5`-register Mode-V ABI (`jitWpAbi`,
    `jitWpDom_of_modCallSpec`), `JitWpBackend` interface with zero fuel cap on `JitWpBackend.Dom`,
    `JitWpBackend.toSoundInterp`, `JitWpBackend.returns_eq_evalFuelFree`, and two-stage C0
    composition (`JitWpBackend.emitC0_wp_returns_eq_evalFuelFree`).
  - `JitWpA64/` (`16` files): direct `Lqb0.Wp -> AArch64` lowering (`Lower.lean`, `Proofs*.lean`,
    `Cert.lean`) with zero `SfiWrapC0`, zero fuel checks, and zero-byte erasure of
    `sfiCheckMem`/`sfiCheckDepth`, the strictly-linear `O(total_words)` `17`-function C0 emitter
    (`EmitC0*.lean`, `3` reused `CoreVM` wire helpers + `14` backend functions, entry
    `jitwpa64_emit`), closed AAPCS64 AArch64 `Arm64.Native.byteSem` realization
    (`EmitC0A64SegCert.lean`, `EmitC0A64Real.lean`, `#assert_std3`-guarded
    `jitWpA64EmitA64Real`), and two-stage theorem `emitC0A64_wp_compiled_returns_eq_evalFuelFree`.
  - `JitWpX64/` (`15` files): direct `Lqb0.Wp -> x86-64` lowering (`Lower.lean`, `Proofs*.lean`,
    `Cert.lean`), strictly-linear `O(total_words)` `17`-function C0 emitter (`EmitC0*.lean`,
    `3` reused `CoreVM` wire helpers + `14` backend functions, entry `jitwpx64_emit`), closed
    SysV x86-64 `Amd64.Native.byteSem` realization (`EmitC0X64SegCert.lean`, `EmitC0X64Real.lean`,
    `#assert_std3`-guarded `jitWpX64EmitX64Real`), and two-stage theorem
    `emitC0X64_wp_compiled_returns_eq_evalFuelFree`.

### Tooling & Test Suites
- **`test/lean_kernel/build_swapped_toolchain.sh`:** builds an isolated copy of the active Lean
  sysroot whose `bin/leanchecker` is statically relinked with `ld.lld --wrap=` around
  `lean::type_checker::whnf_core` (plus stats counters), emitting and linking the verified
  LeanQbe ELF64 objects (`lk_wp_hook.o` from `lkWpHook{X64,A64}Real` for the `71`-fn
  `lkWpHookUnit` + `jit_wp_emit.o` from `jitWp{X64,A64}Emit{X64,A64}Real` for the `17`-fn
  `jitWp{X64,A64}EmitUnit`) and the build-time `585`-constant pinned-environment DAG.
- **`test/lean_kernel/run_lk_test_matrix.py`:** runs Stage T0 (`10` hostile/corner checks),
  Stage T1 (`9` CoreVM replay/shadow checks), and Stage T2 (`6` Mode-V hostile/shadow/benchmark
  checks — `25/25` total), writing `test/lean_kernel/STAGE_T0_T1_REPORT.md`.
- **`LeanQbeTest/T/Lk*.lean`:** Lean-side unit, dual-arch, ABI oracle, differential, and
  `#assert_std3` suites (`LkSpecCicTest`, `Lk2a*`, `Lk2b*`, `Lk2c*`, `Lk3aLocalCtxTest`,
  `Lk3aUpstreamEnvTest`, `LkS0AccelTest`, `LkS1HookTest`, `LkWpProofGateTest`, `LkSfiWrapC0Test`,
  `LkM1CoreVm*`, `LkM2JitA64Test`, `LkM2JitX64Test`, `LkM2cJitA64EmitC0Arm64*`,
  `LkM2dJitX64EmitC0X64Test`, `LkM2eJitWpA64Test`, `LkM2eJitWpX64Test`,
  `LkM2fJitWpA64EmitC0Arm64*`, `LkM2fJitWpX64EmitC0X64Test`,
  `LkTypeCheckerAccel{Common,X64,Arm64}Test`).

---

## 2. Semantics, Determinism, & Mode-V Zero-SFI Execution (`Kernel_accel ⊆ Kernel_0`)

The acceleration hook does not add new axioms or change Lean's typing rules. It accelerates
definitional reduction (`whnf_core`) of two transparent `Kernel_0`-reducible triggers:

```lean
-- Mode-S / CoreVM trigger (runtime fuel + SFI checks):
runSafeLqb0   (prog inBuf scrLen fuel : Nat) : Res (Nat × Nat)

-- Mode-V proof-gated trigger (zero runtime SFI, zero runtime fuel checks):
CallSafeWithin (prog inBuf scrLen fuel : Nat) : Prop :=
  (runSafeLqb0 prog inBuf scrLen fuel).isOk = true

runSafeLqb0Wp (prog inBuf scrLen fuel : Nat)
    (_h : CallSafeWithin prog inBuf scrLen fuel) : Res (Nat × Nat) :=
  runSafeLqb0 prog inBuf scrLen fuel
```

- **Why `runSafeLqb0` / `runSafeLqb0Wp` rather than `evalFuelFree` / `evalWpLqb0` are hooked in
  `whnf_core`:** `evalFuelFree` passes a `Prop`-typed theorem (`fuelAcc : Acc fuelStepRel 0`) as
  the major premise to `Acc.rec`. Although upstream Lean 4 `Kernel_0` *does* unfold `thmInfo` in
  `is_delta` (`src/kernel/declaration.h:447`), `inductive.h:106` skips `whnf(major)` during
  recursor reduction whenever `is_prop(infer_type(major))`, which blocks `Acc.rec` on `fuelAcc`
  from reducing to `Acc.intro` (and under Lean's module system, imported `thmInfo` bodies may also
  be pruned to axiom stubs). Consequently `evalFuelFree ... = res` does not reduce definitionally
  by `rfl`. Both `runSafeLqb0` and `runSafeLqb0Wp` are transparent `def`s that reduce by `rfl` in
  `Kernel_0`, preserving literal inclusion `Kernel_accel ⊆ Kernel_0`. Proofs needing a fuel-free
  statement compose propositionally via `evalFuelFree_eq_of_runSafe` or
  `runSafeLqb0Wp_eq_ok_evalWpLqb0`.
- **Determinism bridge (`Accel/Det.lean` & `Accel/WpTrigger.lean`):** `runSafeLqb0` is linked to
  weakest-precondition semantics (`Lqb0.Wp` / `CallSpec`). Any verified runner (`CoreVM`, Mode-S
  `Jit{A64,X64}`, or Mode-V `JitWp{A64,X64}`) satisfying `CallSpec` agrees on the unique result
  (`soundOutcome_det`, `runSafeLqb0Wp_eq_ok_of_soundInterp`), without a lockstep bisimulation
  against Lean's kernel reducer.
- **Mode-V zero-SFI, zero-fuel lowering (`Accel/JitWp{,A64,X64}/`):** given `ModCallSpec` (implied
  by a verified `CallSafeWithin` / `CallSafe` proof), every executed load/store and call depth is
  already guaranteed in-bounds and terminating. `JitWpA64` and `JitWpX64` therefore lower
  `FlatMod0` directly by structural induction on `Lqb0.Wp` with no `SfiWrapC0` pass, no per-op
  fuel decrement, and zero-byte erasure of `sfiCheckMem` / `sfiCheckDepth`, using the 5-register
  ABI `(inPtr, inLen, arenaBase, arenaLen, frameBase) -> rc` (zeroing unwritten `out`/`scr` arena
  bytes in the entry stub). Both C0 emitters (`jitwpa64_emit`, `jitwpx64_emit`) run in two
  strictly linear `O(total_words)` passes and carry closed two-stage native-to-native theorems
  `emitC0A64_wp_compiled_returns_eq_evalFuelFree` and
  `emitC0X64_wp_compiled_returns_eq_evalFuelFree`.
- **Measured Mode-V vs Mode-S code size & dynamic `stepB` counts (host-free ISA semantics):**

| Target & Fixture | Mode-V Size | Mode-S Size | Mode-V `stepB` | Mode-S `stepB` |
| --- | ---: | ---: | ---: | ---: |
| AArch64 `progCopyXor` (`LkM2eJitWpA64Test`) | 520 B | 1108 B | 509 | 781 |
| AArch64 `progAll30Ops` (`LkM2eJitWpA64Test`) | 908 B | 2076 B | 592 | 776 |
| x86-64 `progCopyXor` (`LkM2eJitWpX64Test`) | 503 B | 1313 B | 547 | 1067 |
| x86-64 `progAll30Ops` (`LkM2eJitWpX64Test`) | 1055 B | 2738 B | 677 | 1029 |

  Both suites also check `progReadZeroTail` under `dirtyFill = 0xAA` (AArch64: `240 B`, `209`
  steps; x86-64: `224 B`, `240` steps; `24` unwritten `out`/`scr` bytes zeroed) alongside full
  Arm XML / Intel XED decoder cleanliness and callee-saved register canary preservation.
- **Fail-closed fallback:** whenever a term does not match, is non-ground, fails `EnvPinned`,
  fails the `<= std3` proof gate or empty-`lctx` typecheck, fails module validation, or overflows
  buffers, the hook returns control to vanilla `whnf_core`.

---

## 3. Trigger Recognition, Read-Only `<= std3` Proof Gate, & `EnvPinned`

### Mode-S Trigger (`lk_ro_recognize_trigger`, `Accel/Hook/Dispatch.lean`)
A strictly read-only, `0`-stackalloc C0 function that inspects an `Expr` pointer without modifying
`m_rc` or heap memory (safe for persistent `m_rc == 0`, ST, and MT objects):

1. Zero-initializes `*out` (`kind = LK_TRIG_NONE`) and checks `expr_o` has `m_tag == LK_H_EXPR_APP`.
2. Checks `lk_ro_expr_is_ground(expr_o)` via the 64-bit `Expr.Data` mask
   `(data & 0xFFFFFF0000000000ULL) == 0ULL` (bits `40..63`: `hasFVar`, `hasExprMVar`,
   `hasLevelMVar`, `hasLevelParam`, `looseBVarRange`; proved equivalent in
   `Proofs.exprDataIsGround_iff`).
3. Peels the 4-argument `Expr.app` spine onto `Expr.const rsl_name []`, extracts four `Nat`
   literals via `lk_ro_extract_nat_lit`, decodes `scr_len <= LK_LQB0_MAX_ARENA_LEN` (`256 MiB`)
   and `fuel`, and leaves `prog_nat` / `inbuf_nat` as arbitrary-size `Nat` pointers.

### Mode-V Proof-Gated Prepare (`lk_ro_check_expr_std3` & `lk_hook_prepare_wp_ro`)
`lkWpHookMod` (`71` functions = `54` `lkHookDispatchMod` + `14` `ProofGate` + `3` `DispatchWp`)
extends the read-only hook for 5-arg `runSafeLqb0Wp` (`LK_TRIG_RUN_SAFE_LQB0_WP = 2`) and 4-arg
`evalWpLqb0` (`LK_TRIG_EVAL_WP_LQB0 = 3`) while preserving `Eq m_ro` unchanged:

- **`lk_ro_recognize_wp_trigger` (`DispatchWp.lean`):** checks groundness of the full trigger and
  proof term `h`, decodes `prog_nat`, `inbuf_nat`, `scr_len <= 256 MiB` (plus `fuel` for
  `runSafeLqb0Wp`), and records `out->proof_expr = h`.
- **`lk_ro_check_expr_std3` (`ProofGate.lean`):** bounded iterative expression scanner + BFS
  worklist over `sc->vis_buf` checking that `proof_o` and its entire `CollectAxioms`-complete
  transitive closure in `env` are closed and `<= std3`:
  - **Groundness & child-flag defense-in-depth:** checks `Expr.Data` groundness on `proof_o`,
    rejects `Expr.Data` bits `40..43` (`hasFVar | hasExprMVar | hasLevelMVar | hasLevelParam`) on
    every popped node of `proof_o` and monomorphic decls (bits `40..42` on universe-polymorphic
    env decls, preserving valid `looseBVarRange > 0` under binders), and structurally rejects any
    `Expr.fvar` or `Expr.mvar` node even if `Expr.Data` cache bits were forged.
  - **`CollectAxioms` parity:** traverses not only `ConstantVal.type`, `defnInfo.value`,
    `thmInfo.value`, and `recInfo.rules[].rhs`, but also `Expr.proj.typeName`,
    `InductiveVal.{all, ctors}`, `ConstructorVal.induct`, and `RecursorVal.{all, rules[].ctor}`.
  - **Declaration & `Quot` safety (`lk_ro_cinfo_is_safe_decl`):** fails closed on missing entries
    or unforced `Thunk`s, rejects `opaqueInfo`, `unsafeDef`/`partialDef`, unsafe
    `induct`/`ctor`/`rec`, and any `axiomInfo` outside `{propext, Quot.sound, Classical.choice}`;
    whitelists `quotInfo` strictly to `{Quot, Quot.mk, Quot.lift, Quot.ind}` with matching
    `QuotVal.kind` (`0..3`) and lookup-key anti-spoofing.
- **`lk_hook_prepare_wp_ro`:** composes `lk_ro_recognize_wp_trigger`, `lk_ro_check_expr_std3`,
  and `lk_ro_verify_env_pinned`. Verified with arch-parametric `LinkedCertScc` lifting and
  concrete persistent (`m_rc == 0`) `Mem 64` non-vacuity witnesses (`nv_roThmValAt_sat`,
  `nv_lk_hook_prepare_wp_ro_sat`).

### Environment Pinning (`EnvPinned`)
At build time, `build_swapped_toolchain.sh` walks the closed transitive dependency graph and
emits the exact expected `ConstantInfo` DAG into `lk_trusted_pins.c`, rejecting unsafe/non-safe
declarations, unexpected `quotInfo`, and any axiom outside `{propext, Quot.sound,
Classical.choice}`:
- **Base `runSafeLqb0` closure (`579` pinned constants):** seeded with `runSafeLqb0`, `Nat`,
  `Prod`, `Res`, and `{propext, Quot.sound, Classical.choice}`.
- **Full Mode-V `runSafeLqb0Wp` closure (`585` pinned constants):** extends the `579`-constant
  base closure with `runSafeLqb0Wp`, `CallSafeWithin`, and their transitive dependencies.
- At runtime, `lk_ro_verify_env_pinned` checks every pin in `env` (`map₂` local `PHashMap` first,
  then `map₁.tree` `ImportedTree`, failing closed on missing entries or unforced `Thunk`s).
- For `runSafeLqb0` (Mode-S), the hook does not check the user module's axioms because it only
  evaluates a closed definitional reduction. For `runSafeLqb0Wp` (Mode-V zero-SFI), both the
  read-only `lk_ro_check_expr_std3` proof gate AND empty-`lctx` kernel typechecking of `h` are
  mandatory before running zero-SFI native code.

---

## 4. C++0 `TypeChecker/` Integration & Formal Mutation Refutations

### Upstreamable C++0 Hook (`LeanKernel/TypeChecker/`)
To keep `Runtime/`, `Core/`, and `Env/` free of `Accel/` dependencies and OS syscalls,
`TypeChecker/AccelHook.lean` defines a self-contained C++0 integration layer (`lk_tc_accel.hpp`,
`0` edits to `Runtime/`/`Core/`/`Env/`, `0` ISA imports, `realFnPtr := true`):

- **`lean::AccelHooks` (`48 B` POD):** holds optional real 8-byte function pointers
  `AccelReduceCb` / `FallbackWhnfCb`, `cb_ctx`, `in_accel_hook`, `wp_mode_enabled`, and stats
  counters (`hits`, `misses`, `rejected`). When `hooks == nullptr` or `accel_cb == nullptr`,
  `lk_cpp0_try_reduce_accel` is an O(1) pass-through.
- **`lean::ScopedAccelGuard` (`16 B`, `.sroa`):** lexical C++0 RAII guard setting
  `hooks->in_accel_hook = 1u` on entry and restoring the prior value on every exit path.
- **`lean::scoped_obj_ref` ownership & builders:** `lk_cpp0_try_reduce_accel` checks O(1) guards
  (null, disabled, re-entrant, non-`Expr.app`, non-ground), invokes `hooks->accel_cb` via real
  8-byte `callInd`, and defensively verifies `lk_expr_is_ground(r) != 0u` (calling `lk_dec` with
  zero leak on rejection). `lk_cpp0_whnf_cache_put_ground`, `lk_cpp0_whnf_core_accel`,
  `lk_cpp0_mk_nat_lit_expr`, and `lk_cpp0_mk_res_ok_pair_expr` preserve `WhnfCacheInv` and clean
  up deterministically on OOM.
- **High-fidelity proofs & dual-arch realizations (`Spec.lean`, `Proofs.lean`, `Cert.lean`):**
  - Closed `138`-function `lkTcHelpersMod` (`ModuleOk`) and `142`-function `lkTcFullMod`
    (`wpRoInd` over arbitrary open-world callback environments `Ψ`).
  - Proven directly against `Env/Spec.lean` (`LkWhnfRel`, `LkDefEqRel`, `WhnfCacheInv`,
    `LkTwoZoneInv`), universally quantified over **arbitrary local contexts `lctx`** (including
    contradictory `lctx = [(x, False)]`), with concrete `Mem 64` non-vacuity witnesses
    (`nv_lk_tc_accel_end_to_end`, `nv_lk_cpp0_whnf_core_accel_sound_nonvacuous`) and
    arch-parametric `JitWpBackend` composition (`lk_cpp0_whnf_core_accel_with_jitWpBackend`).
  - Dual-arch real 8-byte fnptr `byteSemRoRel` realizations over a 22-function, 7-scenario driver
    in `LkTypeCheckerAccelCommon.lean`, `LkTypeCheckerAccelX64Test.lean` (wired to
    `JitWpX64.jitWpX64Backend`), and `LkTypeCheckerAccelArm64Test.lean` (wired to
    `JitWpA64.jitWpA64Backend`).

### Formal Mutation Refutations (`TypeChecker/MutationTest.lean`)
`MutationTest.lean` proves that the top-level kernel specification `LkWhnfAccelTopSpec` is strong
enough to formally refute any weakened kernel that drops any one of the three Mode-V gates (using
the concrete OOB-trapping program `progOobLoad` where `¬ CallSafe`):

1. **Drop Gate 1 (closedness / empty-`lctx` typing) — `mutation_axioms_only_refuted` &
   `mutation_axioms_only_refuted_concrete`:** keeping `axioms ⊆ std3` and `EnvPinned`, under
   contradictory `lctx = [(x, False)]`, `h = False.elim (fvar x)` uses `0` axioms yet types
   `CallSafeWithin progOobLoad ...`, refuting `LkWhnfAccelTopSpec`.
2. **Drop Gate 2 (`<= std3` axiom gate) — `mutation_closed_no_std3_refuted` &
   `mutation_closed_no_std3_refuted_concrete`:** keeping empty `lctx = []` and `EnvPinned`,
   admitting `sorryAx` lets a closed `h` type `CallSafeWithin progOobLoad ...`, refuting
   `LkWhnfAccelTopSpec`.
3. **Drop Gate 3 (`EnvPinned`) — `mutation_no_env_pin_refuted`:** keeping empty `lctx = []` and
   `0` axioms, a shadowed `LkEnv` defining `CallSafeWithin := fun _ _ _ _ => True` lets closed
   `h = True.intro` type `CallSafeWithin progOobLoad ...`, refuting `LkWhnfAccelTopSpec`.

---

## 5. Stage T2 Swapped-`leanchecker` Mode-V Integration & Benchmarks (`test/lean_kernel/`)

Outside the kernel, `build_swapped_toolchain.sh` links `lk_kernel_shim.cpp` around
`lean::type_checker::whnf_core` via `ld.lld --wrap=` (using a non-trivial 8-byte `LkExprRet`
return wrapper matching both x86-64 SysV and AArch64 AAPCS64 `sret` conventions):

1. **Fast O(1) pre-filter + groundness check** (`lk_ro_expr_is_ground`) under `LkInHookGuard`.
2. **Per-`ConstMap` verified LRU cache** (mutex-protected, retaining a `ConstMap` reference to
   prevent pointer-reuse ABA): forces lazy `ImportedTree` thunks via `lean_thunk_get`, verifies
   `lean_environment_find` `LookupCache` parity, and runs verified `lk_ro_verify_env_pinned` on
   all `585` pinned constants (incl. `{propext, Quot.sound, Classical.choice, runSafeLqb0Wp,
   CallSafeWithin}`).
3. **Stage T1 (`runSafeLqb0`, 4 args):** normalizes arguments, runs `lk_hook_eval_ro` ->
   `CoreVM.lqb0_exec`, and builds `Res.ok (Prod.mk rc out)` via GMP `__gmpz_import`.
4. **Stage T2 (`runSafeLqb0Wp`, 5 args):**
   - Runs strictly read-only `lk_hook_prepare_wp_ro` (trigger recognition + `lk_ro_check_expr_std3`
     + `EnvPinned`).
   - Instantiates a **fresh empty-`lctx` `lean::type_checker`** to verify
     `h : CallSafeWithin prog inBuf scrLen fuel` (catching kernel exceptions fail-closed).
   - Invokes verified `jitwpx64_emit` (x86-64) or `jitwpa64_emit` (AArch64), maps emitted bytes
     through a ~30-line strict `W^X` trampoline (`mmap(PROT_READ|PROT_WRITE)` -> `memcpy` ->
     `mprotect(PROT_READ|PROT_EXEC)` [+ `__builtin___clear_cache` on AArch64], cached by program
     bytes), runs the 5-arg native entrypoint, and builds `Res.ok (Prod.mk rc out)`.

### Live Stage T0 + T1 + T2 Matrix (`25/25` PASS; see `test/lean_kernel/STAGE_T0_T1_REPORT.md`)
- **Stage T0 (`10/10`):** hostile rejection & corner checks (`sorryAx`, open `FVar False`, forged
  bad `.olean`, fuel-0 out-of-fuel, unconfounded tampered `runSafeLqb0`, forged legacy magic,
  forged wrong RHS with `hook_hits = 1`, malformed `LkMpz`/bad hints, `Nat.zero`/bignat/multi-limb
  parity, and 70 KiB `work_buf` growth).
- **Stage T1 (`9/9`):** `CoreVM` replay and structural `lk_ro_expr_eq` + `is_def_eq` shadow parity
  (`Init.Prelude`, `Init.Data.Nat.Basic`, `Std.Data.HashMap.Basic`, `Lean.Data.Name`,
  `Accel.Lqb0`, `Hook.Cert`, `LkS1HookTest`).
- **Stage T2 (`6/6`):** Mode-V hostile rejection (`sorryAx`, custom `badAx`, shadowed `propext`
  pin check `base=579 wp=585`, ill-typed `h`, contradictory `h_false : False` OOB without crash,
  forged wrong RHS with genuine proof), positive `progCopyXor` + loop shadow parity + JIT cache
  hit + `#assert_std3`, and the 3-tier compute benchmark (`benchLoopMod` with closed `<= std3`
  `CallSafeWithin` proof):

| Workload | Ops | Upstream | T1 `CoreVM` (wall / `eval_ro`) | T2 Mode-V (wall / JIT) | vs CoreVM |
| --- | ---: | ---: | ---: | ---: | ---: |
| `1k` (1,000) | 6,008 | 13.304 s | 2.469 s / 5.930 ms | 2.540 s / 0.003 ms | 1976.7× |
| `50k` (50,000) | 300,008 | >15 s timeout | 2.582 s / 9.836 ms | 2.663 s / 0.133 ms | 74.0× |
| `10m` (10M) | 60,000,008 | infeasible | 3.686 s / 1070.700 ms | 2.806 s / 17.236 ms | 62.1× |

Wall-clock times include full `leanchecker` `.olean` loading (~2.5–3.0 s) running against the
verified LeanQbe-emitted ELF64 objects (`lk_wp_hook.o` + `jit_wp_emit.o`); `eval_ro` includes a
fixed `EnvPinned` scan per call, so steady-state compute speedup is best represented by `10m`
(`60M` ops in `17.24 ms`, `62.1×` faster than `CoreVM`).

---

## 6. Explicit TCB Boundaries & Open Gaps

- **Verified native objects vs trusted host glue:**
  - `build_swapped_toolchain.sh` now emits and links the verified LeanQbe ELF64 objects
    `lk_wp_hook.o` (`lkWpHook{X64,A64}Real`, `71` functions) and `jit_wp_emit.o`
    (`jitWp{X64,A64}Emit{X64,A64}Real`, `17` functions) directly — removing `PrintC` and the
    host C compiler from the verified hook & JIT emitter compilation path.
  - The C++ host shim (`lk_kernel_shim.cpp`), the build-time pin generator (`lk_trusted_pins.c`),
    and the ~30-line `W^X` `mmap`/`mprotect` trampoline in `build_swapped_toolchain.sh` remain
    outside the Lean proof.
- **Upcoming full kernel port items (`LK-3a..3c`):**
  - `Inductive` and `Quotient` declaration checkers (`LK-3b`),
  - full `TypeChecker` C0 loop WPs (`infer_type`, `is_def_eq`, full `whnf`, `LK-3a`),
  - and full `libleancpp.a` object swap-in (`LK-3c`).

---

## 7. Build & Test Commands

```bash
# Build Mode-V, ProofGate, and C++0 TypeChecker certificates
scripts/build_bounded.sh -j 2 -m 20G \
  LeanQbe.T.Examples.LeanKernel.Accel.WpTrigger \
  LeanQbe.T.Examples.LeanKernel.Accel.JitWp.Cert \
  LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.EmitC0Cert \
  LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.EmitC0Cert \
  LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpCert \
  LeanQbe.T.Examples.LeanKernel.TypeChecker.Cert \
  LeanQbe.T.Examples.LeanKernel.TypeChecker.MutationTest --wfail

# Build dual-arch Mode-V, ProofGate, and TypeChecker test suites
scripts/build_bounded.sh -j 2 -m 20G \
  LeanQbeTest.T.LkM2eJitWpA64Test LeanQbeTest.T.LkM2fJitWpA64EmitC0Arm64Test \
  LeanQbeTest.T.LkM2eJitWpX64Test LeanQbeTest.T.LkM2fJitWpX64EmitC0X64Test \
  LeanQbeTest.T.LkWpProofGateTest LeanQbeTest.T.LkS1HookTest \
  LeanQbeTest.T.LkTypeCheckerAccelX64Test LeanQbeTest.T.LkTypeCheckerAccelArm64Test --wfail

# Build and smoke-test swapped leanchecker (Init.Prelude + Stage T1 & T2 triggers)
bash test/lean_kernel/build_swapped_toolchain.sh --mode smoke

# Run full Stage T0 + T1 + T2 (25/25) matrix and benchmarks
python3 test/lean_kernel/run_lk_test_matrix.py
```
