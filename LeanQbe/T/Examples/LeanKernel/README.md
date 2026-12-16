# LeanKernel: Lean `4.38.0` Kernel Port & Verified Reduction Acceleration

This directory (`LeanQbe/T/Examples/LeanKernel/`, `342` `.lean` files at `59efc5fc4`) contains a
verified C0 / C++0 / `c0++1` port of the Lean `4.38.0-nightly-2026-12-07` (`6cb9bf8b09`) kernel
targeting LP64 Linux (x86-64 and AArch64), together with a soundness-gated reduction-acceleration
subsystem (`Accel/`), declarative CIC soundness specifications (`Spec/`), and dual-arch ELF64
assembly certificates.

## Fidelity Ledger & Reversible Deviations

Upstream fidelity is tracked function-by-function against pinned Lean `4.38.0` (`6cb9bf8b09`) and
checked mechanically by [`scripts/check_lk_upstream_fidelity.py`](../../../../scripts/check_lk_upstream_fidelity.py):

- **[`UPSTREAM_FIDELITY.md`](UPSTREAM_FIDELITY.md)** — complete bijection ledger covering all `37`
  C0 / C++0 / `c0++1` implementation files (`1,053` compiled functions, `0` undocumented, `0`
  stale), bounded divergence conventions (`[DIV-*]`), omitted upstream items, and audit closure
  history.
- **[`deviations/01_jit_hook.md`](deviations/01_jit_hook.md) +
  [`deviations/01_jit_hook.patch`](deviations/01_jit_hook.patch)** (`[DIV-ACCEL]`) — Mode-V
  zero-SFI reduction hook in `TypeChecker/` / `FullKernel` / `SingleFile`.
- **[`deviations/02_std3_clean_caching.md`](deviations/02_std3_clean_caching.md) +
  [`deviations/02_std3_clean_caching.patch`](deviations/02_std3_clean_caching.patch)**
  (`[DIV-STD3-CACHE]`) — Phase 2 incremental `std3Clean` / `EnvPinned` / `.olean` `Std3CleanExt`
  and `const`-proof fast-path caching (`Env/Std3CleanCacheC0.lean` + call-sites + `3` read-only
  helpers in `Accel/Hook/ProofGate.lean`).

Reverting the two-patch LIFO stack (`git apply -R ...02_std3_clean_caching.patch` followed by
`git apply -R ...01_jit_hook.patch`) strips both deviations back to the pure upstream-faithful
Lean `4.38.0` kernel port.

---

## 1. Directory Layout (`342` `.lean` Files)

- **`Spec/` (`42` files):** 2-layer declarative CIC specification (`0` `sorry`, `<= std3`, `0`
  `import Lean`, `0` ISA imports): Layer 1A typing/def-eq/quotient/inductive judgments
  (`VEnv.WF`, `VEnv.WFStd3`), Layer 1B kernel-AST translation (`TrExpr`, `TrEnv`), bounded
  (`Sort 0..8`, `0` extra hypotheses beyond `std3`) and unbounded (`OmegaInaccessible`)
  consistency & `CallSafe` adequacy (`Consistency.lean`, `CallSafeAdequacy.lean`), faithful LQB0
  reduction models, and Phase 1 incremental / `.olean` `std3Clean` caching theory
  (`Std3CleanCache.lean`).
- **`Runtime/` (`24` files):** LP64 `lean_object` layouts and sequential 5-band reference counting
  (`m_rc == 0` persistent `.olean` objects, ST `> 0`, sticky/MT `< 0`, two-zone
  `H_heap ∪ H_persist`), multi-limb `Nat` arithmetic (`MpzBridge.lean`), growable `C0MultiHeap`
  containers (`Buffer`, `HashMap`, `RbMap`, `ObjectRef`, `ContainersCpp`), and FrameCalc WPs.
- **`Core/` (`53` files):** `Name` (with `_hyg` macro-scope hygiene and full multi-limb
  `lk_nat_hash`), `Level` (with Lean `4.38.0` `Level.Canonical` normalization/subsumption),
  `Expr` (64-bit `Expr.Data`), `ExprEq`, `Abstract`, `Instantiate`, `Replace`, `ForEach`,
  `ExprMap`, specs, and FrameCalc WPs.
- **`Env/` (`43` files):** `Decl` (`ConstantInfo` `0..7`), `UpstreamEnv` (read-only
  `PersistentHashMap` / `ImportedTree` / `ConstTrie` traversal + zero-copy `m_rc == 0` DAG
  ingress), `Environment` (open-addressed `LkEnv` + cache-distrusting O(DAG) structural ingress
  validators `lk_{expr,level}_check_structural`), `Quot`, `AddDecl`, `Inductive`,
  `InductiveNested`, `WhnfLit`, standalone `LK-2c` `WhnfCore`, reversible `Std3CleanCacheC0` +
  `Std3CleanCacheWp`, and the `609`-fn declaration/inductive CIC soundness bridge
  (`AddDeclFullCert.lean`, `DeclCicBridge.lean`, `InductiveCicBridge.lean`).
- **`TypeChecker/` (`34` files):** `LocalCtx` / `NameGenerator`, `State`, `Recursor`, `Whnf`,
  `Infer`, `DefEq`, `Engine`, reversible Mode-V hook `AccelHook`, formal gate-omission refutations
  (`MutationTest.lean`), and the `438`-fn cyclic `TypeChecker` + live-accel CIC soundness proof
  (`EngineWpFull{Rec,Cic,Sound,Witness}.lean`, `LiveAccel{Wp,Witness}.lean`).
- **Top-level assembly (`FullKernel.lean`, `FullKernelElf.lean`, `SingleFile/`, `12` files):**
  - `FullKernel{,Elf}.lean`: strictly stratified 5-stage ELF64 DAG (`lk_rt_core_env.o`,
    `lk_tc_engine.o`, `lk_add_decl_ind.o`) and C ABI (`lk_full_kernel_abi.h`) linking against
    upstream `.olean` `UpstreamEnv` graphs.
  - `SingleFile/{Decode,Kernel,Wp,Wp2,WpDecode,ByteSemBridge,ConcreteWitnesses*,MutationTest}.lean`:
    zero-`UpstreamEnv` (`0` `lk_up_*`) position-independent single-file kernel checking flat `LKSF`
    declaration streams (and optional separate caller-owned `LKMV` Mode-V pins) inside a single
    caller-supplied memory slab.
- **`Accel/` (`134` files):** verified bytecode VM (`CoreVM/`), read-only `<= std3` proof gate &
  `EnvPinned` verifier (`Hook/`), Mode-S SFI-wrapped JIT backends (`SfiWrapC0/`, `JitA64/`,
  `JitX64/`), Mode-V zero-SFI, zero-fuel `Wp`-driven JIT backends (`JitWp/`, `JitWpA64/`,
  `JitWpX64/`), and PHOAS 3-`ByteArray` `evalQbe3Wp` kernel-reduction soundness & witnesses
  (`Qbe3WpKernelSound.lean`, `Qbe3WpKernelWitness*.lean`).

---

## 2. What Is Proved on `main` (`59efc5fc4`, `<= std3`, `0` `sorry`)

All theorems below are checked with `#assert_std3` (`propext`, `Classical.choice`, `Quot.sound`
only; `0` `sorry`, `0` custom axioms):

1. **Dual-arch verified ELF64 object emission (`0` `PrintC`, `0` host `cc` on verified kernel
   code):**
   - **FullKernel** (`lk_rt_core_env.o`, `lk_tc_engine.o`, `lk_add_decl_ind.o`):
     `817 T` / `0 U` on x86-64 (`LeanQbeTest.T.Lk3cFullKernelX64Test`) and `818 T` / `0 U` on
     AArch64 (`LeanQbeTest.T.Lk3cFullKernelArm64Test`), with certified `Obj{1,2,3}_elf_sound`
     theorems.
   - **SingleFile** (`lk_sf_rt_core_env.o`, `lk_sf_tc_engine.o`, `lk_sf_add_decl_ind.o`):
     `899 T` / `0 U` on x86-64 (`LeanQbeTest.T.Lk4fSingleFileX64Test`, live x86-64 silicon smoke
     passing with zero `libleanshared.so` / zero `.olean`) and `900 T` / `0 U` on AArch64
     (`LeanQbeTest.T.Lk4fSingleFileArm64Test`).
2. **Cyclic `TypeChecker` (`438` fns) & declaration-layer (`609` fns) CIC bridges:**
   - `TypeChecker/EngineWpFullRec.lean` & `EngineWpFullSound.lean`: `102`-fn cyclic `ModuleRecOk`
     composed with `336`-fn live `LiveAccelWp` (`438` total certified functions) proved sound
     against CIC typing/def-eq with concrete non-vacuity witnesses (`EngineWpFullWitness.lean`).
   - `Env/AddDeclFullCert.lean` & `Env/DeclCicBridge.lean`: unified `609`-fn acyclic
     `AddDecl` + `Inductive` + `InductiveNested` module proved sound against `VEnv.WF` /
     `VEnv.WFStd3` (`Lk4fDeclIndCicTest.lean`).
3. **Real dual-arch SingleFile `byteSemRoRel` stack stratification & concrete witnesses:**
   - `Lk4fSingleFile{X64,Arm64}Emit.lean` prove real `Amd64.Native.byteSemRoRel` /
     `Arm64.Native.byteSemRoRel` realization with 2-pass stack stratification (`L1 ≤ 1,280 B`,
     `L3b ≤ 32,768 B`) and NX `RoCodeImage` checks.
   - `SingleFile/ConcreteWitnesses.lean` provides pure-Lean concrete non-vacuity witnesses for
     both Plain mode (`sfWitness1Bytes`, `7` declarations including `False : Prop`) and 8-pin
     Mode-V (`sfWitness2FileBytes` separated from caller-owned trusted `sfWitness2MvBytes`,
     coupled to faithful `LQB0` execution and `JitWpBackend` agreement).
4. **Phase 1 + Phase 2 `std3Clean` / `EnvPinned` / `.olean` hint caching:**
   - `Spec/Std3CleanCache.lean` (invariant `Std3CleanInv`, incremental `add_decl` / mutual
     inductive / `Quot` preservation, monotonic `EnvPinned`, `const`-proof fast-path soundness,
     Mode 3A DAG induction, and Mode 3B zero-trust linear hint verification).
   - `Env/Std3CleanCache{C0,Wp}.lean`, `Accel/Hook/ProofGateCacheProofs.lean`, and
     `SingleFile/Wp{,2,Decode}.lean`: verified C0 realizations preserving zero-overhead struct
     layouts (`sizeof(LkEnv) == 64 B`, `sizeof(LkEnvEntry) == 32 B`), FNV-1a content-hashed
     `EnvPinned` cache keys, and fail-closed invalidation on `check == 0`, overwrites, or
     `attach_upstream`/`detach_upstream`.
5. **PHOAS 3-`ByteArray` `evalQbe3Wp` kernel-reduction soundness & float-determinism bridge:**
   - `Accel/Qbe3WpKernelSound.lean` & `Qbe3WpKernelWitness*.lean`: bounded (`Sort 0..8`, `0` extra
     hyps beyond `std3`) and unbounded (`OmegaInaccessible`) kernel-reduction soundness,
     definitional conservativity, and `False`-unprovability preservation, plus `6` explicit
     negative mutation counterexamples (`M1–M6`: dropping closed `lctx`, `<= std3`, `EnvPinned`,
     singleton determinism on `f64NanStoreMod`, `hooks = NULL`, or the `0` `@[extern]` gate).
   - `LeanQbe/T/Native/Qbe3WpFloatDet.lean`: exact per-operand `opCodeDetAt` bridge covering all
     `76` `OpCode`s (lifting `Qbe3WpSingleton` to IEEE-754 floating-point modules without global
     `opsDet = true`), with concrete positive (`f64_add`) and negative (`f64_nan`) sharpness
     witnesses.
   - `LeanQbe/T/Native/QbePhoasJitBridge*.lean` & `LeanQbe/T/Amd64/Native/QbePhoasJitBridge.lean`:
     hardened PHOAS LeanQbe-JIT compiler/assembler bridge and `evalQbe3Wp` Mode-V hook
     (`ae3984800` + `f9999cc9a`, audited `0 P0 / 0 P1`, with live regression suite
     `test/lean_kernel/test_phoas_jit_bridge.sh`).
   - `TypeChecker/MutationTest.lean`: formal refutations of dropping any of the 3 Mode-V gates
     (closed empty `lctx`, `<= std3` axiom check, or `EnvPinned`).

---

## 3. Empirical Parity & Benchmark Coverage

All live tests link the verified LeanQbe ELF64 `.o`s against upstream Lean
`4.38.0-nightly-2026-12-07` (`6cb9bf8b09`):

| Campaign | Scope | Result |
|---|---|---|
| **Lean `4.38.0` Differential Fuzzer — Seed `0x4380F022`** ([`DIFF_FUZZ_438_REPORT.md`](../../../../test/lean_kernel/DIFF_FUZZ_438_REPORT.md)) | `6,290` cases across Levels, TypeChecker, Inductive, Exceptions `0..16` & Mutations (`1,232/1,232` `ConstantInfo`s) + `16` `Init.*`/`Std.*` modules (`8,200` decls) | **`14,490 / 14,490` PASS**, `0` mismatches, `0` leaks, `up_tc == 0` (`6,290/6,290` re-verified post-WT43 on `89af78c8f`) |
| **Lean `4.38.0` Differential Fuzzer — 4-Seed Sweep** | `0x4380F022`, `0x1337BEEF`, `0xCAFEBABE`, `0xDEADBEEF` (`4,967/4,967` `ConstantInfo` exact matches) | **`25,160 / 25,160` PASS**, `0` mismatches, `0` leaks |
| **Full Live Mathlib4 + 8 Deps Build from Scratch** | Swapped `bin/lean` linking verified ELF64 `.o`s with upstream `type_checker` trapped (`up_tc == 0`) | **`9,208 / 9,208` (`100.00%`)**, `693,982` live decls (`704,190` `ConstantInfo`s), `0` leaks, `up_tc == 0` |
| **Mathlib4 Sharded `full-shadow` Replay** | `4,272` live-built Mathlib4 modules (Campaigns B-2 + B-3, `967.7M` upstream `type_checker` calls) + `1,581` cached B-1 modules | **`288,600 / 288,600`** (B-2+B-3) + **`98,979 / 98,979`** (B-1) exact matches, `0` mismatches, `0` leaks |
| **Phase 2 `std3Clean` / `EnvPinned` / `.olean` `Std3CleanExt` (`T3-10a..i`)** (`test/lean_kernel/run_std3_clean_cache_test.sh`) | Incremental `add_decl`, mutual inductive, Mode 3A DAG, Mode 3B zero-trust hint verifier, `T3-10a..i` attacks (`sorryAx`, spoofed `propext`, pruned body, cycles, `check == 0`, key/name spoof, tagged scalar) | **ALL `T3-10a..i` PASS**, `0` leaks; **`~256–345 ns`** cached `const`-proof fast path (**`14.6×–18.9×`** speedup), **`2.2–2.9 ns`** `EnvPinned` hit |
| **Swapped-`leanchecker` Stage T0 + T1 + T2 Matrix** ([`STAGE_T0_T1_REPORT.md`](../../../../test/lean_kernel/STAGE_T0_T1_REPORT.md)) | `10` hostile/corner (`T0`), `9` CoreVM replay (`T1`), `6` Mode-V zero-SFI hostile/shadow/bench (`T2`) | **`25 / 25` PASS**; Mode-V `10m` (`60M` ops) in `19.05 ms` (`35.1×` faster than CoreVM) |

---

## 4. Explicit TCB Boundaries & Open Items

### Outside the Lean Proof (Trusted Host Glue)
- Verified ELF64 objects (`lk_rt_core_env.o`, `lk_tc_engine.o`, `lk_add_decl_ind.o`,
  `lk_sf_*.o`, `lk_wp_hook.o`, `jit_wp_emit.o`) are emitted directly from LeanQbe-certified
  `Cert.code` streams without `PrintC` or a host C compiler.
- Host-side C++17 integration shims (`test/lean_kernel/lk_full_kernel_shim.cpp`,
  `lk_phoas_jit_bridge.cpp`, and `lk_kernel_shim.cpp` generated by `build_swapped_toolchain.sh`),
  the build-time pin table generator (`lk_trusted_pins.c`, generated by
  `build_swapped_toolchain.sh`), the ~30-line `W^X` `mmap`/`mprotect` trampoline, and the `.olean`
  `Std3CleanExt` C++ driver (`test/lean_kernel/lk_std3_clean_hints.hpp`) remain outside the Lean
  proof. Mode 3B hint verification delegates all soundness checks strictly to verified ELF64
  `lk_verify_module_clean_hints`.
- Non-semantic upstream features intentionally omitted from the port (tracing, `diagnostics`,
  `sharecommon`, multi-threaded atomic RC, `lean_int_*`, formatted `Kernel.Exception` strings) are
  itemized in [`UPSTREAM_FIDELITY.md`](UPSTREAM_FIDELITY.md) Section 4.

### Remaining Work in Progress
- **Final SingleFile concrete-witness headline glue (`WT44`):** connecting
  `SingleFile/ConcreteWitnesses.lean`'s Plain and 8-pin Mode-V witnesses directly to the real
  dual-arch `Amd64`/`Arm64` `RoCodeImage` realizations in a single top-level theorem.
- **Full `tier1/` self-hosting integration:** wiring the verified single-file / full-kernel
  reduction pipeline across the broader `tier1/` proof suites.

---

## 5. Verification Commands

```bash
# 1. Verify upstream Lean 4.38.0 fidelity ledger (1,053 fns) & LIFO deviation patch stack
python3 scripts/check_lk_upstream_fidelity.py --verify-revert

# 2. Build dual-arch FullKernel & SingleFile ELF64 suites + Qbe3Wp & Std3CleanCache proofs
bash scripts/build_bounded.sh -j 4 -m 24G -t 600 \
  LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp \
  LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateCacheProofs \
  LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelSound \
  LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses \
  LeanQbeTest.T.Lk3cFullKernelX64Test LeanQbeTest.T.Lk3cFullKernelArm64Test \
  LeanQbeTest.T.Lk4fSingleFileX64Test LeanQbeTest.T.Lk4fSingleFileArm64Test --wfail

# 3. Run Phase 2 std3Clean / EnvPinned / .olean Std3CleanExt & T3-10a..i benchmark suite
bash test/lean_kernel/run_std3_clean_cache_test.sh

# 4. Run live Lean 4.38.0 differential fuzzer (Suites 1-4; omit --skip-stdlib for Suite 5)
bash test/lean_kernel/diff_fuzz_438.sh --skip-stdlib --seed 0x4380F022
```
