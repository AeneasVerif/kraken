# Wave 4f-D — Lean `4.38.0` Differential Fuzzer & Fidelity Report

- **Branch / Base**: `feat/lk-w4f-diff-fuzzer` on `a953fa78b`
- **Target Kernel Under Test**: Verified LeanQbe ELF64 full-kernel `.o` objects (`lk_rt_core_env.o`, `lk_tc_engine.o`, `lk_add_decl_ind.o`, emitted directly from `LeanQbeTest.T.Lk3cFullKernelX64Emit.emitX64FullKernelObjs` with zero `PrintC` and zero host-`cc` on verified kernel code)
- **Live Reference Oracle**: Upstream Lean `4.38.0-nightly-2026-12-07` (`6cb9bf8b09f224acd014db1b28f06c7608bc102b`, `libleanshared.so` — `lean_add_decl`, `lean_level_geq`, `lean_level_is_equiv`, `l_Lean_Level_normalize`, `lean_kernel_whnf`, `lean_kernel_is_def_eq`, `lean_kernel_check`)

## Reproducible Command

```bash
# 1. Ensure full-kernel ELF emitters are built (using shared Lake cache):
LAKE_CACHE_DIR=/usr/local/google/home/andreser/.gemini/jetski/brain/ad74adeb-c945-4c68-8e5a-2fcbac9e36e8/scratch/clean_lake_cache \
  bash scripts/build_bounded.sh \
    LeanQbeTest.T.Lk3cFullKernelX64Emit \
    LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpX64Real \
    LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.EmitC0X64Real \
    LeanQbe.T.Examples.LeanKernel.Accel.Hook.ElfEmit

# 2. Run the full differential fuzzing + sharded stdlib replay suite:
bash test/lean_kernel/diff_fuzz_438.sh --seed 0x4380F022
```

> Optional flags: `--skip-stdlib` (Suites 1–4 only, ~2.1s runtime after compile), `--only-stdlib` (Suite 5 only), `--seed <u64>`, `--json <path>`, `--out-dir <dir> --keep`.

---

## Summary Results (Primary Seed `0x4380F022`)

- **Suites 1–4 (Direct ELF64 `.o` vs live `libleanshared.so`)**: **6,290 cases**, **6,247 passed**, **43 mismatches** (all 43 trace cleanly to **5 genuine, newly discovered upstream divergences** documented below), **0 live-object leaks** (`lk_fk_rt_live_objs == 0` on every case), **1,231/1,231 `ConstantInfo` exact structural matches**, **2.124s** runtime.
- **4-Seed Stress Sweep (`0x4380F022`, `0x1337BEEF`, `0xCAFEBABE`, `0xDEADBEEF`)**: **25,157 differential cases**, **0 live-object leaks**, **0 mismatches** across all **10,224 `Level`** pairs, all **7,524 `TypeChecker`** edge cases, and all **4,600 randomized declaration mutations** — every single mismatch across all 4 seeds maps exclusively to the same 5 root causes below!
- **Suite 5 (Sharded Multi-Module `Init.*` + `Std.*` Replay)**: **16/16 modules PASS**, **8,200 declarations** (**8,231 `ConstantInfo`s**), **0 mismatches**, **0 upstream `type_checker` calls** (`up_tc == 0`) in `full-swap`, **0 live-object leaks**.

| Suite | Cases | Passed | Mismatches | Live-Obj Leaks | `ConstantInfo`s Checked | Runtime (s) | Notes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `Suite1_Levels` | 2,556 | **2,556** | **0** | **0** | — | 0.063 | 46 targeted `Canonical`/algebra + 210 basis + 2,300 depth 1–6 random (`is_geq`, `is_equiv`, `normalize`, `mk_max`, `mk_imax`) |
| `Suite2_TypeChecker` | 1,881 | **1,881** | **0** | **0** | 53 | 0.986 | Nat 15 ops + multi-limb + 128 MB/`UINT_MAX`, UTF-8 `String.ofList`/`String.rec`, struct eta/partial-eta/nested-eta/proj/Unit/K/`eta_expand_iota_reduce_recursor`, `Quot.lift`/`ind`, `letE`, `ReducibilityHints`, opaque/thm, 1,100 random exprs |
| `Suite3_Inductive` | 636 | 596 | **40** | **0** | 918 | 0.100 | **100% verdict & `ConstantInfo` parity** (250 acc / 386 rej, all 224 5-flag combos pass); all 40 mismatches are `Kernel.Exception` tags from Discoveries D3 & D4 |
| `Suite4_Exceptions_Mutations` | 1,217 | 1,214 | **3** | **0** | 260 | 0.746 | **1,150/1,150 random mutations PASS** + R169 non-canonical 1-limb MPZ & bad proj idx PASS + Tag 14 OOM PASS; 3 mismatches are Discoveries D1, D2, D5 |
| **Suites 1–4 Subtotal** | **6,290** | **6,247** | **43** | **0** | **1,231** | **2.124** | 0 leaks; 5 distinct root-cause divergences surfaced |
| `Suite5_Stdlib_Replay` (16 mods) | 8,200 | **8,200** | **0** | **0** | **8,231** | 67.325 | `full-shadow` + `full-swap`, `up_tc=0`, `leaks=0` |
| **Combined Grand Total** | **14,490** | **14,447** | **43** | **0** | **9,462** | **69.449** | |

### `Kernel.Exception` Tag Coverage (`0..16`)

| Tag | Variant | Hits (Seed `0x4380F022`) | Parity Status |
| ---: | --- | ---: | --- |
| `0` | `unknownConstant` | 40 | PASS (100% parity) |
| `1` | `alreadyDeclared` | 63 | PASS on env collisions; **D3** falsely emits tag `1` on intra-decl dup ctor |
| `2` | `declTypeMismatch` | 91 | PASS (100% parity) |
| `3` | `declHasMVars` | 45 | PASS on non-induct decls; **D4** emits tag `12` inside `inductDecl` |
| `4` | `declHasFVars` | 28 | PASS on non-induct decls; **D4** emits tag `12` inside `inductDecl` |
| `5` | `funExpected` | 21 | PASS (100% parity) |
| `6` | `typeExpected` | 58 | PASS (100% parity) |
| `7` | `letTypeMismatch` | 29 | PASS (100% parity) |
| `8` | `exprTypeMismatch` | 0 (N/A) | Unreachable via `lean_add_decl` in upstream `4.38.0` (`libleancpp.a` `type_checker.cpp.o` / `inductive.cpp.o` never throw `expr_type_mismatch_exception`; only catch-handlers reference its RTTI) |
| `9` | `appTypeMismatch` | 22 | PASS (100% parity) |
| `10` | `invalidProj` | 75 | PASS (100% parity, incl. huge MPZ idx & Prop-to-Type) |
| `11` | `thmTypeIsNotProp` | 157 | PASS (100% parity) |
| `12` | `other` | 552 | PASS (incl. R169 non-canonical 1-limb MPZ, 128 MB Nat guard, positivity / 2125, non-uniform params, dup/undef lparams, safe mutual, safe-calls-unsafe) |
| `13` | `deterministicTimeout` | 1 | PASS (`max_hb = 1` on 5,000-step `Nat.rec`) |
| `14` | `excessiveMemory` | 1 | PASS (verified clean OOM `rc=15` -> tag `14` with `live_objs == 0` on 16 KB slab) |
| `15` | `deepRecursion` | 1 | PASS when exceeding `16 * max_rec_depth` (200-deep @ `max_rec_depth = 8`); **D2** false reject in `(max_rec_depth, 16 * max_rec_depth]` and **D1** stack overflow on `tc_whnf` cycle |
| `16` | `interrupted` | 1 (upstream) | **D5**: upstream returns tag `16` when `IO.CancelToken` is set; ours ignores `cancel_tk` |

---

## Newly Discovered Real Upstream `4.38.0` Divergences (`5` Distinct Root Causes)

Per the mission rule, ZERO edits were made to `LeanQbe/` on `WT37`; every genuine divergence is preserved as a failing test in `diff_fuzz_438` and documented below for clean fixes in dedicated branch(es).

### D1 (`P0` — Crash / Stack Safety): Unbounded Recursion & `SIGSEGV` Stack Overflow in `tc_whnf -> tc_reduce_nat -> tc_reduce_bin_nat_op -> tc_whnf`

- **Fuzzer Case**: `Suite4_Exceptions_Mutations` / `S4_tc_whnf_nat_rec_50k_stack_overflow`
- **Minimal Reproducer**:
  - `thmDecl` proving `Eq Nat (Nat.rec (fun _ => Nat) 0 (fun _ ih => Nat.add ih 1) 50000) 50000` by `Eq.refl Nat 50000`, checked with `max_hb = 0, max_rec_depth = 1024` on a default 8 MB thread stack.
- **Observed**:
  - **Live Upstream `4.38.0` (`libleanshared.so`)**: Cleanly returns `Except.error Kernel.Exception.deepRecursion` (tag `15`), zero crash.
  - **Our ELF64 Kernel (`lk_tc_engine.o`)**: Recurses **120,829 stack frames deep** (`lean.tc_whnf -> lean.tc_reduce_nat -> lean.tc_reduce_bin_nat_op -> lean.tc_whnf -> ...`) and aborts via stack-overflow `SIGSEGV` -> `SIGABRT` (`SIGNAL(6)`), completely bypassing `max_rec_depth = 1024`!
- **Exact Root Cause**:
  - **Upstream `6cb9bf8b09`**: `src/kernel/type_checker.cpp` (`type_checker::whnf_core_cached`, confirmed in `libleancpp.a:type_checker.cpp.o` offset `0x4eab`) calls `lean::check_system()`, which checks physical remaining OS stack (`get_available_stack_size()`) and throws `lean::stack_space_exception` -> `Kernel.Exception.deepRecursion` before exhausting the stack.
  - **Our `LeanKernel`**: `LeanQbe/T/Examples/LeanKernel/TypeChecker/Whnf.lean:187` places `ScopedRecDepth` on `tc_whnf_core_cached`, which increments `tc->rec_depth` on entry and decrements it back on exit. However, `tc_whnf` (`Whnf.lean:450`), `tc_reduce_nat`, `tc_reduce_bin_nat_op` (`Whnf.lean:300-307`), `tc_reduce_pow` (`Whnf.lean:325-331`), `tc_reduce_shiftLeft`, and `tc_reduce_bin_nat_pred` hold **no `ScopedRecDepth` guard** and perform no stack-space check. Thus `tc_whnf -> tc_whnf_core (rec_depth: 0 -> 1 -> 0) -> tc_reduce_nat -> tc_reduce_bin_nat_op -> tc_whnf` recurses with **zero net `rec_depth` growth**, violating bounded recursion and overflowing the OS stack.
- **Recommended Fix**: Add `ScopedRecDepth guard(tc); TRY_VOID(tc_expect_guard(tc, guard.ok()));` at entry to `tc_whnf` (`Whnf.lean:450`) (or ensure `rec_depth` spans the `tc_whnf` loop across `tc_reduce_nat`), so every recursive `tc_whnf` frame is strictly bounded by `max_rec_depth` and cleanly returns `LK_ERR_DEEP_RECURSION`.

### D2 (`P1` — Verdict Mismatch): `max_rec_depth` Missing Upstream's `16x` (`<< 4`) Scaling

- **Fuzzer Case**: `Suite4_Exceptions_Mutations` / `S4_tag15_deep_rec_64_scale16x`
- **Minimal Reproducer**:
  - `defnDecl` of type `Nat` whose body is 64 nested beta-redexes `(fun x : Nat => Nat.add x 1) (...)`, checked with `max_hb = 0, max_rec_depth = 8`.
- **Observed**:
  - **Live Upstream `4.38.0` (`libleanshared.so`)**: **ACCEPTS** (`Except.ok`).
  - **Our ELF64 Kernel**: **REJECTS** with `rc=16` (`Kernel.Exception.deepRecursion`, tag `15`).
  - (When depth is increased to `200 > 8 * 16 = 128` in `S4_tag15_deep_rec_200`, both reject with exact tag `15: deepRecursion`.)
- **Exact Root Cause**:
  - **Upstream `6cb9bf8b09`**: `lean::scope_max_rec_depth::scope_max_rec_depth(size_t max)` (`libleanshared.so:_ZN4lean19scope_max_rec_depthC2Em+37`: `shl $0x4, %rdx`, clamped at `1ULL << 60`) multiplies the user `maxRecDepth` by **16** (analogous to `scope_max_heartbeat` multiplying `maxHeartbeats` by `1000`).
  - **Our `LeanKernel` / Shim**: `test/lean_kernel/lk_full_kernel_shim.cpp:1929-1930, 1966` multiplies `max_hb * 1000ULL`, but passes `(uint64_t)max_rec_depth` **unscaled (1x)** to `lk_fk_add_decl_lim`, and `LeanQbe/T/Examples/LeanKernel/TypeChecker/State.lean:934` stores `max_rec_depth` directly without `<< 4`.
- **Recommended Fix**: Scale non-zero `max_rec_depth` by `16` (clamped to `1ULL << 60`, or match `scope_max_rec_depth` in `lk_fk_add_decl_lim` / `lk_tc_init`), while keeping `D1`'s `ScopedRecDepth` on `tc_whnf` so total native stack stays strictly safe.

### D3 (`P2` — `Kernel.Exception` Tag Parity): Intra-Declaration Duplicate Constructor Emits `alreadyDeclared` (Tag `1`) Instead of `other` (Tag `12`)

- **Fuzzer Cases**: `Suite3_Inductive` / `S3_adv_dup_ctor` + 14 randomized `S3_rand_*_b8` cases (`15` hits on seed `0x4380F022`; **100% verdict parity** — both reject with `0` leaks).
- **Minimal Reproducer**:
  - `inductDecl [] 0 [{ name := `S3AdvDupCtor, type := Type 0, ctors := [{ name := `S3AdvDupCtor.c, type := S3AdvDupCtor }, { name := `S3AdvDupCtor.c, type := S3AdvDupCtor }], ... }] false`
- **Observed**:
  - **Live Upstream `4.38.0` (`libleanshared.so`)**: Rejects with `Kernel.Exception.other` (tag `12`).
  - **Our ELF64 Kernel**: Rejects with `rc=2` -> `Kernel.Exception.alreadyDeclared` (tag `1`).
- **Exact Root Cause**:
  - **Upstream `6cb9bf8b09`**: `src/kernel/inductive.cpp` (`add_inductive_fn::check_cnstr_types`) throws `kernel_exception(m_env, "duplicate constructor name ...")` (`Kernel.Exception.other`, tag `12`) when a constructor name duplicates an earlier constructor in the same `inductDecl`, reserving `already_declared_exception` (tag `1`) for collisions against constants already present in the environment.
  - **Our `LeanKernel`**: `LeanQbe/T/Examples/LeanKernel/Env/Inductive.lean:1647-1649` returns `LK_IND_ERR_DUP_NAME (4u)` for `ind_name_in_vec(m_s.pool, seen.ptr(), nm.raw()) != 0u`, and `LeanQbe/T/Examples/LeanKernel/FullKernel.lean:296-298` (`lk_fk_ind_err_to_ad_err`) maps `4u -> 2u (LK_ERR_ALREADY_DECLARED -> tag 1)`.
- **Recommended Fix**: Return `LK_IND_ERR_INVALID (2u)` (or a dedicated `LK_IND_ERR_DUP_CTOR` mapped to `13u = LK_ERR_OTHER`) at `Inductive.lean:1648` for intra-declaration duplicate constructor names, keeping `LK_IND_ERR_DUP_NAME (4u) -> 2u (alreadyDeclared)` strictly for `lk_env_contains` collisions.

### D4 (`P2` — `Kernel.Exception` Tag Parity): `Expr.mvar` / `Expr.fvar` Inside `inductDecl` Collapses to `other` (Tag `12`) Instead of `declHasMVars` (`3`) / `declHasFVars` (`4`)

- **Fuzzer Cases**: `Suite3_Inductive` / `S3_adv_mvar`, `S3_adv_fvar` + 23 randomized `S3_rand_*_b5` / `S3_rand_*_b6` cases (`25` hits on seed `0x4380F022`; **100% verdict parity** — both reject with `0` leaks).
- **Minimal Reproducer**:
  - `S3_adv_mvar`: `inductDecl [] 0 [{ name := `S3AdvMV, type := Type 0, ctors := [{ name := `S3AdvMV.mk, type := ?m0 -> S3AdvMV }], ... }] false`
  - `S3_adv_fvar`: `inductDecl [] 0 [{ name := `S3AdvFV, type := Type 0, ctors := [{ name := `S3AdvFV.mk, type := fvar(f0) -> S3AdvFV }], ... }] false`
- **Observed**:
  - **Live Upstream `4.38.0` (`libleanshared.so`)**: Rejects with `Kernel.Exception.declHasMVars` (tag `3`) for `mvar`, and `Kernel.Exception.declHasFVars` (tag `4`) for `fvar`.
  - **Our ELF64 Kernel**: Rejects with `rc=13` -> `Kernel.Exception.other` (tag `12`) for **both**.
- **Exact Root Cause**:
  - **Upstream `6cb9bf8b09`**: `src/kernel/inductive.cpp` calls `check_no_metavar_no_fvar` (`src/kernel/environment.cpp:86-99`), which throws `decl_has_mvars_exception` (tag `3`) vs `decl_has_fvars_exception` (tag `4`).
  - **Our `LeanKernel`**: `LeanQbe/T/Examples/LeanKernel/Env/Inductive.lean:147, 516, 831-832, 837-838` merges both cases into `LK_IND_ERR_HAS_MVAR_FVAR (5u)`, and `LeanQbe/T/Examples/LeanKernel/FullKernel.lean:289-303` (`lk_fk_ind_err_to_ad_err`) does not map `5u` at all, falling through to `13u (LK_ERR_OTHER -> tag 12)`.
- **Recommended Fix**: Split `LK_IND_ERR_HAS_MVAR_FVAR` into `LK_IND_ERR_HAS_MVAR` and `LK_IND_ERR_HAS_FVAR` in `Inductive.lean` and map them in `lk_fk_ind_err_to_ad_err` (`FullKernel.lean:289-303`) to `4u (LK_ERR_DECL_HAS_MVARS -> tag 3)` and `5u (LK_ERR_DECL_HAS_FVARS -> tag 4)`.

### D5 (`P2` — Cancellation Parity): `IO.CancelToken` (`cancel_tk` / `Kernel.Exception.interrupted`, Tag `16`) Not Checked

- **Fuzzer Case**: `Suite4_Exceptions_Mutations` / `S4_tag16_interrupted_cancel_tk`
- **Minimal Reproducer**:
  - Valid `thmDecl` (`Eq Nat (Nat.rec ... 400) 400`) passed to `lean_add_decl` with `cancelTk? = Option.some tk` after `IO.CancelToken.set tk`.
- **Observed**:
  - **Live Upstream `4.38.0` (`libleanshared.so`)**: Rejects with `Kernel.Exception.interrupted` (tag `16`).
  - **Our ELF64 Kernel**: Accepts (`rc=0`).
- **Exact Root Cause**:
  - **Upstream `6cb9bf8b09`**: `lean_add_decl` (`libleancpp.a:environment.cpp.o`, `lean::scope_cancel_tk`) installs `cancel_tk` for `check_system()` polling and throws `interrupted_exception` -> `Kernel.Exception.interrupted` (tag `16`).
  - **Our `LeanKernel` / Shim**: `lk_fk_add_decl_lim` (`FullKernel.lean:828-830`, `lk_full_kernel_abi.h:1932`) does not accept a cancellation flag/token, and `test/lean_kernel/lk_full_kernel_shim.cpp:2089` explicitly ignores `(void)cancel_tk;`.
- **Recommended Fix**: Pass a read-only cancellation-check callback or polled `uint32_t*` flag (or pre-check `IO.CancelToken.isSet` in `lk_full_kernel_shim.cpp` + poll inside `ScopedRecDepth` / `tc_whnf`) returning `17u (LK_ERR_INTERRUPTED -> tag 16)`.

---

## Suite 5 — Sharded Multi-Module Upstream Stdlib Replay (`Init.*` & `Std.*`)

All 16 non-empty upstream Lean `4.38.0` stdlib modules were replayed end-to-end through BOTH `--mode full-shadow` (asserting 100% verdict + `ConstantInfo` + cardinality + `quotInit` parity vs upstream `lean_add_decl`) AND `--mode full-swap` (upstream `type_checker` fail-closed, asserting `fk_up_tc_calls == 0`, `leaks == 0`):

| Module | Status | Decls | `ConstantInfo`s | `full-shadow` (ms) | `full-swap` (ms) | `up_tc` (`full-swap`) | Leaks |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `Init.Data.Int.Basic` | **PASS** | 98 | 105 | 147 | 138 | 0 | 0 |
| `Init.Data.Int.Gcd` | **PASS** | 271 | 271 | 389 | 315 | 0 | 0 |
| `Init.Data.Int.Lemmas` | **PASS** | 201 | 201 | 283 | 241 | 0 | 0 |
| `Init.Data.Array.Basic` | **PASS** | 353 | 355 | 443 | 354 | 0 | 0 |
| `Init.Data.Array.Lemmas` | **PASS** | 1,299 | 1,299 | 3,933 | 2,785 | 0 | 0 |
| `Init.Data.ByteArray.Basic` | **PASS** | 126 | 128 | 236 | 220 | 0 | 0 |
| `Init.Data.Fin.Basic` | **PASS** | 92 | 92 | 155 | 146 | 0 | 0 |
| `Init.Data.Fin.Lemmas` | **PASS** | 475 | 475 | 1,174 | 890 | 0 | 0 |
| `Init.Data.BitVec.Lemmas` | **PASS** | 2,158 | 2,158 | 19,631 | 14,532 | 0 | 0 |
| `Init.Data.String.Basic` | **PASS** | 1,024 | 1,024 | 2,159 | 1,597 | 0 | 0 |
| `Init.Data.String.Decode` | **PASS** | 512 | 518 | 2,623 | 1,977 | 0 | 0 |
| `Std.Data.DHashMap.Basic` | **PASS** | 128 | 132 | 275 | 258 | 0 | 0 |
| `Std.Data.DHashMap.Lemmas` | **PASS** | 1,108 | 1,108 | 2,582 | 1,785 | 0 | 0 |
| `Std.Data.DTreeMap.Basic` | **PASS** | 220 | 224 | 276 | 261 | 0 | 0 |
| `Std.Data.ExtHashMap.Basic` | **PASS** | 67 | 69 | 257 | 235 | 0 | 0 |
| `Std.Data.HashSet.Basic` | **PASS** | 68 | 72 | 219 | 252 | 0 | 0 |
| **Total (16 modules)** | **16/16 PASS** | **8,200** | **8,231** | **34,782** | **26,186** | **0** | **0** |

---

## Files Added (`test/lean_kernel/` Only — Zero Edits to `LeanQbe/` or `build_swapped_toolchain.sh`)

Every new file is strictly `< 102,400 B` (preflight non-Lean cap):
- `test/lean_kernel/diff_fuzz_438.sh` (`9.3 KB`) — deterministic entrypoint (Suites 1–5)
- `test/lean_kernel/diff_fuzz_438_common.hpp` (`38.6 KB`) — SplitMix64 PRNG, RAII Lean/C0 builders, `diff_add_decl` oracle, strict `ConstantInfo` comparator
- `test/lean_kernel/diff_fuzz_438_main.cpp` (`5.6 KB`) — CLI driver, JSON & summary reporter
- `test/lean_kernel/diff_fuzz_438_levels.cpp` (`15.3 KB`) — Suite 1 (`Level.Canonical` & algebra fuzzer, 2,556 cases)
- `test/lean_kernel/diff_fuzz_438_tc.cpp` (`44.7 KB`) — Suite 2 (`whnf`/`isDefEq`/`check` edge-case fuzzer, 1,881 cases)
- `test/lean_kernel/diff_fuzz_438_ind.cpp` (`26.5 KB`) — Suite 3 (inductive/mutual/nested grammar + 5-flag/7-flag matrix, 636 decls)
- `test/lean_kernel/diff_fuzz_438_mut.cpp` (`27.7 KB`) — Suite 4 (`Kernel.Exception` 0..16 + R169 guards + forked stack probe + 1,150 mutations, 1,217 cases)
- `test/lean_kernel/DIFF_FUZZ_438_REPORT.md` — this report
