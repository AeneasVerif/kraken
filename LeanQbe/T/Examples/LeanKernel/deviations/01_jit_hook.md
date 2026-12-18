# Deviation 01 — Mode-V Zero-SFI Verified JIT Reduction Hook (`[DIV-ACCEL]`)

- **Pinned upstream baseline:** Lean `4.38.0-nightly-2026-12-07` (`6cb9bf8b09f224acd014db1b28f06c7608bc102b`)
- **Port baseline:** `leanqbe` commit `88dfc8fd4`
- **Reversible patch:** `LeanQbe/T/Examples/LeanKernel/deviations/01_jit_hook.patch` (`97,503 B < 102,400 B`, SHA-256 `e1c895f421ad2c360d7a49251719a5c0c038773750cfde8b0900bca911d13846`)
- **Cross-reference:** `LeanQbe/T/Examples/LeanKernel/UPSTREAM_FIDELITY.md` (Section 3, `[DIV-ACCEL]`)

---

## 1. What Deviates from Upstream Lean `4.38.0`

Upstream Lean `4.38.0` (`src/kernel/type_checker.{h,cpp}`) reduces terms strictly through its C++ interpreter loop (`whnf_core` -> `reduce_nat` -> `unfold_definition`). It contains no native-code execution hook inside `type_checker::whnf` or `unfold_definition`.

`LeanKernel` introduces a single, strictly bounded, soundness-gated **Mode-V Zero-SFI Verified JIT Reduction Hook** (`[DIV-ACCEL]`) that optionally accelerates ground, proof-gated `LQB0` trigger applications (`runSafeLqb0Wp`, `evalWpLqb0`) during definitional reduction while preserving strict definitional inclusion (`Kernel_accel ⊆ Kernel_0`):

1. **`TypeChecker/AccelHook.lean` (added, `465` LOC, `11` compiled functions):**
   - Registers `lk_tc_accel.hpp` defining the `48`-byte POD descriptor `lean::AccelHooks` (`accel_cb`, `cb_ctx`, `in_accel_hook`, `wp_mode_enabled`, `hits`, `misses`, `rejected`) and `.sroa` RAII re-entrancy guard `lean::ScopedAccelGuard`.
   - Compiles `lk_cpp0_accel_hooks_init`, `lk_cpp0_whnf_ctx_is_synced`, ground-only cache helpers `lk_cpp0_whnf_cache_put_ground{,_alloc}`, gated `callInd` dispatchers `lk_cpp0_try_reduce_accel{,_gated}`, standalone wrappers `lk_cpp0_whnf{_core,}_accel`, and RAII result builders `lk_cpp0_mk_{nat_lit,prod_nat_nat,res_ok_pair}_expr`.
2. **`TypeChecker/State.lean` (struct field + `lk_tc_accel_dispatch` bridge):**
   - Adds `lean::AccelHooks *hooks` to `LkTypeChecker` (`sizeof`: `112 B -> 120 B`, offset `104`) and forwards `hooks` in `lk_tc_init` / clears it in `lk_tc_destroy`.
   - Adds live `lk_tc_accel_dispatch` (allocating a transient `LkWhnfCtx` bridge into `lk_cpp0_try_reduce_accel_gated(..., LK_WHNF_FLAG_DELTA)`) and 0-`callInd` `lk_tc_accel_dispatch_noop` for closed pure linking.
3. **`TypeChecker/Whnf.lean` (`tc_whnf` entry hook call-site):**
   - Adds a 12-line `if (tc->hooks != nullptr && tag == LK_EXPR_APP)` check at `tc_whnf` entry (after `whnf_cache` lookup, recording hits in `st->whnf_cache`).
   - **Never called inside `tc_whnf_core_cached` / `tc_whnf_core`**, preserving upstream `whnf_core` δ-freeness.
4. **`TypeChecker/Engine.lean` (module packaging):**
   - Adds `lkTcEngineNoAccel_fns`, `lkTcEngineLive_fns`, and `lkTcEngineLiveClosedMod` alongside the pure `136`-function `lkTcEngineOwn_fns`.
5. **`FullKernel.lean` & `FullKernelElf.lean` (Layer 1b stratification + lazy-δ unfold hook):**
   - Stratifies `lk_tc_set_err` + `TypeChecker/AccelHook` + live `lk_tc_accel_dispatch` into Layer 1b (`lkFkAccHookMod`, `13` fns, `maxBound ≤ 8192`).
   - Replaces `State.lean`'s `lk_tc_unfold_definition` inside Layer 2 with a Mode-V-aware `lk_tc_unfold_definition` so `is_def_eq` lazy-δ reduction also accelerates `LQB0` triggers without touching `whnf_core`.
   - Threads `lean::AccelHooks *hooks` through `LkFkCtx` (`32 B -> 40 B`), `lk_fk_{whnf_core,whnf,is_def_eq,infer,check,add_decl_lim,add_decl}`, and `lk_full_kernel_abi.h`.
6. **`SingleFile/Kernel.lean` (self-contained in-arena Mode-V wiring):**
   - Wires `lkWpHookMod` (`Accel/Hook/DispatchWp`), Layer 1b `lkSfAccHookMod`, Layer 2 Mode-V `lk_sf_tc_unfold_definition`, Layer 3b verified C0/C++0 callback `lk_sf_mode_v_cb` (direct local-`LkEnv` `lk_sf_check_expr_std3` + `lk_sf_verify_env_pinned` + empty-`lctx` non-reentrant `lk_tc_check`/`lk_tc_is_def_eq`), and Mode-V arena entrypoints (`lk_sf_check_decl_hooks`, `lk_sf_check_decls_hooks`, `lk_sf_check_file_mode_v`, `trusted_mv_ptr` / `out_hits_ptr` on `lk_sf_check_arena_native`).

---

## 2. Soundness & Isolation Invariants

- **Zero-cost default:** When `hooks == nullptr` (or `accel_cb == nullptr` / `wp_mode_enabled == 0u`), the hook executes a single null/flag check and falls straight through to upstream Lean `4.38.0` `tc_whnf` / `lk_tc_unfold_definition_core`.
- **Fail-closed safety gates (before any native execution):**
  1. `LK_WHNF_FLAG_DELTA` required; `CHEAP_REC`/`CHEAP_PROJ` disallowed (never fires in `whnf_core`).
  2. Expression `e` and its trailing proof argument `h` must be non-null, non-scalar, `Expr.app`, and ground (`LK_NON_GROUND_MASK == 0`).
  3. `ScopedAccelGuard` sets `in_accel_hook = 1u` across the callback (strict non-reentrancy).
  4. Direct `<= std3` `ProofGate` (`lk_ro_check_expr_std3` / `lk_sf_check_expr_std3`) rejects any proof depending on `sorryAx`, `opaque`/`partial`/`unsafe` declarations, non-`std3` axioms, spoofed `std3` axiom types, shadowed `Quot*`, or cycles.
  5. `EnvPinned` verifies exact AST equality of all pinned LQB0 definitions in the active environment.
  6. Empty-`lctx`, `hooks = NULL` `lk_tc_check` + `lk_tc_is_def_eq` verifies `h : CallSafe[Within] prog inBuf scrLen [fuel]`.
  7. Returned result `r` must be non-scalar ground `Expr`; OOM (`ctx->last_err != 0`) aborts cleanly with `0` leaks.
- **No `Core/`, `Runtime/`, or `Env/` modifications:** All `Runtime/`, `Core/`, and `Env/` modules (including `Quot`, `AddDecl`, `Inductive`, `InductiveNested`) are 100% untouched by `01_jit_hook.patch`.

---

## 3. Exact Mechanical Reversion & Build Proof (`git apply -R` + `--wfail`)

Applying `01_jit_hook.patch` in reverse (`git apply -R`) on commit `88dfc8fd4` cleanly deletes `TypeChecker/AccelHook.lean` and strips every Mode-V JIT hook touchpoint across the 6 modified files (`7 files changed, 125 insertions(+), 1395 deletions(-)`), leaving a pure upstream Lean `4.38.0` kernel port that compiles cleanly under `--wfail` and `#assert_std3`.

### Exact Verification Command Run in Throwaway Checkout (`/tmp/lk_dev01_revert_test`)

```bash
PATCH="$REPO/LeanQbe/T/Examples/LeanKernel/deviations/01_jit_hook.patch"
git clone --no-checkout "$REPO" /tmp/lk_dev01_revert_test
git -C /tmp/lk_dev01_revert_test checkout --detach 88dfc8fd4
cd /tmp/lk_dev01_revert_test

# 1. Verify clean 0-fuzz, 0-reject reverse application
git apply --check -R "$PATCH"
git apply -R "$PATCH"
git status --short
git diff --stat

# 2. Cleanly build all pure-upstream LeanKernel core modules under --wfail
LAKE_CACHE_DIR="$CLEAN_LAKE_CACHE" bash scripts/build_bounded.sh --wfail \
  LeanQbe.T.Examples.LeanKernel.Core.Abstract \
  LeanQbe.T.Examples.LeanKernel.Env.Quot \
  LeanQbe.T.Examples.LeanKernel.Env.AddDecl \
  LeanQbe.T.Examples.LeanKernel.Env.Inductive \
  LeanQbe.T.Examples.LeanKernel.Env.InductiveNested \
  LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx \
  LeanQbe.T.Examples.LeanKernel.TypeChecker.State \
  LeanQbe.T.Examples.LeanKernel.TypeChecker.Recursor \
  LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf \
  LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer \
  LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq \
  LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine \
  LeanQbe.T.Examples.LeanKernel.FullKernel \
  LeanQbe.T.Examples.LeanKernel.FullKernelElf \
  LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
```

### Observed Output

```text
HEAD is now at 88dfc8fd4 Merge fix/lk-438-d1d5-and-mathlib-shim (WT42): close Lean 4.38.0 fuzzer D1-D5 + Mathlib4 9208/9208 shim S1-S3/E1-E2 + Std3Guard speedups (Audit PASS 0 P0/0 P1)
 M LeanQbe/T/Examples/LeanKernel/FullKernel.lean
 M LeanQbe/T/Examples/LeanKernel/FullKernelElf.lean
 M LeanQbe/T/Examples/LeanKernel/SingleFile/Kernel.lean
 D LeanQbe/T/Examples/LeanKernel/TypeChecker/AccelHook.lean
 M LeanQbe/T/Examples/LeanKernel/TypeChecker/Engine.lean
 M LeanQbe/T/Examples/LeanKernel/TypeChecker/State.lean
 M LeanQbe/T/Examples/LeanKernel/TypeChecker/Whnf.lean
 LeanQbe/T/Examples/LeanKernel/FullKernel.lean      | 202 ++-----
 LeanQbe/T/Examples/LeanKernel/FullKernelElf.lean   |  11 +-
 .../T/Examples/LeanKernel/SingleFile/Kernel.lean   | 655 ++-------------------
 .../Examples/LeanKernel/TypeChecker/AccelHook.lean | 465 ---------------
 .../T/Examples/LeanKernel/TypeChecker/Engine.lean  |  52 +-
 .../T/Examples/LeanKernel/TypeChecker/State.lean   | 116 +---
 .../T/Examples/LeanKernel/TypeChecker/Whnf.lean    |  19 +-
 7 files changed, 125 insertions(+), 1395 deletions(-)

Build completed successfully (1072 jobs).
```

*(All reverted `.lean` files also passed `0` lines `> 100` cols, and `/tmp/lk_dev01_revert_test` was removed immediately after verification.)*

### LIFO Patch-Stack Note (Post-`WT43` `89af78c8f+` / `WT49-Perf` `837e77ce2+`)

On commits including `[DIV-STD3-CACHE]` (`89af78c8f+`) and `[DIV-UPSTREAM-CACHE]` (`837e77ce2+`), `deviations/02_std3_clean_caching.patch` stacks atop `01_jit_hook.patch` (inserting the `lk_env_const_proof_fastpath` shortcut inside `SingleFile/Kernel.lean:lk_sf_mode_v_check_proof` and extending `lkSfRtCoreEnv_fns_wf`), and `deviations/03_upstream_env_cache.patch` stacks atop `02_std3_clean_caching.patch` (adding `LK_ENTRY_UPSTREAM_CACHED` memoization in `Env/Environment.lean:lk_env_find_rt`). Revert all three deviations in exact LIFO order (matching `python3 scripts/check_lk_upstream_fidelity.py --verify-revert`):

```bash
git apply -R LeanQbe/T/Examples/LeanKernel/deviations/03_upstream_env_cache.patch
git apply -R LeanQbe/T/Examples/LeanKernel/deviations/02_std3_clean_caching.patch
git apply -R LeanQbe/T/Examples/LeanKernel/deviations/01_jit_hook.patch
```

All three steps apply with `0` fuzz and `0` rejects (`01_jit_hook.patch` itself is unchanged: `97,503 B`, SHA-256 `e1c895f421ad2c360d7a49251719a5c0c038773750cfde8b0900bca911d13846`); see `deviations/02_std3_clean_caching.md` and `deviations/03_upstream_env_cache.md` for full revert details.
