# Deviation 03 — Persistent Upstream Constant Memoization in `lk_env_find_rt` (`[DIV-UPSTREAM-CACHE]`)

- **Pinned upstream baseline:** Lean `4.38.0-nightly-2026-12-07` (`6cb9bf8b09f224acd014db1b28f06c7608bc102b`)
- **Port baseline:** `leanqbe` commit `1429aaf84` (stacked cleanly atop `02_std3_clean_caching.patch`)
- **Reversible patch:** `LeanQbe/T/Examples/LeanKernel/deviations/03_upstream_env_cache.patch` (`7,692 B < 102,400 B`, SHA-256 `34c7709107f5cf38f2532e33969674be058648edf9f9f9a88ff1356b3d1a7298`)
- **Cross-reference:** `LeanQbe/T/Examples/LeanKernel/UPSTREAM_FIDELITY.md` (Section 2.3 & Section 3, `[DIV-UPSTREAM-CACHE]`)

---

## 1. What Deviates from Upstream Lean `4.38.0`

Upstream Lean `4.38.0` (`src/library/const_cache.cpp`) caches `ImportedConsts` lookups in a lock-free C++ open-addressing hash table (`g_global_cache` / `ImportedConsts.cache?`) so repeated `environment::find` queries avoid re-traversing `ImportedTree` / `ConstTrie`.

Because verified C0 (`Env/UpstreamEnv.lean`) operates purely read-only over upstream `ImportedTree` without invoking C++ external objects, repeated `lk_env_find_rt` queries on persistent `.olean` constants previously missed `LkEnv.entries`, re-walked `map₂` (`lk_up_phashmap_find`), heap-allocated a path buffer, binary-searched `ImportedTree`/`ConstTrie`, and discarded the result (`12–16%` of total CPU on `Rv32iMini`, `6–8%` on `Env.Cert`, `5%` on `Conservativity`).

This single-file deviation (`Env/Environment.lean`) brings O(1) flat-table caching parity with `src/library/const_cache.cpp` with **zero struct-size change** (`sizeof(LkEnv) == 64 B`, `sizeof(LkEnvEntry) == 32 B`):

1. **`LK_ENTRY_UPSTREAM_CACHED` (bit `33` of `LkEnvEntry.state`, `0x0000000200000000ULL`):**
   - Low 2 bits remain `LK_SLOT_STATE_MASK` (`0/1/2`); bit `32` remains `LK_ENTRY_STD3_CLEAN`.
   - `lk_env_rehash` preserves all upper bits; `lk_env_insert_core` overwrites `state = LK_SLOT_USED` (clearing bit `33` if `add_decl_without_checking` overwrites a cached entry).
   - `lk_env_attach_upstream` and `lk_env_detach_upstream` evict every bit-33 (`LK_ENTRY_UPSTREAM_CACHED`) slot to `LK_SLOT_TOMB` (zeroing `name`/`hash`/`cinfo`, decrementing `env->len`, incrementing `env->tombstones`; verified in `Env/ProofsDecl.lean` & `Env/Cert.lean`), preventing stale cross-environment shadowing after detach or re-attach without requiring `LkRuntime *` (all bit-33 entries are strictly persistent `m_rc == 0`).
2. **`lk_env_find_rt` persistent upstream memoization (`Env/Environment.lean`):**
   - On a persistent (`lk_is_persistent(r) != 0u`) upstream hit, inserts `(cname, h, r, LK_SLOT_USED | LK_ENTRY_UPSTREAM_CACHED)` into `env->entries` (choosing persistent `name` when persistent, else `lk_cinfo_name(r)` guarded by `cname == name || lk_name_eq(pool, cname, name) != 0u` so malformed upstream `cinfo.name != name` fails closed), preserving `env->version` and `env->quot_init` so TypeChecker's 7 caches are never flushed by read-only memoization.
   - Also preserves `env->version` and `env->quot_init` around on-demand `map₂` import (`LK_UP_FIND_NONPERSISTENT`).
   - Host shim (`lk_full_kernel_shim.cpp`) and differential fuzzer (`diff_fuzz_438_common.hpp`) skip `LK_ENTRY_UPSTREAM_CACHED` slots when exporting newly added constants, and keep a persistent `(iconsts, local_root, quot_init)`-keyed read-only `LkEnv` across `Lean.Kernel.{check,whnf,isDefEq}` calls (`live_objs == 0`).

---

## 2. Soundness & Reversibility

- **Exact functional equivalence:** `upstream_env` is immutable throughout a kernel call; caching a persistent `(name -> cinfo)` lookup in `env->entries` returns the identical borrowed `ConstantInfo` on every subsequent lookup while keeping `rt->live_objs == 0` (both `cname` and `r` have `m_rc == 0`).
- **Duplicate / overwrite safety:** `lk_env_add_const` still rejects duplicate names (`LK_ENV_DUP`); `lk_env_set_const` clears bit `33` and bumps `env->version`; `LK_ENTRY_STD3_CLEAN` (bit `32`) remains `0` on cached upstream entries (fail-closed).
- **One-shot LIFO revert:** `git apply -R LeanQbe/T/Examples/LeanKernel/deviations/03_upstream_env_cache.patch` reverts cleanly back to the `02` tree (`check_lk_upstream_fidelity.py --verify-revert == OK`).
