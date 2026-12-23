# LeanKernel Upstream Fidelity Ledger (`Lean 4.38.0`)

## 1. Pinned Baseline, Scope & Empirical Verification Summary

- **Pinned upstream baseline:** Lean `4.38.0-nightly-2026-12-07`, commit `6cb9bf8b09f224acd014db1b28f06c7608bc102b` (`feat: lake: no-overwrite cache uploads`).
- **Port snapshot covered by this ledger:** `leanqbe` commit `59efc5fc4` (unchanged in `LeanKernel/` since `89af78c8f`), covering all **37** C0 / C++0 / `c0++1` implementation files (**1,053** compiled functions across `Runtime/`, `Core/`, `Env/`, `TypeChecker/`, `FullKernel.lean`, and `SingleFile/`, including the `40` self-contained `[DIV-STD3-CACHE]` functions in `Env/Std3CleanCacheC0.lean`).
- **Automated mechanical enforcement:** `scripts/check_lk_upstream_fidelity.py` deterministically verifies 100% bijection between all **1,053** compiled C0 / C++0 / `c0++1` functions across `LeanKernel/` and the per-file tables below (zero undocumented functions, zero stale symbols, zero wildcards) and verifies all `deviations/*.{md,patch}` artifacts exist, revert cleanly in LIFO stack order (`--verify-revert`), and remain strictly `< 102,400 B`.
- **Standalone acceleration subsystem (`Accel/`):** `LeanQbe/T/Examples/LeanKernel/Accel/` (`CoreVM`, `Hook`, `SfiWrapC0`, `JitA64`, `JitX64`, `JitWp`, `JitWpA64`, `JitWpX64`, `Qbe3WpKernelSound*`) has no upstream Lean `4.38.0` counterpart; its integration boundary and performance caches are isolated as a three-patch LIFO reversible deviation stack in `deviations/`:
  1. `deviations/01_jit_hook.md` + `deviations/01_jit_hook.patch` (`[DIV-ACCEL]`: Mode-V Zero-SFI JIT hook),
  2. `deviations/02_std3_clean_caching.md` + `deviations/02_std3_clean_caching.patch` (`[DIV-STD3-CACHE]`: Phase 2 `std3Clean` / `EnvPinned` / `.olean` `Std3CleanExt` caching, covering the `40` functions in `Env/Std3CleanCacheC0.lean`, the `3` read-only cache helpers `lk_ro_env_clean_lookup`, `lk_ro_check_expr_std3_cached`, and `lk_ro_const_proof_fastpath` in `Accel/Hook/ProofGate.lean`, and all call-site bitmask/fast-path hooks), and
  3. `deviations/03_upstream_env_cache.md` + `deviations/03_upstream_env_cache.patch` (`[DIV-UPSTREAM-CACHE]`: version-preserving O(1) persistent upstream constant memoization in `lk_env_find_rt` using bit `33` `LK_ENTRY_UPSTREAM_CACHED`, mirroring upstream `src/library/const_cache.cpp`).
  Applying `git apply -R` in LIFO order (`03` -> `02` -> `01`) cleanly strips all deviations back to pure upstream Lean `4.38.0`.
- **Test/proof drivers excluded from port ledger:** `Runtime/Cert.lean` (`lk2aNatDrv` smoke driver) and `SingleFile/MutationTest.lean` (`lkSfModeVMutSrc` negative mutant harness).

### Empirical Parity & Build Evidence (Verified on `88dfc8fd4` & `89af78c8f`)

| Verification Campaign | Target / Oracle | Scope & Volume | Result |
|---|---|---|---|
| **Live Lean `4.38.0` Differential Fuzzer — Primary Seed `0x4380F022`** (`test/lean_kernel/DIFF_FUZZ_438_REPORT.md`) | Verified ELF64 `.o` (`lk_rt_core_env.o`, `lk_tc_engine.o`, `lk_add_decl_ind.o`) vs live `libleanshared.so` (`6cb9bf8b09`) | Suites 1–4 (`6,290` cases: Levels, TypeChecker, Inductive, Exceptions `0..16` & Mutations; `1,232/1,232` `ConstantInfo` structural matches) + Suite 5 (`16/16` `Init.*`/`Std.*` modules, `8,200` decls, `8,231` `ConstantInfo`s) | **`14,490 / 14,490` PASS**, **`0` mismatches**, **`0` live-obj leaks**, `up_tc == 0` (`D1–D5` closed; `6,290/6,290` re-verified post-WT43 on `89af78c8f`) |
| **Live Lean `4.38.0` Differential Fuzzer — 4-Seed Stress Sweep** (`0x4380F022`, `0x1337BEEF`, `0xCAFEBABE`, `0xDEADBEEF`) | Verified ELF64 `.o` vs live `libleanshared.so` (`6cb9bf8b09`) | `10,224` Level pairs, `7,524` TypeChecker edge cases, `2,544` Inductive decls, `4,868` exception/mutation cases (`4,967/4,967` `ConstantInfo` exact matches) | **`25,160 / 25,160` PASS**, **`0` mismatches**, **`0` leaks** |
| **Full Live Mathlib4 + 8 Dependencies Build from Scratch** (`downstream-lean4 @ 5587f4b1`, `nightly-2026-12-07`, `LAKE_ARTIFACT_CACHE=0`) | Swapped `bin/lean` linking verified ELF64 `.o`s with upstream `type_checker` trapped fail-closed (`up_tc == 0`) | All `8,755` `Mathlib.*` + root `Mathlib.olean` + `452` dep `.olean`s (`Cli`, `Batteries`, `Qq`, `Aesop`, `ProofWidgets`, `ImportGraph`, `LeanSearchClient`, `Plausible`) | **`9,208 / 9,208` (`100.00%`)**, **`693,982` live decls**, **`704,190` `ConstantInfo`s**, `156` `lean_kernel_check`, `9` `lean_kernel_whnf`, **`0` leaks**, **`up_tc == 0`** |
| **Mathlib4 Sharded `full-shadow` Replay** (Campaigns B-2 + B-3 live-built `.olean`s, plus B-1 prebuilt cache) | Verified ELF64 kernel vs live upstream `lean_add_decl` (`967.7M` upstream `type_checker` calls in B-2+B-3; `41.77M` in B-1) | `4,272` unique live-built Mathlib4 modules (`3,898` stock + `374` heavy/ablation incl. `Indization`, `PushforwardContinuous`, `Mathlib` root) + `1,581` cached B-1 modules + live `tc_shadow/bin/lean` on `UpperHalfPlane.Metric` (`64/64`) | **`288,600 / 288,600` exact matches** (B-2+B-3) + **`98,979 / 98,979`** (B-1), **`0` mismatches**, **`0` leaks** |
| **Phase 2 `std3Clean` / `EnvPinned` / `.olean` `Std3CleanExt` & `T3-10a..i` Suite** (`test/lean_kernel/run_std3_clean_cache_test.sh`, `89af78c8f`) | Verified ELF64 `.o` (`817 T` x86-64 / `818 T` AArch64) vs live `libleanshared.so` (`6cb9bf8b09`) | Incremental `add_decl` + mutual inductive + Mode 3A DAG + Mode 3B zero-trust hint verifier + `T3-10a..i` adversarial regressions (`sorryAx`, spoofed `propext`, pruned body, cycles, `check == 0` overwrite, key/name spoof, tagged scalar) | **ALL `T3-10a..i` PASS**, **`0` leaks**; `~256–345 ns` cached `const`-proof fast path (`14.6×–18.9×` speedup), `2.2–2.9 ns` `EnvPinned` hit |
| **Throwaway `--wfail` Deviation Revert Matrix** (`59efc5fc4`, `deviations/02_std3_clean_caching.md`) | Clean detached checkouts of `59efc5fc4` under `scripts/build_bounded.sh -j 4 -m 24G -t 600 --wfail` | (a) `-R 02` alone (`18` targets), (b) LIFO `-R 02 && -R 01` pure upstream `4.38.0` (`18` targets + forward round-trip), (c) semantic `02` without `01` (`19` targets incl. `Env.Std3CleanCacheC0`) | **(a) `1074` jobs OK (`168s`, `0` fuzz)**, **(b) `1072` jobs OK (`221s`, `0` fuzz, `0`-diff round-trip)**, **(c) `1074` jobs OK (`251s`)** |
| **Double+ Cover Static Fidelity Audit** (`136/136` call-edge scouts, `min_cov = 2`, `avg_cov = 2.61`, audited at `33cd2c530` -> closed by `88dfc8fd4`) | Line-by-line review against `6cb9bf8b09` | `1,056` functions across `33` implementation files | **`0` memory/RC/UB/UAF defects**; all `2` P0s (`Level.Canonical`), `TCB-P0-2`, `R169-P1-1/2`, all `10` active-engine P1s (`P1-01..P1-10`), and `D1–D5` closed on `88dfc8fd4` |

### Status Legend

- **`1:1`:** Matches upstream Lean `4.38.0` (`6cb9bf8b09`) control flow, edge cases, and semantics up to the listed `[DIV-*]` mechanical porting conventions.
- **`Adapted`:** Equivalent or intentionally scoped semantics implemented with a different representation, container, or API boundary (e.g., `C0MultiHeap` containers, `UpstreamEnv` read-only `.olean` bridge, `TCB-P0-2` structural ingress validators, standalone `LK-2c` subset, or `FullKernel`/`SingleFile` C ABI adapters).
- **`Deviation`:** Deliberate non-upstream feature isolated behind a reversible patch in `deviations/` (`deviations/01_jit_hook.{md,patch}` for `[DIV-ACCEL]`, `deviations/02_std3_clean_caching.{md,patch}` for `[DIV-STD3-CACHE]`, and `deviations/03_upstream_env_cache.{md,patch}` for `[DIV-UPSTREAM-CACHE]`).
- **`Omitted`:** Present in upstream `src/kernel/` or `src/runtime/` and intentionally left unported (see Section 4).

---

## 2. Module-by-Module & Function-by-Function Correspondence Ledger (`37` Files, `1,053` Compiled Functions)


### 2.1 `Runtime/` (`7` Files, `159` Compiled Functions)


#### `Runtime/LeanObj.lean` (66 fns) — vs `src/include/lean/lean.h`, `src/runtime/object.cpp`, `src/runtime/utf8.cpp`

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/runtime/object.cpp:328-448` (runtime arena & delete stack) | `C0MultiHeap` runtime init/slab/del-stack lifecycle | `lk_rt_init`, `lk_rt_add_region`, `lk_rt_reserve_del_stack`, `lk_rt_destroy` | `Adapted` | `[DIV-ALLOC]`, `[DIV-NOGLOB]` |
| `src/include/lean/lean.h:366-368` | `lean_box`, `lean_unbox`, `lean_is_scalar` | `lk_box`, `lk_unbox`, `lk_is_scalar` | `1:1` | — |
| `src/include/lean/lean.h:617-647`, `src/include/lean/lean.h:764-805` | `lean_obj_tag`, `lean_is_persistent`, `lean_is_exclusive`, `lean_is_exclusive_obj`, `lean_is_shared`, `lean_is_mt` | `lk_obj_tag`, `lk_is_persistent`, `lk_is_exclusive`, `lk_is_exclusive_obj`, `lk_is_shared`, `lk_is_mt_or_sticky` | `1:1` | `[DIV-ALLOC]` |
| `src/include/lean/lean.h:832-841` | `lean_set_non_heap_header` | `lk_set_non_heap_header` | `1:1` | `[DIV-ALLOC]` |
| `src/include/lean/lean.h:714-750`, `src/runtime/object.cpp:328-448` | `lean_inc_n`, `lean_inc`, `lean_dec_ref`, iterative `lean_del_core` / `lean_dec` | `lk_inc_n`, `lk_inc`, `lk_dec_ref_inline`, `lk_del_push`, `lk_dec_child`, `lk_drop_children`, `lk_dec` | `Adapted` | `[DIV-ALLOC]` |
| `src/include/lean/lean.h:849-967`, `src/include/lean/lean.h:3730-3744` | `lean_alloc_ctor`, `lean_ctor_{num_objs,set_tag,get,set,release,get_uint*,set_uint*,get_usize,set_usize}`, `lean_expr_data` | `lk_alloc_ctor`, `lk_ctor_num_objs`, `lk_ctor_set_tag`, `lk_ctor_get`, `lk_ctor_set`, `lk_ctor_release`, `lk_ctor_get_uint8`, `lk_ctor_set_uint8`, `lk_ctor_get_uint16`, `lk_ctor_set_uint16`, `lk_ctor_get_uint32`, `lk_ctor_set_uint32`, `lk_ctor_get_uint64`, `lk_ctor_set_uint64`, `lk_ctor_get_usize`, `lk_ctor_set_usize`, `lk_expr_data` | `1:1` | `[DIV-ALLOC]` |
| `src/include/lean/lean.h:985-1002` | `lean_alloc_closure`, `lean_closure_{get,set}` | `lk_alloc_closure`, `lk_closure_get`, `lk_closure_set` | `1:1` | `[DIV-ALLOC]` |
| `src/include/lean/lean.h:1033-1072` | `lean_alloc_array`, `lean_array_{size,capacity,get_core,set_core,mark_linear_core,is_marked_linear}` | `lk_alloc_array`, `lk_array_size`, `lk_array_capacity`, `lk_array_get`, `lk_array_set`, `lk_array_mark_linear`, `lk_array_is_marked_linear` | `1:1` | `[DIV-ALLOC]` |
| `src/include/lean/lean.h:1242-1275` | `lean_alloc_sarray`, `lean_sarray_{elem_size,size,capacity,mark_linear_core,is_marked_linear}` | `lk_alloc_sarray`, `lk_sarray_elem_size`, `lk_sarray_size`, `lk_sarray_capacity`, `lk_sarray_mark_linear`, `lk_sarray_is_marked_linear` | `1:1` | `[DIV-ALLOC]` |
| `src/include/lean/lean.h:1438-1461`, `src/runtime/object.cpp:2161-2172`, `src/runtime/utf8.cpp:13-41` | `lean_utf8_n_strlen`, `lean_alloc_string`, `lean_mk_string_from_bytes_unchecked`, `lean_string_{size,capacity,len,uget_byte_fast}` | `lk_utf8_strlen`, `lk_alloc_string`, `lk_mk_string_from_bytes`, `lk_string_size`, `lk_string_capacity`, `lk_string_len`, `lk_string_byte_at` | `Adapted` | `[DIV-ALLOC]`, `[DIV-EXN]` |
| `src/include/lean/lean.h:1584-1669`, `src/runtime/object.cpp:1202-1399` | `lean_mk_thunk`, `lean_task_*`, `lean_st_mk_ref`, `lean_alloc_external`, `lean_promise_*` | `lk_alloc_thunk`, `lk_alloc_task`, `lk_alloc_ref`, `lk_alloc_external`, `lk_alloc_promise` | `Adapted` | `[DIV-ALLOC]` |
| `src/include/lean/lean.h:817-818`, `src/runtime/object.cpp:605-715` | `lean_mark_persistent`, `lean_mark_mt`, `lean_apply_1..16`, `lean_apply_{n,m}` | *(none)* | `Omitted` | — |

*Note:* `lk_mk_string_from_bytes` implements `lean_mk_string_from_bytes_unchecked` (`object.cpp:2170-2172`, assuming valid UTF-8, zero internal untrusted callers).


#### `Runtime/MpzBridge.lean` (27 fns) — vs `src/include/lean/lean.h`, `src/runtime/object.cpp`, `src/runtime/mpz.cpp`

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/runtime/object.cpp:1426-1458` | `mpz_to_nat_core`, `lean_alloc_mpz`, `lean_big_uint64_to_nat` | `lk_finish_mpz_limbs`, `lk_alloc_mpz_limbs`, `lk_alloc_mpz_u64`, `lk_nat_from_u64` | `1:1` | `[DIV-ALLOC]` |
| `src/runtime/object.cpp:2697-2797`, `src/runtime/mpz.cpp:544-585`, `src/runtime/mpz.cpp:925-970` | `lean_nat_to_size_t`, `mpz::get_size_t`, `lean_nat_size_in_bytes` | `lk_nat_to_u64_sat`, `lk_nat_to_u64_mod`, `lk_nat_size_in_bytes` | `1:1` | — |
| `src/include/lean/lean.h:1730-1916`, `src/runtime/object.cpp:1460-1700` | `lean_nat_{eq,le,lt,succ,add,sub,mul,div,mod,gcd,pow,land,lor,lxor,shiftl,shiftr}` | `lk_nat_beq`, `lk_nat_ble`, `lk_nat_lt`, `lk_mpz_add_u64`, `lk_mpz_add_mpz`, `lk_nat_succ`, `lk_nat_add`, `lk_nat_sub`, `lk_nat_mul`, `lk_nat_divmod`, `lk_nat_div`, `lk_nat_mod`, `lk_nat_gcd`, `lk_nat_pow`, `lk_nat_bitwise_slow`, `lk_nat_land`, `lk_nat_lor`, `lk_nat_lxor`, `lk_nat_shl`, `lk_nat_shr` | `1:1` | `[DIV-ALLOC]` |
| `src/include/lean/lean.h:1931-2240` | `lean_int_*` signed arbitrary-precision `Int` ops | *(none)* | `Omitted` | — |


#### `Runtime/Buffer.lean` (8 fns) — vs `src/runtime/buffer.h`

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/runtime/buffer.h:21-209` | `buffer<T, N>` flat C0 `LkU64Buf` ops + C++0 smoke harnesses | `lk_buf8_init`, `lk_buf8_push`, `lk_buf8_pop`, `lk_buf8_get`, `lk_buf8_destroy`, `lk_cpp_buffer_u64_test`, `lk_cpp_buffer_u32_test`, `lk_cpp_obj_buffer_raii_test` | `1:1` | `[DIV-ALLOC]` |

*Header abstractions (`lk_buffer.hpp`):* `lean::buffer<T, N>`, `lean::obj_buffer<N>`.


#### `Runtime/HashMap.lean` (30 fns) — vs `src/kernel/ptr_pair_set.h`, `src/kernel/replace_fn.h`, `src/kernel/expr_maps.h`

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/expr_maps.h:14-15` | `lean::unordered_map` (`LkHashMap` & RC-owning `lk_obj_hmap_*`) | `lk_hash_u64`, `lk_hash_pair`, `lk_hmap_init`, `lk_hmap_destroy`, `lk_hmap_rehash`, `lk_hmap_find`, `lk_hmap_get_or`, `lk_hmap_insert`, `lk_hmap_erase`, `lk_obj_hmap_insert`, `lk_obj_hmap_erase`, `lk_obj_hmap_destroy` | `Adapted` | `[DIV-ALLOC]` |
| `src/kernel/ptr_pair_set.h:16-74` | `ptr_pair_set` (`LkPtrPairSet` & symmetric RC-owning `LkObjPtrPairSet`) | `lk_pset_init`, `lk_pset_destroy`, `lk_pset_clear`, `lk_pset_rehash`, `lk_pset_contains`, `lk_pset_insert`, `lk_obj_pset_init`, `lk_obj_pset_rehash`, `lk_obj_pset_contains`, `lk_obj_pset_contains_sym`, `lk_obj_pset_clear`, `lk_obj_pset_destroy`, `lk_obj_pset_insert_sym` | `Adapted` | `[DIV-ALLOC]` |
| `src/kernel/replace_fn.h:21-93` | 16-slot prototype direct-mapped replace cache (superseded by `Core/Replace.lean`) | `lk_rcache16_init`, `lk_rcache16_slot`, `lk_rcache16_lookup`, `lk_rcache16_insert`, `lk_rcache16_clear` | `Adapted` | `[DIV-ALLOC]` |


#### `Runtime/RbMap.lean` (18 fns) — vs `src/util/rb_tree.h`, `src/util/rb_map.h`

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/util/rb_tree.h:39-500`, `src/util/rb_map.h:17-146` | `rb_tree<T, CMP>` / `rb_map<K, T, CMP>` (Okasaki balanced persistent RB-tree over `u64` keys) | `lk_rb_empty`, `lk_rb_is_empty`, `lk_rb_is_red`, `lk_rb_mk_node`, `lk_rb_find`, `lk_rb_contains`, `lk_rb_find_or`, `lk_rb_make_black`, `lk_rb_balance`, `lk_rb_insert`, `lk_rb_check_inv`, `lk_rb_has_red_red`, `lk_rb_insert_owned`, `lk_rb_del_bal_left_blk`, `lk_rb_del_bal_left`, `lk_rb_del_bal_right_blk`, `lk_rb_del_bal_right`, `lk_rb_erase` | `Adapted` | `[DIV-ALLOC]` |


#### `Runtime/ObjectRef.lean` (9 fns) — vs `src/runtime/object_ref.h`

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/runtime/object_ref.h:15-163` | `object_ref` / `option_ref` / `pair_ref` / `string_ref` / `array_ref` C++0 RAII lifecycle helpers & self-tests | `take_ref_by_val`, `borrow_ref_const`, `make_shared_ref`, `lk_objref_copy_roundtrip`, `lk_objref_nrvo_make`, `lk_scoped_objref_outlive`, `lk_objref_exit_paths`, `lk_objref_full_lifecycle`, `lk_objref_wrappers_test` | `Adapted` | `[DIV-ALLOC]` |

*Header abstractions (`lk_object_ref.hpp`):* `object_ref`, `option_ref`, `pair_ref`, `string_ref`, `array_ref`, `scoped_obj_ref`, `rt_ref`.


#### `Runtime/ContainersCpp.lean` (1 fn) — vs `src/util/rb_map.h`

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/util/rb_map.h:16-37` | Move-only `lean::rb_map` (`u64_cmp`) C++0 smoke harness (`P1-08` fixed in `c5eb32fbc`) | `lk_cpp_rb_map_test` | `Adapted` | `[DIV-ALLOC]` |

*Header abstractions (`lk_rb_map_cpp.hpp`):* `lean::u64_cmp`, `lean::rb_map`.


### 2.2 `Core/` (`9` Files, `182` Compiled Functions)


#### `Core/Name.lean` (34 fns) — vs `src/runtime/hash.h`, `src/runtime/object.cpp`, `src/runtime/mpz.cpp`, `src/util/name.{h,cpp}`

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/runtime/hash.h:14-19`, `src/include/lean/lean.h:1893-1895`, `src/runtime/mpz.cpp:22-34` | `lean_uint64_mix_hash`, `lean_uint32_mix_hash`, `lean_string_hash`, `lean_nat_hash` (full multi-limb `mpz::hash64`, `P1-01` fixed in `c5eb32fbc`) | `lk_mix_hash`, `lk_mix_hash32`, `lk_hash_str_bytes`, `lk_string_hash`, `lk_nat_hash`, `lk_name_num_hash_part` | `1:1` | — |
| `src/runtime/object.cpp:2274-2308` | `lean_string_eq_cold`, `lean_string_compare`, Nat compare helper | `lk_string_eq`, `lk_string_cmp`, `lk_nat_cmp`, `lk_string_append` | `1:1` | `[DIV-ALLOC]` |
| `src/include/lean/lean.h:3375-3395`, `src/util/name.h:121-155`, `src/util/name.cpp:95-163` | `name::{anonymous,hash,mk_str,mk_num,eq,quick_cmp,quick_lt,cmp_core,lt,get_root,is_prefix_of}` | `lk_name_anon`, `lk_name_hash`, `lk_name_mk_str`, `lk_name_mk_num`, `lk_name_eq`, `lk_name_quick_cmp`, `lk_name_quick_lt`, `lk_name_cmp`, `lk_name_lt`, `lk_name_get_root`, `lk_name_is_prefix_of` | `1:1` | `[DIV-ALLOC]` |
| `src/util/name.cpp:170-211` (and Lean `_hyg` macro-scope hygiene) | `operator+`, `append_after`, `append_index_after`, `replace_prefix`, macro-scope hygiene | `lk_str_is_hyg`, `lk_str_is_macro_at`, `lk_name_has_macro_scopes`, `lk_name_find_macro_at`, `lk_name_erase_macro_scopes`, `lk_name_append_core`, `lk_name_reattach_macro_scopes`, `lk_name_finish_hyg`, `lk_name_append`, `lk_name_append_after_core`, `lk_name_append_after`, `lk_name_replace_prefix`, `lk_name_append_index_after` | `1:1` | `[DIV-ALLOC]` |


#### `Core/Level.lean` (45 fns) — vs `src/kernel/level.cpp` (incl. `4.38.0` `Level.Canonical` fallback & `GetUndefParam`)

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/include/lean/lean.h:849-900` (Lean `List` ABI) | Kernel `List` nil/cons/head/tail/len primitives | `lk_list_nil`, `lk_list_cons`, `lk_list_head`, `lk_list_tail`, `lk_list_len` | `1:1` | `[DIV-ALLOC]` |
| `src/kernel/level.cpp:34-42`, `src/kernel/level.cpp:103-105` | `mk_data`, `mk_level_zero`, `data`, `hash`, `get_depth`, `has_mvar`, `has_param`, `mk_succ`, `mk_one`, `is_one`, `mk_max_core`, `mk_imax_core`, `mk_univ_param`, `mk_univ_mvar` | `lk_level_mk_data`, `lk_level_zero`, `lk_level_data`, `lk_level_hash`, `lk_level_depth`, `lk_level_has_mvar`, `lk_level_has_param`, `lk_level_mk_succ`, `lk_level_mk_one`, `lk_level_is_one`, `lk_level_mk_max_raw`, `lk_level_mk_imax_raw`, `lk_level_mk_param`, `lk_level_mk_mvar` | `1:1` | `[DIV-ALLOC]` |
| `src/kernel/level.cpp:54-118` | `to_offset`, `is_explicit`, `mk_max`, `mk_imax` (`P1-04` `is_one` fast-path fixed in `c5eb32fbc`) | `lk_level_get_offset`, `lk_level_get_level_offset`, `lk_level_add_offset`, `lk_level_is_explicit`, `lk_level_is_already_norm_cheap`, `lk_level_ctor_rank`, `lk_level_subsumes`, `lk_level_mk_max`, `lk_level_mk_imax`, `lk_level_mk_imax_aux`, `lk_level_finish_max` | `1:1` | `[DIV-ALLOC]` |
| `src/kernel/level.cpp:120-217` | `lean_level_eq`, `is_not_zero`, `normalizes_to_zero`, `is_lt` | `lk_level_is_never_zero`, `lk_level_is_always_zero`, `lk_level_normalizes_to_zero`, `lk_level_eq`, `lk_level_norm_lt`, `lk_level_list_eq` | `1:1` | `[DIV-ALLOC]` |
| `src/kernel/level.cpp:387-400` (and Lean `4.38.0` `Lean.Level.Canonical`) | `normalize`, `is_geq` (`lean_level_geq` + `Level.Canonical` fallback), `is_equivalent` (`lean_level_is_equiv` + `Level.Canonical`), `lparams_to_levels` (`P0-01`/`P0-02` closed in `c5eb32fbc`) | `lk_level_normalize`, `lk_level_is_geq_core`, `lk_level_is_geq`, `lk_level_is_equivalent`, `lk_level_lparams_to_levels` | `1:1` | `[DIV-ALLOC]`, `[DIV-NOTRACE]` |
| `src/kernel/level.cpp:251-302` | `get_undef_param`, `instantiate(level, names, levels)` (`P1-05` no-op pointer sharing fixed in `c5eb32fbc`) | `lk_level_lookup_param`, `lk_level_instantiate`, `lk_level_list_instantiate`, `lk_level_get_undef_param` | `1:1` | `[DIV-ALLOC]` |
| `src/kernel/level.cpp:219-249`, `src/kernel/level.cpp:306-351`, `src/kernel/level.cpp:405-415` | `for_each_level_fn`, `replace_level_fn`, `print`, `initialize_level`, `finalize_level` | *(none)* | `Omitted` | `[DIV-NOGLOB]` |


#### `Core/Expr.lean` (38 fns) — vs `src/kernel/expr.h`, `src/kernel/expr.cpp`

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/expr.cpp:96-116`, `src/kernel/expr.h:123-269` | `lean_expr_mk_data`, `lean_expr_mk_app_data`, `Expr.Data` bitfield accessors | `lk_expr_mk_data`, `lk_expr_mk_app_data`, `lk_expr_hash`, `lk_expr_approx_depth`, `lk_expr_has_fvar`, `lk_expr_has_expr_mvar`, `lk_expr_has_level_mvar`, `lk_expr_has_level_param`, `lk_expr_has_mvar`, `lk_expr_loose_bvar_range`, `lk_expr_has_loose_bvars`, `lk_expr_binder_info`, `lk_expr_let_nondep` | `1:1` | — |
| `src/kernel/expr.cpp:33-40`, `src/kernel/expr.cpp:69-70`, `src/kernel/expr.cpp:133-175` | `literal`, `lit_type`, `mk_{bvar,fvar,mvar,sort,const,app,lambda,pi,let,lit,mdata,proj,arrow}` (`P1-01` `mk_proj` hash fixed in `c5eb32fbc`) | `lk_lit_mk_nat`, `lk_lit_mk_str`, `lk_lit_hash`, `lk_lit_eq`, `lk_list_level_hash`, `lk_list_level_flags`, `lk_expr_mk_bvar`, `lk_expr_mk_fvar`, `lk_expr_mk_mvar`, `lk_expr_mk_sort`, `lk_expr_mk_const`, `lk_expr_mk_app`, `lk_expr_mk_lam`, `lk_expr_mk_forall`, `lk_expr_mk_let`, `lk_expr_mk_lit`, `lk_expr_mk_mdata`, `lk_expr_mk_proj`, `lk_lit_type`, `lk_expr_mk_arrow` | `1:1` | `[DIV-ALLOC]` |
| `src/kernel/expr.cpp:225-257`, `src/kernel/expr.cpp:320` | `is_atomic`, `get_app_fn`, `get_app_num_args`, `consume_type_annotations`, C++0 upcast self-check | `lk_expr_is_atomic`, `lk_expr_get_app_fn`, `lk_expr_get_app_num_args`, `lk_expr_consume_type_annotations`, `lk_cpp_core_upcast_check` | `1:1` | — |

*Header abstractions (`lk_core_cpp.hpp`):* `lean::name`, `lean::level`, `lean::expr` `.regHandle` wrappers.


#### `Core/ExprEq.lean` (11 fns) — vs `src/kernel/expr_eq_fn.cpp`

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/expr_eq_fn.cpp:25-121` | `expr_eq_fn<CompareBinderInfo>::apply`, `lean_expr_eqv`, `lean_expr_equal`, `MData`/`DataValue`/`Syntax` structural equality | `lk_int_eq`, `lk_substring_repair_pos`, `lk_substring_raw_eq`, `lk_string_list_eq`, `lk_preresolved_list_eq`, `lk_syntax_eq`, `lk_data_value_eq`, `lk_mdata_eq`, `lk_expr_eq_core`, `lk_expr_eqv`, `lk_expr_equal` | `1:1` | `[DIV-ALLOC]`, `[DIV-NOTRACE]` |
| `src/kernel/expr_eq_fn.cpp:131-307` | `budgeted_expr_eq_fn`, `lean_expr_{eqv,equal}_budgeted` | *(none)* | `Omitted` | — |


#### `Core/Abstract.lean` (4 fns) — vs `src/kernel/abstract.cpp`

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/abstract.cpp:14-68` | `abstract`, `lean_expr_abstract_core`, `lean_expr_abstract_range`, `lean_expr_abstract` | `lk_expr_abstract`, `lk_expr_abstract1`, `lk_expr_abstract_range`, `lk_expr_abstract_array` | `1:1` | `[DIV-ALLOC]` |


#### `Core/Instantiate.lean` (17 fns) — vs `src/kernel/expr.cpp`, `src/kernel/instantiate.cpp`

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/expr.cpp:344-458` | `lift_loose_bvars`, `lower_loose_bvars`, `has_loose_bvar`, `is_arrow`, `has_loose_bvars_in_domain`, `infer_implicit` | `lk_expr_shift_loose_bvars_core`, `lk_expr_lift_loose_bvars`, `lk_expr_lower_loose_bvars`, `lk_expr_has_loose_bvar`, `lk_expr_is_arrow`, `lk_has_loose_bvars_in_domain`, `lk_expr_infer_implicit_n`, `lk_expr_infer_implicit` | `1:1` | `[DIV-ALLOC]` |
| `src/kernel/instantiate.cpp:15-247` | `instantiate`, `instantiate_rev`, `instantiate_lparams`, `cheap_beta_reduce`, `apply_beta` | `lk_expr_instantiate_from`, `lk_expr_instantiate_core`, `lk_expr_instantiate`, `lk_expr_instantiate_rev`, `lk_expr_instantiate1`, `lk_expr_instantiate_lparams`, `lk_expr_cheap_beta_reduce`, `lk_expr_apply_beta`, `lk_expr_instantiate_lparams_checked` | `1:1` | `[DIV-ALLOC]` |


#### `Core/Replace.lean` (16 fns) — vs `src/kernel/replace_fn.h`, `src/kernel/expr.cpp`

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/replace_fn.h:21-93` | `replace_cache` (`hash_of`, `place`, `grow`, `find`, `insert`) | `lk_is_likely_unshared`, `lk_rep_hash`, `lk_rep_cache_init`, `lk_rep_cache_lookup`, `lk_rep_cache_grow`, `lk_rep_cache_insert`, `lk_rep_cache_destroy` | `1:1` | `[DIV-ALLOC]` |
| `src/kernel/expr.cpp:262-316` | `update_{app,binding,let,mdata,proj,sort,const}` | `lk_expr_update_app`, `lk_expr_update_lam`, `lk_expr_update_forall`, `lk_expr_update_let`, `lk_expr_update_mdata`, `lk_expr_update_proj`, `lk_expr_update_sort`, `lk_expr_update_const`, `lk_expr_update_binding_bi` | `1:1` | `[DIV-ALLOC]` |

*Header abstractions (`lk_replace_cpp.hpp`):* template `lean::replace_tpl` (also iterative `lean::replace_expr` in `Env/C0pp1Prelude.lean`).


#### `Core/ForEach.lean` (4 fns) — vs `src/kernel/for_each_fn.cpp`, `src/kernel/find_fn.h`, `src/kernel/expr.cpp`

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/for_each_fn.cpp:22-146`, `src/kernel/find_fn.h:13-26`, `src/kernel/expr.cpp:353-357` | `for_each_fn` / `find` concrete helpers (`P1-07` overflow + range guard fixed in `c5eb32fbc`) | `lk_expr_count_nodes`, `lk_expr_count_nodes_no_partial`, `lk_expr_find_const`, `lk_expr_find_loose_bvar` | `1:1` | `[DIV-ALLOC]` |
| `src/kernel/for_each_fn.cpp:148-216` | `std::function` `for_each`, `lean_find_expr`, `lean_find_ext_expr` FFI exports | *(none)* | `Omitted` | — |

*Header abstractions (`lk_for_each.hpp`):* `lean::for_each_tpl<partial_apps, Fn>`, `lean::for_each_offset_tpl<Fn>`, `lean::find_tpl<Pred>`.


#### `Core/ExprMap.lean` (13 fns) — vs `src/kernel/expr_maps.h`, `src/kernel/type_checker.h`, `src/kernel/type_checker.cpp`

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/expr_maps.h:14-15`, `src/kernel/type_checker.h:26-42` | `expr_map<expr>` (`infer_type`, `whnf_core`, `whnf`, `unfold` caches) | `lk_expr_map_init`, `lk_expr_map_clear`, `lk_expr_map_destroy`, `lk_expr_map_rehash`, `lk_expr_map_find`, `lk_expr_map_insert` | `Adapted` | `[DIV-ALLOC]` |
| `src/kernel/type_checker.h:27-41`, `src/kernel/type_checker.cpp:955-991` | `expr_pair_set`, `failed_before`/`cache_failure`, `succeeded_before`/`cache_success` | `lk_expr_pset_init`, `lk_expr_pset_clear`, `lk_expr_pset_destroy`, `lk_expr_pset_rehash`, `lk_expr_pset_contains_ordered`, `lk_expr_pset_contains`, `lk_expr_pset_insert` | `Adapted` | `[DIV-ALLOC]` |

*Header abstractions (`lk_expr_map_cpp.hpp`):* `lean::expr_map`, `lean::expr_pair_set`.


### 2.3 `Env/` (`11` Files, `400` Compiled Functions — incl. `Std3CleanCacheC0`, `Quot`, `AddDecl`, `Inductive`, `InductiveNested`)


#### `Env/C0pp1Prelude.lean` (1 fn) — vs `src/runtime/object_ref.h`, `src/kernel/replace_fn.cpp`

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/environment.cpp:229-273` (transactional rollback helper) | Erase vector of constant names on rollback | `lk_env_erase_vec` | `Adapted` | `[DIV-ALLOC]`, `[DIV-EXN]` |

*Header abstractions (`lk_c0pp1_prelude.hpp`):* `bobj`/`bname`/`blevel`/`bexpr`/`bcinfo`/`bdecl`, `obj`/`name`/`level`/`expr`/`constant_info`/`declaration`, `expected<T, KernelErr>`, `optional<T>`, `Scoped*` guards, and iterative `lean::replace_expr` (`src/kernel/replace_fn.h:101-183`).


#### `Env/Decl.lean` (130 fns) — vs `src/kernel/declaration.h`, `src/kernel/declaration.cpp`

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/declaration.h:40-45`, `src/kernel/declaration.cpp:15-44` | `reducibility_hints::{mk_opaque,mk_abbreviation,mk_regular,get_height,is_*,compare}` | `lk_rh_opaque`, `lk_rh_abbrev`, `lk_rh_mk_regular`, `lk_rh_get_height`, `lk_rh_is_opaque`, `lk_rh_is_abbrev`, `lk_rh_is_regular`, `lk_rh_compare`, `lk_rh_lt` | `1:1` | — |
| `src/kernel/declaration.h:67-155`, `src/kernel/declaration.cpp:48-74` | `constant_val`, `axiom_val`, `definition_val`, `theorem_val`, `opaque_val`, `quot_val` | `lk_cval_mk`, `lk_cval_name`, `lk_cval_lparams`, `lk_cval_type`, `lk_ax_val_mk`, `lk_ax_val_is_unsafe`, `lk_defn_val_mk`, `lk_defn_val_value`, `lk_defn_val_hints`, `lk_defn_val_all`, `lk_defn_val_safety`, `lk_thm_val_mk`, `lk_thm_val_value`, `lk_thm_val_all`, `lk_opaque_val_mk`, `lk_opaque_val_value`, `lk_opaque_val_all`, `lk_opaque_val_is_unsafe`, `lk_quot_val_mk`, `lk_quot_val_kind` | `1:1` | `[DIV-ALLOC]` |
| `src/kernel/declaration.h:291-337`, `src/kernel/declaration.cpp:83-116` | `inductive_val` & `constructor_val` | `lk_induct_val_mk`, `lk_induct_val_finish`, `lk_induct_val_nparams`, `lk_induct_val_nindices`, `lk_induct_val_all`, `lk_induct_val_ctors`, `lk_induct_val_nnested`, `lk_induct_val_is_rec`, `lk_induct_val_is_unsafe`, `lk_induct_val_is_impredicative`, `lk_induct_val_is_k`, `lk_induct_val_has_projections`, `lk_induct_val_has_eta`, `lk_induct_val_has_large_elim`, `lk_induct_val_num_ctors`, `lk_induct_val_is_non_rec_structure`, `lk_ctor_val_mk`, `lk_ctor_val_set_unsafe`, `lk_ctor_val_induct`, `lk_ctor_val_cidx`, `lk_ctor_val_nparams`, `lk_ctor_val_nfields`, `lk_ctor_val_is_unsafe` | `1:1` | `[DIV-ALLOC]` |
| `src/kernel/declaration.h:348-391`, `src/kernel/declaration.cpp:76-78`, `src/kernel/declaration.cpp:124-145` | `recursor_rule`, `recursor_val`, `mk_rec_name` | `lk_rec_rule_mk`, `lk_rec_rule_ctor`, `lk_rec_rule_nfields`, `lk_rec_rule_rhs`, `lk_rec_val_mk`, `lk_rec_val_finish`, `lk_rec_val_all`, `lk_rec_val_nparams`, `lk_rec_val_nindices`, `lk_rec_val_nmotives`, `lk_rec_val_nminors`, `lk_rec_val_rules`, `lk_rec_val_k`, `lk_rec_val_is_unsafe`, `lk_rec_val_get_first_minor_idx`, `lk_rec_val_get_first_index_idx`, `lk_rec_val_get_major_idx`, `lk_rec_val_get_major_induct`, `lk_mk_rec_name` | `1:1` | `[DIV-ALLOC]` |
| `src/kernel/declaration.h:437-495`, `src/kernel/declaration.cpp:222-272` | `constant_info` constructors, accessors, predicates | `lk_cinfo_mk_tag`, `lk_cinfo_mk_ax`, `lk_cinfo_mk_defn`, `lk_cinfo_mk_thm`, `lk_cinfo_mk_opaque`, `lk_cinfo_mk_quot`, `lk_cinfo_mk_induct`, `lk_cinfo_mk_ctor`, `lk_cinfo_mk_rec`, `lk_cinfo_kind`, `lk_cinfo_val`, `lk_cinfo_to_cval`, `lk_cinfo_name`, `lk_cinfo_lparams`, `lk_cinfo_type`, `lk_list_length`, `lk_cinfo_num_lparams`, `lk_cinfo_has_value`, `lk_cinfo_value_or_null`, `lk_cinfo_hints`, `lk_cinfo_is_unsafe`, `lk_cinfo_is_partial`, `lk_cinfo_is_defn`, `lk_cinfo_is_ctor`, `lk_cinfo_is_induct`, `lk_cinfo_is_thm`, `lk_cinfo_is_ax`, `lk_cinfo_is_rec`, `lk_cinfo_is_opaque`, `lk_cinfo_is_quot` | `1:1` | `[DIV-ALLOC]` |
| `src/kernel/declaration.h:164-270`, `src/kernel/declaration.cpp:147-218` | `constructor`, `inductive_type`, `declaration` builders & accessors + C++0 check | `lk_ctor_decl_mk`, `lk_ctor_decl_name`, `lk_ctor_decl_type`, `lk_indtype_mk`, `lk_indtype_mk_flags`, `lk_indtype_name`, `lk_indtype_type`, `lk_indtype_ctors`, `lk_indtype_is_impredicative`, `lk_indtype_is_k`, `lk_indtype_has_projections`, `lk_indtype_has_eta`, `lk_indtype_has_large_elim`, `lk_decl_mk_wrap`, `lk_decl_mk_ax`, `lk_decl_mk_defn`, `lk_decl_mk_thm`, `lk_decl_mk_opaque`, `lk_decl_quot`, `lk_decl_mk_mutual_defn`, `lk_decl_mk_induct`, `lk_decl_is_unsafe_induct`, `lk_decl_kind`, `lk_decl_val`, `lk_decl_induct_lparams`, `lk_decl_induct_nparams`, `lk_decl_induct_types`, `lk_decl_is_unsafe`, `lk_cpp_decl_upcast_check` | `1:1` | `[DIV-ALLOC]` |
| `src/kernel/declaration.cpp:160-190` | `use_unsafe`, `mk_definition_inferring_unsafe` (elaborator convenience helpers) | *(none)* | `Omitted` | — |

*Header abstractions (`lk_decl_cpp.hpp`):* `lean::reducibility_hints`, `lean::constant_info`, `lean::declaration`.


#### `Env/Environment.lean` (28 fns) — vs `src/kernel/environment.cpp` (+ `TCB-P0-2` / `R169` structural ingress validators)

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/environment.cpp:65-84`, `src/kernel/environment.cpp:148-154`, `src/kernel/environment.cpp:309-313` | `environment::{find,get,add_core,is_quot_initialized,mark_quot_initialized,trust_level}` (`P1-02`/`P1-10` wired & documented in `f93b58aec`; bitmask `quot_init`/`state` cache bits reversible via `deviations/02_std3_clean_caching.patch`; O(1) persistent upstream memoization in `lk_env_find_rt` reversible via `deviations/03_upstream_env_cache.patch`) | `lk_env_init`, `lk_env_attach_upstream`, `lk_env_detach_upstream`, `lk_env_len`, `lk_env_mark_quot_init`, `lk_env_is_quot_init`, `lk_env_trust_level`, `lk_env_destroy`, `lk_env_rehash`, `lk_env_find_raw`, `lk_env_find`, `lk_env_contains`, `lk_env_find_kind`, `lk_env_find_defn`, `lk_env_find_delta`, `lk_env_find_ctor`, `lk_env_find_induct`, `lk_env_find_rec`, `lk_env_insert_slot`, `lk_env_insert_core`, `lk_env_add_const`, `lk_env_set_const`, `lk_env_erase`, `lk_env_find_rt`, `lk_env_contains_rt` | `Adapted` | `[DIV-ALLOC]`, `[DIV-EXN]`, `[DIV-STD3-CACHE]`, `[DIV-UPSTREAM-CACHE]` |
| *(hardening beyond upstream `src/kernel/environment.cpp:86-146`)* | Cache-distrusting O(DAG) structural AST & canonical MPZ/Proj ingress validators (`TCB-P0-2`, `b5c4c5b12`, `R169` `a953fa78b`) | `lk_level_check_with_vis`, `lk_level_check_structural`, `lk_expr_check_structural` | `Adapted` | `[DIV-EXN]` |
| `src/kernel/environment.cpp:29-63` | `diagnostics::record_unfold`, `scoped_diagnostics`, `environment::{get,set}_diag` | *(none)* | `Omitted` | `[DIV-NOTRACE]` |

*Note:* `lk_env_contains`/`lk_env_contains_rt` fail closed (`1u`) on unforced foreign `ImportedTree.lazy` thunks (`LK_UP_FIND_UNFORCED`).


#### `Env/Std3CleanCacheC0.lean` (40 fns) — Incremental `std3Clean` / `EnvPinned` / `.olean` hint caching deviation (`deviations/02_std3_clean_caching.md`, `deviations/02_std3_clean_caching.patch`)

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| *(no upstream counterpart — reversible via `deviations/02_std3_clean_caching.patch`)* | Zero-overhead O(1) `LkEnv` (`64 B`) & `LkEnvEntry` (`32 B`) `clean_valid` / `pins_verified` / `LK_ENTRY_STD3_CLEAN` bit helpers (`lkStd3CleanFlags`) | `lk_env_clean_valid`, `lk_env_invalidate_clean`, `lk_env_pins_cache_hit`, `lk_env_pins_cache_set`, `lk_env_find_entry_state`, `lk_env_is_entry_clean`, `lk_env_find_clean_cinfo`, `lk_env_set_entry_clean`, `lk_env_mark_quot_clean4` | `Deviation` | `[DIV-STD3-CACHE]` |
| *(no upstream counterpart — reversible via `deviations/02_std3_clean_caching.patch`)* | Read-only canonical `<= std3` (`propext`, `Quot.sound`, `Classical.choice`) axiom & safe-declaration verifier (`lkStd3CleanAxiom`) | `lk_sc_str_eq_packed`, `lk_sc_name_is_str1`, `lk_sc_name_is_str2`, `lk_sc_std_quot_tag`, `lk_sc_lvl_is_one`, `lk_sc_lvl_is_param`, `lk_sc_lvl_is_max_one_param`, `lk_sc_expr_is_bvar`, `lk_sc_expr_is_sort_zero`, `lk_sc_expr_is_const1_lvl`, `lk_sc_expr_is_quot_mk_app`, `lk_sc_check_propext_type`, `lk_sc_check_choice_type`, `lk_sc_check_quot_sound_type`, `lk_sc_check_canon_std3_axiom`, `lk_sc_cinfo_is_safe_decl` | `Deviation` | `[DIV-STD3-CACHE]` |
| *(no upstream counterpart — reversible via `deviations/02_std3_clean_caching.patch`)* | O(DAG) incremental `add_decl` / mutual-inductive / `Quot` clean maintenance, `~256–345 ns` top-level `const`-proof fast path, & Mode 3B zero-trust `.olean` hint verifier (`lkStd3CleanCheck`) | `lk_sc_env_find_local`, `lk_sc_name_in_list`, `lk_sc_name_ok`, `lk_sc_name_list_ok`, `lk_sc_cinfo_names_ok`, `lk_sc_level_closed`, `lk_sc_level_list_closed`, `lk_sc_expr_deps_clean`, `lk_env_update_clean_single`, `lk_env_update_clean_induct_block`, `lk_sc_mk_short_name`, `lk_env_update_clean_quot_block`, `lk_sc_fast_app_lit_eq`, `lk_env_const_proof_fastpath`, `lk_verify_module_clean_hints` | `Deviation` | `[DIV-STD3-CACHE]`, `[DIV-ALLOC]` |

*Reversibility:* Entire file is deleted (and all call-sites in `Env/{Environment,Quot,AddDecl,Inductive,InductiveNested}.lean`, `FullKernel{,Elf}.lean`, `SingleFile/{Decode,Kernel}.lean`, and `Accel/Hook/ProofGate.lean` are restored) by `git apply -R LeanQbe/T/Examples/LeanKernel/deviations/02_std3_clean_caching.patch`.


#### `Env/UpstreamEnv.lean` (19 fns) — vs Lean `4.38.0` `Kernel.Environment` / `ConstMap` / `.olean` persistent object graph ABI

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/environment.cpp:65-84`, `src/include/lean/lean.h:617-805` | Read-only `PersistentHashMap` / `ImportedTree` / `ConstTrie` traversal & zero-copy `m_rc == 0` persistent DAG ingress importer (`P2-01` 1024 B aligned scalars fixed in `f93b58aec`) | `lk_up_is_ptr`, `lk_up_name_hash`, `lk_up_name_last_part_eq`, `lk_up_phashmap_find`, `lk_up_trie_elem_key`, `lk_up_trie_find_child`, `lk_up_ctrie_find`, `lk_up_itree_find`, `lk_up_name_ancestor`, `lk_up_ctrie_find_noalloc`, `lk_up_itree_find_noalloc`, `lk_up_env_find`, `lk_up_env_is_quot_init`, `lk_up_env_trust_level`, `lk_up_node_has_children`, `lk_up_import_alloc_shell`, `lk_up_import_obj`, `lk_up_env_find_map2_raw`, `lk_up_env_find_rt` | `Adapted` | `[DIV-ALLOC]` |


#### `Env/WhnfLit.lean` (15 fns) — vs `src/kernel/inductive.cpp`, `src/kernel/type_checker.cpp`

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/inductive.cpp:1365-1386` | `nat_lit_to_constructor`, `string_lit_to_constructor`, inline constant-name matchers | `lk_str_eq_u64_le`, `lk_name_is_str1`, `lk_name_is_nat_op`, `lk_mk_ascii_str_u64`, `lk_mk_const_str1`, `lk_mk_const_str2`, `lk_expr_to_nat_val`, `lk_nat_lit_to_ctor`, `lk_str_lit_to_ctor` | `1:1` | `[DIV-ALLOC]`, `[DIV-NOGLOB]` |
| `src/kernel/type_checker.cpp:554-702`, `src/kernel/type_checker.cpp:1153-1164` | `reduce_bin_nat_op` / `reduce_nat`, `try_string_lit_expansion`, `unfold_definition` helpers | `lk_nat_op_size_ok`, `lk_is_str_oflist_app`, `lk_reduce_nat_binop`, `lk_apply_rev_args`, `lk_unfold_definition`, `lk_known_proof_type` | `Adapted` | `[DIV-NOGLOB]`, `[DIV-EXN]` |


#### `Env/WhnfCore.lean` (19 fns) — vs `src/kernel/type_checker.cpp` (standalone pure-C0 `LK-2c` subset — `0` callers in active `TypeChecker/Engine`, `FullKernel`, or `SingleFile`)

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/type_checker.cpp:458-550`, `src/kernel/type_checker.cpp:705-742`, `src/kernel/type_checker.cpp:1218-1293` | Standalone pure-C0 βδιζ reducer & `LkWhnfCtx` cache (`LK-2c`, retained for `Env/Cert` & legacy tests; full kernel uses `TypeChecker/{Whnf,DefEq}.lean`) | `lk_expr_is_ground`, `lk_is_prop_sort`, `lk_cinfo_can_unfold`, `lk_whnf_cache_init`, `lk_whnf_cache_destroy`, `lk_whnf_cache_rehash`, `lk_whnf_cache_lookup`, `lk_whnf_cache_insert`, `lk_whnf_ctx_init`, `lk_whnf_ctx_destroy`, `lk_whnf_ctx_set_fuel`, `lk_whnf_ctx_last_err`, `lk_whnf_ctx_sync`, `lk_whnf_core`, `lk_whnf`, `lk_whnf_cheap`, `lk_level_list_is_equiv`, `lk_type_is_prop`, `lk_is_def_eq_core` | `Adapted` | `[DIV-FUEL]`, `[DIV-NOGLOB]`, `[DIV-ALLOC]` |

*Candid note:* `lk_expr_is_ground` is shared by `TypeChecker/AccelHook.lean`; the remaining `LK-2c` reduction functions (`lk_whnf*`, `lk_is_def_eq_core`, `lk_type_is_prop`) have zero callers in `TypeChecker/Engine`, `FullKernel`, or `SingleFile` and intentionally retain simplified `LK-2c` scope (see Section 5).


#### `Env/Quot.lean` (25 fns) — vs `src/kernel/quot.h`, `src/kernel/quot.cpp`

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/quot.cpp:107-123` | Inline `Quot` name/type/cinfo builders replacing `initialize_quot` globals | `lk_quot_err_of_env_rc`, `lk_quot_mk_lps_uv`, `lk_quot_mk_name`, `lk_quot_mk_app`, `lk_quot_mk_app2`, `lk_quot_mk_app3`, `lk_quot_mk_forall`, `lk_quot_mk_const1`, `lk_quot_mk_rel_ty`, `lk_quot_mk_expected_eq_type`, `lk_quot_mk_expected_eq_refl_type`, `lk_quot_mk_type`, `lk_quot_mk_mk_type`, `lk_quot_mk_lift_sanity`, `lk_quot_mk_lift_type`, `lk_quot_mk_ind_type`, `lk_quot_mk_cinfo`, `quot_check_fresh`, `quot_add_const`, `quot_mk_name_exp`, `quot_mk_cinfo_exp` | `1:1` | `[DIV-ALLOC]`, `[DIV-NOGLOB]`, `[DIV-EXN]` |
| `src/kernel/quot.cpp:19-105` | `check_eq_type`, `environment::add_quot` (`P1-02` `lk_env_find_rt` wired in `f93b58aec`; atomic 4-const `std3Clean` mark reversible via `deviations/02_std3_clean_caching.patch`) | `check_eq_type`, `env_add_quot`, `lk_quot_check_eq_type`, `lk_env_add_quot` | `1:1` | `[DIV-EXN]`, `[DIV-ALLOC]`, `[DIV-NOGLOB]`, `[DIV-STD3-CACHE]` |
| `src/kernel/quot.h:76-95` | `quot_is_stuck` (elaborator-only helper) | *(none)* | `Omitted` | — |


#### `Env/AddDecl.lean` (29 fns) — vs `src/kernel/environment.cpp`

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/environment.cpp:86-129` | `check_name`, `check_duplicated_univ_params`, `check_no_metavar_no_fvar`, `check_no_loose_bvars` | `lk_check_name`, `lk_check_dup_univ_params`, `lk_check_no_mvar_no_fvar`, `lk_check_no_loose_bvars`, `lk_name_list_eq`, `lk_env_rollback_mutual` | `1:1` | `[DIV-EXN]` |
| `src/kernel/environment.cpp:131-146` (callback adapters, `P2-04` renamed in `f93b58aec`) | Typed `LkAddDeclTcOps` bridge wrappers + `check_constant_val` (incremental `std3Clean` hook in `env_store_const` reversible via `deviations/02_std3_clean_caching.patch`) | `add_decl_tc_check`, `add_decl_tc_ensure_sort`, `add_decl_tc_is_prop`, `add_decl_tc_is_def_eq`, `add_decl_tc_add_inductive`, `expect_ok_rc`, `env_store_const`, `check_constant_val`, `check_val_has_type`, `lk_check_constant_val`, `lk_check_val_has_type` | `1:1` | `[DIV-EXN]`, `[DIV-NOTRACE]`, `[DIV-STD3-CACHE]` |
| `src/kernel/environment.cpp:156-307` | `add_axiom`, `add_definition`, `add_theorem`, `add_opaque`, `add_mutual`, `environment::add(declaration, bool)` | `add_axiom`, `add_defn`, `add_thm`, `add_opaque`, `add_mutual`, `add_decl`, `lk_env_add_axiom`, `lk_env_add_defn`, `lk_env_add_thm`, `lk_env_add_opaque`, `lk_env_add_mutual`, `lk_env_add_decl` | `1:1` | `[DIV-EXN]`, `[DIV-NOTRACE]` |


#### `Env/Inductive.lean` (69 fns) — vs `src/kernel/inductive.cpp`

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/inductive.cpp:51-64`, `src/kernel/inductive.cpp:1389-1422` | `get_all_inductive_names`, `initialize_inductive` name builders, RAII obj-vec/state helpers | `lk_ind_objvec_init`, `lk_ind_objvec_new`, `lk_ind_objvec_destroy`, `lk_ind_objvec_delete`, `lk_ind_lctx_delete`, `lk_ind_objvec_push_owned`, `lk_ind_objvec_push_borrowed`, `lk_ind_vec_to_list`, `lk_ind_mk_nested_name`, `lk_ind_mk_ind_fresh_name`, `lk_ind_mk_nested_fresh_name`, `lk_ind_mk_u_name`, `lk_ind_mk_t_name`, `lk_ind_mk_motive_name`, `lk_ind_mk_ih_str`, `lk_ind_name_in_list`, `lk_ind_check_dup_lparams`, `lk_ind_check_no_mvar_fvar`, `lk_ind_get_app_args`, `lk_ind_mk_app_n`, `lk_ind_mk_app_borrowed`, `ind_name_in_vec`, `lk_ind_all_names_list`, `lk_ind_state_destroy`, `lk_ind_state_new` | `1:1` | `[DIV-ALLOC]`, `[DIV-NOGLOB]`, `[DIV-EXN]` |
| `src/kernel/inductive.cpp:119-149`, `src/kernel/inductive.cpp:1222-1233` | `check_uniform_ind_occs`, `check_no_nested_aux`, `precheck_decl` (`D4` split mvar/fvar closed in `f6c6f66d4`) | `lk_ind_check_no_nested_aux`, `check_uniform_ind_occs`, `precheck_decl`, `lk_ind_check_uniform_ind_occs`, `lk_ind_precheck_decl` | `1:1` | `[DIV-EXN]`, `[DIV-ALLOC]` |
| `src/kernel/inductive.cpp:193-227` | `add_inductive_fn::{mk_local_decl*,whnf,infer_type,tc_check,ensure_*,is_def_eq}` | `lk_ind_mk_local_decl`, `lk_ind_mk_local_decl_for`, `add_inductive_fn::add_const_tracked`, `add_inductive_fn::whnf`, `add_inductive_fn::infer_type`, `add_inductive_fn::tc_check`, `add_inductive_fn::ensure_sort`, `add_inductive_fn::ensure_type`, `add_inductive_fn::is_def_eq` | `1:1` | `[DIV-EXN]`, `[DIV-ALLOC]` |
| `src/kernel/inductive.cpp:244-506` | `check_inductive_types`, `is_rec`, `declare_inductive_types*`, `is_valid_ind_app`, `is_ind_occ`, `has_ind_occ`, `is_rec_argument`, `check_positivity`, `check_constructors`, `declare_constructors` (`D3` dup-ctor tag closed in `f6c6f66d4`) | `lk_ind_is_ind_occ`, `lk_ind_has_ind_occ`, `add_inductive_fn::is_valid_ind_app_i`, `lk_ind_is_valid_ind_app_i`, `lk_ind_is_valid_ind_app`, `lk_ind_check_positivity`, `add_inductive_fn::is_rec_argument`, `add_inductive_fn::check_inductive_types`, `add_inductive_fn::is_rec`, `add_inductive_fn::declare_inductive_types`, `add_inductive_fn::declare_inductive_types_as_axioms`, `add_inductive_fn::check_constructors`, `add_inductive_fn::declare_constructors` | `1:1` | `[DIV-EXN]`, `[DIV-ALLOC]` |
| `src/kernel/inductive.cpp:512-874` | `check_large_elim`, `init_elim_level`, `init_K_target`, `init_projs_eta`, `get_I_indices`, `mk_rec_infos`, `get_rec_{levels,lparams}`, `collect_{Cs,minor_premises}`, `mk_rec_rules`, `declare_recursors`, `check_recursors`, `operator()` (atomic inductive-block `std3Clean` hook reversible via `deviations/02_std3_clean_caching.patch`) | `add_inductive_fn::get_I_indices`, `lk_ind_get_rec_levels`, `lk_ind_get_rec_lparams`, `lk_ind_collect_cs_minors`, `lk_ind_init_k_target`, `lk_ind_check_large_elim`, `lk_ind_init_elim_level`, `add_inductive_fn::init_projs_eta`, `add_inductive_fn::collect_Cs`, `add_inductive_fn::collect_minor_premises`, `add_inductive_fn::mk_rec_infos`, `add_inductive_fn::mk_rec_rules`, `add_inductive_fn::declare_recursors`, `add_inductive_fn::check_recursors`, `add_inductive_fn::run`, `add_inductive_core`, `lk_ind_add_core` | `1:1` | `[DIV-EXN]`, `[DIV-ALLOC]`, `[DIV-STD3-CACHE]` |


#### `Env/InductiveNested.lean` (25 fns) — vs `src/kernel/inductive.cpp`

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/inductive.cpp:888-969` | `elim_nested_inductive_result` state & `restore_constructor_name` / `restore_nested` | `lk_nested_state_destroy`, `lk_nested_state_new`, `lk_env_clone_for_nested`, `lk_nested_env_delete`, `elim_nested_inductive_result::find_aux_idx`, `elim_nested_inductive_result::find_aux_rec_idx`, `elim_nested_inductive_result::add_const_tracked`, `elim_nested_inductive_result::restore_constructor_name`, `elim_nested_inductive_result::restore_nested_step`, `elim_nested_inductive_result::restore_nested` | `1:1` | `[DIV-EXN]`, `[DIV-ALLOC]` |
| `src/kernel/inductive.cpp:990-1179` | `elim_nested_inductive_fn::{mk_unique_name,replace_params,is_nested_inductive_app,instantiate_pi_params,replace_if_nested,replace_all_nested,get_params,operator()}` (`P2-05` fixed in `f93b58aec`) | `elim_nested_inductive_fn::mk_unique_name`, `elim_nested_inductive_fn::replace_params`, `elim_nested_inductive_fn::is_nested_inductive_app`, `elim_nested_inductive_fn::instantiate_pi_params`, `elim_nested_inductive_fn::replace_if_nested`, `elim_nested_inductive_fn::replace_all_nested`, `elim_nested_inductive_fn::get_params`, `elim_nested_inductive_fn::run` | `1:1` | `[DIV-EXN]`, `[DIV-ALLOC]` |
| `src/kernel/inductive.cpp:1191-1217`, `src/kernel/inductive.cpp:1235-1356` | `mk_aux_rec_name_map`, `process_rec`, `environment::add_inductive` (`P1-02` `lk_env_find_rt` wired in `f93b58aec`; atomic nested-inductive `std3Clean` hook reversible via `deviations/02_std3_clean_caching.patch`) | `elim_nested_inductive_result::mk_aux_rec_name_map`, `elim_nested_inductive_result::process_rec`, `elim_nested_inductive_result::check_aux2nested_params`, `elim_nested_inductive_result::post_checks`, `orig_all_names_list`, `env_add_inductive`, `lk_env_add_inductive` | `1:1` | `[DIV-EXN]`, `[DIV-ALLOC]`, `[DIV-STD3-CACHE]` |


### 2.4 `TypeChecker/` (`7` Files, `183` Compiled Functions — plus `Engine.lean` Assembly)


#### `TypeChecker/LocalCtx.lean` (34 fns) — vs `src/util/name_generator.cpp`, `src/kernel/local_ctx.h`, `src/kernel/local_ctx.cpp`

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/util/name_generator.cpp:14-56` | `name_generator::{name_generator,next,mk_child}` | `lk_ngen_init`, `lk_ngen_destroy`, `lk_ngen_next`, `lk_ngen_mk_child`, `lk_ngen_init_kernel_fresh` | `1:1` | `[DIV-NOGLOB]`, `[DIV-ALLOC]` |
| `src/kernel/local_ctx.h:32-41`, `src/kernel/local_ctx.cpp:16-30` | `local_decl` constructors & accessors | `lk_ldecl_mk_cdecl`, `lk_ldecl_mk_ldecl`, `lk_ldecl_is_let`, `lk_ldecl_idx`, `lk_ldecl_fvar_id`, `lk_ldecl_user_name`, `lk_ldecl_type`, `lk_ldecl_value`, `lk_ldecl_binder_info`, `lk_ldecl_mk_ref` | `1:1` | `[DIV-ALLOC]` |
| `src/kernel/local_ctx.h:49-79`, `src/kernel/local_ctx.cpp:38-104` | `local_ctx::{mk_local_decl,find_local_decl,get_type,mk_binding,mk_lambda,mk_pi}` | `lk_lctx_init`, `lk_lctx_destroy`, `lk_lctx_num_indices`, `lk_lctx_snapshot`, `lk_lctx_restore`, `lk_lctx_mk_cdecl`, `lk_lctx_mk_ldecl`, `lk_lctx_mk_cdecl_fresh`, `lk_lctx_mk_ldecl_fresh`, `lk_lctx_find_decl`, `lk_lctx_find_decl_fvar`, `lk_lctx_get_type`, `lk_lctx_is_let_fvar`, `lk_lctx_get_let_value`, `lk_lctx_whnf_fvar`, `lk_lctx_validate_fvars`, `lk_lctx_mk_binding`, `lk_lctx_mk_lambda`, `lk_lctx_mk_pi` | `1:1` | `[DIV-ALLOC]`, `[DIV-EXN]` |


#### `TypeChecker/AccelHook.lean` (11 fns) — Mode-V Zero-SFI JIT hook deviation (`deviations/01_jit_hook.md`, `deviations/01_jit_hook.patch`)

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| *(no upstream counterpart — reversible via `deviations/01_jit_hook.patch`)* | Mode-V `AccelHooks` descriptor, `ScopedAccelGuard`, gated `callInd` dispatch, ground cache helpers, and `Nat`/`Prod`/`Res.ok` result builders | `lk_cpp0_accel_hooks_init`, `lk_cpp0_whnf_ctx_is_synced`, `lk_cpp0_whnf_cache_put_ground`, `lk_cpp0_whnf_cache_put_ground_alloc`, `lk_cpp0_try_reduce_accel`, `lk_cpp0_try_reduce_accel_gated`, `lk_cpp0_whnf_core_accel`, `lk_cpp0_whnf_accel`, `lk_cpp0_mk_nat_lit_expr`, `lk_cpp0_mk_prod_nat_nat_expr`, `lk_cpp0_mk_res_ok_pair_expr` | `Deviation` | `[DIV-ACCEL]` |

*Reversibility:* Entire file is deleted by `git apply -R LeanQbe/T/Examples/LeanKernel/deviations/01_jit_hook.patch`.


#### `TypeChecker/State.lean` (36 fns) — vs `src/kernel/type_checker.h`, `src/kernel/type_checker.cpp`, `src/kernel/inductive.cpp`, `src/kernel/quot.h`, `src/kernel/kernel_exception.h`

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/type_checker.h:25-63`, `src/kernel/kernel_exception.h:14-217`, `src/kernel/type_checker.cpp:1302-1381` | `type_checker::state`, `type_checker`, diagnostic error state, heap-backed spine vectors (`P1-6` `env_ver` pointer+version mix fixed in `f93b58aec`) | `lk_tc_obj_vec_free`, `lk_tc_u64_vec_free`, `lk_tc_vec_next_cap`, `lk_tc_u64_vec_alloc`, `lk_tc_u64_vec_fill_fwd`, `lk_tc_u64_vec_fill_rev`, `lk_tc_state_init`, `lk_tc_state_clear_caches`, `lk_tc_state_destroy`, `lk_tc_init`, `lk_tc_clear_err`, `lk_tc_set_err`, `lk_tc_has_err`, `lk_tc_destroy`, `lk_tc_sync_env` | `1:1` | `[DIV-EXN]`, `[DIV-FUEL]`, `[DIV-ALLOC]`, `[DIV-NOGLOB]` |
| `src/kernel/type_checker.cpp:85-91`, `src/kernel/type_checker.cpp:169-171`, `src/kernel/type_checker.cpp:233-238`, `src/kernel/type_checker.cpp:285-304`, `src/kernel/type_checker.cpp:788-798`, `src/kernel/type_checker.cpp:1072-1088` | `check_level`, `is_eager_reduce`, `to_proj_idx`, `check_nat_size`, `get_count_arg`, `is_def_eq(levels, levels)`, `is_nat_zero`, `is_nat_succ` | `lk_tc_mk_app_slice`, `lk_tc_is_eager_reduce`, `lk_tc_is_bool_true`, `lk_tc_is_quot_name`, `lk_tc_mk_dont_care`, `lk_tc_to_proj_idx`, `lk_tc_is_nat_zero`, `lk_tc_is_nat_succ`, `lk_tc_level_list_equiv`, `lk_tc_check_level`, `lk_tc_check_nat_size`, `lk_tc_get_count_arg` | `1:1` | `[DIV-EXN]`, `[DIV-NOGLOB]` |
| `src/kernel/type_checker.cpp:554-601`, `src/kernel/inductive.cpp:28-48`, `src/kernel/inductive.cpp:68-72`, `src/kernel/inductive.cpp:99-107` | `is_delta`, `unfold_definition_core`, `unfold_definition`, `has_eta`, `is_constructor_app`, `get_first_cnstr`, `get_rec_rule_for` (`P1-02`/`P1-06` fixed in `f93b58aec`) | `lk_tc_is_delta`, `lk_tc_unfold_definition_core`, `lk_tc_unfold_definition`, `lk_tc_has_eta`, `lk_tc_is_constructor_app`, `lk_tc_get_first_cnstr`, `lk_tc_get_rec_rule_for` | `1:1` | `[DIV-EXN]`, `[DIV-NOTRACE]` |
| *(no upstream counterpart — reversible via `deviations/01_jit_hook.patch`)* | Mode-V live & no-op `AccelHook` dispatch bridges | `lk_tc_accel_dispatch`, `lk_tc_accel_dispatch_noop` | `Deviation` | `[DIV-ACCEL]` |


#### `TypeChecker/Recursor.lean` (14 fns) — vs `src/kernel/quot.h`, `src/kernel/inductive.h`, `src/kernel/inductive.cpp`, `src/kernel/type_checker.cpp`

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/quot.h:39-70` | `quot_reduce_rec` | `tc_quot_reduce_rec`, `lk_tc_quot_reduce_rec` | `1:1` | `[DIV-EXN]`, `[DIV-NOGLOB]` |
| `src/kernel/inductive.cpp:74-97`, `src/kernel/inductive.h:31-64` | `mk_nullary_cnstr`, `to_cnstr_when_K`, `expand_eta_struct`, `to_cnstr_when_structure` | `tc_mk_nullary_cnstr`, `lk_tc_mk_nullary_cnstr`, `tc_to_cnstr_when_K`, `lk_tc_to_cnstr_when_k`, `tc_expand_eta_struct`, `lk_tc_expand_eta_struct`, `tc_to_cnstr_when_structure`, `lk_tc_to_cnstr_when_structure` | `1:1` | `[DIV-EXN]`, `[DIV-ALLOC]` |
| `src/kernel/inductive.h:66-116`, `src/kernel/type_checker.cpp:377-397` | `inductive_reduce_rec`, `type_checker::reduce_recursor` | `tc_inductive_reduce_rec`, `lk_tc_inductive_reduce_rec`, `tc_reduce_recursor`, `lk_tc_reduce_recursor` | `1:1` | `[DIV-EXN]`, `[DIV-ALLOC]` |
| `src/kernel/inductive.h:118-138` | `inductive_is_stuck` (elaborator-only helper) | *(none)* | `Omitted` | — |


#### `TypeChecker/Whnf.lean` (30 fns) — vs `src/kernel/type_checker.h`, `src/kernel/type_checker.cpp`

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/type_checker.cpp:399-444` | `reduce_proj_core`, `reduce_proj`, `whnf_fvar` | `tc_reduce_proj_core`, `lk_tc_reduce_proj_core`, `tc_reduce_proj`, `lk_tc_reduce_proj`, `tc_whnf_fvar`, `lk_tc_whnf_fvar` | `1:1` | `[DIV-EXN]`, `[DIV-ALLOC]` |
| `src/kernel/type_checker.cpp:458-550` | `whnf_core_cached`, `whnf_core` (strictly δ-free; never invokes Mode-V hook) | `tc_whnf_core_cached`, `lk_tc_whnf_core_cached`, `tc_whnf_core`, `lk_tc_whnf_core` | `1:1` | `[DIV-EXN]`, `[DIV-FUEL]`, `[DIV-NOTRACE]` |
| `src/kernel/type_checker.cpp:613-702` | `reduce_bin_nat_op`, `reduce_pow`, `reduce_shiftLeft`, `reduce_bin_nat_pred`, `reduce_nat` (`D1` `ScopedNatDepth` bit-packed in `tc->diag.pad`: default `24576`, or `cap_k10 << 10` up to `1,047,552` on larger thread stacks, strictly on recursive `Nat.*` op branches, zero `tc->rec_depth` charge) | `tc_reduce_bin_nat_op`, `tc_reduce_pow`, `tc_reduce_shiftLeft`, `tc_reduce_bin_nat_pred`, `tc_reduce_nat`, `lk_tc_reduce_nat` | `1:1` | `[DIV-EXN]`, `[DIV-FUEL]`, `[DIV-NOGLOB]` |
| `src/kernel/type_checker.cpp:705-742` | `type_checker::whnf` (exact upstream `scope_rec_depth` parity — `rec_depth` guarded in `tc_whnf_core_cached`, avoiding `+2` double-counting; optional `LK_EXPR_APP`-guarded Mode-V hook call-site reversible via `deviations/01_jit_hook.patch`) | `tc_whnf`, `lk_tc_whnf` | `1:1` | `[DIV-EXN]`, `[DIV-FUEL]`, `[DIV-ACCEL]` |
| `src/kernel/type_checker.cpp:62-83`, `src/kernel/type_checker.cpp:364-375`, `src/kernel/type_checker.h:67-160` | `ensure_sort_core`, `ensure_pi_core`, `ensure_sort`, `ensure_pi`, `ensure_type`, `is_prop` | `tc_ensure_sort_core`, `lk_tc_ensure_sort_core`, `tc_ensure_pi_core`, `lk_tc_ensure_pi_core`, `tc_ensure_sort`, `lk_tc_ensure_sort`, `tc_ensure_pi`, `lk_tc_ensure_pi`, `tc_ensure_type`, `lk_tc_ensure_type`, `tc_is_prop`, `lk_tc_is_prop` | `1:1` | `[DIV-EXN]` |


#### `TypeChecker/Infer.lean` (22 fns) — vs `src/kernel/type_checker.cpp`

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/type_checker.cpp:93-166`, `src/kernel/type_checker.cpp:306-312` | `infer_fvar`, `infer_lit`, `infer_constant`, `infer_lambda`, `infer_pi` | `tc_infer_fvar`, `lk_tc_infer_fvar`, `tc_infer_lit`, `lk_tc_infer_lit`, `tc_infer_constant`, `lk_tc_infer_constant`, `tc_infer_lambda`, `lk_tc_infer_lambda`, `tc_infer_pi`, `lk_tc_infer_pi` | `1:1` | `[DIV-EXN]`, `[DIV-ALLOC]`, `[DIV-NOGLOB]` |
| `src/kernel/type_checker.cpp:173-283` | `infer_app`, `infer_let`, `infer_proj` (`P1-03` lparams arity check fixed in `f93b58aec`) | `tc_infer_app`, `lk_tc_infer_app`, `tc_infer_let`, `lk_tc_infer_let`, `tc_infer_proj`, `lk_tc_infer_proj` | `1:1` | `[DIV-EXN]`, `[DIV-ALLOC]` |
| `src/kernel/type_checker.cpp:316-362` | `infer_type_core`, `infer_type`, `check` / `check_ignore_undefined_universes` | `tc_infer_type_core`, `lk_tc_infer_type_core`, `tc_infer`, `lk_tc_infer`, `tc_check`, `lk_tc_check` | `1:1` | `[DIV-EXN]`, `[DIV-FUEL]`, `[DIV-NOTRACE]` |


#### `TypeChecker/DefEq.lean` (36 fns) — vs `src/kernel/type_checker.cpp`

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/type_checker.cpp:751-837` | `is_def_eq_binding`, `quick_is_def_eq`, `is_def_eq_args` | `tc_is_def_eq_binding`, `lk_tc_is_def_eq_binding`, `tc_quick_is_def_eq`, `lk_tc_quick_is_def_eq`, `tc_is_def_eq_args`, `lk_tc_is_def_eq_args` | `1:1` | `[DIV-EXN]`, `[DIV-ALLOC]` |
| `src/kernel/type_checker.cpp:842-953` | `eta_expand_iota_reduce_recursor`, `try_eta_expansion_core`, `try_eta_struct_core`, `is_def_eq_app`, `is_def_eq_proof_irrel` | `tc_eta_expand_iota_reduce_recursor`, `lk_tc_eta_expand_iota_reduce_recursor`, `tc_try_eta_expansion_core`, `lk_tc_try_eta_expansion_core`, `tc_try_eta_struct_core`, `lk_tc_try_eta_struct_core`, `tc_is_def_eq_app`, `lk_tc_is_def_eq_app`, `tc_is_def_eq_proof_irrel`, `lk_tc_is_def_eq_proof_irrel` | `1:1` | `[DIV-EXN]`, `[DIV-ALLOC]` |
| `src/kernel/type_checker.cpp:997-1164` | `try_unfold_proj_app`, `lazy_delta_reduction_step`, `is_def_eq_offset`, `lazy_delta_reduction`, `lazy_delta_proj_reduction`, `try_string_lit_expansion_core` | `tc_try_unfold_proj_app`, `lk_tc_try_unfold_proj_app`, `tc_lazy_delta_reduction_step`, `lk_tc_lazy_delta_reduction_step`, `tc_is_def_eq_offset`, `lk_tc_is_def_eq_offset`, `tc_lazy_delta_reduction`, `lk_tc_lazy_delta_reduction`, `tc_lazy_delta_proj_reduction`, `lk_tc_lazy_delta_proj_reduction`, `tc_try_string_lit_expansion_core`, `lk_tc_try_string_lit_expansion_core` | `1:1` | `[DIV-EXN]`, `[DIV-FUEL]`, `[DIV-ALLOC]` |
| `src/kernel/type_checker.cpp:1167-1300` | `is_unit_like`, `is_def_eq_unit_like`, `is_def_eq_core`, `is_def_eq` | `tc_is_unit_like`, `lk_tc_is_unit_like`, `tc_is_def_eq_unit_like`, `lk_tc_is_def_eq_unit_like`, `tc_is_def_eq_core`, `lk_tc_is_def_eq_core`, `tc_is_def_eq`, `lk_tc_is_def_eq` | `1:1` | `[DIV-EXN]`, `[DIV-FUEL]`, `[DIV-ALLOC]`, `[DIV-NOTRACE]` |

*Packaging assembly:* `TypeChecker/Engine.lean` links `State` + `Recursor` + `Whnf` + `Infer` + `DefEq` (`136` core fns + `lk_tc_accel_dispatch`) into `lkTcEngineSccMod`, `lkTcEnginePureClosedMod`, and `lkTcEngineLiveClosedMod`.


### 2.5 `FullKernel.lean` & `SingleFile/` (`3` Files, `129` Compiled Functions)


#### `FullKernel.lean` (41 fns) — vs `src/kernel/environment.cpp`, `src/runtime/interrupt.cpp`, `src/library/elab_environment.cpp` (strictly stratified 5-stage ELF64 DAG + C ABI)

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/type_checker.cpp:588-601` (+ Mode-V override reversible via `deviations/01_jit_hook.patch`) | Layer 2 Mode-V-aware `unfold_definition` override (accelerates `is_def_eq` lazy-δ without altering `whnf_core`) | `lk_tc_unfold_definition` | `Deviation` | `[DIV-ACCEL]`, `[DIV-EXN]` |
| `src/kernel/kernel_exception.h:14-217`, `src/kernel/inductive.cpp:193-227`, `src/kernel/environment.cpp:156-307` | Layer 3a/3b error-tag mappers (`D4` split mvar/fvar), `LkTcState` sync/alloc helpers, `LkIndTcOps` & `LkAddDeclTcOps` callback trampolines | `lk_fk_tc_err_to_ad_err`, `lk_fk_ind_err_to_ad_err`, `lk_fk_sync_ctx_env`, `lk_fk_alloc_tc`, `lk_fk_free_tc`, `lk_fk_ind_whnf`, `lk_fk_ind_infer`, `lk_fk_ind_check`, `lk_fk_ind_ensure_sort`, `lk_fk_ind_ensure_type`, `lk_fk_ind_is_def_eq`, `lk_fk_ad_add_inductive`, `lk_fk_ad_check`, `lk_fk_ad_ensure_sort`, `lk_fk_ad_is_prop`, `lk_fk_ad_is_def_eq` | `Adapted` | `[DIV-EXN]`, `[DIV-ALLOC]` |
| `src/kernel/environment.cpp:275-307`, `src/runtime/interrupt.cpp:68-78`, `src/library/elab_environment.cpp:27-69` | Top-level C ABI entrypoints (`lk_full_kernel_abi.h`; `D2` `16x` `max_rec_depth` scaling in `lk_fk_add_decl_lim` closed in `f6c6f66d4`; `Std3CleanCacheC0` Layer-1 exports reversible via `deviations/02_std3_clean_caching.patch`) | `lk_fk_rt_init`, `lk_fk_rt_destroy`, `lk_fk_rt_add_slab`, `lk_fk_rt_live_objs`, `lk_fk_inc`, `lk_fk_dec`, `lk_fk_expr_equal`, `lk_fk_expr_eqv`, `lk_fk_nat_from_u64`, `lk_fk_alloc_mpz_limbs`, `lk_fk_env_init`, `lk_fk_env_destroy`, `lk_fk_env_attach_upstream`, `lk_fk_env_find`, `lk_fk_import_obj`, `lk_fk_tc_state_init`, `lk_fk_tc_state_destroy`, `lk_fk_whnf_core`, `lk_fk_whnf`, `lk_fk_is_def_eq`, `lk_fk_infer`, `lk_fk_check`, `lk_fk_add_decl_lim`, `lk_fk_add_decl` | `Adapted` | `[DIV-ALLOC]`, `[DIV-EXN]`, `[DIV-FUEL]`, `[DIV-ACCEL]`, `[DIV-STD3-CACHE]` |

*PHOAS helper:* `lk_popcnt64_swar` provides verified portable AArch64 `popcnt64` replacement via `replacePopcnt64Fn`.


#### `SingleFile/Decode.lean` (44 fns) — Zero-`UpstreamEnv` position-independent flat `LKSF` / `LKMV` stream decoder & direct `LkEnv` `<= std3` ProofGate

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| *(no upstream counterpart — self-contained single-file `std3` axiom AST checker)* | Canonical `<= std3` (`propext`, `Classical.choice`, `Quot.sound`) AST shape verifier | `lk_sf_name_is_str1`, `lk_sf_name_is_str2`, `lk_sf_lvl_is_one`, `lk_sf_lvl_is_param`, `lk_sf_lvl_is_max_one_param`, `lk_sf_expr_is_bvar`, `lk_sf_expr_is_sort_zero`, `lk_sf_expr_is_sort_param`, `lk_sf_expr_is_const0`, `lk_sf_expr_is_const1_lvl`, `lk_sf_expr_is_quot_mk_app`, `lk_sf_check_propext_type`, `lk_sf_check_choice_type`, `lk_sf_check_quot_sound_type`, `lk_sf_check_canon_std3_axiom` | `Adapted` | `[DIV-ACCEL]`, `[DIV-ALLOC]` |
| *(no upstream counterpart — Mode-V proof gate & built-in CoreVM runner)* | Direct local-`LkEnv` 3-color DFS `<= std3` gate (with O(1) `std3Clean` fast path & leaf pruning), content-hashed `EnvPinned` verifier, `CoreVM` callback | `lk_sf_seen_find`, `lk_sf_dfs_push_deps`, `lk_sf_dfs_scan_cinfo`, `lk_sf_check_expr_std3`, `lk_sf_verify_env_pinned`, `lk_sf_nat_from_sized_bytes`, `lk_sf_corevm_exec_cb` | `Deviation` | `[DIV-ACCEL]`, `[DIV-STD3-CACHE]`, `[DIV-ALLOC]` |
| *(no upstream counterpart — untrusted `LKSF` binary declaration stream decoder)* | Bottom-up flat `LKSF` `Name`/`Level`/`Expr`/`Declaration` decoder into `LkRuntime` | `lk_sf_cur_u8`, `lk_sf_cur_u32`, `lk_sf_cur_u64`, `lk_sf_free_obj_array`, `lk_sf_alloc_zero_u64s`, `lk_sf_dec_string`, `lk_sf_dec_idx_list`, `lk_sf_dec_names`, `lk_sf_dec_levels`, `lk_sf_dec_nat_limbs_expr`, `lk_sf_dec_expr_one`, `lk_sf_dec_exprs`, `lk_sf_dec_hints`, `lk_sf_dec_cval`, `lk_sf_dec_indtype`, `lk_sf_dec_decl_one`, `lk_sf_decode_file` | `Adapted` | `[DIV-ALLOC]`, `[DIV-EXN]` |
| *(no upstream counterpart — caller-owned trusted `LKMV` Mode-V config decoder)* | Bounds-checked `LKMV` trigger/head/pin decoder (`ins[1]`, never from untrusted `LKSF`) | `lk_sf_dec_pin_one`, `lk_sf_free_mode_v_spec`, `lk_sf_opt_table_get`, `lk_sf_dec_mode_v_spec`, `lk_sf_decode_mode_v_blob` | `Deviation` | `[DIV-ACCEL]`, `[DIV-ALLOC]` |

*Note on `01_jit_hook.patch` reachability:* Reverting `deviations/01_jit_hook.patch` severs all callers in `SingleFile/Kernel.lean` (removing `lkWpHookMod.fns`, `lk_sf_check_expr_std3`, `lk_sf_verify_env_pinned`, `lk_sf_corevm_exec_cb`, and `lk_sf_decode_mode_v_blob` from `lkSfFullMod` reachability), leaving those 12 Mode-V/ProofGate/`LKMV` helpers in `SingleFile/Decode.lean` unlinked/dead rather than deleting them from `Decode.lean`.


#### `SingleFile/Kernel.lean` (44 fns) — Zero-`UpstreamEnv` single-file kernel assembly (pure checking + reversible Mode-V hook wiring)

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/environment.cpp:65-84`, `src/kernel/environment.cpp:148-154` | Local-only `LkEnv` replacements (`upstream_env == NULL`, zero `lk_up_*` linked; `quot_init`/`state` bitmasking reversible via `deviations/02_std3_clean_caching.patch`) | `lk_sf_env_is_quot_init`, `lk_sf_env_trust_level`, `lk_sf_env_find_local`, `lk_sf_env_contains_local`, `lk_sf_env_find_rt_local`, `lk_sf_env_contains_rt_local`, `lk_sf_env_insert_core_local` | `Adapted` | `[DIV-ALLOC]`, `[DIV-STD3-CACHE]` |
| `src/kernel/type_checker.cpp:588-601` (+ Mode-V override reversible via `deviations/01_jit_hook.patch`) | Layer 2 Mode-V-aware `unfold_definition` override & app-spine helper | `lk_sf_tc_unfold_app_spine`, `lk_sf_tc_unfold_definition` | `Deviation` | `[DIV-ACCEL]`, `[DIV-EXN]` |
| `src/kernel/inductive.cpp:193-227`, `src/kernel/environment.cpp:156-307` | Layer 3a/3b single-file error mappers (`D4`), TC adapters, `LkSfIndTcOps` & `LkSfAddDeclOps` callbacks | `lk_sf_tc_err_to_ad_err`, `lk_sf_ind_err_to_ad_err`, `lk_sf_resolve_ind_err`, `lk_sf_sync_ctx_env`, `lk_sf_alloc_tc`, `lk_sf_free_tc`, `lk_sf_ind_whnf`, `lk_sf_ind_infer`, `lk_sf_ind_check`, `lk_sf_ind_ensure_sort`, `lk_sf_ind_ensure_type`, `lk_sf_ind_is_def_eq`, `lk_sf_ad_add_inductive_run`, `lk_sf_ad_add_inductive`, `lk_sf_ad_check`, `lk_sf_ad_ensure_sort`, `lk_sf_ad_is_prop`, `lk_sf_ad_is_def_eq` | `Adapted` | `[DIV-EXN]`, `[DIV-ALLOC]` |
| *(no upstream counterpart — reversible via `deviations/01_jit_hook.patch`)* | Verified C0/C++0 Mode-V callback (`lk_sf_mode_v_cb`) & proof-type/gate/JIT runner helpers (`lk_env_const_proof_fastpath` shortcut reversible via `deviations/02_std3_clean_caching.patch`) | `lk_sf_mk_cs_app3`, `lk_sf_mk_expected_cs_type`, `lk_sf_mode_v_check_proof`, `lk_sf_mode_v_run_jit`, `lk_sf_mode_v_exec`, `lk_sf_mode_v_cb_gates`, `lk_sf_mode_v_cb` | `Deviation` | `[DIV-ACCEL]`, `[DIV-STD3-CACHE]`, `[DIV-ALLOC]` |
| `src/kernel/environment.cpp:275-307` (+ reversible Mode-V hook entrypoints) | Single-file declaration & position-independent arena entrypoints (`*_hooks` & `lk_sf_check_file_mode_v` stripped by `deviations/01_jit_hook.patch`) | `lk_sf_check_decl_hooks`, `lk_sf_check_decl`, `lk_sf_check_decls_hooks`, `lk_sf_check_decls`, `lk_sf_check_file_from_empty`, `lk_sf_check_decls_native`, `lk_sf_check_file_native`, `lk_sf_check_file_mode_v`, `lk_sf_run_arena_decoded`, `lk_sf_check_arena_native` | `Adapted` | `[DIV-ALLOC]`, `[DIV-EXN]`, `[DIV-ACCEL]` |

*PHOAS helper:* `lk_sf_popcnt64_swar` provides verified portable AArch64 `popcnt64` replacement via `sfReplacePopcnt64Fn`.


#### `SingleFile/NativeBinCb.lean` (16 fns) — Parametric `.data.rel.ro` multi-binary native dispatch hook (`evalNativeBinRc`)

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| *(no upstream counterpart — parametric `.data.rel.ro` dispatch table matching)* | Read-only dotted-`Name` UTF-8 matcher, 40-byte `.data.rel.ro` table lookup, zero-init, argument & trigger recognizer | `lk_sf_nb_ro_str_eq_slice`, `lk_sf_nb_find_seg_start`, `lk_sf_nb_ro_name_eq_dotted`, `lk_sf_nb_table_find`, `lk_sf_nb_zero_bytes`, `lk_sf_nb_extract_args`, `lk_sf_nb_recognize_trigger` | `Deviation` | `[DIV-ACCEL]` |
| *(no upstream counterpart — Mode-V proof-type builder & non-reentrant proof gate)* | `Qbe3WpSingleton` expected-type builder, `UInt64` literal constructor, empty-`lctx` `hooks = NULL` `<= std3` + `EnvPinned` proof gate | `lk_sf_nb_mk_app_borrowed_nat`, `lk_sf_nb_mk_u64_expr`, `lk_sf_nb_mk_expected_type`, `lk_sf_nb_check_proof` | `Deviation` | `[DIV-ACCEL]`, `[DIV-STD3-CACHE]`, `[DIV-ALLOC]` |
| *(no upstream counterpart — zero-leak multi-binary runner & `AccelReduceCb` hook)* | Zero-leak `C0MultiHeap` input/work buffer allocators, verified `callInd` multi-binary runner, proof-gate orchestrator, and `lk_sf_native_bin_cb` entry hook (`0` edits to `SingleFile/Kernel.lean`, unlinked when `01_jit_hook.patch` is reverted) | `lk_sf_nb_alloc_copy_buf`, `lk_sf_nb_alloc_zero_work`, `lk_sf_nb_run_bin`, `lk_sf_nb_cb_gates`, `lk_sf_native_bin_cb` | `Deviation` | `[DIV-ACCEL]`, `[DIV-ALLOC]` |


#### `SingleFile/SimpleInductV2.lean` (32 fns) — Option-B self-contained single non-nested Phase-1 inductive handler (zero Layer-3a `Env/Inductive*` dependency)

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/environment.cpp:156-307` | Option-B V2 error mapper, env-version cache sync, stack-safe `(64, 128)`-bounded TC allocator & destructor | `lk_sf_v2_tc_err_to_ad_err`, `lk_sf_v2_sync_ctx_env`, `lk_sf_v2_alloc_tc`, `lk_sf_v2_free_tc` | `Adapted` | `[DIV-EXN]`, `[DIV-ALLOC]` |
| `src/kernel/inductive.cpp:193-426` | Single-inductive pure helpers (array cleanup, ASCII name builders, dup lparams, mvar/fvar check, app spine, iterative DFS `has_occ`, direct Layer-2 TC wrappers, `is_valid_app`, positivity & recursive-arg checks) | `lk_v2_ind_dec_arr`, `lk_v2_ind_mk_short_str`, `lk_v2_ind_mk_short_name`, `lk_v2_ind_name_in_list`, `lk_v2_ind_check_dup_lparams`, `lk_v2_ind_check_no_mvar_fvar`, `lk_v2_ind_mk_app_n`, `lk_v2_ind_has_occ`, `lk_v2_ind_tc_whnf`, `lk_v2_ind_tc_infer`, `lk_v2_ind_tc_check`, `lk_v2_ind_tc_ensure_sort`, `lk_v2_ind_tc_is_def_eq`, `lk_v2_ind_mk_local_for`, `lk_v2_ind_is_valid_app`, `lk_v2_ind_check_positivity`, `lk_v2_ind_is_rec_arg` | `Adapted` | `[DIV-EXN]`, `[DIV-ALLOC]` |
| `src/kernel/inductive.cpp:244-874` | Six-step single safe non-nested Phase-1 inductive pipeline (validation, 4.38.0 flags, ctor checking, `.inductInfo`/`.ctorInfo` declaration, minor/rule/recursor construction, defensive recursor self-check, atomic rollback & clean-cache update) | `lk_v2_ind_destroy`, `lk_v2_ind_add_const`, `lk_v2_ind_check_type`, `lk_v2_ind_check_flags_and_elim`, `lk_v2_ind_check_ctors`, `lk_v2_ind_declare_ind_ctors`, `lk_v2_ind_build_minor`, `lk_v2_ind_build_rule`, `lk_v2_ind_declare_rec`, `lk_v2_ind_check_rec`, `lk_sf_v2_ad_add_inductive` | `Adapted` | `[DIV-EXN]`, `[DIV-ALLOC]`, `[DIV-STD3-CACHE]` |


#### `SingleFile/KernelV2.lean` (47 fns — 43 C++0 + 4 PIC rodata accessors) — Option-B Layer-3b single-file C0 kernel driver (`(64, 128)` budgets, zero-mdata depth guard, full `<= std3` canonical-env/decl gate, baked-in `.rodata` `mv_kissat` 1-input entrypoint, unified `.data.rel.ro` NativeBin + Mode-V dispatch, zero Layer-3a dependency)

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| *(no upstream counterpart — Option-B runtime depth & `M = 0` hygiene guards)* | Read-only iterative `Name` depth (`<= 64`), `Expr` depth (`<= 64`) + zero-`.mdata` (`M = 0`), `ConstantVal`, and 7-kind `Declaration` pre-check guards | `lk_sf_v2_name_depth_ok`, `lk_sf_v2_expr_depth_no_mdata`, `lk_sf_v2_cval_depth_no_mdata`, `lk_sf_v2_decl_depth_no_mdata` | `Deviation` | `[DIV-ALLOC]`, `[DIV-EXN]` |
| `src/kernel/environment.cpp:156-307` | Option-B `LkSfAddDeclOps` TC adapters (`(64, 128)` bounded via `lk_sf_v2_alloc_tc`) | `lk_sf_v2_ad_check`, `lk_sf_v2_ad_ensure_sort`, `lk_sf_v2_ad_is_prop`, `lk_sf_v2_ad_is_def_eq` | `Adapted` | `[DIV-EXN]`, `[DIV-ALLOC]` |
| *(no upstream counterpart — Option-B Mode-V, 4-arg & 5-arg NativeBin proof-gated callbacks, PIC rodata accessors, & unified `lk_sf_v2_accel_cb`)* | `(64, 128)`-bounded Mode-V (`lk_sf_v2_mode_v_cb`), 4-arg `.data.rel.ro` NativeBin (`lk_sf_v2_native_bin_cb`), 5-arg `.data.rel.ro` NativeBin (`lk_sf_v2_native_bin5_cb`, enforcing pinned `ByteArray.mk` heads), PIC table/mv accessors, and unified `lk_sf_v2_accel_cb` with explicit rooted null/bounds guards | `lk_sf_v2_mk_cs_app3`, `lk_sf_v2_mk_expected_cs_type`, `lk_sf_v2_mode_v_check_proof`, `lk_sf_v2_mode_v_run_jit`, `lk_sf_v2_mode_v_exec`, `lk_sf_v2_mode_v_cb_gates`, `lk_sf_v2_mode_v_cb`, `lk_sf_v2_nb_verify_exp_ty`, `lk_sf_v2_nb_check_proof`, `lk_sf_v2_nb_cb_gates`, `lk_sf_v2_native_bin_cb`, `lk_sf_v2_is_ba_mk_name`, `lk_sf_v2_nb5_table_find`, `lk_sf_v2_nb5_recognize`, `lk_sf_v2_nb5_check_proof`, `lk_sf_v2_nb5_run_bin`, `lk_sf_v2_native_bin5_cb`, `lk_sf_v2_accel_cb` | `Deviation` | `[DIV-ACCEL]`, `[DIV-STD3-CACHE]`, `[DIV-ALLOC]` |
| `src/kernel/environment.cpp:275-307` | Option-B full `<= std3` canonical-env/decl soundness & safety gates (`Eq`+`Eq.refl`, `Iff`+`Iff.intro`, `Nonempty`+`Nonempty.intro`, `Quot`+`Quot.mk`, safe-only defs, no `opaque`/`mutual`/shadowed `Quot*`), top-level drivers, and flagship 1-input baked-in `.rodata` entrypoint (`lk_sf_v2_check_single_file_std3`) | `lk_sf_v2_env_has_canon_eq`, `lk_sf_v2_env_has_canon_iff`, `lk_sf_v2_env_has_canon_nonempty`, `lk_sf_v2_env_has_canon_quot_types`, `lk_sf_v2_check_std3_decl`, `lk_sf_v2_check_decl_hooks`, `lk_sf_v2_check_decl`, `lk_sf_v2_check_decls_hooks`, `lk_sf_v2_check_decls`, `lk_sf_v2_check_file_from_empty`, `lk_sf_v2_check_decls_native`, `lk_sf_v2_check_file_native`, `lk_sf_v2_check_file_mode_v_with_jit`, `lk_sf_v2_check_file_mode_v`, `lk_sf_v2_run_arena_decoded`, `lk_sf_v2_check_arena_native`, `lk_sf_v2_check_single_file_std3` | `Adapted` | `[DIV-ALLOC]`, `[DIV-EXN]`, `[DIV-ACCEL]`, `[DIV-STD3-CACHE]` |


#### `SingleFile/DecodeV3.lean` (4 fns) — Backwards-compatible `LKSF` v1 + v2 (`IndFlags`) single-file declaration decoder

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| *(no upstream counterpart — untrusted `LKSF` v1/v2 binary declaration stream decoder with 1-byte Lean 4.38 `InductiveType` flags)* | Backwards-compatible `"LKSF"` v1 / `"LKS2"` v2 decoder validating 5-bit Lean 4.38 inductive flags (`(flags & ~0x1Fu) == 0`) into `lk_indtype_mk_flags`, O(1)-stack reverse cleanup (`leaked == 0` on OOM), while delegating all non-inductive tags and v1 streams to unchanged `SingleFile/Decode.lean` | `lk_sf_v3_free_obj_array_rev`, `lk_sf_v3_dec_indtype`, `lk_sf_v3_dec_decl_one`, `lk_sf_v3_decode_file` | `Adapted` | `[DIV-ALLOC]`, `[DIV-EXN]` |


#### `SingleFile/KernelV3.lean` (18 fns) — Stage-3 single-file C0 kernel driver (`LKSF` v1/v2 `IndFlags`, `depth <= 512`, default `fuel = 256` / `*_budget` probe cap `<= 65536`, `rec_depth <= 128`, all V2 security gates intact)

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| *(no upstream counterpart — Stage-3 runtime depth & `M = 0` hygiene guards)* | Iterative DFS `Expr` depth (`<= 512`, `LK_V3_GUARD_STK_CAP = 1536`) + zero-`.mdata` (`M = 0`), `ConstantVal`, and 7-kind `Declaration` pre-check guards reusing `lk_sf_v2_name_depth_ok` | `lk_sf_v3_expr_depth_no_mdata`, `lk_sf_v3_cval_depth_no_mdata`, `lk_sf_v3_decl_depth_no_mdata` | `Deviation` | `[DIV-ALLOC]`, `[DIV-EXN]` |
| `src/kernel/environment.cpp:156-307` | Stage-3 TC allocator & `LkSfAddDeclOps` adapters (`rec_depth <= 128`, default `fuel = 256`, `*_budget` probe cap `<= 65536`) reusing unchanged `lk_sf_v2_sync_ctx_env` / `lk_sf_v2_free_tc` / `lk_sf_v2_ad_add_inductive` | `lk_sf_v3_alloc_tc`, `lk_sf_v3_ad_check`, `lk_sf_v3_ad_ensure_sort`, `lk_sf_v3_ad_is_prop`, `lk_sf_v3_ad_is_def_eq` | `Adapted` | `[DIV-EXN]`, `[DIV-ALLOC]` |
| `src/kernel/environment.cpp:275-307` | Stage-3 single-file drivers (`lk_sf_v3_decode_file`, `LK_SF_V3_MAX_EXPR_DEPTH = 512`, default `fuel = 256`, `*_budget` probe cap `<= 65536` (`rec_depth <= 128`), Mode-V + `.data.rel.ro` NativeBin via unchanged `lk_sf_v2_accel_cb` & `lk_sf_v2_check_std3_decl`, and flagship 1-input `lk_sf_v3_check_single_file_std3`) | `lk_sf_v3_check_decl_hooks`, `lk_sf_v3_check_decls_budget`, `lk_sf_v3_check_file_from_empty_budget`, `lk_sf_v3_alloc_accel_blk`, `lk_sf_v3_check_file_mode_v_with_jit`, `lk_sf_v3_check_file_mode_v_budget`, `lk_sf_v3_run_arena_decoded`, `lk_sf_v3_check_arena_native`, `lk_sf_v3_check_single_file_std3_budget`, `lk_sf_v3_check_single_file_std3` | `Adapted` | `[DIV-ALLOC]`, `[DIV-EXN]`, `[DIV-ACCEL]`, `[DIV-STD3-CACHE]` |


#### `SingleFile/SimpleInductV3.lean` (7 fns) — Stage-3 budget-propagating single non-nested Phase-1 inductive wrapper (reuses 27 unchanged V2 helpers/checkers, zero Layer-3a dependency)

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/environment.cpp:156-307` | Stage-3 budgeted TC allocator (`rec_depth in [1, 128]`, `fuel in [1, 65536]`, default `(128, 256)`) and `5` direct Layer-2 inductive TC wrappers propagating `st->tc_ctx` budgets | `lk_sf_v3_alloc_tc_budget`, `lk_v2_ind_tc_whnf`, `lk_v2_ind_tc_infer`, `lk_v2_ind_tc_check`, `lk_v2_ind_tc_ensure_sort`, `lk_v2_ind_tc_is_def_eq` | `Adapted` | `[DIV-EXN]`, `[DIV-ALLOC]` |
| `src/kernel/inductive.cpp:244-874` | Stage-3 `LkSfAddIndCb` single safe non-nested Phase-1 inductive entrypoint propagating `parent->max_rec_depth` and `parent->fuel` (preserving all V2 soundness checks, 1-byte `LKSF v2` `IndFlags`, atomic rollback & clean-cache update) | `lk_sf_v3_add_inductive_budget` | `Adapted` | `[DIV-EXN]`, `[DIV-ALLOC]`, `[DIV-STD3-CACHE]` |


#### `SingleFile/KernelV3Budget.lean` (9 fns) — Stage-3 full budget-propagating single-file kernel driver routing `add_inductive_fn` through `lk_sf_v3_add_inductive_budget`

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/environment.cpp:275-307` | Stage-3 budgeted single-file drivers propagating `budget_packed` (`rec_depth <= 128`, default `fuel = 256`, probe cap `<= 65536`) through BOTH normal decls AND `lk_sf_v3_add_inductive_budget` (preserving `LKSF` v1/v2 `IndFlags`, `depth <= 512`, `M = 0`, `<= std3`, Mode-V + `.data.rel.ro` NativeBin, and `leaked == 0` arena teardown) | `lk_sf_v3b_check_decl_hooks`, `lk_sf_v3b_check_decls_budget`, `lk_sf_v3b_check_file_from_empty_budget`, `lk_sf_v3b_check_file_mode_v_with_jit`, `lk_sf_v3b_check_file_mode_v_budget`, `lk_sf_v3b_run_arena_decoded`, `lk_sf_v3b_check_arena_native`, `lk_sf_v3b_check_single_file_std3_budget`, `lk_sf_v3b_check_single_file_std3` | `Adapted` | `[DIV-ALLOC]`, `[DIV-EXN]`, `[DIV-ACCEL]`, `[DIV-STD3-CACHE]` |


#### `SingleFile/SimpleInductV3Nested.lean` (19 fns) — Stage-3 safe `List`/`Array`-nested single-inductive handler (extends `SimpleInductV3`, zero Layer-3a dependency)

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/inductive.cpp:880-1180` | Canonical `List`/`Array` verification, nested container setup, strict field classification (`non-rec`/`direct-rec`/`Array I`/`List I`), ctor validation, and `InductiveVal`/`ConstructorVal` registration (`numNested` = 1 or 2) | `lk_v3n_is_type_param`, `lk_v3n_is_c1_bvar`, `lk_v3n_env_has_canon_list`, `lk_v3n_env_has_canon_array`, `lk_v3n_init_containers`, `lk_v3n_classify_field`, `lk_v3n_check_ctors`, `lk_v3n_declare_ind_ctors` | `Adapted` | `[DIV-EXN]`, `[DIV-ALLOC]` |
| `src/kernel/inductive.cpp:1181-1356` | Restored multi-motive recursor (`I.rec`, `I.rec_1`, `I.rec_2`) minor/rule builders, defensive TC type & reduction self-checks, atomic rollback, and Stage-3 budgeted entrypoint | `lk_v3n_mk_rec_pre`, `lk_v3n_wrap_rhs`, `lk_v3n_build_ctor_minor`, `lk_v3n_build_aux_minors`, `lk_v3n_build_ctor_rule`, `lk_v3n_build_aux_rules`, `lk_v3n_add_one_rec`, `lk_v3n_check_one_lhs`, `lk_v3n_declare_and_check_recs`, `lk_v3n_destroy`, `lk_sf_v3n_add_inductive_budget` | `Adapted` | `[DIV-EXN]`, `[DIV-ALLOC]`, `[DIV-STD3-CACHE]` |


#### `SingleFile/KernelV3Opaque.lean` (17 fns) — Stage-3 safe-opaque (`LK_DECL_OPAQUE`) + `List`/`Array`-nested single-file kernel driver

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/declaration.cpp:1-250` | Large-closure `LKSF` v1/v2 (`"LKS2"` + `IndFlags` + `LK_DECL_OPAQUE`) decoder (`<= 262144` names/levels/decls, `<= 2097152` exprs, reverse teardown) | `lk_sf_v3o_dec_decl_one`, `lk_sf_v3o_decode_file` | `Deviation` | `[DIV-ALLOC]`, `[DIV-EXN]` |
| `src/kernel/environment.cpp:209-307` | Stage-3 budgeted TC callbacks (default `(128, 256)`, probe caps `(512, 262144)`), `<= std3` + safe `LK_DECL_OPAQUE` gate (`UnivV3SafeOpaqueWp.LkDeclStd3GateV3Ok`), and unified drivers routing inductives through `lk_sf_v3n_add_inductive_budget` | `lk_sf_v3o_alloc_tc`, `lk_sf_v3o_ad_check`, `lk_sf_v3o_ad_ensure_sort`, `lk_sf_v3o_ad_is_prop`, `lk_sf_v3o_ad_is_def_eq`, `lk_sf_v3o_check_std3_decl`, `lk_sf_v3o_check_decl_hooks`, `lk_sf_v3o_check_decls_budget`, `lk_sf_v3o_check_file_from_empty_budget`, `lk_sf_v3o_check_file_mode_v_with_jit`, `lk_sf_v3o_check_file_mode_v_budget`, `lk_sf_v3o_run_arena_decoded`, `lk_sf_v3o_check_arena_native`, `lk_sf_v3o_check_single_file_std3_budget`, `lk_sf_v3o_check_single_file_std3` | `Adapted` | `[DIV-ALLOC]`, `[DIV-EXN]`, `[DIV-ACCEL]`, `[DIV-STD3-CACHE]` |


#### `SingleFile/KernelV3HighFuel.lean` (13 fns) — Stage-3 high-fuel (`<= 0x3FFFFFFF`) wrapper over `KernelV3Opaque` + `SimpleInductV3Nested`

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/environment.cpp:209-307` | High-fuel Stage-3 budgeted TC callbacks & drivers (default `(128, 256)`, probe caps `(512, 0x3FFFFFFF)`); reuses `lk_sf_v3o_decode_file`, `lk_sf_v3o_check_std3_decl`, and `lk_sf_v3n_add_inductive_budget` unchanged | `lk_sf_v3hf_alloc_tc`, `lk_sf_v3hf_ad_check`, `lk_sf_v3hf_ad_ensure_sort`, `lk_sf_v3hf_ad_is_prop`, `lk_sf_v3hf_ad_is_def_eq`, `lk_sf_v3hf_check_decl_hooks`, `lk_sf_v3hf_check_decls_budget`, `lk_sf_v3hf_check_file_from_empty_budget`, `lk_sf_v3hf_check_file_mode_v_budget`, `lk_sf_v3hf_run_arena_decoded`, `lk_sf_v3hf_check_arena_native`, `lk_sf_v3hf_check_single_file_std3_budget`, `lk_sf_v3hf_check_single_file_std3` | `Adapted` | `[DIV-ALLOC]`, `[DIV-EXN]`, `[DIV-FUEL]`, `[DIV-ACCEL]`, `[DIV-STD3-CACHE]` |


#### `SingleFile/SimpleInductV4Core.lean` (17 fns) — Stage-4 big single (`np<=32`, `ctors<=80`, `fields<=192`) & 2-type mutual core

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/inductive.cpp:193-607` | High-fuel TC wrappers (`(512, 0x3FFFFFFF)`), mutual occ/positivity/rec-arg, Steps 1-4 (types/flags/ctors/induct+ctor decls) | `lk_sf_v4_ind_alloc_tc_budget`, `lk_v4_ind_tc_whnf`, `lk_v4_ind_tc_infer`, `lk_v4_ind_tc_check`, `lk_v4_ind_tc_ensure_sort`, `lk_v4_ind_tc_is_def_eq`, `lk_v4_ind_mk_local_for`, `lk_v4_ind_has_any_occ`, `lk_v4_ind_is_valid_app_i`, `lk_v4_ind_check_positivity`, `lk_v4_ind_is_rec_arg`, `lk_v4_ind_destroy`, `lk_v4_ind_add_const`, `lk_v4_ind_check_types`, `lk_v4_ind_check_flags_and_elim`, `lk_v4_ind_check_ctors`, `lk_v4_ind_declare_ind_ctors` | `Adapted` | `[DIV-ALLOC]`, `[DIV-EXN]`, `[DIV-FUEL]` |


#### `SingleFile/SimpleInductV4.lean` (8 fns) — Stage-4 mutual recursor builders, self-checks, & entrypoints

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/inductive.cpp:623-874` | Mutual minor/rule builders, `I_0.rec`/`I_1.rec` decl & defensive TC checks, `big`/`mut2`/unified dispatch (delegating small/nested to `lk_sf_v3n_add_inductive_budget`) | `lk_v4_ind_build_minor`, `lk_v4_ind_build_rule`, `lk_v4_ind_declare_recs`, `lk_v4_ind_check_recs`, `lk_v4_ind_run_core`, `lk_sf_v4_add_big_inductive_budget`, `lk_sf_v4_add_mut2_inductive_budget`, `lk_sf_v4_add_inductive_budget` | `Adapted` | `[DIV-ALLOC]`, `[DIV-EXN]`, `[DIV-FUEL]`, `[DIV-STD3-CACHE]` |


#### `SingleFile/KernelV4.lean` (9 fns) — Stage-4 single-file kernel wiring `SimpleInductV4` + `64M`-expr decoder over `KernelV3HighFuel`

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| `src/kernel/declaration.cpp:1-250` | Large-closure `LKSF` v1/v2 decoder (`<= 4,194,304` names/levels/decls, `<= 67,108,864` exprs) | `lk_sf_v4_decode_file` | `Deviation` | `[DIV-ALLOC]`, `[DIV-EXN]` |
| `src/kernel/environment.cpp:209-307` | Stage-4 drivers reusing `lk_sf_v3hf_ad_*` / `lk_sf_v3o_check_std3_decl` / Mode-V and routing inductives through `lk_sf_v4_add_inductive_budget` | `lk_sf_v4_check_decl_hooks`, `lk_sf_v4_check_decls_budget`, `lk_sf_v4_check_file_from_empty_budget`, `lk_sf_v4_check_file_mode_v_budget`, `lk_sf_v4_run_arena_decoded`, `lk_sf_v4_check_arena_native`, `lk_sf_v4_check_single_file_std3_budget`, `lk_sf_v4_check_single_file_std3` | `Adapted` | `[DIV-ALLOC]`, `[DIV-EXN]`, `[DIV-FUEL]`, `[DIV-ACCEL]`, `[DIV-STD3-CACHE]` |


#### `SingleFile/KernelV4Deep.lean` (21 fns) — Stage-4 deep-DAG iterative zero-`.mdata` guard & `rec_depth <= 4096` probe wrapper over `KernelV4`

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| *(no upstream counterpart — iterative heap-worklist DAG-memoized `M = 0` guard)* | `O(1)`-stack linear-DAG zero-`.mdata` & valid-tag guard over bounded power-of-2 heap buffers (`stk <= 16M`, `vis <= 32M`, `leaked == 0` on OOM) | `lk_sf_v4d_walk_init`, `lk_sf_v4d_walk_destroy`, `lk_sf_v4d_vis_insert`, `lk_sf_v4d_stk_push`, `lk_sf_v4d_walk_expr`, `lk_sf_v4d_expr_no_mdata`, `lk_sf_v4d_cval_no_mdata`, `lk_sf_v4d_decl_no_mdata` | `Deviation` | `[DIV-ALLOC]`, `[DIV-EXN]` |
| `src/kernel/environment.cpp:209-307` | Deep-DAG TC callbacks (default `(128, 256)`, probe caps `(4096, 0x3FFFFFFF)`) & drivers reusing `lk_sf_v4_decode_file`, `lk_sf_v3o_check_std3_decl`, `lk_sf_v4_add_inductive_budget`, and Mode-V | `lk_sf_v4d_alloc_tc`, `lk_sf_v4d_ad_check`, `lk_sf_v4d_ad_ensure_sort`, `lk_sf_v4d_ad_is_prop`, `lk_sf_v4d_ad_is_def_eq`, `lk_sf_v4d_check_decl_hooks`, `lk_sf_v4d_check_decls_budget`, `lk_sf_v4d_check_file_from_empty_budget`, `lk_sf_v4d_check_file_mode_v_budget`, `lk_sf_v4d_run_arena_decoded`, `lk_sf_v4d_check_arena_native`, `lk_sf_v4d_check_single_file_std3_budget`, `lk_sf_v4d_check_single_file_std3` | `Adapted` | `[DIV-ALLOC]`, `[DIV-EXN]`, `[DIV-FUEL]`, `[DIV-ACCEL]`, `[DIV-STD3-CACHE]` |


#### `SingleFile/KernelV4Repo.lean` (9 fns)

| Upstream | Role | Function(s) | Status | Tags |
|---|---|---|---|---|
| `environment.cpp:209` | Safe-opaque `std3Clean` + drivers | `lk_sf_v4r_mark_safe_opaque_clean`, `lk_sf_v4r_check_decl_hooks`, `lk_sf_v4r_check_decls_budget`, `lk_sf_v4r_check_file_from_empty_budget`, `lk_sf_v4r_check_file_mode_v_budget`, `lk_sf_v4r_run_arena_decoded`, `lk_sf_v4r_check_arena`, `lk_sf_v4r_check_single_file_std3_budget`, `lk_sf_v4r_check_single_file_std3` | `Adapted` | `[DIV-ALLOC]`, `[DIV-EXN]`, `[DIV-FUEL]`, `[DIV-ACCEL]`, `[DIV-STD3-CACHE]` |


#### `SingleFile/UnivKernelV2SmokeTest.lean` (6 fns) — Test-only `FastInterp.RB64` Kissat UNSAT `20` & budget-probe harness for `KernelV2`

| Upstream File & Lines (`@ 6cb9bf8b09`) | Upstream Function / Role | LeanKernel Function(s) | Status | Divergence Tags |
|---|---|---|---|---|
| *(no upstream counterpart — test-only `FastInterp.RB64` smoke harness)* | Live Kissat `bv_solve_bytes_buf` smoke drivers (`bs_kissat` + `mv_kissat` 5-arg hook, `nb4Kissat` via `lk_sf_v2_native_bin_cb`, and fuel/depth budget probe) | `lk_sf_v2_smoke_kissat5_cb`, `lk_sf_v2_write_bv_sym`, `lk_sf_v2_write_nb4_trig`, `lk_sf_v2_smoke_run_bs_kissat`, `lk_sf_v2_smoke_run_nb4`, `lk_sf_v2_smoke_probe_budget` | `Deviation` | `[DIV-ACCEL]`, `[DIV-ALLOC]` |

---

## 3. Finite Explicit Intentional Divergence List

No divergence from upstream Lean `4.38.0` (`6cb9bf8b09`) semantics is permitted except the following seven explicitly bounded mechanical and architectural conventions:

1. **`[DIV-EXN]` — Value-returned errors instead of C++ exceptions:**
   - C0/`c0++1` has no C++ exception unwinding. Internal functions return `expected<T, KernelErr>` (`TRY` / `TRY_VOID`) and expose `u64`/`u32` + `LkKernelDiag` (`tc->diag`) at the `extern "C"` boundary (`Env/Quot.lean`, `TypeChecker/State.lean`).
   - Canonical ABI error codes in `Env/Quot.lean:116-132` (`LK_ERR_UNKNOWN_CONSTANT = 1u` .. `LK_ERR_INTERRUPTED = 17u`, i.e., `+1` of upstream `Kernel.Exception` constructor tags `0..16`, `src/kernel/kernel_exception.h:14-217`) are distinct from `TypeChecker/State.lean:153-169`'s internal TC codes (`14u = LK_ERR_DEEP_RECURSION`, `15u = LK_ERR_OOM`, `16u = LK_ERR_NAT_TOO_BIG`, `17u = LK_ERR_FUEL`), which are remapped to canonical ABI codes by `lk_fk_tc_err_to_ad_err` (`FullKernel.lean:270-287`) and `lk_sf_tc_err_to_ad_err` (`SingleFile/Kernel.lean:502-519`), alongside `LK_IND_ERR_*` remapping. All reachable upstream tags (`0..7`, `9..16`) are verified in `DIFF_FUZZ_438_REPORT.md` (with `D3` dup-ctor -> tag `12`, `D4` split mvar/fvar -> tags `3`/`4`, and `D5` `IO.CancelToken` -> tag `16` all closed on `88dfc8fd4`).
   - **Honest scope limitation:** `LkKernelDiag` records `{err, expr1, expr2, name}` and constructor tags rather than constructing upstream `sstream` pretty-printed error messages. `Env/Environment.lean` also enforces cache-distrusting O(DAG) structural ingress checks (`lk_expr_check_structural`, `lk_level_check_structural`) that reject forged AST bitflags or non-canonical MPZs (`TCB-P0-2`, `R169`) before type-checking, and `lk_env_contains` fails closed (`1u`) on unforced foreign `ImportedTree.lazy` thunks.

2. **`[DIV-FUEL]` — Explicit recursion-depth and fuel bounds:**
   - Upstream relies on OS stack probing (`check_system` / `get_available_stack_size`), thread-local `scope_max_rec_depth` (`src/runtime/interrupt.cpp:68-78`, multiplying `maxRecDepth` by `16x`, clamped at `1 << 60`), and heartbeat polling.
   - `LeanKernel` enforces explicit `rec_depth`/`max_rec_depth` (`ScopedRecDepth` across the exact 3 upstream `scope_rec_depth` sites `tc_infer_type_core`, `tc_whnf_core_cached`, `tc_is_def_eq_core`, with `16x` scaling [`D2`] in `FullKernel.lean:lk_fk_add_decl_lim`) plus a separate `ScopedNatDepth` stack-safety cap (bit-packed in `tc->diag.pad`: default `24,576`, or thread-stack-derived `cap_k10 << 10` up to `1,047,552`, zero `rec_depth` charge [`D1`]) on recursive `Nat.*`-op branches of `tc_reduce_nat` mirroring upstream `check_system()` stack probing, and monotonic `tc->fuel`, failing closed with `LK_ERR_DEEP_RECURSION` (tag `15`) or `LK_ERR_FUEL` (tag `13`) instead of overflowing the stack.
   - **Honest scope limitation (shim boundary):** In `test/lean_kernel/lk_full_kernel_shim.cpp`, upstream `max_hb` is scaled linearly (`max_hb * 1000`) into `tc->fuel` (an approximate step budget rather than exact heartbeat counting), and `IO.CancelToken` (`D5`) is checked at kernel entry (`lean_io_cancel_token_is_set`) rather than polled mid-reduction.

3. **`[DIV-ALLOC]` — `C0MultiHeap` allocator, explicit `LkRuntime *__lk_rt`, and two-zone `H_persist`:**
   - All allocations/deallocations use `LkRuntime *__lk_rt` (`C0MultiHeap`) threaded explicitly via `c0++1` `contextParam` instead of `mimalloc` / global `lean_alloc_object` / `std::free`.
   - `Runtime/LeanObj.lean` implements sequential (non-atomic) 5-band RC (`m_rc == 0` persistent `.olean` objects, ST `> 0`, sticky/MT `< 0`) and an iterative `del_stack` child dropper (`lk_dec`), sharing `m_rc == 0` persistent `.olean` graphs zero-copy on ingress (`Env/UpstreamEnv.lean:lk_up_import_obj`) while deep-copying non-persistent `ST`/`MT` subgraphs into `C0MultiHeap`.
   - Container types (`LkU64Buf`, `LkHashMap`, `LkExprMap`, `LkExprPairSet`, `LkReplaceCache`, `ScopedObjVec`, `ScopedU64Vec`) are explicit `C0MultiHeap`-backed equivalents with `Fn.noStackAlloc = true` and `<= 6` arguments.
   - **Honest scope limitation:** Non-atomic RC updates require single-threaded exclusive access per `LkRuntime`; `lk_full_kernel_shim.cpp` serializes concurrent Lean worker threads under `g_fk_mtx` (with `S2` non-atomic `lean_mark_persistent` mutation removed on `88dfc8fd4`).

4. **`[DIV-NOGLOB]` — Zero mutable globals:**
   - Upstream initializes global pointers (`g_tmp_prefix`, `g_ngen_prefixes`, `g_nat_max_size`, `g_Prop`, `quot_consts::g_*`, `inductive` and `type_checker` name globals) via `initialize_*` / `finalize_*`.
   - `LeanKernel` holds zero mutable global state: `LkNameGen` is per-`LkTcState`, `tc->nat_max_size` is per-`LkTypeChecker` (default `128 MB`), and constant names (`Quot`, `Nat.*`, `Bool.true`, `String.ofList`, etc.) are constructed or matched inline.

5. **`[DIV-ACCEL]` — Reversible Mode-V Zero-SFI JIT hook (`deviations/01_jit_hook.md` + `deviations/01_jit_hook.patch`):**
   - Optional soundness-gated Mode-V reduction hook at `tc_whnf` entry (`TypeChecker/Whnf.lean`) and `lk_tc_unfold_definition` (`FullKernel.lean`, `SingleFile/Kernel.lean`), NEVER inside `whnf_core` (preserving `whnf_core` δ-freeness).
   - Gated on `EnvPinned`, `<= std3` `ProofGate`, empty-`lctx` non-reentrant proof type-check, groundness (`LK_NON_GROUND_MASK == 0`), and `ScopedAccelGuard`, preserving definitional soundness (`Kernel_accel ⊆ Kernel_0`).
   - Completely isolated and mechanically reversible: reverting the LIFO stack (`git apply -R LeanQbe/T/Examples/LeanKernel/deviations/02_std3_clean_caching.patch && git apply -R LeanQbe/T/Examples/LeanKernel/deviations/01_jit_hook.patch`) cleanly removes `TypeChecker/AccelHook.lean` and all Mode-V hook wiring across `TypeChecker/`, `FullKernel.lean`, `FullKernelElf.lean`, and `SingleFile/Kernel.lean` back to pure upstream Lean `4.38.0` (verified `--wfail` build; see `deviations/01_jit_hook.md` and `deviations/02_std3_clean_caching.md`).

6. **`[DIV-STD3-CACHE]` — Reversible incremental `std3Clean` / `EnvPinned` / `.olean` hint caching (`deviations/02_std3_clean_caching.md` + `deviations/02_std3_clean_caching.patch`):**
   - Zero-overhead cache bits packed into existing `LkEnv` (`sizeof == 64 B`, `quot_init` bits `8..31` + `upstream_gen` when local) and `LkEnvEntry` (`sizeof == 32 B`, `state` bit `32` `LK_ENTRY_STD3_CLEAN`), maintaining per-declaration `std3Clean` certificates incrementally on checked `add_decl` / `add_quot` / `add_inductive`, monotonic `EnvPinned` caching, `~256–345 ns` top-level `const`-proof fast path, and Mode 3B zero-trust linear `.olean` `Std3CleanExt` hint verification (`T3-10a..i` regressions).
   - Encompasses the `40` self-contained C0 functions in `Env/Std3CleanCacheC0.lean`, the `3` strictly read-only cache helpers in `Accel/Hook/ProofGate.lean` (`lk_ro_env_clean_lookup`, `lk_ro_check_expr_std3_cached`, `lk_ro_const_proof_fastpath` — outside the `Accel/`-excluded core table check), and call-site hooks in `Env/{Environment,Quot,AddDecl,Inductive,InductiveNested}.lean`, `FullKernel{,Elf}.lean`, and `SingleFile/{Decode,Kernel}.lean`.
   - Fail-closed on `check == 0`, overwrites, `attach_upstream`/`detach_upstream`, non-`std3` axioms, spoofed `propext`/`Quot`, pruned bodies, and forged cycles; mechanically reversible by `git apply -R LeanQbe/T/Examples/LeanKernel/deviations/02_std3_clean_caching.patch` (`0` fuzz / `0` rejects; verified `1074`-job `--wfail` build alone, `1072`-job `--wfail` build with LIFO `-R 02 && -R 01` + `0`-diff round-trip, and `1074`-job `--wfail` semantic-independence build without `01`; see `deviations/02_std3_clean_caching.md`).

7. **`[DIV-UPSTREAM-CACHE]` — Reversible persistent upstream constant memoization in `lk_env_find_rt` (`deviations/03_upstream_env_cache.md` + `deviations/03_upstream_env_cache.patch`):**
   - Caches persistent (`m_rc == 0`) upstream hits inside `LkEnv.entries` tagged with `LK_ENTRY_UPSTREAM_CACHED` (bit `33` of `LkEnvEntry.state`, zero struct-size overhead) while preserving `env->version` and `env->quot_init` so repeated lookups resolve in O(1) without re-walking `ImportedTree`/`ConstTrie` (mirroring upstream `src/library/const_cache.cpp`).
   - Mechanically reversible by `git apply -R LeanQbe/T/Examples/LeanKernel/deviations/03_upstream_env_cache.patch` (verified by `check_lk_upstream_fidelity.py --verify-revert`).

8. **`[DIV-NOTRACE]` — Non-semantic tracing & diagnostics omitted:**
   - `lean_trace`, `diagnostics::record_unfold`, `scoped_diagnostics`, mid-loop `check_system` polling, and `expr_eq_fn` heartbeat accounting are omitted.

---

## 4. Upstream Features Intentionally Not Ported / Out of Scope

- **Tracing (`src/kernel/trace.{h,cpp}`):** `register_trace_class`, `is_trace_class_enabled`, `scope_trace_env`, `tout`, and `lean_trace(...)`.
- **Diagnostics (`src/kernel/environment.cpp:29-63`):** `diagnostics::record_unfold`, `scoped_diagnostics`, `environment::{get,set}_diag`.
- **DAG sharing & standalone `expr_set`:** `sharecommon_persistent_fn` (`add_theorem` DAG deduplication) and `src/kernel/expr_sets.h`.
- **Legacy `std::function` / Lean-FFI traversal exports:** `src/kernel/for_each_fn.cpp:148-216` (`for_each` `std::function` overload, `lean_find_expr`, `lean_find_ext_expr`).
- **Budgeted equality, formatters & builder convenience helpers:** `budgeted_expr_eq_fn` (`src/kernel/expr_eq_fn.cpp:131-307`), `print(...)` / `operator<<` (`level.cpp`, `name.cpp`), `use_unsafe` / `mk_definition_inferring_unsafe` (`src/kernel/declaration.cpp:160-190`).
- **Elaborator-only kernel helpers:** `quot_is_stuck` (`src/kernel/quot.h:76-95`), `inductive_is_stuck` (`src/kernel/inductive.h:118-138`).
- **Multi-threaded runtime & general FFI:** `lean_mark_mt`, `lean_mark_persistent`, `lean_apply_1..16`, `task_manager`, `lean_int_*` arithmetic, and rich `Kernel.Exception` string formatting.

---

## 5. Candid Audit Closure Ledger (`33cd2c530` -> `88dfc8fd4`)

| Audit / Fuzzer Class | Findings | Status at `88dfc8fd4` | Closing Commit(s) |
|---|---|---|---|
| **Double+ Cover P0 (`Level.Canonical`)** | `P0-01` (`lk_level_is_geq`), `P0-02` (`lk_level_is_equivalent`) | **CLOSED** (`2,556/2,556` + `10,224/10,224` 4-seed Level parity) | `c5eb32fbc` |
| **TCB / R169 Ingress Hardening** | `TCB-P0-2` forged `Expr.Data`/`Level.Data`, `R169-P1-1/2` canonical MPZ/Proj | **CLOSED** (`lk_{expr,level}_check_structural` + FrameCalc WPs) | `f93b58aec`, `b5c4c5b12`, `a953fa78b` |
| **Double+ Cover Active-Engine P1** | `P1-01` (`lk_nat_hash`+`mk_proj`), `P1-02` (`lk_env_find_rt`), `P1-03` (`infer_proj` arity), `P1-04` (`mk_imax` `is_one`), `P1-05` (`level_instantiate` sharing), `P1-06` (`lk_tc_has_eta`), `P1-07` (`find_loose_bvar`), `P1-08` (`rb_map` `u64_cmp`), `P1-09` (`mk_string_from_bytes` doc), `P1-10` (`lk_env_contains` doc) | **ALL 10 CLOSED** | `c5eb32fbc`, `f93b58aec` |
| **Live Lean `4.38.0` Fuzzer `D1–D5`** | `D1` (`tc_whnf` `ScopedRecDepth`), `D2` (`16x` `max_rec_depth`), `D3` (dup-ctor tag `12`), `D4` (`inductDecl` mvar/fvar tags `3`/`4`), `D5` (`IO.CancelToken` tag `16`) | **ALL 5 CLOSED** (`14,490/14,490` & `25,160/25,160`, `0` mismatches) | `f6c6f66d4` (`88dfc8fd4`) |
| **Mathlib4 Live-Build Shim `S1–S3`, `E1–E2`** | `S1` (`LeanArray` export RC), `S2` (MT `lean_mark_persistent` race), `S3` (slab growth), `E1` (`lean_elab_add_decl*`), `E2` (`lean_kernel_{check,whnf,is_def_eq}`) | **ALL 5 CLOSED** (`9,208/9,208` Mathlib4 live build, `0` leaks, `up_tc == 0`) | `f6c6f66d4` (`88dfc8fd4`) |
| **Standalone `LK-2c` (`Env/WhnfCore.lean`)** | `P1-14` overflow guard closed (`f93b58aec`); `P1-11..P1-13`, `P1-15..P1-19` remain scoped to standalone `LK-2c` | **ISOLATED (`0` callers in active `TypeChecker/Engine`, `FullKernel`, or `SingleFile`; all fixed in `TypeChecker/{Whnf,DefEq}.lean`)** | Scoped in `f93b58aec` |
