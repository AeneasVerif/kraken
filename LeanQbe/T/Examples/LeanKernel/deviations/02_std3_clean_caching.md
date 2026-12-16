# Deviation 02 — Phase 2 `std3Clean` / `EnvPinned` / `.olean` `Std3CleanExt` & `const`-Proof Fast-Path Caching (`[DIV-STD3-CACHE]`)

- **Pinned upstream baseline:** Lean `4.38.0-nightly-2026-12-07` (`6cb9bf8b09f224acd014db1b28f06c7608bc102b`)
- **Port baseline:** `leanqbe` commit `89af78c8f` (verified on `59efc5fc4`, stacked cleanly atop `01_jit_hook.patch`)
- **Reversible patch:** `LeanQbe/T/Examples/LeanKernel/deviations/02_std3_clean_caching.patch` (`98,753 B < 102,400 B`, SHA-256 `c41ae344fd9cf5c24071552a29b44af4b1e464d81edb08355d1c76c4498df29d`)
- **Cross-reference:** `LeanQbe/T/Examples/LeanKernel/UPSTREAM_FIDELITY.md` (Section 2.3 & Section 3, `[DIV-STD3-CACHE]`)

---

## 1. What Deviates from Upstream Lean `4.38.0`

Upstream Lean `4.38.0` (`src/kernel/environment.cpp`, `src/kernel/quot.cpp`, `src/kernel/inductive.cpp`) stores no per-constant `<= std3` cleanliness bit on environment entries, no environment-level `EnvPinned` verification bit, and no `.olean` `Std3CleanExt` hint verifier. Every Mode-V reduction trigger without caching must re-walk the transitive constant closure of the proof term (`lk_ro_check_expr_std3` / `lk_sf_check_expr_std3`), re-verify `EnvPinned`, and re-run an inner `LkTypeChecker` check on top-level `const` proofs.

`LeanKernel` introduces **Phase 2 incremental `std3Clean` / `EnvPinned` / `.olean` `Std3CleanExt` caching (`[DIV-STD3-CACHE]`)** across 11 implementation files (`11 files changed, 1944 insertions(+), 49 deletions(-)`), with **zero struct-size overhead** (`sizeof(LkEnv) == 64 B`, `sizeof(LkEnvEntry) == 32 B`):

1. **`Env/Std3CleanCacheC0.lean` (added, `1,554` LOC, `40` compiled C0 functions, `0` ISA / `0` `Accel/` / `0` `lk_up_*` / `0` `stackalloc`):**
   - **O(1) flag, pin-cache, & clean-bit ops (`9` fns, `lkStd3CleanFlags`):** packs `clean_valid` (bit `8`), `pins_verified` (bit `9`), and `num_pins` (bits `16..31`, paired with `upstream_gen` when local) into `LkEnv.quot_init`, and `LK_ENTRY_STD3_CLEAN` (bit `32`) into `LkEnvEntry.state` (`lk_env_{clean_valid,invalidate_clean,pins_cache_hit,pins_cache_set,find_entry_state,is_entry_clean,find_clean_cinfo,set_entry_clean,mark_quot_clean4}`).
   - **Canonical `<= std3` axiom & safe-declaration verifier (`16` fns, `lkStd3CleanAxiom`):** zero-alloc structural AST verification of canonical `propext`, `Quot.sound`, `Classical.choice`, `Quot` whitelist (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`), and safe declarations (`lk_sc_*`).
   - **Incremental `add_decl` maintenance, `const`-proof fast path, & Mode 3B `.olean` verifier (`15` fns, `lkStd3CleanCheck`):**
     - `lk_env_update_clean_single` (O(|DAG|) single checked decl, forbidding self-cycles & unbound `cinfo` spoofing),
     - `lk_env_update_clean_induct_block` (atomic mutual/nested inductive block, strictly restricted to `{induct, ctor, rec}` to block `defn`/`thm` cycle smuggling),
     - `lk_env_update_clean_quot_block` (untrusted atomic 4-const `Quot` verifier),
     - `lk_env_const_proof_fastpath` + `lk_sc_fast_app_lit_eq` (zero-alloc `~256–345 ns` fast path for clean monomorphic `.const c []` proofs matching `expected_ty`),
     - `lk_verify_module_clean_hints` (Mode 3B zero-trust linear `.olean` `Std3CleanExt` hint verifier, fail-closed on pruned/tampered bodies, forged `sorryAx`, spoofed `propext`/`Quot`, key/name mismatches, and cycles).
2. **`Env/Environment.lean` (zero-overhead bitmasking & fail-closed invalidation):**
   - Preserves `sizeof(LkEnv) == 64` and `sizeof(LkEnvEntry) == 32`.
   - Masks low 2 bits (`LK_SLOT_STATE_MASK`) on slot checks and bit 0 (`LK_ENV_FLAG_QUOT_INIT`) on `quot_init`; initializes fresh local envs with `LK_ENV_FLAG_CLEAN_VALID`; preserves `LK_ENTRY_STD3_CLEAN` across `lk_env_rehash`; clears `clean_valid` + `pins_verified` fail-closed on overwrites, `lk_env_attach_upstream`, and `lk_env_detach_upstream`; preserves `clean_valid` while clearing `pins_verified` on `lk_env_erase` (`ScopedAxiomDecls`).
3. **`Env/{Quot,AddDecl,Inductive,InductiveNested}.lean` (incremental update hooks):**
   - `Env/Quot.lean`: marks `{Quot, Quot.mk, Quot.lift, Quot.ind}` clean atomically when `Eq` is clean.
   - `Env/AddDecl.lean`: `env_store_const` calls `lk_env_update_clean_single` when `check != 0` and `lk_env_invalidate_clean` when `check == 0`.
   - `Env/Inductive.lean` & `Env/InductiveNested.lean`: call `lk_env_update_clean_induct_block` after `rb.commit()` (and mask `quot_init` / `state` in `lk_env_clone_for_nested`).
4. **`FullKernel.lean` & `FullKernelElf.lean` (Layer 1 packaging & C ABI exports):**
   - Bundles `lkStd3CleanCache_fns` into Layer 1 (`lkFkRtCoreEnv_fns`), exports `lk_env_{clean_valid,invalidate_clean,is_entry_clean,find_clean_cinfo,set_entry_clean,pins_cache_hit,pins_cache_set,update_clean_single,update_clean_induct_block,update_clean_quot_block,const_proof_fastpath}` and `lk_verify_module_clean_hints` in `lk_full_kernel_abi.h` and `lkFullKernelPublicSyms`.
5. **`SingleFile/{Decode,Kernel}.lean` (leaf-pruned proof gate, content-hashed `EnvPinned`, & fast path):**
   - `SingleFile/Decode.lean`: O(1) top-level const shortcut & leaf pruning in `lk_sf_check_expr_std3`; FNV-1a content-hashed `EnvPinned` cache key in `lk_sf_verify_env_pinned` (blocking pointer-reuse collisions).
   - `SingleFile/Kernel.lean`: masks `quot_init`/`state` in local `LkEnv` ops, calls `lk_env_const_proof_fastpath` in `lk_sf_mode_v_check_proof`, and adds `lkStd3CleanCache_fns` to `lkSfRtCoreEnv_fns`.
6. **`Accel/Hook/ProofGate.lean` (`3` strictly read-only cache helpers):**
   - Adds `lk_ro_env_clean_lookup`, `lk_ro_check_expr_std3_cached`, and `lk_ro_const_proof_fastpath` (`lkHookProofGateCacheMod`, strictly read-only, zero heap writes).

---

## 2. Soundness Invariants, `T3-10a..i` Regressions, & Measured Latency

- **Formal proofs (`<= std3`, `0` `sorry`, `#assert_std3`):** `Spec/Std3CleanCache.lean` (Phase 1 invariant `Std3CleanInv`, incremental `add_decl` / mutual inductive / `Quot`, Mode 3A DAG, Mode 3B zero-trust hint verifier), `Env/Std3CleanCacheWp.lean` (FrameCalc C0 WPs), `Accel/Hook/ProofGateCacheProofs.lean`, and `SingleFile/Wp{,2,Decode}.lean`.
- **Fail-closed safety (`test/lean_kernel/run_std3_clean_cache_test.sh`, `T3-10a..i`, `0` leaks):**
  - `T3-10a`: Forged `hint = 1` on `sorryAx` rejected by Mode 3B.
  - `T3-10b`: Spoofed `axiom propext : False` rejected by incremental update & Mode 3B.
  - `T3-10c`: Pruned (`body_obj == 0`) or tampered (`body_obj != val`) theorem body rejected.
  - `T3-10d`: Self-cyclic `def loop : Prop := loop` rejected.
  - `T3-10e`: Mutual cyclic defs (`cycF -> cycG -> cycF`) smuggled in `LK_FK_HINT_BLK_INDUCT` rejected.
  - `T3-10f`: Shadowed `def Quot : Prop := True` rejected by incremental update & Mode 3B.
  - `T3-10g`: `check == 0` overwrite immediately invalidates `clean_valid` and `pins_verified` fail-closed.
  - `T3-10h`: Unbound `cinfo` spoofing (`P0-1a`) and table key/name mismatch (`P0-1b`) rejected.
  - `T3-10i`: Tagged scalar `expected_ty = 1ULL` (`P1-2`) rejected without dereference.
- **Measured latency on verified ELF64 objects (`run_std3_clean_cache_test.sh`, 64-deep proof chain):**
  - Cached top-level `const`-proof fast path: **`~256–345 ns/op`** (**`14.6×–18.9×` speedup** over cold 64-dep lookup + `lk_fk_check` + `lk_fk_is_def_eq`, e.g. `256.1 ns` vs `4,471.7 ns`, `17.5×`).
  - Cached `EnvPinned` hit (`lk_env_pins_cache_hit`): **`2.2–2.9 ns/op`** (`2.2 ns/op` on primary run).
  - `.olean` `Std3CleanExt` wire footprint: exact **1 bit/constant** (`16 B` header + `ceil(N / 8)` bytes).

---

## 3. Patch-Stack Ordering & Mechanical Reversion (`git apply -R` + `--wfail`)

`02_std3_clean_caching.patch` is stacked cleanly atop `01_jit_hook.patch` as an ordered LIFO two-patch series:
- `02` inserts the 5-line `lk_env_const_proof_fastpath` shortcut inside `01`'s `SingleFile/Kernel.lean:lk_sf_mode_v_check_proof` (`L974–978`, plus `extern "C"` at `L441–442`) and adds `lkStd3CleanCache_fns` to `lkSfRtCoreEnv_fns_wf` (`L1872–1874` `rcases` 24 -> 25 branches / `L1890` `lkStd3CleanCache_fns_wf`).
- Consequently, reversing both deviations proceeds in strict LIFO order:
  1. `git apply -R LeanQbe/T/Examples/LeanKernel/deviations/02_std3_clean_caching.patch` strips all `[DIV-STD3-CACHE]` code back to the `01`-only tree (`0` fuzz, `0` rejects).
  2. `git apply -R LeanQbe/T/Examples/LeanKernel/deviations/01_jit_hook.patch` then strips `[DIV-ACCEL]` back to pure upstream Lean `4.38.0` (`0` fuzz, `0` rejects).
  3. Forward re-application (`git apply 01_jit_hook.patch && git apply 02_std3_clean_caching.patch`) reproduces `59efc5fc4` byte-for-byte (`0` diff).

All three clean throwaway `--wfail` build checks were executed on detached checkouts of `59efc5fc4` (`LAKE_CACHE_DIR="$CLEAN_CACHE" bash scripts/build_bounded.sh -j 4 -m 24G -t 600 ... --wfail`, with every `/tmp/lk_dev02_revert_*` checkout removed immediately afterward):

### (a) Revert `02` Alone (`-R 02_std3_clean_caching.patch` — Keeps `01` Mode-V JIT Hook)

```bash
git clone --shared --no-checkout "$REPO" /tmp/lk_dev02_revert_02_only
git -C /tmp/lk_dev02_revert_02_only checkout --detach 59efc5fc4
cd /tmp/lk_dev02_revert_02_only
git apply --check -R "$PATCH2" && git apply -R "$PATCH2"
LAKE_CACHE_DIR="$CLEAN_CACHE" bash scripts/build_bounded.sh -j 4 -m 24G -t 600 \
  LeanQbe.T.Examples.LeanKernel.Core.Abstract \
  LeanQbe.T.Examples.LeanKernel.Env.{Environment,Quot,AddDecl,Inductive,InductiveNested} \
  LeanQbe.T.Examples.LeanKernel.TypeChecker.{LocalCtx,State,Recursor,Whnf,Infer,DefEq,Engine} \
  LeanQbe.T.Examples.LeanKernel.{FullKernel,FullKernelElf} \
  LeanQbe.T.Examples.LeanKernel.SingleFile.{Decode,Kernel} \
  LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGate --wfail
```

```text
0 fuzz, 0 rejects
11 files changed, 49 insertions(+), 1944 deletions(-)
  (deletes Env/Std3CleanCacheC0.lean; restores all 10 modified files)
Build completed successfully (1074 jobs).   [warm wall: 168s]
```

### (b) Dual LIFO Revert (`-R 02_std3_clean_caching.patch && -R 01_jit_hook.patch` — Pure Upstream `4.38.0`)

```bash
git clone --shared --no-checkout "$REPO" /tmp/lk_dev02_revert_02_and_01
git -C /tmp/lk_dev02_revert_02_and_01 checkout --detach 59efc5fc4
cd /tmp/lk_dev02_revert_02_and_01
git apply --check -R "$PATCH2" && git apply -R "$PATCH2"
git apply --check -R "$PATCH1" && git apply -R "$PATCH1"
# Same 18 core LeanKernel targets under scripts/build_bounded.sh -j 4 -m 24G -t 600 --wfail
# Followed by forward round-trip verification:
git apply --check "$PATCH1" && git apply "$PATCH1"
git apply --check "$PATCH2" && git apply "$PATCH2"
git status --short   # empty (0 diff vs 59efc5fc4)
```

```text
0 fuzz, 0 rejects on both -R 02 and -R 01
15 files changed, 170 insertions(+), 3335 deletions(-)
  (deletes Env/Std3CleanCacheC0.lean and TypeChecker/AccelHook.lean)
Build completed successfully (1072 jobs).   [wall: 221s]
Forward round-trip (git apply 01 && git apply 02): 0 diff (byte-for-byte identical)
```

### (c) Semantic Independence of `02` Without `01` (Strips `[DIV-ACCEL]`, Keeps All `[DIV-STD3-CACHE]`)

Applying `git apply -R --reject 01_jit_hook.patch` directly onto `59efc5fc4` cleanly reverts `TypeChecker/{AccelHook,Engine,State,Whnf}.lean` and isolates only the two documented `SingleFile/Kernel.lean` intersection points (`L974–978` + `L441–442` `lk_env_const_proof_fastpath` inside deleted `lkSfModeVSrc`, and `L1872–1874` `rcases` 25->24 branches / `L1890` `lkStd3CleanCache_fns_wf` + `lkSfRtCoreEnv_fns`) plus two adjacent context hunks (`FullKernel.lean` `#guard`s `+ 311 -> + 299`, `FullKernelElf.lean` `lkFullKernelPublicSyms`). Resolving only those hunks while retaining `Env/Std3CleanCacheC0.lean` and all `[DIV-STD3-CACHE]` wiring builds cleanly across all 19 targets (the 18 targets above plus `Env.Std3CleanCacheC0`):

```text
7 files changed, 126 insertions(+), 1401 deletions(-)
  (deletes TypeChecker/AccelHook.lean; keeps Env/Std3CleanCacheC0.lean & all [DIV-STD3-CACHE])
Build completed successfully (1074 jobs).   [wall: 251s]
```

*(All `/tmp/lk_dev02_revert_*` checkouts were removed immediately after verification; `python3 scripts/check_lk_upstream_fidelity.py --verify-revert` enforces the LIFO revert + forward round-trip mechanically on every run.)*
