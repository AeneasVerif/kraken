# Kissat Goal (3) Algorithmic Fidelity & Deviation Ledger

## Policy Header

- **Upstream Reference:** Kissat `4.0.4` (`418` live C0 functions across `41` code modules plus
  `Header`, `HeaderElab`, `Config`, `InlPolicy`, and `Full` in `LeanQbe/T/Examples/Kissat/Src/`).
- **Goal (3) Policy (2026-12-09):**
  1. It is **not required** for Goal (3) (algorithmic fidelity vs upstream Kissat `4.0.4`) to
     replicate *clear bugs* in upstream Kissat `4.0.4`.
  2. Every **intentional deviation** — whether a replicated upstream bug kept for parity/ablation, a
     local C0 bugfix to an upstream bug, a subtle C0-port / `FrameCalc` invariant guard, or a
     non-behavioral memory-layout / prefetch / verification choice — MUST have **both**:
     - An inline C0 comment at the exact site in `LeanQbe/T/Examples/Kissat/Src/*.lean` using
       `// -- suspected bug:`, `// -- local bugfix:`, or `// -- intentional deviation:` (strictly
       `<= 100` columns per line, never bare Lean `--` inside a C0 string literal); and
     - A corresponding entry in this ledger.
- **Audit Baseline & Reconciliation:**
  - Originally cataloged at `cb32c6e58` (`454` functions) and annotated in `d26c04e0a` (`51` blocks
    across `24` `Src/*.lean` files).
  - Reconciled through `FID-R69-2` (post-`43629c2d1`): `75` active annotation blocks across `27` `Src/*.lean` files
    (`14` `suspected bug`, `38` `local bugfix`, `23` `intentional deviation`), plus `1` retired
    guard documented in Section 3.
  - Key post-`d26c04e0a` movements incorporated here:
    - `5ecd798af`: deleted `17` M7 fallback functions + `19` unreachable C0 functions (`454 -> 418`
      functions); kept `KM_CORE_FID` pass-local in `Src/Definition.lean` instead of `Src/Header.lean`.
    - `93e72d18e`: added standalone `kitten_shrink_to_clausal_core` / `kitten_shuffle_clauses` in
      `Src/Kitten.lean`, inheriting upstream `C09` Sattolo derangement bias (`2` blocks).
    - `963b75c4c` (`FID-COMPACT-3a/b/c`): retired the spurious `V2 WP-7` flush guard in
      `Src/Compact.lean:kissat_compact_flush_trail` and removed binary-watch dedup from
      `Src/Collect.lean:kissat_flush_binary_watches_range` (`C40`).
    - `f16298a92`: dropped `!last_round_elim` from `Src/Eliminate.lean:kissat_eliminate_variables`
      (`C38`), keeping the real `hlen == 0ULL` completion guard.
    - `9bb01ff2a` (`KISSAT-FID-FIX-2+5`): reverted `C14/UPBUG-1` (`Src/Internal.lean`) and `D1`
      (`Src/Transitive.lean`) from Section 2 local bugfixes back to Section 1 upstream parity, and
      added fail-fast fixed-workspace `h->oom = 1ULL` (`RC-1`).
    - `5d8eb62c2` (`KISSAT-FID-FIX-8c`): updated `C02` (`Src/Congruence.lean`, annotation restored)
      and added `D6` sentinel `ucnt == 0xFFFFFFFFFFFFFFFFULL` (`Src/Substitute.lean`).
    - `7de7380f4` (`WAVE9-KISSAT-3`): added `15` non-behavioral `c0_prefetch0` hints in
      `Src/PropSearch.lean`.
    - `FID-R69-2` (`C14/UPBUG-1`): intentionally fixed upstream `classify.c:14-20`'s accidental
      `0.99%` (`99 / 10000`) `bigbig` threshold to the intended `99.0%` (`990 / 1000`) in
      `Src/Internal.lean:kissat_classify` under the 2026-12-09 Goal (3) Policy (moving `C14/UPBUG-1`
      from Section 1 to Section 2; expected `+2..+5` solves on `> 100k`-clause CNFs and
      `-124..-184 s` PAR-2, with intentional `s13_bigbig_jumpreasons` divergence vs upstream `C1`).

---

## Section 1 — Upstream Kissat `4.0.4` Bugs Currently Replicated in C0

Tag in `Src/*.lean`: `// -- suspected bug:` (`14` blocks across `8` bug IDs in `8` files).

| ID | C0 File & Lines | C0 Function | Upstream `4.0.4` Ref | Summary & Parity / Ablation Note |
| :--- | :--- | :--- | :--- | :--- |
| `C02` | `Src/Congruence.lean:1761-1762` | `kissat_congruence_forward_subsume` | `congruence.c:4373-4383` | Scans all `csz` raw literals via `repr` without skipping root-falsified literals when choosing `least_r` and probing subsuming watches (restored in `5d8eb62c2` `D5b`). |
| `C09` (def) | `Src/Definition.lean:795-796, 823-824` | `kissat_def_kitten_shrink_and_shuffle` | `kitten.c:765, 783` | `pick_random(h, k) < k` and `< ui` produce Sattolo derangement bias (`j == k` / `j == ui` impossible) instead of Fisher-Yates `[0..k]` / `[0..ui]`. |
| `C09` (kit) | `Src/Kitten.lean:1024-1025, 1049-1050` | `kitten_shuffle_clauses` | `kitten.c:765, 783` | Same Sattolo bound (`< kk`, `< ui`) in standalone Kitten shuffler added by `93e72d18e`. |
| `C11` | `Src/Factor.lean:283-284, 330-331` | `kissat_factor_scan_candidates` | `factor.c:352, 420` | Checks `(u64)cand <= init_lits` instead of `<`, failing to exclude positive literal `2 * initial_cur_vars` of the first fresh BVA variable. |
| `C28` / `UPBUG-2` | `Src/Vivify.lean:102-103` | `kissat_vivify_best_watch_slice` | `vivify.c:671-697` | Missing `break` allows later falsified literals with `lk > best_lvl` to overwrite `best_pos`; kept for C1 parity (ablation showed fixing loses `-27..-33` solves at `15s`). |
| `UPBUG-03` | `Src/Vivify.lean:262` | `kissat_vivify_commit` | `vivify.c:731-734` | Marks all `old_sz` literals `FL_ELIM_C` before committing `olen`. |
| `C32` | `Src/Vivify.lean:274-275` | `kissat_vivify_commit` | `vivify.c:744-753` | Iterates `old_sz` before writing `ar[cref + 2] = olen`, marking removed tail literals `[olen..old_sz-1]` as added. |
| `C42` / `UPBUG-01` | `Src/Walk.lean:191-192, 750-751` | `kissat_walk_fit_cbval`, `kissat_walk_run` | `walk.c:470, 743` | Initializes `tbl[1083ULL] = 1ULL` and steps by `+2` (odd indices only), matching upstream double `flipped++` and skipping `50%` of even-length unsat queues (`FID-5c` parity). |
| `UPBUG-02` / `FID-TIER2` | `Src/Tiers.lean:97-98` | `kissat_sync_tier_limits` | `internal.h:250-257` | Hardcodes `tier1[0] + tier2[1]` ignoring `h->stable` (`#if 0` upstream); kept after `EXP-1` ablation regressed `-5` solves. |
| `D1` | `Src/Transitive.lean:131-132` | `kissat_transitive_less` | `transitive.c:227-228, 251-252` | Compares `a >> 1` and `b >> 1` (`IDX(a), IDX(b)`) even though `probes` holds variable indices, aliasing pairs `(2k, 2k+1)`. Restored in `9bb01ff2a` (`RC-3`) for upstream parity (`100% LOCKSTEP` to `SOLVE_END` on `vmpc_26`). |

---

## Section 2 — Upstream Kissat `4.0.4` Bugs Fixed Locally in C0

Tag in `Src/*.lean`: `// -- local bugfix:` (`10` blocks across `8` bug IDs in `8` files).

| ID | C0 File & Lines | C0 Function | Upstream `4.0.4` Ref | Local Fix & Justification |
| :--- | :--- | :--- | :--- | :--- |
| `C14` / `UPBUG-1` | `Src/Internal.lean:342-343` | `kissat_classify` | `classify.c:14-20` | Intentionally fixes upstream's accidental `0.99%` (`num_binary * 10000 >= clauses * 99`) `bigbig` threshold to the intended `99.0%` (`bigbigfraction / 1000.0 = 990 / 1000`, `num_binary * 1000 >= clauses * 990`) under the 2026-12-09 Goal (3) Policy (`FID-R69-2`; expected `+2..+5` solves on `> 100k`-clause CNFs and `-124..-184 s` PAR-2). Tier-1 sentinel `s13_bigbig_jumpreasons` (`> 100k` clauses, `~25%` binary `< 99.0%`) intentionally diverges from buggy upstream `C1` (`bigbig = 0` vs `C1`'s `bigbig = 1`). |
| `C41` | `Src/Collect.lean:526-527, 544-545, 664-665` | `kissat_move_redundant_buffered` (x2), `kissat_sparse_collect_impl` (x1) | `collect.c:131-151` | Requires `(u64)rsns[v] == src` before moving/rewiring a clause reason so another satisfied literal in the clause cannot hijack reason ownership (required by `FrameCalc` reason-ownership invariant). |
| `C38` (`C37` / `D5`) | `Src/Eliminate.lean:980-981` | `kissat_eliminate_variables` | `eliminate.c:466, 518-544` | Uses `!hit_lim && h->res_sz <= res_lim && hlen == 0ULL` (upstream shadowed variable and freed candidate heap early; ablation `D5` timed out at `20s` on `DimacsSorterHalf_32_1`). `f16298a92` dropped `!last_round_elim` so completed 2-round passes advance `elim_bound`. |
| `C20` | `Src/Lucky.lean:199-200` | `kissat_lucky_polar` | `lucky.c:20-25, 56-61` | Scans the clause to skip any root-satisfied clause (`vl > 0`) first; upstream broke out early and missed clauses already satisfied by a literal matching the target sign. |
| `C21` | `Src/Reorder.lean:103-104` | `kissat_reorder_impl` | `reorder.c:49-55` | Scans all literals (`ci < clen`) for root satisfaction (`vals[l] > 0`) before clamping `sz <= 100`; upstream broke early at `max_size` and weighted root-satisfied long clauses. |
| `C35` (+ `P2`) | `Src/Watch.lean:538-539` | `kissat_has_ternary` | `congruence.c:784` | Selects the true minimum watch length across `(a, b, c)` (upstream compared `size_a <= size_b` twice) plus `nlits` bounds checks and `hit == 7u` distinctness (`01f30e14b`). |
| `C30` | `Src/Vivify.lean:804-805` | `kissat_vivify_clause` | `vivify.c:967-970` | Clears `PH_VIV` (`ar[cref] & (~PH_VIV)`) before returning early on `non_false == 2` to preserve `FrameCalc` non-garbage `PH_VIV` invariants (`01f30e14b`). |
| `UPBUG-3` + `C17` | `Src/Kitten.lean:780-781` | `kitten_solve` | `kitten.c:2129` | Uses `0xFFFFFFFFu` inconsistent sentinel and checks `K6H_INCONS != 0u` before clearing `K6H_FAIL_CID` (`01f30e14b`), preventing invalid indexing into `units` when inconsistent. |

**Reconciled Movements Since `cb32c6e58` (`d26c04e0a`):**
- `D1` (`Src/Transitive.lean:kissat_transitive_less`) was previously a Section 2 local bugfix (direct `a, b` comparison) and was reverted to upstream Kissat `4.0.4` behavior in `9bb01ff2a` (`RC-3`), remaining in Section 1 (`// -- suspected bug:`).
- `C14` / `UPBUG-1` (`Src/Internal.lean:kissat_classify`) was temporarily reverted to upstream's buggy `0.99%` threshold in `9bb01ff2a` (`RC-2`) for `C1` lockstep, and is now intentionally fixed to the intended `99.0%` threshold in `FID-R69-2` under the 2026-12-09 Goal (3) Policy (Section 2 `// -- local bugfix:`, with `s13_bigbig_jumpreasons` asserting `bigbig = 0` and documenting the intentional `C1` divergence).

---

## Section 3 — Subtle C0-Port Invariant Guards & Intentional Non-Behavioral Deviations

### 3A. C0-Port Invariant & `FrameCalc` Safety Guards (`28` active `// -- local bugfix:` + `1` `D6` sentinel)

Every C0 guard below prevents out-of-bounds memory access, fixed-width overflow, reason/heap corruption under `FrameCalc` weakest-precondition proofs, or infinite/stalled loops while preserving Kissat `4.0.4` behavior on valid inputs:

| File & Lines | C0 Function | Tag / ID | Invariant Guard |
| :--- | :--- | :--- | :--- |
| `Src/Backbone.lean:330` | `kissat_count_watches` | `ablate D6` | Caps huge binary/large watch scans at `wsz > 4002ULL` returning `wsz >> 1`; callers clamp `<= 2000`. |
| `Src/Collect.lean:105` | `kissat_flush_binary_watches_range` | `cyber-v2 P2 C40` | Skips keeping pre-fp large watches when literal `l` is root-fixed (`!lfix`). Updated after `963b75c4c` (`FID-COMPACT-3c`) removed binary-watch dedup. |
| `Src/Collect.lean:422` | `kissat_sparse_sweep_clause` | `ablate` | Caches `bool is_rsn = (ar[src] & PH_RSN) != 0u` before `dst` write can clobber `src` header. |
| `Src/Collect.lean:431` | `kissat_sparse_sweep_clause` | `V2 WP-7` | Retains `!is_rsn` so an inactive variable cannot drop an active reason clause. |
| `Src/Collect.lean:441` | `kissat_sparse_sweep_clause` | `V2 WP-7` | Backtracks to decision level `0` before returning `0xFFFFFFFEULL` UNSAT. |
| `Src/Compact.lean:392` | `kissat_compact_variables` | `ablate exit_139` | Guards `vp != 0`, `lvl[ov] > 0`, `rv != 0xFFFFFFFFu`, mapped reason bounds. |
| `Src/Compact.lean:582` | `kissat_compact_heap` | `V2 WP-7` | Clamps `old_hlen <= h->max_vars` for `FrameCalc` heap bounds. |
| `Src/Congruence.lean:1433` | `kissat_congruence_worklist_merge` | `cyber-v2 P1 C43` | Re-links colliding hash-bucket nodes when `nlit != plit`. |
| `Src/Congruence.lean:1666` | `kissat_congruence_forward_subsume` | `cyber-v2 P0 C01` | Uses `tmp_off = ncand` (`<< 1` overflowed `4 * ncand` scratch buffer). |
| `Src/Congruence.lean:2270` | `kissat_cong_save_clear_bins` | `V2 WP-6` | Guards `h->wlen = (h->wcap > 0ULL) ? 1ULL : 0ULL` after clearing `wvec`. |
| `Src/Congruence.lean:2456` | `kissat_congruence` | `V2 WP-6` | Uses `h->max_vars << 1` capacity check because `work_stk1` holds `2 * max_vars` `u32`s (`<< 2` caused OOB write). |
| `Src/Definition.lean:941` | `kissat_def_kitten_extract_and_solve` | `cyber-v2 P1 C07+C08` | Returns `2ULL` on trivial core (`trivial_eid != 0xFFFFFFFFu`) to skip shrink/shuffle. |
| `Src/Dense.lean:164` | `kissat_resume_sparse_mode` | `ablate D3 + P1-11` | Skips post-BVE binary sort and sets `inconsistent` cleanly on UNSAT. Note: `Dense.lean:77-78` binary dedup matches `dense.c:107` -> `watch.c:110-141` (`338a71c50`). |
| `Src/Eliminate.lean:1015` | `kissat_eliminate` | `cyber-v2 P1 C36` | Returns early when `!initial && !kissat_has_elim_candidates(h)` before backtracking or bumping limits. |
| `Src/Factor.lean:869` | `kissat_factor_try_literal` | `cyber-v2 P0 C12` | Clears `counted[best_lit] = (u8)0` before breaking on `cur_qn < 2u`. |
| `Src/Float64.lean:195` | `f64u_mul` | `R4 P1-15` | Normalizes subnormal product instead of underflow exponent wrap. |
| `Src/Float64.lean:263` | `f64u_div` | `R4 P1-16` | Handles subnormal divisor exponent sign cleanly (`ean = ean + sh`). |
| `Src/Forward.lean:211-212` | `kissat_forward_scan_literal` | `c0_fix_all C0-C.1` | Records strengthener `cand` without breaking so a later subsuming clause in the watch slice can still return `0xFFFFFFFEu`. |
| `Src/Gates.lean:278` | `kissat_find_and_gate` | `V2 WP-3` | Validates `(u64)l < 2ULL * (u64)cv` on all literals before calling `bve_elim_clause`. |
| `Src/Kitten.lean:703` | `kitten_save_core_to_top` | `cyber-v2 P2 C18` | Sets `K6_CL_CORE` only when buffer room exists to copy the clause. |
| `Src/Minimize.lean:317` | `kissat_shrink_block` | `R4 P1-3` | Guards `h->search_ticks` increment on `h->probing == 0ULL`. |
| `Src/Reduce.lean:289` | `kissat_reduce_purge` | `ablate P0-2` | Protects tier-1 clauses with `(hdr & PH_GLUE_MASK) <= t1` with `freed == 0` fallback. |
| `Src/Substitute.lean:155` | `kissat_substitute_eliminate_vars` | `D6` (`5d8eb62c2`) | `// -- intentional deviation:` sentinel `ucnt == 0xFFFFFFFFFFFFFFFFULL` defers weakening equivalence binaries and `FL_SUBST` deactivation until after `kissat_substitute_clauses` without altering the C0 ABI. |
| `Src/Substitute.lean:216` | `kissat_substitute_binaries` | `V2 WP-1` | Bounds `shrink_stk` capacity at `ucap = h->max_vars` `u32`s (`<< 1` caused OOB write). |
| `Src/Substitute.lean:463` | `kissat_substitute` | `ablate` | Resets `h->propagated = 0ULL` after rewatching stripped unit clauses. |
| `Src/Sweep.lean:61` | `kissat_sweep_apply_core` | `V2 WP-2` | Bounds `cid < nc` (`nc = k[K6H_NC]`) because learned clauses during Kitten solving exceed original `nc`. |
| `Src/Sweep.lean:631` | `kissat_sweep_substitute_literal` | `cyber-v2 P2 C22a` | Validates literal bounds `< nlits` and unassigned `l, rl` on entry. |
| `Src/Sweep.lean:711` | `kissat_sweep_substitute_literal` | `V2 WP-4` | Reloads `off = (u64)wvec[(u64)l << 1]` after `push_watch` defrag before compacting tail. |
| `Src/Tiers.lean:257` | `kissat_decision_rate_update` | `ablate P0-6` | Updates `dr_prev` immediately on switch (`cur_sw != last_sw`) instead of returning early. |

**Retired Invariant Guard:**
- **`V2 WP-7` (`Src/Compact.lean:67-74`, `kissat_compact_flush_trail`):** `cb32c6e58` / `d26c04e0a` forced a trail flush on any `cur_level > 0 || inconsistent != 0 || trail_end > 0`. Commit `963b75c4c` (`FID-COMPACT-3a`) retired the positive-level trigger back to `h->inconsistent != 0ULL || h->unflushed > 0ULL || h->propagated < h->trail_end || (h->cur_level == 0ULL && h->trail_end > 0ULL)`, preserving positive-level decision trails as in upstream `reduce.c:176` / `trail.c:47-62`.

### 3B. Non-Behavioral Layout, Prefetch, Memory-Model & ABI Additions (`22` `// -- intentional deviation:` blocks)

These intentional deviations add no CDCL search divergence and reflect LeanQbe's deterministic native verification target:

1. **Propagate Cache-Prefetch Hints (`WAVE9-KISSAT-3`, `15` blocks):**
   - `Src/PropSearch.lean`: `5` `c0_prefetch0` hints (watch slice, binary unit watch, next-clause lookahead, binary/large unit watch, delayed-watch next entry) in each of the 3 propagation functions:
     - `kissat_propagate_ignore_hot` (`lines 183, 240, 252, 363, 422`)
     - `kissat_search_propagate` (`lines 542, 597, 609, 710, 769`)
     - `kissat_propagate_beyond_conflicts` (`lines 909, 960, 972, 1078, 1137`)
   - Lowered to architecture `.prefetch` instructions / no-ops in NvKit (`5ecd798af`); pure microarchitectural latency hiding (`100/100 suite_107` bit-exact lockstep).

2. **Pass-Local Macro Placement after M7 Removal (`5ecd798af`, `2` blocks):**
   - `Src/Definition.lean:41-42` and `Src/Header.lean:421-422`: `KM_CORE_FID` (`0x80000000u`) remains pass-local inside `Src/Definition.lean` instead of being moved into `kissat_internal.h` (`Src/Header.lean`) after `KM_CORE_M7` fallback deletion, avoiding unnecessary AST perturbations across unrelated modules.

3. **Fixed-Workspace Deterministic Memory Model & SAT Model Guard (`5` blocks):**
   - `Src/Header.lean:174-175` and `Src/Internal.lean:299`: `FullM6Hdr` (`3456 B`) prepends `2304 B` `M6HdrExt` before `FullHdr` (`1152 B`) at negative offset `(h - M6_EXT_BYTES)`, replacing C `malloc` / `realloc` / `calloc` inside verified C0 code.
   - `Src/Search.lean:207`: `kissat_solve_bytes_seeded` aligns caller `work_ptr` to 8 bytes and reserves `M6_HDR_TOTAL_BYTES` inside the pre-allocated workspace.
   - `Src/Internal.lean:278` (`9bb01ff2a` `RC-1`): `kissat_init_state_impl` fails fast with `h->oom = 1ULL; return false;` when `rem >= 8192ULL` cannot fit required dynamic extension/scratch tables (paired with `30ae2cd1a` `Dense`/`Congruence` OOM propagation and host adaptive sizing in `bench/kissat/work_sizing.h`: `16 MiB` min, `K=64x` CNF heuristic, `512 MiB` default, `4x` OOM retry growth, `MADV_NOHUGEPAGE` under `64 MiB`).
   - `Src/Search.lean:232`: `kissat_solve_bytes_seeded` runs mandatory `kissat_check_model` on SAT results unless `(seed >> 63) != 0ULL` (benchmark / ablation opt-out).

### 3C. Post-`cb32c6e58` Parity Convergence Reference

Between `cb32c6e58` and base commit `43629c2d1`, the following parity fixes aligned C0 directly with upstream Kissat `4.0.4` (so they no longer represent deviations):
- `5ecd798af`: deleted 17 M7 fallback + 19 dead functions (`454 -> 418` live functions).
- `f16298a92`, `963b75c4c`: `Eliminate`, `Factor`, `Sweep`, `Search`, `Walk` (`rephase` flush), `Compact`, `Collect` (`FID-COMPACT-3a/b/c`).
- `54e88d92f` (`R1-R5`), `338a71c50` (`Forward` `occ_cnt` cache), `9bb01ff2a` (`RC-1..5`), `dfe0612e7` (`D8`), `19e17f924` (`D1+D2`), `aa3406b4a` (`D3+D4`), `5d8eb62c2` (`D5+D6`), `cb64b38bd` (`D7` embedded-Kitten core extractor).

---

## Maintenance Checklist for Future Kissat PRs

1. **Inline Annotation Syntax & Width:**
   - Use ONLY `// -- suspected bug:`, `// -- local bugfix:`, or `// -- intentional deviation:` inside `kissat_c0! mod "..."` blocks.
   - Never write bare Lean `--` inside a C0 string literal (it tokenizes as C decrement `--`).
   - Keep every line in `LeanQbe/T/Examples/Kissat/Src/*.lean` strictly `<= 100` columns and free of trailing whitespace.
2. **Verify Zero Code/AST Perturbation on Doc-Only PRs:**
   - Check `git diff -- LeanQbe/T/Examples/Kissat/Src/` contains only added/edited `//` comment lines.
   - Confirm `python3 -B bench/kissat/extract_c0_direct.py` emits the exact same non-empty lines (`418` functions in `Src.Full.kissatFns`).
3. **Keep Ledger Synchronized:**
   - Every new `// -- ...` comment, bugfix-to-parity flip (like `C14` / `D1`), retired guard (like `V2 WP-7`), or new `Src/` module requires updating both the inline comment and this file (`docs/kissat_deviation_ledger.md`).
4. **Verification Gates & Commit Hygiene:**
   - Build modified `Src.*` (and downstream `Proofs.*` if code changed) with `./scripts/build_bounded.sh -j 4 -m 18G -t 1500 --wfail ...`.
   - Stop Beam daemon (`scripts/beam_bounded.sh stop || true`) before heavy builds/audits.
   - Run `python3 -B scripts/sync_hubs.py --strict --check` and `python3 -B scripts/check_firewall.py --require-isa --data-proof --purity-ref --modsys`.
   - Run `bash scripts/preflight.sh $(git merge-base HEAD andreser/experimental/lqbewip)` (keep `docs/kissat_deviation_ledger.md < 100 KiB` and never include `#[0-9]+` in commit messages).
