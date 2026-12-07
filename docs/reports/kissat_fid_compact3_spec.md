# `FID-COMPACT-3`: Kissat 4.0.4 Lockstep State-Diff Census & Verified Patch Specification (`KIS-2`)

- **Base Snapshot:** `6f898710a` (`refs/leanqbe/warm-base`, post-`P2` `9791bdccb` `Reduce+Collect`)
- **Upstream Reference:** Kissat 4.0.4 (`collect.c:16-101, 608-631`, `compact.c:135-160, 320-376`, `reduce.c:153-198`, `shrink.c:360-395`, `proplit.h:182-197`)
- **Diagnostic Harness:** [kissat_lockstep_diff.py](../../scripts/perf/kissat_lockstep_diff.py) + [test_kissat_lockstep_diff.py](../../scripts/perf/test_kissat_lockstep_diff.py)

---

## 1. Executive Summary & Empirical Lockstep Impact

Using [kissat_lockstep_diff.py](../../scripts/perf/kissat_lockstep_diff.py) to stream-compare symmetric CDCL search events and 8 canonical 64-bit state hashes (`h_wsize`, `h_binw`, `h_lgw`, `h_queue`, `h_heap`, `h_trail`, `h_phases`, `h_arena`) between C0-direct Kissat (`Src.Full.kissatFns`) and upstream Kissat 4.0.4 across all 107 DevRez CNFs (`106` deduplicated; `up_ph11.cnf` ≡ `up_hard.cnf`), we pinpointed **every remaining non-lockstep CNF** to its exact first diverging event and element-level state difference.

Compacting reductions (`kissat_reduce` with `do_compact == true`) suffered from **three distinct C0 fidelity bugs (`FID-COMPACT-3a`, `FID-COMPACT-3b`, `FID-COMPACT-3c`)** in [Compact.lean](../../LeanQbe/T/Examples/Kissat/Src/Compact.lean) and [Collect.lean](../../LeanQbe/T/Examples/Kissat/Src/Collect.lean). Applying the minimal `FID-COMPACT-3` C0 patch in `/tmp/kis2_diff/` eliminates **100% of compacting-reduce divergences (`0 / 106` remaining)**:

| Configuration | Suite | Common Solved | Exact Lockstep (`st+cfl+ticks`) | Ticks Lockstep (`st+ticks`) | Verdict Disagreements | SAT Model Verify | Unclamped W-GM | 20ms-Clamped W-GM | W-AM |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **Baseline (`6f898710a`)** | 107-CNF (`106` dedup) | `99 / 106` | `83 / 99` | `85 / 99` | `0` | `100%` | `0.7719x` | `0.9200x` | `0.7660x` |
| **`+ FID-COMPACT-3` (`Compact` + `Collect` only)** | 107-CNF (`106` dedup) | **`100 / 106`** | **`88 / 100`** | **`90 / 100`** | **`0`** | **`100%`** | **`0.7682x`** | **`0.9345x`** | `1.1081x`* |
| **`+ FID-COMPACT-3 + FID-ELIM-LIMIT + FID-FINAL-CONFL`** | 107-CNF (`106` dedup) | **`100 / 106`** | **`95 / 100`** | **`95 / 100`** | **`0`** | **`100%`** | **`0.7845x`** | **`0.9378x`** | **`0.8301x`** |
| **Baseline (`6f898710a`)** | 40-Canary | `39 / 40` | `31 / 39` | `33 / 39` | `0` | `100%` | `0.8109x` | `0.9153x` | `0.9602x` |
| **`+ FID-COMPACT-3` (`Compact` + `Collect` only)** | 40-Canary | `39 / 40` | **`35 / 39`** | **`37 / 39`** | **`0`** | **`100%`** | **`0.7453x`** | **`0.8471x`** | **`0.9413x`** |

*\*Note on W-AM in `FID-COMPACT-3`-only row: fixing `FID-COMPACT-3` unlocks `hard_r3sat_320_1360_s14.cnf` from `TIMEOUT` (`>30 s`, excluded from the `99` common-solved baseline) to `SAT` (`99 → 100` common solved); once combined with `FID-ELIM-LIMIT`, `s14` also hits exact `367,369`-conflict lockstep and overall 100-CNF W-AM drops to **`0.8301x` (`62.30 s` vs `75.05 s` C1)**.*

---

## 2. Complete 18-CNF First-Divergence Census at `6f898710a`

Out of `106` deduplicated CNFs at `6f898710a`, `83` are already in exact `(status, conflicts, search_ticks)` lockstep and `5` (`hard_r3sat_{290_1240_s09, 300_1280_s11, 310_1320_s12, 310_1325_s13, 320_1365_s15}`) time out at `30 s` on both solvers. The table below records the **exact first divergence** pinpointed by `kissat_lockstep_diff.py` across all **18** remaining CNFs:

| # | CNF | First Div `seq` | Event (`C1` / `C0`) | `conflicts` | `search_ticks` | Primary Root-Cause ID | Exact Element-Level First Divergence (`C1` vs `C0`) |
|---:|---|---:|---|---:|---:|---|---|
| 1 | `up_prime65537.cnf` | `4060` | `REDUCE_END` / `REDUCE_END` | `1000` | `1,139,010` | **`FID-COMPACT-3a`** | `lvl`: `3` vs `0`; `trl`: `85` vs `0`; `unass`: `504` vs `589` |
| 2 | `can_c02_miter_mul5.cnf` | `3367` | `REDUCE_END` / `REDUCE_END` | `1000` | `480,089` | **`FID-COMPACT-3a`** | `lvl`: `4` vs `0`; `trl`: `88` vs `0`; `unass`: `124` vs `212` |
| 3 | `can_c05_bve_vivify_2600.cnf` | `2664` | `REDUCE_END` / `REDUCE_END` | `1000` | `272,974` | **`FID-COMPACT-3a` + `3b`** (+ `SHRINK-ORD`) | `lvl`: `9` vs `0`, `trl`: `21` vs `0`; after `3a`: `q_srch`: `46` (`st=124`) vs `75` (`st=120`) |
| 4 | `can_c05_bve_vivify_3200.cnf` | `2246` | `REDUCE_END` / `REDUCE_END` | `1000` | `312,585` | **`FID-COMPACT-3a`** | `lvl`: `5` vs `0`; `trl`: `22` vs `0`; `unass`: `129` vs `151` |
| 5 | `can_c01_php_10_9.cnf` | `68498` | `REDUCE_END` / `REDUCE_END` | `26,787` | `13,444,791` | **`FID-COMPACT-3a`** | `lvl`: `7` vs `0`; `trl`: `44` vs `0`; `unass`: `53` vs `97` |
| 6 | `can_c01_php_11_10.cnf` | `79843` | `REDUCE_END` / `REDUCE_END` | `30,251` | `16,967,730` | **`FID-COMPACT-3a`** (+ `ELIM`) | `lvl`: `12` vs `0`; `trl`: `90` vs `0`; `unass`: `43` vs `133` |
| 7 | `can_c01_php_12_11.cnf` | `90641` | `REDUCE_END` / `REDUCE_END` | `26,791` | `14,385,783` | **`FID-COMPACT-3a` + `3b`** (+ `ELIM-LIM`) | `lvl`: `25` vs `0`, `trl`: `135` vs `0`; after `3a`: `q_srch`: `69` (`st=142`) vs `80` (`st=132`) |
| 8 | `up_tph6.cnf` | `82552` | `REDUCE_END` / `REDUCE_END` | `26,788` | `19,965,670` | **`FID-COMPACT-3a`** (+ `PROBE-BVA`) | `lvl`: `10` vs `0`; `trl`: `37` vs `0`; `unass`: `68` vs `105` |
| 9 | `up_prime4294967297.cnf` | `34175` | `REDUCE_END` / `REDUCE_END` | `11,836` | `28,383,025` | **`FID-COMPACT-3a` + `3c`** (+ `PROBE-BVA`) | `lvl`: `11` vs `0`, `trl`: `360` vs `0`; after `3a`, at cfl `17,312`: `bin`: `674` vs `673` (`watches[2][20] = B:9` dropped) |
| 10 | `hard_r3sat_250_1070_s01.cnf` | `113602` | `DECIDE_END` / `ELIM_BEGIN` | `42,404` | `48,428,654` | `FID-ELIM-LIMIT` | `elim_lim`: `42,479` vs `42,403` (all watches/queue/heap identical at `seq-1`) |
| 11 | `hard_r3sat_270_1155_s05.cnf` | `113466` | `DECIDE_END` / `ELIM_BEGIN` | `41,826` | `48,198,185` | `FID-ELIM-LIMIT` | `elim_lim`: `41,881` vs `41,825` (all watches/queue/heap identical at `seq-1`) |
| 12 | `hard_r3sat_280_1195_s07.cnf` | `122732` | `DECIDE_END` / `ELIM_BEGIN` | `41,570` | `46,887,868` | `FID-ELIM-LIMIT` | `elim_lim`: `41,614` vs `41,570` (all watches/queue/heap identical at `seq-1`) |
| 13 | `hard_r3sat_290_1235_s08.cnf` | `121143` | `DECIDE_END` / `ELIM_BEGIN` | `41,328` | `49,583,234` | `FID-ELIM-LIMIT` | `elim_lim`: `41,358` vs `41,328` (all watches/queue/heap identical at `seq-1`) |
| 14 | `hard_r3sat_320_1360_s14.cnf` | `117849` | `DECIDE_END` / `ELIM_BEGIN` | `40,623` | `49,055,529` | `FID-ELIM-LIMIT` | `elim_lim`: `40,744` vs `40,622` (locks in at `367,369` cfl / `654,817,020` ticks!) |
| 15 | `can_c01_php_10_9_shuf.cnf` | `136639` | `DECIDE_END` / `ELIM_BEGIN` | `56,056` | `30,278,877` | `FID-ELIM-LIMIT` (+ `OTFS-BUMP`) | `elim_lim`: `56,279` vs `56,056`; post-`ELIM-LIMIT`, minor heap tie at cfl `63,332` |
| 16 | `up_hard.cnf` | `147233` | `DECIDE_END` / `ELIM_BEGIN` | `52,086` | `31,551,329` | `FID-ELIM-LIMIT` (+ `ELIM-BVE`) | `elim_lim`: `52,253` vs `52,086`; post-`ELIM-LIMIT`, `ELIM_END` at cfl `108,686` |
| 17 | `can_c11_bva_pure_kcnf_5k.cnf` | `5331` | `SOLVE_END` / `SOLVE_END` | `112` / `111` | `11,847` | `FID-FINAL-CONFL` | `100%` ticks-lockstep (`11,847 == 11,847`); final root UNSAT conflict not counted |
| 18 | `can_c11_compact_multisat.cnf` | `253` | `SOLVE_END` / `SOLVE_END` | `24` / `23` | `1,616` | `FID-FINAL-CONFL` | `100%` ticks-lockstep (`1,616 == 1,616`); final root UNSAT conflict not counted |

---

## 3. Root-Cause Anatomy of `FID-COMPACT-3`

### 3.1 `FID-COMPACT-3a` — Spurious Root Backtrack in `kissat_compact_flush_trail` (`Src/Compact.lean:69-76`)

In upstream Kissat 4.0.4 (`reduce.c:176` → `trail.c:47-62` → `collect.c:608-631` → `compact.c:320-376`), a compacting reduction **never** backtracks to decision level `0` unless `solver->unflushed > 0`:
- `kissat_flush_and_mark_reason_clauses` (`trail.c:53-59`) only calls `kissat_backtrack_propagate_and_flush_trail` when `solver->unflushed != 0`; otherwise it marks active positive-level reason clauses (`kissat_mark_reason_clauses`) and keeps `solver->level > 0`.
- `kissat_finalize_compacting` (`compact.c:347, 367`) remaps the active positive-level trail (`compact_trail`), binary/large reasons, and decision frames (`compact_frames`) in place, and `rewatch_clauses` (`collect.c:627`) sorts watched literals using the live `solver->level > 0` assignments.

In [Compact.lean](../../LeanQbe/T/Examples/Kissat/Src/Compact.lean#L69-L76), `kissat_compact_flush_trail` instead checked:
```c
if (h->cur_level > 0ULL || h->inconsistent != 0ULL || h->unflushed > 0ULL ||
    h->propagated < h->trail_end || h->trail_end > 0ULL) {
  return kissat_flush_trail(h);
}
```
Even though `Compact.lean` **already implements** positive-level reason marking (`:698`), arena reason remapping (`:340-375`), binary reason remapping (`:460-470`), and `trail`/`frame_dec` remapping (`:508-527`), the `h->cur_level > 0ULL || ... || h->trail_end > 0ULL` guard unconditionally invoked `kissat_flush_trail(h)` → `kissat_backtrack(h, 0ULL)`. That wiped the entire active trail (`cur_level → 0`, `trail_end → 0`), saved target/best phases prematurely, pushed all assigned variables back onto the VSIDS heap/VMTF queue, and rewatched the compacted arena at level `0` instead of `cur_level > 0`.

### 3.2 `FID-COMPACT-3b` — Sequential In-Place `queue.search.idx` Chaining in `compact_queue` (`Src/Compact.lean:531, 568-573`)

After fixing `FID-COMPACT-3a`, `kissat_lockstep_diff.py` caught a subtle second divergence at `COMPACTING_REDUCE_END` on `can_c05_bve_vivify_2600.cnf` (`cfl=1000`: `q_srch` `46` vs `75` while all `132` queue entries matched!) and `can_c01_php_12_11.cnf` (`cfl=26791`: `q_srch` `69` vs `80` while all `165` queue entries matched!).

Upstream `compact.c:135-151` (`compact_queue`) updates `solver->queue.search.idx` **in place during the forward `first → next` walk**:
```c
for (unsigned idx; !DISCONNECTED (idx = *p); p = &l->next) {
  const unsigned midx = map_idx (solver, idx);
  l = links + idx;
  l->prev = prev;
  l->stamp = ++solver->queue.stamp;
  if (idx == solver->queue.search.idx) {
    solver->queue.search.idx = midx;
    solver->queue.search.stamp = l->stamp;
  }
  *p = prev = midx;
}
```
Because `midx <= idx`, whenever `midx < idx` **and** old variable `midx` happens to sit **later** in the VMTF queue (meaning old variable `midx` is currently assigned, since every variable after `search.idx` is assigned by the VMTF invariant), the loop subsequently visits `idx == midx` and advances `solver->queue.search.idx` a second time (`104 → 75 → 46` on `bve_vivify_2600`). When `75`/`46` is later bumped while assigned (`kissat_move_to_front`), `v == h->q_search_idx` fires on `46` in upstream vs `75` in C0.

Computing `qsi_new` at the start of `kissat_compact_variables` via the exact forward `h->q_first → qn` walk (before `qn` is modified) reproduces `compact.c:140-150` bit-for-bit with **zero changes** to `compactQueueSpec` or `compactVarsSpec`'s array footprints. Adding `(ss > cs || (ss == cs && sv < cv))` in `kissat_compact_queue_sift` also makes heapsort deterministic on unbumped BVA fresh variables (`qs == 0`, prepended at `q_first` in descending `fv` order by `kissat_init_fresh_variable`).

### 3.3 `FID-COMPACT-3c` — Spurious Binary-Watch Deduplication in `kissat_flush_binary_watches_range` (`Src/Collect.lean:61-123`)

On `up_prime4294967297.cnf` at `cfl=17,312` (`seq=49400`), `kissat_lockstep_diff.py` pinpointed `bin: 674 != 673` (`watches[2][20] = "B:9"` present twice in upstream `C1`, deduplicated to once in `C0`).

Upstream Kissat only deduplicates binary watches in `watch.c:110-141` (`kissat_flush_large_watches`, mirrored by `Collect.lean:kissat_flush_large_watches_dedup` during dense/simplifier transitions). Upstream `collect.c:16-101` (`flush_watched_clauses_by_literal`, mirrored by `Collect.lean:kissat_flush_binary_watches_range` during `kissat_sparse_collect`) **never** deduplicates binary watches. Removing the `seen[ot] == (u32)l` deduplication from `kissat_flush_binary_watches_range` aligns both `h->num_binary` and watch-list lengths/ticks with upstream `collect.c:36-60`.

---

## 4. Ready-to-Apply Verified C0 Patch (`Src/Compact.lean` & `Src/Collect.lean`)

> [!NOTE]
> [Reduce.lean](../../LeanQbe/T/Examples/Kissat/Src/Reduce.lean) requires **zero** further edits beyond `9791bdccb` (`if (force || do_compact || rc > 0ULL)`). All `FID-COMPACT-3` source edits are confined to `Src/Compact.lean` and `Src/Collect.lean`.

### 4.1 Unified Diff for `LeanQbe/T/Examples/Kissat/Src/Compact.lean`

```diff
--- a/LeanQbe/T/Examples/Kissat/Src/Compact.lean
+++ b/LeanQbe/T/Examples/Kissat/Src/Compact.lean
@@ -67,9 +67,9 @@ bool kissat_compacting(FullHdr *h) {
 }

 u64 kissat_compact_flush_trail(FullHdr *h) {
-  // -- local bugfix: (V2 WP-7) flush whenever cur_level/inconsistent/trail_end non-zero.
-  if (h->cur_level > 0ULL || h->inconsistent != 0ULL || h->unflushed > 0ULL ||
-      h->propagated < h->trail_end || h->trail_end > 0ULL) {
+  if (h->inconsistent != 0ULL || h->unflushed > 0ULL ||
+      h->propagated < h->trail_end ||
+      (h->cur_level == 0ULL && h->trail_end > 0ULL)) {
     return kissat_flush_trail(h);
   }
   return 1ULL;
@@ -414,6 +414,22 @@ void kissat_compact_variables(FullHdr *h, u64 old_cv, u64 ncv) {
   u32 *ps = (u32 *)h->pos;
   u32 *map = (u32 *)h->work_stk1;
   u32 *inv = (u32 *)h->work_stk2;
+  u64 qsi_new = 0xFFFFFFFFULL;
+  if (h->q_search_idx < old_cv) {
+    u64 srch = h->q_search_idx;
+    u64 qcur = h->q_first;
+    u64 qst = 0ULL;
+    while (qcur < old_cv && qst < old_cv) {
+      u32 mv_q = map[qcur];
+      if (mv_q != 0xFFFFFFFFu && qcur == srch) {
+        srch = (u64)mv_q;
+        qsi_new = srch;
+      }
+      qcur = (u64)qn[qcur];
+      qst = qst + 1ULL;
+    }
+    if (qsi_new == 0xFFFFFFFFULL) { qsi_new = (u64)map[h->q_search_idx]; }
+  }
   u64 mf_nv = 0xFFFFFFFFFFFFFFFFULL;
   i8 mf_val = (i8)0;
   u64 nv = 0ULL;
@@ -528,7 +544,7 @@ void kissat_compact_variables(FullHdr *h, u64 old_cv, u64 ncv) {
     h->trail_end = 0ULL;
     h->propagated = 0ULL;
   }
-  h->q_search_idx = (h->q_search_idx < old_cv) ? (u64)map[h->q_search_idx] : 0xFFFFFFFFULL;
+  h->q_search_idx = qsi_new;
   h->unflushed = 0ULL;
   h->confl_ref = 0xFFFFFFFFULL;
   h->confl_type = 0ULL;
@@ -568,10 +584,11 @@ void kissat_compact_queue_sift(u32 *qs, u32 *ws, u64 start, u64 n) {
     if (ch + 1ULL < n) {
       u32 sv = ws[ch + 1ULL];
       u32 ss = qs[sv];
-      if (ss > cs) { ch = ch + 1ULL; cv = sv; cs = ss; }
+      if (ss > cs || (ss == cs && sv < cv)) { ch = ch + 1ULL; cv = sv; cs = ss; }
     }
     u32 rv = ws[root];
-    if (qs[rv] >= cs) { break; }
+    u32 rs = qs[rv];
+    if (rs > cs || (rs == cs && rv <= cv)) { break; }
     ws[root] = cv;
     ws[ch] = rv;
     root = ch;
```

### 4.2 Unified Diff for `LeanQbe/T/Examples/Kissat/Src/Collect.lean`

```diff
--- a/LeanQbe/T/Examples/Kissat/Src/Collect.lean
+++ b/LeanQbe/T/Examples/Kissat/Src/Collect.lean
@@ -63,11 +63,8 @@ void kissat_flush_binary_watches_range(FullHdr *h, u64 keep_large_before) {
   i8 *vals = (i8 *)h->values;
   u32 *lvl = (u32 *)h->level;
   u32 *wvec = (u32 *)h->watch_vec;
   u32 *wstk = (u32 *)h->watch_stk;
-  u32 *seen = (u32 *)h->wsort;
   bool prop_done = (h->propagated >= h->trail_end);
-  u64 s0 = 0ULL;
-  while (s0 < nlits) { seen[s0] = 0xFFFFFFFFu; s0 = s0 + 1ULL; }
   u64 l = 0ULL;
   while (l < nlits) {
     u64 off = (u64)wvec[l << 1];
@@ -89,14 +86,8 @@ void kissat_flush_binary_watches_range(FullHdr *h, u64 keep_large_before) {
           if ((u64)l < (u64)ot && h->num_binary > 0ULL) {
             h->num_binary = h->num_binary - 1ULL;
           }
-        } else if (!lfix) {
-          if ((u64)ot < nlits && seen[ot] == (u32)l) {
-            if ((u64)l < (u64)ot && h->num_binary > 0ULL) {
-              h->num_binary = h->num_binary - 1ULL;
-            }
-          } else {
-            if ((u64)ot < nlits) { seen[ot] = (u32)l; }
-            wstk[q] = w0; q = q + 1ULL;
-          }
+        } else {
+          wstk[q] = w0; q = q + 1ULL;
         }
         p = p + 1ULL;
       } else {
```

### 4.3 Companion Micro-Fixes Documented for Wave-2 (`Analyze.lean`, `PropSearch.lean`, `Eliminate.lean`)

1. **`FID-SHRINK-ORDER` (`Src/Analyze.lean:212-220, 253-261`)**: Flip `ti` scan in `kissat_restore_bump_analyzed_mode` and `kissat_analyze_reason_side_literals` from `0 ..< tlen` to `tlen - 1` down to `0` (`u64 ti = tlen; while (ti > 0ULL) { ti = ti - 1ULL; ... }`), matching `shrink.c:375` (`while (end_block != begin_lits)`). Fixes VSIDS heap tie-break order on `can_c05_bve_vivify_2600.cnf` at `cfl=1711`.
2. **`FID-FINAL-CONFL` (`Src/Analyze.lean:175, 323, 331` + `Src/PropSearch.lean:814`)**: Guard `if (h->probing == 0ULL) { h->conflicts = h->conflicts + 1ULL; }` before `return 20ULL;` on root-level UNSAT conflict exits, matching `proplit.h:187` (`INC(conflicts)`). Converts `can_c11_bva_pure_kcnf_5k.cnf` (`112 == 112`) and `can_c11_compact_multisat.cnf` (`24 == 24`) from ticks-only lockstep to exact lockstep.
3. **`FID-ELIM-LIMIT` (`Src/Eliminate.lean:974-1006`, owned by `perf-kissat-outlier-fidelity-fixes`)**: Compute `h->elim_limit = h->conflicts + kissat_scale_delta(h, nloge)` **after** `kissat_eliminate_variables` + `kissat_classify` (`eliminate.c:599-600`) rather than before. Unlocks exact lockstep on `hard_r3sat_{250_1070_s01, 270_1155_s05, 280_1195_s07, 290_1235_s08, 320_1360_s14}`.

---

## 5. Specification & FrameCalc WP Proof-Obligation Impact (`<= std3`)

Every spec and proof obligation was audited directly against `LeanQbe/T/Examples/Kissat/{Spec,Proofs}/{Compact,Collect}/*`:

| File | Spec Change? | Est. Proof Delta | Exact Obligation Details |
|---|:---:|---:|---|
| [Spec/Compact/kissat_compact.lean](../../LeanQbe/T/Examples/Kissat/Spec/Compact/kissat_compact.lean) | **None (`0` LOC)** | `0` LOC | Top-level `compactSpec` already allows `h'.cur_level.toNat ≤ h.cur_level.toNat` (`:52`)! Zero caller impact in `Reduce` or `Search`. |
| [Spec/Collect/kissat_flush_binary_watches_range.lean](../../LeanQbe/T/Examples/Kissat/Spec/Collect/kissat_flush_binary_watches_range.lean) | **None (`0` LOC)** | `0` LOC | `flushBinaryWatchesRangeSpec` does not require binary-watch deduplication (`wsort` remains in `collectFlushArrs` for `kissat_defrag_vectors_impl`). |
| [Proofs/Collect/kissat_flush_binary_watches_range.lean](../../LeanQbe/T/Examples/Kissat/Proofs/Collect/kissat_flush_binary_watches_range.lean) | — | **`~ -120` LOC** | Delete `flush_range_s0_wp` (`seen` init loop) and the `seen[ot] == l` branch; `else` branch directly steps `wstk[q] = w0; q = q + 1`. |
| [Spec/Compact/kissat_compact_variables.lean](../../LeanQbe/T/Examples/Kissat/Spec/Compact/kissat_compact_variables.lean) | **None (`0` LOC)** | `0` LOC | `qsi'` is already universally quantified (`∀ tgt_asg bst_asg n_unass qsi'`) AND positive-level `0 < h.cur_level.toNat` postconditions (`:74-86`) are **already proved**! |
| [Proofs/Compact/kissat_compact_variables.lean](../../LeanQbe/T/Examples/Kissat/Proofs/Compact/kissat_compact_variables.lean) | — | `~ +35` LOC | Add read-only `vars_qsi_loop_wp` before `vars_mf_loop_wp` (`q_next` and `work_stk1` are already in `compactVarsArrs` with `hL.q_next`, `hL.work_stk1`), passing `qsi_new` to `vars_post_cl_wp` (`:1582-1592` shrinks to `rfl`). |
| [Proofs/Compact/kissat_compact_queue_sift.lean](../../LeanQbe/T/Examples/Kissat/Proofs/Compact/kissat_compact_queue_sift.lean) | **None (`0` LOC)** | `~ +12` LOC | `SiftQSt` (`:32-39`) only tracks `wsL` length and element membership `hlo`, independent of the tie-breaker `(ss == cs && sv < cv)`. |
| [Spec/Compact/Base.lean](../../LeanQbe/T/Examples/Kissat/Spec/Compact/Base.lean) | **1-line guard (`:488`)** | `~ +5` LOC | **Critical catch:** In `CompactArenaPre.false_entails` (`:488`), guard with `(lvl[l / 2]?.getD 0#32).toNat = 0 →` (matching `Compact.lean:337`, which only drops falsified literals at `llvl == 0u`!). Update `Proofs/Compact/ArenaPhases.lean` site where `false_entails` is applied under `llvl = 0`. |
| [Spec/Compact/kissat_compact_flush_trail.lean](../../LeanQbe/T/Examples/Kissat/Spec/Compact/kissat_compact_flush_trail.lean) & [Proofs/Compact/Callees.lean](../../LeanQbe/T/Examples/Kissat/Proofs/Compact/Callees.lean) | **Relax `r = 1` post (`:53`)** | `~ +15` LOC | Change `r = 1#64 → h'.cur_level = 0#64 ∧ h'.trail_end = 0#64 ∧ ...` to `r = 1#64 → h'.unflushed = 0#64 ∧ h'.propagated = h'.trail_end ∧ h'.inconsistent = 0#64 ∧ (h'.cur_level = 0#64 → h'.trail_end = 0#64)`. Update [kissat_compact_flush_trail.lean](../../LeanQbe/T/Examples/Kissat/Proofs/Compact/kissat_compact_flush_trail.lean) (`:57`). |
| [Proofs/Compact/CompactWitness.lean](../../LeanQbe/T/Examples/Kissat/Proofs/Compact/CompactWitness.lean) & [Proofs/Compact/kissat_compact.lean](../../LeanQbe/T/Examples/Kissat/Proofs/Compact/kissat_compact.lean) | — | `~ +220..300` LOC | Lift `hcl_eq0 : h1.cur_level = 0#64` in `kissat_compact.lean`: (1) thread `markReasonsSpec`'s `ReasonsMarked` postcondition at `:734` (`if (h->cur_level > 0)` branch, currently discarding `markReasonsSpec`'s postcondition!) to discharge `CompactReasonPre` at `:807`; (2) feed `hw1c`'s trail/decision bounds into `compactVarsSpec`'s `0 < cur_level` precondition at `:872`; (3) generalize `coreWitnessInv_compact_build` to arbitrary `cur_level` using `CompactReasonPost` + `compactVarsSpec`'s trail/frame/reason postconditions, noting `rewatchArenaSpec`'s `ArenaPermEq` (`hperm10`) preserves `arenaClauseRefs` and per-clause literal sets! |

---

## 6. Per-CNF Before / After Lockstep Table (Compacting-Reduce Targets)

| CNF | `C1` Status / `conflicts` / `search_ticks` | Baseline (`6f898710a`) `conflicts` / `search_ticks` | `+ FID-COMPACT-3` (`ov2`) `conflicts` / `search_ticks` | `+ Stacked Wave-2` (`ov3`) `conflicts` / `search_ticks` | Status |
|---|---|---|---|---|---|
| `up_prime65537.cnf` | UNSAT / `1,302` / `1,387,234` | `1,246` / `1,382,179` | **`1,302` / `1,387,234`** | **`1,302` / `1,387,234`** | **EXACT LOCKSTEP** |
| `can_c02_miter_mul5.cnf` | UNSAT / `1,749` / `945,067` | `1,775` / `1,001,740` | **`1,749` / `945,067`** | **`1,749` / `945,067`** | **EXACT LOCKSTEP** |
| `can_c05_bve_vivify_2600.cnf` | UNSAT / `1,975` / `615,139` | `1,934` / `610,691` | **`1,975` / `615,139`** | **`1,975` / `615,139`** | **EXACT LOCKSTEP** |
| `can_c05_bve_vivify_3200.cnf` | UNSAT / `4,576` / `2,083,217` | `3,973` / `1,777,284` | **`4,576` / `2,083,217`** | **`4,576` / `2,083,217`** | **EXACT LOCKSTEP** |
| `can_c01_php_10_9.cnf` | UNSAT / `27,359` / `13,795,538` | `27,381` / `13,799,896` | **`27,359` / `13,795,538`** | **`27,359` / `13,795,538`** | **EXACT LOCKSTEP** |
| `hard_r3sat_250_1070_s01.cnf` | UNSAT / `129,885` / `182,238,356` | `108,646` / `146,235,582` | `108,646` / `146,235,582` | **`129,885` / `182,238,356`** | **EXACT LOCKSTEP** (`+ELIM-LIM`) |
| `hard_r3sat_270_1155_s05.cnf` | UNSAT / `247,061` / `400,651,037` | `271,636` / `463,442,507` | `272,422` / `464,622,085` | **`247,061` / `400,651,037`** | **EXACT LOCKSTEP** (`+ELIM-LIM`) |
| `hard_r3sat_280_1195_s07.cnf` | SAT / `56,779` / `65,591,548` | `111,736` / `158,031,819` | `111,736` / `158,031,819` | **`56,779` / `65,591,548`** | **EXACT LOCKSTEP** (`+ELIM-LIM`) |
| `hard_r3sat_290_1235_s08.cnf` | SAT / `244,773` / `419,470,391` | `120,934` / `180,736,700` | `120,934` / `180,736,700` | **`244,773` / `419,470,391`** | **EXACT LOCKSTEP** (`+ELIM-LIM`) |
| `hard_r3sat_320_1360_s14.cnf` | SAT / `367,369` / `654,817,020` | `TO` (`>30 s`) | SAT `670,012` / `1.42e9` | **`367,369` / `654,817,020`** | **EXACT LOCKSTEP** (`+ELIM-LIM`) |
| `can_c11_bva_pure_kcnf_5k.cnf` | UNSAT / `112` / `11,847` | `111` / `11,847` | `111` / `11,847` | **`112` / `11,847`** | **EXACT LOCKSTEP** (`+FINAL-CONFL`) |
| `can_c11_compact_multisat.cnf` | UNSAT / `24` / `1,616` | `23` / `1,616` | `23` / `1,616` | **`24` / `1,616`** | **EXACT LOCKSTEP** (`+FINAL-CONFL`) |
| `can_c01_php_10_9_shuf.cnf` | UNSAT / `134,259` / `78,479,457` | `136,744` / `77,361,348` | `137,726` / `79,196,685` | `134,141` / `78,378,316` | Compact fixed; residual `ANALYZE` OTFS bump at `cfl=63,332` |
| `can_c01_php_11_10.cnf` | UNSAT / `147,461` / `100,092,394` | `143,954` / `105,337,394` | `139,998` / `94,211,169` | `140,373` / `95,111,852` | Compact fixed; residual `ELIM_END` at `cfl=54,136` |
| `up_hard.cnf` (`≡ up_ph11`) | UNSAT / `907,573` / `645,926,830` | `456,578` / `435,388,926` | `478,775` / `456,496,835` | `446,316` / `443,472,917` | Compact fixed; residual `ELIM_END` at `cfl=108,686` (`0.60x` faster!) |
| `up_tph6.cnf` | UNSAT / `92,858` / `82,993,715` | `89,224` / `73,111,789` | `90,047` / `80,021,479` | `93,649` / `84,768,427` | Compact fixed; residual `PROBE_END` BVA at `cfl=33,061` |
| `up_prime4294967297.cnf` | UNSAT / `49,264` / `93,140,204` | `57,471` / `112,632,059` | `52,341` / `101,374,281` | `47,610` / `93,995,978` | Both compacts (`11,836`, `17,312`) fixed; residual `PROBE_END` BVA at `cfl=20,129` |
| `can_c01_php_12_11.cnf` | `TO` (`>30 s`) | UNSAT (`27.4 s`)* | `TO` (`>30 s`, matches `C1`!) | `TO` (`>30 s`, matches `C1`!) | Compact at `cfl=26,791` & `ELIM` at `52,086` now match `C1` |

*\*Note: Baseline solved `php_12_11` in `27.4 s` only by accident of its buggy level-`0` backtrack reset at conflict `26,791`; `KIS-1` (`P4 VIBESAT-CARD`) solves `php_12_11` structurally at root in `<1 ms`.*

---

## 7. Reproducible Commands

```bash
# 1. Run unit + live integration tests for the lockstep diff harness:
python3 -m unittest scripts/perf/test_kissat_lockstep_diff.py

# 2. Diagnose any single CNF or full 107-CNF suite in /tmp/kis2_diff:
python3 -B scripts/perf/kissat_lockstep_diff.py \
  --work-dir /tmp/kis2_diff \
  --suite 107 \
  --jobs 16 \
  --out-json /tmp/kis2_diff/diag_107.json \
  --out-md /tmp/kis2_diff/diag_107.md

# 3. Validate prototype C0 TU overrides in /tmp/kis2_diff without touching repo files:
python3 -B scripts/perf/kissat_lockstep_diff.py \
  --work-dir /tmp/kis2_diff/proto \
  --c0-override-dir /tmp/kis2_diff/ov2 \
  --cnf /tmp/kis2_diff/suite_cache/107/suite_107/can_c05_bve_vivify_2600.cnf
```
