/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Module for `Compact` (`Spec.Compact`)

Coalesced specification module defining `Compact` contracts and `specs` matching `Src.Compact.fns`
1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports, `1` protected-caller projection).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Compact

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint M6 + `ArrSet` (`28` arrays + `swpSchedRegion`) specification of top-level
`kissat_compact(h)`: performs full dead-variable compaction and rewatching (including at positive
decision levels) while preserving `CompactHdrFrame` (`CompactCfgCompat`), `M6ExtW2aRel`,
`CoreWitnessInv`, `ArenaVarsNodup`, `LastLearnedWf`, `FrameDecOk`, and UNSAT soundness
(`r = 20 → F0.Unsat`). -/
@[expose] def compactSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ CompactHdrBounds h ∧
      ArrLensOk h compactArrs vs ∧
      (∃ F_cur, CoreWitnessInv F0 F_cur h vs) ∧
      DenseWatchLargeOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena ∧
      FrameDecOk h vs.frame_dec ∧
      h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h compactArrs vs ⋆
        swpSchedRegion h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        CompactHdrFrame h h' → CompactHdrBounds h' →
        ArrLensOk h' compactArrs vs' →
        (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
        DenseWatchLargeOk h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
        FrameDecOk h' vs'.frame_dec →
        h'.dense_mode = 0#64 →
        h'.cur_level.toNat ≤ h.cur_level.toNat →
        (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
        h'.cur_vars.toNat ≤ h.cur_vars.toNat →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 20#64 → F0.Unsat) →
        ((vs.glue_used[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 →
          (vs'.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' compactArrs vs' ⋆
          swpSchedRegion h' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint `1`-array read-only specification of `kissat_compacting(h)`:
returns `true` only in sparse mode when inactive variable count exceeds 10% (`0 < cur_vars`). -/
@[expose] def compactNeededSpec : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (fl : List (BitVec 32)) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      fl.length = h.max_vars.toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆ R) m ∧
      ∀ res : Bool,
        (res = true → h.dense_mode = 0#64 ∧ 0 < h.cur_vars.toNat) →
        Q (res, ()) m

/-- Small-footprint M6 + `ArrSet` (`22` arrays) specification of `kissat_compact_flush_trail(h)`:
flushes the root-level trail (or unflushed level-0 literals) before variable compaction while
preserving `M6ExtW2aRel`, `DenseHdrFrame`, `CoreWitnessInv`, `ArenaVarsNodup`, and
`arenaClauseRefs`. -/
@[expose] def compactFlushSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ h.delayed_cap.toNat < dimacsBound ∧
      ArrLensOk h compactFlushArrs vs ∧
      (∃ F_cur, CoreWitnessInv F0 F_cur h vs) ∧
      DenseWatchLargeOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h compactFlushArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        DenseHdrFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' compactFlushArrs vs' →
        (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
        DenseWatchLargeOk h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        h'.dense_mode = 0#64 →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        h'.first_reducible = h.first_reducible →
        h'.cur_level.toNat ≤ h.cur_level.toNat →
        (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 20#64 → F0.Unsat) →
        (r = 1#64 → h'.unflushed = 0#64 ∧ h'.propagated = h'.trail_end ∧
          h'.inconsistent = 0#64 ∧ (h'.cur_level = 0#64 → h'.trail_end = 0#64)) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' compactFlushArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint `5`-array specification of `kissat_compact_assign_map(h)`:
assigns a dense bijection `(map, inv)` in `work_stk1`/`work_stk2` over surviving variables
(`FullHdr`, `values`, `flags`, and `level` are read-only). -/
@[expose] def compactAssignMapSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vals : List (BitVec 8)) (fl lvl ws1 ws2 : List (BitVec 32))
      (R : Mem 64 → Prop),
      CompactAssignMapOk h vals fl lvl ws1 ws2 ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
        array (t := i32) h.level lvl ⋆ array (t := i32) h.work_stk1 ws1 ⋆
        array (t := i32) h.work_stk2 ws2 ⋆ R) m ∧
      ∀ (ncv : BitVec 64) (ws1' ws2' : List (BitVec 32)) (m' : Mem 64),
        ws1'.length = ws1.length → ws2'.length = ws2.length →
        CompactBijOk h.cur_vars.toNat ncv.toNat vals ws1' ws2' →
        (∀ nv1 nv2, nv1 < ncv.toNat → nv2 < ncv.toNat → nv1 ≠ nv2 →
          ∀ ov1 ov2 : BitVec 32, ws2'[nv1]? = some ov1 → ws2'[nv2]? = some ov2 →
            ¬((lvl[ov1.toNat]?.getD 0#32 = 0#32 ∧ vals[2 * ov1.toNat]?.getD 0#8 ≠ 0#8) ∧
              (lvl[ov2.toNat]?.getD 0#32 = 0#32 ∧ vals[2 * ov2.toNat]?.getD 0#8 ≠ 0#8))) →
        (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
          array (t := i32) h.level lvl ⋆ array (t := i32) h.work_stk1 ws1' ⋆
          array (t := i32) h.work_stk2 ws2' ⋆ R) m' →
        Q (ncv, ()) m'

/-- Small-footprint `4`-array specification of `kissat_compact_record_extend(h, old_cv, ncv)`:
appends level-0 fixed units and the inverse variable remap to `extend_stk`, modifying only
`h.extend_len` and `extend_stk` (leaving both unchanged when returning `false`). -/
@[expose] def compactRecordExtSpec : Spec [i64, i64, i64] [.bool] :=
  fun (hp, old_cv, ncv, ()) m Q _ =>
    ∃ (h : FullHdr) (vals : List (BitVec 8)) (lvl ws2 extStk : List (BitVec 32))
      (R : Mem 64 → Prop),
      CompactRecordExtOk h old_cv ncv vals lvl ws2 extStk ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.work_stk2 ws2 ⋆ array (t := i32) h.extend_stk extStk ⋆ R) m ∧
      ∀ (ok : Bool) (elen' : BitVec 64) (extStk' : List (BitVec 32)) (m' : Mem 64),
        extStk'.length = extStk.length →
        elen'.toNat ≤ h.extend_cap.toNat →
        (ok = false → elen' = h.extend_len ∧ extStk' = extStk) →
        (Eq ((h.set_extend_len elen').At hp) ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.level lvl ⋆ array (t := i32) h.work_stk2 ws2 ⋆
          array (t := i32) h.extend_stk extStk' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint `5`-array specification of `kissat_compact_binaries(h, old_cv, ncv)`:
filters and remaps binary watches under `work_stk1` (`map`) and establishes `CompactUnmapBinsOk`,
modifying only `h.wusable`, `h.num_binary`, `watch_vec`, and `watch_stk` (`values`, `level`, and
`work_stk1` are read-only). -/
@[expose] def compactBinsSpec : Spec [i64, i64, i64] [] :=
  fun (hp, old_cv, ncv, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (inv : List (BitVec 32))
      (vals : List (BitVec 8)) (lvl ws1 wvec wstk : List (BitVec 32)) (R : Mem 64 → Prop),
      CompactBinsOk h old_cv ncv vals lvl ws1 wvec wstk ∧
      CompactBijOk old_cv.toNat ncv.toNat vals ws1 inv ∧
      (∃ (alen : Nat) (ar : List (BitVec 32)),
        WatchesInv F_cur old_cv.toNat alen h.wlen.toNat ar wvec wstk) ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ R) m ∧
      ∀ (wu' nb' : BitVec 64) (wvec' wstk' : List (BitVec 32)) (m' : Mem 64),
        let h' := (h.set_wusable wu').set_num_binary nb'
        wvec'.length = wvec.length → wstk'.length = wstk.length →
        CompactUnmapBinsOk ncv.toNat inv F_cur old_cv.toNat h.wlen.toNat wvec' wstk' →
        (Eq (h'.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
          array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvec' ⋆
          array (t := i32) h.watch_stk wstk' ⋆ R) m' →
        Q () m'

/-- Small-footprint `9`-array specification of `kissat_compact_arena(h, old_cv)`:
compacts and remaps large arena clauses, updating `reason` for surviving forced variables,
promoting surviving binaries via `kissat_push_watch`, and clearing `last_learned`, returning `0`
(ok), `2` (UNSAT), or `3` (OOM). `values`, `level`, and `work_stk1` are read-only. -/
@[expose] def compactArenaSpec : Spec [i64, i64] [i64] :=
  fun (hp, old_cv, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (ncv : Nat)
      (inv : List (BitVec 32)) (ar : List (BitVec 32)) (vals : List (BitVec 8))
      (lvl rsns ws1 wvec wstk ll ws : List (BitVec 32)) (R : Mem 64 → Prop),
      CompactArenaPre F0 F_cur ncv inv h old_cv ar vals lvl rsns ws1 wvec wstk ll ws ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
        array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.last_learned ll ⋆
        array (t := i32) h.wsort ws ⋆ R) m ∧
      ∀ (ast al' fred' ni' nr' wl' wu' nb' oom' : BitVec 64)
        (ar' rsns' wvec' wstk' ll' ws' : List (BitVec 32)) (m' : Mem 64),
        let h' := compactArenaUpdHdr h al' fred' ni' nr' wl' wu' nb' oom'
        CompactArenaPost F0 F_cur ncv inv h old_cv ast al' fred' wl' oom'
          ar ar' vals lvl rsns rsns' ws1 wvec wvec' wstk wstk' ll' ws ws' →
        (Eq (h'.At hp) ⋆ array (t := i32) h.arena ar' ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns' ⋆
          array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvec' ⋆
          array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.last_learned ll' ⋆
          array (t := i32) h.wsort ws' ⋆ R) m' →
        Q (ast, ()) m'

/-- Small-footprint `ArrSet` (`20` arrays + `swpSchedRegion`) specification of
`kissat_compact_variables(h, old_cv, ncv)`: compacts per-var tables via `work_stk2` (`inv`),
remaps active trail/decision frames and `swp_sched` via `work_stk1` (`map`), updates header
cursors via `compactVarsUpdHdr`, and conditionally shrinks `d.mv` / grows `bva_cap`. -/
@[expose] def compactVarsSpec : Spec [i64, i64, i64] [] :=
  fun (hp, old_cv, ncv, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.cur_vars = old_cv ∧ old_cv.toNat ≤ h.max_vars.toNat ∧ ncv.toNat ≤ old_cv.toNat ∧
      h.trail_end.toNat ≤ h.max_vars.toNat ∧ h.cur_level.toNat ≤ h.max_vars.toNat ∧
      ArrLensOk h compactVarsArrs vs ∧
      (∀ nv < ncv.toNat,
        nv ≤ (vs.work_stk2[nv]?.getD 0#32).toNat ∧
        (vs.work_stk2[nv]?.getD 0#32).toNat < old_cv.toNat) ∧
      (0 < h.cur_level.toNat →
        (∀ i < h.trail_end.toNat,
          let v := (vs.trail[i]?.getD 0#32).toNat / 2
          v < old_cv.toNat ∧ (vs.work_stk1[v]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat) ∧
        (∀ L, 1 ≤ L → L ≤ h.cur_level.toNat →
          let dv := (vs.frame_dec[L]?.getD 0#32).toNat / 2
          dv < old_cv.toNat ∧ (vs.work_stk1[dv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)) ∧
      (Eq (h.At hp) ⋆ ArrSet h compactVarsArrs vs ⋆ swpSchedRegion h ⋆ R) m ∧
      ∀ (tgt_asg bst_asg n_unass qsi' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        let h' := compactVarsUpdHdr h ncv tgt_asg bst_asg n_unass qsi'
        ArrLensOk h' compactVarsArrs vs' →
        vs'.frame_trail = vs.frame_trail.set 0 0#32 →
        (h.cur_level = 0#64 → vs'.frame_dec = vs.frame_dec.set 0 0xFFFFFFFF#32) →
        FrameDecOk h' vs'.frame_dec →
        (∀ nv < ncv.toNat,
          let ov := (vs.work_stk2[nv]?.getD 0#32).toNat
          vs'.level[nv]? = vs.level[ov]? ∧
          vs'.values[2 * nv]? = vs.values[2 * ov]? ∧
          (vs'.values[2 * nv + 1]? = vs.values[2 * ov + 1]? ∨
            (vs.level[ov]? = some 0#32 ∧ vs.values[2 * ov]?.getD 0#8 ≠ 0#8 ∧
              vs'.values[2 * nv + 1]? = some (-vs.values[2 * ov]?.getD 0#8)))) →
        (∀ nv < ncv.toNat,
          let ov := (vs.work_stk2[nv]?.getD 0#32).toNat
          let vp := vs.values[2 * ov]?.getD 0#8
          let rv := vs.reason[ov]?.getD 0xFFFFFFFF#32
          vs'.reason[nv]? = some
            (if vp = 0#8 ∨ vs.level[ov]?.getD 0#32 = 0#32 then 0xFFFFFFFF#32
             else if rv ≠ 0xFFFFFFFF#32 ∧ (rv &&& 0x80000000#32) ≠ 0#32 then
               let ot := rv &&& 0x7FFFFFFF#32
               let ov2 := ot.toNat / 2
               if ov2 < old_cv.toNat ∧
                   (vs.work_stk1[ov2]?.getD 0xFFFFFFFF#32) ≠ 0xFFFFFFFF#32 then
                 (((vs.work_stk1[ov2]?.getD 0xFFFFFFFF#32 <<< 1#32) |||
                   (ot &&& 1#32)) &&& 0x7FFFFFFF#32) ||| 0x80000000#32
               else 0xFFFFFFFF#32
             else rv)) →
        (0 < h.cur_level.toNat →
          (∀ i < h.trail_end.toNat,
            let tl := (vs.trail[i]?.getD 0#32).toNat
            let mv := (vs.work_stk1[tl / 2]?.getD 0xFFFFFFFF#32).toNat
            vs'.trail[i]? = some (BitVec.ofNat 32 (2 * mv + tl % 2)) ∧
            ((∀ j, i < j → j < h.trail_end.toNat →
              (vs.work_stk1[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD
                0xFFFFFFFF#32).toNat ≠ mv) →
              (vs'.trail_pos[mv]?.getD 0#32).toNat = i)) ∧
          (∀ L, 1 ≤ L → L ≤ h.cur_level.toNat →
            let dl := (vs.frame_dec[L]?.getD 0#32).toNat
            let mv := (vs.work_stk1[dl / 2]?.getD 0xFFFFFFFF#32).toNat
            vs'.frame_dec[L]? = some (BitVec.ofNat 32 (2 * mv + dl % 2)))) →
        vs'.work_stk1 = vs.work_stk1 →
        vs'.work_stk2 = vs.work_stk2 →
        (vs'.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1 →
        (Eq (h'.At hp) ⋆ ArrSet h' compactVarsArrs vs' ⋆ swpSchedRegion h' ⋆ R) m' →
        Q () m'

/-- Small-footprint `2`-array specification of `kissat_compact_queue_sift(qs, ws, start, n)`:
max-heap sift-down over `ws[0 ..< n)` ordered by read-only `qs` (`q_stamp`). -/
@[expose] def compactSiftQSpec : Spec [i64, i64, i64, i64] [] :=
  fun (qsp, wsp, start, n, ()) m Q _ =>
    ∃ (qs ws : List (BitVec 32)) (R : Mem 64 → Prop),
      start.toNat < n.toNat ∧ n.toNat ≤ ws.length ∧ n.toNat < 2 ^ 62 ∧
      (∀ k < n.toNat, (ws[k]?.getD 0#32).toNat < qs.length) ∧
      (array (t := i32) qsp qs ⋆ array (t := i32) wsp ws ⋆ R) m ∧
      ∀ (ws' : List (BitVec 32)) (m' : Mem 64),
        ws'.length = ws.length →
        (∀ k, n.toNat ≤ k → ws'[k]? = ws[k]?) →
        (∀ k < n.toNat, ∃ j < n.toNat, ws'[k]? = ws[j]?) →
        (array (t := i32) qsp qs ⋆ array (t := i32) wsp ws' ⋆ R) m' →
        Q () m'

/-- Small-footprint `5`-array specification of `kissat_compact_queue(h, ncv)`:
sorts active variables in `[0 ..< ncv)` by `q_stamp` using `wsort`, rebuilds VMTF doubly-linked
links (`q_prev`, `q_next`, `q_stamp`), and updates only the `5` VMTF queue words via
`compactQueueUpdHdr` (`flags` is read-only). -/
@[expose] def compactQueueSpec : Spec [i64, i64] [] :=
  fun (hp, ncv, ()) m Q _ =>
    ∃ (h : FullHdr) (qs qp qn ws fl : List (BitVec 32)) (R : Mem 64 → Prop),
      CompactQueueOk ncv qs qp qn ws fl ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.q_prev qp ⋆
        array (t := i32) h.q_next qn ⋆ array (t := i32) h.wsort ws ⋆
        array (t := i32) h.flags fl ⋆ R) m ∧
      ∀ (qf' ql' qsi' qss' qcs' : BitVec 64) (qs' qp' qn' ws' : List (BitVec 32)) (m' : Mem 64),
        let h' := compactQueueUpdHdr h qf' ql' qsi' qss' qcs'
        qs'.length = qs.length → qp'.length = qp.length →
        qn'.length = qn.length → ws'.length = ws.length →
        (Eq (h'.At hp) ⋆ array (t := i32) h.q_stamp qs' ⋆ array (t := i32) h.q_prev qp' ⋆
          array (t := i32) h.q_next qn' ⋆ array (t := i32) h.wsort ws' ⋆
          array (t := i32) h.flags fl ⋆ R) m' →
        Q () m'

/-- Small-footprint `5`-array specification of `kissat_compact_heap(h, ncv)`:
rebuilds the EVSIDS binary max-heap over remapped active variables in `[0 ..< ncv)` using read-only
`score`, `flags`, and `work_stk1` (`map`), modifying only `h.heap_len` (`≤ ncv`), `heap`, and
`pos`. -/
@[expose] def compactHeapSpec : Spec [i64, i64] [] :=
  fun (hp, ncv, ()) m Q _ =>
    ∃ (h : FullHdr) (sc : List (BitVec 64)) (hparr ps fl map : List (BitVec 32))
      (R : Mem 64 → Prop),
      CompactHeapOk h ncv sc hparr ps fl map ∧
      (Eq (h.At hp) ⋆ array64 h.score sc ⋆ array (t := i32) h.heap hparr ⋆
        array (t := i32) h.pos ps ⋆ array (t := i32) h.flags fl ⋆
        array (t := i32) h.work_stk1 map ⋆ R) m ∧
      ∀ (hlen' : BitVec 64) (hparr' ps' : List (BitVec 32)) (m' : Mem 64),
        hparr'.length = hparr.length → ps'.length = ps.length →
        (Eq ((h.set_heap_len hlen').At hp) ⋆ array64 h.score sc ⋆
          array (t := i32) h.heap hparr' ⋆ array (t := i32) h.pos ps' ⋆
          array (t := i32) h.flags fl ⋆ array (t := i32) h.work_stk1 map ⋆ R) m' →
        Q () m'

/-- Canonical `SpecEntry` table matching `Src.Compact.fns` 1-to-1 (`11` rows). -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_compacting", [i64], [.bool], compactNeededSpec, true⟩
  , ⟨"kissat_compact_flush_trail", [i64], [i64], compactFlushSpec, true⟩
  , ⟨"kissat_compact_assign_map", [i64], [i64], compactAssignMapSpec, true⟩
  , ⟨"kissat_compact_record_extend", [i64, i64, i64], [.bool], compactRecordExtSpec, true⟩
  , ⟨"kissat_compact_binaries", [i64, i64, i64], [], compactBinsSpec, true⟩
  , ⟨"kissat_compact_arena", [i64, i64], [i64], compactArenaSpec, true⟩
  , ⟨"kissat_compact_variables", [i64, i64, i64], [], compactVarsSpec, true⟩
  , ⟨"kissat_compact_queue_sift", [i64, i64, i64, i64], [], compactSiftQSpec, true⟩
  , ⟨"kissat_compact_queue", [i64, i64], [], compactQueueSpec, true⟩
  , ⟨"kissat_compact_heap", [i64, i64], [], compactHeapSpec, true⟩
  , ⟨"kissat_compact", [i64], [i64], compactSpec, true⟩ ]

theorem has_kissat_compact {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_compact" compactSpec :=
  Env.Sat.has h (List.mem_of_getElem? (i := 10) rfl) (fun _ _ _ _ _ h => h)

end LeanQbe.T.Examples.Kissat.Spec.Compact
