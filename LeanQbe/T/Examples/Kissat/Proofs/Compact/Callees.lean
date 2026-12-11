/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_mark_reason_clauses_impl
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_rewatch_arena
public import LeanQbe.T.Examples.Kissat.Spec.Compact.Base
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_flush_trail
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_assign_map
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_record_extend
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_binaries
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_arena
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_variables
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_queue
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_heap
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Framed Callee Contracts for `Proofs.Compact` (`Proofs.Compact.Callees`)

Defines the frame-parameterized (`F : BitVec 64 → FullHdr → Mem 64 → Prop`) call contracts used by
`kissat_compact_flush_trail`, `kissat_compact_arena`, and top-level `kissat_compact` (`Compact-B`),
along with empty-frame specializations from canonical `Spec.Compact.*`, `Spec.Arena.arenaNextSpec`,
`Spec.Collect.{markReasonsSpec,rewatchArenaSpec}`, `Proofs.Dense.pushWatchSpec`, and
`Proofs.Learn.defragVectorsSpec` (`0` `FullMem`, `0` `Proof.*`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact

/-! ## 1. Compaction Frame Algebra & Subset Footprints -/

/-- Trivial extra frame used by upward-only canonical `Proofs.Compact` proofs. -/
@[expose] public def compactEmpFrame : BitVec 64 → FullHdr → Mem 64 → Prop :=
  fun _ _ => emp

/-- Header-transition relation preserved by `kissat_compact_arena` and post-compaction header
updates. -/
@[expose] public def CompactFrameRel (h h' : FullHdr) : Prop :=
  h.CfgEq h' ∧ h'.tmp_len = h.tmp_len ∧ h'.min_clr_len = h.min_clr_len ∧
    h'.cur_vars = h.cur_vars ∧ h'.trail_end = h.trail_end ∧
    h'.propagated = h.propagated ∧
    (h.extend_len.toNat ≤ h.extend_cap.toNat → h'.extend_len.toNat ≤ h'.extend_cap.toNat)

public theorem CompactFrameRel.refl (h : FullHdr) : CompactFrameRel h h :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩

public theorem CompactFrameRel.of_set_oom (h : FullHdr) (v : BitVec 64) :
    CompactFrameRel h (h.set_oom v) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩

public theorem CompactFrameRel.of_set_inconsistent (h : FullHdr) (v : BitVec 64) :
    CompactFrameRel h (h.set_inconsistent v) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩

public theorem CompactFrameRel.of_compactArenaUpdHdr (h : FullHdr)
    (al' fred' ni' nr' wl' wu' nb' oom' : BitVec 64) :
    CompactFrameRel h (compactArenaUpdHdr h al' fred' ni' nr' wl' wu' nb' oom') :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩

/-- Monotonicity condition on extra frame `F` for `kissat_compact` / `kissat_compact_arena`. -/
@[expose] public def CompactFrameOk (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Prop :=
  ∀ hp h h' m, CompactFrameRel h h' → F hp h m → F hp h' m

public theorem compactFrameOk_emp : CompactFrameOk compactEmpFrame :=
  fun _ _ _ _ _ hm => hm

/-- `9`-array footprint of `kissat_compact_arena`. -/
@[expose] public def compactArenaArrs : List ArrayFieldTag :=
  [.arena, .values, .level, .reason, .work_stk1, .watch_vec, .watch_stk, .last_learned, .wsort]

public theorem compactArenaArrs_nodup : compactArenaArrs.Nodup := by decide
public theorem compactArenaArrs_min_stk : .min_stk ∉ compactArenaArrs := by decide
public theorem compactArenaArrs_subset_compactArrs : compactArenaArrs ⊆ compactArrs := by decide
public theorem compactArenaArrs_push_sub : [.watch_vec, .watch_stk, .wsort] ⊆ compactArenaArrs := by
  decide

private theorem compactAssignMapArrs_sub :
    [.values, .flags, .level, .work_stk1, .work_stk2] ⊆ compactArrs := by decide
private theorem compactRecordExtArrs_sub :
    [.values, .level, .work_stk2, .extend_stk] ⊆ compactArrs := by decide
private theorem compactMarkReasonsArrs_sub :
    [.trail, .level, .reason, .frame_trail, .arena] ⊆ compactArrs := by decide
private theorem compactBinsArrs_sub :
    [.values, .level, .work_stk1, .watch_vec, .watch_stk] ⊆ compactArrs := by decide
private theorem compactQueueArrs_sub :
    [.q_stamp, .q_prev, .q_next, .wsort, .flags] ⊆ compactArrs := by decide
private theorem compactHeapArrs_sub :
    [.score, .heap, .pos, .flags, .work_stk1] ⊆ compactArrs := by decide
private theorem compactRewatchArrs_sub :
    collectRewatchArrs ⊆ compactArrs := by decide
private theorem watchSortArrs_sub :
    Learn.watchSortArrays ⊆ compactArrs := by decide

/-! ## 2. Standalone Framed Contracts (`flush_trail`, `arena`, `rewatch_arena`) -/

/-- Framed M6 contract for `kissat_flush_trail` / `kissat_compact_flush_trail`. -/
@[expose] public def compactFlushSpecWith (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (as : List ArrayFieldTag := compactFlushArrs)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop := M6ExtW2aRel) :
    Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ h.delayed_cap.toNat < dimacsBound ∧
      ArrLensOk h as vs ∧
      (∃ F_cur, CoreWitnessInv F0 F_cur h vs) ∧
      DenseWatchLargeOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h as vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → ExtRel ext ext' →
        DenseHdrFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' as vs' →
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
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
          ArrSet h' as vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- Framed `9`-array contract for `kissat_compact_arena(h, old_cv)`. -/
@[expose] public def compactArenaSpecWith (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec [i64, i64] [i64] :=
  fun (hp, old_cv, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (ncv : Nat)
      (inv : List (BitVec 32)) (ar : List (BitVec 32)) (vals : List (BitVec 8))
      (lvl rsns ws1 wvec wstk ll ws : List (BitVec 32)) (R : Mem 64 → Prop),
      CompactArenaPre F0 F_cur ncv inv h old_cv ar vals lvl rsns ws1 wvec wstk ll ws ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
        array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.last_learned ll ⋆
        array (t := i32) h.wsort ws ⋆ F hp h ⋆ R) m ∧
      ∀ (ast al' fred' ni' nr' wl' wu' nb' oom' : BitVec 64)
        (ar' rsns' wvec' wstk' ll' ws' : List (BitVec 32)) (m' : Mem 64),
        let h' := compactArenaUpdHdr h al' fred' ni' nr' wl' wu' nb' oom'
        CompactArenaPost F0 F_cur ncv inv h old_cv ast al' fred' wl' oom'
          ar ar' vals lvl rsns rsns' ws1 wvec wvec' wstk wstk' ll' ws ws' →
        (Eq (h'.At hp) ⋆ array (t := i32) h.arena ar' ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns' ⋆
          array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvec' ⋆
          array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.last_learned ll' ⋆
          array (t := i32) h.wsort ws' ⋆ F hp h' ⋆ R) m' →
        Q (ast, ()) m'

/-- Framed `compactArrs` contract for `kissat_rewatch_arena(h, dst)` (arbitrary `cur_level`). -/
@[expose] public def compactRewatchSpecWith (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec [i64, i64] [.bool] :=
  fun (hp, dst, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      Watch.WatchArenaBounds h ∧ ArrLensOk h compactArrs vs ∧
      dst.toNat = h.arena_len.toNat ∧ h.dense_mode = 0#64 ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      Arena.arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena ∧
      DenseWatchLargeOk h vs ∧
      (∀ l < 2 * h.cur_vars.toNat,
        Arena.arenaWatchLargePairs vs.watch_stk
          (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) = []) ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
        vs.arena vs.watch_vec vs.watch_stk ∧
      (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
        arenaClauseGarb vs.arena r = false ∧
        (arenaHdr vs.arena r &&& 0x00800000#32) = 0#32) ∧
      (Eq (h.At hp) ⋆ ArrSet h compactArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (arena' wvec' wstk' wsort' : List (BitVec 32))
        (wlen' wu' oom' : BitVec 64) (m' : Mem 64),
        let h' := collectRewatchHdr h wlen' wu' oom'
        let vs' :=
          { vs with arena := arena', watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
        Watch.WatchArenaBounds h' → ArrLensOk h' compactArrs vs' →
        ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat arena' →
        WatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
          arena' wvec' wstk' →
        ArenaPermEq h.arena_len.toNat vs.arena arena' →
        (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
          arenaHdr arena' r = arenaHdr vs.arena r ∧
          arenaClauseSize arena' r = arenaClauseSize vs.arena r) →
        Arena.arenaLargeSrchOk (arenaClauseRefs arena' h'.arena_len.toNat) arena' →
        DenseWatchLargeOk h' vs' →
        (ok = false → oom' = 1#64) → (ok = true → oom' = h.oom) →
        (Eq (h'.At hp) ⋆ ArrSet h' compactArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint canonical specification for `kissat_rewatch_arena` (`F = compactEmpFrame`). -/
public abbrev compactRewatchSpec : Spec [i64, i64] [.bool] :=
  compactRewatchSpecWith compactEmpFrame

public theorem compactRewatchSpec_xfree : Spec.XFree compactRewatchSpec := by xfree

/-! ## 3. Uniform `compactArrs` Framed Call Specs for `kissat_compact` -/

/-- Framed `compactArrs` call spec for `kissat_compact_flush_trail`. -/
@[expose] public def compactFlushCallSpecWith (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ h.delayed_cap.toNat < dimacsBound ∧
      ArrLensOk h compactArrs vs ∧
      (∃ F_cur, CoreWitnessInv F0 F_cur h vs) ∧
      DenseWatchLargeOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena ∧
      h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h compactArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        DenseHdrFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' compactArrs vs' →
        (∀ a ∈ compactArrs, a ∉ compactFlushArrs → vs' a = vs a) →
        (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
        DenseWatchLargeOk h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
        h'.dense_mode = 0#64 →
        h'.cur_level.toNat ≤ h.cur_level.toNat →
        (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 20#64 → F0.Unsat) →
        (r = 1#64 → h'.unflushed = 0#64 ∧ h'.propagated = h'.trail_end ∧
          h'.inconsistent = 0#64 ∧ (h'.cur_level = 0#64 → h'.trail_end = 0#64)) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
          ArrSet h' compactArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- Framed `compactArrs` call spec for `kissat_compact_assign_map`. -/
@[expose] public def compactAssignMapCallSpecWith (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      CompactAssignMapOk h vs.values vs.flags vs.level vs.work_stk1 vs.work_stk2 ∧
      ArrLensOk h compactArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h compactArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ncv : BitVec 64) (ws1' ws2' : List (BitVec 32)) (m' : Mem 64),
        let vs' := { vs with work_stk1 := ws1', work_stk2 := ws2' }
        ws1'.length = vs.work_stk1.length → ws2'.length = vs.work_stk2.length →
        CompactBijOk h.cur_vars.toNat ncv.toNat vs.values ws1' ws2' →
        (∀ nv1 nv2, nv1 < ncv.toNat → nv2 < ncv.toNat → nv1 ≠ nv2 →
          ∀ ov1 ov2 : BitVec 32, ws2'[nv1]? = some ov1 → ws2'[nv2]? = some ov2 →
            ¬((vs.level[ov1.toNat]?.getD 0#32 = 0#32 ∧
                vs.values[2 * ov1.toNat]?.getD 0#8 ≠ 0#8) ∧
              (vs.level[ov2.toNat]?.getD 0#32 = 0#32 ∧
                vs.values[2 * ov2.toNat]?.getD 0#8 ≠ 0#8))) →
        (Eq (h.At hp) ⋆ ArrSet h compactArrs vs' ⋆ F hp h ⋆ R) m' →
        Q (ncv, ()) m'

/-- Framed `compactArrs` call spec for `kissat_compact_record_extend`. -/
@[expose] public def compactRecordExtCallSpecWith (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec [i64, i64, i64] [.bool] :=
  fun (hp, old_cv, ncv, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      CompactRecordExtOk h old_cv ncv vs.values vs.level vs.work_stk2 vs.extend_stk ∧
      ArrLensOk h compactArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h compactArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (elen' : BitVec 64) (extStk' : List (BitVec 32)) (m' : Mem 64),
        let h' := h.set_extend_len elen'
        let vs' := { vs with extend_stk := extStk' }
        extStk'.length = vs.extend_stk.length → elen'.toNat ≤ h.extend_cap.toNat →
        (ok = false → elen' = h.extend_len ∧ extStk' = vs.extend_stk) →
        (Eq (h'.At hp) ⋆ ArrSet h' compactArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed `compactArrs` call spec for `kissat_mark_reason_clauses_impl`. -/
@[expose] public def compactMarkReasonsCallSpecWith (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec [i64, .bool] [] :=
  fun (hp, set_flag, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      MarkReasonsPre h vs.trail vs.level vs.reason vs.frame_trail vs.arena ∧
      ArrLensOk h compactArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h compactArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ m',
        let ar' := markReasonsEff set_flag h vs.trail vs.level vs.reason vs.frame_trail vs.arena
        let vs' := { vs with arena := ar' }
        (Eq (h.At hp) ⋆ ArrSet h compactArrs vs' ⋆ F hp h ⋆ R) m' →
        Q () m'

/-- Framed `compactArrs` call spec for `kissat_compact_binaries`. -/
@[expose] public def compactBinsCallSpecWith (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec [i64, i64, i64] [] :=
  fun (hp, old_cv, ncv, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (inv : List (BitVec 32)) (vs : ArrVals)
      (R : Mem 64 → Prop),
      CompactBinsOk h old_cv ncv vs.values vs.level vs.work_stk1 vs.watch_vec vs.watch_stk ∧
      CompactBijOk old_cv.toNat ncv.toNat vs.values vs.work_stk1 inv ∧
      WatchesInv F_cur old_cv.toNat h.arena_len.toNat h.wlen.toNat
        vs.arena vs.watch_vec vs.watch_stk ∧
      ArrLensOk h compactArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h compactArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (wu' nb' : BitVec 64) (wvec' wstk' : List (BitVec 32)) (m' : Mem 64),
        let h' := (h.set_wusable wu').set_num_binary nb'
        let vs' := { vs with watch_vec := wvec', watch_stk := wstk' }
        wvec'.length = vs.watch_vec.length → wstk'.length = vs.watch_stk.length →
        CompactUnmapBinsOk ncv.toNat inv F_cur old_cv.toNat h.wlen.toNat wvec' wstk' →
        (Eq (h'.At hp) ⋆ ArrSet h' compactArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q () m'

/-- Framed `compactArrs` call spec for `kissat_defrag_vectors`. -/
@[expose] public def compactDefragCallSpecWith (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      Learn.WatchSortLengthsOk h vs ∧
      Learn.WatchStackLayout h vs.watch_vec vs.watch_stk ∧
      ArrLensOk h compactArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h compactArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (wvec' wstk' wsort' : List (BitVec 32)) (wlen' : BitVec 64) (m' : Mem 64),
        let h' := Learn.defragHdr h wlen'
        let vs' := { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
        Learn.WatchSortLengthsOk h' vs' →
        Learn.WatchStackLayout h' wvec' wstk' →
        (1 ≤ h.wlen.toNat → 1 ≤ wlen'.toNat) →
        (∀ l < 2 * h.cur_vars.toNat,
          watchSize wvec' l = watchSize vs.watch_vec l ∧
          ∀ k < watchSize vs.watch_vec l,
            wstk'[watchOff wvec' l + k]? =
              vs.watch_stk[watchOff vs.watch_vec l + k]?) →
        (Eq (h'.At hp) ⋆ ArrSet h' compactArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q () m'

/-- Framed `compactArrs` call spec for `kissat_compact_arena`. -/
@[expose] public def compactArenaCallSpecWith (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec [i64, i64] [i64] :=
  fun (hp, old_cv, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (ncv : Nat)
      (inv : List (BitVec 32)) (vs : ArrVals) (R : Mem 64 → Prop),
      CompactArenaPre F0 F_cur ncv inv h old_cv vs.arena vs.values vs.level vs.reason
        vs.work_stk1 vs.watch_vec vs.watch_stk vs.last_learned vs.wsort ∧
      ArrLensOk h compactArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h compactArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ast al' fred' ni' nr' wl' wu' nb' oom' : BitVec 64)
        (ar' rsns' wvec' wstk' ll' ws' : List (BitVec 32)) (m' : Mem 64),
        let h' := compactArenaUpdHdr h al' fred' ni' nr' wl' wu' nb' oom'
        let vs' :=
          { vs with
            arena := ar', reason := rsns', watch_vec := wvec', watch_stk := wstk',
            last_learned := ll', wsort := ws' }
        CompactArenaPost F0 F_cur ncv inv h old_cv ast al' fred' wl' oom' vs.arena ar' vs.values
          vs.level vs.reason rsns' vs.work_stk1 vs.watch_vec wvec' vs.watch_stk wstk'
          ll' vs.wsort ws' →
        (Eq (h'.At hp) ⋆ ArrSet h' compactArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ast, ()) m'

/-- Framed `compactArrs` call spec for `kissat_compact_variables`. -/
@[expose] public def compactVarsCallSpecWith (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec [i64, i64, i64] [] :=
  fun (hp, old_cv, ncv, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.cur_vars = old_cv ∧ old_cv.toNat ≤ h.max_vars.toNat ∧ ncv.toNat ≤ old_cv.toNat ∧
      h.trail_end.toNat ≤ h.max_vars.toNat ∧ h.cur_level.toNat ≤ h.max_vars.toNat ∧
      ArrLensOk h compactArrs vs ∧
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
      (Eq (h.At hp) ⋆ ArrSet h compactArrs vs ⋆ swpSchedRegion h ⋆ F hp h ⋆ R) m ∧
      ∀ (tgt_asg bst_asg n_unass qsi' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        let h' := compactVarsUpdHdr h ncv tgt_asg bst_asg n_unass qsi'
        ArrLensOk h' compactArrs vs' →
        (∀ a ∈ compactArrs, a ∉ compactVarsArrs → vs' a = vs a) →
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
        (Eq (h'.At hp) ⋆ ArrSet h' compactArrs vs' ⋆ swpSchedRegion h' ⋆ F hp h' ⋆ R) m' →
        Q () m'

/-- Framed `compactArrs` call spec for `kissat_compact_queue`. -/
@[expose] public def compactQueueCallSpecWith (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec [i64, i64] [] :=
  fun (hp, ncv, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      ncv.toNat ≤ h.cur_vars.toNat ∧
      CompactQueueOk ncv vs.q_stamp vs.q_prev vs.q_next vs.wsort vs.flags ∧
      ArrLensOk h compactArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h compactArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (qf' ql' qsi' qss' qcs' : BitVec 64) (qs' qp' qn' ws' : List (BitVec 32)) (m' : Mem 64),
        let h' := compactQueueUpdHdr h qf' ql' qsi' qss' qcs'
        let vs' := { vs with q_stamp := qs', q_prev := qp', q_next := qn', wsort := ws' }
        qs'.length = vs.q_stamp.length → qp'.length = vs.q_prev.length →
        qn'.length = vs.q_next.length → ws'.length = vs.wsort.length →
        (Eq (h'.At hp) ⋆ ArrSet h' compactArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q () m'

/-- Framed `compactArrs` call spec for `kissat_compact_heap`. -/
@[expose] public def compactHeapCallSpecWith (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec [i64, i64] [] :=
  fun (hp, ncv, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      ncv.toNat ≤ h.cur_vars.toNat ∧
      CompactHeapOk h ncv vs.score vs.heap vs.pos vs.flags vs.work_stk1 ∧
      ArrLensOk h compactArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h compactArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (hlen' : BitVec 64) (hparr' ps' : List (BitVec 32)) (m' : Mem 64),
        let h' := h.set_heap_len hlen'
        let vs' := { vs with heap := hparr', pos := ps' }
        hparr'.length = vs.heap.length → ps'.length = vs.pos.length →
        (Eq (h'.At hp) ⋆ ArrSet h' compactArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q () m'

/-- Bundled framed callees required by `kissat_compact_wp_framed`. -/
public structure CompactCallees (Γ : Env) (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Prop where
  frame : CompactFrameOk F
  frame_clr : ∀ hp h m, F hp h m →
    F hp (((h.set_cur_level 0#64).set_trail_end 0#64).set_propagated 0#64) m
  flush : Γ.Has "kissat_compact_flush_trail" (compactFlushCallSpecWith F)
  map : Γ.Has "kissat_compact_assign_map" (compactAssignMapCallSpecWith F)
  ext : Γ.Has "kissat_compact_record_extend" (compactRecordExtCallSpecWith F)
  markReasons : Γ.Has "kissat_mark_reason_clauses_impl" (compactMarkReasonsCallSpecWith F)
  bins : Γ.Has "kissat_compact_binaries" (compactBinsCallSpecWith F)
  defrag : Γ.Has "kissat_defrag_vectors" (compactDefragCallSpecWith F)
  arena : Γ.Has "kissat_compact_arena" (compactArenaCallSpecWith F)
  vars : Γ.Has "kissat_compact_variables" (compactVarsCallSpecWith F)
  queue : Γ.Has "kissat_compact_queue" (compactQueueCallSpecWith F)
  heap : Γ.Has "kissat_compact_heap" (compactHeapCallSpecWith F)
  rewatch : Γ.Has "kissat_rewatch_arena" (compactRewatchSpecWith F)

/-! ## 4. Empty-Frame Specializations (`compactEmpFrame`) -/

public theorem compactFlushSpecWith_emp_of_spec {Γ : Env}
    (hFlush : Γ.Has "kissat_flush_trail" compactFlushSpec) :
    Γ.Has "kissat_flush_trail" (compactFlushSpecWith compactEmpFrame) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, ext, vs, R, hg, hb, hdc, hlen, hw, hwat, hnd, hdm, hm, hQ⟩
  refine hFlush (hp, ()) m Q X ⟨h, F0, ext, vs, R, hg, hb, hdc, hlen, hw, hwat, hnd, hdm, ?_, ?_⟩
  · simpa only [compactEmpFrame, sep_emp] using hm
  · intro r h' ext' vs' m' hg' hw2a' hfr' hb' hlen' hw' hwat' hnd' hdm' href' hfred_eq hcl' hr
      hfu' h20 h1 hgu' hm'
    exact hQ r h' ext' vs' m' hg' hw2a' hfr' hb' hlen' hw' hwat' hnd' hdm' href' hfred_eq hcl' hr
      hfu' h20 h1 hgu' (by simpa only [compactEmpFrame, sep_emp] using hm')

public theorem compactArenaSpecWith_emp_of_spec {Γ : Env}
    (hArena : Γ.Has "kissat_compact_arena" compactArenaSpec) :
    Γ.Has "kissat_compact_arena" (compactArenaSpecWith compactEmpFrame) := by
  rintro ⟨hp, old_cv, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, ncv, inv, ar, vals, lvl, rsns, ws1, wvec, wstk, ll, ws, R, hpre, hm, hQ⟩
  refine hArena (hp, old_cv, ()) m Q X
    ⟨h, F0, F_cur, ncv, inv, ar, vals, lvl, rsns, ws1, wvec, wstk, ll, ws, R, hpre,
      by simpa only [compactEmpFrame, sep_emp, sep_assoc] using hm, ?_⟩
  intro ast al' fred' ni' nr' wl' wu' nb' oom' ar' rsns' wvec' wstk' ll' ws' m' _ hpost hm'
  exact hQ ast al' fred' ni' nr' wl' wu' nb' oom' ar' rsns' wvec' wstk' ll' ws' m' hpost
    (by simpa only [compactEmpFrame, sep_emp, sep_assoc] using hm')

private theorem compact_carve_open {hp : BitVec 64} {h : FullHdr} {sub : List ArrayFieldTag}
    {vs : ArrVals} {P R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ compactArrs) (hnd : sub.Nodup)
    (hm : (Eq (h.At hp) ⋆ P ⋆ ArrSet h compactArrs vs ⋆ compactEmpFrame hp h ⋆ R) m) :
    (Eq (h.At hp) ⋆ P ⋆ ArrSet h sub vs ⋆
      (ArrSet h (compactArrs.filter (· ∉ sub)) vs ⋆ R)) m := by
  rw [ArrSet.carve sub hsub compactArrs_nodup hnd] at hm
  simpa only [compactEmpFrame, sep_emp, sep_assoc] using hm

private theorem compact_carve_open_noext {hp : BitVec 64} {h : FullHdr} {sub : List ArrayFieldTag}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ compactArrs) (hnd : sub.Nodup)
    (hm : (Eq (h.At hp) ⋆ ArrSet h compactArrs vs ⋆ compactEmpFrame hp h ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆
      (ArrSet h (compactArrs.filter (· ∉ sub)) vs ⋆ R)) m := by
  rw [ArrSet.carve sub hsub compactArrs_nodup hnd] at hm
  simpa only [compactEmpFrame, sep_emp, sep_assoc] using hm

private theorem compact_carve_close {hp : BitVec 64} (h : FullHdr) {h' : FullHdr}
    {sub : List ArrayFieldTag} (vs : ArrVals) {vs' : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    (hsub : sub ⊆ compactArrs) (hnd : sub.Nodup) (hcfg : h.CfgEq h')
    (heq : ∀ a ∈ compactArrs, a ∉ sub → vs' a = vs a)
    (hm' : (Eq (h'.At hp) ⋆ ArrSet h sub vs' ⋆
      (ArrSet h (compactArrs.filter (· ∉ sub)) vs ⋆ R)) m') :
    (Eq (h'.At hp) ⋆ ArrSet h' compactArrs vs' ⋆ compactEmpFrame hp h' ⋆ R) m' := by
  have hsub_h : ArrSet h sub vs' = ArrSet h' sub vs' := ArrSet.congr_hdr hcfg
  have hrest_v :
      ArrSet h (compactArrs.filter (· ∉ sub)) vs =
      ArrSet h' (compactArrs.filter (· ∉ sub)) vs' := by
    rw [ArrSet.congr_hdr hcfg]
    exact ArrSet.congr_vals fun a ha =>
      (heq a (List.mem_filter.mp ha).1 (by simpa using (List.mem_filter.mp ha).2)).symm
  rw [hsub_h, hrest_v] at hm'
  rw [ArrSet.carve sub hsub compactArrs_nodup hnd]
  simpa only [compactEmpFrame, sep_emp, sep_assoc] using hm'

private theorem compactFlushCall_emp_of_spec {Γ : Env}
    (hFlush : Γ.Has "kissat_compact_flush_trail" compactFlushSpec) :
    Γ.Has "kissat_compact_flush_trail" (compactFlushCallSpecWith compactEmpFrame) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, ext, vs, R, hg, hb, hdc, hlen, hw, hwat, hnd, hll, hfrok, hdm, hm, hQ⟩
  have hm0 := compact_carve_open compactFlushArrs_subset_compactArrs compactFlushArrs_nodup hm
  have hsub_len : ArrLensOk h compactFlushArrs vs := fun a ha =>
    hlen a (compactFlushArrs_subset_compactArrs ha)
  refine hFlush (hp, ()) m Q X
    ⟨h, F0, ext, vs, ArrSet h (compactArrs.filter (· ∉ compactFlushArrs)) vs ⋆ R,
      hg, hb, hdc, hsub_len, hw, hwat, hnd, hdm, by simpa only [sep_assoc] using hm0, ?_⟩
  intro r h' ext' vs' m' hg' hw2a' hfr' hb' hlen' hw' hwat' hnd' hdm' href' hfred_eq hcl' hr hfu'
    h20 h1 hgu' hm'
  let vs_out : ArrVals :=
    { vs' with
      work_stk1 := vs.work_stk1, work_stk2 := vs.work_stk2, extend_stk := vs.extend_stk
      last_learned := vs.last_learned, frame_dec := vs.frame_dec, walk_best := vs.walk_best }
  have heq_sub : ∀ a ∈ compactFlushArrs, vs_out a = vs' a := fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)
  have heq_out : ∀ a ∈ compactArrs, a ∉ compactFlushArrs → vs_out a = vs a := fun a ha hnot => by
    cases a <;> first | rfl | exact absurd ha (by decide) | exact absurd (by decide) hnot
  have hlen_out : ArrLensOk h' compactArrs vs_out := fun a ha => by
    by_cases hmem : a ∈ compactFlushArrs
    · rw [heq_sub a hmem]; exact hlen' a hmem
    · rw [heq_out a ha hmem, (CompactCfgCompat.of_cfgEq hfr'.cfg).expectedArrLen_eq a]
      exact hlen a ha
  have hw_out : ∃ F_cur', CoreWitnessInv F0 F_cur' h' vs_out := by
    obtain ⟨F_cur', hcw⟩ := hw'
    exact ⟨F_cur', { hcw with
      ext_sound := hcw.ext_sound, arena := hcw.arena, watches := hcw.watches }⟩
  have hnd_out : ArenaVarsNodup h'.arena_len.toNat vs_out.arena := hnd'
  have hll_out : LastLearnedWf h'.arena_len.toNat vs_out.arena vs_out.last_learned := fun i hi => by
    have h0 := hll i hi
    dsimp only [LastLearnedWf] at h0 ⊢
    rwa [href']
  have hfr_out : FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs_out.arena :=
    hfrok.imp (fun h0 => hfred_eq.trans h0) (fun hm_in => by
      change h'.first_reducible.toNat ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat
      rwa [hfred_eq, href'])
  rw [← ArrSet.congr_vals heq_sub] at hm'
  have hm_out : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
      ArrSet h' compactArrs vs_out ⋆ compactEmpFrame hp h' ⋆ R) m' := by
    have hrest_v :
        ArrSet h (compactArrs.filter (· ∉ compactFlushArrs)) vs =
        ArrSet h' (compactArrs.filter (· ∉ compactFlushArrs)) vs_out := by
      rw [ArrSet.congr_hdr hfr'.cfg]
      exact ArrSet.congr_vals fun a ha =>
        (heq_out a (List.mem_filter.mp ha).1 (by simpa using (List.mem_filter.mp ha).2)).symm
    rw [hrest_v] at hm'
    rw [ArrSet.carve compactFlushArrs compactFlushArrs_subset_compactArrs
      compactArrs_nodup (by decide)]
    simpa only [compactEmpFrame, sep_emp, sep_assoc] using hm'
  exact hQ r h' ext' vs_out m' hg' hw2a' hfr' hb' hlen_out heq_out hw_out
    (Proofs.Dense.denseWatchLargeOk_congr hwat' rfl rfl rfl rfl rfl rfl rfl)
    hnd_out hll_out hfr_out hdm' hcl' hr hfu' h20 h1 hgu' hm_out

private theorem compactAssignMapCall_emp_of_spec {Γ : Env}
    (hMap : Γ.Has "kissat_compact_assign_map" compactAssignMapSpec) :
    Γ.Has "kissat_compact_assign_map" (compactAssignMapCallSpecWith compactEmpFrame) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, R, hok, hlen, hm, hQ⟩
  have hm0 := compact_carve_open_noext compactAssignMapArrs_sub (by decide) hm
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hm0
  refine hMap (hp, ()) m Q X
    ⟨h, vs.values, vs.flags, vs.level, vs.work_stk1, vs.work_stk2,
      ArrSet h (compactArrs.filter (· ∉ [.values, .flags, .level, .work_stk1, .work_stk2])) vs ⋆
        R,
      hok, by simpa only [sep_assoc] using hm0, ?_⟩
  intro ncv ws1' ws2' m' hws1' hws2' hbij huniq hm'
  let vs' := { vs with work_stk1 := ws1', work_stk2 := ws2' }
  have hm'' : (Eq (h.At hp) ⋆ ArrSet h compactArrs vs' ⋆ compactEmpFrame hp h ⋆ R) m' := by
    refine compact_carve_close h vs compactAssignMapArrs_sub (by decide) rfl
      (fun a _ ha => by cases a <;> first | rfl | exact absurd (by decide) ha) ?_
    simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc, vs'] using hm'
  exact hQ ncv ws1' ws2' m' hws1' hws2' hbij huniq hm''

private theorem compactRecordExtCall_emp_of_spec {Γ : Env}
    (hExt : Γ.Has "kissat_compact_record_extend" compactRecordExtSpec) :
    Γ.Has "kissat_compact_record_extend" (compactRecordExtCallSpecWith compactEmpFrame) := by
  rintro ⟨hp, old_cv, ncv, ⟨⟩⟩ m Q X ⟨h, vs, R, hok, hlen, hm, hQ⟩
  have hm0 := compact_carve_open_noext compactRecordExtArrs_sub (by decide) hm
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hm0
  refine hExt (hp, old_cv, ncv, ()) m Q X
    ⟨h, vs.values, vs.level, vs.work_stk2, vs.extend_stk,
      ArrSet h (compactArrs.filter (· ∉ [.values, .level, .work_stk2, .extend_stk])) vs ⋆ R,
      hok, by simpa only [sep_assoc] using hm0, ?_⟩
  intro ok elen' extStk' m' hext' hel' hfalse hm'
  let h' := h.set_extend_len elen'
  let vs' := { vs with extend_stk := extStk' }
  have hm'' : (Eq (h'.At hp) ⋆ ArrSet h' compactArrs vs' ⋆ compactEmpFrame hp h' ⋆ R) m' := by
    refine compact_carve_close h vs compactRecordExtArrs_sub (by decide) rfl
      (fun a _ ha => by cases a <;> first | rfl | exact absurd (by decide) ha) ?_
    simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc, h', vs'] using hm'
  exact hQ ok elen' extStk' m' hext' hel' hfalse hm''

private theorem compactMarkReasonsCall_emp_of_spec {Γ : Env}
    (hMark : Γ.Has "kissat_mark_reason_clauses_impl" markReasonsSpec) :
    Γ.Has "kissat_mark_reason_clauses_impl" (compactMarkReasonsCallSpecWith compactEmpFrame) := by
  rintro ⟨hp, set_flag, ⟨⟩⟩ m Q X ⟨h, vs, R, hpre, hlen, hm, hQ⟩
  have hm0 := compact_carve_open_noext compactMarkReasonsArrs_sub (by decide) hm
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hm0
  refine hMark (hp, set_flag, ()) m Q X
    ⟨h, vs.trail, vs.level, vs.reason, vs.frame_trail, vs.arena,
      ArrSet h (compactArrs.filter (· ∉ [.trail, .level, .reason, .frame_trail, .arena])) vs ⋆ R,
      hpre, by simpa only [sep_assoc] using hm0, ?_⟩
  intro m' hm'
  let ar' := markReasonsEff set_flag h vs.trail vs.level vs.reason vs.frame_trail vs.arena
  let vs' := { vs with arena := ar' }
  have hm'' : (Eq (h.At hp) ⋆ ArrSet h compactArrs vs' ⋆ compactEmpFrame hp h ⋆ R) m' := by
    refine compact_carve_close h vs compactMarkReasonsArrs_sub (by decide) rfl
      (fun a _ ha => by cases a <;> first | rfl | exact absurd (by decide) ha) ?_
    simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc, vs', ar'] using hm'
  exact hQ m' hm''

private theorem compactBinsCall_emp_of_spec {Γ : Env}
    (hBins : Γ.Has "kissat_compact_binaries" compactBinsSpec) :
    Γ.Has "kissat_compact_binaries" (compactBinsCallSpecWith compactEmpFrame) := by
  rintro ⟨hp, old_cv, ncv, ⟨⟩⟩ m Q X ⟨h, F_cur, inv, vs, R, hok, hbij, hwat, hlen, hm, hQ⟩
  have hm0 := compact_carve_open_noext compactBinsArrs_sub (by decide) hm
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hm0
  refine hBins (hp, old_cv, ncv, ()) m Q X
    ⟨h, F_cur, inv, vs.values, vs.level, vs.work_stk1, vs.watch_vec, vs.watch_stk,
      ArrSet h (compactArrs.filter (· ∉ [.values, .level, .work_stk1, .watch_vec, .watch_stk]))
        vs ⋆ R,
      hok, hbij, ⟨h.arena_len.toNat, vs.arena, hwat⟩,
      by simpa only [sep_assoc] using hm0, ?_⟩
  intro wu' nb' wvec' wstk' m' h' hwv' hws' hbin' hm'
  let vs' := { vs with watch_vec := wvec', watch_stk := wstk' }
  have hm'' : (Eq (h'.At hp) ⋆ ArrSet h' compactArrs vs' ⋆ compactEmpFrame hp h' ⋆ R) m' := by
    refine compact_carve_close h vs compactBinsArrs_sub (by decide) rfl
      (fun a _ ha => by cases a <;> first | rfl | exact absurd (by decide) ha) ?_
    simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc, vs'] using hm'
  exact hQ wu' nb' wvec' wstk' m' hwv' hws' hbin' hm''

private theorem compactDefragCall_emp_of_spec {Γ : Env}
    (hDefrag : Γ.Has "kissat_defrag_vectors" Learn.defragVectorsSpec) :
    Γ.Has "kissat_defrag_vectors" (compactDefragCallSpecWith compactEmpFrame) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, R, hok, hlay, hlen, hm, hQ⟩
  have hm0 := compact_carve_open_noext watchSortArrs_sub (by decide) hm
  refine hDefrag (hp, ()) m Q X
    ⟨h, vs, ArrSet h (compactArrs.filter (· ∉ Learn.watchSortArrays)) vs ⋆ R,
      hok, hlay, by simpa only [sep_assoc] using hm0, ?_⟩
  intro wvec' wstk' wsort' wlen' m' h' vs' hok' hlay' hnz hpres hm'
  have heq : ∀ a ∈ compactArrs, a ∉ Learn.watchSortArrays → vs' a = vs a := fun a _ ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hm'' : (Eq (h'.At hp) ⋆ ArrSet h' compactArrs vs' ⋆ compactEmpFrame hp h' ⋆ R) m' := by
    refine compact_carve_close h vs watchSortArrs_sub (by decide) rfl heq ?_
    rw [ArrSet.congr_hdr (show h.CfgEq h' from rfl)]
    simpa only [sep_assoc] using hm'
  exact hQ wvec' wstk' wsort' wlen' m' hok' hlay' hnz hpres hm''

private theorem compactArenaCall_emp_of_spec {Γ : Env}
    (hArena : Γ.Has "kissat_compact_arena" compactArenaSpec) :
    Γ.Has "kissat_compact_arena" (compactArenaCallSpecWith compactEmpFrame) := by
  rintro ⟨hp, old_cv, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, ncv, inv, vs, R, hpre, hlen, hm, hQ⟩
  have hm0 := compact_carve_open_noext compactArenaArrs_subset_compactArrs compactArenaArrs_nodup hm
  have har_eq :
      ArrSet h compactArenaArrs vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
       array (t := i32) h.level vs.level ⋆ array (t := i32) h.reason vs.reason ⋆
       array (t := i32) h.work_stk1 vs.work_stk1 ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
       array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.last_learned vs.last_learned ⋆
       array (t := i32) h.wsort vs.wsort) := by
    simp only [compactArenaArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]
  rw [har_eq] at hm0
  refine hArena (hp, old_cv, ()) m Q X
    ⟨h, F0, F_cur, ncv, inv, vs.arena, vs.values, vs.level, vs.reason, vs.work_stk1,
      vs.watch_vec, vs.watch_stk, vs.last_learned, vs.wsort,
      ArrSet h (compactArrs.filter (· ∉ compactArenaArrs)) vs ⋆ R,
      hpre, by simpa only [sep_assoc] using hm0, ?_⟩
  intro ast al' fred' ni' nr' wl' wu' nb' oom' ar' rsns' wvec' wstk' ll' ws' m' h' hpost hm'
  let vs' :=
    { vs with
      arena := ar', reason := rsns', watch_vec := wvec', watch_stk := wstk',
      last_learned := ll', wsort := ws' }
  have har_eq' :
      ArrSet h compactArenaArrs vs' =
      (array (t := i32) h.arena ar' ⋆ array (t := i8) h.values vs.values ⋆
       array (t := i32) h.level vs.level ⋆ array (t := i32) h.reason rsns' ⋆
       array (t := i32) h.work_stk1 vs.work_stk1 ⋆ array (t := i32) h.watch_vec wvec' ⋆
       array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.last_learned ll' ⋆
       array (t := i32) h.wsort ws') := by
    simp only [compactArenaArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc, vs']
  have hm'' : (Eq (h'.At hp) ⋆ ArrSet h' compactArrs vs' ⋆ compactEmpFrame hp h' ⋆ R) m' := by
    refine compact_carve_close h vs compactArenaArrs_subset_compactArrs
      compactArenaArrs_nodup rfl
      (fun a _ ha => by cases a <;> first | rfl | exact absurd (by decide) ha) ?_
    rw [har_eq']
    simpa only [sep_assoc] using hm'
  exact hQ ast al' fred' ni' nr' wl' wu' nb' oom' ar' rsns' wvec' wstk' ll' ws' m' hpost hm''

private theorem arrSet_congr_compat {h h' : FullHdr} (hc : CompactCfgCompat h h')
    {as : List ArrayFieldTag} {vs : ArrVals} :
    ArrSet h' as vs = ArrSet h as vs := by
  unfold ArrSet
  congr 1
  apply List.map_congr_left
  intro a _
  simp only [arrAtom_eq_array, hc.ptr_eq a]

private theorem compactVarsCall_emp_of_spec {Γ : Env}
    (hVars : Γ.Has "kissat_compact_variables" compactVarsSpec) :
    Γ.Has "kissat_compact_variables" (compactVarsCallSpecWith compactEmpFrame) := by
  rintro ⟨hp, old_cv, ncv, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hmv, hcv, hold, hncv, hte, hcl, hlen, hstk, hpos, hm, hQ⟩
  rw [ArrSet.carve compactVarsArrs compactVarsArrs_subset_compactArrs compactArrs_nodup (by decide)]
    at hm
  have hm0 : (Eq (h.At hp) ⋆ ArrSet h compactVarsArrs vs ⋆ swpSchedRegion h ⋆
      (ArrSet h (compactArrs.filter (· ∉ compactVarsArrs)) vs ⋆ R)) m := by
    simp only [compactEmpFrame, sep_emp, sep_assoc] at hm
    rw [← sep_assoc (ArrSet h (compactArrs.filter (· ∉ compactVarsArrs)) vs)
        (swpSchedRegion h) R,
      sep_comm (ArrSet h (compactArrs.filter (· ∉ compactVarsArrs)) vs) (swpSchedRegion h),
      sep_assoc (swpSchedRegion h)] at hm
    simpa only [sep_assoc] using hm
  have hsub_len : ArrLensOk h compactVarsArrs vs := fun a ha =>
    hlen a (compactVarsArrs_subset_compactArrs ha)
  refine hVars (hp, old_cv, ncv, ()) m Q X
    ⟨h, vs, ArrSet h (compactArrs.filter (· ∉ compactVarsArrs)) vs ⋆ R,
      hmv, hcv, hold, hncv, hte, hcl, hsub_len, hstk, hpos, hm0, ?_⟩
  intro tgt_asg bst_asg n_unass qsi' vs' m' h' hlens' hft' hfd' hfok' hval_lvl' hrsn' htrl'
    hws1' hws2' hgu' hm'
  let vs_out : ArrVals :=
    { vs' with
      watch_vec := vs.watch_vec, arena := vs.arena, watch_stk := vs.watch_stk
      heap := vs.heap, wsort := vs.wsort, delayed := vs.delayed
      extend_stk := vs.extend_stk, last_learned := vs.last_learned }
  have heq_sub : ∀ a ∈ compactVarsArrs, vs_out a = vs' a := fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)
  have heq_out : ∀ a ∈ compactArrs, a ∉ compactVarsArrs → vs_out a = vs a := fun a ha hnot => by
    cases a <;> first | rfl | exact absurd ha (by decide) | exact absurd (by decide) hnot
  have hcompat := compactVarsUpdHdr_compat (tgt_asg := tgt_asg) (bst_asg := bst_asg)
    (n_unass := n_unass) (qsi' := qsi') (show ncv.toNat ≤ h.max_vars.toNat by omega)
  have hlens_out : ArrLensOk h' compactArrs vs_out := fun a ha => by
    by_cases hmem : a ∈ compactVarsArrs
    · rw [heq_sub a hmem]; exact hlens' a hmem
    · rw [heq_out a ha hmem, hcompat.expectedArrLen_eq a]; exact hlen a ha
  have hm_out : (Eq (h'.At hp) ⋆ ArrSet h' compactArrs vs_out ⋆ swpSchedRegion h' ⋆
      compactEmpFrame hp h' ⋆ R) m' := by
    rw [← ArrSet.congr_vals heq_sub] at hm'
    have hrest_v :
        ArrSet h (compactArrs.filter (· ∉ compactVarsArrs)) vs =
        ArrSet h' (compactArrs.filter (· ∉ compactVarsArrs)) vs_out := by
      have heq_flt :
          ArrSet h' (compactArrs.filter (· ∉ compactVarsArrs)) vs =
          ArrSet h (compactArrs.filter (· ∉ compactVarsArrs)) vs :=
        arrSet_congr_compat hcompat
      rw [← heq_flt]
      exact ArrSet.congr_vals fun a ha =>
        (heq_out a (List.mem_filter.mp ha).1 (by simpa using (List.mem_filter.mp ha).2)).symm
    rw [hrest_v] at hm'
    rw [ArrSet.carve compactVarsArrs compactVarsArrs_subset_compactArrs
      compactArrs_nodup (by decide)]
    simp only [compactEmpFrame, sep_emp, sep_assoc]
    simp only [sep_assoc] at hm'
    rw [← sep_assoc (ArrSet h' (compactArrs.filter (· ∉ compactVarsArrs)) vs_out)
        (swpSchedRegion h') R,
      sep_comm (ArrSet h' (compactArrs.filter (· ∉ compactVarsArrs)) vs_out) (swpSchedRegion h'),
      sep_assoc (swpSchedRegion h')]
    exact hm'
  exact hQ tgt_asg bst_asg n_unass qsi' vs_out m' hlens_out heq_out hft' hfd' hfok'
    hval_lvl' hrsn' htrl' hws1' hws2' hgu' hm_out

private theorem compactQueueCall_emp_of_spec {Γ : Env}
    (hQueue : Γ.Has "kissat_compact_queue" compactQueueSpec) :
    Γ.Has "kissat_compact_queue" (compactQueueCallSpecWith compactEmpFrame) := by
  rintro ⟨hp, ncv, ⟨⟩⟩ m Q X ⟨h, vs, R, _, hok, hlen, hm, hQ⟩
  have hm0 := compact_carve_open_noext compactQueueArrs_sub (by decide) hm
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hm0
  refine hQueue (hp, ncv, ()) m Q X
    ⟨h, vs.q_stamp, vs.q_prev, vs.q_next, vs.wsort, vs.flags,
      ArrSet h (compactArrs.filter (· ∉ [.q_stamp, .q_prev, .q_next, .wsort, .flags])) vs ⋆ R,
      hok, by simpa only [sep_assoc] using hm0, ?_⟩
  intro qf' ql' qsi' qss' qcs' qs' qp' qn' ws' m' h' hqs' hqp' hqn' hws' hm'
  let vs' := { vs with q_stamp := qs', q_prev := qp', q_next := qn', wsort := ws' }
  have hm'' : (Eq (h'.At hp) ⋆ ArrSet h' compactArrs vs' ⋆ compactEmpFrame hp h' ⋆ R) m' := by
    refine compact_carve_close h vs compactQueueArrs_sub (by decide) rfl
      (fun a _ ha => by cases a <;> first | rfl | exact absurd (by decide) ha) ?_
    simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc, h', vs'] using hm'
  exact hQ qf' ql' qsi' qss' qcs' qs' qp' qn' ws' m' hqs' hqp' hqn' hws' hm''

private theorem compactHeapCall_emp_of_spec {Γ : Env}
    (hHeap : Γ.Has "kissat_compact_heap" compactHeapSpec) :
    Γ.Has "kissat_compact_heap" (compactHeapCallSpecWith compactEmpFrame) := by
  rintro ⟨hp, ncv, ⟨⟩⟩ m Q X ⟨h, vs, R, _, hok, hlen, hm, hQ⟩
  have hm0 := compact_carve_open_noext compactHeapArrs_sub (by decide) hm
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hm0
  refine hHeap (hp, ncv, ()) m Q X
    ⟨h, vs.score, vs.heap, vs.pos, vs.flags, vs.work_stk1,
      ArrSet h (compactArrs.filter (· ∉ [.score, .heap, .pos, .flags, .work_stk1])) vs ⋆ R,
      hok, by simpa only [sep_assoc] using hm0, ?_⟩
  intro hlen' hparr' ps' m' hhp' hps' hm'
  let h' := h.set_heap_len hlen'
  let vs' := { vs with heap := hparr', pos := ps' }
  have hm'' : (Eq (h'.At hp) ⋆ ArrSet h' compactArrs vs' ⋆ compactEmpFrame hp h' ⋆ R) m' := by
    refine compact_carve_close h vs compactHeapArrs_sub (by decide) rfl
      (fun a _ ha => by cases a <;> first | rfl | exact absurd (by decide) ha) ?_
    simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc, h', vs'] using hm'
  exact hQ hlen' hparr' ps' m' hhp' hps' hm''

public theorem compactRewatch_emp_of_spec {Γ : Env}
    (hRew : Γ.Has "kissat_rewatch_arena" rewatchArenaSpec) :
    Γ.Has "kissat_rewatch_arena" compactRewatchSpec := by
  rintro ⟨hp, dst, ⟨⟩⟩ m Q X
    ⟨h, F_cur, vs, R, hwb, hl, hdst, hdm, hnd, hsrch, hdwl, hnil, har, hwat, hgarb, hm, hQ⟩
  have hm0 := compact_carve_open_noext compactRewatchArrs_sub (by decide) hm
  have hsub_len : ArrLensOk h collectRewatchArrs vs := fun a ha =>
    hl a (compactRewatchArrs_sub ha)
  refine hRew (hp, dst, ()) m Q X
    ⟨h, F_cur, vs, ArrSet h (compactArrs.filter (· ∉ collectRewatchArrs)) vs ⋆ R,
      hwb, hsub_len, hdst, hdm, hnd, hsrch, hdwl, hnil, har, hwat, hgarb,
      by simpa only [sep_assoc] using hm0, ?_⟩
  intro ok ar' wvec' wstk' wsort' wlen' wu' oom' m' h' vs'_r hwb' hl' har' hwat' hperm hhdr
    hsrch' hdwl' ho0 ho1 hm'
  let vs' : ArrVals :=
    { vs with arena := ar', watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
  have hcfg : h.CfgEq h' := by
    dsimp only [h', collectRewatchHdr]; cases h; rfl
  have heq_sub : ∀ a ∈ collectRewatchArrs, vs' a = vs'_r a := fun a ha => by
    rcases (by simpa [collectRewatchArrs] using ha :
        a = .arena ∨ a = .values ∨ a = .level ∨ a = .watch_vec ∨ a = .watch_stk ∨ a = .wsort)
      with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have heq_out : ∀ a ∈ compactArrs, a ∉ collectRewatchArrs → vs' a = vs a := fun a _ hnot => by
    cases a <;> first | rfl | exact absurd (by decide) hnot
  have hl_out : ArrLensOk h' compactArrs vs' := fun a ha => by
    by_cases hmem : a ∈ collectRewatchArrs
    · rw [heq_sub a hmem]; exact hl' a hmem
    · rw [heq_out a ha hmem, (CompactCfgCompat.of_cfgEq hcfg).expectedArrLen_eq a]
      exact hl a ha
  rw [← ArrSet.congr_vals heq_sub, ArrSet.congr_hdr hcfg.symm] at hm'
  have hm'' : (Eq (h'.At hp) ⋆ ArrSet h' compactArrs vs' ⋆ compactEmpFrame hp h' ⋆ R) m' :=
    compact_carve_close h vs compactRewatchArrs_sub (by decide) hcfg heq_out
      (by simpa only [ArrSet.congr_hdr hcfg.symm, sep_assoc] using hm')
  have hdwl_out : DenseWatchLargeOk h' vs' := by
    refine Proofs.Dense.denseWatchLargeOk_congr hdwl' rfl rfl rfl rfl ?_ ?_ ?_
    · exact heq_sub .arena (by decide)
    · exact heq_sub .watch_vec (by decide)
    · exact heq_sub .watch_stk (by decide)
  exact hQ ok ar' wvec' wstk' wsort' wlen' wu' oom' m' hwb' hl_out har' hwat' hperm hhdr
    hsrch' hdwl_out ho0 ho1 hm''

/-- Build empty-frame `CompactCallees Γ compactEmpFrame` from canonical upstream and intra-segment
contracts. -/
public theorem compactCallees_emp {Γ : Env}
    (hfl : Γ.Has "kissat_compact_flush_trail" compactFlushSpec)
    (hmp : Γ.Has "kissat_compact_assign_map" compactAssignMapSpec)
    (hre : Γ.Has "kissat_compact_record_extend" compactRecordExtSpec)
    (hmr : Γ.Has "kissat_mark_reason_clauses_impl" markReasonsSpec)
    (hbn : Γ.Has "kissat_compact_binaries" compactBinsSpec)
    (hdf : Γ.Has "kissat_defrag_vectors" Learn.defragVectorsSpec)
    (har : Γ.Has "kissat_compact_arena" compactArenaSpec)
    (hvr : Γ.Has "kissat_compact_variables" compactVarsSpec)
    (hqu : Γ.Has "kissat_compact_queue" compactQueueSpec)
    (hhp : Γ.Has "kissat_compact_heap" compactHeapSpec)
    (hrw : Γ.Has "kissat_rewatch_arena" rewatchArenaSpec) :
    CompactCallees Γ compactEmpFrame :=
  { frame := compactFrameOk_emp
    frame_clr := fun _ _ _ h => h
    flush := compactFlushCall_emp_of_spec hfl
    map := compactAssignMapCall_emp_of_spec hmp
    ext := compactRecordExtCall_emp_of_spec hre
    markReasons := compactMarkReasonsCall_emp_of_spec hmr
    bins := compactBinsCall_emp_of_spec hbn
    defrag := compactDefragCall_emp_of_spec hdf
    arena := compactArenaCall_emp_of_spec har
    vars := compactVarsCall_emp_of_spec hvr
    queue := compactQueueCall_emp_of_spec hqu
    heap := compactHeapCall_emp_of_spec hhp
    rewatch := compactRewatch_emp_of_spec hrw }

end LeanQbe.T.Examples.Kissat.Proofs.Compact
