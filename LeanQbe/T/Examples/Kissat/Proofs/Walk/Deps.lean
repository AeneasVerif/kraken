/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_assign
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_binary_watches
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_watch_large_clauses
public import LeanQbe.T.Examples.Kissat.Spec.Decide.kissat_next_decision_variable
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_add
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_sub
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_mul
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_div
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_from_u64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_to_u64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.kissat_nlogpown
public import LeanQbe.T.Examples.Kissat.Spec.Forward.kissat_forward_flush_large
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_search_propagate
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_get_watermark
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch
public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_enter_dense
public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_fit_cbval
public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_effort
public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_init_values
public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_collect_clauses
public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_connect_occurrences
public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_break_value
public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_pick_literal
public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_flip_literal
public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_save_minimum
public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_run
public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_warmup
public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk
public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_rephase
public import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas

/-!
# `Spec.Walk` `XFree` Witnesses, `walkPropBeyondSpec` & `ArrSet` Callee Bridges
(`Proofs.Walk.Deps`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`,
`framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Walk

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Decide
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Walk
open LeanQbe.T.Examples.Kissat.Proofs.Tiers

/-! ## 1. External & Local `Spec.XFree` Witnesses -/

public theorem f64uAddSpec_xfree : Spec.XFree f64uAddSpec := by xfree
public theorem f64uSubSpec_xfree : Spec.XFree f64uSubSpec := by xfree
public theorem f64uMulSpec_xfree : Spec.XFree f64uMulSpec := by xfree
public theorem f64uDivSpec_xfree : Spec.XFree f64uDivSpec := by xfree
public theorem f64uFromU64Spec_xfree : Spec.XFree f64uFromU64Spec := by xfree
public theorem f64uToU64Spec_xfree : Spec.XFree f64uToU64Spec := by xfree
public theorem kissatNlogpownSpec_xfree : Spec.XFree kissatNlogpownSpec := by xfree

public theorem arenaNextSpec_xfree : Spec.XFree arenaNextSpec := by xfree
public theorem pushWatchSpec_xfree : Spec.XFree pushWatchSpec := by xfree
public theorem getWatermarkSpec_xfree : Spec.XFree Spec.Tiers.getWatermarkSpec := by xfree
public theorem searchPropagateSpec_xfree : Spec.XFree searchPropagateSpec := by xfree
public theorem flushBinaryWatchesSpec_xfree : Spec.XFree flushBinaryWatchesSpec := by xfree
public theorem forwardFlushLargeSpec_xfree : Spec.XFree forwardFlushLargeSpec := by xfree
public theorem watchLargeClausesSpec_xfree : Spec.XFree watchLargeClausesSpec := by xfree
public theorem nextDecVarSpec_xfree : Spec.XFree nextDecVarSpec := by xfree
public theorem assignSpec_xfree : Spec.XFree assignSpec := by xfree
public theorem backtrackSpec_xfree : Spec.XFree backtrackSpec := by xfree

public theorem walkEnterDenseSpec_xfree : Spec.XFree walkEnterDenseSpec := by xfree
public theorem walkFitCbvalSpec_xfree : Spec.XFree walkFitCbvalSpec := by xfree
public theorem walkEffortSpec_xfree : Spec.XFree walkEffortSpec := by xfree
public theorem walkInitValuesSpec_xfree : Spec.XFree walkInitValuesSpec := by xfree
public theorem walkCollectClausesSpec_xfree : Spec.XFree walkCollectClausesSpec := by xfree
public theorem walkConnectOccsSpec_xfree : Spec.XFree walkConnectOccsSpec := by xfree
public theorem walkBreakValueSpec_xfree : Spec.XFree walkBreakValueSpec := by xfree
public theorem walkPickLiteralSpec_xfree : Spec.XFree walkPickLiteralSpec := by xfree
public theorem walkFlipLiteralSpec_xfree : Spec.XFree walkFlipLiteralSpec := by xfree
public theorem walkSaveMinSpec_xfree : Spec.XFree walkSaveMinSpec := by xfree
public theorem walkRunSpec_xfree : Spec.XFree walkRunSpec := by xfree
public theorem warmupSpec_xfree : Spec.XFree warmupSpec := by xfree
public theorem walkSpec_xfree : Spec.XFree walkSpec := by xfree
public theorem rephaseSpec_xfree : Spec.XFree rephaseSpec := by xfree

/-! ## 2. Footprint `Subset` & `Nodup` Facts -/

/-- Exact `19`-array footprint of `kissat_propagate_beyond_conflicts`. -/
@[expose] public def walkPropBeyondArrs : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos,
   .watch_vec, .arena, .watch_stk, .phases, .q_prev, .q_next, .q_stamp,
   .heap, .pos, .score, .glue_used, .wsort, .delayed]

public theorem walkPropBeyondArrs_nodup : walkPropBeyondArrs.Nodup := by decide
public theorem walkPropBeyondArrs_sub_warmup : walkPropBeyondArrs ⊆ walkWarmupArrs := by decide
public theorem nextDecVarArrs_sub_warmup : nextDecVarArrs ⊆ walkWarmupArrs := by decide

/-- Exact `7`-array footprint of `kissat_assign`. -/
@[expose] public def walkAssignArrs : List ArrayFieldTag :=
  [.values, .phases, .flags, .level, .reason, .trail, .trail_pos]

/-- Exact `13`-array footprint of `kissat_backtrack`. -/
@[expose] public def walkBacktrackArrs : List ArrayFieldTag :=
  [.values, .phases_target, .phases_best, .flags, .level, .reason, .trail, .trail_pos,
   .q_stamp, .frame_trail, .heap, .pos, .score]

/-- Exact `6`-array footprint of `kissat_watch_large_clauses`. -/
@[expose] public def walkWatchLargeArrs : List ArrayFieldTag :=
  [.arena, .values, .level, .watch_vec, .watch_stk, .wsort]

public theorem walkAssignArrs_nodup : walkAssignArrs.Nodup := by decide
public theorem walkBacktrackArrs_nodup : walkBacktrackArrs.Nodup := by decide
public theorem walkWatchLargeArrs_nodup : walkWatchLargeArrs.Nodup := by decide
public theorem collectFlushArrs_nodup : collectFlushArrs.Nodup := by decide
public theorem watchPushArrs_nodup : watchPushArrs.Nodup := by decide

public theorem walkAssignArrs_sub_warmup : walkAssignArrs ⊆ walkWarmupArrs := by decide
public theorem walkBacktrackArrs_sub_warmup : walkBacktrackArrs ⊆ walkWarmupArrs := by decide
public theorem walkBacktrackArrs_sub_walk : walkBacktrackArrs ⊆ walkArrs := by decide
public theorem walkWarmupArrs_sub_walk : walkWarmupArrs ⊆ walkArrs := by decide
public theorem walkRunArrs_sub_walk : walkRunArrs ⊆ walkArrs := by decide

public theorem watchPushArrs_sub_enterDense : watchPushArrs ⊆ walkEnterDenseArrs := by decide
public theorem collectFlushArrs_sub_enterDense : collectFlushArrs ⊆ walkEnterDenseArrs := by decide
public theorem walkEnterDenseArrs_sub_walkRun : walkEnterDenseArrs ⊆ walkRunArrs := by decide
public theorem propSearchArrs_sub_walkRun : propSearchArrs ⊆ walkRunArrs := by decide
public theorem walkWatchLargeArrs_sub_walkRun : walkWatchLargeArrs ⊆ walkRunArrs := by decide
public theorem walkInitValsArrs_sub_walkRun : walkInitValsArrs ⊆ walkRunArrs := by decide
public theorem walkCollectArrs_sub_walkRun : walkCollectArrs ⊆ walkRunArrs := by decide
public theorem walkFitCbvalArrs_sub_walkRun : walkFitCbvalArrs ⊆ walkRunArrs := by decide
public theorem walkConnectArrs_sub_walkRun : walkConnectArrs ⊆ walkRunArrs := by decide
public theorem walkPickArrs_sub_walkRun : walkPickArrs ⊆ walkRunArrs := by decide
public theorem walkFlipArrs_sub_walkRun : walkFlipArrs ⊆ walkRunArrs := by decide
public theorem walkSaveMinArrs_sub_walkRun : walkSaveMinArrs ⊆ walkRunArrs := by decide
public theorem walkBreakArrs_sub_pick : walkBreakArrs ⊆ walkPickArrs := by decide

/-! ## 3. Small-Footprint `kissat_propagate_beyond_conflicts` (`walkPropBeyondSpec`) -/

/-- Exact `14`-field header update performed by `kissat_propagate_beyond_conflicts`. -/
@[expose] public noncomputable def walkPropBeyondHdr (h : FullHdr)
    (te' prop' unass' unfl' wlen' wu' fuel' oom' st' qsi' qss' qf' ql' hl' : BitVec 64) :
    FullHdr :=
  (((((((((((((h.set_trail_end te').set_propagated prop').set_unassigned unass').set_unflushed
    unfl').set_wlen wlen').set_wusable wu').set_fuel fuel').set_oom oom').set_search_ticks
    st').set_q_search_idx qsi').set_q_search_stamp qss').set_q_first qf').set_q_last
    ql').set_heap_len hl'

/-- Small-footprint `M6HdrExt + walkPropBeyondArrs` contract for
`kissat_propagate_beyond_conflicts`. -/
@[expose] public def walkPropBeyondSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64)) (h : FullHdr)
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ h.delayed_cap.toNat < dimacsBound ∧
      ArrLensOk h walkPropBeyondArrs vs ∧ CoreWitnessInv F0 F_cur h vs ∧
      DenseWatchLargeOk h vs ∧ ArenaVarsNodup h.arena_len.toNat vs.arena ∧ h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h walkPropBeyondArrs vs ⋆ R) m ∧
      ∀ (te' prop' unass' unfl' wlen' wu' fuel' oom' st' qsi' qss' qf' ql' hl' r : BitVec 64)
        (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        let h' := walkPropBeyondHdr h te' prop' unass' unfl' wlen' wu' fuel' oom' st'
          qsi' qss' qf' ql' hl'
        M6Geom hp ext' → DenseHdrBounds h' → ArrLensOk h' walkPropBeyondArrs vs' →
        (∀ a, a ∉ walkPropBeyondArrs → vs' a = vs a) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        CoreWitnessInv F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        ArenaPermEq h.arena_len.toNat vs.arena vs'.arena →
        h'.fuel.toNat ≤ h.fuel.toNat → (r = 0#64 ∨ r = 2#64) →
        (r = 0#64 → prop' = te') →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' walkPropBeyondArrs vs' ⋆ R)
          m' →
        Q (r, ()) m'

public theorem walkPropBeyondSpec_xfree : Spec.XFree walkPropBeyondSpec := by xfree

/-! ## 4. `ArrSet` Wrappers for `Backtrack` & `Forward`/`Dense` Callees -/

/-- `ArrSet`-indexed wrapper for `Spec.Backtrack.assignSpec` over any `as ⊇ walkAssignArrs`. -/
@[expose] public def assignArrSetSpec (as : List ArrayFieldTag) : Spec [i64, i32, i32] [] :=
  fun (hp, lit, rsn, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      AssignOk h vs.values vs.phases vs.flags vs.level vs.reason vs.trail vs.trail_pos ∧
      BitVec.ofNat 32 h.cur_level.toNat ≠ 0#32 ∧
      (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ R) m ∧
      if h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
          vs.values[lit.toNat]?.getD 0#8 ≠ 0#8 then
        Q () m
      else
        ∀ m',
          (Eq ((assignHdrSet h lit vs.flags (BitVec.ofNat 32 h.cur_level.toNat)).At hp) ⋆
            ArrSet (assignHdrSet h lit vs.flags (BitVec.ofNat 32 h.cur_level.toNat)) as
              (walkAssignVals h vs lit rsn) ⋆ R) m' →
          Q () m'

private theorem walkAssignMem_eq_arrSet (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) :
    (AssignMem hp h vs.values vs.phases vs.flags vs.level vs.reason vs.trail vs.trail_pos ⋆ R) =
    (Eq (h.At hp) ⋆ ArrSet h walkAssignArrs vs ⋆ R) := by
  simp only [AssignMem, ArrSet, walkAssignArrs, List.map, ArrSet.sepL, arrAtom, sep_emp]
  ac_rfl

public theorem assignArrSetSpec_of_spec {Γ : Env} {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : walkAssignArrs ⊆ as)
    (h : Γ.Has "kissat_assign" Backtrack.assignSpec) :
    Γ.Has "kissat_assign" (assignArrSetSpec as) := by
  rintro ⟨hp, lit, rsn, ⟨⟩⟩ m Q X ⟨hdr, vs, R, hok, hnz, hm, hQ⟩
  have hm1 := walk_carve hsub hnd walkAssignArrs_nodup hm
  rw [← walkAssignMem_eq_arrSet hp hdr vs] at hm1
  have hcond_lvl :
      (hdr.cur_vars.toNat ≤ lit.toNat / 2 ∨ hdr.max_vars.toNat ≤ hdr.trail_end.toNat ∨
        vs.values[lit.toNat]?.getD 0#8 ≠ 0#8 ∨ BitVec.ofNat 32 hdr.cur_level.toNat ≠ 0#32) :=
    Or.inr (Or.inr (Or.inr hnz))
  refine h (hp, lit, rsn, ()) m Q X
    ⟨hdr, vs.values, vs.phases, vs.flags, vs.level, vs.reason, vs.trail, vs.trail_pos,
      ArrSet hdr (as.filter (· ∉ walkAssignArrs)) vs ⋆ R, hok, ?_⟩
  dsimp only
  simp only [hcond_lvl, ↓reduceIte]
  refine ⟨by simpa only [sep_assoc] using hm1, ?_⟩
  split
  · simp only [*, ↓reduceIte] at hQ ⊢; exact hQ
  · rename_i hcond
    simp only [hcond, ↓reduceIte] at hQ
    intro m' hm'
    refine hQ m' ?_
    have hcfg : hdr.CfgEq (assignHdrSet hdr lit vs.flags
        (BitVec.ofNat 32 hdr.cur_level.toNat)) := by cases hdr; rfl
    refine walk_merge hsub hnd walkAssignArrs_nodup hcfg (vs := vs)
      (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) ?_
    unfold assignPostMem at hm'
    rw [← walkAssignMem_eq_arrSet]
    exact hm'

/-- `ArrSet`-indexed wrapper for `Spec.Backtrack.backtrackSpec` over any `as ⊇ walkBacktrackArrs`.
-/
@[expose] public def backtrackArrSetSpec (as : List ArrayFieldTag) : Spec [i64, i64] [] :=
  fun (hp, target_lvl, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      BacktrackOk h vs.values vs.phases_target vs.phases_best vs.flags vs.level vs.reason
        vs.trail vs.trail_pos vs.q_stamp vs.frame_trail vs.heap vs.pos vs.score target_lvl ∧
      (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ R) m ∧
      if h.cur_level.toNat ≤ target_lvl.toNat then
        Q () m
      else
        ∀ ta' ba' hl' unass' qsi' qss' te' prop'
          (vals' ptgt' pbst' : List (BitVec 8)) (lvl' rsns' trl' tpos' hp' ps' : List (BitVec 32))
          m',
          let h' := backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop' target_lvl
          let vs' : ArrVals :=
            { vs with
              values := vals', phases_target := ptgt', phases_best := pbst',
              level := lvl', reason := rsns', trail := trl', trail_pos := tpos',
              heap := hp', pos := ps' }
          BacktrackPost h vs.values vs.phases_target vs.phases_best vs.level vs.reason
            vs.trail vs.trail_pos vs.frame_trail vs.heap vs.pos target_lvl
            hl' unass' qsi' qss' te' prop' vals' ptgt' pbst' lvl' rsns' trl' tpos' hp' ps' →
          (Eq (h'.At hp) ⋆ ArrSet h' as vs' ⋆ R) m' → Q () m'

private theorem walkBacktrackMem_eq_arrSet (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) :
    (BacktrackMem hp h vs.values vs.phases_target vs.phases_best vs.flags vs.level vs.reason
      vs.trail vs.trail_pos vs.q_stamp vs.frame_trail vs.heap vs.pos vs.score ⋆ R) =
    (Eq (h.At hp) ⋆ ArrSet h walkBacktrackArrs vs ⋆ R) := by
  simp only [BacktrackMem, ArrSet, walkBacktrackArrs, List.map, ArrSet.sepL, arrAtom, sep_emp,
    array64_eq_array]
  ac_rfl

public theorem backtrackArrSetSpec_of_spec {Γ : Env} {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : walkBacktrackArrs ⊆ as)
    (h : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec) :
    Γ.Has "kissat_backtrack" (backtrackArrSetSpec as) := by
  rintro ⟨hp, target_lvl, ⟨⟩⟩ m Q X ⟨hdr, vs, R, hok, hm, hQ⟩
  have hm1 := walk_carve hsub hnd walkBacktrackArrs_nodup hm
  rw [← walkBacktrackMem_eq_arrSet hp hdr vs] at hm1
  refine h (hp, target_lvl, ()) m Q X
    ⟨hdr, vs.values, vs.phases_target, vs.phases_best, vs.flags, vs.level, vs.reason,
      vs.trail, vs.trail_pos, vs.q_stamp, vs.frame_trail, vs.heap, vs.pos, vs.score,
      ArrSet hdr (as.filter (· ∉ walkBacktrackArrs)) vs ⋆ R, hok, ?_, ?_⟩
  · simpa only [sep_assoc] using hm1
  · dsimp only
    split
    · simp only [*, ↓reduceIte] at hQ ⊢; exact hQ
    · rename_i hcond
      simp only [hcond, ↓reduceIte] at hQ
      intro ta' ba' hl' unass' qsi' qss' te' prop'
        vals' ptgt' pbst' lvl' rsns' trl' tpos' hp' ps' m' hpost hm'
      refine hQ ta' ba' hl' unass' qsi' qss' te' prop'
        vals' ptgt' pbst' lvl' rsns' trl' tpos' hp' ps' m' hpost ?_
      have hcfg : hdr.CfgEq (backtrackHdrSet hdr ta' ba' hl' unass' qsi' qss' te' prop'
          target_lvl) := by
        cases hdr; rfl
      refine walk_merge hsub hnd walkBacktrackArrs_nodup hcfg (vs := vs)
        (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) ?_
      rw [← walkBacktrackMem_eq_arrSet]
      exact hm'

/-- `ArrSet`-indexed wrapper for `Spec.Forward.forwardFlushLargeSpec` over `walkEnterDenseArrs`. -/
@[expose] public def forwardFlushLargeEnterDenseSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      WalkHdrBounds h ∧ ArrLensOk h walkEnterDenseArrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      (Eq (h.At hp) ⋆ ArrSet h walkEnterDenseArrs vs ⋆ R) m ∧
      ∀ (wlen' wu' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        let h' := (h.set_wlen wlen').set_wusable wu'
        WalkHdrBounds h' → ArrLensOk h' walkEnterDenseArrs vs' →
        (∀ a, a ∉ watchPushArrs → vs' a = vs a) →
        WatchStackLayout h.cur_vars.toNat wlen'.toNat vs'.watch_vec vs'.watch_stk →
        (∀ l < 2 * h.cur_vars.toNat,
          Spec.Arena.arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
            (watchSize vs'.watch_vec l) = []) →
        (∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
          ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode
            ar vs.watch_vec vs.watch_stk →
          ModeWatchesInv F_cur h.cur_vars.toNat alen wlen'.toNat h.dense_mode
            ar vs'.watch_vec vs'.watch_stk) →
        (Eq (h'.At hp) ⋆ ArrSet h' walkEnterDenseArrs vs' ⋆ R) m' →
        Q () m'

private theorem walkPushMem_eq_arrSet (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) :
    (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort vs.wsort ⋆ R) =
    (Eq (h.At hp) ⋆ ArrSet h watchPushArrs vs ⋆ R) := by
  simp only [ArrSet, watchPushArrs, List.map, ArrSet.sepL, arrAtom, sep_emp]
  ac_rfl

public theorem forwardFlushLargeEnterDenseSpec_of_spec {Γ : Env}
    (h : Γ.Has "kissat_forward_flush_large" forwardFlushLargeSpec) :
    Γ.Has "kissat_forward_flush_large" forwardFlushLargeEnterDenseSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨hdr, vs, R, hb, hlen, hlay, hm, hQ⟩
  have hm1 := walk_carve watchPushArrs_sub_enterDense walkEnterDenseArrs_nodup
    watchPushArrs_nodup hm
  rw [← walkPushMem_eq_arrSet hp hdr vs] at hm1
  have hflok : FlushLargeOk hdr vs.watch_vec vs.watch_stk vs.wsort :=
    { max_vars_lt := hb.dense.max_vars_lt, wcap_lt := hb.dense.wcap_lt
      cur_vars_le := hb.dense.cur_vars_le, wlen_le := hb.dense.wlen_le
      wvec_len := hlen .watch_vec (by decide), wstk_len := hlen .watch_stk (by decide)
      wsort_len := hlen .wsort (by decide) }
  refine h (hp, ()) m Q X
    ⟨hdr, vs.watch_vec, vs.watch_stk, vs.wsort,
      ArrSet hdr (walkEnterDenseArrs.filter (· ∉ watchPushArrs)) vs ⋆ R,
      hflok, hlay, by simpa only [sep_assoc] using hm1, ?_⟩
  intro wlen' wu' wvec' wstk' wsort' m'
  dsimp only
  intro hflok' hlay' hnil' hmw' hm'
  let hdr' := (hdr.set_wlen wlen').set_wusable wu'
  let vs' : ArrVals :=
    ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
  have hcfg : hdr.CfgEq hdr' := by cases hdr; rfl
  have hun : ∀ a, a ∉ watchPushArrs → vs' a = vs a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hlen_sub : ArrLensOk hdr' watchPushArrs vs' := fun a ha => by
    rcases (by simpa [watchPushArrs] using ha :
      a = .watch_vec ∨ a = .watch_stk ∨ a = .wsort) with rfl | rfl | rfl
    · exact hflok'.wvec_len
    · exact hflok'.wstk_len
    · exact hflok'.wsort_len
  have hbd' : WalkHdrBounds hdr' :=
    { dense :=
        { max_vars_lt := by cases hdr; exact hflok'.max_vars_lt
          arena_cap_lt := by cases hdr; exact hb.dense.arena_cap_lt
          wcap_lt := by cases hdr; exact hflok'.wcap_lt
          cur_vars_le := by cases hdr; exact hflok'.cur_vars_le
          arena_len_le := by cases hdr; exact hb.dense.arena_len_le
          wlen_le := hflok'.wlen_le
          trail_end_le := by cases hdr; exact hb.dense.trail_end_le
          propagated_le := by cases hdr; exact hb.dense.propagated_le }
      scratch_cap_lt := by cases hdr; exact hb.scratch_cap_lt }
  refine hQ wlen' wu' vs' m' hbd' (walk_arrLensOk_merge hcfg hlen hlen_sub hun)
    hun hlay' hnil' hmw' ?_
  refine walk_merge watchPushArrs_sub_enterDense walkEnterDenseArrs_nodup watchPushArrs_nodup
    hcfg hun ?_
  rw [← walkPushMem_eq_arrSet hp hdr' vs']
  have hval_hdr : hdr'.watch_vec = hdr.watch_vec ∧ hdr'.watch_stk = hdr.watch_stk ∧
      hdr'.wsort = hdr.wsort := by cases hdr; exact ⟨rfl, rfl, rfl⟩
  have hvs_eq : vs'.watch_vec = wvec' ∧ vs'.watch_stk = wstk' ∧ vs'.wsort = wsort' :=
    ⟨rfl, rfl, rfl⟩
  rw [hval_hdr.1, hval_hdr.2.1, hval_hdr.2.2, hvs_eq.1, hvs_eq.2.1, hvs_eq.2.2]
  simpa only [sep_assoc] using hm'

/-- `ArrSet`-indexed wrapper for `Spec.Collect.flushBinaryWatchesSpec` over
`walkEnterDenseArrs`. -/
@[expose] public def flushBinaryWatchesEnterDenseSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      WalkHdrBounds h ∧ ArrLensOk h walkEnterDenseArrs vs ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
        h.dense_mode vs.arena vs.watch_vec vs.watch_stk ∧
      (Eq (h.At hp) ⋆ ArrSet h walkEnterDenseArrs vs ⋆ R) m ∧
      ∀ (wlen' wu' nb' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        let h' := collectFlushHdr h wlen' wu' nb'
        WalkHdrBounds h' → ArrLensOk h' walkEnterDenseArrs vs' →
        (∀ a, a ∉ watchPushArrs → vs' a = vs a) →
        BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk →
        (Eq (h'.At hp) ⋆ ArrSet h' walkEnterDenseArrs vs' ⋆ R) m' →
        Q () m'

public theorem flushBinaryWatchesEnterDenseSpec_of_spec {Γ : Env}
    (h : Γ.Has "kissat_flush_binary_watches" flushBinaryWatchesSpec) :
    Γ.Has "kissat_flush_binary_watches" flushBinaryWatchesEnterDenseSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨hdr, F_cur, vs, R, hb, hlen, hmw, hm, hQ⟩
  have hm1 := walk_carve collectFlushArrs_sub_enterDense walkEnterDenseArrs_nodup
    collectFlushArrs_nodup hm
  have hwb : WatchHdrBounds hdr :=
    { max_vars_lt := hb.dense.max_vars_lt, wcap_lt := hb.dense.wcap_lt
      cur_vars_le := hb.dense.cur_vars_le, wlen_le := hb.dense.wlen_le }
  refine h (hp, ()) m Q X
    ⟨hdr, F_cur, hdr.arena_len.toNat, vs.arena, vs,
      ArrSet hdr (walkEnterDenseArrs.filter (· ∉ collectFlushArrs)) vs ⋆ R,
      hwb, fun a ha => hlen a (collectFlushArrs_sub_enterDense ha), hmw,
      by simpa only [sep_assoc] using hm1, ?_⟩
  intro wvec' wstk' wsort' wlen' wu' nb' m'
  dsimp only
  intro hwb' hlen_sub hbin hm'
  let hdr' := collectFlushHdr hdr wlen' wu' nb'
  let vs' : ArrVals :=
    ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
  have hcfg : hdr.CfgEq hdr' := by cases hdr; rfl
  have hun_c : ∀ a, a ∉ collectFlushArrs → vs' a = vs a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hun_w : ∀ a, a ∉ watchPushArrs → vs' a = vs a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hbd' : WalkHdrBounds hdr' :=
    { dense :=
        { max_vars_lt := hwb'.max_vars_lt, arena_cap_lt := hb.dense.arena_cap_lt
          wcap_lt := hwb'.wcap_lt, cur_vars_le := hwb'.cur_vars_le
          arena_len_le := hb.dense.arena_len_le, wlen_le := hwb'.wlen_le
          trail_end_le := hb.dense.trail_end_le, propagated_le := hb.dense.propagated_le }
      scratch_cap_lt := hb.scratch_cap_lt }
  refine hQ wlen' wu' nb' vs' m' hbd'
    (walk_arrLensOk_merge hcfg hlen hlen_sub hun_c) hun_w hbin ?_
  exact walk_merge collectFlushArrs_sub_enterDense walkEnterDenseArrs_nodup
    collectFlushArrs_nodup hcfg hun_c (by simpa only [sep_assoc] using hm')

/-- `ArrSet`-indexed wrapper for `Spec.Watch.pushWatchSpec` over `walkEnterDenseArrs`. -/
@[expose] public def pushWatchEnterDenseSpec : Spec [i64, i32, i32, i32, i32] [.bool] :=
  fun (hp, lit, w0, w1, cnt, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      WalkHdrBounds h ∧ ArrLensOk h walkEnterDenseArrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      (cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32) ∧
      (cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32) ∧
      (Eq (h.At hp) ⋆ ArrSet h walkEnterDenseArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (wlen' wu' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        let h' := pushWatchHdr h wlen' wu'
        WalkHdrBounds h' → ArrLensOk h' walkEnterDenseArrs vs' →
        (∀ a, a ∉ watchPushArrs → vs' a = vs a) →
        WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk →
        (∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
          watchSize vs'.watch_vec l = watchSize vs.watch_vec l ∧
          ∀ k < watchSize vs.watch_vec l,
            vs'.watch_stk[watchOff vs'.watch_vec l + k]? =
              vs.watch_stk[watchOff vs.watch_vec l + k]?) →
        (ok = true →
          lit.toNat < 2 * h.cur_vars.toNat ∧ (cnt.toNat = 1 ∨ cnt.toNat = 2) ∧
          watchSize vs'.watch_vec lit.toNat = watchSize vs.watch_vec lit.toNat + cnt.toNat ∧
          (∀ k < watchSize vs.watch_vec lit.toNat,
            vs'.watch_stk[watchOff vs'.watch_vec lit.toNat + k]? =
              vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?) ∧
          vs'.watch_stk[watchOff vs'.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat]? =
            some w0 ∧
          (cnt.toNat = 2 →
            vs'.watch_stk[watchOff vs'.watch_vec lit.toNat +
              watchSize vs.watch_vec lit.toNat + 1]? = some w1)) →
        (ok = false →
          (lit.toNat < 2 * h.cur_vars.toNat →
            watchSize vs'.watch_vec lit.toNat = watchSize vs.watch_vec lit.toNat ∧
            ∀ k < watchSize vs.watch_vec lit.toNat,
              vs'.watch_stk[watchOff vs'.watch_vec lit.toNat + k]? =
                vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?) ∧
          (2 * h.cur_vars.toNat ≤ lit.toNat ∨ (cnt.toNat ≠ 1 ∧ cnt.toNat ≠ 2) ∨
            (vs'.watch_vec = vs.watch_vec ∧ vs'.watch_stk = vs.watch_stk ∧ wlen' = h.wlen ∧
              wu' = h.wusable ∧ vs'.wsort = vs.wsort) ∨
            wu' = 0#64)) →
        (Eq (h'.At hp) ⋆ ArrSet h' walkEnterDenseArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

public theorem pushWatchEnterDenseSpec_of_spec {Γ : Env}
    (h : Γ.Has "kissat_push_watch" pushWatchSpec) :
    Γ.Has "kissat_push_watch" pushWatchEnterDenseSpec := by
  rintro ⟨hp, lit, w0, w1, cnt, ⟨⟩⟩ m Q X ⟨hdr, vs, R, hb, hlen, hlay, hc1, hc2, hm, hQ⟩
  have hm1 := walk_carve watchPushArrs_sub_enterDense walkEnterDenseArrs_nodup
    watchPushArrs_nodup hm
  have hwb : WatchHdrBounds hdr :=
    { max_vars_lt := hb.dense.max_vars_lt, wcap_lt := hb.dense.wcap_lt
      cur_vars_le := hb.dense.cur_vars_le, wlen_le := hb.dense.wlen_le }
  refine h (hp, lit, w0, w1, cnt, ()) m Q X
    ⟨hdr, vs, ArrSet hdr (walkEnterDenseArrs.filter (· ∉ watchPushArrs)) vs ⋆ R,
      hwb, fun a ha => hlen a (watchPushArrs_sub_enterDense ha), hlay, hc1, hc2,
      by simpa only [sep_assoc] using hm1, ?_⟩
  intro ok wvec' wstk' wsort' wlen' wu' m'
  dsimp only
  intro hwb' hlen_sub hlay' hother htrue hfalse hm'
  let hdr' := pushWatchHdr hdr wlen' wu'
  let vs' : ArrVals :=
    ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
  have hcfg : hdr.CfgEq hdr' := by cases hdr; rfl
  have hun : ∀ a, a ∉ watchPushArrs → vs' a = vs a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hbd' : WalkHdrBounds hdr' :=
    { dense :=
        { max_vars_lt := hwb'.max_vars_lt, arena_cap_lt := hb.dense.arena_cap_lt
          wcap_lt := hwb'.wcap_lt, cur_vars_le := hwb'.cur_vars_le
          arena_len_le := hb.dense.arena_len_le, wlen_le := hwb'.wlen_le
          trail_end_le := hb.dense.trail_end_le, propagated_le := hb.dense.propagated_le }
      scratch_cap_lt := hb.scratch_cap_lt }
  refine hQ ok wlen' wu' vs' m' hbd' (walk_arrLensOk_merge hcfg hlen hlen_sub hun)
    hun hlay' hother htrue hfalse ?_
  exact walk_merge watchPushArrs_sub_enterDense walkEnterDenseArrs_nodup
    watchPushArrs_nodup hcfg hun (by simpa only [sep_assoc] using hm')

/-- Framed `getWatermarkSpec` contract over `M6Geom` for `kissat_walk_effort`. -/
@[expose] public def walkEffortWmSpec : Spec [i64, i64] [i64] :=
  fun (hp, kind, ()) m Q _ =>
    ∃ (hdr : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      kind.toNat < 8 ∧ M6Geom hp ext ∧
      (Eq (hdr.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ (r : BitVec 64) (ext' : List (BitVec 64)) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        (Eq (hdr.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' → Q (r, ()) m'

public theorem walkEffortSpec_getWatermark_of_spec {Γ : Env}
    (h : Γ.Has "kissat_get_watermark" Spec.Tiers.getWatermarkSpec) :
    Γ.Has "kissat_get_watermark" walkEffortWmSpec := by
  rintro ⟨hp, kind, ⟨⟩⟩ m Q X ⟨hdr, ext, R, hlt, hm6, hm, hQ⟩
  refine h (hp, kind, ()) m Q X ?_
  dsimp only [Spec.Tiers.getWatermarkSpec]
  simp only [hlt, ite_true]
  rw [fullHdr_eq_switched_sep hdr hp] at hm
  refine ⟨false, ext, hdr.switched,
    (bytes hp ((FullHdr.toBytes hdr).take 560) ⋆
      bytes (hp + 568#64) ((FullHdr.toBytes hdr).drop 568)) ⋆ R,
    hlt, hm6.len, (fun hc => by cases hc), ?_, ?_⟩
  · rw [wmMem_false_eq]
    dsimp only [m6SwitchedOff] at hm ⊢
    framecalc using hm
  · intro r ext' m' hinit' heq' _ _ hm'
    rw [wmMem_false_eq] at hm'
    have hm1 : (Eq (hdr.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' := by
      rw [fullHdr_eq_switched_sep hdr hp]
      dsimp only [m6SwitchedOff] at hm' ⊢
      framecalc using hm'
    have hm6' : M6Geom hp ext' := ⟨hm6.cfg, hinit'.1⟩
    have hw2a' : M6ExtW2aRel ext ext' := fun hi =>
      ⟨hinit', fun _ _ _ => by rw [heq' hi]⟩
    exact hQ r ext' m' hm6' hw2a' hm1

/-- `ArrSet`-indexed wrapper for `Spec.PropSearch.searchPropagateSpec` over `walkRunArrs`. -/
@[expose] public def searchPropagateWalkRunSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ WalkHdrBounds h ∧ h.delayed_cap.toNat < dimacsBound ∧
      ArrLensOk h walkRunArrs vs ∧ CoreWitnessInv F0 F_cur h vs ∧
      DenseWatchLargeOk h vs ∧ ArenaVarsNodup h.arena_len.toNat vs.arena ∧ h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h walkRunArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        SearchPropPost true false 0xFFFFFFFF#64 F0 F_cur hp h h' ext ext' vs vs' r →
        (∀ a, a ∉ propSearchArrs → vs' a = vs a) →
        WalkHdrBounds h' →
        ArrLensOk h' walkRunArrs vs' →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' walkRunArrs vs' ⋆ R) m' →
        Q (r, ()) m'

public theorem searchPropagateWalkRunSpec_of_spec {Γ : Env}
    (h : Γ.Has "kissat_search_propagate" searchPropagateSpec) :
    Γ.Has "kissat_search_propagate" searchPropagateWalkRunSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, hdr, ext, vs, R, hm6, hb, hdel, hlen, hcw, hwat, hnd, hdm,
    hm, hQ⟩
  have hm0 : (Eq (hdr.At hp) ⋆ ArrSet hdr walkRunArrs vs ⋆
      (array64 (hp - 2304#64) ext ⋆ R)) m := by framecalc using hm
  have hc := walk_carve propSearchArrs_sub_walkRun walkRunArrs_nodup propSearchArrs_nodup hm0
  have hm1 : (PropSearchM6Mem hp hdr ext vs ⋆
      (ArrSet hdr (walkRunArrs.filter (· ∉ propSearchArrs)) vs ⋆ R)) m := by
    unfold PropSearchM6Mem
    framecalc using hc
  have hpsb : PropSearchHdrBounds hdr :=
    { dense := hb.dense, delayed_cap_lt := by unfold dimacsBound at hdel ⊢; omega }
  refine h (hp, ()) m Q X
    ⟨F0, F_cur, hdr, ext, vs, ArrSet hdr (walkRunArrs.filter (· ∉ propSearchArrs)) vs ⋆ R,
      hm6, hpsb, fun a ha => hlen a (propSearchArrs_sub_walkRun ha), hcw, fun _ => hwat,
      hnd, hdm, hm1, ?_⟩
  intro r hdr' ext' vs' m' hpost_fn _ hm'
  have hpost := hpost_fn hwat
  have hun : ∀ a, a ∉ propSearchArrs → vs' a = vs a := hpost.unowned
  have hcfg : hdr.CfgEq hdr' := hpost.hdr.cfg
  have hsc' : hdr'.scratch_cap = hdr.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  have hbd' : WalkHdrBounds hdr' :=
    { dense := hpost.bounds.dense, scratch_cap_lt := hsc' ▸ hb.scratch_cap_lt }
  have hlen' : ArrLensOk hdr' walkRunArrs vs' :=
    walk_arrLensOk_merge hcfg hlen hpost.lens hun
  have hm2 : (Eq (hdr'.At hp) ⋆ ArrSet hdr' propSearchArrs vs' ⋆
      (ArrSet hdr (walkRunArrs.filter (· ∉ propSearchArrs)) vs ⋆
        (array64 (hp - 2304#64) ext' ⋆ R))) m' := by
    unfold PropSearchM6Mem at hm'
    framecalc using hm'
  have hm3 := walk_merge propSearchArrs_sub_walkRun walkRunArrs_nodup propSearchArrs_nodup
    hcfg hun hm2
  exact hQ r hdr' ext' vs' m' hpost hun hbd' hlen' (by framecalc using hm3)

/-- `ArrSet`-indexed wrapper for `Spec.Dense.watchLargeClausesSpec` over `walkRunArrs`. -/
@[expose] public def watchLargeWalkRunSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      WalkHdrBounds h ∧ ArrLensOk h walkRunArrs vs ∧ h.dense_mode = 0#64 ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena ∧
      WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
        vs.arena vs.watch_vec vs.watch_stk ∧
      (∀ l < 2 * h.cur_vars.toNat,
        Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
          (watchSize vs.watch_vec l) = []) ∧
      (Eq (h.At hp) ⋆ ArrSet h walkRunArrs vs ⋆ R) m ∧
      ∀ (oom' wlen' wu' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        let h' := ((h.set_oom oom').set_wlen wlen').set_wusable wu'
        WalkHdrBounds h' → ArrLensOk h' walkRunArrs vs' →
        (∀ a, a ∉ walkWatchLargeArrs → vs' a = vs a) →
        vs'.values = vs.values → vs'.level = vs.level →
        ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs'.arena →
        arenaLargeSrchOk (arenaClauseRefs vs'.arena h.arena_len.toNat) vs'.arena →
        WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat
          vs'.arena vs'.watch_vec vs'.watch_stk →
        DenseWatchLargeOk h' vs' →
        ArenaPermEq h.arena_len.toNat vs.arena vs'.arena →
        (Eq (h'.At hp) ⋆ ArrSet h' walkRunArrs vs' ⋆ R) m' →
        Q () m'

private theorem walkWatchLargeMem_eq_arrSet (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) :
    (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.level vs.level ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort vs.wsort ⋆ R) =
    (Eq (h.At hp) ⋆ ArrSet h walkWatchLargeArrs vs ⋆ R) := by
  simp only [ArrSet, walkWatchLargeArrs, List.map, ArrSet.sepL, arrAtom, sep_emp]
  ac_rfl

public theorem watchLargeWalkRunSpec_of_spec {Γ : Env}
    (h : Γ.Has "kissat_watch_large_clauses" watchLargeClausesSpec) :
    Γ.Has "kissat_watch_large_clauses" watchLargeWalkRunSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨hdr, F_cur, vs, R, hb, hlen, hdm, har, hnd, hsrch, hwat, hnil, hm, hQ⟩
  have hm1 := walk_carve walkWatchLargeArrs_sub_walkRun walkRunArrs_nodup
    walkWatchLargeArrs_nodup hm
  rw [← walkWatchLargeMem_eq_arrSet hp hdr vs] at hm1
  have hwok : WatchLargeOk hdr vs.arena vs.values vs.level vs.watch_vec vs.watch_stk vs.wsort :=
    { max_vars_lt := hb.dense.max_vars_lt, arena_cap_lt := hb.dense.arena_cap_lt
      wcap_lt := hb.dense.wcap_lt, cur_vars_le := hb.dense.cur_vars_le
      arena_len_le := hb.dense.arena_len_le, wlen_le := hb.dense.wlen_le
      ar_len := hlen .arena (by decide), vals_len := hlen .values (by decide)
      lvl_len := hlen .level (by decide), wvec_len := hlen .watch_vec (by decide)
      wstk_len := hlen .watch_stk (by decide), wsort_len := hlen .wsort (by decide)
      dense_zero := hdm }
  refine h (hp, ()) m Q X
    ⟨hdr, F_cur, vs.arena, vs.values, vs.level, vs.watch_vec, vs.watch_stk, vs.wsort,
      ArrSet hdr (walkRunArrs.filter (· ∉ walkWatchLargeArrs)) vs ⋆ R,
      hwok, har, hnd, hsrch, hwat, hnil, by simpa only [sep_assoc] using hm1, ?_⟩
  intro oom' wlen' wu' ar' wvec' wstk' wsort' m' hdr' hwok' har' hsrch' hwat' hwl' hperm hm'
  let vs' : ArrVals :=
    { vs with arena := ar', watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
  have hcfg : hdr.CfgEq hdr' := by cases hdr; rfl
  have hun : ∀ a, a ∉ walkWatchLargeArrs → vs' a = vs a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hlen_sub : ArrLensOk hdr' walkWatchLargeArrs vs' := fun a ha => by
    rcases (by simpa [walkWatchLargeArrs] using ha :
      a = .arena ∨ a = .values ∨ a = .level ∨ a = .watch_vec ∨ a = .watch_stk ∨ a = .wsort) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact hwok'.ar_len
    · exact hwok'.vals_len
    · exact hwok'.lvl_len
    · exact hwok'.wvec_len
    · exact hwok'.wstk_len
    · exact hwok'.wsort_len
  have hbd' : WalkHdrBounds hdr' :=
    { dense :=
        { max_vars_lt := hwok'.max_vars_lt, arena_cap_lt := hwok'.arena_cap_lt
          wcap_lt := hwok'.wcap_lt, cur_vars_le := hwok'.cur_vars_le
          arena_len_le := hwok'.arena_len_le, wlen_le := hwok'.wlen_le
          trail_end_le := hb.dense.trail_end_le, propagated_le := hb.dense.propagated_le }
      scratch_cap_lt := hb.scratch_cap_lt }
  have hwl_vs' : DenseWatchLargeOk hdr' vs' := fun hdm' l hl => by
    have hcv' : hdr'.cur_vars = hdr.cur_vars := by cases hdr; rfl
    have hal' : hdr'.arena_len = hdr.arena_len := by cases hdr; rfl
    have hoom' : hdr'.oom = oom' := by cases hdr; rfl
    rw [hal', hcv', hoom']
    exact hwl' hdm' l (hcv' ▸ hl)
  refine hQ oom' wlen' wu' vs' m' hbd'
    (walk_arrLensOk_merge hcfg hlen hlen_sub hun) hun rfl rfl har' hsrch' hwat' hwl_vs' hperm ?_
  refine walk_merge walkWatchLargeArrs_sub_walkRun walkRunArrs_nodup walkWatchLargeArrs_nodup
    hcfg hun ?_
  rw [← walkWatchLargeMem_eq_arrSet hp hdr' vs']
  have hval_hdr : hdr'.arena = hdr.arena ∧ hdr'.values = hdr.values ∧ hdr'.level = hdr.level ∧
      hdr'.watch_vec = hdr.watch_vec ∧ hdr'.watch_stk = hdr.watch_stk ∧
      hdr'.wsort = hdr.wsort := by cases hdr; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hval_hdr.1, hval_hdr.2.1, hval_hdr.2.2.1, hval_hdr.2.2.2.1, hval_hdr.2.2.2.2.1,
    hval_hdr.2.2.2.2.2]
  simpa only [vs', sep_assoc] using hm'

end LeanQbe.T.Examples.Kissat.Proofs.Walk
