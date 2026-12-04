/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.Forward.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Pure Definitions for `Spec.Walk` (`Spec.Walk.Base`)

Exact transitive `ArrSet` footprints, table/scratch invariants (`WalkTblExpsOk`,
`WalkScrPrefixPres`), capacity bounds (`WalkHdrBounds`), and Option D `FullHdr` updaters shared
across all `13` per-function specifications under `Spec/Walk/*.lean` (`0` `Src.*` imports,
`0` `Proof.*` imports, `0` `: Spec` contracts).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Walk

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward

/-! ## 1. Exact Transitive `ArrSet` Footprints (`Spec.ArrSet`) -/

/-- Exact `1`-array footprint of `kissat_walk_fit_cbval`. -/
@[expose] def walkFitCbvalArrs : List ArrayFieldTag :=
  [.scratch_buf]

/-- Exact `7`-array footprint of `kissat_walk_init_values`. -/
@[expose] def walkInitValsArrs : List ArrayFieldTag :=
  [.values, .flags, .phases, .phases_target, .walk_vals, .walk_best, .tarjan_reach]

/-- Exact `5`-array footprint of `kissat_walk_collect_clauses`. -/
@[expose] def walkCollectArrs : List ArrayFieldTag :=
  [.values, .watch_vec, .watch_stk, .arena, .scratch_buf]

/-- Exact `7`-array footprint of `kissat_walk_connect_occurrences`. -/
@[expose] def walkConnectArrs : List ArrayFieldTag :=
  [.values, .arena, .walk_vals, .wsort, .tarjan_mark, .tarjan_reach, .scratch_buf]

/-- Exact `3`-array read-only footprint of `kissat_walk_break_value`. -/
@[expose] def walkBreakArrs : List ArrayFieldTag :=
  [.tarjan_mark, .tarjan_reach, .scratch_buf]

/-- Exact `7`-array footprint of `kissat_walk_pick_literal`. -/
@[expose] def walkPickArrs : List ArrayFieldTag :=
  [.values, .arena, .work_stk1, .work_stk2, .tarjan_mark, .tarjan_reach, .scratch_buf]

/-- Exact `4`-array footprint of `kissat_walk_flip_literal`. -/
@[expose] def walkFlipArrs : List ArrayFieldTag :=
  [.walk_vals, .tarjan_mark, .tarjan_reach, .scratch_buf]

/-- Exact `5`-array footprint of `kissat_walk_save_minimum`. -/
@[expose] def walkSaveMinArrs : List ArrayFieldTag :=
  [.values, .flags, .phases, .walk_best, .wsort]

/-- Exact `17`-array transitive footprint of `kissat_walk_run`. -/
@[expose] def walkRunArrs : List ArrayFieldTag :=
  [.values, .lit_mark, .flags, .level, .watch_vec, .arena, .watch_stk,
   .walk_vals, .phases, .phases_target, .walk_best, .wsort, .work_stk1, .work_stk2,
   .tarjan_mark, .tarjan_reach, .scratch_buf]

/-- Exact `21`-array transitive footprint of `kissat_warmup`. -/
@[expose] def walkWarmupArrs : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .frame_trail, .frame_dec,
   .watch_vec, .arena, .watch_stk, .phases, .phases_target, .phases_best,
   .heap, .pos, .score, .q_prev, .q_stamp, .wsort, .delayed]

/-- Exact `29`-array transitive footprint of `kissat_walk` and `kissat_rephase`. -/
@[expose] def walkArrs : List ArrayFieldTag :=
  walkWarmupArrs ++
    [.lit_mark, .walk_vals, .walk_best, .work_stk1, .work_stk2,
     .tarjan_mark, .tarjan_reach, .scratch_buf]

theorem walkFitCbvalArrs_nodup : walkFitCbvalArrs.Nodup := by decide
theorem walkInitValsArrs_nodup : walkInitValsArrs.Nodup := by decide
theorem walkCollectArrs_nodup : walkCollectArrs.Nodup := by decide
theorem walkConnectArrs_nodup : walkConnectArrs.Nodup := by decide
theorem walkBreakArrs_nodup : walkBreakArrs.Nodup := by decide
theorem walkPickArrs_nodup : walkPickArrs.Nodup := by decide
theorem walkFlipArrs_nodup : walkFlipArrs.Nodup := by decide
theorem walkSaveMinArrs_nodup : walkSaveMinArrs.Nodup := by decide
theorem walkRunArrs_nodup : walkRunArrs.Nodup := by decide
theorem walkWarmupArrs_nodup : walkWarmupArrs.Nodup := by decide
theorem walkArrs_nodup : walkArrs.Nodup := by decide

theorem walkRunArrs_length : walkRunArrs.length = 17 := by decide
theorem walkWarmupArrs_length : walkWarmupArrs.length = 21 := by decide
theorem walkArrs_length : walkArrs.length = 29 := by decide

/-! ## 2. Walk Exponential-Table Invariant, Scratch Prefix & Bounds -/

/-- Table-length invariant established by `kissat_walk_fit_cbval` (`tbl[1080] ≤ 1080`) and
required by `kissat_walk_pick_literal` so `tbl[b]` stays strictly inside `scratch_buf[0 ..< 2160)`.
-/
@[expose] def WalkTblExpsOk (scr : List (BitVec 32)) : Prop :=
  (((scr[2160]?.getD 0#32).setWidth 64) |||
    (((scr[2161]?.getD 0#32).setWidth 64) <<< 32)).toNat ≤ 1080

/-- Preservation of the `u64` exponential-table prefix `scratch_buf[0 ..< 2200)`. -/
@[expose] def WalkScrPrefixPres (scr scr' : List (BitVec 32)) : Prop :=
  ∀ j < 2200, scr'[j]? = scr[j]?

/-- Shared header bounds across `Walk` (`DenseHdrBounds` + `scratch_cap < dimacsBound`). -/
structure WalkHdrBounds (h : FullHdr) : Prop where
  dense : DenseHdrBounds h
  scratch_cap_lt : h.scratch_cap.toNat < dimacsBound

/-! ## 3. Exact Option D `FullHdr` Updaters -/

/-- Exact `FullHdr` update performed by `kissat_walk_run` (`6` mutable fields). -/
@[expose] noncomputable def walkRunHdr (h : FullHdr)
    (oom' wlen' wu' nb' fuel' wcnt' : BitVec 64) : FullHdr :=
  (((((h.set_oom oom').set_wlen wlen').set_wusable wu').set_num_binary nb').set_fuel
    fuel').set_walk_cnt_stat wcnt'

/-- Exact `FullHdr` update performed by `kissat_warmup` (`13` mutable fields; `cur_level` and
`probing` / `search_ticks` return restored to their entry values). -/
@[expose] noncomputable def warmupHdr (h : FullHdr)
    (unass' te' prop' unfl' wlen' wu' hl' qsi' qss' ta' ba' oom' fuel' : BitVec 64) : FullHdr :=
  ((((((((((((h.set_unassigned unass').set_trail_end te').set_propagated prop').set_unflushed
    unfl').set_wlen wlen').set_wusable wu').set_heap_len hl').set_q_search_idx
    qsi').set_q_search_stamp qss').set_target_assigned ta').set_best_assigned ba').set_oom
    oom').set_fuel fuel'

/-- Exact `FullHdr` update performed by `kissat_walk` (`15` mutable fields). -/
@[expose] noncomputable def walkHdr (h : FullHdr)
    (unass' te' prop' unfl' wlen' wu' nb' hl' qsi' qss' ta' ba' oom' fuel' wcnt' : BitVec 64) :
    FullHdr :=
  (((warmupHdr h unass' te' prop' unfl' wlen' wu' hl' qsi' qss' ta' ba' oom' fuel').set_num_binary
    nb').set_walk_cnt_stat wcnt')

/-- Exact `FullHdr` update performed by `kissat_rephase` (`18` mutable fields). -/
@[expose] noncomputable def rephaseHdr (h : FullHdr)
    (unass' te' prop' cl' unfl' wlen' wu' nb' hl' qsi' qss' ta' ba' oom' fuel' wcnt'
      rep' rlim' : BitVec 64) : FullHdr :=
  ((((walkHdr h unass' te' prop' unfl' wlen' wu' nb' hl' qsi' qss' ta' ba' oom' fuel'
    wcnt').set_cur_level cl').set_rephased rep').set_rephase_limit rlim')

end LeanQbe.T.Examples.Kissat.Spec.Walk
