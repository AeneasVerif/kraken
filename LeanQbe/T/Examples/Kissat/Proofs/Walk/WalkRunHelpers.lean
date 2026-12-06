/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_run
public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_enter_dense
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.Deps
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Shared Memory, Call Wrappers & Exit Helpers for `kissat_walk_run`
(`Proofs.Walk.WalkRunHelpers`)

`framecalc.check = true`, `0` `public section`, `0` `Src.*` imports.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Walk

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Spec.Walk
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Clause

/-! ## 1. `WalkRunMem` & `WalkRunLoopMem` -/

/-- `ArrSet`-indexed `28`-array memory predicate for `kissat_walk_run`. -/
public abbrev WalkRunMem (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ ArrSet h walkRunArrs vs ⋆ R) m

/-- The `6` arrays mutated inside `kissat_walk_run`'s main loop body
(`walk_vals`, `walk_best`, `wsort`, `work_stk1`, `work_stk2`, `scratch_buf`). -/
@[expose] public def walkRunLoopArrs : List ArrayFieldTag :=
  [.walk_vals, .walk_best, .wsort, .work_stk1, .work_stk2, .scratch_buf]

public theorem walkRunLoopArrs_nodup : walkRunLoopArrs.Nodup := by decide
public theorem walkRunLoopArrs_sub : walkRunLoopArrs ⊆ walkRunArrs := by decide

/-- Unfolded loop-body memory predicate keeping all `6` loop-mutable arrays exposed
at the top level for `sym` / `fsteps_nogrp`. -/
public abbrev WalkRunLoopMem (h : FullHdr) (hp : BitVec 64) (vsBase vs : ArrVals)
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆
    array (t := i8) h.walk_vals vs.walk_vals ⋆
    array (t := i8) h.walk_best vs.walk_best ⋆
    array (t := i32) h.wsort vs.wsort ⋆
    array (t := i32) h.work_stk1 vs.work_stk1 ⋆
    array (t := i32) h.work_stk2 vs.work_stk2 ⋆
    array (t := i32) h.scratch_buf vs.scratch_buf ⋆
    (ArrSet h (walkRunArrs.filter (· ∉ walkRunLoopArrs)) vsBase ⋆ R)) m

private theorem walkRunLoopArrs_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h walkRunLoopArrs vs =
      (array (t := i8) h.walk_vals vs.walk_vals ⋆
        array (t := i8) h.walk_best vs.walk_best ⋆
        array (t := i32) h.wsort vs.wsort ⋆
        array (t := i32) h.work_stk1 vs.work_stk1 ⋆
        array (t := i32) h.work_stk2 vs.work_stk2 ⋆
        array (t := i32) h.scratch_buf vs.scratch_buf ⋆ emp) := by
  simp only [ArrSet, walkRunLoopArrs, List.map, ArrSet.sepL, arrAtom, sep_emp]
  ac_rfl

public theorem walk_run_enter_loop {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : WalkRunMem h hp vs R m) :
    WalkRunLoopMem h hp vs vs R m := by
  have hc := walk_carve walkRunLoopArrs_sub walkRunArrs_nodup walkRunLoopArrs_nodup hm
  rw [walkRunLoopArrs_eq] at hc
  unfold WalkRunLoopMem
  exact by framecalc using hc

public theorem walk_run_exit_loop {h0 h : FullHdr} {hp : BitVec 64} {vsBase vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h0.CfgEq h)
    (hun : ∀ a, a ∉ walkRunLoopArrs → vs a = vsBase a)
    (hm : WalkRunLoopMem h hp vsBase vs R m) :
    WalkRunMem h hp vs R m := by
  have hc : (Eq (h.At hp) ⋆ ArrSet h walkRunLoopArrs vs ⋆
      (ArrSet h0 (walkRunArrs.filter (· ∉ walkRunLoopArrs)) vsBase ⋆ R)) m := by
    rw [walkRunLoopArrs_eq, ArrSet.congr_hdr hcfg]
    unfold WalkRunLoopMem at hm
    exact by framecalc using hm
  exact walk_merge walkRunLoopArrs_sub walkRunArrs_nodup walkRunLoopArrs_nodup hcfg hun hc

/-! ## 2. Pure Watch Conversion & Loop Invariant Packaging -/

private theorem binOnlyWatchSliceOk_to_watchSliceOk
    {F_cur : List (List Nat)} {cv alen : Nat} {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : BinOnlyWatchSliceOk F_cur cv wstk lit p rem) :
    WatchSliceOk F_cur cv alen ar wstk lit p rem ∧
    arenaWatchLargePairs wstk p rem = [] := by
  induction h with
  | empty => exact ⟨.empty, rfl⟩
  | @bin p rem w0 hw0 hfl hne hlt hent _ ih =>
    refine ⟨WatchSliceOk.bin hw0 hfl hne hlt hent ih.1, ?_⟩
    unfold arenaWatchLargePairs
    rw [hw0, Option.getD_some]
    split
    · rename_i h0; exact absurd h0 hfl
    · exact ih.2

public theorem binOnlyWatchesInv_to_watches
    {F_cur : List (List Nat)} {cv alen wlen : Nat} {ar wvec wstk : List (BitVec 32)}
    (hbin : BinOnlyWatchesInv F_cur cv wlen wvec wstk) :
    WatchesInv F_cur cv alen wlen ar wvec wstk ∧
    ∀ l < 2 * cv,
      arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l) = [] :=
  ⟨⟨hbin.layout, fun l hl =>
      (binOnlyWatchSliceOk_to_watchSliceOk (alen := alen) (ar := ar) (hbin.slices l hl)).1⟩,
   fun l hl =>
      (binOnlyWatchSliceOk_to_watchSliceOk (alen := alen) (ar := ar) (hbin.slices l hl)).2⟩

/-- State carried across `kissat_walk_run`'s post-collect phase and main `while` loop. -/
public structure WalkRunInv (F_cur : List (List Nat)) (h0 hW h : FullHdr)
    (vs0 vsW vs : ArrVals) : Prop where
  hdr_eq : h = hW.set_fuel h.fuel
  bounds : WalkHdrBounds h
  lens : ArrLensOk h walkRunArrs vs
  exps : WalkTblExpsOk vs.scratch_buf
  unowned : ∀ a, a ∉ walkRunArrs → vs a = vs0 a
  vals_eq : vs.values = vs0.values
  flags_eq : vs.flags = vs0.flags
  lvl_eq : vs.level = vs0.level
  ptgt_eq : vs.phases_target = vs0.phases_target
  reason_eq : vs.reason = vs0.reason
  trail_eq : vs.trail = vs0.trail
  trail_pos_eq : vs.trail_pos = vs0.trail_pos
  glue_eq : vs.glue_used = vs0.glue_used
  clauses : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
  watches : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
    vs.arena vs.watch_vec vs.watch_stk
  nil_large : ∀ l < 2 * h.cur_vars.toNat,
    arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) = []
  lit_marks : LitMarksClear h.max_vars.toNat vs.lit_mark
  nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  srch : arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena
  perm : ArenaRefsGarbPerm h0.arena_len.toNat vs0.arena vs.arena
  fuel_le : h.fuel.toNat ≤ h0.fuel.toNat

public theorem walkRunInv_of_init {F_cur : List (List Nat)} {h0 hW h : FullHdr}
    {vs0 vsW vs : ArrVals}
    (hbW : WalkHdrBounds hW)
    (hunW : ∀ a, a ∉ walkRunArrs → vsW a = vs0 a)
    (hvaW : vsW.values = vs0.values) (hflW : vsW.flags = vs0.flags)
    (hlvW : vsW.level = vs0.level) (hptW : vsW.phases_target = vs0.phases_target)
    (hreW : vsW.reason = vs0.reason) (htrW : vsW.trail = vs0.trail)
    (htpW : vsW.trail_pos = vs0.trail_pos) (hglW : vsW.glue_used = vs0.glue_used)
    (hcW : ArenaClausesInv F_cur hW.cur_vars.toNat hW.arena_len.toNat vsW.arena)
    (hwW : WatchesInv F_cur hW.cur_vars.toNat hW.arena_len.toNat hW.wlen.toNat
      vsW.arena vsW.watch_vec vsW.watch_stk)
    (hnilW : ∀ l < 2 * hW.cur_vars.toNat,
      arenaWatchLargePairs vsW.watch_stk
        (watchOff vsW.watch_vec l) (watchSize vsW.watch_vec l) = [])
    (hlmW : LitMarksClear hW.max_vars.toNat vsW.lit_mark)
    (hndW : ArenaVarsNodup hW.arena_len.toNat vsW.arena)
    (hsrchW : arenaLargeSrchOk (arenaClauseRefs vsW.arena hW.arena_len.toNat) vsW.arena)
    (hpmW : ArenaRefsGarbPerm h0.arena_len.toNat vs0.arena vsW.arena)
    (hfuW : hW.fuel.toNat ≤ h0.fuel.toNat)
    (heq : h = hW) (hle : ArrLensOk h walkRunArrs vs) (hexps : WalkTblExpsOk vs.scratch_buf)
    (hsub : ∀ a, a ∉ walkRunLoopArrs → vs a = vsW a) :
    WalkRunInv F_cur h0 hW h vs0 vsW vs := by
  have hun : ∀ a, a ∉ walkRunArrs → vs a = vs0 a := fun a ha => by
    have hnl : a ∉ walkRunLoopArrs := fun hl => ha (walkRunLoopArrs_sub hl)
    exact (hsub a hnl).trans (hunW a ha)
  have hcfg : hW.CfgEq h := by rw [heq]
  have hcv : h.cur_vars = hW.cur_vars := by rw [heq]
  have hal : h.arena_len = hW.arena_len := by rw [heq]
  have hwl : h.wlen = hW.wlen := by rw [heq]
  have hmx : h.max_vars = hW.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hte : h.trail_end = hW.trail_end := by rw [heq]
  have hpr : h.propagated = hW.propagated := by rw [heq]
  have har : vs.arena = vsW.arena := hsub .arena (by decide)
  have hwv : vs.watch_vec = vsW.watch_vec := hsub .watch_vec (by decide)
  have hws : vs.watch_stk = vsW.watch_stk := hsub .watch_stk (by decide)
  have hlm : vs.lit_mark = vsW.lit_mark := hsub .lit_mark (by decide)
  exact
    { hdr_eq := by rw [heq]; cases hW; rfl
      bounds := walkHdrBounds_of_cfgEq hcfg hbW hcv hal hwl hte hpr
      lens := hle
      exps := hexps
      unowned := hun
      vals_eq := (hsub .values (by decide)).trans hvaW
      flags_eq := (hsub .flags (by decide)).trans hflW
      lvl_eq := (hsub .level (by decide)).trans hlvW
      ptgt_eq := (hsub .phases_target (by decide)).trans hptW
      reason_eq := (hsub .reason (by decide)).trans hreW
      trail_eq := (hsub .trail (by decide)).trans htrW
      trail_pos_eq := (hsub .trail_pos (by decide)).trans htpW
      glue_eq := (hsub .glue_used (by decide)).trans hglW
      clauses := by rw [hcv, hal, har]; exact hcW
      watches := by rw [hcv, hal, hwl, har, hwv, hws]; exact hwW
      nil_large := by rw [hcv, hwv, hws]; exact hnilW
      lit_marks := by rw [hmx, hlm]; exact hlmW
      nodup := by rw [hal, har]; exact hndW
      srch := by rw [hal, har]; exact hsrchW
      perm := by rw [har]; exact hpmW
      fuel_le := by rw [heq]; exact hfuW }

public theorem walkRunInv_step_scratch {F_cur : List (List Nat)} {h0 hW h : FullHdr}
    {vs0 vsW vs vs' : ArrVals}
    (inv : WalkRunInv F_cur h0 hW h vs0 vsW vs)
    {fl' : BitVec 64}
    (hfl : fl'.toNat ≤ h.fuel.toNat)
    (hle : ArrLensOk (h.set_fuel fl') walkRunArrs vs')
    (hexps : WalkTblExpsOk vs'.scratch_buf)
    (hsub : ∀ a, a ∉ walkRunLoopArrs → vs' a = vs a) :
    WalkRunInv F_cur h0 hW (h.set_fuel fl') vs0 vsW vs' := by
  let h' := h.set_fuel fl'
  have hcfg : h.CfgEq h' := by cases h; rfl
  have hcv : h'.cur_vars = h.cur_vars := by cases h; rfl
  have hal : h'.arena_len = h.arena_len := by cases h; rfl
  have hwl : h'.wlen = h.wlen := by cases h; rfl
  have hmx : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hte : h'.trail_end = h.trail_end := by cases h; rfl
  have hpr : h'.propagated = h.propagated := by cases h; rfl
  have har : vs'.arena = vs.arena := hsub .arena (by decide)
  have hwv : vs'.watch_vec = vs.watch_vec := hsub .watch_vec (by decide)
  have hws : vs'.watch_stk = vs.watch_stk := hsub .watch_stk (by decide)
  have hlm : vs'.lit_mark = vs.lit_mark := hsub .lit_mark (by decide)
  exact
    { hdr_eq := by
        calc h.set_fuel fl'
          _ = (hW.set_fuel h.fuel).set_fuel fl' := congrArg (·.set_fuel fl') inv.hdr_eq
          _ = hW.set_fuel (h.set_fuel fl').fuel := by cases h; cases hW; rfl
      bounds := walkHdrBounds_of_cfgEq hcfg inv.bounds hcv hal hwl hte hpr
      lens := hle
      exps := hexps
      unowned := fun a ha =>
        (hsub a (fun hl => ha (walkRunLoopArrs_sub hl))).trans (inv.unowned a ha)
      vals_eq := (hsub .values (by decide)).trans inv.vals_eq
      flags_eq := (hsub .flags (by decide)).trans inv.flags_eq
      lvl_eq := (hsub .level (by decide)).trans inv.lvl_eq
      ptgt_eq := (hsub .phases_target (by decide)).trans inv.ptgt_eq
      reason_eq := (hsub .reason (by decide)).trans inv.reason_eq
      trail_eq := (hsub .trail (by decide)).trans inv.trail_eq
      trail_pos_eq := (hsub .trail_pos (by decide)).trans inv.trail_pos_eq
      glue_eq := (hsub .glue_used (by decide)).trans inv.glue_eq
      clauses := by rw [hcv, hal, har]; exact inv.clauses
      watches := by rw [hcv, hal, hwl, har, hwv, hws]; exact inv.watches
      nil_large := by rw [hcv, hwv, hws]; exact inv.nil_large
      lit_marks := by rw [hmx, hlm]; exact inv.lit_marks
      nodup := by rw [hal, har]; exact inv.nodup
      srch := by rw [hal, har]; exact inv.srch
      perm := by rw [har]; exact inv.perm
      fuel_le := Nat.le_trans (by change fl'.toNat ≤ h.fuel.toNat; exact hfl) inv.fuel_le }

public theorem walkRunInv_step_sub {F_cur : List (List Nat)} {h0 hW h : FullHdr}
    {vs0 vsW vs vs' : ArrVals} {sub : List ArrayFieldTag}
    (inv : WalkRunInv F_cur h0 hW h vs0 vsW vs)
    (hsub_arr : sub ⊆ walkRunArrs)
    (hle : ArrLensOk h walkRunArrs vs')
    (hexps : WalkTblExpsOk vs'.scratch_buf)
    (hro : ∀ a ∈ sub, a ∈ [.walk_vals, .walk_best, .wsort, .work_stk1, .work_stk2,
      .tarjan_mark, .tarjan_reach, .scratch_buf, .phases])
    (hsub : ∀ a, a ∉ sub → vs' a = vs a) :
    WalkRunInv F_cur h0 hW h vs0 vsW vs' := by
  have keep : ∀ a, a ∉ [.walk_vals, .walk_best, .wsort, .work_stk1, .work_stk2,
      .tarjan_mark, .tarjan_reach, .scratch_buf, .phases] → vs' a = vs a := fun a hna =>
    hsub a (fun hs => hna (hro a hs))
  have har : vs'.arena = vs.arena := keep .arena (by decide)
  have hwv : vs'.watch_vec = vs.watch_vec := keep .watch_vec (by decide)
  have hws : vs'.watch_stk = vs.watch_stk := keep .watch_stk (by decide)
  have hlm : vs'.lit_mark = vs.lit_mark := keep .lit_mark (by decide)
  exact
    { hdr_eq := inv.hdr_eq
      bounds := inv.bounds
      lens := hle
      exps := hexps
      unowned := fun a ha => (hsub a (fun hs => ha (hsub_arr hs))).trans (inv.unowned a ha)
      vals_eq := (keep .values (by decide)).trans inv.vals_eq
      flags_eq := (keep .flags (by decide)).trans inv.flags_eq
      lvl_eq := (keep .level (by decide)).trans inv.lvl_eq
      ptgt_eq := (keep .phases_target (by decide)).trans inv.ptgt_eq
      reason_eq := (keep .reason (by decide)).trans inv.reason_eq
      trail_eq := (keep .trail (by decide)).trans inv.trail_eq
      trail_pos_eq := (keep .trail_pos (by decide)).trans inv.trail_pos_eq
      glue_eq := (keep .glue_used (by decide)).trans inv.glue_eq
      clauses := by rw [har]; exact inv.clauses
      watches := by rw [har, hwv, hws]; exact inv.watches
      nil_large := by rw [hwv, hws]; exact inv.nil_large
      lit_marks := by rw [hlm]; exact inv.lit_marks
      nodup := by rw [har]; exact inv.nodup
      srch := by rw [har]; exact inv.srch
      perm := by rw [har]; exact inv.perm
      fuel_le := inv.fuel_le }

/-! ## 3. Small-Footprint Callee Call Wrappers for `kissat_walk_run` -/

public theorem walk_run_call_enter_dense {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {args : Tup (Arg Val) [i64]} {k : Tup Val [] → Expr Val Cont rs}
    (hEd : Γ.Has "kissat_walk_enter_dense" walkEnterDenseSpec)
    {hp : BitVec 64} {h : FullHdr} {F_cur : List (List Nat)} {vs : ArrVals}
    {R : Mem 64 → Prop} (hargs : vals args = (hp, ())) (hb : WalkHdrBounds h)
    (hlen : ArrLensOk h walkRunArrs vs) (hdm : h.dense_mode = 0#64)
    (hmw : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena vs.watch_vec vs.watch_stk)
    (hlm : LitMarksClear h.max_vars.toNat vs.lit_mark)
    (hm : WalkRunMem h hp vs R m)
    (hk : ∀ (wlen' wu' nb' oom' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      let h' := walkEnterDenseHdr h wlen' wu' nb' oom'
      WalkHdrBounds h' → ArrLensOk h' walkRunArrs vs' →
      (∀ a, a ∉ walkEnterDenseArrs → vs' a = vs a) →
      vs'.values = vs.values → vs'.level = vs.level →
      LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      WatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
        vs'.arena vs'.watch_vec vs'.watch_stk →
      (∀ l < 2 * h'.cur_vars.toNat,
        arenaWatchLargePairs vs'.watch_stk
          (watchOff vs'.watch_vec l) (watchSize vs'.watch_vec l) = []) →
      WalkRunMem h' hp vs' R m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "kissat_walk_enter_dense" args k) m := by
  refine wp_call_of_spec args k ?_; rw [hargs]
  have hm1 := walk_carve walkEnterDenseArrs_sub_walkRun walkRunArrs_nodup
    walkEnterDenseArrs_nodup hm
  refine hEd (hp, ()) m _ X
    ⟨h, F_cur, vs, ArrSet h (walkRunArrs.filter (· ∉ walkEnterDenseArrs)) vs ⋆ R,
      hb, (fun a ha => hlen a (walkEnterDenseArrs_sub_walkRun ha)), hdm, hmw, hlm,
      by simpa only [sep_assoc] using hm1,
      fun wlen' wu' nb' oom' vs' m' hbd' hlen_sub hun hva hlv hlm' hbin hm' => ?_⟩
  let h' := walkEnterDenseHdr h wlen' wu' nb' oom'
  have hcfg : h.CfgEq h' := by cases h; rfl
  have ⟨hwat', hnil'⟩ := binOnlyWatchesInv_to_watches (alen := h'.arena_len.toNat)
    (ar := vs'.arena) hbin
  exact hk wlen' wu' nb' oom' vs' m' hbd' (walk_arrLensOk_merge hcfg hlen hlen_sub hun)
    hun hva hlv hlm' hwat' hnil'
    (walk_merge walkEnterDenseArrs_sub_walkRun walkRunArrs_nodup
      walkEnterDenseArrs_nodup hcfg hun (by simpa only [sep_assoc] using hm'))

public theorem walk_run_call_watch_large {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {args : Tup (Arg Val) [i64]} {k : Tup Val [] → Expr Val Cont rs}
    (hWl : Γ.Has "kissat_watch_large_clauses" watchLargeWalkRunSpec)
    {hp : BitVec 64} {h : FullHdr} {F_cur : List (List Nat)} {vs : ArrVals}
    {R : Mem 64 → Prop}
    (hargs : vals args = (hp, ())) (hb : WalkHdrBounds h) (hlen : ArrLensOk h walkRunArrs vs)
    (hdm : h.dense_mode = 0#64)
    (har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hsrch : arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena)
    (hwat : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk)
    (hnil : ∀ l < 2 * h.cur_vars.toNat,
      Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
        (watchSize vs.watch_vec l) = [])
    (hm : WalkRunMem h hp vs R m)
    (hk : ∀ (oom' wlen' wu' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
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
      WalkRunMem h' hp vs' R m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "kissat_watch_large_clauses" args k) m := by
  refine wp_call_of_spec args k ?_; rw [hargs]
  exact hWl _ _ _ _ ⟨h, F_cur, vs, R, hb, hlen, hdm, har, hnd, hsrch, hwat, hnil, hm, hk⟩

public theorem walk_run_call_search_propagate {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {args : Tup (Arg Val) [i64]} {k : Tup Val [i64] → Expr Val Cont rs}
    (hSp : Γ.Has "kissat_search_propagate" searchPropagateWalkRunSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop}
    (hargs : vals args = (hp, ())) (hm6 : M6Geom hp ext) (hb : WalkHdrBounds h)
    (hdel : h.delayed_cap.toNat < dimacsBound) (hlen : ArrLensOk h walkRunArrs vs)
    (hcw : CoreWitnessInv F0 F_cur h vs) (hwat : DenseWatchLargeOk h vs)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena) (hdm : h.dense_mode = 0#64)
    (hm : WalkRunMem h hp vs (array64 (hp - 2304#64) ext ⋆ R) m)
    (hk : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (m' : Mem 64),
      SearchPropPost true false 0xFFFFFFFF#64 F0 F_cur hp h h' ext ext' vs vs' r →
      (∀ a, a ∉ PropSearch.propSearchArrs → vs' a = vs a) →
      WalkHdrBounds h' → ArrLensOk h' walkRunArrs vs' →
      WalkRunMem h' hp vs' (array64 (hp - 2304#64) ext' ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call "kissat_search_propagate" args k) m := by
  refine wp_call_of_spec args k ?_; rw [hargs]
  refine hSp (hp, ()) m _ X
    ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hdel, hlen, hcw, hwat, hnd, hdm,
      (by unfold WalkRunMem at hm; framecalc using hm),
      fun r h' ext' vs' m' hpost hun hb' hlen' hm' =>
        hk r h' ext' vs' m' hpost hun hb' hlen' (by unfold WalkRunMem; framecalc using hm')⟩

public theorem walk_run_call_init_vals {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {args : Tup (Arg Val) [i64]} {k : Tup Val [] → Expr Val Cont rs}
    (hInit : Γ.Has "kissat_walk_init_values" walkInitValuesSpec)
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    (hargs : vals args = (hp, ())) (hb : WalkHdrBounds h)
    (hlen : ArrLensOk h walkRunArrs vs) (hm : WalkRunMem h hp vs R m)
    (hk : ∀ vs' m', ArrLensOk h walkRunArrs vs' →
      (∀ a, a ∉ [.walk_vals, .walk_best, .tarjan_reach] → vs' a = vs a) →
      WalkRunMem h hp vs' R m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "kissat_walk_init_values" args k) m := by
  refine wp_call_of_spec args k ?_; rw [hargs]
  have hm1 := walk_carve walkInitValsArrs_sub_walkRun walkRunArrs_nodup walkInitValsArrs_nodup hm
  refine hInit (hp, ()) m _ X
    ⟨h, vs, ArrSet h (walkRunArrs.filter (· ∉ walkInitValsArrs)) vs ⋆ R,
      hb.dense.max_vars_lt, (fun a ha => hlen a (walkInitValsArrs_sub_walkRun ha)),
      by simpa only [sep_assoc] using hm1, fun wv' wb' trc' m' hwv hwb htrc hm' => ?_⟩
  let vs1 := vs.set .walk_vals wv'
  let vs2 := vs1.set .walk_best wb'
  let vs' := vs2.set .tarjan_reach trc'
  have hl1 : ArrLensOk h walkRunArrs vs1 := walk_arrLensOk_set hlen hwv
  have hl2 : ArrLensOk h walkRunArrs vs2 :=
    walk_arrLensOk_set hl1 (by
      dsimp only [vs1]; rw [ArrVals.get_set_ne (a := .walk_vals) vs (by decide) wv']; exact hwb)
  have hlen' : ArrLensOk h walkRunArrs vs' :=
    walk_arrLensOk_set hl2 (by
      dsimp only [vs2, vs1]
      rw [ArrVals.get_set_ne (a := .walk_best) vs1 (by decide) wb',
        ArrVals.get_set_ne (a := .walk_vals) vs (by decide) wv']
      exact htrc)
  have hcfg : h.CfgEq h := by cases h; rfl
  have hunMut : ∀ a, a ∉ [.walk_vals, .walk_best, .tarjan_reach] → vs' a = vs a := fun a ha => by
    dsimp only [vs', vs2, vs1]
    rw [ArrVals.get_set_ne (a := .tarjan_reach) vs2 (by rintro rfl; exact ha (by decide)) trc',
      ArrVals.get_set_ne (a := .walk_best) vs1 (by rintro rfl; exact ha (by decide)) wb',
      ArrVals.get_set_ne (a := .walk_vals) vs (by rintro rfl; exact ha (by decide)) wv']
  have hun : ∀ a, a ∉ walkInitValsArrs → vs' a = vs a := fun a ha =>
    hunMut a (fun hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> exact ha (by decide))
  exact hk vs' m' hlen' hunMut (walk_merge walkInitValsArrs_sub_walkRun walkRunArrs_nodup
    walkInitValsArrs_nodup hcfg hun hm')

public theorem walk_run_call_collect {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {args : Tup (Arg Val) [i64]} {k : Tup Val [i64] → Expr Val Cont rs}
    (hCol : Γ.Has "kissat_walk_collect_clauses" walkCollectClausesSpec)
    {hp : BitVec 64} {h : FullHdr} {F_cur : List (List Nat)} {vs : ArrVals}
    {R : Mem 64 → Prop}
    (hargs : vals args = (hp, ())) (hb : WalkHdrBounds h)
    (hlen : ArrLensOk h walkRunArrs vs)
    (hc : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hwat : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hsrch : arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena)
    (hm : WalkRunMem h hp vs R m)
    (hk : ∀ (ag' ni' : BitVec 64) (vs' : ArrVals) (r : BitVec 64) (m' : Mem 64),
      let h' := (h.set_arena_garbage ag').set_num_irred ni'
      WalkHdrBounds h' → ArrLensOk h' walkRunArrs vs' →
      (∀ a, a ∉ [.arena, .scratch_buf] → vs' a = vs a) →
      ArenaRefsGarbPerm h.arena_len.toNat vs.arena vs'.arena →
      ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena →
      WatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
        vs'.arena vs'.watch_vec vs'.watch_stk →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      arenaLargeSrchOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena →
      WalkRunMem h' hp vs' R m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call "kissat_walk_collect_clauses" args k) m := by
  refine wp_call_of_spec args k ?_; rw [hargs]
  have hm1 := walk_carve walkCollectArrs_sub_walkRun walkRunArrs_nodup walkCollectArrs_nodup hm
  refine hCol (hp, ()) m _ X
    ⟨h, vs, ArrSet h (walkRunArrs.filter (· ∉ walkCollectArrs)) vs ⋆ R,
      hb, (fun a ha => hlen a (walkCollectArrs_sub_walkRun ha)),
      by simpa only [sep_assoc] using hm1,
      fun ag' ni' ar' scr' r m' har' hscr' hrefs hperm hc' hwat' hnd' hsrch' hm' => ?_⟩
  let h' := (h.set_arena_garbage ag').set_num_irred ni'
  let vs1 := vs.set .arena ar'
  let vs' := vs1.set .scratch_buf scr'
  have hcfg : h.CfgEq h' := by cases h; rfl
  have hl1 : ArrLensOk h walkRunArrs vs1 := walk_arrLensOk_set hlen har'
  have hlen' : ArrLensOk h' walkRunArrs vs' := arrLensOk_congr_hdr hcfg
    (walk_arrLensOk_set hl1 (by
      dsimp only [vs1]; rw [ArrVals.get_set_ne (a := .arena) vs (by decide) ar']; exact hscr'))
  have hunMut : ∀ a, a ∉ [.arena, .scratch_buf] → vs' a = vs a := fun a ha => by
    dsimp only [vs', vs1]
    rw [ArrVals.get_set_ne (a := .scratch_buf) vs1 (by rintro rfl; exact ha (by decide)) scr',
      ArrVals.get_set_ne (a := .arena) vs (by rintro rfl; exact ha (by decide)) ar']
  have hun : ∀ a, a ∉ walkCollectArrs → vs' a = vs a := fun a ha =>
    hunMut a (fun hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> exact ha (by decide))
  have hbd' : WalkHdrBounds h' := walkHdrBounds_of_cfgEq hcfg hb
    (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
  have har'_eq : vs'.arena = ar' := by
    dsimp only [vs', vs1, ArrVals.set, ArrVals.get]
  have hwv'_eq : vs'.watch_vec = vs.watch_vec := hunMut .watch_vec (by decide)
  have hws'_eq : vs'.watch_stk = vs.watch_stk := hunMut .watch_stk (by decide)
  have hcv : h'.cur_vars = h.cur_vars := by cases h; rfl
  have hal : h'.arena_len = h.arena_len := by cases h; rfl
  have hwl : h'.wlen = h.wlen := by cases h; rfl
  refine hk ag' ni' vs' r m' hbd' hlen' hunMut (har'_eq ▸ hperm)
    (by rw [hcv, hal, har'_eq]; exact hc' F_cur hc)
    (by rw [hcv, hal, hwl, har'_eq, hwv'_eq, hws'_eq]; exact hwat' F_cur hwat)
    (by rw [hal, har'_eq]; exact hnd' hnd)
    (by rw [hal, har'_eq]; exact hsrch' hsrch)
    (walk_merge walkCollectArrs_sub_walkRun walkRunArrs_nodup walkCollectArrs_nodup hcfg
      (vs := vs) (vs' := vs') hun (by simpa only [vs', vs1, sep_assoc] using hm'))

public theorem walk_run_call_fit_cbval {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64, i64]} {k : Tup Val [i64] → Expr Val Cont rs}
    (hCb : Γ.Has "kissat_walk_fit_cbval" walkFitCbvalSpec)
    {hp ncl tot : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    (hargs : vals args = (hp, ncl, tot, ())) (hb : WalkHdrBounds h)
    (hlen : ArrLensOk h walkRunArrs vs) (hm : WalkRunMem h hp vs R m)
    (hk : ∀ r vs' m', ArrLensOk h walkRunArrs vs' → (r ≠ 0#64 → WalkTblExpsOk vs'.scratch_buf) →
      (∀ a, a ∉ [.scratch_buf] → vs' a = vs a) →
      WalkRunMem h hp vs' R m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call "kissat_walk_fit_cbval" args k) m := by
  refine wp_call_of_spec args k ?_; rw [hargs]
  have hm1 := walk_carve walkFitCbvalArrs_sub_walkRun walkRunArrs_nodup walkFitCbvalArrs_nodup hm
  refine hCb (hp, ncl, tot, ()) m _ X
    ⟨h, vs, ArrSet h (walkRunArrs.filter (· ∉ walkFitCbvalArrs)) vs ⋆ R,
      hb.scratch_cap_lt, (fun a ha => hlen a (walkFitCbvalArrs_sub_walkRun ha)),
      by simpa only [sep_assoc] using hm1, fun scr' r m' hscr hexp hm' => ?_⟩
  let vs' := vs.set .scratch_buf scr'
  have hcfg : h.CfgEq h := by cases h; rfl
  have hunMut : ∀ a, a ∉ [.scratch_buf] → vs' a = vs a := fun a ha =>
    ArrVals.get_set_ne (a := .scratch_buf) vs (by rintro rfl; exact ha (by decide)) scr'
  have hun : ∀ a, a ∉ walkFitCbvalArrs → vs' a = vs a := fun a ha =>
    hunMut a (fun hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      subst hm; exact ha (by decide))
  exact hk r vs' m' (walk_arrLensOk_set hlen hscr) hexp hunMut
    (walk_merge walkFitCbvalArrs_sub_walkRun walkRunArrs_nodup walkFitCbvalArrs_nodup hcfg hun hm')

public theorem walk_run_call_connect {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64]} {k : Tup Val [i64] → Expr Val Cont rs}
    (hConn : Γ.Has "kissat_walk_connect_occurrences" walkConnectOccsSpec)
    {hp ncl : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    (hargs : vals args = (hp, ncl, ())) (hb : WalkHdrBounds h)
    (hlen : ArrLensOk h walkRunArrs vs) (hexps : WalkTblExpsOk vs.scratch_buf)
    (hm : WalkRunMem h hp vs R m)
    (hk : ∀ r vs' m', r.toNat ≤ ncl.toNat → ArrLensOk h walkRunArrs vs' →
      WalkTblExpsOk vs'.scratch_buf →
      (∀ a, a ∉ [.wsort, .tarjan_mark, .tarjan_reach, .scratch_buf] → vs' a = vs a) →
      WalkRunMem h hp vs' R m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call "kissat_walk_connect_occurrences" args k) m := by
  refine wp_call_of_spec args k ?_; rw [hargs]
  have hm1 := walk_carve walkConnectArrs_sub_walkRun walkRunArrs_nodup walkConnectArrs_nodup hm
  refine hConn (hp, ncl, ()) m _ X
    ⟨h, vs, ArrSet h (walkRunArrs.filter (· ∉ walkConnectArrs)) vs ⋆ R,
      hb, (fun a ha => hlen a (walkConnectArrs_sub_walkRun ha)),
      by simpa only [sep_assoc] using hm1,
      fun ws' tmk' trc' scr' r m' hws htmk htrc hscr hpres hr hm' => ?_⟩
  let vs1 := vs.set .wsort ws'
  let vs2 := vs1.set .tarjan_mark tmk'
  let vs3 := vs2.set .tarjan_reach trc'
  let vs' := vs3.set .scratch_buf scr'
  have hl1 : ArrLensOk h walkRunArrs vs1 := walk_arrLensOk_set hlen hws
  have hl2 : ArrLensOk h walkRunArrs vs2 :=
    walk_arrLensOk_set hl1 (by
      dsimp only [vs1]; rw [ArrVals.get_set_ne (a := .wsort) vs (by decide) ws']; exact htmk)
  have hl3 : ArrLensOk h walkRunArrs vs3 :=
    walk_arrLensOk_set hl2 (by
      dsimp only [vs2, vs1]
      rw [ArrVals.get_set_ne (a := .tarjan_mark) vs1 (by decide) tmk',
        ArrVals.get_set_ne (a := .wsort) vs (by decide) ws']
      exact htrc)
  have hlen' : ArrLensOk h walkRunArrs vs' :=
    walk_arrLensOk_set hl3 (by
      dsimp only [vs3, vs2, vs1]
      rw [ArrVals.get_set_ne (a := .tarjan_reach) vs2 (by decide) trc',
        ArrVals.get_set_ne (a := .tarjan_mark) vs1 (by decide) tmk',
        ArrVals.get_set_ne (a := .wsort) vs (by decide) ws']; exact hscr)
  have hcfg : h.CfgEq h := by cases h; rfl
  have hunMut : ∀ a, a ∉ [.wsort, .tarjan_mark, .tarjan_reach, .scratch_buf] →
      vs' a = vs a := fun a ha => by
    dsimp only [vs', vs3, vs2, vs1]
    rw [ArrVals.get_set_ne (a := .scratch_buf) vs3 (by rintro rfl; exact ha (by decide)) scr',
      ArrVals.get_set_ne (a := .tarjan_reach) vs2 (by rintro rfl; exact ha (by decide)) trc',
      ArrVals.get_set_ne (a := .tarjan_mark) vs1 (by rintro rfl; exact ha (by decide)) tmk',
      ArrVals.get_set_ne (a := .wsort) vs (by rintro rfl; exact ha (by decide)) ws']
  have hun : ∀ a, a ∉ walkConnectArrs → vs' a = vs a := fun a ha =>
    hunMut a (fun hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> exact ha (by decide))
  exact hk r vs' m' hr hlen' (walkTblExpsOk_of_prefixPres hpres hexps) hunMut
    (walk_merge walkConnectArrs_sub_walkRun walkRunArrs_nodup walkConnectArrs_nodup hcfg hun hm')

public theorem walk_run_call_effort {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64]} {k : Tup Val [i64] → Expr Val Cont rs}
    (hEff : Γ.Has "kissat_walk_effort" walkEffortSpec)
    {hp mf : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop}
    (hargs : vals args = (hp, mf, ())) (hm6 : M6Geom hp ext)
    (hm : WalkRunMem h hp vs (array64 (hp - 2304#64) ext ⋆ R) m)
    (hk : ∀ r ext' m', M6Geom hp ext' → M6ExtW2aRel ext ext' →
      WalkRunMem h hp vs (array64 (hp - 2304#64) ext' ⋆ R) m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call "kissat_walk_effort" args k) m := by
  refine wp_call_of_spec args k ?_; rw [hargs]
  refine hEff (hp, mf, ()) m _ X ⟨h, ext, ArrSet h walkRunArrs vs ⋆ R, hm6,
    (by unfold WalkRunMem at hm; framecalc using hm),
    fun r ext' m' hm6' hw2a' hm' =>
      hk r ext' m' hm6' hw2a' (by unfold WalkRunMem; framecalc using hm')⟩

public theorem walk_run_call_pick {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i32, i64]} {k : Tup Val [i64] → Expr Val Cont rs}
    (hPick : Γ.Has "kissat_walk_pick_literal" walkPickLiteralSpec)
    {hp ncl : BitVec 64} {cl_id : BitVec 32} {h : FullHdr} {vsBase vs : ArrVals}
    {R : Mem 64 → Prop}
    (hargs : vals args = (hp, cl_id, ncl, ())) (hcfg0 : h.CfgEq h)
    (hb : WalkHdrBounds h) (hlen : ArrLensOk h walkRunArrs vs)
    (hexps : WalkTblExpsOk vs.scratch_buf)
    (hun0 : ∀ a, a ∉ walkRunLoopArrs → vs a = vsBase a)
    (hm : WalkRunLoopMem h hp vsBase vs R m)
    (hk : ∀ r vs' m', ArrLensOk h walkRunArrs vs' → WalkTblExpsOk vs'.scratch_buf →
      (∀ a, a ∉ [.work_stk1, .work_stk2, .scratch_buf] → vs' a = vs a) →
      (∀ a, a ∉ walkRunLoopArrs → vs' a = vsBase a) →
      WalkRunLoopMem h hp vsBase vs' R m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call "kissat_walk_pick_literal" args k) m := by
  have hm0 : WalkRunMem h hp vs R m := walk_run_exit_loop hcfg0 hun0 hm
  have hm1 := walk_carve walkPickArrs_sub_walkRun walkRunArrs_nodup walkPickArrs_nodup hm0
  refine wp_call_of_spec args k ?_; rw [hargs]
  refine hPick (hp, cl_id, ncl, ()) m _ X
    ⟨h, vs, ArrSet h (walkRunArrs.filter (· ∉ walkPickArrs)) vs ⋆ R,
      hb, (fun a ha => hlen a (walkPickArrs_sub_walkRun ha)), hexps,
      by simpa only [sep_assoc] using hm1, fun wk1' wk2' scr' r m' h1 h2 h3 hx hm' => ?_⟩
  let vs1 := vs.set .work_stk1 wk1'
  let vs2 := vs1.set .work_stk2 wk2'
  let vs' := vs2.set .scratch_buf scr'
  have hl1 : ArrLensOk h walkRunArrs vs1 := walk_arrLensOk_set hlen h1
  have hl2 : ArrLensOk h walkRunArrs vs2 :=
    walk_arrLensOk_set hl1 (by
      dsimp only [vs1]; rw [ArrVals.get_set_ne (a := .work_stk1) vs (by decide) wk1']; exact h2)
  have hlen' : ArrLensOk h walkRunArrs vs' :=
    walk_arrLensOk_set hl2 (by
      dsimp only [vs2, vs1]
      rw [ArrVals.get_set_ne (a := .work_stk2) vs1 (by decide) wk2',
        ArrVals.get_set_ne (a := .work_stk1) vs (by decide) wk1']
      exact h3)
  have hunMut : ∀ a, a ∉ [.work_stk1, .work_stk2, .scratch_buf] → vs' a = vs a := fun a ha => by
    dsimp only [vs', vs2, vs1]
    rw [ArrVals.get_set_ne (a := .scratch_buf) vs2 (by rintro rfl; exact ha (by decide)) scr',
      ArrVals.get_set_ne (a := .work_stk2) vs1 (by rintro rfl; exact ha (by decide)) wk2',
      ArrVals.get_set_ne (a := .work_stk1) vs (by rintro rfl; exact ha (by decide)) wk1']
  have hun : ∀ a, a ∉ walkPickArrs → vs' a = vs a := fun a ha =>
    hunMut a (fun hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> exact ha (by decide))
  have hun' : ∀ a, a ∉ walkRunLoopArrs → vs' a = vsBase a := fun a ha => by
    have h1n : a ≠ .scratch_buf := by rintro rfl; exact ha (by decide)
    have h2n : a ≠ .work_stk2 := by rintro rfl; exact ha (by decide)
    have h3n : a ≠ .work_stk1 := by rintro rfl; exact ha (by decide)
    have heq : vs' a = vs a := by
      dsimp only [vs', vs2, vs1]
      rw [ArrVals.get_set_ne (a := .scratch_buf) vs2 h1n scr',
        ArrVals.get_set_ne (a := .work_stk2) vs1 h2n wk2',
        ArrVals.get_set_ne (a := .work_stk1) vs h3n wk1']
    exact heq.trans (hun0 a ha)
  have hm'' := walk_merge walkPickArrs_sub_walkRun walkRunArrs_nodup
    walkPickArrs_nodup hcfg0 hun hm'
  have hc := walk_carve walkRunLoopArrs_sub walkRunArrs_nodup walkRunLoopArrs_nodup hm''
  rw [walkRunLoopArrs_eq, ← walk_arrSet_congr_unowned (as := walkRunArrs) hcfg0 hun'] at hc
  refine hk r vs' m' hlen' hx hunMut hun' ?_
  unfold WalkRunLoopMem
  exact by framecalc using hc

public theorem walk_run_call_flip {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i32, i64, i64]}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hFlip : Γ.Has "kissat_walk_flip_literal" walkFlipLiteralSpec)
    {hp ncl ulen : BitVec 64} {flip_lit : BitVec 32} {h : FullHdr} {vsBase vs : ArrVals}
    {R : Mem 64 → Prop}
    (hargs : vals args = (hp, flip_lit, ncl, ulen, ())) (hcfg0 : h.CfgEq h)
    (hb : WalkHdrBounds h) (hlen : ArrLensOk h walkRunArrs vs)
    (hexps : WalkTblExpsOk vs.scratch_buf)
    (hun0 : ∀ a, a ∉ walkRunLoopArrs → vs a = vsBase a)
    (hm : WalkRunLoopMem h hp vsBase vs R m)
    (hk : ∀ r vs' m', (r &&& 0xFFFFFFFF#64).toNat ≤ ncl.toNat →
      ArrLensOk h walkRunArrs vs' → WalkTblExpsOk vs'.scratch_buf →
      (∀ a, a ∉ [.walk_vals, .scratch_buf] → vs' a = vs a) →
      (∀ a, a ∉ walkRunLoopArrs → vs' a = vsBase a) →
      WalkRunLoopMem h hp vsBase vs' R m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call "kissat_walk_flip_literal" args k) m := by
  have hm0 : WalkRunMem h hp vs R m := walk_run_exit_loop hcfg0 hun0 hm
  have hm1 := walk_carve walkFlipArrs_sub_walkRun walkRunArrs_nodup walkFlipArrs_nodup hm0
  refine wp_call_of_spec args k ?_; rw [hargs]
  refine hFlip (hp, flip_lit, ncl, ulen, ()) m _ X
    ⟨h, vs, ArrSet h (walkRunArrs.filter (· ∉ walkFlipArrs)) vs ⋆ R,
      hb, (fun a ha => hlen a (walkFlipArrs_sub_walkRun ha)),
      by simpa only [sep_assoc] using hm1, fun wv' scr' r m' hwv hscr hpres hr hm' => ?_⟩
  let vs1 := vs.set .walk_vals wv'
  let vs' := vs1.set .scratch_buf scr'
  have hl1 : ArrLensOk h walkRunArrs vs1 := walk_arrLensOk_set hlen hwv
  have hlen' : ArrLensOk h walkRunArrs vs' :=
    walk_arrLensOk_set hl1 (by
      dsimp only [vs1]; rw [ArrVals.get_set_ne (a := .walk_vals) vs (by decide) wv']; exact hscr)
  have hunMut : ∀ a, a ∉ [.walk_vals, .scratch_buf] → vs' a = vs a := fun a ha => by
    dsimp only [vs', vs1]
    rw [ArrVals.get_set_ne (a := .scratch_buf) vs1 (by rintro rfl; exact ha (by decide)) scr',
      ArrVals.get_set_ne (a := .walk_vals) vs (by rintro rfl; exact ha (by decide)) wv']
  have hun : ∀ a, a ∉ walkFlipArrs → vs' a = vs a := fun a ha =>
    hunMut a (fun hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> exact ha (by decide))
  have hun' : ∀ a, a ∉ walkRunLoopArrs → vs' a = vsBase a := fun a ha => by
    have h1n : a ≠ .scratch_buf := by rintro rfl; exact ha (by decide)
    have h2n : a ≠ .walk_vals := by rintro rfl; exact ha (by decide)
    have heq : vs' a = vs a := by
      dsimp only [vs', vs1]
      rw [ArrVals.get_set_ne (a := .scratch_buf) vs1 h1n scr',
        ArrVals.get_set_ne (a := .walk_vals) vs h2n wv']
    exact heq.trans (hun0 a ha)
  have hm'' := walk_merge walkFlipArrs_sub_walkRun walkRunArrs_nodup
    walkFlipArrs_nodup hcfg0 hun hm'
  have hc := walk_carve walkRunLoopArrs_sub walkRunArrs_nodup walkRunLoopArrs_nodup hm''
  rw [walkRunLoopArrs_eq, ← walk_arrSet_congr_unowned (as := walkRunArrs) hcfg0 hun'] at hc
  refine hk r vs' m' hr hlen' (walkTblExpsOk_of_prefixPres hpres hexps) hunMut hun' ?_
  unfold WalkRunLoopMem
  exact by framecalc using hc

public theorem walk_run_call_save_min {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64, .bool]}
    {k : Tup Val [] → Expr Val Cont rs}
    (hSave : Γ.Has "kissat_walk_save_minimum" walkSaveMinSpec)
    {hp bp : BitVec 64} {tok : Bool} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    (hargs : vals args = (hp, bp, tok, ())) (hb : WalkHdrBounds h)
    (hlen : ArrLensOk h walkRunArrs vs) (hm : WalkRunMem h hp vs R m)
    (hk : ∀ vs' m', ArrLensOk h walkRunArrs vs' →
      (∀ a, a ∉ [.phases, .walk_best] → vs' a = vs a) →
      WalkRunMem h hp vs' R m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "kissat_walk_save_minimum" args k) m := by
  refine wp_call_of_spec args k ?_; rw [hargs]
  have hm1 := walk_carve walkSaveMinArrs_sub_walkRun walkRunArrs_nodup walkSaveMinArrs_nodup hm
  refine hSave (hp, bp, tok, ()) m _ X
    ⟨h, vs, ArrSet h (walkRunArrs.filter (· ∉ walkSaveMinArrs)) vs ⋆ R,
      hb.dense.max_vars_lt, (fun a ha => hlen a (walkSaveMinArrs_sub_walkRun ha)),
      by simpa only [sep_assoc] using hm1, fun ph' wb' m' hph hwb hm' => ?_⟩
  let vs1 := vs.set .phases ph'
  let vs' := vs1.set .walk_best wb'
  have hl1 : ArrLensOk h walkRunArrs vs1 := walk_arrLensOk_set hlen hph
  have hlen' : ArrLensOk h walkRunArrs vs' :=
    walk_arrLensOk_set hl1 (by
      dsimp only [vs1]; rw [ArrVals.get_set_ne (a := .phases) vs (by decide) ph']; exact hwb)
  have hcfg : h.CfgEq h := by cases h; rfl
  have hunMut : ∀ a, a ∉ [.phases, .walk_best] → vs' a = vs a := fun a ha => by
    dsimp only [vs', vs1]
    rw [ArrVals.get_set_ne (a := .walk_best) vs1 (by rintro rfl; exact ha (by decide)) wb',
      ArrVals.get_set_ne (a := .phases) vs (by rintro rfl; exact ha (by decide)) ph']
  have hun : ∀ a, a ∉ walkSaveMinArrs → vs' a = vs a := fun a ha =>
    hunMut a (fun hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> exact ha (by decide))
  exact hk vs' m' hlen' hunMut (walk_merge walkSaveMinArrs_sub_walkRun walkRunArrs_nodup
    walkSaveMinArrs_nodup hcfg hun hm')

/-! ## 4. Shared `walkRunSpec` Exit Packaging & `leave_dense_ret` Helper -/

/-- Exact postcondition continuation type of `walkRunSpec`. -/
public abbrev WalkRunPostQ (F0 : CNF Nat) (F_cur : List (List Nat)) (h0 : FullHdr)
    (hp : BitVec 64) (vs0 : ArrVals) (R : Mem 64 → Prop) (Q : Tup Val [] → Mem 64 → Prop) :
    Prop :=
  ∀ (unass' unfl' wlen' wu' fuel' ctype' cref' c0' c1' oom' te' prop' st' qsi' qss' qf' ql'
      hl' nb' ag' ni' inc' wcnt' : BitVec 64)
    (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
    let h' := walkRunHdr h0 unass' unfl' wlen' wu' fuel' ctype' cref' c0' c1' oom' te' prop' st'
      qsi' qss' qf' ql' hl' nb' ag' ni' inc' wcnt'
    M6Geom hp ext' → WalkHdrBounds h' → ArrLensOk h' walkRunArrs vs' →
    (∀ a, a ∉ walkRunArrs → vs' a = vs0 a) →
    vs'.glue_used[23]? = vs0.glue_used[23]? →
    CoreWitnessInv F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
    LitMarksClear h'.max_vars.toNat vs'.lit_mark →
    ArenaVarsNodup h'.arena_len.toNat vs'.arena →
    ArenaRefsGarbPerm h0.arena_len.toNat vs0.arena vs'.arena →
    h'.fuel.toNat ≤ h0.fuel.toNat →
    (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' walkRunArrs vs' ⋆ R) m' →
    Q () m'

public theorem walk_run_ret0 {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr}
    {hp : BitVec 64} {ext0 : List (BitVec 64)} {vs0 : ArrVals} {R : Mem 64 → Prop}
    {Q : Tup Val [] → Mem 64 → Prop} {m : Mem 64}
    (hg0 : M6Geom hp ext0) (hbd0 : WalkHdrBounds h0) (hlen0 : ArrLensOk h0 walkRunArrs vs0)
    (hcw0 : CoreWitnessInv F0 F_cur h0 vs0) (hwat0 : DenseWatchLargeOk h0 vs0)
    (hlm0 : LitMarksClear h0.max_vars.toNat vs0.lit_mark)
    (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hm0 : (Eq (h0.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆ ArrSet h0 walkRunArrs vs0 ⋆ R) m)
    (hQ : WalkRunPostQ F0 F_cur h0 hp vs0 R Q) : Q () m := by
  have heq0 : h0 = walkRunHdr h0 h0.unassigned h0.unflushed h0.wlen h0.wusable h0.fuel
      h0.confl_type h0.confl_ref h0.confl_lit0 h0.confl_lit1 h0.oom h0.trail_end h0.propagated
      h0.search_ticks h0.q_search_idx h0.q_search_stamp h0.q_first h0.q_last h0.heap_len
      h0.num_binary h0.arena_garbage h0.num_irred h0.inconsistent h0.walk_cnt_stat := by
    cases h0; rfl
  rw [heq0] at hm0
  exact hQ h0.unassigned h0.unflushed h0.wlen h0.wusable h0.fuel h0.confl_type h0.confl_ref
    h0.confl_lit0 h0.confl_lit1 h0.oom h0.trail_end h0.propagated h0.search_ticks h0.q_search_idx
    h0.q_search_stamp h0.q_first h0.q_last h0.heap_len h0.num_binary h0.arena_garbage h0.num_irred
    h0.inconsistent h0.walk_cnt_stat ext0 vs0 m
    hg0 (by rw [← heq0]; exact hbd0) (by rw [← heq0]; exact hlen0) (fun _ _ => rfl) rfl
    (by rw [← heq0]; exact hcw0) (by rw [← heq0]; exact hwat0) (by rw [← heq0]; exact hlm0)
    (by rw [← heq0]; exact hnd0) arenaRefsGarbPerm_refl (Nat.le_refl _) hm0

public theorem walk_run_ret_enter_oom {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 : FullHdr} {hp wlen1 wu1 nb1 oom1 : BitVec 64} {ext0 : List (BitVec 64)}
    {vs0 vsR1 : ArrVals} {R : Mem 64 → Prop} {Q : Tup Val [] → Mem 64 → Prop} {mR1 : Mem 64}
    (hg0 : M6Geom hp ext0) (hcl0 : h0.cur_level = 0#64) (hdm0 : h0.dense_mode = 0#64)
    (hcw0 : CoreWitnessInv F0 F_cur h0 vs0) (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hbdR1 : WalkHdrBounds (walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1))
    (hlenR1 : ArrLensOk (walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1) walkRunArrs vsR1)
    (hunR1 : ∀ a, a ∉ walkEnterDenseArrs → vsR1 a = vs0 a)
    (hvaR1 : vsR1.values = vs0.values) (hlvR1 : vsR1.level = vs0.level)
    (hlmR1 : LitMarksClear (walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1).max_vars.toNat vsR1.lit_mark)
    (hwatR1 : WatchesInv F_cur (walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1).cur_vars.toNat
      (walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1).arena_len.toNat
      (walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1).wlen.toNat
      vsR1.arena vsR1.watch_vec vsR1.watch_stk)
    (hnilR1 : ∀ l < 2 * (walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1).cur_vars.toNat,
      arenaWatchLargePairs vsR1.watch_stk (watchOff vsR1.watch_vec l)
        (watchSize vsR1.watch_vec l) = [])
    (hmR1 : WalkRunMem (walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1) hp vsR1
      (array64 (hp - 2304#64) ext0 ⋆ R) mR1)
    (hQ : WalkRunPostQ F0 F_cur h0 hp vs0 R Q) : Q () mR1 := by
  let hR1 := walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1
  have heq : hR1 = walkRunHdr h0 h0.unassigned h0.unflushed wlen1 wu1 h0.fuel h0.confl_type
      h0.confl_ref h0.confl_lit0 h0.confl_lit1 oom1 h0.trail_end h0.propagated h0.search_ticks
      h0.q_search_idx h0.q_search_stamp h0.q_first h0.q_last h0.heap_len nb1 h0.arena_garbage
      h0.num_irred h0.inconsistent h0.walk_cnt_stat := by
    dsimp only [hR1]; cases h0; rfl
  have harR1 : vsR1.arena = vs0.arena := hunR1 .arena (by decide)
  have hcwR1 : CoreWitnessInv F0 F_cur hR1 vsR1 :=
    walk_coreWitnessInv_of_arenaPermEq hcw0 hcl0 (by cases h0; rfl) (by cases h0; rfl)
      (by cases h0; rfl) (by cases h0; rfl) (by cases h0; rfl) hvaR1 hlvR1
      (hunR1 .reason (by decide)) (hunR1 .trail (by decide))
      (hunR1 .trail_pos (by decide)) (hunR1 .frame_trail (by decide))
      (by rw [show hR1.cur_vars = h0.cur_vars from by cases h0; rfl,
          show hR1.arena_len = h0.arena_len from by cases h0; rfl, harR1]; exact hcw0.arena)
      (by rw [show hR1.dense_mode = h0.dense_mode from by cases h0; rfl, hdm0]
          simpa [ModeWatchesInv] using hwatR1)
      (by rw [harR1]; exact arenaRefsGarbPerm_refl)
      (by rw [show hR1.arena_len = h0.arena_len from by cases h0; rfl, harR1]; exact hcw0.srch_ok)
  have hwat_oom : DenseWatchLargeOk hR1 vsR1 := fun _ l hl => by
    rw [hnilR1 l hl]; exact ⟨List.nodup_nil, fun _ hm => by cases hm⟩
  have hm' : (Eq (hR1.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆ ArrSet hR1 walkRunArrs vsR1 ⋆ R)
      mR1 := by
    unfold WalkRunMem at hmR1; framecalc using hmR1
  rw [heq] at hm'
  exact hQ h0.unassigned h0.unflushed wlen1 wu1 h0.fuel h0.confl_type h0.confl_ref h0.confl_lit0
    h0.confl_lit1 oom1 h0.trail_end h0.propagated h0.search_ticks h0.q_search_idx h0.q_search_stamp
    h0.q_first h0.q_last h0.heap_len nb1 h0.arena_garbage h0.num_irred h0.inconsistent
    h0.walk_cnt_stat ext0 vsR1 mR1
    hg0 (by rw [← heq]; exact hbdR1) (by rw [← heq]; exact hlenR1)
    (walk_unowned_mono walkEnterDenseArrs_sub_walkRun hunR1)
    (by rw [show vsR1.glue_used = vs0.glue_used from hunR1 .glue_used (by decide)])
    (by rw [← heq]; exact hcwR1) (by rw [← heq]; exact hwat_oom)
    (by rw [← heq]; exact hlmR1)
    (by rw [← heq, show hR1.arena_len = h0.arena_len from by cases h0; rfl, harR1]; exact hnd0)
    (by rw [harR1]; exact arenaRefsGarbPerm_refl)
    (by rw [← heq]; exact Nat.le_refl _) hm'

/-- AST block for `kissat_walk_run`'s shared exit:
`kissat_watch_large_clauses` + optional `kissat_search_propagate` + `walk_cnt_stat += 1; ret`. -/
@[expose, reducible] public def walkRunLeaveDenseRetExpr (hp : Val i64) : Expr Val Cont [] :=
  @Expr.call Val Cont _ "kissat_watch_large_clauses" [i64] [] (Arg.var hp, ()) fun _ =>
  Expr.group
    (fun _Js =>
      Blocks.cons
        (fun (_ : Tup Val []) =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 1112, ()) }
            fun p_24 =>
          Expr.load i64 (Arg.var p_24.fst) fun ld =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.imm 1, ()) }
            fun p_25 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 1112, ()) }
            fun p =>
          Expr.store (t := i64) (Arg.var p_25.fst) (Arg.var p.fst) (Expr.ret ()))
        Blocks.nil)
    fun Js =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 760, ()) }
      fun p_23 =>
    Expr.load i64 (Arg.var p_23.fst) fun ld =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl,
        args := (Arg.var ld, Arg.imm 0, ()) }
      fun p_24 =>
    Expr.jnz (Arg.var p_24.fst)
      (Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 152, ()) }
        fun p_25 =>
       Expr.store (t := i64) (Arg.imm 0) (Arg.var p_25.fst)
         (Expr.group
           (fun _Js_1 =>
             Blocks.cons (fun (_ : Tup Val []) => Expr.jump Js.fst ()) Blocks.nil)
           fun Js_in =>
           @Expr.call Val Cont _ "kissat_search_propagate" [i64] [i64] (Arg.var hp, ()) fun p_26 =>
           Expr.let_
             { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl,
               args := (Arg.var p_26.fst, Arg.imm 1, ()) }
             fun p_27 =>
           Expr.jnz (Arg.var p_27.fst)
             (Expr.let_
               { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var hp, Arg.imm 1024, ()) }
               fun p =>
              Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.jump Js_in.fst ()))
             (Expr.jump Js_in.fst ())))
      (Expr.jump Js.fst ())

private theorem walk_false_lit_entailed {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (hcl0 : h.cur_level = 0#64) {l : Nat} (hlt : l < 2 * h.cur_vars.toNat)
    (hfals : vs.values[l]?.getD 0#8 = 0xFF#8) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]) := by
  have hl1 : l ^^^ 1 < 2 * h.cur_vars.toNat := by grind [Proofs.Common.nat_xor1_div2]
  have h1 := (hw.vals_neg_iff l hlt).mp hfals
  have hcl : h.cur_level.toNat = 0 := by rw [hcl0]; rfl
  have hle := hw.vals_lvl_le _ hl1 h1
  rw [hcl] at hle
  exact hw.vals_level0_sound _ hl1 h1 (Nat.le_zero.mp hle)

private theorem walk_propConflictOkW_root_unsat {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (hc : PropConflictOkW F_cur h vs) (hl0 : h.cur_level = 0#64) :
    (cnfOfClauses F_cur).Unsat := by
  rcases hc.type_ok with h1 | h2
  · obtain ⟨hl0_lt, hl1_lt, hv0, hv1, hent⟩ := hc.bin h1
    have hn0 := walk_false_lit_entailed hw hl0 hl0_lt hv0
    have hn1 := walk_false_lit_entailed hw hl0 hl1_lt hv1
    exact unsat_of_entails_nil (entails_of_mem_or_false hent fun q hq => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl
      · exact Or.inr hn0
      · exact Or.inr hn1)
  · obtain ⟨_, href, hng, _, hall⟩ := hc.large h2
    have hent := hw.arena.entails h.confl_ref.toNat href hng
    have hlts := hw.arena.lits_lt h.confl_ref.toNat href hng
    exact unsat_of_entails_nil (entails_of_mem_or_false hent fun q hq =>
      Or.inr (walk_false_lit_entailed hw hl0 (hlts q hq) (hall q hq)))

private abbrev WalkRunExitState (F0 : CNF Nat) (F_cur : List (List Nat)) (h0 : FullHdr)
    (hp nb ag ni : BitVec 64) (vs0 : ArrVals) (R : Mem 64 → Prop) (mF : Mem 64) : Prop :=
  ∃ (hF : FullHdr) (extF : List (BitVec 64)) (vsF : ArrVals),
    hF = (((((propSearchHdr h0 hF.unassigned hF.unflushed hF.wlen hF.wusable hF.fuel
        hF.confl_type hF.confl_ref hF.confl_lit0 hF.confl_lit1 hF.oom hF.trail_end hF.propagated
        hF.search_ticks hF.q_search_idx hF.q_search_stamp hF.q_first hF.q_last
        hF.heap_len).set_num_binary nb).set_arena_garbage ag).set_num_irred ni).set_inconsistent
      hF.inconsistent).set_walk_cnt_stat hF.walk_cnt_stat ∧
    M6Geom hp extF ∧ WalkHdrBounds hF ∧ ArrLensOk hF walkRunArrs vsF ∧
    (∀ a, a ∉ walkRunArrs → vsF a = vs0 a) ∧
    vsF.glue_used[23]? = vs0.glue_used[23]? ∧
    CoreWitnessInv F0 F_cur hF vsF ∧ DenseWatchLargeOk hF vsF ∧
    LitMarksClear hF.max_vars.toNat vsF.lit_mark ∧
    ArenaVarsNodup hF.arena_len.toNat vsF.arena ∧
    ArenaRefsGarbPerm h0.arena_len.toNat vs0.arena vsF.arena ∧
    hF.fuel.toNat ≤ h0.fuel.toNat ∧
    WalkRunMem hF hp vsF (array64 (hp - 2304#64) extF ⋆ R) mF

private theorem walk_run_finish_ret_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr} {hp nb ag ni : BitVec 64}
    {vs0 : ArrVals} {R : Mem 64 → Prop} {mF : Mem 64}
    (hEx : WalkRunExitState F0 F_cur h0 hp nb ag ni vs0 R mF)
    (hQ : WalkRunPostQ F0 F_cur h0 hp vs0 R Q) :
    wp Γ Q X
      (Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 1112, ()) }
        fun p_24 =>
       Expr.load i64 (Arg.var p_24.fst) fun ld =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.imm 1, ()) }
         fun p_25 =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 1112, ()) }
         fun p =>
       Expr.store (t := i64) (Arg.var p_25.fst) (Arg.var p.fst) (Expr.ret ())) mF := by
  rcases hEx with ⟨hF, extF, vsF, hF_eq, hgF, hbdF, hlenF, hunF, hglF, hcwF, hwatF, hlmF, hndF,
    hpmF, hfuF, hmF⟩
  unfold WalkRunMem at hmF
  sym =>
   fsteps_nogrp; ftactic =>
   rename_i mEnd hmEnd
   let hEnd := hF.set_walk_cnt_stat (hF.walk_cnt_stat + 1#64)
   have hEnd_eq : hEnd = walkRunHdr h0 hF.unassigned hF.unflushed hF.wlen hF.wusable hF.fuel
       hF.confl_type hF.confl_ref hF.confl_lit0 hF.confl_lit1 hF.oom hF.trail_end hF.propagated
       hF.search_ticks hF.q_search_idx hF.q_search_stamp hF.q_first hF.q_last hF.heap_len nb ag
       ni hF.inconsistent (hF.walk_cnt_stat + 1#64) := by
     have h3 := congrArg (·.set_walk_cnt_stat (hF.walk_cnt_stat + 1#64)) hF_eq
     change hEnd = _ at h3; rw [h3]; cases h0; rfl
   have hcfg : hF.CfgEq hEnd := by cases hF; rfl
   have hcv : hEnd.cur_vars = hF.cur_vars := by cases hF; rfl
   have hal : hEnd.arena_len = hF.arena_len := by cases hF; rfl
   have hwl : hEnd.wlen = hF.wlen := by cases hF; rfl
   have hdm : hEnd.dense_mode = hF.dense_mode := by cases hF; rfl
   have hoom : hEnd.oom = hF.oom := by cases hF; rfl
   have hte : hEnd.trail_end = hF.trail_end := by cases hF; rfl
   have hpr : hEnd.propagated = hF.propagated := by cases hF; rfl
   have hcl : hEnd.cur_level = hF.cur_level := by cases hF; rfl
   have hin : hEnd.inconsistent = hF.inconsistent := by cases hF; rfl
   have hmx : hEnd.max_vars = hF.max_vars := congrArg FullHdrCfg.max_vars hcfg
   have hm' : (Eq (hEnd.At hp) ⋆ array64 (hp - 2304#64) extF ⋆ ArrSet hEnd walkRunArrs vsF ⋆ R)
       mEnd := by
     rw [← ArrSet.congr_hdr hcfg]
     unfold FullHdr.At; framecalc using hmEnd
   rw [hEnd_eq] at hm'
   exact hQ hF.unassigned hF.unflushed hF.wlen hF.wusable hF.fuel hF.confl_type hF.confl_ref
     hF.confl_lit0 hF.confl_lit1 hF.oom hF.trail_end hF.propagated hF.search_ticks hF.q_search_idx
     hF.q_search_stamp hF.q_first hF.q_last hF.heap_len nb ag ni hF.inconsistent
     (hF.walk_cnt_stat + 1#64) extF vsF mEnd hgF
     (by rw [← hEnd_eq]; exact walkHdrBounds_of_cfgEq hcfg hbdF hcv hal hwl hte hpr)
     (by rw [← hEnd_eq]; exact arrLensOk_congr_hdr hcfg hlenF) hunF hglF
     (by rw [← hEnd_eq]; exact
         walk_coreWitnessInv_congr hcwF hcv hal hwl hte hcl hdm hin
           rfl rfl rfl rfl rfl rfl rfl rfl rfl)
     (by rw [← hEnd_eq]; exact denseWatchLargeOk_congr hwatF hdm hcv hal hoom rfl rfl rfl)
     (by rw [← hEnd_eq, hmx]; exact hlmF)
     (by rw [← hEnd_eq, hal]; exact hndF) hpmF
     (by rw [← hEnd_eq]; change hF.fuel.toNat ≤ h0.fuel.toNat; exact hfuF) hm'

public theorem walk_run_leave_dense_ret_wp {Γ : Env} {Q : Post []} {X : XPost}
    (hWl : Γ.Has "kissat_watch_large_clauses" watchLargeWalkRunSpec)
    (hSp : Γ.Has "kissat_search_propagate" searchPropagateWalkRunSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 hE : FullHdr} {hp nb ag ni : BitVec 64}
    {ext0 : List (BitVec 64)} {vs0 vsE : ArrVals} {R : Mem 64 → Prop} {mE : Mem 64}
    (hg0 : M6Geom hp ext0) (hdel0 : h0.delayed_cap.toNat < dimacsBound)
    (hcl0 : h0.cur_level = 0#64) (hdm0 : h0.dense_mode = 0#64)
    (hcw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (hE_eq : hE = ((((((h0.set_wlen hE.wlen).set_wusable hE.wusable).set_num_binary
      nb).set_oom hE.oom).set_arena_garbage ag).set_num_irred ni).set_fuel hE.fuel)
    (hbdE : WalkHdrBounds hE) (hlenE : ArrLensOk hE walkRunArrs vsE)
    (hunE : ∀ a, a ∉ walkRunArrs → vsE a = vs0 a)
    (hvaE : vsE.values = vs0.values) (hlvE : vsE.level = vs0.level)
    (hreE : vsE.reason = vs0.reason) (htrE : vsE.trail = vs0.trail)
    (htpE : vsE.trail_pos = vs0.trail_pos) (hglE : vsE.glue_used[23]? = vs0.glue_used[23]?)
    (harE : ArenaClausesInv F_cur hE.cur_vars.toNat hE.arena_len.toNat vsE.arena)
    (hwatE : WatchesInv F_cur hE.cur_vars.toNat hE.arena_len.toNat hE.wlen.toNat
      vsE.arena vsE.watch_vec vsE.watch_stk)
    (hnilE : ∀ l < 2 * hE.cur_vars.toNat,
      arenaWatchLargePairs vsE.watch_stk (watchOff vsE.watch_vec l) (watchSize vsE.watch_vec l) =
        [])
    (hlmE : LitMarksClear hE.max_vars.toNat vsE.lit_mark)
    (hndE : ArenaVarsNodup hE.arena_len.toNat vsE.arena)
    (hsrchE : arenaLargeSrchOk (arenaClauseRefs vsE.arena hE.arena_len.toNat) vsE.arena)
    (hpmE : ArenaRefsGarbPerm h0.arena_len.toNat vs0.arena vsE.arena)
    (hfuE : hE.fuel.toNat ≤ h0.fuel.toNat)
    (hmE : WalkRunMem hE hp vsE (array64 (hp - 2304#64) ext0 ⋆ R) mE)
    (hQ : WalkRunPostQ F0 F_cur h0 hp vs0 R Q) :
    wp Γ Q X (walkRunLeaveDenseRetExpr hp) mE := by
  have hcfg0E : h0.CfgEq hE := by rw [hE_eq]; cases h0; rfl
  have hdelE : hE.delayed_cap.toNat < dimacsBound := by rw [hE_eq]; cases h0; exact hdel0
  have hclE : hE.cur_level = 0#64 := by rw [hE_eq]; cases h0; exact hcl0
  have hdmE : hE.dense_mode = 0#64 := by rw [hE_eq]; cases h0; exact hdm0
  have hal0E : hE.arena_len = h0.arena_len := by rw [hE_eq]; cases h0; rfl
  refine walk_run_call_watch_large (hp := hp) hWl rfl hbdE hlenE hdmE harE hndE hsrchE hwatE hnilE
    hmE fun oomW wlenW wuW vsW mW hbdW hlenW hunW hvaW hlvW harW hsrchW hwatW hwlW hpmW hmW => ?_
  let hW := ((hE.set_oom oomW).set_wlen wlenW).set_wusable wuW
  have hcfgEW : hE.CfgEq hW := by cases hE; rfl
  have hdmW : hW.dense_mode = 0#64 := by cases hE; exact hdmE
  have hclW : hW.cur_level = 0#64 := by cases hE; exact hclE
  have hdelW : hW.delayed_cap.toNat < dimacsBound := by cases hE; exact hdelE
  have hunW0 : ∀ a, a ∉ walkRunArrs → vsW a = vs0 a :=
    walk_unowned_trans hunE (walk_unowned_mono walkWatchLargeArrs_sub_walkRun hunW)
  have hglW : vsW.glue_used[23]? = vs0.glue_used[23]? := by
    rw [show vsW.glue_used = vsE.glue_used from hunW .glue_used (by decide), hglE]
  have hndW : ArenaVarsNodup hW.arena_len.toNat vsW.arena := by
    rw [show hW.arena_len = hE.arena_len from by cases hE; rfl]
    exact walk_arenaVarsNodup_of_perm (arenaPermEq_to_arenaRefsGarbPerm hpmW) hndE
  have hlmW : LitMarksClear hW.max_vars.toNat vsW.lit_mark := by
    rw [show hW.max_vars = hE.max_vars from congrArg FullHdrCfg.max_vars hcfgEW.symm,
      show vsW.lit_mark = vsE.lit_mark from hunW .lit_mark (by decide)]
    exact hlmE
  have hpmW0 : ArenaRefsGarbPerm h0.arena_len.toNat vs0.arena vsW.arena :=
    arenaRefsGarbPerm_trans hpmE (hal0E ▸ arenaPermEq_to_arenaRefsGarbPerm hpmW)
  have hcwW : CoreWitnessInv F0 F_cur hW vsW :=
    walk_coreWitnessInv_of_arenaPermEq hcw0 hcl0
      (by rw [show hW.cur_vars = hE.cur_vars from by cases hE; rfl, hE_eq]; cases h0; rfl)
      (by rw [show hW.arena_len = hE.arena_len from by cases hE; rfl, hal0E])
      (by rw [show hW.trail_end = hE.trail_end from by cases hE; rfl, hE_eq]; cases h0; rfl)
      (by rw [hclW, hcl0])
      (by rw [show hW.inconsistent = hE.inconsistent from by cases hE; rfl, hE_eq]; cases h0; rfl)
      (hvaW.trans hvaE) (hlvW.trans hlvE)
      ((hunW .reason (by decide)).trans hreE) ((hunW .trail (by decide)).trans htrE)
      ((hunW .trail_pos (by decide)).trans htpE) (hunW0 .frame_trail (by decide))
      (by rw [show hW.cur_vars = hE.cur_vars from by cases hE; rfl,
          show hW.arena_len = hE.arena_len from by cases hE; rfl]; exact harW)
      (by rw [show hW.cur_vars = hE.cur_vars from by cases hE; rfl,
          show hW.arena_len = hE.arena_len from by cases hE; rfl,
          show hW.wlen = wlenW from by cases hE; rfl, hdmW]
          simpa [ModeWatchesInv] using hwatW)
      hpmW0 (by rw [show hW.arena_len = hE.arena_len from by cases hE; rfl]; exact hsrchW)
  have hfuW : hW.fuel.toNat ≤ h0.fuel.toNat := by
    rw [show hW.fuel = hE.fuel from by cases hE; rfl]; exact hfuE
  have hW_fin_eq : hW = (((((propSearchHdr h0 hW.unassigned hW.unflushed hW.wlen hW.wusable
      hW.fuel hW.confl_type hW.confl_ref hW.confl_lit0 hW.confl_lit1 hW.oom hW.trail_end
      hW.propagated hW.search_ticks hW.q_search_idx hW.q_search_stamp hW.q_first hW.q_last
      hW.heap_len).set_num_binary nb).set_arena_garbage ag).set_num_irred ni).set_inconsistent
      hW.inconsistent).set_walk_cnt_stat hW.walk_cnt_stat := by
    dsimp only [hW]; rw [hE_eq]; cases h0; rfl
  refine wp_join_group (ts := [])
    (fun _ mF => WalkRunExitState F0 F_cur h0 hp nb ag ni vs0 R mF) ?_ ?_
  · intro _ ⟨⟩ mF hEx
    rw [Blocks.get_here]
    exact walk_run_finish_ret_wp hEx hQ
  · intro _ hJs
    unfold WalkRunMem at hmW
    sym =>
     fsteps_nogrp
     · ftactic =>
       rename_i m_dm hm_dm
       let hW1 := hW.set_propagated 0#64
       have hcfgW1 : hW.CfgEq hW1 := rfl
       have hbdW1 : WalkHdrBounds hW1 :=
         { dense :=
             { max_vars_lt := hbdW.dense.max_vars_lt
               arena_cap_lt := hbdW.dense.arena_cap_lt
               wcap_lt := hbdW.dense.wcap_lt
               cur_vars_le := hbdW.dense.cur_vars_le
               arena_len_le := hbdW.dense.arena_len_le
               wlen_le := hbdW.dense.wlen_le
               trail_end_le := hbdW.dense.trail_end_le
               propagated_le := Nat.zero_le _ }
           scratch_cap_lt := hbdW.scratch_cap_lt }
       have hdelW1 : hW1.delayed_cap.toNat < dimacsBound := hdelW
       have hlenW1 : ArrLensOk hW1 walkRunArrs vsW := arrLensOk_congr_hdr hcfgW1 hlenW
       have hcwW1 : CoreWitnessInv F0 F_cur hW1 vsW :=
         walk_coreWitnessInv_congr hcwW rfl rfl rfl rfl rfl rfl rfl
           rfl rfl rfl rfl rfl rfl rfl rfl rfl
       have hwlW1 : DenseWatchLargeOk hW1 vsW :=
         denseWatchLargeOk_congr hwlW rfl rfl rfl rfl rfl rfl rfl
       have hndW1 : ArenaVarsNodup hW1.arena_len.toNat vsW.arena := hndW
       have hdmW1 : hW1.dense_mode = 0#64 := hdmW
       have hmW_dm : WalkRunMem hW1 hp vsW (array64 (hp - 2304#64) ext0 ⋆ R) m_dm := by
         unfold WalkRunMem; rw [← ArrSet.congr_hdr hcfgW1]; exact by framecalc using hm_dm
       refine wp_join_group (ts := [])
         (fun _ mF => WalkRunExitState F0 F_cur h0 hp nb ag ni vs0 R mF) ?_ ?_
       · intro _ ⟨⟩ mF hEx
         rw [Blocks.get_here]
         sym => fsteps_nogrp; ftactic => exact hEx
       · intro _ _
         refine walk_run_call_search_propagate (hp := hp) hSp rfl hg0 hbdW1 hdelW1 hlenW1
           hcwW1 hwlW1 hndW1 hdmW1 hmW_dm fun r hS extS vsS mS hpost hunS hbdS hlenS hmS => ?_
         have hcfgWS : hW1.CfgEq hS := hpost.hdr.cfg
         have hunS0 : ∀ a, a ∉ walkRunArrs → vsS a = vs0 a :=
           walk_unowned_trans hunW0 (walk_unowned_mono propSearchArrs_sub_walkRun hunS)
         have hglS : vsS.glue_used[23]? = vs0.glue_used[23]? :=
           hpost.glue_used_23_eq.trans hglW
         have hlmS : LitMarksClear hS.max_vars.toNat vsS.lit_mark := by
           rw [show hS.max_vars = hS.cfg.max_vars from rfl,
             show hW.max_vars = hW1.cfg.max_vars from rfl,
             ← congrArg FullHdrCfg.max_vars hcfgWS] at *
           rw [show vsS.lit_mark = vsW.lit_mark from hunS .lit_mark (by decide)]
           exact hlmW
         have hpmS0 : ArenaRefsGarbPerm h0.arena_len.toNat vs0.arena vsS.arena :=
           arenaRefsGarbPerm_trans hpmW0
             (hal0E ▸ (show hW1.arena_len = hE.arena_len from rfl) ▸
               arenaPermEq_to_arenaRefsGarbPerm hpost.arena_perm)
         have hfuS : hS.fuel.toNat ≤ h0.fuel.toNat := Nat.le_trans hpost.fuel_le hfuW
         have hW1_fin_eq : hW1 = (((((propSearchHdr h0 hW1.unassigned hW1.unflushed hW1.wlen
             hW1.wusable hW1.fuel hW1.confl_type hW1.confl_ref hW1.confl_lit0 hW1.confl_lit1
             hW1.oom hW1.trail_end hW1.propagated hW1.search_ticks hW1.q_search_idx
             hW1.q_search_stamp hW1.q_first hW1.q_last hW1.heap_len).set_num_binary
           nb).set_arena_garbage ag).set_num_irred ni).set_inconsistent
           hW1.inconsistent).set_walk_cnt_stat hW1.walk_cnt_stat := by
           dsimp only [hW1]; rw [hW_fin_eq]; cases h0; rfl
         have hS_fin_eq : hS = (((((propSearchHdr h0 hS.unassigned hS.unflushed hS.wlen
             hS.wusable hS.fuel hS.confl_type hS.confl_ref hS.confl_lit0 hS.confl_lit1 hS.oom
             hS.trail_end hS.propagated hS.search_ticks hS.q_search_idx hS.q_search_stamp
             hS.q_first hS.q_last hS.heap_len).set_num_binary nb).set_arena_garbage
           ag).set_num_irred ni).set_inconsistent hS.inconsistent).set_walk_cnt_stat
           hS.walk_cnt_stat := by
           have hx := congrArg (fun x => propSearchHdr x hS.unassigned hS.unflushed hS.wlen
             hS.wusable hS.fuel hS.confl_type hS.confl_ref hS.confl_lit0 hS.confl_lit1 hS.oom
             hS.trail_end hS.propagated hS.search_ticks hS.q_search_idx hS.q_search_stamp
             hS.q_first hS.q_last hS.heap_len) hW1_fin_eq
           change propSearchHdr hW1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ at hx
           have hex := hpost.hdr.exact_eq
           rw [hx] at hex
           rw [hex]; cases h0; cases hS; rfl
         unfold WalkRunMem at hmS
         sym =>
          fsteps_nogrp
          · ftactic =>
            rename_i mInc hmInc
            have hr1 : r = 1#64 := by assumption
            have hunsat_cur := walk_propConflictOkW_root_unsat hpost.core
              (hpost.on_1 rfl hr1).2.2.1 (by rw [hpost.hdr.exact_eq]; exact hclW)
            let hI := hS.set_inconsistent 1#64
            have hcfgSI : hS.CfgEq hI := by dsimp only [hI]; cases hS; rfl
            have hI_fin_eq : hI = (((((propSearchHdr h0 hI.unassigned hI.unflushed hI.wlen
                hI.wusable hI.fuel hI.confl_type hI.confl_ref hI.confl_lit0 hI.confl_lit1 hI.oom
                hI.trail_end hI.propagated hI.search_ticks hI.q_search_idx hI.q_search_stamp
                hI.q_first hI.q_last hI.heap_len).set_num_binary nb).set_arena_garbage
              ag).set_num_irred ni).set_inconsistent hI.inconsistent).set_walk_cnt_stat
              hI.walk_cnt_stat := by
              have hx := congrArg (·.set_inconsistent 1#64) hS_fin_eq
              change hI = _ at hx; dsimp only [hI] at *; rw [hx]; cases h0; cases hS; rfl
            have hcwI : CoreWitnessInv F0 F_cur hI vsS := by
              have hc := hpost.core
              dsimp only [hI]; cases hS
              exact
                { ext_sound := hc.ext_sound
                  inconsistent_sound := fun _ => hunsat_cur
                  arena := hc.arena
                  watches := hc.watches
                  cur_level_le := hc.cur_level_le
                  trail_lits_lt := hc.trail_lits_lt
                  trail_vars_nodup := hc.trail_vars_nodup
                  vals_domain := hc.vals_domain
                  vals_neg_iff := hc.vals_neg_iff
                  trail_vals_true := hc.trail_vals_true
                  vals_pos_on_trail := hc.vals_pos_on_trail
                  vals_lvl_le := hc.vals_lvl_le
                  dec_earliest := hc.dec_earliest
                  levels_inhabited := hc.levels_inhabited
                  vals_level0_sound := hc.vals_level0_sound
                  trail_pos_inv := hc.trail_pos_inv
                  vals_level0_rsn_none := hc.vals_level0_rsn_none
                  frame_trail_lt := hc.frame_trail_lt
                  frame_trail_mono := hc.frame_trail_mono
                  frame_trail_before_lt := hc.frame_trail_before_lt
                  reason_inv := hc.reason_inv
                  reason_lit_mem := hc.reason_lit_mem
                  srch_ok := hc.srch_ok }
            have hmI : WalkRunMem hI hp vsS (array64 (hp - 2304#64) extS ⋆ R) mInc := by
              unfold WalkRunMem; rw [← ArrSet.congr_hdr hcfgSI]; exact by framecalc using hmInc
            exact ⟨hI, extS, vsS, hI_fin_eq, hpost.m6,
              walkHdrBounds_of_cfgEq hcfgSI hbdS
                (by dsimp only [hI]; cases hS; rfl) (by dsimp only [hI]; cases hS; rfl)
                (by dsimp only [hI]; cases hS; rfl) (by dsimp only [hI]; cases hS; rfl)
                (by dsimp only [hI]; cases hS; rfl),
              arrLensOk_congr_hdr hcfgSI hlenS, hunS0, hglS, hcwI,
              denseWatchLargeOk_congr (h' := hI) hpost.watch_ok
                (by dsimp only [hI]; cases hS; rfl) (by dsimp only [hI]; cases hS; rfl)
                (by dsimp only [hI]; cases hS; rfl) (by dsimp only [hI]; cases hS; rfl)
                rfl rfl rfl,
              by rw [show hI.max_vars = hS.max_vars from by dsimp only [hI]; cases hS; rfl]
                 exact hlmS,
              by rw [show hI.arena_len = hS.arena_len from by dsimp only [hI]; cases hS; rfl]
                 exact hpost.nodup,
              hpmS0, by change hS.fuel.toNat ≤ h0.fuel.toNat; exact hfuS, hmI⟩
          · ftactic =>
            exact ⟨hS, extS, vsS, hS_fin_eq, hpost.m6, hbdS, hlenS, hunS0, hglS, hpost.core,
              hpost.watch_ok, hlmS, hpost.nodup, hpmS0, hfuS, hmS⟩
     · ftactic =>
       exact ⟨hW, ext0, vsW, hW_fin_eq, hg0, hbdW, hlenW, hunW0, hglW, hcwW, hwlW, hlmW, hndW,
         hpmW0, hfuW, hmW⟩

end LeanQbe.T.Examples.Kissat.Proofs.Walk
