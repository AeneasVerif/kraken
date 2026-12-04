/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_run
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.Deps
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Shared Memory, Call Wrappers & Loop Helpers for `kissat_walk_run`
(`Proofs.Walk.WalkRunHelpers`)

`framecalc.check = true`, `0` `public section`, `0` `Proof.*` imports.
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
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Walk

/-! ## 1. `WalkRunMem` & `WalkRunLoopMem` -/

/-- `ArrSet`-indexed `17`-array memory predicate for `kissat_walk_run`. -/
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

/-! ## 2. Loop & Spec Invariant Packaging -/

/-- State carried across `kissat_walk_run`'s post-init phase and main `while` loop. -/
public structure WalkRunInv (F_cur : List (List Nat)) (h0 hW h : FullHdr)
    (vs0 vsW vs : ArrVals) : Prop where
  hdr_eq : h = (((hW.set_fuel h.fuel).set_walk_cnt_stat h.walk_cnt_stat))
  bounds : WalkHdrBounds h
  lens : ArrLensOk h walkRunArrs vs
  exps : WalkTblExpsOk vs.scratch_buf
  unowned : ∀ a, a ∉ walkRunArrs → vs a = vs0 a
  vals_eq : vs.values = vs0.values
  flags_eq : vs.flags = vs0.flags
  lvl_eq : vs.level = vs0.level
  ptgt_eq : vs.phases_target = vs0.phases_target
  clauses : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
  watches : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
    h.dense_mode vs.arena vs.watch_vec vs.watch_stk
  lit_marks : LitMarksClear h.max_vars.toNat vs.lit_mark
  nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  srch : arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena
  wlok : DenseWatchLargeOk h vs
  perm : ArenaPermEq h0.arena_len.toNat vs0.arena vs.arena
  fuel_le : h.fuel.toNat ≤ h0.fuel.toNat

public theorem walkRunInv_of_init {F_cur : List (List Nat)} {h0 hW h : FullHdr}
    {vs0 vsW vs : ArrVals}
    (hbW : WalkHdrBounds hW) (hlW : ArrLensOk hW walkRunArrs vsW)
    (hunW : ∀ a, a ∉ walkRunArrs → vsW a = vs0 a)
    (hvaW : vsW.values = vs0.values) (hflW : vsW.flags = vs0.flags)
    (hlvW : vsW.level = vs0.level) (hptW : vsW.phases_target = vs0.phases_target)
    (hcW : ArenaClausesInv F_cur hW.cur_vars.toNat hW.arena_len.toNat vsW.arena)
    (hwW : ModeWatchesInv F_cur hW.cur_vars.toNat hW.arena_len.toNat hW.wlen.toNat
      hW.dense_mode vsW.arena vsW.watch_vec vsW.watch_stk)
    (hlmW : LitMarksClear hW.max_vars.toNat vsW.lit_mark)
    (hndW : ArenaVarsNodup hW.arena_len.toNat vsW.arena)
    (hsrchW : arenaLargeSrchOk (arenaClauseRefs vsW.arena hW.arena_len.toNat) vsW.arena)
    (hwatW : DenseWatchLargeOk hW vsW)
    (hpmW : ArenaPermEq h0.arena_len.toNat vs0.arena vsW.arena)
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
  have hdm : h.dense_mode = hW.dense_mode := by rw [heq]
  have hoom : h.oom = hW.oom := by rw [heq]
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
      clauses := by rw [hcv, hal, har]; exact hcW
      watches := by rw [hcv, hal, hwl, hdm, har, hwv, hws]; exact hwW
      lit_marks := by rw [hmx, hlm]; exact hlmW
      nodup := by rw [hal, har]; exact hndW
      srch := by rw [hal, har]; exact hsrchW
      wlok := Proofs.Dense.denseWatchLargeOk_congr hwatW hdm hcv hal hoom har hwv hws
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
  have hdm : h'.dense_mode = h.dense_mode := by cases h; rfl
  have hoom : h'.oom = h.oom := by cases h; rfl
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
          _ = ((hW.set_fuel h.fuel).set_walk_cnt_stat h.walk_cnt_stat).set_fuel fl' :=
              congrArg (·.set_fuel fl') inv.hdr_eq
          _ = (hW.set_fuel (h.set_fuel fl').fuel).set_walk_cnt_stat
                (h.set_fuel fl').walk_cnt_stat := by
              cases h; cases hW; rfl
      bounds := walkHdrBounds_of_cfgEq hcfg inv.bounds hcv hal hwl hte hpr
      lens := hle
      exps := hexps
      unowned := fun a ha =>
        (hsub a (fun hl => ha (walkRunLoopArrs_sub hl))).trans (inv.unowned a ha)
      vals_eq := (hsub .values (by decide)).trans inv.vals_eq
      flags_eq := (hsub .flags (by decide)).trans inv.flags_eq
      lvl_eq := (hsub .level (by decide)).trans inv.lvl_eq
      ptgt_eq := (hsub .phases_target (by decide)).trans inv.ptgt_eq
      clauses := by rw [hcv, hal, har]; exact inv.clauses
      watches := by rw [hcv, hal, hwl, hdm, har, hwv, hws]; exact inv.watches
      lit_marks := by rw [hmx, hlm]; exact inv.lit_marks
      nodup := by rw [hal, har]; exact inv.nodup
      srch := by rw [hal, har]; exact inv.srch
      wlok := Proofs.Dense.denseWatchLargeOk_congr inv.wlok hdm hcv hal hoom har hwv hws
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
      clauses := by rw [har]; exact inv.clauses
      watches := by rw [har, hwv, hws]; exact inv.watches
      lit_marks := by rw [hlm]; exact inv.lit_marks
      nodup := by rw [har]; exact inv.nodup
      srch := by rw [har]; exact inv.srch
      wlok := Proofs.Dense.denseWatchLargeOk_congr inv.wlok rfl rfl rfl rfl har hwv hws
      perm := by rw [har]; exact inv.perm
      fuel_le := inv.fuel_le }

/-- Finalizes `walkRunSpec` after incrementing `h.walk_cnt_stat`. -/
public theorem walkRunInv_apply_ret {F_cur : List (List Nat)} {h0 hW h : FullHdr}
    {hp : BitVec 64} {vs0 vsW vs : ArrVals} {R : Mem 64 → Prop}
    {Q : Tup Val [] → Mem 64 → Prop} {m' : Mem 64}
    (hW_eq : hW =
      (((h0.set_oom hW.oom).set_wlen hW.wlen).set_wusable hW.wusable).set_num_binary
        hW.num_binary)
    (inv : WalkRunInv F_cur h0 hW h vs0 vsW vs)
    (hm : WalkRunMem (h.set_walk_cnt_stat (h.walk_cnt_stat + 1#64)) hp vs R m')
    (hQ : ∀ (oom' wlen' wu' nb' fuel' wcnt' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      let h' := walkRunHdr h0 oom' wlen' wu' nb' fuel' wcnt'
      WalkHdrBounds h' → ArrLensOk h' walkRunArrs vs' →
      (∀ a, a ∉ walkRunArrs → vs' a = vs0 a) →
      vs'.values = vs0.values → vs'.flags = vs0.flags →
      vs'.level = vs0.level → vs'.phases_target = vs0.phases_target →
      ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena →
      ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
        h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk →
      LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      ArenaPermEq h0.arena_len.toNat vs0.arena vs'.arena →
      h'.fuel.toNat ≤ h0.fuel.toNat →
      arenaLargeSrchOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena →
      DenseWatchLargeOk h' vs' →
      (Eq (h'.At hp) ⋆ ArrSet h' walkRunArrs vs' ⋆ R) m' → Q () m') :
    Q () m' := by
  let hFin := h.set_walk_cnt_stat (h.walk_cnt_stat + 1#64)
  let hSpec := walkRunHdr h0 hW.oom hW.wlen hW.wusable hW.num_binary
    h.fuel (h.walk_cnt_stat + 1#64)
  have hFin_eq : hFin = hSpec := by
    dsimp only [hFin, hSpec, walkRunHdr]
    have h3 := congrArg (·.set_walk_cnt_stat (h.walk_cnt_stat + 1#64)) inv.hdr_eq
    rw [h3, hW_eq]
    cases h0; rfl
  have hm' : WalkRunMem hSpec hp vs R m' := by rwa [← hFin_eq]
  have hcfg : h.CfgEq hSpec := by rw [← hFin_eq]; cases h; rfl
  have hcv : hSpec.cur_vars = h.cur_vars := by rw [← hFin_eq]; cases h; rfl
  have hal : hSpec.arena_len = h.arena_len := by rw [← hFin_eq]; cases h; rfl
  have hwl : hSpec.wlen = h.wlen := by rw [← hFin_eq]; cases h; rfl
  have hdm : hSpec.dense_mode = h.dense_mode := by rw [← hFin_eq]; cases h; rfl
  have hoom : hSpec.oom = h.oom := by rw [← hFin_eq]; cases h; rfl
  have hte : hSpec.trail_end = h.trail_end := by rw [← hFin_eq]; cases h; rfl
  have hpr : hSpec.propagated = h.propagated := by rw [← hFin_eq]; cases h; rfl
  have hbd' := walkHdrBounds_of_cfgEq hcfg inv.bounds hcv hal hwl hte hpr
  have hlen' := Proofs.Dense.arrLensOk_congr_hdr hcfg inv.lens
  refine hQ hW.oom hW.wlen hW.wusable hW.num_binary h.fuel (h.walk_cnt_stat + 1#64) vs m'
    hbd' hlen' inv.unowned inv.vals_eq inv.flags_eq inv.lvl_eq inv.ptgt_eq ?_ ?_ ?_ ?_
    inv.perm inv.fuel_le (by rw [hal]; exact inv.srch)
    (Proofs.Dense.denseWatchLargeOk_congr inv.wlok hdm hcv hal hoom rfl rfl rfl) hm'
  · rw [hcv, hal]; exact inv.clauses
  · rw [hcv, hal, hwl, hdm]; exact inv.watches
  · have hmx : hSpec.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
    rw [hmx]; exact inv.lit_marks
  · rw [hal]; exact inv.nodup

/-! ## 3. Small-Footprint Callee Call Wrappers for `kissat_walk_run` -/

public theorem walk_run_call_roundtrip {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {args : Tup (Arg Val) [i64]} {k : Tup Val [] → Expr Val Cont rs}
    (hRt : Γ.Has "kissat_forward_dense_roundtrip" roundtripWalkRunSpec)
    {hp : BitVec 64} {h : FullHdr} {F_cur : List (List Nat)} {vs : ArrVals}
    {R : Mem 64 → Prop}
    (hargs : vals args = (hp, ())) (hb : WalkHdrBounds h) (hlen : ArrLensOk h walkRunArrs vs)
    (hmw : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena vs.watch_vec vs.watch_stk)
    (hlm : LitMarksClear h.max_vars.toNat vs.lit_mark)
    (hm : WalkRunMem h hp vs R m)
    (hk : ∀ (oom' wlen' wu' nb' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      let h' := (((h.set_oom oom').set_wlen wlen').set_wusable wu').set_num_binary nb'
      WalkHdrBounds h' → ArrLensOk h' walkRunArrs vs' →
      (∀ a, a ∉ walkRoundtripArrs → vs' a = vs a) →
      vs'.values = vs.values → vs'.level = vs.level →
      LitMarksClear h.max_vars.toNat vs'.lit_mark →
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat h.dense_mode
        vs.arena vs'.watch_vec vs'.watch_stk →
      (∀ l < 2 * h.cur_vars.toNat,
        Spec.Arena.arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
          (watchSize vs'.watch_vec l) = []) →
      WalkRunMem h' hp vs' R m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "kissat_forward_dense_roundtrip" args k) m := by
  refine wp_call_of_spec args k ?_; rw [hargs]
  exact hRt _ _ _ _ ⟨h, F_cur, vs, R, hb, hlen, hmw, hlm, hm, hk⟩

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
        ArrVals.get_set_ne (a := .walk_vals) vs
      (by decide) wv']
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
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    (hargs : vals args = (hp, ())) (hb : WalkHdrBounds h)
    (hlen : ArrLensOk h walkRunArrs vs) (hm : WalkRunMem h hp vs R m)
    (hk : ∀ r vs' m', ArrLensOk h walkRunArrs vs' →
      (∀ a, a ∉ [.scratch_buf] → vs' a = vs a) →
      WalkRunMem h hp vs' R m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call "kissat_walk_collect_clauses" args k) m := by
  refine wp_call_of_spec args k ?_; rw [hargs]
  have hm1 := walk_carve walkCollectArrs_sub_walkRun walkRunArrs_nodup walkCollectArrs_nodup hm
  refine hCol (hp, ()) m _ X
    ⟨h, vs, ArrSet h (walkRunArrs.filter (· ∉ walkCollectArrs)) vs ⋆ R,
      hb, (fun a ha => hlen a (walkCollectArrs_sub_walkRun ha)),
      by simpa only [sep_assoc] using hm1, fun scr' r m' hscr hm' => ?_⟩
  let vs' := vs.set .scratch_buf scr'
  have hcfg : h.CfgEq h := by cases h; rfl
  have hunMut : ∀ a, a ∉ [.scratch_buf] → vs' a = vs a := fun a ha =>
    ArrVals.get_set_ne (a := .scratch_buf) vs (by rintro rfl; exact ha (by decide)) scr'
  have hun : ∀ a, a ∉ walkCollectArrs → vs' a = vs a := fun a ha =>
    hunMut a (fun hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      subst hm; exact ha (by decide))
  exact hk r vs' m' (walk_arrLensOk_set hlen hscr) hunMut (walk_merge walkCollectArrs_sub_walkRun
    walkRunArrs_nodup walkCollectArrs_nodup hcfg hun hm')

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
        ArrVals.get_set_ne (a := .wsort) vs
      (by decide) ws']
      exact htrc)
  have hlen' : ArrLensOk h walkRunArrs vs' :=
    walk_arrLensOk_set hl3 (by
      dsimp only [vs3, vs2, vs1]
      rw [ArrVals.get_set_ne (a := .tarjan_reach) vs2 (by decide) trc',
        ArrVals.get_set_ne (a := .tarjan_mark) vs1
      (by decide) tmk',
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
    {hp mf : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    (hargs : vals args = (hp, mf, ())) (hm : WalkRunMem h hp vs R m)
    (hk : ∀ r m', WalkRunMem h hp vs R m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call "kissat_walk_effort" args k) m := by
  refine wp_call_of_spec args k ?_; rw [hargs]
  exact hEff (hp, mf, ()) m _ X ⟨h, ArrSet h walkRunArrs vs ⋆ R,
    by unfold WalkRunMem at hm; simpa only [sep_assoc] using hm,
    fun r m' hm' => hk r m' (by unfold WalkRunMem; simpa only [sep_assoc] using hm')⟩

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
        ArrVals.get_set_ne (a := .work_stk1) vs
      (by decide) wk1']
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

end LeanQbe.T.Examples.Kissat.Proofs.Walk
