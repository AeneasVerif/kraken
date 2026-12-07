/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_run
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.WalkRunHelpers
public import LeanQbe.T.Examples.Kissat.Src.Walk
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_walk_run` (`Proofs.Walk.kissat_walk_run`)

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
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Spec.Walk
open LeanQbe.T.Examples.Kissat.Src.Walk

private structure WalkLoopSt where
  hX : FullHdr
  vsX : ArrVals
  uc : BitVec 64
  tl : BitVec 64
  bp : BitVec 64
  bu : BitVec 64
  tok : Bool
  fl : BitVec 64
  ws : BitVec 64

@[reducible] private def WalkLoopSt.proj (st : WalkLoopSt) :
    Tup Val [i64, i64, i64, i64, .bool, i64, i64] :=
  (st.uc, st.tl, st.bp, st.bu, st.tok, st.fl, st.ws, ())

private structure WalkKSt where
  k : BitVec 64
  vs : ArrVals

private structure WalkRunPostCol (F_cur : List (List Nat)) (h0 hC : FullHdr)
    (vs0 vsC : ArrVals) : Prop where
  hC_eq : hC =
    (((((h0.set_wlen hC.wlen).set_wusable hC.wusable).set_num_binary hC.num_binary).set_oom
      hC.oom).set_arena_garbage hC.arena_garbage).set_num_irred hC.num_irred
  hcfg : h0.CfgEq hC
  hcv : hC.cur_vars = h0.cur_vars
  hmx : hC.max_vars = h0.max_vars
  hscr : hC.scratch_buf = h0.scratch_buf
  hscap : hC.scratch_cap = h0.scratch_cap
  hun0 : ∀ a, a ∉ walkRunArrs → vsC a = vs0 a
  hva : vsC.values = vs0.values
  hfl : vsC.flags = vs0.flags
  hlv : vsC.level = vs0.level
  hpt : vsC.phases_target = vs0.phases_target
  hre : vsC.reason = vs0.reason
  htr : vsC.trail = vs0.trail
  htp : vsC.trail_pos = vs0.trail_pos
  hgl : vsC.glue_used = vs0.glue_used
  hmw : WatchesInv F_cur hC.cur_vars.toNat hC.arena_len.toNat hC.wlen.toNat
    vsC.arena vsC.watch_vec vsC.watch_stk
  hnil : ∀ l < 2 * hC.cur_vars.toNat,
    Spec.Arena.arenaWatchLargePairs vsC.watch_stk (watchOff vsC.watch_vec l)
      (watchSize vsC.watch_vec l) = []
  hlm : LitMarksClear hC.max_vars.toNat vsC.lit_mark
  hpm : ArenaRefsGarbPerm h0.arena_len.toNat vs0.arena vsC.arena
  hnd : ArenaVarsNodup hC.arena_len.toNat vsC.arena
  hsrch : arenaLargeSrchOk (arenaClauseRefs vsC.arena hC.arena_len.toNat) vsC.arena
  har : ArenaClausesInv F_cur hC.cur_vars.toNat hC.arena_len.toNat vsC.arena
  hfu : hC.fuel.toNat ≤ h0.fuel.toNat

private theorem walk_run_hdr_fields {F_cur : List (List Nat)} {h0 hC hX : FullHdr}
    {vs0 vsC : ArrVals} (hpc : WalkRunPostCol F_cur h0 hC vs0 vsC)
    (heq : hX = hC.set_fuel hX.fuel) :
    hX.scratch_buf = hC.scratch_buf ∧
    (hX.set_fuel (hX.fuel - 1#64)).cur_vars = h0.cur_vars ∧
    (hX.set_fuel (hX.fuel - 1#64)).max_vars = h0.max_vars ∧
    (hX.set_fuel (hX.fuel - 1#64)).walk_vals = hC.walk_vals ∧
    (hX.set_fuel (hX.fuel - 1#64)).walk_best = hC.walk_best ∧
    (hX.set_fuel (hX.fuel - 1#64)).wsort = hC.wsort := by
  have hs : hX.scratch_buf = hC.scratch_buf := by rw [heq]; cases hC; rfl
  have hc : (hX.set_fuel (hX.fuel - 1#64)).cur_vars = hC.cur_vars := by rw [heq]; cases hC; rfl
  have hm : (hX.set_fuel (hX.fuel - 1#64)).max_vars = hC.max_vars := by rw [heq]; cases hC; rfl
  have hwv : (hX.set_fuel (hX.fuel - 1#64)).walk_vals = hC.walk_vals := by
    rw [heq]; cases hC; rfl
  have hwb : (hX.set_fuel (hX.fuel - 1#64)).walk_best = hC.walk_best := by
    rw [heq]; cases hC; rfl
  have hws : (hX.set_fuel (hX.fuel - 1#64)).wsort = hC.wsort := by rw [heq]; cases hC; rfl
  exact ⟨hs, hc.trans hpc.hcv, hm.trans hpc.hmx, hwv, hwb, hws⟩

private theorem walk_run_post_col_mk {F_cur : List (List Nat)} {h0 : FullHdr}
    {wlen1 wu1 nb1 oom1 ag2 ni2 : BitVec 64} {vs0 vsR1 vs1 vs2 : ArrVals}
    (_hoom1 : oom1 = 0#64)
    (hunR1 : ∀ a, a ∉ walkEnterDenseArrs → vsR1 a = vs0 a)
    (hvaR1 : vsR1.values = vs0.values) (hlvR1 : vsR1.level = vs0.level)
    (hlmR1 : LitMarksClear (walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1).max_vars.toNat vsR1.lit_mark)
    (hun1 : ∀ a, a ∉ [.walk_vals, .walk_best, .tarjan_reach] → vs1 a = vsR1 a)
    (hun2 : ∀ a, a ∉ [.arena, .scratch_buf] → vs2 a = vs1 a)
    (hpm2 : ArenaRefsGarbPerm (walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1).arena_len.toNat
      vs1.arena vs2.arena)
    (har2 : ArenaClausesInv F_cur
      (((walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1).set_arena_garbage
        ag2).set_num_irred ni2).cur_vars.toNat
      (((walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1).set_arena_garbage
        ag2).set_num_irred ni2).arena_len.toNat
      vs2.arena)
    (hwat2 : WatchesInv F_cur
      (((walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1).set_arena_garbage
        ag2).set_num_irred ni2).cur_vars.toNat
      (((walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1).set_arena_garbage
        ag2).set_num_irred ni2).arena_len.toNat
      (((walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1).set_arena_garbage
        ag2).set_num_irred ni2).wlen.toNat
      vs2.arena vs2.watch_vec vs2.watch_stk)
    (hnd2 : ArenaVarsNodup
      (((walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1).set_arena_garbage
        ag2).set_num_irred ni2).arena_len.toNat
      vs2.arena)
    (hsrch2 : arenaLargeSrchOk
      (arenaClauseRefs vs2.arena
        (((walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1).set_arena_garbage
          ag2).set_num_irred ni2).arena_len.toNat)
      vs2.arena)
    (hnilR1 : ∀ l < 2 * (walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1).cur_vars.toNat,
      Spec.Arena.arenaWatchLargePairs vsR1.watch_stk (watchOff vsR1.watch_vec l)
        (watchSize vsR1.watch_vec l) = []) :
    let hR1 := walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1
    let hC := (hR1.set_arena_garbage ag2).set_num_irred ni2
    WalkRunPostCol F_cur h0 hC vs0 vs2 := by
  let hR1 := walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1
  let hC := (hR1.set_arena_garbage ag2).set_num_irred ni2
  have hC_eq : hC = (((((h0.set_wlen hC.wlen).set_wusable hC.wusable).set_num_binary
      hC.num_binary).set_oom hC.oom).set_arena_garbage hC.arena_garbage).set_num_irred
      hC.num_irred := by
    dsimp only [hC, hR1, walkEnterDenseHdr]; cases h0; rfl
  have hcfg : h0.CfgEq hC := by rw [hC_eq]; cases h0; rfl
  have hcv : hC.cur_vars = h0.cur_vars := by rw [hC_eq]; cases h0; rfl
  have hmx : hC.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hun02 : ∀ a, a ∉ walkRunArrs → vs2 a = vs0 a := by
    refine walk_unowned_trans (walk_unowned_mono walkEnterDenseArrs_sub_walkRun hunR1)
      (walk_unowned_trans (fun a ha => hun1 a (fun hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;> exact ha (by decide)))
        (fun a ha => hun2 a (fun hm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> exact ha (by decide))))
  have hkeep : ∀ a, a ∉ [.arena, .scratch_buf, .walk_vals, .walk_best, .tarjan_reach] →
      vs2 a = vsR1 a := fun a ha =>
    (hun2 a (fun h => ha (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> decide))).trans
    (hun1 a (fun h => ha (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> decide)))
  have hwv2 : vs2.watch_vec = vsR1.watch_vec := hkeep .watch_vec (by decide)
  have hws2 : vs2.watch_stk = vsR1.watch_stk := hkeep .watch_stk (by decide)
  have har10 : vs1.arena = vs0.arena :=
    (hun1 .arena (by decide)).trans (hunR1 .arena (by decide))
  have halR10 : hR1.arena_len = h0.arena_len := by dsimp only [hR1]; cases h0; rfl
  exact
    { hC_eq := hC_eq, hcfg := hcfg, hcv := hcv, hmx := hmx
      hscr := by dsimp only [hR1, walkEnterDenseHdr]; cases h0; rfl
      hscap := by dsimp only [hR1, walkEnterDenseHdr]; cases h0; rfl
      hun0 := hun02
      hva := (hkeep .values (by decide)).trans hvaR1
      hfl := (hkeep .flags (by decide)).trans (hunR1 .flags (by decide))
      hlv := (hkeep .level (by decide)).trans hlvR1
      hpt := (hkeep .phases_target (by decide)).trans (hunR1 .phases_target (by decide))
      hre := (hkeep .reason (by decide)).trans (hunR1 .reason (by decide))
      htr := (hkeep .trail (by decide)).trans (hunR1 .trail (by decide))
      htp := (hkeep .trail_pos (by decide)).trans (hunR1 .trail_pos (by decide))
      hgl := (hkeep .glue_used (by decide)).trans (hunR1 .glue_used (by decide))
      hmw := hwat2
      hnil := by rw [hwv2, hws2, show hC.cur_vars = hR1.cur_vars from rfl]; exact hnilR1
      hlm := by
        rw [show vs2.lit_mark = vsR1.lit_mark from hkeep .lit_mark (by decide),
          show hC.max_vars = hR1.max_vars from by dsimp only [hC, hR1]; cases h0; rfl]
        exact hlmR1
      hpm := by rw [← har10, ← halR10]; exact hpm2
      hnd := hnd2, hsrch := hsrch2, har := har2
      hfu := by dsimp only [hR1, walkEnterDenseHdr]; cases h0; exact Nat.le_refl _ }

private abbrev WalkTlInv (F_cur : List (List Nat)) (h0 hW hX1 : FullHdr)
    (vs0 vs4 : ArrVals) (limit : BitVec 64) (hp : BitVec 64) (R : Mem 64 → Prop)
    (tl bp : BitVec 64) (tok : Bool) (m : Mem 64) : Prop :=
  tl.toNat ≤ limit.toNat ∧ (tok = true → bp.toNat ≤ tl.toNat) ∧
  ∃ vs, (∀ a, a ∉ walkRunLoopArrs → vs a = vs4 a) ∧
    WalkRunInv F_cur h0 hW hX1 vs0 vs4 vs ∧ WalkRunLoopMem hX1 hp vs4 vs R m

private abbrev WalkKInv (F_cur : List (List Nat)) (h0 hW hX1 : FullHdr)
    (vs0 vs4 : ArrVals) (hp : BitVec 64) (R : Mem 64 → Prop) (bound : Nat)
    (st : WalkKSt) (m : Mem 64) : Prop :=
  st.k.toNat ≤ bound ∧ (∀ a, a ∉ walkRunLoopArrs → st.vs a = vs4 a) ∧
  WalkRunInv F_cur h0 hW hX1 vs0 vs4 st.vs ∧ WalkRunLoopMem hX1 hp vs4 st.vs R m

private theorem walk_run_loop_set_wb {h : FullHdr} {hp : BitVec 64} {vs4 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {wb' : List (BitVec 8)}
    (hlen : ArrLensOk h walkRunArrs vs) (hwb : wb'.length = vs.walk_best.length)
    (hun : ∀ a, a ∉ walkRunLoopArrs → vs a = vs4 a)
    (hm : (Eq (h.At hp) ⋆ array (t := i8) h.walk_vals vs.walk_vals ⋆
      array (t := i8) h.walk_best wb' ⋆ array (t := i32) h.wsort vs.wsort ⋆
      array (t := i32) h.work_stk1 vs.work_stk1 ⋆ array (t := i32) h.work_stk2 vs.work_stk2 ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      (ArrSet h (walkRunArrs.filter (· ∉ walkRunLoopArrs)) vs4 ⋆ R)) m) :
    let vs' := vs.set .walk_best wb'
    ArrLensOk h walkRunArrs vs' ∧ (∀ a, a ∉ walkRunLoopArrs → vs' a = vs4 a) ∧
      WalkRunLoopMem h hp vs4 vs' R m := by
  let vs' := vs.set .walk_best wb'
  refine ⟨walk_arrLensOk_set hlen hwb, fun a ha => ?_, ?_⟩
  · have hne : a ≠ .walk_best := by rintro rfl; exact ha (by decide)
    exact (ArrVals.get_set_ne (a := .walk_best) vs hne wb').trans (hun a ha)
  · unfold WalkRunLoopMem; dsimp only [vs', ArrVals.set]; exact hm

private theorem walk_run_loop_set_ws {h : FullHdr} {hp : BitVec 64} {vs4 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {ws' : List (BitVec 32)}
    (hlen : ArrLensOk h walkRunArrs vs) (hws : ws'.length = vs.wsort.length)
    (hun : ∀ a, a ∉ walkRunLoopArrs → vs a = vs4 a)
    (hm : (Eq (h.At hp) ⋆ array (t := i8) h.walk_vals vs.walk_vals ⋆
      array (t := i8) h.walk_best vs.walk_best ⋆ array (t := i32) h.wsort ws' ⋆
      array (t := i32) h.work_stk1 vs.work_stk1 ⋆ array (t := i32) h.work_stk2 vs.work_stk2 ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      (ArrSet h (walkRunArrs.filter (· ∉ walkRunLoopArrs)) vs4 ⋆ R)) m) :
    let vs' := vs.set .wsort ws'
    ArrLensOk h walkRunArrs vs' ∧ (∀ a, a ∉ walkRunLoopArrs → vs' a = vs4 a) ∧
      WalkRunLoopMem h hp vs4 vs' R m := by
  let vs' := vs.set .wsort ws'
  refine ⟨walk_arrLensOk_set hlen hws, fun a ha => ?_, ?_⟩
  · have hne : a ≠ .wsort := by rintro rfl; exact ha (by decide)
    exact (ArrVals.get_set_ne (a := .wsort) vs hne ws').trans (hun a ha)
  · unfold WalkRunLoopMem; dsimp only [vs', ArrVals.set]; exact hm

private theorem walk_run_loop_inv_wb {F_cur : List (List Nat)} {h0 hW h : FullHdr}
    {vs0 vs4 vs : ArrVals} {wb' : List (BitVec 8)}
    (inv : WalkRunInv F_cur h0 hW h vs0 vs4 vs) (hwb : wb'.length = vs.walk_best.length) :
    WalkRunInv F_cur h0 hW h vs0 vs4 (vs.set .walk_best wb') :=
  walkRunInv_step_sub inv (sub := [.walk_best]) (by decide)
    (walk_arrLensOk_set inv.lens hwb) inv.exps (by decide)
    (fun a ha => ArrVals.get_set_ne (a := .walk_best) vs (by rintro rfl; exact ha (by decide)) wb')

private theorem walk_run_loop_inv_ws {F_cur : List (List Nat)} {h0 hW h : FullHdr}
    {vs0 vs4 vs : ArrVals} {ws' : List (BitVec 32)}
    (inv : WalkRunInv F_cur h0 hW h vs0 vs4 vs) (hws : ws'.length = vs.wsort.length) :
    WalkRunInv F_cur h0 hW h vs0 vs4 (vs.set .wsort ws') :=
  walkRunInv_step_sub inv (sub := [.wsort]) (by decide)
    (walk_arrLensOk_set inv.lens hws) inv.exps (by decide)
    (fun a ha => ArrVals.get_set_ne (a := .wsort) vs (by rintro rfl; exact ha (by decide)) ws')

private theorem walk_run_inv_pick {F_cur : List (List Nat)} {h0 hW hX1 : FullHdr}
    {vs0 vs4 vsX vsP : ArrVals} (inv : WalkRunInv F_cur h0 hW hX1 vs0 vs4 vsX)
    (hlen : ArrLensOk hX1 walkRunArrs vsP) (hexps : WalkTblExpsOk vsP.scratch_buf)
    (hun : ∀ a, a ∉ [.work_stk1, .work_stk2, .scratch_buf] → vsP a = vsX a) :
    WalkRunInv F_cur h0 hW hX1 vs0 vs4 vsP :=
  walkRunInv_step_sub inv (sub := [.work_stk1, .work_stk2, .scratch_buf]) (by decide)
    hlen hexps (by decide) hun

private theorem walk_run_inv_flip {F_cur : List (List Nat)} {h0 hW hX1 : FullHdr}
    {vs0 vs4 vsP vsF : ArrVals} (inv : WalkRunInv F_cur h0 hW hX1 vs0 vs4 vsP)
    (hlen : ArrLensOk hX1 walkRunArrs vsF) (hexps : WalkTblExpsOk vsF.scratch_buf)
    (hun : ∀ a, a ∉ [.walk_vals, .scratch_buf] → vsF a = vsP a) :
    WalkRunInv F_cur h0 hW hX1 vs0 vs4 vsF :=
  walkRunInv_step_sub inv (sub := [.walk_vals, .scratch_buf]) (by decide)
    hlen hexps (by decide) hun

private theorem walk_run_inv_save {F_cur : List (List Nat)} {h0 hW hX : FullHdr}
    {vs0 vs4 vsX vsS : ArrVals} (inv : WalkRunInv F_cur h0 hW hX vs0 vs4 vsX)
    (hlen : ArrLensOk hX walkRunArrs vsS)
    (hun : ∀ a, a ∉ [.phases, .walk_best] → vsS a = vsX a) :
    WalkRunInv F_cur h0 hW hX vs0 vs4 vsS :=
  walkRunInv_step_sub inv (sub := [.phases, .walk_best]) (by decide) hlen
    (by
      rw [show vsS.scratch_buf = vsX.scratch_buf from hun .scratch_buf (by decide)]
      exact inv.exps)
    (by decide) hun

private theorem walk_run_keep4_trans {vsC vs3 vs4 : ArrVals}
    (h3 : ∀ a, a ∉ [.scratch_buf] → vs3 a = vsC a)
    (h4 : ∀ a, a ∉ [.wsort, .tarjan_mark, .tarjan_reach, .scratch_buf] → vs4 a = vs3 a) :
    ∀ a, a ∉ [.wsort, .tarjan_mark, .tarjan_reach, .scratch_buf] → vs4 a = vsC a := fun a ha =>
  (h4 a ha).trans (h3 a (fun h => ha (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; decide)))

private theorem walk_run_init_inv_from_conn {F_cur : List (List Nat)}
    {h0 hC : FullHdr} {vs0 vsC vs4 : ArrVals}
    (hbC : WalkHdrBounds hC) (hpc : WalkRunPostCol F_cur h0 hC vs0 vsC)
    (hlen4 : ArrLensOk hC walkRunArrs vs4) (hexps4 : WalkTblExpsOk vs4.scratch_buf)
    (hkeep4 : ∀ a, a ∉ [.wsort, .tarjan_mark, .tarjan_reach, .scratch_buf] → vs4 a = vsC a) :
    WalkRunInv F_cur h0 hC hC vs0 vs4 vs4 := by
  have har4 : vs4.arena = vsC.arena := hkeep4 .arena (by decide)
  have hwv4 : vs4.watch_vec = vsC.watch_vec := hkeep4 .watch_vec (by decide)
  have hws4 : vs4.watch_stk = vsC.watch_stk := hkeep4 .watch_stk (by decide)
  have hlm4 : vs4.lit_mark = vsC.lit_mark := hkeep4 .lit_mark (by decide)
  have hun40 : ∀ a, a ∉ walkRunArrs → vs4 a = vs0 a := fun a ha =>
    (hkeep4 a (fun h => ha (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> decide))).trans (hpc.hun0 a ha)
  exact walkRunInv_of_init (vsW := vs4) hbC hun40
    ((hkeep4 .values (by decide)).trans hpc.hva)
    ((hkeep4 .flags (by decide)).trans hpc.hfl)
    ((hkeep4 .level (by decide)).trans hpc.hlv)
    ((hkeep4 .phases_target (by decide)).trans hpc.hpt)
    ((hkeep4 .reason (by decide)).trans hpc.hre)
    ((hkeep4 .trail (by decide)).trans hpc.htr)
    ((hkeep4 .trail_pos (by decide)).trans hpc.htp)
    ((hkeep4 .glue_used (by decide)).trans hpc.hgl)
    (by rw [har4]; exact hpc.har)
    (by rw [har4, hwv4, hws4]; exact hpc.hmw)
    (by rw [hwv4, hws4]; exact hpc.hnil)
    (by rw [hlm4]; exact hpc.hlm)
    (by rw [har4]; exact hpc.hnd)
    (by rw [har4]; exact hpc.hsrch)
    (by rw [har4]; exact hpc.hpm)
    hpc.hfu rfl hlen4 hexps4 (fun _ _ => rfl)

private theorem walk_run_scr_idx_lt {hC hX : FullHdr} {vsX : ArrVals}
    {rcol uc : BitVec 64} (cnt : BitVec 64)
    (hdr : hX = hC.set_fuel hX.fuel)
    (hlen : ArrLensOk hX walkRunArrs vsX)
    (huc_pos : 0 < uc.toNat) (huc_le : uc.toNat ≤ (rcol >>> 32).toNat)
    (hcap5 : 2200 + 5 * (rcol >>> 32).toNat ≤ hC.scratch_cap.toNat) :
    2200 + 4 * (rcol >>> 32).toNat + (cnt % uc).toNat < vsX.scratch_buf.length ∧
    2200 + 4 * (rcol.toNat / 2 ^ 32) + cnt.toNat % uc.toNat < vsX.scratch_buf.length := by
  have hlen_s := hlen .scratch_buf (by decide)
  have hsc_eq : hX.scratch_cap = hC.scratch_cap := by rw [hdr]; cases hC; rfl
  have hr : (rcol >>> 32).toNat = rcol.toNat / 2 ^ 32 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hmod_eq : (cnt % uc).toNat = cnt.toNat % uc.toNat := BitVec.toNat_umod
  have hmod : (cnt % uc).toNat < uc.toNat := by
    rw [hmod_eq]; exact Nat.mod_lt _ huc_pos
  change _ < (vsX .scratch_buf).length ∧ _ < (vsX .scratch_buf).length
  rw [hlen_s, show expectedArrLen hX .scratch_buf = hX.scratch_cap.toNat from rfl, hsc_eq]
  omega

private theorem walk_run_pack_scr {hX : FullHdr} {fl' hp : BitVec 64}
    {vs4 vsX : ArrVals} {tbl : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : 2200 ≤ vsX.scratch_buf.length)
    (htbl : tbl = packU32ToU64 (vsX.scratch_buf.take 2200))
    (hm : (Eq ((hX.set_fuel fl').toBytes.At hp) ⋆
      (array (t := i8) hX.walk_vals vsX.walk_vals ⋆
        (array (t := i8) hX.walk_best vsX.walk_best ⋆
          (array (t := i32) hX.wsort vsX.wsort ⋆
            (array (t := i32) hX.work_stk1 vsX.work_stk1 ⋆
              (array (t := i32) hX.work_stk2 vsX.work_stk2 ⋆
                (array (t := i32) hX.scratch_buf vsX.scratch_buf ⋆
                  (ArrSet hX (walkRunArrs.filter (· ∉ walkRunLoopArrs)) vs4 ⋆ R)))))))) m) :
    (Eq ((hX.set_fuel fl').toBytes.At hp) ⋆
      array (t := i8) hX.walk_vals vsX.walk_vals ⋆
      array (t := i8) hX.walk_best vsX.walk_best ⋆
      array (t := i32) hX.wsort vsX.wsort ⋆
      array (t := i32) hX.work_stk1 vsX.work_stk1 ⋆
      array (t := i32) hX.work_stk2 vsX.work_stk2 ⋆
      array64 hX.scratch_buf tbl ⋆
      array (t := i32) (hX.scratch_buf + 8800#64) (vsX.scratch_buf.drop 2200) ⋆
      (ArrSet hX (walkRunArrs.filter (· ∉ walkRunLoopArrs)) vs4 ⋆ R)) m := by
  have hsp := array_i32_split_at hX.scratch_buf vsX.scratch_buf 2200 hle
  have hpk := array_i32_eq_array64_pack hX.scratch_buf (vsX.scratch_buf.take 2200)
    (by rw [List.length_take_of_le hle])
  have h4 : BitVec.ofNat 64 (4 * 2200) = 8800#64 := rfl
  rw [h4] at hsp
  rw [hsp, hpk, ← htbl] at hm
  exact by framecalc using hm

private theorem walk_run_unpack_scr {hX hC : FullHdr} {fl' hp : BitVec 64}
    {vs4 vsX vsX' : ArrVals} {tbl : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hscrX : hX.scratch_buf = hC.scratch_buf)
    (hle : 2200 ≤ vsX.scratch_buf.length) (htbl : tbl.length = 1100)
    (hvs' : vsX' = vsX.set .scratch_buf (unpackU64ToU32 tbl ++ vsX.scratch_buf.drop 2200))
    (hm : (Eq ((hX.set_fuel fl').toBytes.At hp) ⋆
      (array (t := i8) hX.walk_vals vsX.walk_vals ⋆
        (array (t := i8) hX.walk_best vsX.walk_best ⋆
          (array (t := i32) hX.wsort vsX.wsort ⋆
            (array (t := i32) hX.work_stk1 vsX.work_stk1 ⋆
              (array (t := i32) hX.work_stk2 vsX.work_stk2 ⋆
                (array64 hX.scratch_buf tbl ⋆
                  (array (t := i32) (hX.scratch_buf + 8800#64) (vsX.scratch_buf.drop 2200) ⋆
                    (ArrSet hX (walkRunArrs.filter (· ∉ walkRunLoopArrs)) vs4 ⋆ R))))))))) m) :
    vsX'.scratch_buf.length = vsX.scratch_buf.length ∧
    (Eq ((hX.set_fuel fl').toBytes.At hp) ⋆
      (array (t := i8) hX.walk_vals vsX'.walk_vals ⋆
        (array (t := i8) hX.walk_best vsX'.walk_best ⋆
          (array (t := i32) hX.wsort vsX'.wsort ⋆
            (array (t := i32) hX.work_stk1 vsX'.work_stk1 ⋆
              (array (t := i32) hX.work_stk2 vsX'.work_stk2 ⋆
                (array (t := i32) hC.scratch_buf vsX'.scratch_buf ⋆
                  (ArrSet hX (walkRunArrs.filter (· ∉ walkRunLoopArrs)) vs4 ⋆ R)))))))) m := by
  subst hvs'
  let scr' := unpackU64ToU32 tbl ++ vsX.scratch_buf.drop 2200
  have hlen_un : (unpackU64ToU32 tbl).length = 2200 := by rw [unpackU64ToU32_length]; omega
  have hlen' : scr'.length = vsX.scratch_buf.length := by
    simp only [scr', List.length_append, hlen_un, List.length_drop]; omega
  have h64 := array64_eq_array_i32_unpack hX.scratch_buf tbl
  have hun := (array_isArray i32 4 rfl).append hX.scratch_buf (unpackU64ToU32 tbl)
    (vsX.scratch_buf.drop 2200)
  rw [hlen_un] at hun
  have h4 : BitVec.ofNat 64 (4 * 2200) = 8800#64 := rfl
  change array (t := i32) hX.scratch_buf scr' =
    (array (t := i32) hX.scratch_buf (unpackU64ToU32 tbl) ⋆
      array (t := i32) (hX.scratch_buf + BitVec.ofNat 64 (4 * 2200))
        (vsX.scratch_buf.drop 2200)) at hun
  rw [h4] at hun
  rw [h64] at hm
  refine ⟨hlen', ?_⟩
  dsimp only [ArrVals.set]
  rw [← hscrX, hun]
  exact by framecalc using hm

private theorem walk_run_arrLens_set_scr {h : FullHdr} {vs : ArrVals} {scr' : List (BitVec 32)}
    (hlen : ArrLensOk h walkRunArrs vs) (heq : scr'.length = vs.scratch_buf.length) :
    ArrLensOk h walkRunArrs (vs.set .scratch_buf scr') := by
  intro a ha
  have h0 := hlen a ha
  cases a <;> first | exact heq.trans h0 | exact h0

private theorem walk_run_inv_set_scr {F_cur : List (List Nat)} {h0 hC hX1 : FullHdr}
    {vs0 vs4 vsX : ArrVals} {scr' : List (BitVec 32)}
    (inv : WalkRunInv F_cur h0 hC hX1 vs0 vs4 vsX)
    (hlen_eq : scr'.length = vsX.scratch_buf.length)
    (hexps : WalkTblExpsOk scr') :
    WalkRunInv F_cur h0 hC hX1 vs0 vs4 (vsX.set .scratch_buf scr') :=
  walkRunInv_step_sub inv (sub := [.scratch_buf]) (by decide)
    (walk_run_arrLens_set_scr inv.lens hlen_eq) hexps (by decide)
    (fun a ha => by cases a <;> first | exact absurd (by decide) ha | rfl)

private theorem walk_run_loop_mem_set_fuel {h : FullHdr} {fl' hp : BitVec 64}
    {vs4 vsX : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq ((h.set_fuel fl').toBytes.At hp) ⋆
      (array (t := i8) h.walk_vals vsX.walk_vals ⋆
        (array (t := i8) h.walk_best vsX.walk_best ⋆
          (array (t := i32) h.wsort vsX.wsort ⋆
            (array (t := i32) h.work_stk1 vsX.work_stk1 ⋆
              (array (t := i32) h.work_stk2 vsX.work_stk2 ⋆
                (array (t := i32) h.scratch_buf vsX.scratch_buf ⋆
                  (ArrSet h (walkRunArrs.filter (· ∉ walkRunLoopArrs)) vs4 ⋆ R)))))))) m) :
    WalkRunLoopMem (h.set_fuel fl') hp vs4 vsX R m := by
  unfold WalkRunLoopMem FullHdr.At
  rw [← ArrSet.congr_hdr (by cases h; rfl : h.CfgEq (h.set_fuel fl')),
    show (h.set_fuel fl').walk_vals = h.walk_vals from by cases h; rfl,
    show (h.set_fuel fl').walk_best = h.walk_best from by cases h; rfl,
    show (h.set_fuel fl').wsort = h.wsort from by cases h; rfl,
    show (h.set_fuel fl').work_stk1 = h.work_stk1 from by cases h; rfl,
    show (h.set_fuel fl').work_stk2 = h.work_stk2 from by cases h; rfl,
    show (h.set_fuel fl').scratch_buf = h.scratch_buf from by cases h; rfl]
  exact by framecalc using hm

private theorem walk_run_limit_pos {cv mv : BitVec 64}
    (hcv : cv.toNat ≤ mv.toNat) (hmx : mv.toNat < 2 * dimacsBound) :
    0 < ((cv >>> BitVec.signExtend 64 2#32) + 1#64).toNat := by
  unfold dimacsBound at hmx
  change ((cv >>> (2 : Nat)) + 1#64).toNat > 0
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem walk_run_wb_k_bounds {h0 hX1 : FullHdr} {vsL : ArrVals} {k : BitVec 64}
    (hcv1 : hX1.cur_vars = h0.cur_vars) (hmx1 : hX1.max_vars = h0.max_vars)
    (hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat) (hmx0 : h0.max_vars.toNat < 2 * dimacsBound)
    (hk_lt : k.toNat < hX1.cur_vars.toNat)
    (hlen : ArrLensOk hX1 walkRunArrs vsL) :
    k.toNat < vsL.walk_best.length ∧ (k <<< 1#64).toNat < vsL.walk_vals.length ∧
      (k + 1#64).toNat = k.toNat + 1 := by
  have hwb_len := hlen .walk_best (by decide)
  have hwv_len := hlen .walk_vals (by decide)
  unfold dimacsBound at hmx0
  rw [hcv1] at hk_lt
  have h2k : (k <<< 1#64).toNat = 2 * k.toNat := by
    change (k <<< (1 : Nat)).toNat = 2 * k.toNat
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
    · omega
    · rw [Nat.pow_one]; omega
  have hwb : k.toNat < vsL.walk_best.length := by
    change k.toNat < (vsL .walk_best).length
    rw [hwb_len, show expectedArrLen hX1 .walk_best = hX1.max_vars.toNat from rfl, hmx1]
    omega
  have hwv : (k <<< 1#64).toNat < vsL.walk_vals.length := by
    change (k <<< 1#64).toNat < (vsL .walk_vals).length
    rw [hwv_len, show expectedArrLen hX1 .walk_vals = 2 * hX1.max_vars.toNat from rfl, hmx1, h2k]
    omega
  exact ⟨hwb, hwv, bv64_add1_lt hk_lt (by omega)⟩

private theorem walk_run_bv_wb_bounds {h0 hX1 : FullHdr} {vsK : ArrVals} {bv : BitVec 32}
    {k : BitVec 64}
    (hcv1 : hX1.cur_vars = h0.cur_vars) (hmx1 : hX1.max_vars = h0.max_vars)
    (hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat) (hmx0 : h0.max_vars.toNat < 2 * dimacsBound)
    (hbv_lt : (bv.setWidth 64).toNat < hX1.cur_vars.toNat)
    (hk_lt : k.toNat < 2 * hX1.max_vars.toNat)
    (hlen : ArrLensOk hX1 walkRunArrs vsK) :
    (bv.setWidth 64).toNat < vsK.walk_best.length ∧ (k + 1#64).toNat = k.toNat + 1 := by
  have hwb_len := hlen .walk_best (by decide)
  unfold dimacsBound at hmx0
  rw [hcv1] at hbv_lt
  have hbv : (bv.setWidth 64).toNat < vsK.walk_best.length := by
    change _ < (vsK .walk_best).length
    rw [hwb_len, show expectedArrLen hX1 .walk_best = hX1.max_vars.toNat from rfl, hmx1]; omega
  exact ⟨hbv, bv64_add1_lt hk_lt (by rw [hmx1]; omega)⟩

private theorem walk_run_k2_ws_bounds {h0 hX1 : FullHdr} {vsS : ArrVals}
    {bp k2 tl limit : BitVec 64}
    (hmx1 : hX1.max_vars = h0.max_vars) (hmx0 : h0.max_vars.toNat < 2 * dimacsBound)
    (hwcap : limit.toNat ≤ 2 * h0.max_vars.toNat) (hbp_tl : bp.toNat ≤ tl.toNat)
    (htl_lim : tl.toNat ≤ limit.toNat) (hk2_lt : k2.toNat < (tl - bp).toNat)
    (hlen : ArrLensOk hX1 walkRunArrs vsS) :
    k2.toNat < vsS.wsort.length ∧ (bp + k2).toNat < vsS.wsort.length ∧
      (k2 + 1#64).toNat = k2.toNat + 1 := by
  have hws_len := hlen .wsort (by decide)
  have hsub : (tl - bp).toNat = tl.toNat - bp.toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr hbp_tl)
  rw [hsub] at hk2_lt
  unfold dimacsBound at hmx0
  have hadd : (bp + k2).toNat = bp.toNat + k2.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hws1 : k2.toNat < vsS.wsort.length := by
    change _ < (vsS .wsort).length
    rw [hws_len, show expectedArrLen hX1 .wsort = 2 * hX1.max_vars.toNat from rfl, hmx1]; omega
  have hws2 : (bp + k2).toNat < vsS.wsort.length := by
    change _ < (vsS .wsort).length
    rw [hws_len, show expectedArrLen hX1 .wsort = 2 * hX1.max_vars.toNat from rfl, hmx1, hadd]
    omega
  exact ⟨hws1, hws2, bv64_add1_lt hk2_lt (by omega)⟩

private abbrev walkRunRebuildBestBodyExpr {rs : List Ty} (h0 hW : FullHdr) (k : BitVec 64)
    (Jloop : Cont [i64]) (Jdone : Cont [i64, i64, .bool]) : Expr Val Cont rs :=
  Expr.let_
    { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
      args := (Arg.var k, Arg.var h0.cur_vars, ()) } fun p =>
   Expr.jnz (Arg.var p.fst)
     (Expr.let_
       { sig := [i64, i64], code := OpCode.add i64,
         args := (Arg.var hW.walk_best, Arg.var k, ()) } fun p =>
      Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_1 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.shl i64,
          args := (Arg.var k, Arg.var p_1.fst, ()) } fun p_2 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var hW.walk_vals, Arg.var p_2.fst, ()) } fun p_3 =>
      Expr.load i8 (Arg.var p_3.fst) fun ld =>
      Expr.store (Arg.var ld) (Arg.var p.fst)
        (Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var k, Arg.imm 1, ()) } fun p =>
         Expr.jump Jloop (Arg.var p.fst, ())))
     (Expr.jump Jdone (Arg.imm 0, Arg.imm 0, Arg.imm true, ()))

private theorem walk_run_rebuild_best_body_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F_cur : List (List Nat)} {h0 hW hX1 : FullHdr} {vs0 vs4 vsL : ArrVals} {hp : BitVec 64}
    {R : Mem 64 → Prop} {k : BitVec 64} {mL : Mem 64}
    {Jloop : Cont [i64]} {Jdone : Cont [i64, i64, .bool]}
    (hcv1 : hX1.cur_vars = h0.cur_vars) (hmx1 : hX1.max_vars = h0.max_vars)
    (hwv1 : hX1.walk_vals = hW.walk_vals) (hwb1 : hX1.walk_best = hW.walk_best)
    (hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat) (hmx0 : h0.max_vars.toNat < 2 * dimacsBound)
    (_hk_le : k.toNat ≤ hX1.cur_vars.toNat)
    (hunL : ∀ a, a ∉ walkRunLoopArrs → vsL a = vs4 a)
    (invL : WalkRunInv F_cur h0 hW hX1 vs0 vs4 vsL)
    (hmL : WalkRunLoopMem hX1 hp vs4 vsL R mL)
    (ihK : ∀ (st' : WalkKSt) m'',
      hX1.cur_vars.toNat - st'.k.toNat < hX1.cur_vars.toNat - k.toNat →
      st'.k.toNat ≤ hX1.cur_vars.toNat ∧
        (∀ a, a ∉ walkRunLoopArrs → st'.vs a = vs4 a) ∧
        WalkRunInv F_cur h0 hW hX1 vs0 vs4 st'.vs ∧
        WalkRunLoopMem hX1 hp vs4 st'.vs R m'' →
      Jloop (st'.k, ()) m'')
    (hdone : Jdone (0#64, 0#64, true, ()) mL) :
    wp Γ Q X (walkRunRebuildBestBodyExpr h0 hW k Jloop Jdone) mL := by
  unfold WalkRunLoopMem at hmL
  rw [hwv1, hwb1] at hmL
  sym =>
   fsteps_nogrp
   · ftactic =>
     have hk_lt : k.toNat < hX1.cur_vars.toNat := by rw [hcv1]; bv_omega
     obtain ⟨_hk_wb, _h2k_wv, hk1⟩ := walk_run_wb_k_bounds
       hcv1 hmx1 hcv_le0 hmx0 hk_lt invL.lens
     have h2k_eq : (k <<< (1 : Nat)) = BitVec.ofNat 64 (2 * k.toNat) := by
       apply BitVec.eq_of_toNat_eq
       unfold dimacsBound at hmx0; rw [hcv1] at hk_lt
       rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, BitVec.toNat_ofNat,
         Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
     have _h2k_lt : (2 * k.toNat) < vsL.walk_vals.length := by
       change (2 * k.toNat) < (vsL .walk_vals).length
       rw [invL.lens .walk_vals (by decide),
         show expectedArrLen hX1 .walk_vals = 2 * hX1.max_vars.toNat from rfl, hmx1]
       rw [hcv1] at hk_lt; omega
     have _hwb_bd : vsL.walk_best.length < 2 ^ 30 := by
       change (vsL .walk_best).length < 2 ^ 30
       rw [invL.lens .walk_best (by decide),
         show expectedArrLen hX1 .walk_best = hX1.max_vars.toNat from rfl, hmx1]
       unfold dimacsBound at hmx0; omega
     have _hwv_bd : vsL.walk_vals.length < 2 ^ 30 := by
       change (vsL .walk_vals).length < 2 ^ 30
       rw [invL.lens .walk_vals (by decide),
         show expectedArrLen hX1 .walk_vals = 2 * hX1.max_vars.toNat from rfl, hmx1]
       unfold dimacsBound at hmx0; omega
     rw [h2k_eq]
     sym =>
      fsteps_nogrp; ftactic =>
      rename_i m' _pk _pk_eq hpk hmK
      rw [← hwv1, ← hwb1] at hmK
      have hmK_loop : (Eq (hX1.At hp) ⋆ array (t := i8) hX1.walk_vals vsL.walk_vals ⋆
          array (t := i8) hX1.walk_best _pk ⋆ array (t := i32) hX1.wsort vsL.wsort ⋆
          array (t := i32) hX1.work_stk1 vsL.work_stk1 ⋆
          array (t := i32) hX1.work_stk2 vsL.work_stk2 ⋆
          array (t := i32) hX1.scratch_buf vsL.scratch_buf ⋆
          (ArrSet hX1 (walkRunArrs.filter (· ∉ walkRunLoopArrs)) vs4 ⋆ R)) m' := by
        unfold FullHdr.At; exact by framecalc using hmK
      obtain ⟨_, hunK, hmK'⟩ := walk_run_loop_set_wb invL.lens hpk hunL hmK_loop
      exact ihK ⟨k + 1#64, _⟩ _ (by dsimp only; rw [hk1]; omega)
        ⟨by dsimp only; rw [hk1]; omega, hunK, walk_run_loop_inv_wb invL hpk, hmK'⟩

private abbrev walkRunFlushK2BodyExpr {rs : List Ty} (hW : FullHdr) (bp nlen k2 : BitVec 64)
    (tok : Bool) (Jloop : Cont [i64]) (Jdone : Cont [i64, i64, .bool]) : Expr Val Cont rs :=
  Expr.let_
    { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
      args := (Arg.var k2, Arg.var nlen, ()) } fun p_3 =>
   Expr.jnz (Arg.var p_3.fst)
     (Expr.let_
       { sig := [i64, i64], code := OpCode.mul i64,
         args := (Arg.var k2, Arg.imm 4, ()) } fun p =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var hW.wsort, Arg.var p.fst, ()) } fun p =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var bp, Arg.var k2, ()) } fun p_4 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p_4.fst, Arg.imm 4, ()) } fun p_5 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var hW.wsort, Arg.var p_5.fst, ()) } fun p_6 =>
      Expr.load i32 (Arg.var p_6.fst) fun ld =>
      Expr.store (Arg.var ld) (Arg.var p.fst)
        (Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var k2, Arg.imm 1, ()) } fun p =>
         Expr.jump Jloop (Arg.var p.fst, ())))
     (Expr.jump Jdone (Arg.var nlen, Arg.imm 0, Arg.var tok, ()))

private theorem walk_run_flush_k2_body_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F_cur : List (List Nat)} {h0 hW hX1 : FullHdr} {vs0 vs4 vsS : ArrVals}
    {hp bp tl limit k2 : BitVec 64} {tok : Bool} {R : Mem 64 → Prop} {mS : Mem 64}
    {Jloop : Cont [i64]} {Jdone : Cont [i64, i64, .bool]}
    (hmx1 : hX1.max_vars = h0.max_vars) (hwso1 : hX1.wsort = hW.wsort)
    (hmx0 : h0.max_vars.toNat < 2 * dimacsBound)
    (hwcap : limit.toNat ≤ 2 * h0.max_vars.toNat)
    (hbp_tl : bp.toNat ≤ tl.toNat) (htl_lim : tl.toNat ≤ limit.toNat)
    (hk2_le : k2.toNat ≤ (tl - bp).toNat)
    (hunS : ∀ a, a ∉ walkRunLoopArrs → vsS a = vs4 a)
    (invS : WalkRunInv F_cur h0 hW hX1 vs0 vs4 vsS)
    (hmS : WalkRunLoopMem hX1 hp vs4 vsS R mS)
    (ihS : ∀ (st' : WalkKSt) m'',
      (tl - bp).toNat - st'.k.toNat < (tl - bp).toNat - k2.toNat →
      st'.k.toNat ≤ (tl - bp).toNat ∧
        (∀ a, a ∉ walkRunLoopArrs → st'.vs a = vs4 a) ∧
        WalkRunInv F_cur h0 hW hX1 vs0 vs4 st'.vs ∧
        WalkRunLoopMem hX1 hp vs4 st'.vs R m'' →
      Jloop (st'.k, ()) m'')
    (hdone : Jdone (tl - bp, 0#64, tok, ()) mS) :
    wp Γ Q X (walkRunFlushK2BodyExpr hW bp (tl - bp) k2 tok Jloop Jdone) mS := by
  unfold WalkRunLoopMem at hmS
  rw [hwso1] at hmS
  sym =>
   fsteps_nogrp
   · ftactic =>
     have hk2_lt : k2.toNat < (tl - bp).toNat := by bv_omega
     obtain ⟨_hk2_ws, _hbk_ws, hk2'⟩ :=
       walk_run_k2_ws_bounds hmx1 hmx0 hwcap hbp_tl htl_lim hk2_lt invS.lens
     have _hws_bd : vsS.wsort.length < 2 ^ 30 := by
       change (vsS .wsort).length < 2 ^ 30
       rw [invS.lens .wsort (by decide),
         show expectedArrLen hX1 .wsort = 2 * hX1.max_vars.toNat from rfl, hmx1]
       unfold dimacsBound at hmx0; omega
     have _hbpk2_nat : bp.toNat + k2.toNat < vsS.wsort.length := by
       unfold dimacsBound at hmx0
       have hadd : (bp + k2).toNat = bp.toNat + k2.toNat := by
         rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
       rw [← hadd]; exact _hbk_ws
     dsimp only [Prod.fst]
     sym =>
      fsteps_nogrp; ftactic =>
      rename_i m' _pk _pk_eq hpk hmK
      rw [← hwso1] at hmK
      have hmK_loop : (Eq (hX1.At hp) ⋆ array (t := i8) hX1.walk_vals vsS.walk_vals ⋆
          array (t := i8) hX1.walk_best vsS.walk_best ⋆ array (t := i32) hX1.wsort _pk ⋆
          array (t := i32) hX1.work_stk1 vsS.work_stk1 ⋆
          array (t := i32) hX1.work_stk2 vsS.work_stk2 ⋆
          array (t := i32) hX1.scratch_buf vsS.scratch_buf ⋆
          (ArrSet hX1 (walkRunArrs.filter (· ∉ walkRunLoopArrs)) vs4 ⋆ R)) m' := by
        unfold FullHdr.At; exact by framecalc using hmK
      obtain ⟨_, hunS', hmS''⟩ := walk_run_loop_set_ws invS.lens hpk hunS hmK_loop
      exact ihS ⟨k2 + 1#64, _⟩ _ (by dsimp only; rw [hk2']; omega)
        ⟨by dsimp only; rw [hk2']; omega, hunS', walk_run_loop_inv_ws invS hpk, hmS''⟩

private abbrev walkRunFlushK1BodyExpr {rs : List Ty} (h0 hW : FullHdr) (bp k : BitVec 64)
    (Jloop : Cont [i64]) (elseExpr : Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 .bool rfl,
      args := (Arg.var k, Arg.var bp, ()) } fun p_64 =>
   Expr.jnz (Arg.var p_64.fst)
     (Expr.let_
       { sig := [i64, i64], code := OpCode.mul i64,
         args := (Arg.var k, Arg.imm 4, ()) } fun p_65 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var hW.wsort, Arg.var p_65.fst, ()) } fun p_66 =>
      Expr.load i32 (Arg.var p_66.fst) fun ld_11 =>
      Expr.group
        (fun _Js =>
          Blocks.cons
            (fun (_ : Tup Val []) =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var k, Arg.imm 1, ()) } fun p =>
               Expr.jump Jloop (Arg.var p.fst, ()))
            Blocks.nil)
        fun Js =>
        Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_11, ()) }
          fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 .bool rfl,
            args := (Arg.var p.fst, Arg.var h0.cur_vars, ()) } fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_11, ()) }
            fun p =>
           Expr.let_
             { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var hW.walk_best, Arg.var p.fst, ()) } fun p =>
           Expr.group
             (fun _Js_3 =>
               Blocks.cons
                 (fun (p_67 : Tup Val [i32]) =>
                   Expr.let_
                     { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.var p_67.fst, ()) }
                     fun p_68 =>
                   Expr.store (Arg.var p_68.fst) (Arg.var p.fst) (Expr.jump Js.fst ()))
                 Blocks.nil)
             fun Js_2 =>
             Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_11, ()) }
               fun p =>
             Expr.let_
               { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var hW.walk_best, Arg.var p.fst, ()) } fun p =>
             Expr.load i8 (Arg.var p.fst) fun ld =>
             Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) }
               fun p =>
             Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld, ()) }
               fun p_67 =>
             Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p.fst, ()) }
               fun p =>
             Expr.let_
               { sig := [i32, i32], code := OpCode.cmp CmpOp.slt i32 .bool rfl,
                 args := (Arg.var p_67.fst, Arg.var p.fst, ()) } fun p =>
             Expr.jnz (Arg.var p.fst)
               (Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 1, ()) }
                 fun p =>
                Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p.fst, ()) }
                  fun p =>
                Expr.jump Js_2.fst (Arg.var p.fst, ()))
               (Expr.let_ { sig := [i32], code := OpCode.neg i32, args := (Arg.imm 1, ()) }
                 fun p =>
                Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.var p.fst, ()) }
                  fun p =>
                Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p.fst, ()) }
                  fun p =>
                Expr.jump Js_2.fst (Arg.var p.fst, ())))
          (Expr.jump Js.fst ()))
     elseExpr

private theorem walk_run_flush_k1_body_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F_cur : List (List Nat)} {h0 hW hX1 : FullHdr} {vs0 vs4 vsK : ArrVals}
    {hp bp tl limit k : BitVec 64} {R : Mem 64 → Prop} {mK : Mem 64}
    {Jloop : Cont [i64]} {elseExpr : Expr Val Cont rs}
    (hcv1 : hX1.cur_vars = h0.cur_vars) (hmx1 : hX1.max_vars = h0.max_vars)
    (hwb1 : hX1.walk_best = hW.walk_best) (hwso1 : hX1.wsort = hW.wsort)
    (hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat) (hmx0 : h0.max_vars.toNat < 2 * dimacsBound)
    (hwcap : limit.toNat ≤ 2 * h0.max_vars.toNat)
    (hbp_tl : bp.toNat ≤ tl.toNat) (htl_lim : tl.toNat ≤ limit.toNat)
    (_hk_le : k.toNat ≤ bp.toNat)
    (hunK : ∀ a, a ∉ walkRunLoopArrs → vsK a = vs4 a)
    (invK : WalkRunInv F_cur h0 hW hX1 vs0 vs4 vsK)
    (hmK : WalkRunLoopMem hX1 hp vs4 vsK R mK)
    (ihK : ∀ (st' : WalkKSt) m'',
      bp.toNat - st'.k.toNat < bp.toNat - k.toNat →
      st'.k.toNat ≤ bp.toNat ∧
        (∀ a, a ∉ walkRunLoopArrs → st'.vs a = vs4 a) ∧
        WalkRunInv F_cur h0 hW hX1 vs0 vs4 st'.vs ∧
        WalkRunLoopMem hX1 hp vs4 st'.vs R m'' →
      Jloop (st'.k, ()) m'')
    (helse : wp Γ Q X elseExpr mK) :
    wp Γ Q X (walkRunFlushK1BodyExpr h0 hW bp k Jloop elseExpr) mK := by
  sym =>
   fsteps_nogrp
   · ftactic =>
     have hk_lt : k.toNat < bp.toNat := by bv_omega
     have hws_len : vsK.wsort.length = 2 * hX1.max_vars.toNat := invK.lens .wsort (by decide)
     have hk_ws : k.toNat < vsK.wsort.length := by
       rw [hws_len, hmx1]
       exact Nat.lt_of_lt_of_le hk_lt (Nat.le_trans hbp_tl (Nat.le_trans htl_lim hwcap))
     rw [hwso1] at hmK
     sym =>
      fsteps_nogrp; ftactic =>
      rw [← hwso1] at hmK
      refine wp_join_group (ts := [])
        (fun _ mN => ∃ vsN,
          (∀ a, a ∉ walkRunLoopArrs → vsN a = vs4 a) ∧
          WalkRunInv F_cur h0 hW hX1 vs0 vs4 vsN ∧ WalkRunLoopMem hX1 hp vs4 vsN R mN) ?_ ?_
      · intro _ ⟨⟩ mN ⟨vsN, hunN, invN, hmN⟩
        simp only [Blocks.get]
        sym =>
         fsteps_nogrp; ftactic =>
         have hk1 : (k + 1#64).toNat = k.toNat + 1 :=
           bv64_add1_lt hk_lt (by unfold dimacsBound at hmx0; omega)
         exact ihK ⟨k + 1#64, vsN⟩ _ (by dsimp only; rw [hk1]; omega)
           ⟨by dsimp only; rw [hk1]; omega, hunN, invN, hmN⟩
      · intro _ _
        sym =>
         fsteps_nogrp
         · ftactic =>
           have hbv_lt : (vsK.wsort[k.toNat].setWidth 64).toNat < hX1.cur_vars.toNat := by
             rw [hcv1, BitVec.toNat_setWidth]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hc
           have hk_lim : k.toNat < 2 * hX1.max_vars.toNat := by
             rw [hmx1]
             exact Nat.lt_of_lt_of_le hk_lt (Nat.le_trans hbp_tl (Nat.le_trans htl_lim hwcap))
           obtain ⟨_hbv_wb, _⟩ := walk_run_bv_wb_bounds hcv1
             hmx1 hcv_le0 hmx0 hbv_lt hk_lim invK.lens
           refine wp_join_group (ts := [i32]) (fun _ mM => mM = mK) ?_ ?_
           · intro _ ⟨w, ⟨⟩⟩ mM hmM
             subst hmM; simp only [Blocks.get]
             rw [hwb1] at hmK
             sym =>
              fsteps_nogrp; ftactic =>
              rename_i mW' _pk _pk_eq hpk hmW'
              rw [← hwb1] at hmW'
              have hmW'_loop : (Eq (hX1.At hp) ⋆ array (t := i8) hX1.walk_vals vsK.walk_vals ⋆
                  array (t := i8) hX1.walk_best _pk ⋆ array (t := i32) hX1.wsort vsK.wsort ⋆
                  array (t := i32) hX1.work_stk1 vsK.work_stk1 ⋆
                  array (t := i32) hX1.work_stk2 vsK.work_stk2 ⋆
                  array (t := i32) hX1.scratch_buf vsK.scratch_buf ⋆
                  (ArrSet hX1 (walkRunArrs.filter (· ∉ walkRunLoopArrs)) vs4 ⋆ R)) mW' := by
                unfold FullHdr.At; exact by framecalc using hmW'
              obtain ⟨_, hunN, hmN⟩ := walk_run_loop_set_wb invK.lens hpk hunK hmW'_loop
              exact ⟨_, hunN, walk_run_loop_inv_wb invK hpk, hmN⟩
           · intro _ _
             rw [hwb1] at hmK
             sym =>
              fsteps_nogrp
              · ftactic => rfl
              · ftactic => rfl
         · ftactic => exact ⟨vsK, hunK, invK, hmK⟩
   · ftactic => exact helse

private abbrev walkRunIfTrailOkExpr {rs : List Ty} (h0 hW : FullHdr) (limit tl bp : BitVec 64)
    (fv : Val i32) (tok : Bool) (J : Cont [i64, i64, .bool]) : Expr Val Cont rs :=
  Expr.jnz (Arg.var tok)
    (Expr.group
      (fun _Js =>
        Blocks.cons
          (fun (p : Tup Val [i64, i64, .bool]) =>
            Expr.group
              (fun _Js_0 =>
                Blocks.cons
                  (fun (p_1 : Tup Val [i64]) =>
                    Expr.jump J (Arg.var p_1.fst, Arg.var p.snd.fst,
                      Arg.var p.snd.snd.fst, ()))
                  Blocks.nil)
              fun Js =>
              Expr.jnz (Arg.var p.snd.snd.fst)
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                    args := (Arg.var p.fst, Arg.var limit, ()) } fun p_1 =>
                 Expr.jnz (Arg.var p_1.fst)
                   (Expr.let_
                     { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var p.fst, Arg.imm 4, ()) } fun p_2 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var hW.wsort, Arg.var p_2.fst, ()) } fun p_3 =>
                    Expr.store (t := i32) (Arg.var fv) (Arg.var p_3.fst)
                      (Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
                       Expr.jump Js.fst (Arg.var p.fst, ())))
                   (Expr.jump Js.fst (Arg.var p.fst, ())))
                (Expr.jump Js.fst (Arg.var p.fst, ())))
          Blocks.nil)
      fun Js =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.cmp .uge i64 .bool rfl,
          args := (Arg.var tl, Arg.var limit, ()) } fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.group
          (fun _Js_1 =>
            Blocks.cons
              (fun (p : Tup Val [i64, i64, .bool]) =>
                Expr.jump Js.fst
                  (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst, ()))
              Blocks.nil)
          fun Js =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl,
              args := (Arg.var bp, Arg.imm 0, ()) } fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.cmp .ule i64 .bool rfl,
                args := (Arg.var bp, Arg.var tl, ()) } fun p =>
             Expr.jnz (Arg.var p.fst)
               (Expr.let_
                 { sig := [i64, i64], code := OpCode.cmp .ule i64 .bool rfl,
                   args := (Arg.var tl, Arg.var limit, ()) } fun p =>
                Expr.jnz (Arg.var p.fst)
                  (Expr.group
                    (fun Js_1 =>
                      Blocks.cons
                        (fun (p : Tup Val [i64]) =>
                          walkRunFlushK1BodyExpr h0 hW bp p.fst Js_1.fst
                            (Expr.let_
                              { sig := [i64, i64], code := OpCode.sub i64,
                                args := (Arg.var tl, Arg.var bp, ()) } fun p =>
                             Expr.group
                               (fun Js_2 =>
                                 Blocks.cons
                                   (fun (p_2 : Tup Val [i64]) =>
                                     walkRunFlushK2BodyExpr hW bp p.fst p_2.fst tok Js_2.fst
                                       Js.fst)
                                   Blocks.nil)
                               fun Js_k2 => Expr.jump Js_k2.fst (Arg.imm 0, ())))
                        Blocks.nil)
                    fun Js => Expr.jump Js.fst (Arg.imm 0, ()))
                  (Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, Arg.imm false, ())))
               (Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, Arg.imm false, ())))
            (Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, Arg.imm false, ())))
        (Expr.jump Js.fst (Arg.var tl, Arg.var bp, Arg.var tok, ())))
    (Expr.jump J (Arg.var tl, Arg.var bp, Arg.var tok, ()))

private theorem walk_run_if_trail_ok_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F_cur : List (List Nat)} {h0 hW hX1 : FullHdr} {vs0 vs4 vsF : ArrVals}
    {hp limit tl bp : BitVec 64} {fv : Val i32} {tok : Bool} {R : Mem 64 → Prop} {mF : Mem 64}
    {J : Cont [i64, i64, .bool]}
    (hcv1 : hX1.cur_vars = h0.cur_vars) (hmx1 : hX1.max_vars = h0.max_vars)
    (hwb1 : hX1.walk_best = hW.walk_best) (hwso1 : hX1.wsort = hW.wsort)
    (hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat) (hmx0 : h0.max_vars.toNat < 2 * dimacsBound)
    (hwcap : limit.toNat ≤ 2 * h0.max_vars.toNat)
    (htl_le : tl.toNat ≤ limit.toNat) (hbp_le : tok = true → bp.toNat ≤ tl.toNat)
    (hunF4 : ∀ a, a ∉ walkRunLoopArrs → vsF a = vs4 a)
    (invF : WalkRunInv F_cur h0 hW hX1 vs0 vs4 vsF)
    (hmF : WalkRunLoopMem hX1 hp vs4 vsF R mF)
    (hJ : ∀ xs m,
      WalkTlInv F_cur h0 hW hX1 vs0 vs4 limit hp R xs.fst xs.snd.fst xs.snd.snd.fst m → J xs m) :
    wp Γ Q X (walkRunIfTrailOkExpr h0 hW limit tl bp fv tok J) mF := by
  sym =>
   fsteps_nogrp
   · ftactic =>
     refine wp_join_group (ts := [i64, i64, .bool])
       (fun q2 m2 => WalkTlInv F_cur h0 hW hX1 vs0 vs4 limit hp R
         q2.fst q2.snd.fst q2.snd.snd.fst m2) ?_ ?_
     · intro _ ⟨tl2, bp2, tok2, ⟨⟩⟩ m2 ⟨htl2, hbp2, vs2, hun2, invG2, hmG2⟩
       simp only [Blocks.get]
       refine wp_join_group (ts := [i64])
         (fun q3 m3 => WalkTlInv F_cur h0 hW hX1 vs0 vs4 limit hp R q3.fst bp2 tok2 m3) ?_ ?_
       · intro _ ⟨tl3, ⟨⟩⟩ m3 ⟨htl3, hbp3, vs3, hun3, invG3, hmG3⟩
         simp only [Blocks.get]
         sym =>
          fsteps_nogrp; ftactic =>
          exact ⟨htl3, hbp3, vs3, hun3, invG3, hmG3⟩
       · intro _ _
         sym =>
          fsteps_nogrp
          · ftactic =>
            have htok2 : tok2 = true := by assumption
            have htl2_lt : tl2.toNat < limit.toNat := by bv_omega
            have hws_len : vs2.wsort.length = 2 * hX1.max_vars.toNat :=
              invG2.lens .wsort (by decide)
            have htl_ws : tl2.toNat < vs2.wsort.length := by
              rw [hws_len, hmx1]; exact Nat.lt_of_lt_of_le htl2_lt hwcap
            rw [hwso1] at hmG2
            sym =>
             fsteps_nogrp; ftactic =>
             rename_i mW3 _pk _pk_eq hpk hmW3
             rw [← hwso1] at hmW3
             have hmW3_loop : (Eq (hX1.At hp) ⋆ array (t := i8) hX1.walk_vals vs2.walk_vals ⋆
                 array (t := i8) hX1.walk_best vs2.walk_best ⋆ array (t := i32) hX1.wsort _pk ⋆
                 array (t := i32) hX1.work_stk1 vs2.work_stk1 ⋆
                 array (t := i32) hX1.work_stk2 vs2.work_stk2 ⋆
                 array (t := i32) hX1.scratch_buf vs2.scratch_buf ⋆
                 (ArrSet hX1 (walkRunArrs.filter (· ∉ walkRunLoopArrs)) vs4 ⋆ R)) mW3 := by
               unfold FullHdr.At; exact by framecalc using hmW3
             have htl3 : (tl2 + 1#64).toNat = tl2.toNat + 1 := by
               unfold dimacsBound at hmx0; exact bv64_add1_lt htl2_lt (by omega)
             obtain ⟨_, hunW3, hmW3'⟩ := walk_run_loop_set_ws invG2.lens hpk hun2 hmW3_loop
             exact ⟨by change (tl2 + 1#64).toNat ≤ _; rw [htl3]; omega,
               fun ht => by
                 change _ ≤ (tl2 + 1#64).toNat; rw [htl3]
                 have hbp := hbp2 ht; dsimp only at hbp; omega,
               _, hunW3, walk_run_loop_inv_ws invG2 hpk, hmW3'⟩
          · ftactic => exact ⟨htl2, hbp2, vs2, hun2, invG2, hmG2⟩
          · ftactic => exact ⟨htl2, hbp2, vs2, hun2, invG2, hmG2⟩
     · intro _ _
       sym =>
        fsteps_nogrp
        · ftactic =>
          refine wp_join_group (ts := [i64, i64, .bool])
            (fun q3 m3 => WalkTlInv F_cur h0 hW hX1 vs0 vs4 limit hp R
              q3.fst q3.snd.fst q3.snd.snd.fst m3) ?_ ?_
          · intro _ ⟨tl3, bp3, tok3, ⟨⟩⟩ m3 ⟨htl3, hbp3, vs3, hun3, invG3, hmG3⟩
            simp only [Blocks.get]
            sym =>
             fsteps_nogrp; ftactic =>
             exact ⟨htl3, hbp3, vs3, hun3, invG3, hmG3⟩
          · intro _ hJ5
            sym =>
             fsteps_nogrp
             · ftactic =>
               have _hbp_pos : 0 < bp.toNat := by bv_omega
               have hbp_tl : bp.toNat ≤ tl.toNat := by bv_omega
               have htl_lim : tl.toNat ≤ limit.toNat := by bv_omega
               refine wp_while_state1 (α := WalkKSt) WalkKSt.k
                 (fun st => bp.toNat - st.k.toNat)
                 (WalkKInv F_cur h0 hW hX1 vs0 vs4 hp R bp.toNat) ?_ ?_
               · intro _ hJK
                 sym =>
                  fsteps_nogrp; ftactic =>
                  exact hJK ⟨0#64, vsF⟩ _ ⟨Nat.zero_le _, hunF4, invF, hmF⟩
               · intro _ ⟨k, vsK⟩ mK ⟨hk_le, hunK, invK, hmK⟩ ihK
                 simp only [Blocks.get]
                 refine walk_run_flush_k1_body_wp hcv1 hmx1 hwb1 hwso1
                   hcv_le0 hmx0 hwcap hbp_tl htl_lim hk_le hunK invK hmK ihK ?_
                 sym =>
                  fsteps_nogrp; ftactic =>
                  let nlen : BitVec 64 := tl - bp
                  refine wp_while_state1 (α := WalkKSt) WalkKSt.k
                    (fun st => nlen.toNat - st.k.toNat)
                    (WalkKInv F_cur h0 hW hX1 vs0 vs4 hp R nlen.toNat) ?_ ?_
                  · intro _ hJS
                    sym =>
                     fsteps_nogrp; ftactic =>
                     exact hJS ⟨0#64, vsK⟩ _ ⟨Nat.zero_le _, hunK, invK, hmK⟩
                  · intro _ ⟨k2, vsS⟩ mS ⟨hk2_le, hunS, invS, hmS⟩ ihS
                    simp only [Blocks.get]
                    have hsub : nlen.toNat = tl.toNat - bp.toNat :=
                      BitVec.toNat_sub_of_le (BitVec.le_def.mpr hbp_tl)
                    exact walk_run_flush_k2_body_wp hmx1 hwso1 hmx0 hwcap hbp_tl htl_lim
                      hk2_le hunS invS hmS ihS
                      (hJ5 (tl - bp, 0#64, tok, ()) _ ⟨by
                          dsimp only
                          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hbp_tl)]
                          omega,
                        fun _ => Nat.zero_le _, vsS, hunS, invS, hmS⟩)
             · ftactic => exact ⟨Nat.zero_le _, (fun hc => by cases hc), vsF, hunF4, invF, hmF⟩
        · ftactic => exact ⟨htl_le, hbp_le, vsF, hunF4, invF, hmF⟩
   · ftactic => exact ⟨htl_le, hbp_le, vsF, hunF4, invF, hmF⟩

private theorem walk_run_post_flip_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F_cur : List (List Nat)} {h0 hW hX1 : FullHdr} {vs0 vs4 vsF : ArrVals}
    {hp limit ulen' tl bp bu fl' ws' : BitVec 64} {fv : Val i32} {tok : Bool}
    {R : Mem 64 → Prop} {mF : Mem 64}
    {L : Cont [i64, i64, i64, i64, .bool, i64, i64]}
    (hcv1 : hX1.cur_vars = h0.cur_vars) (hmx1 : hX1.max_vars = h0.max_vars)
    (hwv1 : hX1.walk_vals = hW.walk_vals) (hwb1 : hX1.walk_best = hW.walk_best)
    (hwso1 : hX1.wsort = hW.wsort)
    (hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat) (hmx0 : h0.max_vars.toNat < 2 * dimacsBound)
    (hwcap : limit.toNat ≤ 2 * h0.max_vars.toNat)
    (htl_le : tl.toNat ≤ limit.toNat) (hbp_le : tok = true → bp.toNat ≤ tl.toNat)
    (hunF4 : ∀ a, a ∉ walkRunLoopArrs → vsF a = vs4 a)
    (invF : WalkRunInv F_cur h0 hW hX1 vs0 vs4 vsF)
    (hmF : WalkRunLoopMem hX1 hp vs4 vsF R mF)
    (hL_ret : ∀ (tl2 bp2 bu2 : BitVec 64) (tok2 : Bool) (m2 : Mem 64),
      WalkTlInv F_cur h0 hW hX1 vs0 vs4 limit hp R tl2 bp2 tok2 m2 →
      L (ulen', tl2, bp2, bu2, tok2, fl', ws', ()) m2) :
    wp Γ Q X
      (Expr.group
        (fun _Js =>
          Blocks.cons
            (fun (p : Tup Val [i64, i64, .bool]) =>
              Expr.group
                (fun _Js_0 =>
                  Blocks.cons
                    (fun (p_1 : Tup Val [i64, i64, i64, .bool]) =>
                      Expr.jump L
                        (Arg.var ulen', Arg.var p_1.fst, Arg.var p_1.snd.fst,
                          Arg.var p_1.snd.snd.fst, Arg.var p_1.snd.snd.snd.fst,
                          Arg.var fl', Arg.var ws', ()))
                    Blocks.nil)
                fun Js =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                    args := (Arg.var ulen', Arg.var bu, ()) } fun p_1 =>
                Expr.jnz (Arg.var p_1.fst)
                  (Expr.group
                    (fun _Js_1 =>
                      Blocks.cons
                        (fun (p_2 : Tup Val [i64, i64, .bool]) =>
                          Expr.jump Js.fst
                            (Arg.var p_2.fst, Arg.var p_2.snd.fst, Arg.var ulen',
                              Arg.var p_2.snd.snd.fst, ()))
                        Blocks.nil)
                    fun Js =>
                    Expr.jnz (Arg.var p.snd.snd.fst)
                      (Expr.jump Js.fst
                        (Arg.var p.fst, Arg.var p.fst, Arg.var p.snd.snd.fst, ()))
                      (Expr.group
                        (fun Js_1 =>
                          Blocks.cons
                            (fun (p_2 : Tup Val [i64]) =>
                              walkRunRebuildBestBodyExpr h0 hW p_2.fst Js_1.fst Js.fst)
                            Blocks.nil)
                        fun Js => Expr.jump Js.fst (Arg.imm 0, ())))
                  (Expr.jump Js.fst
                    (Arg.var p.fst, Arg.var p.snd.fst, Arg.var bu, Arg.var p.snd.snd.fst, ())))
            Blocks.nil)
        fun Js => walkRunIfTrailOkExpr h0 hW limit tl bp fv tok Js.fst) mF := by
  refine wp_join_group (ts := [i64, i64, .bool])
    (fun q1 m1 => WalkTlInv F_cur h0 hW hX1 vs0 vs4 limit hp R
      q1.fst q1.snd.fst q1.snd.snd.fst m1) ?_ ?_
  · intro _ ⟨tl1, bp1, tok1, ⟨⟩⟩ m1 ⟨htl1, hbp1, vs1, hun1, invG, hm1⟩
    simp only [Blocks.get]
    refine wp_join_group (ts := [i64, i64, i64, .bool])
      (fun q2 m2 => WalkTlInv F_cur h0 hW hX1 vs0 vs4 limit hp R
        q2.fst q2.snd.fst q2.snd.snd.snd.fst m2) ?_ ?_
    · intro _ ⟨tl2, bp2, bu2, tok2, ⟨⟩⟩ m2 h2
      simp only [Blocks.get]
      exact hL_ret tl2 bp2 bu2 tok2 m2 h2
    · intro _ _
      sym =>
       fsteps_nogrp
       · ftactic =>
         refine wp_join_group (ts := [i64, i64, .bool])
           (fun q3 m3 => WalkTlInv F_cur h0 hW hX1 vs0 vs4 limit hp R
             q3.fst q3.snd.fst q3.snd.snd.fst m3) ?_ ?_
         · intro _ ⟨tl3, bp3, tok3, ⟨⟩⟩ m3 h3
           simp only [Blocks.get]
           sym =>
            fsteps_nogrp; ftactic => exact h3
         · intro _ hJ3
           sym =>
            fsteps_nogrp
            · ftactic =>
              exact ⟨htl1, fun _ => Nat.le_refl _, vs1, hun1, invG, hm1⟩
            · ftactic =>
              refine wp_while_state1 (α := WalkKSt) WalkKSt.k
                (fun st => hX1.cur_vars.toNat - st.k.toNat)
                (WalkKInv F_cur h0 hW hX1 vs0 vs4 hp R hX1.cur_vars.toNat) ?_ ?_
              · intro _ hJK
                sym =>
                 fsteps_nogrp; ftactic =>
                 exact hJK ⟨0#64, vs1⟩ _ ⟨Nat.zero_le _, hun1, invG, hm1⟩
              · intro _ ⟨k, vsL⟩ mL ⟨hk_le, hunL, invL, hmL⟩ ihK
                simp only [Blocks.get]
                exact walk_run_rebuild_best_body_wp hcv1 hmx1 hwv1 hwb1 hcv_le0 hmx0
                  hk_le hunL invL hmL ihK
                  (hJ3 _ _ ⟨Nat.zero_le _, fun _ => Nat.le_refl _, vsL, hunL, invL, hmL⟩)
       · ftactic => exact ⟨htl1, hbp1, vs1, hun1, invG, hm1⟩
  · intro _ hJtl
    exact walk_run_if_trail_ok_wp hcv1 hmx1 hwb1 hwso1 hcv_le0 hmx0 hwcap
      htl_le hbp_le hunF4 invF hmF hJtl

private theorem walk_run_leave_dense_early {Γ : Env} {Q : Post []} {X : XPost}
    (hWl : Γ.Has "kissat_watch_large_clauses" watchLargeWalkRunSpec)
    (hSp : Γ.Has "kissat_search_propagate" searchPropagateWalkRunSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 hC : FullHdr} {hp : BitVec 64}
    {ext0 : List (BitVec 64)} {vs0 vsC vsE : ArrVals} {R : Mem 64 → Prop} {mE : Mem 64}
    (hg0 : M6Geom hp ext0) (hdel0 : h0.delayed_cap.toNat < dimacsBound)
    (hcl0 : h0.cur_level = 0#64) (hdm0 : h0.dense_mode = 0#64)
    (hcw0 : CoreWitnessInv F0 F_cur h0 vs0) (hbdC : WalkHdrBounds hC)
    (hpc : WalkRunPostCol F_cur h0 hC vs0 vsC)
    (hlE : ArrLensOk hC walkRunArrs vsE)
    (hsubE : ∀ a, a ∉ [.scratch_buf] → vsE a = vsC a)
    (hmE : WalkRunMem hC hp vsE (array64 (hp - 2304#64) ext0 ⋆ R) mE)
    (hQ : WalkRunPostQ F0 F_cur h0 hp vs0 R Q) :
    wp Γ Q X (walkRunLeaveDenseRetExpr hp) mE := by
  have hunE : ∀ a, a ∉ walkRunArrs → vsE a = vs0 a := fun a ha =>
    (hsubE a (fun h => ha (by
      simp only [List.mem_singleton] at h; subst h; decide))).trans (hpc.hun0 a ha)
  have harE : vsE.arena = vsC.arena := hsubE .arena (by decide)
  have hwvE : vsE.watch_vec = vsC.watch_vec := hsubE .watch_vec (by decide)
  have hwsE : vsE.watch_stk = vsC.watch_stk := hsubE .watch_stk (by decide)
  have hlmE : vsE.lit_mark = vsC.lit_mark := hsubE .lit_mark (by decide)
  refine walk_run_leave_dense_ret_wp hWl hSp hg0 hdel0 hcl0 hdm0 hcw0
    (by rw [hpc.hC_eq]; cases h0; rfl) hbdC hlE hunE
    ((hsubE .values (by decide)).trans hpc.hva) ((hsubE .level (by decide)).trans hpc.hlv)
    ((hsubE .reason (by decide)).trans hpc.hre) ((hsubE .trail (by decide)).trans hpc.htr)
    ((hsubE .trail_pos (by decide)).trans hpc.htp)
    (by rw [show vsE.glue_used = vsC.glue_used from hsubE .glue_used (by decide), hpc.hgl])
    (by rw [harE]; exact hpc.har) (by rw [harE, hwvE, hwsE]; exact hpc.hmw)
    (by rw [hwvE, hwsE]; exact hpc.hnil) (by rw [hlmE]; exact hpc.hlm)
    (by rw [harE]; exact hpc.hnd) (by rw [harE]; exact hpc.hsrch)
    (by rw [harE]; exact hpc.hpm) hpc.hfu hmE hQ

private theorem walk_run_leave_dense_inv {Γ : Env} {Q : Post []} {X : XPost}
    (hWl : Γ.Has "kissat_watch_large_clauses" watchLargeWalkRunSpec)
    (hSp : Γ.Has "kissat_search_propagate" searchPropagateWalkRunSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 hC hX : FullHdr} {hp : BitVec 64}
    {ext1 : List (BitVec 64)} {vs0 vsC vs4 vsS : ArrVals} {R : Mem 64 → Prop} {mS : Mem 64}
    (hg1 : M6Geom hp ext1) (hdel0 : h0.delayed_cap.toNat < dimacsBound)
    (hcl0 : h0.cur_level = 0#64) (hdm0 : h0.dense_mode = 0#64)
    (hcw0 : CoreWitnessInv F0 F_cur h0 vs0) (hpc : WalkRunPostCol F_cur h0 hC vs0 vsC)
    (invS : WalkRunInv F_cur h0 hC hX vs0 vs4 vsS)
    (hmS : WalkRunMem hX hp vsS (array64 (hp - 2304#64) ext1 ⋆ R) mS)
    (hQ : WalkRunPostQ F0 F_cur h0 hp vs0 R Q) :
    wp Γ Q X (walkRunLeaveDenseRetExpr hp) mS :=
  walk_run_leave_dense_ret_wp hWl hSp hg1 hdel0 hcl0 hdm0 hcw0
    (by rw [invS.hdr_eq, hpc.hC_eq]; cases h0; rfl) invS.bounds invS.lens invS.unowned
    invS.vals_eq invS.lvl_eq invS.reason_eq invS.trail_eq invS.trail_pos_eq
    (congrArg (fun x => x[23]?) invS.glue_eq) invS.clauses invS.watches invS.nil_large
    invS.lit_marks invS.nodup invS.srch invS.perm invS.fuel_le hmS hQ

public theorem kissat_walk_run_wp (Γ : Env)
    (hEd : Γ.Has "kissat_walk_enter_dense" walkEnterDenseSpec)
    (hWl : Γ.Has "kissat_watch_large_clauses" watchLargeWalkRunSpec)
    (hSp : Γ.Has "kissat_search_propagate" searchPropagateWalkRunSpec)
    (hInit : Γ.Has "kissat_walk_init_values" walkInitValuesSpec)
    (hCol : Γ.Has "kissat_walk_collect_clauses" walkCollectClausesSpec)
    (hCb : Γ.Has "kissat_walk_fit_cbval" walkFitCbvalSpec)
    (hConn : Γ.Has "kissat_walk_connect_occurrences" walkConnectOccsSpec)
    (hEff : Γ.Has "kissat_walk_effort" walkEffortSpec)
    (hPick : Γ.Has "kissat_walk_pick_literal" walkPickLiteralSpec)
    (hFlip : Γ.Has "kissat_walk_flip_literal" walkFlipLiteralSpec)
    (hSave : Γ.Has "kissat_walk_save_minimum" walkSaveMinSpec) :
    ∀ a m Q X, walkRunSpec a m Q X → Func.wp Γ kissat_walk_run_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h0, F0, F_cur, ext0, vs0, R, hg0, hbd0, hdel0, hlen0, hcw0, hwat0, hlm0, hnd0, hdm0, hcl0,
      hm0, hQ⟩
  have hmx0 := hbd0.dense.max_vars_lt; unfold dimacsBound at hmx0
  have hcv_le0 := hbd0.dense.cur_vars_le
  have hret0 := walk_run_ret0 hg0 hbd0 hlen0 hcw0 hwat0 hlm0 hnd0 hm0 hQ
  unfold Func.wp kissat_walk_run_body
  sym =>
   fsteps_nogrp
   · ftactic => exact hret0
   · ftactic => exact hret0
   · ftactic => exact hret0
   · ftactic =>
     have hcv_pos : 0 < h0.cur_vars.toNat := Nat.pos_of_ne_zero fun h => by
       have := congrArg (BitVec.ofNat 64) h
       simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this; contradiction
     have hm0' : WalkRunMem h0 hp vs0 (array64 (hp - 2304#64) ext0 ⋆ R) m := by
       unfold WalkRunMem; framecalc using hm0
     dsimp only [Prod.fst]
     refine walk_run_call_enter_dense (hp := hp) hEd rfl hbd0 hlen0 hdm0 hcw0.watches hlm0 hm0'
       fun wlen1 wu1 nb1 oom1 vsR1 mR1 hbdR1 hlenR1 hunR1 hvaR1 hlvR1 hlmR1 hwatR1 hnilR1 hmR1 => ?_
     let hR1 := walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1
     sym =>
      fsteps_nogrp
      · ftactic =>
        exact walk_run_ret_enter_oom hg0 hcl0 hdm0 hcw0 hnd0 hbdR1 hlenR1 hunR1 hvaR1 hlvR1
          hlmR1 hwatR1 hnilR1 hmR1 hQ
      · ftactic =>
        have hoom1 : oom1 = 0#64 := by assumption
        refine walk_run_call_init_vals (hp := hp) hInit rfl hbdR1 hlenR1 hmR1
          fun vs1 m1 hlen1 hun1 hm1 => ?_
        have harR1 : vsR1.arena = vs0.arena := hunR1 .arena (by decide)
        have har1 : vs1.arena = vs0.arena := (hun1 .arena (by decide)).trans harR1
        have hwv1 : vs1.watch_vec = vsR1.watch_vec := hun1 .watch_vec (by decide)
        have hws1 : vs1.watch_stk = vsR1.watch_stk := hun1 .watch_stk (by decide)
        have hcvR1 : hR1.cur_vars = h0.cur_vars := by dsimp only [hR1]; cases h0; rfl
        have halR1 : hR1.arena_len = h0.arena_len := by dsimp only [hR1]; cases h0; rfl
        have hwlR1 : hR1.wlen = wlen1 := by dsimp only [hR1]; cases h0; rfl
        sym =>
         fsteps_nogrp; ftactic =>
         refine walk_run_call_collect (hp := hp) hCol rfl hbdR1 hlen1
           (by rw [hcvR1, halR1, har1]; exact hcw0.arena)
           (by rw [hcvR1, halR1, hwlR1, har1, hwv1, hws1, ← harR1]; exact hwatR1)
           (by rw [halR1, har1]; exact hnd0)
           (by rw [halR1, har1]; exact hcw0.srch_ok)
           hm1 fun ag2 ni2 vs2 rcol m2 hbdC hlenC hun2 hpm2 harC hwatC hndC hsrchC hm2 => ?_
         obtain ⟨hC, hC_def⟩ :
           ∃ x : FullHdr, x = (hR1.set_arena_garbage ag2).set_num_irred ni2 := ⟨_, rfl⟩
         have hpc : WalkRunPostCol F_cur h0 hC vs0 vs2 :=
           hC_def ▸ walk_run_post_col_mk hoom1 hunR1 hvaR1 hlvR1 hlmR1 hun1 hun2 hpm2 harC
             hwatC hndC hsrchC hnilR1
         rw [← hC_def] at hbdC hlenC harC hwatC hndC hsrchC hm2
         clear hC_def
         sym =>
          fsteps_nogrp; ftactic =>
          refine wp_join_group (ts := [i64]) (fun _ mJ => mJ = m2) ?_ ?_
          · intro _ ⟨_, ⟨⟩⟩ mJ hmJ; subst hmJ; simp only [Blocks.get]
            refine wp_join_group (ts := [])
              (fun _ mE => ∃ vsE, ArrLensOk hC walkRunArrs vsE ∧
                (∀ a, a ∉ [.scratch_buf] → vsE a = vs2 a) ∧
                WalkRunMem hC hp vsE (array64 (hp - 2304#64) ext0 ⋆ R) mE) ?_ ?_
            · intro _ ⟨⟩ mE ⟨vsE, hlE, hsubE, hmE⟩; rw [Blocks.get_here]
              exact walk_run_leave_dense_early hWl hSp hg0 hdel0 hcl0 hdm0 hcw0 hbdC hpc hlE
                hsubE hmE hQ
            · intro _ _
              sym =>
               fsteps_nogrp
               · ftactic => exact ⟨vs2, hlenC, (fun _ _ => rfl), hm2⟩
               · ftactic => exact ⟨vs2, hlenC, (fun _ _ => rfl), hm2⟩
               · ftactic => exact ⟨vs2, hlenC, (fun _ _ => rfl), hm2⟩
               · ftactic =>
                 let ncl := rcol >>> 32
                 have hncl_lt : ncl.toNat < 2 ^ 32 := bv64_rshift32_lt
                 have hcap5 : 2200 + 5 * ncl.toNat ≤ hC.scratch_cap.toNat := by
                   rw [hpc.hscap]
                   simp only [ncl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                   assumption
                 dsimp only [Prod.fst]
                 refine walk_run_call_fit_cbval (hp := hp) hCb rfl hbdC hlenC hm2
                   fun rcb vs3 m3 hlen3 hexps3 hun3 hm3 => ?_
                 sym =>
                  fsteps_nogrp
                  · ftactic => exact ⟨vs3, hlen3, hun3, hm3⟩
                  · ftactic =>
                    have hrcb_ne : rcb ≠ 0#64 := by assumption
                    refine walk_run_call_connect (hp := hp) hConn rfl hbdC hlen3
                      (hexps3 hrcb_ne) hm3 fun init_u vs4 m4 _ hlen4 hexps4 hun4 hm4 => ?_
                    have hkeep4 := walk_run_keep4_trans hun3 hun4
                    sym =>
                     fsteps_nogrp; ftactic =>
                     dsimp only [Prod.fst]
                     refine walk_run_call_effort (hp := hp) hEff rfl hg0 hm4
                       fun step_lim ext1 m5 hg1 hext1 hm5 => ?_
                     sym =>
                      fsteps_nogrp; ftactic =>
                      obtain ⟨R1, hR1_arr⟩ :
                        ∃ P : Mem 64 → Prop, P = (array64 (hp - 2304#64) ext1 ⋆ R) := ⟨_, rfl⟩
                      rw [← hR1_arr] at hm5
                      have hm5L := walk_run_enter_loop hm5
                      have inv0 := walk_run_init_inv_from_conn hbdC hpc hlen4 hexps4
                        hkeep4
                      have hwcap := bv64_shr2_add1_le hcv_pos hcv_le0 hmx0
                      have hmx_lt0 := hbd0.dense.max_vars_lt
                      clear hEd hInit hCol hCb hConn hEff hret0 hlen0 hm0 hm0'
                        hbdR1 hlenR1 hunR1 hvaR1 hlvR1 hlmR1 hwatR1 hnilR1 hmR1 hlen1 hun1 hm1
                        harR1 har1 hwv1 hws1 hcvR1 halR1 hwlR1 hoom1
                        hlenC hun2 hpm2 harC hwatC hndC hsrchC hm2 hncl_lt hrcb_ne hlen3 hexps3
                        hun3 hm3 hlen4 hexps4 hun4 hm4 hkeep4 hm5
                      let limit : BitVec 64 := (h0.cur_vars >>> BitVec.signExtend 64 2#32) + 1#64
                      have hlim_pos := walk_run_limit_pos hcv_le0 hmx_lt0
                      let InvL : WalkLoopSt → Mem 64 → Prop := fun st mL =>
                        st.tl.toNat ≤ limit.toNat ∧ (st.tok = true → st.bp.toNat ≤ st.tl.toNat) ∧
                        (∀ a, a ∉ walkRunLoopArrs → st.vsX a = vs4 a) ∧
                        WalkRunInv F_cur h0 hC st.hX vs0 vs4 st.vsX ∧
                        WalkRunLoopMem st.hX hp vs4 st.vsX R1 mL
                      refine wp_while_break_state (β := WalkLoopSt) (α := WalkLoopSt)
                        WalkLoopSt.proj InvL WalkLoopSt.proj (fun st => st.hX.fuel.toNat) InvL
                        ?_ ?_ ?_
                      · intro _ st mX ⟨_, _, hun4X, invX, hmX⟩
                        simp only [Blocks.get, WalkLoopSt.proj]
                        have hmX0 := walk_run_exit_loop (FullHdr.CfgEq.refl st.hX) hun4X hmX
                        refine wp_join_group (ts := [])
                          (fun _ mS => ∃ vsS, WalkRunInv F_cur h0 hC st.hX vs0 vs4 vsS ∧
                            WalkRunMem st.hX hp vsS R1 mS) ?_ ?_
                        · intro _ ⟨⟩ mS ⟨vsS, invS, hmS⟩; rw [Blocks.get_here]
                          rw [hR1_arr] at hmS
                          exact walk_run_leave_dense_inv hWl hSp hg1 hdel0 hcl0 hdm0 hcw0 hpc invS
                            hmS hQ
                        · intro _ hJ
                          sym =>
                           fsteps_nogrp
                           · ftactic =>
                             dsimp only [Prod.fst]
                             refine walk_run_call_save_min (hp := hp) hSave rfl invX.bounds
                               invX.lens hmX0 fun vsS mS hlenS hunS hmS => ?_
                             sym =>
                              fsteps_nogrp; ftactic =>
                              exact ⟨vsS, walk_run_inv_save invX hlenS hunS, hmS⟩
                           · ftactic => exact ⟨st.vsX, invX, hmX0⟩
                      · intro B L ⟨hX, vsX, uc, tl, bp, bu, tok, fl, ws⟩ mL hB hL
                          ⟨htl_le, hbp_le, hunX, invX, hmX⟩
                        clear hWl hSp hSave hg1 hdel0 hcl0 hdm0 hcw0 hbd0 hbdC
                          hwat0 hlm0 hnd0 inv0 hm5L hQ
                        dsimp only at htl_le hbp_le hunX invX hmX
                        simp only [Blocks.get]
                        sym =>
                         fsteps_nogrp
                         · ftactic =>
                           have huc_pos : 0 < uc.toNat := by bv_omega
                           have huc_ne : uc ≠ 0#64 := by bv_omega
                           have huc_le : uc.toNat ≤ ncl.toNat := by
                             have hc : uc.toNat ≤ rcol.toNat / 2 ^ 32 := by assumption
                             change uc.toNat ≤ (rcol >>> 32).toNat; bv_omega
                           have hfu_pos : 0 < hX.fuel.toNat := by bv_omega
                           let hX1 := hX.set_fuel (hX.fuel - 1#64)
                           have hfu1 : (hX.fuel - 1#64).toNat = hX.fuel.toNat - 1 := by bv_omega
                           have inv1 := walkRunInv_step_scratch invX (fl' := hX.fuel - 1#64)
                             (by change (hX.fuel - 1#64).toNat ≤ hX.fuel.toNat; omega)
                             (Proofs.Dense.arrLensOk_congr_hdr (FullHdr.CfgEq.refl hX) invX.lens)
                             invX.exps (fun _ _ => rfl)
                           have ⟨hscrX, hcv1, hmx1, hwv1, hwb1, hwso1⟩ :=
                             walk_run_hdr_fields hpc invX.hdr_eq
                           change hX1.cur_vars = h0.cur_vars at hcv1
                           change hX1.max_vars = h0.max_vars at hmx1
                           have hle2200 : 2200 ≤ vsX.scratch_buf.length := by
                             change 2200 ≤ (vsX .scratch_buf).length
                             rw [invX.lens .scratch_buf (by decide)]
                             rw [show expectedArrLen hX .scratch_buf = hX.scratch_cap.toNat
                               from rfl,
                               show hX.scratch_cap = hC.scratch_cap from by
                                 rw [invX.hdr_eq]; cases hC; rfl]
                             omega
                           let tblX := packU32ToU64 (vsX.scratch_buf.take 2200)
                           have htbl_len : tblX.length = 1100 := by
                             dsimp only [tblX]
                             rw [packU32ToU64_length, List.length_take_of_le hle2200]
                           have h1083 : (1083#64 : BitVec 64).toNat < tblX.length := by
                             simp only [BitVec.toNat_ofNat]; omega
                           have h1083_b : (1083#64 * 8#64).toNat / 8 < tblX.length := by
                             simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
                           have _htbl_bd : tblX.length < 2 ^ 28 := by omega
                           have h1080 : (tblX[1080]?.getD 0#64).toNat ≤ 1080 :=
                             walkTblExpsOk_to_tbl1080 invX.exps hle2200
                           rename_i hm_pre
                           have hm_pk := walk_run_pack_scr (tbl := tblX) hle2200 rfl hm_pre
                           clear hm_pre
                           dsimp only [Prod.fst]
                           sym =>
                            fstep; ftactic =>
                            rw [wp_let_urem_eq]; refine ⟨huc_ne, ?_⟩
                            sym => fsteps_nogrp; ftactic =>
                             rename_i mS pk1 hpk_eq hpk_len hmS
                             have hexp' : WalkTblExpsOk
                                 (unpackU64ToU32 pk1 ++ vsX.scratch_buf.drop 2200) := by
                               apply walkTblExpsOk_unpackU64ToU32 (by omega)
                               rw [hpk_eq, List.getElem?_set_ne (by decide)]
                               exact h1080
                             let vsX' := vsX.set .scratch_buf
                               (unpackU64ToU32 pk1 ++ vsX.scratch_buf.drop 2200)
                             obtain ⟨hlen_scr', hm_un⟩ := walk_run_unpack_scr (vsX' := vsX')
                               hscrX hle2200 (by omega) rfl hmS
                             have hunX' : ∀ a, a ∉ walkRunLoopArrs → vsX' a = vs4 a := by
                               intro a ha
                               cases a <;> first
                                 | exact absurd (by decide) ha
                                 | exact hunX _ ha
                             have inv1' := walk_run_inv_set_scr inv1 hlen_scr' hexp'
                             obtain ⟨_hidx_scr1, _hidx_scr2⟩ := walk_run_scr_idx_lt tblX[1083]
                               inv1'.hdr_eq inv1'.lens huc_pos huc_le hcap5
                             have _hscr_bd : vsX'.scratch_buf.length < 2 ^ 28 := by
                               rw [hlen_scr']
                               change (vsX .scratch_buf).length < _
                               rw [inv1.lens .scratch_buf (by decide)]
                               exact inv1.bounds.scratch_cap_lt
                             have _hidx_scr1' : 2200 + 4 * (rcol >>> 32).toNat +
                                 (tblX[1083] % uc).toNat < vsX'.scratch_buf.length :=
                               _hidx_scr1
                             clear hmS
                             rw [← hscrX] at hm_un
                             dsimp only [Arg.val]
                             sym =>
                              fsteps_nogrp
                              · ftactic =>
                                exact cont_of_eq (proj := WalkLoopSt.proj)
                                  ⟨hX1, vsX', uc, tl, bp, bu, tok, fl + 1#64, ws⟩ rfl
                                  (hB _ _ ⟨htl_le, hbp_le, hunX', inv1',
                                    walk_run_loop_mem_set_fuel hm_un⟩)
                              · ftactic =>
                                rename_i cl_id _
                                have hm1L' := walk_run_loop_mem_set_fuel hm_un
                                have hcfg1 := FullHdr.CfgEq.refl hX1
                                refine walk_run_call_pick (hp := hp) hPick rfl hcfg1 inv1'.bounds
                                  inv1'.lens inv1'.exps hunX' hm1L'
                                  fun rpk vsP mP hlenP hexpP hunP hunP4 hmP => ?_
                                have invP := walk_run_inv_pick inv1' hlenP hexpP hunP
                                sym =>
                                 fsteps_nogrp
                                 · ftactic =>
                                   exact cont_of_eq (proj := WalkLoopSt.proj)
                                     ⟨hX1, vsP, uc, tl, bp, bu, tok, fl + 1#64,
                                       ws + (rpk >>> 32#64)⟩ rfl
                                     (hL _ mP
                                       (by change (hX.fuel - 1#64).toNat < hX.fuel.toNat; omega)
                                       ⟨htl_le, hbp_le, hunP4, invP, hmP⟩)
                                 · ftactic =>
                                  dsimp only [Prod.fst]
                                  refine walk_run_call_flip (hp := hp) hFlip rfl hcfg1 invP.bounds
                                    invP.lens invP.exps hunP4 hmP
                                    fun rflp vsF mF _ hlenF hexpF hunF hunF4 hmF => ?_
                                  have invF := walk_run_inv_flip invP hlenF hexpF hunF
                                  sym =>
                                   fsteps_nogrp; ftactic =>
                                   dsimp only [Prod.fst]
                                   exact walk_run_post_flip_wp hcv1 hmx1 hwv1 hwb1 hwso1
                                     hcv_le0 hmx_lt0
                                     (show (limit.toNat ≤ 2 * h0.max_vars.toNat) from by
                                       simpa only [limit, BitVec.ofNat_toNat,
                                         BitVec.setWidth_eq] using hwcap)
                                     htl_le hbp_le hunF4 invF hmF
                                     fun tl2 bp2 bu2 tok2 m2 ⟨htl2, hbp2, vs2, hun2, invJ, hmJ⟩ =>
                                       cont_of_eq (proj := WalkLoopSt.proj)
                                         ⟨hX1, vs2, rflp &&& 0xFFFFFFFF#64, tl2, bp2, bu2, tok2,
                                           fl + 1#64,
                                           ws + (rpk >>> 32#64) + (rflp >>> 32#64)⟩ rfl
                                         (hL _ m2
                                           (by
                                             change (hX.fuel - 1#64).toNat < hX.fuel.toNat
                                             omega)
                                           ⟨htl2, hbp2, hun2, invJ, hmJ⟩)
                         · ftactic =>
                           exact cont_of_eq (proj := WalkLoopSt.proj)
                             ⟨hX, vsX, uc, tl, bp, bu, tok, fl, ws⟩ rfl
                             (hB _ mL ⟨htl_le, hbp_le, hunX, invX, hmX⟩)
                         · ftactic =>
                           exact cont_of_eq (proj := WalkLoopSt.proj)
                             ⟨hX, vsX, uc, tl, bp, bu, tok, fl, ws⟩ rfl
                             (hB _ mL ⟨htl_le, hbp_le, hunX, invX, hmX⟩)
                         · ftactic =>
                           exact cont_of_eq (proj := WalkLoopSt.proj)
                             ⟨hX, vsX, uc, tl, bp, bu, tok, fl, ws⟩ rfl
                             (hB _ mL ⟨htl_le, hbp_le, hunX, invX, hmX⟩)
                         · ftactic =>
                           exact cont_of_eq (proj := WalkLoopSt.proj)
                             ⟨hX, vsX, uc, tl, bp, bu, tok, fl, ws⟩ rfl
                             (hB _ mL ⟨htl_le, hbp_le, hunX, invX, hmX⟩)
                      · intro _ L _ hL
                        sym =>
                         fsteps_nogrp; ftactic =>
                         exact cont_of_eq (proj := WalkLoopSt.proj)
                           ⟨hC, vs4, init_u, 0#64, 0#64, init_u, true, 0#64, 0#64⟩ rfl
                           (hL _ m5 ⟨Nat.zero_le _, fun _ => Nat.le_refl _,
                             fun _ _ => rfl, inv0, hm5L⟩)
          · intro _ _
            sym =>
             fsteps_nogrp
             · ftactic => rfl
             · ftactic => rfl

end LeanQbe.T.Examples.Kissat.Proofs.Walk
