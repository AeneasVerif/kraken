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
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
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

private structure WalkRunPostWL (F_cur : List (List Nat)) (h0 hW : FullHdr)
    (vs0 vsW : ArrVals) : Prop where
  hW_eq : hW =
    (((h0.set_oom hW.oom).set_wlen hW.wlen).set_wusable hW.wusable).set_num_binary
      hW.num_binary
  hcfg : h0.CfgEq hW
  hcv : hW.cur_vars = h0.cur_vars
  hmx : hW.max_vars = h0.max_vars
  hscr : hW.scratch_buf = h0.scratch_buf
  hscap : hW.scratch_cap = h0.scratch_cap
  hun0 : ∀ a, a ∉ walkRunArrs → vsW a = vs0 a
  hva : vsW.values = vs0.values
  hfl : vsW.flags = vs0.flags
  hlv : vsW.level = vs0.level
  hpt : vsW.phases_target = vs0.phases_target
  hmw : ModeWatchesInv F_cur hW.cur_vars.toNat hW.arena_len.toNat hW.wlen.toNat
    hW.dense_mode vsW.arena vsW.watch_vec vsW.watch_stk
  hlm : LitMarksClear hW.max_vars.toNat vsW.lit_mark
  hpm : ArenaPermEq h0.arena_len.toNat vs0.arena vsW.arena
  hnd : ArenaVarsNodup hW.arena_len.toNat vsW.arena
  hsrch : arenaLargeSrchOk (arenaClauseRefs vsW.arena hW.arena_len.toNat) vsW.arena
  hwat : DenseWatchLargeOk hW vsW
  har : ArenaClausesInv F_cur hW.cur_vars.toNat hW.arena_len.toNat vsW.arena
  hfu : hW.fuel.toNat ≤ h0.fuel.toNat

private theorem walk_run_hdr_fields {F_cur : List (List Nat)} {h0 hW hX : FullHdr}
    {vs0 vsW : ArrVals} (hpw : WalkRunPostWL F_cur h0 hW vs0 vsW)
    (heq : hX = (hW.set_fuel hX.fuel).set_walk_cnt_stat hX.walk_cnt_stat) :
    hX.scratch_buf = hW.scratch_buf ∧
    (hX.set_fuel (hX.fuel - 1#64)).cur_vars = h0.cur_vars ∧
    (hX.set_fuel (hX.fuel - 1#64)).max_vars = h0.max_vars ∧
    (hX.set_fuel (hX.fuel - 1#64)).walk_vals = hW.walk_vals ∧
    (hX.set_fuel (hX.fuel - 1#64)).walk_best = hW.walk_best ∧
    (hX.set_fuel (hX.fuel - 1#64)).wsort = hW.wsort := by
  have hs : hX.scratch_buf = hW.scratch_buf := by rw [heq]; cases hW; rfl
  have hc : (hX.set_fuel (hX.fuel - 1#64)).cur_vars = hW.cur_vars := by
    rw [heq]; cases hW; rfl
  have hm : (hX.set_fuel (hX.fuel - 1#64)).max_vars = hW.max_vars := by
    rw [heq]; cases hW; rfl
  have hwv : (hX.set_fuel (hX.fuel - 1#64)).walk_vals = hW.walk_vals := by
    rw [heq]; cases hW; rfl
  have hwb : (hX.set_fuel (hX.fuel - 1#64)).walk_best = hW.walk_best := by
    rw [heq]; cases hW; rfl
  have hws : (hX.set_fuel (hX.fuel - 1#64)).wsort = hW.wsort := by
    rw [heq]; cases hW; rfl
  exact ⟨hs, hc.trans hpw.hcv, hm.trans hpw.hmx, hwv, hwb, hws⟩

private theorem walk_run_post_wl_mk {F_cur : List (List Nat)} {h0 : FullHdr}
    {oom1 wlen1 wu1 nb1 oom2 wlen2 wu2 : BitVec 64} {vs0 vsR1 vsW : ArrVals}
    (hdm0 : h0.dense_mode = 0#64) (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hunR1 : ∀ a, a ∉ walkRoundtripArrs → vsR1 a = vs0 a)
    (hvaR1 : vsR1.values = vs0.values) (hlvR1 : vsR1.level = vs0.level)
    (hlmR1 : LitMarksClear h0.max_vars.toNat vsR1.lit_mark)
    (hunW : ∀ a, a ∉ walkWatchLargeArrs → vsW a = vsR1 a)
    (hvaW' : vsW.values = vsR1.values) (hlvW' : vsW.level = vsR1.level)
    (harW : ArenaClausesInv F_cur
      ((((h0.set_oom oom1).set_wlen wlen1).set_wusable wu1).set_num_binary nb1).cur_vars.toNat
      ((((h0.set_oom oom1).set_wlen wlen1).set_wusable wu1).set_num_binary nb1).arena_len.toNat
      vsW.arena)
    (hsrchW : arenaLargeSrchOk
      (arenaClauseRefs vsW.arena
        ((((h0.set_oom oom1).set_wlen wlen1).set_wusable wu1).set_num_binary nb1).arena_len.toNat)
      vsW.arena)
    (hwatW : WatchesInv F_cur
      ((((h0.set_oom oom1).set_wlen wlen1).set_wusable wu1).set_num_binary nb1).cur_vars.toNat
      ((((h0.set_oom oom1).set_wlen wlen1).set_wusable wu1).set_num_binary nb1).arena_len.toNat
      wlen2.toNat vsW.arena vsW.watch_vec vsW.watch_stk)
    (hwlW : DenseWatchLargeOk
      (((((h0.set_oom oom1).set_wlen wlen1).set_wusable wu1).set_num_binary nb1).set_oom
        oom2 |>.set_wlen wlen2 |>.set_wusable wu2) vsW)
    (hpmW : ArenaPermEq
      ((((h0.set_oom oom1).set_wlen wlen1).set_wusable wu1).set_num_binary nb1).arena_len.toNat
      vsR1.arena vsW.arena) :
    let hR1 := (((h0.set_oom oom1).set_wlen wlen1).set_wusable wu1).set_num_binary nb1
    WalkRunPostWL F_cur h0 (((hR1.set_oom oom2).set_wlen wlen2).set_wusable wu2) vs0 vsW := by
  let hR1 := (((h0.set_oom oom1).set_wlen wlen1).set_wusable wu1).set_num_binary nb1
  let hW := ((hR1.set_oom oom2).set_wlen wlen2).set_wusable wu2
  have hW_eq : hW = (((h0.set_oom hW.oom).set_wlen hW.wlen).set_wusable
      hW.wusable).set_num_binary hW.num_binary := by cases h0; rfl
  have hcfg : h0.CfgEq hW := by rw [hW_eq]; cases h0; rfl
  have hcv : hW.cur_vars = h0.cur_vars := by rw [hW_eq]; cases h0; rfl
  have hal : hW.arena_len = h0.arena_len := by rw [hW_eq]; cases h0; rfl
  have hwl : hW.wlen = wlen2 := by cases hR1; rfl
  have hdm : hW.dense_mode = 0#64 := by rw [hW_eq]; cases h0; exact hdm0
  have hmx : hW.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hscr : hW.scratch_buf = h0.scratch_buf := by rw [hW_eq]; cases h0; rfl
  have hscap : hW.scratch_cap = h0.scratch_cap := by rw [hW_eq]; cases h0; rfl
  have harR1 : vsR1.arena = vs0.arena := hunR1 .arena (by decide)
  have hpm : ArenaPermEq h0.arena_len.toNat vs0.arena vsW.arena := by
    rw [← harR1]; cases h0; exact hpmW
  exact
    { hW_eq := hW_eq, hcfg := hcfg, hcv := hcv, hmx := hmx, hscr := hscr, hscap := hscap
      hun0 := fun a ha =>
        (hunW a (fun h => ha (walkWatchLargeArrs_sub_walkRun h))).trans
          (hunR1 a (fun h => ha (walkRoundtripArrs_sub_walkRun h)))
      hva := hvaW'.trans hvaR1
      hfl := (hunW .flags (by decide)).trans (hunR1 .flags (by decide))
      hlv := hlvW'.trans hlvR1
      hpt := (hunW .phases_target (by decide)).trans (hunR1 .phases_target (by decide))
      hmw := by
        have hwatW' : WatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat wlen2.toNat
            vsW.arena vsW.watch_vec vsW.watch_stk := by cases h0; exact hwatW
        rw [hcv, hal, hwl, hdm]; simpa [ModeWatchesInv] using hwatW'
      hlm := by
        rw [hmx, show vsW.lit_mark = vsR1.lit_mark from hunW .lit_mark (by decide)]; exact hlmR1
      hpm := hpm
      hnd := by rw [hal]; exact walk_arenaVarsNodup_of_perm hpm hnd0
      hsrch := by rw [hal]; cases h0; exact hsrchW
      hwat := hwlW
      har := by rw [hcv, hal]; cases h0; exact harW
      hfu := by cases h0; exact Nat.le_refl _ }

private theorem walk_run_call_rt_wl_prep {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {args : Tup (Arg Val) [i64]} {k : Tup Val [] → Expr Val Cont rs}
    (hRt : Γ.Has "kissat_forward_dense_roundtrip" roundtripWalkRunSpec)
    {hp : BitVec 64} {h0 : FullHdr} {F_cur : List (List Nat)} {vs0 : ArrVals}
    {R : Mem 64 → Prop} (hargs : vals args = (hp, ()))
    (hb : WalkHdrBounds h0) (hlen : ArrLensOk h0 walkRunArrs vs0)
    (hdm : h0.dense_mode = 0#64)
    (har : ArenaClausesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat vs0.arena)
    (hmw : ModeWatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
      h0.dense_mode vs0.arena vs0.watch_vec vs0.watch_stk)
    (hlm : LitMarksClear h0.max_vars.toNat vs0.lit_mark) (hm : WalkRunMem h0 hp vs0 R m)
    (hk : ∀ (oom1 wlen1 wu1 nb1 : BitVec 64) (hR1 : FullHdr) (vsR1 : ArrVals) (mR1 : Mem 64),
      hR1 = (((h0.set_oom oom1).set_wlen wlen1).set_wusable wu1).set_num_binary nb1 →
      WalkHdrBounds hR1 → ArrLensOk hR1 walkRunArrs vsR1 →
      (∀ a, a ∉ walkRoundtripArrs → vsR1 a = vs0 a) →
      vsR1.values = vs0.values → vsR1.level = vs0.level →
      LitMarksClear h0.max_vars.toNat vsR1.lit_mark →
      hR1.dense_mode = 0#64 →
      ArenaClausesInv F_cur hR1.cur_vars.toNat hR1.arena_len.toNat vsR1.arena →
      WatchesInv F_cur hR1.cur_vars.toNat hR1.arena_len.toNat hR1.wlen.toNat
        vsR1.arena vsR1.watch_vec vsR1.watch_stk →
      (∀ l < 2 * hR1.cur_vars.toNat,
        Spec.Arena.arenaWatchLargePairs vsR1.watch_stk (watchOff vsR1.watch_vec l)
          (watchSize vsR1.watch_vec l) = []) →
      WalkRunMem hR1 hp vsR1 R mR1 → wp Γ Q X (k ()) mR1) :
    wp Γ Q X (.call "kissat_forward_dense_roundtrip" args k) m := by
  refine walk_run_call_roundtrip hRt hargs hb hlen hmw hlm hm
    fun oom1 wlen1 wu1 nb1 vsR1 mR1 hbdR1 hlenR1 hunR1 hvaR1 hlvR1 hlmR1 hmwR1 hnilR1 hmR1 => ?_
  let hR1 := (((h0.set_oom oom1).set_wlen wlen1).set_wusable wu1).set_num_binary nb1
  have harR1_eq : vsR1.arena = vs0.arena := hunR1 .arena (by decide)
  have hcv : hR1.cur_vars = h0.cur_vars := by cases h0; rfl
  have hal : hR1.arena_len = h0.arena_len := by cases h0; rfl
  have hwl : hR1.wlen = wlen1 := by cases h0; rfl
  have hdm' : hR1.dense_mode = 0#64 := by cases h0; exact hdm
  exact hk oom1 wlen1 wu1 nb1 hR1 vsR1 mR1 rfl hbdR1 hlenR1 hunR1 hvaR1 hlvR1 hlmR1 hdm'
    (by rw [hcv, hal, harR1_eq]; exact har)
    (by rw [hcv, hal, hwl, harR1_eq]; simpa [ModeWatchesInv, hdm] using hmwR1)
    (by rw [hcv]; exact hnilR1) hmR1

private theorem walk_run_call_wl_pack {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {args : Tup (Arg Val) [i64]} {k : Tup Val [] → Expr Val Cont rs}
    (hWl : Γ.Has "kissat_watch_large_clauses" watchLargeWalkRunSpec)
    {hp oom1 wlen1 wu1 nb1 : BitVec 64} {h0 hR1 : FullHdr} {F_cur : List (List Nat)}
    {vs0 vsR1 : ArrVals} {R : Mem 64 → Prop} (hargs : vals args = (hp, ()))
    (hR1_eq : hR1 = (((h0.set_oom oom1).set_wlen wlen1).set_wusable wu1).set_num_binary nb1)
    (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hsrch0 : arenaLargeSrchOk (arenaClauseRefs vs0.arena h0.arena_len.toNat) vs0.arena)
    (hdm0 : h0.dense_mode = 0#64)
    (hunR1 : ∀ a, a ∉ walkRoundtripArrs → vsR1 a = vs0 a)
    (hvaR1 : vsR1.values = vs0.values) (hlvR1 : vsR1.level = vs0.level)
    (hlmR1 : LitMarksClear h0.max_vars.toNat vsR1.lit_mark)
    (hb : WalkHdrBounds hR1) (hlen : ArrLensOk hR1 walkRunArrs vsR1)
    (hdm : hR1.dense_mode = 0#64)
    (har : ArenaClausesInv F_cur hR1.cur_vars.toNat hR1.arena_len.toNat vsR1.arena)
    (hwat : WatchesInv F_cur hR1.cur_vars.toNat hR1.arena_len.toNat hR1.wlen.toNat
      vsR1.arena vsR1.watch_vec vsR1.watch_stk)
    (hnil : ∀ l < 2 * hR1.cur_vars.toNat,
      Spec.Arena.arenaWatchLargePairs vsR1.watch_stk (watchOff vsR1.watch_vec l)
        (watchSize vsR1.watch_vec l) = [])
    (hm : WalkRunMem hR1 hp vsR1 R m)
    (hk : ∀ (hW : FullHdr) (vsW : ArrVals) (mW : Mem 64),
      WalkHdrBounds hW → ArrLensOk hW walkRunArrs vsW →
      WalkRunPostWL F_cur h0 hW vs0 vsW → WalkRunMem hW hp vsW R mW → wp Γ Q X (k ()) mW) :
    wp Γ Q X (.call "kissat_watch_large_clauses" args k) m := by
  subst hR1_eq
  have har_eq : vsR1.arena = vs0.arena := hunR1 .arena (by decide)
  have hal_eq : ((((h0.set_oom oom1).set_wlen wlen1).set_wusable
      wu1).set_num_binary nb1).arena_len = h0.arena_len := by cases h0; rfl
  refine walk_run_call_watch_large hWl hargs hb hlen hdm har
    (by rw [hal_eq, har_eq]; exact hnd0) (by rw [hal_eq, har_eq]; exact hsrch0)
    hwat hnil hm
    fun oom2 wlen2 wu2 vsW mW hbdW hlenW hunW hvaW' hlvW' harW hsrchW hwatW hwlW hpmW hmW => ?_
  exact hk _ vsW mW hbdW hlenW
    (walk_run_post_wl_mk hdm0 hnd0 hunR1 hvaR1 hlvR1 hlmR1 hunW hvaW' hlvW' harW
      hsrchW hwatW hwlW hpmW) hmW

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

private theorem walk_run_early_ret {F_cur : List (List Nat)} {h0 hW : FullHdr}
    {hp : BitVec 64} {vs0 vsW vsE : ArrVals} {R : Mem 64 → Prop}
    {Q : Tup Val [] → Mem 64 → Prop} {m' : Mem 64}
    (hW_eq : hW =
      (((h0.set_oom hW.oom).set_wlen hW.wlen).set_wusable hW.wusable).set_num_binary
        hW.num_binary)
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
    (hlE : ArrLensOk hW walkRunArrs vsE)
    (hsubE : ∀ a, a ∉ [.walk_vals, .walk_best, .tarjan_reach, .scratch_buf] → vsE a = vsW a)
    (hm : WalkRunMem (hW.set_walk_cnt_stat (hW.walk_cnt_stat + 1#64)) hp vsE R m')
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
  let hSpec := walkRunHdr h0 hW.oom hW.wlen hW.wusable hW.num_binary
    hW.fuel (hW.walk_cnt_stat + 1#64)
  have hSpec_eq : hW.set_walk_cnt_stat (hW.walk_cnt_stat + 1#64) = hSpec := by
    dsimp only [hSpec, walkRunHdr]; rw [hW_eq]; cases h0; rfl
  have hm' : WalkRunMem hSpec hp vsE R m' := by rwa [← hSpec_eq]
  have hcfg : hW.CfgEq hSpec := by rw [← hSpec_eq]; cases hW; rfl
  have hcv : hSpec.cur_vars = hW.cur_vars := by rw [← hSpec_eq]; cases hW; rfl
  have hal : hSpec.arena_len = hW.arena_len := by rw [← hSpec_eq]; cases hW; rfl
  have hwl : hSpec.wlen = hW.wlen := by rw [← hSpec_eq]; cases hW; rfl
  have hdm : hSpec.dense_mode = hW.dense_mode := by rw [← hSpec_eq]; cases hW; rfl
  have hoom : hSpec.oom = hW.oom := by rw [← hSpec_eq]; cases hW; rfl
  have hte : hSpec.trail_end = hW.trail_end := by rw [← hSpec_eq]; cases hW; rfl
  have hpr : hSpec.propagated = hW.propagated := by rw [← hSpec_eq]; cases hW; rfl
  have hmx : hSpec.max_vars = hW.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have har : vsE.arena = vsW.arena := hsubE .arena (by decide)
  have hwv : vsE.watch_vec = vsW.watch_vec := hsubE .watch_vec (by decide)
  have hws : vsE.watch_stk = vsW.watch_stk := hsubE .watch_stk (by decide)
  have hlm : vsE.lit_mark = vsW.lit_mark := hsubE .lit_mark (by decide)
  refine hQ hW.oom hW.wlen hW.wusable hW.num_binary hW.fuel (hW.walk_cnt_stat + 1#64) vsE m'
    (walkHdrBounds_of_cfgEq hcfg hbW hcv hal hwl hte hpr)
    (Proofs.Dense.arrLensOk_congr_hdr hcfg hlE)
    (fun a ha => (hsubE a (fun h1 => by
      rcases (by simpa using h1 : a = .walk_vals ∨ a = .walk_best ∨
        a = .tarjan_reach ∨ a = .scratch_buf) with rfl | rfl | rfl | rfl <;>
        exact ha (by decide))).trans (hunW a ha))
    ((hsubE .values (by decide)).trans hvaW)
    ((hsubE .flags (by decide)).trans hflW)
    ((hsubE .level (by decide)).trans hlvW)
    ((hsubE .phases_target (by decide)).trans hptW)
    (by rw [hcv, hal, har]; exact hcW)
    (by rw [hcv, hal, hwl, hdm, har, hwv, hws]; exact hwW)
    (by rw [hmx, hlm]; exact hlmW)
    (by rw [hal, har]; exact hndW)
    (by rw [har]; exact hpmW)
    (by change hW.fuel.toNat ≤ h0.fuel.toNat; exact hfuW)
    (by rw [hal, har]; exact hsrchW)
    (Proofs.Dense.denseWatchLargeOk_congr hwatW hdm hcv hal hoom har hwv hws)
    hm'

private theorem walk_run_ret0 {F_cur : List (List Nat)} {h0 : FullHdr} {hp : BitVec 64}
    {vs0 : ArrVals} {R : Mem 64 → Prop} {Q : Tup Val [] → Mem 64 → Prop} {m : Mem 64}
    (hbd0 : WalkHdrBounds h0) (hlen0 : ArrLensOk h0 walkRunArrs vs0)
    (har0 : ArenaClausesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat vs0.arena)
    (hmw0 : ModeWatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
      h0.dense_mode vs0.arena vs0.watch_vec vs0.watch_stk)
    (hlm0 : LitMarksClear h0.max_vars.toNat vs0.lit_mark)
    (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hsrch0 : arenaLargeSrchOk (arenaClauseRefs vs0.arena h0.arena_len.toNat) vs0.arena)
    (hwat0 : DenseWatchLargeOk h0 vs0)
    (hm0 : (Eq (h0.At hp) ⋆ ArrSet h0 walkRunArrs vs0 ⋆ R) m)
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
    Q () m := by
  have heq0 : h0 = walkRunHdr h0 h0.oom h0.wlen h0.wusable h0.num_binary h0.fuel
      h0.walk_cnt_stat := by cases h0; rfl
  rw [heq0] at hm0
  exact hQ h0.oom h0.wlen h0.wusable h0.num_binary h0.fuel h0.walk_cnt_stat vs0 m
    (by rw [← heq0]; exact hbd0) (by rw [← heq0]; exact hlen0) (fun _ _ => rfl)
    rfl rfl rfl rfl (by rw [← heq0]; exact har0) (by rw [← heq0]; exact hmw0)
    (by rw [← heq0]; exact hlm0) (by rw [← heq0]; exact hnd0)
    ⟨rfl, fun _ _ => ⟨rfl, rfl, List.Perm.refl _⟩⟩ (Nat.le_refl _)
    (by rw [← heq0]; exact hsrch0) (by rw [← heq0]; exact hwat0) hm0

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

private theorem walk_run_sub2_trans {vsW vs1 vs2 : ArrVals}
    (h1 : ∀ a, a ∉ [.walk_vals, .walk_best, .tarjan_reach] → vs1 a = vsW a)
    (h2 : ∀ a, a ∉ [.scratch_buf] → vs2 a = vs1 a) :
    ∀ a, a ∉ [.walk_vals, .walk_best, .tarjan_reach, .scratch_buf] → vs2 a = vsW a := fun a ha =>
  (h2 a (fun h => ha (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; decide))).trans
  (h1 a (fun h => ha (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide)))

private theorem walk_run_sub3_trans {vsW vs2 vs3 : ArrVals}
    (h2 : ∀ a, a ∉ [.walk_vals, .walk_best, .tarjan_reach, .scratch_buf] → vs2 a = vsW a)
    (h3 : ∀ a, a ∉ [.scratch_buf] → vs3 a = vs2 a) :
    ∀ a, a ∉ [.walk_vals, .walk_best, .tarjan_reach, .scratch_buf] → vs3 a = vsW a := fun a ha =>
  (h3 a (fun h => ha (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; decide))).trans (h2 a ha)

private theorem walk_run_keep4_trans {vsW vs3 vs4 : ArrVals}
    (h3 : ∀ a, a ∉ [.walk_vals, .walk_best, .tarjan_reach, .scratch_buf] → vs3 a = vsW a)
    (h4 : ∀ a, a ∉ [.wsort, .tarjan_mark, .tarjan_reach, .scratch_buf] → vs4 a = vs3 a) :
    ∀ a, a ∉ [.walk_vals, .walk_best, .wsort, .tarjan_mark, .tarjan_reach, .scratch_buf] →
      vs4 a = vsW a := fun a ha =>
  (h4 a (fun h => ha (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide))).trans
  (h3 a (fun h => ha (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide)))

private theorem walk_run_init_inv_from_conn {F_cur : List (List Nat)} {h0 hW : FullHdr}
    {vs0 vsW vs4 : ArrVals}
    (hbW : WalkHdrBounds hW) (hunW0 : ∀ a, a ∉ walkRunArrs → vsW a = vs0 a)
    (hvaW : vsW.values = vs0.values) (hflW : vsW.flags = vs0.flags)
    (hlvW : vsW.level = vs0.level) (hptW : vsW.phases_target = vs0.phases_target)
    (harW : ArenaClausesInv F_cur hW.cur_vars.toNat hW.arena_len.toNat vsW.arena)
    (hmwW : ModeWatchesInv F_cur hW.cur_vars.toNat hW.arena_len.toNat hW.wlen.toNat
      hW.dense_mode vsW.arena vsW.watch_vec vsW.watch_stk)
    (hlmW : LitMarksClear hW.max_vars.toNat vsW.lit_mark)
    (hndW : ArenaVarsNodup hW.arena_len.toNat vsW.arena)
    (hsrchW : arenaLargeSrchOk (arenaClauseRefs vsW.arena hW.arena_len.toNat) vsW.arena)
    (hwatW : DenseWatchLargeOk hW vsW)
    (hpmW : ArenaPermEq h0.arena_len.toNat vs0.arena vsW.arena)
    (hfuW : hW.fuel.toNat ≤ h0.fuel.toNat)
    (hlen4 : ArrLensOk hW walkRunArrs vs4) (hexps4 : WalkTblExpsOk vs4.scratch_buf)
    (hkeep4 : ∀ a, a ∉ [.walk_vals, .walk_best, .wsort, .tarjan_mark,
      .tarjan_reach, .scratch_buf] → vs4 a = vsW a) :
    WalkRunInv F_cur h0 hW hW vs0 vs4 vs4 := by
  have hun40 : ∀ a, a ∉ walkRunArrs → vs4 a = vs0 a := fun a ha =>
    (hkeep4 a (fun h => ha (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))).trans (hunW0 a ha)
  have har4 : vs4.arena = vsW.arena := hkeep4 .arena (by decide)
  have hwv4 : vs4.watch_vec = vsW.watch_vec := hkeep4 .watch_vec (by decide)
  have hws4 : vs4.watch_stk = vsW.watch_stk := hkeep4 .watch_stk (by decide)
  have hlm4 : vs4.lit_mark = vsW.lit_mark := hkeep4 .lit_mark (by decide)
  exact walkRunInv_of_init (vsW := vs4) hbW hlen4 hun40
    ((hkeep4 .values (by decide)).trans hvaW) ((hkeep4 .flags (by decide)).trans hflW)
    ((hkeep4 .level (by decide)).trans hlvW) ((hkeep4 .phases_target (by decide)).trans hptW)
    (by rw [har4]; exact harW) (by rw [har4, hwv4, hws4]; exact hmwW)
    (by rw [hlm4]; exact hlmW) (by rw [har4]; exact hndW)
    (by rw [har4]; exact hsrchW)
    (Proofs.Dense.denseWatchLargeOk_congr hwatW rfl rfl rfl rfl har4 hwv4 hws4)
    (by rw [har4]; exact hpmW)
    hfuW rfl hlen4 hexps4 (fun _ _ => rfl)

private theorem walk_run_scr_idx_lt {hW hX : FullHdr} {vsX : ArrVals}
    {rcol uc fl : BitVec 64}
    (hdr : hX = (hW.set_fuel hX.fuel).set_walk_cnt_stat hX.walk_cnt_stat)
    (hlen : ArrLensOk hX walkRunArrs vsX)
    (huc_pos : 0 < uc.toNat) (huc_le : uc.toNat ≤ (rcol >>> 32).toNat)
    (hcap5 : 2200 + 5 * (rcol >>> 32).toNat ≤ hW.scratch_cap.toNat) :
    2200 + 4 * (rcol >>> 32).toNat + ((fl + 1#64) % uc).toNat < vsX.scratch_buf.length ∧
    2200 + 4 * (rcol.toNat / 2 ^ 32) + (fl + 1#64).toNat % uc.toNat < vsX.scratch_buf.length := by
  have hlen_s := hlen .scratch_buf (by decide)
  have hsc_eq : hX.scratch_cap = hW.scratch_cap := by rw [hdr]; cases hW; rfl
  have hr : (rcol >>> 32).toNat = rcol.toNat / 2 ^ 32 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hmod_eq : ((fl + 1#64) % uc).toNat = (fl + 1#64).toNat % uc.toNat := BitVec.toNat_umod
  have hmod : ((fl + 1#64) % uc).toNat < uc.toNat := by
    rw [hmod_eq]; exact Nat.mod_lt _ huc_pos
  change _ < (vsX .scratch_buf).length ∧ _ < (vsX .scratch_buf).length
  rw [hlen_s, show expectedArrLen hX .scratch_buf = hX.scratch_cap.toNat from rfl, hsc_eq]
  omega

private theorem walk_run_hdr_upd_mem {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq ((h.set_walk_cnt_stat (h.walk_cnt_stat + 1#64)).At hp) ⋆
      (ArrSet h walkRunArrs vs ⋆ R)) m) :
    WalkRunMem (h.set_walk_cnt_stat (h.walk_cnt_stat + 1#64)) hp vs R m := by
  have hc : h.CfgEq (h.set_walk_cnt_stat (h.walk_cnt_stat + 1#64)) := by cases h; rfl
  unfold WalkRunMem
  rw [← ArrSet.congr_hdr hc]
  simpa only [sep_assoc] using hm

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
    wp Γ Q X
      (Expr.let_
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
         (Expr.jump Jdone (Arg.imm 0, Arg.imm 0, Arg.imm true, ()))) mL := by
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
             rw [hcv1, BitVec.toNat_setWidth]; exact hc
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
    wp Γ Q X
      (Expr.jnz (Arg.var tok)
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
        (Expr.jump J (Arg.var tl, Arg.var bp, Arg.var tok, ()))) mF := by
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

public theorem kissat_walk_run_wp (Γ : Env)
    (hRt : Γ.Has "kissat_forward_dense_roundtrip" roundtripWalkRunSpec)
    (hWl : Γ.Has "kissat_watch_large_clauses" watchLargeWalkRunSpec)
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
    ⟨h0, F_cur, vs0, R, hbd0, hlen0, hdm0, har0, hmw0, hlm0, hnd0, hsrch0, hwat0, hm0, hQ⟩
  have hmx0 := hbd0.dense.max_vars_lt; unfold dimacsBound at hmx0
  have hcv_le0 := hbd0.dense.cur_vars_le
  have hret0 := walk_run_ret0 hbd0 hlen0 har0 hmw0 hlm0 hnd0 hsrch0 hwat0 hm0 hQ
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
    dsimp only [Prod.fst]
    refine walk_run_call_rt_wl_prep (hp := hp) hRt rfl hbd0 hlen0 hdm0 har0 hmw0 hlm0 hm0
      fun oom1 wlen1 wu1 nb1 hR1 vsR1 mR1 hR1_eq hbdR1 hlenR1 hunR1 hvaR1 hlvR1 hlmR1 hdmR1
        harR1 hwatR1 hnilR1 hmR1 => ?_
    sym =>
     fsteps_nogrp; ftactic =>
     refine walk_run_call_wl_pack (hp := hp) hWl rfl hR1_eq hnd0 hsrch0 hdm0 hunR1 hvaR1
       hlvR1 hlmR1 hbdR1 hlenR1 hdmR1 harR1 hwatR1 hnilR1 hmR1
       fun hW vsW mW hbdW hlenW hpw hmW => ?_
     sym =>
      fsteps_nogrp; ftactic =>
      refine walk_run_call_init_vals (hp := hp) hInit rfl hbdW hlenW hmW
        fun vs1 m1 hlen1 hun1 hm1 => ?_
      sym =>
       fsteps_nogrp; ftactic =>
       refine walk_run_call_collect (hp := hp) hCol rfl hbdW hlen1 hm1
         fun rcol vs2 m2 hlen2 hun2 hm2 => ?_
       have hsub2 := walk_run_sub2_trans hun1 hun2
       sym =>
        fsteps_nogrp; ftactic =>
        refine wp_join_group (ts := [])
          (fun _ mE => ∃ vsE, ArrLensOk hW walkRunArrs vsE ∧
            (∀ a, a ∉ [.walk_vals, .walk_best, .tarjan_reach, .scratch_buf] → vsE a = vsW a) ∧
            WalkRunMem hW hp vsE R mE) ?_ ?_
        · intro _ ⟨⟩ mE ⟨vsE, hlE, hsubE, hmE⟩; simp only [Blocks.get]
          sym =>
           fsteps_nogrp; ftactic =>
           rename_i hm_upd
           exact walk_run_early_ret hpw.hW_eq hbdW hlenW hpw.hun0 hpw.hva hpw.hfl hpw.hlv hpw.hpt
             hpw.har hpw.hmw hpw.hlm hpw.hnd hpw.hsrch hpw.hwat hpw.hpm hpw.hfu hlE hsubE
             (walk_run_hdr_upd_mem hm_upd) hQ
        · intro _ _
          sym =>
           fsteps_nogrp
           · ftactic => exact ⟨vs2, hlen2, hsub2, hm2⟩
           · ftactic => exact ⟨vs2, hlen2, hsub2, hm2⟩
           · ftactic => exact ⟨vs2, hlen2, hsub2, hm2⟩
           · ftactic =>
             let ncl := rcol >>> 32
             have hncl_lt : ncl.toNat < 2 ^ 32 := bv64_rshift32_lt
             have hcap5 : 2200 + 5 * ncl.toNat ≤ hW.scratch_cap.toNat := by
               rw [hpw.hscap]; simp only [ncl, BitVec.toNat_ushiftRight]; omega
             dsimp only [Prod.fst]
             refine walk_run_call_fit_cbval (hp := hp) hCb rfl hbdW hlen2 hm2
               fun rcb vs3 m3 hlen3 hexps3 hun3 hm3 => ?_
             have hsub3 := walk_run_sub3_trans hsub2 hun3
             sym =>
              fsteps_nogrp
              · ftactic => exact ⟨vs3, hlen3, hsub3, hm3⟩
              · ftactic =>
                have hrcb_ne : rcb ≠ 0#64 := by assumption
                refine walk_run_call_connect (hp := hp) hConn rfl hbdW hlen3 (hexps3 hrcb_ne) hm3
                  fun init_u vs4 m4 _ hlen4 hexps4 hun4 hm4 => ?_
                have hkeep4 := walk_run_keep4_trans hsub3 hun4
                sym =>
                 fsteps_nogrp; ftactic =>
                 dsimp only [Prod.fst]
                 refine walk_run_call_effort (hp := hp) hEff rfl hm4 fun step_lim m5 hm5 => ?_
                 sym =>
                  fsteps_nogrp; ftactic =>
                  have hm5L := walk_run_enter_loop hm5
                  have inv0 := walk_run_init_inv_from_conn hbdW hpw.hun0 hpw.hva hpw.hfl hpw.hlv
                    hpw.hpt hpw.har hpw.hmw hpw.hlm hpw.hnd hpw.hsrch hpw.hwat
                    hpw.hpm hpw.hfu hlen4 hexps4 hkeep4
                  have hwcap := bv64_shr2_add1_le hcv_pos hcv_le0 hmx0
                  have hmx_lt0 := hbd0.dense.max_vars_lt
                  clear hRt hWl hInit hCol hCb hConn hEff hret0 hbd0 hlen0 hdm0 har0 hmw0 hlm0
                    hnd0 hsrch0 hwat0 hm0 hR1_eq hbdR1 hlenR1 hunR1 hvaR1 hlvR1 hlmR1 hdmR1 harR1
                    hwatR1 hnilR1 hmR1 hbdW hlenW hmW hlen1 hun1 hm1 hlen2 hun2 hm2 hsub2 hncl_lt
                    hrcb_ne hlen3 hexps3 hun3 hm3 hsub3 hlen4 hexps4 hun4 hm4 hkeep4 hm5
                  let limit : BitVec 64 := (h0.cur_vars >>> BitVec.signExtend 64 2#32) + 1#64
                  have hlim_pos := walk_run_limit_pos hcv_le0 hmx_lt0
                  let InvL : WalkLoopSt → Mem 64 → Prop := fun st mL =>
                    st.tl.toNat ≤ limit.toNat ∧ (st.tok = true → st.bp.toNat ≤ st.tl.toNat) ∧
                    (∀ a, a ∉ walkRunLoopArrs → st.vsX a = vs4 a) ∧
                    WalkRunInv F_cur h0 hW st.hX vs0 vs4 st.vsX ∧
                    WalkRunLoopMem st.hX hp vs4 st.vsX R mL
                  refine wp_while_break_state (β := WalkLoopSt) (α := WalkLoopSt)
                    WalkLoopSt.proj InvL WalkLoopSt.proj (fun st => st.hX.fuel.toNat) InvL ?_ ?_ ?_
                  · intro _ st mX ⟨_, _, hun4X, invX, hmX⟩
                    simp only [Blocks.get, WalkLoopSt.proj]
                    have hmX0 := walk_run_exit_loop (FullHdr.CfgEq.refl st.hX) hun4X hmX
                    refine wp_join_state0 (α := ArrVals)
                      (fun vsS mS => WalkRunInv F_cur h0 hW st.hX vs0 vs4 vsS ∧
                        WalkRunMem st.hX hp vsS R mS) ?_ ?_
                    · intro _ vsS mS ⟨invS, hmS⟩; simp only [Blocks.get]
                      sym =>
                       fsteps_nogrp; ftactic =>
                       rename_i hm_s
                       exact walkRunInv_apply_ret hpw.hW_eq invS (walk_run_hdr_upd_mem hm_s) hQ
                    · intro _ hJ
                      sym =>
                       fsteps_nogrp
                       · ftactic =>
                         dsimp only [Prod.fst]
                         refine walk_run_call_save_min (hp := hp) hSave rfl invX.bounds invX.lens
                           hmX0 fun vsS mS hlenS hunS hmS => ?_
                         sym =>
                          fsteps_nogrp; ftactic =>
                          exact hJ vsS mS ⟨walk_run_inv_save invX hlenS hunS, hmS⟩
                       · ftactic => exact hJ st.vsX mX ⟨invX, hmX0⟩
                  · intro B L ⟨hX, vsX, uc, tl, bp, bu, tok, fl, ws⟩ mL hB hL
                      ⟨htl_le, hbp_le, hunX, invX, hmX⟩
                    dsimp only at htl_le hbp_le hunX invX hmX
                    simp only [Blocks.get]
                    sym =>
                     fsteps_nogrp
                     · ftactic =>
                       have huc_pos : 0 < uc.toNat := by bv_omega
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
                       obtain ⟨_hidx_scr1, _hidx_scr2⟩ := walk_run_scr_idx_lt (rcol := rcol)
                         (fl := fl) invX.hdr_eq invX.lens huc_pos huc_le hcap5
                       have _hscr_bd : vsX.scratch_buf.length < 2 ^ 28 := by
                         change (vsX .scratch_buf).length < _
                         rw [invX.lens .scratch_buf (by decide)]; exact invX.bounds.scratch_cap_lt
                       have ⟨hscrX, hcv1, hmx1, hwv1, hwb1, hwso1⟩ :=
                         walk_run_hdr_fields hpw invX.hdr_eq
                       change hX1.cur_vars = h0.cur_vars at hcv1
                       change hX1.max_vars = h0.max_vars at hmx1
                       rename_i hm_pre
                       rw [hscrX] at hm_pre
                       dsimp only [Prod.fst]
                       sym =>
                        fsteps_nogrp
                        · ftactic =>
                          rw [← hscrX] at hm_pre
                          exact cont_of_eq (proj := WalkLoopSt.proj)
                            ⟨hX1, vsX, uc, tl, bp, bu, tok, fl + 1#64 + 1#64, ws⟩ rfl
                            (hB _ _ ⟨htl_le, hbp_le, hunX, inv1, walk_run_loop_mem_set_fuel hm_pre⟩)
                        · ftactic =>
                          rename_i cl_id _
                          rw [← hscrX] at hm_pre
                          have hm1L' : WalkRunLoopMem hX1 hp vs4 vsX R _ :=
                            walk_run_loop_mem_set_fuel hm_pre
                          have hcfg1 := FullHdr.CfgEq.refl hX1
                          refine walk_run_call_pick (hp := hp) hPick rfl hcfg1 inv1.bounds inv1.lens
                            inv1.exps hunX hm1L' fun rpk vsP mP hlenP hexpP hunP hunP4 hmP => ?_
                          have invP := walk_run_inv_pick inv1 hlenP hexpP hunP
                          sym =>
                           fsteps_nogrp
                           · ftactic =>
                             exact cont_of_eq (proj := WalkLoopSt.proj)
                               ⟨hX1, vsP, uc, tl, bp, bu, tok, fl + 1#64 + 1#64,
                                 ws + (rpk >>> 32#64)⟩ rfl
                               (hL _ mP (by change (hX.fuel - 1#64).toNat < hX.fuel.toNat; omega)
                                 ⟨htl_le, hbp_le, hunP4, invP, hmP⟩)
                           · ftactic =>
                             dsimp only [Prod.fst]
                             refine walk_run_call_flip (hp := hp) hFlip rfl hcfg1 invP.bounds
                               invP.lens invP.exps hunP4 hmP
                               fun rflp vsF mF _ hlenF hexpF hunF hunF4 hmF => ?_
                             have invF := walk_run_inv_flip invP hlenF hexpF hunF
                             sym =>
                              fsteps_nogrp; ftactic =>
                              refine wp_join_group (ts := [i64, i64, .bool])
                               (fun q1 m1 => WalkTlInv F_cur h0 hW hX1 vs0 vs4 limit hp R
                                 q1.fst q1.snd.fst q1.snd.snd.fst m1) ?_ ?_
                              · intro _ ⟨tl1, bp1, tok1, ⟨⟩⟩ m1 ⟨htl1, hbp1, vs1, hun1, invG, hm1⟩
                                simp only [Blocks.get]
                                refine wp_join_group (ts := [i64, i64, i64, .bool])
                                  (fun q2 m2 => WalkTlInv F_cur h0 hW hX1 vs0 vs4 limit hp R
                                    q2.fst q2.snd.fst q2.snd.snd.snd.fst m2) ?_ ?_
                                · intro _ ⟨tl2, bp2, bu2, tok2, ⟨⟩⟩ m2
                                    ⟨htl2, hbp2, vs2, hun2, invJ, hmJ⟩
                                  simp only [Blocks.get]
                                  sym =>
                                   fsteps_nogrp; ftactic =>
                                   exact cont_of_eq (proj := WalkLoopSt.proj)
                                     ⟨hX1, vs2, rflp &&& 0xFFFFFFFF#64, tl2, bp2, bu2, tok2,
                                       fl + 1#64 + 1#64,
                                       ws + (rpk >>> 32#64) + (rflp >>> 32#64)⟩ rfl
                                     (hL _ m2
                                       (by change (hX.fuel - 1#64).toNat < hX.fuel.toNat; omega)
                                       ⟨htl2, hbp2, hun2, invJ, hmJ⟩)
                                · intro _ _
                                  sym =>
                                   fsteps_nogrp
                                   · ftactic =>
                                     refine wp_join_group (ts := [i64, i64, .bool])
                                       (fun q3 m3 => WalkTlInv F_cur h0 hW hX1 vs0 vs4 limit hp R
                                         q3.fst q3.snd.fst q3.snd.snd.fst m3) ?_ ?_
                                     · intro _ ⟨tl3, bp3, tok3, ⟨⟩⟩ m3
                                         ⟨htl3, hbp3, vs3, hun3, invK, hmK⟩
                                       simp only [Blocks.get]
                                       sym =>
                                        fsteps_nogrp; ftactic =>
                                        exact ⟨htl3, hbp3, vs3, hun3, invK, hmK⟩
                                     · intro _ hJ3
                                       sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                          exact ⟨htl1, fun _ => Nat.le_refl _, vs1, hun1, invG, hm1⟩
                                        · ftactic =>
                                          refine wp_while_state1 (α := WalkKSt) WalkKSt.k
                                            (fun st => hX1.cur_vars.toNat - st.k.toNat)
                                            (WalkKInv F_cur h0 hW hX1 vs0 vs4 hp R
                                              hX1.cur_vars.toNat) ?_ ?_
                                          · intro _ hJK
                                            sym =>
                                             fsteps_nogrp; ftactic =>
                                             exact hJK ⟨0#64, vs1⟩ _
                                               ⟨Nat.zero_le _, hun1, invG, hm1⟩
                                          · intro _ ⟨k, vsL⟩ mL ⟨hk_le, hunL, invL, hmL⟩ ihK
                                            simp only [Blocks.get]
                                            exact walk_run_rebuild_best_body_wp
                                              hcv1 hmx1 hwv1 hwb1 hcv_le0
                                              hmx_lt0 hk_le hunL invL hmL ihK
                                              (hJ3 _ _
                                                ⟨Nat.zero_le _, fun _ => Nat.le_refl _,
                                                vsL, hunL, invL, hmL⟩)
                                   · ftactic => exact ⟨htl1, hbp1, vs1, hun1, invG, hm1⟩
                              · intro _ hJtl
                                exact walk_run_if_trail_ok_wp hcv1 hmx1 hwb1 hwso1
                                  hcv_le0 hmx_lt0
                                  (show (limit.toNat ≤ 2 * h0.max_vars.toNat) from by
                                    simpa only [limit, BitVec.ofNat_toNat,
                                      BitVec.setWidth_eq] using hwcap)
                                  htl_le hbp_le hunF4 invF hmF hJtl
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
                       ⟨hW, vs4, init_u, 0#64, 0#64, init_u, true, 0#64, 0#64⟩ rfl
                       (hL _ m5 ⟨Nat.zero_le _, fun _ => Nat.le_refl _, fun _ _ => rfl, inv0, hm5L⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Walk
