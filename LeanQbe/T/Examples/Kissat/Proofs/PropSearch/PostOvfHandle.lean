/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.Base
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_delayed_watches
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_propagate_watch_overflow
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.WatchFlushHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.WitnessHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerBin
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerLargeHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerLoop
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.PostOvfFlushHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.ControlComb

/-!
# Overflow Handler & Rebase WP Proofs (`Proofs.PropSearch.PostOvfHandle`)

Full FrameCalc WP verification of `J5`..`J7` / `J3` inside `postOvfFlushExpr`:
1. `ovf_call_flush_wp` (`J5` delayed flush call or skip)
2. `ovf_call_push_wp` (`J6` watch-overflow push call or OOM short-circuit)
3. `ovfRebaseStepExpr_wp` (`J7` rebase + arena swap or OOM watch push-back)
4. `ovfFlushHandleExpr_wp` (`J3` full overflow handler).

Zero `Proof.*` imports (`R3`), zero `Src.*` imports, zero hub imports (`R9`), zero
`public section` (`R2`), `framecalc.check = true` (`R7`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.PropSearch

open Std.ExtHashMap
open Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 1. Pure Composition, Frame & State Invariants -/

private theorem bv64_add_neg_self (x : BitVec 64) : x + -x = 0#64 := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem bv64_neg_add_self (x : BitVec 64) : -x + x = 0#64 := by
  rw [BitVec.add_comm, bv64_add_neg_self]

public theorem bv64_unfl_compose (a b c d : BitVec 64) :
    (a + (b - c)) + (d - b) = a + (d - c) := by
  rw [BitVec.add_assoc]
  congr 1
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
    BitVec.add_comm b (-c), BitVec.add_assoc (-c) b (d + -b), BitVec.add_comm d (-b),
    ← BitVec.add_assoc b (-b) d, bv64_add_neg_self, BitVec.zero_add,
    BitVec.add_comm (-c) d]

private theorem bv64_neg_sub_rev (x y : BitVec 64) : -(x - y) = y + -x := by
  rw [BitVec.neg_sub, BitVec.add_comm]

public theorem bv64_unass_compose (a b c d : BitVec 64) :
    (a - (b - c)) - (d - b) = a - (d - c) := by
  have hadd : (a - (b - c)) - (d - b) = a + (-(b - c) + -(d - b)) := by
    rw [BitVec.sub_eq_add_neg a (b - c), BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hrhs : a - (d - c) = a + -(d - c) := BitVec.sub_eq_add_neg a (d - c)
  rw [hadd, hrhs]
  congr 1
  rw [bv64_neg_sub_rev b c, bv64_neg_sub_rev d b, bv64_neg_sub_rev d c,
    BitVec.add_comm c (-b), BitVec.add_assoc (-b) c (b + -d), ← BitVec.add_assoc c b (-d),
    BitVec.add_comm c b, ← BitVec.add_assoc (-b) (b + c) (-d), ← BitVec.add_assoc (-b) b c,
    bv64_neg_add_self, BitVec.zero_add]

public theorem propTrailExt_congr_h0 {h0 h0' h1 : FullHdr} {vs0 vs1 : ArrVals}
    (hte : h0'.trail_end = h0.trail_end) (hcv : h0'.cur_vars = h0.cur_vars)
    (e : PropTrailExt h0 h1 vs0 vs1) : PropTrailExt h0' h1 vs0 vs1 where
  trail_end_ge := hte ▸ e.trail_end_ge
  trail_pres i hi := e.trail_pres i (hte ▸ hi)
  values_pres l hl hnz := e.values_pres l (hcv ▸ hl) hnz
  level_pres i hi := e.level_pres i (hte ▸ hi)
  trail_pos_pres i hi := e.trail_pos_pres i (hte ▸ hi)

public theorem propTrailRsnsPres_congr_h0 {h0 h0' : FullHdr} {vs0 vs1 : ArrVals}
    (hte : h0'.trail_end = h0.trail_end)
    (r : PropTrailRsnsPres h0 vs0 vs1) : PropTrailRsnsPres h0' vs0 vs1 :=
  fun i hi => r i (hte ▸ hi)

private theorem ovf_carve_wstk {hMem h : FullHdr} {vs : ArrVals} {ctx_hp wstkPtr : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hws : wstkPtr = h.watch_stk)
    (hm : (Eq (hMem.At ctx_hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m) :
    (array (t := i32) wstkPtr vs.watch_stk ⋆
      (Eq (hMem.At ctx_hp) ⋆ ArrSet h (propSearchArrs.filter (· ∉ [.watch_stk])) vs ⋆ R)) m := by
  rw [ArrSet.carve [.watch_stk] (by decide) propSearchArrs_nodup (by decide)] at hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.ptr,
    ArrayFieldTag.elemTy, ArrVals.get] at hm
  rw [← hws] at hm
  framecalc

private theorem pack_wstk2 {hMem h : FullHdr} {ctx_hp wstkPtr : BitVec 64} (vs vs' : ArrVals)
    {R : Mem 64 → Prop} {m' : Mem 64} {pk2 pk1 : List (BitVec 32)}
    (hws : wstkPtr = h.watch_stk)
    (hpres : ∀ a, a ∉ [.watch_stk] → vs'.get a = vs.get a)
    {i0 i1 : Nat} {v0 v1 : BitVec 32}
    (hp2 : pk2 = pk1.set i1 v1) (hp1 : pk1 = vs.watch_stk.set i0 v0)
    (hws_eq : vs'.watch_stk = (vs.watch_stk.set i0 v0).set i1 v1)
    (hm : (array (t := i32) wstkPtr pk2 ⋆
      (Eq (hMem.At ctx_hp) ⋆ ArrSet h (propSearchArrs.filter (· ∉ [.watch_stk])) vs ⋆ R)) m') :
    (Eq (hMem.At ctx_hp) ⋆ ArrSet h propSearchArrs vs' ⋆ R) m' := by
  subst hp2 hp1; rw [← hws_eq] at hm
  rw [ArrSet.carve [.watch_stk] (by decide) propSearchArrs_nodup (by decide)]
  have hrem := ArrSet.congr_vals (h := h) (as := propSearchArrs.filter (· ∉ [.watch_stk]))
    fun a ha => hpres a (of_decide_eq_true (List.mem_filter.mp ha).2)
  rw [hrem]
  simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.ptr,
    ArrayFieldTag.elemTy, ArrVals.get]
  rw [← hws]
  framecalc

private structure OvfMidInv (mode : PropSearchMode) (F0 : CNF Nat) (F_cur : List (List Nat))
    (ctx : PropStaticCtx) (hSlice0 hMem0 h0 : FullHdr) (vsInit0 vs0 : ArrVals)
    (notLit32 w0 cref other repl : BitVec 32) (off end_v : Nat) (ri : BitVec 64)
    (st : PropInnerState) (hMemM hM : FullHdr) (vsM : ArrVals) (_fok : Bool)
    (R : Mem 64 → Prop) (mM : Mem 64) : Prop where
  inv0 : PropInnerInv mode F0 F_cur ctx hSlice0 vsInit0 hMem0 notLit32 off end_v h0 vs0 st
  heqhM : hM = flushHdr h0 hM.wlen hM.wusable
  heqMM : hMemM = (hMem0.set_wlen hM.wlen).set_wusable hM.wusable
  hbM : PropSearchHdrBounds hM
  hlM : ArrLensOk hM propSearchArrs vsM
  hunM : ∀ a, a ∉ delayedFlushArrs → vsM.get a = vs0.get a
  hdelM : vsM.delayed = vs0.delayed
  hswM : SplitWatchesInv F_cur hM.cur_vars.toNat hM.arena_len.toNat hM.wlen.toNat
    vsM.arena vsM.watch_vec vsM.watch_stk notLit32.toNat (watchOff vsM.watch_vec notLit32.toNat)
    (watchOff vsM.watch_vec notLit32.toNat + (st.q.toNat - off))
    (watchOff vsM.watch_vec notLit32.toNat + (st.p.toNat - off))
    (watchOff vsM.watch_vec notLit32.toNat + (end_v - off))
  hskipM : watchSize vsM.watch_vec notLit32.toNat = watchSize vs0.watch_vec notLit32.toNat ∧
    ∀ k < watchSize vs0.watch_vec notLit32.toNat,
      vsM.watch_stk[watchOff vsM.watch_vec notLit32.toNat + k]? =
        vs0.watch_stk[watchOff vs0.watch_vec notLit32.toNat + k]?
  hothM : ∀ l < 2 * hM.cur_vars.toNat, l ≠ notLit32.toNat →
    arenaWatchLargePairsOk (arenaClauseRefs vsM.arena hM.arena_len.toNat) vsM.arena 0#64
      hM.cur_vars.toNat l
      (arenaWatchLargePairs vsM.watch_stk (watchOff vsM.watch_vec l) (watchSize vsM.watch_vec l))
  hcr_notM : cref.toNat ∉
    (arenaWatchLargePairs vsM.watch_stk (watchOff vsM.watch_vec repl.toNat)
      (watchSize vsM.watch_vec repl.toNat)).map (·.2.toNat)
  mem : (Eq (hMemM.At ctx.hp) ⋆ ArrSet hM propSearchArrs vsM ⋆ R) mM

private structure OvfPostPush (mode : PropSearchMode) (F0 : CNF Nat) (F_cur : List (List Nat))
    (ctx : PropStaticCtx) (hSlice0 hMem0 h0 : FullHdr) (vsInit0 vs0 : ArrVals)
    (notLit32 w0 cref other repl : BitVec 32) (off end_v : Nat) (ri : BitVec 64)
    (st : PropInnerState) (hMem2 h2 : FullHdr) (vs2 : ArrVals) (pushed : Bool)
    (R : Mem 64 → Prop) (m2 : Mem 64) : Prop where
  inv0 : PropInnerInv mode F0 F_cur ctx hSlice0 vsInit0 hMem0 notLit32 off end_v h0 vs0 st
  heqh2 : h2 = flushHdr h0 h2.wlen h2.wusable
  heqM2 : hMem2 = (hMem0.set_wlen h2.wlen).set_wusable h2.wusable
  hb2 : PropSearchHdrBounds h2
  hl2 : ArrLensOk h2 propSearchArrs vs2
  hun2 : ∀ a, a ∉ delayedFlushArrs → vs2.get a = vs0.get a
  hdel2 : vs2.delayed = vs0.delayed
  hsw2 : SplitWatchesInv F_cur h2.cur_vars.toNat h2.arena_len.toNat h2.wlen.toNat
    vs2.arena vs2.watch_vec vs2.watch_stk notLit32.toNat (watchOff vs2.watch_vec notLit32.toNat)
    (watchOff vs2.watch_vec notLit32.toNat + (st.q.toNat - off))
    (watchOff vs2.watch_vec notLit32.toNat + (st.p.toNat - off))
    (watchOff vs2.watch_vec notLit32.toNat + (end_v - off))
  hskip2 : watchSize vs2.watch_vec notLit32.toNat = watchSize vs0.watch_vec notLit32.toNat ∧
    ∀ k < watchSize vs0.watch_vec notLit32.toNat,
      vs2.watch_stk[watchOff vs2.watch_vec notLit32.toNat + k]? =
        vs0.watch_stk[watchOff vs0.watch_vec notLit32.toNat + k]?
  hoth2 : ∀ l < 2 * h2.cur_vars.toNat, l ≠ notLit32.toNat → l ≠ repl.toNat →
    arenaWatchLargePairsOk (arenaClauseRefs vs2.arena h2.arena_len.toNat) vs2.arena 0#64
      h2.cur_vars.toNat l
      (arenaWatchLargePairs vs2.watch_stk (watchOff vs2.watch_vec l) (watchSize vs2.watch_vec l))
  on_oom : pushed = false →
    ∀ l < 2 * h2.cur_vars.toNat, l ≠ notLit32.toNat →
      arenaWatchLargePairsOk (arenaClauseRefs vs2.arena h2.arena_len.toNat) vs2.arena 0#64
        h2.cur_vars.toNat l
        (arenaWatchLargePairs vs2.watch_stk (watchOff vs2.watch_vec l) (watchSize vs2.watch_vec l))
  on_ok : pushed = true →
    ∃ ps_pre : List (BitVec 32 × BitVec 32),
      arenaWatchLargePairs vs2.watch_stk (watchOff vs2.watch_vec repl.toNat)
          (watchSize vs2.watch_vec repl.toNat) = ps_pre ++ [(other, cref)] ∧
      cref.toNat ∉ ps_pre.map (·.2.toNat) ∧
      arenaWatchLargePairsOk (arenaClauseRefs vs0.arena h0.arena_len.toNat) vs0.arena 0#64
        h0.cur_vars.toNat repl.toNat ps_pre
  mem : (Eq (hMem2.At ctx.hp) ⋆ ArrSet h2 propSearchArrs vs2 ⋆ R) m2

public structure PropOvfJ1Inv (mode : PropSearchMode) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (ctx : PropStaticCtx) (hOuter : FullHdr) (vsOuter : ArrVals)
    (notLit32 : BitVec 32) (te ua uf tk off p q ed di brk : BitVec 64)
    (hMem h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) (m : Mem 64) : Prop where
  ctx_valid : ctx.Valid mode h
  cfg_mem : hOuter.CfgEq hMem
  mem_pres : PropSearchHdrPres hOuter hMem
  mem_tp : hMem.trail_end.toNat ≤ hMem.cur_vars.toNat ∧
    hMem.propagated.toNat ≤ hMem.trail_end.toNat
  mem_sync :
    hMem.wlen = h.wlen ∧ hMem.wusable = h.wusable ∧ hMem.oom = 0#64 ∧
    hMem.probing = hOuter.probing ∧ hMem.dense_mode = 0#64 ∧
    hMem.inconsistent = hOuter.inconsistent ∧ hMem.cur_level = hOuter.cur_level ∧
    hMem.cur_vars = hOuter.cur_vars ∧ hMem.max_vars = hOuter.max_vars ∧
    hMem.arena_len = hOuter.arena_len ∧ hMem.search_ticks = hOuter.search_ticks ∧
    hMem.confl_type = h.confl_type ∧ hMem.confl_ref = h.confl_ref ∧
    hMem.confl_lit0 = h.confl_lit0 ∧ hMem.confl_lit1 = h.confl_lit1
  cfg_eq : hOuter.CfgEq h
  hdr_pres : PropSearchHdrPres hOuter h
  hdr_sync :
    h.trail_end = te ∧ h.cur_vars = hOuter.cur_vars ∧ h.max_vars = hOuter.max_vars ∧
    h.arena_len = hOuter.arena_len ∧ h.cur_level = hOuter.cur_level ∧
    h.dense_mode = 0#64 ∧ h.inconsistent = hOuter.inconsistent ∧ h.oom = 0#64 ∧
    h.probing = hOuter.probing ∧ h.search_ticks = hOuter.search_ticks
  brk_cases :
    if mode.stopOnConfl then brk = 0#64 ∨ brk = 1#64 ∨ brk = 2#64
    else brk = 0#64 ∨ brk = 2#64
  confl_pres :
    (mode.stopOnConfl = false →
      h.confl_type = hOuter.confl_type ∧ h.confl_ref = hOuter.confl_ref ∧
      h.confl_lit0 = hOuter.confl_lit0 ∧ h.confl_lit1 = hOuter.confl_lit1) ∧
    (brk = 0#64 →
      h.confl_type = hOuter.confl_type ∧ h.confl_ref = hOuter.confl_ref ∧
      h.confl_lit0 = hOuter.confl_lit0 ∧ h.confl_lit1 = hOuter.confl_lit1)
  on_confl : brk = 1#64 →
    mode.stopOnConfl = true ∧ PropConflictOkW F_cur h vs ∧
    (h.confl_type = 2#64 →
      h.confl_ref.toNat < 0x80000000 ∧ (mode.useIgnore = true → h.confl_ref ≠ ctx.ignore_ref))
  bounds : PropSearchHdrBounds h
  lens : ArrLensOk h propSearchArrs vs
  unowned : ∀ a, a ∉ propSearchArrs → vs.get a = vsOuter.get a
  nw : CoreWitnessInv F0 F_cur (emptyWatchHdr h) (emptyWatchArrs h vs)
  nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  perm_eq : ArenaPermEq hOuter.arena_len.toNat vsOuter.arena vs.arena
  trail_ext : PropTrailExt hOuter h vsOuter vs
  rsns_pres : PropTrailRsnsPres hOuter vsOuter vs
  vals_lvl_pres : PropValsLvlPres hOuter vsOuter vs
  no_large : PropNoLarge hOuter vsOuter →
    InnerNoLarge h vs notLit32.toNat off.toNat q.toNat p.toNat ed.toNat di
  delayed_zero : hOuter.delayed_cap = 0#64 → vs.delayed = vsOuter.delayed
  unfl_eq : h.cur_level = 0#64 → uf = hOuter.unflushed + (te - hOuter.trail_end)
  unass_eq : ua = hOuter.unassigned - (te - hOuter.trail_end)
  not_lt : notLit32.toNat < 2 * h.cur_vars.toNat
  split_w : SplitWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
    vs.arena vs.watch_vec vs.watch_stk notLit32.toNat off.toNat q.toNat p.toNat ed.toNat
  split_pairs : SplitLargePairsOk h.cur_vars.toNat h.arena_len.toNat 0#64 vs.arena
    vs.watch_stk notLit32.toNat off.toNat q.toNat p.toNat ed.toNat
  other_wlp : ∀ l < 2 * h.cur_vars.toNat, l ≠ notLit32.toNat →
    arenaWatchLargePairsOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena 0#64
      h.cur_vars.toNat l
      (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l) (watchSize vs.watch_vec l))
  del_ok : DelayedWatchesOk h.cur_vars.toNat h.arena_len.toNat vs.arena vs.delayed
    (di.toNat / 3) notLit32.toNat
  del_pairs : DelayedWatchesPairsOk h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_vec
    vs.watch_stk vs.delayed 0 (di.toNat / 3) notLit32.toNat
  del_mul3 : di.toNat % 3 = 0
  del_bound : di.toNat / 3 ≤ h.delayed_cap.toNat
  mem : (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m

public structure PropOvfJ2Inv (mode : PropSearchMode) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (ctx : PropStaticCtx) (hOuter : FullHdr) (vsOuter : ArrVals)
    (notLit32 : BitVec 32) (te ua uf tk off p q ed di brk : BitVec 64) (ovf : Bool)
    (R : Mem 64 → Prop) (m : Mem 64) : Prop where
  outer_trail_not : ∃ k < hOuter.trail_end.toNat,
    (vsOuter.trail[k]?.getD 0#32).toNat = notLit32.toNat ^^^ 1
  on_false : ovf = false →
    ∃ hMem h vs, PropOvfJ1Inv mode F0 F_cur ctx hOuter vsOuter notLit32
      te ua uf tk off p q ed di brk hMem h vs R m ∧ brk ≠ 2#64
  on_true : ovf = true → brk = 0#64 ∧
    ∃ hSlice vsInit hMem h vs,
      PropInnerInv mode F0 F_cur ctx hSlice vsInit hMem notLit32 off.toNat ed.toNat
        h vs ⟨te, ua, uf, tk, p, q, di⟩ ∧
      PropSearchHdrPres hOuter hSlice ∧ PropSearchHdrPres hOuter hMem ∧
      PropSearchHdrPres hOuter h ∧
      hSlice.arena_len = hOuter.arena_len ∧ hSlice.cur_vars = hOuter.cur_vars ∧
      hSlice.cur_level = hOuter.cur_level ∧
      (hSlice.cur_level = 0#64 →
        hSlice.unflushed = hOuter.unflushed + (hSlice.trail_end - hOuter.trail_end)) ∧
      hSlice.unassigned = hOuter.unassigned - (hSlice.trail_end - hOuter.trail_end) ∧
      hMem.confl_lit0 = hOuter.confl_lit0 ∧ hMem.confl_lit1 = hOuter.confl_lit1 ∧
      hSlice.confl_lit0 = hOuter.confl_lit0 ∧ hSlice.confl_lit1 = hOuter.confl_lit1 ∧
      hSlice.search_ticks = hOuter.search_ticks ∧ hMem.search_ticks = hOuter.search_ticks ∧
      hSlice.confl_type = hOuter.confl_type ∧ hSlice.confl_ref = hOuter.confl_ref ∧
      (hOuter.delayed_cap = 0#64 → vsInit.delayed = vsOuter.delayed) ∧
      ArenaPermEq hOuter.arena_len.toNat vsOuter.arena vsInit.arena ∧
      PropTrailExt hOuter hSlice vsOuter vsInit ∧
      PropTrailRsnsPres hOuter vsOuter vsInit ∧
      PropValsLvlPres hOuter vsOuter vsInit ∧
      (PropNoLarge hOuter vsOuter → PropNoLarge hSlice vsInit) ∧
      (∀ a, a ∉ propSearchArrs → vsInit.get a = vsOuter.get a) ∧
      (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m

@[expose] public def ovfMeasure (ed p : BitVec 64) (ovf : Bool) : Nat :=
  2 * (ed.toNat - p.toNat) + (if ovf then 1 else 0)

/-! ## 2. `J5` Delayed Flush & `J6` Watch Overflow Call Proofs -/

private theorem ovf_call_flush_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)} {ctx : PropStaticCtx}
    {hSlice0 hMem0 h0 : FullHdr} {vsInit0 vs0 : ArrVals}
    {notLit32 w0 cref other repl : BitVec 32} {off end_v : Nat} {ri : BitVec 64}
    {st : PropInnerState} {R : Mem 64 → Prop}
    {j5 : Cont [i64, Ty.bool]}
    (hFlushWatches : Γ.Has "kissat_flush_delayed_watches" flushDelayedWatchesSpec)
    (hox : PropOvfExit mode F0 F_cur ctx hSlice0 vsInit0 hMem0 h0 vs0
      notLit32 w0 cref other repl off end_v ri st R m)
    (hkJ5 : ∀ (di' : BitVec 64) (fok : Bool) (hMemM hM : FullHdr) (vsM : ArrVals) (mM : Mem 64),
      di' = 0#64 →
      OvfMidInv mode F0 F_cur ctx hSlice0 hMem0 h0 vsInit0 vs0 notLit32 w0 cref other repl
        off end_v ri st hMemM hM vsM fok R mM →
      j5 (di', fok, ()) mM) :
    wp Γ Q X
      (cLet (OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide)) (Arg.var st.di, Arg.imm 0, ())
        fun hasDi =>
        Expr.jnz (Arg.var hasDi.1)
          (@Expr.call _ _ [i64] "kissat_flush_delayed_watches" [i64, i64] [.bool]
            (Arg.var ctx.hp, Arg.var st.di, ()) fun fok =>
            Expr.jump j5 (Arg.imm 0, Arg.var fok.1, ()))
          (Expr.jump j5 (Arg.var st.di, Arg.imm true, ()))) m := by
  have inv := hox.inv_ovf
  have hc0M : h0.CfgEq hMem0 := inv.cfg_eq.symm.trans inv.cfg_mem
  have href_wf := inv.nw.arena.refs_wf cref.toNat hox.cref_ref
  have har_len0 : vs0.arena.length = h0.arena_cap.toNat := inv.lens .arena (by decide)
  have hfit0 : cref.toNat + 3 + arenaClauseSize vs0.arena cref.toNat ≤ vs0.arena.length := by
    have := inv.bounds.dense.arena_len_le
    have h1 := href_wf.2.2.1
    have h2 := href_wf.2.2.2.1
    have har_ew : (emptyWatchArrs h0 vs0).arena = vs0.arena := by
      unfold emptyWatchArrs; cases vs0; rfl
    have hal_ew : (emptyWatchHdr h0).arena_len = h0.arena_len := rfl
    rw [har_ew, hal_ew] at h1 h2
    omega
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hdi_pos : 0 < st.di.toNat := by assumption
        let dlen := st.di.toNat / 3
        have hdi_eq : st.di.toNat = 3 * dlen := by have := inv.del_mul3; omega
        have hdl_len : vs0.delayed.length = 3 * h0.delayed_cap.toNat :=
          inv.lens .delayed (by decide)
        have hdlen_cap : dlen ≤ hMem0.delayed_cap.toNat := by
          have hdc : hMem0.delayed_cap = h0.delayed_cap := congrArg FullHdrCfg.delayed_cap hc0M
          rw [hdc]; have := inv.del_bound; omega
        have hbM0 : PropSearchHdrBounds hMem0 :=
          { dense :=
              { max_vars_lt := by
                  have h : hMem0.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hc0M
                  rw [h]; exact inv.bounds.dense.max_vars_lt
                arena_cap_lt := by
                  have h : hMem0.arena_cap = h0.arena_cap := congrArg FullHdrCfg.arena_cap hc0M
                  rw [h]; exact inv.bounds.dense.arena_cap_lt
                wcap_lt := by
                  have h : hMem0.wcap = h0.wcap := congrArg FullHdrCfg.wcap hc0M
                  rw [h]; exact inv.bounds.dense.wcap_lt
                cur_vars_le := by
                  have h : hMem0.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hc0M
                  rw [inv.mem_sync.2.2.2.2.2.2.2.2.1, ← inv.hdr_sync.2.1, h]
                  exact inv.bounds.dense.cur_vars_le
                arena_len_le := by
                  have h : hMem0.arena_cap = h0.arena_cap := congrArg FullHdrCfg.arena_cap hc0M
                  rw [inv.mem_sync.2.2.2.2.2.2.2.2.2.2.1, ← inv.hdr_sync.2.2.2.1, h]
                  exact inv.bounds.dense.arena_len_le
                wlen_le := by
                  have h : hMem0.wcap = h0.wcap := congrArg FullHdrCfg.wcap hc0M
                  rw [inv.mem_sync.1, ← inv.hdr_sync.2.2.2.2.1, h]
                  exact inv.bounds.dense.wlen_le
                trail_end_le := inv.mem_tp.1
                propagated_le := inv.mem_tp.2 }
            delayed_cap_lt := by
              have h : hMem0.delayed_cap = h0.delayed_cap := congrArg FullHdrCfg.delayed_cap hc0M
              rw [h]; exact inv.bounds.delayed_cap_lt }
        have hlM0 : ArrLensOk hMem0 delayedFlushArrs vs0 := fun a ha => by
          have hlex := expectedArrLen_congr_hdr hc0M (a := a)
          dsimp only [expectedArrLen] at hlex ⊢
          rw [hlex]
          exact inv.lens a (delayedFlushArrs_subset_propSearch ha)
        have hm_carve := hox.mem
        rw [propSearchArrs_carve_delayedFlush h0 vs0,
          ArrSet.congr_hdr hc0M (as := delayedFlushArrs)] at hm_carve
        let Rrem := ArrSet h0 (propSearchArrs.filter (· ∉ delayedFlushArrs)) vs0 ⋆ R
        have hm_del : (DelayedFlushMem ctx.hp hMem0 vs0 ⋆ Rrem) m := by
          unfold DelayedFlushMem; dsimp only [Rrem]; framecalc
        c0_hcall hFlushWatches
        refine ⟨F_cur, hMem0, vs0, dlen, notLit32.toNat, Rrem, hbM0, hlM0, ?_, hdi_eq,
          hdlen_cap, ?_, hm_del, fun ok wlen' wu' wvec' wstk' wsort' m' hpost hm' => ?_⟩
        · rw [inv.mem_sync.2.2.2.2.2.2.2.2.1, inv.mem_sync.1, ← inv.hdr_sync.2.1,
            ← inv.hdr_sync.2.2.2.2.1]
          exact inv.split_w.layout
        · rw [inv.mem_sync.2.2.2.2.2.2.2.2.1, inv.mem_sync.2.2.2.2.2.2.2.2.2.2.1,
            ← inv.hdr_sync.2.1, ← inv.hdr_sync.2.2.2.1]
          exact inv.del_ok
        · let hMemM := (hMem0.set_wlen wlen').set_wusable wu'
          let hM := flushHdr h0 wlen' wu'
          let vsM := ((vs0.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
          have hcvM0 : hMem0.cur_vars = h0.cur_vars :=
            inv.mem_sync.2.2.2.2.2.2.2.2.1.trans inv.hdr_sync.2.1.symm
          have halM0 : hMem0.arena_len = h0.arena_len :=
            inv.mem_sync.2.2.2.2.2.2.2.2.2.2.1.trans inv.hdr_sync.2.2.2.1.symm
          have hwlM0 : hMem0.wlen = h0.wlen :=
            inv.mem_sync.1.trans inv.hdr_sync.2.2.2.2.1.symm
          have heq_hM : hM = (h0.set_wlen wlen').set_wusable wu' := rfl
          have hc_hM : h0.CfgEq hM := by dsimp only [hM, flushHdr]; cases h0; rfl
          have hc_MM : hMem0.CfgEq hMemM := by cases hMem0; rfl
          have hc_M_h : hMemM.CfgEq hM :=
            FullHdr.CfgEq.trans hc_MM.symm (FullHdr.CfgEq.trans hc0M.symm hc_hM)
          have hhunM : ∀ a, a ∉ delayedFlushArrs → vsM.get a = vs0.get a := fun a ha => by
            dsimp only [vsM]
            cases a <;> first | exact False.elim (ha (by decide)) | rfl
          have hdelM : vsM.delayed = vs0.delayed := by
            dsimp only [vsM, ArrVals.set, ArrVals.get]
          have hvsM_ar : vsM.arena = vs0.arena := by
            dsimp only [vsM, ArrVals.set, ArrVals.get]
          have hbM : PropSearchHdrBounds hM :=
            { dense :=
                { max_vars_lt := by
                    rw [show hM.max_vars = h0.max_vars from rfl]
                    exact inv.bounds.dense.max_vars_lt
                  arena_cap_lt := by
                    rw [show hM.arena_cap = h0.arena_cap from rfl]
                    exact inv.bounds.dense.arena_cap_lt
                  wcap_lt := by
                    rw [show hM.wcap = h0.wcap from rfl]; exact inv.bounds.dense.wcap_lt
                  cur_vars_le := by
                    rw [show hM.cur_vars = h0.cur_vars from rfl,
                      show hM.max_vars = h0.max_vars from rfl]
                    exact inv.bounds.dense.cur_vars_le
                  arena_len_le := by
                    rw [show hM.arena_len = h0.arena_len from rfl,
                      show hM.arena_cap = h0.arena_cap from rfl]
                    exact inv.bounds.dense.arena_len_le
                  wlen_le := by
                    have hwc : hM.wcap = hMemM.wcap := (congrArg FullHdrCfg.wcap hc_M_h)
                    rw [show hM.wlen = hMemM.wlen from rfl, hwc]
                    exact hpost.bounds.dense.wlen_le
                  trail_end_le := by
                    rw [show hM.trail_end = h0.trail_end from rfl,
                      show hM.cur_vars = h0.cur_vars from rfl]
                    exact inv.bounds.dense.trail_end_le
                  propagated_le := by
                    rw [show hM.propagated = h0.propagated from rfl,
                      show hM.trail_end = h0.trail_end from rfl]
                    exact inv.bounds.dense.propagated_le }
              delayed_cap_lt := by
                rw [show hM.delayed_cap = h0.delayed_cap from rfl]
                exact inv.bounds.delayed_cap_lt }
          have hlM : ArrLensOk hM propSearchArrs vsM := fun a ha => by
            by_cases hd : a ∈ delayedFlushArrs
            · have hlex := expectedArrLen_congr_hdr hc_M_h.symm (a := a)
              dsimp only [expectedArrLen] at hlex ⊢
              rw [← hlex]
              exact hpost.lens a hd
            · have hlex := expectedArrLen_congr_hdr hc_hM (a := a)
              rw [hhunM a hd]
              dsimp only [expectedArrLen] at hlex ⊢
              rw [hlex]
              exact inv.lens a ha
          have hswM_raw := hpost.split_pres (by rw [hcvM0]; exact inv.not_lt)
            off st.q.toNat st.p.toNat end_v
            (by rw [hcvM0, halM0, hwlM0]; exact inv.split_w)
          have hswM : SplitWatchesInv F_cur hM.cur_vars.toNat hM.arena_len.toNat hM.wlen.toNat
              vsM.arena vsM.watch_vec vsM.watch_stk notLit32.toNat
              (watchOff vsM.watch_vec notLit32.toNat)
              (watchOff vsM.watch_vec notLit32.toNat + (st.q.toNat - off))
              (watchOff vsM.watch_vec notLit32.toNat + (st.p.toNat - off))
              (watchOff vsM.watch_vec notLit32.toNat + (end_v - off)) := by
            simpa only [show hM.cur_vars = hMemM.cur_vars from hcvM0.symm,
              show hM.arena_len = hMemM.arena_len from halM0.symm,
              show hM.wlen = hMemM.wlen from rfl] using hswM_raw
          have hskipM : watchSize vsM.watch_vec notLit32.toNat =
              watchSize vs0.watch_vec notLit32.toNat ∧
              ∀ k < watchSize vs0.watch_vec notLit32.toNat,
                vsM.watch_stk[watchOff vsM.watch_vec notLit32.toNat + k]? =
                  vs0.watch_stk[watchOff vs0.watch_vec notLit32.toNat + k]? :=
            hpost.skip_pres (by rw [hcvM0]; exact inv.not_lt)
          have hothM : ∀ l < 2 * hM.cur_vars.toNat, l ≠ notLit32.toNat →
              arenaWatchLargePairsOk (arenaClauseRefs vsM.arena hM.arena_len.toNat) vsM.arena
                0#64 hM.cur_vars.toNat l
                (arenaWatchLargePairs vsM.watch_stk (watchOff vsM.watch_vec l)
                  (watchSize vsM.watch_vec l)) := by
            have hpp := hpost.pairs_pres
              (by rw [hcvM0, halM0]; exact inv.del_pairs)
              (fun l hl hne => by
                rw [hcvM0, halM0]; exact inv.split_w.other_slices l (by rwa [← hcvM0]) hne)
              (fun l hl hne => by rw [hcvM0, halM0]; exact inv.other_wlp l (by rwa [← hcvM0]) hne)
            intro l hl hne
            have h1 : hM.cur_vars = hMemM.cur_vars := hcvM0.symm
            have h2 : hM.arena_len = hMemM.arena_len := halM0.symm
            rw [h1, h2]
            exact hpp l (by rwa [← h1]) hne
          have hcr_notM : cref.toNat ∉
              (arenaWatchLargePairs vsM.watch_stk (watchOff vsM.watch_vec repl.toNat)
                (watchSize vsM.watch_vec repl.toNat)).map (·.2.toNat) := by
            refine ovf_flush_not_in_repl
              (by rw [show hM.arena_len = h0.arena_len from rfl, hvsM_ar]; exact inv.nd)
              (by rw [show hM.arena_len = h0.arena_len from rfl, hvsM_ar]; exact hox.cref_ref)
              (by rw [hvsM_ar]; exact hox.cref_ng) (by rw [hvsM_ar]; exact hox.csz_ge3)
              (by rw [hvsM_ar]; exact ⟨hox.ri_ge2, hox.ri_lt⟩)
              (by rw [hvsM_ar]; exact hfit0)
              (by rw [hvsM_ar]; exact hox.ar_lits.1)
              (by rw [hvsM_ar]; exact hox.ar_lits.2)
              hox.repl_ne_not
              (hothM repl.toNat (by rw [show hM.cur_vars = h0.cur_vars from rfl]; exact hox.repl_lt)
                hox.repl_ne_not)
          have hm_pack : (Eq (hMemM.At ctx.hp) ⋆ ArrSet hM propSearchArrs vsM ⋆ R) m' := by
            unfold DelayedFlushMem at hm'
            dsimp only [Rrem] at hm'
            have hrem_c : ArrSet h0 (propSearchArrs.filter (· ∉ delayedFlushArrs)) vs0 =
                ArrSet hM (propSearchArrs.filter (· ∉ delayedFlushArrs)) vsM := by
              rw [ArrSet.congr_hdr hc_hM]
              exact ArrSet.congr_vals fun a ha =>
                (hhunM a (by simpa using (List.mem_filter.mp ha).2)).symm
            rw [propSearchArrs_carve_delayedFlush hM vsM,
              ArrSet.congr_hdr hc_M_h.symm (as := delayedFlushArrs), ← hrem_c]
            framecalc
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact hkJ5 0#64 ok hMemM hM vsM m' rfl
                  ⟨inv, rfl, rfl, hbM, hlM, hhunM, hdelM, hswM, hskipM, hothM, hcr_notM, hm_pack⟩
    · ftactic =>
        have hnz : ¬ 0 < st.di.toNat := by assumption
        have hdi0 : st.di = 0#64 := BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)
        have hswM : SplitWatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
            vs0.arena vs0.watch_vec vs0.watch_stk notLit32.toNat
            (watchOff vs0.watch_vec notLit32.toNat)
            (watchOff vs0.watch_vec notLit32.toNat + (st.q.toNat - off))
            (watchOff vs0.watch_vec notLit32.toNat + (st.p.toNat - off))
            (watchOff vs0.watch_vec notLit32.toNat + (end_v - off)) := by
          have := inv.split_w.q_ge; have := inv.split_w.q_le_p; have := inv.split_w.p_le_end
          rw [inv.split_w.off_eq,
            show off + (st.q.toNat - off) = st.q.toNat by omega,
            show off + (st.p.toNat - off) = st.p.toNat by omega,
            show off + (end_v - off) = end_v by omega]
          exact inv.split_w
        have hskipM : watchSize vs0.watch_vec notLit32.toNat =
            watchSize vs0.watch_vec notLit32.toNat ∧
            ∀ k < watchSize vs0.watch_vec notLit32.toNat,
              vs0.watch_stk[watchOff vs0.watch_vec notLit32.toNat + k]? =
                vs0.watch_stk[watchOff vs0.watch_vec notLit32.toNat + k]? := ⟨rfl, fun _ _ => rfl⟩
        have hMem0_eq : hMem0 = (hMem0.set_wlen h0.wlen).set_wusable h0.wusable := by
          rw [inv.hdr_sync.2.2.2.2.1, inv.hdr_sync.2.2.2.2.2.1,
            ← inv.mem_sync.1, ← inv.mem_sync.2.1]
          cases hMem0; rfl
        have hh0_eq : h0 = flushHdr h0 h0.wlen h0.wusable := (flushHdr_self h0).symm
        sym =>
          fsteps_nogrp
          · ftactic =>
              exact hkJ5 st.di true hMem0 h0 vs0 m hdi0
                ⟨inv, hh0_eq, hMem0_eq, inv.bounds, inv.lens, fun _ _ => rfl, rfl, hswM, hskipM,
                  inv.other_wlp, hox.cref_not_other_wlp, hox.mem⟩

private theorem ovf_call_push_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {mM : Mem 64}
    {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)} {ctx : PropStaticCtx}
    {hSlice0 hMem0 h0 : FullHdr} {vsInit0 vs0 : ArrVals}
    {notLit32 w0 cref other repl : BitVec 32} {off end_v : Nat} {ri : BitVec 64}
    {st : PropInnerState} {hMemM hM : FullHdr} {vsM : ArrVals} {fok : Bool}
    {R R0 : Mem 64 → Prop} {m0 : Mem 64}
    {j6 : Cont [Ty.bool]}
    (hPushOvf : Γ.Has "kissat_propagate_watch_overflow" propagateWatchOverflowSpec)
    (hox : PropOvfExit mode F0 F_cur ctx hSlice0 vsInit0 hMem0 h0 vs0
      notLit32 w0 cref other repl off end_v ri st R0 m0)
    (hmid : OvfMidInv mode F0 F_cur ctx hSlice0 hMem0 h0 vsInit0 vs0
      notLit32 w0 cref other repl off end_v ri st hMemM hM vsM fok R mM)
    (hkJ6 : ∀ (pushed : Bool) (hMem2 h2 : FullHdr) (vs2 : ArrVals) (m2 : Mem 64),
      OvfPostPush mode F0 F_cur ctx hSlice0 hMem0 h0 vsInit0 vs0 notLit32 w0 cref other repl
        off end_v ri st hMem2 h2 vs2 pushed R m2 →
      j6 (pushed, ()) m2) :
    wp Γ Q X
      (Expr.jnz (Arg.var fok)
        (@Expr.call _ _ [i64] "kissat_propagate_watch_overflow"
          [i64, i32, i32, i32] [.bool]
          (Arg.var ctx.hp, Arg.var repl, Arg.var other, Arg.var cref, ())
          fun psh => Expr.jump j6 (Arg.var psh.1, ()))
        (Expr.jump j6 (Arg.imm false, ()))) mM := by
  have inv := hmid.inv0
  have hcvM : hM.cur_vars = h0.cur_vars := by rw [hmid.heqhM]; rfl
  have halM : hM.arena_len = h0.arena_len := by rw [hmid.heqhM]; rfl
  have hvsM_ar : vsM.arena = vs0.arena := hmid.hunM .arena (by decide)
  cases fok
  · sym =>
      fsteps_nogrp
      · ftactic =>
          exact hkJ6 false hMemM hM vsM mM
            ⟨inv, hmid.heqhM, hmid.heqMM, hmid.hbM, hmid.hlM, hmid.hunM, hmid.hdelM, hmid.hswM,
              hmid.hskipM, fun l hl h1 _ => hmid.hothM l hl h1, fun _ => hmid.hothM,
              fun h => absurd h (by decide), hmid.mem⟩
  · have hc0M : h0.CfgEq hMem0 := FullHdr.CfgEq.trans inv.cfg_eq.symm inv.cfg_mem
    have hcMM : hMem0.CfgEq hMemM := by rw [hmid.heqMM]; cases hMem0; rfl
    have hc_hM : h0.CfgEq hM := by rw [hmid.heqhM]; cases h0; rfl
    have hcM_h : hM.CfgEq hMemM := FullHdr.CfgEq.trans hc_hM.symm (FullHdr.CfgEq.trans hc0M hcMM)
    have hcv_MM : hMemM.cur_vars = hM.cur_vars := by
      have h1 : hMemM.cur_vars = hMem0.cur_vars := by rw [hmid.heqMM]; rfl
      have h2 : hM.cur_vars = h0.cur_vars := by rw [hmid.heqhM]; rfl
      rw [h1, h2, inv.mem_sync.2.2.2.2.2.2.2.2.1, ← inv.hdr_sync.2.1]
    have hwl_MM : hMemM.wlen = hM.wlen := by rw [hmid.heqMM]; rfl
    have hbM_w : WatchHdrBounds hMemM :=
      { max_vars_lt := by
          have h : hMemM.max_vars = hM.max_vars := congrArg FullHdrCfg.max_vars hcM_h
          rw [h]; exact hmid.hbM.dense.max_vars_lt
        wcap_lt := by
          have h : hMemM.wcap = hM.wcap := congrArg FullHdrCfg.wcap hcM_h
          rw [h]; exact hmid.hbM.dense.wcap_lt
        cur_vars_le := by
          have h : hMemM.max_vars = hM.max_vars := congrArg FullHdrCfg.max_vars hcM_h
          rw [hcv_MM, h]; exact hmid.hbM.dense.cur_vars_le
        wlen_le := by
          have h : hMemM.wcap = hM.wcap := congrArg FullHdrCfg.wcap hcM_h
          rw [hwl_MM, h]; exact hmid.hbM.dense.wlen_le }
    have hlM_w : ArrLensOk hMemM watchPushArrs vsM := fun a ha => by
      have hlex := expectedArrLen_congr_hdr hcM_h.symm (a := a)
      dsimp only [expectedArrLen] at hlex ⊢
      rw [← hlex]
      exact hmid.hlM a (delayedFlushArrs_subset_propSearch (watchPushArrs_subset_delayedFlush ha))
    have hlayM_w : WatchStackLayout hMemM.cur_vars.toNat hMemM.wlen.toNat vsM.watch_vec
        vsM.watch_stk := by
      rw [hcv_MM, hwl_MM]; exact hmid.hswM.layout
    have hoth_ne : other ≠ 0xFFFFFFFF#32 := bv32_ne_sentinel_of_flag0 hox.other_flag
    have hcr_ne : cref ≠ 0xFFFFFFFF#32 := by
      intro hc; subst hc; have := hox.cref_lt31; revert this; decide
    have hm_carve := hmid.mem
    rw [propSearchArrs_carve_watchPush hM vsM,
      ArrSet.congr_hdr hcM_h (as := watchPushArrs)] at hm_carve
    let Rrem := ArrSet hM (propSearchArrs.filter (· ∉ watchPushArrs)) vsM ⋆ R
    sym =>
      fsteps_nogrp
      · ftactic =>
          c0_hcall hPushOvf
          refine ⟨hMemM, vsM, Rrem, hbM_w, hlM_w, hlayM_w, fun h => absurd h (by decide),
            fun _ => ⟨hoth_ne, hcr_ne⟩, (by dsimp only [Rrem]; framecalc),
            fun ok wvec2 wstk2 wsort2 wlen2 wu2 m2 hb2_w hl2_w hlay2 hother2 hok_t hok_f hm2 => ?_⟩
          let h2 := flushHdr h0 wlen2 wu2
          let hMem2 := pushWatchHdr hMemM wlen2 wu2
          let vs2 := ((vsM.set .watch_vec wvec2).set .watch_stk wstk2).set .wsort wsort2
          have heq_h2 : h2 = (hM.set_wlen wlen2).set_wusable wu2 := by
            rw [hmid.heqhM]; dsimp only [h2]; exact (flushHdr_comp h0 _ _ _ _).symm
          have heq_M2 : hMem2 = (hMem0.set_wlen wlen2).set_wusable wu2 := by
            dsimp only [hMem2, pushWatchHdr]; rw [hmid.heqMM]; cases hMem0; rfl
          have hc_h2 : hM.CfgEq h2 := by rw [heq_h2]; cases hM; rfl
          have hc_M2 : hMemM.CfgEq hMem2 := by cases hMemM; rfl
          have hc_M2_h2 : hMem2.CfgEq h2 :=
            FullHdr.CfgEq.trans hc_M2.symm (FullHdr.CfgEq.trans hcM_h.symm hc_h2)
          have hhun2_M : ∀ a, a ∉ watchPushArrs → vs2.get a = vsM.get a := fun a ha => by
            dsimp only [vs2]
            cases a <;> first | exact False.elim (ha (by decide)) | rfl
          have hhun2 : ∀ a, a ∉ delayedFlushArrs → vs2.get a = vs0.get a := fun a ha =>
            (hhun2_M a (fun hw => ha (watchPushArrs_subset_delayedFlush hw))).trans
              (hmid.hunM a ha)
          have hdel2 : vs2.delayed = vsM.delayed := hhun2_M .delayed (by decide)
          have hb2 : PropSearchHdrBounds h2 := by
            have hb_p := propSearchHdrBounds_pushWatchHdr hmid.hbM (by
              have hc : pushWatchHdr hM wlen2 wu2 = h2 := by
                dsimp only [pushWatchHdr]; rw [heq_h2]
              rw [hc]
              have hmv2 : h2.max_vars = hMem2.max_vars := congrArg FullHdrCfg.max_vars hc_M2_h2
              have hwc2 : h2.wcap = hMem2.wcap := congrArg FullHdrCfg.wcap hc_M2_h2
              exact
                { max_vars_lt := by rw [hmv2]; exact hb2_w.max_vars_lt
                  wcap_lt := by rw [hwc2]; exact hb2_w.wcap_lt
                  cur_vars_le := by
                    rw [show h2.cur_vars = h0.cur_vars from rfl, ← hcvM, ← hcv_MM,
                      show hMemM.cur_vars = hMem2.cur_vars from rfl, hmv2]
                    exact hb2_w.cur_vars_le
                  wlen_le := by rw [show h2.wlen = wlen2 from rfl, hwc2]; exact hb2_w.wlen_le })
            simpa only [pushWatchHdr, ← heq_h2] using hb_p
          have hl2 : ArrLensOk h2 propSearchArrs vs2 := fun a ha => by
            by_cases hw : a ∈ watchPushArrs
            · have hlex := expectedArrLen_congr_hdr hc_M2_h2.symm (a := a)
              dsimp only [expectedArrLen] at hlex ⊢
              rw [← hlex]; exact hl2_w a hw
            · have hlex := expectedArrLen_congr_hdr hc_h2 (a := a)
              rw [hhun2_M a hw]
              dsimp only [expectedArrLen] at hlex ⊢
              rw [hlex]; exact hmid.hlM a ha
          have hcv2 : h2.cur_vars = hM.cur_vars := by rw [heq_h2]; rfl
          have hal2 : h2.arena_len = hM.arena_len := by rw [heq_h2]; rfl
          have hwl2 : h2.wlen = wlen2 := rfl
          have hnot_M : notLit32.toNat < 2 * hM.cur_vars.toNat := by rw [hcvM]; exact inv.not_lt
          have hrep_M : repl.toNat < 2 * hM.cur_vars.toNat := by rw [hcvM]; exact hox.repl_lt
          have hnot_MM : notLit32.toNat < 2 * hMemM.cur_vars.toNat := by
            rw [hcv_MM]; exact hnot_M
          have hrep_MM : repl.toNat < 2 * hMemM.cur_vars.toNat := by rw [hcv_MM]; exact hrep_M
          have hoth_skip2 : watchSize wvec2 notLit32.toNat =
              watchSize vsM.watch_vec notLit32.toNat ∧
              ∀ k < watchSize vsM.watch_vec notLit32.toNat,
                wstk2[watchOff wvec2 notLit32.toNat + k]? =
                  vsM.watch_stk[watchOff vsM.watch_vec notLit32.toNat + k]? :=
            hother2 notLit32.toNat hnot_MM hox.repl_ne_not.symm
          have hskip2 : watchSize vs2.watch_vec notLit32.toNat =
              watchSize vs0.watch_vec notLit32.toNat ∧
              ∀ k < watchSize vs0.watch_vec notLit32.toNat,
                vs2.watch_stk[watchOff vs2.watch_vec notLit32.toNat + k]? =
                  vs0.watch_stk[watchOff vs0.watch_vec notLit32.toNat + k]? := by
            refine ⟨hoth_skip2.1.trans hmid.hskipM.1, fun k hk => ?_⟩
            have hk1 := hoth_skip2.2 k (by rw [hmid.hskipM.1]; exact hk)
            exact hk1.trans (hmid.hskipM.2 k hk)
          have hlay2' : WatchStackLayout h2.cur_vars.toNat h2.wlen.toNat
              vs2.watch_vec vs2.watch_stk := by
            rw [hcv2, hwl2, ← hcv_MM]; exact hlay2
          have hoth_for_sw : ∀ l < 2 * hM.cur_vars.toNat, l ≠ repl.toNat →
              watchSize vs2.watch_vec l = watchSize vsM.watch_vec l ∧
              ∀ k < watchSize vsM.watch_vec l,
                vs2.watch_stk[watchOff vs2.watch_vec l + k]? =
                  vsM.watch_stk[watchOff vsM.watch_vec l + k]? :=
            fun l hl hne => hother2 l (by rw [hcv_MM]; exact hl) hne
          have hcr_ref_M : cref.toNat ∈ arenaClauseRefs vsM.arena hM.arena_len.toNat := by
            rw [hvsM_ar, halM]; exact hox.cref_ref
          have hok_t2 : ok = true →
              watchSize vs2.watch_vec repl.toNat = watchSize vsM.watch_vec repl.toNat + 2 ∧
              (∀ k < watchSize vsM.watch_vec repl.toNat,
                vs2.watch_stk[watchOff vs2.watch_vec repl.toNat + k]? =
                  vsM.watch_stk[watchOff vsM.watch_vec repl.toNat + k]?) ∧
              vs2.watch_stk[watchOff vs2.watch_vec repl.toNat +
                watchSize vsM.watch_vec repl.toNat]? = some other ∧
              vs2.watch_stk[watchOff vs2.watch_vec repl.toNat +
                watchSize vsM.watch_vec repl.toNat + 1]? = some cref := fun hok => by
            obtain ⟨_, _, hsz, hpre, hs0, hs1⟩ := hok_t hok
            exact ⟨hsz, hpre, hs0, hs1 rfl⟩
          have hok_f2 : ok = false →
              watchSize vs2.watch_vec repl.toNat = watchSize vsM.watch_vec repl.toNat ∧
              ∀ k < watchSize vsM.watch_vec repl.toNat,
                vs2.watch_stk[watchOff vs2.watch_vec repl.toNat + k]? =
                  vsM.watch_stk[watchOff vsM.watch_vec repl.toNat + k]? :=
            fun hok => (hok_f hok).1 hrep_MM
          have hpw := pushWatch_preserves_watches (F_cur := F_cur) (wl := hM.wlen.toNat)
            (wl' := h2.wlen.toNat) (ar := vsM.arena) (wvec := vsM.watch_vec)
            (wstk := vsM.watch_stk) (wvec' := vs2.watch_vec) (wstk' := vs2.watch_stk)
            (rw := repl.toNat) (ow := other) (cr := cref) (ok := ok)
            (skip_lit := notLit32.toNat) (hcv2 ▸ hlay2') hrep_M hox.other_flag hox.cref_lt31
            hcr_ref_M hoth_for_sw hok_t2 hok_f2
          have hsw2_raw := hpw.2 hox.repl_ne_not hnot_M
            (watchOff vsM.watch_vec notLit32.toNat)
            (watchOff vsM.watch_vec notLit32.toNat + (st.q.toNat - off))
            (watchOff vsM.watch_vec notLit32.toNat + (st.p.toNat - off))
            (watchOff vsM.watch_vec notLit32.toNat + (end_v - off)) hmid.hswM
          have hsw2 : SplitWatchesInv F_cur h2.cur_vars.toNat h2.arena_len.toNat h2.wlen.toNat
              vs2.arena vs2.watch_vec vs2.watch_stk notLit32.toNat
              (watchOff vs2.watch_vec notLit32.toNat)
              (watchOff vs2.watch_vec notLit32.toNat + (st.q.toNat - off))
              (watchOff vs2.watch_vec notLit32.toNat + (st.p.toNat - off))
              (watchOff vs2.watch_vec notLit32.toNat + (end_v - off)) := by
            have h1 : watchOff vsM.watch_vec notLit32.toNat + (st.q.toNat - off) -
                watchOff vsM.watch_vec notLit32.toNat = st.q.toNat - off :=
              Nat.add_sub_cancel_left _ _
            have h2a : watchOff vsM.watch_vec notLit32.toNat + (st.p.toNat - off) -
                watchOff vsM.watch_vec notLit32.toNat = st.p.toNat - off :=
              Nat.add_sub_cancel_left _ _
            have h3 : watchOff vsM.watch_vec notLit32.toNat + (end_v - off) -
                watchOff vsM.watch_vec notLit32.toNat = end_v - off := Nat.add_sub_cancel_left _ _
            rw [h1, h2a, h3] at hsw2_raw
            have har2 : vs2.arena = vsM.arena := hhun2_M .arena (by decide)
            rw [hcv2, hal2, har2]; exact hsw2_raw
          have har2 : vs2.arena = vsM.arena := hhun2_M .arena (by decide)
          have har2_eq : vs2.arena = vs0.arena := hhun2 .arena (by decide)
          have hoth2 : ∀ l < 2 * h2.cur_vars.toNat, l ≠ notLit32.toNat → l ≠ repl.toNat →
              arenaWatchLargePairsOk (arenaClauseRefs vs2.arena h2.arena_len.toNat) vs2.arena 0#64
                h2.cur_vars.toNat l
                (arenaWatchLargePairs vs2.watch_stk (watchOff vs2.watch_vec l)
                  (watchSize vs2.watch_vec l)) := by
            intro l hl hne1 hne2
            obtain ⟨hsz_l, hpre_l⟩ := hoth_for_sw l (hcv2 ▸ hl) hne2
            rw [hsz_l, arenaWatchLargePairs_congr hpre_l, hcv2, hal2, har2]
            exact hmid.hothM l (hcv2 ▸ hl) hne1
          have on_oom : ok = false →
              ∀ l < 2 * h2.cur_vars.toNat, l ≠ notLit32.toNat →
                arenaWatchLargePairsOk (arenaClauseRefs vs2.arena h2.arena_len.toNat) vs2.arena
                  0#64 h2.cur_vars.toNat l
                  (arenaWatchLargePairs vs2.watch_stk (watchOff vs2.watch_vec l)
                    (watchSize vs2.watch_vec l)) := by
            intro hok l hl hne1
            by_cases hlr : l = repl.toNat
            · subst hlr
              obtain ⟨hsz_r, hpre_r⟩ := hok_f2 hok
              rw [hsz_r, arenaWatchLargePairs_congr hpre_r, hcv2, hal2, har2]
              exact hmid.hothM repl.toNat (hcv2 ▸ hl) hne1
            · exact hoth2 l hl hne1 hlr
          have on_ok : ok = true →
              ∃ ps_pre : List (BitVec 32 × BitVec 32),
                arenaWatchLargePairs vs2.watch_stk (watchOff vs2.watch_vec repl.toNat)
                    (watchSize vs2.watch_vec repl.toNat) = ps_pre ++ [(other, cref)] ∧
                cref.toNat ∉ ps_pre.map (·.2.toNat) ∧
                arenaWatchLargePairsOk (arenaClauseRefs vs0.arena h0.arena_len.toNat) vs0.arena
                  0#64 h0.cur_vars.toNat repl.toNat ps_pre := by
            intro hok
            refine ⟨arenaWatchLargePairs vsM.watch_stk (watchOff vsM.watch_vec repl.toNat)
                (watchSize vsM.watch_vec repl.toNat), ?_, hmid.hcr_notM, ?_⟩
            · obtain ⟨hsz_r, hpre_r, hw0, hw1⟩ := hok_t2 hok
              have hsl' : WatchSliceOk F_cur hM.cur_vars.toNat hM.arena_len.toNat vsM.arena
                  vs2.watch_stk repl.toNat (watchOff vs2.watch_vec repl.toNat)
                  (watchSize vsM.watch_vec repl.toNat) :=
                Dense.watchSliceOk_relocate hpre_r
                  (hmid.hswM.other_slices repl.toNat hrep_M hox.repl_ne_not)
              rw [hsz_r, arenaWatchLargePairs_append_pair hsl' hw0 hw1 hox.other_flag,
                arenaWatchLargePairs_congr hpre_r]
            · rw [← hvsM_ar, ← halM, ← hcvM]
              exact hmid.hothM repl.toNat hrep_M hox.repl_ne_not
          have hm_pack : (Eq (hMem2.At ctx.hp) ⋆ ArrSet h2 propSearchArrs vs2 ⋆ R) m2 := by
            have hrem_c : ArrSet hM (propSearchArrs.filter (· ∉ watchPushArrs)) vsM =
                ArrSet h2 (propSearchArrs.filter (· ∉ watchPushArrs)) vs2 := by
              rw [ArrSet.congr_hdr hc_h2]
              exact ArrSet.congr_vals fun a ha =>
                (hhun2_M a (by simpa using (List.mem_filter.mp ha).2)).symm
            rw [propSearchArrs_carve_watchPush h2 vs2,
              ArrSet.congr_hdr hc_M2_h2.symm (as := watchPushArrs), ← hrem_c]
            dsimp only [Rrem] at hm2
            simpa only [sep_assoc] using hm2
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact hkJ6 ok hMem2 h2 vs2 m2
                  ⟨inv, rfl, heq_M2, hb2, hl2, hhun2, hdel2.trans hmid.hdelM, hsw2, hskip2,
                    hoth2, on_oom, on_ok, hm_pack⟩

/-! ## 3. `J7` Rebase + Arena-Swap / OOM-Restore WP Proof -/

private theorem ovf_j7_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m0 m2 : Mem 64}
    {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)} {ctx : PropStaticCtx}
    {hSlice0 hMem0 h0 : FullHdr} {vsInit0 vs0 : ArrVals}
    {notLit32 w0 cref other repl : BitVec 32} {off end_v : Nat} {ri di' : BitVec 64}
    {st : PropInnerState} {hMem2 h2 : FullHdr} {vs2 : ArrVals} {pushed ovf' : Bool}
    {wstkPtr off1 p1 q1 ed1 : BitVec 64} {brkOut : Arg Val i64} {R : Mem 64 → Prop}
    {j4 : Cont [i64, i64, i64, i64, i64, i64]}
    {j1 : Cont [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool]}
    (hox : PropOvfExit mode F0 F_cur ctx hSlice0 vsInit0 hMem0 h0 vs0
      notLit32 w0 cref other repl off end_v ri st R m0)
    (hpost : OvfPostPush mode F0 F_cur ctx hSlice0 hMem0 h0 vsInit0 vs0
      notLit32 w0 cref other repl off end_v ri st hMem2 h2 vs2 pushed R m2)
    (hctx_ar : ctx.arenaPtr = h0.arena) (hwstk : wstkPtr = h2.watch_stk) (_hdi' : di' = 0#64)
    (hoff1 : off1.toNat = watchOff vs2.watch_vec notLit32.toNat)
    (hq1 : q1.toNat = off1.toNat + (st.q.toNat - off))
    (hp1 : p1.toNat = off1.toNat + (st.p.toNat - off))
    (hed1 : ed1.toNat = off1.toNat + (end_v - off))
    (hJ4 : ∀ vs3 m3,
      let hSlice3 := (h2.set_unflushed st.unfl).set_unassigned st.unass
      let st3 : PropInnerState := { st with p := p1, q := q1, di := 0#64 }
      PropInnerInv mode F0 F_cur ctx hSlice3 vs3 hMem2 notLit32 off1.toNat ed1.toNat h2 vs3 st3 →
      PropSearchHdrPres h0 h2 → PropSearchHdrPres h0 hSlice3 →
      PropSearchHdrPres hMem0 hMem2 →
      h2 = flushHdr h0 h2.wlen h2.wusable →
      hMem2 = (hMem0.set_wlen h2.wlen).set_wusable h2.wusable →
      ArenaPermEq h0.arena_len.toNat vs0.arena vs3.arena →
      PropTrailExt h0 h2 vs0 vs3 → PropTrailRsnsPres h0 vs0 vs3 →
      PropValsLvlPres h0 vs0 vs3 →
      (∀ a, a ∉ propSearchArrs → vs3.get a = vs0.get a) →
      vs3.delayed = vs0.delayed →
      ed1.toNat - p1.toNat = end_v - st.p.toNat →
      (Eq (hMem2.At ctx.hp) ⋆ ArrSet h2 propSearchArrs vs3 ⋆ R) m3 →
      wp Γ Q X (Expr.jump j4 (Arg.var off1, Arg.var p1, Arg.var q1, Arg.var ed1,
        Arg.var di', brkOut, ())) m3)
    (hJ1 : ∀ vs3 m3,
      ArrLensOk h2 propSearchArrs vs3 →
      SplitWatchesInv F_cur h2.cur_vars.toNat h2.arena_len.toNat h2.wlen.toNat
        vs3.arena vs3.watch_vec vs3.watch_stk notLit32.toNat off1.toNat (q1.toNat + 2)
        p1.toNat ed1.toNat →
      SplitLargePairsOk h2.cur_vars.toNat h2.arena_len.toNat 0#64 vs3.arena vs3.watch_stk
        notLit32.toNat off1.toNat (q1.toNat + 2) p1.toNat ed1.toNat →
      (∀ l < 2 * h2.cur_vars.toNat, l ≠ notLit32.toNat →
        arenaWatchLargePairsOk (arenaClauseRefs vs3.arena h2.arena_len.toNat) vs3.arena 0#64
          h2.cur_vars.toNat l
          (arenaWatchLargePairs vs3.watch_stk (watchOff vs3.watch_vec l)
            (watchSize vs3.watch_vec l))) →
      (∀ a, a ∉ propSearchArrs → vs3.get a = vs0.get a) →
      vs3.arena = vs0.arena → vs3.delayed = vs0.delayed →
      vs3.trail = vs0.trail → vs3.values = vs0.values → vs3.level = vs0.level →
      vs3.reason = vs0.reason → vs3.trail_pos = vs0.trail_pos →
      vs3.glue_used = vs0.glue_used →
      (q1 + 2#64).toNat = q1.toNat + 2 →
      (Eq (hMem2.At ctx.hp) ⋆ ArrSet h2 propSearchArrs vs3 ⋆ R) m3 →
      wp Γ Q X (Expr.jump j1 (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl,
        Arg.var st.ticks, Arg.var off1, Arg.var p1, Arg.var (q1 + 2#64), Arg.var ed1,
        Arg.var di', Arg.imm 2, Arg.var ovf', ())) m3) :
    wp Γ Q X
      (ovfRebaseTailExpr ctx wstkPtr notLit32 st.tend st.unass st.unfl st.ticks ovf' repl
        other cref ri di' brkOut pushed off1 p1 q1 ed1 j4 j1) m2 := by
  unfold ovfRebaseTailExpr
  have inv := hpost.inv0
  have hcv2 : h2.cur_vars = h0.cur_vars := by rw [hpost.heqh2]; rfl
  have hal2 : h2.arena_len = h0.arena_len := by rw [hpost.heqh2]; rfl
  have har_ptr2 : ctx.arenaPtr = h2.arena := by rw [hpost.heqh2]; exact hctx_ar
  have hun2_wp : ∀ a, a ∉ watchPushArrs → vs2.get a = vs0.get a := fun a ha => by
    by_cases hda : a = .delayed
    · subst hda; exact hpost.hdel2
    · exact hpost.hun2 a (fun hd =>
        ha (by cases a <;> first | exact False.elim (hda rfl) | decide |
          exact False.elim (by simp [delayedFlushArrs] at hd)))
  have har_eq2 : vs2.arena = vs0.arena := hun2_wp .arena (by decide)
  have hnot_lt0 : notLit32.toNat < 2 * h0.cur_vars.toNat := inv.not_lt
  have hsw2' : SplitWatchesInv F_cur h2.cur_vars.toNat h2.arena_len.toNat h2.wlen.toNat
      vs2.arena vs2.watch_vec vs2.watch_stk notLit32.toNat off1.toNat q1.toNat p1.toNat
      ed1.toNat := by
    have h := hpost.hsw2
    rw [← hoff1] at h
    rw [← hq1, ← hp1, ← hed1] at h
    exact h
  cases pushed
  · have hws_len2 : vs2.watch_stk.length = h2.wcap.toNat := hpost.hl2 .watch_stk (by decide)
    have hq_ge1 : off1.toNat ≤ q1.toNat := hsw2'.q_ge
    have hp_le1 : p1.toNat ≤ ed1.toNat := hsw2'.p_le_end
    have hed_le_wl : ed1.toNat ≤ h2.wlen.toNat :=
      SplitWatchesInv.end_le_wlen hsw2' (hcv2 ▸ hnot_lt0)
    have hwl_le_wc := hpost.hb2.dense.wlen_le
    have hwc_lt32 := propSearchHdrBounds_wcap_lt32 hpost.hb2
    have hq2_le : q1.toNat + 2 ≤ p1.toNat := by
      have := inv.split_w.q_ge; have := hox.q_add2_le_p; omega
    have hq1_lt : q1.toNat + 1 < vs2.watch_stk.length := by omega
    have hq1_lt61 : q1.toNat < 2 ^ 61 := by omega
    have hq1p1_eq : (q1 + 1#64).toNat = q1.toNat + 1 := bv64_add1_toNat (by omega)
    have hq1p1_lt61 : (q1 + 1#64).toNat < 2 ^ 61 := by omega
    have hq1p2_eq : (q1 + 2#64).toNat = q1.toNat + 2 := bv64_add2_toNat (by omega)
    have hm_carve := ovf_carve_wstk hwstk hpost.mem
    let ws3 := (vs2.watch_stk.set q1.toNat other).set (q1.toNat + 1) cref
    let vs3 := vs2.set .watch_stk ws3
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hpres_ws : ∀ a, a ∉ [.watch_stk] → vs3.get a = vs2.get a := fun a ha => by
            dsimp only [vs3]
            cases a <;> first | exact False.elim (ha (by decide)) | rfl
          have hrst := ovf_oom_restore_invs hcv2 hal2 hun2_wp hpost.hl2 hnot_lt0 hox.cref_ref
            hox.cref_lt31 hox.cref_ng hox.ar_lits.1 hox.other_lt hox.other_flag
            hox.cref_not_pref hox.cref_not_rem inv.split_w inv.split_pairs hoff1 hq1 hp1 hed1
            hq2_le hq1_lt hsw2' hpost.hskip2 (hpost.on_oom rfl)
          have h_unown3 : ∀ a, a ∉ propSearchArrs → vs3.get a = vs0.get a := fun a ha => by
            have ha1 : a ∉ [.watch_stk] := fun h => ha (by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; decide)
            have ha2 : a ∉ delayedFlushArrs := fun h => ha (delayedFlushArrs_subset_propSearch h)
            exact (hpres_ws a ha1).trans (hpost.hun2 a ha2)
          refine hJ1 vs3 _ hrst.1 hrst.2.1 hrst.2.2.1 hrst.2.2.2 h_unown3
            (by dsimp only [vs3, ArrVals.set]; exact har_eq2)
            (by dsimp only [vs3, ArrVals.set]; exact hpost.hdel2)
            (by dsimp only [vs3, ArrVals.set]; exact hpost.hun2 .trail (by decide))
            (by dsimp only [vs3, ArrVals.set]; exact hpost.hun2 .values (by decide))
            (by dsimp only [vs3, ArrVals.set]; exact hpost.hun2 .level (by decide))
            (by dsimp only [vs3, ArrVals.set]; exact hpost.hun2 .reason (by decide))
            (by dsimp only [vs3, ArrVals.set]; exact hpost.hun2 .trail_pos (by decide))
            (by dsimp only [vs3, ArrVals.set]; exact hpost.hun2 .glue_used (by decide))
            hq1p2_eq (pack_wstk2 (h := h2) vs2 vs3 hwstk hpres_ws rfl rfl rfl (by framecalc))
  · obtain ⟨ps_pre, hps_eq, hcr_pre, hps_ok⟩ := hpost.on_ok rfl
    have har_len0 : vs0.arena.length = h0.arena_cap.toNat := inv.lens .arena (by decide)
    have har_len2 : vs2.arena.length = h2.arena_cap.toNat := hpost.hl2 .arena (by decide)
    have hwf := inv.nw.arena.refs_wf cref.toNat hox.cref_ref
    have hwf_sz := hwf.2.1
    have hwf_n : cref.toNat + 3 + arenaClauseSize (emptyWatchArrs h0 vs0).arena cref.toNat ≤
        arenaNextOff (emptyWatchArrs h0 vs0).arena h0.arena_len.toNat cref.toNat := hwf.2.2.1
    have hwf_al : arenaNextOff (emptyWatchArrs h0 vs0).arena h0.arena_len.toNat cref.toNat ≤
        h0.arena_len.toNat := hwf.2.2.2.1
    have h_al_cap := inv.bounds.dense.arena_len_le
    have hac_lt32 := propSearchHdrBounds_arena_cap_lt32 inv.bounds
    have hc3_lt : cref.toNat + 3 < vs2.arena.length := by
      have hsz : 3 ≤ arenaClauseSize (emptyWatchArrs h0 vs0).arena cref.toNat := hwf_sz
      rw [har_eq2, har_len0]; omega
    have hc4_lt : cref.toNat + 4 < vs2.arena.length := by
      have hsz : 3 ≤ arenaClauseSize (emptyWatchArrs h0 vs0).arena cref.toNat := hwf_sz
      rw [har_eq2, har_len0]; omega
    have hcri_lt : cref.toNat + 3 + ri.toNat < vs2.arena.length := by
      have : ri.toNat < arenaClauseSize (emptyWatchArrs h0 vs0).arena cref.toNat := hox.ri_lt
      rw [har_eq2, har_len0]; omega
    have hcr64 : (BitVec.setWidth 64 cref).toNat = cref.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := cref.isLt; omega)]
    have hc3_eq : (BitVec.setWidth 64 cref + 3#64).toNat = cref.toNat + 3 := by
      rw [bv64_add3_toNat (by rw [hcr64]; rw [har_eq2, har_len0] at hc3_lt; omega), hcr64]
    have hc4_eq : (BitVec.setWidth 64 cref + 3#64 + 1#64).toNat = cref.toNat + 4 := by
      rw [bv64_add1_toNat (by rw [hc3_eq]; rw [har_eq2, har_len0] at hc4_lt; omega), hc3_eq]
    have hcri_eq : (BitVec.setWidth 64 cref + 3#64 + ri).toNat = cref.toNat + 3 + ri.toNat := by
      rw [BitVec.toNat_add, hc3_eq, Nat.mod_eq_of_lt (by rw [har_eq2, har_len0] at hcri_lt; omega)]
    have hc3_lt61 : (BitVec.setWidth 64 cref + 3#64).toNat < 2 ^ 61 := by
      rw [hc3_eq]; rw [har_eq2, har_len0] at hc3_lt; omega
    have hc4_lt61 : (BitVec.setWidth 64 cref + 3#64 + 1#64).toNat < 2 ^ 61 := by
      rw [hc4_eq]; rw [har_eq2, har_len0] at hc4_lt; omega
    have hcri_lt61 : (BitVec.setWidth 64 cref + 3#64 + ri).toNat < 2 ^ 61 := by
      rw [hcri_eq]; rw [har_eq2, har_len0] at hcri_lt; omega
    have hm_carve := arrSet_carve_ar har_ptr2 hpost.mem
    let ar3 := ((vs2.arena.set (cref.toNat + 3) other).set (cref.toNat + 4) repl).set
      (cref.toNat + 3 + ri.toNat) notLit32
    let vs3 := vs2.set .arena ar3
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hpres_ar : ∀ a, a ∉ [.arena] → vs3.get a = vs2.get a := fun a ha => by
            dsimp only [vs3]
            cases a <;> first | exact False.elim (ha (by decide)) | rfl
          have hswp := ovf_swap_preserves_inv inv hox.cref_ref hox.cref_ng ⟨hox.ri_ge2, hox.ri_lt⟩
            hox.ar_lits.2 hox.ar_lits.1 hox.repl_lt hox.repl_ne_not hox.other_lt hox.other_flag
            hox.cref_not_pref hox.cref_not_rem ps_pre hps_eq hcr_pre hps_ok hpost.heqh2
            hpost.heqM2 hpost.hb2 hpost.hl2 hun2_wp hoff1 hq1 hp1 hed1 hsw2' hpost.hskip2
            hpost.hoth2
          refine hJ4 vs3 _ hswp.1 hswp.2.1 hswp.2.2.1 hswp.2.2.2.1 hpost.heqh2 hpost.heqM2
            hswp.2.2.2.2.2.1 hswp.2.2.2.2.2.2.1 hswp.2.2.2.2.2.2.2.1
            hswp.2.2.2.2.2.2.2.2.2.2 hswp.2.2.2.2.2.2.2.2.1
            hswp.2.2.2.2.2.2.2.2.2.1
            (by have := inv.split_w.q_ge; have := inv.split_w.q_le_p; have := inv.split_w.p_le_end
                rw [hed1, hp1]; omega)
            (pack_ar3_only (h := h2) vs2 vs3 har_ptr2 hpres_ar rfl rfl rfl rfl (by framecalc))

private theorem ovfRebaseStepExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m0 m2 : Mem 64}
    {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)} {ctx : PropStaticCtx}
    {hSlice0 hMem0 h0 : FullHdr} {vsInit0 vs0 : ArrVals}
    {notLit32 w0 cref other repl : BitVec 32} {off end_v : Nat} {ri di' : BitVec 64}
    {st : PropInnerState} {hMem2 h2 : FullHdr} {vs2 : ArrVals} {pushed ovf' : Bool}
    {wstkPtr nl64 offArg p2 q ed : BitVec 64} {brkOut : Arg Val i64} {R : Mem 64 → Prop}
    {j4 : Cont [i64, i64, i64, i64, i64, i64]}
    {j1 : Cont [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool]}
    (hox : PropOvfExit mode F0 F_cur ctx hSlice0 vsInit0 hMem0 h0 vs0
      notLit32 w0 cref other repl off end_v ri st R m0)
    (hpost : OvfPostPush mode F0 F_cur ctx hSlice0 hMem0 h0 vsInit0 vs0
      notLit32 w0 cref other repl off end_v ri st hMem2 h2 vs2 pushed R m2)
    (hctx_ar : ctx.arenaPtr = h0.arena) (hctx_wv : ctx.wvecPtr = h0.watch_vec)
    (hwstk : wstkPtr = h2.watch_stk) (hnl64 : nl64.toNat = 2 * notLit32.toNat)
    (hoff_eq : offArg.toNat = off) (hp2_eq : p2 = st.p) (hq_eq : q = st.q)
    (hed_eq : ed.toNat = end_v) (hdi' : di' = 0#64)
    (hJ4 : ∀ vs3 m3 (off1 p1 q1 ed1 : BitVec 64),
      let hSlice3 := (h2.set_unflushed st.unfl).set_unassigned st.unass
      let st3 : PropInnerState := { st with p := p1, q := q1, di := 0#64 }
      PropInnerInv mode F0 F_cur ctx hSlice3 vs3 hMem2 notLit32 off1.toNat ed1.toNat h2 vs3 st3 →
      PropSearchHdrPres h0 h2 → PropSearchHdrPres h0 hSlice3 →
      PropSearchHdrPres hMem0 hMem2 →
      h2 = flushHdr h0 h2.wlen h2.wusable →
      hMem2 = (hMem0.set_wlen h2.wlen).set_wusable h2.wusable →
      ArenaPermEq h0.arena_len.toNat vs0.arena vs3.arena →
      PropTrailExt h0 h2 vs0 vs3 → PropTrailRsnsPres h0 vs0 vs3 →
      PropValsLvlPres h0 vs0 vs3 →
      (∀ a, a ∉ propSearchArrs → vs3.get a = vs0.get a) →
      vs3.delayed = vs0.delayed →
      ed1.toNat - p1.toNat = end_v - st.p.toNat →
      (Eq (hMem2.At ctx.hp) ⋆ ArrSet h2 propSearchArrs vs3 ⋆ R) m3 →
      wp Γ Q X (Expr.jump j4 (Arg.var off1, Arg.var p1, Arg.var q1, Arg.var ed1,
        Arg.var di', brkOut, ())) m3)
    (hJ1 : ∀ vs3 m3 (off1 p1 q1 ed1 : BitVec 64),
      ArrLensOk h2 propSearchArrs vs3 →
      SplitWatchesInv F_cur h2.cur_vars.toNat h2.arena_len.toNat h2.wlen.toNat
        vs3.arena vs3.watch_vec vs3.watch_stk notLit32.toNat off1.toNat (q1.toNat + 2)
        p1.toNat ed1.toNat →
      SplitLargePairsOk h2.cur_vars.toNat h2.arena_len.toNat 0#64 vs3.arena vs3.watch_stk
        notLit32.toNat off1.toNat (q1.toNat + 2) p1.toNat ed1.toNat →
      (∀ l < 2 * h2.cur_vars.toNat, l ≠ notLit32.toNat →
        arenaWatchLargePairsOk (arenaClauseRefs vs3.arena h2.arena_len.toNat) vs3.arena 0#64
          h2.cur_vars.toNat l
          (arenaWatchLargePairs vs3.watch_stk (watchOff vs3.watch_vec l)
            (watchSize vs3.watch_vec l))) →
      (∀ a, a ∉ propSearchArrs → vs3.get a = vs0.get a) →
      vs3.arena = vs0.arena → vs3.delayed = vs0.delayed →
      vs3.trail = vs0.trail → vs3.values = vs0.values → vs3.level = vs0.level →
      vs3.reason = vs0.reason → vs3.trail_pos = vs0.trail_pos →
      vs3.glue_used = vs0.glue_used →
      (q1 + 2#64).toNat = q1.toNat + 2 →
      (Eq (hMem2.At ctx.hp) ⋆ ArrSet h2 propSearchArrs vs3 ⋆ R) m3 →
      wp Γ Q X (Expr.jump j1 (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl,
        Arg.var st.ticks, Arg.var off1, Arg.var p1, Arg.var (q1 + 2#64), Arg.var ed1,
        Arg.var di', Arg.imm 2, Arg.var ovf', ())) m3) :
    wp Γ Q X
      (ovfRebaseStepExpr ctx wstkPtr nl64 notLit32 st.tend st.unass st.unfl st.ticks offArg p2
        q ed ovf' repl other cref ri di' brkOut pushed j4 j1) m2 := by
  unfold ovfRebaseStepExpr
  have inv := hpost.inv0
  have hcv2 : h2.cur_vars = h0.cur_vars := by rw [hpost.heqh2]; rfl
  have hwv_ptr2 : ctx.wvecPtr = h2.watch_vec := by rw [hpost.heqh2]; exact hctx_wv
  have hwv_len2 : vs2.watch_vec.length = 4 * h2.max_vars.toNat := hpost.hl2 .watch_vec (by decide)
  have hmv_lt32 := propSearchHdrBounds_max_vars_lt32 hpost.hb2
  have hcur_le2 := hpost.hb2.dense.cur_vars_le
  have hnot_lt2 : notLit32.toNat < 2 * h2.cur_vars.toNat := by rw [hcv2]; exact inv.not_lt
  have hnl_bd : nl64.toNat < vs2.watch_vec.length := by omega
  have hnl_lt61 : nl64.toNat < 2 ^ 61 := by omega
  have hm_carve := arrSet_carve_wvec_r hwv_ptr2 hpost.mem
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hm_pack : (Eq (hMem2.At ctx.hp) ⋆ ArrSet h2 propSearchArrs vs2 ⋆ R) m2 :=
          arrSet_pack_wvec_r hwv_ptr2 (by framecalc)
        let St7 := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64
        let Inv7 : St7 → Mem 64 → Prop := fun (off1, p1, q1, ed1) m' =>
          m' = m2 ∧ off1.toNat = watchOff vs2.watch_vec notLit32.toNat ∧
          q1.toNat = off1.toNat + (st.q.toNat - off) ∧
          p1.toNat = off1.toNat + (st.p.toNat - off) ∧
          ed1.toNat = off1.toNat + (end_v - off)
        refine wp_join_state (ts := [i64, i64, i64, i64]) (α := St7)
          (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2, ())) Inv7 ?_ ?_
        · intro J7 ⟨off1, p1, q1, ed1⟩ m' ⟨hm', hoff1, hq1, hp1, hed1⟩
          subst m'
          rw [Blocks.get_here]
          exact ovf_j7_tail_wp hox hpost hctx_ar hwstk hdi' hoff1 hq1 hp1 hed1
            (fun vs3 m3 hi3 hp02 hp0s hpM heqh heqM hpm hte hrs hvlp hun hdl hsub hm3 =>
              hJ4 vs3 m3 off1 p1 q1 ed1 hi3 hp02 hp0s hpM heqh heqM hpm hte hrs hvlp hun hdl hsub
                hm3)
            (fun vs3 m3 hl hsw hsp hwlp hun har hdl htr hvl hlv hrs htp hgu hq2 hm3 =>
              hJ1 vs3 m3 off1 p1 q1 ed1 hl hsw hsp hwlp hun har hdl htr hvl hlv hrs htp hgu hq2 hm3)
        · intro J7 hJ7
          let noff32 := vs2.watch_vec[nl64.toNat]'hnl_bd
          let noff : BitVec 64 := BitVec.setWidth 64 noff32
          have hnoff_eq : noff.toNat = watchOff vs2.watch_vec notLit32.toNat := by
            dsimp only [noff, noff32, watchOff]
            rw [← hnl64, List.getElem?_eq_getElem hnl_bd, Option.getD_some,
              BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := noff32.isLt; omega)]
          have hq_ge0 := inv.split_w.q_ge
          have hq_le0 := inv.split_w.q_le_p
          have hp_le0 := inv.split_w.p_le_end
          have hed_le_wl2 := SplitWatchesInv.end_le_wlen hpost.hsw2 hnot_lt2
          have hwc_lt32 := propSearchHdrBounds_wcap_lt32 hpost.hb2
          have hwl_le_wc2 := hpost.hb2.dense.wlen_le
          have hsz2_eq := hpost.hsw2.sz_eq
          have hsz2_pos := hpost.hsw2.sz_pos
          have hnoff_add_end : noff.toNat + (end_v - off) ≤ h2.wlen.toNat := by
            rw [hnoff_eq]; exact hed_le_wl2
          sym =>
            fsteps_nogrp
            · ftactic =>
                subst hp2_eq hq_eq
                have hdq : (st.q - offArg).toNat = st.q.toNat - off := by
                  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hoff_eq]
                have hdp : (st.p - offArg).toNat = st.p.toNat - off := by
                  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hoff_eq]
                have hde : (ed - offArg).toNat = end_v - off := by
                  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hoff_eq, hed_eq]
                have hq1_e : (noff + (st.q - offArg)).toNat = noff.toNat + (st.q.toNat - off) := by
                  rw [BitVec.toNat_add, hdq, Nat.mod_eq_of_lt (by omega)]
                have hp1_e : (noff + (st.p - offArg)).toNat = noff.toNat + (st.p.toNat - off) := by
                  rw [BitVec.toNat_add, hdp, Nat.mod_eq_of_lt (by omega)]
                have hed1_e : (noff + (ed - offArg)).toNat = noff.toNat + (end_v - off) := by
                  rw [BitVec.toNat_add, hde, Nat.mod_eq_of_lt (by omega)]
                exact hJ7 (noff, noff + (st.p - offArg), noff + (st.q - offArg),
                    noff + (ed - offArg))
                  m2 ⟨rfl, hnoff_eq, by rw [hq1_e, hnoff_eq], by rw [hp1_e, hnoff_eq],
                    by rw [hed1_e, hnoff_eq]⟩
            · ftactic =>
                have heq_noff : noff = offArg := by assumption
                subst hp2_eq hq_eq
                have hoff_w : offArg.toNat = watchOff vs2.watch_vec notLit32.toNat := by
                  rw [← heq_noff, hnoff_eq]
                exact hJ7 (offArg, st.p, st.q, ed) m2
                  ⟨rfl, hoff_w, by omega, by omega, by omega⟩

/-! ## 4. `J3` Overflow Handler & `J1` Tail Bridge -/

public theorem ovfFlushHandleExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)} {ctx : PropStaticCtx}
    {hSlice0 hMem0 h0 : FullHdr} {vsInit0 vs0 : ArrVals}
    {notLit32 w0 cref other repl : BitVec 32} {off end_v : Nat} {ri : BitVec 64}
    {st : PropInnerState} {wstkPtr nl64 offArg p2 q ed di : BitVec 64}
    {brkOut : Arg Val i64} {ovf' : Bool} {R : Mem 64 → Prop}
    {j4 : Cont [i64, i64, i64, i64, i64, i64]}
    {j1 : Cont [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool]}
    (hFlushWatches : Γ.Has "kissat_flush_delayed_watches" flushDelayedWatchesSpec)
    (hPushOvf : Γ.Has "kissat_propagate_watch_overflow" propagateWatchOverflowSpec)
    (hctx_ar : ctx.arenaPtr = h0.arena) (hctx_wv : ctx.wvecPtr = h0.watch_vec)
    (hwstk : wstkPtr = h0.watch_stk) (hnl64 : nl64.toNat = 2 * notLit32.toNat)
    (hoff_eq : offArg.toNat = off) (hp2_eq : p2 = st.p) (hq_eq : q = st.q)
    (hed_eq : ed.toNat = end_v) (hdi_eq : di = st.di)
    (hTrue : ovf' = true →
      PropOvfExit mode F0 F_cur ctx hSlice0 vsInit0 hMem0 h0 vs0 notLit32 w0 cref other repl
        off end_v ri st R m)
    (hFalse : ovf' = false →
      wp Γ Q X (Expr.jump j4 (Arg.var offArg, Arg.var p2, Arg.var q, Arg.var ed,
        Arg.var di, brkOut, ())) m)
    (hJ4 : ∀ (hMem2 h2 : FullHdr) (vs3 : ArrVals) (m3 : Mem 64) (off1 p1 q1 ed1 : BitVec 64),
      ovf' = true →
      let hSlice3 := (h2.set_unflushed st.unfl).set_unassigned st.unass
      let st3 : PropInnerState := { st with p := p1, q := q1, di := 0#64 }
      PropInnerInv mode F0 F_cur ctx hSlice3 vs3 hMem2 notLit32 off1.toNat ed1.toNat h2 vs3 st3 →
      PropSearchHdrPres h0 h2 → PropSearchHdrPres h0 hSlice3 →
      PropSearchHdrPres hMem0 hMem2 →
      h2 = flushHdr h0 h2.wlen h2.wusable →
      hMem2 = (hMem0.set_wlen h2.wlen).set_wusable h2.wusable →
      ArenaPermEq h0.arena_len.toNat vs0.arena vs3.arena →
      PropTrailExt h0 h2 vs0 vs3 → PropTrailRsnsPres h0 vs0 vs3 →
      PropValsLvlPres h0 vs0 vs3 →
      (∀ a, a ∉ propSearchArrs → vs3.get a = vs0.get a) →
      vs3.delayed = vs0.delayed →
      ed1.toNat - p1.toNat = end_v - st.p.toNat →
      (Eq (hMem2.At ctx.hp) ⋆ ArrSet h2 propSearchArrs vs3 ⋆ R) m3 →
      wp Γ Q X (Expr.jump j4 (Arg.var off1, Arg.var p1, Arg.var q1, Arg.var ed1,
        Arg.var 0#64, brkOut, ())) m3)
    (hJ1 : ∀ (hMem2 h2 : FullHdr) (vs3 : ArrVals) (m3 : Mem 64) (off1 p1 q1 ed1 : BitVec 64),
      ovf' = true →
      h2 = flushHdr h0 h2.wlen h2.wusable →
      hMem2 = (hMem0.set_wlen h2.wlen).set_wusable h2.wusable →
      PropSearchHdrBounds h2 → ArrLensOk h2 propSearchArrs vs3 →
      SplitWatchesInv F_cur h2.cur_vars.toNat h2.arena_len.toNat h2.wlen.toNat
        vs3.arena vs3.watch_vec vs3.watch_stk notLit32.toNat off1.toNat (q1.toNat + 2)
        p1.toNat ed1.toNat →
      SplitLargePairsOk h2.cur_vars.toNat h2.arena_len.toNat 0#64 vs3.arena vs3.watch_stk
        notLit32.toNat off1.toNat (q1.toNat + 2) p1.toNat ed1.toNat →
      (∀ l < 2 * h2.cur_vars.toNat, l ≠ notLit32.toNat →
        arenaWatchLargePairsOk (arenaClauseRefs vs3.arena h2.arena_len.toNat) vs3.arena 0#64
          h2.cur_vars.toNat l
          (arenaWatchLargePairs vs3.watch_stk (watchOff vs3.watch_vec l)
            (watchSize vs3.watch_vec l))) →
      (∀ a, a ∉ propSearchArrs → vs3.get a = vs0.get a) →
      vs3.arena = vs0.arena → vs3.delayed = vs0.delayed →
      vs3.trail = vs0.trail → vs3.values = vs0.values → vs3.level = vs0.level →
      vs3.reason = vs0.reason → vs3.trail_pos = vs0.trail_pos →
      vs3.glue_used = vs0.glue_used →
      (q1 + 2#64).toNat = q1.toNat + 2 →
      (Eq (hMem2.At ctx.hp) ⋆ ArrSet h2 propSearchArrs vs3 ⋆ R) m3 →
      wp Γ Q X (Expr.jump j1 (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl,
        Arg.var st.ticks, Arg.var off1, Arg.var p1, Arg.var (q1 + 2#64), Arg.var ed1,
        Arg.var 0#64, Arg.imm 2, Arg.var ovf', ())) m3) :
    wp Γ Q X
      (ovfFlushHandleExpr ctx wstkPtr nl64 notLit32 st.tend st.unass st.unfl st.ticks offArg p2
        q ed di brkOut ovf' repl other cref ri j4 j1) m := by
  unfold ovfFlushHandleExpr
  cases hovf : ovf'
  · sym => fsteps_nogrp; · ftactic => exact hFalse hovf
  · have hox := hTrue hovf
    sym =>
      fsteps_nogrp
      · ftactic =>
          let St5 := BitVec 64 × Bool × FullHdr × FullHdr × ArrVals
          let Inv5 : St5 → Mem 64 → Prop := fun (di', fok, hMemM, hM, vsM) mM =>
            di' = 0#64 ∧
            OvfMidInv mode F0 F_cur ctx hSlice0 hMem0 h0 vsInit0 vs0 notLit32 w0 cref other repl
              off end_v ri st hMemM hM vsM fok R mM
          refine wp_join_state (ts := [i64, Ty.bool]) (α := St5)
            (fun s => (s.1, s.2.1, ())) Inv5 ?_ ?_
          · intro J5 ⟨di', fok, hMemM, hM, vsM⟩ mM ⟨hdi', hmid⟩
            rw [Blocks.get_here]
            let St6 := Bool × FullHdr × FullHdr × ArrVals
            let Inv6 : St6 → Mem 64 → Prop := fun (pushed, hMem2, h2, vs2) m2 =>
              OvfPostPush mode F0 F_cur ctx hSlice0 hMem0 h0 vsInit0 vs0 notLit32 w0 cref other repl
                off end_v ri st hMem2 h2 vs2 pushed R m2
            refine wp_join_state (ts := [Ty.bool]) (α := St6) (fun s => (s.1, ())) Inv6 ?_ ?_
            · intro J6 ⟨pushed, hMem2, h2, vs2⟩ m2 hpost
              rw [Blocks.get_here]
              have hwstk2 : wstkPtr = h2.watch_stk := by rw [hpost.heqh2]; exact hwstk
              exact ovfRebaseStepExpr_wp hox hpost hctx_ar hctx_wv hwstk2 hnl64 hoff_eq hp2_eq hq_eq
                hed_eq hdi'
                (fun vs3 m3 off1 p1 q1 ed1 hi3 hp02 hp0s hpM heqh heqM hpm hte hrs hvlp hun hdl hsub
                    hm3 => by
                  rw [hdi']
                  exact hJ4 hMem2 h2 vs3 m3 off1 p1 q1 ed1 hovf hi3 hp02 hp0s hpM heqh heqM hpm hte
                    hrs hvlp hun hdl hsub hm3)
                (fun vs3 m3 off1 p1 q1 ed1 hl hsw hsp hwlp hun har hdl htr hvl hlv hrs htp hgu hq2
                    hm3 => by
                  rw [hdi', ← hovf]
                  exact hJ1 hMem2 h2 vs3 m3 off1 p1 q1 ed1 hovf hpost.heqh2 hpost.heqM2 hpost.hb2 hl
                    hsw hsp hwlp hun har hdl htr hvl hlv hrs htp hgu hq2 hm3)
            · intro J6 hJ6
              exact ovf_call_push_wp hPushOvf hox hmid fun pushed hMem2 h2 vs2 m2 hpost =>
                hJ6 (pushed, hMem2, h2, vs2) m2 hpost
          · intro J5 hJ5
            rw [hdi_eq]
            exact ovf_call_flush_wp hFlushWatches hox fun di' fok hMemM hM vsM mM hdi' hmid =>
              hJ5 (di', fok, hMemM, hM, vsM) mM ⟨hdi', hmid⟩

end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
