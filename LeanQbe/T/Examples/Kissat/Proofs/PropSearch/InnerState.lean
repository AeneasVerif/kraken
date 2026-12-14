/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.WatchFlushHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.WitnessHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.ArenaSplitHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerHelpers
import LeanQbe.T.Logic.Arith

/-!
# Shared Inner Watch-Scan Invariants & Exit States (`PropSearch/InnerState.lean`)

Holds `PropInnerInv`, `PropConflictExit`, `PropOvfExit`, and pure watch-slice preservation
lemmas shared across `InnerBin`, `InnerLargeHelpers`, `InnerLarge`, `InnerLoop`, and
`PostOvf*` so independent inner-loop proof slices elaborate in parallel.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.PropSearch

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Watch

/-- Unified invariant maintained across every iteration of the inner watch scan `J_322`.
`hSlice` / `vs0` are the header and arrays at the start of the current watch slice (`J_282`);
`hMem` is the fixed header in RAM at `Eq (hMem.At ctx.hp)` during non-conflict steps. -/
public structure PropInnerInv (mode : PropSearchMode) (F0 : CNF Nat) (F_cur : List (List Nat))
    (ctx : PropStaticCtx) (hSlice : FullHdr) (vs0 : ArrVals) (hMem : FullHdr)
    (notLit32 : BitVec 32) (off end_v : Nat) (h : FullHdr) (vs : ArrVals)
    (st : PropInnerState) : Prop where
  ctx_valid : ctx.Valid mode h
  cfg_mem : hSlice.CfgEq hMem
  mem_sync :
    hMem.wlen = hSlice.wlen ∧ hMem.wusable = hSlice.wusable ∧ hMem.oom = 0#64 ∧
    hMem.confl_type = hSlice.confl_type ∧ hMem.probing = hSlice.probing ∧ hMem.dense_mode = 0#64 ∧
    hMem.inconsistent = hSlice.inconsistent ∧ hMem.cur_level = hSlice.cur_level ∧
    hMem.cur_vars = hSlice.cur_vars ∧ hMem.max_vars = hSlice.max_vars ∧
    hMem.arena_len = hSlice.arena_len ∧ hMem.search_ticks = hSlice.search_ticks ∧
    hMem.confl_ref = hSlice.confl_ref
  cfg_eq : hSlice.CfgEq h
  hdr_sync :
    h.trail_end = st.tend ∧ h.cur_vars = hSlice.cur_vars ∧ h.max_vars = hSlice.max_vars ∧
    h.arena_len = hSlice.arena_len ∧ h.wlen = hSlice.wlen ∧ h.wusable = hSlice.wusable ∧
    h.cur_level = hSlice.cur_level ∧ h.dense_mode = 0#64 ∧ h.inconsistent = hSlice.inconsistent ∧
    h.oom = 0#64 ∧ h.probing = hSlice.probing ∧ h.confl_type = hSlice.confl_type ∧
    h.confl_ref = hSlice.confl_ref ∧ h.confl_lit0 = hSlice.confl_lit0 ∧
    h.confl_lit1 = hSlice.confl_lit1 ∧ h.search_ticks = hSlice.search_ticks
  hdr_pres : PropSearchHdrPres hSlice h
  mem_pres : PropSearchHdrPres hSlice hMem
  mem_tp : hMem.trail_end.toNat ≤ hMem.cur_vars.toNat ∧
    hMem.propagated.toNat ≤ hMem.trail_end.toNat
  bounds : PropSearchHdrBounds h
  lens : ArrLensOk h propSearchArrs vs
  unowned : ∀ a, a ∉ propSearchArrs → vs.get a = vs0.get a
  nw : CoreWitnessInv F0 F_cur (emptyWatchHdr h) (emptyWatchArrs h vs)
  nd : ArenaVarsNodup h.arena_len.toNat vs.arena
  srch_ok : arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena
  perm_eq : ArenaPermEq h.arena_len.toNat vs0.arena vs.arena
  trail_ext : PropTrailExt hSlice h vs0 vs
  rsns_pres : PropTrailRsnsPres hSlice vs0 vs
  vals_lvl_pres : PropValsLvlPres hSlice vs0 vs
  no_large : PropNoLarge hSlice vs0 →
    InnerNoLarge h vs notLit32.toNat off st.q.toNat st.p.toNat end_v st.di
  split_w : SplitWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
    vs.arena vs.watch_vec vs.watch_stk notLit32.toNat off st.q.toNat st.p.toNat end_v
  split_pairs : SplitLargePairsOk h.cur_vars.toNat h.arena_len.toNat 0#64 vs.arena vs.watch_stk
    notLit32.toNat off st.q.toNat st.p.toNat end_v
  other_wlp : ∀ l < 2 * h.cur_vars.toNat, l ≠ notLit32.toNat →
    arenaWatchLargePairsOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena 0#64
      h.cur_vars.toNat l
      (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l) (watchSize vs.watch_vec l))
  del_ok : DelayedWatchesOk h.cur_vars.toNat h.arena_len.toNat vs.arena vs.delayed
    (st.di.toNat / 3) notLit32.toNat
  del_pairs : DelayedWatchesPairsOk h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_vec
    vs.watch_stk vs.delayed 0 (st.di.toNat / 3) notLit32.toNat
  del_zero : hSlice.delayed_cap = 0#64 → vs.delayed = vs0.delayed
  not_lt : notLit32.toNat < 2 * h.cur_vars.toNat
  not_false : vs.values[notLit32.toNat]?.getD 0#8 = 0xFF#8
  not_lvl_ok : (vs.level[notLit32.toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat
  not_on_trail : ∃ k < st.tend.toNat, (vs.trail[k]?.getD 0#32).toNat = notLit32.toNat ^^^ 1
  unfl_eq :
    h.cur_level = 0#64 → st.unfl = hSlice.unflushed + (st.tend - hSlice.trail_end)
  unass_eq : st.unass = hSlice.unassigned - (st.tend - hSlice.trail_end)
  del_mul3 : st.di.toNat % 3 = 0
  del_bound : st.di.toNat ≤ vs.delayed.length
  del_not_rem : ∀ j < st.di.toNat / 3,
    (vs.delayed[3 * j + 2]?.getD 0#32).toNat ∉
      (arenaWatchLargePairs vs.watch_stk st.p.toNat (end_v - st.p.toNat)).map (·.2.toNat)

/-- Conflict exit postcondition produced when `innerBinStepExpr` or `innerLargeStepExpr`
breaks out of `J_322` with `stopOnConfl = true`. -/
public structure PropConflictExit (mode : PropSearchMode) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (ctx : PropStaticCtx) (hSlice : FullHdr) (vs0 : ArrVals)
    (notLit32 : BitVec 32) (off : Nat) (hMem' h' : FullHdr) (vs' : ArrVals)
    (tend unass unfl ticks p q di : BitVec 64) (R : Mem 64 → Prop) (m' : Mem 64) : Prop where
  cfg_mem : hSlice.CfgEq hMem'
  mem_sync :
    hMem'.wlen = hSlice.wlen ∧ hMem'.wusable = hSlice.wusable ∧ hMem'.oom = 0#64 ∧
    hMem'.confl_type ≠ 0#64 ∧ hMem'.probing = hSlice.probing ∧ hMem'.dense_mode = 0#64 ∧
    hMem'.inconsistent = hSlice.inconsistent ∧ hMem'.cur_level = hSlice.cur_level ∧
    hMem'.cur_vars = hSlice.cur_vars ∧ hMem'.max_vars = hSlice.max_vars ∧
    hMem'.arena_len = hSlice.arena_len ∧ hMem'.search_ticks = hSlice.search_ticks
  cfg_eq : hSlice.CfgEq h'
  hdr_sync :
    h'.trail_end = tend ∧ h'.cur_vars = hSlice.cur_vars ∧ h'.max_vars = hSlice.max_vars ∧
    h'.arena_len = hSlice.arena_len ∧ h'.wlen = hSlice.wlen ∧ h'.wusable = hSlice.wusable ∧
    h'.cur_level = hSlice.cur_level ∧ h'.dense_mode = 0#64 ∧ h'.inconsistent = hSlice.inconsistent ∧
    h'.oom = 0#64 ∧ h'.probing = hSlice.probing ∧ h'.confl_type = hMem'.confl_type ∧
    h'.confl_ref = hMem'.confl_ref ∧ h'.confl_lit0 = hMem'.confl_lit0 ∧
    h'.confl_lit1 = hMem'.confl_lit1 ∧ h'.search_ticks = hSlice.search_ticks
  hdr_pres : PropSearchHdrPres hSlice h'
  mem_pres : PropSearchHdrPres hSlice hMem'
  mem_tp : hMem'.trail_end.toNat ≤ hMem'.cur_vars.toNat ∧
    hMem'.propagated.toNat ≤ hMem'.trail_end.toNat
  bounds : PropSearchHdrBounds h'
  lens : ArrLensOk h' propSearchArrs vs'
  unowned : ∀ a, a ∉ propSearchArrs → vs'.get a = vs0.get a
  nw : CoreWitnessInv F0 F_cur (emptyWatchHdr h') (emptyWatchArrs h' vs')
  nd : ArenaVarsNodup h'.arena_len.toNat vs'.arena
  srch_ok : arenaLargeSrchOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena
  perm_eq : ArenaPermEq h'.arena_len.toNat vs0.arena vs'.arena
  trail_ext : PropTrailExt hSlice h' vs0 vs'
  rsns_pres : PropTrailRsnsPres hSlice vs0 vs'
  vals_lvl_pres : PropValsLvlPres hSlice vs0 vs'
  no_large : PropNoLarge hSlice vs0 →
    InnerNoLarge h' vs' notLit32.toNat off q.toNat p.toNat
      (off + watchSize vs'.watch_vec notLit32.toNat) di
  other_wlp : ∀ l < 2 * h'.cur_vars.toNat, l ≠ notLit32.toNat →
    arenaWatchLargePairsOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena 0#64
      h'.cur_vars.toNat l
      (arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l) (watchSize vs'.watch_vec l))
  split_w : SplitWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
    vs'.arena vs'.watch_vec vs'.watch_stk notLit32.toNat off q.toNat p.toNat
    (off + watchSize vs'.watch_vec notLit32.toNat)
  split_pairs : SplitLargePairsOk h'.cur_vars.toNat h'.arena_len.toNat 0#64 vs'.arena
    vs'.watch_stk notLit32.toNat off q.toNat p.toNat
    (off + watchSize vs'.watch_vec notLit32.toNat)
  del_ok : DelayedWatchesOk h'.cur_vars.toNat h'.arena_len.toNat vs'.arena vs'.delayed
    (di.toNat / 3) notLit32.toNat
  del_pairs : DelayedWatchesPairsOk h'.cur_vars.toNat h'.arena_len.toNat vs'.arena vs'.watch_vec
    vs'.watch_stk vs'.delayed 0 (di.toNat / 3) notLit32.toNat
  del_mul3 : di.toNat % 3 = 0
  del_bound : di.toNat ≤ vs'.delayed.length
  del_zero : hSlice.delayed_cap = 0#64 → vs'.delayed = vs0.delayed
  unfl_eq :
    h'.cur_level = 0#64 → unfl = hSlice.unflushed + (tend - hSlice.trail_end)
  unass_eq : unass = hSlice.unassigned - (tend - hSlice.trail_end)
  confl_ok : PropConflictOkW F_cur h' vs'
  not_ignored : h'.confl_type = 2#64 →
    h'.confl_ref.toNat < 0x80000000 ∧ (mode.useIgnore = true → h'.confl_ref ≠ ctx.ignore_ref)
  mem : (Eq (hMem'.At ctx.hp) ⋆ ArrSet h' propSearchArrs vs' ⋆ R) m'

/-! ## 2. `PropInnerInv` Binary Watch Preservation Helpers -/

public theorem bv64_sub_sub_one (a b c : BitVec 64) :
    (a - (b - c)) - 1#64 = a - ((b + 1#64) - c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl]
  omega

public theorem bv64_add_sub_one (a b c : BitVec 64) :
    (a + (b - c)) + 1#64 = a + ((b + 1#64) - c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl]
  omega

public theorem bv32_cur_lvl_zero_iff {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hb : PropSearchHdrBounds h)
    (hw : CoreWitnessInv F0 F_cur (emptyWatchHdr h) (emptyWatchArrs h vs))
    {ctx : PropStaticCtx} {mode : PropSearchMode} (hm : ctx.Valid mode h) :
    ctx.cur_lvl32 = 0#32 ↔ h.cur_level = 0#64 := by
  have hcl_le : h.cur_level.toNat ≤ h.trail_end.toNat := hw.cur_level_le
  have hte_le := hb.dense.trail_end_le
  have hcv_le := hb.dense.cur_vars_le
  have hmv := hb.dense.max_vars_lt
  unfold dimacsBound at hmv
  rw [hm.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hle : h.cur_level.toNat < 2 ^ 32 := by omega
  constructor
  · intro hz
    apply BitVec.eq_of_toNat_eq
    have h0 := congrArg BitVec.toNat hz
    rw [BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hle, BitVec.toNat_zero] at h0
    exact h0
  · intro hz; rw [hz]; rfl

/-- Updating `watch_stk[q]` inside `notLit`'s slice preserves `DelayedWatchesPairsOk` for all
pending delayed triples `(repl ≠ notLit)`. -/
public theorem delayedWatchesPairsOk_write_slice {cv al wl dlen not_lit off end_v q : Nat}
    {ar wvec wstk del : List (BitVec 32)} {w : BitVec 32}
    (hlay : WatchStackLayout cv wl wvec wstk) (hoff : watchOff wvec not_lit = off)
    (hsz : watchSize wvec not_lit = end_v - off) (hnot : not_lit < 2 * cv)
    (hq_ge : off ≤ q) (hq_lt : q < end_v)
    (hdok : DelayedWatchesOk cv al ar del dlen not_lit)
    (hdp : DelayedWatchesPairsOk cv al ar wvec wstk del 0 dlen not_lit) :
    DelayedWatchesPairsOk cv al ar wvec (wstk.set q w) del 0 dlen not_lit := by
  refine ⟨hdp.1, fun j hj0 hj => ?_⟩
  have ⟨hw0, hrpl_ne, hnotin, hgarb⟩ := hdp.2 j hj0 hj
  have ⟨hrpl_lt, _, _, _, _⟩ := hdok j hj
  refine ⟨hw0, hrpl_ne, ?_, hgarb⟩
  let repl := (del[3 * j]?.getD 0#32).toNat
  have hcong : arenaWatchLargePairs (wstk.set q w) (watchOff wvec repl) (watchSize wvec repl) =
      arenaWatchLargePairs wstk (watchOff wvec repl) (watchSize wvec repl) := by
    apply Dense.arenaWatchLargePairs_congr_slice
    intro k hk
    apply List.getElem?_set_ne
    have hdis := hlay.disjoint repl not_lit hrpl_lt hnot hrpl_ne (by omega)
      (by rw [hsz]; omega)
    omega
  rw [hcong]; exact hnotin

/-- Writing to `wstk[q]` inside `not_lit`'s slice preserves `arenaWatchLargePairsOk` for all
other literals `l ≠ not_lit`. -/
public theorem otherWlp_write_slice {cv al wl off end_v q : Nat}
    {ar wvec wstk : List (BitVec 32)} {not_lit : Nat} {w : BitVec 32}
    (hlay : Dense.WatchStackLayout cv wl wvec wstk)
    (hoff : watchOff wvec not_lit = off) (hsz : watchSize wvec not_lit = end_v - off)
    (hnot : not_lit < 2 * cv) (hq0 : off ≤ q) (hq1 : q < end_v)
    (hwlp : ∀ l < 2 * cv, l ≠ not_lit →
      arenaWatchLargePairsOk (arenaClauseRefs ar al) ar 0#64 cv l
        (arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l))) :
    ∀ l < 2 * cv, l ≠ not_lit →
      arenaWatchLargePairsOk (arenaClauseRefs ar al) ar 0#64 cv l
        (arenaWatchLargePairs (wstk.set q w) (watchOff wvec l) (watchSize wvec l)) := by
  intro l hl hne
  by_cases hpos : watchSize wvec l = 0
  · have hcong : arenaWatchLargePairs (wstk.set q w) (watchOff wvec l) 0 =
        arenaWatchLargePairs wstk (watchOff wvec l) 0 := rfl
    rw [hpos, hcong]
    exact hpos ▸ hwlp l hl hne
  · have hcong : arenaWatchLargePairs (wstk.set q w) (watchOff wvec l) (watchSize wvec l) =
        arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l) := by
      apply Dense.arenaWatchLargePairs_congr_slice
      intro k hk
      apply List.getElem?_set_ne
      have hdis := hlay.disjoint l not_lit hl hnot hne (Nat.pos_of_ne_zero hpos)
        (by rw [hsz]; omega)
      omega
    rw [hcong]
    exact hwlp l hl hne

/-- Update `watch_stk[q] = w0` (with `(w0 &&& pwBinFlag) ≠ 0#32`) while preserving all
`PropInnerInv` components and advancing `(p, q) -> (p + 1, q + 1)`. -/
public theorem propInnerInv_hMem_pres {mode : PropSearchMode} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ctx : PropStaticCtx} {hSlice : FullHdr} {vs0 : ArrVals}
    {hMem hMem' h : FullHdr} {vs : ArrVals} {notLit32 : BitVec 32} {off end_v : Nat}
    {st : PropInnerState}
    (inv : PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem notLit32 off end_v h vs st)
    (hmp : PropDeactHdrPres hMem hMem') :
    PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem' notLit32 off end_v h vs st :=
  have hte : hMem'.trail_end = hMem.trail_end := by rw [hmp.exact_eq]; rfl
  have hpr : hMem'.propagated = hMem.propagated := by rw [hmp.exact_eq]; rfl
  have hcv : hMem'.cur_vars = hMem.cur_vars := by rw [hmp.exact_eq]; rfl
  have hmv : hMem'.max_vars = hMem.max_vars := by rw [hmp.exact_eq]; rfl
  have hal : hMem'.arena_len = hMem.arena_len := by rw [hmp.exact_eq]; rfl
  have hwl : hMem'.wlen = hMem.wlen := by rw [hmp.exact_eq]; rfl
  have hwu : hMem'.wusable = hMem.wusable := by rw [hmp.exact_eq]; rfl
  have hoo : hMem'.oom = hMem.oom := by rw [hmp.exact_eq]; rfl
  have hct : hMem'.confl_type = hMem.confl_type := by rw [hmp.exact_eq]; rfl
  have hcr : hMem'.confl_ref = hMem.confl_ref := by rw [hmp.exact_eq]; rfl
  have hpb : hMem'.probing = hMem.probing := by rw [hmp.exact_eq]; rfl
  have hdm : hMem'.dense_mode = hMem.dense_mode := by rw [hmp.exact_eq]; rfl
  have hin : hMem'.inconsistent = hMem.inconsistent := by rw [hmp.exact_eq]; rfl
  have hcl : hMem'.cur_level = hMem.cur_level := by rw [hmp.exact_eq]; rfl
  have hst : hMem'.search_ticks = hMem.search_ticks := by rw [hmp.exact_eq]; rfl
  { inv with
    cfg_mem := inv.cfg_mem.trans hmp.cfg
    mem_sync := by
      rw [hwl, hwu, hoo, hct, hpb, hdm, hin, hcl, hcv, hmv, hal, hst, hcr]
      exact inv.mem_sync
    mem_pres := inv.mem_pres.trans hmp.toPropSearchHdrPres
    mem_tp := by rw [hte, hpr, hcv]; exact inv.mem_tp }

/-- Delayed-watch overflow exit state produced by `innerReplDelExpr` (`pok = true`) after storing
`arena[cref + 1] := ri` and leaving the watched slots `[0]/[1]/[ri]` unswapped for
`PostOvfTail`. -/
public structure PropOvfExit (mode : PropSearchMode) (F0 : CNF Nat) (F_cur : List (List Nat))
    (ctx : PropStaticCtx) (hSlice : FullHdr) (vs0 : ArrVals) (hMem h : FullHdr) (vs : ArrVals)
    (notLit32 w0 cref other repl : BitVec 32) (off end_v : Nat) (ri : BitVec 64)
    (st : PropInnerState) (R : Mem 64 → Prop) (m : Mem 64) : Prop where
  inv_ovf : PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem notLit32 off end_v h vs st
  q_add2_le_p : st.q.toNat + 2 ≤ st.p.toNat
  dlim_le : ctx.dlim.toNat ≤ st.di.toNat
  cref_lt31 : cref.toNat < 0x80000000
  cref_ref : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat
  cref_ng : arenaClauseGarb vs.arena cref.toNat = false
  csz_ge3 : 3 ≤ arenaClauseSize vs.arena cref.toNat
  ri_ge2 : 2 ≤ ri.toNat
  ri_lt : ri.toNat < arenaClauseSize vs.arena cref.toNat
  w0_lt : w0.toNat < 2 * h.cur_vars.toNat
  w0_flag : (w0 &&& pwBinFlag) = 0#32
  repl_lt : repl.toNat < 2 * h.cur_vars.toNat
  repl_ne_not : repl.toNat ≠ notLit32.toNat
  other_lt : other.toNat < 2 * h.cur_vars.toNat
  other_flag : (other &&& pwBinFlag) = 0#32
  ar_lits :
    ((vs.arena[cref.toNat + 3]?.getD 0#32 = notLit32 ∧
        vs.arena[cref.toNat + 4]?.getD 0#32 = other) ∨
      (vs.arena[cref.toNat + 4]?.getD 0#32 = notLit32 ∧
        vs.arena[cref.toNat + 3]?.getD 0#32 = other)) ∧
    vs.arena[cref.toNat + 3 + ri.toNat]? = some repl
  cref_not_pref : cref.toNat ∉
    (arenaWatchLargePairs vs.watch_stk off (st.q.toNat - off)).map (·.2.toNat)
  cref_not_rem : cref.toNat ∉
    (arenaWatchLargePairs vs.watch_stk st.p.toNat (end_v - st.p.toNat)).map (·.2.toNat)
  cref_not_del : ∀ j < st.di.toNat / 3, (vs.delayed[3 * j + 2]?.getD 0#32).toNat ≠ cref.toNat
  cref_not_other_wlp : cref.toNat ∉
    (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec repl.toNat)
      (watchSize vs.watch_vec repl.toNat)).map (·.2.toNat)
  no_large_absurd : PropNoLarge hSlice vs0 → False
  mem : (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m

public theorem arenaPermEq_trans {al : Nat} {a0 a1 a2 : List (BitVec 32)}
    (h01 : ArenaPermEq al a0 a1) (h12 : ArenaPermEq al a1 a2) : ArenaPermEq al a0 a2 := by
  refine ⟨h12.1.trans h01.1, fun r hr => ?_⟩
  have h0 := h01.2 r hr
  have h1 := h12.2 r (h01.1 ▸ hr)
  exact ⟨h1.1.trans h0.1, h1.2.1.trans h0.2.1, h1.2.2.trans h0.2.2⟩

end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
