/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.Base
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_deactivate_variable
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.WatchFlushHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.WitnessHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.ArenaSplitHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerState
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerExprs
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Inner Loop State, Invariant & Binary-Watch Step (`Proofs.PropSearch.InnerBin`)

Defines `PropInnerState` (`tend, unass, unfl, ticks, p, q, di`), `PropInnerInv` (unifying
`CoreWitnessInv`, `SplitWatchesInv`, `SplitLargePairsOk`, `DelayedWatchesOk`,
`DelayedWatchesPairsOk`, arena invariants, and trail extensions across the inner watch loop
`J_322`), plus `innerBinStepExpr` and its FrameCalc WP theorem `innerBinStepExpr_wp` covering
satisfied, conflict (`stopOnConfl` true/false), and binary/hyper-binary unit propagation paths.

Zero `Src.*` imports, zero `Proof.*` imports (`R3`), zero hub imports (`R9`),
zero `public section` (`R2`), `set_option framecalc.check true` (`R7`).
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
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 2. `PropInnerInv` Binary Watch Preservation Helpers -/

public theorem propInnerInv_write_bin {mode : PropSearchMode} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ctx : PropStaticCtx} {hSlice hMem h : FullHdr}
    {vs0 vs : ArrVals} {notLit32 w0 : BitVec 32} {off end_v : Nat} {st : PropInnerState}
    (inv : PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem notLit32 off end_v h vs st)
    (hp_lt : st.p.toNat < end_v) (hw0 : vs.watch_stk[st.p.toNat]? = some w0)
    (hbin : (w0 &&& pwBinFlag) ≠ 0#32) :
    let vs' := vs.set .watch_stk (vs.watch_stk.set st.q.toNat w0)
    let st' := { st with p := st.p + 1#64, q := st.q + 1#64 }
    PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem notLit32 off end_v h vs' st' ∧
    vs'.watch_stk.length = vs.watch_stk.length ∧
    (w0 &&& pwLitMask).toNat < 2 * h.cur_vars.toNat ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [notLit32.toNat, (w0 &&& pwLitMask).toNat]) ∧
    st.q.toNat < vs.watch_stk.length ∧ (st.p + 1#64).toNat = st.p.toNat + 1 ∧
    (st.q + 1#64).toNat = st.q.toNat + 1 := by
  have hend_wlen : end_v ≤ h.wlen.toNat := SplitWatchesInv.end_le_wlen inv.split_w inv.not_lt
  have hwstk_len : vs.watch_stk.length = h.wcap.toNat := inv.lens .watch_stk (by decide)
  have hwlen_le : h.wlen.toNat ≤ h.wcap.toNat := inv.bounds.dense.wlen_le
  have hwcap_32 : h.wcap.toNat < 2 ^ 31 := propSearchHdrBounds_wcap_lt32 inv.bounds
  have hqp := inv.split_w.q_le_p
  have hp1 : (st.p + 1#64).toNat = st.p.toNat + 1 := bv64_add1_toNat (by omega)
  have hq1 : (st.q + 1#64).toNat = st.q.toNat + 1 := bv64_add1_toNat (by omega)
  have hq_lt : st.q.toNat < vs.watch_stk.length := by omega
  have hrem := inv.split_w.rem_slice
  have hrem_pos : 0 < end_v - st.p.toNat := Nat.sub_pos_of_lt hp_lt
  generalize hk_rem : end_v - st.p.toNat = k_rem at hrem hrem_pos
  cases hrem with
  | empty => omega
  | @bin _ r bw hp0 hf hne hlt hent hrem_tail =>
    have hbw : bw = w0 := Option.some.inj (hp0.symm.trans hw0)
    subst hbw
    have hqp := inv.split_w.q_le_p
    have hp_end := inv.split_w.p_le_end
    have hsw_adv := SplitWatchesInv.advance_rem inv.split_w (Nat.le_succ _) (by omega)
      (by rw [show end_v - (st.p.toNat + 1) = r by omega]; exact hrem_tail)
    have hsw' := SplitWatchesInv.write_bin hsw_adv inv.not_lt (by omega) hq_lt hf hlt hne hent
    have hsp' := splitLargePairsOk_step_bin_keep inv.split_w inv.split_pairs hqp hp_lt
      hw0 hbin
    have hnw' : CoreWitnessInv F0 F_cur (emptyWatchHdr h)
        (emptyWatchArrs h (vs.set .watch_stk (vs.watch_stk.set st.q.toNat bw))) := by
      have heq : emptyWatchArrs h (vs.set .watch_stk (vs.watch_stk.set st.q.toNat bw)) =
          emptyWatchArrs h vs := by cases vs; rfl
      rw [heq]; exact inv.nw
    have hxs_len : (vs.watch_stk.set st.q.toNat bw).length = h.wcap.toNat := by
      rw [List.length_set]; exact hwstk_len
    have hlen' : ArrLensOk h propSearchArrs
        (vs.set .watch_stk (vs.watch_stk.set st.q.toNat bw)) :=
      propArrLensOk_set inv.lens (a := .watch_stk) (xs := vs.watch_stk.set st.q.toNat bw)
        (by dsimp only [expectedArrLen]; exact hxs_len)
    have htr_ext' : PropTrailExt hSlice h vs0
        (vs.set .watch_stk (vs.watch_stk.set st.q.toNat bw)) := by
      refine ⟨inv.trail_ext.trail_end_ge, fun i hi => ?_, fun l hl hnz => ?_,
        fun i hi => ?_, fun i hi => ?_⟩
      · exact inv.trail_ext.trail_pres i hi
      · exact inv.trail_ext.values_pres l hl hnz
      · exact inv.trail_ext.level_pres i hi
      · exact inv.trail_ext.trail_pos_pres i hi
    have hrsn_ext' : PropTrailRsnsPres hSlice vs0
        (vs.set .watch_stk (vs.watch_stk.set st.q.toNat bw)) :=
      fun i hi => inv.rsns_pres i hi
    have hunown' : ∀ a, a ∉ propSearchArrs →
        (vs.set .watch_stk (vs.watch_stk.set st.q.toNat bw)).get a = vs0.get a := fun a ha =>
      (ArrVals.get_set_ne vs (fun he => ha (by rw [he]; decide)) _).trans (inv.unowned a ha)
    refine ⟨?_, List.length_set, hlt, hent, hq_lt, hp1, hq1⟩
    refine
      { ctx_valid := inv.ctx_valid
        cfg_mem := inv.cfg_mem
        mem_sync := inv.mem_sync
        cfg_eq := inv.cfg_eq
        hdr_sync := inv.hdr_sync
        hdr_pres := inv.hdr_pres
        mem_pres := inv.mem_pres
        mem_tp := inv.mem_tp
        bounds := inv.bounds
        lens := hlen'
        unowned := hunown'
        nw := hnw'
        nd := inv.nd
        srch_ok := inv.srch_ok
        perm_eq := inv.perm_eq
        trail_ext := htr_ext'
        rsns_pres := hrsn_ext'
        vals_lvl_pres := inv.vals_lvl_pres
        no_large := fun hnol => by
          simpa only [hp1, hq1] using
            innerNoLarge_bin_keep (inv.no_large hnol) inv.split_w inv.not_lt hp_lt hw0 hbin
        split_w := by simpa only [ArrVals.set, hp1, hq1] using hsw'
        split_pairs := by simpa only [ArrVals.set, hp1, hq1] using hsp'
        del_ok := inv.del_ok
        other_wlp := otherWlp_write_slice inv.split_w.layout inv.split_w.off_eq inv.split_w.sz_eq
          inv.not_lt inv.split_w.q_ge (by omega) inv.other_wlp
        del_pairs := delayedWatchesPairsOk_write_slice inv.split_w.layout inv.split_w.off_eq
          inv.split_w.sz_eq inv.not_lt inv.split_w.q_ge (by omega) inv.del_ok inv.del_pairs
        del_zero := inv.del_zero
        not_lt := inv.not_lt
        not_false := inv.not_false
        not_lvl_ok := inv.not_lvl_ok
        not_on_trail := inv.not_on_trail
        unfl_eq := inv.unfl_eq
        unass_eq := inv.unass_eq
        del_mul3 := inv.del_mul3
        del_bound := inv.del_bound
        del_not_rem := fun j hj hmem => by
          rw [hp1] at hmem
          have hrem_eq :
              arenaWatchLargePairs (vs.watch_stk.set st.q.toNat bw) (st.p.toNat + 1)
                (end_v - (st.p.toNat + 1)) =
              arenaWatchLargePairs vs.watch_stk (st.p.toNat + 1)
                (end_v - (st.p.toNat + 1)) :=
            Dense.arenaWatchLargePairs_congr_slice fun idx _ =>
              List.getElem?_set_ne (by omega)
          have hstep : arenaWatchLargePairs vs.watch_stk st.p.toNat (end_v - st.p.toNat) =
              arenaWatchLargePairs vs.watch_stk (st.p.toNat + 1)
                (end_v - (st.p.toNat + 1)) := by
            rw [show end_v - st.p.toNat = (end_v - (st.p.toNat + 1)) + 1 by omega,
              arenaWatchLargePairs_succ]
            simp [hp0, hf]
          dsimp only [ArrVals.set] at hmem
          rw [hrem_eq, ← hstep] at hmem
          exact inv.del_not_rem j hj hmem }
  | @large _ _ _ _ hp0 _ h0 _ _ _ =>
    exact False.elim (hbin (by rw [Option.some.inj (hw0.symm.trans hp0)]; exact h0))

/-! ## 3. Shared Binary-Watch C0 Step (`innerBinStepExpr`) & WP -/

private theorem arrSet_carve_vals_wstk {ctx : PropStaticCtx} {hMem h : FullHdr} {vs : ArrVals}
    {wstkPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hvals : ctx.valsPtr = h.values) (hwstk : wstkPtr = h.watch_stk)
    (hm : (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m) :
    (array (t := i8) ctx.valsPtr vs.values ⋆ array (t := i32) wstkPtr vs.watch_stk ⋆
      (Eq (hMem.At ctx.hp) ⋆ ArrSet h (propSearchArrs.filter (· ∉ [.values, .watch_stk])) vs ⋆
        R)) m := by
  rw [ArrSet.carve [.values, .watch_stk] (by decide) propSearchArrs_nodup (by decide)] at hm
  rw [ArrSet.cons, ArrSet.cons, ArrSet.nil, sep_emp] at hm
  simp only [arrAtom_eq_array, ArrayFieldTag.ptr, ArrayFieldTag.elemTy, ArrVals.get] at hm
  rw [← hvals, ← hwstk] at hm
  framecalc

private theorem arrSet_pack_vals_wstk {ctx : PropStaticCtx} {hMem h : FullHdr} {vs vs' : ArrVals}
    {wstkPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hvals : ctx.valsPtr = h.values) (hwstk : wstkPtr = h.watch_stk)
    (hpres : ∀ a, a ∉ [.values, .watch_stk] → vs'.get a = vs.get a)
    (hm : (array (t := i8) ctx.valsPtr vs'.values ⋆ array (t := i32) wstkPtr vs'.watch_stk ⋆
      (Eq (hMem.At ctx.hp) ⋆ ArrSet h (propSearchArrs.filter (· ∉ [.values, .watch_stk])) vs ⋆
        R)) m) :
    (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs' ⋆ R) m := by
  rw [ArrSet.carve [.values, .watch_stk] (by decide) propSearchArrs_nodup (by decide)]
  have hrem := ArrSet.congr_vals (h := h) (as := propSearchArrs.filter (· ∉ [.values, .watch_stk]))
    fun a ha => hpres a (of_decide_eq_true (List.mem_filter.mp ha).2)
  rw [hrem, ArrSet.cons, ArrSet.cons, ArrSet.nil, sep_emp]
  simp only [arrAtom_eq_array, ArrayFieldTag.ptr, ArrayFieldTag.elemTy, ArrVals.get]
  rw [← hvals, ← hwstk]
  framecalc

private theorem innerBinUnitBranch {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {dynProb : Bool} {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ctx : PropStaticCtx} {hSlice hMem h : FullHdr} {vs0 vs_w : ArrVals}
    {notLit32 w0 nl_lvl : BitVec 32} {off end_v : Nat} {st : PropInnerState} {ov : BitVec 8}
    {jLp : Cont [i64, i64, i64, i64, i64, i64, i64]} {R : Mem 64 → Prop}
    (hDeact : Γ.Has "kissat_deactivate_variable" kissatDeactivateVariableSpec)
    (inv_w : PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem notLit32 off end_v h vs_w
      { st with p := st.p + 1#64, q := st.q + 1#64 })
    (hnl_lvl : nl_lvl = vs_w.level[notLit32.toNat / 2]?.getD 0#32)
    (hot_lt : (w0 &&& pwLitMask).toNat < 2 * h.cur_vars.toNat)
    (hent_bin : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [notLit32.toNat, (w0 &&& pwLitMask).toNat]))
    (hp1 : (st.p + 1#64).toNat = st.p.toNat + 1)
    (hp_lt : st.p.toNat < end_v)
    (hdom : ov = 0#8 ∨ ov = 1#8 ∨ ov = 0xFF#8)
    (hov_eq : ov = vs_w.values[(w0 &&& pwLitMask).toNat]?.getD 0#8)
    (hne1 : ov ≠ 1#8)
    (hnslt : (BitVec.signExtend 32 ov).slt (BitVec.signExtend 32 (BitVec.truncate 8 0#32)) = false)
    (hm_arr : (ArrSet h propSearchArrs vs_w ⋆ (Eq (hMem.At ctx.hp) ⋆ R)) m)
    (hj : ∀ hMem' h' vs' st' m',
      PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem' notLit32 off end_v h' vs' st' →
      hMem'.confl_lit0 = hMem.confl_lit0 → hMem'.confl_lit1 = hMem.confl_lit1 →
      st'.measure end_v < st.measure end_v →
      (Eq (hMem'.At ctx.hp) ⋆ ArrSet h' propSearchArrs vs' ⋆ R) m' →
      jLp st'.proj m') :
    wp Γ Q X
      (cLet (OpCode.add i64) (Arg.var st.ticks, Arg.imm 1, ()) fun ticks1 =>
       assignCoreExpr dynProb true ctx (w0 &&& pwLitMask) notLit32 0#32 nl_lvl
         st.tend st.unass st.unfl fun unass1 tend1 unfl' =>
       Expr.jump jLp (Arg.var tend1, Arg.var unass1, Arg.var unfl', Arg.var ticks1.fst,
         Arg.var (st.p + 1#64), Arg.var (st.q + 1#64), Arg.var st.di, ())) m := by
  have hneF : ov ≠ 0xFF#8 := fun hF => by
    rw [← bv8_slt0_iff hdom] at hF; rw [hF] at hnslt; cases hnslt
  have hun_o : vs_w.values[(w0 &&& pwLitMask).toNat]?.getD 0#8 = 0#8 := by
    have h0 := bv8_domain_unassigned_of_ne hdom hne1 hneF
    rwa [← hov_eq]
  have hraw := bin_assign_reason_ok (propSearchHdrBounds_emptyWatchHdr inv_w.bounds) inv_w.nw
    inv_w.not_lt hot_lt inv_w.not_false hent_bin (bigbig := ctx.bigbig) rfl nl_lvl hnl_lvl
  have hrsn_ok :
      let nr := vs_w.reason[notLit32.toNat / 2]?.getD 0xFFFFFFFF#32
      let binRsn := if ctx.bigbig ∧ nr ≠ 0xFFFFFFFF#32 ∧ (nr &&& pwBinFlag) ≠ 0#32 then nr
        else notLit32 ||| pwBinFlag
      (nl_lvl = 0#32 → (cnfOfClauses F_cur).EntailsClause
        (cnfClause [(w0 &&& pwLitMask).toNat])) ∧
      (nl_lvl ≠ 0#32 →
        binRsn ≠ 0xFFFFFFFF#32 ∧
        if (binRsn &&& pwBinFlag) ≠ 0#32 then
          let ot := (binRsn &&& pwLitMask).toNat
          ot < 2 * h.cur_vars.toNat ∧
          (cnfOfClauses F_cur).EntailsClause (cnfClause [(w0 &&& pwLitMask).toNat, ot]) ∧
          (((vs_w.level[ot / 2]?.getD 0#32).toNat = 0 ∧ vs_w.values[ot]?.getD 0#8 = 0xFF#8) ∨
            ∃ k < h.trail_end.toNat,
              (vs_w.trail[k]?.getD 0#32).toNat = ot ^^^ 1 ∧
              (vs_w.level[ot / 2]?.getD 0#32).toNat ≤ nl_lvl.toNat)
        else False) := by
    refine ⟨fun hcz => hraw.2.1 hcz, fun hnz => ?_⟩
    obtain ⟨hne, hif⟩ := hraw.2.2 hnz
    refine ⟨hne, ?_⟩
    dsimp only [emptyWatchHdr, emptyWatchArrs, FullHdr.set_wlen, ArrVals.set] at hif ⊢
    exact hif
  dsimp only [cLet]
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine assignCoreExpr_wp hDeact inv_w.ctx_valid
          (inv_w.cfg_mem.symm.trans inv_w.cfg_eq)
          (inv_w.mem_sync.2.2.2.2.2.2.2.2.1.trans inv_w.hdr_sync.2.1.symm)
          inv_w.bounds inv_w.lens inv_w.nw
          inv_w.ctx_valid.1 inv_w.ctx_valid.2.2.2.2.2.2.2.2.1
          inv_w.ctx_valid.2.2.1 inv_w.ctx_valid.2.2.2.1
          inv_w.ctx_valid.2.2.2.2.2.1
          inv_w.ctx_valid.2.2.2.2.1 inv_w.hdr_sync.1.symm
          hot_lt hun_o hraw.1 (fun _ => inv_w.not_lt)
          ⟨hrsn_ok.1, fun hnz => by
            obtain ⟨h1, h2⟩ := hrsn_ok.2 hnz
            refine ⟨h1, ?_⟩
            dsimp only [↓reduceIte] at h2 ⊢
            by_cases hfl2 :
                (if ctx.bigbig = true ∧
                      vs_w.reason[notLit32.toNat / 2]?.getD 4294967295#32 ≠ 4294967295#32 ∧
                        vs_w.reason[notLit32.toNat / 2]?.getD 4294967295#32 &&& pwBinFlag ≠ 0#32
                    then vs_w.reason[notLit32.toNat / 2]?.getD 4294967295#32
                    else notLit32 ||| pwBinFlag) &&& pwBinFlag = 0#32
            · simp only [hfl2, not_true_eq_false, ↓reduceIte] at h2
            · simp only [ne_eq, hfl2, not_false_eq_true, ↓reduceIte] at h2 ⊢; exact h2⟩
          (by framecalc) ?_
        intro hMem' h' vs' unfl' hMemPres hh' hb' hl' hw' hte' hrsn' hvlp' hun_arr hufl' m' hm'
        have hcfg' : hSlice.CfgEq h' := by rw [hh']; exact inv_w.cfg_eq
        have hctx' : ctx.Valid mode h' := by
          rw [hh']; exact PropStaticCtx.valid_congr inv_w.ctx_valid rfl rfl rfl
        have hsync' : h'.trail_end = st.tend + 1#64 ∧ h'.cur_vars = hSlice.cur_vars ∧
            h'.max_vars = hSlice.max_vars ∧ h'.arena_len = hSlice.arena_len ∧
            h'.wlen = hSlice.wlen ∧ h'.wusable = hSlice.wusable ∧
            h'.cur_level = hSlice.cur_level ∧ h'.dense_mode = 0#64 ∧
            h'.inconsistent = hSlice.inconsistent ∧ h'.oom = 0#64 ∧ h'.probing = hSlice.probing ∧
            h'.confl_type = hSlice.confl_type ∧ h'.confl_ref = hSlice.confl_ref ∧
            h'.confl_lit0 = hSlice.confl_lit0 ∧ h'.confl_lit1 = hSlice.confl_lit1 ∧
            h'.search_ticks = hSlice.search_ticks := by
          rw [hh']
          dsimp only [FullHdr.set_trail_end]
          exact ⟨by rw [inv_w.hdr_sync.1], inv_w.hdr_sync.2.1, inv_w.hdr_sync.2.2.1,
            inv_w.hdr_sync.2.2.2.1, inv_w.hdr_sync.2.2.2.2.1, inv_w.hdr_sync.2.2.2.2.2.1,
            inv_w.hdr_sync.2.2.2.2.2.2.1, inv_w.hdr_sync.2.2.2.2.2.2.2.1,
            inv_w.hdr_sync.2.2.2.2.2.2.2.2.1, inv_w.hdr_sync.2.2.2.2.2.2.2.2.2.1,
            inv_w.hdr_sync.2.2.2.2.2.2.2.2.2.2.1, inv_w.hdr_sync.2.2.2.2.2.2.2.2.2.2.2.1,
            inv_w.hdr_sync.2.2.2.2.2.2.2.2.2.2.2.2.1, inv_w.hdr_sync.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            inv_w.hdr_sync.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            inv_w.hdr_sync.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
        have har_eq : vs'.arena = vs_w.arena := hun_arr .arena (by decide)
        have hwv_eq : vs'.watch_vec = vs_w.watch_vec := hun_arr .watch_vec (by decide)
        have hws_eq : vs'.watch_stk = vs_w.watch_stk := hun_arr .watch_stk (by decide)
        have hdl_eq : vs'.delayed = vs_w.delayed := hun_arr .delayed (by decide)
        have hunown' : ∀ a, a ∉ propSearchArrs → vs'.get a = vs0.get a := fun a ha => by
          have ha2 : a ∉ [.values, .flags, .level, .reason, .trail, .trail_pos, .phases,
              .q_prev, .q_next, .heap, .pos] := by
            intro hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact ha (by decide)
          exact (hun_arr a ha2).trans (inv_w.unowned a ha)
        let st' : PropInnerState :=
          { tend := st.tend + 1#64
            unass := st.unass - 1#64
            unfl := unfl'
            ticks := st.ticks + 1#64
            p := st.p + 1#64
            q := st.q + 1#64
            di := st.di }
        have inv'_pre : PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem notLit32 off end_v
            h' vs' st' := by
          have hn_vals : vs'.values[notLit32.toNat]?.getD 0#8 = 0xFF#8 := by
            have := hte'.values_pres notLit32.toNat inv_w.not_lt (by rw [inv_w.not_false]; decide)
            rw [← inv_w.not_false]
            exact congrArg (·.getD 0#8) this
          have hn_trail : ∃ k < (st.tend + 1#64).toNat,
              (vs'.trail[k]?.getD 0#32).toNat = notLit32.toNat ^^^ 1 := by
            obtain ⟨k, hk_lt, hk_eq⟩ := inv_w.not_on_trail
            refine ⟨k, ?_, ?_⟩
            · rw [← hsync'.1]; exact Nat.lt_of_lt_of_le (by rw [inv_w.hdr_sync.1]; exact hk_lt)
                hte'.trail_end_ge
            · rw [hte'.trail_pres k (by rw [inv_w.hdr_sync.1]; exact hk_lt), hk_eq]
          have hn_lvl : (vs'.level[notLit32.toNat / 2]?.getD 0#32).toNat ≤ h'.cur_level.toNat := by
            obtain ⟨k, hk_lt, hk_eq⟩ := inv_w.not_on_trail
            have h1 := hte'.level_pres k (by rw [inv_w.hdr_sync.1]; exact hk_lt)
            simp only [hk_eq, nat_xor1_div2] at h1
            rw [h1, hh']
            exact inv_w.not_lvl_ok
          refine
            { ctx_valid := hctx'
              cfg_mem := inv_w.cfg_mem
              mem_sync := inv_w.mem_sync
              cfg_eq := hcfg'
              hdr_sync := hsync'
              hdr_pres := by
                rw [hh']; exact inv_w.hdr_pres.trans (propSearchHdrPres_set_trail_end _ _)
              mem_pres := inv_w.mem_pres
              mem_tp := inv_w.mem_tp
              bounds := hb'
              lens := hl'
              unowned := hunown'
              nw := hw'
              nd := by rw [hh', har_eq]; exact inv_w.nd
              srch_ok := by rw [hh', har_eq]; exact inv_w.srch_ok
              perm_eq := by rw [hh', har_eq]; exact inv_w.perm_eq
              trail_ext := propTrailExt_trans inv_w.hdr_sync.2.1 inv_w.trail_ext hte'
              rsns_pres := propTrailRsnsPres_trans inv_w.trail_ext inv_w.rsns_pres hrsn'
              vals_lvl_pres :=
                propValsLvlPres_trans inv_w.hdr_sync.2.1 inv_w.vals_lvl_pres hvlp'
              no_large := fun hnol => by
                have h0 := inv_w.no_large hnol
                dsimp only [InnerNoLarge] at h0 ⊢
                rw [show h'.cur_vars = h.cur_vars from by rw [hh']; rfl, hwv_eq, hws_eq]
                exact h0
              split_w := by
                rw [hh', har_eq, hwv_eq, hws_eq]
                exact inv_w.split_w
              split_pairs := by
                rw [hh', har_eq, hws_eq]
                exact inv_w.split_pairs
              other_wlp := by
                rw [hh', har_eq, hwv_eq, hws_eq]
                exact inv_w.other_wlp
              del_ok := by
                rw [hh', har_eq, hdl_eq]
                exact inv_w.del_ok
              del_pairs := by
                rw [hh', har_eq, hwv_eq, hws_eq, hdl_eq]
                exact inv_w.del_pairs
              del_zero := fun hz => by rw [hdl_eq]; exact inv_w.del_zero hz
              not_lt := by rw [hh']; exact inv_w.not_lt
              not_false := hn_vals
              not_lvl_ok := hn_lvl
              not_on_trail := hn_trail
              unfl_eq := fun hh0 => by
                dsimp only [st']
                have hhz' : h.cur_level = 0#64 := by rw [hh'] at hh0; exact hh0
                have hnl0 : nl_lvl = 0#32 := by
                  have hle : nl_lvl.toNat ≤ h.cur_level.toNat := hraw.1
                  rw [hhz', BitVec.toNat_zero] at hle
                  exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_zero]; omega)
                rw [hufl', ite_eq_left hnl0, inv_w.unfl_eq hhz']
                exact bv64_add_sub_one _ _ _
              unass_eq := by dsimp only [st']; rw [inv_w.unass_eq]; exact bv64_sub_sub_one _ _ _
              del_mul3 := inv_w.del_mul3
              del_bound := by rw [hdl_eq]; exact inv_w.del_bound
              del_not_rem := fun j hj hmem => by
                dsimp only [st'] at hj hmem
                rw [hws_eq, hdl_eq] at hmem
                exact inv_w.del_not_rem j hj hmem }
        have inv' : PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem' notLit32 off end_v
            h' vs' st' := propInnerInv_hMem_pres inv'_pre hMemPres
        have hmeas' : st'.measure end_v < st.measure end_v := by
          dsimp only [PropInnerState.measure, st']; rw [hp1]; omega
        sym =>
          fsteps_nogrp
          · ftactic =>
              rw [inv_w.hdr_sync.1]
              exact hj hMem' h' vs' st' m' inv'
                (by rw [hMemPres.exact_eq]; rfl) (by rw [hMemPres.exact_eq]; rfl)
                hmeas' (by framecalc)

public theorem propSearchHdrBounds_of_eqs {h h' : FullHdr} (hb : PropSearchHdrBounds h)
    (h1 : h'.max_vars = h.max_vars) (h2 : h'.arena_cap = h.arena_cap)
    (h3 : h'.wcap = h.wcap) (h4 : h'.cur_vars = h.cur_vars)
    (h5 : h'.arena_len = h.arena_len) (h6 : h'.wlen = h.wlen)
    (h7 : h'.trail_end = h.trail_end) (h8 : h'.propagated = h.propagated)
    (h9 : h'.delayed_cap = h.delayed_cap) : PropSearchHdrBounds h' :=
  ⟨⟨by rw [h1]; exact hb.dense.max_vars_lt,
    by rw [h2]; exact hb.dense.arena_cap_lt,
    by rw [h3]; exact hb.dense.wcap_lt,
    by rw [h4, h1]; exact hb.dense.cur_vars_le,
    by rw [h5, h2]; exact hb.dense.arena_len_le,
    by rw [h6, h3]; exact hb.dense.wlen_le,
    by rw [h7, h4]; exact hb.dense.trail_end_le,
    by rw [h8, h7]; exact hb.dense.propagated_le⟩,
   by rw [h9]; exact hb.delayed_cap_lt⟩

public theorem propConflictOkW_of_emptyWatches {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} (hc : PropConflictOkW F_cur (emptyWatchHdr h) (emptyWatchArrs h vs)) :
    PropConflictOkW F_cur h vs :=
  ⟨hc.type_ok, fun h1 => hc.bin h1, fun h2 => hc.large h2⟩

private theorem pack_pk {ctx : PropStaticCtx} {hMem h : FullHdr} (vs vs_w : ArrVals)
    {wstkPtr : BitVec 64} {R : Mem 64 → Prop} {m' : Mem 64} {pk : List (BitVec 32)}
    (hvals : ctx.valsPtr = h.values) (hwstk : wstkPtr = h.watch_stk)
    (hvals_eq : vs_w.values = vs.values) (hpk : pk = vs_w.watch_stk)
    (hpres : ∀ a, a ∉ [.values, .watch_stk] → vs_w.get a = vs.get a)
    (hm : (array (t := i8) ctx.valsPtr vs.values ⋆ array (t := i32) wstkPtr pk ⋆
      (Eq (hMem.At ctx.hp) ⋆ ArrSet h (propSearchArrs.filter (· ∉ [.values, .watch_stk])) vs ⋆
        R)) m') :
    (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs_w ⋆ R) m' := by
  subst hpk; rw [← hvals_eq] at hm; exact arrSet_pack_vals_wstk hvals hwstk hpres hm

private theorem pack_pk_arr {ctx : PropStaticCtx} {hMem h : FullHdr} (vs vs_w : ArrVals)
    {wstkPtr : BitVec 64} {R : Mem 64 → Prop} {m' : Mem 64} {pk : List (BitVec 32)}
    (hvals : ctx.valsPtr = h.values) (hwstk : wstkPtr = h.watch_stk)
    (hvals_eq : vs_w.values = vs.values) (hpk : pk = vs_w.watch_stk)
    (hpres : ∀ a, a ∉ [.values, .watch_stk] → vs_w.get a = vs.get a)
    (hm : (array (t := i8) ctx.valsPtr vs.values ⋆ array (t := i32) wstkPtr pk ⋆
      (Eq (hMem.At ctx.hp) ⋆ ArrSet h (propSearchArrs.filter (· ∉ [.values, .watch_stk])) vs ⋆
        R)) m') :
    (ArrSet h propSearchArrs vs_w ⋆ (Eq (hMem.At ctx.hp) ⋆ R)) m' := by
  have hp := pack_pk vs vs_w hvals hwstk hvals_eq hpk hpres hm
  framecalc

public theorem innerBinStepExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {dynProb : Bool} {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ctx : PropStaticCtx} {hSlice hMem h : FullHdr} {vs0 vs : ArrVals}
    {wstkPtr : BitVec 64} {notLit32 w0 nl_lvl : BitVec 32} {off end_v : Nat}
    {st : PropInnerState} {jLp : Cont [i64, i64, i64, i64, i64, i64, i64]}
    {kConfl : BitVec 32 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    {R : Mem 64 → Prop}
    (hDeact : Γ.Has "kissat_deactivate_variable" kissatDeactivateVariableSpec)
    (inv : PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem notLit32 off end_v h vs st)
    (hwstk_ptr : wstkPtr = h.watch_stk)
    (hend_eq : end_v = off + watchSize vs.watch_vec notLit32.toNat)
    (hp_lt : st.p.toNat < end_v) (hw0 : vs.watch_stk[st.p.toNat]? = some w0)
    (hbin : (w0 &&& pwBinFlag) ≠ 0#32)
    (hnl_lvl : nl_lvl = vs.level[notLit32.toNat / 2]?.getD 0#32)
    (hm : (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m)
    (hj : ∀ hMem' h' vs' st' m',
      PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem' notLit32 off end_v h' vs' st' →
      hMem'.confl_lit0 = hMem.confl_lit0 → hMem'.confl_lit1 = hMem.confl_lit1 →
      st'.measure end_v < st.measure end_v →
      (Eq (hMem'.At ctx.hp) ⋆ ArrSet h' propSearchArrs vs' ⋆ R) m' →
      jLp st'.proj m')
    (hkConfl : mode.stopOnConfl = true → ∀ other hMem' h' vs' p1 q1 m',
      PropConflictExit mode F0 F_cur ctx hSlice vs0 notLit32 off hMem' h' vs'
        st.tend st.unass st.unfl st.ticks p1 q1 st.di R m' →
      p1 = st.p + 1#64 → q1 = st.q + 1#64 →
      end_v = off + watchSize vs'.watch_vec notLit32.toNat →
      wp Γ Q X (kConfl other p1 q1) m') :
    wp Γ Q X (innerBinStepExpr dynProb mode.stopOnConfl ctx wstkPtr notLit32 w0 nl_lvl st
      jLp kConfl) m := by
  obtain ⟨inv_w, hwstk_len', hot_lt, hent_bin, hq_lt, hp1, hq1⟩ :=
    propInnerInv_write_bin inv hp_lt hw0 hbin
  let other := w0 &&& pwLitMask
  let vs_w := vs.set .watch_stk (vs.watch_stk.set st.q.toNat w0)
  let st1 : PropInnerState := { st with p := st.p + 1#64, q := st.q + 1#64 }
  have hmeas1 : st1.measure end_v < st.measure end_v := by
    dsimp only [PropInnerState.measure, st1]; rw [hp1]; omega
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := inv.lens .values (by decide)
  have hcv_le := inv.bounds.dense.cur_vars_le
  have hq_lt0 : st.q.toNat < vs.watch_stk.length := hq_lt
  have hwcap_32 : h.wcap.toNat < 2 ^ 31 := propSearchHdrBounds_wcap_lt32 inv.bounds
  have hwstk_len0 : vs.watch_stk.length = h.wcap.toNat := inv.lens .watch_stk (by decide)
  have hq4 : (st.q * 4#64).toNat = st.q.toNat * 4 := by
    have hwcap_lt := inv.bounds.dense.wcap_lt
    unfold dimacsBound at hwcap_lt
    rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hq_mul : (st.q * 4#64).toNat / 4 = st.q.toNat := by omega
  have hq_mod : (st.q * 4#64).toNat % 4 = 0 := by omega
  have hq_div_lt : (st.q * 4#64).toNat / 4 < vs.watch_stk.length := by rw [hq_mul]; exact hq_lt0
  have ho64_eq : (other.setWidth 64).toNat = other.toNat := Common.bv32_setWidth64_toNat other
  have hot_cv : other.toNat < 2 * h.cur_vars.toNat := hot_lt
  have ho_lt_vals : (other.setWidth 64).toNat < vs.values.length := by rw [ho64_eq]; omega
  have ho_lt_raw : (BitVec.setWidth 64 (w0 &&& 2147483647#32)).toNat < vs.values.length :=
    ho_lt_vals
  have hdom : vs.values[other.toNat]?.getD 0#8 = 0#8 ∨
      vs.values[other.toNat]?.getD 0#8 = 1#8 ∨
      vs.values[other.toNat]?.getD 0#8 = 0xFF#8 := inv.nw.vals_domain other.toNat hot_lt
  let ov := vs.values[(other.setWidth 64).toNat]'ho_lt_vals
  have hov_eq : ov = vs.values[other.toNat]?.getD 0#8 := by
    dsimp only [ov]; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; congr 1
  have hmod_idx : w0.toNat % 2 ^ 31 = (other.setWidth 64).toNat := by
    rw [ho64_eq]
    dsimp only [other, pwLitMask]
    rw [BitVec.toNat_and]
    exact (Nat.and_two_pow_sub_one_eq_mod w0.toNat 31).symm
  have ho_lt_mod : w0.toNat % 2 ^ 31 < vs.values.length := by rw [hmod_idx]; exact ho_lt_vals
  have hov_mod : vs.values[w0.toNat % 2 ^ 31]'ho_lt_mod = ov := by
    dsimp only [ov]; simp only [hmod_idx]
  have hov_w : ov = vs_w.values[other.toNat]?.getD 0#8 := hov_eq
  rw [← hov_eq] at hdom
  have hpres_w : ∀ a, a ∉ [.values, .watch_stk] → vs_w.get a = vs.get a := fun a ha =>
    ArrVals.get_set_ne vs (fun he => ha (by simp [he])) _
  have hm_carve := arrSet_carve_vals_wstk inv.ctx_valid.1 hwstk_ptr hm
  clear hm
  cases hsc : mode.stopOnConfl
  · dsimp only [innerBinStepExpr, Bool.false_eq_true, ↓reduceIte, cLet, cLd, cSt]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hgt_raw : BitVec.slt (BitVec.signExtend 32 (BitVec.truncate 8 0#32))
              (BitVec.signExtend 32 ov) = true := by
            rw [← hov_mod]; exact by assumption
          have _hsgt := (bv8_sgt0_iff hdom).mp hgt_raw
          exact hj hMem h vs_w st1 _ inv_w rfl rfl hmeas1
            (pack_pk vs vs_w inv.ctx_valid.1 hwstk_ptr rfl (by assumption) hpres_w (by framecalc))
      · ftactic =>
          have hngt_raw : BitVec.slt (BitVec.signExtend 32 (BitVec.truncate 8 0#32))
              (BitVec.signExtend 32 ov) = false := by
            rw [← hov_mod]; exact by assumption
          have hne1 : ov ≠ 1#8 := fun h1 => by
            rw [← bv8_sgt0_iff hdom] at h1; rw [h1] at hngt_raw; cases hngt_raw
          exact hj hMem h vs_w st1 _ inv_w rfl rfl hmeas1
            (pack_pk vs vs_w inv.ctx_valid.1 hwstk_ptr rfl (by assumption) hpres_w (by framecalc))
      · ftactic =>
          have hngt_raw : BitVec.slt (BitVec.signExtend 32 (BitVec.truncate 8 0#32))
              (BitVec.signExtend 32 ov) = false := by
            rw [← hov_mod]; exact by assumption
          have hne1 : ov ≠ 1#8 := fun h1 => by
            rw [← bv8_sgt0_iff hdom] at h1; rw [h1] at hngt_raw; cases hngt_raw
          have hnslt : (BitVec.signExtend 32 ov).slt
              (BitVec.signExtend 32 (BitVec.truncate 8 0#32)) = false := by
            rw [← hov_mod]; exact by assumption
          exact innerBinUnitBranch hDeact inv_w hnl_lvl hot_lt hent_bin hp1 hp_lt hdom hov_w hne1
            hnslt
            (pack_pk_arr vs vs_w inv.ctx_valid.1 hwstk_ptr rfl (by assumption) hpres_w
              (by framecalc))
            hj
  · simp only [innerBinStepExpr, ↓reduceIte, cLet, cLd, cSt]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hgt_raw : BitVec.slt (BitVec.signExtend 32 (BitVec.truncate 8 0#32))
              (BitVec.signExtend 32 ov) = true := by
            rw [← hov_mod]; exact by assumption
          have _hsgt := (bv8_sgt0_iff hdom).mp hgt_raw
          exact hj hMem h vs_w st1 _ inv_w rfl rfl hmeas1
            (pack_pk vs vs_w inv.ctx_valid.1 hwstk_ptr rfl (by assumption) hpres_w (by framecalc))
      · ftactic =>
          have hslt_raw : (BitVec.signExtend 32 ov).slt
              (BitVec.signExtend 32 (BitVec.truncate 8 0#32)) = true := by
            rw [← hov_mod]; exact by assumption
          have hovF := (bv8_slt0_iff hdom).mp hslt_raw
          let hMem' := ((hMem.set_confl_type 1#64).set_confl_lit0
            (notLit32.setWidth 64)).set_confl_lit1 (other.setWidth 64)
          let h' := ((h.set_confl_type 1#64).set_confl_lit0
            (notLit32.setWidth 64)).set_confl_lit1 (other.setWidth 64)
          have hconfl_ok : PropConflictOkW F_cur h' vs_w :=
            have hc_raw := bin_conflict_ok inv_w.nw inv_w.not_lt hot_lt inv_w.not_false
              (by dsimp only [emptyWatchArrs, ArrVals.set]; rwa [← hov_eq]) hent_bin
            { type_ok := Or.inl rfl
              bin := fun _ => hc_raw.bin rfl
              large := fun hc => by
                dsimp only [h', FullHdr.set_confl_type, FullHdr.set_confl_lit0,
                  FullHdr.set_confl_lit1] at hc
                cases hc }
          have hnw_ce : CoreWitnessInv F0 F_cur (emptyWatchHdr h')
              (emptyWatchArrs h' vs_w) := by
            simpa only [emptyWatchHdr, emptyWatchArrs, h', FullHdr.set_confl_type,
              FullHdr.set_confl_lit0, FullHdr.set_confl_lit1, FullHdr.set_wlen] using
              coreWitnessInv_hdr_congr inv_w.nw (h' := emptyWatchHdr h') rfl rfl rfl
                (by dsimp only [emptyWatchHdr, h', FullHdr.set_confl_type,
                    FullHdr.set_confl_lit0, FullHdr.set_confl_lit1, FullHdr.set_wlen])
                rfl rfl (fun hc => hc)
          refine hkConfl hsc other hMem' h' vs_w (st.p + 1#64) (st.q + 1#64) _ ?_ rfl rfl
            hend_eq
          exact
            { cfg_mem := inv_w.cfg_mem
              mem_sync := ⟨inv_w.mem_sync.1, inv_w.mem_sync.2.1, inv_w.mem_sync.2.2.1,
                by dsimp only [hMem', FullHdr.set_confl_type, FullHdr.set_confl_lit0,
                     FullHdr.set_confl_lit1]; decide,
                inv_w.mem_sync.2.2.2.2.1, inv_w.mem_sync.2.2.2.2.2.1,
                inv_w.mem_sync.2.2.2.2.2.2.1, inv_w.mem_sync.2.2.2.2.2.2.2.1,
                inv_w.mem_sync.2.2.2.2.2.2.2.2.1, inv_w.mem_sync.2.2.2.2.2.2.2.2.2.1,
                inv_w.mem_sync.2.2.2.2.2.2.2.2.2.2.1,
                inv_w.mem_sync.2.2.2.2.2.2.2.2.2.2.2.1⟩
              cfg_eq := inv_w.cfg_eq
              hdr_sync := ⟨inv_w.hdr_sync.1, inv_w.hdr_sync.2.1, inv_w.hdr_sync.2.2.1,
                inv_w.hdr_sync.2.2.2.1, inv_w.hdr_sync.2.2.2.2.1, inv_w.hdr_sync.2.2.2.2.2.1,
                inv_w.hdr_sync.2.2.2.2.2.2.1, inv_w.hdr_sync.2.2.2.2.2.2.2.1,
                inv_w.hdr_sync.2.2.2.2.2.2.2.2.1, inv_w.hdr_sync.2.2.2.2.2.2.2.2.2.1,
                inv_w.hdr_sync.2.2.2.2.2.2.2.2.2.2.1, rfl,
                inv_w.hdr_sync.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
                  inv_w.mem_sync.2.2.2.2.2.2.2.2.2.2.2.2.symm,
                rfl, rfl, inv_w.hdr_sync.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
              hdr_pres := inv_w.hdr_pres.trans (propSearchHdrPres_set_confl_bin _ _ _)
              mem_pres := inv_w.mem_pres.trans (propSearchHdrPres_set_confl_bin _ _ _)
              mem_tp := inv_w.mem_tp
              bounds := propSearchHdrBounds_of_eqs inv_w.bounds rfl rfl rfl rfl rfl rfl rfl rfl rfl
              lens := fun a ha => by
                have hl := inv_w.lens a ha
                rcases a <;> exact hl
              unowned := inv_w.unowned
              nw := hnw_ce
              nd := inv_w.nd
              srch_ok := inv_w.srch_ok
              perm_eq := inv_w.perm_eq
              trail_ext := ⟨inv_w.trail_ext.trail_end_ge, inv_w.trail_ext.trail_pres,
                inv_w.trail_ext.values_pres, inv_w.trail_ext.level_pres,
                inv_w.trail_ext.trail_pos_pres⟩
              rsns_pres := inv_w.rsns_pres
              vals_lvl_pres := inv_w.vals_lvl_pres
              no_large := fun hnol => by
                have h0 := inv_w.no_large hnol
                dsimp only [InnerNoLarge, vs_w] at h0 ⊢
                rw [hend_eq] at h0
                simpa only [show h'.cur_vars = h.cur_vars from rfl, ArrVals.set] using h0
              split_w := by
                have hc_eq : h'.cur_vars = h.cur_vars := rfl
                have ha_eq : h'.arena_len = h.arena_len := rfl
                have hw_eq : h'.wlen = h.wlen := rfl
                have hww : vs_w.watch_vec = vs.watch_vec := rfl
                rw [hc_eq, ha_eq, hw_eq, hww, ← hend_eq]
                exact inv_w.split_w
              split_pairs := by
                have hc_eq : h'.cur_vars = h.cur_vars := rfl
                have ha_eq : h'.arena_len = h.arena_len := rfl
                have hww : vs_w.watch_vec = vs.watch_vec := rfl
                rw [hc_eq, ha_eq, hww, ← hend_eq]
                exact inv_w.split_pairs
              other_wlp := by
                have hc_eq : h'.cur_vars = h.cur_vars := rfl
                have ha_eq : h'.arena_len = h.arena_len := rfl
                have hww : vs_w.watch_vec = vs.watch_vec := rfl
                rw [hc_eq, ha_eq, hww]
                exact inv_w.other_wlp
              del_ok := inv_w.del_ok
              del_pairs := inv_w.del_pairs
              del_mul3 := inv_w.del_mul3
              del_bound := inv_w.del_bound
              del_zero := inv_w.del_zero
              unfl_eq := inv_w.unfl_eq
              unass_eq := inv_w.unass_eq
              confl_ok := hconfl_ok
              not_ignored := fun hc => by
                dsimp only [h', FullHdr.set_confl_type, FullHdr.set_confl_lit0,
                  FullHdr.set_confl_lit1] at hc
                cases hc
              mem := by
                have hc := ArrSet.congr_hdr (h' := h') rfl (as := propSearchArrs) (vs := vs_w)
                rw [← hc]
                exact pack_pk (hMem := hMem') vs vs_w inv.ctx_valid.1 hwstk_ptr rfl (by assumption)
                  hpres_w (by framecalc) }
      · ftactic =>
          have hngt_raw : BitVec.slt (BitVec.signExtend 32 (BitVec.truncate 8 0#32))
              (BitVec.signExtend 32 ov) = false := by
            rw [← hov_mod]; exact by assumption
          have hne1 : ov ≠ 1#8 := fun h1 => by
            rw [← bv8_sgt0_iff hdom] at h1; rw [h1] at hngt_raw; cases hngt_raw
          have hnslt : (BitVec.signExtend 32 ov).slt
              (BitVec.signExtend 32 (BitVec.truncate 8 0#32)) = false := by
            rw [← hov_mod]; exact by assumption
          exact innerBinUnitBranch hDeact inv_w hnl_lvl hot_lt hent_bin hp1 hp_lt hdom hov_w hne1
            hnslt
            (pack_pk_arr vs vs_w inv.ctx_valid.1 hwstk_ptr rfl (by assumption) hpres_w
              (by framecalc))
            hj

end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
