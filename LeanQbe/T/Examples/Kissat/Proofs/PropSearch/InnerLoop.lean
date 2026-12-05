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
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerBin
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerLargeHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerLarge
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerScan
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Inner Watch-Scan Loop (`Proofs.PropSearch.InnerLoop`)

Structured QBE expressions and FrameCalc WP proofs for the `J4` inner watch-list scan loop:
1. `innerLargeScanExpr` / `innerLargeScanExpr_wp`: replacement search and dispatch to
   `innerReplDelExpr` / `innerNoReplExpr`.
2. `innerLargeNonGarbExpr` / `innerLargeNonGarbExpr_wp`: non-garbage large-clause dispatch.
3. `innerLargeStepExpr` / `innerLargeStepExpr_wp`: blocking literal check and garbage filter.
4. `innerLoopExpr` / `innerLoopExpr_wp`: full `J4` inner watch loop over `[p, end_v)`.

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
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 1. Structured Expressions -/

/-- Loads `csz`/`pos` for a large clause whose second watch is not satisfied, scans for a
replacement literal, and dispatches to `innerReplDelExpr` or `innerNoReplExpr`. -/
@[expose] public def innerLargeScanExpr (dynProb hasReplSelf hasIgnoreCheck stopOnConfl : Bool)
    (ignoreArg : Arg Val i64) (ctx : PropStaticCtx) (wstkPtr : BitVec 64)
    (ov : BitVec 8) (w0 other notLit32 cref nl_lvl : BitVec 32)
    (cbase3 p2 tk1 : BitVec 64) (st : PropInnerState)
    (jLp : Cont [i64, i64, i64, i64, i64, i64, i64])
    (kConflLarge : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64])
    (kOvf : BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 64 →
      Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  cLet (OpCode.zext 32 64) (Arg.var cref, ()) fun cr64b =>
    cLet (OpCode.add i64) (Arg.var cr64b.1, Arg.imm 2, ()) fun szidx =>
      cLet (OpCode.mul i64) (Arg.var szidx.1, Arg.imm 4, ()) fun szoff =>
        cLet (OpCode.add i64) (Arg.var ctx.arenaPtr, Arg.var szoff.1, ()) fun szaddr =>
          cLd i32 (Arg.var szaddr.1) fun csz32 =>
            cLet (OpCode.zext 32 64) (Arg.var csz32, ()) fun csz64 =>
              cLet (OpCode.zext 32 64) (Arg.var cref, ()) fun cr64c =>
                cLet (OpCode.add i64) (Arg.var cr64c.1, Arg.imm 1, ()) fun sidx =>
                  cLet (OpCode.mul i64) (Arg.var sidx.1, Arg.imm 4, ()) fun soff =>
                    cLet (OpCode.add i64) (Arg.var ctx.arenaPtr, Arg.var soff.1, ()) fun saddr =>
                      cLd i32 (Arg.var saddr.1) fun pos32 =>
                        cLet (OpCode.zext 32 64) (Arg.var pos32, ()) fun pos64 =>
                          innerScanWrapExpr ctx cbase3 csz64.1 pos64.1
                            (fun ri repl =>
                              cLet (OpCode.add i64) (Arg.var tk1, Arg.imm 1, ()) fun tk2 =>
                                cLet (OpCode.zext 32 64) (Arg.var cref, ()) fun cr64d =>
                                  cLet (OpCode.add i64) (Arg.var cr64d.1, Arg.imm 1, ())
                                    fun sidx2 =>
                                    cLet (OpCode.mul i64) (Arg.var sidx2.1, Arg.imm 4, ())
                                      fun soff2 =>
                                      cLet (OpCode.add i64)
                                        (Arg.var ctx.arenaPtr, Arg.var soff2.1, ()) fun saddr2 =>
                                        cLet (OpCode.trunc 64 32) (Arg.var ri, ()) fun ri32 =>
                                          cSt i32 (Arg.var ri32.1) (Arg.var saddr2.1)
                                            (innerReplDelExpr hasReplSelf ctx wstkPtr other repl
                                              notLit32 cref cbase3 ri st tk2.1 p2 jLp
                                              (kOvf tk2.1 p2 other repl cref ri)))
                            (innerNoReplExpr dynProb hasIgnoreCheck stopOnConfl ignoreArg ctx
                              wstkPtr ov w0 other notLit32 cref cbase3 csz64.1 nl_lvl
                              { st with ticks := tk1 } p2 jLp kConflLarge)

/-- Post-`cgarb` dispatch on `l0, l1, other, ov` for non-garbage large watched clauses. -/
@[expose] public def innerLargeNonGarbExpr (dynProb hasReplSelf hasIgnoreCheck stopOnConfl : Bool)
    (ignoreArg : Arg Val i64) (ctx : PropStaticCtx) (wstkPtr : BitVec 64)
    (notLit32 w0 cref nl_lvl : BitVec 32) (p2 tk1 : BitVec 64) (st : PropInnerState)
    (jLp : Cont [i64, i64, i64, i64, i64, i64, i64])
    (kConflLarge : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64])
    (kOvf : BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 64 →
      Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  cLet (OpCode.zext 32 64) (Arg.var cref, ()) fun cr64a =>
    cLet (OpCode.add i64) (Arg.var cr64a.1, Arg.imm 3, ()) fun cbase3 =>
      cLet (OpCode.mul i64) (Arg.var cbase3.1, Arg.imm 4, ()) fun off0 =>
        cLet (OpCode.add i64) (Arg.var ctx.arenaPtr, Arg.var off0.1, ()) fun addr0 =>
          cLd i32 (Arg.var addr0.1) fun l0 =>
            cLet (OpCode.add i64) (Arg.var cbase3.1, Arg.imm 1, ()) fun cbase4 =>
              cLet (OpCode.mul i64) (Arg.var cbase4.1, Arg.imm 4, ()) fun off1 =>
                cLet (OpCode.add i64) (Arg.var ctx.arenaPtr, Arg.var off1.1, ()) fun addr1 =>
                  cLd i32 (Arg.var addr1.1) fun l1 =>
                    cLet (OpCode.xor i32) (Arg.var l0, Arg.var l1, ()) fun lxor =>
                      cLet (OpCode.xor i32) (Arg.var lxor.1, Arg.var notLit32, ()) fun other =>
                        cLet (OpCode.zext 32 64) (Arg.var other.1, ()) fun oth64 =>
                          cLet (OpCode.add i64) (Arg.var ctx.valsPtr, Arg.var oth64.1, ())
                            fun ovaddr =>
                            cLd i8 (Arg.var ovaddr.1) fun ov =>
                              cLet (OpCode.trunc 32 8) (Arg.imm 0, ()) fun oz8 =>
                                cLet (OpCode.sext 8 32) (Arg.var ov, ()) fun sov =>
                                  cLet (OpCode.sext 8 32) (Arg.var oz8.1, ()) fun soz =>
                                    cLet (OpCode.cmp CmpOp.sgt i32 Ty.bool (by decide))
                                      (Arg.var sov.1, Arg.var soz.1, ()) fun osgt =>
                                      Expr.jnz (Arg.var osgt.1)
                                        (innerStorePairContExpr wstkPtr other.1 cref st tk1 p2 jLp)
                                        (innerLargeScanExpr dynProb hasReplSelf hasIgnoreCheck
                                          stopOnConfl ignoreArg ctx wstkPtr ov w0 other.1 notLit32
                                          cref nl_lvl cbase3.1 p2 tk1 st jLp kConflLarge kOvf)

/-- Large-watch step inside `J4` matching `Src.PropSearch` across all `3` loop variants. -/
@[expose] public def innerLargeStepExpr (dynProb hasReplSelf hasIgnoreCheck stopOnConfl : Bool)
    (ignoreArg : Arg Val i64) (ctx : PropStaticCtx) (wstkPtr : BitVec 64)
    (notLit32 w0 nl_lvl : BitVec 32) (st : PropInnerState)
    (jLp : Cont [i64, i64, i64, i64, i64, i64, i64])
    (kConflLarge : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64])
    (kOvf : BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 64 →
      Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  cLet (OpCode.zext 32 64) (Arg.var w0, ()) fun w0_64 =>
    cLet (OpCode.add i64) (Arg.var ctx.valsPtr, Arg.var w0_64.1, ()) fun wvaddr =>
      cLd i8 (Arg.var wvaddr.1) fun wv =>
        cLet (OpCode.trunc 32 8) (Arg.imm 0, ()) fun z8 =>
          cLet (OpCode.sext 8 32) (Arg.var wv, ()) fun swv =>
            cLet (OpCode.sext 8 32) (Arg.var z8.1, ()) fun sz8 =>
              cLet (OpCode.cmp CmpOp.sgt i32 Ty.bool (by decide))
                (Arg.var swv.1, Arg.var sz8.1, ()) fun wsgt =>
                Expr.jnz (Arg.var wsgt.1)
                  (cLet (OpCode.add i64) (Arg.var st.p, Arg.imm 1, ()) fun p1 =>
                    cLet (OpCode.mul i64) (Arg.var p1.1, Arg.imm 4, ()) fun p1off =>
                      cLet (OpCode.add i64) (Arg.var wstkPtr, Arg.var p1off.1, ()) fun p1addr =>
                        cLd i32 (Arg.var p1addr.1) fun cref =>
                          cLet (OpCode.add i64) (Arg.var st.p, Arg.imm 2, ()) fun p2 =>
                            innerStorePairContExpr wstkPtr w0 cref st st.ticks p2.1 jLp)
                  (cLet (OpCode.add i64) (Arg.var st.p, Arg.imm 1, ()) fun p1 =>
                    cLet (OpCode.mul i64) (Arg.var p1.1, Arg.imm 4, ()) fun p1off =>
                      cLet (OpCode.add i64) (Arg.var wstkPtr, Arg.var p1off.1, ()) fun p1addr =>
                        cLd i32 (Arg.var p1addr.1) fun cref =>
                          cLet (OpCode.add i64) (Arg.var st.p, Arg.imm 2, ()) fun p2 =>
                            cLet (OpCode.add i64) (Arg.var st.ticks, Arg.imm 1, ()) fun tk1 =>
                              cLet (OpCode.zext 32 64) (Arg.var cref, ()) fun cr64 =>
                                cLet (OpCode.mul i64) (Arg.var cr64.1, Arg.imm 4, ()) fun croff =>
                                  cLet (OpCode.add i64) (Arg.var ctx.arenaPtr, Arg.var croff.1, ())
                                    fun craddr =>
                                    cLd i32 (Arg.var craddr.1) fun hdrWord =>
                                      cLet (OpCode.and i32) (Arg.var hdrWord, Arg.imm 524288, ())
                                        fun gb =>
                                        cLet (OpCode.cmp CmpOp.ne i32 Ty.bool (by decide))
                                          (Arg.var gb.1, Arg.imm 0, ()) fun cgarb =>
                                          Expr.jnz (Arg.var cgarb.1)
                                            (Expr.jump jLp
                                              (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl,
                                                Arg.var tk1.1, Arg.var p2.1, Arg.var st.q,
                                                Arg.var st.di, ()))
                                            (innerLargeNonGarbExpr dynProb hasReplSelf
                                              hasIgnoreCheck stopOnConfl ignoreArg ctx wstkPtr
                                              notLit32 w0 cref nl_lvl p2.1 tk1.1 st jLp kConflLarge
                                              kOvf))

/-- Full `J4` inner watch-list scan loop over `[st0.p, end_v)`. -/
@[expose] public def innerLoopExpr (dynProb hasReplSelf hasIgnoreCheck stopOnConfl : Bool)
    (ignoreArg : Arg Val i64) (ctx : PropStaticCtx) (wstkPtr end_v : BitVec 64)
    (notLit32 nl_lvl : BitVec 32) (st0 : PropInnerState)
    (kEnd : PropInnerState → Expr Val Cont [i64])
    (kConflBin : PropInnerState → BitVec 32 → BitVec 64 → BitVec 64 → Expr Val Cont [i64])
    (kConflLarge : PropInnerState → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64])
    (kOvf : PropInnerState → BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → BitVec 32 →
      BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64, i64, i64, i64, i64, i64]])
    (fun jLp =>
      Blocks.cons
        (fun b =>
          let st : PropInnerState :=
            ⟨b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1⟩
          cLet (OpCode.cmp CmpOp.ult i64 Ty.bool (by decide)) (Arg.var st.p, Arg.var end_v, ())
            fun cond =>
            Expr.jnz (Arg.var cond.1)
              (cLet (OpCode.mul i64) (Arg.var st.p, Arg.imm 4, ()) fun poff =>
                cLet (OpCode.add i64) (Arg.var wstkPtr, Arg.var poff.1, ()) fun paddr =>
                  cLd i32 (Arg.var paddr.1) fun w0 =>
                    cLet (OpCode.and i32) (Arg.var w0, Arg.imm 2147483648, ()) fun bbit =>
                      cLet (OpCode.cmp CmpOp.ne i32 Ty.bool (by decide))
                        (Arg.var bbit.1, Arg.imm 0, ()) fun isBin =>
                        Expr.jnz (Arg.var isBin.1)
                          (innerBinStepExpr dynProb stopOnConfl ctx wstkPtr notLit32 w0 nl_lvl st
                            jLp.1 (kConflBin st))
                          (innerLargeStepExpr dynProb hasReplSelf hasIgnoreCheck stopOnConfl
                            ignoreArg ctx wstkPtr notLit32 w0 nl_lvl st jLp.1
                            (kConflLarge st) (kOvf st)))
              (kEnd st))
        Blocks.nil)
    fun jLp =>
    Expr.jump jLp.1 (Arg.var st0.tend, Arg.var st0.unass, Arg.var st0.unfl, Arg.var st0.ticks,
      Arg.var st0.p, Arg.var st0.q, Arg.var st0.di, ())

/-! ## 2. Invariant & Slice Helpers -/

private theorem watchSlice_drop_large {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {not_lit p end_v : Nat} {w0 cref : BitVec 32}
    (hrem : WatchSliceOk F_cur cv al ar wstk not_lit p (end_v - p))
    (hp_lt2 : p + 2 ≤ end_v) (hp0 : wstk[p]? = some w0) (hp1 : wstk[p + 1]? = some cref)
    (hfl : w0 &&& pwBinFlag = 0#32) :
    WatchSliceOk F_cur cv al ar wstk not_lit (p + 2) (end_v - (p + 2)) ∧
      cref.toNat < 2147483648 ∧ cref.toNat ∈ arenaClauseRefs ar al := by
  generalize hrem_len : end_v - p = remLen at hrem
  have hsub_ne : remLen ≠ 0 := by omega
  cases hrem with
  | empty => exact absurd rfl hsub_ne
  | bin hw0 hbin _ _ _ _ =>
      rw [hp0, Option.some.injEq] at hw0; subst hw0; exact absurd hfl hbin
  | large hw0 hcr hfl_w hcr_lt hcr_ref htail =>
      rw [hp0, Option.some.injEq] at hw0; subst hw0
      rw [hp1, Option.some.injEq] at hcr; subst hcr
      rename_i rem_n
      exact ⟨(show end_v - (p + 2) = rem_n by omega) ▸ htail, hcr_lt, hcr_ref⟩

private theorem splitPairs_pair_props {cv al : Nat} {oom : BitVec 64}
    {ar wstk : List (BitVec 32)} {not_lit off q p end_v : Nat} {w0 cref : BitVec 32}
    (hsp : SplitLargePairsOk cv al oom ar wstk not_lit off q p end_v)
    (hnot_lt : not_lit < 2 ^ 32)
    (hp_lt2 : p + 2 ≤ end_v) (hp0 : wstk[p]? = some w0) (hp1 : wstk[p + 1]? = some cref)
    (hfl : w0 &&& pwBinFlag = 0#32) :
    w0.toNat < 2 * cv ∧
      (oom = 0#64 → ((ar[cref.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false →
        ar[cref.toNat + 3]?.getD 0#32 = BitVec.ofNat 32 not_lit ∨
        ar[cref.toNat + 4]?.getD 0#32 = BitVec.ofNat 32 not_lit) := by
  have hunf : arenaWatchLargePairs wstk p (end_v - p) =
      (w0, cref) :: arenaWatchLargePairs wstk (p + 2) (end_v - (p + 2)) := by
    obtain ⟨r, hr⟩ : ∃ r, end_v - p = r + 2 := ⟨end_v - (p + 2), by omega⟩
    have hk : end_v - (p + 2) = r := by omega
    rw [hr, hk]
    cases r <;>
      simp [arenaWatchLargePairs, hp0, hp1, show w0 &&& 0x80000000#32 = 0#32 from hfl]
  have hpr :=
    hsp.2 (w0, cref) (by rw [hunf]; exact List.mem_append_right _ (List.mem_cons_self ..))
  refine ⟨hpr.1, fun hoom hng => ?_⟩
  rcases hpr.2.2 hoom hng with h3 | h4
  · exact Or.inl (BitVec.eq_of_toNat_eq (by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnot_lt, h3]))
  · exact Or.inr (BitVec.eq_of_toNat_eq (by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnot_lt, h4]))

private theorem arenaWatchLargePairs_unfold_large {wstk : List (BitVec 32)}
    {p end_v : Nat} {w0 cref : BitVec 32} (hp_lt2 : p + 2 ≤ end_v)
    (hp0 : wstk[p]? = some w0) (hp1 : wstk[p + 1]? = some cref)
    (hfl : w0 &&& pwBinFlag = 0#32) :
    arenaWatchLargePairs wstk p (end_v - p) =
      (w0, cref) :: arenaWatchLargePairs wstk (p + 2) (end_v - (p + 2)) := by
  obtain ⟨r, hr⟩ : ∃ r, end_v - p = r + 2 := ⟨end_v - (p + 2), by omega⟩
  have hk : end_v - (p + 2) = r := by omega
  rw [hr, hk]
  cases r <;>
    simp [arenaWatchLargePairs, hp0, hp1, show w0 &&& 0x80000000#32 = 0#32 from hfl]

private theorem arenaWatchLargePairs_congr_set2 {wstk : List (BitVec 32)}
    {q0 p len : Nat} {w cref : BitVec 32} (hq_lt : q0 + 1 < p) :
    arenaWatchLargePairs ((wstk.set q0 w).set (q0 + 1) cref) p len =
      arenaWatchLargePairs wstk p len :=
  arenaWatchLargePairs_congr fun idx hidx => by
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]

private theorem propInnerInv_drop_large_garb {mode : PropSearchMode} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ctx : PropStaticCtx} {hSlice hMem h : FullHdr} {vs0 vs : ArrVals}
    {notLit32 w0 cref : BitVec 32} {off end_v : Nat} {st : PropInnerState} {tk' : BitVec 64}
    (inv : PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem notLit32 off end_v h vs st)
    (hp_lt2 : st.p.toNat + 2 ≤ end_v) (hp0 : vs.watch_stk[st.p.toNat]? = some w0)
    (hp1 : vs.watch_stk[st.p.toNat + 1]? = some cref) (hfl : w0 &&& pwBinFlag = 0#32) :
    PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem notLit32 off end_v h vs
      { st with ticks := tk', p := st.p + 2#64 } := by
  have ⟨hrem_tail, _, _⟩ := watchSlice_drop_large inv.split_w.rem_slice hp_lt2 hp0 hp1 hfl
  have hwl := inv.lens .watch_stk (by decide)
  have hend_le := SplitWatchesInv.end_le_wlen inv.split_w inv.not_lt
  have hwlen_le := inv.bounds.dense.wlen_le
  have hwlt := inv.bounds.dense.wcap_lt
  unfold dimacsBound at hwlt
  have hp2_to : (st.p + 2#64).toNat = st.p.toNat + 2 := bv64_add2_toNat (by omega)
  have hsw' := SplitWatchesInv.advance_rem inv.split_w (p' := st.p.toNat + 2)
    (by omega) hp_lt2 hrem_tail
  have hsp' := splitLargePairsOk_step_large_skip inv.split_pairs hp_lt2 hp0 hp1 hfl
  have hunf := arenaWatchLargePairs_unfold_large hp_lt2 hp0 hp1 hfl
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
      lens := inv.lens
      unowned := inv.unowned
      nw := inv.nw
      nd := inv.nd
      srch_ok := inv.srch_ok
      perm_eq := inv.perm_eq
      trail_ext := inv.trail_ext
      rsns_pres := inv.rsns_pres
      vals_lvl_pres := inv.vals_lvl_pres
      no_large := fun hnol =>
        False.elim (innerNoLarge_large_absurd (inv.no_large hnol) hp_lt2 hp0 hfl)
      split_w := by simpa only [hp2_to] using hsw'
      split_pairs := by simpa only [hp2_to] using hsp'
      other_wlp := inv.other_wlp
      del_ok := inv.del_ok
      del_pairs := inv.del_pairs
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
        rw [hp2_to] at hmem
        exact inv.del_not_rem j hj (by rw [hunf]; exact List.mem_cons_of_mem _ hmem) }

private theorem propInnerInv_write_large_other {mode : PropSearchMode} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ctx : PropStaticCtx} {hSlice hMem h : FullHdr} {vs0 vs : ArrVals}
    {notLit32 w0 other cref : BitVec 32} {off end_v : Nat} {st : PropInnerState} {tk' : BitVec 64}
    (inv : PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem notLit32 off end_v h vs st)
    (hp_lt2 : st.p.toNat + 2 ≤ end_v) (hp0 : vs.watch_stk[st.p.toNat]? = some w0)
    (hp1 : vs.watch_stk[st.p.toNat + 1]? = some cref) (hfl : w0 &&& pwBinFlag = 0#32)
    (hoth_lt : other.toNat < 2 * h.cur_vars.toNat) (hoth_f : other &&& pwBinFlag = 0#32) :
    let ws' := (vs.watch_stk.set st.q.toNat other).set (st.q.toNat + 1) cref
    let vs' := vs.set ArrayFieldTag.watch_stk ws'
    let st' := { st with ticks := tk', p := st.p + 2#64, q := st.q + 2#64 }
    PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem notLit32 off end_v h vs' st' ∧
      st.q.toNat + 1 < vs.watch_stk.length ∧
      (st.p + 2#64).toNat = st.p.toNat + 2 ∧ (st.q + 2#64).toNat = st.q.toNat + 2 := by
  intro ws' vs' st'
  have ⟨hrem_tail, hcr_lt, hcr_ref⟩ :=
    watchSlice_drop_large inv.split_w.rem_slice hp_lt2 hp0 hp1 hfl
  have hwl : vs.watch_stk.length = h.wcap.toNat := inv.lens .watch_stk (by decide)
  have hend_le := SplitWatchesInv.end_le_wlen inv.split_w inv.not_lt
  have hwlen_le := inv.bounds.dense.wlen_le
  have hq_le_p := inv.split_w.q_le_p
  have hq_ge := inv.split_w.q_ge
  have hq_bnd : st.q.toNat + 1 < vs.watch_stk.length := by omega
  have hwlt := inv.bounds.dense.wcap_lt
  unfold dimacsBound at hwlt
  have hp2_to : (st.p + 2#64).toNat = st.p.toNat + 2 := bv64_add2_toNat (by omega)
  have hq2_to : (st.q + 2#64).toNat = st.q.toNat + 2 := bv64_add2_toNat (by omega)
  have hsw1 := SplitWatchesInv.advance_rem inv.split_w (p' := st.p.toNat + 2)
    (by omega) hp_lt2 hrem_tail
  have hsw' := SplitWatchesInv.write_large hsw1 inv.not_lt (by omega) hq_bnd hoth_f hcr_lt hcr_ref
  have hsp' := splitLargePairsOk_step_large_keep_lit inv.split_w inv.split_pairs
    hq_le_p hp_lt2 hq_bnd hp0 hp1 hfl hoth_lt hoth_f
  have hpres : ∀ a, a ≠ .watch_stk → vs'.get a = vs.get a := fun a ha => by
    cases a <;> first | exact False.elim (ha rfl) | rfl
  have hws'_len : ws'.length = expectedArrLen h .watch_stk := by
    simpa [ws', expectedArrLen, List.length_set] using hwl
  have hl' : ArrLensOk h propSearchArrs vs' := propArrLensOk_set inv.lens hws'_len
  have hew_eq : emptyWatchArrs h vs' = emptyWatchArrs h vs := by
    cases h <;> cases vs <;> rfl
  have hunf := arenaWatchLargePairs_unfold_large hp_lt2 hp0 hp1 hfl
  have hcongr_rem : arenaWatchLargePairs ws' (st.p.toNat + 2) (end_v - (st.p.toNat + 2)) =
      arenaWatchLargePairs vs.watch_stk (st.p.toNat + 2) (end_v - (st.p.toNat + 2)) :=
    arenaWatchLargePairs_congr_set2 (by omega)
  have hlay := inv.split_w.layout
  have hoff_not := inv.split_w.off_eq
  have hsz_not := inv.split_w.sz_eq
  have howlp1 := otherWlp_write_slice (w := other) hlay hoff_not hsz_not inv.not_lt
    hq_ge (by omega) inv.other_wlp
  have hlay1 : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec
      (vs.watch_stk.set st.q.toNat other) :=
    { bounds := hlay.bounds
      pos_off := hlay.pos_off
      disjoint := hlay.disjoint
      no_sentinel := fun l hl idx hidx => by
        by_cases hq_idx : watchOff vs.watch_vec l + idx = st.q.toNat
        · rw [hq_idx, List.getElem?_set_self (by omega)]
          intro heq
          have hnz : (0xFFFFFFFF#32 &&& pwBinFlag) ≠ 0#32 := by decide
          exact hnz (Option.some.inj heq ▸ hoth_f)
        · rw [List.getElem?_set_ne (Ne.symm hq_idx)]
          exact hlay.no_sentinel l hl idx hidx }
  have howlp2 := otherWlp_write_slice (q := st.q.toNat + 1) (w := cref) hlay1 hoff_not hsz_not
    inv.not_lt (by omega) (by omega) howlp1
  have hdel_p1 := delayedWatchesPairsOk_write_slice (w := other) hlay hoff_not hsz_not inv.not_lt
    hq_ge (by omega) inv.del_ok inv.del_pairs
  have hdel_p' := delayedWatchesPairsOk_write_slice (q := st.q.toNat + 1) (w := cref) hlay1
    hoff_not hsz_not inv.not_lt (by omega) (by omega) inv.del_ok hdel_p1
  refine ⟨{
    ctx_valid := inv.ctx_valid
    cfg_mem := inv.cfg_mem
    mem_sync := inv.mem_sync
    cfg_eq := inv.cfg_eq
    hdr_sync := inv.hdr_sync
    hdr_pres := inv.hdr_pres
    mem_pres := inv.mem_pres
    mem_tp := inv.mem_tp
    bounds := inv.bounds
    lens := hl'
    unowned := fun a ha => by
      rw [hpres a (fun heq => ha (by subst heq; decide))]; exact inv.unowned a ha
    nw := by rw [hew_eq]; exact inv.nw
    nd := inv.nd
    srch_ok := inv.srch_ok
    perm_eq := inv.perm_eq
    trail_ext := ⟨inv.trail_ext.trail_end_ge, inv.trail_ext.trail_pres,
      inv.trail_ext.values_pres, inv.trail_ext.level_pres, inv.trail_ext.trail_pos_pres⟩
    rsns_pres := inv.rsns_pres
    vals_lvl_pres := inv.vals_lvl_pres
    no_large := fun hnol =>
      False.elim (innerNoLarge_large_absurd (inv.no_large hnol) hp_lt2 hp0 hfl)
    split_w := by simpa only [vs', st', ArrVals.set, hp2_to, hq2_to] using hsw'
    split_pairs := by simpa only [vs', st', ArrVals.set, hp2_to, hq2_to] using hsp'
    other_wlp := fun l hl hne => by simpa only [vs', ArrVals.set] using howlp2 l hl hne
    del_ok := inv.del_ok
    del_pairs := by simpa only [vs', st', ArrVals.set] using hdel_p'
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
      dsimp only [st', vs', ArrVals.set] at hj hmem
      rw [hp2_to] at hmem
      have hmem' : (vs.delayed[3 * j + 2]?.getD 0#32).toNat ∈
          (arenaWatchLargePairs vs.watch_stk (st.p.toNat + 2)
            (end_v - (st.p.toNat + 2))).map (·.2.toNat) := by
        rw [hcongr_rem] at hmem; exact hmem
      exact inv.del_not_rem j hj (by rw [hunf]; exact List.mem_cons_of_mem _ hmem')
  }, hq_bnd, hp2_to, hq2_to⟩

/-! ## 3. `innerLargeScanExpr_wp`, `innerLargeNonGarbExpr_wp`, `innerLargeStepExpr_wp` -/

/-- WP proof for `innerLargeScanExpr`. -/
public theorem innerLargeScanExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {hasIgnoreCheck : Bool} {ignoreVal : BitVec 64} {ignoreArg : Arg Val i64}
    {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)} {ctx : PropStaticCtx}
    {hSlice : FullHdr} {vs0 : ArrVals} {hMem h : FullHdr} {vs : ArrVals}
    {wstkPtr cbase3 p2 tk1 : BitVec 64} {ov : BitVec 8}
    {w0 other notLit32 cref nl_lvl : BitVec 32}
    {off end_v : Nat} {st : PropInnerState} {R : Mem 64 → Prop}
    {jLp : Cont [i64, i64, i64, i64, i64, i64, i64]}
    {kConflLarge : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    {kOvf : BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 64 →
      Expr Val Cont [i64]}
    (hDeact : Γ.Has "kissat_deactivate_variable" kissatDeactivateVariableSpec)
    (inv : PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem notLit32 off end_v h vs st)
    (hwstk : wstkPtr = h.watch_stk) (hp2 : p2 = st.p + 2#64) (hp_lt2 : st.p.toNat + 2 ≤ end_v)
    (hp0 : vs.watch_stk[st.p.toNat]? = some w0)
    (hp1 : vs.watch_stk[st.p.toNat + 1]? = some cref) (hfl : w0 &&& pwBinFlag = 0#32)
    (hcbase3 : cbase3.toNat = cref.toNat + 3) (hcref_31 : cref.toNat < 2147483648)
    (hcref_ref : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hcref_ng : arenaClauseGarb vs.arena cref.toNat = false)
    (hl01 : (vs.arena[cref.toNat + 3]?.getD 0#32 = notLit32 ∧
        vs.arena[cref.toNat + 4]?.getD 0#32 = other) ∨
      (vs.arena[cref.toNat + 4]?.getD 0#32 = notLit32 ∧
        vs.arena[cref.toNat + 3]?.getD 0#32 = other))
    (hw0_lt : w0.toNat < 2 * h.cur_vars.toNat)
    (hoth_lt : other.toNat < 2 * h.cur_vars.toNat) (hoth_f : other &&& pwBinFlag = 0#32)
    (hov_eq : ov = vs.values[other.toNat]?.getD 0#8) (hov_nf : ov = 0#8 ∨ ov = 0xFF#8)
    (hnl_lvl : nl_lvl = vs.level[notLit32.toNat / 2]?.getD 0#32)
    (hign_arg : ignoreArg = Arg.var ignoreVal ∨ ignoreArg = Arg.imm ignoreVal)
    (hign_mode : hasIgnoreCheck = true →
      (mode.useIgnore = true → ignoreVal = ctx.ignore_ref) ∧
      (mode.useIgnore = false → ignoreVal = 0xFFFFFFFF#64))
    (hno_ign : hasIgnoreCheck = false → mode.useIgnore = false)
    (hm : (array (t := i32) ctx.arenaPtr vs.arena ⋆
      array (t := i8) ctx.valsPtr vs.values ⋆
      (Eq (hMem.At ctx.hp) ⋆
        ArrSet h (propSearchArrs.filter (· ∉ [.arena, .values])) vs ⋆ R)) m)
    (hk_loop : ∀ (hMem' h' : FullHdr) (vs' : ArrVals) (st' : PropInnerState) (m' : Mem 64),
      PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem' notLit32 off end_v h' vs' st' →
      hMem'.confl_lit0 = hMem.confl_lit0 → hMem'.confl_lit1 = hMem.confl_lit1 →
      PropInnerState.measure end_v st' < PropInnerState.measure end_v st →
      (Eq (hMem'.At ctx.hp) ⋆ ArrSet h' propSearchArrs vs' ⋆ R) m' →
      jLp st'.proj m')
    (hk_confl : ∀ (hMem' h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      mode.stopOnConfl = true →
      PropConflictExit mode F0 F_cur ctx hSlice vs0 notLit32 off hMem' h' vs'
        st.tend st.unass st.unfl tk1 (st.p + 2#64) (st.q + 2#64) st.di R m' →
      end_v = off + watchSize vs'.watch_vec notLit32.toNat →
      wp Γ Q X (kConflLarge tk1 (st.p + 2#64) (st.q + 2#64)) m')
    (hk_ovf : ∀ (tk2 : BitVec 64) (repl : BitVec 32) (ri : BitVec 64) (vs' : ArrVals)
        (m' : Mem 64),
      PropOvfExit mode F0 F_cur ctx hSlice vs0 hMem h vs' notLit32 w0 cref other repl
        off end_v ri { st with ticks := tk2, p := p2 } R m' →
      wp Γ Q X (kOvf tk2 p2 other repl cref ri) m') :
    wp Γ Q X
      (innerLargeScanExpr mode.dynProb mode.hasReplSelf hasIgnoreCheck mode.stopOnConfl ignoreArg
        ctx wstkPtr ov w0 other notLit32 cref nl_lvl cbase3 p2 tk1 st jLp kConflLarge kOvf)
      m := by
  unfold innerLargeScanExpr
  dsimp only [cLet, cLd]
  have har_len : vs.arena.length = h.arena_cap.toNat := inv.lens .arena (by decide)
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := inv.lens .values (by decide)
  have har_cap_lt := inv.bounds.dense.arena_cap_lt
  have hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat := inv.bounds.dense.arena_len_le
  have hmv_lt := inv.bounds.dense.max_vars_lt
  have hcv_le := inv.bounds.dense.cur_vars_le
  have hwcap_lt := inv.bounds.dense.wcap_lt
  have hwlen : vs.watch_stk.length = h.wcap.toNat := inv.lens .watch_stk (by decide)
  have hwlen_le := inv.bounds.dense.wlen_le
  have hend_le := SplitWatchesInv.end_le_wlen inv.split_w inv.not_lt
  unfold dimacsBound at har_cap_lt hmv_lt hwcap_lt
  have hwf := inv.nw.arena.refs_wf cref.toNat hcref_ref
  have hcsz_ge3 : 3 ≤ arenaClauseSize vs.arena cref.toNat := hwf.2.1
  have hwf_bd : cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤ h.arena_len.toNat :=
    Nat.le_trans hwf.2.2.1 hwf.2.2.2.1
  have hfit : cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤ vs.arena.length := by omega
  have hsz_off : (BitVec.setWidth 64 cref + 2#64).toNat = cref.toNat + 2 := by
    rw [bv64_add_toNat (by simp [BitVec.toNat_setWidth]; omega)]
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : cref.toNat < 2 ^ 64)]
  have hpos_off : (BitVec.setWidth 64 cref + 1#64).toNat = cref.toNat + 1 := by
    rw [bv64_add1_toNat (by simp [BitVec.toNat_setWidth]; omega)]
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : cref.toNat < 2 ^ 64)]
  have har2_bd : cref.toNat + 2 < vs.arena.length := by omega
  have har1_bd : cref.toNat + 1 < vs.arena.length := by omega
  let csz32 := vs.arena[cref.toNat + 2]'har2_bd
  have hcsz32_eq : csz32.toNat = arenaClauseSize vs.arena cref.toNat := by
    simp [csz32, arenaClauseSize, List.getElem?_eq_getElem har2_bd]
  let pos32 := vs.arena[cref.toNat + 1]'har1_bd
  have hsrch := inv.srch_ok cref.toNat hcref_ref (by
    simp only [arenaClauseGarb, arenaHdr] at hcref_ng; simp [hcref_ng])
  have hpos_ge : 2 ≤ pos32.toNat := by
    simpa [pos32, List.getElem?_eq_getElem har1_bd] using hsrch.1
  have hpos_lt : pos32.toNat < csz32.toNat := by
    simpa [pos32, csz32, List.getElem?_eq_getElem har1_bd,
      List.getElem?_eq_getElem har2_bd] using hsrch.2
  have hcsz64 : (BitVec.setWidth 64 csz32).toNat = csz32.toNat := by
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : csz32.toNat < 2 ^ 64)]
  have hpos64 : (BitVec.setWidth 64 pos32).toNat = pos32.toNat := by
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : pos32.toNat < 2 ^ 64)]
  have hcv_ew : (emptyWatchHdr h).cur_vars = h.cur_vars := by
    simp [emptyWatchHdr, FullHdr.set_wlen]
  have hmv_ew : (emptyWatchHdr h).max_vars = h.max_vars := by
    simp [emptyWatchHdr, FullHdr.set_wlen]
  have hlits_lt : ∀ k < csz32.toNat,
      (vs.arena[cref.toNat + 3 + k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat := fun k hk => by
    rw [hcsz32_eq] at hk
    have hm_lit := arena_lit_mem hk hfit
    have h1 := inv.nw.arena.lits_lt cref.toNat hcref_ref hcref_ng _ hm_lit
    rwa [hcv_ew] at h1
  have hvals_dom : ∀ i < 2 * h.cur_vars.toNat,
      vs.values[i]?.getD 0#8 = 0#8 ∨ vs.values[i]?.getD 0#8 = 1#8 ∨
        vs.values[i]?.getD 0#8 = 0xFF#8 := fun i hi =>
    inv.nw.vals_domain i (by rwa [hcv_ew])
  have hp2_to : p2.toNat = st.p.toNat + 2 := by
    rw [hp2]; exact bv64_add2_toNat (by omega)
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine innerScanWrapExpr_wp hcbase3 hcsz64 (by rw [hpos64]; exact hpos_ge)
          (by rw [hpos64]; exact hpos_lt) (by rw [hcsz32_eq]; omega)
          (by omega) hlits_lt (by omega) hvals_dom hm
          (fun ri repl hri_ge hri_lt har_rep hrep_ok => ?_) (fun hrest_f => ?_)
        · have hri_lt_sz : ri.toNat < arenaClauseSize vs.arena cref.toNat := by
            rw [← hcsz32_eq]; exact hri_lt
          have hrep_lt : repl.toNat < 2 * h.cur_vars.toNat := by
            have har_lit : (vs.arena[cref.toNat + 3 + ri.toNat]?.getD 0#32) = repl := by
              simp [har_rep]
            have hm_lit := arena_lit_mem hri_lt_sz hfit
            rw [har_lit] at hm_lit
            have h1 := inv.nw.arena.lits_lt cref.toNat hcref_ref hcref_ng _ hm_lit
            rwa [hcv_ew] at h1
          have hrep_ne : repl.toNat ≠ notLit32.toNat := by
            intro heq
            have hr_eq : vs.values[repl.toNat]?.getD 0#8 =
                vs.values[notLit32.toNat]?.getD 0#8 := by rw [heq]
            rw [inv.not_false] at hr_eq
            rcases hrep_ok with h_eq | h_eq <;> rw [hr_eq] at h_eq <;> cases h_eq
          have hset := propInnerInv_set_srch (tk2 := tk1 + 1#64) inv hp_lt2 hp0 hp1 hfl
            hri_ge hri_lt_sz hcref_ref hcref_ng
          obtain ⟨inv_s, hcr_ref_s, hcr_ng_s, hnot_pref, hnot_rem, hnot_del⟩ := hset
          let nsrch := BitVec.truncate 32 ri
          let vs_s := vs.set .arena (vs.arena.set (cref.toNat + 1) nsrch)
          have hpres_s : ∀ a, a ≠ .arena → vs_s.get a = vs.get a := fun a ha => by
            cases a <;> first | exact False.elim (ha rfl) | rfl
          have har_s_eq : vs_s.arena = vs.arena.set (cref.toNat + 1) nsrch := rfl
          have hri_ne0 : ri.toNat ≠ 0 := by omega
          have hri_ne1 : ri.toNat ≠ 1 := by omega
          have hl01_s : (vs_s.arena[cref.toNat + 3]?.getD 0#32 = notLit32 ∧
              vs_s.arena[cref.toNat + 4]?.getD 0#32 = other) ∨
              (vs_s.arena[cref.toNat + 4]?.getD 0#32 = notLit32 ∧
              vs_s.arena[cref.toNat + 3]?.getD 0#32 = other) := by
            simp only [vs_s, ArrVals.set]
            rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
            exact hl01
          have hrep_s : vs_s.arena[cref.toNat + 3 + ri.toNat]? = some repl := by
            simp only [vs_s, ArrVals.set]
            rw [List.getElem?_set_ne (by omega)]; exact har_rep
          have hri_bd_s : ri.toNat < arenaClauseSize vs_s.arena cref.toNat := by
            simp only [vs_s, ArrVals.set, arenaClauseSize]
            rw [List.getElem?_set_ne (by omega)]; exact hri_lt_sz
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine innerReplDelExpr_wp (h := h) (vs := vs_s) (w0 := w0) (other := other)
                  (repl := repl) (cref := cref) (off := off) (end_v := end_v) (st := st)
                  (tk2 := tk1 + 1#64) (p2 := p2)
                  (by rw [hp2]; exact inv_s)
                  hcbase3 hcref_31 hcr_ref_s hcr_ng_s ⟨hri_ge, hri_bd_s⟩ hrep_s hl01_s
                  hw0_lt hfl hrep_lt hrep_ne hoth_lt hoth_f hnot_pref
                  (by rw [hp2]; exact hnot_rem) hnot_del
                  (fun hnol => innerNoLarge_large_absurd (inv.no_large hnol) hp_lt2 hp0 hfl)
                  (arena_set_srch_pack inv.ctx_valid.2.2.2.2.2.2.2.1 inv.ctx_valid.1
                    hpres_s rfl har_s_eq (by framecalc))
                  (fun vs'' di' m'' inv'' hm'' => hk_loop hMem h vs'' _ m'' inv'' rfl rfl
                    (by dsimp only [PropInnerState.measure]; rw [hp2_to]; omega) hm'')
                  (fun hox => hk_ovf (tk1 + 1#64) repl ri vs_s _ hox)
                  (by have := inv.split_w.q_le_p; rw [hp2_to]; omega)
        · have hm_back : (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m :=
            arrSet_pack_av inv.ctx_valid.2.2.2.2.2.2.2.1 inv.ctx_valid.1 (fun _ _ => rfl) hm
          let st1 : PropInnerState := { st with ticks := tk1 }
          have inv1 : PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem notLit32 off end_v h vs st1 :=
            { inv with }
          have hrest_sz : ∀ r, 2 ≤ r → r < arenaClauseSize vs.arena cref.toNat →
              vs.values[(vs.arena[cref.toNat + 3 + r]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8 :=
            fun r hr2 hr_lt => hrest_f r hr2 (by rw [hcsz32_eq]; exact hr_lt)
          rw [show p2 = st1.p + 2#64 from hp2]
          refine innerNoReplExpr_wp hDeact inv1 hwstk hp_lt2 hp0 hp1 hfl hcref_ng hcbase3
            (by rw [hcsz64, hcsz32_eq]) hl01 hrest_sz hoth_lt hov_eq hov_nf
            hnl_lvl hign_arg hign_mode hno_ign hm_back
            (fun hMem' h' vs' st' m' inv' hc0 hc1 hp_eq hm' => hk_loop hMem' h' vs' st' m' inv'
              hc0 hc1
              (by
                dsimp only [PropInnerState.measure]
                have hp'_to : st'.p.toNat = st.p.toNat + 2 := by
                  rw [hp_eq]
                  dsimp only [st1]
                  exact bv64_add2_toNat (by omega)
                rw [hp'_to]; omega) hm')
            hk_confl

/-- WP proof for `innerLargeNonGarbExpr`. -/
public theorem innerLargeNonGarbExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {hasIgnoreCheck : Bool} {ignoreVal : BitVec 64} {ignoreArg : Arg Val i64}
    {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)} {ctx : PropStaticCtx}
    {hSlice : FullHdr} {vs0 : ArrVals} {hMem h : FullHdr} {vs : ArrVals}
    {wstkPtr p2 tk1 : BitVec 64} {w0 cref notLit32 nl_lvl : BitVec 32}
    {off end_v : Nat} {st : PropInnerState} {R : Mem 64 → Prop}
    {jLp : Cont [i64, i64, i64, i64, i64, i64, i64]}
    {kConflLarge : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    {kOvf : BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 64 →
      Expr Val Cont [i64]}
    (hDeact : Γ.Has "kissat_deactivate_variable" kissatDeactivateVariableSpec)
    (inv : PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem notLit32 off end_v h vs st)
    (hwstk : wstkPtr = h.watch_stk) (hp2 : p2 = st.p + 2#64) (hp_lt2 : st.p.toNat + 2 ≤ end_v)
    (hp0 : vs.watch_stk[st.p.toNat]? = some w0)
    (hp1 : vs.watch_stk[st.p.toNat + 1]? = some cref) (hfl : w0 &&& pwBinFlag = 0#32)
    (hcref_31 : cref.toNat < 2147483648)
    (hcref_ref : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hcref_ng : arenaClauseGarb vs.arena cref.toNat = false)
    (hw0_lt : w0.toNat < 2 * h.cur_vars.toNat)
    (hnl_lvl : nl_lvl = vs.level[notLit32.toNat / 2]?.getD 0#32)
    (hign_arg : ignoreArg = Arg.var ignoreVal ∨ ignoreArg = Arg.imm ignoreVal)
    (hign_mode : hasIgnoreCheck = true →
      (mode.useIgnore = true → ignoreVal = ctx.ignore_ref) ∧
      (mode.useIgnore = false → ignoreVal = 0xFFFFFFFF#64))
    (hno_ign : hasIgnoreCheck = false → mode.useIgnore = false)
    (hm : (array (t := i32) wstkPtr vs.watch_stk ⋆
      array (t := i32) ctx.arenaPtr vs.arena ⋆
      array (t := i8) ctx.valsPtr vs.values ⋆
      (Eq (hMem.At ctx.hp) ⋆
        ArrSet h (propSearchArrs.filter (· ∉ [.watch_stk, .arena, .values])) vs ⋆ R)) m)
    (hk_loop : ∀ (hMem' h' : FullHdr) (vs' : ArrVals) (st' : PropInnerState) (m' : Mem 64),
      PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem' notLit32 off end_v h' vs' st' →
      hMem'.confl_lit0 = hMem.confl_lit0 → hMem'.confl_lit1 = hMem.confl_lit1 →
      PropInnerState.measure end_v st' < PropInnerState.measure end_v st →
      (Eq (hMem'.At ctx.hp) ⋆ ArrSet h' propSearchArrs vs' ⋆ R) m' →
      jLp st'.proj m')
    (hk_confl : ∀ (hMem' h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      mode.stopOnConfl = true →
      PropConflictExit mode F0 F_cur ctx hSlice vs0 notLit32 off hMem' h' vs'
        st.tend st.unass st.unfl tk1 (st.p + 2#64) (st.q + 2#64) st.di R m' →
      end_v = off + watchSize vs'.watch_vec notLit32.toNat →
      wp Γ Q X (kConflLarge tk1 (st.p + 2#64) (st.q + 2#64)) m')
    (hk_ovf : ∀ (tk2 : BitVec 64) (other repl : BitVec 32) (ri : BitVec 64) (vs' : ArrVals)
        (m' : Mem 64),
      PropOvfExit mode F0 F_cur ctx hSlice vs0 hMem h vs' notLit32 w0 cref other repl
        off end_v ri { st with ticks := tk2, p := p2 } R m' →
      wp Γ Q X (kOvf tk2 p2 other repl cref ri) m') :
    wp Γ Q X
      (innerLargeNonGarbExpr mode.dynProb mode.hasReplSelf hasIgnoreCheck mode.stopOnConfl
        ignoreArg ctx wstkPtr notLit32 w0 cref nl_lvl p2 tk1 st jLp kConflLarge kOvf)
      m := by
  unfold innerLargeNonGarbExpr
  dsimp only [cLet, cLd]
  have har_len : vs.arena.length = h.arena_cap.toNat := inv.lens .arena (by decide)
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := inv.lens .values (by decide)
  have har_cap_lt := inv.bounds.dense.arena_cap_lt
  have hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat := inv.bounds.dense.arena_len_le
  have hmv_lt := inv.bounds.dense.max_vars_lt
  have hcv_le := inv.bounds.dense.cur_vars_le
  have hwcap_lt := inv.bounds.dense.wcap_lt
  have hwlen : vs.watch_stk.length = h.wcap.toNat := inv.lens .watch_stk (by decide)
  have hwlen_le := inv.bounds.dense.wlen_le
  have hend_le := SplitWatchesInv.end_le_wlen inv.split_w inv.not_lt
  unfold dimacsBound at har_cap_lt hmv_lt hwcap_lt
  have hwf := inv.nw.arena.refs_wf cref.toNat hcref_ref
  have hcsz_ge3 : 3 ≤ arenaClauseSize vs.arena cref.toNat := hwf.2.1
  have hwf_bd : cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤ h.arena_len.toNat :=
    Nat.le_trans hwf.2.2.1 hwf.2.2.2.1
  have hfit : cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤ vs.arena.length := by omega
  have hcb3_to : (BitVec.setWidth 64 cref + 3#64).toNat = cref.toNat + 3 := by
    rw [bv64_add_toNat (by simp [BitVec.toNat_setWidth]; omega)]
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : cref.toNat < 2 ^ 64)]
  have hcb4_to : (BitVec.setWidth 64 cref + 3#64 + 1#64).toNat = cref.toNat + 4 := by
    rw [bv64_add1_toNat (by rw [hcb3_to]; omega), hcb3_to]
  have hl0_bd : cref.toNat + 3 < vs.arena.length := by omega
  have hl1_bd : cref.toNat + 4 < vs.arena.length := by omega
  let l0 := vs.arena[cref.toNat + 3]'hl0_bd
  let l1 := vs.arena[cref.toNat + 4]'hl1_bd
  have hl0_def : vs.arena[cref.toNat + 3]?.getD 0#32 = l0 := by
    simp [l0, List.getElem?_eq_getElem hl0_bd]
  have hl1_def : vs.arena[cref.toNat + 4]?.getD 0#32 = l1 := by
    simp [l1, List.getElem?_eq_getElem hl1_bd]
  have hnot32 : notLit32.toNat < 2 ^ 32 := Nat.lt_trans inv.not_lt (by omega)
  have hslot0 : l0 = notLit32 ∨ l1 = notLit32 := by
    have ⟨_, hslot⟩ := splitPairs_pair_props inv.split_pairs hnot32 hp_lt2 hp0 hp1 hfl
    have hng_b : ((vs.arena[cref.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
      simp only [arenaClauseGarb, arenaHdr] at hcref_ng; simp [hcref_ng]
    rcases hslot rfl hng_b with h3 | h4
    · exact Or.inl (by rw [← hl0_def, h3]; simp)
    · exact Or.inr (by rw [← hl1_def, h4]; simp)
  let other := l0 ^^^ l1 ^^^ notLit32
  have hl01_get : (l0 = notLit32 ∧ l1 = other) ∨ (l1 = notLit32 ∧ l0 = other) := by
    rcases hslot0 with h0 | h1
    · refine Or.inl ⟨h0, ?_⟩
      dsimp only [other]
      rw [h0, BitVec.xor_comm notLit32 l1, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    · refine Or.inr ⟨h1, ?_⟩
      dsimp only [other]
      rw [h1, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  have hl01 : (vs.arena[cref.toNat + 3]?.getD 0#32 = notLit32 ∧
        vs.arena[cref.toNat + 4]?.getD 0#32 = other) ∨
      (vs.arena[cref.toNat + 4]?.getD 0#32 = notLit32 ∧
        vs.arena[cref.toNat + 3]?.getD 0#32 = other) := by
    simpa only [hl0_def, hl1_def] using hl01_get
  have hcv_ew : (emptyWatchHdr h).cur_vars = h.cur_vars := by
    simp [emptyWatchHdr, FullHdr.set_wlen]
  have hmv_ew : (emptyWatchHdr h).max_vars = h.max_vars := by
    simp [emptyWatchHdr, FullHdr.set_wlen]
  have hoth_lt : other.toNat < 2 * h.cur_vars.toNat := by
    rcases hl01 with ⟨_, h_eq⟩ | ⟨_, h_eq⟩
    · have hm1 := arena_lit_mem (r := 1) (by omega) hfit
      rw [← h_eq]
      have h1 := inv.nw.arena.lits_lt cref.toNat hcref_ref hcref_ng _ hm1
      rwa [hcv_ew] at h1
    · have hm0 := arena_lit_mem (r := 0) (by omega) hfit
      rw [Nat.add_zero] at hm0
      rw [← h_eq]
      have h1 := inv.nw.arena.lits_lt cref.toNat hcref_ref hcref_ng _ hm0
      rwa [hcv_ew] at h1
  have hoth_f : other &&& pwBinFlag = 0#32 := by
    have hlt31 : other.toNat < 2 ^ 31 := by omega
    have hmask : other &&& pwLitMask = other :=
      BitVec.eq_of_toNat_eq (bv32_mask7f_toNat_lt hlt31)
    rw [← hmask]
    exact bv32_mask7f_flag0 other
  have hoth64 : (BitVec.setWidth 64 other).toNat = other.toNat := by
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : other.toNat < 2 ^ 64)]
  have hov_bd : (BitVec.setWidth 64 other).toNat < vs.values.length := by omega
  let ov := vs.values[(BitVec.setWidth 64 other).toNat]'hov_bd
  have hov_eq : ov = vs.values[other.toNat]?.getD 0#8 := by
    dsimp only [ov]
    have hoth_v : other.toNat < vs.values.length := by omega
    rw [List.getElem?_eq_getElem hoth_v, Option.getD_some, ← Option.some_inj,
      ← List.getElem?_eq_getElem hov_bd, ← List.getElem?_eq_getElem hoth_v, hoth64]
  have hov_dom : ov = 0#8 ∨ ov = 1#8 ∨ ov = 0xFF#8 := by
    rw [hov_eq]
    exact inv.nw.vals_domain other.toNat (by rw [hcv_ew]; omega)
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hkeep := propInnerInv_write_large_other (tk' := tk1) inv hp_lt2 hp0 hp1 hfl
          hoth_lt hoth_f
        obtain ⟨inv', hq_bnd, hp2_to, _⟩ := hkeep
        let vs' := vs.set .watch_stk ((vs.watch_stk.set st.q.toNat other).set (st.q.toNat + 1) cref)
        have hpres : ∀ a, a ≠ .watch_stk → vs'.get a = vs.get a := fun a ha => by
          cases a <;> first | exact False.elim (ha rfl) | rfl
        refine innerStorePairContExpr_wp hwstk inv.ctx_valid.2.2.2.2.2.2.2.1 inv.ctx_valid.1
          inv.bounds.dense.wcap_lt hwlen hq_bnd hpres rfl hm fun m' hm' => ?_
        rw [hp2]
        exact hk_loop hMem h vs' _ m' inv' rfl rfl
          (by dsimp only [PropInnerState.measure]; rw [hp2_to]; omega) hm'
    · ftactic =>
        have hnsgt : (BitVec.signExtend 32 (BitVec.truncate 8 0#32)).slt
            (BitVec.signExtend 32 ov) = false := by assumption
        have hov_nf : ov = 0#8 ∨ ov = 0xFF#8 := by
          rcases hov_dom with h0 | h1 | hff
          · exact Or.inl h0
          · rw [h1] at hnsgt; exact absurd hnsgt (by decide)
          · exact Or.inr hff
        have hm_av := arrSet_wav_to_av hwstk inv.ctx_valid.2.2.2.2.2.2.2.1 inv.ctx_valid.1 hm
        refine innerLargeScanExpr_wp hDeact inv hwstk hp2 hp_lt2 hp0 hp1 hfl hcb3_to hcref_31
          hcref_ref hcref_ng hl01 hw0_lt hoth_lt hoth_f hov_eq hov_nf hnl_lvl hign_arg hign_mode
          hno_ign hm_av hk_loop hk_confl
          (fun tk2 repl ri vs' m' hox => hk_ovf tk2 other repl ri vs' m' hox)

/-- WP proof for `innerLargeStepExpr`. -/
public theorem innerLargeStepExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {hasIgnoreCheck : Bool} {ignoreVal : BitVec 64} {ignoreArg : Arg Val i64}
    {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)} {ctx : PropStaticCtx}
    {hSlice : FullHdr} {vs0 : ArrVals} {hMem h : FullHdr} {vs : ArrVals}
    {wstkPtr : BitVec 64} {notLit32 w0 nl_lvl : BitVec 32}
    {off end_v : Nat} {st : PropInnerState} {R : Mem 64 → Prop}
    {jLp : Cont [i64, i64, i64, i64, i64, i64, i64]}
    {kConflLarge : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    {kOvf : BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 64 →
      Expr Val Cont [i64]}
    (hDeact : Γ.Has "kissat_deactivate_variable" kissatDeactivateVariableSpec)
    (inv : PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem notLit32 off end_v h vs st)
    (hwstk : wstkPtr = h.watch_stk) (hp_lt : st.p.toNat < end_v)
    (hp0 : vs.watch_stk[st.p.toNat]? = some w0) (hfl : w0 &&& pwBinFlag = 0#32)
    (hnl_lvl : nl_lvl = vs.level[notLit32.toNat / 2]?.getD 0#32)
    (hign_arg : ignoreArg = Arg.var ignoreVal ∨ ignoreArg = Arg.imm ignoreVal)
    (hign_mode : hasIgnoreCheck = true →
      (mode.useIgnore = true → ignoreVal = ctx.ignore_ref) ∧
      (mode.useIgnore = false → ignoreVal = 0xFFFFFFFF#64))
    (hno_ign : hasIgnoreCheck = false → mode.useIgnore = false)
    (hm : (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m)
    (hk_loop : ∀ (hMem' h' : FullHdr) (vs' : ArrVals) (st' : PropInnerState) (m' : Mem 64),
      PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem' notLit32 off end_v h' vs' st' →
      hMem'.confl_lit0 = hMem.confl_lit0 → hMem'.confl_lit1 = hMem.confl_lit1 →
      PropInnerState.measure end_v st' < PropInnerState.measure end_v st →
      (Eq (hMem'.At ctx.hp) ⋆ ArrSet h' propSearchArrs vs' ⋆ R) m' →
      jLp st'.proj m')
    (hk_confl : ∀ (hMem' h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      mode.stopOnConfl = true →
      PropConflictExit mode F0 F_cur ctx hSlice vs0 notLit32 off hMem' h' vs'
        st.tend st.unass st.unfl (st.ticks + 1#64) (st.p + 2#64) (st.q + 2#64) st.di R m' →
      end_v = off + watchSize vs'.watch_vec notLit32.toNat →
      wp Γ Q X (kConflLarge (st.ticks + 1#64) (st.p + 2#64) (st.q + 2#64)) m')
    (hk_ovf : ∀ (tk2 : BitVec 64) (other repl cref : BitVec 32) (ri : BitVec 64)
        (vs' : ArrVals) (m' : Mem 64),
      PropOvfExit mode F0 F_cur ctx hSlice vs0 hMem h vs' notLit32 w0 cref other repl
        off end_v ri { st with ticks := tk2, p := st.p + 2#64 } R m' →
      wp Γ Q X (kOvf tk2 (st.p + 2#64) other repl cref ri) m') :
    wp Γ Q X
      (innerLargeStepExpr mode.dynProb mode.hasReplSelf hasIgnoreCheck mode.stopOnConfl
        ignoreArg ctx wstkPtr notLit32 w0 nl_lvl st jLp kConflLarge kOvf)
      m := by
  unfold innerLargeStepExpr
  dsimp only [cLet, cLd]
  have hp_lt2 : st.p.toNat + 2 ≤ end_v := by
    have hrem := inv.split_w.rem_slice
    generalize hrem_len : end_v - st.p.toNat = remLen at hrem
    have hsub_ne : remLen ≠ 0 := by omega
    cases hrem with
    | empty => exact absurd rfl hsub_ne
    | bin hw0 hbin _ _ _ _ => rw [hp0, Option.some.injEq] at hw0; subst hw0; exact absurd hfl hbin
    | large _ _ _ _ _ _ => omega
  have har_len : vs.arena.length = h.arena_cap.toNat := inv.lens .arena (by decide)
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := inv.lens .values (by decide)
  have har_cap_lt := inv.bounds.dense.arena_cap_lt
  have hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat := inv.bounds.dense.arena_len_le
  have hmv_lt := inv.bounds.dense.max_vars_lt
  have hcv_le := inv.bounds.dense.cur_vars_le
  have hwcap_lt := inv.bounds.dense.wcap_lt
  have hwlen : vs.watch_stk.length = h.wcap.toNat := inv.lens .watch_stk (by decide)
  have hwlen_le := inv.bounds.dense.wlen_le
  have hend_le := SplitWatchesInv.end_le_wlen inv.split_w inv.not_lt
  unfold dimacsBound at har_cap_lt hmv_lt hwcap_lt
  have hp1_lt_w : st.p.toNat + 1 < vs.watch_stk.length := by omega
  let cref := vs.watch_stk[st.p.toNat + 1]'hp1_lt_w
  have hp1 : vs.watch_stk[st.p.toNat + 1]? = some cref := List.getElem?_eq_getElem hp1_lt_w
  have ⟨_, hcref_31, hcref_ref⟩ :=
    watchSlice_drop_large inv.split_w.rem_slice hp_lt2 hp0 hp1 hfl
  have ⟨hw0_lt, _⟩ := splitPairs_pair_props inv.split_pairs
    (Nat.lt_trans inv.not_lt (by omega)) hp_lt2 hp0 hp1 hfl
  have hw064 : (BitVec.setWidth 64 w0).toNat = w0.toNat := by
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : w0.toNat < 2 ^ 64)]
  have hwv_bd : (BitVec.setWidth 64 w0).toNat < vs.values.length := by omega
  have hp1_to : (st.p + 1#64).toNat = st.p.toNat + 1 := bv64_add1_toNat (by omega)
  have hp2_to : (st.p + 2#64).toNat = st.p.toNat + 2 := bv64_add2_toNat (by omega)
  have hcr64 : (BitVec.setWidth 64 cref).toNat = cref.toNat := by
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : cref.toNat < 2 ^ 64)]
  have hwf := inv.nw.arena.refs_wf cref.toNat hcref_ref
  have hwf_bd : cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤ h.arena_len.toNat :=
    Nat.le_trans hwf.2.2.1 hwf.2.2.2.1
  have hcr_bd : (BitVec.setWidth 64 cref).toNat < vs.arena.length := by rw [hcr64]; omega
  let hdrWord := vs.arena[(BitVec.setWidth 64 cref).toNat]'hcr_bd
  have hhdr_eq : hdrWord = vs.arena[cref.toNat]?.getD 0#32 := by
    dsimp only [hdrWord]
    have hcr_nat : cref.toNat < vs.arena.length := by omega
    rw [List.getElem?_eq_getElem hcr_nat, Option.getD_some, ← Option.some_inj,
      ← List.getElem?_eq_getElem hcr_bd, ← List.getElem?_eq_getElem hcr_nat, hcr64]
  have hm_wav := arrSet_carve_wav hwstk inv.ctx_valid.2.2.2.2.2.2.2.1 inv.ctx_valid.1 hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hkeep := propInnerInv_write_large_skip (tk' := st.ticks) inv hp_lt2 hp0 hp1 hfl
        obtain ⟨inv', hq_bnd, _, _⟩ := hkeep
        let vs' := vs.set .watch_stk ((vs.watch_stk.set st.q.toNat w0).set (st.q.toNat + 1) cref)
        have hpres : ∀ a, a ≠ .watch_stk → vs'.get a = vs.get a := fun a ha => by
          cases a <;> first | exact False.elim (ha rfl) | rfl
        refine innerStorePairContExpr_wp hwstk inv.ctx_valid.2.2.2.2.2.2.2.1 inv.ctx_valid.1
          inv.bounds.dense.wcap_lt hwlen hq_bnd hpres rfl hm_wav fun m' hm' => ?_
        exact hk_loop hMem h vs' _ m' inv' rfl rfl
          (by dsimp only [PropInnerState.measure]; rw [hp2_to]; omega) hm'
    · ftactic =>
        have hdrop := propInnerInv_drop_large_garb (tk' := st.ticks + 1#64) inv hp_lt2 hp0 hp1 hfl
        have hm_back : (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m :=
          arrSet_pack_wav hwstk inv.ctx_valid.2.2.2.2.2.2.2.1 inv.ctx_valid.1 hm_wav
        exact hk_loop hMem h vs _ m hdrop rfl rfl
          (by dsimp only [PropInnerState.measure]; rw [hp2_to]; omega) hm_back
    · ftactic =>
        have hgarb_f : (hdrWord &&& 524288#32) = 0#32 := by assumption
        rw [hhdr_eq] at hgarb_f
        have hcref_ng : arenaClauseGarb vs.arena cref.toNat = false := by
          simp [arenaClauseGarb, arenaHdr, hgarb_f]
        exact innerLargeNonGarbExpr_wp hDeact inv hwstk rfl hp_lt2 hp0 hp1 hfl hcref_31 hcref_ref
          hcref_ng hw0_lt hnl_lvl hign_arg hign_mode hno_ign hm_wav hk_loop hk_confl
          (fun tk2 other repl ri vs' m' hox => hk_ovf tk2 other repl cref ri vs' m' hox)

/-! ## 4. `innerLoopExpr_wp` -/

/-- WP proof for the `J4` inner watch-scan loop `innerLoopExpr`. -/
public theorem innerLoopExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {hasIgnoreCheck : Bool} {ignoreVal : BitVec 64} {ignoreArg : Arg Val i64}
    {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)} {ctx : PropStaticCtx}
    {hSlice : FullHdr} {vs0 : ArrVals} {hMem h0 : FullHdr} {vsInit : ArrVals}
    {wstkPtr end_v : BitVec 64} {notLit32 nl_lvl : BitVec 32}
    {off : Nat} {st0 : PropInnerState} {R : Mem 64 → Prop}
    {kEnd : PropInnerState → Expr Val Cont [i64]}
    {kConflBin : PropInnerState → BitVec 32 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    {kConflLarge : PropInnerState → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    {kOvf : PropInnerState → BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → BitVec 32 →
      BitVec 64 → Expr Val Cont [i64]}
    (hDeact : Γ.Has "kissat_deactivate_variable" kissatDeactivateVariableSpec)
    (inv0 : PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem notLit32 off end_v.toNat h0 vsInit st0)
    (hwstk0 : wstkPtr = h0.watch_stk)
    (hend_eq : end_v.toNat = off + watchSize vsInit.watch_vec notLit32.toNat)
    (hnl_lvl : nl_lvl = vsInit.level[notLit32.toNat / 2]?.getD 0#32)
    (hnl_on_slice : ∃ k < hSlice.trail_end.toNat,
      (vs0.trail[k]?.getD 0#32).toNat = notLit32.toNat ^^^ 1)
    (hign_arg : ignoreArg = Arg.var ignoreVal ∨ ignoreArg = Arg.imm ignoreVal)
    (hign_mode : hasIgnoreCheck = true →
      (mode.useIgnore = true → ignoreVal = ctx.ignore_ref) ∧
      (mode.useIgnore = false → ignoreVal = 0xFFFFFFFF#64))
    (hno_ign : hasIgnoreCheck = false → mode.useIgnore = false)
    (hm0 : (Eq (hMem.At ctx.hp) ⋆ ArrSet h0 propSearchArrs vsInit ⋆ R) m)
    (hkEnd : ∀ (hMem' h : FullHdr) (vs : ArrVals) (st : PropInnerState) (m' : Mem 64),
      PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem' notLit32 off end_v.toNat h vs st →
      hMem'.confl_lit0 = hMem.confl_lit0 → hMem'.confl_lit1 = hMem.confl_lit1 →
      st.p = end_v →
      (Eq (hMem'.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m' →
      wp Γ Q X (kEnd st) m')
    (hkConflBin : mode.stopOnConfl = true →
      ∀ (st : PropInnerState) (other : BitVec 32) (hMem' h' : FullHdr) (vs' : ArrVals)
        (p1 q1 : BitVec 64) (m' : Mem 64),
      PropConflictExit mode F0 F_cur ctx hSlice vs0 notLit32 off hMem' h' vs'
        st.tend st.unass st.unfl st.ticks p1 q1 st.di R m' →
      p1 = st.p + 1#64 → q1 = st.q + 1#64 →
      st0.p.toNat ≤ p1.toNat →
      end_v.toNat = off + watchSize vs'.watch_vec notLit32.toNat →
      wp Γ Q X (kConflBin st other p1 q1) m')
    (hkConflLarge : mode.stopOnConfl = true →
      ∀ (st : PropInnerState) (hMem' h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      PropConflictExit mode F0 F_cur ctx hSlice vs0 notLit32 off hMem' h' vs'
        st.tend st.unass st.unfl (st.ticks + 1#64) (st.p + 2#64) (st.q + 2#64) st.di R m' →
      st0.p.toNat ≤ (st.p + 2#64).toNat →
      end_v.toNat = off + watchSize vs'.watch_vec notLit32.toNat →
      wp Γ Q X (kConflLarge st (st.ticks + 1#64) (st.p + 2#64) (st.q + 2#64)) m')
    (hkOvf : ∀ (hMem' h : FullHdr) (vs' : ArrVals) (st : PropInnerState) (tk2 : BitVec 64)
        (w0 other repl cref : BitVec 32) (ri : BitVec 64) (m' : Mem 64),
      st0.p.toNat ≤ st.p.toNat → st.p.toNat + 2 ≤ end_v.toNat →
      PropOvfExit mode F0 F_cur ctx hSlice vs0 hMem' h vs' notLit32 w0 cref other repl
        off end_v.toNat ri { st with ticks := tk2, p := st.p + 2#64 } R m' →
      hMem'.confl_lit0 = hMem.confl_lit0 → hMem'.confl_lit1 = hMem.confl_lit1 →
      wp Γ Q X (kOvf st tk2 (st.p + 2#64) other repl cref ri) m') :
    wp Γ Q X
      (innerLoopExpr mode.dynProb mode.hasReplSelf hasIgnoreCheck mode.stopOnConfl ignoreArg
        ctx wstkPtr end_v notLit32 nl_lvl st0 kEnd kConflBin kConflLarge kOvf) m := by
  unfold innerLoopExpr
  have hnl_base : nl_lvl = vs0.level[notLit32.toNat / 2]?.getD 0#32 := by
    obtain ⟨k0, hk0_lt, hk0_eq⟩ := hnl_on_slice
    have hpres0 := inv0.trail_ext.level_pres k0 hk0_lt
    dsimp only at hpres0
    rw [hk0_eq, nat_xor1_div2] at hpres0
    rw [hnl_lvl, hpres0]
  have step_inv_aux : ∀ {hMem' h' : FullHdr} {vs' : ArrVals} {st' : PropInnerState},
      PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem' notLit32 off end_v.toNat h' vs' st' →
      h'.watch_stk = wstkPtr ∧
        end_v.toNat = off + watchSize vs'.watch_vec notLit32.toNat ∧
        nl_lvl = vs'.level[notLit32.toNat / 2]?.getD 0#32 := fun {hMem' h' vs' st'} inv' => by
    refine ⟨?_, ?_, ?_⟩
    · have h0_eq : h0.watch_stk = hSlice.watch_stk :=
        congrArg FullHdrCfg.watch_stk inv0.cfg_eq
      have h'_eq : h'.watch_stk = hSlice.watch_stk :=
        congrArg FullHdrCfg.watch_stk inv'.cfg_eq
      rw [h'_eq, ← h0_eq, ← hwstk0]
    · have hsz := inv'.split_w.sz_eq
      have hpos := inv'.split_w.sz_pos
      omega
    · obtain ⟨k0, hk0_lt, hk0_eq⟩ := hnl_on_slice
      have hpres' := inv'.trail_ext.level_pres k0 hk0_lt
      dsimp only at hpres'
      rw [hk0_eq, nat_xor1_div2] at hpres'
      rw [hnl_base, hpres']
  refine wp_while_state (ts := [i64, i64, i64, i64, i64, i64, i64])
    PropInnerState.proj
    (PropInnerState.measure end_v.toNat)
    (fun st m' => ∃ hMem' h vs, PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem' notLit32
      off end_v.toNat h vs st ∧ hMem'.confl_lit0 = hMem.confl_lit0 ∧
      hMem'.confl_lit1 = hMem.confl_lit1 ∧ st0.p.toNat ≤ st.p.toNat ∧
      h.watch_stk = wstkPtr ∧ end_v.toNat = off + watchSize vs.watch_vec notLit32.toNat ∧
      nl_lvl = vs.level[notLit32.toNat / 2]?.getD 0#32 ∧
      (Eq (hMem'.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m')
    (fun jLp hjLp => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact ⟨hMem, h0, vsInit, inv0, rfl, rfl, Nat.le_refl _, hwstk0.symm, hend_eq,
              hnl_lvl, hm0⟩)
    (fun jLp st m' ⟨hMem', h, vs, inv, hc0_m, hc1_m, hp_ge0, hwstk, hend_s, hnl_s, hm⟩ hjLp => by
      rcases st with ⟨tend, unass, unfl, ticks, p, q, di⟩
      have hp_le_p : p.toNat ≤ end_v.toNat := inv.split_w.p_le_end
      have hwlen : vs.watch_stk.length = h.wcap.toNat := inv.lens .watch_stk (by decide)
      have hwlen_le := inv.bounds.dense.wlen_le
      have hend_le := SplitWatchesInv.end_le_wlen inv.split_w inv.not_lt
      have hwlt := inv.bounds.dense.wcap_lt
      unfold dimacsBound at hwlt
      rw [Blocks.get_here]; dsimp only [PropInnerState.proj, cLet, cLd]
      rw [ArrSet.carve [.watch_stk] (by decide) propSearchArrs_nodup (by decide),
        ArrSet.cons, ArrSet.nil, sep_emp] at hm
      simp only [arrAtom_eq_array, ArrayFieldTag.ptr, ArrayFieldTag.elemTy, ArrVals.get] at hm
      rw [hwstk] at hm
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hp_lt : p.toNat < end_v.toNat := by assumption
            have hp_bd : p.toNat < vs.watch_stk.length := by omega
            let w0 := vs.watch_stk[p.toNat]'hp_bd
            have hp0 : vs.watch_stk[p.toNat]? = some w0 := List.getElem?_eq_getElem hp_bd
            have hbin0 : (w0 &&& 2147483648#32) ≠ 0#32 := by assumption
            have hbin : w0 &&& pwBinFlag ≠ 0#32 := by simpa [pwBinFlag] using hbin0
            have hm_pack : (Eq (hMem'.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m' := by
              rw [ArrSet.carve [.watch_stk] (by decide) propSearchArrs_nodup (by decide),
                ArrSet.cons, ArrSet.nil, sep_emp]
              simp only [arrAtom_eq_array, ArrayFieldTag.ptr, ArrayFieldTag.elemTy, ArrVals.get]
              rw [hwstk]
              framecalc
            refine innerBinStepExpr_wp hDeact inv hwstk.symm hend_s hp_lt hp0 hbin hnl_s
              hm_pack ?_ ?_
            · intro hMem'' h' vs' st' m'' inv' hc0' hc1' hmeas hm''
              obtain ⟨hwstk', hend', hnl'⟩ := step_inv_aux inv'
              have hp_le' : st'.p.toNat ≤ end_v.toNat := inv'.split_w.p_le_end
              dsimp only [PropInnerState.measure] at hmeas hp_le'
              have hp_ge_step : st0.p.toNat ≤ st'.p.toNat := by
                dsimp only at hp_ge0; omega
              exact hjLp st' m'' hmeas ⟨hMem'', h', vs', inv', hc0'.trans hc0_m, hc1'.trans hc1_m,
                hp_ge_step, hwstk', hend', hnl', hm''⟩
            · intro hstop other hMem'' h' vs' p1 q1 m'' hce hp1 hq1 hend_w
              have hp1_ge : st0.p.toNat ≤ p1.toNat := by
                dsimp only at hp_ge0
                have hlt : p.toNat + 1 < 2 ^ 64 := by have := end_v.isLt; omega
                rw [hp1, bv64_add1_toNat hlt]
                omega
              exact hkConflBin hstop { tend, unass, unfl, ticks, p, q, di }
                other hMem'' h' vs' p1 q1 m'' hce hp1 hq1 hp1_ge hend_w
        · ftactic =>
            have hp_lt : p.toNat < end_v.toNat := by assumption
            have hp_bd : p.toNat < vs.watch_stk.length := by omega
            let w0 := vs.watch_stk[p.toNat]'hp_bd
            have hp0 : vs.watch_stk[p.toNat]? = some w0 := List.getElem?_eq_getElem hp_bd
            have hfl0 : (w0 &&& 2147483648#32) = 0#32 := by assumption
            have hfl : w0 &&& pwBinFlag = 0#32 := by simpa [pwBinFlag] using hfl0
            have hm_pack : (Eq (hMem'.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m' := by
              rw [ArrSet.carve [.watch_stk] (by decide) propSearchArrs_nodup (by decide),
                ArrSet.cons, ArrSet.nil, sep_emp]
              simp only [arrAtom_eq_array, ArrayFieldTag.ptr, ArrayFieldTag.elemTy, ArrVals.get]
              rw [hwstk]
              framecalc
            have hp_lt2_lp : p.toNat + 2 ≤ end_v.toNat := by
              have hrem := inv.split_w.rem_slice
              generalize hrem_len : end_v.toNat - p.toNat = remLen at hrem
              have hsub_ne : remLen ≠ 0 := by omega
              cases hrem with
              | empty => exact absurd rfl hsub_ne
              | bin hw0_r hbin_r _ _ _ _ =>
                rw [hp0, Option.some.injEq] at hw0_r; subst hw0_r; exact absurd hfl hbin_r
              | large _ _ _ _ _ _ => omega
            refine innerLargeStepExpr_wp hDeact inv hwstk.symm hp_lt hp0 hfl hnl_s
              hign_arg hign_mode hno_ign hm_pack ?_ ?_ ?_
            · intro hMem'' h' vs' st' m'' inv' hc0' hc1' hmeas hm''
              obtain ⟨hwstk', hend', hnl'⟩ := step_inv_aux inv'
              have hp_le' : st'.p.toNat ≤ end_v.toNat := inv'.split_w.p_le_end
              dsimp only [PropInnerState.measure] at hmeas hp_le'
              have hp_ge_step : st0.p.toNat ≤ st'.p.toNat := by
                dsimp only at hp_ge0; omega
              exact hjLp st' m'' hmeas ⟨hMem'', h', vs', inv', hc0'.trans hc0_m, hc1'.trans hc1_m,
                hp_ge_step, hwstk', hend', hnl', hm''⟩
            · intro hMem'' h' vs' m'' hstop hce hend_w
              have hp2_ge : st0.p.toNat ≤ (p + 2#64).toNat := by
                dsimp only at hp_ge0
                have hlt : p.toNat + 2 < 2 ^ 64 := by have := end_v.isLt; omega
                have hadd2 : (p + 2#64).toNat = p.toNat + 2 := by
                  rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt hlt]
                rw [hadd2]; omega
              exact hkConflLarge hstop { tend, unass, unfl, ticks, p, q, di }
                hMem'' h' vs' m'' hce hp2_ge hend_w
            · intro tk2 other repl cref ri vs' m'' hox
              exact hkOvf hMem' h vs' { tend, unass, unfl, ticks, p, q, di }
                tk2 w0 other repl cref ri m'' hp_ge0 hp_lt2_lp hox hc0_m hc1_m
        · ftactic =>
            have hnp : ¬ p.toNat < end_v.toNat := by assumption
            have hp_le := inv.split_w.p_le_end
            dsimp only at hp_le
            have hp_eq : p = end_v := BitVec.eq_of_toNat_eq (by omega)
            have hm_pack : (Eq (hMem'.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m' := by
              rw [ArrSet.carve [.watch_stk] (by decide) propSearchArrs_nodup (by decide),
                ArrSet.cons, ArrSet.nil, sep_emp]
              simp only [arrAtom_eq_array, ArrayFieldTag.ptr, ArrayFieldTag.elemTy, ArrVals.get]
              rw [hwstk]
              framecalc
            exact hkEnd hMem' h vs { tend, unass, unfl, ticks, p, q, di } m' inv hc0_m hc1_m
              hp_eq hm_pack)
