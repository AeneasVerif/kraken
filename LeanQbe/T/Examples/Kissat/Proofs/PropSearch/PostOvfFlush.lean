/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.Base
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_delayed_slow
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_delayed_watches
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_propagate_watch_overflow
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_deactivate_variable
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.WatchFlushHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.WitnessHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerLoop
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.PostOvfFlushHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.PostOvfHandle
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.PostOvfFlushBase
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerState
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerExprs
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.PostOvfExprs
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Complete `J1`/`J2` Overflow-Flush Loop WP Proofs (`Proofs.PropSearch.PostOvfFlush`)

Full FrameCalc WP verification of:
1. `postOvfConfl_step_wp` & `postOvfFlushLoopConflExpr_wp` (`J2` loop for `stopOnConfl = true`)
2. `postOvfBeyond_step_wp` & `postOvfFlushLoopBeyondExpr_wp` (`J2` loop for `stopOnConfl = false`)
3. `postOvfFlushExpr_wp` (unified `J1` + `J2` WP entry theorem for all `4` propagation modes).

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
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 1. Factored `J3` Step Proofs (`stopOnConfl = true` / `false`) -/

private theorem postOvfConfl_step_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m2 : Mem 64}
    {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hasIgnoreCheck : Bool} {ignoreArg : Arg Val i64} {ignoreVal : BitVec 64}
    {ctx : PropStaticCtx} {hOuter : FullHdr} {vsOuter : ArrVals}
    {notLit32 nl_lvl : BitVec 32} {wstkPtr nl64 : BitVec 64}
    {te2 ua2 uf2 tk2 off2 p2 q2 ed2 di2 brk2 : BitVec 64}
    {R : Mem 64 → Prop}
    {j2 : Cont [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool]}
    {j1 : Cont [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool]}
    (hFlushWatches : Γ.Has "kissat_flush_delayed_watches" flushDelayedWatchesSpec)
    (hPushOvf : Γ.Has "kissat_propagate_watch_overflow" propagateWatchOverflowSpec)
    (hDeact : Γ.Has "kissat_deactivate_variable" kissatDeactivateVariableSpec)
    (hm_ctx : ctx.wvecPtr = hOuter.watch_vec) (hctx_ar : ctx.arenaPtr = hOuter.arena)
    (hwstk : wstkPtr = hOuter.watch_stk) (hnl64 : nl64.toNat = 2 * notLit32.toNat)
    (hstop : mode.stopOnConfl = true) (hbrk2 : brk2 = 0#64)
    (hnl_lvl : nl_lvl = vsOuter.level[notLit32.toNat / 2]?.getD 0#32)
    (hnl_on : ∃ k < hOuter.trail_end.toNat,
      (vsOuter.trail[k]?.getD 0#32).toNat = notLit32.toNat ^^^ 1)
    (hign_arg : ignoreArg = Arg.var ignoreVal ∨ ignoreArg = Arg.imm ignoreVal)
    (hign_mode : hasIgnoreCheck = true →
      (mode.useIgnore = true → ignoreVal = ctx.ignore_ref) ∧
      (mode.useIgnore = false → ignoreVal = 0xFFFFFFFF#64))
    (hno_ign : hasIgnoreCheck = false → mode.useIgnore = false)
    (hinv2 : PropOvfJ2Inv mode F0 F_cur ctx hOuter vsOuter notLit32
      te2 ua2 uf2 tk2 off2 p2 q2 ed2 di2 brk2 true R m2)
    (hj2 : ∀ (s' : OvfJ2ConflSt) (m' : Mem 64),
      ovfMeasure s'.ed s'.p s'.ovf < ovfMeasure ed2 p2 true →
      PropOvfJ2Inv mode F0 F_cur ctx hOuter vsOuter notLit32
        s'.te s'.ua s'.uf s'.tk s'.off s'.p s'.q s'.ed s'.di s'.brk s'.ovf R m' →
      j2 s'.proj m')
    (hJ1 : ∀ te' ua' uf' tk' off' p' q' ed' di' brk' (ovf' : Bool) hMem' h' vs' m',
      PropOvfJ1Inv mode F0 F_cur ctx hOuter vsOuter notLit32
        te' ua' uf' tk' off' p' q' ed' di' brk' hMem' h' vs' R m' →
      j1 (te', ua', uf', tk', off', p', q', ed', di', brk', ovf', ()) m') :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool,
          i32, i32, i32, i64]])
        (fun _ =>
          Blocks.cons
            (fun b3 =>
              let te3 := b3.1
              let ua3 := b3.2.1
              let uf3 := b3.2.2.1
              let tk3 := b3.2.2.2.1
              let p3 := b3.2.2.2.2.1
              let q3 := b3.2.2.2.2.2.1
              let di3 := b3.2.2.2.2.2.2.1
              let brk3 := b3.2.2.2.2.2.2.2.1
              let ovf3 := b3.2.2.2.2.2.2.2.2.1
              let rep3 := b3.2.2.2.2.2.2.2.2.2.1
              let oth3 := b3.2.2.2.2.2.2.2.2.2.2.1
              let cr3 := b3.2.2.2.2.2.2.2.2.2.2.2.1
              let ri3 := b3.2.2.2.2.2.2.2.2.2.2.2.2.1
              Expr.group (sig := [[i64, i64, i64, i64, i64, i64]])
                (fun _ =>
                  Blocks.cons
                    (fun b4 =>
                      Expr.jump j2 (Arg.var te3, Arg.var ua3, Arg.var uf3, Arg.var tk3,
                        Arg.var b4.1, Arg.var b4.2.1, Arg.var b4.2.2.1, Arg.var b4.2.2.2.1,
                        Arg.var b4.2.2.2.2.1, Arg.var b4.2.2.2.2.2.1, Arg.var ovf3, ()))
                    Blocks.nil)
                fun j4 =>
                ovfFlushHandleExpr ctx wstkPtr nl64 notLit32 te3 ua3 uf3 tk3 off2 p3 q3
                  ed2 di3 (Arg.var brk3) ovf3 rep3 oth3 cr3 ri3 j4.1 j1)
            Blocks.nil)
        fun j3 =>
        innerLoopExpr mode.dynProb mode.hasReplSelf hasIgnoreCheck true ignoreArg ctx wstkPtr ed2
          notLit32 nl_lvl ⟨te2, ua2, uf2, tk2, p2, q2, di2⟩
          (fun st => Expr.jump j3.1 (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl,
            Arg.var st.ticks, Arg.var st.p, Arg.var st.q, Arg.var st.di, Arg.var brk2,
            Arg.imm false, Arg.imm 0, Arg.imm 0, Arg.imm 0, Arg.imm 0, ()))
          (fun st _ p1 q1 => Expr.jump j3.1 (Arg.var st.tend, Arg.var st.unass,
            Arg.var st.unfl, Arg.var st.ticks, Arg.var p1, Arg.var q1, Arg.var st.di,
            Arg.imm 1, Arg.imm false, Arg.imm 0, Arg.imm 0, Arg.imm 0, Arg.imm 0, ()))
          (fun st tkL pL qL => Expr.jump j3.1 (Arg.var st.tend, Arg.var st.unass,
            Arg.var st.unfl, Arg.var tkL, Arg.var pL, Arg.var qL, Arg.var st.di,
            Arg.imm 1, Arg.imm false, Arg.imm 0, Arg.imm 0, Arg.imm 0, Arg.imm 0, ()))
          (fun st tkL pL oth rep cr ri => Expr.jump j3.1 (Arg.var st.tend,
            Arg.var st.unass, Arg.var st.unfl, Arg.var tkL, Arg.var pL, Arg.var st.q,
            Arg.var st.di, Arg.var brk2, Arg.imm true, Arg.var rep, Arg.var oth,
            Arg.var cr, Arg.var ri, ()))) m2 := by
  obtain ⟨_, hSlice0, vsInit0, hMemL, hL, vsL, invL, hpS, hpM_L, hpH_L, hSl_al, hSl_cv,
    hSl_cl, hSl_uf, hSl_ua, hM_c0L, hM_c1L, hSl_c0L, hSl_c1L, hSl_stL, hM_stL, hSl_ctL, hSl_crL,
    hI_dz, hI_perm, hI_ext, hI_rsn, hI_vlp, hI_nl, hI_un, hmL⟩ := hinv2.on_true rfl
  have hwsL : wstkPtr = hL.watch_stk :=
    hwstk.trans (congrArg FullHdrCfg.watch_stk hpH_L.cfg).symm
  have hwvL : ctx.wvecPtr = hL.watch_vec :=
    hm_ctx.trans (congrArg FullHdrCfg.watch_vec hpH_L.cfg).symm
  have harL : ctx.arenaPtr = hL.arena :=
    hctx_ar.trans (congrArg FullHdrCfg.arena hpH_L.cfg).symm
  have hendL : ed2.toNat = off2.toNat + watchSize vsL.watch_vec notLit32.toNat := by
    have := invL.split_w.off_eq; have := invL.split_w.sz_eq; have := invL.split_w.sz_pos; omega
  have hnl_on_sl : ∃ k < hSlice0.trail_end.toNat,
      (vsInit0.trail[k]?.getD 0#32).toNat = notLit32.toNat ^^^ 1 := by
    obtain ⟨k, hk, heq⟩ := hnl_on
    exact ⟨k, Nat.lt_of_lt_of_le hk hI_ext.trail_end_ge,
      trail_getD_congr (hI_ext.trail_pres k hk) heq⟩
  have hnl_lvlL : nl_lvl = vsL.level[notLit32.toNat / 2]?.getD 0#32 := by
    obtain ⟨k, hk, heq⟩ := hnl_on
    have hpres1 := hI_ext.level_pres k hk
    have hpres2 := invL.trail_ext.level_pres k (Nat.lt_of_lt_of_le hk hI_ext.trail_end_ge)
    have htr_eq : vsInit0.trail[k]? = vsOuter.trail[k]? := hI_ext.trail_pres k hk
    have heq2 : (vsInit0.trail[k]?.getD 0#32).toNat = notLit32.toNat ^^^ 1 := by
      rw [htr_eq]; exact heq
    rw [heq, nat_xor1_div2] at hpres1
    rw [heq2, nat_xor1_div2] at hpres2
    rw [hnl_lvl, ← hpres1, ← hpres2]
  let Inv3 : OvfJ3ConflSt → Mem 64 → Prop := fun s m3 =>
    if s.ovf then
      ∃ (w0 : BitVec 32) (st_prev : PropInnerState) (hMem_ovf h_ovf : FullHdr)
          (vs_ovf : ArrVals),
        p2.toNat ≤ st_prev.p.toNat ∧ st_prev.p.toNat + 2 ≤ ed2.toNat ∧
        s.te = st_prev.tend ∧ s.ua = st_prev.unass ∧ s.uf = st_prev.unfl ∧
        s.p = st_prev.p + 2#64 ∧ s.q = st_prev.q ∧ s.di = st_prev.di ∧ s.brk = brk2 ∧
        hMem_ovf.confl_lit0 = hMemL.confl_lit0 ∧ hMem_ovf.confl_lit1 = hMemL.confl_lit1 ∧
        PropOvfExit mode F0 F_cur ctx hSlice0 vsInit0 hMem_ovf h_ovf vs_ovf notLit32
          w0 s.cr s.oth s.rep off2.toNat ed2.toNat s.ri
          { st_prev with ticks := s.tk, p := st_prev.p + 2#64 } R m3
    else
      p2.toNat ≤ s.p.toNat ∧ s.p.toNat ≤ ed2.toNat ∧ s.brk ≠ 2#64 ∧
      ∃ hMem' h' vs',
        PropOvfJ1Inv mode F0 F_cur ctx hOuter vsOuter notLit32
          s.te s.ua s.uf s.tk off2 s.p s.q ed2 s.di s.brk hMem' h' vs' R m3
  refine wp_join_state
    (ts := [i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool, i32, i32, i32, i64])
    OvfJ3ConflSt.proj Inv3 ?_ ?_
  · intro J3 s3 m3 hinv3
    rw [Blocks.get_here]
    let Inv4 : OvfJ4St → Mem 64 → Prop := fun s4 m4 =>
      ovfMeasure s4.ed s4.p s3.ovf < ovfMeasure ed2 p2 true ∧
      PropOvfJ2Inv mode F0 F_cur ctx hOuter vsOuter notLit32
        s3.te s3.ua s3.uf s3.tk s4.off s4.p s4.q s4.ed s4.di s4.brk s3.ovf R m4
    refine wp_join_state (ts := [i64, i64, i64, i64, i64, i64]) OvfJ4St.proj Inv4 ?_ ?_
    · intro J4 s4 m4 ⟨hmeas4, hinv4⟩
      rw [Blocks.get_here]
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact hj2 ⟨s3.te, s3.ua, s3.uf, s3.tk, s4.off, s4.p, s4.q, s4.ed, s4.di,
              s4.brk, s3.ovf⟩ m4 hmeas4 hinv4
    · intro J4 hJ4
      dsimp only [OvfJ3ConflSt.proj, Prod.fst, Prod.snd, Inv3] at hinv3 ⊢
      cases hovf3 : s3.ovf <;> rw [hovf3] at hinv3
      · obtain ⟨hp23, hp3e, hne2, hMem', h', vs', hj1'⟩ := hinv3
        unfold ovfFlushHandleExpr; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hlt_m : ovfMeasure ed2 s3.p false < ovfMeasure ed2 p2 true := by
                simp only [ovfMeasure, Bool.false_eq_true, ↓reduceIte]; omega
              have hj2_f : PropOvfJ2Inv mode F0 F_cur ctx hOuter vsOuter notLit32
                  s3.te s3.ua s3.uf s3.tk off2 s3.p s3.q ed2 s3.di s3.brk false R m3 :=
                ⟨hnl_on, fun _ => ⟨hMem', h', vs', hj1', hne2⟩, fun ht => by cases ht⟩
              exact hJ4 ⟨off2, s3.p, s3.q, ed2, s3.di, s3.brk⟩ m3
                (by dsimp only [Inv4]; rw [hovf3]; exact ⟨hlt_m, hj2_f⟩)
      · obtain ⟨w0, st_prev, hMem_ovf, h_ovf, vs_ovf, hp_ge, hlt2, hte, hua, huf, hp3, hq3,
          hdi3, hbrk3, hc0_ovf, hc1_ovf, hox⟩ := hinv3
        let st3 : PropInnerState := { st_prev with ticks := s3.tk, p := st_prev.p + 2#64 }
        have hpM_ovf : PropSearchHdrPres hOuter hMem_ovf := hpS.trans hox.inv_ovf.mem_pres
        have hM_st_ovf : hMem_ovf.search_ticks = hOuter.search_ticks :=
          hox.inv_ovf.mem_sync.2.2.2.2.2.2.2.2.2.2.2.1.trans hSl_stL
        have hpH_ovf : PropSearchHdrPres hOuter h_ovf := hpS.trans hox.inv_ovf.hdr_pres
        have hws_ovf : wstkPtr = h_ovf.watch_stk :=
          hwstk.trans (congrArg FullHdrCfg.watch_stk hpH_ovf.cfg).symm
        have hwv_ovf : ctx.wvecPtr = h_ovf.watch_vec :=
          hm_ctx.trans (congrArg FullHdrCfg.watch_vec hpH_ovf.cfg).symm
        have har_ovf : ctx.arenaPtr = h_ovf.arena :=
          hctx_ar.trans (congrArg FullHdrCfg.arena hpH_ovf.cfg).symm
        have hed_lt31 : ed2.toNat < 2 ^ 31 := by
          have hwc := propSearchHdrBounds_wcap_lt32 hox.inv_ovf.bounds
          have hwl := hox.inv_ovf.bounds.dense.wlen_le
          have := SplitWatchesInv.end_le_wlen hox.inv_ovf.split_w hox.inv_ovf.not_lt
          omega
        have hp3_eq : (st_prev.p + 2#64).toNat = st_prev.p.toNat + 2 := bv64_add2_toNat (by omega)
        have hovf_true : true = true → PropOvfExit mode F0 F_cur ctx hSlice0 vsInit0
            hMem_ovf h_ovf vs_ovf notLit32 w0 s3.cr s3.oth s3.rep off2.toNat ed2.toNat s3.ri
            st3 R m3 :=
          fun _ => hox
        rw [hte, hua, huf, hp3, hq3, hdi3]
        refine ovfFlushHandleExpr_wp (st := st3) hFlushWatches hPushOvf har_ovf hwv_ovf hws_ovf
          hnl64 rfl rfl rfl rfl rfl hovf_true (fun hf => by cases hf)
          (fun hMem2 h2 vs3 m4 off1 p1 q1 ed1 _ hi3 hp02 hp0s hpM_2 heqh2 heqM2 hpm3
              hte3 hrs3 hvlp3 hun3 hdl3 hsub4 hm4 => by
            have hstep_j2 := ovf_j2_step_ok hnl_on hox.inv_ovf hpS hpM_ovf hpH_ovf hSl_al hSl_cv
              hSl_cl hSl_uf hSl_ua (hc0_ovf.trans hM_c0L) (hc1_ovf.trans hM_c1L) hSl_c0L hSl_c1L
              hSl_stL hM_st_ovf hSl_ctL hSl_crL hI_dz hI_perm hI_ext hI_rsn hI_vlp hI_nl
              hox.no_large_absurd hI_un hi3 hp02 hp0s hpM_2 heqh2 heqM2 hpm3 hte3 hrs3 hvlp3 hun3
              hdl3 hm4
            have hmeas4 : ovfMeasure ed1 p1 true < ovfMeasure ed2 p2 true := by
              dsimp only [ovfMeasure, st3] at hsub4 ⊢; rw [hp3_eq] at hsub4; omega
            have hj2_4 : PropOvfJ2Inv mode F0 F_cur ctx hOuter vsOuter notLit32
                s3.te s3.ua s3.uf s3.tk off1 p1 q1 ed1 0#64 s3.brk true R m4 := by
              rw [hte, hua, huf, hbrk3, hbrk2]; exact hstep_j2
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact hJ4 ⟨off1, p1, q1, ed1, 0#64, s3.brk⟩ m4
                    (by dsimp only [Inv4]; rw [hovf3]; exact ⟨hmeas4, hj2_4⟩))
          (fun hMem2 h2 vs3 m4 off1 p1 q1 ed1 _ heqh2 heqM2 hb2 hl3 hsw3 hsp3 hwlp3
              hun3 har3 hdl3 htrl3 hval3 hlvl3 hrsn3 htp3 hgu3 hq2 hm4 => by
            have hj1_oom := ovf_j1_from_oom hox.inv_ovf hpS hpM_ovf hpH_ovf hSl_al hSl_cv
              hSl_cl hSl_uf hSl_ua (hc0_ovf.trans hM_c0L) (hc1_ovf.trans hM_c1L) hSl_c0L hSl_c1L
              hSl_stL hM_st_ovf hSl_ctL hSl_crL hI_dz hI_perm hI_ext hI_rsn hI_vlp hI_nl
              hox.no_large_absurd hI_un heqh2 heqM2 hb2 hl3 hsw3 hsp3 hwlp3 hun3 har3 hdl3 htrl3
              hval3 hlvl3 hrsn3 htp3 hgu3 hq2 hm4
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact hJ1 st3.tend st3.unass st3.unfl st3.ticks off1 p1 (q1 + 2#64) ed1
                    0#64 2#64 true hMem2 h2 vs3 m4 hj1_oom)
  · intro J3 hJ3
    have hinner : wp Γ Q X
        (innerLoopExpr mode.dynProb mode.hasReplSelf hasIgnoreCheck mode.stopOnConfl ignoreArg
          ctx wstkPtr ed2 notLit32 nl_lvl ⟨te2, ua2, uf2, tk2, p2, q2, di2⟩
          (fun st => Expr.jump J3 (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl,
            Arg.var st.ticks, Arg.var st.p, Arg.var st.q, Arg.var st.di, Arg.var brk2,
            Arg.imm false, Arg.imm 0, Arg.imm 0, Arg.imm 0, Arg.imm 0, ()))
          (fun st _ p1 q1 => Expr.jump J3 (Arg.var st.tend, Arg.var st.unass,
            Arg.var st.unfl, Arg.var st.ticks, Arg.var p1, Arg.var q1, Arg.var st.di,
            Arg.imm 1, Arg.imm false, Arg.imm 0, Arg.imm 0, Arg.imm 0, Arg.imm 0, ()))
          (fun st tkL pL qL => Expr.jump J3 (Arg.var st.tend, Arg.var st.unass,
            Arg.var st.unfl, Arg.var tkL, Arg.var pL, Arg.var qL, Arg.var st.di,
            Arg.imm 1, Arg.imm false, Arg.imm 0, Arg.imm 0, Arg.imm 0, Arg.imm 0, ()))
          (fun st tkL pL oth rep cr ri => Expr.jump J3 (Arg.var st.tend,
            Arg.var st.unass, Arg.var st.unfl, Arg.var tkL, Arg.var pL, Arg.var st.q,
            Arg.var st.di, Arg.var brk2, Arg.imm true, Arg.var rep, Arg.var oth,
            Arg.var cr, Arg.var ri, ()))) m2 := by
      refine innerLoopExpr_wp hDeact invL hwsL hendL hnl_lvlL hnl_on_sl hign_arg hign_mode
        hno_ign hmL ?_ ?_ ?_ ?_
      · intro hMem' h' vs' st' m' inv' hc0' hc1' hp_eq hm'
        have hj1_end := ovf_j1_from_inner rfl rfl inv' hpS (hpS.trans inv'.mem_pres)
          (hpS.trans inv'.hdr_pres) hSl_al hSl_cv hSl_cl hSl_uf hSl_ua
          (hc0'.trans hM_c0L) (hc1'.trans hM_c1L) hSl_c0L hSl_c1L hSl_stL
          (inv'.mem_sync.2.2.2.2.2.2.2.2.2.2.2.1.trans hSl_stL) hSl_ctL hSl_crL
          hI_dz hI_perm hI_ext hI_rsn hI_vlp hI_nl hI_un hm'
        have hp2_le : p2.toNat ≤ st'.p.toNat := by rw [hp_eq]; exact invL.split_w.p_le_end
        have hpe_le : st'.p.toNat ≤ ed2.toNat := by rw [hp_eq]; exact Nat.le_refl _
        sym =>
          fsteps_nogrp
          · ftactic =>
              exact hJ3 ⟨st'.tend, st'.unass, st'.unfl, st'.ticks, st'.p, st'.q, st'.di,
                brk2, false, 0#32, 0#32, 0#32, 0#64⟩ m' (by
                  dsimp only [Inv3]
                  exact ⟨hp2_le, hpe_le, by rw [hbrk2]; decide, hMem', h', vs',
                    hbrk2 ▸ hj1_end⟩)
      · intro _ st' other hMem' h' vs' p1 q1 m' hce hp1 hq1 hp1_ge hend_w
        have hj1_cb := ovf_j1_from_confl rfl hend_w invL hce hstop hpS hSl_cv hSl_al hSl_cl
          hSl_uf hSl_ua hSl_stL hI_dz hI_perm hI_ext hI_rsn hI_vlp hI_nl hI_un
        have hp1_le : p1.toNat ≤ ed2.toNat := hend_w ▸ hce.split_w.p_le_end
        sym =>
          fsteps_nogrp
          · ftactic =>
              exact hJ3 ⟨st'.tend, st'.unass, st'.unfl, st'.ticks, p1, q1, st'.di,
                1#64, false, 0#32, 0#32, 0#32, 0#64⟩ m' (by
                  dsimp only [Inv3]; exact ⟨hp1_ge, hp1_le, by decide, hMem', h', vs', hj1_cb⟩)
      · intro _ st' hMem' h' vs' m' hce hp2_ge hend_w
        have hj1_cl := ovf_j1_from_confl rfl hend_w invL hce hstop hpS hSl_cv hSl_al hSl_cl
          hSl_uf hSl_ua hSl_stL hI_dz hI_perm hI_ext hI_rsn hI_vlp hI_nl hI_un
        have hp2_le : (st'.p + 2#64).toNat ≤ ed2.toNat := hend_w ▸ hce.split_w.p_le_end
        sym =>
          fsteps_nogrp
          · ftactic =>
              exact hJ3 ⟨st'.tend, st'.unass, st'.unfl, st'.ticks + 1#64, st'.p + 2#64,
                st'.q + 2#64, st'.di, 1#64, false, 0#32, 0#32, 0#32, 0#64⟩ m' (by
                  dsimp only [Inv3]; exact ⟨hp2_ge, hp2_le, by decide, hMem', h', vs', hj1_cl⟩)
      · intro hMem_ovf h' vs' st_prev tk2 w0 other repl cref ri m' hp_ge hlt2 hox hc0_ovf hc1_ovf
        sym =>
          fsteps_nogrp
          · ftactic =>
              exact hJ3 ⟨st_prev.tend, st_prev.unass, st_prev.unfl, tk2,
                st_prev.p + 2#64, st_prev.q, st_prev.di, brk2, true, repl, other,
                cref, ri⟩ m' (by
                  dsimp only [Inv3]
                  exact ⟨w0, st_prev, hMem_ovf, h', vs', hp_ge, hlt2, rfl, rfl, rfl, rfl, rfl,
                    rfl, rfl, hc0_ovf, hc1_ovf, hox⟩)
    rw [hstop] at hinner
    exact hinner

private theorem postOvfBeyond_step_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m2 : Mem 64}
    {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hasIgnoreCheck : Bool} {ignoreArg : Arg Val i64} {ignoreVal : BitVec 64}
    {ctx : PropStaticCtx} {hOuter : FullHdr} {vsOuter : ArrVals}
    {notLit32 nl_lvl : BitVec 32} {wstkPtr nl64 : BitVec 64}
    {te2 ua2 uf2 tk2 off2 p2 q2 ed2 di2 : BitVec 64}
    {R : Mem 64 → Prop}
    {j2 : Cont [i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool]}
    {j1 : Cont [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool]}
    (hFlushWatches : Γ.Has "kissat_flush_delayed_watches" flushDelayedWatchesSpec)
    (hPushOvf : Γ.Has "kissat_propagate_watch_overflow" propagateWatchOverflowSpec)
    (hDeact : Γ.Has "kissat_deactivate_variable" kissatDeactivateVariableSpec)
    (hm_ctx : ctx.wvecPtr = hOuter.watch_vec) (hctx_ar : ctx.arenaPtr = hOuter.arena)
    (hwstk : wstkPtr = hOuter.watch_stk) (hnl64 : nl64.toNat = 2 * notLit32.toNat)
    (hstop : mode.stopOnConfl = false)
    (hnl_lvl : nl_lvl = vsOuter.level[notLit32.toNat / 2]?.getD 0#32)
    (hnl_on : ∃ k < hOuter.trail_end.toNat,
      (vsOuter.trail[k]?.getD 0#32).toNat = notLit32.toNat ^^^ 1)
    (hign_arg : ignoreArg = Arg.var ignoreVal ∨ ignoreArg = Arg.imm ignoreVal)
    (hign_mode : hasIgnoreCheck = true →
      (mode.useIgnore = true → ignoreVal = ctx.ignore_ref) ∧
      (mode.useIgnore = false → ignoreVal = 0xFFFFFFFF#64))
    (hno_ign : hasIgnoreCheck = false → mode.useIgnore = false)
    (hinv2 : PropOvfJ2Inv mode F0 F_cur ctx hOuter vsOuter notLit32
      te2 ua2 uf2 tk2 off2 p2 q2 ed2 di2 0#64 true R m2)
    (hj2 : ∀ (s' : OvfJ2BeyondSt) (m' : Mem 64),
      ovfMeasure s'.ed s'.p s'.ovf < ovfMeasure ed2 p2 true →
      PropOvfJ2Inv mode F0 F_cur ctx hOuter vsOuter notLit32
        s'.te s'.ua s'.uf s'.tk s'.off s'.p s'.q s'.ed s'.di 0#64 s'.ovf R m' →
      j2 s'.proj m')
    (hJ1 : ∀ te' ua' uf' tk' off' p' q' ed' di' brk' (ovf' : Bool) hMem' h' vs' m',
      PropOvfJ1Inv mode F0 F_cur ctx hOuter vsOuter notLit32
        te' ua' uf' tk' off' p' q' ed' di' brk' hMem' h' vs' R m' →
      j1 (te', ua', uf', tk', off', p', q', ed', di', brk', ovf', ()) m') :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64, i64, i64, i64, i64, i64, Ty.bool, i32, i32, i32, i64]])
        (fun _ =>
          Blocks.cons
            (fun b3 =>
              let te3 := b3.1
              let ua3 := b3.2.1
              let uf3 := b3.2.2.1
              let tk3 := b3.2.2.2.1
              let p3 := b3.2.2.2.2.1
              let q3 := b3.2.2.2.2.2.1
              let di3 := b3.2.2.2.2.2.2.1
              let ovf3 := b3.2.2.2.2.2.2.2.1
              let rep3 := b3.2.2.2.2.2.2.2.2.1
              let oth3 := b3.2.2.2.2.2.2.2.2.2.1
              let cr3 := b3.2.2.2.2.2.2.2.2.2.2.1
              let ri3 := b3.2.2.2.2.2.2.2.2.2.2.2.1
              Expr.group (sig := [[i64, i64, i64, i64, i64, i64]])
                (fun _ =>
                  Blocks.cons
                    (fun b4 =>
                      Expr.jump j2 (Arg.var te3, Arg.var ua3, Arg.var uf3, Arg.var tk3,
                        Arg.var b4.1, Arg.var b4.2.1, Arg.var b4.2.2.1, Arg.var b4.2.2.2.1,
                        Arg.var b4.2.2.2.2.1, Arg.var ovf3, ()))
                    Blocks.nil)
                fun j4 =>
                ovfFlushHandleExpr ctx wstkPtr nl64 notLit32 te3 ua3 uf3 tk3 off2 p3 q3
                  ed2 di3 (Arg.imm 0) ovf3 rep3 oth3 cr3 ri3 j4.1 j1)
            Blocks.nil)
        fun j3 =>
        innerLoopExpr mode.dynProb mode.hasReplSelf hasIgnoreCheck false ignoreArg ctx wstkPtr ed2
          notLit32 nl_lvl ⟨te2, ua2, uf2, tk2, p2, q2, di2⟩
          (fun st => Expr.jump j3.1 (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl,
            Arg.var st.ticks, Arg.var st.p, Arg.var st.q, Arg.var st.di,
            Arg.imm false, Arg.imm 0, Arg.imm 0, Arg.imm 0, Arg.imm 0, ()))
          (fun _ _ _ _ => Expr.ret (Arg.imm 0, ()))
          (fun _ _ _ _ => Expr.ret (Arg.imm 0, ()))
          (fun st tkL pL oth rep cr ri => Expr.jump j3.1 (Arg.var st.tend,
            Arg.var st.unass, Arg.var st.unfl, Arg.var tkL, Arg.var pL, Arg.var st.q,
            Arg.var st.di, Arg.imm true, Arg.var rep, Arg.var oth, Arg.var cr,
            Arg.var ri, ()))) m2 := by
  obtain ⟨_, hSlice0, vsInit0, hMemL, hL, vsL, invL, hpS, hpM_L, hpH_L, hSl_al, hSl_cv,
    hSl_cl, hSl_uf, hSl_ua, hM_c0L, hM_c1L, hSl_c0L, hSl_c1L, hSl_stL, hM_stL, hSl_ctL, hSl_crL,
    hI_dz, hI_perm, hI_ext, hI_rsn, hI_vlp, hI_nl, hI_un, hmL⟩ := hinv2.on_true rfl
  have hwsL : wstkPtr = hL.watch_stk :=
    hwstk.trans (congrArg FullHdrCfg.watch_stk hpH_L.cfg).symm
  have hwvL : ctx.wvecPtr = hL.watch_vec :=
    hm_ctx.trans (congrArg FullHdrCfg.watch_vec hpH_L.cfg).symm
  have harL : ctx.arenaPtr = hL.arena :=
    hctx_ar.trans (congrArg FullHdrCfg.arena hpH_L.cfg).symm
  have hendL : ed2.toNat = off2.toNat + watchSize vsL.watch_vec notLit32.toNat := by
    have := invL.split_w.off_eq; have := invL.split_w.sz_eq; have := invL.split_w.sz_pos; omega
  have hnl_on_sl : ∃ k < hSlice0.trail_end.toNat,
      (vsInit0.trail[k]?.getD 0#32).toNat = notLit32.toNat ^^^ 1 := by
    obtain ⟨k, hk, heq⟩ := hnl_on
    exact ⟨k, Nat.lt_of_lt_of_le hk hI_ext.trail_end_ge,
      trail_getD_congr (hI_ext.trail_pres k hk) heq⟩
  have hnl_lvlL : nl_lvl = vsL.level[notLit32.toNat / 2]?.getD 0#32 := by
    obtain ⟨k, hk, heq⟩ := hnl_on
    have hpres1 := hI_ext.level_pres k hk
    have hpres2 := invL.trail_ext.level_pres k (Nat.lt_of_lt_of_le hk hI_ext.trail_end_ge)
    have htr_eq : vsInit0.trail[k]? = vsOuter.trail[k]? := hI_ext.trail_pres k hk
    have heq2 : (vsInit0.trail[k]?.getD 0#32).toNat = notLit32.toNat ^^^ 1 := by
      rw [htr_eq]; exact heq
    rw [heq, nat_xor1_div2] at hpres1
    rw [heq2, nat_xor1_div2] at hpres2
    rw [hnl_lvl, ← hpres1, ← hpres2]
  let Inv3 : OvfJ3BeyondSt → Mem 64 → Prop := fun s m3 =>
    if s.ovf then
      ∃ (w0 : BitVec 32) (st_prev : PropInnerState) (hMem_ovf h_ovf : FullHdr)
          (vs_ovf : ArrVals),
        p2.toNat ≤ st_prev.p.toNat ∧ st_prev.p.toNat + 2 ≤ ed2.toNat ∧
        s.te = st_prev.tend ∧ s.ua = st_prev.unass ∧ s.uf = st_prev.unfl ∧
        s.p = st_prev.p + 2#64 ∧ s.q = st_prev.q ∧ s.di = st_prev.di ∧
        hMem_ovf.confl_lit0 = hMemL.confl_lit0 ∧ hMem_ovf.confl_lit1 = hMemL.confl_lit1 ∧
        PropOvfExit mode F0 F_cur ctx hSlice0 vsInit0 hMem_ovf h_ovf vs_ovf notLit32
          w0 s.cr s.oth s.rep off2.toNat ed2.toNat s.ri
          { st_prev with ticks := s.tk, p := st_prev.p + 2#64 } R m3
    else
      p2.toNat ≤ s.p.toNat ∧ s.p.toNat ≤ ed2.toNat ∧
      ∃ hMem' h' vs',
        PropOvfJ1Inv mode F0 F_cur ctx hOuter vsOuter notLit32
          s.te s.ua s.uf s.tk off2 s.p s.q ed2 s.di 0#64 hMem' h' vs' R m3
  refine wp_join_state
    (ts := [i64, i64, i64, i64, i64, i64, i64, Ty.bool, i32, i32, i32, i64])
    OvfJ3BeyondSt.proj Inv3 ?_ ?_
  · intro J3 s3 m3 hinv3
    rw [Blocks.get_here]
    let Inv4 : OvfJ4St → Mem 64 → Prop := fun s4 m4 =>
      ovfMeasure s4.ed s4.p s3.ovf < ovfMeasure ed2 p2 true ∧
      PropOvfJ2Inv mode F0 F_cur ctx hOuter vsOuter notLit32
        s3.te s3.ua s3.uf s3.tk s4.off s4.p s4.q s4.ed s4.di 0#64 s3.ovf R m4
    refine wp_join_state (ts := [i64, i64, i64, i64, i64, i64]) OvfJ4St.proj Inv4 ?_ ?_
    · intro J4 s4 m4 ⟨hmeas4, hinv4⟩
      rw [Blocks.get_here]
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact hj2 ⟨s3.te, s3.ua, s3.uf, s3.tk, s4.off, s4.p, s4.q, s4.ed, s4.di, s3.ovf⟩
              m4 hmeas4 hinv4
    · intro J4 hJ4
      dsimp only [OvfJ3BeyondSt.proj, Prod.fst, Prod.snd, Inv3] at hinv3 ⊢
      cases hovf3 : s3.ovf <;> rw [hovf3] at hinv3
      · obtain ⟨hp23, hp3e, hMem', h', vs', hj1'⟩ := hinv3
        unfold ovfFlushHandleExpr; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hlt_m : ovfMeasure ed2 s3.p false < ovfMeasure ed2 p2 true := by
                simp only [ovfMeasure, Bool.false_eq_true, ↓reduceIte]; omega
              have hj2_f : PropOvfJ2Inv mode F0 F_cur ctx hOuter vsOuter notLit32
                  s3.te s3.ua s3.uf s3.tk off2 s3.p s3.q ed2 s3.di 0#64 false R m3 :=
                ⟨hnl_on, fun _ => ⟨hMem', h', vs', hj1', by decide⟩, fun ht => by cases ht⟩
              exact hJ4 ⟨off2, s3.p, s3.q, ed2, s3.di, 0#64⟩ m3
                (by dsimp only [Inv4]; rw [hovf3]; exact ⟨hlt_m, hj2_f⟩)
      · obtain ⟨w0, st_prev, hMem_ovf, h_ovf, vs_ovf, hp_ge, hlt2, hte, hua, huf, hp3, hq3,
          hdi3, hc0_ovf, hc1_ovf, hox⟩ := hinv3
        let st3 : PropInnerState := { st_prev with ticks := s3.tk, p := st_prev.p + 2#64 }
        have hpM_ovf : PropSearchHdrPres hOuter hMem_ovf := hpS.trans hox.inv_ovf.mem_pres
        have hM_st_ovf : hMem_ovf.search_ticks = hOuter.search_ticks :=
          hox.inv_ovf.mem_sync.2.2.2.2.2.2.2.2.2.2.2.1.trans hSl_stL
        have hpH_ovf : PropSearchHdrPres hOuter h_ovf := hpS.trans hox.inv_ovf.hdr_pres
        have hws_ovf : wstkPtr = h_ovf.watch_stk :=
          hwstk.trans (congrArg FullHdrCfg.watch_stk hpH_ovf.cfg).symm
        have hwv_ovf : ctx.wvecPtr = h_ovf.watch_vec :=
          hm_ctx.trans (congrArg FullHdrCfg.watch_vec hpH_ovf.cfg).symm
        have har_ovf : ctx.arenaPtr = h_ovf.arena :=
          hctx_ar.trans (congrArg FullHdrCfg.arena hpH_ovf.cfg).symm
        have hed_lt31 : ed2.toNat < 2 ^ 31 := by
          have hwc := propSearchHdrBounds_wcap_lt32 hox.inv_ovf.bounds
          have hwl := hox.inv_ovf.bounds.dense.wlen_le
          have := SplitWatchesInv.end_le_wlen hox.inv_ovf.split_w hox.inv_ovf.not_lt
          omega
        have hp3_eq : (st_prev.p + 2#64).toNat = st_prev.p.toNat + 2 := bv64_add2_toNat (by omega)
        have hovf_true : true = true → PropOvfExit mode F0 F_cur ctx hSlice0 vsInit0
            hMem_ovf h_ovf vs_ovf notLit32 w0 s3.cr s3.oth s3.rep off2.toNat ed2.toNat s3.ri
            st3 R m3 :=
          fun _ => hox
        rw [hte, hua, huf, hp3, hq3, hdi3]
        refine ovfFlushHandleExpr_wp (st := st3) hFlushWatches hPushOvf har_ovf hwv_ovf hws_ovf
          hnl64 rfl rfl rfl rfl rfl hovf_true (fun hf => by cases hf)
          (fun hMem2 h2 vs3 m4 off1 p1 q1 ed1 _ hi3 hp02 hp0s hpM_2 heqh2 heqM2 hpm3
              hte3 hrs3 hvlp3 hun3 hdl3 hsub4 hm4 => by
            have hstep_j2 := ovf_j2_step_ok hnl_on hox.inv_ovf hpS hpM_ovf hpH_ovf hSl_al hSl_cv
              hSl_cl hSl_uf hSl_ua (hc0_ovf.trans hM_c0L) (hc1_ovf.trans hM_c1L) hSl_c0L hSl_c1L
              hSl_stL hM_st_ovf hSl_ctL hSl_crL hI_dz hI_perm hI_ext hI_rsn hI_vlp hI_nl
              hox.no_large_absurd hI_un hi3 hp02 hp0s hpM_2 heqh2 heqM2 hpm3 hte3 hrs3 hvlp3 hun3
              hdl3 hm4
            have hmeas4 : ovfMeasure ed1 p1 true < ovfMeasure ed2 p2 true := by
              dsimp only [ovfMeasure, st3] at hsub4 ⊢; rw [hp3_eq] at hsub4; omega
            have hj2_4 : PropOvfJ2Inv mode F0 F_cur ctx hOuter vsOuter notLit32
                s3.te s3.ua s3.uf s3.tk off1 p1 q1 ed1 0#64 0#64 true R m4 := by
              rw [hte, hua, huf]; exact hstep_j2
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact hJ4 ⟨off1, p1, q1, ed1, 0#64, 0#64⟩ m4
                    (by dsimp only [Inv4]; rw [hovf3]; exact ⟨hmeas4, hj2_4⟩))
          (fun hMem2 h2 vs3 m4 off1 p1 q1 ed1 _ heqh2 heqM2 hb2 hl3 hsw3 hsp3 hwlp3
              hun3 har3 hdl3 htrl3 hval3 hlvl3 hrsn3 htp3 hgu3 hq2 hm4 => by
            have hj1_oom := ovf_j1_from_oom hox.inv_ovf hpS hpM_ovf hpH_ovf hSl_al hSl_cv
              hSl_cl hSl_uf hSl_ua (hc0_ovf.trans hM_c0L) (hc1_ovf.trans hM_c1L) hSl_c0L hSl_c1L
              hSl_stL hM_st_ovf hSl_ctL hSl_crL hI_dz hI_perm hI_ext hI_rsn hI_vlp hI_nl
              hox.no_large_absurd hI_un heqh2 heqM2 hb2 hl3 hsw3 hsp3 hwlp3 hun3 har3 hdl3 htrl3
              hval3 hlvl3 hrsn3 htp3 hgu3 hq2 hm4
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact hJ1 st3.tend st3.unass st3.unfl st3.ticks off1 p1 (q1 + 2#64) ed1
                    0#64 2#64 true hMem2 h2 vs3 m4 hj1_oom)
  · intro J3 hJ3
    have hinner : wp Γ Q X
        (innerLoopExpr mode.dynProb mode.hasReplSelf hasIgnoreCheck mode.stopOnConfl ignoreArg
          ctx wstkPtr ed2 notLit32 nl_lvl ⟨te2, ua2, uf2, tk2, p2, q2, di2⟩
          (fun st => Expr.jump J3 (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl,
            Arg.var st.ticks, Arg.var st.p, Arg.var st.q, Arg.var st.di,
            Arg.imm false, Arg.imm 0, Arg.imm 0, Arg.imm 0, Arg.imm 0, ()))
          (fun _ _ _ _ => Expr.ret (Arg.imm 0, ()))
          (fun _ _ _ _ => Expr.ret (Arg.imm 0, ()))
          (fun st tkL pL oth rep cr ri => Expr.jump J3 (Arg.var st.tend,
            Arg.var st.unass, Arg.var st.unfl, Arg.var tkL, Arg.var pL, Arg.var st.q,
            Arg.var st.di, Arg.imm true, Arg.var rep, Arg.var oth, Arg.var cr,
            Arg.var ri, ()))) m2 := by
      refine innerLoopExpr_wp hDeact invL hwsL hendL hnl_lvlL hnl_on_sl hign_arg hign_mode
        hno_ign hmL ?_ ?_ ?_ ?_
      · intro hMem' h' vs' st' m' inv' hc0' hc1' hp_eq hm'
        have hj1_end := ovf_j1_from_inner rfl rfl inv' hpS (hpS.trans inv'.mem_pres)
          (hpS.trans inv'.hdr_pres) hSl_al hSl_cv hSl_cl hSl_uf hSl_ua
          (hc0'.trans hM_c0L) (hc1'.trans hM_c1L) hSl_c0L hSl_c1L hSl_stL
          (inv'.mem_sync.2.2.2.2.2.2.2.2.2.2.2.1.trans hSl_stL) hSl_ctL hSl_crL
          hI_dz hI_perm hI_ext hI_rsn hI_vlp hI_nl hI_un hm'
        have hp2_le : p2.toNat ≤ st'.p.toNat := by rw [hp_eq]; exact invL.split_w.p_le_end
        have hpe_le : st'.p.toNat ≤ ed2.toNat := by rw [hp_eq]; exact Nat.le_refl _
        sym =>
          fsteps_nogrp
          · ftactic =>
              exact hJ3 ⟨st'.tend, st'.unass, st'.unfl, st'.ticks, st'.p, st'.q, st'.di,
                false, 0#32, 0#32, 0#32, 0#64⟩ m' (by
                  dsimp only [Inv3]; exact ⟨hp2_le, hpe_le, hMem', h', vs', hj1_end⟩)
      · intro hc; rw [hstop] at hc; cases hc
      · intro hc; rw [hstop] at hc; cases hc
      · intro hMem_ovf h' vs' st_prev tk2 w0 other repl cref ri m' hp_ge hlt2 hox hc0_ovf hc1_ovf
        sym =>
          fsteps_nogrp
          · ftactic =>
              exact hJ3 ⟨st_prev.tend, st_prev.unass, st_prev.unfl, tk2,
                st_prev.p + 2#64, st_prev.q, st_prev.di, true, repl, other,
                cref, ri⟩ m' (by
                  dsimp only [Inv3]
                  exact ⟨w0, st_prev, hMem_ovf, h', vs', hp_ge, hlt2, rfl, rfl, rfl, rfl, rfl,
                    rfl, hc0_ovf, hc1_ovf, hox⟩)
    rw [hstop] at hinner
    exact hinner

/-! ## 2. `J2` While-Loop Proofs (`stopOnConfl = true` / `false`) -/

private theorem postOvfFlushLoopConflExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hasIgnoreCheck : Bool} {ignoreArg : Arg Val i64} {ignoreVal : BitVec 64}
    {ctx : PropStaticCtx} {hOuter hMem0 h0 : FullHdr} {vsOuter vs0 : ArrVals}
    {notLit32 nl_lvl : BitVec 32} {wstkPtr nl64 te ua uf tk off ed : BitVec 64}
    {R : Mem 64 → Prop}
    {j1 : Cont [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool]}
    (hFlushWatches : Γ.Has "kissat_flush_delayed_watches" flushDelayedWatchesSpec)
    (hPushOvf : Γ.Has "kissat_propagate_watch_overflow" propagateWatchOverflowSpec)
    (hDeact : Γ.Has "kissat_deactivate_variable" kissatDeactivateVariableSpec)
    (hm_ctx : ctx.wvecPtr = hOuter.watch_vec) (hctx_ar : ctx.arenaPtr = hOuter.arena)
    (hwstk : wstkPtr = hOuter.watch_stk) (hnl64 : nl64.toNat = 2 * notLit32.toNat)
    (hstop : mode.stopOnConfl = true)
    (inv0 : PropInnerInv mode F0 F_cur ctx hOuter vsOuter hMem0 notLit32 off.toNat ed.toNat
      h0 vs0 ⟨te, ua, uf, tk, off, off, 0#64⟩)
    (hpM : PropSearchHdrPres hOuter hMem0)
    (hM_c0 : hMem0.confl_lit0 = hOuter.confl_lit0)
    (hM_c1 : hMem0.confl_lit1 = hOuter.confl_lit1)
    (hM_st : hMem0.search_ticks = hOuter.search_ticks)
    (hnl_lvl : nl_lvl = vsOuter.level[notLit32.toNat / 2]?.getD 0#32)
    (hnl_on : ∃ k < hOuter.trail_end.toNat,
      (vsOuter.trail[k]?.getD 0#32).toNat = notLit32.toNat ^^^ 1)
    (hign_arg : ignoreArg = Arg.var ignoreVal ∨ ignoreArg = Arg.imm ignoreVal)
    (hign_mode : hasIgnoreCheck = true →
      (mode.useIgnore = true → ignoreVal = ctx.ignore_ref) ∧
      (mode.useIgnore = false → ignoreVal = 0xFFFFFFFF#64))
    (hno_ign : hasIgnoreCheck = false → mode.useIgnore = false)
    (hm0 : (Eq (hMem0.At ctx.hp) ⋆ ArrSet h0 propSearchArrs vs0 ⋆ R) m)
    (hJ1 : ∀ te' ua' uf' tk' off' p' q' ed' di' brk' (ovf' : Bool) hMem' h' vs' m',
      PropOvfJ1Inv mode F0 F_cur ctx hOuter vsOuter notLit32
        te' ua' uf' tk' off' p' q' ed' di' brk' hMem' h' vs' R m' →
      j1 (te', ua', uf', tk', off', p', q', ed', di', brk', ovf', ()) m') :
    wp Γ Q X
      (postOvfFlushLoopConflExpr mode.dynProb mode.hasReplSelf hasIgnoreCheck ignoreArg ctx wstkPtr
        nl64 notLit32 nl_lvl te ua uf tk off ed j1) m := by
  unfold postOvfFlushLoopConflExpr
  let Inv2 : OvfJ2ConflSt → Mem 64 → Prop := fun s m' =>
    PropOvfJ2Inv mode F0 F_cur ctx hOuter vsOuter notLit32
      s.te s.ua s.uf s.tk s.off s.p s.q s.ed s.di s.brk s.ovf R m'
  refine wp_while_state
    (ts := [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool]) OvfJ2ConflSt.proj
    (fun s => ovfMeasure s.ed s.p s.ovf) Inv2 ?_ ?_
  · intro J hJ
    refine hJ ⟨te, ua, uf, tk, off, off, off, ed, 0#64, 0#64, true⟩ m (by
      dsimp only [Inv2]
      exact ⟨hnl_on, (fun hf => by cases hf), fun _ => ⟨rfl, hOuter, vsOuter, hMem0, h0, vs0,
        inv0, PropSearchHdrPres.refl hOuter, hpM, inv0.hdr_pres, rfl, rfl, rfl,
        fun _ => by rw [BitVec.sub_self, BitVec.add_zero],
        by rw [BitVec.sub_self, BitVec.sub_zero],
        hM_c0, hM_c1, rfl, rfl, rfl, hM_st, rfl, rfl,
        fun _ => rfl, ⟨rfl, fun _ _ => ⟨rfl, rfl, List.Perm.refl _⟩⟩,
        propTrailExt_refl hOuter vsOuter, propTrailRsnsPres_refl hOuter vsOuter,
        propValsLvlPres_refl hOuter vsOuter, id,
        fun _ _ => rfl, hm0⟩⟩)
  · intro j2 s2 m2 hinv2 hj2
    rcases s2 with ⟨te2, ua2, uf2, tk2, off2, p2, q2, ed2, di2, brk2, ovf2⟩
    rw [Blocks.get_here]
    dsimp only [OvfJ2ConflSt.proj, Inv2] at hinv2 ⊢
    cases ovf2
    · obtain ⟨hMem1, h1, vs1, hj1, _⟩ := hinv2.on_false rfl
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact hJ1 te2 ua2 uf2 tk2 off2 p2 q2 ed2 di2 brk2 false hMem1 h1 vs1 m2 hj1
    · have hbrk2 : brk2 = 0#64 := (hinv2.on_true rfl).1
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact postOvfConfl_step_wp hFlushWatches hPushOvf hDeact hm_ctx hctx_ar hwstk hnl64
              hstop hbrk2 hnl_lvl hnl_on hign_arg hign_mode hno_ign hinv2
              (fun s' m' hmeas hinv' => hj2 s' m' hmeas hinv')
              hJ1

private theorem postOvfFlushLoopBeyondExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hasIgnoreCheck : Bool} {ignoreArg : Arg Val i64} {ignoreVal : BitVec 64}
    {ctx : PropStaticCtx} {hOuter hMem0 h0 : FullHdr} {vsOuter vs0 : ArrVals}
    {notLit32 nl_lvl : BitVec 32} {wstkPtr nl64 te ua uf tk off ed : BitVec 64}
    {R : Mem 64 → Prop}
    {j1 : Cont [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool]}
    (hFlushWatches : Γ.Has "kissat_flush_delayed_watches" flushDelayedWatchesSpec)
    (hPushOvf : Γ.Has "kissat_propagate_watch_overflow" propagateWatchOverflowSpec)
    (hDeact : Γ.Has "kissat_deactivate_variable" kissatDeactivateVariableSpec)
    (hm_ctx : ctx.wvecPtr = hOuter.watch_vec) (hctx_ar : ctx.arenaPtr = hOuter.arena)
    (hwstk : wstkPtr = hOuter.watch_stk) (hnl64 : nl64.toNat = 2 * notLit32.toNat)
    (hstop : mode.stopOnConfl = false)
    (inv0 : PropInnerInv mode F0 F_cur ctx hOuter vsOuter hMem0 notLit32 off.toNat ed.toNat
      h0 vs0 ⟨te, ua, uf, tk, off, off, 0#64⟩)
    (hpM : PropSearchHdrPres hOuter hMem0)
    (hM_c0 : hMem0.confl_lit0 = hOuter.confl_lit0)
    (hM_c1 : hMem0.confl_lit1 = hOuter.confl_lit1)
    (hM_st : hMem0.search_ticks = hOuter.search_ticks)
    (hnl_lvl : nl_lvl = vsOuter.level[notLit32.toNat / 2]?.getD 0#32)
    (hnl_on : ∃ k < hOuter.trail_end.toNat,
      (vsOuter.trail[k]?.getD 0#32).toNat = notLit32.toNat ^^^ 1)
    (hign_arg : ignoreArg = Arg.var ignoreVal ∨ ignoreArg = Arg.imm ignoreVal)
    (hign_mode : hasIgnoreCheck = true →
      (mode.useIgnore = true → ignoreVal = ctx.ignore_ref) ∧
      (mode.useIgnore = false → ignoreVal = 0xFFFFFFFF#64))
    (hno_ign : hasIgnoreCheck = false → mode.useIgnore = false)
    (hm0 : (Eq (hMem0.At ctx.hp) ⋆ ArrSet h0 propSearchArrs vs0 ⋆ R) m)
    (hJ1 : ∀ te' ua' uf' tk' off' p' q' ed' di' brk' (ovf' : Bool) hMem' h' vs' m',
      PropOvfJ1Inv mode F0 F_cur ctx hOuter vsOuter notLit32
        te' ua' uf' tk' off' p' q' ed' di' brk' hMem' h' vs' R m' →
      j1 (te', ua', uf', tk', off', p', q', ed', di', brk', ovf', ()) m') :
    wp Γ Q X
      (postOvfFlushLoopBeyondExpr mode.dynProb mode.hasReplSelf hasIgnoreCheck ignoreArg ctx
        wstkPtr nl64 notLit32 nl_lvl te ua uf tk off ed j1) m := by
  unfold postOvfFlushLoopBeyondExpr
  let Inv2 : OvfJ2BeyondSt → Mem 64 → Prop := fun s m' =>
    PropOvfJ2Inv mode F0 F_cur ctx hOuter vsOuter notLit32
      s.te s.ua s.uf s.tk s.off s.p s.q s.ed s.di 0#64 s.ovf R m'
  refine wp_while_state
    (ts := [i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool]) OvfJ2BeyondSt.proj
    (fun s => ovfMeasure s.ed s.p s.ovf) Inv2 ?_ ?_
  · intro J hJ
    refine hJ ⟨te, ua, uf, tk, off, off, off, ed, 0#64, true⟩ m (by
      dsimp only [Inv2]
      exact ⟨hnl_on, (fun hf => by cases hf), fun _ => ⟨rfl, hOuter, vsOuter, hMem0, h0, vs0,
        inv0, PropSearchHdrPres.refl hOuter, hpM, inv0.hdr_pres, rfl, rfl, rfl,
        fun _ => by rw [BitVec.sub_self, BitVec.add_zero],
        by rw [BitVec.sub_self, BitVec.sub_zero],
        hM_c0, hM_c1, rfl, rfl, rfl, hM_st, rfl, rfl,
        fun _ => rfl, ⟨rfl, fun _ _ => ⟨rfl, rfl, List.Perm.refl _⟩⟩,
        propTrailExt_refl hOuter vsOuter, propTrailRsnsPres_refl hOuter vsOuter,
        propValsLvlPres_refl hOuter vsOuter, id,
        fun _ _ => rfl, hm0⟩⟩)
  · intro j2 s2 m2 hinv2 hj2
    rcases s2 with ⟨te2, ua2, uf2, tk2, off2, p2, q2, ed2, di2, ovf2⟩
    rw [Blocks.get_here]
    dsimp only [OvfJ2BeyondSt.proj, Inv2] at hinv2 ⊢
    cases ovf2
    · obtain ⟨hMem1, h1, vs1, hj1, _⟩ := hinv2.on_false rfl
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact hJ1 te2 ua2 uf2 tk2 off2 p2 q2 ed2 di2 0#64 false hMem1 h1 vs1 m2 hj1
    · sym =>
        fsteps_nogrp
        · ftactic =>
            exact postOvfBeyond_step_wp hFlushWatches hPushOvf hDeact hm_ctx hctx_ar hwstk hnl64
              hstop hnl_lvl hnl_on hign_arg hign_mode hno_ign hinv2
              (fun s' m' hmeas hinv' => hj2 s' m' hmeas hinv')
              hJ1

/-! ## 3. Unified Entry Proof (`postOvfFlushExpr_wp`) -/

/-- Unified FrameCalc WP proof for `postOvfFlushExpr` across all `4` `PropSearch` modes. -/
public theorem postOvfFlushExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hasIgnoreCheck : Bool} {ignoreArg : Arg Val i64} {ignoreVal : BitVec 64}
    {ctx : PropStaticCtx} {hOuter hMem0 h0 : FullHdr} {vsOuter vs0 : ArrVals}
    {notLit32 nl_lvl : BitVec 32} {wstkPtr nl64 te ua uf tk off ed : BitVec 64}
    {R : Mem 64 → Prop}
    {kExit : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      Expr Val Cont [i64]}
    (hFlushSlow : Γ.Has "kissat_flush_delayed_slow" flushDelayedSlowSpec)
    (hFlushWatches : Γ.Has "kissat_flush_delayed_watches" flushDelayedWatchesSpec)
    (hPushOvf : Γ.Has "kissat_propagate_watch_overflow" propagateWatchOverflowSpec)
    (hDeact : Γ.Has "kissat_deactivate_variable" kissatDeactivateVariableSpec)
    (hm_ctx : ctx.wvecPtr = hOuter.watch_vec) (hctx_ar : ctx.arenaPtr = hOuter.arena)
    (hctx_del : ctx.delPtr = hOuter.delayed)
    (hwstk : wstkPtr = hOuter.watch_stk) (hnl64 : nl64.toNat = 2 * notLit32.toNat)
    (inv0 : PropInnerInv mode F0 F_cur ctx hOuter vsOuter hMem0 notLit32 off.toNat ed.toNat
      h0 vs0 ⟨te, ua, uf, tk, off, off, 0#64⟩)
    (hpM : PropSearchHdrPres hOuter hMem0)
    (hM_c0 : hMem0.confl_lit0 = hOuter.confl_lit0)
    (hM_c1 : hMem0.confl_lit1 = hOuter.confl_lit1)
    (hM_st : hMem0.search_ticks = hOuter.search_ticks)
    (hnl_lvl : nl_lvl = vsOuter.level[notLit32.toNat / 2]?.getD 0#32)
    (hnl_on : ∃ k < hOuter.trail_end.toNat,
      (vsOuter.trail[k]?.getD 0#32).toNat = notLit32.toNat ^^^ 1)
    (hign_arg : ignoreArg = Arg.var ignoreVal ∨ ignoreArg = Arg.imm ignoreVal)
    (hign_mode : hasIgnoreCheck = true →
      (mode.useIgnore = true → ignoreVal = ctx.ignore_ref) ∧
      (mode.useIgnore = false → ignoreVal = 0xFFFFFFFF#64))
    (hno_ign : hasIgnoreCheck = false → mode.useIgnore = false)
    (hm0 : (Eq (hMem0.At ctx.hp) ⋆ ArrSet h0 propSearchArrs vs0 ⋆ R) m)
    (hkExit : ∀ te' ua' uf' tk' wp' cf' hMem' h' vs' m',
      PropOvfFlushExit mode F0 F_cur ctx hOuter vsOuter te' ua' uf' tk' wp' cf'
        hMem' h' vs' R m' →
      wp Γ Q X (kExit te' ua' uf' tk' wp' cf') m') :
    wp Γ Q X
      (postOvfFlushExpr mode.dynProb mode.hasReplSelf hasIgnoreCheck mode.stopOnConfl ignoreArg
        ctx wstkPtr nl64 notLit32 nl_lvl te ua uf tk off ed kExit) m := by
  unfold postOvfFlushExpr
  let Inv1 : OvfJ1St → Mem 64 → Prop := fun s m1 =>
    PropOvfJ1Inv mode F0 F_cur ctx hOuter vsOuter notLit32
      s.te s.ua s.uf s.tk s.off s.p s.q s.ed s.di s.brk s.hMem s.h s.vs R m1
  refine wp_join_state
    (ts := [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool]) OvfJ1St.proj
    Inv1 ?_ ?_
  · intro J1 s1 m1 hj1
    rw [Blocks.get_here]
    dsimp only [OvfJ1St.proj, Prod.fst, Prod.snd, Inv1] at hj1 ⊢
    exact ovf_tail_bridge hFlushSlow hm_ctx hctx_del hnl64 hwstk hj1
      (fun wp' cf' hMem' h' vs' m' hpt =>
        hkExit s1.te s1.ua s1.uf s1.tk wp' cf' hMem' h' vs' m' hpt)
  · intro J1 hJ1
    cases hstop : mode.stopOnConfl
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact postOvfFlushLoopBeyondExpr_wp hFlushWatches hPushOvf hDeact hm_ctx hctx_ar hwstk
        hnl64 hstop inv0 hpM hM_c0 hM_c1 hM_st hnl_lvl hnl_on hign_arg hign_mode hno_ign hm0
        fun te1 ua1 uf1 tk1 off1 p1 q1 ed1 di1 brk1 ovf1 hMem1 h1 vs1 m1 hj1 =>
          hJ1 ⟨te1, ua1, uf1, tk1, off1, p1, q1, ed1, di1, brk1, ovf1,
            hMem1, h1, vs1⟩ m1 (by dsimp only [Inv1]; exact hj1)
    · simp only [↓reduceIte]
      exact postOvfFlushLoopConflExpr_wp hFlushWatches hPushOvf hDeact hm_ctx hctx_ar hwstk hnl64
        hstop inv0 hpM hM_c0 hM_c1 hM_st hnl_lvl hnl_on hign_arg hign_mode hno_ign hm0
        fun te1 ua1 uf1 tk1 off1 p1 q1 ed1 di1 brk1 ovf1 hMem1 h1 vs1 m1 hj1 =>
          hJ1 ⟨te1, ua1, uf1, tk1, off1, p1, q1, ed1, di1, brk1, ovf1,
            hMem1, h1, vs1⟩ m1 (by dsimp only [Inv1]; exact hj1)

end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
