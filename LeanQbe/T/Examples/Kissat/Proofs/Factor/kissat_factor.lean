/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_steps_cap
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_connect_clauses
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_factor_flush_large
public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_bubble_down
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_heap_up
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_heap_down
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_try_literal
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_update_literal
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_get64
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_set64
public import LeanQbe.T.Examples.Kissat.Src.Factor
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Factor.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Factor.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Factor.FactorTopHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Factor.FactorTopWp
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# FrameCalc WP Soundness Proof for `kissat_factor` (`Proofs.Factor.kissat_factor`)

Verifies `Src.Factor.kissat_factor_body` against `Spec.Factor.factorSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Src.Factor
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

private abbrev ZeroMem (hp : BitVec 64) (h : FullHdr) (ws tm tr : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.wsort ws ⋆ array (t := i32) h.tarjan_mark tm ⋆
    array (t := i32) h.tarjan_reach tr ⋆ R

fc_unfold ZeroMem

private abbrev MainMem (hp : BitVec 64) (h : FullHdr) (v8 : List (BitVec 8))
    (fl rp tm tr : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i8) h.values v8 ⋆ array (t := i32) h.flags fl ⋆
    array (t := i32) h.repr rp ⋆ array (t := i32) h.tarjan_mark tm ⋆
    array (t := i32) h.tarjan_reach tr ⋆ R

fc_unfold MainMem

private abbrev facPushLitExpr (flPtr rpPtr tmPtr trPtr vb : BitVec 64)
    (lit hsz mask : BitVec 32) {rs : List Ty} (J : Cont [i32]) :
    Expr Val Cont rs :=
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var vb, Arg.imm 4, PUnit.unit) }
    fun p1 => Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var flPtr, Arg.var p1.fst, PUnit.unit) }
    fun p2 => Expr.load i32 (Arg.var p2.fst)
    fun ld1 => Expr.let_
      { sig := [i32, i32], code := OpCode.and i32,
        args := (Arg.var ld1, Arg.imm mask, PUnit.unit) }
    fun p3 => Expr.let_
      { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32,
        args := (Arg.var p3.fst, Arg.imm 0, PUnit.unit) }
    fun p4 => Expr.jnz (Arg.var p4.fst)
      (Expr.group (sig := [[i32]]) (fun J2 => Blocks.cons (fun (r : Tup Val [i32]) =>
          Expr.jump J (Arg.var r.fst, PUnit.unit)) Blocks.nil) fun J2 =>
        Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var lit, PUnit.unit) }
          fun p5 => Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p5.fst, Arg.imm 4, PUnit.unit) }
          fun p6 => Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var rpPtr, Arg.var p6.fst, PUnit.unit) }
          fun p7 => Expr.load i32 (Arg.var p7.fst)
          fun ld2 => Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32,
              args := (Arg.var ld2, Arg.imm 1, PUnit.unit) }
          fun p8 => Expr.jnz (Arg.var p8.fst)
            (Expr.let_
              { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var hsz, PUnit.unit) }
              fun p9 => Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p9.fst, Arg.imm 4, PUnit.unit) }
                fun p10 => Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var tmPtr, Arg.var p10.fst, PUnit.unit) }
                  fun p11 => Expr.store (t := i32) (Arg.var (t := i32) lit) (Arg.var p11.fst)
                    (Expr.let_
                      { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var lit, PUnit.unit) }
                      fun p12 => Expr.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p12.fst, Arg.imm 4, PUnit.unit) }
                        fun p13 => Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var trPtr, Arg.var p13.fst, PUnit.unit) }
                          fun p14 =>
                            Expr.store (t := i32) (Arg.var (t := i32) hsz) (Arg.var p14.fst)
                            (Expr.call (as := [i64, i64, i64, i32]) (bs := [])
                              "kissat_factor_heap_up"
                              (Arg.var (t := i64) tmPtr, Arg.var (t := i64) trPtr,
                                Arg.var (t := i64) rpPtr, Arg.var (t := i32) hsz, PUnit.unit)
                              fun _ => Expr.let_
                                { sig := [i32, i32], code := OpCode.add i32,
                                  args := (Arg.var hsz, Arg.imm 1, PUnit.unit) }
                                fun p15 => Expr.jump J2.fst (Arg.var p15.fst, PUnit.unit))))
            (Expr.jump J2.fst (Arg.var hsz, PUnit.unit)))
      (Expr.jump J (Arg.var hsz, PUnit.unit))

private theorem fac_build_push_lit_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hUp : Γ.Has "kissat_factor_heap_up" factorHeapUpSpec)
    {hp flPtr rpPtr tmPtr trPtr : BitVec 64} {h_mem : FullHdr}
    (hfl_p : flPtr = h_mem.flags) (hrp_p : rpPtr = h_mem.repr)
    (htm_p : tmPtr = h_mem.tarjan_mark) (htr_p : trPtr = h_mem.tarjan_reach)
    {v8 : List (BitVec 8)} {fl rp tm tr : List (BitVec 32)} {Rb : Mem 64 → Prop} {m : Mem 64}
    {vb : BitVec 64} {lit hsz mask : BitVec 32} {J : Cont [i32]}
    {mv cv : Nat}
    (hmv_lt : h_mem.max_vars.toNat < 2 * dimacsBound)
    (hcv_eq : cv = h_mem.cur_vars.toNat) (hmv_eq : mv = h_mem.max_vars.toNat)
    (hcv_le : cv ≤ mv) (hvb_lt : vb.toNat < cv)
    (hfl_l : fl.length = mv) (hrp_l : rp.length = 2 * mv)
    (htm_l : tm.length = 2 * mv) (htr_l : tr.length = 2 * mv)
    (hlt : lit.toNat < 2 * cv) (hhsz_lt : hsz.toNat < 2 * cv)
    (htm_lt : ∀ i < hsz.toNat, (tm[i]?.getD 0#32).toNat < 2 * cv)
    (hm : MainMem hp h_mem v8 fl rp tm tr Rb m)
    (hJ : ∀ hsz' m',
      (hsz'.toNat ≤ hsz.toNat + 1 ∧ ∃ tm' tr',
        tm'.length = 2 * mv ∧ tr'.length = 2 * mv ∧
        (∀ i < hsz'.toNat, (tm'[i]?.getD 0#32).toNat < 2 * cv) ∧
        MainMem hp h_mem v8 fl rp tm' tr' Rb m') →
      J (hsz', ()) m') :
    wp Γ Q X (facPushLitExpr flPtr rpPtr tmPtr trPtr vb lit hsz mask J) m := by
  rw [hfl_p, hrp_p, htm_p, htr_p]
  dsimp only [facPushLitExpr]
  subst hcv_eq; subst hmv_eq
  have hb_vb : vb.toNat < fl.length := by omega
  have hlt_rp : lit.toNat < rp.length := by omega
  have hhsz_tm : hsz.toNat < tm.length := by omega
  have hlt_tr : lit.toNat < tr.length := by omega
  sym =>
    fsteps_nogrp
    · ftactic =>
        apply wp_join_state1 (fun x : BitVec 32 => x)
          (fun hsz' mx => hsz'.toNat ≤ hsz.toNat + 1 ∧ ∃ tm' tr',
            tm'.length = 2 * h_mem.max_vars.toNat ∧
            tr'.length = 2 * h_mem.max_vars.toNat ∧
            (∀ i < hsz'.toNat, (tm'[i]?.getD 0#32).toNat < 2 * h_mem.cur_vars.toNat) ∧
            MainMem hp h_mem v8 fl rp tm' tr' Rb mx)
        · rintro J2 hsz' m' hpkg
          rw [Blocks.get_here, wp_jump]
          exact hJ hsz' m' hpkg
        · intro J2 hJ2
          dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i pk_tm hpk_tm _ _ _ pk_tr hpk_tr _ hm_tr
                obtain ⟨htm', htr', htm_le⟩ :=
                  fac_heap_push_lists hcv_le rfl htm_l htr_l hlt hhsz_lt htm_lt hpk_tm hpk_tr
                refine fac_heapUp_arr hUp (h := h_mem) hmv_lt hcv_le hrp_l htm' htr'
                  (Nat.le_refl _) hhsz_lt htm_le
                  (by simpa only [MainMem, sep_assoc] using hm_tr) ?_
                intro tm' tr' m' htm'' htr'' htm'_le hm'
                have hhsz_n : (hsz + (1 : BitVec 32)).toNat = hsz.toNat + 1 := by
                  have hmv_un := hmv_lt
                  unfold dimacsBound at hmv_un
                  rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine ⟨by rw [hhsz_n]; exact Nat.le_refl _, tm', tr', htm'', htr'',
                        ?_, by simpa only [MainMem, sep_assoc] using hm'⟩
                      intro i hi
                      exact htm'_le i (by rw [hhsz_n] at hi; omega)
            · ftactic =>
                exact ⟨Nat.le_succ _, tm, tr, htm_l, htr_l, htm_lt, hm⟩
    · ftactic =>
        exact ⟨Nat.le_succ _, tm, tr, htm_l, htr_l, htm_lt, hm⟩

private abbrev facTryScanSkel {rs : List Ty}
    (hp initCv rpPtr flPtr valPtr : BitVec 64)
    (lit hsz' : BitVec 32) (J_loop : Cont [i32])
    (e_touch : Tup Cont [[i32]] → Expr Val Cont rs) : Expr Val Cont rs :=
  cLet (OpCode.lshr i32) (Arg.var lit, Arg.imm 1, PUnit.unit) fun p =>
  Expr.group (sig := [[i32]]) (fun Js_2 => Blocks.cons (fun (p_1 : Tup Val [i32]) =>
    cLet (OpCode.zext 32 64) (Arg.var p.fst, PUnit.unit) fun p_2 =>
    cLet (OpCode.mul i64) (Arg.var p_2.fst, Arg.imm 4, PUnit.unit) fun p_3 =>
    cLet (OpCode.add i64) (Arg.var flPtr, Arg.var p_3.fst, PUnit.unit) fun p_4 =>
    cLd i32 (Arg.var p_4.fst) fun ld =>
    cLet (OpCode.and i32) (Arg.var ld, Arg.imm 1, PUnit.unit) fun p_5 =>
    cLet (OpCode.cmp CmpOp.eq i32) (Arg.var p_5.fst, Arg.imm 0, PUnit.unit) fun p_6 =>
    Expr.jnz (Arg.var p_6.fst)
      (Expr.jump J_loop (Arg.var hsz', PUnit.unit))
      (cLet (OpCode.zext 32 64) (Arg.var p.fst, PUnit.unit) fun p_7 =>
       cLet (OpCode.mul i64) (Arg.var p_7.fst, Arg.imm 4, PUnit.unit) fun p_8 =>
       cLet (OpCode.add i64) (Arg.var flPtr, Arg.var p_8.fst, PUnit.unit) fun p_9 =>
       cLd i32 (Arg.var p_9.fst) fun ld =>
       cLet (OpCode.and i32) (Arg.var ld, Arg.var p_1.fst, PUnit.unit) fun p_10 =>
       cLet (OpCode.cmp CmpOp.eq i32) (Arg.var p_10.fst, Arg.imm 0, PUnit.unit) fun p_11 =>
       Expr.jnz (Arg.var p_11.fst)
         (Expr.jump J_loop (Arg.var hsz', PUnit.unit))
         (cLet (OpCode.zext 32 64) (Arg.var lit, PUnit.unit) fun p_12 =>
          cLet (OpCode.add i64) (Arg.var valPtr, Arg.var p_12.fst, PUnit.unit) fun p_13 =>
          cLd (Ty.bits 8) (Arg.var p_13.fst) fun ld =>
          cLet (OpCode.trunc 32 8) (Arg.imm (t := i32) 0, PUnit.unit) fun p_14 =>
          cLet (OpCode.sext 8 32) (Arg.var ld, PUnit.unit) fun p_15 =>
          cLet (OpCode.sext 8 32) (Arg.var p_14.fst, PUnit.unit) fun p_16 =>
          cLet (OpCode.cmp CmpOp.ne i32) (Arg.var p_15.fst, Arg.var p_16.fst, PUnit.unit)
            fun p_17 =>
          Expr.jnz (Arg.var p_17.fst)
            (Expr.jump J_loop (Arg.var hsz', PUnit.unit))
            (cLet (OpCode.zext 32 64) (Arg.var p.fst, PUnit.unit) fun p_18 =>
             cLet (OpCode.mul i64) (Arg.var p_18.fst, Arg.imm 4, PUnit.unit) fun p_19 =>
             cLet (OpCode.add i64) (Arg.var flPtr, Arg.var p_19.fst, PUnit.unit) fun p_20 =>
             cLet (OpCode.zext 32 64) (Arg.var p.fst, PUnit.unit) fun p_21 =>
             cLet (OpCode.mul i64) (Arg.var p_21.fst, Arg.imm 4, PUnit.unit) fun p_22 =>
             cLet (OpCode.add i64) (Arg.var flPtr, Arg.var p_22.fst, PUnit.unit) fun p_23 =>
             cLd i32 (Arg.var p_23.fst) fun ld =>
             cLet (OpCode.not i32) (Arg.var p_1.fst, PUnit.unit) fun p_24 =>
             cLet (OpCode.and i32) (Arg.var ld, Arg.var p_24.fst, PUnit.unit) fun p_25 =>
             cSt i32 (Arg.var p_25.fst) (Arg.var p_20.fst)
             (cLet (OpCode.zext 32 64) (Arg.var lit, PUnit.unit) fun p_26 =>
              cLet (OpCode.mul i64) (Arg.var p_26.fst, Arg.imm 4, PUnit.unit) fun p_27 =>
              cLet (OpCode.add i64) (Arg.var rpPtr, Arg.var p_27.fst, PUnit.unit) fun p_28 =>
              cLd i32 (Arg.var p_28.fst) fun ld =>
              cLet (OpCode.cmp CmpOp.ule i32) (Arg.var ld, Arg.imm 1, PUnit.unit) fun p_29 =>
              Expr.jnz (Arg.var p_29.fst)
                (Expr.jump J_loop (Arg.var hsz', PUnit.unit))
                (Expr.group (sig := [[i32]]) (fun Js_3 => Blocks.cons
                  (fun (p_30 : Tup Val [i32]) =>
                    Expr.jump J_loop (Arg.var p_30.fst, PUnit.unit))
                  Blocks.nil) fun Js_3 =>
                 Expr.call (as := [i64, i32, i64]) (bs := [Ty.bool])
                   "kissat_factor_try_literal"
                   (Arg.var hp, Arg.var lit, Arg.var initCv, PUnit.unit) fun p_31 =>
                 Expr.jnz (Arg.var p_31.fst)
                   (e_touch Js_3)
                   (Expr.jump Js_3.fst (Arg.var hsz', PUnit.unit))))))))
    Blocks.nil) fun Js_2 =>
  cLet (OpCode.and i32) (Arg.var lit, Arg.imm 1, PUnit.unit) fun p_32 =>
  cLet (OpCode.cmp CmpOp.ne i32) (Arg.var p_32.fst, Arg.imm 0, PUnit.unit) fun p_33 =>
  Expr.jnz (Arg.var p_33.fst)
    (Expr.jump Js_2.fst (Arg.imm (t := i32) 64, PUnit.unit))
    (Expr.jump Js_2.fst (Arg.imm (t := i32) 32, PUnit.unit))

private abbrev facTryScanExpr {rs : List Ty}
    (hp initCv tmPtr trPtr rpPtr flPtr valPtr : BitVec 64)
    (lit hsz' : BitVec 32) (J_loop : Cont [i32]) : Expr Val Cont rs :=
  facTryScanSkel hp initCv rpPtr flPtr valPtr lit hsz' J_loop
    (fun Js_3 => facTouchScanExpr hp tmPtr trPtr rpPtr hsz' Js_3.fst)

private theorem fac_try_scan_eq {rs : List Ty}
    {hp initCv tmPtr trPtr rpPtr flPtr valPtr : BitVec 64}
    {lit hsz' : BitVec 32} {J_loop : Cont [i32]}
    {e_touch : Tup Cont [[i32]] → Expr Val Cont rs}
    (he : ∀ Js_3, e_touch Js_3 = facTouchScanExpr hp tmPtr trPtr rpPtr hsz' Js_3.fst) :
    facTryScanSkel hp initCv rpPtr flPtr valPtr lit hsz' J_loop e_touch =
      facTryScanExpr hp initCv tmPtr trPtr rpPtr flPtr valPtr lit hsz' J_loop := by
  rw [show e_touch = fun Js_3 => facTouchScanExpr hp tmPtr trPtr rpPtr hsz' Js_3.fst from
    funext he]

private theorem fac_try_scan_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec)
    (hTry : Γ.Has "kissat_factor_try_literal" factorTryLiteralSpec)
    (hUpd : Γ.Has "kissat_factor_update_literal" factorUpdateLiteralSpec)
    {F0 : CNF Nat} {F_m : List (List Nat)}
    {h h_m : FullHdr} {vs vs_m : ArrVals} {R : Mem 64 → Prop}
    {hp initCv tmPtr trPtr rpPtr flPtr valPtr : BitVec 64}
    {lit hsz' : BitVec 32} {J_loop : Cont [i32]} {m : Mem 64}
    (htm_p : tmPtr = h_m.tarjan_mark) (htr_p : trPtr = h_m.tarjan_reach)
    (hrp_p : rpPtr = h_m.repr) (hfl_p : flPtr = h_m.flags) (hval_p : valPtr = h_m.values)
    (hb_m : FactorHdrBounds h_m) (hlen_m : ArrLensOk h_m factorAllArrs vs_m)
    (hw_m : FactorWitnessInv F0 F_m h_m vs_m)
    (hnod_m : ArenaVarsNodup h_m.arena_len.toNat vs_m.arena)
    (hmrk_m : MrkZero h_m vs_m) (hlm_m : LmZero h_m vs_m) (hdm_m : h_m.dense_mode ≠ 0#64)
    (h_cv_le : h.cur_vars.toNat ≤ h_m.cur_vars.toNat)
    (h_al_le : h.arena_len.toNat ≤ h_m.arena_len.toNat)
    (h_refs : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      r ∈ arenaClauseRefs vs_m.arena h_m.arena_len.toNat)
    (h_te_le : h.trail_end.toNat ≤ h_m.trail_end.toNat)
    (h_gu23 : vs_m.glue_used[23]? = vs.glue_used[23]?)
    (hlw0_m : h_m.cur_level = 0#64)
    (h_is_all : h_m = factorAllHdr h h_m.cur_vars h_m.arena_len h_m.arena_garbage h_m.wlen
      h_m.wusable h_m.trail_end h_m.unassigned h_m.unflushed h_m.num_irred h_m.num_binary
      h_m.heap_len h_m.q_first h_m.q_last h_m.inconsistent h_m.oom h_m.bva_cnt h_m.q_cur_stamp
      h_m.q_search_idx h_m.q_search_stamp h_m.ant_sz h_m.res_sz)
    (hlit_lt : lit.toNat < 2 * h_m.cur_vars.toNat)
    (hhsz_le : hsz'.toNat ≤ 2 * h_m.cur_vars.toNat)
    (htm_lt : ∀ i < hsz'.toNat, (vs_m.tarjan_mark[i]?.getD 0#32).toNat < 2 * h_m.cur_vars.toNat)
    (hm : (Eq (h_m.At hp) ⋆ ArrSet h_m factorAllArrs vs_m ⋆ R) m)
    (hJ : ∀ (st' : Nat × BitVec 32) (m' : Mem 64),
      factorMainMeasure h.max_vars.toNat st'.1 st'.2.toNat <
        factorMainMeasure h.max_vars.toNat h_m.cur_vars.toNat (hsz'.toNat + 1) →
      MainLoopInv F0 h vs hp R st' m' → J_loop (st'.2, PUnit.unit) m') :
    wp Γ Q X
      (facTryScanExpr hp initCv tmPtr trPtr rpPtr flPtr valPtr lit hsz' J_loop) m := by
  dsimp only [facTryScanExpr, cLet, cLd, cSt]
  have hmv_lt := hb_m.max_vars_lt
  unfold dimacsBound at hmv_lt
  have hcv_mv := hb_m.cur_vars_le
  have hcfg := factorAllHdr_cfgEq h h_m.cur_vars h_m.arena_len h_m.arena_garbage h_m.wlen
    h_m.wusable h_m.trail_end h_m.unassigned h_m.unflushed h_m.num_irred h_m.num_binary
    h_m.heap_len h_m.q_first h_m.q_last h_m.inconsistent h_m.oom h_m.bva_cnt h_m.q_cur_stamp
    h_m.q_search_idx h_m.q_search_stamp h_m.ant_sz h_m.res_sz
  rw [← h_is_all] at hcfg
  have hmv_eq : h.max_vars = h_m.max_vars := by rw [h_is_all]; rfl
  have hu_div : (lit >>> 1#32).toNat = lit.toNat / 2 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hfl_l : vs_m.flags.length = h_m.max_vars.toNat := hlen_m .flags (by decide)
  have hval_l : vs_m.values.length = 2 * h_m.max_vars.toNat := hlen_m .values (by decide)
  have hrp_l : vs_m.repr.length = 2 * h_m.max_vars.toNat := hlen_m .repr (by decide)
  have hu_fl : (BitVec.setWidth 64 (lit >>> 1#32)).toNat < vs_m.flags.length := by
    rw [BitVec.toNat_setWidth, hu_div, Nat.mod_eq_of_lt (by omega)]; omega
  have hlit_val : (BitVec.setWidth 64 lit).toNat < vs_m.values.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; omega
  have hlit_rp : (BitVec.setWidth 64 lit).toNat < vs_m.repr.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; omega
  have hlt_step : factorMainMeasure h.max_vars.toNat h_m.cur_vars.toNat hsz'.toNat <
      factorMainMeasure h.max_vars.toNat h_m.cur_vars.toNat (hsz'.toNat + 1) :=
    factorMainMeasure_lt_of_hsz (Nat.lt_succ_self _)
  have hml_m : MainLoopInv F0 h vs hp R (h_m.cur_vars.toNat, hsz') m :=
    ⟨F_m, h_m, vs_m, rfl, hb_m, hlen_m, hw_m, hnod_m, hmrk_m, hlm_m, hdm_m, h_cv_le,
      h_al_le, h_refs, h_te_le, h_gu23, hlw0_m, h_is_all, hhsz_le, htm_lt, hm⟩
  sym =>
    fsteps_nogrp
    · ftactic =>
        apply wp_join_state1 (fun mask : BitVec 32 => mask) (fun _ mx => mx = m)
        · rintro Js_2 mask mx hmx_eq
          rw [hmx_eq, Blocks.get_here]; dsimp only
          have hmf := arrSet_carve_sep facFilterArrs_sub factorAllArrs_nodup
            facFilterArrs_nodup hm
          generalize hRf : ArrSet h_m (factorAllArrs.filter fun x =>
            decide ¬x ∈ facFilterArrs) vs_m ⋆ R = Rf
          have hmf' : (Eq (h_m.At hp) ⋆ array (t := Ty.bits 8) h_m.values vs_m.values ⋆
              array (t := i32) h_m.flags vs_m.flags ⋆
              array (t := i32) h_m.repr vs_m.repr ⋆ Rf) m := by
            rw [← hRf]
            simpa only [facFilterArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map, sep_emp,
              sep_assoc] using hmf
          clear hmf
          sym =>
            fsteps_nogrp
            · ftactic => exact hJ (h_m.cur_vars.toNat, hsz') m hlt_step hml_m
            · ftactic => exact hJ (h_m.cur_vars.toNat, hsz') m hlt_step hml_m
            · ftactic => exact hJ (h_m.cur_vars.toNat, hsz') m hlt_step hml_m
            all_goals
              (ftactic =>
                rename_i mf pk_fl hpk_fl hpk_len hmf_out
                have hfl_len : pk_fl.length = h_m.max_vars.toNat := by
                  rw [hpk_fl]; simp [hfl_l]
                let vs_f := vs_m.set .flags pk_fl
                have hlen_f : ArrLensOk h_m factorAllArrs vs_f :=
                  fac_arrLensOk_congr (FullHdr.CfgEq.refl h_m) hlen_m fun a ha => by
                    cases a <;> first | rfl | exact hpk_len
                have hm_f : (Eq (h_m.At hp) ⋆ ArrSet h_m factorAllArrs vs_f ⋆ R) mf := by
                  have h1 : (Eq (h_m.At hp) ⋆ ArrSet h_m facFilterArrs vs_f ⋆ Rf) mf := by
                    simpa only [facFilterArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map, sep_emp,
                      sep_assoc, vs_f, FullHdr.At] using hmf_out
                  rw [← hRf] at h1
                  have h2 := arrSet_uncarve_sep facFilterArrs_sub factorAllArrs_nodup
                    facFilterArrs_nodup (FullHdr.CfgEq.refl h_m)
                    (fun a ha hna => facSetFlags_out a ha hna)
                    (by simpa only [sep_assoc] using h1)
                  simpa only [sep_assoc] using h2
                have hw_f : FactorWitnessInv F0 F_m h_m vs_f :=
                  fac_witnessInv_arrs hw_m rfl rfl rfl rfl rfl rfl rfl rfl
                have hnod_f : ArenaVarsNodup h_m.arena_len.toNat vs_f.arena := hnod_m
                have hmrk_f : MrkZero h_m vs_f := hmrk_m
                have hlm_f : LmZero h_m vs_f := hlm_m
                first
                | exact hJ (h_m.cur_vars.toNat, hsz') mf hlt_step
                    ⟨F_m, h_m, vs_f, rfl, hb_m, hlen_f, hw_f, hnod_f, hmrk_f, hlm_f, hdm_m,
                      h_cv_le, h_al_le, h_refs, h_te_le, h_gu23, hlw0_m, h_is_all, hhsz_le, htm_lt,
                      hm_f⟩
                | (clear hmf' hmf_out hRf Rf
                   apply wp_join_state1 (fun x : BitVec 32 => x)
                     (fun hsz3 mx => ∃ cv3 : Nat,
                       factorMainMeasure h.max_vars.toNat cv3 hsz3.toNat <
                         factorMainMeasure h.max_vars.toNat h_m.cur_vars.toNat (hsz'.toNat + 1) ∧
                       MainLoopInv F0 h vs hp R (cv3, hsz3) mx)
                   · rintro Js_3 hsz3 m3 ⟨cv3, hlt3, hml3⟩
                     rw [Blocks.get_here, wp_jump]
                     exact hJ (cv3, hsz3) m3 hlt3 hml3
                   · intro Js_3 hJs_3
                     dsimp only
                     have hm_try := arrSet_carve_sep factorTryLitArrs_sub_all factorAllArrs_nodup
                       factorTryLitArrs_nodup hm_f
                     have hlen_try : ArrLensOk h_m factorTryLitArrs vs_f :=
                       arrLensOk_mono factorTryLitArrs_sub_all hlen_f
                     refine wp_call_of_spec _ _ (hTry (hp, lit, initCv, ()) mf _ _
                       ⟨F0, F_m, h_m, vs_f, _, hb_m, hlen_try, hw_f, hnod_f, hmrk_f, hlm_f,
                         hdm_m, hlit_lt, by simpa only [sep_assoc] using hm_try, ?_⟩)
                     intro ok cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom'
                       bva' asz' rsz' vs_sub m_t h_t hb_t hlen_sub hw_ex hnod_t hmrk_t hlm_t
                       hdm_t ht_cv_le ht_al_le ht_refs ht_te_le ht_gu23 hok_bva hm_t
                     obtain ⟨F_t, hw_t⟩ := hw_ex
                     let vs_t := facSetTryLit vs_sub vs_f
                     have hcfg_mt : h_m.CfgEq h_t := factorTryLitHdr_cfgEq h_m cv' al' ag' wl' wu'
                       te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva' asz' rsz'
                     have hlen_t := facSetTryLit_arrLensOk hcfg_mt hlen_sub hlen_f
                     have hm_t_rw : (Eq (h_t.At hp) ⋆ ArrSet h_t factorTryLitArrs vs_t ⋆
                         (ArrSet h_m (factorAllArrs.filter fun x =>
                           decide ¬x ∈ factorTryLitArrs) vs_f ⋆ R)) m_t := by
                       rw [ArrSet.congr_vals (h := h_t) (as := factorTryLitArrs)
                         (vs := vs_sub) (vs' := vs_t)
                         (fun a ha => by
                           cases a <;> first | rfl | exact absurd ha (by decide))]
                       simpa only [sep_assoc, FullHdr.At] using hm_t
                     have hm_t_all := arrSet_uncarve_sep factorTryLitArrs_sub_all
                       factorAllArrs_nodup factorTryLitArrs_nodup hcfg_mt
                       (fun a ha hna => facSetTryLit_out a ha hna) hm_t_rw
                     have hm_t_all' : (Eq (h_t.At hp) ⋆ ArrSet h_t factorAllArrs vs_t ⋆ R) m_t := by
                       simpa only [sep_assoc] using hm_t_all
                     have h_t_all := fac_tryLitHdr_of_allHdr h h_m h_is_all cv' al' ag' wl' wu' te'
                       unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva' asz' rsz'
                     have hw_t' : FactorWitnessInv F0 F_t h_t vs_t :=
                       fac_witnessInv_arrs hw_t rfl rfl rfl rfl rfl rfl rfl rfl
                     have hnod_t' : ArenaVarsNodup h_t.arena_len.toNat vs_t.arena := hnod_t
                     have hmrk_t' : MrkZero h_t vs_t := hmrk_t
                     have hlm_t' : LmZero h_t vs_t := hlm_t
                     have htm_lt_t : ∀ i < hsz'.toNat,
                         (vs_t.tarjan_mark[i]?.getD 0#32).toNat < 2 * h_t.cur_vars.toNat := by
                       intro i hi
                       have := htm_lt i hi
                       change (vs_m.tarjan_mark[i]?.getD 0#32).toNat < 2 * h_t.cur_vars.toNat
                       omega
                     have h_refs_t := fac_arenaClauseRefs_mono_trans h_refs ht_refs
                     have hmv_m : h_m.max_vars = h.max_vars := by rw [h_is_all]; rfl
                     have hmv_t : h_t.max_vars = h_m.max_vars := by
                       dsimp only [h_t, factorTryLitHdr]; rfl
                     have hmv_eq : h_t.max_vars.toNat = h.max_vars.toNat :=
                       congrArg BitVec.toNat (hmv_t.trans hmv_m)
                     have htm_mt : h_m.tarjan_mark = h_t.tarjan_mark := by
                       dsimp only [h_t, factorTryLitHdr]; rfl
                     have htr_mt : h_m.tarjan_reach = h_t.tarjan_reach := by
                       dsimp only [h_t, factorTryLitHdr]; rfl
                     have hrp_mt : h_m.repr = h_t.repr := by
                       dsimp only [h_t, factorTryLitHdr]; rfl
                     have hgu23_t : vs_t.glue_used[23]? = vs.glue_used[23]? :=
                       ht_gu23.trans h_gu23
                     cases ok with
                     | false =>
                       apply wp_jnz_false rfl
                       rw [wp_jump]
                       have hlt_ok : factorMainMeasure h.max_vars.toNat h_t.cur_vars.toNat
                           hsz'.toNat <
                           factorMainMeasure h.max_vars.toNat h_m.cur_vars.toNat
                             (hsz'.toNat + 1) := by
                         by_cases hlt : h_m.cur_vars.toNat < h_t.cur_vars.toNat
                         · have hcv_mv_t := hb_t.cur_vars_le
                           exact factorMainMeasure_lt_of_cv hlt (by omega) (by omega)
                         · have hcv_eq : h_t.cur_vars.toNat = h_m.cur_vars.toNat := by omega
                           rw [hcv_eq]
                           exact factorMainMeasure_lt_of_hsz (Nat.lt_succ_self _)
                       exact hJs_3 hsz' m_t ⟨h_t.cur_vars.toNat, hlt_ok,
                         F_t, h_t, vs_t, rfl, hb_t, hlen_t, hw_t', hnod_t', hmrk_t', hlm_t',
                         hdm_t, by omega, by omega, h_refs_t, by omega, hgu23_t,
                         hw_t'.cur_level_zero, h_t_all, by dsimp only; omega, htm_lt_t, hm_t_all'⟩
                     | true =>
                       obtain ⟨hcv_strict, bk, hbva⟩ := hok_bva rfl
                       apply wp_jnz_true rfl
                       exact fac_touch_scan_wp hCap hUpd
                         (htm_p.trans htm_mt) (htr_p.trans htr_mt) (hrp_p.trans hrp_mt)
                         hb_t hlen_t hw_t' hlm_t' (by omega) htm_lt_t hbva hm_t_all'
                         (fun hsz'' vs'' m'' hhsz''_le hlen'' hlm'' hout'' hwv'' htm'' hm'' =>
                           have hlt_t : factorMainMeasure h.max_vars.toNat h_t.cur_vars.toNat
                               hsz''.toNat <
                               factorMainMeasure h.max_vars.toNat h_m.cur_vars.toNat
                                 (hsz'.toNat + 1) := by
                             have hcv_mv_t := hb_t.cur_vars_le
                             exact factorMainMeasure_lt_of_cv hcv_strict (by omega) (by omega)
                           have h_out : ∀ a, a ∉ facUpdLoopArrs → a ≠ .lit_mark →
                               a ∈ factorAllArrs → vs''.get a = vs_t.get a :=
                             fun a hna hnl ha => hout'' a ha hna hnl
                           have hw'' : FactorWitnessInv F0 F_t h_t vs'' :=
                             fac_witnessInv_arrs hw_t'
                               (h_out .arena (by decide) (by decide) (by decide))
                               (h_out .values (by decide) (by decide) (by decide))
                               (h_out .trail (by decide) (by decide) (by decide))
                               (h_out .level (by decide) (by decide) (by decide))
                               (h_out .trail_pos (by decide) (by decide) (by decide))
                               (h_out .reason (by decide) (by decide) (by decide))
                               hwv''
                               (h_out .watch_stk (by decide) (by decide) (by decide))
                           have hnod'' : ArenaVarsNodup h_t.arena_len.toNat vs''.arena := by
                             rw [show vs''.arena = vs''.get .arena from rfl,
                               h_out .arena (by decide) (by decide) (by decide)]
                             exact hnod_t'
                           have hmrk'' : MrkZero h_t vs'' := by
                             intro v hv
                             rw [show vs''.mark = vs''.get .mark from rfl,
                               h_out .mark (by decide) (by decide) (by decide)]
                             exact hmrk_t' v hv
                           have h_refs'' : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
                               r ∈ arenaClauseRefs vs''.arena h_t.arena_len.toNat := by
                             rw [show vs''.arena = vs''.get .arena from rfl,
                               h_out .arena (by decide) (by decide) (by decide)]
                             exact h_refs_t
                           have hgu23'' : vs''.glue_used[23]? = vs.glue_used[23]? := by
                             change (vs''.get .glue_used)[23]? = vs.glue_used[23]?
                             rw [h_out .glue_used (by decide) (by decide) (by decide)]
                             exact hgu23_t
                           hJs_3 hsz'' m'' ⟨h_t.cur_vars.toNat, hlt_t,
                             F_t, h_t, vs'', rfl, hb_t, hlen'', hw'', hnod'', hmrk'', hlm'',
                             hdm_t, by omega, by omega, h_refs'', by omega, hgu23'',
                             hw''.cur_level_zero, h_t_all, hhsz''_le, htm'', hm''⟩)))
        · intro Js_2 hJs_2
          dsimp only
          sym =>
            fsteps_nogrp
            · ftactic => rfl
            · ftactic => rfl

private abbrev facPopStepSkel {rs : List Ty}
    (tmPtr trPtr rpPtr : BitVec 64)
    (hsz' : BitVec 32) (e_try : Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.group (sig := [[]]) (fun Js_1 => Blocks.cons (fun (_ : Tup Val []) =>
    e_try)
    Blocks.nil) fun Js_1 =>
  cLet (OpCode.cmp CmpOp.ugt i32) (Arg.var hsz', Arg.imm 0, PUnit.unit) fun pc =>
  Expr.jnz (Arg.var pc.fst)
    (cLet (OpCode.sext 32 64) (Arg.imm (t := i32) 0, PUnit.unit) fun p0 =>
     cLet (OpCode.mul i64) (Arg.var p0.fst, Arg.imm 4, PUnit.unit) fun p1 =>
     cLet (OpCode.add i64) (Arg.var tmPtr, Arg.var p1.fst, PUnit.unit) fun p2 =>
     cLet (OpCode.zext 32 64) (Arg.var hsz', PUnit.unit) fun p3 =>
     cLet (OpCode.mul i64) (Arg.var p3.fst, Arg.imm 4, PUnit.unit) fun p4 =>
     cLet (OpCode.add i64) (Arg.var tmPtr, Arg.var p4.fst, PUnit.unit) fun p5 =>
     cLd i32 (Arg.var p5.fst) fun ld =>
     cSt i32 (Arg.var ld) (Arg.var p2.fst)
     (cLet (OpCode.sext 32 64) (Arg.imm (t := i32) 0, PUnit.unit) fun p6 =>
      cLet (OpCode.mul i64) (Arg.var p6.fst, Arg.imm 4, PUnit.unit) fun p7 =>
      cLet (OpCode.add i64) (Arg.var tmPtr, Arg.var p7.fst, PUnit.unit) fun p8 =>
      cLd i32 (Arg.var p8.fst) fun ld1 =>
      cLet (OpCode.zext 32 64) (Arg.var ld1, PUnit.unit) fun p9 =>
      cLet (OpCode.mul i64) (Arg.var p9.fst, Arg.imm 4, PUnit.unit) fun p10 =>
      cLet (OpCode.add i64) (Arg.var trPtr, Arg.var p10.fst, PUnit.unit) fun p11 =>
      cSt i32 (Arg.imm (t := i32) 0) (Arg.var p11.fst)
      (Expr.call (as := [i64, i64, i64, i32, i32]) (bs := [])
         "kissat_factor_heap_down"
         (Arg.var tmPtr, Arg.var trPtr, Arg.var rpPtr, Arg.imm (t := i32) 0,
           Arg.var hsz', PUnit.unit) fun _ =>
       Expr.jump Js_1.fst PUnit.unit)))
    (Expr.jump Js_1.fst PUnit.unit)

private def facPopStepExpr {rs : List Ty}
    (hp initCv tmPtr trPtr rpPtr flPtr valPtr : BitVec 64)
    (lit hsz' : BitVec 32) (J_loop : Cont [i32]) : Expr Val Cont rs :=
  facPopStepSkel tmPtr trPtr rpPtr hsz'
    (facTryScanExpr hp initCv tmPtr trPtr rpPtr flPtr valPtr lit hsz' J_loop)

private theorem fac_pop_step_eq {rs : List Ty}
    {hp initCv tmPtr trPtr rpPtr flPtr valPtr : BitVec 64}
    {lit hsz' : BitVec 32} {J_loop : Cont [i32]}
    {e_try : Expr Val Cont rs}
    (he : e_try = facTryScanExpr hp initCv tmPtr trPtr rpPtr flPtr valPtr lit hsz' J_loop) :
    facPopStepSkel tmPtr trPtr rpPtr hsz' e_try =
      facPopStepExpr hp initCv tmPtr trPtr rpPtr flPtr valPtr lit hsz' J_loop := by
  rw [he]; rfl

private theorem fac_pop_step_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec)
    (hDown : Γ.Has "kissat_factor_heap_down" factorHeapDownSpec)
    (hTry : Γ.Has "kissat_factor_try_literal" factorTryLiteralSpec)
    (hUpd : Γ.Has "kissat_factor_update_literal" factorUpdateLiteralSpec)
    {F0 : CNF Nat} {F_m : List (List Nat)}
    {h h_m : FullHdr} {vs vs_m : ArrVals} {R : Mem 64 → Prop}
    {hp initCv tmPtr trPtr rpPtr flPtr valPtr : BitVec 64}
    {lit hsz' : BitVec 32} {J_loop : Cont [i32]} {m : Mem 64}
    (htm_p : tmPtr = h_m.tarjan_mark) (htr_p : trPtr = h_m.tarjan_reach)
    (hrp_p : rpPtr = h_m.repr) (hfl_p : flPtr = h_m.flags) (hval_p : valPtr = h_m.values)
    (hb_m : FactorHdrBounds h_m) (hlen_m : ArrLensOk h_m factorAllArrs vs_m)
    (hw_m : FactorWitnessInv F0 F_m h_m vs_m)
    (hnod_m : ArenaVarsNodup h_m.arena_len.toNat vs_m.arena)
    (hmrk_m : MrkZero h_m vs_m) (hlm_m : LmZero h_m vs_m) (hdm_m : h_m.dense_mode ≠ 0#64)
    (h_cv_le : h.cur_vars.toNat ≤ h_m.cur_vars.toNat)
    (h_al_le : h.arena_len.toNat ≤ h_m.arena_len.toNat)
    (h_refs : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      r ∈ arenaClauseRefs vs_m.arena h_m.arena_len.toNat)
    (h_te_le : h.trail_end.toNat ≤ h_m.trail_end.toNat)
    (h_gu23 : vs_m.glue_used[23]? = vs.glue_used[23]?)
    (hlw0_m : h_m.cur_level = 0#64)
    (h_is_all : h_m = factorAllHdr h h_m.cur_vars h_m.arena_len h_m.arena_garbage h_m.wlen
      h_m.wusable h_m.trail_end h_m.unassigned h_m.unflushed h_m.num_irred h_m.num_binary
      h_m.heap_len h_m.q_first h_m.q_last h_m.inconsistent h_m.oom h_m.bva_cnt h_m.q_cur_stamp
      h_m.q_search_idx h_m.q_search_stamp h_m.ant_sz h_m.res_sz)
    (hlit_lt : lit.toNat < 2 * h_m.cur_vars.toNat)
    (hhsz_lt : hsz'.toNat < 2 * h_m.cur_vars.toNat)
    (htm_lt : ∀ i < hsz'.toNat + 1, (vs_m.tarjan_mark[i]?.getD 0#32).toNat < 2 * h_m.cur_vars.toNat)
    (hm : (Eq (h_m.At hp) ⋆ ArrSet h_m factorAllArrs vs_m ⋆ R) m)
    (hJ : ∀ (st' : Nat × BitVec 32) (m' : Mem 64),
      factorMainMeasure h.max_vars.toNat st'.1 st'.2.toNat <
        factorMainMeasure h.max_vars.toNat h_m.cur_vars.toNat (hsz'.toNat + 1) →
      MainLoopInv F0 h vs hp R st' m' → J_loop (st'.2, PUnit.unit) m') :
    wp Γ Q X
      (facPopStepExpr hp initCv tmPtr trPtr rpPtr flPtr valPtr lit hsz' J_loop) m := by
  unfold facPopStepExpr
  dsimp only [facPopStepSkel, cLet, cLd, cSt]
  have hmv_lt := hb_m.max_vars_lt
  unfold dimacsBound at hmv_lt
  have hcv_mv := hb_m.cur_vars_le
  have hfl_l : vs_m.flags.length = h_m.max_vars.toNat := hlen_m .flags (by decide)
  have htm_l : vs_m.tarjan_mark.length = 2 * h_m.max_vars.toNat := hlen_m .tarjan_mark (by decide)
  have htr_l : vs_m.tarjan_reach.length = 2 * h_m.max_vars.toNat := hlen_m .tarjan_reach (by decide)
  have hrp_l : vs_m.repr.length = 2 * h_m.max_vars.toNat := hlen_m .repr (by decide)
  apply wp_join_state (α := PUnit) (fun x => x)
    (fun _ mx => ∃ vs_1 : ArrVals,
      ArrLensOk h_m factorAllArrs vs_1 ∧
      FactorWitnessInv F0 F_m h_m vs_1 ∧
      ArenaVarsNodup h_m.arena_len.toNat vs_1.arena ∧
      MrkZero h_m vs_1 ∧ LmZero h_m vs_1 ∧
      (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
        r ∈ arenaClauseRefs vs_1.arena h_m.arena_len.toNat) ∧
      vs_1.glue_used[23]? = vs.glue_used[23]? ∧
      (∀ i < hsz'.toNat, (vs_1.tarjan_mark[i]?.getD 0#32).toNat < 2 * h_m.cur_vars.toNat) ∧
      (Eq (h_m.At hp) ⋆ ArrSet h_m factorAllArrs vs_1 ⋆ R) mx)
  · rintro Js_1 ⟨⟩ mx ⟨vs_1, hlen_1, hw_1, hnod_1, hmrk_1, hlm_1, h_refs_1, h_gu23_1, htm_1, hm_1⟩
    rw [Blocks.get_here]
    exact fac_try_scan_wp hCap hTry hUpd htm_p htr_p hrp_p hfl_p hval_p hb_m hlen_1 hw_1
      hnod_1 hmrk_1 hlm_1 hdm_m h_cv_le h_al_le h_refs_1 h_te_le h_gu23_1 hlw0_m h_is_all
      hlit_lt (by omega) htm_1 hm_1 hJ
  · intro Js_1 hJs_1
    dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hhsz_pos : 0 < hsz'.toNat := ‹0 < hsz'.toNat›
          have hm_c := arrSet_carve_sep facMainArrs_sub factorAllArrs_nodup facMainArrs_nodup hm
          generalize hRm : ArrSet h_m (factorAllArrs.filter fun x =>
            decide ¬x ∈ facMainArrs) vs_m ⋆ R = Rm
          have hm_c' : MainMem hp h_m vs_m.values vs_m.flags vs_m.repr
              vs_m.tarjan_mark vs_m.tarjan_reach Rm m := by
            rw [← hRm]
            simpa only [MainMem, facMainArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map, sep_emp,
              sep_assoc] using hm_c
          clear hm_c
          dsimp only [MainMem] at hm_c'
          have h0_tm : (0 : BitVec 64).toNat < vs_m.tarjan_mark.length := by
            change 0 < vs_m.tarjan_mark.length; omega
          have hsz_tm : (BitVec.setWidth 64 hsz').toNat < vs_m.tarjan_mark.length := by
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; omega
          sym =>
            fsteps_nogrp
            · tactic =>
                rename_i pk_tm hpk_tm _ _
                have hpk_tm0 : pk_tm[0]?.getD 0#32 = vs_m.tarjan_mark[hsz'.toNat] := by
                  rw [hpk_tm]
                  exact list_getElem_set_self' vs_m.tarjan_mark
                    (by omega : 0 < vs_m.tarjan_mark.length) vs_m.tarjan_mark[hsz'.toNat] 0#32
                have hlast_lt : (vs_m.tarjan_mark[hsz'.toNat]).toNat < 2 * h_m.cur_vars.toNat := by
                  have hlt := htm_lt hsz'.toNat (by omega)
                  simpa [List.getElem?_eq_getElem (by omega : hsz'.toNat < vs_m.tarjan_mark.length)]
                    using hlt
                have hpk_len : pk_tm.length = 2 * h_m.max_vars.toNat := by
                  rw [hpk_tm]; simp [htm_l]
                have hpk0_lt : 0 < pk_tm.length := by omega
                have hpk0_tr : (BitVec.setWidth 64 pk_tm[0]).toNat < vs_m.tarjan_reach.length := by
                  have : pk_tm[0] = pk_tm[0]?.getD 0#32 := by
                    simp [List.getElem?_eq_getElem hpk0_lt]
                  rw [BitVec.toNat_setWidth, this, hpk_tm0, Nat.mod_eq_of_lt (by omega)]; omega
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rename_i pk_tr _ hpk_tr hm2
                      have hpk_tr_len : pk_tr.length = 2 * h_m.max_vars.toNat := by
                        rw [hpk_tr]; simp [htr_l]
                      have hpk_lt_n : ∀ i < hsz'.toNat,
                          (pk_tm[i]?.getD 0#32).toNat < 2 * h_m.cur_vars.toNat := by
                        intro i hi
                        rcases Nat.eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
                        · rw [hpk_tm0]
                          have hlt := htm_lt hsz'.toNat (by omega)
                          simpa [List.getElem?_eq_getElem
                            (by omega : hsz'.toNat < vs_m.tarjan_mark.length)] using hlt
                        · rw [hpk_tm, list_getElem_set_ne' _ (by omega)]
                          exact htm_lt i (by omega)
                      rw [htm_p, htr_p, hrp_p]
                      refine fac_heapDown_arr hDown (by unfold dimacsBound; exact hmv_lt) hcv_mv
                        hrp_l hpk_len hpk_tr_len (by omega) hhsz_pos hpk_lt_n
                        (by simpa only [sep_assoc] using hm2) ?_
                      intro tm' tr' m'' htm' htr' htm'' hm''
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            let vs_1 := facSetMain vs_m vs_m.flags tm' tr'
                            have hlen_1 := facSetMain_arrLensOk hlen_m hfl_l htm' htr'
                            have hm_out :
                                (Eq (h_m.At hp) ⋆ ArrSet h_m factorAllArrs vs_1 ⋆ R) m'' := by
                              have h1 :
                                  (Eq (h_m.At hp) ⋆ ArrSet h_m facMainArrs vs_1 ⋆ Rm) m'' := by
                                simpa only [facMainArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map,
                                  sep_emp, sep_assoc, vs_1, FullHdr.At, facSetMain] using hm''
                              rw [← hRm] at h1
                              have h2 := arrSet_uncarve_sep facMainArrs_sub factorAllArrs_nodup
                                facMainArrs_nodup (FullHdr.CfgEq.refl h_m)
                                (fun a ha hna => facSetMain_out a ha hna)
                                (by simpa only [sep_assoc] using h1)
                              simpa only [sep_assoc] using h2
                            have hw_1 : FactorWitnessInv F0 F_m h_m vs_1 :=
                              fac_witnessInv_arrs hw_m rfl rfl rfl rfl rfl rfl rfl rfl
                            exact ⟨vs_1, hlen_1, hw_1, hnod_m, hmrk_m, hlm_m,
                              h_refs, h_gu23, htm'', hm_out⟩
      · ftactic =>
          exact ⟨vs_m, hlen_m, hw_m, hnod_m, hmrk_m, hlm_m, h_refs, h_gu23,
            fun i hi => htm_lt i (by omega), hm⟩

private abbrev facMainLoopSkel
    (hp tmPtr trPtr : BitVec 64)
    (initHsz : BitVec 32)
    (e_exit : Val i32 → Expr Val Cont [i64])
    (e_pop : Val i32 → Tup Val [i32] → Tup Cont [[i32]] → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.group (sig := [[i32]]) (fun Js => Blocks.cons (fun (p : Tup Val [i32]) =>
    Expr.group (sig := [[]]) (fun J2 => Blocks.cons (fun (_ : Tup Val []) =>
      e_exit p.fst) Blocks.nil) fun J2 =>
    cLet (OpCode.cmp CmpOp.ugt i32) (Arg.var p.fst, Arg.imm 0, PUnit.unit) fun p_1 =>
    Expr.jnz (Arg.var p_1.fst)
      (cLet (OpCode.add i64) (Arg.var hp, Arg.imm 776, PUnit.unit) fun p_2 =>
       cLd i64 (Arg.var p_2.fst) fun ld =>
       cLet (OpCode.add i64) (Arg.var hp, Arg.imm 768, PUnit.unit) fun p_3 =>
       cLd i64 (Arg.var p_3.fst) fun ld_1 =>
       cLet (OpCode.cmp CmpOp.ult i64) (Arg.var ld, Arg.var ld_1, PUnit.unit) fun p_4 =>
       Expr.jnz (Arg.var p_4.fst)
         (cLet (OpCode.add i64) (Arg.var hp, Arg.imm 1136, PUnit.unit) fun p_5 =>
          cLd i64 (Arg.var p_5.fst) fun ld =>
          cLet (OpCode.cmp CmpOp.ugt i64) (Arg.var ld, Arg.imm 0, PUnit.unit) fun p_6 =>
          Expr.jnz (Arg.var p_6.fst)
            (cLet (OpCode.add i64) (Arg.var hp, Arg.imm 760, PUnit.unit) fun p_7 =>
             cLd i64 (Arg.var p_7.fst) fun ld =>
             cLet (OpCode.cmp CmpOp.eq i64) (Arg.var ld, Arg.imm 0, PUnit.unit) fun p_8 =>
             Expr.jnz (Arg.var p_8.fst)
               (cLet (OpCode.sext 32 64) (Arg.imm (t := i32) 0, PUnit.unit) fun p_9 =>
                cLet (OpCode.mul i64) (Arg.var p_9.fst, Arg.imm 4, PUnit.unit) fun p_10 =>
                cLet (OpCode.add i64) (Arg.var tmPtr, Arg.var p_10.fst, PUnit.unit) fun p_11 =>
                cLd i32 (Arg.var p_11.fst) fun ld =>
                cLet (OpCode.sub i32) (Arg.var p.fst, Arg.imm 1, PUnit.unit) fun ph =>
                cLet (OpCode.zext 32 64) (Arg.var ld, PUnit.unit) fun p_12 =>
                cLet (OpCode.mul i64) (Arg.var p_12.fst, Arg.imm 4, PUnit.unit) fun p_13 =>
                cLet (OpCode.add i64) (Arg.var trPtr, Arg.var p_13.fst, PUnit.unit) fun p_14 =>
                cSt i32 (Arg.imm (t := i32) 4294967295) (Arg.var p_14.fst)
                (e_pop ld ph Js))
               (Expr.jump J2.fst PUnit.unit))
            (Expr.jump J2.fst PUnit.unit))
         (Expr.jump J2.fst PUnit.unit))
      (Expr.jump J2.fst PUnit.unit))
    Blocks.nil) fun Js => Expr.jump Js.fst (Arg.var initHsz, PUnit.unit)

private abbrev facMainLoopExpr
    (hp initCv tmPtr trPtr rpPtr flPtr valPtr : BitVec 64)
    (initHsz : BitVec 32) : Expr Val Cont [i64] :=
  facMainLoopSkel hp tmPtr trPtr initHsz
    (fun s => facEndExitExpr hp initCv tmPtr trPtr s)
    (fun ld ph Js => facPopStepExpr hp initCv tmPtr trPtr rpPtr flPtr valPtr ld ph.fst Js.fst)

private theorem fac_main_loop_eq
    {hp initCv tmPtr trPtr rpPtr flPtr valPtr : BitVec 64}
    {initHsz : BitVec 32}
    {e_exit : Val i32 → Expr Val Cont [i64]}
    {e_pop : Val i32 → Tup Val [i32] → Tup Cont [[i32]] → Expr Val Cont [i64]}
    (h1 : ∀ s, e_exit s = facEndExitExpr hp initCv tmPtr trPtr s)
    (h2 : ∀ ld ph Js, e_pop ld ph Js =
      facPopStepExpr hp initCv tmPtr trPtr rpPtr flPtr valPtr ld ph.fst Js.fst) :
    facMainLoopSkel hp tmPtr trPtr initHsz e_exit e_pop =
      facMainLoopExpr hp initCv tmPtr trPtr rpPtr flPtr valPtr initHsz := by
  rw [show e_exit = fun s => facEndExitExpr hp initCv tmPtr trPtr s from funext h1,
    show e_pop = fun ld ph Js =>
      facPopStepExpr hp initCv tmPtr trPtr rpPtr flPtr valPtr ld ph.fst Js.fst from
    funext fun ld => funext fun ph => funext fun Js => h2 ld ph Js]

private theorem fac_main_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec)
    (hExtGet : Γ.Has "kissat_ext_get64" Limits.extGet64Spec)
    (hExtSet : Γ.Has "kissat_ext_set64" Limits.extSet64Spec)
    (hFlush : Γ.Has "kissat_factor_flush_large" factorFlushLargeSpec)
    (hBubbleDown : Γ.Has "kissat_bubble_down" Heap.bubbleDownSpec)
    (hDown : Γ.Has "kissat_factor_heap_down" factorHeapDownSpec)
    (hTry : Γ.Has "kissat_factor_try_literal" factorTryLiteralSpec)
    (hUpd : Γ.Has "kissat_factor_update_literal" factorUpdateLiteralSpec)
    {F0 : CNF Nat} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {hp initCv tmPtr trPtr rpPtr flPtr valPtr : BitVec 64}
    {initHsz : BitVec 32} {m : Mem 64}
    (_hcv0 : initCv = h.cur_vars)
    (htm_p : tmPtr = h.tarjan_mark) (htr_p : trPtr = h.tarjan_reach)
    (hrp_p : rpPtr = h.repr) (hfl_p : flPtr = h.flags) (hval_p : valPtr = h.values)
    (hmin : MainLoopInv F0 h vs hp R (h.cur_vars.toNat, initHsz) m)
    (hQ : ∀ (res cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva' qcs'
        qsi' qss' asz' rsz' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      have h' := factorAllHdr h cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc'
        oom' bva' qcs' qsi' qss' asz' rsz'
      FactorHdrBounds h' → ArrLensOk h' factorAllArrs vs' →
      (∃ F_cur', Level0WitnessInv F0 F_cur' h' vs') →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena → MrkZero h' vs' → LmZero h' vs' →
      h'.dense_mode ≠ 0#64 → h.cur_vars.toNat ≤ h'.cur_vars.toNat →
      h.arena_len.toNat ≤ h'.arena_len.toNat →
      (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
        r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      h.trail_end.toNat ≤ h'.trail_end.toNat →
      vs'.glue_used[23]? = vs.glue_used[23]? → res = 1#64 →
      (Eq (h'.At hp) ⋆ ArrSet h' factorAllArrs vs' ⋆ R) m' → Q (res, PUnit.unit) m') :
    wp Γ Q X (facMainLoopExpr hp initCv tmPtr trPtr rpPtr flPtr valPtr initHsz) m := by
  dsimp only [facMainLoopExpr, facMainLoopSkel, cLet, cLd, cSt]
  apply wp_while_state (α := Nat × BitVec 32)
    (fun (_, s) => (s, PUnit.unit))
    (fun (cv, s) => factorMainMeasure h.max_vars.toNat cv s.toNat)
    (MainLoopInv F0 h vs hp R)
  · intro Js hJs
    exact hJs (h.cur_vars.toNat, initHsz) m hmin
  · rintro Js ⟨cv, hsz⟩ mx ⟨F_m, h_m, vs_m, hcv_m, hb_m, hlen_m, hw_m, hnod_m, hmrk_m, hlm_m,
        hdm_m, h_cv_le, h_al_le, h_refs, h_te_le, h_gu23_m, hlw0_m, h_is_all, hhsz_le, htm_lt,
        hm_x⟩ hrec
    dsimp only at hcv_m hhsz_le htm_lt
    rw [Blocks.get_here]; dsimp only
    have hcfg := factorAllHdr_cfgEq h h_m.cur_vars h_m.arena_len h_m.arena_garbage h_m.wlen
      h_m.wusable h_m.trail_end h_m.unassigned h_m.unflushed h_m.num_irred h_m.num_binary
      h_m.heap_len h_m.q_first h_m.q_last h_m.inconsistent h_m.oom h_m.bva_cnt h_m.q_cur_stamp
      h_m.q_search_idx h_m.q_search_stamp h_m.ant_sz h_m.res_sz
    rw [← h_is_all] at hcfg
    have hcfg_tm : h_m.tarjan_mark = h.tarjan_mark := by rw [h_is_all]; rfl
    have hcfg_tr : h_m.tarjan_reach = h.tarjan_reach := by rw [h_is_all]; rfl
    have hcfg_rp : h_m.repr = h.repr := by rw [h_is_all]; rfl
    have hcfg_fl : h_m.flags = h.flags := by rw [h_is_all]; rfl
    have hcfg_vl : h_m.values = h.values := by rw [h_is_all]; rfl
    have hm_exit : ∀ m_x, (Eq (h_m.At hp) ⋆ ArrSet h_m factorAllArrs vs_m ⋆ R) m_x →
        wp Γ Q X (facEndExitExpr hp initCv tmPtr trPtr hsz) m_x := by
      intro m_x hmx
      exact fac_end_exit_wp hExtGet hExtSet hFlush hBubbleDown
        (htm_p.trans hcfg_tm.symm) (htr_p.trans hcfg_tr.symm)
        hb_m hlen_m hw_m hnod_m hmrk_m hlm_m hdm_m h_cv_le h_al_le h_refs h_te_le h_gu23_m
        hlw0_m h_is_all hmx hQ
    apply wp_join_state (α := PUnit) (fun x => x)
      (fun _ m_x => (Eq (h_m.At hp) ⋆ ArrSet h_m factorAllArrs vs_m ⋆ R) m_x)
    · rintro J2 ⟨⟩ m_x hmx
      rw [Blocks.get_here]
      exact hm_exit m_x hmx
    · intro J2 hJ2
      dsimp only
      have hmv_lt := hb_m.max_vars_lt
      unfold dimacsBound at hmv_lt
      have hcv_mv := hb_m.cur_vars_le
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hhsz_pos : 0 < hsz.toNat := ‹0 < hsz.toNat›
            have htm_l : vs_m.tarjan_mark.length = 2 * h_m.max_vars.toNat :=
              hlen_m .tarjan_mark (by decide)
            have htr_l : vs_m.tarjan_reach.length = 2 * h_m.max_vars.toNat :=
              hlen_m .tarjan_reach (by decide)
            have h0_tm : (0 : BitVec 64).toNat < vs_m.tarjan_mark.length := by
              change 0 < vs_m.tarjan_mark.length; omega
            have hm_ez := arrSet_carve_sep facEndZeroArrs_sub factorAllArrs_nodup
              facEndZeroArrs_nodup hm_x
            generalize hRe : ArrSet h_m (factorAllArrs.filter fun x =>
              decide ¬x ∈ facEndZeroArrs) vs_m ⋆ R = Re
            have hm_ez' : (Eq (h_m.At hp) ⋆ array (t := i32) h_m.tarjan_mark vs_m.tarjan_mark ⋆
                array (t := i32) h_m.tarjan_reach vs_m.tarjan_reach ⋆ Re) mx := by
              rw [← hRe]
              simpa only [facEndZeroArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map, sep_emp,
                sep_assoc] using hm_ez
            clear hm_ez
            have htm0_lt : (vs_m.tarjan_mark[0]).toNat < 2 * h_m.cur_vars.toNat := by
              have hlt := htm_lt 0 hhsz_pos
              simpa [List.getElem?_eq_getElem (by omega : 0 < vs_m.tarjan_mark.length)] using hlt
            have htm0_tr : (BitVec.setWidth 64 vs_m.tarjan_mark[0]).toNat <
                vs_m.tarjan_reach.length := by
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; omega
            rw [htm_p, htr_p, ← hcfg_tm, ← hcfg_tr]
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i m1 pk_tr hpk_tr _ hm1
                  have hpk_tr_len : pk_tr.length = 2 * h_m.max_vars.toNat := by
                    rw [hpk_tr]; simp [htr_l]
                  let vs_1 := facSetTmTr vs_m vs_m.tarjan_mark pk_tr
                  have hlen_1 := facSetTmTr_arrLensOk hlen_m htm_l hpk_tr_len
                  have hm_1 : (Eq (h_m.At hp) ⋆ ArrSet h_m factorAllArrs vs_1 ⋆ R) m1 := by
                    have h1 : (Eq (h_m.At hp) ⋆ ArrSet h_m facEndZeroArrs vs_1 ⋆ Re) m1 := by
                      simpa only [facEndZeroArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map,
                        sep_emp, sep_assoc, vs_1, FullHdr.At, facSetTmTr] using hm1
                    rw [← hRe] at h1
                    have h2 := arrSet_uncarve_sep facEndZeroArrs_sub factorAllArrs_nodup
                      facEndZeroArrs_nodup (FullHdr.CfgEq.refl h_m)
                      (fun a ha hna => facSetTmTr_out a ha hna)
                      (by simpa only [sep_assoc] using h1)
                    simpa only [sep_assoc] using h2
                  have hw_1 : FactorWitnessInv F0 F_m h_m vs_1 :=
                    fac_witnessInv_arrs hw_m rfl rfl rfl rfl rfl rfl rfl rfl
                  have hsz1_nat : (hsz - 1).toNat = hsz.toNat - 1 := by
                    rw [BitVec.toNat_sub, show (1 : BitVec 32).toNat = 1 from rfl]; omega
                  have htm_1 : ∀ i < (hsz - 1).toNat + 1,
                      (vs_1.tarjan_mark[i]?.getD 0#32).toNat < 2 * h_m.cur_vars.toNat := by
                    intro i hi; rw [hsz1_nat] at hi; exact htm_lt i (by omega)
                  have hlt_tr0 : vs_m.tarjan_mark[0].toNat < 2 * h_m.cur_vars.toNat := htm0_lt
                  rw [hcfg_tm, ← htm_p, hcfg_tr, ← htr_p]
                  exact fac_pop_step_wp hCap hDown hTry hUpd
                    (htm_p.trans hcfg_tm.symm)
                    (htr_p.trans hcfg_tr.symm)
                    (hrp_p.trans hcfg_rp.symm)
                    (hfl_p.trans hcfg_fl.symm)
                    (hval_p.trans hcfg_vl.symm)
                    hb_m hlen_1 hw_1 hnod_m hmrk_m hlm_m hdm_m h_cv_le h_al_le h_refs h_te_le
                    h_gu23_m hlw0_m h_is_all hlt_tr0 (by rw [hsz1_nat]; omega) htm_1 hm_1
                    (fun st' m'' hmeas hmin' => hrec st' m'' (by
                      dsimp only at hmeas ⊢
                      rw [hcv_m, hsz1_nat, Nat.sub_add_cancel hhsz_pos] at hmeas
                      exact hmeas) hmin')
        · ftactic => exact hm_x
        · ftactic => exact hm_x
        · ftactic => exact hm_x
        · ftactic => exact hm_x

public theorem kissat_factor_wp (Γ : Env)
    (hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec)
    (hConn : Γ.Has "kissat_factor_connect_clauses" factorConnectClausesSpec)
    (hFlush : Γ.Has "kissat_factor_flush_large" factorFlushLargeSpec)
    (hBubbleDown : Γ.Has "kissat_bubble_down" Heap.bubbleDownSpec)
    (hUp : Γ.Has "kissat_factor_heap_up" factorHeapUpSpec)
    (hDown : Γ.Has "kissat_factor_heap_down" factorHeapDownSpec)
    (hTry : Γ.Has "kissat_factor_try_literal" factorTryLiteralSpec)
    (hUpd : Γ.Has "kissat_factor_update_literal" factorUpdateLiteralSpec)
    (hExtGet : Γ.Has "kissat_ext_get64" Limits.extGet64Spec)
    (hExtSet : Γ.Has "kissat_ext_set64" Limits.extSet64Spec) :
    ∀ a m Q X, factorSpec a m Q X → Func.wp Γ kissat_factor_body a m Q X := by
  rintro ⟨hp, budget, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h, vs, R, hb, hlen, hlw, hnod, hmrk, hlm, hdm, hm, hQ⟩
  have hret1 : Q (1#64, ()) m := by
    have hself := factorAllHdr_self h
    exact hQ 1#64 h.cur_vars h.arena_len h.arena_garbage h.wlen h.wusable h.trail_end
      h.unassigned h.unflushed h.num_irred h.num_binary h.heap_len h.q_first h.q_last
      h.inconsistent h.oom h.bva_cnt h.q_cur_stamp h.q_search_idx h.q_search_stamp
      h.ant_sz h.res_sz vs m hb hlen ⟨F_cur, hself ▸ hlw⟩ hnod hmrk hlm
      (hself ▸ hdm) (Nat.le_refl _) (Nat.le_refl _) (fun _ hr => hr) (Nat.le_refl _)
      rfl rfl (by simpa only [hself] using hm)
  dsimp only [Func.wp, kissat_factor_body]
  sym =>
    fsteps_nogrp
    fcall hCap
    fsteps_nogrp
    · ftactic => exact hret1
    · ftactic => exact hret1
    · ftactic => exact hret1
    · ftactic =>
        have hm_conn := arrSet_carve_sep factorConnectArrs_sub_all factorAllArrs_nodup
          factorConnectArrs_nodup hm
        have hlen_conn : ArrLensOk h factorConnectArrs vs :=
          arrLensOk_mono factorConnectArrs_sub_all hlen
        have hval_sound := level0WitnessInv_watchValsSound hlw
        refine wp_call_of_spec _ _ (hConn (hp, ()) m _ _
          ⟨F_cur, h, vs, _, hb, hlen_conn, hlw.cur_level_zero, hdm, hlw.arena,
            hlw.watches, hval_sound, hm_conn, ?_⟩)
        intro wlen1 wu1 oom1 fl1 wvec1 rp1 wstk1 ws1 ws1_1 ws2_1 tm1 m1
          h1 vs1_raw hb1 hlen1 hfw1 hm1
        let vs1 := facSetConnect vs fl1 wvec1 rp1 wstk1 ws1 ws1_1 ws2_1 tm1
        have hh1_eq : h1 = (factorFlushHdr h wlen1 wu1).set_oom oom1 := rfl
        have hvs1_eq : vs1_raw = vs1 := by dsimp only [vs1_raw]; cases vs; rfl
        obtain ⟨hcfg1, hlen1_all, hw1, hnod1, hmrk1, hlm1, hdm1, hm1_all⟩ :=
          fac_conn_post hlen hlw hnod hmrk hlm hdm hh1_eq hvs1_eq hlen1 hfw1 hm1
        clear hm1 hm hm_conn
        generalize hR1 : ArrSet h1 factorAllArrs vs1 ⋆ R = R1
        have hm1_sep : (Eq (h1.At hp) ⋆ R1) m1 := by
          rw [← hR1]; simpa only [sep_assoc] using hm1_all
        clear hm1_all
        sym =>
          fsteps_nogrp
          · ftactic =>
              rw [← hR1] at hm1_sep
              have hm1_all' : (Eq (h1.At hp) ⋆ ArrSet h1 factorAllArrs vs1 ⋆ R) m1 := by
                simpa only [sep_assoc] using hm1_sep
              clear hm1_sep hR1 R1
              have hfl_arr := factorFlushLargeArr_of_spec factorAllArrs hFlush
              refine wp_call_of_spec _ _ (hfl_arr (hp, ()) m1 _ _
                ⟨h1, F_cur, vs1, R, watchPushArrs_sub_all, factorAllArrs_nodup,
                  factorHdrBounds_toWatch hb1, hlen1_all,
                  factorWatchesInv_toBinFlush hw1.watches, hm1_all', ?_⟩)
              intro wvec2 wstk2 ws2 wlen2 wu2 m2 h2 vs2 hb2 hlen2 hinv2 hm2
              sym =>
                fsteps_nogrp
                exact fac_oom_flush_q hh1_eq rfl hlw.cur_level_zero hb1 hw1 hnod1 hmrk1 hlm1
                  hdm1 hb2 hlen2 (hinv2 h2.arena_len.toNat vs2.arena).1 rfl hm2
                  rfl rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl) rfl hQ
          · ftactic =>
              rename_i m1a hm1a
              let h1a := h1.set_ant_sz budget
              have hcfg1a : h1.CfgEq h1a := by
                rw [show h1a = h1.set_ant_sz budget from rfl, hh1_eq,
                  factorFlushHdr_oom_to_tryLitHdr, factorTryLitHdr_set_ant_sz]
                have := factorTryLitHdr_cfgEq h h.cur_vars h.arena_len h.arena_garbage
                  wlen1 wu1 h.trail_end h.unassigned h.unflushed h.num_irred h.num_binary
                  h.heap_len h.q_first h.q_last h.inconsistent oom1 h.bva_cnt budget h.res_sz
                exact FullHdr.CfgEq.trans (FullHdr.CfgEq.symm hcfg1) this
              rw [← hR1] at hm1a
              have hm1a_all : (Eq (h1a.At hp) ⋆ ArrSet h1a factorAllArrs vs1 ⋆ R) m1a := by
                rw [ArrSet.congr_hdr hcfg1a] at hm1a
                simpa only [h1a, sep_assoc] using hm1a
              clear hm1_sep hm1a hR1 R1
              have hoom : oom1 = 0#64 := by
                have h_eq : h1.oom = oom1 := by rw [hh1_eq]; rfl
                exact h_eq ▸ ‹h1.oom = 0#64›
              have hm_z := arrSet_carve_sep facZeroArrs_sub factorAllArrs_nodup
                facZeroArrs_nodup hm1a_all
              clear hm1a_all
              generalize hRz : ArrSet h1a (factorAllArrs.filter fun x =>
                decide ¬x ∈ facZeroArrs) vs1 ⋆ R = Rz
              have hm_z' : ZeroMem hp h1a vs1.wsort vs1.tarjan_mark vs1.tarjan_reach Rz m1a := by
                rw [← hRz]
                simpa only [ZeroMem, facZeroArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map,
                  sep_emp, sep_assoc] using hm_z
              clear hm_z
              have hmx_eq : h1.max_vars = h.max_vars := by rw [hh1_eq]; rfl
              have hmv_lt : h.max_vars.toNat < 2 * dimacsBound := hmx_eq ▸ hb1.max_vars_lt
              unfold dimacsBound at hmv_lt
              have hmx2 : (h.max_vars <<< 1#64).toNat = 2 * h.max_vars.toNat :=
                fac_bv64_shl1_toNat (by omega)
              have hws_l : vs1.wsort.length = 2 * h.max_vars.toNat := by
                rw [← hmx_eq]; exact hlen1_all .wsort (by decide)
              have htm_l : vs1.tarjan_mark.length = 2 * h.max_vars.toNat := by
                rw [← hmx_eq]; exact hlen1_all .tarjan_mark (by decide)
              have htr_l : vs1.tarjan_reach.length = 2 * h.max_vars.toNat := by
                rw [← hmx_eq]; exact hlen1_all .tarjan_reach (by decide)
              apply wp_while_state1 (id : BitVec 64 → BitVec 64)
                (fun zi => 2 * h.max_vars.toNat - zi.toNat)
                (fun zi mx => zi.toNat ≤ 2 * h.max_vars.toNat ∧
                  ∃ ws tm tr, ws.length = 2 * h.max_vars.toNat ∧
                    tm.length = 2 * h.max_vars.toNat ∧
                    tr.length = 2 * h.max_vars.toNat ∧
                    ZeroMem hp h1a ws tm tr Rz mx)
              · intro Jz hJz
                exact hJz 0#64 m1a ⟨Nat.zero_le _, vs1.wsort, vs1.tarjan_mark,
                  vs1.tarjan_reach, hws_l, htm_l, htr_l, hm_z'⟩
              · rintro Jz zi mz ⟨hzi_le, ws_z, tm_z, tr_z, hwsz, htmz, htrz, hmz⟩ hrecz
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hzi_lt : zi.toNat < 2 * h.max_vars.toNat := hc
                      have hzi1 : (zi + 1#64).toNat = zi.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      change 2 * h.max_vars.toNat - (zi + 1#64).toNat <
                        2 * h.max_vars.toNat - zi.toNat
                      rw [hzi1]; omega
                  · ftactic =>
                      have hzi_lt : zi.toNat < 2 * h.max_vars.toNat := hc
                      rename_i pk_ws _ hpk_ws _ _ pk_tm _ hpk_tm _ _ pk_tr _ hpk_tr hm_tr
                      have hzi1 : (zi + 1#64).toNat = zi.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      have hwsz' : pk_ws.length = 2 * h.max_vars.toNat := by
                        rw [hpk_ws]; simp [hwsz]
                      have htmz' : pk_tm.length = 2 * h.max_vars.toNat := by
                        rw [hpk_tm]; simp [htmz]
                      have htrz' : pk_tr.length = 2 * h.max_vars.toNat := by
                        rw [hpk_tr]; simp [htrz]
                      change (zi + 1#64).toNat ≤ 2 * h.max_vars.toNat ∧ _
                      exact ⟨by rw [hzi1]; omega, pk_ws, pk_tm, pk_tr, hwsz', htmz', htrz',
                        by simpa only [ZeroMem, sep_assoc] using hm_tr⟩
                  · ftactic =>
                      have hc' : 2 * h.max_vars.toNat ≤ zi.toNat := hc
                      have hzi_eq : zi.toNat = 2 * h.max_vars.toNat := by omega
                      clear hrecz
                      let vs_z := facSetZero vs1 ws_z tm_z tr_z
                      obtain ⟨_, hcfg_z, hh1a_mv, hh1a_cv, hh1a_lvl, hlen_z, hw_z, hmrk_z,
                          hlm_z, hm_b⟩ :=
                        fac_zero_exit_prep hh1_eq hcfg1 hlw.cur_level_zero hlen1_all hw1 hmrk1
                          hlm1 hwsz htmz htrz (by
                            rw [← hRz] at hmz
                            simpa only [ZeroMem, sep_assoc] using hmz)
                      have hnod_z : ArenaVarsNodup h1a.arena_len.toNat vs_z.arena := hnod1
                      clear hm_z' hmz hRz Rz
                      generalize hRb : ArrSet h1a (factorAllArrs.filter fun x =>
                        decide ¬x ∈ facMainArrs) vs_z ⋆ R = Rb
                      have hm_b' : MainMem hp h1a vs_z.values vs_z.flags vs_z.repr
                          vs_z.tarjan_mark vs_z.tarjan_reach Rb mz := by
                        rw [← hRb]
                        simpa only [MainMem, facMainArrs, ArrSet, ArrSet.sepL, arrset_simp,
                          List.map, sep_emp, sep_assoc] using hm_b
                      clear hm_b
                      have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hmx_eq ▸ hb1.cur_vars_le
                      have hv8_l : vs_z.values.length = 2 * h.max_vars.toNat := by
                        rw [← hh1a_mv]; exact hlen_z .values (by decide)
                      have hfl_l : vs_z.flags.length = h.max_vars.toNat := by
                        rw [← hh1a_mv]; exact hlen_z .flags (by decide)
                      have hrp_l : vs_z.repr.length = 2 * h.max_vars.toNat := by
                        rw [← hh1a_mv]; exact hlen_z .repr (by decide)
                      have htm_zb : vs_z.tarjan_mark.length = 2 * h.max_vars.toNat := by
                        rw [← hh1a_mv]; exact hlen_z .tarjan_mark (by decide)
                      have htr_zb : vs_z.tarjan_reach.length = 2 * h.max_vars.toNat := by
                        rw [← hh1a_mv]; exact hlen_z .tarjan_reach (by decide)
                      apply wp_while_state (α := BitVec 32 × BitVec 64)
                        (fun (hsz, v) => (hsz, v, ()))
                        (fun (_, v) => h.cur_vars.toNat - v.toNat)
                        (fun (hsz, v) mx =>
                          v.toNat ≤ h.cur_vars.toNat ∧
                          hsz.toNat ≤ 2 * v.toNat ∧
                          ∃ tm tr,
                            tm.length = 2 * h.max_vars.toNat ∧
                            tr.length = 2 * h.max_vars.toNat ∧
                            (∀ i < hsz.toNat, (tm[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
                            MainMem hp h1a vs_z.values vs_z.flags vs_z.repr tm tr Rb mx)
                      · intro Jb hJb
                        exact hJb (0#32, 0#64) mz ⟨Nat.zero_le _, Nat.zero_le _, vs_z.tarjan_mark,
                          vs_z.tarjan_reach, htm_zb, htr_zb,
                          fun _ hi => absurd hi (Nat.not_lt_zero _), hm_b'⟩
                      · rintro Jb ⟨hsz, vb⟩ mb ⟨hvb_le, hhsz_le, tm_b, tr_b, htmb, htrb, htm_lt,
                          hmb⟩ hrecb
                        rw [Blocks.get_here]; dsimp only
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hvb_lt : vb.toNat < h.cur_vars.toNat := hc
                              have hvb1 : (vb + 1#64).toNat = vb.toNat + 1 := by
                                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                  Nat.mod_eq_of_lt (by omega)]
                              apply wp_join_state1 (fun x : BitVec 32 => x)
                                (fun hsz' mx => hsz'.toNat ≤ 2 * vb.toNat + 2 ∧
                                  ∃ tm tr,
                                    tm.length = 2 * h.max_vars.toNat ∧
                                    tr.length = 2 * h.max_vars.toNat ∧
                                    (∀ i < hsz'.toNat,
                                      (tm[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
                                    MainMem hp h1a vs_z.values vs_z.flags vs_z.repr tm tr Rb mx)
                              · rintro Js0 hsz' mb' ⟨hhsz', tm', tr', htm', htr', htm'_lt, hmb'⟩
                                rw [Blocks.get_here]; dsimp only
                                sym =>
                                  fsteps_nogrp
                                  · tactic =>
                                      refine hrecb (hsz', vb + 1#64) mb' ?_ ?_
                                      · change h.cur_vars.toNat - (vb + 1#64).toNat <
                                          h.cur_vars.toNat - vb.toNat
                                        rw [hvb1]; omega
                                      · exact ⟨by rw [hvb1]; omega, by rw [hvb1]; omega,
                                          tm', tr', htm', htr', htm'_lt, hmb'⟩
                              · intro Js0 hJs0
                                dsimp only
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hpl_nat : (BitVec.setWidth 32
                                          (vb <<< (1 : BitVec 64))).toNat = 2 * vb.toNat :=
                                        fac_bv32_of_u64_shl1 (by omega)
                                      have hnl_nat : ((BitVec.setWidth 32
                                          (vb <<< (1 : BitVec 64))) ||| 1#32).toNat =
                                          2 * vb.toNat + 1 :=
                                        fac_bv32_shl1_or1 (by omega)
                                      apply wp_join_state1 (fun x : BitVec 32 => x)
                                        (fun hsz1 mx => hsz1.toNat ≤ 2 * vb.toNat + 1 ∧
                                          ∃ tm1 tr1,
                                            tm1.length = 2 * h.max_vars.toNat ∧
                                            tr1.length = 2 * h.max_vars.toNat ∧
                                            (∀ i < hsz1.toNat,
                                              (tm1[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
                                            MainMem hp h1a vs_z.values vs_z.flags vs_z.repr
                                              tm1 tr1 Rb mx)
                                      · rintro Js1 hsz1 mb1
                                          ⟨hhsz1_le, tm1, tr1, htm1, htr1, htm1_lt, hmb1⟩
                                        rw [Blocks.get_here]; dsimp only
                                        apply wp_join_state1 (fun x : BitVec 32 => x)
                                          (fun hsz2 mx => hsz2.toNat ≤ 2 * vb.toNat + 2 ∧
                                            ∃ tm2 tr2,
                                              tm2.length = 2 * h.max_vars.toNat ∧
                                              tr2.length = 2 * h.max_vars.toNat ∧
                                              (∀ i < hsz2.toNat,
                                                (tm2[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
                                              MainMem hp h1a vs_z.values vs_z.flags vs_z.repr
                                                tm2 tr2 Rb mx)
                                        · rintro Js2 hsz2 mb2
                                            ⟨hhsz2_le, tm2, tr2, htm2, htr2, htm2_lt, hmb2⟩
                                          rw [Blocks.get_here]; dsimp only
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                exact ⟨hhsz2_le, tm2, tr2, htm2, htr2,
                                                  htm2_lt, hmb2⟩
                                        · intro Js2 hJs2
                                          dsimp only
                                          exact fac_build_push_lit_wp hUp
                                            (flPtr := h.flags) (rpPtr := h.repr)
                                            (tmPtr := h.tarjan_mark) (trPtr := h.tarjan_reach)
                                            (h_mem := h1a)
                                            (mask := 64#32)
                                            (lit := (BitVec.setWidth 32 (vb <<< (1 : BitVec 64))
                                              ||| (1 : BitVec 32)))
                                            (hsz := hsz1) (J := Js2)
                                            (by dsimp only [h1a]; rw [hh1_eq]; rfl)
                                            (by dsimp only [h1a]; rw [hh1_eq]; rfl)
                                            (by dsimp only [h1a]; rw [hh1_eq]; rfl)
                                            (by dsimp only [h1a]; rw [hh1_eq]; rfl)
                                            (hh1a_mv ▸ hmv_lt)
                                            (congrArg BitVec.toNat hh1a_cv.symm)
                                            (congrArg BitVec.toNat hh1a_mv.symm)
                                            hcv_le hvb_lt hfl_l hrp_l htm1 htr1
                                            (by rw [show (1 : BitVec 32) = 1#32 from rfl, hnl_nat]
                                                omega)
                                            (by omega)
                                            htm1_lt hmb1 (fun hsz2 m2 ⟨h1, r2⟩ =>
                                              hJs2 hsz2 m2 ⟨by omega, r2⟩)
                                      · intro Js1 hJs1
                                        dsimp only
                                        exact fac_build_push_lit_wp hUp
                                          (flPtr := h.flags) (rpPtr := h.repr)
                                          (tmPtr := h.tarjan_mark) (trPtr := h.tarjan_reach)
                                          (h_mem := h1a)
                                          (mask := 32#32)
                                          (lit := BitVec.setWidth 32 (vb <<< (1 : BitVec 64)))
                                          (hsz := hsz) (J := Js1)
                                          (by dsimp only [h1a]; rw [hh1_eq]; rfl)
                                          (by dsimp only [h1a]; rw [hh1_eq]; rfl)
                                          (by dsimp only [h1a]; rw [hh1_eq]; rfl)
                                          (by dsimp only [h1a]; rw [hh1_eq]; rfl)
                                          (hh1a_mv ▸ hmv_lt)
                                          (congrArg BitVec.toNat hh1a_cv.symm)
                                          (congrArg BitVec.toNat hh1a_mv.symm)
                                          hcv_le hvb_lt hfl_l hrp_l htmb htrb
                                          (by rw [hpl_nat]; omega) (by omega)
                                          htm_lt hmb (fun hsz1 m1 ⟨h1, r1⟩ =>
                                            hJs1 hsz1 m1 ⟨by omega, r1⟩)
                                  · ftactic =>
                                      exact ⟨by omega, tm_b, tr_b, htmb, htrb, htm_lt, hmb⟩
                                  · ftactic =>
                                      exact ⟨by omega, tm_b, tr_b, htmb, htrb, htm_lt, hmb⟩
                          · tactic =>
                              have hc' : vb.toNat = h.cur_vars.toNat := by omega
                              have hhsz_le' : hsz.toNat ≤ 2 * h.cur_vars.toNat := by omega
                              clear hrecb
                              let vs_m := facSetMain vs_z vs_z.flags tm_b tr_b
                              have hm_b_all : (Eq (h1a.At hp) ⋆ ArrSet h1a factorAllArrs vs_m ⋆
                                  R) mb := by
                                have h1 :
                                    (Eq (h1a.At hp) ⋆ ArrSet h1a facMainArrs vs_m ⋆ Rb)
                                      mb := by
                                  simpa only [facMainArrs, MainMem, ArrSet, ArrSet.sepL,
                                    arrset_simp, List.map, sep_emp, sep_assoc, vs_m, FullHdr.At,
                                    facSetMain] using hmb
                                rw [← hRb] at h1
                                have h2 := arrSet_uncarve_sep facMainArrs_sub factorAllArrs_nodup
                                  facMainArrs_nodup (FullHdr.CfgEq.refl h1a)
                                  (fun a ha hna => facSetMain_out a ha hna)
                                  (by simpa only [sep_assoc] using h1)
                                simpa only [sep_assoc] using h2
                              have hb1a := factorHdrBounds_set_ant_sz hb1 budget
                              have hlen_m := facSetMain_arrLensOk hlen_z
                                (by rw [hh1a_mv]; exact hfl_l)
                                (by rw [hh1a_mv]; exact htmb)
                                (by rw [hh1a_mv]; exact htrb)
                              have hw_m : FactorWitnessInv F0 F_cur h1a vs_m :=
                                fac_witnessInv_arrs hw_z rfl rfl rfl rfl rfl rfl rfl rfl
                              have hnod_m : ArenaVarsNodup h1a.arena_len.toNat vs_m.arena :=
                                hnod_z
                              have hmrk_m : MrkZero h1a vs_m := hmrk_z
                              have hlm_m : LmZero h1a vs_m := hlm_z
                              have hdm_m : h1a.dense_mode ≠ 0#64 := hdm1
                              have h_cv_m : h.cur_vars.toNat ≤ h1a.cur_vars.toNat := by
                                rw [hh1a_cv]; exact Nat.le_refl _
                              have h_is_all : h1a = factorAllHdr h h1a.cur_vars h1a.arena_len
                                  h1a.arena_garbage h1a.wlen h1a.wusable h1a.trail_end
                                  h1a.unassigned h1a.unflushed h1a.num_irred h1a.num_binary
                                  h1a.heap_len h1a.q_first h1a.q_last h1a.inconsistent h1a.oom
                                  h1a.bva_cnt h1a.q_cur_stamp h1a.q_search_idx h1a.q_search_stamp
                                  h1a.ant_sz h1a.res_sz := by
                                dsimp only [h1a]; rw [hh1_eq]; exact fac_h1a_allHdr h wlen1 wu1 oom1
                                  budget
                              have h_al_le : h.arena_len.toNat ≤ h1a.arena_len.toNat := by
                                rw [h_is_all]; exact Nat.le_refl _
                              have h_te_le : h.trail_end.toNat ≤ h1a.trail_end.toNat := by
                                rw [h_is_all]; exact Nat.le_refl _
                              have h_refs_m : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
                                  r ∈ arenaClauseRefs vs_m.arena h1a.arena_len.toNat := by
                                intro r hr; exact hr
                              have hmin : MainLoopInv F0 h vs hp R (h.cur_vars.toNat, hsz) mb :=
                                ⟨F_cur, h1a, vs_m, hh1a_cv ▸ rfl, hb1a, hlen_m, hw_m, hnod_m,
                                  hmrk_m, hlm_m, hdm_m, h_cv_m, h_al_le, h_refs_m, h_te_le, rfl,
                                  hh1a_lvl, h_is_all, hhsz_le', htm_lt, hm_b_all⟩
                              have h_ml : wp Γ Q X
                                  (facMainLoopExpr hp h.cur_vars h.tarjan_mark h.tarjan_reach
                                    h.repr h.flags h.values hsz) mb :=
                                fac_main_loop_wp hCap hExtGet hExtSet hFlush hBubbleDown
                                  hDown hTry hUpd
                                  rfl rfl rfl rfl rfl rfl hmin hQ
                              refine wp_eq_expr ?_ h_ml
                              refine (fac_main_loop_eq (fun _ => rfl) (fun ld ph Js =>
                                fac_pop_step_eq ?_)).symm
                              exact fac_try_scan_eq (fun Js_3 => rfl)

end LeanQbe.T.Examples.Kissat.Proofs.Factor
