/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_copy_condbin
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_condeq
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_merge_condeq
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ItePhase1
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.IteHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.IteHelpers2
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ItePhase2
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# Phase 3 AST and WP Helper for `kissat_congruence_extract_ites`
(`Proofs.Congruence.ItePhase3`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true
set_option framecalc.rankHyps true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence.ItePhase3

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Congruence.IteHelpers2
open LeanQbe.T.Examples.Kissat.Proofs.Congruence.ItePhase1
open LeanQbe.T.Examples.Kissat.Proofs.Congruence.ItePhase2

private theorem ite_arrLensOk_set4 {h : FullHdr} {vs : ArrVals}
    {sc wr wk1 wk2 : List (BitVec 32)}
    (hl : ArrLensOk h congExtractItesArrs vs)
    (hsc : sc.length = h.scratch_cap.toNat)
    (hwr : wr.length = 2 * h.max_vars.toNat)
    (hk1 : wk1.length = 2 * h.max_vars.toNat)
    (hk2 : wk2.length = 2 * h.max_vars.toNat) :
    ArrLensOk h congExtractItesArrs
      { vs with scratch_buf := sc, wsort := wr, work_stk1 := wk1, work_stk2 := wk2 } := by
  intro a ha
  by_cases h1 : a = .scratch_buf
  · subst h1; exact hsc
  by_cases h2 : a = .wsort
  · subst h2; exact hwr
  by_cases h3 : a = .work_stk1
  · subst h3; exact hk1
  by_cases h4 : a = .work_stk2
  · subst h4; exact hk2
  let vs' : ArrVals :=
    { vs with scratch_buf := sc, wsort := wr, work_stk1 := wk1, work_stk2 := wk2 }
  have heq : vs' a = vs a := by
    cases a <;> first
      | exact False.elim (h1 rfl)
      | exact False.elim (h2 rfl)
      | exact False.elim (h3 rfl)
      | exact False.elim (h4 rfl)
      | rfl
  rw [heq]; exact hl a ha

public noncomputable abbrev phase3PairPreAst (Jstep3 : Cont [i64, i32])
    (hp wsortPtr wk1Ptr wk2Ptr mv : BitVec 64)
    (lit0 lit1 sz0 sz1 : BitVec 32) (tk3 : BitVec 64) (gl3 : BitVec 32)
    (p_l0 : Tup Val [i32])
    (contMerge : Tup Cont [[i32]] → Tup Val [i32, i32, i64, i64, .bool] →
      Tup Val [i64] → Tup Val [i64] → Tup Val [i32] → Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  Expr.group (sig := [[i64, i32]])
    (fun _Js_2 => Blocks.cons (fun p => Expr.jump Jstep3 (.var p.1, .var p.2.1, ())) Blocks.nil)
    fun Js_sz =>
    Expr.group (sig := [[]])
      (fun _Js_2 =>
        Blocks.cons
          (fun _ =>
            qBin64 (.add i64) (.var tk3) (.imm 1) fun tk1 =>
            Expr.jump Js_sz.1 (tk1, .var gl3, ()))
          Blocks.nil)
      fun Js_tk1 =>
      qC32 .ule (.var sz0) (.imm 1) fun c_s0 =>
      Expr.jnz c_s0 (Expr.jump Js_tk1.1 ())
        (qC32 .ule (.var sz1) (.imm 1) fun c_s1 =>
         Expr.jnz c_s1 (Expr.jump Js_tk1.1 ())
           (qBin64 (.add i64) (.var tk3) (.imm 1) fun tk_a =>
            qZ32 (.var sz0) fun sz0_64 =>
            qBin64 (.add i64) tk_a sz0_64 fun tk_b =>
            qZ32 (.var sz1) fun sz1_64 =>
            qBin64 (.add i64) tk_b sz1_64 fun tk_c =>
            Expr.group (sig := [[i32, i32, i64, i64, .bool]])
              (fun _Js_2 =>
                Blocks.cons
                  (fun p_3 =>
                    @Expr.call Val Cont [i32] "kissat_congruence_copy_condbin"
                      [i64, i32, i64, i64] [i64]
                      (.var hp, .var p_3.1, .var wsortPtr, .var mv, ()) (fun p_4 =>
                    Expr.group (sig := [[i32]])
                      (fun _Js_3 =>
                        Blocks.cons (fun p_5 => Expr.jump Js_sz.1 (tk_c, .var p_5.1, ()))
                          Blocks.nil)
                      fun Js_g =>
                        qC64 .ugt (.var p_4.1) (.imm 1) fun c_m0 =>
                        Expr.jnz c_m0
                          (@Expr.call Val Cont [i32] "kissat_congruence_extract_condeq"
                            [i64, i64, i64, i64] [i64]
                            (.var wsortPtr, .var p_4.1, .var p_3.2.2.1, .var mv, ()) (fun p_n0 =>
                           Expr.group (sig := [[i32]])
                             (fun _Js_3 =>
                               Blocks.cons (fun p_5 => Expr.jump Js_g.1 (.var p_5.1, ()))
                                 Blocks.nil)
                             fun Js_g1 =>
                             qC64 .ugt (.var p_n0.1) (.imm 0) fun c_n0 =>
                             Expr.jnz c_n0
                               (@Expr.call Val Cont [i32] "kissat_congruence_copy_condbin"
                                 [i64, i32, i64, i64] [i64]
                                 (.var hp, .var p_3.2.1, .var wsortPtr, .var mv, ()) (fun p_6 =>
                                Expr.group (sig := [[i32]])
                                  (fun _Js_3 =>
                                    Blocks.cons (fun p_5 => Expr.jump Js_g1.1 (.var p_5.1, ()))
                                      Blocks.nil)
                                  fun Js_g2 =>
                                  qC64 .ugt (.var p_6.1) (.imm 1) fun c_m1 =>
                                  Expr.jnz c_m1
                                    (@Expr.call Val Cont [i32] "kissat_congruence_extract_condeq"
                                      [i64, i64, i64, i64] [i64]
                                      (.var wsortPtr, .var p_6.1, .var p_3.2.2.2.1, .var mv, ())
                                      (fun p_8 =>
                                     Expr.group (sig := [[i32]])
                                       (fun _Js_3 =>
                                         Blocks.cons
                                           (fun p_5 => Expr.jump Js_g2.1 (.var p_5.1, ()))
                                           Blocks.nil)
                                       fun Js_g3 => contMerge Js_g3 p_3 p_n0 p_8 p_l0) .auto)
                                    (Expr.jump Js_g2.1 (.var gl3, ()))) .auto)
                               (Expr.jump Js_g1.1 (.var gl3, ()))) .auto)
                          (Expr.jump Js_g.1 (.var gl3, ()))) .auto)
                      Blocks.nil)
                  fun Js_p =>
                  qC32 .ult (.var sz1) (.var sz0) fun c_flp =>
                  Expr.jnz c_flp
                    (Expr.jump Js_p.1
                      (.var lit1, .var lit0, .var wk1Ptr, .var wk2Ptr, .imm true, ()))
                    (Expr.jump Js_p.1
                      (.var lit0, .var lit1, .var wk2Ptr, .var wk1Ptr, .imm false, ()))))

public noncomputable abbrev phase3StepAst (Jstep3 : Cont [i64, i32])
    (trPtr wvPtr : BitVec 64) (lit0 lit1 : BitVec 32) (tk3 : BitVec 64) (gl3 : BitVec 32)
    (contPair : Cont [i64, i32] → Cont [] → BitVec 32 → BitVec 32 → Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  Expr.group (sig := [[i64, i32]])
    (fun _Js => Blocks.cons (fun p => Expr.jump Jstep3 (.var p.1, .var p.2.1, ())) Blocks.nil)
    fun Js =>
    Expr.group (sig := [[]])
      (fun _Js_1 =>
        Blocks.cons
          (fun _ =>
            qBin64 (.add i64) (.var tk3) (.imm 1) fun tk1 =>
            Expr.jump Js.1 (tk1, .var gl3, ()))
          Blocks.nil)
      fun Js_1 =>
      qZ32 (.var lit0) fun l0_64 => qBin64 (.mul i64) l0_64 (.imm 4) fun off0 =>
      qBin64 (.add i64) (.var trPtr) off0 fun p_tr0 =>
      qLd32 p_tr0 fun cnt0 =>
      qC32 .ult cnt0 (.imm 2) fun c0 =>
      Expr.jnz c0 (Expr.jump Js_1.1 ())
        (qZ32 (.var lit1) fun l1_64 => qBin64 (.mul i64) l1_64 (.imm 4) fun off1 =>
         qBin64 (.add i64) (.var trPtr) off1 fun p_tr1 =>
         qLd32 p_tr1 fun cnt1 =>
         qC32 .ult cnt1 (.imm 2) fun c1 =>
         Expr.jnz c1 (Expr.jump Js_1.1 ())
           (qZ32 (.var lit0) fun p0a => qBin64 (.shl i64) p0a (.imm 1) fun p0b =>
            qBin64 (.add i64) p0b (.imm 1) fun p0c =>
            qBin64 (.mul i64) p0c (.imm 4) fun p0d =>
            qBin64 (.add i64) (.var wvPtr) p0d fun p0e =>
            Expr.load i32 p0e fun sz0 =>
            qZ32 (.var lit1) fun p1a => qBin64 (.shl i64) p1a (.imm 1) fun p1b =>
            qBin64 (.add i64) p1b (.imm 1) fun p1c =>
            qBin64 (.mul i64) p1c (.imm 4) fun p1d =>
            qBin64 (.add i64) (.var wvPtr) p1d fun p1e =>
            Expr.load i32 p1e fun sz1 => contPair Js.1 Js_1.1 sz0 sz1))

public noncomputable abbrev phase3MergeAst (hp : BitVec 64) (g_cap gl3 : BitVec 32)
    (Js_g3 : Tup Cont [[i32]]) (p_3 : Tup Val [i32, i32, i64, i64, .bool])
    (p_n0 p_8 : Tup Val [i64]) (p_l0 : Tup Val [i32]) : Expr Val Cont [i32] :=
  qC64 .ugt (.var p_8.1) (.imm 0) fun c_n1 =>
  Expr.jnz c_n1
    (Expr.group (sig := [[i32]])
      (fun _Js_5 => Blocks.cons (fun p => Expr.jump Js_g3.1 (.var p.1, ())) Blocks.nil)
      fun Js_g5 =>
      Expr.jnz (.var p_3.2.2.2.2.1)
        (@Expr.call Val Cont [i32] "kissat_congruence_merge_condeq"
          [i64, i32, i64, i64, i32, i32] [i32]
          (.var hp, .var p_l0.1, .var p_n0.1, .var p_8.1, .var gl3, .var g_cap, ())
          (fun p => Expr.jump Js_g5.1 (.var p.1, ())) .auto)
        (@Expr.call Val Cont [i32] "kissat_congruence_merge_condeq"
          [i64, i32, i64, i64, i32, i32] [i32]
          (.var hp, .var p_l0.1, .var p_8.1, .var p_n0.1, .var gl3, .var g_cap, ())
          (fun p => Expr.jump Js_g5.1 (.var p.1, ())) .auto))
    (Expr.jump Js_g3.1 (.var gl3, ()))

@[expose] public noncomputable def phase3PairAst (Jstep3 : Cont [i64, i32])
    (hp wsortPtr wk1Ptr wk2Ptr mv : BitVec 64) (g_cap : BitVec 32)
    (lit0 lit1 sz0 sz1 : BitVec 32) (tk3 : BitVec 64) (gl3 : BitVec 32)
    (p_l0 : Tup Val [i32]) : Expr Val Cont [i32] :=
  phase3PairPreAst Jstep3 hp wsortPtr wk1Ptr wk2Ptr mv lit0 lit1 sz0 sz1 tk3 gl3 p_l0
    (phase3MergeAst hp g_cap gl3)

public noncomputable abbrev phase3Ast (afterCont : Tup Val [i64, i64, i32] → Expr Val Cont [i32])
    (flPtr valPtr trPtr wvPtr tick_lim cv : BitVec 64) (g_cap : BitVec 32)
    (tk : BitVec 64) (g_len : BitVec 32)
    (contPair : Cont [i64, i32] → Cont [] → Tup Val [i64, i64, i32] →
      Tup Val [i32] → Tup Val [i32] → BitVec 32 → BitVec 32 → Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  Expr.group (sig := [[i64, i64, i32]])
    (fun Js =>
      Blocks.cons
        (fun p =>
          Expr.group (sig := [[]])
            (fun _Js_1 => Blocks.cons (fun _ => afterCont p) Blocks.nil)
            fun Js_exit =>
            qC64 .ult (.var p.2.1) (.var cv) fun c_v =>
            Expr.jnz c_v
              (qC64 .ult (.var p.1) (.var tick_lim) fun c_tk =>
               Expr.jnz c_tk
                 (qZ32 (.var p.2.2.1) fun gl64 =>
                  qBin64 (.add i64) gl64 (.imm 5) fun gl5 =>
                  qZ32 (.var g_cap) fun gc64 =>
                  qC64 .ule gl5 gc64 fun c_gl =>
                  Expr.jnz c_gl
                    (Expr.group (sig := [[i64, i32]])
                      (fun _Js_2 =>
                        Blocks.cons
                          (fun p_7 =>
                            qBin64 (.add i64) (.var p.2.1) (.imm 1) fun v1 =>
                            Expr.jump Js.1 (.var p_7.1, v1, .var p_7.2.1, ()))
                          Blocks.nil)
                      fun Jstep3 =>
                      qBin64 (.mul i64) (.var p.2.1) (.imm 4) fun off_f =>
                      qBin64 (.add i64) (.var flPtr) off_f fun ptr_f =>
                      qLd32 ptr_f fun flv =>
                      qBin32 (.and i32) flv (.imm 1) fun fl_act =>
                      qC32 .ne fl_act (.imm 0) fun c_act =>
                      Expr.jnz c_act
                        (qBin64 (.shl i64) (.var p.2.1) (.imm 1) fun off_v =>
                         qBin64 (.add i64) (.var valPtr) off_v fun ptr_v =>
                         qLd8 ptr_v fun lv =>
                         qTr8 (.imm 0) fun z8 =>
                         qSext8 lv fun s1 => qSext8 z8 fun s2 =>
                         qC32 .eq s1 s2 fun c_un =>
                         Expr.jnz c_un
                           (qBin64 (.shl i64) (.var p.2.1) (.imm 1) fun v2 =>
                            Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (v2, ()) }
                              fun p_l0 =>
                            Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                                        args := (.var p_l0.1, .imm 1, ()) }
                              fun p_l1 =>
                            phase3StepAst Jstep3.1 trPtr wvPtr p_l0.1 p_l1.1 p.1 p.2.2.1
                              (fun Js_step Js_tk1 sz0 sz1 =>
                                contPair Js_step Js_tk1 p p_l0 p_l1 sz0 sz1))
                           (Expr.jump Jstep3.1 (.var p.1, .var p.2.2.1, ())))
                        (Expr.jump Jstep3.1 (.var p.1, .var p.2.2.1, ())))
                    (Expr.jump Js_exit.1 ()))
                 (Expr.jump Js_exit.1 ()))
              (Expr.jump Js_exit.1 ()))
        Blocks.nil)
    fun Js => Expr.jump Js.1 (.var tk, .imm 0, .var g_len, ())

private theorem phase3Merge_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {Js_g3 : Cont [i32]}
    (hMerge : Γ.Has "kissat_congruence_merge_condeq" congMergeCondeqSpec)
    {maxA : Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs' : ArrVals}
    {scr0 scr3 : List (BitVec 32)} {ws5 ka' kb' : List (BitVec 64)}
    {hp wl' wu' om' da db n0 n1 : BitVec 64}
    {g_len g_cap lit0 lit1 la lb gl3 : BitVec 32} {flp : Bool}
    {R : Mem 64 → Prop} {m8 : Mem 64}
    (hmaxA_lo : 3 ≤ maxA) (hmaxA_hi : maxA ≤ congAndArityMax)
    (hdb' : DenseHdrBounds (((h.set_wlen wl').set_wusable wu').set_oom om'))
    (hcb' : CongCapBounds (((h.set_wlen wl').set_wusable wu').set_oom om'))
    (hcv3 : 3 ≤ h.cur_vars.toNat) (hl0_lt : lit0.toNat < 2 * h.cur_vars.toNat)
    (hneg_eq : litNeg lit0.toNat = lit1.toNat)
    (hgcap_le : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hgl_lo : g_len.toNat ≤ gl3.toNat) (hgl_hi : gl3.toNat ≤ g_cap.toNat)
    (hsc3 : scr3.length = h.scratch_cap.toNat)
    (hpf3 : ∀ idx < g_len.toNat, scr3[idx]? = scr0[idx]?)
    (hsq3 : CongGateSeqOk maxA F_cur h.cur_vars.toNat scr3 gl3.toNat 0)
    (hka'_len : ka'.length = h.max_vars.toNat) (hkb'_len : kb'.length = h.max_vars.toNat)
    (hn0_le : n0.toNat ≤ h.max_vars.toNat) (hn1_le : n1.toNat ≤ h.max_vars.toNat)
    (hna_ok : ∀ k < n0.toNat,
      CondEqElemOk F_cur h.cur_vars.toNat la.toNat (ka'[k]?.getD 0#64))
    (hnb_ok : ∀ k < n1.toNat,
      CondEqElemOk F_cur h.cur_vars.toNat lb.toNat (kb'[k]?.getD 0#64))
    (hflp_st : (flp = true ∧ la = lit1 ∧ lb = lit0 ∧
        da = h.work_stk1 ∧ db = h.work_stk2) ∨
      (flp = false ∧ la = lit0 ∧ lb = lit1 ∧
        da = h.work_stk2 ∧ db = h.work_stk1))
    (hm8 : (Eq ((((h.set_wlen wl').set_wusable wu').set_oom om').toBytes.At hp) ⋆
      array (t := i32) h.flags vs'.flags ⋆ array (t := i8) h.values vs'.values ⋆
      array (t := i32) h.arena vs'.arena ⋆ array (t := i32) h.scratch_buf scr3 ⋆
      array (t := i32) h.tarjan_reach vs'.tarjan_reach ⋆
      array (t := i32) h.watch_vec vs'.watch_vec ⋆ array (t := i32) h.watch_stk vs'.watch_stk ⋆
      array64 h.wsort ws5 ⋆ array64 da ka' ⋆ array64 db kb' ⋆ R) m8)
    (hJs_g3 : ∀ (gl4 : BitVec 32) (scr4 : List (BitVec 32)) (m9 : Mem 64),
      gl3.toNat ≤ gl4.toNat → gl4.toNat ≤ g_cap.toNat →
      scr4.length = h.scratch_cap.toNat →
      (∀ idx < g_len.toNat, scr4[idx]? = scr0[idx]?) →
      CongGateSeqOk maxA F_cur h.cur_vars.toNat scr4 gl4.toNat 0 →
      (Eq ((((h.set_wlen wl').set_wusable wu').set_oom om').toBytes.At hp) ⋆
        array (t := i32) h.flags vs'.flags ⋆ array (t := i8) h.values vs'.values ⋆
        array (t := i32) h.arena vs'.arena ⋆ array (t := i32) h.scratch_buf scr4 ⋆
        array (t := i32) h.tarjan_reach vs'.tarjan_reach ⋆
        array (t := i32) h.watch_vec vs'.watch_vec ⋆
        array (t := i32) h.watch_stk vs'.watch_stk ⋆
        array64 h.wsort ws5 ⋆ array64 da ka' ⋆ array64 db kb' ⋆ R) m9 →
      Js_g3 (gl4, ()) m9) :
    wp Γ Q X (phase3MergeAst hp g_cap gl3 (Js_g3, ()) (la, lb, da, db, flp, ())
      (n0, ()) (n1, ()) (lit0, ())) m8 := by
  let h1 := ((h.set_wlen wl').set_wusable wu').set_oom om'
  have hmv' : h.max_vars.toNat < 2 * Ref.dimacsBound := hdb'.max_vars_lt
  have hcap61 : h.max_vars.toNat < 2 * 2 ^ 60 := by unfold Ref.dimacsBound at hmv'; omega
  have hsc_bd : h1.scratch_cap.toNat < Ref.dimacsBound := by
    have hbd := ite_dimacs_bounds hdb' hcb'
    have hsc' := hbd.2.2.2.2.2.2.2
    unfold Ref.dimacsBound; exact hsc'
  dsimp only [phase3MergeAst]
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_join_state (ts := [i32]) (α := BitVec 32 × List (BitVec 32))
          (fun (gl4, _) => (gl4, ()))
          (fun (gl4, scr4) m9 =>
            gl3.toNat ≤ gl4.toNat ∧ gl4.toNat ≤ g_cap.toNat ∧
            scr4.length = h.scratch_cap.toNat ∧
            (∀ idx < g_len.toNat, scr4[idx]? = scr0[idx]?) ∧
            CongGateSeqOk maxA F_cur h.cur_vars.toNat scr4 gl4.toNat 0 ∧
            (Eq (h1.toBytes.At hp) ⋆ array (t := i32) h.flags vs'.flags ⋆
              array (t := i8) h.values vs'.values ⋆ array (t := i32) h.arena vs'.arena ⋆
              array (t := i32) h.scratch_buf scr4 ⋆
              array (t := i32) h.tarjan_reach vs'.tarjan_reach ⋆
              array (t := i32) h.watch_vec vs'.watch_vec ⋆
              array (t := i32) h.watch_stk vs'.watch_stk ⋆
              array64 h.wsort ws5 ⋆ array64 da ka' ⋆ array64 db kb' ⋆ R) m9)
          (fun _ ⟨gl4, scr4⟩ m9 ⟨a, b, c, d, e, hm9⟩ => by
            rw [Blocks.get_here]; exact hJs_g3 gl4 scr4 m9 a b c d e hm9)
          ?_
        intro Js_g5 hJs_g5
        have hMergeCall : ∀ (pn nn : BitVec 64) (wk1 wk2 : List (BitVec 64)),
            pn.toNat ≤ wk1.length → nn.toNat ≤ wk2.length →
            wk1.length < 2 ^ 61 → wk2.length < 2 ^ 61 →
            (∀ k < pn.toNat, CondEqElemOk F_cur h1.cur_vars.toNat
              (litNeg lit0.toNat) (wk1[k]?.getD 0#64)) →
            (∀ k < nn.toNat, CondEqElemOk F_cur h1.cur_vars.toNat
              lit0.toNat (wk2[k]?.getD 0#64)) →
            (Eq (h1.toBytes.At hp) ⋆ array (t := i32) h.scratch_buf scr3 ⋆
              array64 h.work_stk1 wk1 ⋆ array64 h.work_stk2 wk2 ⋆
              (array (t := i32) h.flags vs'.flags ⋆ array (t := i8) h.values vs'.values ⋆
                array (t := i32) h.arena vs'.arena ⋆
                array (t := i32) h.tarjan_reach vs'.tarjan_reach ⋆
                array (t := i32) h.watch_vec vs'.watch_vec ⋆
                array (t := i32) h.watch_stk vs'.watch_stk ⋆
                array64 h.wsort ws5 ⋆ R)) m8 →
            (∀ (scr' : List (BitVec 32)) (m' : Mem 64),
              (Eq (h1.toBytes.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆
                array64 h.work_stk1 wk1 ⋆ array64 h.work_stk2 wk2 ⋆
                (array (t := i32) h.flags vs'.flags ⋆ array (t := i8) h.values vs'.values ⋆
                  array (t := i32) h.arena vs'.arena ⋆
                  array (t := i32) h.tarjan_reach vs'.tarjan_reach ⋆
                  array (t := i32) h.watch_vec vs'.watch_vec ⋆
                  array (t := i32) h.watch_stk vs'.watch_stk ⋆
                  array64 h.wsort ws5 ⋆ R)) m' →
              (Eq (h1.toBytes.At hp) ⋆ array (t := i32) h.flags vs'.flags ⋆
                array (t := i8) h.values vs'.values ⋆ array (t := i32) h.arena vs'.arena ⋆
                array (t := i32) h.scratch_buf scr' ⋆
                array (t := i32) h.tarjan_reach vs'.tarjan_reach ⋆
                array (t := i32) h.watch_vec vs'.watch_vec ⋆
                array (t := i32) h.watch_stk vs'.watch_stk ⋆
                array64 h.wsort ws5 ⋆ array64 da ka' ⋆ array64 db kb' ⋆ R) m') →
            wp Γ Q X
              (@Expr.call Val Cont [i32] "kissat_congruence_merge_condeq"
                [i64, i32, i64, i64, i32, i32] [i32]
                (.var hp, .var lit0, .var pn, .var nn, .var gl3, .var g_cap, ())
                (fun p => Expr.jump Js_g5 (.var p.1, ())) .auto) m8 := by
          intro pn nn wk1 wk2 hpn hnn hw1 hw2 hpok hnok hm_in h_out
          refine wp_call_of_spec _ _
            (hMerge (hp, lit0, pn, nn, gl3, g_cap, ()) m8 _ X
              ⟨maxA, F_cur, h1, scr3, wk1, wk2,
                array (t := i32) h.flags vs'.flags ⋆ array (t := i8) h.values vs'.values ⋆
                  array (t := i32) h.arena vs'.arena ⋆
                  array (t := i32) h.tarjan_reach vs'.tarjan_reach ⋆
                  array (t := i32) h.watch_vec vs'.watch_vec ⋆
                  array (t := i32) h.watch_stk vs'.watch_stk ⋆ array64 h.wsort ws5 ⋆ R,
                hmaxA_lo, hmaxA_hi, hdb'.max_vars_lt, hdb'.cur_vars_le, hsc_bd, hcv3,
                hl0_lt, hsc3, hgcap_le, hpn, hnn, hw1, hw2, hpok, hnok, hsq3,
                (by dsimp only [h1]
                    rw [show (((h.set_wlen wl').set_wusable wu').set_oom om').At hp =
                      (((h.set_wlen wl').set_wusable wu').set_oom om').toBytes.At hp from rfl]
                    exact hm_in),
                fun ret scr' m9 hscr' hret_bd hpf_m hsq' hm9 => by
                  dsimp only at hm9 ⊢
                  obtain ⟨hret_lo, hret_hi⟩ := hret_bd hgl_hi
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact hJs_g5 (ret, scr') m9
                        ⟨hret_lo, hret_hi, hscr',
                          ite_scr_prefix_trans hgl_lo hpf3 hpf_m, hsq',
                          h_out scr' m9 (by dsimp only [h1] at hm9; exact hm9)⟩⟩)
        rcases hflp_st with
            ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
        · sym =>
            fsteps_nogrp
            ftactic =>
              refine hMergeCall n0 n1 ka' kb'
                (by rw [hka'_len]; exact hn0_le) (by rw [hkb'_len]; exact hn1_le)
                (by rw [hka'_len]; exact hcap61) (by rw [hkb'_len]; exact hcap61)
                (fun k hk => by rw [hneg_eq]; exact hna_ok k hk) hnb_ok
                (by framecalc) (fun _ _ hm => by framecalc)
        · sym =>
            fsteps_nogrp
            ftactic =>
              refine hMergeCall n1 n0 kb' ka'
                (by rw [hkb'_len]; exact hn1_le) (by rw [hka'_len]; exact hn0_le)
                (by rw [hkb'_len]; exact hcap61) (by rw [hka'_len]; exact hcap61)
                (fun k hk => by rw [hneg_eq]; exact hnb_ok k hk) hna_ok
                (by framecalc) (fun _ _ hm => by framecalc)
    · ftactic =>
        exact hJs_g3 gl3 scr3 m8 (Nat.le_refl _) hgl_hi hsc3 hpf3 hsq3 (by framecalc)

private noncomputable abbrev phase3Pair2Ast (Js_g1 : Cont [i32])
    (hp wsortPtr mv : BitVec 64) (g_cap gl3 lit0 : BitVec 32)
    (la lb : BitVec 32) (da db : BitVec 64) (flp : Bool) (n0 : BitVec 64) :
    Expr Val Cont [i32] :=
  @Expr.call Val Cont [i32] "kissat_congruence_copy_condbin" [i64, i32, i64, i64] [i64]
    (.var hp, .var lb, .var wsortPtr, .var mv, ()) (fun p_6 =>
    Expr.group (sig := [[i32]])
      (fun _Js_5 => Blocks.cons (fun p => Expr.jump Js_g1 (.var p.1, ())) Blocks.nil)
      fun Js_g2 =>
      qC64 .ugt (.var p_6.1) (.imm 1) fun r_2 =>
      Expr.jnz r_2
        (@Expr.call Val Cont [i32] "kissat_congruence_extract_condeq"
          [i64, i64, i64, i64] [i64]
          (.var wsortPtr, .var p_6.1, .var db, .var mv, ()) (fun p_8 =>
          Expr.group (sig := [[i32]])
            (fun _Js_5 => Blocks.cons (fun p => Expr.jump Js_g2.1 (.var p.1, ())) Blocks.nil)
            fun Js_g3 =>
            phase3MergeAst hp g_cap gl3 Js_g3
              (la, lb, da, db, flp, ()) (n0, ()) p_8 (lit0, ())) .auto)
        (Expr.jump Js_g2.1 (.var gl3, ()))) .auto

private theorem phase3Pair2_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {Js_g1 : Cont [i32]}
    (hCopy : Γ.Has "kissat_congruence_copy_condbin" congCopyCondbinSpec)
    (hEx : Γ.Has "kissat_congruence_extract_condeq" congExtractCondeqSpec)
    (hMerge : Γ.Has "kissat_congruence_merge_condeq" congMergeCondeqSpec)
    {maxA : Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs' : ArrVals}
    {scr0 scr3 : List (BitVec 32)} {ws4 ka' kb : List (BitVec 64)}
    {hp wl' wu' om' da db n0 : BitVec 64}
    {g_len g_cap lit0 lit1 la lb gl3 : BitVec 32} {flp : Bool}
    {R : Mem 64 → Prop} {m6 : Mem 64}
    (hmaxA_lo : 3 ≤ maxA) (hmaxA_hi : maxA ≤ congAndArityMax)
    (hdb' : DenseHdrBounds (((h.set_wlen wl').set_wusable wu').set_oom om'))
    (hcb' : CongCapBounds (((h.set_wlen wl').set_wusable wu').set_oom om'))
    (hlen' : ArrLensOk (((h.set_wlen wl').set_wusable wu').set_oom om') congExtractItesArrs vs')
    (har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs'.arena)
    (hdw' : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl'.toNat
      vs'.arena vs'.watch_vec vs'.watch_stk)
    (hvs : CongValsSound F_cur h.cur_vars.toNat vs'.values)
    (hcl0 : h.cur_level = 0#64) (hdm : ¬h.dense_mode = 0#64) (hcv3 : 3 ≤ h.cur_vars.toNat)
    (hl0_lt : lit0.toNat < 2 * h.cur_vars.toNat) (hlb_lt : lb.toNat < 2 * h.cur_vars.toNat)
    (hneg_eq : litNeg lit0.toNat = lit1.toNat)
    (hgcap_le : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hgl_lo : g_len.toNat ≤ gl3.toNat) (hgl_hi : gl3.toNat ≤ g_cap.toNat)
    (hsc3 : scr3.length = h.scratch_cap.toNat)
    (hpf3 : ∀ idx < g_len.toNat, scr3[idx]? = scr0[idx]?)
    (hsq3 : CongGateSeqOk maxA F_cur h.cur_vars.toNat scr3 gl3.toNat 0)
    (hws4 : ws4.length = h.max_vars.toNat)
    (hka'_len : ka'.length = h.max_vars.toNat) (hkb_len : kb.length = h.max_vars.toNat)
    (hn0_le : n0.toNat ≤ h.max_vars.toNat)
    (hna_ok : ∀ k < n0.toNat,
      CondEqElemOk F_cur h.cur_vars.toNat la.toNat (ka'[k]?.getD 0#64))
    (hflp_st : (flp = true ∧ la = lit1 ∧ lb = lit0 ∧
        da = h.work_stk1 ∧ db = h.work_stk2) ∨
      (flp = false ∧ la = lit0 ∧ lb = lit1 ∧
        da = h.work_stk2 ∧ db = h.work_stk1))
    (hm6 : (Eq ((((h.set_wlen wl').set_wusable wu').set_oom om').toBytes.At hp) ⋆
      array (t := i32) h.flags vs'.flags ⋆ array (t := i8) h.values vs'.values ⋆
      array (t := i32) h.arena vs'.arena ⋆ array (t := i32) h.scratch_buf scr3 ⋆
      array (t := i32) h.tarjan_reach vs'.tarjan_reach ⋆
      array (t := i32) h.watch_vec vs'.watch_vec ⋆ array (t := i32) h.watch_stk vs'.watch_stk ⋆
      array64 h.wsort ws4 ⋆ array64 da ka' ⋆ array64 db kb ⋆ R) m6)
    (hJs_g1 : ∀ (gl4 : BitVec 32) (scr4 : List (BitVec 32))
        (ws4' kb' : List (BitVec 64)) (m7 : Mem 64),
      gl3.toNat ≤ gl4.toNat → gl4.toNat ≤ g_cap.toNat → scr4.length = h.scratch_cap.toNat →
      (∀ idx < g_len.toNat, scr4[idx]? = scr0[idx]?) →
      CongGateSeqOk maxA F_cur h.cur_vars.toNat scr4 gl4.toNat 0 →
      ws4'.length = h.max_vars.toNat → kb'.length = h.max_vars.toNat →
      (Eq ((((h.set_wlen wl').set_wusable wu').set_oom om').toBytes.At hp) ⋆
        array (t := i32) h.flags vs'.flags ⋆ array (t := i8) h.values vs'.values ⋆
        array (t := i32) h.arena vs'.arena ⋆ array (t := i32) h.scratch_buf scr4 ⋆
        array (t := i32) h.tarjan_reach vs'.tarjan_reach ⋆
        array (t := i32) h.watch_vec vs'.watch_vec ⋆ array (t := i32) h.watch_stk vs'.watch_stk ⋆
        array64 h.wsort ws4' ⋆ array64 da ka' ⋆ array64 db kb' ⋆ R) m7 →
      Js_g1 (gl4, ()) m7) :
    wp Γ Q X (phase3Pair2Ast Js_g1 hp h.wsort h.max_vars g_cap gl3 lit0 la lb da db flp n0)
      m6 := by
  let h1 := ((h.set_wlen wl').set_wusable wu').set_oom om'
  have hmv' : h.max_vars.toNat < 2 * Ref.dimacsBound := hdb'.max_vars_lt
  have hcap61 : h1.max_vars.toNat < 2 ^ 61 := by
    change h.max_vars.toNat < 2 ^ 61; unfold Ref.dimacsBound at hmv'; omega
  have hCopyLen : ArrLensOk h1 congCopyCondbinArrs vs' := fun _ ha =>
    hlen' _ (congCopyCondbinArrs_sub_extractItes ha)
  have hmws' := ite_denseWatchesInv_to_mode hdm hdw'
  dsimp only [phase3Pair2Ast]
  refine wp_call_of_spec _ _
    (hCopy (hp, lb, h.wsort, h.max_vars, ()) m6 _ X
      ⟨F_cur, h1, vs', ws4,
        array (t := i32) h.flags vs'.flags ⋆ array (t := i32) h.scratch_buf scr3 ⋆
          array (t := i32) h.tarjan_reach vs'.tarjan_reach ⋆
          array64 da ka' ⋆ array64 db kb ⋆ R,
        hdb', hCopyLen, har, hmws', hvs, hcl0, hdm, hlb_lt, hws4, hcap61,
        (by dsimp only [congCopyCondbinArrs, ArrSet.cons, ArrSet.nil, arrAtom, h1]
            rw [show (((h.set_wlen wl').set_wusable wu').set_oom om').At hp =
              (((h.set_wlen wl').set_wusable wu').set_oom om').toBytes.At hp from rfl]
            framecalc),
        fun m1 ws5 m7 hws5 hm1_le hsort1 helms1 hm7 => by
          dsimp only [congCopyCondbinArrs, ArrSet.cons, ArrSet.nil, arrAtom, h1] at hm7 ⊢
          rw [show (((h.set_wlen wl').set_wusable wu').set_oom om').At hp =
            (((h.set_wlen wl').set_wusable wu').set_oom om').toBytes.At hp from rfl] at hm7
          refine wp_join_state (ts := [i32])
            (α := BitVec 32 × List (BitVec 32) × List (BitVec 64))
            (fun (gl4, _, _) => (gl4, ()))
            (fun (gl4, scr4, kb') m8 =>
              gl3.toNat ≤ gl4.toNat ∧ gl4.toNat ≤ g_cap.toNat ∧
              scr4.length = h.scratch_cap.toNat ∧
              (∀ idx < g_len.toNat, scr4[idx]? = scr0[idx]?) ∧
              CongGateSeqOk maxA F_cur h.cur_vars.toNat scr4 gl4.toNat 0 ∧
              kb'.length = h.max_vars.toNat ∧
              (Eq (h1.toBytes.At hp) ⋆ array (t := i32) h.flags vs'.flags ⋆
                array (t := i8) h.values vs'.values ⋆ array (t := i32) h.arena vs'.arena ⋆
                array (t := i32) h.scratch_buf scr4 ⋆
                array (t := i32) h.tarjan_reach vs'.tarjan_reach ⋆
                array (t := i32) h.watch_vec vs'.watch_vec ⋆
                array (t := i32) h.watch_stk vs'.watch_stk ⋆
                array64 h.wsort ws5 ⋆ array64 da ka' ⋆ array64 db kb' ⋆ R) m8)
            (fun _ ⟨gl4, scr4, kb'⟩ m8 ⟨a, b, c, d, e, f, hm8⟩ => by
              rw [Blocks.get_here]; exact hJs_g1 gl4 scr4 ws5 kb' m8 a b c d e hws5 f hm8)
            ?_
          intro Js_g2 hJs_g2
          have hws5_61 : ws5.length < 2 ^ 61 := by rw [hws5]; exact hcap61
          have hm1_ws5 : m1.toNat ≤ ws5.length := by rw [hws5]; exact hm1_le
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine wp_call_of_spec _ _
                  (hEx (h.wsort, m1, db, h.max_vars, ()) m7 _ X
                    ⟨F_cur, h1.cur_vars.toNat, lb.toNat, ws5, kb,
                      Eq (h1.toBytes.At hp) ⋆ array (t := i32) h.flags vs'.flags ⋆
                        array (t := i8) h.values vs'.values ⋆ array (t := i32) h.arena vs'.arena ⋆
                        array (t := i32) h.scratch_buf scr3 ⋆
                        array (t := i32) h.tarjan_reach vs'.tarjan_reach ⋆
                        array (t := i32) h.watch_vec vs'.watch_vec ⋆
                        array (t := i32) h.watch_stk vs'.watch_stk ⋆ array64 da ka' ⋆ R,
                      hm1_ws5, hws5_61, hsort1, helms1, hkb_len, hcap61, (by framecalc),
                      fun n1 kb' m8 hkb'_len hn1_le hnb_ok hm8 => by
                        dsimp only at hm8 ⊢
                        refine wp_join_state (ts := [i32])
                          (α := BitVec 32 × List (BitVec 32)) (fun (gl4, _) => (gl4, ()))
                          (fun (gl4, scr4) m9 =>
                            gl3.toNat ≤ gl4.toNat ∧ gl4.toNat ≤ g_cap.toNat ∧
                            scr4.length = h.scratch_cap.toNat ∧
                            (∀ idx < g_len.toNat, scr4[idx]? = scr0[idx]?) ∧
                            CongGateSeqOk maxA F_cur h.cur_vars.toNat scr4 gl4.toNat 0 ∧
                            (Eq (h1.toBytes.At hp) ⋆ array (t := i32) h.flags vs'.flags ⋆
                              array (t := i8) h.values vs'.values ⋆
                              array (t := i32) h.arena vs'.arena ⋆
                              array (t := i32) h.scratch_buf scr4 ⋆
                              array (t := i32) h.tarjan_reach vs'.tarjan_reach ⋆
                              array (t := i32) h.watch_vec vs'.watch_vec ⋆
                              array (t := i32) h.watch_stk vs'.watch_stk ⋆
                              array64 h.wsort ws5 ⋆ array64 da ka' ⋆ array64 db kb' ⋆ R) m9)
                          (fun _ ⟨gl4, scr4⟩ m9 ⟨a, b, c, d, e, hm9⟩ => by
                            rw [Blocks.get_here]
                            exact hJs_g2 (gl4, scr4, kb') m9 ⟨a, b, c, d, e, hkb'_len, hm9⟩)
                          ?_
                        intro Js_g3 hJs_g3
                        exact phase3Merge_wp hMerge hmaxA_lo hmaxA_hi hdb' hcb' hcv3
                          hl0_lt hneg_eq hgcap_le hgl_lo hgl_hi hsc3 hpf3 hsq3
                          hka'_len hkb'_len hn0_le hn1_le hna_ok hnb_ok hflp_st
                          (by framecalc)
                          (fun gl4 scr4 m9 a b c d e hm9 =>
                            hJs_g3 (gl4, scr4) m9 ⟨a, b, c, d, e, hm9⟩)⟩)
            · ftactic =>
                exact hJs_g2 (gl3, scr3, kb) m7
                  ⟨Nat.le_refl _, hgl_hi, hsc3, hpf3, hsq3, hkb_len, by framecalc⟩⟩)

private theorem phase3Pair_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {Jstep3 : Cont [i64, i32]}
    (hCopy : Γ.Has "kissat_congruence_copy_condbin" congCopyCondbinSpec)
    (hEx : Γ.Has "kissat_congruence_extract_condeq" congExtractCondeqSpec)
    (hMerge : Γ.Has "kissat_congruence_merge_condeq" congMergeCondeqSpec)
    {maxA : Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs' : ArrVals}
    {scr0 scr3 : List (BitVec 32)} {ws3 k1_3 k2_3 : List (BitVec 64)}
    {hp wl' wu' om' tk3 : BitVec 64} {g_len g_cap lit0 lit1 sz0 sz1 gl3 : BitVec 32}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    (hmaxA_lo : 3 ≤ maxA) (hmaxA_hi : maxA ≤ congAndArityMax)
    (hdb' : DenseHdrBounds (((h.set_wlen wl').set_wusable wu').set_oom om'))
    (hcb' : CongCapBounds (((h.set_wlen wl').set_wusable wu').set_oom om'))
    (hlen' : ArrLensOk (((h.set_wlen wl').set_wusable wu').set_oom om') congExtractItesArrs vs')
    (har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs'.arena)
    (hdw' : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl'.toNat
      vs'.arena vs'.watch_vec vs'.watch_stk)
    (hvs : CongValsSound F_cur h.cur_vars.toNat vs'.values)
    (hcl0 : h.cur_level = 0#64) (hdm : ¬h.dense_mode = 0#64)
    (hcv3 : 3 ≤ h.cur_vars.toNat)
    (hl0_lt : lit0.toNat < 2 * h.cur_vars.toNat) (hl1_lt : lit1.toNat < 2 * h.cur_vars.toNat)
    (hneg_eq : litNeg lit0.toNat = lit1.toNat)
    (hgcap_le : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hgl_lo : g_len.toNat ≤ gl3.toNat) (hgl_hi : gl3.toNat ≤ g_cap.toNat)
    (hsc3 : scr3.length = h.scratch_cap.toNat)
    (hpf3 : ∀ idx < g_len.toNat, scr3[idx]? = scr0[idx]?)
    (hsq3 : CongGateSeqOk maxA F_cur h.cur_vars.toNat scr3 gl3.toNat 0)
    (hws3 : ws3.length = h.max_vars.toNat)
    (hk1_3 : k1_3.length = h.max_vars.toNat)
    (hk2_3 : k2_3.length = h.max_vars.toNat)
    (hm3 : (Eq ((((h.set_wlen wl').set_wusable wu').set_oom om').toBytes.At hp) ⋆
      array (t := i32) h.flags vs'.flags ⋆ array (t := i8) h.values vs'.values ⋆
      array (t := i32) h.arena vs'.arena ⋆ array (t := i32) h.scratch_buf scr3 ⋆
      array (t := i32) h.tarjan_reach vs'.tarjan_reach ⋆
      array (t := i32) h.watch_vec vs'.watch_vec ⋆ array (t := i32) h.watch_stk vs'.watch_stk ⋆
      array64 h.wsort ws3 ⋆ array64 h.work_stk1 k1_3 ⋆ array64 h.work_stk2 k2_3 ⋆ R) m3)
    (hJstep3 : ∀ (tk4 : BitVec 64) (gl4 : BitVec 32) (scr4 : List (BitVec 32))
        (ws4 k1_4 k2_4 : List (BitVec 64)) (m4 : Mem 64),
      gl3.toNat ≤ gl4.toNat → gl4.toNat ≤ g_cap.toNat → scr4.length = h.scratch_cap.toNat →
      (∀ idx < g_len.toNat, scr4[idx]? = scr0[idx]?) →
      CongGateSeqOk maxA F_cur h.cur_vars.toNat scr4 gl4.toNat 0 →
      ws4.length = h.max_vars.toNat → k1_4.length = h.max_vars.toNat →
      k2_4.length = h.max_vars.toNat →
      (Eq ((((h.set_wlen wl').set_wusable wu').set_oom om').toBytes.At hp) ⋆
        array (t := i32) h.flags vs'.flags ⋆ array (t := i8) h.values vs'.values ⋆
        array (t := i32) h.arena vs'.arena ⋆ array (t := i32) h.scratch_buf scr4 ⋆
        array (t := i32) h.tarjan_reach vs'.tarjan_reach ⋆
        array (t := i32) h.watch_vec vs'.watch_vec ⋆ array (t := i32) h.watch_stk vs'.watch_stk ⋆
        array64 h.wsort ws4 ⋆ array64 h.work_stk1 k1_4 ⋆ array64 h.work_stk2 k2_4 ⋆ R) m4 →
      Jstep3 (tk4, gl4, ()) m4) :
    wp Γ Q X
      (phase3PairAst Jstep3 hp h.wsort h.work_stk1 h.work_stk2 h.max_vars g_cap
        lit0 lit1 sz0 sz1 tk3 gl3 (lit0, ())) m3 := by
  let h1 := ((h.set_wlen wl').set_wusable wu').set_oom om'
  have hmv' : h.max_vars.toNat < 2 * Ref.dimacsBound := hdb'.max_vars_lt
  have hcv' : h.cur_vars.toNat ≤ h.max_vars.toNat := hdb'.cur_vars_le
  have ⟨hfl'_len, hva'_len, har'_len, hsc'_len, htr'_len, hwv'_len, hws'_len,
      hwr'_len, hk1'_len, hk2'_len⟩ := ite_arrLensOk_gets hlen'
  dsimp only [phase3PairAst, phase3PairPreAst, phase3MergeAst]
  refine wp_join_state (ts := [i64, i32])
    (α := BitVec 64 × BitVec 32 × List (BitVec 32) ×
      List (BitVec 64) × List (BitVec 64) × List (BitVec 64))
    (fun (tk4, gl4, _, _, _, _) => (tk4, gl4, ()))
    (fun (tk4, gl4, scr4, ws4, k1_4, k2_4) m4 =>
      gl3.toNat ≤ gl4.toNat ∧ gl4.toNat ≤ g_cap.toNat ∧ scr4.length = h.scratch_cap.toNat ∧
      (∀ idx < g_len.toNat, scr4[idx]? = scr0[idx]?) ∧
      CongGateSeqOk maxA F_cur h.cur_vars.toNat scr4 gl4.toNat 0 ∧
      ws4.length = h.max_vars.toNat ∧ k1_4.length = h.max_vars.toNat ∧
      k2_4.length = h.max_vars.toNat ∧
      (Eq (h1.toBytes.At hp) ⋆ array (t := i32) h.flags vs'.flags ⋆
        array (t := i8) h.values vs'.values ⋆ array (t := i32) h.arena vs'.arena ⋆
        array (t := i32) h.scratch_buf scr4 ⋆ array (t := i32) h.tarjan_reach vs'.tarjan_reach ⋆
        array (t := i32) h.watch_vec vs'.watch_vec ⋆ array (t := i32) h.watch_stk vs'.watch_stk ⋆
        array64 h.wsort ws4 ⋆ array64 h.work_stk1 k1_4 ⋆ array64 h.work_stk2 k2_4 ⋆ R) m4)
    (fun _ ⟨tk4, gl4, scr4, ws4, k1_4, k2_4⟩ m4 ⟨a, b, c, d, e, f, g, hh, hm4⟩ => by
      rw [Blocks.get_here]; exact hJstep3 tk4 gl4 scr4 ws4 k1_4 k2_4 m4 a b c d e f g hh hm4)
    ?_
  intro Js_sz hJs_sz
  refine wp_join_state (ts := ([] : List Ty)) (α := Unit) (fun _ => ()) (fun _ m4 => m4 = m3)
    ?_ ?_
  · rintro _ ⟨⟩ m4 hm4; rw [hm4, Blocks.get_here]
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hJs_sz (tk3 + 1#64, gl3, scr3, ws3, k1_3, k2_3) m3
          ⟨Nat.le_refl _, hgl_hi, hsc3, hpf3, hsq3, hws3, hk1_3, hk2_3, hm3⟩
  · intro Js_sz_tk1 hJs_sz_tk1
    sym =>
      fsteps_nogrp
      · ftactic => exact hJs_sz_tk1 () m3 rfl
      · ftactic => exact hJs_sz_tk1 () m3 rfl
      · ftactic =>
          let tk_new := tk3 + 1#64 + BitVec.setWidth 64 sz0 + BitVec.setWidth 64 sz1
          refine wp_join_state (ts := [i32, i32, i64, i64, .bool])
            (α := BitVec 32 × BitVec 32 × BitVec 64 × BitVec 64 × Bool ×
              List (BitVec 64) × List (BitVec 64))
            (fun (la, lb, da, db, flp, _, _) => (la, lb, da, db, flp, ()))
            (fun (la, lb, da, db, flp, ka, kb) m4 =>
              m4 = m3 ∧ ka.length = h.max_vars.toNat ∧ kb.length = h.max_vars.toNat ∧
              la.toNat < 2 * h.cur_vars.toNat ∧ lb.toNat < 2 * h.cur_vars.toNat ∧
              litNeg la.toNat = lb.toNat ∧
              ((flp = true ∧ la = lit1 ∧ lb = lit0 ∧
                  da = h.work_stk1 ∧ db = h.work_stk2 ∧ ka = k1_3 ∧ kb = k2_3) ∨
               (flp = false ∧ la = lit0 ∧ lb = lit1 ∧
                  da = h.work_stk2 ∧ db = h.work_stk1 ∧ ka = k2_3 ∧ kb = k1_3)))
            ?_ ?_
          · rintro _ ⟨la, lb, da, db, flp, ka, kb⟩ m4
              ⟨hm4_eq, hka_len, hkb_len, hla_lt, hlb_lt, hneg_ab, hflp_st⟩
            subst hm4_eq
            rw [Blocks.get_here]; dsimp only
            have hCopyLen : ArrLensOk h1 congCopyCondbinArrs vs' := fun _ ha =>
              hlen' _ (congCopyCondbinArrs_sub_extractItes ha)
            have hmws' : ModeWatchesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat h1.wlen.toNat
                h1.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk :=
              ite_denseWatchesInv_to_mode hdm hdw'
            have hcap61 : h1.max_vars.toNat < 2 ^ 61 := by
              change h.max_vars.toNat < 2 ^ 61
              unfold Ref.dimacsBound at hmv'; omega
            refine wp_call_of_spec _ _
              (hCopy (hp, la, h.wsort, h.max_vars, ()) m4 _ X
                ⟨F_cur, h1, vs', ws3,
                  array (t := i32) h.flags vs'.flags ⋆ array (t := i32) h.scratch_buf scr3 ⋆
                    array (t := i32) h.tarjan_reach vs'.tarjan_reach ⋆
                    array64 h.work_stk1 k1_3 ⋆ array64 h.work_stk2 k2_3 ⋆ R,
                  hdb', hCopyLen, har, hmws', hvs, hcl0, hdm, hla_lt, hws3, hcap61,
                  (by dsimp only [congCopyCondbinArrs, ArrSet.cons, ArrSet.nil, arrAtom, h1]
                      rw [show (((h.set_wlen wl').set_wusable wu').set_oom om').At hp =
                          (((h.set_wlen wl').set_wusable wu').set_oom om').toBytes.At hp from rfl]
                      framecalc),
                  fun m0 ws4 m5 hws4 hm0_le hsort0 helms0 hm5 => by
                    dsimp only [congCopyCondbinArrs, ArrSet.cons, ArrSet.nil, arrAtom, h1] at hm5 ⊢
                    rw [show (((h.set_wlen wl').set_wusable wu').set_oom om').At hp =
                        (((h.set_wlen wl').set_wusable wu').set_oom om').toBytes.At hp from rfl]
                      at hm5
                    refine wp_join_state (ts := [i32])
                      (α := BitVec 32 × List (BitVec 32) ×
                        List (BitVec 64) × List (BitVec 64) × List (BitVec 64))
                      (fun (gl4, _, _, _, _) => (gl4, ()))
                      (fun (gl4, scr4, ws4', k1_4, k2_4) m6 =>
                        gl3.toNat ≤ gl4.toNat ∧ gl4.toNat ≤ g_cap.toNat ∧
                        scr4.length = h.scratch_cap.toNat ∧
                        (∀ idx < g_len.toNat, scr4[idx]? = scr0[idx]?) ∧
                        CongGateSeqOk maxA F_cur h.cur_vars.toNat scr4 gl4.toNat 0 ∧
                        ws4'.length = h.max_vars.toNat ∧ k1_4.length = h.max_vars.toNat ∧
                        k2_4.length = h.max_vars.toNat ∧
                        (Eq (h1.toBytes.At hp) ⋆ array (t := i32) h.flags vs'.flags ⋆
                          array (t := i8) h.values vs'.values ⋆ array (t := i32) h.arena vs'.arena ⋆
                          array (t := i32) h.scratch_buf scr4 ⋆
                          array (t := i32) h.tarjan_reach vs'.tarjan_reach ⋆
                          array (t := i32) h.watch_vec vs'.watch_vec ⋆
                          array (t := i32) h.watch_stk vs'.watch_stk ⋆
                          array64 h.wsort ws4' ⋆ array64 h.work_stk1 k1_4 ⋆
                          array64 h.work_stk2 k2_4 ⋆ R) m6)
                      (fun _ ⟨gl4, scr4, ws4', k1_4, k2_4⟩ m6
                          ⟨a, b, c, d, e, f, g, hh, hm6⟩ => by
                        rw [Blocks.get_here]
                        exact hJs_sz (tk_new, gl4, scr4, ws4', k1_4, k2_4) m6
                          ⟨a, b, c, d, e, f, g, hh, hm6⟩)
                      ?_
                    intro Js_g hJs_g
                    have hJs_ab : ∀ (gl4 : BitVec 32) (scr4 : List (BitVec 32))
                        (ws4' ka' kb' : List (BitVec 64)) (m6 : Mem 64),
                        gl3.toNat ≤ gl4.toNat → gl4.toNat ≤ g_cap.toNat →
                        scr4.length = h.scratch_cap.toNat →
                        (∀ idx < g_len.toNat, scr4[idx]? = scr0[idx]?) →
                        CongGateSeqOk maxA F_cur h.cur_vars.toNat scr4 gl4.toNat 0 →
                        ws4'.length = h.max_vars.toNat → ka'.length = h.max_vars.toNat →
                        kb'.length = h.max_vars.toNat →
                        (Eq (h1.toBytes.At hp) ⋆ array (t := i32) h.flags vs'.flags ⋆
                          array (t := i8) h.values vs'.values ⋆ array (t := i32) h.arena vs'.arena ⋆
                          array (t := i32) h.scratch_buf scr4 ⋆
                          array (t := i32) h.tarjan_reach vs'.tarjan_reach ⋆
                          array (t := i32) h.watch_vec vs'.watch_vec ⋆
                          array (t := i32) h.watch_stk vs'.watch_stk ⋆
                          array64 h.wsort ws4' ⋆ array64 da ka' ⋆ array64 db kb' ⋆ R) m6 →
                        Js_g (gl4, ()) m6 := by
                      intro gl4 scr4 ws4' ka' kb' m6 a b c d e f g hh hm6
                      rcases hflp_st with ⟨_, _, _, rfl, rfl, _, _⟩ | ⟨_, _, _, rfl, rfl, _, _⟩
                      · exact hJs_g (gl4, scr4, ws4', ka', kb') m6
                          ⟨a, b, c, d, e, f, g, hh, hm6⟩
                      · exact hJs_g (gl4, scr4, ws4', kb', ka') m6
                          ⟨a, b, c, d, e, f, hh, g, by framecalc⟩
                    have hm5_ab : (Eq (h1.toBytes.At hp) ⋆ array (t := i32) h.flags vs'.flags ⋆
                        array (t := i8) h.values vs'.values ⋆ array (t := i32) h.arena vs'.arena ⋆
                        array (t := i32) h.scratch_buf scr3 ⋆
                        array (t := i32) h.tarjan_reach vs'.tarjan_reach ⋆
                        array (t := i32) h.watch_vec vs'.watch_vec ⋆
                        array (t := i32) h.watch_stk vs'.watch_stk ⋆
                        array64 h.wsort ws4 ⋆ array64 da ka ⋆ array64 db kb ⋆ R) m5 := by
                      rcases hflp_st with
                          ⟨_, _, _, rfl, rfl, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, rfl, rfl⟩ <;>
                        framecalc
                    have hws4_61 : ws4.length < 2 ^ 61 := by rw [hws4]; exact hcap61
                    have hm0_ws4 : m0.toNat ≤ ws4.length := by rw [hws4]; exact hm0_le
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          refine wp_call_of_spec _ _
                            (hEx (h.wsort, m0, da, h.max_vars, ()) m5 _ X
                              ⟨F_cur, h1.cur_vars.toNat, la.toNat, ws4, ka,
                                Eq (h1.toBytes.At hp) ⋆ array (t := i32) h.flags vs'.flags ⋆
                                  array (t := i8) h.values vs'.values ⋆
                                  array (t := i32) h.arena vs'.arena ⋆
                                  array (t := i32) h.scratch_buf scr3 ⋆
                                  array (t := i32) h.tarjan_reach vs'.tarjan_reach ⋆
                                  array (t := i32) h.watch_vec vs'.watch_vec ⋆
                                  array (t := i32) h.watch_stk vs'.watch_stk ⋆
                                  array64 db kb ⋆ R,
                                hm0_ws4, hws4_61, hsort0, helms0, hka_len, hcap61,
                                (by framecalc),
                                fun n0 ka' m6 hka'_len hn0_le hna_ok hm6 => by
                                  dsimp only at hm6 ⊢
                                  refine wp_join_state (ts := [i32])
                                    (α := BitVec 32 × List (BitVec 32) ×
                                      List (BitVec 64) × List (BitVec 64))
                                    (fun (gl4, _, _, _) => (gl4, ()))
                                    (fun (gl4, scr4, ws4', kb') m7 =>
                                      gl3.toNat ≤ gl4.toNat ∧ gl4.toNat ≤ g_cap.toNat ∧
                                      scr4.length = h.scratch_cap.toNat ∧
                                      (∀ idx < g_len.toNat, scr4[idx]? = scr0[idx]?) ∧
                                      CongGateSeqOk maxA F_cur h.cur_vars.toNat scr4 gl4.toNat 0 ∧
                                      ws4'.length = h.max_vars.toNat ∧
                                      kb'.length = h.max_vars.toNat ∧
                                      (Eq (h1.toBytes.At hp) ⋆ array (t := i32) h.flags vs'.flags ⋆
                                        array (t := i8) h.values vs'.values ⋆
                                        array (t := i32) h.arena vs'.arena ⋆
                                        array (t := i32) h.scratch_buf scr4 ⋆
                                        array (t := i32) h.tarjan_reach vs'.tarjan_reach ⋆
                                        array (t := i32) h.watch_vec vs'.watch_vec ⋆
                                        array (t := i32) h.watch_stk vs'.watch_stk ⋆
                                        array64 h.wsort ws4' ⋆ array64 da ka' ⋆
                                        array64 db kb' ⋆ R) m7)
                                    (fun _ ⟨gl4, scr4, ws4', kb'⟩ m7
                                        ⟨a, b, c, d, e, f, g, hm7⟩ => by
                                      rw [Blocks.get_here]
                                      exact hJs_ab gl4 scr4 ws4' ka' kb' m7
                                        a b c d e f hka'_len g hm7)
                                    ?_
                                  intro Js_g1 hJs_g1
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hflp_st2 : (flp = true ∧ la = lit1 ∧ lb = lit0 ∧
                                            da = h.work_stk1 ∧ db = h.work_stk2) ∨
                                            (flp = false ∧ la = lit0 ∧ lb = lit1 ∧
                                              da = h.work_stk2 ∧ db = h.work_stk1) := by
                                          rcases hflp_st with ⟨a, b, c, d, e, _, _⟩ |
                                              ⟨a, b, c, d, e, _, _⟩
                                          · exact Or.inl ⟨a, b, c, d, e⟩
                                          · exact Or.inr ⟨a, b, c, d, e⟩
                                        exact phase3Pair2_wp hCopy hEx hMerge hmaxA_lo hmaxA_hi hdb'
                                          hcb' hlen' har hdw' hvs hcl0 hdm hcv3 hl0_lt hlb_lt
                                          hneg_eq hgcap_le hgl_lo hgl_hi hsc3 hpf3 hsq3
                                          hws4 hka'_len
                                          hkb_len hn0_le hna_ok hflp_st2 (by framecalc)
                                          (fun gl4 scr4 ws4' kb' m7 a b c d e f g hm7 =>
                                            hJs_g1 (gl4, scr4, ws4', kb') m7
                                              ⟨a, b, c, d, e, f, g, hm7⟩)
                                    · ftactic =>
                                        exact hJs_g1 (gl3, scr3, ws4, kb) m6
                                          ⟨Nat.le_refl _, hgl_hi, hsc3, hpf3, hsq3,
                                            hws4, hkb_len, by framecalc⟩⟩)
                      · ftactic =>
                          exact hJs_g (gl3, scr3, ws4, k1_3, k2_3) m5
                            ⟨Nat.le_refl _, hgl_hi, hsc3, hpf3, hsq3, hws4, hk1_3, hk2_3,
                              by dsimp only [h1]; framecalc⟩⟩)
          · intro Js_p hJs_p
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact hJs_p (lit1, lit0, h.work_stk1, h.work_stk2, true, k1_3, k2_3) m3
                    ⟨rfl, hk1_3, hk2_3, hl1_lt, hl0_lt,
                      by rw [← hneg_eq, litNeg_invol],
                      Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
              · ftactic =>
                  exact hJs_p (lit0, lit1, h.work_stk2, h.work_stk1, false, k2_3, k1_3) m3
                    ⟨rfl, hk2_3, hk1_3, hl0_lt, hl1_lt, hneg_eq,
                      Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem phase3Step_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {Jstep3 : Cont [i64, i32]}
    (hCopy : Γ.Has "kissat_congruence_copy_condbin" congCopyCondbinSpec)
    (hEx : Γ.Has "kissat_congruence_extract_condeq" congExtractCondeqSpec)
    (hMerge : Γ.Has "kissat_congruence_merge_condeq" congMergeCondeqSpec)
    {maxA : Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs' : ArrVals}
    {scr0 scr3 : List (BitVec 32)} {ws3 k1_3 k2_3 : List (BitVec 64)}
    {hp wl' wu' om' v3 tk3 : BitVec 64} {g_len g_cap gl3 : BitVec 32}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    (hmaxA_lo : 3 ≤ maxA) (hmaxA_hi : maxA ≤ congAndArityMax)
    (hdb' : DenseHdrBounds (((h.set_wlen wl').set_wusable wu').set_oom om'))
    (hcb' : CongCapBounds (((h.set_wlen wl').set_wusable wu').set_oom om'))
    (hlen' : ArrLensOk (((h.set_wlen wl').set_wusable wu').set_oom om') congExtractItesArrs vs')
    (har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs'.arena)
    (hdw' : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl'.toNat
      vs'.arena vs'.watch_vec vs'.watch_stk)
    (hvs : CongValsSound F_cur h.cur_vars.toNat vs'.values)
    (hcl0 : h.cur_level = 0#64) (hdm : ¬h.dense_mode = 0#64) (hcv3 : 3 ≤ h.cur_vars.toNat)
    (hv3_lt : v3.toNat < h.cur_vars.toNat)
    (hgcap_le : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hgl_lo : g_len.toNat ≤ gl3.toNat) (hgl_hi : gl3.toNat ≤ g_cap.toNat)
    (hsc3 : scr3.length = h.scratch_cap.toNat)
    (hpf3 : ∀ idx < g_len.toNat, scr3[idx]? = scr0[idx]?)
    (hsq3 : CongGateSeqOk maxA F_cur h.cur_vars.toNat scr3 gl3.toNat 0)
    (hws3 : ws3.length = h.max_vars.toNat)
    (hk1_3 : k1_3.length = h.max_vars.toNat)
    (hk2_3 : k2_3.length = h.max_vars.toNat)
    (hm3 : (Eq ((((h.set_wlen wl').set_wusable wu').set_oom om').toBytes.At hp) ⋆
      array (t := i32) h.flags vs'.flags ⋆ array (t := i8) h.values vs'.values ⋆
      array (t := i32) h.arena vs'.arena ⋆ array (t := i32) h.scratch_buf scr3 ⋆
      array (t := i32) h.tarjan_reach vs'.tarjan_reach ⋆
      array (t := i32) h.watch_vec vs'.watch_vec ⋆ array (t := i32) h.watch_stk vs'.watch_stk ⋆
      array64 h.wsort ws3 ⋆ array64 h.work_stk1 k1_3 ⋆ array64 h.work_stk2 k2_3 ⋆ R) m3)
    (hJstep3 : ∀ (tk4 : BitVec 64) (gl4 : BitVec 32) (scr4 : List (BitVec 32))
        (ws4 k1_4 k2_4 : List (BitVec 64)) (m4 : Mem 64),
      gl3.toNat ≤ gl4.toNat → gl4.toNat ≤ g_cap.toNat → scr4.length = h.scratch_cap.toNat →
      (∀ idx < g_len.toNat, scr4[idx]? = scr0[idx]?) →
      CongGateSeqOk maxA F_cur h.cur_vars.toNat scr4 gl4.toNat 0 →
      ws4.length = h.max_vars.toNat → k1_4.length = h.max_vars.toNat →
      k2_4.length = h.max_vars.toNat →
      (Eq ((((h.set_wlen wl').set_wusable wu').set_oom om').toBytes.At hp) ⋆
        array (t := i32) h.flags vs'.flags ⋆ array (t := i8) h.values vs'.values ⋆
        array (t := i32) h.arena vs'.arena ⋆ array (t := i32) h.scratch_buf scr4 ⋆
        array (t := i32) h.tarjan_reach vs'.tarjan_reach ⋆
        array (t := i32) h.watch_vec vs'.watch_vec ⋆ array (t := i32) h.watch_stk vs'.watch_stk ⋆
        array64 h.wsort ws4 ⋆ array64 h.work_stk1 k1_4 ⋆ array64 h.work_stk2 k2_4 ⋆ R) m4 →
      Jstep3 (tk4, gl4, ()) m4) :
    wp Γ Q X
      (phase3StepAst Jstep3 h.tarjan_reach h.watch_vec
        (BitVec.setWidth 32 (v3 <<< 1))
        (BitVec.setWidth 32 (v3 <<< 1) ||| 1#32)
        tk3 gl3 (fun Js_step _Js_tk1 sz0 sz1 =>
          phase3PairAst Js_step hp h.wsort h.work_stk1 h.work_stk2 h.max_vars g_cap
            (BitVec.setWidth 32 (v3 <<< 1)) (BitVec.setWidth 32 (v3 <<< 1) ||| 1#32)
            sz0 sz1 tk3 gl3 (BitVec.setWidth 32 (v3 <<< 1), ()))) m3 := by
  let h1 := ((h.set_wlen wl').set_wusable wu').set_oom om'
  have hmv' : h.max_vars.toNat < 2 * Ref.dimacsBound := hdb'.max_vars_lt
  have hcv' : h.cur_vars.toNat ≤ h.max_vars.toNat := hdb'.cur_vars_le
  have h2cv30 : 2 * h.cur_vars.toNat < 2 ^ 30 := by unfold Ref.dimacsBound at hmv'; omega
  have h2mv30 : 2 * h.max_vars.toNat < 2 ^ 30 := by unfold Ref.dimacsBound at hmv'; omega
  have h4mv31 : 4 * h.max_vars.toNat < 2 ^ 31 := by unfold Ref.dimacsBound at hmv'; omega
  have ⟨_, _, _, _, htr_len, hwv_len, _, _, _, _⟩ := ite_arrLensOk_gets hlen'
  have hev := ite_bv32_even_or1_lt hv3_lt h2cv30
  have hv3_eq : BitVec.ofNat 64 v3.toNat = v3 := BitVec.eq_of_toNat_eq (by simp)
  have hev' :
      ((v3 <<< 1).truncate 32).toNat = 2 * v3.toNat ∧
      (((v3 <<< 1).truncate 32) ||| 1#32).toNat = 2 * v3.toNat + 1 ∧
      ((v3 <<< 1).truncate 32).toNat < 2 * h.cur_vars.toNat ∧
      (((v3 <<< 1).truncate 32) ||| 1#32).toNat < 2 * h.cur_vars.toNat := by
    rcases hev with ⟨a, b, c, d, _⟩; rw [hv3_eq] at a b c d; exact ⟨a, b, c, d⟩
  have hcv_le' : h.cur_vars.toNat ≤ h.max_vars.toNat := hcv'
  have htr_len' : vs'.tarjan_reach.length = 2 * h.max_vars.toNat := htr_len
  have hwv_len' : vs'.watch_vec.length = 4 * h.max_vars.toNat := hwv_len
  dsimp only [phase3StepAst]
  refine wp_join_state (ts := [i64, i32])
    (α := BitVec 64 × BitVec 32 × List (BitVec 32) ×
      List (BitVec 64) × List (BitVec 64) × List (BitVec 64))
    (fun (tk4, gl4, _, _, _, _) => (tk4, gl4, ()))
    (fun (tk4, gl4, scr4, ws4, k1_4, k2_4) m4 =>
      gl3.toNat ≤ gl4.toNat ∧ gl4.toNat ≤ g_cap.toNat ∧ scr4.length = h.scratch_cap.toNat ∧
      (∀ idx < g_len.toNat, scr4[idx]? = scr0[idx]?) ∧
      CongGateSeqOk maxA F_cur h.cur_vars.toNat scr4 gl4.toNat 0 ∧
      ws4.length = h.max_vars.toNat ∧ k1_4.length = h.max_vars.toNat ∧
      k2_4.length = h.max_vars.toNat ∧
      (Eq (h1.toBytes.At hp) ⋆ array (t := i32) h.flags vs'.flags ⋆
        array (t := i8) h.values vs'.values ⋆ array (t := i32) h.arena vs'.arena ⋆
        array (t := i32) h.scratch_buf scr4 ⋆
        array (t := i32) h.tarjan_reach vs'.tarjan_reach ⋆
        array (t := i32) h.watch_vec vs'.watch_vec ⋆ array (t := i32) h.watch_stk vs'.watch_stk ⋆
        array64 h.wsort ws4 ⋆ array64 h.work_stk1 k1_4 ⋆ array64 h.work_stk2 k2_4 ⋆ R) m4)
    (fun _ ⟨tk4, gl4, scr4, ws4, k1_4, k2_4⟩ m4
        ⟨a, b, c, d, e, f, g, hh, hm4⟩ => by
      rw [Blocks.get_here]; exact hJstep3 tk4 gl4 scr4 ws4 k1_4 k2_4 m4 a b c d e f g hh hm4)
    ?_
  intro Jloc hJloc
  refine wp_join_state (ts := ([] : List Ty)) (α := Unit) (fun _ => ()) (fun _ m4 => m4 = m3)
    ?_ ?_
  · rintro _ ⟨⟩ m4 hm4; rw [hm4]
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hJloc (tk3 + 1#64, gl3, scr3, ws3, k1_3, k2_3) m3
          ⟨Nat.le_refl _, hgl_hi, hsc3, hpf3, hsq3, hws3, hk1_3, hk2_3, hm3⟩
  · intro Jtick1 hJtick1
    have hl0_tr : (BitVec.setWidth 32 (v3 <<< 1)).toNat < vs'.tarjan_reach.length :=
      Nat.lt_of_lt_of_le hev'.2.2.1 (by omega)
    have hl1_tr :
        ((BitVec.setWidth 32 (v3 <<< 1)) ||| 1#32).toNat < vs'.tarjan_reach.length :=
      Nat.lt_of_lt_of_le hev'.2.2.2 (by omega)
    have hw0_lt : (BitVec.setWidth 64 (BitVec.setWidth 32 (v3 <<< 1)) <<< 1 + 1#64).toNat <
        vs'.watch_vec.length := by
      have h0 : (BitVec.setWidth 32 (v3 <<< 1)).toNat < 2 * h.cur_vars.toNat := hev'.2.2.1
      bv_alg
    have hw1_lt :
        (BitVec.setWidth 64 ((BitVec.setWidth 32 (v3 <<< 1)) ||| 1#32) <<< 1 + 1#64).toNat <
          vs'.watch_vec.length := by
      have h1_lt : ((BitVec.setWidth 32 (v3 <<< 1)) ||| 1#32).toNat < 2 * h.cur_vars.toNat :=
        hev'.2.2.2
      bv_alg
    sym =>
      fsteps_nogrp
      · ftactic => exact hJtick1 () m3 rfl
      · ftactic => exact hJtick1 () m3 rfl
      · ftactic =>
          have hl0_lt' : (BitVec.setWidth 32 (v3 <<< 1)).toNat < 2 * h.cur_vars.toNat := hev'.2.2.1
          have hl1_lt' :
              ((BitVec.setWidth 32 (v3 <<< 1)) ||| 1#32).toNat < 2 * h.cur_vars.toNat :=
            hev'.2.2.2
          have hneg_eq' :
              litNeg (BitVec.setWidth 32 (v3 <<< 1)).toNat =
                ((BitVec.setWidth 32 (v3 <<< 1)) ||| 1#32).toNat := by
            rcases hev with ⟨_, _, _, _, hn, _⟩; rw [hv3_eq] at hn; exact hn
          exact phase3Pair_wp hCopy hEx hMerge hmaxA_lo hmaxA_hi hdb' hcb' hlen' har hdw'
            hvs hcl0 hdm hcv3 hl0_lt' hl1_lt' hneg_eq' hgcap_le hgl_lo hgl_hi
            hsc3 hpf3 hsq3 hws3 hk1_3 hk2_3 hm3
            (fun tk4 gl4 scr4 ws4 k1_4 k2_4 m4 a b c d e f g hh hm4 =>
              hJloc (tk4, gl4, scr4, ws4, k1_4, k2_4) m4 ⟨a, b, c, d, e, f, g, hh, hm4⟩)

public theorem phase3_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {afterCont : Tup Val [i64, i64, i32] → Expr Val Cont [i32]}
    (hCopy : Γ.Has "kissat_congruence_copy_condbin" congCopyCondbinSpec)
    (hEx : Γ.Has "kissat_congruence_extract_condeq" congExtractCondeqSpec)
    (hMerge : Γ.Has "kissat_congruence_merge_condeq" congMergeCondeqSpec)
    {maxA : Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs' : ArrVals}
    {scr0 : List (BitVec 32)}
    {hp wl' wu' om' tick_lim tk' : BitVec 64} {g_len g_cap : BitVec 32}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hmaxA_lo : 3 ≤ maxA) (hmaxA_hi : maxA ≤ congAndArityMax)
    (hdb' : DenseHdrBounds (((h.set_wlen wl').set_wusable wu').set_oom om'))
    (hcb' : CongCapBounds (((h.set_wlen wl').set_wusable wu').set_oom om'))
    (hlen' : ArrLensOk (((h.set_wlen wl').set_wusable wu').set_oom om') congExtractItesArrs vs')
    (har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs'.arena)
    (hdw' : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl'.toNat
      vs'.arena vs'.watch_vec vs'.watch_stk)
    (hvs : CongValsSound F_cur h.cur_vars.toNat vs'.values)
    (hcl0 : h.cur_level = 0#64) (hdm : ¬h.dense_mode = 0#64) (hcv3 : 3 ≤ h.cur_vars.toNat)
    (hglen_le : g_len.toNat ≤ g_cap.toNat) (hgcap_le : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hpref : ∀ idx < g_len.toNat, vs'.scratch_buf[idx]? = scr0[idx]?)
    (hseq : CongGateSeqOk maxA F_cur h.cur_vars.toNat vs'.scratch_buf g_len.toNat 0)
    (hm' : (Eq ((((h.set_wlen wl').set_wusable wu').set_oom om').toBytes.At hp) ⋆
      ArrSet (((h.set_wlen wl').set_wusable wu').set_oom om') congExtractItesArrs vs' ⋆ R) m')
    (hafter : ∀ (tk3 v3 : BitVec 64) (gl' : BitVec 32) (vs3 : ArrVals) (m3 : Mem 64),
      ArrLensOk (((h.set_wlen wl').set_wusable wu').set_oom om') congExtractItesArrs vs3 →
      vs3.flags = vs'.flags → vs3.values = vs'.values → vs3.arena = vs'.arena →
      vs3.tarjan_reach = vs'.tarjan_reach →
      vs3.watch_vec = vs'.watch_vec → vs3.watch_stk = vs'.watch_stk →
      g_len.toNat ≤ gl'.toNat → gl'.toNat ≤ g_cap.toNat →
      (∀ idx < g_len.toNat, vs3.scratch_buf[idx]? = scr0[idx]?) →
      CongGateSeqOk maxA F_cur h.cur_vars.toNat vs3.scratch_buf gl'.toNat 0 →
      (Eq ((((h.set_wlen wl').set_wusable wu').set_oom om').toBytes.At hp) ⋆
        ArrSet (((h.set_wlen wl').set_wusable wu').set_oom om') congExtractItesArrs vs3 ⋆ R) m3 →
      wp Γ Q X (afterCont (tk3, v3, gl', ())) m3) :
    wp Γ Q X (phase3Ast afterCont h.flags h.values h.tarjan_reach h.watch_vec tick_lim h.cur_vars
      g_cap tk' g_len
      (fun Js_step _Js_tk1 p p_l0 p_l1 sz0 sz1 =>
        phase3PairAst Js_step hp h.wsort h.work_stk1 h.work_stk2 h.max_vars g_cap
          p_l0.1 p_l1.1 sz0 sz1 p.1 p.2.2.1 p_l0)) m' := by
  let h1 := ((h.set_wlen wl').set_wusable wu').set_oom om'
  have ⟨hfl'_len, hva'_len, har'_len, hsc'_len, htr'_len, hwv'_len, hws'_len,
      hwr'_len, hk1'_len, hk2'_len⟩ := ite_arrLensOk_gets hlen'
  rw [ite_arrSet_unfold] at hm'
  have hm_wr : (array (t := i32) h.wsort vs'.wsort ⋆
      (Eq (h1.toBytes.At hp) ⋆ array (t := i32) h.flags vs'.flags ⋆
        array (t := i8) h.values vs'.values ⋆ array (t := i32) h.arena vs'.arena ⋆
        array (t := i32) h.scratch_buf vs'.scratch_buf ⋆
        array (t := i32) h.tarjan_reach vs'.tarjan_reach ⋆
        array (t := i32) h.watch_vec vs'.watch_vec ⋆ array (t := i32) h.watch_stk vs'.watch_stk ⋆
        array (t := i32) h.work_stk1 vs'.work_stk1 ⋆ array (t := i32) h.work_stk2 vs'.work_stk2 ⋆
        R)) m' := by
    framecalc
  obtain ⟨wsort0, hwsort0_len, hm_wk1⟩ := reg_to_arr64_sep hdb'.max_vars_lt hwr'_len hm_wr
  have hm_k1 : (array (t := i32) h.work_stk1 vs'.work_stk1 ⋆
      (Eq (h1.toBytes.At hp) ⋆ array (t := i32) h.flags vs'.flags ⋆
        array (t := i8) h.values vs'.values ⋆ array (t := i32) h.arena vs'.arena ⋆
        array (t := i32) h.scratch_buf vs'.scratch_buf ⋆
        array (t := i32) h.tarjan_reach vs'.tarjan_reach ⋆
        array (t := i32) h.watch_vec vs'.watch_vec ⋆ array (t := i32) h.watch_stk vs'.watch_stk ⋆
        array64 h.wsort wsort0 ⋆ array (t := i32) h.work_stk2 vs'.work_stk2 ⋆ R)) m' := by
    framecalc
  obtain ⟨wk1_0, hwk1_len, hm_wk2⟩ := reg_to_arr64_sep hdb'.max_vars_lt hk1'_len hm_k1
  have hm_k2 : (array (t := i32) h.work_stk2 vs'.work_stk2 ⋆
      (Eq (h1.toBytes.At hp) ⋆ array (t := i32) h.flags vs'.flags ⋆
        array (t := i8) h.values vs'.values ⋆ array (t := i32) h.arena vs'.arena ⋆
        array (t := i32) h.scratch_buf vs'.scratch_buf ⋆
        array (t := i32) h.tarjan_reach vs'.tarjan_reach ⋆
        array (t := i32) h.watch_vec vs'.watch_vec ⋆ array (t := i32) h.watch_stk vs'.watch_stk ⋆
        array64 h.wsort wsort0 ⋆ array64 h.work_stk1 wk1_0 ⋆ R)) m' := by
    framecalc
  obtain ⟨wk2_0, hwk2_len, hm3_init⟩ := reg_to_arr64_sep hdb'.max_vars_lt hk2'_len hm_k2
  dsimp only [phase3Ast]
  refine wp_while_state (ts := [i64, i64, i32])
    (α := BitVec 64 × BitVec 64 × BitVec 32 × List (BitVec 32) ×
      List (BitVec 64) × List (BitVec 64) × List (BitVec 64))
    (fun (tk3, v3, gl3, _, _, _, _) => (tk3, v3, gl3, ()))
    (fun (_, v3, _, _, _, _, _) => h.cur_vars.toNat - v3.toNat)
    (fun (tk3, v3, gl3, scr3, ws3, k1_3, k2_3) m3 =>
      v3.toNat ≤ h.cur_vars.toNat ∧ g_len.toNat ≤ gl3.toNat ∧ gl3.toNat ≤ g_cap.toNat ∧
      scr3.length = h.scratch_cap.toNat ∧ (∀ idx < g_len.toNat, scr3[idx]? = scr0[idx]?) ∧
      CongGateSeqOk maxA F_cur h.cur_vars.toNat scr3 gl3.toNat 0 ∧
      ws3.length = h.max_vars.toNat ∧ k1_3.length = h.max_vars.toNat ∧
      k2_3.length = h.max_vars.toNat ∧
      (Eq (h1.toBytes.At hp) ⋆ array (t := i32) h.flags vs'.flags ⋆
        array (t := i8) h.values vs'.values ⋆ array (t := i32) h.arena vs'.arena ⋆
        array (t := i32) h.scratch_buf scr3 ⋆ array (t := i32) h.tarjan_reach vs'.tarjan_reach ⋆
        array (t := i32) h.watch_vec vs'.watch_vec ⋆ array (t := i32) h.watch_stk vs'.watch_stk ⋆
        array64 h.wsort ws3 ⋆ array64 h.work_stk1 k1_3 ⋆ array64 h.work_stk2 k2_3 ⋆ R) m3)
    ?_ ?_
  · intro Jp3 hJp3
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hJp3 (tk', 0#64, g_len, vs'.scratch_buf, wsort0, wk1_0, wk2_0) m'
          ⟨Nat.zero_le _, Nat.le_refl _, hglen_le, hsc'_len, hpref, hseq,
            hwsort0_len, hwk1_len, hwk2_len, by framecalc⟩
  · rintro Jp3 ⟨tk3, v3, gl3, scr3, ws3, k1_3, k2_3⟩ m3
      ⟨hv3_le, hgl_lo, hgl_hi, hsc3, hpf3, hsq3, hws3, hk1_3, hk2_3, hm3⟩ ihp3
    rw [Blocks.get_here]; dsimp only
    refine wp_join_state (ts := ([] : List Ty)) (α := Unit) (fun _ => ()) (fun _ m4 => m4 = m3)
      ?_ ?_
    · rintro _ ⟨⟩ m4 hm4; rw [hm4]
      rw [Blocks.get_here]
      have hm_back1 : (array64 h.wsort ws3 ⋆
          (Eq (h1.toBytes.At hp) ⋆ array (t := i32) h.flags vs'.flags ⋆
            array (t := i8) h.values vs'.values ⋆ array (t := i32) h.arena vs'.arena ⋆
            array (t := i32) h.scratch_buf scr3 ⋆ array (t := i32) h.tarjan_reach vs'.tarjan_reach ⋆
            array (t := i32) h.watch_vec vs'.watch_vec ⋆
            array (t := i32) h.watch_stk vs'.watch_stk ⋆
            array64 h.work_stk1 k1_3 ⋆ array64 h.work_stk2 k2_3 ⋆ R)) m3 := by
        framecalc
      obtain ⟨ws32, hws32_len, hm_b2⟩ := arr64_to_u32_sep hdb'.max_vars_lt hws3 hm_back1
      have hm_back2 : (array64 h.work_stk1 k1_3 ⋆
          (Eq (h1.toBytes.At hp) ⋆ array (t := i32) h.flags vs'.flags ⋆
            array (t := i8) h.values vs'.values ⋆ array (t := i32) h.arena vs'.arena ⋆
            array (t := i32) h.scratch_buf scr3 ⋆ array (t := i32) h.tarjan_reach vs'.tarjan_reach ⋆
            array (t := i32) h.watch_vec vs'.watch_vec ⋆
            array (t := i32) h.watch_stk vs'.watch_stk ⋆
            array (t := i32) h.wsort ws32 ⋆ array64 h.work_stk2 k2_3 ⋆ R)) m3 := by
        framecalc
      obtain ⟨k1_32, hk1_32_len, hm_b3⟩ := arr64_to_u32_sep hdb'.max_vars_lt hk1_3 hm_back2
      have hm_back3 : (array64 h.work_stk2 k2_3 ⋆
          (Eq (h1.toBytes.At hp) ⋆ array (t := i32) h.flags vs'.flags ⋆
            array (t := i8) h.values vs'.values ⋆ array (t := i32) h.arena vs'.arena ⋆
            array (t := i32) h.scratch_buf scr3 ⋆ array (t := i32) h.tarjan_reach vs'.tarjan_reach ⋆
            array (t := i32) h.watch_vec vs'.watch_vec ⋆
            array (t := i32) h.watch_stk vs'.watch_stk ⋆
            array (t := i32) h.wsort ws32 ⋆ array (t := i32) h.work_stk1 k1_32 ⋆ R)) m3 := by
        framecalc
      obtain ⟨k2_32, hk2_32_len, hm_final⟩ := arr64_to_u32_sep hdb'.max_vars_lt hk2_3 hm_back3
      let vs3 : ArrVals :=
        { vs' with scratch_buf := scr3, wsort := ws32, work_stk1 := k1_32, work_stk2 := k2_32 }
      have hlen3 : ArrLensOk h1 congExtractItesArrs vs3 :=
        ite_arrLensOk_set4 hlen' hsc3 hws32_len hk1_32_len hk2_32_len
      refine hafter tk3 v3 gl3 vs3 m3 hlen3 rfl rfl rfl rfl rfl rfl hgl_lo hgl_hi hpf3 hsq3 ?_
      rw [ite_arrSet_unfold]
      framecalc
    · intro Js_exit hJs_exit
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hv3_lt : v3.toNat < h.cur_vars.toNat := by assumption
            have htk3_lt : tk3.toNat < tick_lim.toNat := by assumption
            have hgl5 : gl3.toNat + 5 ≤ g_cap.toNat := by bv_alg
            refine wp_join_state (ts := [i64, i32])
              (α := BitVec 64 × BitVec 32 × List (BitVec 32) ×
                List (BitVec 64) × List (BitVec 64) × List (BitVec 64))
              (fun (tk4, gl4, _, _, _, _) => (tk4, gl4, ()))
              (fun (tk4, gl4, scr4, ws4, k1_4, k2_4) m4 =>
                gl3.toNat ≤ gl4.toNat ∧ gl4.toNat ≤ g_cap.toNat ∧
                scr4.length = h.scratch_cap.toNat ∧
                (∀ idx < g_len.toNat, scr4[idx]? = scr0[idx]?) ∧
                CongGateSeqOk maxA F_cur h.cur_vars.toNat scr4 gl4.toNat 0 ∧
                ws4.length = h.max_vars.toNat ∧ k1_4.length = h.max_vars.toNat ∧
                k2_4.length = h.max_vars.toNat ∧
                (Eq (h1.toBytes.At hp) ⋆ array (t := i32) h.flags vs'.flags ⋆
                  array (t := i8) h.values vs'.values ⋆ array (t := i32) h.arena vs'.arena ⋆
                  array (t := i32) h.scratch_buf scr4 ⋆
                  array (t := i32) h.tarjan_reach vs'.tarjan_reach ⋆
                  array (t := i32) h.watch_vec vs'.watch_vec ⋆
                  array (t := i32) h.watch_stk vs'.watch_stk ⋆
                  array64 h.wsort ws4 ⋆ array64 h.work_stk1 k1_4 ⋆ array64 h.work_stk2 k2_4 ⋆ R) m4)
              ?_ ?_
            · rintro _ ⟨tk4, gl4, scr4, ws4, k1_4, k2_4⟩ m4
                ⟨hgl4_lo, hgl4_hi, hsc4, hpf4, hsq4, hws4, hk1_4, hk2_4, hm4⟩
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hv1 : (v3 + 1#64).toNat = v3.toNat + 1 := by bv_alg
                  exact ihp3 (tk4, v3 + 1#64, gl4, scr4, ws4, k1_4, k2_4) m4
                    (by dsimp only; rw [hv1]; omega)
                    ⟨by rw [hv1]; omega, Nat.le_trans hgl_lo hgl4_lo, hgl4_hi,
                      hsc4, hpf4, hsq4, hws4, hk1_4, hk2_4, hm4⟩
            · intro Jstep3 hJstep3
              have hfl'_len' : vs'.flags.length = h.max_vars.toNat := hfl'_len
              have hva'_len' : vs'.values.length = 2 * h.max_vars.toNat := hva'_len
              have hcv_le' : h.cur_vars.toNat ≤ h.max_vars.toNat := hdb'.cur_vars_le
              have hv_fl : v3.toNat < vs'.flags.length := by omega
              have hmv_lt := hdb'.max_vars_lt
              have h2v_val : (v3 <<< 1).toNat < vs'.values.length := by
                unfold Ref.dimacsBound at hmv_lt
                rw [LeanQbe.T.bv64_shl1_toNat (by omega)]; omega
              sym =>
                fsteps_nogrp
                · ftactic =>
                    change wp Γ Q X (phase3StepAst Jstep3 h.tarjan_reach h.watch_vec
                      (BitVec.setWidth 32 (v3 <<< 1))
                      (BitVec.setWidth 32 (v3 <<< 1) ||| 1#32)
                      tk3 gl3 (fun Js_step _Js_tk1 sz0 sz1 =>
                        phase3PairAst Js_step hp h.wsort h.work_stk1 h.work_stk2
                          h.max_vars g_cap
                          (BitVec.setWidth 32 (v3 <<< 1))
                          (BitVec.setWidth 32 (v3 <<< 1) ||| 1#32)
                          sz0 sz1 tk3 gl3 (BitVec.setWidth 32 (v3 <<< 1), ()))) m3
                    exact phase3Step_wp hCopy hEx hMerge hmaxA_lo hmaxA_hi hdb' hcb' hlen'
                      har hdw' hvs hcl0 hdm hcv3 hv3_lt hgcap_le hgl_lo hgl_hi
                      hsc3 hpf3 hsq3 hws3 hk1_3 hk2_3 hm3
                      (fun tk4 gl4 scr4 ws4 k1_4 k2_4 m4 a b c d e f g hh hm4 =>
                        hJstep3 (tk4, gl4, scr4, ws4, k1_4, k2_4) m4
                          ⟨a, b, c, d, e, f, g, hh, hm4⟩)
                · ftactic =>
                    exact hJstep3 (tk3, gl3, scr3, ws3, k1_3, k2_3) m3
                      ⟨Nat.le_refl _, hgl_hi, hsc3, hpf3, hsq3, hws3, hk1_3, hk2_3, hm3⟩
                · ftactic =>
                    exact hJstep3 (tk3, gl3, scr3, ws3, k1_3, k2_3) m3
                      ⟨Nat.le_refl _, hgl_hi, hsc3, hpf3, hsq3, hws3, hk1_3, hk2_3, hm3⟩
        · ftactic => exact hJs_exit () m3 rfl
        · ftactic => exact hJs_exit () m3 rfl
        · ftactic => exact hJs_exit () m3 rfl

end LeanQbe.T.Examples.Kissat.Proofs.Congruence.ItePhase3
