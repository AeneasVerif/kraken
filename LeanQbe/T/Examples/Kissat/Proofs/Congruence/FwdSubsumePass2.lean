/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_find
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_forward_subsume
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_assign_unit
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_propagate
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.FwdSubsumeHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.FwdSubsumePhases
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.FwdSubsumePhases2
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# Forward Subsumption Pass 2 (`Proofs.Congruence.FwdSubsumePass2`)

FrameCalc V2 WP proofs for `fs_pass2_push`, `fs_pass2_unit`, `fs_pass2_body`, and `fs_pass2`.
Zero `FullMem`, zero `public section`, `<= 450`L/decl.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Clause
open LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 1. Small Helper Lemmas -/

public theorem fs_exit_eq {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h' : FullHdr}
    {vs0 vs' : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64}
    {hp : BitVec 64} {r : BitVec 64}
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h0.CfgEq h' → ArrLensOk h' congFwdSubsumeArrs vs' → CongDenseCore F0 F_cur h' vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      h'.cur_vars = h0.cur_vars → h'.fuel = h0.fuel → h'.arena_len = h0.arena_len →
      h'.tmp_len = h0.tmp_len → h'.min_clr_len = h0.min_clr_len →
      h'.extend_len = h0.extend_len → h'.delayed_len = h0.delayed_len → h'.d = h0.d →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      (∀ idx, h0.arena_len.toNat ≤ idx → vs'.arena[idx]? = vs0.arena[idx]?) →
      CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' → Q (r, ()) m')
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs')
    (htail : FwdArenaTail h0 vs0 vs')
    (hlm : CongLitMarksClear h'.max_vars.toNat vs'.lit_mark)
    (hr : r = 1#64 ∨ r = 20#64) (huns : r = 20#64 → F0.Unsat)
    (hm' : (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m') : Q (r, ()) m' :=
  hQ r h' vs' m' hst.hdr.cfg hst.arr_lens hst.core hlm hst.hdr.cur_vars hst.hdr.fuel
    hst.hdr.arena_len hst.hdr.tmp_len hst.hdr.min_clr_len hst.hdr.extend_len
    hst.hdr.delayed_len hst.hdr.d_eq hst.arena_refs htail hst.repr_inv hr huns hm'

public theorem fs_garb_false_of_and {w : BitVec 32} (h : (w &&& 524288#32) = 0#32) :
    ((w &&& 0x00080000#32) != 0#32) = false := by
  rw [show (0x00080000#32 : BitVec 32) = 524288#32 from rfl, h]; decide

public theorem fs_size_cv_le {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} (har_len : vs.arena.length = h.arena_cap.toNat)
    (hdc : CongDenseCore F0 F_cur h vs)
    {p : Nat} (hp_ref : p ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena p = false) :
    arenaClauseSize vs.arena p ≤ h.cur_vars.toNat :=
  cg_arenaClauseSize_le_cur_vars hdc.witness.arena
    (Nat.le_trans hdc.bounds.arena_len_le (Nat.le_of_eq har_len.symm)) hdc.nodup hp_ref hng

/-! ## 2. Pass-2 Expressions (`fs_pass2_push_expr`, `fs_pass2_body_expr`, `fs_pass2_expr`) -/

@[expose] public def fs_pass2_push_expr {V : Ty → Type} {L : List Ty → Type}
    (hp pW2 : V i64) (msz cref lr : V i32) (cRed canP anyP : V .bool)
    (wstkC : V i64) (Jo2 : L [i64, .bool, .bool]) : Expr V L [i64] :=
  .jnz (.var canP)
    (.group (sig := [[i32]]) (fun _Jt => .cons (fun pt =>
        .let_ ⟨.or i32, (.imm 536870912, (.var pt.1, ()))⟩ fun w1 =>
        .let_ ⟨.and i32, (.var msz, (.imm 536870911, ()))⟩ fun w2 =>
        .let_ ⟨.or i32, (.var w1.1, (.var w2.1, ()))⟩ fun w0p =>
        .group (sig := [[i64, .bool, .bool]]) (fun _Jw => .cons (fun pw =>
           .jump Jo2 (.var pw.1, (.var pw.2.1, (.var pw.2.2.1, ())))) .nil) fun Jw =>
        .call "kissat_push_watch" (as := [i64, i32, i32, i32, i32]) (bs := [.bool])
          (Arg.var hp, (Arg.var lr, (Arg.var w0p.1, (Arg.var cref, (Arg.imm 2, ())))))
          fun pok =>
        .jnz (.var pok.1)
          (.let_ ⟨.add i64, (.var hp, (.imm 120, ()))⟩ fun pw1 =>
           .load i64 (.var pw1.1) fun wstk' =>
           .let_ ⟨.zext 32 64, (.var lr, ())⟩ fun pr1 =>
           .let_ ⟨.mul i64, (.var pr1.1, (.imm 4, ()))⟩ fun pr2 =>
           .let_ ⟨.add i64, (.var pW2, (.var pr2.1, ()))⟩ fun pr3 =>
           .let_ ⟨.zext 32 64, (.var lr, ())⟩ fun pr4 =>
           .let_ ⟨.mul i64, (.var pr4.1, (.imm 4, ()))⟩ fun pr5 =>
           .let_ ⟨.add i64, (.var pW2, (.var pr5.1, ()))⟩ fun pr6 =>
           .load i32 (.var pr6.1) fun oc =>
           .let_ ⟨.add i32, (.var oc, (.imm 1, ()))⟩ fun oc1 =>
           .store (t := i32) (.var oc1.1) (.var pr3.1)
             (.jump Jw.1 (.var wstk', (.var canP, (.imm true, ())))))
          (.jump Jw.1 (.var wstkC, (.imm false, (.var anyP, ()))))) .nil) fun Jt =>
      .jnz (.var cRed) (.jump Jt.1 (.imm 1073741824, ())) (.jump Jt.1 (.imm 0, ())))
    (.jump Jo2 (.var wstkC, (.var canP, (.var anyP, ()))))

@[expose] public def fs_pass2_body_expr {V : Ty → Type} {L : List Ty → Type}
    (hp tl pRepr pArena pVals pLitMark pTmp pScr pW2 pWvec ncand ci tk2 wstkC cv64 : V i64)
    (canP anyP : V .bool) (Js : L [i64, i64, .bool, .bool, i64]) (Js1 : L []) :
    Expr V L [i64] :=
  let markGarb (cref chdr csz : V i32) (isRed : V .bool) (k : Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.zext 32 64, (.var cref, ())⟩ fun pm1 =>
    .let_ ⟨.mul i64, (.var pm1.1, (.imm 4, ()))⟩ fun pm2 =>
    .let_ ⟨.add i64, (.var pArena, (.var pm2.1, ()))⟩ fun pm3 =>
    .let_ ⟨.or i32, (.var chdr, (.imm 524288, ()))⟩ fun pm4 =>
    .store (t := i32) (.var pm4.1) (.var pm3.1)
      (.let_ ⟨.add i64, (.var hp, (.imm 472, ()))⟩ fun pg1 => .load i64 (.var pg1.1) fun ldg =>
       .let_ ⟨.add i64, (.var ldg, (.imm 3, ()))⟩ fun pg2 =>
       .let_ ⟨.zext 32 64, (.var csz, ())⟩ fun pg3 =>
       .let_ ⟨.add i64, (.var pg2.1, (.var pg3.1, ()))⟩ fun pg4 =>
       .let_ ⟨.add i64, (.var hp, (.imm 472, ()))⟩ fun pg5 =>
       .store (t := i64) (.var pg4.1) (.var pg5.1) (fs_dec_red_irred_expr hp isRed k))
  .let_ ⟨.cmp .ult i64, (.var ci, (.var ncand, ()))⟩ fun pc1 => .jnz (.var pc1.1)
    (.let_ ⟨.cmp .ult i64, (.var tk2, (.var tl, ()))⟩ fun pc2 => .jnz (.var pc2.1)
       (.let_ ⟨.add i64, (.var hp, (.imm 1024, ()))⟩ fun pa1 => .load i64 (.var pa1.1) fun ld13 =>
        .let_ ⟨.cmp .eq i64, (.var ld13, (.imm 0, ()))⟩ fun pc3 => .jnz (.var pc3.1)
          (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun ps1 =>
           .let_ ⟨.shl i64, (.var ci, (.var ps1.1, ()))⟩ fun p46 =>
           .let_ ⟨.add i64, (.var p46.1, (.imm 1, ()))⟩ fun p47 =>
           .let_ ⟨.mul i64, (.var p47.1, (.imm 4, ()))⟩ fun p48 =>
           .let_ ⟨.add i64, (.var pScr, (.var p48.1, ()))⟩ fun p49 =>
             .load i32 (.var p49.1) fun cref =>
           .let_ ⟨.zext 32 64, (.var cref, ())⟩ fun p50 =>
           .let_ ⟨.mul i64, (.var p50.1, (.imm 4, ()))⟩ fun p51 =>
           .let_ ⟨.add i64, (.var pArena, (.var p51.1, ()))⟩ fun p52 =>
             .load i32 (.var p52.1) fun chdr =>
           .let_ ⟨.zext 32 64, (.var cref, ())⟩ fun p53 =>
           .let_ ⟨.add i64, (.var p53.1, (.imm 2, ()))⟩ fun p54 =>
           .let_ ⟨.mul i64, (.var p54.1, (.imm 4, ()))⟩ fun p55 =>
           .let_ ⟨.add i64, (.var pArena, (.var p55.1, ()))⟩ fun p56 =>
             .load i32 (.var p56.1) fun csz =>
           .let_ ⟨.add i64, (.var tk2, (.imm 1, ()))⟩ fun p57 =>
           .group (sig := [[]]) (fun Js2 => .cons (fun _ =>
              .let_ ⟨.add i64, (.var ci, (.imm 1, ()))⟩ fun pci1 =>
              .jump Js (.var wstkC, (.var p57.1, (.var canP, (.var anyP,
                (.var pci1.1, ())))))) .nil) fun Js2 =>
           .let_ ⟨.and i32, (.var chdr, (.imm 524288, ()))⟩ fun p58 =>
           .let_ ⟨.cmp .ne i32, (.var p58.1, (.imm 0, ()))⟩ fun p59 =>
           .jnz (.var p59.1) (.jump Js2.1 ())
             (.let_ ⟨.cmp .ult i32, (.var csz, (.imm 3, ()))⟩ fun p60 =>
              .jnz (.var p60.1) (.jump Js2.1 ())
                (.let_ ⟨.and i32, (.var chdr, (.imm 4194304, ()))⟩ fun p61 =>
                 .let_ ⟨.cmp .ne i32, (.var p61.1, (.imm 0, ()))⟩ fun p62 =>
                 .group (sig := [[.bool, .bool, .bool, i32, i32]]) (fun _Js3 => .cons (fun p63 =>
                    .group (sig := [[]]) (fun _Js4 => .cons (fun _ =>
                       fs_clear_lm_expr pLitMark pTmp p63.2.2.2.1
                         (markGarb cref chdr csz p62.1
                            (.let_ ⟨.add i64, (.var ci, (.imm 1, ()))⟩ fun pci1 =>
                             .jump Js (.var wstkC, (.var p57.1, (.var canP, (.var anyP,
                               (.var pci1.1, ())))))))) .nil) fun Js4 =>
                    .jnz (.var p63.1) (.jump Js4.1 ()) (.jnz (.var p63.2.1) (.jump Js4.1 ())
                      (.jnz (.var p63.2.2.1)
                        (fs_clear_lm_expr pLitMark pTmp p63.2.2.2.1
                           (.let_ ⟨.add i64, (.var ci, (.imm 1, ()))⟩ fun pci1 =>
                            .jump Js (.var wstkC, (.var p57.1, (.var canP, (.var anyP,
                              (.var pci1.1, ())))))))
                        (.let_ ⟨.cmp .eq i32, (.var p63.2.2.2.1, (.imm 0, ()))⟩ fun p64 =>
                         .jnz (.var p64.1)
                           (.let_ ⟨.add i64, (.var hp, (.imm 1024, ()))⟩ fun pi1 =>
                            .store (t := i64) (.imm 1) (.var pi1.1) (.ret (.imm 20, ())))
                           (.let_ ⟨.cmp .eq i32, (.var p63.2.2.2.1, (.imm 1, ()))⟩ fun p65 =>
                            .jnz (.var p65.1)
                              (.let_ ⟨.sext 32 64, (.imm 0, ())⟩ fun pu1 =>
                               .let_ ⟨.mul i64, (.var pu1.1, (.imm 4, ()))⟩ fun pu2 =>
                               .let_ ⟨.add i64, (.var pTmp, (.var pu2.1, ()))⟩ fun pu3 =>
                               .load i32 (.var pu3.1) fun u0 =>
                               .let_ ⟨.zext 32 64, (.var u0, ())⟩ fun pu4 =>
                               .let_ ⟨.add i64, (.var pLitMark, (.var pu4.1, ()))⟩ fun pu5 =>
                               .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun pu6 =>
                               .store (t := i8) (.var pu6.1) (.var pu5.1)
                                 (markGarb cref chdr csz p62.1
                                    (.let_ ⟨.sext 32 64, (.imm 0, ())⟩ fun pu7 =>
                                     .let_ ⟨.mul i64, (.var pu7.1, (.imm 4, ()))⟩ fun pu8 =>
                                     .let_ ⟨.add i64, (.var pTmp, (.var pu8.1, ()))⟩ fun pu9 =>
                                     .load i32 (.var pu9.1) fun u0b =>
                                     .call "kissat_assign_unit" (as := [i64, i32]) (bs := [.bool])
                                       (Arg.var hp, (Arg.var u0b, ())) fun pok =>
                                     .jnz (.var pok.1)
                                       (.let_ ⟨.add i64, (.var ci, (.imm 1, ()))⟩ fun pci1 =>
                                        .jump Js (.var wstkC, (.var p57.1, (.var canP, (.var anyP,
                                          (.var pci1.1, ()))))))
                                       (.ret (.imm 20, ())))))
                              (.let_ ⟨.sext 32 64, (.imm 0, ())⟩ fun pl1 =>
                               .let_ ⟨.mul i64, (.var pl1.1, (.imm 4, ()))⟩ fun pl2 =>
                               .let_ ⟨.add i64, (.var pTmp, (.var pl2.1, ()))⟩ fun pl3 =>
                               .load i32 (.var pl3.1) fun lr0 =>
                               fs_subsumption_expr pRepr pArena pVals pLitMark pTmp pW2 pWvec
                                 wstkC tl p57.1 p63.2.2.2.1 cref lr0 p62.1 fun p72 =>
                               fs_clear_lm_expr pLitMark pTmp p63.2.2.2.1
                                 (.group (sig := [[i64, .bool, .bool]]) (fun _Jfin => .cons
                                    (fun pfin =>
                                     .let_ ⟨.add i64, (.var ci, (.imm 1, ()))⟩ fun pci1 =>
                                     .jump Js (.var pfin.1, (.var p72.1, (.var pfin.2.1,
                                       (.var pfin.2.2.1, (.var pci1.1, ())))))) .nil)
                                  fun Jfin =>
                                  .jnz (.var p72.2.2.2.2.1)
                                    (markGarb cref chdr csz p62.1
                                       (.jump Jfin.1 (.var wstkC, (.var canP, (.var anyP, ())))))
                                    (.group (sig := [[i64, .bool, .bool]]) (fun _Jo2 => .cons
                                       (fun po => .jump Jfin.1 (.var po.1, (.var po.2.1,
                                         (.var po.2.2.1, ())))) .nil) fun Jo2 =>
                                     fs_pass2_push_expr hp pW2 p63.2.2.2.1 cref p72.2.2.1 p62.1
                                       canP anyP wstkC Jo2.1)))))))) .nil)
                 fun Js3 => fs_reduce_k_expr pRepr pArena pVals pLitMark pTmp cv64 cref csz Js3.1)))
          (.jump Js1 ())) (.jump Js1 ())) (.jump Js1 ())

@[expose] public def fs_pass2_expr {V : Ty → Type} {L : List Ty → Type}
    (hp nlits tl pRepr pArena pVals pLitMark pTmp pScr pW2 pWvec ncand ticksInit
      wstkInit cv64 iInit : V i64) : Expr V L [i64] :=
  .group (sig := [[i64, i64, .bool, .bool, i64]]) (fun Js => .cons (fun p40 =>
    .group (sig := [[]]) (fun _Js1 => .cons (fun _ =>
       fs_flush_expr hp nlits pW2 pWvec p40.1 iInit p40.2.2.2.1) .nil) fun Js1 =>
    fs_pass2_body_expr hp tl pRepr pArena pVals pLitMark pTmp pScr pW2 pWvec ncand
      p40.2.2.2.2.1 p40.2.1 p40.1 cv64 p40.2.2.1 p40.2.2.2.1 Js.1 Js1.1) .nil)
  fun Js => .jump Js.1 (.var wstkInit, (.var ticksInit, (.imm true, (.imm false, (.imm 0, ())))))

/-! ## 3. Pass-2 Push & Unit Helpers (`fs_pass2_push_wp`, `fs_pass2_unit_wp`) -/

private theorem fs_pass2_push_wp (Γ : Env) (hWatchPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mc : Mem 64} {hp : BitVec 64}
    {msz cref lr : Val i32} {cRed canP anyP : Bool}
    {Jo2 : Cont [i64, .bool, .bool]}
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (hcr_ref : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hlr_lt : lr.toNat < 2 * h.cur_vars.toNat)
    (hmc : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) mc)
    (hJo2 : ∀ (h' : FullHdr) (vs' : ArrVals) (canP' anyP' : Bool) (m' : Mem 64),
      h'.CfgEq h → h'.arena_len = h.arena_len →
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' →
      vs'.lit_mark = vs.lit_mark → vs'.arena = vs.arena → vs'.scratch_buf = vs.scratch_buf →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' →
      Jo2 (h'.watch_stk, canP', anyP', ()) m') :
    wp Γ Q X (fs_pass2_push_expr hp h.work_stk2 msz cref lr cRed canP anyP h.watch_stk Jo2) mc := by
  have hmx := hst.core.bounds.max_vars_lt; unfold dimacsBound at hmx
  have hac := hst.core.bounds.arena_cap_lt; unfold dimacsBound at hac
  have hcv_le := hst.core.bounds.cur_vars_le
  have har_le := hst.core.bounds.arena_len_le
  have hwf := hst.core.witness.arena.refs_wf cref.toNat hcr_ref
  have hcr_lt31 : cref.toNat < 0x80000000 := by omega
  have hcr_ne : cref ≠ 0xFFFFFFFF#32 := fun he => by rw [he] at hcr_lt31; revert hcr_lt31; decide
  have hw2_len : vs.work_stk2.length = 2 * h.max_vars.toNat := hst.arr_lens .work_stk2 (by decide)
  have hdw : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    have hw := hst.core.witness.watches
    unfold ModeWatchesInv at hw; simpa [hst.core.dense_nonzero] using hw
  unfold fs_pass2_push_expr
  sym =>
    fstep
    · ftactic =>
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group (ts := [i32]) (fun (pt, ()) mt => mt = mc ∧
                pt = if cRed then 0x40000000#32 else 0#32)
              (fun _ ⟨pt, ⟨⟩⟩ mt ⟨hmt, hpt⟩ => by
                subst mt
                have hw0 := fs_w0_pack_props cRed msz
                rw [← hpt] at hw0
                let w0p := 536870912#32 ||| pt ||| (msz &&& 536870911#32)
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_group (ts := [i64, .bool, .bool])
                      (fun (wstk', canP', anyP', ()) mop => ∃ h' vs',
                        wstk' = h'.watch_stk ∧ h'.CfgEq h ∧ h'.arena_len = h.arena_len ∧
                        CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' ∧
                        vs'.lit_mark = vs.lit_mark ∧ vs'.arena = vs.arena ∧
                        vs'.scratch_buf = vs.scratch_buf ∧
                        (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) mop)
                      (fun _ ⟨wstk', canP', anyP', ⟨⟩⟩ mop
                        ⟨h', vs', hw_eq, hcfg', hal', hst', hlm', har', hsc', hmop⟩ => by
                        subst hw_eq
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact hJo2 h' vs' canP' anyP' mop hcfg' hal' hst' hlm' har' hsc'
                              hmop) ?_
                    intro Jw hJw
                    have hmc_wp : (Eq (h.At hp) ⋆ ArrSet h watchPushArrs vs ⋆
                        (ArrSet h (congFwdSubsumeArrs.filter (· ∉ watchPushArrs)) vs ⋆ R)) mc := by
                      rw [fs_carve_watchPush] at hmc; framecalc
                    refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hWatchPush
                    refine ⟨h, vs, _, cg_watchHdrBounds_of_denseHdr hst.core.bounds,
                      fun a ha => hst.arr_lens a (watchPushArrs_sub_fwdSubsume ha), hdw.layout,
                      (fun h1 => absurd h1 (by decide)),
                      fun _ => ⟨by simpa [w0p] using hw0.2.1, hcr_ne⟩,
                      hmc_wp, ?_⟩
                    intro ok wvec' wstk' wsort' wlen' wu' m_wp _h' _vs' hwb' hlen_wp hlay' hoth
                      hok_t hok_f hm_wp
                    let h' := pushWatchHdr h wlen' wu'
                    let vs_wp := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
                    let vs' := cgOverlay watchPushArrs vs_wp vs
                    have hcfg' : h'.CfgEq h := rfl
                    have hst' : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' :=
                      fs_coreState_of_pushWatch hst hwb' hlen_wp hlay' hoth
                        (fun ht => let ⟨h1, _, h3, h4, h5, h6⟩ := hok_t ht;
                          ⟨h1, h3, h4, h5, h6 rfl⟩)
                        (fun hf hl => (hok_f hf).1 hl)
                        ⟨by simpa [w0p] using hw0.1, hcr_lt31, hcr_ref,
                          by simpa [w0p] using hw0.2.2⟩
                    have hlm' : vs'.lit_mark = vs.lit_mark :=
                      cgOverlay_not_mem (a := .lit_mark) (by decide)
                    have har' : vs'.arena = vs.arena :=
                      cgOverlay_not_mem (a := .arena) (by decide)
                    have hsc' : vs'.scratch_buf = vs.scratch_buf :=
                      cgOverlay_not_mem (a := .scratch_buf) (by decide)
                    have hm_pack : (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m_wp := by
                      have hrest : ArrSet h (congFwdSubsumeArrs.filter (· ∉ watchPushArrs)) vs =
                          ArrSet h' (congFwdSubsumeArrs.filter (· ∉ watchPushArrs)) vs :=
                        ArrSet.congr_hdr (by rfl)
                      rw [cgOverlay_arrSet watchPushArrs_sub_fwdSubsume congFwdSubsumeArrs_nodup
                        (by decide), ← hrest]
                      framecalc
                    clear hmc hmc_wp hm_wp
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hmv' : h'.max_vars.toNat = h.max_vars.toNat :=
                            congrArg (BitVec.toNat ∘ FullHdrCfg.max_vars) hcfg'
                          have hw2_len' : vs'.work_stk2.length = 2 * h'.max_vars.toNat :=
                            hst'.arr_lens .work_stk2 (by decide)
                          have hlr_z : (lr.setWidth 64).toNat = lr.toNat :=
                            BitVec.toNat_setWidth_of_le (by omega)
                          have hm_w2 : (Eq (h'.At hp) ⋆
                              array (t := i32) h'.work_stk2 vs'.work_stk2 ⋆
                              ArrSet h' (congFwdSubsumeArrs.filter (· ∉ [.work_stk2])) vs' ⋆ R)
                              m_wp := by
                            rw [fs_carve_w2] at hm_pack; framecalc
                          clear hm_pack
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              let w2' := vs'.work_stk2.set lr.toNat
                                ((vs'.work_stk2[lr.toNat]'(by omega)) + 1#32)
                              let vs'' := vs'.set .work_stk2 w2'
                              have hst'' : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0
                                  vs'' :=
                                fs_coreState_set_arr hst' (a := .work_stk2) (by decide)
                                  (by exact List.length_set.trans hw2_len')
                              have hlm'' : vs''.lit_mark = vs.lit_mark :=
                                (ArrVals.get_set_ne vs' (a := .work_stk2) (b := .lit_mark)
                                  (by decide) w2').trans hlm'
                              have har'' : vs''.arena = vs.arena :=
                                (ArrVals.get_set_ne vs' (a := .work_stk2) (b := .arena)
                                  (by decide) w2').trans har'
                              have hsc'' : vs''.scratch_buf = vs.scratch_buf :=
                                (ArrVals.get_set_ne vs' (a := .work_stk2) (b := .scratch_buf)
                                  (by decide) w2').trans hsc'
                              refine ⟨h', vs'', rfl, hcfg', rfl, hst'', hlm'', har'', hsc'', ?_⟩
                              rw [fs_carve_w2 h' vs'']
                              have hrest2 : ArrSet h' (congFwdSubsumeArrs.filter
                                  (· ∉ [.work_stk2])) vs'' =
                                  ArrSet h' (congFwdSubsumeArrs.filter
                                    (· ∉ [.work_stk2])) vs' :=
                                ArrSet.congr_vals fun a ha => by
                                  have hf := (List.mem_filter.mp ha).2
                                  simp only [decide_eq_true_eq] at hf
                                  exact ArrVals.get_set_ne vs' (a := .work_stk2) (b := a)
                                    (fun he => hf (by subst he; decide)) w2'
                              rw [hrest2]
                              have hw2_e : vs''.work_stk2 = w2' :=
                                ArrVals.get_set_self vs' .work_stk2 w2'
                              have hlr_bv : (lr.setWidth 64).toNat = lr.toNat := hlr_z
                              rw [hw2_e]
                              dsimp only [w2']
                              fold_pk
                              framecalc
                      · ftactic =>
                          exact ⟨h', vs', rfl, hcfg', rfl, hst', hlm', har', hsc', hm_pack⟩)
              (fun Jt hJt => by
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hcr : cRed = true := by assumption
                      exact ⟨rfl, by rw [hcr]; decide⟩
                  · ftactic =>
                      have hcr : cRed = false := by assumption
                      exact ⟨rfl, by rw [hcr]; decide⟩)
    · ftactic =>
        sym =>
          fsteps_nogrp
          ftactic => exact hJo2 h vs canP anyP mc rfl rfl hst rfl rfl rfl hmc

private theorem fs_pass2_unit_wp (Γ : Env) (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mk : Mem 64} {hp : BitVec 64}
    {cref chdr csz : Val i32} {cRed : Bool} {kOk : Expr Val Cont [i64]}
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (hcr_ref : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena cref.toNat = false)
    (hcsz : arenaClauseSize vs.arena cref.toNat = csz.toNat)
    (hcr_hdr : vs.arena[cref.toNat]'(by
      have hac := hst.core.bounds.arena_cap_lt; unfold dimacsBound at hac
      have := hst.core.witness.arena.refs_wf cref.toNat hcr_ref
      have := hst.core.bounds.arena_len_le
      have har_len : vs.arena.length = h.arena_cap.toNat := hst.arr_lens .arena (by decide)
      omega) = chdr)
    (htmp0 : (vs.tmp_lits[0]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hlm1 : FsMarkOk h.max_vars.toNat h.cur_vars.toNat 1 vs.tmp_lits vs.lit_mark)
    (hsem : FsRedSem F_cur vs.arena vs.tmp_lits cref.toNat csz.toNat 1)
    (htail : FwdArenaTail h0 vs0 vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) mk)
    (hkOk : ∀ h' vs' m', h'.CfgEq h → h'.arena_len = h.arena_len →
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' →
      FwdArenaTail h0 vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      vs'.scratch_buf = vs.scratch_buf →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' → wp Γ Q X kOk m')
    (hRet20 : ∀ h' vs' m', CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' →
      FwdArenaTail h0 vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      F0.Unsat → (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' → Q (20#64, ()) m') :
    wp Γ Q X
      (.load i32 (.var (h.tmp_lits + BitVec.ofNat 64 0 * 4, ()).1) fun u0 =>
       .let_ ⟨.zext 32 64, (.var u0, ())⟩ fun pu4 =>
       .let_ ⟨.add i64, (.var h.lit_mark, (.var pu4.1, ()))⟩ fun pu5 =>
       .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun pu6 =>
       .store (t := i8) (.var pu6.1) (.var pu5.1)
         (.let_ ⟨.zext 32 64, (.var cref, ())⟩ fun pm1 =>
          .let_ ⟨.mul i64, (.var pm1.1, (.imm 4, ()))⟩ fun pm2 =>
          .let_ ⟨.add i64, (.var h.arena, (.var pm2.1, ()))⟩ fun pm3 =>
          .let_ ⟨.or i32, (.var chdr, (.imm 524288, ()))⟩ fun pm4 =>
          .store (t := i32) (.var pm4.1) (.var pm3.1)
            (.let_ ⟨.add i64, (.var hp, (.imm 472, ()))⟩ fun pg1 =>
             .load i64 (.var pg1.1) fun ldg =>
             .let_ ⟨.add i64, (.var ldg, (.imm 3, ()))⟩ fun pg2 =>
             .let_ ⟨.zext 32 64, (.var csz, ())⟩ fun pg3 =>
             .let_ ⟨.add i64, (.var pg2.1, (.var pg3.1, ()))⟩ fun pg4 =>
             .let_ ⟨.add i64, (.var hp, (.imm 472, ()))⟩ fun pg5 =>
             .store (t := i64) (.var pg4.1) (.var pg5.1)
               (fs_dec_red_irred_expr hp cRed
                 (.let_ ⟨.sext 32 64, (.imm 0, ())⟩ fun pu7 =>
                  .let_ ⟨.mul i64, (.var pu7.1, (.imm 4, ()))⟩ fun pu8 =>
                  .let_ ⟨.add i64, (.var h.tmp_lits, (.var pu8.1, ()))⟩ fun pu9 =>
                  .load i32 (.var pu9.1) fun u0b =>
                  .call "kissat_assign_unit" (as := [i64, i32]) (bs := [.bool])
                    (Arg.var hp, (Arg.var u0b, ())) fun pok =>
                  .jnz (.var pok.1) kOk (.ret (.imm 20, ()))))))) mk := by
  have hmx := hst.core.bounds.max_vars_lt; unfold dimacsBound at hmx
  have hac := hst.core.bounds.arena_cap_lt; unfold dimacsBound at hac
  have hcv_le := hst.core.bounds.cur_vars_le
  have har_le := hst.core.bounds.arena_len_le
  have htmp_len : vs.tmp_lits.length = h.max_vars.toNat := hst.arr_lens .tmp_lits (by decide)
  have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hst.arr_lens .lit_mark (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hst.arr_lens .arena (by decide)
  have h0_tmp : 0 < vs.tmp_lits.length := by
    have : 0 < h.cur_vars.toNat := by omega
    omega
  let u0 := vs.tmp_lits[0]'h0_tmp
  have hu0_lt : u0.toNat < 2 * h.cur_vars.toNat := by
    simpa [u0, List.getElem?_eq_getElem h0_tmp] using htmp0
  have hu0_z : (u0.setWidth 64).toNat = u0.toNat := BitVec.toNat_setWidth_of_le (by omega)
  have hwf := hst.core.witness.arena.refs_wf cref.toNat hcr_ref
  have hcr_arr : cref.toNat < vs.arena.length := by omega
  have hcr_z : (cref.setWidth 64).toNat = cref.toNat := BitVec.toNat_setWidth_of_le (by omega)
  let lm' := vs.lit_mark.set u0.toNat 0#8
  have hu0_lm : u0.toNat < vs.lit_mark.length := by rw [hlm_len]; omega
  have hclr : CongLitMarksClear h.max_vars.toNat lm' :=
    fsMarkOk_clear_done (msz := 1) (tmp := vs.tmp_lits)
      (fs_lm_clear_step (k := 0) (by omega) h0_tmp hu0_lm (fsMarkOk_clear_zero hlm1))
  let vs_cl := vs.set .lit_mark lm'
  have hst_cl : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_cl :=
    fs_coreState_set_arr hst (a := .lit_mark) (by decide)
      (by exact List.length_set.trans hlm_len)
  have htmp0_val : vs.tmp_lits[0]?.getD 0#32 = u0 := by
    simp only [u0, List.getElem?_eq_getElem h0_tmp, Option.getD_some]
  have htmp0_z : ((vs.tmp_lits[0]?.getD 0#32).setWidth 64).toNat < vs.lit_mark.length := by
    rw [htmp0_val, hu0_z]; exact hu0_lm
  have hent_u : (cnfOfClauses F_cur).EntailsClause (cnfClause [u0.toNat]) := by
    have h1 := fs_msz1_entails har_len hst.core hcr_ref hng hcsz hsem
    simpa [u0, List.getElem?_eq_getElem h0_tmp] using h1
  let ag' := h.arena_garbage + 3#64 + csz.setWidth 64
  let h_mg := h.set_arena_garbage ag'
  let vs_mg := vs_cl.set .arena
    (vs_cl.arena.set cref.toNat ((vs_cl.arena[cref.toNat]'(by exact hcr_arr)) ||| 0x00080000#32))
  have hst_mg : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h_mg vs0 vs_mg :=
    fs_coreState_markGarb hst_cl hcr_ref hcr_arr ag'
  have hlm_mg : CongLitMarksClear h_mg.max_vars.toNat vs_mg.lit_mark := hclr
  have hm_ca : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i8) h.lit_mark vs.lit_mark ⋆ array (t := i32) h.arena vs.arena ⋆
      ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.tmp_lits, .lit_mark, .arena])) vs ⋆ R) mk := by
    have hc := ArrSet.carve (h := h) (as := congFwdSubsumeArrs) (vs := vs)
      [.tmp_lits, .lit_mark, .arena] (by decide) congFwdSubsumeArrs_nodup (by decide)
    rw [hc] at hm
    simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using hm
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      have hrest_au : ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.tmp_lits, .lit_mark, .arena]))
          vs =
          ArrSet h_mg (congFwdSubsumeArrs.filter
            (· ∉ [.tmp_lits, .lit_mark, .arena])) vs_mg := by
        refine (ArrSet.congr_vals fun a ha => ?_).trans (ArrSet.congr_hdr (by rfl))
        have hf := (List.mem_filter.mp ha).2; simp only [decide_eq_true_eq] at hf
        have hna : a ≠ .arena := fun he => hf (by subst he; decide)
        have hnl : a ≠ .lit_mark := fun he => hf (by subst he; decide)
        exact ((ArrVals.get_set_ne vs_cl hna _).trans (ArrVals.get_set_ne vs hnl lm')).symm
      refine fs_dec_red_irred_wp Γ hst_mg (by
          have hc := ArrSet.carve (h := h_mg) (as := congFwdSubsumeArrs) (vs := vs_mg)
            [.tmp_lits, .lit_mark, .arena] (by decide) congFwdSubsumeArrs_nodup (by decide)
          rw [hc]
          dsimp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]
          have htmp_e : vs_mg.tmp_lits = vs.tmp_lits := rfl
          have hlm_e : vs_mg.lit_mark = lm' := rfl
          have har_e : vs_mg.arena = vs.arena.set cref.toNat (chdr ||| 524288#32) := by
            rw [← hcr_hdr]; rfl
          rw [htmp_e, hlm_e, har_e, ← hrest_au]
          have h_tmp_ptr : h_mg.tmp_lits = h.tmp_lits := rfl
          have h_lm_ptr : h_mg.lit_mark = h.lit_mark := rfl
          have h_ar_ptr : h_mg.arena = h.arena := rfl
          rw [h_tmp_ptr, h_lm_ptr, h_ar_ptr]
          dsimp only [ag', h_mg, lm', u0]
          fold_pk
          framecalc)
        fun h_d m_d hcfg_d hal_d _ hst_d hm_d => ?_
      have htmp_d_ptr : h.tmp_lits = h_d.tmp_lits := congrArg FullHdrCfg.tmp_lits hcfg_d
      have hm_d_tmp : (Eq (h_d.At hp) ⋆ array (t := i32) h_d.tmp_lits vs.tmp_lits ⋆
          ArrSet h_d (congFwdSubsumeArrs.filter (· ∉ [.tmp_lits])) vs_mg ⋆ R) m_d := by
        have hc := ArrSet.carve (h := h_d) (as := congFwdSubsumeArrs) (vs := vs_mg)
          [.tmp_lits] (by decide) congFwdSubsumeArrs_nodup (by decide)
        have h1 := hm_d; rw [hc] at h1
        have ht : vs_mg.tmp_lits = vs.tmp_lits := rfl
        simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc, ht] using h1
      rw [htmp_d_ptr]
      sym =>
        fsteps_nogrp
        ftactic =>
          clear hm_d_tmp
          refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hAddUnit
          refine ⟨F0, F_cur, h_d, vs_mg,
            ArrSet h_d (congFwdSubsumeArrs.filter (· ∉ assignUnitArrs)) vs_mg ⋆ R,
            cg_assignUnitOk_of_core hst_d.core.bounds
              (fun a ha => hst_d.arr_lens a (assignUnitArrs_sub_fwdSubsume ha)) hst_d.core.witness,
            fun _ => hent_u, ?_, ?_⟩
          · rw [show (Eq (h_d.At hp) ⋆ ArrSet h_d assignUnitArrs vs_mg ⋆
                (ArrSet h_d (congFwdSubsumeArrs.filter (· ∉ assignUnitArrs)) vs_mg ⋆ R)) =
                (Eq (h_d.At hp) ⋆ ArrSet h_d congFwdSubsumeArrs vs_mg ⋆ R) by
              rw [fs_carve_assignUnit]; ac_rfl]
            exact hm_d
          intro ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' vs1 m1 _h1
            hpost1 hm1
          let h1 := assignUnitHdr h_d te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql'
          have hst1 := cg_coreState_of_assignUnit hst_d hpost1
          have htail1 : FwdArenaTail h0 vs0 vs1 := fun idx hidx => by
            have har1 : vs1.arena = vs_mg.arena := hpost1.unowned_eq .arena (by decide)
            rw [har1]
            exact fs_arenaTail_markGarb htail hst.hdr.arena_len hst_cl.core.witness.arena
              hcr_ref hcr_arr idx hidx
          have hlm1' : CongLitMarksClear h1.max_vars.toNat vs1.lit_mark := by
            have hne_lm : vs1.lit_mark = vs_mg.lit_mark := hpost1.unowned_eq .lit_mark (by decide)
            have hmv_d : h_d.max_vars = h_mg.max_vars := (congrArg FullHdrCfg.max_vars hcfg_d).symm
            change CongLitMarksClear h_d.max_vars.toNat vs1.lit_mark
            rw [hne_lm, hmv_d]; exact hlm_mg
          have hsc1 : vs1.scratch_buf = vs.scratch_buf :=
            hpost1.unowned_eq .scratch_buf (by decide)
          have hm1_pack : (Eq (h1.At hp) ⋆ ArrSet h1 congFwdSubsumeArrs vs1 ⋆ R) m1 := by
            have hrest : ArrSet h_d (congFwdSubsumeArrs.filter (· ∉ assignUnitArrs)) vs_mg =
                ArrSet h1 (congFwdSubsumeArrs.filter (· ∉ assignUnitArrs)) vs1 :=
              (ArrSet.congr_vals fun a ha => by
                have hf := (List.mem_filter.mp ha).2; simp only [decide_eq_true_eq] at hf
                exact (hpost1.unowned_eq a hf).symm).trans (ArrSet.congr_hdr (by rfl))
            rw [fs_carve_assignUnit, ← hrest]; framecalc
          sym =>
            fsteps_nogrp
            · ftactic => exact hkOk h1 vs1 m1 hcfg_d hal_d hst1 htail1 hlm1' hsc1 hm1_pack
            · ftactic =>
                have hu0 := (hpost1.on_false_lt (by
                  change u0.toNat < 2 * h_d.cur_vars.toNat
                  rw [hst_d.hdr.cur_vars, hst.hdr.cur_vars.symm]; exact hu0_lt) (by assumption)).1
                exact hRet20 h1 vs1 m1 hst1 htail1 hlm1' hu0 hm1_pack

/-! ## 4. Pass-2 Body & Loop (`fs_pass2_body_wp`, `fs_pass2_wp`) -/

private theorem fs_pass2_body_wp (Γ : Env)
    (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hWatchPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m2 : Mem 64} {hp : BitVec 64}
    {tl ncand ci tk2 : Val i64} {canP anyP : Bool}
    {Js : Cont [i64, i64, .bool, .bool, i64]} {Js1 : Cont []}
    (hnc_le : ncand.toNat ≤ h.scratch_cap.toNat / 2)
    (_hci_le : ci.toNat ≤ ncand.toNat) (_htk2_le : tk2.toNat ≤ tl.toNat)
    (htl_le : tl.toNat ≤ 0x7FFFFFFFFFFFFFFF)
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (htail : FwdArenaTail h0 vs0 vs)
    (hlm : CongLitMarksClear h.max_vars.toNat vs.lit_mark)
    (hpairs : CongPairsOk (fun _ cr => cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
      vs.scratch_buf ncand.toNat)
    (hm2 : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) m2)
    (hJs : ∀ (h' : FullHdr) (vs' : ArrVals) (tk' : Val i64) (canP' anyP' : Bool) (ci' : Val i64)
      (m' : Mem 64), h'.CfgEq h → h'.arena_len = h.arena_len → ci.toNat < ncand.toNat →
      ci'.toNat = ci.toNat + 1 → tk'.toNat ≤ tl.toNat →
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' →
      FwdArenaTail h0 vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      CongPairsOk (fun _ cr => cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
        vs'.scratch_buf ncand.toNat →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' →
      Js (h'.watch_stk, tk', canP', anyP', ci', ()) m')
    (hJs1 : Js1 () m2)
    (hQ : ∀ r h' vs' m', CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' →
      FwdArenaTail h0 vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (fs_pass2_body_expr hp tl h.repr h.arena h.values h.lit_mark h.tmp_lits
      h.scratch_buf h.work_stk2 h.watch_vec ncand ci tk2 h.watch_stk h.cur_vars
      canP anyP Js Js1) m2 := by
  have hmx := hst.core.bounds.max_vars_lt; unfold dimacsBound at hmx
  have hac := hst.core.bounds.arena_cap_lt; unfold dimacsBound at hac
  have hsc := hst.core.caps.scratch_cap_lt; unfold dimacsBound at hsc
  have hcv_le := hst.core.bounds.cur_vars_le
  have har_le := hst.core.bounds.arena_len_le
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat :=
    hst.arr_lens .scratch_buf (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hst.arr_lens .arena (by decide)
  have htmp_len : vs.tmp_lits.length = h.max_vars.toNat := hst.arr_lens .tmp_lits (by decide)
  have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hst.arr_lens .lit_mark (by decide)
  have hm_sc_ar : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      array (t := i32) h.arena vs.arena ⋆
      ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.scratch_buf, .arena])) vs ⋆ R) m2 := by
    have hc := ArrSet.carve (h := h) (as := congFwdSubsumeArrs) (vs := vs)
      [.scratch_buf, .arena] (by decide) congFwdSubsumeArrs_nodup (by decide)
    rw [hc] at hm2
    simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using hm2
  clear hm2
  unfold fs_pass2_body_expr
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hci_lt : ci.toNat < ncand.toNat := BitVec.lt_def.mp (by assumption)
        have htk2_lt : tk2.toNat < tl.toNat := BitVec.lt_def.mp (by assumption)
        have hci1 : (ci + 1).toNat = ci.toNat + 1 := by
          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have htk21 : (tk2 + 1).toNat = tk2.toNat + 1 := by
          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hci2 : (ci <<< BitVec.signExtend 64 1#32).toNat = 2 * ci.toNat := by
          rw [show (ci <<< BitVec.signExtend 64 1#32) = ci <<< (1 : Nat) from rfl,
            BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
            Nat.mod_eq_of_lt (by omega)]
        have hci21 : (ci <<< BitVec.signExtend 64 1#32 + 1#64).toNat = 2 * ci.toNat + 1 := by
          rw [BitVec.toNat_add, hci2, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hci2_lt : 2 * ci.toNat + 1 < vs.scratch_buf.length := by omega
        have hci_arr : (ci <<< (1 : BitVec 64) + 1#64).toNat < vs.scratch_buf.length := by
          rw [show (1 : BitVec 64) = BitVec.signExtend 64 1#32 from rfl, hci21]; omega
        let cref := vs.scratch_buf[2 * ci.toNat + 1]'hci2_lt
        have hcr_ref0 : cref.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat := by
          have h := hpairs ci.toNat hci_lt
          simp only [List.getElem?_eq_getElem hci2_lt, Option.getD_some] at h
          exact h
        have hcr_ref : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat :=
          hst.arena_refs.symm ▸ hcr_ref0
        have hwf := hst.core.witness.arena.refs_wf cref.toNat hcr_ref
        have hcr_z : (cref.setWidth 64).toNat = cref.toNat := BitVec.toNat_setWidth_of_le (by omega)
        have hcr2_n : (cref.setWidth 64 + 2).toNat = cref.toNat + 2 := by
          rw [BitVec.toNat_add, hcr_z, show (2 : BitVec 64).toNat = 2 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hcr_arr : (cref.setWidth 64).toNat < vs.arena.length := by omega
        have hcr2_arr : (cref.setWidth 64 + 2).toNat < vs.arena.length := by omega
        have hcref_eq :
            (vs.scratch_buf[(ci <<< (1 : BitVec 64) + 1#64).toNat]?.getD 0#32) = cref := by
          have hi : (ci <<< (1 : BitVec 64) + 1#64).toNat = 2 * ci.toNat + 1 := by
            rw [show (1 : BitVec 64) = BitVec.signExtend 64 1#32 from rfl, hci21]
          simp only [hi, cref, List.getElem?_eq_getElem hci2_lt, Option.getD_some]
        let chdr := vs.arena[cref.toNat]'(by omega)
        let csz := vs.arena[cref.toNat + 2]'(by omega)
        have hcsz_eq : arenaClauseSize vs.arena cref.toNat = csz.toNat := by
          unfold arenaClauseSize
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hm2_pack : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) m2 := by
          have hc := ArrSet.carve (h := h) (as := congFwdSubsumeArrs) (vs := vs)
            [.scratch_buf, .arena] (by decide) congFwdSubsumeArrs_nodup (by decide)
          rw [hc]; dsimp only [ArrSet.cons, ArrSet.nil, arrAtom]; framecalc
        sym =>
          fsteps_nogrp
          ftactic =>
          refine wp_join_group (ts := []) (fun () msk => msk = m2) ?_ ?_
          · intro _ ⟨⟩ msk hmsk
            subst msk
            sym =>
              fsteps_nogrp
              ftactic =>
                exact hJs h vs (tk2 + 1) canP anyP (ci + 1) m2 rfl rfl hci_lt hci1
                  (by rw [htk21]; omega) hst htail hlm hpairs hm2_pack
          intro Js2 hJs2
          sym =>
            fsteps_nogrp
            · ftactic => rfl
            · ftactic =>
              have hgarb0 : (chdr &&& 524288#32) = 0#32 := by
                dsimp only [chdr, cref]; grind
              have hng_c : arenaClauseGarb vs.arena cref.toNat = false := by
                unfold arenaClauseGarb arenaHdr
                rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                exact fs_garb_false_of_and hgarb0
              have hcsz_cv : csz.toNat ≤ h.cur_vars.toNat := by
                rw [← hcsz_eq]; exact fs_size_cv_le har_len hst.core hcr_ref hng_c
              let cRed : Bool := ((chdr &&& 4194304#32) != 0#32)
              refine wp_join_group (ts := [.bool, .bool, .bool, i32, i32])
                (fun (sat, taut, ovf, msz, _k, ()) mk => ∃ repr_k tmp_k lm_k,
                  let vsk := ((vs.set .repr repr_k).set .tmp_lits tmp_k).set .lit_mark lm_k
                  CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vsk ∧
                  msz.toNat ≤ h.cur_vars.toNat ∧
                  FsMarkOk h.max_vars.toNat h.cur_vars.toNat msz.toNat tmp_k lm_k ∧
                  (sat = false → taut = false → ovf = false →
                    FsRedSem F_cur vs.arena tmp_k cref.toNat csz.toNat msz.toNat) ∧
                  (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vsk ⋆ R) mk) ?_
                (fun Jk2_ex hJk2_ex =>
                  fs_reduce_k_wp Γ hFind hst hlm hcr_ref hng_c hcsz_eq hm2_pack
                    fun sat taut ovf msz k_r mk h => hJk2_ex (sat, taut, ovf, msz, k_r, ()) mk h)
              rintro _ ⟨sat, taut, ovf, msz, _k, ⟨⟩⟩ mk
                ⟨repr_k, tmp_k, lm_k, hstk, hmsz_cv, hmk_ok, hsem_ok, hmk⟩
              let vsk := ((vs.set .repr repr_k).set .tmp_lits tmp_k).set .lit_mark lm_k
              have har_k : vsk.arena = vs.arena := rfl
              have hsc_k : vsk.scratch_buf = vs.scratch_buf := rfl
              have hcr_ref_k : cref.toNat ∈ arenaClauseRefs vsk.arena h.arena_len.toNat := hcr_ref
              have hcr_arr_k : cref.toNat < vsk.arena.length := by rw [har_k]; omega
              have hchdr_k : vsk.arena[cref.toNat]'hcr_arr_k = chdr := rfl
              have hpairs_k : CongPairsOk (fun _ cr => cr.toNat ∈ arenaClauseRefs vs0.arena
                  h0.arena_len.toNat) vsk.scratch_buf ncand.toNat := by
                rw [hsc_k]; exact hpairs
              refine wp_join_group (ts := []) (fun () mm => mm = mk ∧ (sat = true ∨ taut = true))
                (fun _ ⟨⟩ mm ⟨hmm, _⟩ => by
                  subst mm
                  refine fs_clear_lm_wp Γ hstk hmk hmsz_cv hmk_ok
                    fun lm' mc hstc hclrc hmc => by
                      have har_lm : (vsk.set .lit_mark lm').arena = vs.arena := rfl
                      have hcr_arr_lm :
                          (cref.setWidth 64).toNat < (vsk.set .lit_mark lm').arena.length := by
                        rw [har_lm, hcr_z]; omega
                      have hm_ar : (Eq (h.At hp) ⋆
                          array (t := i32) h.arena (vsk.set .lit_mark lm').arena ⋆
                          ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.arena]))
                            (vsk.set .lit_mark lm') ⋆ R) mc := by
                        rw [fs_carve_arena] at hmc; framecalc
                      clear hmc
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          let vsm := (vsk.set .lit_mark lm').set .arena
                            ((vsk.set .lit_mark lm').arena.set cref.toNat
                              (((vsk.set .lit_mark lm').arena[cref.toNat]'hcr_arr_k) |||
                                0x00080000#32))
                          let hm := h.set_arena_garbage
                            (h.arena_garbage + 3#64 + csz.setWidth 64)
                          have hstm := fs_coreState_markGarb hstc hcr_ref_k hcr_arr_k
                            (h.arena_garbage + 3#64 + csz.setWidth 64)
                          have hrestm : ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.arena]))
                              (vsk.set .lit_mark lm') =
                              ArrSet hm (congFwdSubsumeArrs.filter (· ∉ [.arena])) vsm :=
                            (ArrSet.congr_vals fun a ha => by
                              have hf := (List.mem_filter.mp ha).2
                              simp only [decide_eq_true_eq] at hf
                              exact (ArrVals.get_set_ne (vsk.set .lit_mark lm')
                                (a := .arena) (b := a)
                                (fun he => hf (by subst he; decide)) _).symm).trans
                              (ArrSet.congr_hdr (by rfl))
                          have htailm : FwdArenaTail h0 vs0 vsm :=
                            fs_arenaTail_markGarb htail hst.hdr.arena_len hstc.core.witness.arena
                              hcr_ref_k hcr_arr_k
                          refine fs_dec_red_irred_wp Γ hstm (by
                              rw [fs_carve_arena, ← hrestm]
                              have har_e : vsm.arena = (vsk.set .lit_mark lm').arena.set cref.toNat
                                  (((vsk.set .lit_mark lm').arena[cref.toNat]'hcr_arr_k) |||
                                    0x00080000#32) := rfl
                              rw [har_e, show
                                  ((vsk.set .lit_mark lm').arena[cref.toNat]'hcr_arr_k) |||
                                  0x00080000#32 = chdr ||| 524288#32 by rfl]
                              fold_pk; framecalc)
                            fun h_d m_d hcfg_d hal_d _ hst_d hm_d => by
                            have hmv_d : h_d.max_vars = h.max_vars :=
                              (congrArg FullHdrCfg.max_vars hcfg_d).symm
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                rw [show h.watch_stk = h_d.watch_stk from
                                  congrArg FullHdrCfg.watch_stk hcfg_d]
                                exact hJs h_d vsm (tk2 + 1) canP anyP (ci + 1) m_d hcfg_d hal_d
                                  hci_lt hci1 (by rw [htk21]; omega) hst_d htailm
                                  (hmv_d ▸ hclrc) hpairs_k hm_d) ?_
              intro Js4 hJs4
              sym =>
                fsteps_nogrp
                · ftactic => exact ⟨rfl, Or.inl (by assumption)⟩
                · ftactic => exact ⟨rfl, Or.inr (by assumption)⟩
                · ftactic =>
                    have hsat_f : sat = false := by assumption
                    have htaut_f : taut = false := by assumption
                    refine fs_clear_lm_wp Γ hstk hmk hmsz_cv hmk_ok
                      fun lm' mc hstc hclrc hmc => by
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact hJs h (vsk.set .lit_mark lm') (tk2 + 1) canP anyP (ci + 1) mc
                              rfl rfl hci_lt hci1 (by rw [htk21]; omega) hstc htail hclrc
                              hpairs_k hmc
                · ftactic =>
                    have hsat_f : sat = false := by assumption
                    have htaut_f : taut = false := by assumption
                    have hovf_f : ovf = false := by assumption
                    have hmsz0 : msz.toNat = 0 := by
                      have h0 : msz = 0 := by assumption
                      rw [h0]; rfl
                    have hu_cur : (cnfOfClauses F_cur).Unsat :=
                      fs_msz0_unsat (har_k.symm ▸ har_len) hstk.core hcr_ref_k
                        (har_k.symm ▸ hng_c) (har_k.symm ▸ hcsz_eq)
                        (har_k.symm ▸ (hmsz0 ▸ hsem_ok hsat_f htaut_f hovf_f))
                    let hinc := h.set_inconsistent 1#64
                    have hsti := fs_coreState_set_inc hstk hu_cur 1#64
                    refine hQ 20#64 hinc vsk _ hsti htail (fun l hl => by
                        rcases hmk_ok.2 l hl with h0 | ⟨j, hj, _⟩
                        · exact h0
                        · omega) (Or.inr rfl) (fun _ => hstk.core.witness.ext_sound.2 hu_cur) ?_
                    rw [← ArrSet.congr_hdr (show h.CfgEq hinc from rfl)]; framecalc
                · ftactic =>
                    have hsat_f : sat = false := by assumption
                    have htaut_f : taut = false := by assumption
                    have hovf_f : ovf = false := by assumption
                    have hmsz1 : msz.toNat = 1 := by
                      have h1 : msz = 1 := by assumption
                      rw [h1]; rfl
                    have htmp_k_eq : vsk.tmp_lits = tmp_k := rfl
                    have htmp0 : (vsk.tmp_lits[0]?.getD 0#32).toNat < 2 * h.cur_vars.toNat :=
                      hmk_ok.1 0 (by omega)
                    have hsem1 : FsRedSem F_cur vsk.arena vsk.tmp_lits cref.toNat csz.toNat 1 := by
                      rw [har_k, htmp_k_eq, ← hmsz1]
                      exact hsem_ok hsat_f htaut_f hovf_f
                    refine fs_pass2_unit_wp Γ hAddUnit (cRed := cRed) hstk hcr_ref_k
                      (by rw [har_k]; exact hng_c) (by rw [har_k]; exact hcsz_eq) hchdr_k
                      htmp0 (hmsz1 ▸ hmk_ok) hsem1 htail hmk ?_ ?_
                    · intro h' vs' m' hcfg' hal' hst' htail' hlm' hsc' hm'
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          have hws : h.watch_stk = h'.watch_stk :=
                            congrArg FullHdrCfg.watch_stk hcfg'
                          rw [hws]
                          exact hJs h' vs' (tk2 + 1) canP anyP (ci + 1) m' hcfg' hal' hci_lt hci1
                            (by rw [htk21]; omega) hst' htail' hlm' (by rw [hsc']; exact hpairs)
                            hm'
                    · intro h' vs' m' hst' htail' hlm' hu hm'
                      exact hQ 20#64 h' vs' m' hst' htail' hlm' (Or.inr rfl) (fun _ => hu) hm'
                · ftactic =>
                    have htmp_k_len : vsk.tmp_lits.length = h.max_vars.toNat :=
                      hstk.arr_lens .tmp_lits (by decide)
                    have h0_tmp : 0 < vsk.tmp_lits.length := by
                      have : 0 < h.cur_vars.toNat := by omega
                      omega
                    have hw2_k_len : vsk.work_stk2.length = 2 * h.max_vars.toNat :=
                      hstk.arr_lens .work_stk2 (by decide)
                    have h0_tmp_k : 0 < tmp_k.length := h0_tmp
                    let lr0 := vsk.tmp_lits[0]'h0_tmp
                    have hlr0_lt : lr0.toNat < 2 * h.cur_vars.toNat := by
                      have h1 := hmk_ok.1 0 (by
                        have hm0 : msz ≠ 0 := by assumption
                        have hm1 : msz ≠ 1 := by assumption
                        have : msz.toNat ≠ 0 := fun he => hm0 (BitVec.eq_of_toNat_eq he)
                        have : msz.toNat ≠ 1 := fun he => hm1 (BitVec.eq_of_toNat_eq he)
                        omega)
                      cases htmp : tmp_k with
                      | nil => simp [htmp] at h0_tmp_k
                      | cons x0 xs =>
                          rw [htmp] at h1
                          change x0.toNat < 2 * h.cur_vars.toNat at h1
                          have h2' : lr0 = x0 := by
                            dsimp only [lr0]
                            simp only [show vsk.tmp_lits = tmp_k from rfl, htmp]
                            rfl
                          rw [h2']; exact h1
                    have hlr0_z : (lr0.setWidth 64).toNat < vsk.work_stk2.length := by
                      rw [BitVec.toNat_setWidth_of_le (by omega), hw2_k_len]; omega
                    have hm_tw : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vsk.tmp_lits ⋆
                        array (t := i32) h.work_stk2 vsk.work_stk2 ⋆
                        ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.tmp_lits, .work_stk2])) vsk ⋆
                        R) mk := by
                      have hc := ArrSet.carve (h := h) (as := congFwdSubsumeArrs) (vs := vsk)
                        [.tmp_lits, .work_stk2] (by decide) congFwdSubsumeArrs_nodup (by decide)
                      have hmk' := hmk
                      rw [hc] at hmk'
                      simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp,
                        sep_assoc] using hmk'
                    sym =>
                     fsteps_nogrp
                     ftactic =>
                      clear hm_tw
                      refine fs_subsumption_wp Γ hFind hstk
                        (tl := tl) (by rw [htk21]; omega)
                        hlr0_lt hmsz_cv hmk_ok hmk ?_
                      intro tk_k _ lr _ sub_k vs_cl m_cl htkk_le hlr_lt hst_cl hne_cl hm_cl
                      have hmk_cl : FsMarkOk h.max_vars.toNat h.cur_vars.toNat msz.toNat
                          vs_cl.tmp_lits vs_cl.lit_mark := by
                        rw [show vs_cl.tmp_lits = vsk.tmp_lits from hne_cl .tmp_lits (by decide),
                          show vs_cl.lit_mark = vsk.lit_mark from hne_cl .lit_mark (by decide)]
                        exact hmk_ok
                      refine fs_clear_lm_wp Γ hst_cl hm_cl hmsz_cv hmk_cl
                        fun lm' mc hstc hclrc hmc => by
                        let vsc := vs_cl.set .lit_mark lm'
                        have har_c : vsc.arena = vs.arena := hne_cl .arena (by decide)
                        have hsc_c : vsc.scratch_buf = vs.scratch_buf :=
                          hne_cl .scratch_buf (by decide)
                        have hcr_ref_c : cref.toNat ∈ arenaClauseRefs vsc.arena h.arena_len.toNat :=
                          har_c ▸ hcr_ref
                        have hcr_arr_c : cref.toNat < vsc.arena.length := har_c ▸ hcr_arr_k
                        have hcr_z_c : (cref.setWidth 64).toNat < vsc.arena.length := by
                          rw [hcr_z]; exact hcr_arr_c
                        refine wp_join_group (ts := [i64, .bool, .bool])
                          (fun (wstk', canP', anyP', ()) mfin => ∃ h' vs',
                            wstk' = h'.watch_stk ∧ h'.CfgEq h ∧ h'.arena_len = h.arena_len ∧
                            CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' ∧
                            FwdArenaTail h0 vs0 vs' ∧
                            CongLitMarksClear h'.max_vars.toNat vs'.lit_mark ∧
                            vs'.scratch_buf = vs.scratch_buf ∧
                            (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) mfin)
                          (fun _ ⟨wstk', canP', anyP', ⟨⟩⟩ mfin
                            ⟨h', vs', hw_eq, hcfg', hal', hst', htail', hlm', hsc', hmfin⟩ => by
                            subst hw_eq
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                exact hJs h' vs' tk_k canP' anyP' (ci + 1) mfin hcfg' hal' hci_lt
                                  hci1 htkk_le hst' htail' hlm' (by rw [hsc']; exact hpairs) hmfin)
                          ?_
                        intro Jfin hJfin
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hm_ar : (Eq (h.At hp) ⋆ array (t := i32) h.arena vsc.arena ⋆
                                  ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.arena])) vsc ⋆ R)
                                  mc := by
                                rw [fs_carve_arena] at hmc; framecalc
                              clear hmc
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  let vsm := vsc.set .arena
                                    (vsc.arena.set cref.toNat ((vsc.arena[cref.toNat]'hcr_arr_c) |||
                                      0x00080000#32))
                                  let hm := h.set_arena_garbage
                                    (h.arena_garbage + 3#64 + csz.setWidth 64)
                                  have hstm := fs_coreState_markGarb hstc hcr_ref_c hcr_arr_c
                                    (h.arena_garbage + 3#64 + csz.setWidth 64)
                                  have htailm : FwdArenaTail h0 vs0 vsm :=
                                    fs_arenaTail_markGarb (fun idx hidx => by
                                      rw [har_c]; exact htail idx hidx) hst.hdr.arena_len
                                      hstc.core.witness.arena hcr_ref_c hcr_arr_c
                                  have hrestm : ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.arena]))
                                      vsc =
                                      ArrSet hm (congFwdSubsumeArrs.filter (· ∉ [.arena])) vsm :=
                                    (ArrSet.congr_vals fun a ha => by
                                      have hf := (List.mem_filter.mp ha).2
                                      simp only [decide_eq_true_eq] at hf
                                      exact (ArrVals.get_set_ne vsc (a := .arena) (b := a)
                                        (fun he => hf (by subst he; decide)) _).symm).trans
                                      (ArrSet.congr_hdr (by rfl))
                                  refine fs_dec_red_irred_wp Γ hstm (by
                                      rw [fs_carve_arena, ← hrestm]
                                      have har_e : vsm.arena = vsc.arena.set cref.toNat
                                          ((vsc.arena[cref.toNat]'hcr_arr_c) ||| 0x00080000#32) :=
                                        rfl
                                      rw [har_e, show ((vsc.arena[cref.toNat]'hcr_arr_c) |||
                                          0x00080000#32) = chdr ||| 524288#32 by
                                        simp only [har_c]; rfl]
                                      fold_pk; framecalc)
                                    fun h_d m_d hcfg_d hal_d _ hst_d hm_d => by
                                    have hmv_d : h_d.max_vars = h.max_vars :=
                                      (congrArg FullHdrCfg.max_vars hcfg_d).symm
                                    have hws_d : h.watch_stk = h_d.watch_stk :=
                                      congrArg FullHdrCfg.watch_stk hcfg_d
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        exact ⟨h_d, vsm, hws_d, hcfg_d, hal_d,
                                          hst_d, htailm, hmv_d ▸ hclrc, hsc_c, hm_d⟩
                          · ftactic =>
                              refine wp_join_group (ts := [i64, .bool, .bool])
                                (fun (wstk', canP', anyP', ()) mo => ∃ h' vs',
                                  wstk' = h'.watch_stk ∧ h'.CfgEq h ∧ h'.arena_len = h.arena_len ∧
                                  CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' ∧
                                  FwdArenaTail h0 vs0 vs' ∧
                                  CongLitMarksClear h'.max_vars.toNat vs'.lit_mark ∧
                                  vs'.scratch_buf = vs.scratch_buf ∧
                                  (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) mo)
                                (fun _ ⟨wstk', canP', anyP', ⟨⟩⟩ mo
                                  ⟨h', vs', hw_eq, hcfg', hal', hst', htail', hlm', hsc', hmo⟩ => by
                                  subst hw_eq
                                  sym =>
                                    fsteps_nogrp
                                    ftactic => exact ⟨h', vs', rfl, hcfg', hal', hst', htail',
                                      hlm', hsc', hmo⟩)
                                (fun Jo2 hJo2 =>
                                  fs_pass2_push_wp Γ hWatchPush hstc hcr_ref_c hlr_lt hmc
                                    fun h' vs' canP' anyP' m' hcfg' hal' hst' hlm' har' hsc' hm' =>
                                    hJo2 (h'.watch_stk, canP', anyP', ()) m'
                                      ⟨h', vs', rfl, hcfg', hal', hst',
                                       fun idx hidx => by rw [har', har_c]; exact htail idx hidx,
                                       by have hmv : h'.max_vars = h.max_vars :=
                                            (congrArg FullHdrCfg.max_vars hcfg').symm
                                          rw [hlm', hmv]; exact hclrc,
                                       by rw [hsc']; exact hsc_c, hm'⟩)

public theorem fs_pass2_wp (Γ : Env)
    (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hWatchPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 sio : FullHdr} {vs0 vsio : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mio : Mem 64} {hp : BitVec 64}
    {ncand ticksInit iInit : Val i64} {tl : Val i64}
    (_hnc_gt1 : 1 < ncand.toNat) (hnc_le : ncand.toNat ≤ sio.scratch_cap.toNat / 2)
    (htk_le : ticksInit.toNat ≤ tl.toNat) (htl_le : tl.toNat ≤ 0x7FFFFFFFFFFFFFFF)
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 sio vs0 vsio)
    (htail : FwdArenaTail h0 vs0 vsio)
    (hlm : CongLitMarksClear sio.max_vars.toNat vsio.lit_mark)
    (hpairs : CongPairsOk (fun _ cr => cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
      vsio.scratch_buf ncand.toNat)
    (hmio : (Eq (sio.At hp) ⋆ ArrSet sio congFwdSubsumeArrs vsio ⋆ R) mio)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' →
      FwdArenaTail h0 vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (fs_pass2_expr hp (sio.cur_vars <<< (1 : Nat)) tl sio.repr sio.arena sio.values
      sio.lit_mark sio.tmp_lits sio.scratch_buf sio.work_stk2 sio.watch_vec ncand ticksInit
      sio.watch_stk sio.cur_vars iInit) mio := by
  unfold fs_pass2_expr
  refine wp_loop_inv (ts := [i64, i64, .bool, .bool, i64])
    (fun (wstk_c, tk2, _canP, _anyP, ci, ()) m2 => ∃ h2 vs2,
      wstk_c = h2.watch_stk ∧ h2.CfgEq sio ∧ h2.arena_len = sio.arena_len ∧
      ci.toNat ≤ ncand.toNat ∧ tk2.toNat ≤ tl.toNat ∧
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h2 vs0 vs2 ∧
      FwdArenaTail h0 vs0 vs2 ∧
      CongLitMarksClear h2.max_vars.toNat vs2.lit_mark ∧
      CongPairsOk (fun _ cr => cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
        vs2.scratch_buf ncand.toNat ∧
      (Eq (h2.At hp) ⋆ ArrSet h2 congFwdSubsumeArrs vs2 ⋆ R) m2)
    (fun p _ => ncand.toNat - p.2.2.2.2.1.toNat)
    (fun Js hJs => by
      sym =>
        fsteps_nogrp
        ftactic =>
          exact ⟨sio, vsio, rfl, rfl, rfl, Nat.zero_le _, htk_le, hst, htail, hlm, hpairs, hmio⟩)
    (fun Js (wstk_c, tk2, canP, anyP, ci, ()) m2
      ⟨h2, vs2, hw_eq, hcfg2, hal2, hci_le, htk2_le, hst2, htail2, hlm2, hpairs2, hm2⟩ ihc2 => ?_)
  subst hw_eq
  have hcv2 : h2.cur_vars = sio.cur_vars :=
    hst2.hdr.cur_vars.trans hst.hdr.cur_vars.symm
  have hsc2 : h2.scratch_cap = sio.scratch_cap := (congrArg FullHdrCfg.scratch_cap hcfg2).symm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := []) (fun () mf => ∃ hf vsf,
          hf.CfgEq h2 ∧ CongCoreState F0 F_cur congFwdSubsumeArrs h0 hf vs0 vsf ∧
          FwdArenaTail h0 vs0 vsf ∧
          CongLitMarksClear hf.max_vars.toNat vsf.lit_mark ∧
          (Eq (hf.At hp) ⋆ ArrSet hf congFwdSubsumeArrs vsf ⋆ R) mf)
        (fun _ ⟨⟩ mf ⟨hf, vsf, hcfgf, hstf, htailf, hlmf, hmf⟩ => by
          have hcvf : hf.cur_vars = sio.cur_vars := hstf.hdr.cur_vars.trans hst.hdr.cur_vars.symm
          have hcfg_f : hf.CfgEq sio := hcfgf.trans hcfg2
          have hw2_f : hf.work_stk2 = sio.work_stk2 :=
            (congrArg FullHdrCfg.work_stk2 hcfg_f).symm
          have hwv_f : hf.watch_vec = sio.watch_vec :=
            (congrArg FullHdrCfg.watch_vec hcfg_f).symm
          have hws_f : hf.watch_stk = h2.watch_stk :=
            (congrArg FullHdrCfg.watch_stk hcfgf).symm
          dsimp only
          rw [← hcvf, ← hw2_f, ← hwv_f, ← hws_f]
          exact fs_flush_wp Γ hDenseProp hstf htailf hlmf hmf hQ) ?_
      intro Js1 hJs1
      have hpass2_ex : Js1 () m2 := hJs1 () m2 ⟨h2, vs2, rfl, hst2, htail2, hlm2, hm2⟩
      rw [show sio.repr = h2.repr from congrArg FullHdrCfg.repr hcfg2,
        show sio.arena = h2.arena from congrArg FullHdrCfg.arena hcfg2,
        show sio.values = h2.values from congrArg FullHdrCfg.values hcfg2,
        show sio.lit_mark = h2.lit_mark from congrArg FullHdrCfg.lit_mark hcfg2,
        show sio.tmp_lits = h2.tmp_lits from congrArg FullHdrCfg.tmp_lits hcfg2,
        show sio.scratch_buf = h2.scratch_buf from congrArg FullHdrCfg.scratch_buf hcfg2,
        show sio.work_stk2 = h2.work_stk2 from congrArg FullHdrCfg.work_stk2 hcfg2,
        show sio.watch_vec = h2.watch_vec from congrArg FullHdrCfg.watch_vec hcfg2,
        ← hcv2]
      exact fs_pass2_body_wp Γ hAddUnit hFind hWatchPush (hsc2 ▸ hnc_le) hci_le htk2_le htl_le
        hst2 htail2 hlm2 hpairs2 hm2
        (fun h' vs' tk' canP' anyP' ci' m' hcfg' hal' hci_lt hci1 htk' hst' htail' hlm' hpairs'
          hm' =>
          ihc2 (h'.watch_stk, tk', canP', anyP', ci', ()) m'
            (by dsimp only at hci_lt hci1 ⊢; omega)
            ⟨h', vs', rfl, hcfg'.trans hcfg2, hal'.trans hal2, by omega, htk', hst', htail', hlm',
              hpairs', hm'⟩)
        hpass2_ex hQ

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
