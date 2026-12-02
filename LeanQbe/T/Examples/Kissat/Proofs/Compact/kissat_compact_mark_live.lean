/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_mark_live
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof for `kissat_compact_mark_live` (`Proofs.Compact.kissat_compact_mark_live`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Src.Compact

private structure MLVarSt (cv len0 : Nat) where
  v : BitVec 64
  ws : List (BitVec 32)
  hv : v.toNat ≤ cv
  hlen : ws.length = len0

private structure MLLitSt (nlits len0 : Nat) where
  l : BitVec 64
  ws : List (BitVec 32)
  hl : l.toNat ≤ nlits
  hlen : ws.length = len0

private structure MLBinSt (end0 len0 : Nat) where
  p : BitVec 64
  ws : List (BitVec 32)
  hp : p.toNat ≤ end0 + 1
  hlen : ws.length = len0

private structure MLArenaSt (alen len0 : Nat) where
  pos : BitVec 64
  ws : List (BitVec 32)
  hpos : pos.toNat ≤ alen
  hlen : ws.length = len0

private structure MLScanSt (csz : Nat) where
  hd : Bool
  ucnt : BitVec 32
  j : BitVec 32
  hj : j.toNat ≤ csz

private structure MLMarkSt (csz len0 : Nat) where
  j2 : BitVec 32
  ws : List (BitVec 32)
  hj2 : j2.toNat ≤ csz
  hlen : ws.length = len0

private theorem ml_arena_sep_eq {h : FullHdr} {vals : List (BitVec 8)}
    {fl wvec wstk ar ws' : List (BitVec 32)} {hp : BitVec 64} {R : Mem 64 → Prop} :
    (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
      (array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
        array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆
        array (t := i32) h.work_stk1 ws' ⋆ R)) =
    (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
      array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆
      array (t := i32) h.arena ar ⋆ array (t := i32) h.work_stk1 ws' ⋆ R) := by
  ac_rfl

private def mlClauseExpr (Val : Ty → Type) (Cont : List Ty → Type)
    (nlits valsP flP mapP arP pos : Val i64) (hdr csz : Val i32) (J4 : Cont []) :
    Expr Val Cont [] :=
  Expr.group (sig := [[Ty.bool, Ty.bool, i32, i32]]) (fun _Js_2 =>
  Blocks.cons (fun p =>
    Expr.group (sig := [[i32]]) (fun _Js_3 =>
    Blocks.cons (fun _ => Expr.jump J4 ()) Blocks.nil) fun Js =>
    Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.var p.snd.snd.snd.fst, ()))
    (Expr.group (sig := [[]]) (fun _Js_3 =>
      Blocks.cons (fun _ =>
        Expr.let_ ⟨OpCode.cmp CmpOp.uge i32 Ty.bool rfl,
          (Arg.var p.snd.snd.fst, Arg.imm 1, ())⟩ fun p_27 =>
        Expr.jnz (Arg.var p_27.fst)
        (Expr.group (sig := [[i32]]) (fun Js_4 =>
          Blocks.cons (fun p =>
            Expr.let_ ⟨OpCode.cmp CmpOp.ult i32 Ty.bool rfl, (Arg.var p.fst, Arg.var csz, ())⟩
              fun p_28 =>
            Expr.jnz (Arg.var p_28.fst)
            (Expr.let_ ⟨OpCode.add i64, (Arg.var pos, Arg.imm 3, ())⟩ fun p_29 =>
             Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p_30 =>
             Expr.let_ ⟨OpCode.add i64, (Arg.var p_29.fst, Arg.var p_30.fst, ())⟩ fun p_31 =>
             Expr.let_ ⟨OpCode.mul i64, (Arg.var p_31.fst, Arg.imm 4, ())⟩ fun p_32 =>
             Expr.let_ ⟨OpCode.add i64, (Arg.var arP, Arg.var p_32.fst, ())⟩ fun p_33 =>
             Expr.load i32 (Arg.var p_33.fst) fun ld =>
             Expr.group (sig := [[]]) (fun _ =>
               Blocks.cons (fun _ =>
                 Expr.let_ ⟨OpCode.add i32, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p =>
                 Expr.jump Js_4.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
             Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p =>
             Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool rfl, (Arg.var p.fst, Arg.var nlits, ())⟩
               fun p =>
             Expr.jnz (Arg.var p.fst)
             (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p =>
              Expr.let_ ⟨OpCode.add i64, (Arg.var valsP, Arg.var p.fst, ())⟩ fun p =>
              Expr.load i8 (Arg.var p.fst) fun ld_9 =>
              Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p =>
              Expr.let_ ⟨OpCode.sext 8 32, (Arg.var ld_9, ())⟩ fun p_34 =>
              Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p.fst, ())⟩ fun p =>
              Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                (Arg.var p_34.fst, Arg.var p.fst, ())⟩ fun p =>
              Expr.jnz (Arg.var p.fst)
              (Expr.let_ ⟨OpCode.lshr i32, (Arg.var ld, Arg.imm 1, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.add i64, (Arg.var flP, Arg.var p.fst, ())⟩ fun p =>
               Expr.load i32 (Arg.var p.fst) fun ld_10 =>
               Expr.let_ ⟨OpCode.and i32, (Arg.var ld_10, Arg.imm 1, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool rfl, (Arg.var p.fst, Arg.imm 0, ())⟩
                 fun p =>
               Expr.jnz (Arg.var p.fst)
               (Expr.let_ ⟨OpCode.lshr i32, (Arg.var ld, Arg.imm 1, ())⟩ fun p =>
                Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p =>
                Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
                Expr.let_ ⟨OpCode.add i64, (Arg.var mapP, Arg.var p.fst, ())⟩ fun p =>
                Expr.store (t := i32) (Arg.imm 1) (Arg.var p.fst) (Expr.jump Js.fst ()))
               (Expr.jump Js.fst ()))
              (Expr.jump Js.fst ()))
             (Expr.jump Js.fst ()))
            (Expr.jump Js.fst (Arg.var p.fst, ()))) Blocks.nil)
          fun Js => Expr.jump Js.fst (Arg.imm 0, ()))
        (Expr.jump Js.fst (Arg.var p.snd.snd.snd.fst, ()))) Blocks.nil) fun Js_3 =>
      Expr.let_ ⟨OpCode.and i32, (Arg.var hdr, Arg.imm 4194304, ())⟩ fun p_26 =>
      Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool rfl, (Arg.var p_26.fst, Arg.imm 0, ())⟩
        fun p_27 =>
      Expr.jnz (Arg.var p_27.fst)
      (Expr.jnz (Arg.var p.snd.fst)
        (Expr.jump Js.fst (Arg.var p.snd.snd.snd.fst, ())) (Expr.jump Js_3.fst ()))
      (Expr.jump Js_3.fst ()))) Blocks.nil) fun Js =>
  Expr.group (sig := [[Ty.bool, i32, i32]]) (fun Js_2 =>
  Blocks.cons (fun p =>
    Expr.let_ ⟨OpCode.cmp CmpOp.ult i32 Ty.bool rfl, (Arg.var p.snd.snd.fst, Arg.var csz, ())⟩
      fun p_26 =>
    Expr.jnz (Arg.var p_26.fst)
    (Expr.let_ ⟨OpCode.add i64, (Arg.var pos, Arg.imm 3, ())⟩ fun p_27 =>
     Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.snd.snd.fst, ())⟩ fun p_28 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var p_27.fst, Arg.var p_28.fst, ())⟩ fun p_29 =>
     Expr.let_ ⟨OpCode.mul i64, (Arg.var p_29.fst, Arg.imm 4, ())⟩ fun p_30 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var arP, Arg.var p_30.fst, ())⟩ fun p_31 =>
     Expr.load i32 (Arg.var p_31.fst) fun ld =>
     Expr.group (sig := [[Ty.bool, Ty.bool, i32]]) (fun _ =>
       Blocks.cons (fun p_32 =>
         Expr.let_ ⟨OpCode.add i32, (Arg.var p.snd.snd.fst, Arg.imm 1, ())⟩ fun p =>
         Expr.jump Js_2.fst (Arg.var p_32.snd.fst, Arg.var p_32.snd.snd.fst, Arg.var p.fst, ()))
         Blocks.nil) fun Js_3 =>
     Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p_32 =>
     Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool rfl, (Arg.var p_32.fst, Arg.var nlits, ())⟩
       fun p_33 =>
     Expr.jnz (Arg.var p_33.fst)
     (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p_34 =>
      Expr.let_ ⟨OpCode.add i64, (Arg.var valsP, Arg.var p_34.fst, ())⟩ fun p_35 =>
      Expr.load i8 (Arg.var p_35.fst) fun ld_9 =>
      Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_36 =>
      Expr.let_ ⟨OpCode.sext 8 32, (Arg.var ld_9, ())⟩ fun p_37 =>
      Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p_36.fst, ())⟩ fun p_38 =>
      Expr.let_ ⟨OpCode.cmp CmpOp.sgt i32 Ty.bool rfl, (Arg.var p_37.fst, Arg.var p_38.fst, ())⟩
        fun p_39 =>
      Expr.jnz (Arg.var p_39.fst)
      (Expr.jump Js.fst (Arg.imm true, Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst,
        ()))
      (Expr.group (sig := [[Ty.bool, i32]]) (fun _ =>
        Blocks.cons (fun p =>
          Expr.jump Js_3.fst (Arg.imm false, Arg.var p.fst, Arg.var p.snd.fst, ()))
          Blocks.nil) fun Js_4 =>
       Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_40 =>
       Expr.let_ ⟨OpCode.sext 8 32, (Arg.var ld_9, ())⟩ fun p_41 =>
       Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p_40.fst, ())⟩ fun p_42 =>
       Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 Ty.bool rfl, (Arg.var p_41.fst, Arg.var p_42.fst, ())⟩
         fun p_43 =>
       Expr.jnz (Arg.var p_43.fst)
       (Expr.group (sig := [[Ty.bool, i32]]) (fun _ =>
         Blocks.cons (fun p => Expr.jump Js_4.fst (Arg.var p.fst, Arg.var p.snd.fst, ()))
           Blocks.nil) fun Js =>
        Expr.let_ ⟨OpCode.lshr i32, (Arg.var ld, Arg.imm 1, ())⟩ fun p_44 =>
        Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_44.fst, ())⟩ fun p_45 =>
        Expr.let_ ⟨OpCode.mul i64, (Arg.var p_45.fst, Arg.imm 4, ())⟩ fun p_46 =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var flP, Arg.var p_46.fst, ())⟩ fun p_47 =>
        Expr.load i32 (Arg.var p_47.fst) fun ld =>
        Expr.let_ ⟨OpCode.and i32, (Arg.var ld, Arg.imm 1, ())⟩ fun p_48 =>
        Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 Ty.bool rfl, (Arg.var p_48.fst, Arg.imm 0, ())⟩
          fun p_49 =>
        Expr.jnz (Arg.var p_49.fst) (Expr.jump Js.fst (Arg.imm true, Arg.var p.snd.fst, ()))
        (Expr.let_ ⟨OpCode.add i32, (Arg.var p.snd.fst, Arg.imm 1, ())⟩ fun p_50 =>
         Expr.jump Js.fst (Arg.var p.fst, Arg.var p_50.fst, ())))
       (Expr.jump Js_4.fst (Arg.var p.fst, Arg.var p.snd.fst, ()))))
     (Expr.jump Js_3.fst (Arg.imm false, Arg.var p.fst, Arg.var p.snd.fst, ())))
    (Expr.jump Js.fst (Arg.imm false, Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst,
      ())))
    Blocks.nil) fun Js => Expr.jump Js.fst (Arg.imm false, Arg.imm 0, Arg.imm 0, ())

private theorem ml_clause_wp {Γ : Env} {Q : Post []} {X : XPost} {J4 : Cont []}
    {h : FullHdr} {vals : List (BitVec 8)} {fl wvec wstk ar ws0 : List (BitVec 32)}
    {R : Mem 64 → Prop} {hp nlits pos : BitVec 64} {hdr csz : BitVec 32} {len0 : Nat}
    {ma : Mem 64}
    (_hmx : h.max_vars.toNat < 2 * dimacsBound) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hnlits : nlits.toNat = 2 * h.cur_vars.toNat)
    (hvals_len : vals.length = 2 * h.max_vars.toNat) (hfl_len : fl.length = h.max_vars.toNat)
    (hlen0 : ws0.length = len0) (hlen_ge : h.cur_vars.toNat ≤ len0)
    (hpos_fit : pos.toNat + 3 + csz.toNat ≤ ar.length) (har_bd : ar.length < 2 ^ 62)
    (hma : (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
      array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆
      array (t := i32) h.arena ar ⋆ array (t := i32) h.work_stk1 ws0 ⋆ R) ma)
    (hJ4 : ∀ m4, (∃ ws4 : List (BitVec 32), ws4.length = len0 ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
        array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆
        array (t := i32) h.arena ar ⋆ array (t := i32) h.work_stk1 ws4 ⋆ R) m4) → J4 () m4) :
    wp Γ Q X (mlClauseExpr Val Cont nlits h.values h.flags h.work_stk1
      h.arena pos hdr csz J4) ma := by
  unfold mlClauseExpr
  refine wp_join_group (ts := [Ty.bool, Ty.bool, i32, i32]) (fun _ mI => mI = ma) ?_ ?_
  · rintro _ ⟨sat, hd, ucnt, j_out, ⟨⟩⟩ mI hmI
    subst mI
    refine wp_join_group (ts := [i32])
      (fun _ mB => ∃ ws4 : List (BitVec 32), ws4.length = len0 ∧
        (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
          array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆
          array (t := i32) h.arena ar ⋆ array (t := i32) h.work_stk1 ws4 ⋆ R) mB)
      ?_ ?_
    · rintro _ ⟨_, ⟨⟩⟩ mB ⟨ws4, hlen4, hm4⟩
      sym => fsteps; ftactic => exact ⟨ws4, hlen4, hm4⟩
    · intro J_b hJ_b
      sym =>
        fsteps_nogrp
        · ftactic => sym => fsteps; ftactic => exact ⟨ws0, hlen0, hma⟩
        · ftactic =>
            refine wp_join_group (ts := []) (fun _ mC => mC = ma) ?_ ?_
            · rintro _ ⟨⟩ mC hmC
              subst mC
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine wp_while_state
                      (fun sm : MLMarkSt csz.toNat len0 => (sm.j2, ()))
                      (fun sm => csz.toNat - sm.j2.toNat)
                      (fun sm mm => (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
                        array (t := i32) h.flags fl ⋆ array (t := i32) h.watch_vec wvec ⋆
                        array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.arena ar ⋆
                        array (t := i32) h.work_stk1 sm.ws ⋆ R) mm)
                      ?_ ?_
                    · intro Jm hJm
                      sym => fstep; ftactic => exact hJm ⟨0#32, ws0, Nat.zero_le _, hlen0⟩ ma hma
                    · rintro Jm sm mm hmm hstepm
                      rw [Blocks.get_here]; dsimp only
                      sym =>
                        fstep; fstep
                        · ftactic =>
                            have hj2_lt : sm.j2.toNat < csz.toNat := hc
                            clear hc
                            have hj2_1 : (sm.j2 + (1 : BitVec 32)).toNat = sm.j2.toNat + 1 := by
                              grind
                            have hpj2_eq : (pos + 3#64 + sm.j2.setWidth 64).toNat =
                                pos.toNat + 3 + sm.j2.toNat := by grind
                            have hpj2_ar : (pos + 3#64 + sm.j2.setWidth 64).toNat < ar.length := by
                              grind
                            have hlenm := sm.hlen
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_join_group (ts := [])
                                  (fun _ mm' => ∃ wsm' : List (BitVec 32), wsm'.length = len0 ∧
                                    (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
                                      array (t := i32) h.flags fl ⋆
                                      array (t := i32) h.watch_vec wvec ⋆
                                      array (t := i32) h.watch_stk wstk ⋆
                                      array (t := i32) h.arena ar ⋆
                                      array (t := i32) h.work_stk1 wsm' ⋆ R) mm')
                                  (fun _ ⟨⟩ mm' ⟨wsm', hlenm', hmm'⟩ => by
                                    sym => fsteps; ftactic =>
                                      exact hstepm ⟨sm.j2 + (1 : BitVec 32), wsm',
                                        by erw [hj2_1]; omega, hlenm'⟩ mm'
                                        (by erw [hj2_1]; omega) hmm')
                                  (fun Jm_next hJm_next => by
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have h_idx_raw :
                                              (pos.toNat + 3 + sm.j2.toNat) % 2 ^ 64 *
                                                (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                                              pos.toNat + 3 + sm.j2.toNat := by grind
                                          have hlit2_lt :
                                              (ar[(pos + 3#64 + sm.j2.setWidth 64).toNat]'
                                                hpj2_ar).toNat <
                                              2 * h.cur_vars.toNat := by
                                            have h1 :
                                                (ar[(pos.toNat + 3 + sm.j2.toNat) % 2 ^ 64 *
                                                  (4 % 2 ^ 64) % 2 ^ 64 / 4]'
                                                  (by grind)).toNat % 2 ^ 64 <
                                                nlits.toNat := by assumption
                                            simp only [hpj2_eq, h_idx_raw] at h1 ⊢; grind
                                          have hlit2_fl :
                                              ((ar[(pos + 3#64 + sm.j2.setWidth 64).toNat]'
                                                hpj2_ar >>>
                                                (1 : BitVec 32)).setWidth 64).toNat < fl.length :=
                                            by grind
                                          have hlit2_ws :
                                              ((ar[(pos + 3#64 + sm.j2.setWidth 64).toNat]'
                                                hpj2_ar >>>
                                                (1 : BitVec 32)).setWidth 64).toNat <
                                              sm.ws.length := by grind
                                          sym => fsteps <;> ftactic =>
                                            first
                                            | exact ⟨sm.ws, hlenm, hmm⟩
                                            | (rename_i mm' wsm' _ hlenm' hmm'
                                               refine ⟨wsm', hlenm'.trans hlenm, ?_⟩
                                               simpa only [Std.ExtHashMap.sep_assoc] using hmm')
                                      all_goals
                                        (ftactic =>
                                           sym => fsteps; ftactic => exact ⟨sm.ws, hlenm, hmm⟩))
                        · ftactic => sym => fsteps; ftactic => exact ⟨sm.ws, sm.hlen, hmm⟩
                · ftactic => sym => fsteps; ftactic => exact ⟨ws0, hlen0, hma⟩
            · intro J_c hJ_c
              sym =>
                fsteps_nogrp
                · ftactic => sym => fsteps; ftactic => exact ⟨ws0, hlen0, hma⟩
                · ftactic => sym => fsteps; ftactic => rfl
                · ftactic => sym => fsteps; ftactic => rfl
  · intro JI hJI
    refine wp_while_state
      (fun sc : MLScanSt csz.toNat => (sc.hd, sc.ucnt, sc.j, ()))
      (fun sc => csz.toNat - sc.j.toNat) (fun _ mL => mL = ma) ?_ ?_
    · intro Js hJs
      sym => fstep; ftactic => exact hJs ⟨false, 0#32, 0#32, Nat.zero_le _⟩ ma rfl
    · rintro Js sc mL hmL hstepsc
      subst mL
      rw [Blocks.get_here]; dsimp only
      sym =>
        fstep; fstep
        · ftactic =>
            have hj_lt : sc.j.toNat < csz.toNat := hc
            clear hc
            have hj_1 : (sc.j + (1 : BitVec 32)).toNat = sc.j.toNat + 1 := by grind
            have hpj_eq : (pos + 3#64 + sc.j.setWidth 64).toNat = pos.toNat + 3 + sc.j.toNat := by
              grind
            have hpj_ar : (pos + 3#64 + sc.j.setWidth 64).toNat < ar.length := by grind
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_group (ts := [Ty.bool, Ty.bool, i32]) (fun _ mO => mO = ma) ?_ ?_
                · rintro _ ⟨_, hd', ucnt', ⟨⟩⟩ mO hmO
                  subst mO
                  sym => fsteps; ftactic =>
                    exact hstepsc ⟨hd', ucnt', sc.j + (1 : BitVec 32), by erw [hj_1]; omega⟩ ma
                      (by erw [hj_1]; omega) rfl
                · intro Jo hJo
                  sym =>
                    fsteps_nogrp
                    · ftactic => rfl
                    · ftactic =>
                        refine wp_join_group (ts := [Ty.bool, i32]) (fun _ mP => mP = ma)
                          (fun _ ⟨hd', ucnt', ⟨⟩⟩ mP hmP => by
                            subst mP; sym => fsteps; ftactic => rfl)
                          (fun Jp hJp => by
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have h_idx_raw :
                                      (pos.toNat + 3 + sc.j.toNat) % 2 ^ 64 *
                                        (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                                      pos.toNat + 3 + sc.j.toNat := by grind
                                  have hlit_lt :
                                      (ar[(pos + 3#64 + sc.j.setWidth 64).toNat]'hpj_ar).toNat <
                                      2 * h.cur_vars.toNat := by
                                    have h1 :
                                        (ar[(pos.toNat + 3 + sc.j.toNat) % 2 ^ 64 *
                                          (4 % 2 ^ 64) % 2 ^ 64 / 4]'
                                          (by grind)).toNat % 2 ^ 64 <
                                        nlits.toNat := by assumption
                                    simp only [hpj_eq, h_idx_raw] at h1 ⊢; grind
                                  have hlit_fl :
                                      ((ar[(pos + 3#64 + sc.j.setWidth 64).toNat]'hpj_ar >>>
                                        (1 : BitVec 32)).setWidth 64).toNat < fl.length := by grind
                                  sym => fsteps <;> ftactic => rfl
                              · ftactic => sym => fsteps; ftactic => rfl)
                    · ftactic => sym => fsteps; ftactic => rfl
        · ftactic => sym => fsteps; ftactic => rfl

private def mlArenaExpr (Val : Ty → Type) (Cont : List Ty → Type)
    (hp nlits valsP flP mapP arP alen : Val i64) : Expr Val Cont [] :=
  Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun _ => Expr.ret ()) Blocks.nil) fun Js =>
  Expr.group (sig := [[i64]]) (fun Js_1 =>
    Blocks.cons (fun p_15 =>
      Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool rfl, (Arg.var p_15.fst, Arg.var alen, ())⟩
        fun p_16 =>
      Expr.jnz (Arg.var p_16.fst)
      (Expr.let_ ⟨OpCode.add i64, (Arg.var p_15.fst, Arg.imm 3, ())⟩ fun p_17 =>
       Expr.let_ ⟨OpCode.cmp CmpOp.ugt i64 Ty.bool rfl, (Arg.var p_17.fst, Arg.var alen, ())⟩
         fun p_18 =>
       Expr.jnz (Arg.var p_18.fst) (Expr.jump Js.fst (Arg.var p_15.fst, ()))
       (Expr.let_ ⟨OpCode.mul i64, (Arg.var p_15.fst, Arg.imm 4, ())⟩ fun p_19 =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var arP, Arg.var p_19.fst, ())⟩ fun p_20 =>
        Expr.load i32 (Arg.var p_20.fst) fun ld_7 =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var p_15.fst, Arg.imm 2, ())⟩ fun p_21 =>
        Expr.let_ ⟨OpCode.mul i64, (Arg.var p_21.fst, Arg.imm 4, ())⟩ fun p_22 =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var arP, Arg.var p_22.fst, ())⟩ fun p_23 =>
        Expr.load i32 (Arg.var p_23.fst) fun ld_8 =>
        Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var p_15.fst, ())⟩ fun p_24 =>
        Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
          (Arg.var hp, Arg.var p_24.fst, ()) fun p =>
        Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p =>
        Expr.group (sig := [[]]) (fun _Js =>
          Blocks.cons (fun _ => Expr.jump Js_1.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
        Expr.let_ ⟨OpCode.and i32, (Arg.var ld_7, Arg.imm 524288, ())⟩ fun p =>
        Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 Ty.bool rfl, (Arg.var p.fst, Arg.imm 0, ())⟩ fun p =>
        Expr.jnz (Arg.var p.fst)
        (Expr.let_ ⟨OpCode.cmp CmpOp.uge i32 Ty.bool rfl, (Arg.var ld_8, Arg.imm 3, ())⟩ fun p =>
         Expr.jnz (Arg.var p.fst)
         (Expr.let_ ⟨OpCode.add i64, (Arg.var p_15.fst, Arg.imm 3, ())⟩ fun p =>
          Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld_8, ())⟩ fun p_25 =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.var p_25.fst, ())⟩ fun p =>
          Expr.let_ ⟨OpCode.cmp CmpOp.ule i64 Ty.bool rfl, (Arg.var p.fst, Arg.var alen, ())⟩
            fun p =>
          Expr.jnz (Arg.var p.fst)
          (mlClauseExpr Val Cont nlits valsP flP mapP arP p_15.fst ld_7 ld_8 Js.fst)
          (Expr.jump Js.fst ()))
         (Expr.jump Js.fst ()))
        (Expr.jump Js.fst ())))
      (Expr.jump Js.fst (Arg.var p_15.fst, ()))) Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, ())

private theorem ml_arena_wp {Γ : Env} {Q : Post []} {X : XPost}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {h : FullHdr} {vals : List (BitVec 8)} {fl wvec wstk ar ws0 : List (BitVec 32)}
    {R : Mem 64 → Prop} {hp nlits : BitVec 64} {len0 : Nat} {m2 : Mem 64}
    (hmx : h.max_vars.toNat < 2 * dimacsBound) (hac : h.arena_cap.toNat < 2 * dimacsBound)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat) (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (hnlits : nlits.toNat = 2 * h.cur_vars.toNat)
    (hvals_len : vals.length = 2 * h.max_vars.toNat) (hfl_len : fl.length = h.max_vars.toNat)
    (har_len : ar.length = h.arena_cap.toNat) (hlen0 : ws0.length = len0)
    (hlen_ge : h.cur_vars.toNat ≤ len0)
    (hm2 : (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
      array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆
      array (t := i32) h.arena ar ⋆ array (t := i32) h.work_stk1 ws0 ⋆ R) m2)
    (hQ : ∀ (ws1' : List (BitVec 32)) (m' : Mem 64), ws1'.length = len0 →
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
        array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆
        array (t := i32) h.arena ar ⋆ array (t := i32) h.work_stk1 ws1' ⋆ R) m' →
      Q () m') :
    wp Γ Q X (mlArenaExpr Val Cont hp nlits h.values h.flags
      h.work_stk1 h.arena h.arena_len) m2 := by
  unfold dimacsBound at hmx hac
  have har_ok : ArenaOk h ar := ⟨hal_le, har_len, by omega⟩
  unfold mlArenaExpr
  refine wp_join_group (ts := [i64])
    (fun _ m_end => ∃ ws_end : List (BitVec 32), ws_end.length = len0 ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
        array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆
        array (t := i32) h.arena ar ⋆ array (t := i32) h.work_stk1 ws_end ⋆ R) m_end)
    ?_ ?_
  · rintro _ ⟨_, ⟨⟩⟩ m_end ⟨ws_end, hlen_end, hm_end⟩
    sym => fsteps; ftactic => exact hQ ws_end m_end hlen_end hm_end
  · intro Jbrk hJbrk
    refine wp_while_state
      (fun sta : MLArenaSt h.arena_len.toNat len0 => (sta.pos, ()))
      (fun sta => h.arena_len.toNat - sta.pos.toNat)
      (fun sta ma => (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.flags fl ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.work_stk1 sta.ws ⋆ R) ma)
      ?_ ?_
    · intro Ja hJa
      sym => fstep; ftactic => exact hJa ⟨0#64, ws0, Nat.zero_le _, hlen0⟩ m2 hm2
    · rintro Ja sta ma hma hstepa
      rw [Blocks.get_here]; dsimp only
      sym =>
        fstep; fstep
        · ftactic =>
            have hpos_lt : sta.pos.toNat < h.arena_len.toNat := hc
            clear hc
            sym =>
              fsteps_nogrp
              · ftactic => clear hc; sym => fsteps; ftactic => exact ⟨sta.ws, sta.hlen, hma⟩
              · ftactic =>
                  have hpos3 : sta.pos.toNat + 3 ≤ h.arena_len.toNat := by
                    have h1 := hc; grind
                  try clear hc
                  have hpos_ar : sta.pos.toNat < ar.length := by omega
                  have hpos2_eq : (sta.pos + 2#64).toNat = sta.pos.toNat + 2 := by grind
                  have hpos2_lt : (sta.pos + 2#64).toNat < ar.length := by omega
                  have hnb := Dense.arenaNextOff_bounds (ar := ar)
                    (alen := h.arena_len.toNat) (cref := sta.pos.toNat) hpos3
                  have hpos32_to : (sta.pos.setWidth 32).toNat = sta.pos.toNat := by grind
                  generalize hnp_def : arenaNextOff ar h.arena_len.toNat sta.pos.toNat = np
                  have hnp_le : np ≤ h.arena_len.toNat := hnp_def ▸ hnb.2
                  have hnp_lt : np < 2 ^ 32 := by omega
                  have hnp64_to : ((BitVec.ofNat 32 np).setWidth 64).toNat = np := by grind
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        refine wp_call_of_spec _ _
                          (hNext (hp, sta.pos.setWidth 32, ()) ma _ X ?_)
                        refine ⟨h, ar, array (t := i8) h.values vals ⋆
                          array (t := i32) h.flags fl ⋆ array (t := i32) h.watch_vec wvec ⋆
                          array (t := i32) h.watch_stk wstk ⋆
                          array (t := i32) h.work_stk1 sta.ws ⋆ R,
                          har_ok, ml_arena_sep_eq.symm ▸ hma, ?_⟩
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            rw [hpos32_to, hnp_def]
                            refine wp_join_group (ts := [])
                              (fun _ m4 => ∃ ws4 : List (BitVec 32), ws4.length = len0 ∧
                                (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
                                  array (t := i32) h.flags fl ⋆ array (t := i32) h.watch_vec wvec ⋆
                                  array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.arena ar ⋆
                                  array (t := i32) h.work_stk1 ws4 ⋆ R) m4)
                              ?_ ?_
                            · rintro _ ⟨⟩ m4 ⟨ws4, hlen4, hm4⟩
                              sym => fsteps; ftactic =>
                                exact hstepa ⟨(BitVec.ofNat 32 np).setWidth 64,
                                  ws4, by rw [hnp64_to]; exact hnp_le, hlen4⟩
                                  m4 (by rw [hnp64_to]; omega) hm4
                            · intro J4 hJ4
                              have hpos4_div : (sta.pos * 4#64).toNat / 4 = sta.pos.toNat := by
                                grind
                              have hpos2_4 : ((sta.pos + 2#64) * 4#64).toNat / 4 =
                                  sta.pos.toNat + 2 := by grind
                              have hpos2_4' :
                                  (sta.pos.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                                  sta.pos.toNat + 2 := by grind
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    rename_i h_garb h_csz
                                    have hcsz3 : 3 ≤ (ar[sta.pos.toNat + 2]'(by omega)).toNat := by
                                      simp only [hpos2_4'] at h_csz; grind
                                    have hfit : sta.pos.toNat + 3 +
                                        (ar[sta.pos.toNat + 2]'(by omega)).toNat ≤
                                        h.arena_len.toNat := by
                                      have h1 := hc; simp only [hpos2_4'] at h1; grind
                                    clear h_garb h_csz hc
                                    simp only [hpos2_4]
                                    refine ml_clause_wp (by unfold dimacsBound; exact hmx)
                                      hcv_le hnlits hvals_len hfl_len sta.hlen hlen_ge
                                      (by omega) (by omega) hma ?_
                                    rintro m4 ⟨ws4, hlen4, hm4⟩
                                    exact hJ4 () m4 ⟨ws4, hlen4, hm4⟩
                                all_goals
                                  (ftactic =>
                                     sym => fsteps; ftactic => exact ⟨sta.ws, sta.hlen, hma⟩)
        · ftactic => sym => fsteps; ftactic => exact ⟨sta.ws, sta.hlen, hma⟩

/-- Canonical FrameCalc WP proof for `kissat_compact_mark_live`. -/
public theorem kissat_compact_mark_live_wp (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec) :
    ∀ a m Q X, compactMarkLiveSpec a m Q X →
      Func.wp Γ kissat_compact_mark_live_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vals, fl, wvec, wstk, ar, ws1, R, hok, hm, hQ⟩
  have hmx := hok.max_vars_lt; have hac := hok.arena_cap_lt; have hwc := hok.wcap_lt
  have hcv_le := hok.cur_vars_le; have hal_le := hok.arena_len_le; have hwl_le := hok.wlen_le
  have hvals_len := hok.vals_len; have hfl_len := hok.fl_len; have hwv_len := hok.wvec_len
  have hws_len := hok.wstk_len; have har_len := hok.ar_len; have hws1_len := hok.ws1_len
  have hwb := hok.watch_bounds
  unfold dimacsBound at hmx hac hwc
  have har_ok : ArenaOk h ar := ⟨hal_le, har_len, by omega⟩
  unfold Func.wp kissat_compact_mark_live_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state
        (fun st1 : MLVarSt h.cur_vars.toNat ws1.length => (st1.v, ()))
        (fun st1 => h.cur_vars.toNat - st1.v.toNat)
        (fun st1 m1 => (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.flags fl ⋆ array (t := i32) h.watch_vec wvec ⋆
          array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.arena ar ⋆
          array (t := i32) h.work_stk1 st1.ws ⋆ R) m1)
        ?_ ?_
      · intro J1 hJ1; sym => fstep; ftactic => exact hJ1 ⟨0#64, ws1, Nat.zero_le _, rfl⟩ m hm
      · rintro J1 st1 m1 hm1 hstep1
        rw [Blocks.get_here]; dsimp only
        sym =>
          fstep; fstep
          · ftactic =>
              have hv_lt : st1.v.toNat < h.cur_vars.toNat := hc
              have hv_fl : st1.v.toNat < fl.length := by omega
              have hlen1 := st1.hlen; have hv_ws : st1.v.toNat < st1.ws.length := by omega
              have hv1_eq : (st1.v + 1#64).toNat = st1.v.toNat + 1 := by grind
              have h2v_eq : (st1.v <<< (1 : BitVec 64)).toNat = 2 * st1.v.toNat := by grind
              have h2v_lt : (st1.v <<< (1 : BitVec 64)).toNat < vals.length := by grind
              sym => fsteps <;> ftactic =>
                (rename_i m1' ws1' _ hlen1' hm1'
                 refine hstep1 ⟨st1.v + 1#64, ws1', by rw [hv1_eq]; omega, hlen1'.trans hlen1⟩
                   m1' (by rw [hv1_eq]; omega) ?_
                 simpa only [Std.ExtHashMap.sep_assoc] using hm1')
          · ftactic =>
              clear hc J1 hstep1 hm
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_while_state
                    (fun st2 : MLLitSt (h.cur_vars <<< (1 : BitVec 64)).toNat ws1.length =>
                      (st2.l, ()))
                    (fun st2 => (h.cur_vars <<< (1 : BitVec 64)).toNat - st2.l.toNat)
                    (fun st2 m2 => (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
                      array (t := i32) h.flags fl ⋆ array (t := i32) h.watch_vec wvec ⋆
                      array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.arena ar ⋆
                      array (t := i32) h.work_stk1 st2.ws ⋆ R) m2)
                    ?_ ?_
                  · intro J2 hJ2
                    sym => fstep; ftactic =>
                      exact hJ2 ⟨0#64, st1.ws, Nat.zero_le _, st1.hlen⟩ m1 hm1
                  · rintro J2 st2 m2 hm2 hstep2
                    rw [Blocks.get_here]; dsimp only
                    have hnlits : (h.cur_vars <<< (1 : BitVec 64)).toNat = 2 * h.cur_vars.toNat :=
                      by grind
                    sym =>
                      fstep; fstep
                      · ftactic =>
                          have hl_lt : st2.l.toNat < 2 * h.cur_vars.toNat := by
                            rw [← hnlits]; exact hc
                          clear hc
                          have hl1_eq : (st2.l + 1#64).toNat = st2.l.toNat + 1 := by grind
                          have h2l_eq : (st2.l <<< (1 : BitVec 64)).toNat = 2 * st2.l.toNat := by
                            grind
                          have h2l1_eq : (st2.l <<< (1 : BitVec 64) + 1#64).toNat =
                              2 * st2.l.toNat + 1 := by grind
                          have h2l_lt : (st2.l <<< (1 : BitVec 64)).toNat < wvec.length := by grind
                          have h2l1_lt : (st2.l <<< (1 : BitVec 64) + 1#64).toNat <
                              wvec.length := by grind
                          let off0 := watchOff wvec st2.l.toNat
                          let sz0 := watchSize wvec st2.l.toNat
                          let end0 := off0 + sz0
                          have hbd_l : off0 + sz0 ≤ h.wlen.toNat := hwb st2.l.toNat hl_lt
                          have h2l_mul : (st2.l <<< (1 : BitVec 64) * 4#64).toNat / 4 =
                              2 * st2.l.toNat := by grind
                          have h_z1 : (wvec[2 * st2.l.toNat]'(by omega)).toNat = off0 := by
                            simp only [off0, watchOff, List.getElem?_eq_getElem
                              (by omega : 2 * st2.l.toNat < wvec.length), Option.getD_some]
                          have h_z2 : (wvec[2 * st2.l.toNat + 1]'(by omega)).toNat = sz0 := by
                            simp only [sz0, watchSize, List.getElem?_eq_getElem
                              (by omega : 2 * st2.l.toNat + 1 < wvec.length), Option.getD_some]
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_while_state
                                (fun stp : MLBinSt end0 ws1.length => (stp.p, ()))
                                (fun stp => end0 + 1 - stp.p.toNat)
                                (fun stp mp => (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
                                  array (t := i32) h.flags fl ⋆ array (t := i32) h.watch_vec wvec ⋆
                                  array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.arena ar ⋆
                                  array (t := i32) h.work_stk1 stp.ws ⋆ R) mp)
                                ?_ ?_
                              · intro Jp hJp
                                sym => fstep; ftactic =>
                                  have h_wvec_eq : ∀ {i j} (hi : i < wvec.length)
                                      (hj : j < wvec.length), i = j → wvec[i]'hi = wvec[j]'hj := by
                                    rintro _ _ _ _ rfl; rfl
                                  refine hJp ⟨_, st2.ws, ?_, st2.hlen⟩ m2 hm2
                                  simp only [BitVec.toNat_ofFin]
                                  erw [h_wvec_eq _ (by omega : 2 * st2.l.toNat < wvec.length)
                                    h2l_mul]
                                  rw [h_z1]; omega
                              · rintro Jp stp mp hmp hstepp
                                rw [Blocks.get_here]; dsimp only
                                sym =>
                                  fstep; fstep
                                  · ftactic =>
                                      have hp_lt : stp.p.toNat < end0 := by
                                        have hraw := hc
                                        have h1_off : (st2.l <<< (1 : BitVec 64)).toNat *
                                            (4 % 2 ^ 64) % 2 ^ 64 / 4 = 2 * st2.l.toNat := by
                                          grind
                                        have h2_sz : ((st2.l <<< (1 : BitVec 64)).toNat + 1) %
                                            2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                                            2 * st2.l.toNat + 1 := by grind
                                        change stp.p.toNat <
                                          ((wvec[(st2.l <<< (1 : BitVec 64)).toNat *
                                            (4 % 2 ^ 64) % 2 ^ 64 / 4]'_).toNat +
                                          (wvec[((st2.l <<< (1 : BitVec 64)).toNat + 1) % 2 ^ 64 *
                                            (4 % 2 ^ 64) % 2 ^ 64 / 4]'_).toNat) % 2 ^ 64 at hraw
                                        simp only [h1_off, h2_sz] at hraw
                                        rw [h_z1, h_z2] at hraw; grind
                                      clear hc
                                      have hp_wstk : stp.p.toNat < wstk.length := by omega
                                      have hp1_eq : (stp.p + (1 : BitVec 64)).toNat =
                                          stp.p.toNat + 1 := by grind
                                      have hp2_eq : (stp.p + (2 : BitVec 64)).toNat =
                                          stp.p.toNat + 2 := by grind
                                      have hl_set : (st2.l.setWidth 32).toNat = st2.l.toNat := by
                                        grind
                                      have hlv_eq :
                                          ((st2.l.setWidth 32 >>> 1#32).setWidth 64).toNat <
                                          fl.length := by grind
                                      have hlenp := stp.hlen
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          refine wp_join_group (ts := [i64])
                                            (fun (p', ()) mp' =>
                                              p'.toNat ≤ end0 + 1 ∧ stp.p.toNat < p'.toNat ∧
                                              ∃ wsp' : List (BitVec 32), wsp'.length = ws1.length ∧
                                                (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
                                                  array (t := i32) h.flags fl ⋆
                                                  array (t := i32) h.watch_vec wvec ⋆
                                                  array (t := i32) h.watch_stk wstk ⋆
                                                  array (t := i32) h.arena ar ⋆
                                                  array (t := i32) h.work_stk1 wsp' ⋆ R) mp')
                                            (fun _ ⟨p', ⟨⟩⟩ mp'
                                                ⟨hp'_le, hp_inc, wsp', hlenp', hmp'⟩ => by
                                              sym => fsteps; ftactic =>
                                                exact hstepp ⟨p', wsp', hp'_le, hlenp'⟩ mp'
                                                  (Nat.sub_lt_sub_left (Nat.lt_succ_of_lt hp_lt)
                                                    hp_inc) hmp')
                                            (fun Jstep hJstep => by
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    clear hc
                                                    refine wp_join_group (ts := [])
                                                      (fun _ mp' => ∃ wsp' : List (BitVec 32),
                                                        wsp'.length = ws1.length ∧
                                                        (Eq (h.At hp) ⋆
                                                          array (t := i8) h.values vals ⋆
                                                          array (t := i32) h.flags fl ⋆
                                                          array (t := i32) h.watch_vec wvec ⋆
                                                          array (t := i32) h.watch_stk wstk ⋆
                                                          array (t := i32) h.arena ar ⋆
                                                          array (t := i32) h.work_stk1 wsp' ⋆
                                                          R) mp')
                                                      (fun _ ⟨⟩ mp' ⟨wsp', hlenp', hmp'⟩ => by
                                                        sym => fsteps; ftactic =>
                                                          exact ⟨by erw [hp1_eq]; omega,
                                                            by erw [hp1_eq]; omega,
                                                            wsp', hlenp', hmp'⟩)
                                                      (fun Js hJs => by
                                                        sym =>
                                                          fsteps_nogrp
                                                          · ftactic =>
                                                              have hot_lt :
                                                                  (wstk[(stp.p * 4#64).toNat / 4]'
                                                                    (by grind) &&&
                                                                    0x7FFFFFFF#32).toNat <
                                                                  2 * h.cur_vars.toNat := by
                                                                have h_idx_raw :
                                                                    stp.p.toNat * (4 % 2 ^ 64) %
                                                                      2 ^ 64 / 4 = stp.p.toNat := by
                                                                  grind
                                                                have h_idx_64 :
                                                                    (stp.p * 4#64).toNat / 4 =
                                                                    stp.p.toNat := by grind
                                                                have h1 :
                                                                    (wstk[stp.p.toNat *
                                                                      (4 % 2 ^ 64) % 2 ^ 64 / 4]'
                                                                      (by grind) &&&
                                                                      0x7FFFFFFF#32).toNat %
                                                                    2 ^ 64 <
                                                                    (h.cur_vars <<<
                                                                      (1 : Nat)).toNat := by
                                                                  assumption
                                                                simp only [h_idx_64, h_idx_raw]
                                                                  at h1 ⊢
                                                                grind
                                                              clear hc
                                                              have hot_vals :
                                                                  ((wstk[(stp.p * 4#64).toNat / 4]'
                                                                    (by grind) &&&
                                                                    0x7FFFFFFF#32).setWidth
                                                                    64).toNat < vals.length := by
                                                                grind
                                                              have hot_fl :
                                                                  (((wstk[(stp.p * 4#64).toNat / 4]'
                                                                    (by grind) &&&
                                                                    0x7FFFFFFF#32) >>>
                                                                    (1 : BitVec 32)).setWidth
                                                                    64).toNat < fl.length := by
                                                                grind
                                                              have hot_ws :
                                                                  (((wstk[(stp.p * 4#64).toNat / 4]'
                                                                    (by grind) &&&
                                                                    0x7FFFFFFF#32) >>>
                                                                    (1 : BitVec 32)).setWidth
                                                                    64).toNat < stp.ws.length := by
                                                                grind
                                                              sym => fsteps <;> ftactic =>
                                                                first
                                                                | exact ⟨stp.ws, hlenp, hmp⟩
                                                                | (rename_i _ _ _ mp' wsp' _
                                                                     hlenp' hmp'
                                                                   refine ⟨wsp', by omega, ?_⟩
                                                                   simpa only
                                                                     [Std.ExtHashMap.sep_assoc]
                                                                     using hmp')
                                                          all_goals
                                                            (ftactic =>
                                                               try clear hc
                                                               sym => fsteps; ftactic =>
                                                                 exact ⟨stp.ws, hlenp, hmp⟩))
                                                · ftactic =>
                                                    clear hc; sym => fsteps; ftactic =>
                                                      exact ⟨by rw [hp2_eq]; omega,
                                                        by rw [hp2_eq]; omega, stp.ws, hlenp, hmp⟩)
                                  · ftactic =>
                                      clear hc
                                      sym => fsteps; ftactic =>
                                        exact hstep2 ⟨st2.l + 1#64, stp.ws, by rw [hl1_eq]; omega,
                                          stp.hlen⟩ mp (by rw [hl1_eq]; omega) hmp
                      · ftactic =>
                          clear hc J2 hstep2 hm1 st1 m1
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              exact ml_arena_wp hNext hmx hac hcv_le hal_le
                                (by grind) hvals_len hfl_len har_len
                                st2.hlen (by omega) hm2 hQ

end LeanQbe.T.Examples.Kissat.Proofs.Compact
