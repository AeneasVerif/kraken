/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_try_literal
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_scan_candidates
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_pick_candidate
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_filter_row
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_commit
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_steps_cap
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.TryLitHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import LeanQbe.T.Logic.ControlComb

/-!
# Phase WP Lemmas for `kissat_factor_try_literal` (`Proofs.Factor.TryLitWp`)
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
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Factor
open scoped LeanQbe.T.FC
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

@[expose] public def tryLitLargeScanExpr (f0 cr csz : BitVec 32) (valPtr arPtr : BitVec 64)
    (kExit : Tup Val [i32, Ty.bool, Ty.bool] → Expr Val Cont [Ty.bool]) :
    Expr Val Cont [Ty.bool] :=
  Expr.group (sig := [[i32, Ty.bool, Ty.bool]])
    (fun Js => Blocks.cons kExit Blocks.nil)
    (fun Js =>
      Expr.group (sig := [[i32, Ty.bool]])
        (fun Js_2 => Blocks.cons (fun p =>
          cLet (OpCode.cmp CmpOp.ult i32 Ty.bool)
            (Arg.var p.fst, Arg.var csz, ()) fun p_45 =>
          Expr.jnz (Arg.var p_45.fst)
            (cLet (OpCode.zext 32 64) (Arg.var cr, ()) fun p_46 =>
             cLet (OpCode.add i64) (Arg.var p_46.fst, Arg.imm 3, ()) fun p_47 =>
             cLet (OpCode.zext 32 64) (Arg.var p.fst, ()) fun p_48 =>
             cLet (OpCode.add i64) (Arg.var p_47.fst, Arg.var p_48.fst, ()) fun p_49 =>
             cLet (OpCode.mul i64) (Arg.var p_49.fst, Arg.imm 4, ()) fun p_50 =>
             cLet (OpCode.add i64) (Arg.var arPtr, Arg.var p_50.fst, ()) fun p_51 =>
             cLd i32 (Arg.var p_51.fst) fun ld =>
             cLet (OpCode.zext 32 64) (Arg.var ld, ()) fun p_52 =>
             cLet (OpCode.add i64) (Arg.var valPtr, Arg.var p_52.fst, ()) fun p_53 =>
             cLd i8 (Arg.var p_53.fst) fun ld_14 =>
             cLet (OpCode.trunc 32 8) (Arg.imm (t := i32) 0, ()) fun p_54 =>
             cLet (OpCode.sext 8 32) (Arg.var ld_14, ()) fun p_55 =>
             cLet (OpCode.sext 8 32) (Arg.var p_54.fst, ()) fun p_56 =>
             cLet (OpCode.cmp CmpOp.sgt i32 Ty.bool)
               (Arg.var p_55.fst, Arg.var p_56.fst, ()) fun p_57 =>
             Expr.jnz (Arg.var p_57.fst)
               (Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, Arg.imm true, ()))
               (Expr.group (sig := [[Ty.bool]])
                 (fun _ => Blocks.cons (fun p_58 =>
                   cLet (OpCode.add i32) (Arg.var p.fst, Arg.imm 1, ()) fun p =>
                   Expr.jump Js_2.fst (Arg.var p.fst, Arg.var p_58.fst, ())) Blocks.nil)
                 (fun Js =>
                   cLet (OpCode.cmp CmpOp.eq i32 Ty.bool)
                     (Arg.var ld, Arg.var f0, ()) fun p_58 =>
                   Expr.jnz (Arg.var p_58.fst)
                     (Expr.jump Js.fst (Arg.imm true, ()))
                     (Expr.jump Js.fst (Arg.var p.snd.fst, ())))))
            (Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, Arg.imm false, ())))
          Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm (t := i32) 0, Arg.imm false, ())))

@[expose] public def tryLitRow0LoopExpr (valPtr arPtr stkPtr scrPtr off0 sz0 : BitVec 64)
    (hdr_sz row0_max f0 : BitVec 32)
    (kAfter : Tup Val [i64, i32, i64] → Expr Val Cont [Ty.bool]) :
    Expr Val Cont [Ty.bool] :=
  Expr.group (sig := [[i64, i32, i64]])
    (fun Js => Blocks.cons (fun p_37 =>
      Expr.group (sig := [[]])
        (fun Js => Blocks.cons (fun _ => kAfter p_37) Blocks.nil)
        (fun Js_1 =>
          cLet (OpCode.cmp CmpOp.ult i64 Ty.bool)
            (Arg.var p_37.fst, Arg.var sz0, ()) fun p =>
          Expr.jnz (Arg.var p.fst)
            (cLet (OpCode.cmp CmpOp.ult i32 Ty.bool)
              (Arg.var p_37.snd.fst, Arg.var row0_max, ()) fun p =>
             Expr.jnz (Arg.var p.fst)
               (cLet (OpCode.add i64) (Arg.var off0, Arg.var p_37.fst, ()) fun p =>
                cLet (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ()) fun p =>
                cLet (OpCode.add i64) (Arg.var stkPtr, Arg.var p.fst, ()) fun p =>
                cLd i32 (Arg.var p.fst) fun ld =>
                cLet (OpCode.add i64) (Arg.var p_37.fst, Arg.imm 1, ()) fun p =>
                Expr.group (sig := [[i32, i64]])
                  (fun Js_2 => Blocks.cons (fun p_38 =>
                    Expr.jump Js.fst (Arg.var p.fst, Arg.var p_38.fst, Arg.var p_38.snd.fst, ()))
                    Blocks.nil)
                  (fun Js =>
                    cLet (OpCode.and i32) (Arg.var ld, Arg.imm 2147483648, ()) fun p =>
                    cLet (OpCode.cmp CmpOp.ne i32 Ty.bool) (Arg.var p.fst, Arg.imm 0, ()) fun p =>
                    Expr.jnz (Arg.var p.fst)
                      (cLet (OpCode.add i64) (Arg.var p_37.snd.snd.fst, Arg.imm 1, ()) fun p =>
                       cLet (OpCode.and i32) (Arg.var ld, Arg.imm 2147483647, ()) fun p_38 =>
                       Expr.group (sig := [[i32]])
                         (fun Js_2 => Blocks.cons (fun p_39 =>
                           Expr.jump Js.fst (Arg.var p_39.fst, Arg.var p.fst, ())) Blocks.nil)
                         (fun Js =>
                           cLet (OpCode.zext 32 64) (Arg.var p_38.fst, ()) fun p =>
                           cLet (OpCode.add i64) (Arg.var valPtr, Arg.var p.fst, ()) fun p =>
                           cLd i8 (Arg.var p.fst) fun ld_12 =>
                           cLet (OpCode.trunc 32 8) (Arg.imm (t := i32) 0, ()) fun p =>
                           cLet (OpCode.sext 8 32) (Arg.var ld_12, ()) fun p_39 =>
                           cLet (OpCode.sext 8 32) (Arg.var p.fst, ()) fun p =>
                           cLet (OpCode.cmp CmpOp.eq i32 Ty.bool)
                             (Arg.var p_39.fst, Arg.var p.fst, ()) fun p =>
                           Expr.jnz (Arg.var p.fst)
                             (cLet (OpCode.add i32)
                                (Arg.var hdr_sz, Arg.var p_37.snd.fst, ()) fun p =>
                              cLet (OpCode.zext 32 64) (Arg.var p.fst, ()) fun p =>
                              cLet (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ()) fun p =>
                              cLet (OpCode.add i64) (Arg.var scrPtr, Arg.var p.fst, ()) fun p =>
                              cSt i32 (Arg.var ld) (Arg.var p.fst)
                              (cLet (OpCode.add i32) (Arg.var p_37.snd.fst, Arg.imm 1, ()) fun p =>
                               Expr.jump Js.fst (Arg.var p.fst, ())))
                             (Expr.jump Js.fst (Arg.var p_37.snd.fst, ()))))
                      (cLet (OpCode.add i64) (Arg.var p_37.snd.snd.fst, Arg.imm 1, ()) fun p =>
                       cLet (OpCode.zext 32 64) (Arg.var ld, ()) fun p_38 =>
                       cLet (OpCode.add i64) (Arg.var p_38.fst, Arg.imm 2, ()) fun p_39 =>
                       cLet (OpCode.mul i64) (Arg.var p_39.fst, Arg.imm 4, ()) fun p_40 =>
                       cLet (OpCode.add i64) (Arg.var arPtr, Arg.var p_40.fst, ()) fun p_41 =>
                       cLd i32 (Arg.var p_41.fst) fun ld_12 =>
                       cLet (OpCode.zext 32 64) (Arg.var ld, ()) fun p_42 =>
                       cLet (OpCode.mul i64) (Arg.var p_42.fst, Arg.imm 4, ()) fun p_43 =>
                       cLet (OpCode.add i64) (Arg.var arPtr, Arg.var p_43.fst, ()) fun p_44 =>
                       cLd i32 (Arg.var p_44.fst) fun ld_13 =>
                       Expr.group (sig := [[i32]])
                         (fun Js_2 => Blocks.cons (fun p_45 =>
                           Expr.jump Js.fst (Arg.var p_45.fst, Arg.var p.fst, ())) Blocks.nil)
                         (fun Js =>
                           cLet (OpCode.or i32) (Arg.imm 524288, Arg.imm 4194304, ()) fun p =>
                           cLet (OpCode.and i32) (Arg.var ld_13, Arg.var p.fst, ()) fun p =>
                           cLet (OpCode.cmp CmpOp.eq i32 Ty.bool)
                             (Arg.var p.fst, Arg.imm 0, ()) fun p =>
                           Expr.jnz (Arg.var p.fst)
                             (cLet (OpCode.cmp CmpOp.uge i32 Ty.bool)
                                (Arg.var ld_12, Arg.imm 3, ()) fun p =>
                              Expr.jnz (Arg.var p.fst)
                                (cLet (OpCode.cmp CmpOp.ule i32 Ty.bool)
                                   (Arg.var ld_12, Arg.imm 5, ()) fun p =>
                                 Expr.jnz (Arg.var p.fst)
                                   (tryLitLargeScanExpr f0 ld ld_12 valPtr arPtr (fun p =>
                                      Expr.group (sig := [[i32]])
                                        (fun _ => Blocks.cons (fun p =>
                                          Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil)
                                        (fun Js =>
                                          Expr.jnz (Arg.var p.snd.snd.fst)
                                            (Expr.jump Js.fst (Arg.var p_37.snd.fst, ()))
                                            (Expr.jnz (Arg.var p.snd.fst)
                                              (cLet (OpCode.add i32)
                                                 (Arg.var hdr_sz, Arg.var p_37.snd.fst, ()) fun p =>
                                               cLet (OpCode.zext 32 64) (Arg.var p.fst, ()) fun p =>
                                               cLet (OpCode.mul i64)
                                                 (Arg.var p.fst, Arg.imm 4, ()) fun p =>
                                               cLet (OpCode.add i64)
                                                 (Arg.var scrPtr, Arg.var p.fst, ()) fun p =>
                                               cSt i32 (Arg.var ld) (Arg.var p.fst)
                                               (cLet (OpCode.add i32)
                                                  (Arg.var p_37.snd.fst, Arg.imm 1, ()) fun p =>
                                                Expr.jump Js.fst (Arg.var p.fst, ())))
                                              (Expr.jump Js.fst (Arg.var p_37.snd.fst, ()))))))
                                   (Expr.jump Js.fst (Arg.var p_37.snd.fst, ())))
                                (Expr.jump Js.fst (Arg.var p_37.snd.fst, ())))
                             (Expr.jump Js.fst (Arg.var p_37.snd.fst, ()))))))
               (Expr.jump Js_1.fst ()))
            (Expr.jump Js_1.fst ())))
      Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, Arg.imm 0, ()))

@[expose] public def tryLitClearCommitExpr (hp lmPtr scrPtr : BitVec 64)
    (step best_k : BitVec 32) : Expr Val Cont [Ty.bool] :=
  Expr.group (sig := [[i32]])
    (fun Js => Blocks.cons (fun p_61 =>
      cLet (OpCode.cmp CmpOp.ult i32 Ty.bool) (Arg.var p_61.fst, Arg.var step, ()) fun p_62 =>
      Expr.jnz (Arg.var p_62.fst)
        (cLet (OpCode.zext 32 64) (Arg.var p_61.fst, ()) fun p =>
         cLet (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ()) fun p =>
         cLet (OpCode.add i64) (Arg.var scrPtr, Arg.var p.fst, ()) fun p =>
         cLd i32 (Arg.var p.fst) fun ld =>
         cLet (OpCode.zext 32 64) (Arg.var ld, ()) fun p =>
         cLet (OpCode.add i64) (Arg.var lmPtr, Arg.var p.fst, ()) fun p =>
         cLet (OpCode.trunc 32 8) (Arg.imm (t := i32) 0, ()) fun p_63 =>
         cSt i8 (Arg.var p_63.fst) (Arg.var p.fst)
         (cLet (OpCode.add i32) (Arg.var p_61.fst, Arg.imm 1, ()) fun p =>
          Expr.jump Js.fst (Arg.var p.fst, ())))
        (cLet (OpCode.cmp CmpOp.eq i32 Ty.bool) (Arg.var best_k, Arg.imm 0, ()) fun p_63 =>
         Expr.jnz (Arg.var p_63.fst)
           (Expr.ret (Arg.imm false, ()))
           (cLet (OpCode.zext 32 64) (Arg.var best_k, ()) fun p_64 =>
            cLet (OpCode.add i64) (Arg.var hp, Arg.imm 1144, ()) fun p_65 =>
            cSt i64 (Arg.var p_64.fst) (Arg.var p_65.fst)
            (Expr.call (as := [i64, i32]) (bs := [Ty.bool]) "kissat_factor_commit"
               (Arg.var hp, Arg.var best_k, ()) fun p =>
             Expr.ret (Arg.var p.fst, ())))))
      Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.imm (t := i32) 0, ()))

@[expose] public def tryLitStepLoopExpr (hp lmPtr scrPtr cap initLits elimBound : BitVec 64)
    (sc f0 bump0 r0n0 : BitVec 32) : Expr Val Cont [Ty.bool] :=
  Expr.group (sig := [[i32, i32, i32, i32, i64]])
    (fun Js => Blocks.cons (fun p =>
      tryLitClearCommitExpr hp lmPtr scrPtr p.snd.fst p.snd.snd.snd.fst)
      Blocks.nil)
    (fun Js =>
      Expr.group (sig := [[i32, i32, i32, i32, i64]])
        (fun Js_1 => Blocks.cons (fun p_61 =>
          cLet (OpCode.cmp CmpOp.ult i32 Ty.bool)
            (Arg.var p_61.snd.fst, Arg.var sc, ()) fun p_62 =>
          Expr.jnz (Arg.var p_62.fst)
            (cLet (OpCode.cmp CmpOp.uge i32 Ty.bool)
               (Arg.var p_61.snd.snd.fst, Arg.imm 2, ()) fun p_63 =>
             Expr.jnz (Arg.var p_63.fst)
               (cLet (OpCode.add i64) (Arg.var hp, Arg.imm 1136, ()) fun p_64 =>
                cLd i64 (Arg.var p_64.fst) fun ld_13 =>
                cLet (OpCode.cmp CmpOp.ugt i64 Ty.bool) (Arg.var ld_13, Arg.imm 0, ()) fun p_65 =>
                Expr.jnz (Arg.var p_65.fst)
                  (cLet (OpCode.add i32) (Arg.var sc, Arg.var p_61.snd.fst, ()) fun p_66 =>
                   cLet (OpCode.sub i32) (Arg.var p_66.fst, Arg.imm 1, ()) fun p_67 =>
                   cLet (OpCode.zext 32 64) (Arg.var p_67.fst, ()) fun p_68 =>
                   cLet (OpCode.mul i64) (Arg.var p_68.fst, Arg.imm 4, ()) fun p_69 =>
                   cLet (OpCode.add i64) (Arg.var scrPtr, Arg.var p_69.fst, ()) fun p_70 =>
                   cLd i32 (Arg.var p_70.fst) fun ld_14 =>
                   Expr.call (as := [i64, i32, i32, i64]) (bs := [i32])
                     "kissat_factor_scan_candidates"
                     (Arg.var hp, Arg.var ld_14, Arg.var p_61.snd.snd.fst,
                      Arg.var initLits, ()) fun p_71 =>
                   Expr.call (as := [i64, i32, i32]) (bs := [i32])
                     "kissat_factor_pick_candidate"
                     (Arg.var hp, Arg.var p_71.fst, Arg.var f0, ()) fun p_72 =>
                   cLet (OpCode.cmp CmpOp.eq i32 Ty.bool)
                     (Arg.var p_72.fst, Arg.imm 4294967295, ()) fun p_73 =>
                   Expr.jnz (Arg.var p_73.fst)
                     (Expr.jump Js.fst (Arg.var p_61.fst, Arg.var p_61.snd.fst,
                       Arg.var p_61.snd.snd.fst, Arg.var p_61.snd.snd.snd.fst,
                       Arg.var p_61.snd.snd.snd.snd.fst, ()))
                     (cLet (OpCode.add i64) (Arg.var hp, Arg.imm 1136, ()) fun p_74 =>
                      cLd i64 (Arg.var p_74.fst) fun ld_15 =>
                      cLet (OpCode.cmp CmpOp.eq i64 Ty.bool)
                        (Arg.var ld_15, Arg.imm 0, ()) fun p_75 =>
                      Expr.jnz (Arg.var p_75.fst)
                        (Expr.jump Js.fst (Arg.var p_61.fst, Arg.var p_61.snd.fst,
                          Arg.var p_61.snd.snd.fst, Arg.var p_61.snd.snd.snd.fst,
                          Arg.var p_61.snd.snd.snd.snd.fst, ()))
                        (cLet (OpCode.zext 32 64) (Arg.var p_61.fst, ()) fun p_76 =>
                         cLet (OpCode.sub i64) (Arg.var cap, Arg.var p_76.fst, ()) fun p_77 =>
                         cLet (OpCode.trunc 64 32) (Arg.var p_77.fst, ()) fun p_78 =>
                         cLet (OpCode.lshr i32) (Arg.var p_78.fst, Arg.imm 1, ()) fun p_79 =>
                         Expr.group (sig := [[i32]])
                           (fun Js_2 => Blocks.cons (fun p_80 =>
                             cLet (OpCode.cmp CmpOp.ult i32 Ty.bool)
                               (Arg.var p_80.fst, Arg.imm 2, ()) fun p_81 =>
                             Expr.jnz (Arg.var p_81.fst)
                               (Expr.jump Js.fst (Arg.var p_61.fst, Arg.var p_61.snd.fst,
                                 Arg.var p_61.snd.snd.fst, Arg.var p_61.snd.snd.snd.fst,
                                 Arg.var p_61.snd.snd.snd.snd.fst, ()))
                               (cLet (OpCode.add i32)
                                  (Arg.var p_61.fst, Arg.var p_80.fst, ()) fun p_82 =>
                                Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32])
                                  "kissat_factor_filter_row"
                                  (Arg.var hp, Arg.var ld_14, Arg.var p_61.fst, Arg.var p_82.fst,
                                   Arg.var p_61.snd.snd.fst, Arg.var p_72.fst, ()) fun p_83 =>
                                cLet (OpCode.cmp CmpOp.ult i32 Ty.bool)
                                  (Arg.var p_83.fst, Arg.imm 2, ()) fun p_84 =>
                                Expr.jnz (Arg.var p_84.fst)
                                  (Expr.jump Js.fst (Arg.var p_61.fst, Arg.var p_61.snd.fst,
                                    Arg.var p_83.fst, Arg.var p_61.snd.snd.snd.fst,
                                    Arg.var p_61.snd.snd.snd.snd.fst, ()))
                                  (cLet (OpCode.zext 32 64)
                                     (Arg.var p_61.snd.fst, ()) fun p_85 =>
                                   cLet (OpCode.mul i64)
                                     (Arg.var p_85.fst, Arg.imm 4, ()) fun p_86 =>
                                   cLet (OpCode.add i64)
                                     (Arg.var scrPtr, Arg.var p_86.fst, ()) fun p_87 =>
                                   cSt i32 (Arg.var p_72.fst) (Arg.var p_87.fst)
                                   (cLet (OpCode.add i32)
                                      (Arg.var sc, Arg.var p_61.snd.fst, ()) fun p_88 =>
                                    cLet (OpCode.zext 32 64) (Arg.var p_88.fst, ()) fun p_89 =>
                                    cLet (OpCode.mul i64)
                                      (Arg.var p_89.fst, Arg.imm 4, ()) fun p_90 =>
                                    cLet (OpCode.add i64)
                                      (Arg.var scrPtr, Arg.var p_90.fst, ()) fun p_91 =>
                                    cSt i32 (Arg.var p_61.fst) (Arg.var p_91.fst)
                                    (cLet (OpCode.mul i32)
                                       (Arg.imm 2, Arg.var sc, ()) fun p_92 =>
                                     cLet (OpCode.add i32)
                                       (Arg.var p_92.fst, Arg.var p_61.snd.fst, ()) fun p_93 =>
                                     cLet (OpCode.zext 32 64) (Arg.var p_93.fst, ()) fun p_94 =>
                                     cLet (OpCode.mul i64)
                                       (Arg.var p_94.fst, Arg.imm 4, ()) fun p_95 =>
                                     cLet (OpCode.add i64)
                                       (Arg.var scrPtr, Arg.var p_95.fst, ()) fun p_96 =>
                                     cSt i32 (Arg.var p_83.fst) (Arg.var p_96.fst)
                                     (cLet (OpCode.mul i32)
                                        (Arg.imm 3, Arg.var sc, ()) fun p =>
                                      cLet (OpCode.add i32)
                                        (Arg.var p.fst, Arg.var p_61.snd.fst, ()) fun p =>
                                      cLet (OpCode.zext 32 64) (Arg.var p.fst, ()) fun p =>
                                      cLet (OpCode.mul i64)
                                        (Arg.var p.fst, Arg.imm 4, ()) fun p =>
                                      cLet (OpCode.add i64)
                                        (Arg.var scrPtr, Arg.var p.fst, ()) fun p =>
                                      cSt i32 (Arg.var p_82.fst) (Arg.var p.fst)
                                      (cLet (OpCode.add i32)
                                         (Arg.var p_82.fst, Arg.var p_83.fst, ()) fun p =>
                                       cLet (OpCode.zext 32 64) (Arg.var p_72.fst, ()) fun p_97 =>
                                       cLet (OpCode.add i64)
                                         (Arg.var lmPtr, Arg.var p_97.fst, ()) fun p_98 =>
                                       cLet (OpCode.trunc 32 8) (Arg.imm (t := i32) 1, ())
                                         fun p_99 =>
                                       cSt i8 (Arg.var p_99.fst) (Arg.var p_98.fst)
                                       (cLet (OpCode.add i32)
                                          (Arg.var p_61.snd.fst, Arg.imm 1, ()) fun p_100 =>
                                        cLet (OpCode.zext 32 64)
                                          (Arg.var p_100.fst, ()) fun p_101 =>
                                        cLet (OpCode.zext 32 64)
                                          (Arg.var p_83.fst, ()) fun p_102 =>
                                        cLet (OpCode.mul i64)
                                          (Arg.var p_101.fst, Arg.var p_102.fst, ()) fun p_103 =>
                                        cLet (OpCode.add i64)
                                          (Arg.var p_101.fst, Arg.var p_102.fst, ()) fun p_104 =>
                                        Expr.group (sig := [[i32, i64]])
                                          (fun _ => Blocks.cons (fun p_105 =>
                                            Expr.jump Js_1.fst (Arg.var p.fst, Arg.var p_100.fst,
                                              Arg.var p_83.fst, Arg.var p_105.fst,
                                              Arg.var p_105.snd.fst, ())) Blocks.nil)
                                          (fun Js =>
                                            cLet (OpCode.cmp CmpOp.ugt i64 Ty.bool)
                                              (Arg.var p_103.fst, Arg.var p_104.fst, ()) fun p =>
                                            Expr.jnz (Arg.var p.fst)
                                              (cLet (OpCode.sub i64)
                                                 (Arg.var p_103.fst, Arg.var p_104.fst, ()) fun p =>
                                               Expr.group (sig := [[i32, i64]])
                                                 (fun _ => Blocks.cons (fun p =>
                                                   Expr.jump Js.fst
                                                     (Arg.var p.fst, Arg.var p.snd.fst, ()))
                                                   Blocks.nil)
                                                 (fun Js =>
                                                   cLet (OpCode.cmp CmpOp.ugt i64 Ty.bool)
                                                     (Arg.var p.fst, Arg.var elimBound, ())
                                                     fun p_105 =>
                                                   Expr.jnz (Arg.var p_105.fst)
                                                     (cLet (OpCode.cmp CmpOp.ugt i64 Ty.bool)
                                                        (Arg.var p.fst,
                                                         Arg.var p_61.snd.snd.snd.snd.fst, ())
                                                        fun p_106 =>
                                                      Expr.jnz (Arg.var p_106.fst)
                                                        (cLet (OpCode.sub i32)
                                                           (Arg.var p_100.fst, Arg.imm 1, ())
                                                           fun p_107 =>
                                                         Expr.jump Js.fst
                                                           (Arg.var p_107.fst, Arg.var p.fst, ()))
                                                        (Expr.jump Js.fst
                                                           (Arg.var p_61.snd.snd.snd.fst,
                                                            Arg.var p_61.snd.snd.snd.snd.fst, ())))
                                                     (Expr.jump Js.fst
                                                        (Arg.var p_61.snd.snd.snd.fst,
                                                         Arg.var p_61.snd.snd.snd.snd.fst, ()))))
                                              (Expr.jump Js.fst
                                                 (Arg.var p_61.snd.snd.snd.fst,
                                                  Arg.var p_61.snd.snd.snd.snd.fst, ())))))))))))
                             Blocks.nil)
                           (fun Js =>
                             cLet (OpCode.cmp CmpOp.ugt i32 Ty.bool)
                               (Arg.var p_79.fst, Arg.var p_61.snd.snd.fst, ()) fun p =>
                             Expr.jnz (Arg.var p.fst)
                               (Expr.jump Js.fst (Arg.var p_61.snd.snd.fst, ()))
                               (Expr.jump Js.fst (Arg.var p_79.fst, ()))))))
                  (Expr.jump Js.fst (Arg.var p_61.fst, Arg.var p_61.snd.fst,
                    Arg.var p_61.snd.snd.fst, Arg.var p_61.snd.snd.snd.fst,
                    Arg.var p_61.snd.snd.snd.snd.fst, ())))
               (Expr.jump Js.fst (Arg.var p_61.fst, Arg.var p_61.snd.fst,
                 Arg.var p_61.snd.snd.fst, Arg.var p_61.snd.snd.snd.fst,
                 Arg.var p_61.snd.snd.snd.snd.fst, ())))
            (Expr.jump Js.fst (Arg.var p_61.fst, Arg.var p_61.snd.fst,
              Arg.var p_61.snd.snd.fst, Arg.var p_61.snd.snd.snd.fst,
              Arg.var p_61.snd.snd.snd.snd.fst, ())))
          Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.var bump0, Arg.imm 1, Arg.var r0n0,
          Arg.imm 0, Arg.imm 0, ())))

public theorem tryLitLargeScan_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {valPtr arPtr : BitVec 64} {values : List (BitVec 8)} {ar : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {f0 cr csz : BitVec 32}
    {kExit : Tup Val [i32, Ty.bool, Ty.bool] → Expr Val Cont [Ty.bool]}
    (hcr : cr.toNat + 3 + csz.toNat ≤ ar.length)
    (hlits : ∀ k (hk : k < csz.toNat),
      (ar[cr.toNat + 3 + k]'(by omega)).toNat < values.length)
    (hm : (array (t := i8) valPtr values ⋆ array (t := i32) arPtr ar ⋆ R) m)
    (hk : ∀ (j : BitVec 32) (has_f0 sat : Bool),
      (sat = false →
        j = csz ∧
        (has_f0 = true → ∃ k < csz.toNat, ar[cr.toNat + 3 + k]? = some f0) ∧
        ∀ k (hk' : k < csz.toNat),
          (values[(ar[cr.toNat + 3 + k]'(by omega)).toNat]'(hlits k hk')).toInt ≤ 0) →
      wp Γ Q X (kExit (j, has_f0, sat, ())) m) :
    wp Γ Q X (tryLitLargeScanExpr f0 cr csz valPtr arPtr kExit) m := by
  dsimp only [tryLitLargeScanExpr, cLet, cLd]
  apply wp_while_break_state
    (α := BitVec 32 × Bool) (β := BitVec 32 × Bool × Bool)
    (fun (j, hf, sat) => (j, hf, sat, ()))
    (fun (j, hf, sat) m' => m' = m ∧
      (sat = false →
        j = csz ∧
        (hf = true → ∃ k < csz.toNat, ar[cr.toNat + 3 + k]? = some f0) ∧
        ∀ k (hk' : k < csz.toNat),
          (values[(ar[cr.toNat + 3 + k]'(by omega)).toNat]'(hlits k hk')).toInt ≤ 0))
    (fun (j, hf) => (j, hf, ()))
    (fun (j, _) => csz.toNat - j.toNat)
    (fun (j, hf) m' => m' = m ∧ j.toNat ≤ csz.toNat ∧
      (hf = true → ∃ k < j.toNat, ar[cr.toNat + 3 + k]? = some f0) ∧
      ∀ k, k < j.toNat → ∀ hk' : k < csz.toNat,
        (values[(ar[cr.toNat + 3 + k]'(by omega)).toNat]'(hlits k hk')).toInt ≤ 0)
  · rintro B ⟨j, hf, sat⟩ m' ⟨rfl, hpost⟩
    exact hk j hf sat hpost
  · rintro B L ⟨j, hf⟩ m' hB hL ⟨rfl, hj_le, hhf, hunsat⟩
    rw [Blocks.get_here]; dsimp only
    have hc32 : cr.toNat < 2 ^ 32 := cr.isLt
    have hcsz32 : csz.toNat < 2 ^ 32 := csz.isLt
    have hj32 : j.toNat < 2 ^ 32 := j.isLt
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hj_lt : j.toNat < csz.toNat := hc
          have hadd1 : (BitVec.setWidth 64 cr + 3#64).toNat = cr.toNat + 3 := by
            rw [BitVec.toNat_add, BitVec.toNat_setWidth]; simp; omega
          have hadd2 : (BitVec.setWidth 64 cr + 3#64 + BitVec.setWidth 64 j).toNat =
              cr.toNat + 3 + j.toNat := by
            rw [BitVec.toNat_add, hadd1, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]
          have hmul : ((BitVec.setWidth 64 cr + 3#64 + BitVec.setWidth 64 j) * 4#64).toNat =
              4 * (cr.toNat + 3 + j.toNat) := by
            rw [BitVec.toNat_mul, hadd2]; simp; omega
          have hj1 : (j + 1#32).toNat = j.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
          have hlit_j :
              (BitVec.setWidth 64 (ar[cr.toNat + j.toNat + 3]'(by omega))).toNat <
                values.length := by
            have h1 := hlits j.toNat hj_lt
            have h2 : (ar[cr.toNat + j.toNat + 3]'(by omega)).toNat < 2 ^ 64 :=
              Nat.lt_trans (ar[cr.toNat + j.toNat + 3]'(by omega)).isLt (by decide)
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h2]
            simpa only [Nat.add_right_comm] using h1
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact hB (j, hf, true) m' ⟨rfl, fun h => Bool.noConfusion h⟩
            · ftactic =>
                have hnot_sgt :
                    (values[(ar[cr.toNat + 3 + j.toNat]'(by omega)).toNat]'
                      (hlits j.toNat hj_lt)).toInt ≤ 0 := by
                  have hhc : (0#32).slt (BitVec.signExtend 32
                      (values[(ar[cr.toNat + j.toNat + 3]'(by omega)).toNat]'
                        (by simpa only [Nat.add_right_comm] using hlits j.toNat hj_lt))) =
                      false := hc
                  have hsext : ∀ (v : BitVec 8), (BitVec.signExtend 32 v).toInt = v.toInt := by
                    intro v
                    rw [BitVec.toInt_signExtend]
                    have hv1 : -128 ≤ v.toInt := v.le_toInt
                    have hv2 : v.toInt < 128 := v.toInt_lt
                    change v.toInt.bmod 256 = v.toInt
                    unfold Int.bmod; dsimp only
                    split <;> omega
                  rw [BitVec.slt, decide_eq_false_iff_not, hsext] at hhc
                  change ¬((0#32).toInt < _) at hhc
                  rw [BitVec.toInt_zero] at hhc
                  simpa only [Nat.add_right_comm, Int.not_lt] using hhc
                apply wp_join_state (α := Bool) (fun nhf => (nhf, ()))
                  (fun nhf m'' => m'' = m' ∧
                    (nhf = true → ∃ k < j.toNat + 1, ar[cr.toNat + 3 + k]? = some f0))
                · rintro J2 nhf m'' ⟨hm'', hnhf⟩
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        exact hL (j + 1#32, nhf) m'' (by dsimp; omega)
                          ⟨hm'', by rw [hj1]; exact hj_lt,
                            by rw [hj1]; exact hnhf,
                            fun k hlt hkc => by
                              rw [hj1] at hlt
                              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
                              · exact hunsat k hlt' hkc
                              · exact hnot_sgt⟩
                · intro J2 hJ2
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        exact ⟨rfl, fun _ => ⟨j.toNat, by omega, by
                          rw [List.getElem?_eq_getElem (by omega)]
                          congr 1; simpa only [Nat.add_right_comm] using hc⟩⟩
                    · ftactic =>
                        exact ⟨rfl, fun hhf' => by
                          rcases hhf hhf' with ⟨k, hk_lt, hk_eq⟩
                          exact ⟨k, by omega, hk_eq⟩⟩
      · ftactic =>
          have hj_eq : j = csz := BitVec.eq_of_toNat_eq (Nat.le_antisymm hj_le (by omega))
          subst hj_eq
          exact hB (j, hf, false) m' ⟨rfl, fun _ => ⟨rfl, hhf, fun k hk' => hunsat k hk' hk'⟩⟩
  · intro B L _ hL
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact hL (0#32, false) m ⟨rfl, Nat.zero_le _, fun h => Bool.noConfusion h,
            fun k hk' _ => False.elim (Nat.not_lt_zero k hk')⟩

public theorem tryLitRow0Loop_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {valPtr arPtr stkPtr scrPtr off0 sz0 : BitVec 64}
    {hdr_sz row0_max f0 : BitVec 32} {sc : Nat}
    {kAfter : Tup Val [i64, i32, i64] → Expr Val Cont [Ty.bool]}
    (hhdr : hdr_sz.toNat = 4 * sc)
    (hscr : 4 * sc + row0_max.toNat ≤ vs.scratch_buf.length)
    (hb : FactorHdrBounds h) (hlen : ArrLensOk h factorTryLitArrs vs)
    (hw : FactorWitnessInv F0 F_cur h vs)
    (hnod : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hoff_sz : off0.toNat + sz0.toNat ≤ vs.watch_stk.length)
    (hws : FactorWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat
      vs.arena vs.watch_stk f0.toNat off0.toNat sz0.toNat)
    (hm : (array (t := i8) valPtr vs.values ⋆ array (t := i32) arPtr vs.arena ⋆
      array (t := i32) stkPtr vs.watch_stk ⋆ array (t := i32) scrPtr vs.scratch_buf ⋆ R) m)
    (hk : ∀ (wi : BitVec 64) (r0n : BitVec 32) (fticks : BitVec 64)
        (sb : List (BitVec 32)) (m' : Mem 64),
      r0n.toNat ≤ row0_max.toNat → sb.length = vs.scratch_buf.length →
      TryLitRow0Inv F_cur h (vs.set .scratch_buf sb) f0.toNat sc r0n.toNat →
      (array (t := i8) valPtr vs.values ⋆ array (t := i32) arPtr vs.arena ⋆
        array (t := i32) stkPtr vs.watch_stk ⋆ array (t := i32) scrPtr sb ⋆ R) m' →
      wp Γ Q X (kAfter (wi, r0n, fticks, ())) m') :
    wp Γ Q X
      (tryLitRow0LoopExpr valPtr arPtr stkPtr scrPtr off0 sz0 hdr_sz row0_max f0 kAfter) m := by
  have hval_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hstk_len : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  have hsb_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hmv_lt := hb.max_vars_lt
  have hcv_le := hb.cur_vars_le
  have hal_le := hb.arena_len_le
  have hac_lt := hb.arena_cap_lt
  have hsc_lt := hb.scratch_cap_lt
  have hwc_lt := hb.wcap_lt
  unfold dimacsBound at hmv_lt hac_lt hwc_lt hsc_lt
  have h_val_lt64 : vs.values.length < 2 ^ 64 := by omega
  have h_ar_lt64 : 4 * vs.arena.length < 2 ^ 64 := by omega
  have h_stk_lt64 : 4 * vs.watch_stk.length < 2 ^ 64 := by omega
  have h_sb_lt64 : 4 * vs.scratch_buf.length < 2 ^ 64 := by omega
  dsimp only [tryLitRow0LoopExpr, cLet, cLd, cSt]
  apply wp_while_state
    (α := BitVec 64 × BitVec 32 × BitVec 64 × List (BitVec 32))
    (fun (wi, r0n, fticks, _) => (wi, r0n, fticks, ()))
    (fun (wi, _, _, _) => sz0.toNat - wi.toNat)
    (fun (wi, r0n, _, sb) m' =>
      wi.toNat ≤ sz0.toNat ∧ r0n.toNat ≤ row0_max.toNat ∧
      sb.length = vs.scratch_buf.length ∧
      FactorWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat
        vs.arena vs.watch_stk f0.toNat (off0.toNat + wi.toNat) (sz0.toNat - wi.toNat) ∧
      TryLitRow0Inv F_cur h (vs.set .scratch_buf sb) f0.toNat sc r0n.toNat ∧
      (array (t := i8) valPtr vs.values ⋆ array (t := i32) arPtr vs.arena ⋆
        array (t := i32) stkPtr vs.watch_stk ⋆ array (t := i32) scrPtr sb ⋆ R) m')
  · intro J hJ
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact hJ (0#64, 0#32, 0#64, vs.scratch_buf) m
            ⟨Nat.zero_le _, Nat.zero_le _, rfl,
              by simpa only [BitVec.toNat_zero, Nat.add_zero, Nat.sub_zero] using hws,
              tryLitRow0Inv_zero, hm⟩
  · rintro J ⟨wi, r0n, fticks, sb⟩ m' ⟨hwi_le, hr0n_le, hsb, hws_wi, hinv, hm'⟩ hrec
    rw [Blocks.get_here]
    apply wp_join0 (fun m'' => m'' = m')
    · intro _ m'' hm_eq
      subst hm_eq
      rw [Blocks.get_here]
      exact hk wi r0n fticks sb m'' hr0n_le hsb hinv hm'
    · intro J1 hJ1
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hr0n_lt : r0n.toNat < row0_max.toNat := hc
            have hwi_lt : wi.toNat < sz0.toNat := by assumption
            have hoff_wi : (off0 + wi).toNat = off0.toNat + wi.toNat := by
              rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
            have hstk_idx : (off0 + wi).toNat < vs.watch_stk.length := by
              rw [hoff_wi]; omega
            have hwi1 : (wi + 1#64).toNat = wi.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by have := sz0.isLt; omega)]
            have h_idx_sb : (BitVec.setWidth 64 (hdr_sz + r0n)).toNat = 4 * sc + r0n.toNat := by
              have hsum : (hdr_sz + r0n).toNat = hdr_sz.toNat + r0n.toNat := by
                rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
              rw [BitVec.toNat_setWidth, hsum, hhdr, Nat.mod_eq_of_lt (by omega)]
            have hr0n1 : (r0n + 1#32).toNat = r0n.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by have := row0_max.isLt; omega)]
            let w0 := vs.watch_stk[(off0 + wi).toNat]'hstk_idx
            have hw0_get : vs.watch_stk[off0.toNat + wi.toNat]? = some w0 := by
              rw [List.getElem?_eq_getElem (by omega)]
              congr 1; simp only [w0, hoff_wi]
            apply wp_join_state
              (α := BitVec 32 × BitVec 64 × List (BitVec 32))
              (fun (r0n', ft', _) => (r0n', ft', ()))
              (fun (r0n', _, sb') m'' =>
                r0n'.toNat ≤ row0_max.toNat ∧ sb'.length = vs.scratch_buf.length ∧
                TryLitRow0Inv F_cur h (vs.set .scratch_buf sb') f0.toNat sc r0n'.toNat ∧
                (array (t := i8) valPtr vs.values ⋆ array (t := i32) arPtr vs.arena ⋆
                  array (t := i32) stkPtr vs.watch_stk ⋆
                  array (t := i32) scrPtr sb' ⋆ R) m'')
            · rintro J2 ⟨r0n', ft', sb'⟩ m'' ⟨hr0n', hsb', hinv', hm''⟩
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact hrec (wi + 1#64, r0n', ft', sb') m''
                      (by dsimp; rw [Nat.mod_eq_of_lt (by have := sz0.isLt; omega)]; omega)
                      ⟨by rw [hwi1]; exact hwi_lt, hr0n', hsb',
                        by
                          have hnext : FactorWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat
                              vs.arena vs.watch_stk f0.toNat (off0.toNat + wi.toNat + 1)
                              (sz0.toNat - wi.toNat - 1) := by
                            by_cases hb0 : w0 &&& 2147483648#32 = 0#32
                            · exact (tryLit_rowEntry_occ hws_wi (by omega) hw0_get hb0).2.2
                            · exact (tryLit_rowEntry_bin hws_wi (by omega) hw0_get hb0).2.2
                          simpa only [hwi1, Nat.add_assoc, Nat.sub_sub] using hnext,
                        hinv', hm''⟩
            · intro J2 hJ2
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hbin : w0 &&& 2147483648#32 ≠ 0#32 := by
                      simpa [w0, hoff_wi] using hc
                    have hbin_ok := tryLit_rowEntry_bin hws_wi (by omega) hw0_get hbin
                    have hlit_lt : (w0 &&& 2147483647#32).toNat < 2 * h.cur_vars.toNat := hbin_ok.1
                    have hlit_val : (w0 &&& 2147483647#32).toNat < vs.values.length := by omega
                    apply wp_join_state1
                      (α := BitVec 32 × List (BitVec 32)) (·.1)
                      (fun (r0n', sb') m'' =>
                        r0n'.toNat ≤ row0_max.toNat ∧ sb'.length = vs.scratch_buf.length ∧
                        TryLitRow0Inv F_cur h (vs.set .scratch_buf sb') f0.toNat sc r0n'.toNat ∧
                        (array (t := i8) valPtr vs.values ⋆ array (t := i32) arPtr vs.arena ⋆
                          array (t := i32) stkPtr vs.watch_stk ⋆
                          array (t := i32) scrPtr sb' ⋆ R) m'')
                    · rintro J3 ⟨r0n', sb'⟩ m'' ⟨hr0n', hsb', hinv', hm''⟩
                      rw [Blocks.get_here]
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            dsimp only
                            exact hJ2 (r0n', fticks + 1#64, sb') m'' ⟨hr0n', hsb', hinv', hm''⟩
                    · intro J3 hJ3
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hpush := tryLitRow0Inv_push
                              (vs := vs.set .scratch_buf sb) (sc := sc) (r0n := r0n.toNat)
                              (w := w0) (by simp [ArrVals.set, hsb, hsb_len]) (by omega)
                              hinv hbin_ok.2.1
                            have hpush' : TryLitRow0Inv F_cur h
                                (vs.set .scratch_buf (sb.set (4 * sc + r0n.toNat) w0))
                                f0.toNat sc (r0n.toNat + 1) := by
                              simpa [ArrVals.set] using hpush
                            dsimp only
                            exact hJ3 (r0n + 1#32, sb.set (4 * sc + r0n.toNat) w0) _
                              ⟨by rw [hr0n1]; exact hr0n_lt,
                                by simp [hsb], by rw [hr0n1]; exact hpush',
                                by
                                  rename_i pk_sb hpk_eq _ hm''
                                  rw [hpk_eq] at hm''
                                  simpa [hhdr, w0, hoff_wi, sep_assoc] using hm''⟩
                        · ftactic =>
                            dsimp only
                            exact hJ3 (r0n, sb) m' ⟨hr0n_le, hsb, hinv, hm'⟩
                · ftactic =>
                    have hocc : w0 &&& 2147483648#32 = 0#32 := by
                      simpa [w0, hoff_wi] using hc
                    have hocc_ok := tryLit_rowEntry_occ hws_wi (by omega) hw0_get hocc
                    have href_wf := hw.arena.refs_wf w0.toNat hocc_ok.2.1
                    have hcr2_lt : w0.toNat + 2 < vs.arena.length := by omega
                    have hw0_al : w0.toNat < vs.arena.length := by omega
                    have hcsz_eq : arenaClauseSize vs.arena w0.toNat =
                        (vs.arena[w0.toNat + 2]'hcr2_lt).toNat := by
                      simp [arenaClauseSize, List.getElem?_eq_getElem hcr2_lt]
                    have hcr_bnd : w0.toNat + 3 + (vs.arena[w0.toNat + 2]'hcr2_lt).toNat ≤
                        h.arena_len.toNat := by
                      rw [← hcsz_eq]; omega
                    have hw0_add2 : (BitVec.setWidth 64 w0 + 2#64).toNat = w0.toNat + 2 := by
                      rw [BitVec.toNat_add, BitVec.toNat_setWidth]; simp; omega
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          apply wp_join_state1
                            (α := BitVec 32 × List (BitVec 32)) (·.1)
                            (fun (r0n', sb') m'' =>
                              r0n'.toNat ≤ row0_max.toNat ∧ sb'.length = vs.scratch_buf.length ∧
                              TryLitRow0Inv F_cur h (vs.set .scratch_buf sb') f0.toNat sc
                                r0n'.toNat ∧
                              (array (t := i8) valPtr vs.values ⋆ array (t := i32) arPtr vs.arena ⋆
                                array (t := i32) stkPtr vs.watch_stk ⋆
                                array (t := i32) scrPtr sb' ⋆ R) m'')
                          · rintro J3 ⟨r0n', sb'⟩ m'' ⟨hr0n', hsb', hinv', hm''⟩
                            rw [Blocks.get_here]
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  dsimp only
                                  exact hJ2 (r0n', fticks + 1#64, sb') m''
                                    ⟨hr0n', hsb', hinv', hm''⟩
                          · intro J3 hJ3
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  let cfl := vs.arena[w0.toNat]'hw0_al
                                  let csz := vs.arena[w0.toNat + 2]'hcr2_lt
                                  have hcsz_le5 : csz.toNat ≤ 5 := by
                                    simpa [csz, hw0_add2, w0, hoff_wi] using hc
                                  have hw_al' :
                                      (vs.watch_stk[off0.toNat + wi.toNat]'(by omega)).toNat <
                                        vs.arena.length := by
                                    simpa [w0, hoff_wi] using hw0_al
                                  have hfl_eq : cfl &&& (524288#32 ||| 4194304#32) = 0#32 := by
                                    have hfl0 :
                                        (vs.arena[(vs.watch_stk[off0.toNat + wi.toNat]'(by
                                          omega)).toNat]'hw_al') &&& 4718592#32 = 0#32 := by
                                      assumption
                                    simpa [cfl, w0, hoff_wi] using hfl0
                                  have hcsz_ge3 : 3 ≤ csz.toNat := by
                                    change 3 ≤ (vs.arena[w0.toNat + 2]'hcr2_lt).toNat
                                    rw [← hcsz_eq]; exact href_wf.2.1
                                  have hcr_bnd' : w0.toNat + 3 + csz.toNat ≤ vs.arena.length := by
                                    change w0.toNat + 3 + (vs.arena[w0.toNat + 2]'hcr2_lt).toNat ≤
                                      vs.arena.length
                                    omega
                                  have hgarb_cfl : cfl &&& 524288#32 = 0#32 :=
                                    tryLit_cfl_garb_false hfl_eq
                                  have hgarb_f : arenaClauseGarb vs.arena w0.toNat = false := by
                                    simp [arenaClauseGarb, arenaHdr,
                                      List.getElem?_eq_getElem hw0_al]
                                    exact hgarb_cfl
                                  have hlits_lt : ∀ k (hk : k < csz.toNat),
                                      (vs.arena[w0.toNat + 3 + k]'(by omega)).toNat <
                                        vs.values.length := by
                                    intro k hk
                                    have hk_sz : k < arenaClauseSize vs.arena w0.toNat := by
                                      simpa [csz, hcsz_eq] using hk
                                    have hmem : (vs.arena[w0.toNat + 3 + k]'(by omega)).toNat ∈
                                        arenaClauseLits vs.arena w0.toNat := by
                                      rw [arenaClauseLits]
                                      refine List.mem_map.mpr ⟨_, ?_, rfl⟩
                                      rw [List.mem_iff_getElem]
                                      refine ⟨k, ?_, ?_⟩
                                      · simp only [List.length_take, List.length_drop]; omega
                                      · simp only [List.getElem_take, List.getElem_drop]
                                    have := hw.arena.lits_lt w0.toNat hocc_ok.2.1 hgarb_f _ hmem
                                    omega
                                  refine tryLitLargeScan_wp (ar := vs.arena)
                                    (by simpa only [csz, w0, hoff_wi] using hcr_bnd')
                                    (by simpa only [csz, w0, hoff_wi] using hlits_lt)
                                    (by simpa only [sep_assoc] using hm') ?_
                                  intro j has_f0 sat hscan_post
                                  apply wp_join_state1
                                    (α := BitVec 32 × List (BitVec 32)) (·.1)
                                    (fun (r0n', sb') m'' =>
                                      r0n'.toNat ≤ row0_max.toNat ∧
                                      sb'.length = vs.scratch_buf.length ∧
                                      TryLitRow0Inv F_cur h (vs.set .scratch_buf sb')
                                        f0.toNat sc r0n'.toNat ∧
                                      (array (t := i8) valPtr vs.values ⋆
                                        array (t := i32) arPtr vs.arena ⋆
                                        array (t := i32) stkPtr vs.watch_stk ⋆
                                        array (t := i32) scrPtr sb' ⋆ R) m'')
                                  · rintro J4 ⟨r0n', sb'⟩ m'' ⟨hr0n', hsb', hinv', hm''⟩
                                    rw [Blocks.get_here]
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          exact hJ3 (r0n', sb') m'' ⟨hr0n', hsb', hinv', hm''⟩
                                  · intro J4 hJ4
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          dsimp only
                                          exact hJ4 (r0n, sb) m' ⟨hr0n_le, hsb, hinv, hm'⟩
                                      · ftactic =>
                                          have hh : has_f0 = true := by simpa using hc
                                          have hsat : sat = false := by assumption
                                          have hsf := hscan_post hsat
                                          have hf0_in := hsf.2.1 hh
                                          have hres : ∃ res,
                                              (∀ x ∈ res, x < 2 * h.cur_vars.toNat) ∧
                                              (List.map (fun x => x / 2) res).Nodup ∧
                                              FactorRowEntryOk F_cur h.cur_vars.toNat
                                                h.arena_len.toNat vs.arena f0.toNat w0 res ∧
                                              (cnfOfClauses F_cur).EntailsClause
                                                (cnfClause (f0.toNat :: res)) :=
                                            tryLit_large_entry_ok (cfl := cfl) (csz := csz)
                                              hw.arena hnod (by omega) hocc_ok.2.1
                                              hocc
                                              (by simp [csz, List.getElem?_eq_getElem hcr2_lt])
                                              (by simp [cfl, List.getElem?_eq_getElem hw0_al])
                                              hfl_eq hcsz_ge3
                                              hcsz_le5
                                              (by
                                                rcases hf0_in with ⟨k, hk, hk_eq⟩
                                                refine ⟨k,
                                                  by simpa only [csz, w0, hoff_wi] using hk,
                                                  by simp only [w0, hoff_wi, hk_eq]; rfl⟩)
                                          have hpush := tryLitRow0Inv_push
                                            (vs := vs.set .scratch_buf sb) (sc := sc)
                                            (r0n := r0n.toNat) (w := w0)
                                            (by simp [ArrVals.set, hsb, hsb_len]) (by omega)
                                            hinv hres
                                          have hpush' : TryLitRow0Inv F_cur h
                                              (vs.set .scratch_buf
                                                (sb.set (4 * sc + r0n.toNat) w0))
                                              f0.toNat sc (r0n.toNat + 1) := by
                                            simpa [ArrVals.set] using hpush
                                          dsimp only
                                          exact hJ4 (r0n + 1#32, sb.set (4 * sc + r0n.toNat) w0) _
                                            ⟨by rw [hr0n1]; exact hr0n_lt,
                                              by simp [hsb], by rw [hr0n1]; exact hpush',
                                              by
                                                rename_i pk_sb hpk_eq _ hm''
                                                rw [hpk_eq] at hm''
                                                simpa [hhdr, w0, hoff_wi, sep_assoc] using hm''⟩
                                      · ftactic =>
                                          dsimp only
                                          exact hJ4 (r0n, sb) m' ⟨hr0n_le, hsb, hinv, hm'⟩
                              · ftactic =>
                                  dsimp only; exact hJ3 (r0n, sb) m' ⟨hr0n_le, hsb, hinv, hm'⟩
                              · ftactic =>
                                  dsimp only; exact hJ3 (r0n, sb) m' ⟨hr0n_le, hsb, hinv, hm'⟩
        · ftactic => exact rfl
        · ftactic => exact rfl

public theorem tryLitClearCommit_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (hCommit : Γ.Has "kissat_factor_commit" factorCommitSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h_e : FullHdr} {vs vs_e : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {hp : BitVec 64} {sc bump : Nat} {step best_k : BitVec 32}
    (h_is_ant : h_e = h.set_ant_sz h_e.ant_sz)
    (hb_e : FactorHdrBounds h_e) (hlen_e : ArrLensOk h_e factorTryLitArrs vs_e)
    (hw_e : FactorWitnessInv F0 F_cur h_e vs_e)
    (hnod_e : ArenaVarsNodup h_e.arena_len.toNat vs_e.arena)
    (hmrk_e : MrkZero h_e vs_e) (hdm_e : h_e.dense_mode ≠ 0#64) (hlv_e : h_e.cur_level = 0#64)
    (h_ar_eq : vs_e.arena = vs.arena)
    (hsc_def : sc = factorStepsCap h_e.scratch_cap.toNat) (hstep_le : step.toNat ≤ sc)
    (h4sc_le : 4 * sc ≤ h_e.scratch_cap.toNat)
    (hcnt : TryLitCountedInv h_e vs_e step.toNat)
    (hbk : best_k = 0#32 ∨ (1 ≤ best_k.toNat ∧ best_k.toNat < step.toNat))
    (hmat : FactorBvaMatrixInv F_cur h_e vs_e step.toNat bump)
    (hlay : FactorBvaLayout h_e vs_e step.toNat)
    (hm : (Eq (h_e.At hp) ⋆ ArrSet h_e factorTryLitArrs vs_e ⋆ R) m)
    (hQ : ∀ (ok : Bool) (cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom'
        bva' asz' rsz' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      have h' := factorTryLitHdr h cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc'
        oom' bva' asz' rsz'
      FactorHdrBounds h' → ArrLensOk h' factorTryLitArrs vs' →
        (∃ F_cur', FactorWitnessInv F0 F_cur' h' vs') →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena → MrkZero h' vs' → LmZero h' vs' →
        h'.dense_mode ≠ 0#64 → h'.cur_level = 0#64 →
        h.cur_vars.toNat ≤ h'.cur_vars.toNat → h.arena_len.toNat ≤ h'.arena_len.toNat →
        (∀ r, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat →
          r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
        h.trail_end.toNat ≤ h'.trail_end.toNat →
        (ok = true → h'.cur_vars.toNat = h.cur_vars.toNat + 1 ∧
          FactorBvaCommittedOk h' vs' best_k.toNat) →
        (Eq (h'.At hp) ⋆ ArrSet h' factorTryLitArrs vs' ⋆ R) m' →
        Q (ok, ()) m') :
    wp Γ Q X (tryLitClearCommitExpr hp h_e.lit_mark h_e.scratch_buf step best_k) m := by
  have hmv_lt := hb_e.max_vars_lt
  have hsc_lt := hb_e.scratch_cap_lt
  unfold dimacsBound at hmv_lt hsc_lt
  have hlm_len : vs_e.lit_mark.length = 2 * h_e.max_vars.toNat := hlen_e .lit_mark (by decide)
  have hsb_len : vs_e.scratch_buf.length = h_e.scratch_cap.toNat :=
    hlen_e .scratch_buf (by decide)
  have h_lm_lt64 : vs_e.lit_mark.length < 2 ^ 64 := by omega
  have h_sb_lt64 : 4 * vs_e.scratch_buf.length < 2 ^ 64 := by omega
  have h_step32 : step.toNat < 2 ^ 32 := by omega
  have hm_cl : (Eq (h_e.At hp) ⋆ array (t := i8) h_e.lit_mark vs_e.lit_mark ⋆
      array (t := i32) h_e.scratch_buf vs_e.scratch_buf ⋆
      ArrSet h_e tryLitClearRest vs_e ⋆ R) m := by
    rw [tryLitArrs_split_clear] at hm
    simpa only [tryLitClearArrs, ArrSet, ArrSet.sepL, arrAtom, List.map, sep_emp, sep_assoc]
      using hm
  clear hm
  have hclear0 := tryLitClearInv_of_counted hb_e hcnt
  dsimp only [tryLitClearCommitExpr, cLet, cLd, cSt]
  apply wp_while_state1 (α := BitVec 32 × List (BitVec 8)) (·.1)
    (fun (ci, _) => step.toNat - ci.toNat)
    (fun (ci, lm) m' =>
      ci.toNat ≤ step.toNat ∧ lm.length = 2 * h_e.max_vars.toNat ∧
      TryLitClearInv h_e (vs_e.set .lit_mark lm) ci.toNat step.toNat ∧
      (Eq (h_e.At hp) ⋆ array (t := i8) h_e.lit_mark lm ⋆
        array (t := i32) h_e.scratch_buf vs_e.scratch_buf ⋆
        ArrSet h_e tryLitClearRest vs_e ⋆ R) m')
  · intro J hJ
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact hJ (0#32, vs_e.lit_mark) m ⟨Nat.zero_le _, hlm_len, hclear0, hm_cl⟩
  · rintro J ⟨ci, lm⟩ m' ⟨hci_le, hlm, hcl_inv, hm'⟩ hrec
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hci_lt : ci.toNat < step.toNat := hc
          have hci_sb : ci.toNat < vs_e.scratch_buf.length := by rw [hsb_len]; omega
          have hci1 : (ci + 1#32).toNat = ci.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
          have hlit_lt : (vs_e.scratch_buf[ci.toNat]'hci_sb).toNat < 2 * h_e.max_vars.toNat := by
            have := hcl_inv.1 ci.toNat hci_lt
            simpa [ArrVals.set, List.getElem?_eq_getElem hci_sb] using this
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i pk_lm hpk_eq _ hm''
                have hstep_inv := tryLitClearInv_step (vs := vs_e.set .lit_mark lm)
                  (by simp [ArrVals.set, hlm]) hci_lt hcl_inv
                have hstep_inv' : TryLitClearInv h_e
                    (vs_e.set .lit_mark (lm.set (vs_e.scratch_buf[ci.toNat]'hci_sb).toNat 0#8))
                    (ci.toNat + 1) step.toNat := by
                  simpa [ArrVals.set, List.getElem?_eq_getElem hci_sb] using hstep_inv
                exact hrec (ci + 1#32, lm.set (vs_e.scratch_buf[ci.toNat]'hci_sb).toNat 0#8) _
                  (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
                  ⟨by rw [hci1]; exact hci_lt, by simp [hlm], by rw [hci1]; exact hstep_inv',
                    by
                      rw [hpk_eq] at hm''
                      simpa [sep_assoc] using hm''⟩
      · ftactic =>
          have hci_eq : ci = step := BitVec.eq_of_toNat_eq (Nat.le_antisymm hci_le (by omega))
          rw [hci_eq] at hcl_inv
          let vs_clean := vs_e.set .lit_mark lm
          have hlm_clean : LmZero h_e vs_clean := tryLitClearInv_done hcl_inv
          have hlen_clean : ArrLensOk h_e factorTryLitArrs vs_clean :=
            tryLit_arrLensOk_set (by simp only [expectedArrLen]; exact hlm) hlen_e
          have hm_clean : (Eq (h_e.At hp) ⋆ ArrSet h_e factorTryLitArrs vs_clean ⋆ R) m' := by
            rw [tryLitArrs_split_clear]
            have hrest : ArrSet h_e tryLitClearRest vs_clean = ArrSet h_e tryLitClearRest vs_e :=
              ArrSet.congr_vals (fun a ha => by
                cases a <;> first | exact absurd ha (by decide) | rfl)
            rw [hrest]
            dsimp only [vs_clean, ArrVals.set]
            simpa only [tryLitClearArrs, ArrSet, ArrSet.sepL, arrAtom, List.map, sep_emp,
              sep_assoc] using hm'
          have hw_clean : FactorWitnessInv F0 F_cur h_e vs_clean :=
            tryLit_witnessInv_congr_ws hw_e hlv_e rfl rfl rfl rfl rfl rfl rfl rfl rfl
              rfl rfl rfl rfl
          have hmrk_clean : MrkZero h_e vs_clean :=
            tryLit_mrkZero_of_eq_arr rfl rfl hmrk_e
          have hbk0 : best_k = 0#32 := hc
          have h_as_hdr : h_e = factorTryLitHdr h h_e.cur_vars h_e.arena_len
              h_e.arena_garbage h_e.wlen h_e.wusable h_e.trail_end h_e.unassigned
              h_e.unflushed h_e.num_irred h_e.num_binary h_e.heap_len h_e.q_first h_e.q_last
              h_e.inconsistent h_e.oom h_e.bva_cnt h_e.ant_sz h_e.res_sz := by
            rw [h_is_ant]; exact tryLit_hdr_after_ant h h_e.ant_sz
          have h_cv_eq : h_e.cur_vars = h.cur_vars := by rw [h_is_ant]; rfl
          have h_al_eq : h_e.arena_len = h.arena_len := by rw [h_is_ant]; rfl
          have h_te_eq : h_e.trail_end = h.trail_end := by rw [h_is_ant]; rfl
          exact hQ false h_e.cur_vars h_e.arena_len h_e.arena_garbage h_e.wlen h_e.wusable
            h_e.trail_end h_e.unassigned h_e.unflushed h_e.num_irred h_e.num_binary
            h_e.heap_len h_e.q_first h_e.q_last h_e.inconsistent h_e.oom h_e.bva_cnt
            h_e.ant_sz h_e.res_sz vs_clean m'
            (h_as_hdr ▸ hb_e) (h_as_hdr ▸ hlen_clean) ⟨F_cur, h_as_hdr ▸ hw_clean⟩
            (h_as_hdr ▸ hnod_e) (h_as_hdr ▸ hmrk_clean) (h_as_hdr ▸ hlm_clean)
            (by rw [← h_as_hdr]; exact hdm_e) (by rw [← h_as_hdr]; exact hlv_e)
            (by rw [← h_as_hdr, h_cv_eq]; exact Nat.le_refl _)
            (by rw [← h_as_hdr, h_al_eq]; exact Nat.le_refl _)
            (fun r hr => by
              rw [← h_as_hdr, h_al_eq]
              simpa only [vs_clean, ArrVals.set, h_ar_eq] using hr)
            (by rw [← h_as_hdr, h_te_eq]; exact Nat.le_refl _) (fun h => Bool.noConfusion h)
            (h_as_hdr ▸ hm_clean)
      · ftactic =>
          have hbk_nz : best_k ≠ 0#32 := hc
          have hci_not_lt : ¬ci.toNat < step.toNat := by assumption
          have hci_eq : ci = step := BitVec.eq_of_toNat_eq (Nat.le_antisymm hci_le (by omega))
          rw [hci_eq] at hcl_inv
          have hbk_bnd : 1 ≤ best_k.toNat ∧ best_k.toNat < step.toNat := by
            rcases hbk with rfl | h'
            · exact absurd rfl hbk_nz
            · exact h'
          let vs_clean := vs_e.set .lit_mark lm
          have hlm_clean : LmZero h_e vs_clean := tryLitClearInv_done hcl_inv
          have hlen_clean : ArrLensOk h_e factorTryLitArrs vs_clean :=
            tryLit_arrLensOk_set (by simp only [expectedArrLen]; exact hlm) hlen_e
          have hw_clean : FactorWitnessInv F0 F_cur h_e vs_clean :=
            tryLit_witnessInv_congr_ws hw_e hlv_e rfl rfl rfl rfl rfl rfl rfl rfl rfl
              rfl rfl rfl rfl
          have hmrk_clean : MrkZero h_e vs_clean :=
            tryLit_mrkZero_of_eq_arr rfl rfl hmrk_e
          let h_c := h_e.set_res_sz (BitVec.zeroExtend 64 best_k)
          have h_cfg_c : h_e.CfgEq h_c := FullHdr.CfgEq.refl h_e
          have hb_c : FactorHdrBounds h_c := { hb_e with }
          have hlen_c : ArrLensOk h_c factorCommitArrs vs_clean :=
            tryLit_arrLensOk_mono (fun a ha => by
              cases a <;> first | exact absurd ha (by decide) | exact (by decide))
              (tryLit_arrLensOk_congr_hdr h_cfg_c hlen_clean)
          have hw_c : FactorWitnessInv F0 F_cur h_c vs_clean :=
            tryLit_witnessInv_congr_ws hw_clean hlv_e rfl rfl rfl rfl rfl rfl rfl rfl rfl
              rfl rfl rfl rfl
          have hnod_c : ArenaVarsNodup h_c.arena_len.toNat vs_clean.arena := hnod_e
          have hmrk_c : MrkZero h_c vs_clean := hmrk_clean
          have hdm_c : h_c.dense_mode ≠ 0#64 := hdm_e
          have ⟨hmat_c, hlay_c⟩ := tryLit_bvaMatrix_shrink (bk := best_k.toNat)
            hmat hlay (by omega)
          have hmat_c' : FactorBvaMatrixInv F_cur h_c vs_clean (best_k.toNat + 1) bump :=
            tryLit_bvaMatrix_congr rfl rfl rfl rfl (by simp [vs_clean, ArrVals.set]) hmat_c
          have hlay_c' : FactorBvaLayout h_c vs_clean (best_k.toNat + 1) :=
            tryLit_bvaLayout_congr rfl (by simp [vs_clean, ArrVals.set]) hlay_c
          rename_i m_c hm_c_raw
          have hm_c : (Eq (h_c.At hp) ⋆ ArrSet h_c factorCommitArrs vs_clean ⋆
              (ArrSet h_c tryLitCommitRest vs_clean ⋆ R)) m_c := by
            have hm_tmp : (Eq (h_c.At hp) ⋆ ArrSet h_c factorTryLitArrs vs_clean ⋆ R) m_c := by
              have h_arr_c : ArrSet h_c factorTryLitArrs vs_clean =
                  ArrSet h_e factorTryLitArrs vs_clean := ArrSet.congr_hdr h_cfg_c
              rw [h_arr_c, tryLitArrs_split_clear]
              have hrest : ArrSet h_e tryLitClearRest vs_clean = ArrSet h_e tryLitClearRest vs_e :=
                ArrSet.congr_vals (fun a ha => by
                  cases a <;> first | exact absurd ha (by decide) | rfl)
              rw [hrest]
              dsimp only [vs_clean, ArrVals.set]
              simpa only [tryLitClearArrs, ArrSet, ArrSet.sepL, arrAtom, List.map, sep_emp,
                sep_assoc] using hm_c_raw
            rw [tryLitArrs_split_commit h_c vs_clean] at hm_tmp
            simpa only [sep_assoc] using hm_tmp
          have hbk_cap : best_k.toNat < factorStepsCap h_c.scratch_cap.toNat := by
            change best_k.toNat < factorStepsCap h_e.scratch_cap.toNat
            omega
          have h_rs_eq : h_c.res_sz = BitVec.ofNat 64 best_k.toNat :=
            BitVec.eq_of_toNat_eq (by simp [h_c, FullHdr.set_res_sz, BitVec.toNat_setWidth,
              Nat.mod_eq_of_lt (Nat.lt_trans best_k.isLt (by decide : 2 ^ 32 < 2 ^ 64))])
          refine wp_call_of_spec _ _ (hCommit (hp, best_k, ()) m_c _ _ ⟨F0, F_cur, h_c,
            vs_clean, bump, (ArrSet h_c tryLitCommitRest vs_clean ⋆ R),
            hb_c, hlen_c, hw_c, hnod_c, hmrk_c, hdm_c, hbk_bnd.1, hbk_cap,
            hmat_c', hlay_c', h_rs_eq, hm_c, ?_⟩)
          intro ok cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva' rsz'
            vs_cm m_ret h_cm hb_cm hlen_cm hw_cm hnod_cm hmrk_cm hdm_cm hcv_cm hal_cm
            href_cm hte_cm hok_cm hm_ret
          have h_hdr_fin : h_cm = factorTryLitHdr h cv' al' ag' wl' wu' te' unass' unfl' ni' nb'
              hl' qf' ql' inc' oom' bva' h_e.ant_sz rsz' := by
            change factorCommitHdr h_c cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql'
              inc' oom' bva' rsz' = _
            rw [factorCommitHdr_to_tryLitHdr]
            dsimp only [h_c]
            rw [h_is_ant, tryLit_hdr_after_ant_res, factorTryLitHdr_comp]; rfl
          have h_cfg_cm : h_c.CfgEq h_cm := by
            change h_c.CfgEq (factorCommitHdr h_c cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl'
              qf' ql' inc' oom' bva' rsz')
            exact FullHdr.CfgEq.refl h_c
          have hlen_c_tl : ArrLensOk h_c factorTryLitArrs vs_clean :=
            tryLit_arrLensOk_congr_hdr h_cfg_c hlen_clean
          let vs' := ((vs_cm.set .lit_mark vs_clean.lit_mark).set
            .work_stk1 vs_clean.work_stk1).set .work_stk2 vs_clean.work_stk2
          have hlen' : ArrLensOk h_cm factorTryLitArrs vs' :=
            tryLit_arrLensOk_merge_commit h_cfg_cm hlen_c_tl hlen_cm
          have hlm' : LmZero h_cm vs' :=
            tryLit_lmZero_of_eq_arr rfl (by rfl) hlm_clean
          have hmrk' : MrkZero h_cm vs' :=
            tryLit_mrkZero_of_eq_arr rfl (by rfl) hmrk_cm
          have hlv_cm : h_cm.cur_level = 0#64 := by
            rcases hw_cm with ⟨_, hwf'⟩
            exact hwf'.cur_level_zero
          have hw' : ∃ F_cur', FactorWitnessInv F0 F_cur' h_cm vs' := by
            rcases hw_cm with ⟨F_cur', hwf'⟩
            exact ⟨F_cur', tryLit_witnessInv_congr_ws hwf' hlv_cm rfl rfl rfl rfl rfl rfl rfl
              rfl rfl rfl rfl rfl rfl⟩
          have hnod' : ArenaVarsNodup h_cm.arena_len.toNat vs'.arena := hnod_cm
          have hm_fin : (Eq (h_cm.At hp) ⋆ ArrSet h_cm factorTryLitArrs vs' ⋆ R) m_ret := by
            rw [tryLitArrs_split_commit]
            have hfc : ArrSet h_cm factorCommitArrs vs' = ArrSet h_cm factorCommitArrs vs_cm :=
              ArrSet.congr_vals (fun a ha => by
                cases a <;> first | exact absurd ha (by decide) | rfl)
            have hfr : ArrSet h_cm tryLitCommitRest vs' = ArrSet h_c tryLitCommitRest vs_clean := by
              rw [ArrSet.congr_hdr h_cfg_cm]
              exact ArrSet.congr_vals (fun a ha => by
                cases a <;> first | exact absurd ha (by decide) | rfl)
            rw [hfc, hfr]
            simpa only [sep_assoc] using hm_ret
          have h_cv_le : h.cur_vars.toNat ≤ h_cm.cur_vars.toNat := by
            have : h.cur_vars.toNat = h_c.cur_vars.toNat := by dsimp only [h_c]; rw [h_is_ant]; rfl
            omega
          have h_al_le : h.arena_len.toNat ≤ h_cm.arena_len.toNat := by
            have : h.arena_len.toNat = h_c.arena_len.toNat := by
              dsimp only [h_c]; rw [h_is_ant]; rfl
            omega
          have h_te_le : h.trail_end.toNat ≤ h_cm.trail_end.toNat := by
            have : h.trail_end.toNat = h_c.trail_end.toNat := by
              dsimp only [h_c]; rw [h_is_ant]; rfl
            omega
          have h_refs : ∀ r, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat →
              r ∈ arenaClauseRefs vs'.arena h_cm.arena_len.toNat := by
            intro r hr
            have hc_al : h_c.arena_len = h.arena_len := by dsimp only [h_c]; rw [h_is_ant]; rfl
            have hc_ar : vs_clean.arena = vs.arena := h_ar_eq
            have := href_cm r (by simpa [hc_al, hc_ar] using hr)
            simpa [vs', ArrVals.set] using this
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact hQ ok cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom'
                  bva' h_e.ant_sz rsz' vs' m_ret
                  (h_hdr_fin ▸ hb_cm) (h_hdr_fin ▸ hlen')
                  (by rw [← h_hdr_fin]; exact hw')
                  (h_hdr_fin ▸ hnod') (h_hdr_fin ▸ hmrk') (h_hdr_fin ▸ hlm')
                  (by rw [← h_hdr_fin]; exact hdm_cm) (by rw [← h_hdr_fin]; exact hlv_cm)
                  (by rw [← h_hdr_fin]; exact h_cv_le) (by rw [← h_hdr_fin]; exact h_al_le)
                  (fun r hr => by rw [← h_hdr_fin]; exact h_refs r hr)
                  (by rw [← h_hdr_fin]; exact h_te_le)
                  (fun hok => by
                    have ⟨hcv_eq, hcom⟩ := hok_cm hok
                    rw [← h_hdr_fin]
                    refine ⟨by
                      have hc_eq : h_c.cur_vars = h.cur_vars := by
                        dsimp only [h_c]; rw [h_is_ant]; rfl
                      simpa only [hc_eq] using hcv_eq, ?_⟩
                    exact tryLit_bvaCommittedOk_congr rfl rfl rfl rfl rfl rfl rfl hcom)
                  (h_hdr_fin ▸ hm_fin)

public theorem tryLit_split_clear_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h factorTryLitArrs vs =
      array (t := i8) h.lit_mark vs.lit_mark ⋆
      (array (t := i32) h.scratch_buf vs.scratch_buf ⋆ ArrSet h tryLitClearRest vs) := by
  rw [tryLitArrs_split_clear]
  refine Eq.trans (congrArg (· ⋆ ArrSet h tryLitClearRest vs) ?_) (sep_assoc _ _ _)
  simp only [ArrSet, ArrSet.sepL, arrAtom, List.map, sep_emp]

public theorem tryLit_split_row0_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h factorTryLitArrs vs =
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆ ArrSet h tryLitRow0Rest vs := by
  rw [tryLitArrs_split_row0]
  simp only [ArrSet, ArrSet.sepL, arrAtom, List.map, sep_emp, sep_assoc]

public abbrev tryLitBestRedExpr (elimBound : BitVec 64)
    (_step best_k step1 : BitVec 32) (best_red prod sum : BitVec 64)
    (Js_3 : Cont [i32, i64]) : Expr Val Cont [Ty.bool] :=
  cLet (OpCode.cmp CmpOp.ugt i64 Ty.bool) (Arg.var prod, Arg.var sum, ()) fun p =>
  Expr.jnz (Arg.var p.fst)
    (cLet (OpCode.sub i64) (Arg.var prod, Arg.var sum, ()) fun p =>
     Expr.group (sig := [[i32, i64]])
       (fun _ => Blocks.cons (fun p =>
         Expr.jump Js_3 (Arg.var p.fst, Arg.var p.snd.fst, ())) Blocks.nil)
       (fun Js_4 =>
         cLet (OpCode.cmp CmpOp.ugt i64 Ty.bool) (Arg.var p.fst, Arg.var elimBound, ())
           fun p_105 =>
         Expr.jnz (Arg.var p_105.fst)
           (cLet (OpCode.cmp CmpOp.ugt i64 Ty.bool) (Arg.var p.fst, Arg.var best_red, ())
              fun p_106 =>
            Expr.jnz (Arg.var p_106.fst)
              (cLet (OpCode.sub i32) (Arg.var step1, Arg.imm 1, ()) fun p_107 =>
               Expr.jump Js_4.fst (Arg.var p_107.fst, Arg.var p.fst, ()))
              (Expr.jump Js_4.fst (Arg.var best_k, Arg.var best_red, ())))
           (Expr.jump Js_4.fst (Arg.var best_k, Arg.var best_red, ()))))
    (Expr.jump Js_3 (Arg.var best_k, Arg.var best_red, ()))

public theorem tryLitBestRed_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {m : Mem 64} {elimBound best_red prod sum : BitVec 64} {step best_k : BitVec 32}
    {Js_3 : Cont [i32, i64]}
    (hstep1 : 1 ≤ step.toNat) (hlt : step.toNat < 2 ^ 32 - 1)
    (hbk : best_k = 0#32 ∨ (1 ≤ best_k.toNat ∧ best_k.toNat < step.toNat))
    (hJs3 : ∀ bk br,
      (bk = 0#32 ∨ (1 ≤ bk.toNat ∧ bk.toNat < (step + 1#32).toNat)) →
      Js_3 (bk, br, ()) m) :
    wp Γ Q X (tryLitBestRedExpr elimBound step best_k (step + 1#32) best_red prod sum Js_3) m := by
  have hstep1_eq : (step + 1#32).toNat = step.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hbk_keep : best_k = 0#32 ∨ (1 ≤ best_k.toNat ∧ best_k.toNat < (step + 1#32).toNat) := by
    rcases hbk with rfl | h1
    · exact Or.inl rfl
    · exact Or.inr ⟨h1.1, by rw [hstep1_eq]; omega⟩
  have hstep_le : (1#32 : BitVec 32) ≤ step + 1#32 := by
    rw [BitVec.le_def, hstep1_eq, show (1#32 : BitVec 32).toNat = 1 from rfl]; omega
  have hstep_sub : (step + 1#32 - 1#32).toNat = step.toNat := by
    rw [BitVec.toNat_sub_of_le hstep_le, hstep1_eq, show (1#32 : BitVec 32).toNat = 1 from rfl]
    omega
  dsimp only [tryLitBestRedExpr, cLet]
  sym =>
    fsteps_nogrp
    · ftactic =>
        apply wp_join_state (α := BitVec 32 × BitVec 64)
          (fun (bk', br') => (bk', br', ()))
          (fun (bk', _) m'' =>
            (bk' = 0#32 ∨ (1 ≤ bk'.toNat ∧ bk'.toNat < (step + 1#32).toNat)) ∧ m'' = m)
        · rintro Js_4 ⟨bk', br'⟩ m'' ⟨hbk', rfl⟩
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            · ftactic => exact hbk'
        · intro Js_4 hJs_4
          dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine hJs_4 (step + 1#32 - 1#32, _) m ⟨Or.inr ?_, rfl⟩
                rw [hstep_sub, hstep1_eq]; omega
            · ftactic => exact hJs_4 (best_k, best_red) m ⟨hbk_keep, rfl⟩
            · ftactic => exact hJs_4 (best_k, best_red) m ⟨hbk_keep, rfl⟩
    · ftactic => exact hbk_keep

end LeanQbe.T.Examples.Kissat.Proofs.Factor
