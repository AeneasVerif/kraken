/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.CompactTrail0
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc Positive-Level Guard Phase for `kissat_compact`

Decomposes `kissat_compact`'s `cur_level > 0` mapping/trail/reason validation loop into
`compactPosGuardBinExpr`, `compactPosGuardLoop3Expr`, `compactPosGuardRsnExpr`,
`compactPosGuardLoop2Expr`, `compactPosGuardExpr`, and their compositional WP proofs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std Std.Internal.Sat Std.ExtHashMap LeanQbe.T FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Src.Compact

/-! ## 1. Public Extracted ASTs -/

@[expose] public noncomputable def compactPosGuardBinExpr (old_cv ncv lvl_ptr ws1_ptr : Val i64)
    (r0_32 : Val i32) (init_ok : Val .bool) (J : Cont [.bool]) : Expr Val Cont [i64] :=
  (Expr.let_ ⟨OpCode.and i32,
     (Arg.var r0_32, Arg.imm 2147483647, ())⟩ fun p_41 =>
   Expr.let_ ⟨OpCode.lshr i32,
     (Arg.var p_41.fst, Arg.imm 1, ())⟩ fun p_42 =>
   Expr.group (sig := [[.bool]]) (fun _Js_3 =>
     Blocks.cons (fun p => Expr.jump J (Arg.var p.fst, ()))
       Blocks.nil) fun Js =>
   Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_42.fst, ())⟩ fun p_43 =>
   Expr.let_ ⟨OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
     (Arg.var p_43.fst, Arg.var old_cv, ())⟩ fun p_44 =>
   Expr.jnz (Arg.var p_44.fst) (Expr.jump Js.fst (Arg.imm false, ()))
     (Expr.let_ ⟨OpCode.zext 32 64,
        (Arg.var p_42.fst, ())⟩ fun p_45 =>
      Expr.let_ ⟨OpCode.mul i64,
        (Arg.var p_45.fst, Arg.imm 4, ())⟩ fun p_46 =>
      Expr.let_ ⟨OpCode.add i64,
        (Arg.var lvl_ptr, Arg.var p_46.fst, ())⟩ fun p_47 =>
      Expr.load i32 (Arg.var p_47.fst) fun ld =>
      Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
        (Arg.var ld, Arg.imm 0, ())⟩ fun p_48 =>
      Expr.jnz (Arg.var p_48.fst)
        (Expr.jump Js.fst (Arg.imm false, ()))
        (Expr.let_ ⟨OpCode.zext 32 64,
           (Arg.var p_42.fst, ())⟩ fun p_49 =>
         Expr.let_ ⟨OpCode.mul i64,
           (Arg.var p_49.fst, Arg.imm 4, ())⟩ fun p_50 =>
         Expr.let_ ⟨OpCode.add i64,
           (Arg.var ws1_ptr, Arg.var p_50.fst, ())⟩ fun p_51 =>
         Expr.load i32 (Arg.var p_51.fst) fun ld =>
         Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p_52 =>
         Expr.let_ ⟨OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
           (Arg.var p_52.fst, Arg.var ncv, ())⟩ fun p_53 =>
         Expr.jnz (Arg.var p_53.fst)
           (Expr.jump Js.fst (Arg.imm false, ()))
           (Expr.jump Js.fst (Arg.var init_ok, ())))))

@[expose] public noncomputable def compactPosGuardLoop3Expr
    (old_cv ncv lvl_ptr ws1_ptr ar_ptr rpos : Val i64)
    (sz32 : Val i32) (init_ok : Val .bool) (J : Cont [.bool]) : Expr Val Cont [i64] :=
  (Expr.group (sig := [[.bool, i64, i64]]) (fun Js_3 =>
     Blocks.cons (fun p =>
       Expr.let_ ⟨OpCode.zext 32 64,
         (Arg.var sz32, ())⟩ fun p_51 =>
       Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
         (Arg.var p.snd.snd.fst, Arg.var p_51.fst, ())⟩ fun p_52 =>
       Expr.jnz (Arg.var p_52.fst)
         (Expr.let_ ⟨OpCode.add i64,
            (Arg.var rpos, Arg.imm 3, ())⟩ fun p_53 =>
          Expr.let_ ⟨OpCode.add i64,
            (Arg.var p_53.fst, Arg.var p.snd.snd.fst, ())⟩ fun p_54 =>
          Expr.let_ ⟨OpCode.mul i64,
            (Arg.var p_54.fst, Arg.imm 4, ())⟩ fun p_55 =>
          Expr.let_ ⟨OpCode.add i64,
            (Arg.var ar_ptr, Arg.var p_55.fst, ())⟩ fun p_56 =>
          Expr.load i32 (Arg.var p_56.fst) fun ld_16 =>
          Expr.let_ ⟨OpCode.lshr i32,
            (Arg.var ld_16, Arg.imm 1, ())⟩ fun p_57 =>
          Expr.group (sig := [[.bool, i64]]) (fun _Js =>
            Blocks.cons (fun p_58 =>
              Expr.let_ ⟨OpCode.add i64,
                (Arg.var p.snd.snd.fst, Arg.imm 1, ())⟩ fun p =>
              Expr.jump Js_3.fst (Arg.var p_58.fst,
                Arg.var p_58.snd.fst, Arg.var p.fst, ()))
            Blocks.nil) fun Js =>
          Expr.let_ ⟨OpCode.zext 32 64,
            (Arg.var p_57.fst, ())⟩ fun p_58 =>
          Expr.let_ ⟨OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
            (Arg.var p_58.fst, Arg.var old_cv, ())⟩ fun p_59 =>
          Expr.jnz (Arg.var p_59.fst)
            (Expr.jump Js.fst (Arg.imm false,
               Arg.var p.snd.fst, ()))
            (Expr.group (sig := [[.bool, i64]]) (fun _Js_4 =>
               Blocks.cons (fun p =>
                 Expr.jump Js.fst (Arg.var p.fst,
                   Arg.var p.snd.fst, ()))
               Blocks.nil) fun Js =>
             Expr.let_ ⟨OpCode.zext 32 64,
               (Arg.var p_57.fst, ())⟩ fun p_60 =>
             Expr.let_ ⟨OpCode.mul i64,
               (Arg.var p_60.fst, Arg.imm 4, ())⟩ fun p_61 =>
             Expr.let_ ⟨OpCode.add i64,
               (Arg.var lvl_ptr, Arg.var p_61.fst, ())⟩ fun p_62 =>
             Expr.load i32 (Arg.var p_62.fst) fun ld =>
             Expr.let_ ⟨OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
               (Arg.var ld, Arg.imm 0, ())⟩ fun p_63 =>
             Expr.jnz (Arg.var p_63.fst)
               (Expr.group (sig := [[.bool]]) (fun _Js_4 =>
                  Blocks.cons (fun p_64 =>
                    Expr.let_ ⟨OpCode.add i64,
                      (Arg.var p.snd.fst, Arg.imm 1, ())⟩ fun p =>
                    Expr.jump Js.fst (Arg.var p_64.fst,
                      Arg.var p.fst, ()))
                  Blocks.nil) fun Js =>
                Expr.let_ ⟨OpCode.zext 32 64,
                  (Arg.var p_57.fst, ())⟩ fun p_64 =>
                Expr.let_ ⟨OpCode.mul i64,
                  (Arg.var p_64.fst, Arg.imm 4, ())⟩ fun p_65 =>
                Expr.let_ ⟨OpCode.add i64,
                  (Arg.var ws1_ptr, Arg.var p_65.fst, ())⟩ fun p_66 =>
                Expr.load i32 (Arg.var p_66.fst) fun ld =>
                Expr.let_ ⟨OpCode.zext 32 64,
                  (Arg.var ld, ())⟩ fun p_67 =>
                Expr.let_ ⟨OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                  (Arg.var p_67.fst, Arg.var ncv, ())⟩ fun p_68 =>
                Expr.jnz (Arg.var p_68.fst)
                  (Expr.jump Js.fst (Arg.imm false, ()))
                  (Expr.jump Js.fst (Arg.var p.fst, ())))
               (Expr.jump Js.fst (Arg.var p.fst,
                  Arg.var p.snd.fst, ()))))
         (Expr.group (sig := [[.bool]]) (fun _Js_4 =>
            Blocks.cons (fun p =>
              Expr.jump J (Arg.var p.fst, ()))
            Blocks.nil) fun Js =>
          Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
            (Arg.var p.snd.fst, Arg.imm 2, ())⟩ fun p_53 =>
          Expr.jnz (Arg.var p_53.fst)
            (Expr.jump Js.fst (Arg.imm false, ()))
            (Expr.jump Js.fst (Arg.var p.fst, ()))))
     Blocks.nil) fun Js =>
   Expr.jump Js.fst (Arg.var init_ok, Arg.imm 0, Arg.imm 0, ()))

@[expose] public noncomputable def compactPosGuardRsnExpr
    (old_cv ncv lvl_ptr ws1_ptr ar_ptr alen : Val i64)
    (r0_32 : Val i32) (init_ok : Val .bool) (J : Cont [.bool]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[.bool]]) (fun _Js_3 =>
    Blocks.cons (fun p => Expr.jump J (Arg.var p.fst, ()))
      Blocks.nil) fun Js =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
    (Arg.var r0_32, Arg.imm 4294967295, ())⟩ fun p_38 =>
  Expr.jnz (Arg.var p_38.fst)
    (Expr.group (sig := [[.bool]]) (fun _Js_3 =>
       Blocks.cons (fun p => Expr.jump Js.fst (Arg.var p.fst, ()))
         Blocks.nil) fun Js =>
     Expr.let_ ⟨OpCode.and i32,
       (Arg.var r0_32, Arg.imm 2147483648, ())⟩ fun p_39 =>
     Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
       (Arg.var p_39.fst, Arg.imm 0, ())⟩ fun p_40 =>
     Expr.jnz (Arg.var p_40.fst)
       (compactPosGuardBinExpr old_cv ncv lvl_ptr ws1_ptr r0_32 init_ok Js.fst)
       (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var r0_32, ())⟩ fun p_41 =>
        Expr.group (sig := [[.bool]]) (fun _Js_3 =>
          Blocks.cons (fun p => Expr.jump Js.fst (Arg.var p.fst, ()))
            Blocks.nil) fun Js =>
        Expr.let_ ⟨OpCode.add i64,
          (Arg.var p_41.fst, Arg.imm 3, ())⟩ fun p_42 =>
        Expr.let_ ⟨OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
          (Arg.var p_42.fst, Arg.var alen, ())⟩ fun p_43 =>
        Expr.jnz (Arg.var p_43.fst) (Expr.jump Js.fst (Arg.imm false, ()))
          (Expr.let_ ⟨OpCode.add i64,
             (Arg.var p_41.fst, Arg.imm 2, ())⟩ fun p_44 =>
           Expr.let_ ⟨OpCode.mul i64,
             (Arg.var p_44.fst, Arg.imm 4, ())⟩ fun p_45 =>
           Expr.let_ ⟨OpCode.add i64,
             (Arg.var ar_ptr, Arg.var p_45.fst, ())⟩ fun p_46 =>
           Expr.load i32 (Arg.var p_46.fst) fun ld_15 =>
           Expr.group (sig := [[.bool]]) (fun _Js_3 =>
             Blocks.cons (fun p => Expr.jump Js.fst (Arg.var p.fst, ()))
               Blocks.nil) fun Js =>
           Expr.let_ ⟨OpCode.add i64,
             (Arg.var p_41.fst, Arg.imm 3, ())⟩ fun p_47 =>
           Expr.let_ ⟨OpCode.zext 32 64,
             (Arg.var ld_15, ())⟩ fun p_48 =>
           Expr.let_ ⟨OpCode.add i64,
             (Arg.var p_47.fst, Arg.var p_48.fst, ())⟩ fun p_49 =>
           Expr.let_ ⟨OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
             (Arg.var p_49.fst, Arg.var alen, ())⟩ fun p_50 =>
           Expr.jnz (Arg.var p_50.fst)
             (Expr.jump Js.fst (Arg.imm false, ()))
             (compactPosGuardLoop3Expr old_cv ncv lvl_ptr ws1_ptr ar_ptr p_41.fst ld_15
                init_ok Js.fst))))
    (Expr.jump Js.fst (Arg.var init_ok, ()))

@[expose] public noncomputable def compactPosGuardLoop2Expr
    (old_cv ncv lvl_ptr rsn_ptr trl_ptr ws1_ptr ar_ptr tend alen : Val i64)
    (init_ok : Val .bool) (J : Cont []) : Expr Val Cont [i64] :=
  (Expr.group (sig := [[.bool, i64]]) (fun Js_2 =>
     Blocks.cons (fun p =>
       Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
         (Arg.var p.snd.fst, Arg.var tend, ())⟩ fun p_20 =>
       Expr.jnz (Arg.var p_20.fst)
         (Expr.let_ ⟨OpCode.mul i64, (Arg.var p.snd.fst, Arg.imm 4, ())⟩ fun p_21 =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var trl_ptr, Arg.var p_21.fst, ())⟩ fun p_22 =>
          Expr.load i32 (Arg.var p_22.fst) fun ld_11 =>
          Expr.let_ ⟨OpCode.lshr i32, (Arg.var ld_11, Arg.imm 1, ())⟩ fun p_23 =>
          Expr.group (sig := [[.bool]]) (fun _Js =>
            Blocks.cons (fun p_24 =>
              Expr.let_ ⟨OpCode.add i64, (Arg.var p.snd.fst, Arg.imm 1, ())⟩ fun p =>
              Expr.jump Js_2.fst (Arg.var p_24.fst, Arg.var p.fst, ()))
            Blocks.nil) fun Js =>
          Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_23.fst, ())⟩ fun p_24 =>
          Expr.let_ ⟨OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
            (Arg.var p_24.fst, Arg.var old_cv, ())⟩ fun p_25 =>
          Expr.jnz (Arg.var p_25.fst) (Expr.jump Js.fst (Arg.imm false, ()))
            (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_23.fst, ())⟩ fun p_26 =>
             Expr.let_ ⟨OpCode.mul i64, (Arg.var p_26.fst, Arg.imm 4, ())⟩ fun p_27 =>
             Expr.let_ ⟨OpCode.add i64, (Arg.var lvl_ptr, Arg.var p_27.fst, ())⟩ fun p_28 =>
             Expr.load i32 (Arg.var p_28.fst) fun ld_12 =>
             Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
               (Arg.var ld_12, Arg.imm 0, ())⟩ fun p_29 =>
             Expr.jnz (Arg.var p_29.fst) (Expr.jump Js.fst (Arg.imm false, ()))
               (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_23.fst, ())⟩ fun p_30 =>
                Expr.let_ ⟨OpCode.mul i64, (Arg.var p_30.fst, Arg.imm 4, ())⟩ fun p_31 =>
                Expr.let_ ⟨OpCode.add i64, (Arg.var ws1_ptr, Arg.var p_31.fst, ())⟩ fun p_32 =>
                Expr.load i32 (Arg.var p_32.fst) fun ld_13 =>
                Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld_13, ())⟩ fun p_33 =>
                Expr.let_ ⟨OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                  (Arg.var p_33.fst, Arg.var ncv, ())⟩ fun p_34 =>
                Expr.jnz (Arg.var p_34.fst) (Expr.jump Js.fst (Arg.imm false, ()))
                  (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_23.fst, ())⟩ fun p_35 =>
                   Expr.let_ ⟨OpCode.mul i64, (Arg.var p_35.fst, Arg.imm 4, ())⟩ fun p_36 =>
                   Expr.let_ ⟨OpCode.add i64, (Arg.var rsn_ptr, Arg.var p_36.fst, ())⟩ fun p_37 =>
                   Expr.load i32 (Arg.var p_37.fst) fun ld_14 =>
                   compactPosGuardRsnExpr old_cv ncv lvl_ptr ws1_ptr ar_ptr alen
                     ld_14 p.fst Js.fst))))
         (Expr.jnz (Arg.var p.fst) (Expr.jump J ()) (Expr.ret (Arg.imm 1, ()))))
     Blocks.nil) fun Js =>
   Expr.jump Js.fst (Arg.var init_ok, Arg.imm 0, ()))

@[expose] public noncomputable def compactPosGuardExpr (hp old_cv ncv : Val i64) (J : Cont []) :
    Expr Val Cont [i64] :=
  Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 160, ())⟩ fun p_9 =>
  Expr.load i64 (Arg.var p_9.fst) fun ld_1 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ugt i64 Ty.bool rfl, (Arg.var ld_1, Arg.imm 0, ())⟩ fun p_10 =>
  Expr.jnz (Arg.var p_10.fst)
    (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 80, ())⟩ fun p_11 =>
     Expr.load i64 (Arg.var p_11.fst) fun ld_2 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 88, ())⟩ fun p_12 =>
     Expr.load i64 (Arg.var p_12.fst) fun ld_3 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 96, ())⟩ fun p_13 =>
     Expr.load i64 (Arg.var p_13.fst) fun ld_4 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 840, ())⟩ fun p_14 =>
     Expr.load i64 (Arg.var p_14.fst) fun ld_5 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 848, ())⟩ fun p_15 =>
     Expr.load i64 (Arg.var p_15.fst) fun ld_6 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 112, ())⟩ fun p_16 =>
     Expr.load i64 (Arg.var p_16.fst) fun ld_7 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 144, ())⟩ fun p_17 =>
     Expr.load i64 (Arg.var p_17.fst) fun ld_8 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 48, ())⟩ fun p_18 =>
     Expr.load i64 (Arg.var p_18.fst) fun ld_9 =>
     Expr.group (sig := [[.bool, i64]]) (fun Js_1 =>
       Blocks.cons (fun p_19 =>
         Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 160, ())⟩ fun p =>
         Expr.load i64 (Arg.var p.fst) fun ld_10 =>
         Expr.let_ ⟨OpCode.cmp CmpOp.ule i64 Ty.bool rfl,
           (Arg.var p_19.snd.fst, Arg.var ld_10, ())⟩ fun p =>
         Expr.jnz (Arg.var p.fst)
           (Expr.let_ ⟨OpCode.mul i64, (Arg.var p_19.snd.fst, Arg.imm 4, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.add i64, (Arg.var ld_5, Arg.var p.fst, ())⟩ fun p =>
            Expr.load i32 (Arg.var p.fst) fun ld_11 =>
            Expr.let_ ⟨OpCode.lshr i32, (Arg.var ld_11, Arg.imm 1, ())⟩ fun p =>
            Expr.group (sig := [[.bool]]) (fun _Js =>
              Blocks.cons (fun p =>
                Expr.let_ ⟨OpCode.add i64, (Arg.var p_19.snd.fst, Arg.imm 1, ())⟩ fun p_20 =>
                Expr.jump Js_1.fst (Arg.var p.fst, Arg.var p_20.fst, ()))
              Blocks.nil) fun Js =>
            Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p_20 =>
            Expr.let_ ⟨OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
              (Arg.var p_20.fst, Arg.var old_cv, ())⟩ fun p_21 =>
            Expr.jnz (Arg.var p_21.fst) (Expr.jump Js.fst (Arg.imm false, ()))
              (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.add i64, (Arg.var ld_6, Arg.var p.fst, ())⟩ fun p =>
               Expr.load i32 (Arg.var p.fst) fun ld =>
               Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                 (Arg.var p.fst, Arg.var ncv, ())⟩ fun p =>
               Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm false, ()))
                 (Expr.jump Js.fst (Arg.var p_19.fst, ()))))
           (compactPosGuardLoop2Expr old_cv ncv ld_2 ld_3 ld_4 ld_6 ld_7 ld_8 ld_9
              p_19.fst J))
       Blocks.nil) fun Js =>
     Expr.jump Js.fst (Arg.imm true, Arg.imm 1, ()))
    (Expr.jump J ())

/-! ## 2. Pure Separation, Arithmetic & `FC.Head` Micro-Kit -/

private def PgHeap (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (Rest : Mem 64 → Prop) :
    Mem 64 → Prop :=
  Eq (h.At hp) ⋆ (array (t := i32) h.level vs.level ⋆ (array (t := i32) h.reason vs.reason ⋆
    (array (t := i32) h.trail vs.trail ⋆ (array (t := i32) h.frame_dec vs.frame_dec ⋆
      (array (t := i32) h.work_stk1 vs.work_stk1 ⋆ (array (t := i32) h.arena vs.arena ⋆ Rest))))))

private theorem pg_ld_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)

private theorem pg_ld_r {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hl : ∀ {m1}, Q m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  pg_ld_l (sep_comm P Q ▸ hm) hl

private theorem pg_hdr_ld {hp val : BitVec 64} {h : FullHdr} {vs : ArrVals} {Rest : Mem 64 → Prop}
    {off : Nat} {m : Mem 64} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : PgHeap hp h vs Rest m) : loadVal m i64 (hp + BitVec.ofNat 64 off) = some val :=
  pg_ld_l hm fun hh => by
    have hbl := FullHdr.toBytes_length h
    have hsp := FC.bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hs] at hsp; have hm1 : bytes hp h.toBytes _ := hh; rw [hsp] at hm1
    exact loadVal_cell64 hm1

section PgLoads
variable {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {Rest : Mem 64 → Prop} {m : Mem 64} {i : Nat}

private theorem pg_ld_lvl (hi : i < vs.level.length) (hm : PgHeap hp h vs Rest m) :
    loadVal m i32 (h.level + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.level[i]'hi) :=
  pg_ld_r hm (loadVal_array (by decide) hi)

private theorem pg_ld_rsn (hi : i < vs.reason.length) (hm : PgHeap hp h vs Rest m) :
    loadVal m i32 (h.reason + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.reason[i]'hi) :=
  pg_ld_r hm fun a => pg_ld_r a (loadVal_array (by decide) hi)

private theorem pg_ld_trl (hi : i < vs.trail.length) (hm : PgHeap hp h vs Rest m) :
    loadVal m i32 (h.trail + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.trail[i]'hi) :=
  pg_ld_r hm fun a => pg_ld_r a fun a => pg_ld_r a (loadVal_array (by decide) hi)

private theorem pg_ld_fd (hi : i < vs.frame_dec.length) (hm : PgHeap hp h vs Rest m) :
    loadVal m i32 (h.frame_dec + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.frame_dec[i]'hi) :=
  pg_ld_r hm fun a => pg_ld_r a fun a => pg_ld_r a fun a => pg_ld_r a (loadVal_array (by decide) hi)

private theorem pg_ld_ws1 (hi : i < vs.work_stk1.length) (hm : PgHeap hp h vs Rest m) :
    loadVal m i32 (h.work_stk1 + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.work_stk1[i]'hi) :=
  pg_ld_r hm fun a => pg_ld_r a fun a => pg_ld_r a fun a => pg_ld_r a fun a =>
    pg_ld_r a (loadVal_array (by decide) hi)

private theorem pg_ld_ar (hi : i < vs.arena.length) (hm : PgHeap hp h vs Rest m) :
    loadVal m i32 (h.arena + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.arena[i]'hi) :=
  pg_ld_r hm fun a => pg_ld_r a fun a => pg_ld_r a fun a => pg_ld_r a fun a => pg_ld_r a fun a =>
    pg_ld_r a (loadVal_array (by decide) hi)
end PgLoads

private theorem pg_addr4 (base idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq <| by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]

private theorem pg_zext32_toNat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem pg_ofNat64_toNat {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem pg_add64_toNat {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem pg_shr1_toNat (x : BitVec 32) :
    (x >>> ((1#32).toNat % 32)).toNat = x.toNat / 2 := by
  change (x >>> (1 : Nat)).toNat = x.toNat / 2
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]

private theorem pg_while_pure {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    {α : Type} (proj : α → Tup Val ts) (μ : α → Nat) (Inv : α → Prop)
    (hent : ∀ J : Cont ts, (∀ st, Inv st → J (proj st) m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) (st : α), Inv st →
      (∀ st', μ st' < μ st → Inv st' → J (proj st') m) →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (proj st)) m) :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  wp_loop_group (fun n xs m' => ∃ st : α, proj st = xs ∧ μ st = n ∧ Inv st ∧ m' = m)
    (fun J _ _ _ ih ⟨st, hEq, hμ, hInv, hm⟩ =>
      hm ▸ hEq ▸ hbody J st hInv fun st' hlt hInv' =>
        ih (μ st') (proj st') m (hμ ▸ hlt) ⟨st', rfl, rfl, hInv', rfl⟩)
    (fun J hJ => hent J fun st hInv => hJ (μ st) (proj st) m ⟨st, rfl, rfl, hInv, rfl⟩)

private theorem pg_ofNat_add1 (n : Nat) :
    BitVec.ofNat 64 n + (1 : BitVec 64) = BitVec.ofNat 64 (n + 1) :=
  (BitVec.ofNat_add n 1).symm

private theorem pg_getElem_eq_getD {xs : List (BitVec 32)} {i : Nat} (hi : i < xs.length)
    (d : BitVec 32) : xs[i]'hi = xs[i]?.getD d := by
  rw [List.getElem?_eq_getElem hi, Option.getD_some]

private theorem pg_range_filter_succ (p : Nat → Bool) (n : Nat) :
    ((List.range (n + 1)).filter p).length =
      ((List.range n).filter p).length + if p n then 1 else 0 := by
  rw [List.range_succ, List.filter_append, List.length_append]
  simp only [List.filter_cons, List.filter_nil]
  cases p n <;> simp

private theorem pg_lt_two_mul {a b : Nat} (h : a < b) : a < 2 * b :=
  Nat.lt_of_lt_of_le h (Nat.le_mul_of_pos_left b (by decide))

section PgHead
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}

private theorem pg_wp_hdr {hp val : BitVec 64} {h : FullHdr} {vs : ArrVals} {Rest : Mem 64 → Prop}
    {off : Nat} {k : Val i64 → Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hm : PgHeap hp h vs Rest m)
    (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .load i64 (.var p.fst) k) m :=
  head_wp_add rfl rfl <| head_wp_load rfl (pg_hdr_ld hoff hs hm) hk

private theorem pg_wp_ld32 {base idx : BitVec 64} {n : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont [i64]} (hn : idx.toNat = n)
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.mul i64, (.var idx, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.fst, ())⟩ fun p2 => .load i32 (.var p2.fst) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl (pg_addr4 base idx hn ▸ hl) hk

private theorem pg_wp_ld32_z {base : BitVec 64} {idx : BitVec 32} {n : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont [i64]} (hn : idx.toNat = n)
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p0 =>
      .let_ ⟨.mul i64, (.var p0.fst, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.fst, ())⟩ fun p2 => .load i32 (.var p2.fst) k) m :=
  head_wp_zext rfl (by decide) <| pg_wp_ld32 ((pg_zext32_toNat idx).trans hn) hl hk

private theorem pg_wp_zext_uge {x : BitVec 32} {b : BitVec 64} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : wp Γ Q X e₁ m) (hF : x.toNat < b.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var x, ())⟩ fun p0 =>
      .let_ ⟨.cmp .uge i64 .bool rfl, (.var p0.fst, .var b, ())⟩ fun pc =>
      .jnz (.var pc.fst) e₁ e₂) m :=
  head_wp_zext rfl (by decide) <| head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl (fun _ => hT)
    fun hf => hF (pg_zext32_toNat x ▸ Nat.lt_of_not_le (of_decide_eq_false hf))

private theorem pg_wp_ld32_z_uge {base b : BitVec 64} {idx : BitVec 32} {n : Nat} {v : BitVec 32}
    {e₁ e₂ : Expr Val Cont [i64]} (hn : idx.toNat = n)
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) = some v)
    (hT : wp Γ Q X e₁ m) (hF : v.toNat < b.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p0 =>
      .let_ ⟨.mul i64, (.var p0.fst, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.fst, ())⟩ fun p2 => .load i32 (.var p2.fst) fun ld =>
      .let_ ⟨.zext 32 64, (.var ld, ())⟩ fun p3 =>
      .let_ ⟨.cmp .uge i64 .bool rfl, (.var p3.fst, .var b, ())⟩ fun pc =>
      .jnz (.var pc.fst) e₁ e₂) m :=
  pg_wp_ld32_z hn hl <| pg_wp_zext_uge hT hF

private theorem pg_wp_ld32_z_eq0 {base : BitVec 64} {idx : BitVec 32} {n : Nat} {v : BitVec 32}
    {e₁ e₂ : Expr Val Cont [i64]} (hn : idx.toNat = n)
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) = some v)
    (hT : wp Γ Q X e₁ m) (hF : 0 < v.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p0 =>
      .let_ ⟨.mul i64, (.var p0.fst, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.fst, ())⟩ fun p2 => .load i32 (.var p2.fst) fun ld =>
      .let_ ⟨.cmp .eq i32 .bool rfl, (.var ld, .imm 0, ())⟩ fun pc =>
      .jnz (.var pc.fst) e₁ e₂) m :=
  pg_wp_ld32_z hn hl <| head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun _ => hT) fun hf =>
    hF (Nat.pos_of_ne_zero fun hz => beq_eq_false_iff_ne.mp hf (BitVec.eq_of_toNat_eq hz))

private theorem pg_wp_fwd_bool {J : Cont [.bool]} {P : Bool → Prop}
    {entry : Tup Cont [[.bool]] → Expr Val Cont [i64]} (hJ : ∀ b, P b → J (b, ()) m)
    (hent : ∀ J' : Cont [.bool], (∀ b, P b → J' (b, ()) m) → wp Γ Q X (entry (J', ())) m) :
    wp Γ Q X (.group (sig := [[.bool]])
      (fun _ => .cons (fun p => .jump J (.var p.fst, ())) .nil) entry) m :=
  wp_join_group (ts := [.bool]) (fun p m' => m = m' ∧ P p.fst)
    (fun _ ⟨b, ⟨⟩⟩ _ ⟨hm', hb⟩ => by
      subst hm'; rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJ b hb))
    (fun J' hJ' => hent J' fun b hb => hJ' (b, ()) m ⟨rfl, hb⟩)

private theorem pg_wp_ult64 {a b : Arg Val i64} {va vb : BitVec 64} {e₁ e₂ : Expr Val Cont [i64]}
    (ha : a.val = va) (hb : b.val = vb) (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m)
    (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ult i64 .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))

private theorem pg_wp_ugt64 {a b : Arg Val i64} {va vb : BitVec 64} {e₁ e₂ : Expr Val Cont [i64]}
    (ha : a.val = va) (hb : b.val = vb) (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m)
    (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ugt i64 .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))

private theorem pg_wp_ule64 {a b : Arg Val i64} {va vb : BitVec 64} {e₁ e₂ : Expr Val Cont [i64]}
    (ha : a.val = va) (hb : b.val = vb) (hT : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m)
    (hF : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ule i64 .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ule ha hb <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.lt_of_not_le (of_decide_eq_false h)))
end PgHead

/-! ## 3. Guard Predicates & Compositional WP Proofs -/

private def PosTrailEntryOkRaw (old_cv alen : Nat) (ncv : BitVec 64)
    (lvlL rsnL trlL ws1L arL : List (BitVec 32)) (i : Nat) : Prop :=
  let v := (trlL[i]?.getD 0#32).toNat / 2
  v < old_cv ∧ 0 < (lvlL[v]?.getD 0#32).toNat ∧
  (ws1L[v]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat ∧
  let r0 := rsnL[v]?.getD 0xFFFFFFFF#32
  r0 = 0xFFFFFFFF#32 ∨
  ((r0 &&& 0x80000000#32) ≠ 0#32 ∧
    let ov2 := (r0 &&& 0x7FFFFFFF#32).toNat / 2
    ov2 < old_cv ∧ 0 < (lvlL[ov2]?.getD 0#32).toNat ∧
    (ws1L[ov2]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat) ∨
  ((r0 &&& 0x80000000#32) = 0#32 ∧
    r0.toNat + 3 ≤ alen ∧
    let sz := (arL[r0.toNat + 2]?.getD 0#32).toNat
    r0.toNat + 3 + sz ≤ alen ∧
    (∀ j < sz,
      let qv := (arL[r0.toNat + 3 + j]?.getD 0#32).toNat / 2
      qv < old_cv ∧
      (0 < (lvlL[qv]?.getD 0#32).toNat →
        (ws1L[qv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)) ∧
    2 ≤ ((List.range sz).filter fun j =>
      0 < (lvlL[(arL[r0.toNat + 3 + j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat).length)

private theorem compact_pos_guard_bin_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp ncv : BitVec 64} {h : FullHdr} {vs : ArrVals} {Rest : Mem 64 → Prop} {m : Mem 64}
    {r0 : BitVec 32} {init_ok : Bool} {J : Cont [.bool]} {P : Bool → Prop}
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hlvl : vs.level.length = h.max_vars.toNat) (hws1 : vs.work_stk1.length = 2 * h.max_vars.toNat)
    (hm : PgHeap hp h vs Rest m) (hfail : P false)
    (hok : (init_ok = true →
      let ov2 := (r0 &&& 0x7FFFFFFF#32).toNat / 2
      ov2 < h.cur_vars.toNat ∧ 0 < (vs.level[ov2]?.getD 0#32).toNat ∧
      (vs.work_stk1[ov2]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat) → P init_ok)
    (hJ : ∀ b, P b → J (b, ()) m) :
    wp Γ Q X (compactPosGuardBinExpr h.cur_vars ncv h.level h.work_stk1 r0 init_ok J) m := by
  unfold compactPosGuardBinExpr
  refine head_wp_and rfl rfl <| head_wp_lshr rfl rfl <| pg_wp_fwd_bool hJ fun _ hJ' =>
    pg_wp_zext_uge (head_wp_jump rfl rfl (hJ' false hfail)) fun hov_raw => ?_
  have hov_eq : ((r0 &&& 0x7FFFFFFF#32) >>> ((1#32).toNat % 32)).toNat =
      (r0 &&& 0x7FFFFFFF#32).toNat / 2 := pg_shr1_toNat _
  have hov_lt : (r0 &&& 0x7FFFFFFF#32).toNat / 2 < h.cur_vars.toNat := hov_eq ▸ hov_raw
  have hov_mv : (r0 &&& 0x7FFFFFFF#32).toNat / 2 < h.max_vars.toNat :=
    Nat.lt_of_lt_of_le hov_lt hcv_le
  have hov_lvl : (r0 &&& 0x7FFFFFFF#32).toNat / 2 < vs.level.length := hlvl.symm ▸ hov_mv
  have hov_ws1 : (r0 &&& 0x7FFFFFFF#32).toNat / 2 < vs.work_stk1.length :=
    hws1.symm ▸ pg_lt_two_mul hov_mv
  refine pg_wp_ld32_z_eq0 hov_eq (pg_ld_lvl hov_lvl hm)
    (head_wp_jump rfl rfl (hJ' false hfail)) fun hlvl_pos =>
    pg_wp_ld32_z_uge hov_eq (pg_ld_ws1 hov_ws1 hm)
      (head_wp_jump rfl rfl (hJ' false hfail)) fun hws_lt =>
    head_wp_jump rfl rfl <| hJ' init_ok <| hok fun _ =>
      ⟨hov_lt, pg_getElem_eq_getD hov_lvl 0#32 ▸ hlvl_pos,
        pg_getElem_eq_getD hov_ws1 0xFFFFFFFF#32 ▸ hws_lt⟩

private theorem compact_pos_guard_loop3_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp ncv : BitVec 64} {h : FullHdr} {vs : ArrVals} {Rest : Mem 64 → Prop} {m : Mem 64}
    {r0 sz32 : BitVec 32} {init_ok : Bool} {J : Cont [.bool]} {P : Bool → Prop}
    (hac : h.arena_cap.toNat < 2 * 2 ^ 28) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (hlvl : vs.level.length = h.max_vars.toNat) (hws1 : vs.work_stk1.length = 2 * h.max_vars.toNat)
    (har : vs.arena.length = h.arena_cap.toNat)
    (hsz_eq : sz32 = vs.arena[r0.toNat + 2]?.getD 0#32)
    (hsz_le : r0.toNat + 3 + sz32.toNat ≤ h.arena_len.toNat)
    (hm : PgHeap hp h vs Rest m) (hfail : P false)
    (hok : (init_ok = true →
      let sz := (vs.arena[r0.toNat + 2]?.getD 0#32).toNat
      (∀ j < sz,
        let qv := (vs.arena[r0.toNat + 3 + j]?.getD 0#32).toNat / 2
        qv < h.cur_vars.toNat ∧
        (0 < (vs.level[qv]?.getD 0#32).toNat →
          (vs.work_stk1[qv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)) ∧
      2 ≤ ((List.range sz).filter fun j => 0 <
        (vs.level[(vs.arena[r0.toNat + 3 + j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat).length) →
      P init_ok)
    (hJ : ∀ b, P b → J (b, ()) m) :
    wp Γ Q X (compactPosGuardLoop3Expr h.cur_vars ncv h.level h.work_stk1 h.arena
      (BitVec.setWidth 64 r0) sz32 init_ok J) m := by
  let posCnt : Nat → Nat := fun j =>
    ((List.range j).filter fun k =>
      0 < (vs.level[(vs.arena[r0.toNat + 3 + k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat).length
  have hsz64 : sz32.toNat < 2 ^ 64 := Nat.lt_trans sz32.isLt (by decide)
  have hr0_3_n : (r0.setWidth 64 + 3#64).toNat = r0.toNat + 3 := by
    rw [pg_add64_toNat (pg_zext32_toNat r0 ▸
      Nat.lt_trans (Nat.add_lt_add_right r0.isLt 3) (by decide)), pg_zext32_toNat]; rfl
  unfold compactPosGuardLoop3Expr
  refine pg_while_pure (ts := [.bool, i64, i64]) (α := Bool × Nat × Nat)
    (fun st => (st.1, BitVec.ofNat 64 st.2.1, BitVec.ofNat 64 st.2.2, ()))
    (fun st => sz32.toNat - st.2.2)
    (fun st => st.2.1 ≤ st.2.2 ∧ st.2.2 ≤ sz32.toNat ∧ (st.1 = true → init_ok = true ∧
      st.2.1 = posCnt st.2.2 ∧ ∀ k < st.2.2,
        let qv := (vs.arena[r0.toNat + 3 + k]?.getD 0#32).toNat / 2
        qv < h.cur_vars.toNat ∧ (0 < (vs.level[qv]?.getD 0#32).toNat →
          (vs.work_stk1[qv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat))) ?_ ?_
  · intro _ hJ3
    exact head_wp_jump rfl rfl <| hJ3 (init_ok, 0, 0)
      ⟨Nat.zero_le _, Nat.zero_le _, fun h0 => ⟨h0, rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩⟩
  · intro _ ⟨ok_in, pc, j⟩ ⟨hpc_le, hj_le, hinv⟩ ih
    rw [Blocks.get_here]; dsimp only at hpc_le hj_le hinv ⊢
    have hj64 : j < 2 ^ 64 := Nat.lt_of_le_of_lt hj_le hsz64
    have hpc64 : pc < 2 ^ 64 := Nat.lt_of_le_of_lt hpc_le hj64
    have hj_n : (BitVec.ofNat 64 j).toNat = j := pg_ofNat64_toNat hj64
    have hpc_n : (BitVec.ofNat 64 pc).toNat = pc := pg_ofNat64_toNat hpc64
    refine head_wp_zext rfl (by decide) <| pg_wp_ult64 (va := BitVec.ofNat 64 j)
      (vb := sz32.setWidth 64) rfl rfl ?_ ?_
    · intro hj_bv
      have hj_lt : j < sz32.toNat := by rwa [hj_n, pg_zext32_toNat] at hj_bv
      have har_lt : r0.toNat + 3 + j < vs.arena.length :=
        har.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj_lt _) (Nat.le_trans hsz_le hal_le)
      have hidx_n : (r0.setWidth 64 + 3#64 + BitVec.ofNat 64 j).toNat = r0.toNat + 3 + j := by
        rw [pg_add64_toNat, hr0_3_n, hj_n]
        rw [hr0_3_n, hj_n]
        exact Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj_lt _)
          (Nat.le_trans hsz_le (Nat.le_trans hal_le (Nat.le_of_lt hac)))) (by decide)
      let lit := vs.arena[r0.toNat + 3 + j]'har_lt
      have hlit_d : lit = vs.arena[r0.toNat + 3 + j]?.getD 0#32 := pg_getElem_eq_getD har_lt 0#32
      let qv := (vs.arena[r0.toNat + 3 + j]?.getD 0#32).toNat / 2
      have hqv_eq : (lit >>> ((1#32).toNat % 32)).toNat = qv := by
        rw [pg_shr1_toNat, hlit_d]
      have hstep_inv : ∀ (ok' : Bool) (pc' : BitVec 64), pc'.toNat ≤ j + 1 →
          (ok' = true → ok_in = true ∧
            pc'.toNat = pc + (if 0 < (vs.level[qv]?.getD 0#32).toNat then 1 else 0) ∧
            qv < h.cur_vars.toNat ∧
            (0 < (vs.level[qv]?.getD 0#32).toNat →
              (vs.work_stk1[qv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)) →
          (ok', pc', BitVec.ofNat 64 (j + 1), ()) =
            (ok', BitVec.ofNat 64 pc'.toNat, BitVec.ofNat 64 (j + 1), ()) ∧
          pc'.toNat ≤ j + 1 ∧ j + 1 ≤ sz32.toNat ∧
          (ok' = true → init_ok = true ∧ pc'.toNat = posCnt (j + 1) ∧
            ∀ k < j + 1, let qk := (vs.arena[r0.toNat + 3 + k]?.getD 0#32).toNat / 2
              qk < h.cur_vars.toNat ∧ (0 < (vs.level[qk]?.getD 0#32).toNat →
                (vs.work_stk1[qk]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)) :=
        fun ok' pc' hle hs => by
        refine ⟨by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq], hle, hj_lt, fun hok' => ?_⟩
        obtain ⟨hok_in, hpc', hqv_lt, hws_lt⟩ := hs hok'
        obtain ⟨hinit, hcnt, hall⟩ := hinv hok_in
        refine ⟨hinit, ?_, fun k hk => ?_⟩
        · dsimp only [posCnt]; rw [hpc', hcnt]; dsimp only [posCnt]; rw [pg_range_filter_succ]
          by_cases hl : 0 < (vs.level[qv]?.getD 0#32).toNat <;> simp [qv, hl]
        · by_cases hkj : k = j
          · subst hkj; exact ⟨hqv_lt, hws_lt⟩
          · exact hall k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkj)
      refine head_wp_add rfl rfl <| head_wp_add rfl rfl <|
        pg_wp_ld32 hidx_n (pg_ld_ar har_lt hm) <| head_wp_lshr rfl rfl <|
        wp_join_group (ts := [.bool, i64])
          (fun p1 m' => m = m' ∧ p1.2.1.toNat ≤ j + 1 ∧ (p1.1 = true → ok_in = true ∧
            p1.2.1.toNat = pc + (if 0 < (vs.level[qv]?.getD 0#32).toNat then 1 else 0) ∧
            qv < h.cur_vars.toNat ∧ (0 < (vs.level[qv]?.getD 0#32).toNat →
              (vs.work_stk1[qv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)))
          (fun _ ⟨ok', pc', ⟨⟩⟩ _ ⟨hm', hle, hs⟩ => by
            subst hm'; rw [Blocks.get_here]
            obtain ⟨heq, hi⟩ := hstep_inv ok' pc' hle hs
            refine head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
            dsimp only [Arg.val, vals]; rw [pg_ofNat_add1, heq]
            exact ih (ok', pc'.toNat, j + 1) (Nat.sub_lt_sub_left hj_lt (Nat.lt_succ_self j)) hi)
          fun _ hJa => pg_wp_zext_uge
            (head_wp_jump rfl rfl <| hJa (false, BitVec.ofNat 64 pc, ()) m
              ⟨rfl, hpc_n.symm ▸ Nat.le_succ_of_le hpc_le, fun hf => by cases hf⟩) fun hqv_raw => ?_
      have hqv_lt : qv < h.cur_vars.toNat := hqv_eq ▸ hqv_raw
      have hqv_mv : qv < h.max_vars.toNat := Nat.lt_of_lt_of_le hqv_lt hcv_le
      have hqv_lvl : qv < vs.level.length := hlvl.symm ▸ hqv_mv
      have hqv_ws1 : qv < vs.work_stk1.length := hws1.symm ▸ pg_lt_two_mul hqv_mv
      refine wp_join_group (ts := [.bool, i64])
        (fun p1 m' => m = m' ∧ p1.2.1.toNat ≤ j + 1 ∧ (p1.1 = true → ok_in = true ∧
          p1.2.1.toNat = pc + (if 0 < (vs.level[qv]?.getD 0#32).toNat then 1 else 0) ∧
          (0 < (vs.level[qv]?.getD 0#32).toNat →
            (vs.work_stk1[qv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)))
        (fun _ ⟨ok', pc', ⟨⟩⟩ _ ⟨hm', hle, hs⟩ => by
          subst hm'; rw [Blocks.get_here]
          exact head_wp_jump rfl rfl <| hJa (ok', pc', ()) m
            ⟨rfl, hle, fun h1 => let ⟨a, b, c⟩ := hs h1; ⟨a, b, hqv_lt, c⟩⟩)
        fun _ hJb => pg_wp_ld32_z hqv_eq (pg_ld_lvl hqv_lvl hm) <|
          head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl ?_ ?_
      · intro hgt_b
        have hlvl_pos : 0 < (vs.level[qv]?.getD 0#32).toNat :=
          pg_getElem_eq_getD hqv_lvl 0#32 ▸ of_decide_eq_true hgt_b
        have hpc1_n : (BitVec.ofNat 64 pc + (1 : BitVec 64)).toNat = pc + 1 := by
          rw [pg_ofNat_add1, pg_ofNat64_toNat
            (Nat.lt_of_le_of_lt (Nat.succ_le_succ hpc_le) (Nat.lt_of_le_of_lt hj_lt hsz64))]
        refine wp_join_group (ts := [.bool])
          (fun p2 m' => m = m' ∧ (p2.1 = true → ok_in = true ∧
            (vs.work_stk1[qv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat))
          (fun _ ⟨ok', ⟨⟩⟩ _ ⟨hm', hs⟩ => by
            subst hm'; rw [Blocks.get_here]
            exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
              hJb (ok', BitVec.ofNat 64 pc + (1 : BitVec 64), ()) m
                ⟨rfl, hpc1_n.symm ▸ Nat.succ_le_succ hpc_le, fun h1 =>
                  let ⟨a, b⟩ := hs h1
                  ⟨a, by rw [hpc1_n]; simp only [hlvl_pos, ↓reduceIte], fun _ => b⟩⟩)
          fun _ hJc => pg_wp_ld32_z_uge hqv_eq (pg_ld_ws1 hqv_ws1 hm)
            (head_wp_jump rfl rfl <| hJc (false, ()) m ⟨rfl, fun hf => by cases hf⟩)
            fun hws_lt => head_wp_jump rfl rfl <| hJc (ok_in, ()) m
              ⟨rfl, fun h1 => ⟨h1, pg_getElem_eq_getD hqv_ws1 0xFFFFFFFF#32 ▸ hws_lt⟩⟩
      · intro hng_b
        have hlvl_z : ¬ 0 < (vs.level[qv]?.getD 0#32).toNat :=
          pg_getElem_eq_getD hqv_lvl 0#32 ▸ of_decide_eq_false hng_b
        exact head_wp_jump rfl rfl <| hJb (ok_in, BitVec.ofNat 64 pc, ()) m
          ⟨rfl, hpc_n.symm ▸ Nat.le_succ_of_le hpc_le, fun h1 =>
            ⟨h1, by rw [hpc_n]; simp only [hlvl_z, ↓reduceIte, Nat.add_zero],
              fun hp => absurd hp hlvl_z⟩⟩
    · intro hj_ge_bv
      have hj_eq : j = sz32.toNat :=
        Nat.le_antisymm hj_le (by rwa [hj_n, pg_zext32_toNat] at hj_ge_bv)
      refine pg_wp_fwd_bool hJ fun _ hJ' => pg_wp_ult64 (va := BitVec.ofNat 64 pc) (vb := 2#64)
        rfl rfl (fun _ => head_wp_jump rfl rfl (hJ' false hfail)) fun hpc_ge_bv => ?_
      have hpc_ge : 2 ≤ pc := by rwa [hpc_n] at hpc_ge_bv
      cases ok_in
      · exact head_wp_jump rfl rfl (hJ' false hfail)
      · obtain ⟨hinit, hcnt, hall⟩ := hinv rfl
        exact head_wp_jump rfl rfl <| hJ' true <| hinit ▸ hok fun _ =>
          ⟨fun k hk => hall k (hj_eq.symm ▸ hsz_eq ▸ hk),
            by dsimp only [posCnt] at hcnt; rw [← hsz_eq, ← hj_eq, ← hcnt]; exact hpc_ge⟩

private theorem compact_pos_guard_rsn_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp ncv : BitVec 64} {h : FullHdr} {vs : ArrVals} {Rest : Mem 64 → Prop} {m : Mem 64}
    {r0 : BitVec 32} {init_ok : Bool} {J : Cont [.bool]} {P : Bool → Prop}
    (hac : h.arena_cap.toNat < 2 * 2 ^ 28) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (hlvl : vs.level.length = h.max_vars.toNat) (hws1 : vs.work_stk1.length = 2 * h.max_vars.toNat)
    (har : vs.arena.length = h.arena_cap.toNat) (hm : PgHeap hp h vs Rest m) (hfail : P false)
    (hok : (init_ok = true →
      r0 = 0xFFFFFFFF#32 ∨
      ((r0 &&& 0x80000000#32) ≠ 0#32 ∧
        let ov2 := (r0 &&& 0x7FFFFFFF#32).toNat / 2
        ov2 < h.cur_vars.toNat ∧ 0 < (vs.level[ov2]?.getD 0#32).toNat ∧
        (vs.work_stk1[ov2]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat) ∨
      ((r0 &&& 0x80000000#32) = 0#32 ∧
        r0.toNat + 3 ≤ h.arena_len.toNat ∧
        let sz := (vs.arena[r0.toNat + 2]?.getD 0#32).toNat
        r0.toNat + 3 + sz ≤ h.arena_len.toNat ∧
        (∀ j < sz,
          let qv := (vs.arena[r0.toNat + 3 + j]?.getD 0#32).toNat / 2
          qv < h.cur_vars.toNat ∧
          (0 < (vs.level[qv]?.getD 0#32).toNat →
            (vs.work_stk1[qv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)) ∧
        2 ≤ ((List.range sz).filter fun j => 0 <
          (vs.level[(vs.arena[r0.toNat + 3 + j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat).length)) →
      P init_ok)
    (hJ : ∀ b, P b → J (b, ()) m) :
    wp Γ Q X (compactPosGuardRsnExpr h.cur_vars ncv h.level h.work_stk1 h.arena h.arena_len
      r0 init_ok J) m := by
  unfold compactPosGuardRsnExpr
  refine pg_wp_fwd_bool hJ fun _ hJ1 => head_wp_cmp_ne (va := r0) (vb := 0xFFFFFFFF#32) rfl rfl <|
    head_wp_jnz rfl ?_ fun hff =>
      head_wp_jump rfl rfl <| hJ1 init_ok <| hok fun _ => Or.inl (bne_eq_false_iff_eq.mp hff)
  intro _
  refine pg_wp_fwd_bool hJ1 fun _ hJ2 => head_wp_and (va := r0) (vb := 0x80000000#32) rfl rfl <|
    head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl ?_ ?_
  · intro hbin_b
    exact compact_pos_guard_bin_wp hcv_le hlvl hws1 hm hfail
      (fun h1 => hok fun hinit => Or.inr (Or.inl ⟨bne_iff_ne.mp hbin_b, h1 hinit⟩)) hJ2
  · intro hlg_b
    have hlg : (r0 &&& 0x80000000#32) = 0#32 := bne_eq_false_iff_eq.mp hlg_b
    have hr0_3_n : (r0.setWidth 64 + 3#64).toNat = r0.toNat + 3 := by
      rw [pg_add64_toNat (pg_zext32_toNat r0 ▸
        Nat.lt_trans (Nat.add_lt_add_right r0.isLt 3) (by decide)), pg_zext32_toNat]; rfl
    have hr0_2_n : (r0.setWidth 64 + 2#64).toNat = r0.toNat + 2 := by
      rw [pg_add64_toNat (pg_zext32_toNat r0 ▸
        Nat.lt_trans (Nat.add_lt_add_right r0.isLt 2) (by decide)), pg_zext32_toNat]; rfl
    refine head_wp_zext rfl (by decide) <| pg_wp_fwd_bool hJ2 fun _ hJ3 =>
      head_wp_add rfl rfl <| pg_wp_ugt64 rfl rfl
        (fun _ => head_wp_jump rfl rfl (hJ3 false hfail)) fun hr0_3_bv => ?_
    have hr0_3 : r0.toNat + 3 ≤ h.arena_len.toNat := hr0_3_n ▸ hr0_3_bv
    have har2_lt : r0.toNat + 2 < vs.arena.length :=
      har.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _)
        (Nat.le_trans hr0_3 hal_le)
    let sz32 := vs.arena[r0.toNat + 2]'har2_lt
    have hsz_d : sz32 = vs.arena[r0.toNat + 2]?.getD 0#32 := pg_getElem_eq_getD har2_lt 0#32
    have hsz_add_n :
        (r0.setWidth 64 + 3#64 + sz32.setWidth 64).toNat = r0.toNat + 3 + sz32.toNat := by
      rw [pg_add64_toNat, hr0_3_n, pg_zext32_toNat]
      rw [hr0_3_n, pg_zext32_toNat]
      exact Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right r0.isLt 3) sz32.isLt) (by decide)
    refine head_wp_add rfl rfl <| pg_wp_ld32 hr0_2_n (pg_ld_ar har2_lt hm) <|
      pg_wp_fwd_bool hJ3 fun _ hJ4 => head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
      head_wp_add rfl rfl <| pg_wp_ugt64 rfl rfl
        (fun _ => head_wp_jump rfl rfl (hJ4 false hfail)) fun hsz_bv => ?_
    have hsz_le : r0.toNat + 3 + sz32.toNat ≤ h.arena_len.toNat := hsz_add_n ▸ hsz_bv
    exact compact_pos_guard_loop3_wp hac hcv_le hal_le hlvl hws1 har hsz_d hsz_le hm hfail
      (fun h1 => hok fun hinit => Or.inr (Or.inr ⟨hlg, hr0_3, hsz_d ▸ hsz_le, h1 hinit⟩)) hJ4

private theorem compact_pos_guard_loop2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp ncv : BitVec 64} {h : FullHdr} {vs : ArrVals} {Rest : Mem 64 → Prop} {m : Mem 64}
    {init_ok : Bool} {J : Cont []}
    (hmx : h.max_vars.toNat < 2 * 2 ^ 28) (hac : h.arena_cap.toNat < 2 * 2 ^ 28)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat) (hte_le : h.trail_end.toNat ≤ h.max_vars.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (hlvl : vs.level.length = h.max_vars.toNat) (hrsn : vs.reason.length = h.max_vars.toNat)
    (htrl : vs.trail.length = h.max_vars.toNat) (hws1 : vs.work_stk1.length = 2 * h.max_vars.toNat)
    (har : vs.arena.length = h.arena_cap.toNat) (hm : PgHeap hp h vs Rest m)
    (hJs : (init_ok = true ∧ ∀ i < h.trail_end.toNat,
      PosTrailEntryOkRaw h.cur_vars.toNat h.arena_len.toNat ncv
        vs.level vs.reason vs.trail vs.work_stk1 vs.arena i) → J () m)
    (hret1 : Q (1#64, ()) m) :
    wp Γ Q X (compactPosGuardLoop2Expr h.cur_vars ncv h.level h.reason h.trail h.work_stk1
      h.arena h.trail_end h.arena_len init_ok J) m := by
  have hte64 : h.trail_end.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hte_le hmx) (by decide)
  unfold compactPosGuardLoop2Expr
  refine pg_while_pure (ts := [.bool, i64]) (α := Bool × Nat)
    (fun st => (st.1, BitVec.ofNat 64 st.2, ())) (fun st => h.trail_end.toNat - st.2)
    (fun st => st.2 ≤ h.trail_end.toNat ∧ (st.1 = true → init_ok = true ∧ ∀ i < st.2,
      PosTrailEntryOkRaw h.cur_vars.toNat h.arena_len.toNat ncv
        vs.level vs.reason vs.trail vs.work_stk1 vs.arena i)) ?_ ?_
  · intro _ hJ2
    exact head_wp_jump rfl rfl <| hJ2 (init_ok, 0)
      ⟨Nat.zero_le _, fun h0 => ⟨h0, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩⟩
  · intro _ ⟨ok_in, ti⟩ ⟨hti_le, hinv⟩ ih
    rw [Blocks.get_here]; dsimp only
    have hti64 : ti < 2 ^ 64 := Nat.lt_of_le_of_lt hti_le hte64
    have hti_n : (BitVec.ofNat 64 ti).toNat = ti := pg_ofNat64_toNat hti64
    refine pg_wp_ult64 (va := BitVec.ofNat 64 ti) (vb := h.trail_end) rfl rfl ?_ ?_
    · intro hti_bv
      have hti_lt : ti < h.trail_end.toNat := hti_n ▸ hti_bv
      have hti_trl : ti < vs.trail.length := htrl.symm ▸ Nat.lt_of_lt_of_le hti_lt hte_le
      let lit := vs.trail[ti]'hti_trl
      have hlit_d : lit = vs.trail[ti]?.getD 0#32 := pg_getElem_eq_getD hti_trl 0#32
      let v := (vs.trail[ti]?.getD 0#32).toNat / 2
      have hv_eq : (lit >>> ((1#32).toNat % 32)).toNat = v := by rw [pg_shr1_toNat, hlit_d]
      refine pg_wp_ld32 hti_n (pg_ld_trl hti_trl hm) <| head_wp_lshr rfl rfl <|
        wp_join_group (ts := [.bool])
          (fun p1 m' => m = m' ∧ (p1.1 = true → ok_in = true ∧
            PosTrailEntryOkRaw h.cur_vars.toNat h.arena_len.toNat ncv
              vs.level vs.reason vs.trail vs.work_stk1 vs.arena ti))
          (fun _ ⟨ok', ⟨⟩⟩ _ ⟨hm', hstep⟩ => by
            subst hm'; rw [Blocks.get_here]
            refine head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
            dsimp only [Arg.val, vals]; rw [pg_ofNat_add1]
            refine ih (ok', ti + 1) (Nat.sub_lt_sub_left hti_lt (Nat.lt_succ_self ti))
              ⟨hti_lt, fun h1 => ?_⟩
            obtain ⟨hok_in, hcur⟩ := hstep h1
            refine ⟨(hinv hok_in).1, fun k hk => ?_⟩
            by_cases hkt : k = ti
            · subst hkt; exact hcur
            · exact (hinv hok_in).2 k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkt))
          fun _ hJt => pg_wp_zext_uge
            (head_wp_jump rfl rfl <| hJt (false, ()) m ⟨rfl, fun hf => by cases hf⟩)
            fun hv_raw => ?_
      have hv_lt : v < h.cur_vars.toNat := hv_eq ▸ hv_raw
      have hv_mv : v < h.max_vars.toNat := Nat.lt_of_lt_of_le hv_lt hcv_le
      have hv_lvl : v < vs.level.length := hlvl.symm ▸ hv_mv
      have hv_ws1 : v < vs.work_stk1.length := hws1.symm ▸ pg_lt_two_mul hv_mv
      have hv_rsn : v < vs.reason.length := hrsn.symm ▸ hv_mv
      refine pg_wp_ld32_z_eq0 hv_eq (pg_ld_lvl hv_lvl hm)
        (head_wp_jump rfl rfl <| hJt (false, ()) m ⟨rfl, fun hf => by cases hf⟩) fun hlvl_pos =>
        pg_wp_ld32_z_uge hv_eq (pg_ld_ws1 hv_ws1 hm)
          (head_wp_jump rfl rfl <| hJt (false, ()) m ⟨rfl, fun hf => by cases hf⟩) fun hws_lt =>
        pg_wp_ld32_z hv_eq (pg_ld_rsn hv_rsn hm) ?_
      rw [pg_getElem_eq_getD hv_rsn 0xFFFFFFFF#32]
      exact compact_pos_guard_rsn_wp hac hcv_le hal_le hlvl hws1 har hm (fun hf => by cases hf)
        (fun hrsn_ok hok => ⟨hok, hv_lt, pg_getElem_eq_getD hv_lvl 0#32 ▸ hlvl_pos,
          pg_getElem_eq_getD hv_ws1 0xFFFFFFFF#32 ▸ hws_lt, hrsn_ok hok⟩)
        fun b hb => hJt (b, ()) m ⟨rfl, hb⟩
    · intro hti_ge_bv
      have hti_eq : ti = h.trail_end.toNat := Nat.le_antisymm hti_le (hti_n ▸ hti_ge_bv)
      exact head_wp_jnz rfl (fun h1 => head_wp_jump rfl rfl <| hJs (hti_eq ▸ hinv h1))
        fun _ => head_wp_ret rfl hret1

public theorem compact_pos_guard_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {hp ncv : BitVec 64}
    {h1 : FullHdr} {ext1 : List (BitVec 64)} {vs2 : ArrVals}
    {R : Mem 64 → Prop} {m2 : Mem 64} {J : Cont []}
    (hb1_c : CompactHdrBounds h1)
    (hlen2 : ArrLensOk h1 compactArrs vs2)
    (hcl_te : h1.cur_level.toNat ≤ h1.trail_end.toNat)
    (_hncv_le : ncv.toNat ≤ h1.cur_vars.toNat)
    (hm2 : (Eq (h1.At hp) ⋆ ArrSet h1 compactArrs vs2 ⋆ F hp h1 ⋆
      (array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h1 ⋆ R)) m2)
    (hJs : ∀ m', (m' = m2 ∧ (0 < h1.cur_level.toNat → PosLevelGuardOk h1 ncv vs2)) → J () m')
    (hret1 : Q (1#64, ()) m2) :
    wp Γ Q X (compactPosGuardExpr hp h1.cur_vars ncv J) m2 := by
  have hmx := hb1_c.dense.max_vars_lt; have hac := hb1_c.dense.arena_cap_lt
  have hcv_le := hb1_c.dense.cur_vars_le; have hte_le := hb1_c.dense.trail_end_le
  have hal_le := hb1_c.dense.arena_len_le; unfold dimacsBound at hmx hac
  have hte_mx : h1.trail_end.toNat ≤ h1.max_vars.toNat := Nat.le_trans hte_le hcv_le
  have hcl_mx : h1.cur_level.toNat ≤ h1.max_vars.toNat := Nat.le_trans hcl_te hte_mx
  have hlvl : vs2.level.length = h1.max_vars.toNat := hlen2 .level (by decide)
  have hrsn : vs2.reason.length = h1.max_vars.toNat := hlen2 .reason (by decide)
  have htrl : vs2.trail.length = h1.max_vars.toNat := hlen2 .trail (by decide)
  have hfd : vs2.frame_dec.length = h1.max_vars.toNat + 1 := hlen2 .frame_dec (by decide)
  have hws1 : vs2.work_stk1.length = 2 * h1.max_vars.toNat := hlen2 .work_stk1 (by decide)
  have har : vs2.arena.length = h1.arena_cap.toNat := hlen2 .arena (by decide)
  let subPG : List ArrayFieldTag := [.level, .reason, .trail, .frame_dec, .work_stk1, .arena]
  have hm : PgHeap hp h1 vs2 (ArrSet h1 (compactArrs.filter (· ∉ subPG)) vs2 ⋆ (F hp h1 ⋆
      (array64 (hp - 2304#64) ext1 ⋆ (swpSchedRegion h1 ⋆ R)))) m2 := by
    rw [ArrSet.carve subPG (by decide) compactArrs_nodup (by decide)] at hm2
    simp only [subPG, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hm2
    exact hm2
  clear hm2 hlen2
  unfold compactPosGuardExpr
  refine pg_wp_hdr (by decide) h1.slice_cur_level hm <|
    pg_wp_ugt64 (va := h1.cur_level) (vb := 0#64) rfl rfl ?_ fun hcl0 =>
      head_wp_jump rfl rfl <| hJs m2 ⟨rfl, fun hpos => absurd hpos (Nat.not_lt.mpr hcl0)⟩
  intro _
  have hcl1_64 : h1.cur_level.toNat + 1 < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_of_le_of_lt hcl_mx hmx) 1) (by decide)
  refine pg_wp_hdr (by decide) h1.slice_level hm <| pg_wp_hdr (by decide) h1.slice_reason hm <|
    pg_wp_hdr (by decide) h1.slice_trail hm <| pg_wp_hdr (by decide) h1.slice_frame_dec hm <|
    pg_wp_hdr (by decide) h1.slice_work_stk1 hm <| pg_wp_hdr (by decide) h1.slice_arena hm <|
    pg_wp_hdr (by decide) h1.slice_trail_end hm <| pg_wp_hdr (by decide) h1.slice_arena_len hm <|
    pg_while_pure (ts := [.bool, i64]) (α := Bool × Nat)
      (fun st => (st.1, BitVec.ofNat 64 st.2, ())) (fun st => h1.cur_level.toNat + 1 - st.2)
      (fun st => 1 ≤ st.2 ∧ st.2 ≤ h1.cur_level.toNat + 1 ∧ (st.1 = true →
        ∀ L, 1 ≤ L → L < st.2 →
          let dv := (vs2.frame_dec[L]?.getD 0#32).toNat / 2
          dv < h1.cur_vars.toNat ∧ (vs2.work_stk1[dv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat))
      ?_ ?_
  · intro _ hJ1
    exact head_wp_jump rfl rfl <| hJ1 (true, 1)
      ⟨Nat.le_refl 1, Nat.succ_le_succ (Nat.zero_le _),
        fun _ _ h1L hL1 => absurd (Nat.lt_of_le_of_lt h1L hL1) (Nat.lt_irrefl 1)⟩
  · intro _ ⟨ok_in, li⟩ ⟨h1_li, hli_le, hinv1⟩ ih1
    rw [Blocks.get_here]; dsimp only
    have hli64 : li < 2 ^ 64 := Nat.lt_of_le_of_lt hli_le hcl1_64
    have hli_n : (BitVec.ofNat 64 li).toNat = li := pg_ofNat64_toNat hli64
    refine pg_wp_hdr (by decide) h1.slice_cur_level hm <|
      pg_wp_ule64 (va := BitVec.ofNat 64 li) (vb := h1.cur_level) rfl rfl ?_ ?_
    · intro hli_bv
      have hli_cl : li ≤ h1.cur_level.toNat := hli_n ▸ hli_bv
      have hli_fd : li < vs2.frame_dec.length :=
        hfd.symm ▸ Nat.lt_succ_of_le (Nat.le_trans hli_cl hcl_mx)
      let lit := vs2.frame_dec[li]'hli_fd
      have hlit_d : lit = vs2.frame_dec[li]?.getD 0#32 := pg_getElem_eq_getD hli_fd 0#32
      let dv := (vs2.frame_dec[li]?.getD 0#32).toNat / 2
      have hdv_eq : (lit >>> ((1#32).toNat % 32)).toNat = dv := by rw [pg_shr1_toNat, hlit_d]
      refine pg_wp_ld32 hli_n (pg_ld_fd hli_fd hm) <| head_wp_lshr rfl rfl <|
        wp_join_group (ts := [.bool])
          (fun p1 m' => m2 = m' ∧ (p1.1 = true → ok_in = true ∧
            dv < h1.cur_vars.toNat ∧ (vs2.work_stk1[dv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat))
          (fun _ ⟨ok', ⟨⟩⟩ _ ⟨hm', hstep⟩ => by
            subst hm'; rw [Blocks.get_here]
            refine head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
            dsimp only [Arg.val, vals]; rw [pg_ofNat_add1]
            refine ih1 (ok', li + 1)
              (Nat.sub_lt_sub_left (Nat.lt_succ_of_le hli_cl) (Nat.lt_succ_self li))
              ⟨Nat.le_succ_of_le h1_li, Nat.succ_le_succ hli_cl, fun h1 L h1L hL_lt => ?_⟩
            obtain ⟨hok_in, hcur⟩ := hstep h1
            by_cases hL : L = li
            · subst hL; exact hcur
            · exact hinv1 hok_in L h1L (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hL_lt) hL))
          fun _ hJf => pg_wp_zext_uge
            (head_wp_jump rfl rfl <| hJf (false, ()) m2 ⟨rfl, fun hf => by cases hf⟩)
            fun hdv_raw => ?_
      have hdv_lt : dv < h1.cur_vars.toNat := hdv_eq ▸ hdv_raw
      have hdv_ws1 : dv < vs2.work_stk1.length :=
        hws1.symm ▸ pg_lt_two_mul (Nat.lt_of_lt_of_le hdv_lt hcv_le)
      exact pg_wp_ld32_z_uge hdv_eq (pg_ld_ws1 hdv_ws1 hm)
        (head_wp_jump rfl rfl <| hJf (false, ()) m2 ⟨rfl, fun hf => by cases hf⟩) fun hws_lt =>
        head_wp_jump rfl rfl <| hJf (ok_in, ()) m2
          ⟨rfl, fun h1 => ⟨h1, hdv_lt, pg_getElem_eq_getD hdv_ws1 0xFFFFFFFF#32 ▸ hws_lt⟩⟩
    · intro hli_gt_bv
      have hli_eq : li = h1.cur_level.toNat + 1 := Nat.le_antisymm hli_le (hli_n ▸ hli_gt_bv)
      exact compact_pos_guard_loop2_wp hmx hac hcv_le hte_mx hal_le hlvl hrsn htrl hws1 har hm
        (fun ⟨hok1, htrl_all⟩ => hJs m2 ⟨rfl, fun _ =>
          ⟨fun L h1L hL_cl => hinv1 hok1 L h1L (hli_eq.symm ▸ Nat.lt_succ_of_le hL_cl),
            htrl_all⟩⟩) hret1

end LeanQbe.T.Examples.Kissat.Proofs.Compact
