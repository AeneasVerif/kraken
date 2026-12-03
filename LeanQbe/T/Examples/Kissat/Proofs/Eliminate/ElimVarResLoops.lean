/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarResHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarPureFast
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Nested Resolution Loop WP Proof for `kissat_eliminate_variable`
(`Proofs.Eliminate.ElimVarResLoops`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `public section`,
`set_option framecalc.check true`, `set_option framecalc.canonAddr true`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Sub-Block Expressions -/

public abbrev evResUnitBodyExpr (p : Tup Val [i64, i32]) (vals cv2 p_98 : BitVec 64)
    (p_72 : Tup Val [i64, i64, i64, i64, i32]) (p_84 : Tup Val [i64])
    (Js_4 : Tup Cont [[i64, i64, i64, i64, i32]]) : Expr Val Cont [i64] :=
  Expr.load i32 (Arg.var p_98) fun ld => Expr.group
    (fun _Js => Blocks.cons (fun (_p : Tup Val []) => Expr.let_ (Op.mk (OpCode.add i32) (Arg.var
    p_72.snd.snd.snd.snd.fst, Arg.imm 1, ())) fun p => Expr.jump Js_4.fst (Arg.var p_72.fst,
    Arg.var p_72.snd.fst, Arg.var p_72.snd.snd.fst, Arg.var p_84.fst, Arg.var p.fst, ()))
    Blocks.nil) fun Js => Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld, ())) fun p_99 =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool rfl) (Arg.var p_99.fst, Arg.var cv2, ()))
    fun p_100 => Expr.jnz (Arg.var p_100.fst) (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld,
    ())) fun p_101 => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var vals, Arg.var p_101.fst, ())) fun
    p_102 => Expr.load i8 (Arg.var p_102.fst) fun ld_19 => Expr.let_ (Op.mk (OpCode.trunc 32 8)
    (Arg.imm 0, ())) fun p_103 => Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var ld_19, ())) fun
    p_104 => Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var p_103.fst, ())) fun p_105 => Expr.let_
    (Op.mk (OpCode.cmp CmpOp.slt i32 Ty.bool rfl) (Arg.var p_104.fst, Arg.var p_105.fst, ())) fun
    p_106 => Expr.jnz (Arg.var p_106.fst) (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst,
    Arg.imm 1144, ())) fun p_107 => Expr.store (Arg.var p_84.fst) (Arg.var p_107.fst) (Expr.let_
    (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 1024, ())) fun p => Expr.store (t := i64)
    (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm 20, ())))) (Expr.group (fun _Js_8 =>
    Blocks.cons (fun (_p : Tup Val []) => Expr.jump Js.fst ()) Blocks.nil) fun Js => Expr.let_
    (Op.mk (OpCode.trunc 32 8) (Arg.imm 0, ())) fun p_107 => Expr.let_ (Op.mk (OpCode.sext 8 32)
    (Arg.var ld_19, ())) fun p_108 => Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var p_107.fst, ()))
    fun p_109 => Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32 Ty.bool rfl) (Arg.var p_108.fst,
    Arg.var p_109.fst, ())) fun p_110 => Expr.jnz (Arg.var p_110.fst) (Expr.call (as := [i64, i32,
    i32, i32]) (bs := []) "kissat_assign_at_level" (Arg.var p.fst, Arg.var ld, Arg.imm 4294967295,
    Arg.imm 0, ()) fun _p => Expr.jump Js.fst ()) (Expr.jump Js.fst ()))) (Expr.jump Js.fst ())

public abbrev evResUnitExpr (p : Tup Val [i64, i32]) (vals tmp cv2 : BitVec 64)
    (p_72 : Tup Val [i64, i64, i64, i64, i32]) (p_84 : Tup Val [i64])
    (Js_4 : Tup Cont [[i64, i64, i64, i64, i32]]) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 0, ())) fun p_96 => Expr.let_ (Op.mk (OpCode.mul
    i64) (Arg.var p_96.fst, Arg.imm 4, ())) fun p_97 => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var
    tmp, Arg.var p_97.fst, ())) fun p_98 => evResUnitBodyExpr p vals cv2 p_98.fst p_72 p_84 Js_4

public abbrev evResCopyBodyExpr (scr tmp wvec cv2 ld_18 p_102 : BitVec 64) (p_103 : BitVec 32)
    (p_61 : Tup Val [i64, i64, i64, .bool, i64, i32])
    (p_72 : Tup Val [i64, i64, i64, i64, i32]) (p : Tup Val [i64])
    (Js_7 : Tup Cont [[i64, i64, i64, .bool, i32]]) : Expr Val Cont [i64] :=
  Expr.store (t := i32) (Arg.var p_103) (Arg.var p_102) (Expr.group (fun Js => Blocks.cons
    (fun (p_104 :
    Tup Val [i64, i32]) => Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_104.snd.fst, ())) fun
    p_105 => Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool rfl) (Arg.var p_105.fst, Arg.var
    ld_18, ())) fun p_106 => Expr.jnz (Arg.var p_106.fst) (Expr.let_ (Op.mk (OpCode.zext 32 64)
    (Arg.var p_104.snd.fst, ())) fun p => Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p.fst,
    Arg.imm 4, ())) fun p => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmp, Arg.var p.fst, ()))
    fun p => Expr.load i32 (Arg.var p.fst) fun ld => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var
    p_72.fst, Arg.imm 1, ())) fun p => Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_104.snd.fst,
    ())) fun p_107 => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.var p_107.fst, ())) fun
    p => Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p => Expr.let_ (Op.mk
    (OpCode.add i64) (Arg.var scr, Arg.var p.fst, ())) fun p => Expr.store (Arg.var ld) (Arg.var
    p.fst) (Expr.group (fun _Js_8 => Blocks.cons (fun (p : Tup Val [i64]) => Expr.let_ (Op.mk
    (OpCode.add i32) (Arg.var p_104.snd.fst, Arg.imm 1, ())) fun p_108 => Expr.jump Js.fst (Arg.var
    p.fst, Arg.var p_108.fst, ())) Blocks.nil) fun Js => Expr.let_ (Op.mk (OpCode.cmp CmpOp.uge i64
    Ty.bool rfl) (Arg.var ld_18, Arg.imm 2, ())) fun p => Expr.jnz (Arg.var p.fst) (Expr.let_
    (Op.mk (OpCode.zext 32 64) (Arg.var ld, ())) fun p => Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult
    i64 Ty.bool rfl) (Arg.var p.fst, Arg.var cv2, ())) fun p => Expr.jnz (Arg.var p.fst)
    (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld, ())) fun p => Expr.let_ (Op.mk (OpCode.sext
    32 64) (Arg.imm 1, ())) fun p_108 => Expr.let_ (Op.mk (OpCode.shl i64) (Arg.var p.fst, Arg.var
    p_108.fst, ())) fun p => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 1, ())) fun
    p => Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p => Expr.let_
    (Op.mk (OpCode.add i64) (Arg.var wvec, Arg.var p.fst, ())) fun p => Expr.load i32 (Arg.var
    p.fst) fun ld => Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld, ())) fun p => Expr.let_
    (Op.mk (OpCode.sext 32 64) (Arg.imm 1, ())) fun p_109 => Expr.let_ (Op.mk (OpCode.shl i64)
    (Arg.var p.fst, Arg.var p_109.fst, ())) fun p => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var
    p_104.fst, Arg.var p.fst, ())) fun p => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst,
    Arg.imm 4, ())) fun p => Expr.jump Js.fst (Arg.var p.fst, ())) (Expr.jump Js.fst (Arg.var
    p_104.fst, ()))) (Expr.jump Js.fst (Arg.var p_104.fst, ())))) (Expr.let_ (Op.mk (OpCode.add
    i64) (Arg.var p_72.fst, Arg.imm 1, ())) fun p_107 => Expr.let_ (Op.mk (OpCode.add i64)
    (Arg.var p_107.fst, Arg.var ld_18, ())) fun p_108 => Expr.jump Js_7.fst (Arg.var p_108.fst,
    Arg.var p.fst, Arg.var p_104.fst, Arg.var p_61.snd.snd.snd.fst, Arg.var
    p_72.snd.snd.snd.snd.fst, ()))) Blocks.nil) fun Js => Expr.jump Js.fst (Arg.var
    p_72.snd.snd.fst, Arg.imm 0, ()))

public abbrev evResCopyExpr (ld scr tmp wvec cv2 lim_cls ld_18 : BitVec 64)
    (p_61 : Tup Val [i64, i64, i64, .bool, i64, i32])
    (p_72 : Tup Val [i64, i64, i64, i64, i32]) (p_84 : Tup Val [i64])
    (Jpi : Cont [i64, i64, i64, .bool, i64, i32])
    (Js_7 : Tup Cont [[i64, i64, i64, .bool, i32]]) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_72.snd.fst, Arg.imm 1, ())) fun p => Expr.let_
    (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl) (Arg.var ld_18, Arg.imm 100, ())) fun p_96 =>
    Expr.jnz (Arg.var p_96.fst) (Expr.jump Jpi (Arg.var p_72.fst, Arg.var p.fst, Arg.var
    p_72.snd.snd.fst, Arg.imm false, Arg.var p_84.fst, Arg.var p_72.snd.snd.snd.snd.fst, ()))
    (Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl) (Arg.var p.fst, Arg.var lim_cls, ()))
    fun p_97 => Expr.jnz (Arg.var p_97.fst) (Expr.jump Jpi (Arg.var p_72.fst, Arg.var p.fst,
    Arg.var p_72.snd.snd.fst, Arg.imm false, Arg.var p_84.fst, Arg.var p_72.snd.snd.snd.snd.fst,
    ())) (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_72.fst, Arg.imm 1, ())) fun p_98 =>
    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_98.fst, Arg.var ld_18, ())) fun p_99 => Expr.let_
    (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl) (Arg.var p_99.fst, Arg.var ld, ())) fun p_100 =>
    Expr.jnz (Arg.var p_100.fst) (Expr.jump Jpi (Arg.var p_72.fst, Arg.var p.fst, Arg.var
    p_72.snd.snd.fst, Arg.imm false, Arg.var p_84.fst, Arg.var p_72.snd.snd.snd.snd.fst, ()))
    (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_72.fst, Arg.imm 4, ())) fun p_101 => Expr.let_
    (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p_101.fst, ())) fun p_102 => Expr.let_ (Op.mk
    (OpCode.trunc 64 32) (Arg.var ld_18, ())) fun p_103 =>
    evResCopyBodyExpr scr tmp wvec cv2 ld_18 p_102.fst p_103.fst p_61 p_72 p Js_7)))

public abbrev evResLoopsExpr (p : Tup Val [i64, i32]) (ld scr vals tmp wvec res_sz0 : BitVec 64)
    (neg_off pos_mask neg_mask np nn : BitVec 32) (r_off cv2 lim_cls : BitVec 64)
    (fit0 gf rg : Bool) (Jtail : Cont [i64, i64, i64, .bool]) : Expr Val Cont [i64] :=
  Expr.group (fun Js_3 => Blocks.cons (fun (p_61 : Tup Val [i64, i64, i64, .bool, i64, i32]) =>
    Expr.group (fun _Js_4 => Blocks.cons (fun (_p_62 : Tup Val []) => Expr.let_ (Op.mk (OpCode.add
    i64) (Arg.var p.fst, Arg.imm 1144, ())) fun p => Expr.store (Arg.var p_61.snd.snd.snd.snd.fst)
    (Arg.var p.fst) (Expr.jump Jtail (Arg.var p_61.fst, Arg.var p_61.snd.fst, Arg.var
    p_61.snd.snd.fst, Arg.var p_61.snd.snd.snd.fst, ()))) Blocks.nil) fun Js => Expr.let_ (Op.mk
    (OpCode.cmp CmpOp.ult i32 Ty.bool rfl) (Arg.var p_61.snd.snd.snd.snd.snd.fst, Arg.var np, ()))
    fun p_62 => Expr.jnz (Arg.var p_62.fst) (Expr.jnz (Arg.var p_61.snd.snd.snd.fst) (Expr.let_
    (Op.mk (OpCode.lshr i32) (Arg.var p_61.snd.snd.snd.snd.snd.fst, Arg.imm 5, ())) fun p_63 =>
    Expr.let_ (Op.mk (OpCode.add i32) (Arg.var pos_mask, Arg.var p_63.fst, ())) fun p_64 =>
    Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_64.fst, ())) fun p_65 => Expr.let_ (Op.mk
    (OpCode.mul i64) (Arg.var p_65.fst, Arg.imm 4, ())) fun p_66 => Expr.let_ (Op.mk (OpCode.add
    i64) (Arg.var scr, Arg.var p_66.fst, ())) fun p_67 => Expr.load i32 (Arg.var p_67.fst) fun
    ld_14 => Expr.let_ (Op.mk (OpCode.and i32) (Arg.var p_61.snd.snd.snd.snd.snd.fst, Arg.imm 31,
    ())) fun p_68 => Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var ld_14, Arg.var p_68.fst, ())) fun
    p_69 => Expr.let_ (Op.mk (OpCode.and i32) (Arg.var p_69.fst, Arg.imm 1, ())) fun p_70 =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i32 Ty.bool rfl) (Arg.var p_70.fst, Arg.imm 0, ())) fun
    p_71 => Expr.group (fun _Js => Blocks.cons (fun (p : Tup Val [i64, i64, i64, .bool, i64, i32])
    => Expr.let_ (Op.mk (OpCode.add i32) (Arg.var p_61.snd.snd.snd.snd.snd.fst, Arg.imm 1, ()))
    fun p_72 => Expr.jump Js_3.fst (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst,
    Arg.var p.snd.snd.snd.fst, Arg.var p.snd.snd.snd.snd.fst, Arg.var p_72.fst, ())) Blocks.nil)
    fun Js => Expr.group (fun Js_4 => Blocks.cons (fun (p_72 : Tup Val [i64, i64, i64, i64, i32])
    => Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i32 Ty.bool rfl) (Arg.var p_72.snd.snd.snd.snd.fst,
    Arg.var nn, ())) fun p_73 => Expr.jnz (Arg.var p_73.fst) (Expr.jnz (Arg.var
    p_61.snd.snd.snd.fst) (Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var p_72.snd.snd.snd.snd.fst,
    Arg.imm 5, ())) fun p_74 => Expr.let_ (Op.mk (OpCode.add i32) (Arg.var neg_mask, Arg.var
    p_74.fst, ())) fun p_75 => Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_75.fst, ())) fun
    p_76 => Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_76.fst, Arg.imm 4, ())) fun p_77 =>
    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p_77.fst, ())) fun p_78 => Expr.load
    i32 (Arg.var p_78.fst) fun ld_15 => Expr.let_ (Op.mk (OpCode.and i32) (Arg.var
    p_72.snd.snd.snd.snd.fst, Arg.imm 31, ())) fun p_79 => Expr.let_ (Op.mk (OpCode.lshr i32)
    (Arg.var ld_15, Arg.var p_79.fst, ())) fun p_80 => Expr.let_ (Op.mk (OpCode.and i32) (Arg.var
    p_80.fst, Arg.imm 1, ())) fun p_81 => Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i32 Ty.bool rfl)
    (Arg.var p_81.fst, Arg.imm 0, ())) fun p_82 => Expr.group (fun _Js_5 => Blocks.cons (fun (p_83
    : Tup Val [.bool]) => Expr.group (fun _Js => Blocks.cons (fun (p : Tup Val [i64, i64, i64,
    .bool, i64, i32]) => Expr.let_ (Op.mk (OpCode.add i32) (Arg.var p.snd.snd.snd.snd.snd.fst,
    Arg.imm 1, ())) fun p_84 => Expr.jump Js_4.fst (Arg.var p.fst, Arg.var p.snd.fst, Arg.var
    p.snd.snd.fst, Arg.var p.snd.snd.snd.snd.fst, Arg.var p_84.fst, ())) Blocks.nil) fun Js_6 =>
    Expr.jnz (Arg.var p_83.fst) (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_72.snd.snd.snd.fst,
    Arg.imm 1, ())) fun p_84 => Expr.group (fun _Js => Blocks.cons (fun (p : Tup Val [i64, i64,
    i64, .bool, i32]) => Expr.jump Js_6.fst (Arg.var p.fst, Arg.var p.snd.fst, Arg.var
    p.snd.snd.fst, Arg.var p.snd.snd.snd.fst, Arg.var p_84.fst, Arg.var p.snd.snd.snd.snd.fst,
    ())) Blocks.nil) fun Js_7 => Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var
    p_61.snd.snd.snd.snd.snd.fst, ())) fun p_85 => Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var
    p_85.fst, Arg.imm 4, ())) fun p_86 => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var
    p_86.fst, ())) fun p_87 => Expr.load i32 (Arg.var p_87.fst) fun ld_16 => Expr.let_ (Op.mk
    (OpCode.add i32) (Arg.var neg_off, Arg.var p_72.snd.snd.snd.snd.fst, ())) fun p_88 =>
    Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_88.fst, ())) fun p_89 => Expr.let_ (Op.mk
    (OpCode.mul i64) (Arg.var p_89.fst, Arg.imm 4, ())) fun p_90 => Expr.let_ (Op.mk (OpCode.add
    i64) (Arg.var scr, Arg.var p_90.fst, ())) fun p_91 => Expr.load i32 (Arg.var p_91.fst) fun
    ld_17 => Expr.call (as := [i64, i32, i32, i32]) (bs := [.bool])
    "kissat_generate_resolvent_pair" (Arg.var p.fst, Arg.var p.snd.fst, Arg.var ld_16, Arg.var
    ld_17, ()) fun p_92 => Expr.jnz (Arg.var p_92.fst) (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var
    p.fst, Arg.imm 192, ())) fun p_93 => Expr.load i64 (Arg.var p_93.fst) fun ld_18 => Expr.let_
    (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var ld_18, Arg.imm 0, ())) fun p_94 =>
    Expr.jnz (Arg.var p_94.fst) (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 1144,
    ())) fun p_95 => Expr.store (Arg.var p_84.fst) (Arg.var p_95.fst) (Expr.let_ (Op.mk
    (OpCode.add i64) (Arg.var p.fst, Arg.imm 1024, ())) fun p => Expr.store (t := i64) (Arg.imm 1)
    (Arg.var p.fst) (Expr.ret (Arg.imm 20, ())))) (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64
    Ty.bool rfl) (Arg.var ld_18, Arg.imm 1, ())) fun p_95 => Expr.jnz (Arg.var p_95.fst)
    (evResUnitExpr p vals tmp cv2 p_72 p_84 Js_4) (evResCopyExpr ld scr tmp wvec cv2 lim_cls ld_18
    p_61 p_72 p_84 Js.fst Js_7))) (Expr.jump Js_7.fst (Arg.var p_72.fst, Arg.var p_72.snd.fst,
    Arg.var p_72.snd.snd.fst, Arg.var p_61.snd.snd.snd.fst, Arg.var p_72.snd.snd.snd.snd.fst,
    ()))) (Expr.jump Js_6.fst (Arg.var p_72.fst, Arg.var p_72.snd.fst, Arg.var p_72.snd.snd.fst,
    Arg.var p_61.snd.snd.snd.fst, Arg.var p_72.snd.snd.snd.fst, Arg.var p_72.snd.snd.snd.snd.fst,
    ()))) Blocks.nil) fun Js => Expr.jnz (Arg.var gf) (Expr.group (fun _Js_5 => Blocks.cons (fun
    (p : Tup Val [i32]) => Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i32 Ty.bool rfl) (Arg.var p.fst,
    Arg.imm 0, ())) fun p => Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm true, ()))
    (Expr.jump Js.fst (Arg.imm false, ()))) Blocks.nil) fun Js => Expr.jnz (Arg.var rg)
    (Expr.group (fun _Js_5 => Blocks.cons (fun (p : Tup Val [.bool]) => Expr.let_ (Op.mk
    (OpCode.ofBool 32) (Arg.var p.fst, ())) fun p => Expr.jump Js.fst (Arg.var p.fst, ()))
    Blocks.nil) fun Js => Expr.jnz (Arg.var p_71.fst) (Expr.jump Js.fst (Arg.imm true, ()))
    (Expr.jnz (Arg.var p_82.fst) (Expr.jump Js.fst (Arg.imm true, ())) (Expr.jump Js.fst (Arg.imm
    false, ())))) (Expr.let_ (Op.mk (OpCode.ofBool 32) (Arg.var p_71.fst, ())) fun p => Expr.let_
    (Op.mk (OpCode.ofBool 32) (Arg.var p_82.fst, ())) fun p_83 => Expr.let_ (Op.mk (OpCode.cmp
    CmpOp.ne i32 Ty.bool rfl) (Arg.var p.fst, Arg.var p_83.fst, ())) fun p => Expr.let_ (Op.mk
    (OpCode.ofBool 32) (Arg.var p.fst, ())) fun p => Expr.jump Js.fst (Arg.var p.fst, ())))
    (Expr.jump Js.fst (Arg.imm true, ()))) (Expr.jump Js.fst (Arg.var p_72.fst, Arg.var
    p_72.snd.fst, Arg.var p_72.snd.snd.fst, Arg.var p_61.snd.snd.snd.fst, Arg.var
    p_72.snd.snd.snd.fst, Arg.var p_72.snd.snd.snd.snd.fst, ()))) (Expr.jump Js.fst (Arg.var
    p_72.fst, Arg.var p_72.snd.fst, Arg.var p_72.snd.snd.fst, Arg.var p_61.snd.snd.snd.fst,
    Arg.var p_72.snd.snd.snd.fst, Arg.var p_72.snd.snd.snd.snd.fst, ()))) Blocks.nil) fun Js =>
    Expr.jump Js.fst (Arg.var p_61.fst, Arg.var p_61.snd.fst, Arg.var p_61.snd.snd.fst, Arg.var
    p_61.snd.snd.snd.snd.fst, Arg.imm 0, ())) (Expr.jump Js.fst ())) (Expr.jump Js.fst ()))
    Blocks.nil) fun Js => Expr.jump Js.fst (Arg.var r_off, Arg.imm 0, Arg.imm 0, Arg.var fit0,
    Arg.var res_sz0, Arg.imm 0, ())

/-! ## 2. Pure Helpers & Unit-Resolvent Sub-Proof -/

private theorem ev_take1_eq {α : Type} {xs : List α} (h : 0 < xs.length) :
    xs.take 1 = [xs[0]] := by
  cases xs with
  | nil => simp at h
  | cons a tl => rfl

private theorem ev_set_res_sz_inc_tv {F : ElimExtraFrame} (hF : ElimFrameOk F) {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64} (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    {v : BitVec 64} (huns : (cnfOfClauses F_cur).Unsat)
    (hm' : (Eq (((h.set_res_sz v).set_inconsistent 1#64).At hp) ⋆
      (array (t := i32) h.tmp_lits vs.tmp_lits ⋆ (array (t := i8) h.values vs.values ⋆
        (ArrSet h (elimVarArrs.filter (· ∉ evTmpValArrs)) vs ⋆ (F hp h ⋆ R))))) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R ((h.set_res_sz v).set_inconsistent 1#64) vs m' := by
  have hm4 : (Eq (((h.set_res_sz v).set_inconsistent 1#64).At hp) ⋆
      (ArrSet h elimVarArrs vs ⋆ (F hp h ⋆ R))) m' := by
    have htv : ArrSet h evTmpValArrs vs =
        array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i8) h.values vs.values := by
      simp only [ArrSet, ArrSet.sepL, evTmpValArrs, List.map, arrAtom, sep_emp]
    rw [ArrSet.carve (h := h) (vs := vs) evTmpValArrs evTmpValArrs_sub
      elimVarArrs_nodup evTmpValArrs_nodup, htv]
    have hre : (Eq (((h.set_res_sz v).set_inconsistent 1#64).At hp) ⋆
        (array (t := i32) h.tmp_lits vs.tmp_lits ⋆ (array (t := i8) h.values vs.values ⋆
          (ArrSet h (elimVarArrs.filter (· ∉ evTmpValArrs)) vs ⋆ (F hp h ⋆ R))))) =
        (Eq (((h.set_res_sz v).set_inconsistent 1#64).At hp) ⋆
          (((array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i8) h.values vs.values) ⋆
            ArrSet h (elimVarArrs.filter (· ∉ evTmpValArrs)) vs) ⋆ (F hp h ⋆ R))) := by ac_rfl
    exact hre ▸ hm'
  exact ev_set_res_sz_inc hF hs huns hm4

private theorem ev_res_unit_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp rpI rcI weI rsI rs1 r_off : BitVec 64}
    {v neg_off np nn j : BitVec 32} {h0 hI : FullHdr} {vs0 vs2 vsP : ArrVals}
    {R : Mem 64 → Prop} {mP : Mem 64} {Q : Post [i64]} {X : XPost}
    {Jinner : Cont [i64, i64, i64, i64, i32]}
    (hAsn : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith F))
    (hsP : ElimVarInv F F0 F_cur hp h0 vs0 R (hI.set_tmp_len 1#64) vsP mP)
    (hv0 : v.toNat < h0.cur_vars.toNat)
    (harP : vsP.arena = vs2.arena) (halI : hI.arena_len = h0.arena_len)
    (hcvI : hI.cur_vars = h0.cur_vars) (hscI : hI.scratch_cap = h0.scratch_cap)
    (hpsP : ∀ idx < np.toNat, vsP.scratch_buf[idx]? = vs2.scratch_buf[idx]?)
    (hnsP : ∀ idx < nn.toNat,
      vsP.scratch_buf[neg_off.toNat + idx]? = vs2.scratch_buf[neg_off.toNat + idx]?)
    (hresP : ResBufOk F_cur h0.cur_vars.toNat vsP.scratch_buf rpI.toNat r_off.toNat)
    (htmp_lt : ∀ k < (1#64 : BitVec 64).toNat,
      (vsP.tmp_lits[k]?.getD 0#32).toNat < 2 * hI.cur_vars.toNat)
    (htmp_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vsP.tmp_lits.take (1#64 : BitVec 64).toNat).map BitVec.toNat)))
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' elimVarArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      (∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m')
    (hInner : ∀ (hU : FullHdr) (vsU : ArrVals) (mU : Mem 64),
      ElimVarInv F F0 F_cur hp h0 vs0 R hU vsU mU →
      vsU.arena = vs2.arena → hU.arena_len = h0.arena_len →
      hU.cur_vars = h0.cur_vars → hU.scratch_cap = h0.scratch_cap →
      (∀ idx < np.toNat, vsU.scratch_buf[idx]? = vs2.scratch_buf[idx]?) →
      (∀ idx < nn.toNat,
        vsU.scratch_buf[neg_off.toNat + idx]? = vs2.scratch_buf[neg_off.toNat + idx]?) →
      ResBufOk F_cur h0.cur_vars.toNat vsU.scratch_buf rpI.toNat r_off.toNat →
      Jinner (rpI, rcI, weI, rs1, j + 1#32, ()) mU) :
    wp Γ Q X (evResUnitBodyExpr (hp, v, ()) h0.values (h0.cur_vars <<< (1 : Nat))
      (h0.tmp_lits + BitVec.signExtend 64 (0#32) * 4#64)
      (rpI, rcI, weI, rsI, j, ()) (rs1, ()) (Jinner, ())) mP := by
  dsimp only [evResUnitBodyExpr]
  have htmplP : vsP.tmp_lits.length = hI.max_vars.toNat := hsP.lens .tmp_lits (by decide)
  have hvallP : vsP.values.length = 2 * hI.max_vars.toNat := hsP.lens .values (by decide)
  have hmvP : hI.max_vars.toNat < 2 * dimacsBound := hsP.bounds.max_vars_lt
  have hcvP_le : hI.cur_vars.toNat ≤ hI.max_vars.toNat := hsP.bounds.cur_vars_le
  have hcvP_pos : 0 < hI.cur_vars.toNat := by rw [hcvI]; omega
  have htmp_pP : hI.tmp_lits = h0.tmp_lits := congrArg FullHdrCfg.tmp_lits hsP.frame.cfg
  have hval_pP : hI.values = h0.values := congrArg FullHdrCfg.values hsP.frame.cfg
  have hmP_tv := elimVar_carve_tmp_val hsP
  change (Eq ((hI.set_tmp_len 1#64).At hp) ⋆ (array (t := i32) hI.tmp_lits vsP.tmp_lits ⋆
    (array (t := i8) hI.values vsP.values ⋆ _))) mP at hmP_tv
  rw [htmp_pP, hval_pP] at hmP_tv
  let UnitInv : (FullHdr × ArrVals) → Mem 64 → Prop := fun (hU, vsU) mU =>
    ElimVarInv F F0 F_cur hp h0 vs0 R hU vsU mU ∧
    vsU.arena = vs2.arena ∧ hU.arena_len = h0.arena_len ∧
    hU.cur_vars = h0.cur_vars ∧ hU.scratch_cap = h0.scratch_cap ∧
    (∀ idx < np.toNat, vsU.scratch_buf[idx]? = vs2.scratch_buf[idx]?) ∧
    (∀ idx < nn.toNat,
      vsU.scratch_buf[neg_off.toNat + idx]? = vs2.scratch_buf[neg_off.toNat + idx]?) ∧
    ResBufOk F_cur h0.cur_vars.toNat vsU.scratch_buf rpI.toNat r_off.toNat
  sym =>
   fsteps_nogrp
   ftactic =>
    refine wp_join_state (ts := []) (α := FullHdr × ArrVals) (fun _ => ()) UnitInv ?_ ?_
    · rintro _ ⟨hU, vsU⟩ mU ⟨hsU, harU, halU, hcvU, hscU, hpsU, hnsU, hresU⟩
      rw [Blocks.get_here]
      sym =>
       fsteps_nogrp
       ftactic => exact hInner hU vsU mU hsU harU halU hcvU hscU hpsU hnsU hresU
    · intro _ hJu
      have hul_lt : (vsP.tmp_lits[0]'(by omega)).toNat < 2 * hI.cur_vars.toNat := by
        have h1 := htmp_lt 0 (by decide)
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at h1
        exact h1
      have hu_ent : (cnfOfClauses F_cur).EntailsClause
          (cnfClause [(vsP.tmp_lits[0]'(by omega)).toNat]) := by
        rw [show (1#64 : BitVec 64).toNat = 1 from rfl, ev_take1_eq (by omega)] at htmp_ent
        simpa using htmp_ent
      have hdom := (hsP.wit.toLevel0 hsP.frame.cur_level_zero).vals_domain
        (vsP.tmp_lits[0]'(by omega)).toNat hul_lt
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hdom
      sym =>
       fsteps_nogrp
       · ftactic =>
          rename_i mU1 hmU1 mU2 hmU2
          have hneg_u : vsP.values[(vsP.tmp_lits[0]'(by omega)).toNat]?.getD 0#8 = 0xFF#8 := by
            rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
            exact (bv8_sext32_slt0_iff hdom).mp (by assumption)
          obtain ⟨hu, hf0⟩ :=
            elimVar_unsat_of_false_unit hsP.wit hsP.frame.cur_level_zero hul_lt hneg_u hu_ent
          rw [← htmp_pP, ← hval_pP] at hmU2
          exact elimVar_finish hQ (ev_set_res_sz_inc_tv hF hsP hu hmU2) 20#64
            (Or.inr (Or.inr rfl)) (fun _ => hf0)
       · ftactic =>
          refine wp_join_state (ts := []) (α := FullHdr × ArrVals) (fun _ => ()) UnitInv ?_ ?_
          · rintro _ ⟨hU, vsU⟩ mU hinvU
            rw [Blocks.get_here]; dsimp only
            exact hJu (hU, vsU) mU hinvU
          · intro _ hJa
            sym =>
             fsteps_nogrp
             · ftactic =>
                have hun : vsP.values[(vsP.tmp_lits[0]'(by omega)).toNat]?.getD 0#8 = 0#8 := by
                  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                  exact (bv8_sext32_eq0_iff hdom).mp (by assumption)
                refine elimVar_call_assign_l0 hAsn hsP hul_lt hun hu_ent ?_
                intro hA vsA mA hsA harA hscrA halA hcvA hscA
                exact hJa (hA, vsA) mA
                  ⟨hsA, harA.trans harP, halA.trans halI, hcvA.trans hcvI, hscA.trans hscI,
                   fun idx hi => (congrArg (·[idx]?) hscrA).trans (hpsP idx hi),
                   fun idx hj => (congrArg (·[neg_off.toNat + idx]?) hscrA).trans (hnsP idx hj),
                   hscrA ▸ hresP⟩
             · ftactic =>
                exact hJa (_, vsP) mP ⟨hsP, harP, halI, hcvI, hscI, hpsP, hnsP, hresP⟩
       · ftactic =>
          exact hJu (_, vsP) mP ⟨hsP, harP, halI, hcvI, hscI, hpsP, hnsP, hresP⟩

/-! ## 3. Multi-Literal Resolvent Copy Sub-Proof -/

private theorem ev_res_copy_wp {Γ : Env} {F : ElimExtraFrame}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp rlen rpI rcI weI r_off : BitVec 64}
    {fitO : Bool} {neg_off np nn j : BitVec 32} {h0 hI : FullHdr} {vs0 vs2 vsP : ArrVals}
    {R : Mem 64 → Prop} {mP : Mem 64} {Q : Post [i64]} {X : XPost}
    {Jgen : Cont [i64, i64, i64, .bool, i32]}
    (hsP : ElimVarInv F F0 F_cur hp h0 vs0 R (hI.set_tmp_len rlen) vsP mP)
    (hrl_le : rlen.toNat ≤ hI.cur_vars.toNat) (hrl_le100 : rlen.toNat ≤ 100)
    (hrp_fit : rpI.toNat + 1 + rlen.toNat ≤ h0.scratch_cap.toNat)
    (hsc0_lt : h0.scratch_cap.toNat < dimacsBound)
    (hno_bd : neg_off.toNat + nn.toNat ≤ r_off.toNat)
    (hnp_le : np.toNat ≤ neg_off.toNat)
    (hr_loI : r_off.toNat ≤ rpI.toNat) (hr_hiI : rpI.toNat ≤ h0.scratch_cap.toNat)
    (harP : vsP.arena = vs2.arena)
    (hcvI : hI.cur_vars = h0.cur_vars) (hscI : hI.scratch_cap = h0.scratch_cap)
    (hpsP : ∀ idx < np.toNat, vsP.scratch_buf[idx]? = vs2.scratch_buf[idx]?)
    (hnsP : ∀ idx < nn.toNat,
      vsP.scratch_buf[neg_off.toNat + idx]? = vs2.scratch_buf[neg_off.toNat + idx]?)
    (hresP : ResBufOk F_cur h0.cur_vars.toNat vsP.scratch_buf rpI.toNat r_off.toNat)
    (htmp_lt : ∀ k < rlen.toNat, (vsP.tmp_lits[k]?.getD 0#32).toNat < 2 * hI.cur_vars.toNat)
    (htmp_nd : ((vsP.tmp_lits.take rlen.toNat).map fun x => x.toNat / 2).Nodup)
    (htmp_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vsP.tmp_lits.take rlen.toNat).map BitVec.toNat)))
    (hJgen : ∀ (rp' we' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      ElimVarInv F F0 F_cur hp h0 vs0 R (hI.set_tmp_len rlen) vs' m' →
      vs'.arena = vs2.arena →
      (∀ idx < np.toNat, vs'.scratch_buf[idx]? = vs2.scratch_buf[idx]?) →
      (∀ idx < nn.toNat,
        vs'.scratch_buf[neg_off.toNat + idx]? = vs2.scratch_buf[neg_off.toNat + idx]?) →
      r_off.toNat ≤ rp'.toNat → rp'.toNat ≤ h0.scratch_cap.toNat →
      ResBufOk F_cur h0.cur_vars.toNat vs'.scratch_buf rp'.toNat r_off.toNat →
      Jgen (rp', rcI + 1#64, we', fitO, j, ()) m') :
    wp Γ Q X (evResCopyBodyExpr h0.scratch_buf h0.tmp_lits h0.watch_vec
      (h0.cur_vars <<< (1 : Nat)) rlen (h0.scratch_buf + rpI * 4#64) (rlen.setWidth 32)
      (0#64, 0#64, 0#64, fitO, 0#64, 0#32, ()) (rpI, rcI, weI, 0#64, j, ()) (rcI + 1#64, ())
      (Jgen, ())) mP := by
  dsimp only [evResCopyBodyExpr]
  have hscrlP : vsP.scratch_buf.length = hI.scratch_cap.toNat := hsP.lens .scratch_buf (by decide)
  have htmplP : vsP.tmp_lits.length = hI.max_vars.toNat := hsP.lens .tmp_lits (by decide)
  have hwvlP : vsP.watch_vec.length = 4 * hI.max_vars.toNat := hsP.lens .watch_vec (by decide)
  have hmvP : hI.max_vars.toNat < 2 * dimacsBound := hsP.bounds.max_vars_lt
  have hcvP_le : hI.cur_vars.toNat ≤ hI.max_vars.toNat := hsP.bounds.cur_vars_le
  have hscr_pP : hI.scratch_buf = h0.scratch_buf := congrArg FullHdrCfg.scratch_buf hsP.frame.cfg
  have htmp_pP : hI.tmp_lits = h0.tmp_lits := congrArg FullHdrCfg.tmp_lits hsP.frame.cfg
  have hwv_pP : hI.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hsP.frame.cfg
  have hmP_wr := elimVar_carve_res_wr hsP
  change (Eq ((hI.set_tmp_len rlen).At hp) ⋆ (array (t := i32) hI.scratch_buf vsP.scratch_buf ⋆
    (array (t := i32) hI.tmp_lits vsP.tmp_lits ⋆ (array (t := i32) hI.watch_vec vsP.watch_vec ⋆
      _)))) mP at hmP_wr
  rw [hscr_pP, htmp_pP, hwv_pP] at hmP_wr
  sym =>
   fsteps_nogrp
   ftactic =>
        rename_i mS0 pk0 hpk0_eq hpk0_len hmS0
        let CopyInv : (BitVec 64 × BitVec 32 × List (BitVec 32)) → Mem 64 → Prop :=
          fun (_weK, k, scrK) mK =>
            k.toNat ≤ rlen.toNat ∧ scrK.length = h0.scratch_cap.toNat ∧
            (∀ idx < rpI.toNat, scrK[idx]? = vsP.scratch_buf[idx]?) ∧
            (scrK[rpI.toNat]?.getD 0#32).toNat = rlen.toNat ∧
            (∀ t < k.toNat, scrK[rpI.toNat + 1 + t]? = vsP.tmp_lits[t]?) ∧
            (Eq ((hI.set_tmp_len rlen).At hp) ⋆ (array (t := i32) h0.scratch_buf scrK ⋆
              (array (t := i32) h0.tmp_lits vsP.tmp_lits ⋆
                (array (t := i32) h0.watch_vec vsP.watch_vec ⋆
                  (ArrSet (hI.set_tmp_len rlen) (elimVarArrs.filter (· ∉ evResWrArrs)) vsP ⋆
                    (F hp (hI.set_tmp_len rlen) ⋆ R)))))) mK
        refine wp_while_state (ts := [i64, i32]) (α := BitVec 64 × BitVec 32 × List (BitVec 32))
          (fun s => (s.1, s.2.1, ())) (fun s => rlen.toNat - s.2.1.toNat) CopyInv ?_ ?_
        · intro _ hCinit
          sym =>
           fsteps_nogrp
           ftactic =>
            refine hCinit (weI, 0#32, pk0) mS0
              ⟨Nat.zero_le _, by rw [hpk0_len, hscrlP, hscI],
               fun idx hi => by rw [hpk0_eq, List.getElem?_set_ne (by omega)],
               ?_, fun _ ht => by change _ < 0 at ht; omega, hmS0⟩
            rw [hpk0_eq, List.getElem?_set_self (by rw [hscrlP, hscI]; omega), Option.getD_some,
              BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
        · rintro _ ⟨weK, k, scrK⟩ mK ⟨hk_le, hsk_len, hsk_pre, hsk_sz, hsk_cp, hmK⟩ hCopy
          rw [Blocks.get_here]; dsimp only
          sym =>
           fsteps_nogrp
           · ftactic =>
              rename_i hc mK1 pk1 hpk1_eq hpk1_len hmK1
              have hk_lt : k.toNat < rlen.toNat := by have := k.isLt; omega
              have hk1_nat : (k + 1#32).toNat = k.toNat + 1 := by
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              refine wp_join_state (ts := [i64]) (α := BitVec 64) (fun x => (x, ()))
                (fun _ m' => m' = mK1) ?_ ?_
              · rintro _ weK' m' hm'
                subst m'; rw [Blocks.get_here]; dsimp only
                sym =>
                 fsteps_nogrp
                 ftactic =>
                  refine hCopy (weK', k + 1#32, pk1) mK1 (by dsimp only; omega)
                    ⟨by omega, hpk1_len.trans hsk_len,
                     fun idx hi => by
                       rw [hpk1_eq, List.getElem?_set_ne (by omega)]; exact hsk_pre idx hi,
                     by rw [hpk1_eq, List.getElem?_set_ne (by omega)]; exact hsk_sz,
                     fun t ht => ?_, hmK1⟩
                  by_cases htk : t = k.toNat
                  · subst htk
                    rw [hpk1_eq, show rpI.toNat + 1 + k.toNat = rpI.toNat + k.toNat + 1 by omega,
                      List.getElem?_set_self (by omega), List.getElem?_eq_getElem (by omega)]
                  · rw [hpk1_eq, List.getElem?_set_ne (by omega)]; exact hsk_cp t (by omega)
              · intro _ hJwe
                sym =>
                 fsteps_nogrp
                 · ftactic => exact rfl
                 · ftactic => exact rfl
                 · ftactic => exact rfl
           · ftactic =>
              rename_i hc
              have hk_eq : k.toNat = rlen.toNat := by have := k.isLt; omega
              rw [← hscr_pP, ← htmp_pP, ← hwv_pP] at hmK
              have hsS := elimVar_update_scr_res hsP
                (by change scrK.length = hI.scratch_cap.toNat; rw [hscI]; exact hsk_len) hmK
              have hres_new :
                  ResBufOk F_cur h0.cur_vars.toNat scrK (rpI.toNat + 1 + rlen.toNat) r_off.toNat :=
                by
                have hcp_all : ∀ t < rlen.toNat, scrK[rpI.toNat + 1 + t]? = vsP.tmp_lits[t]? :=
                  fun t ht => hsk_cp t (by omega)
                have hmap_nat :
                    ((List.range rlen.toNat).map fun t =>
                      (scrK[rpI.toNat + 1 + t]?.getD 0#32).toNat) =
                    (vsP.tmp_lits.take rlen.toNat).map BitVec.toNat := by
                  apply List.ext_getElem
                  · simp [List.length_take, htmplP]; omega
                  · intro t ht1 _
                    have ht : t < rlen.toNat := by simp at ht1; exact ht1
                    simp only [List.getElem_map, List.getElem_range, List.getElem_take]
                    rw [hcp_all t ht, List.getElem?_eq_getElem (by omega), Option.getD_some]
                have hmap_div :
                    ((List.range rlen.toNat).map fun t =>
                      (scrK[rpI.toNat + 1 + t]?.getD 0#32).toNat / 2) =
                    (vsP.tmp_lits.take rlen.toNat).map fun x => x.toNat / 2 := by
                  have h1 := congrArg (List.map (· / 2)) hmap_nat
                  simpa only [List.map_map, Function.comp_def] using h1
                refine resBufOk_snoc hresP hsk_pre hsk_sz
                  (fun t ht => by rw [hcp_all t ht, ← hcvI]; exact htmp_lt t ht)
                  (hmap_div ▸ htmp_nd) (hmap_nat ▸ htmp_ent)
              have hrp_next : (rpI + 1#64 + rlen).toNat = rpI.toNat + 1 + rlen.toNat := by
                rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
                  Nat.mod_eq_of_lt (by unfold dimacsBound at hsc0_lt; omega),
                  Nat.mod_eq_of_lt (by unfold dimacsBound at hsc0_lt; omega)]
              sym =>
               fsteps_nogrp
               ftactic =>
                exact hJgen (rpI + 1#64 + rlen) weK _ mK hsS harP
                  (fun idx hi => (hsk_pre idx (by omega)).trans (hpsP idx hi))
                  (fun idx hj => (hsk_pre (neg_off.toNat + idx) (by omega)).trans (hnsP idx hj))
                  (by omega) (by omega) (by rw [hrp_next]; exact hres_new)

/-! ## 4. Main Nested Resolution Loop WP Proof -/

public theorem elimVar_res_loops_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp res_sz0 r_off lim_cls : BitVec 64}
    {v neg_off pos_mask neg_mask np nn : BitVec 32} {fit0 gf rg : Bool}
    {h0 hG : FullHdr} {vs0 vs2 vsG : ArrVals} {R : Mem 64 → Prop} {mG : Mem 64}
    {Q : Post [i64]} {X : XPost} {Jtail : Cont [i64, i64, i64, .bool]}
    (hGP : Γ.Has "kissat_generate_resolvent_pair" generateResolventPairSpec)
    (hAsn : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith F))
    (hsG : ElimVarInv F F0 F_cur hp h0 vs0 R hG vsG mG)
    (hv0 : v.toNat < h0.cur_vars.toNat)
    (harG : vsG.arena = vs2.arena) (halG : hG.arena_len = h0.arena_len)
    (hcvG : hG.cur_vars = h0.cur_vars) (hscG : hG.scratch_cap = h0.scratch_cap)
    (hnp_le : np.toNat ≤ neg_off.toNat) (hnn_le : nn.toNat ≤ neg_off.toNat)
    (hpm_bd : pos_mask.toNat + (np.toNat + 31) / 32 ≤ r_off.toNat)
    (hnm_bd : neg_mask.toNat + (nn.toNat + 31) / 32 ≤ r_off.toNat)
    (hno_bd : neg_off.toNat + nn.toNat ≤ r_off.toNat)
    (hr_off_le : r_off.toNat ≤ h0.scratch_cap.toNat)
    (hpos2 : ∀ i < np.toNat,
      BveEntryOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs2.arena (2 * v.toNat)
        (vs2.scratch_buf[i]?.getD 0#32))
    (hneg2 : ∀ j < nn.toNat,
      BveEntryOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs2.arena (2 * v.toNat + 1)
        (vs2.scratch_buf[neg_off.toNat + j]?.getD 0#32))
    (hpsG : ∀ i < np.toNat, vsG.scratch_buf[i]? = vs2.scratch_buf[i]?)
    (hnsG : ∀ j < nn.toNat,
      vsG.scratch_buf[neg_off.toNat + j]? = vs2.scratch_buf[neg_off.toNat + j]?)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' elimVarArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      (∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m')
    (hJtail : ∀ (rp r_cnt w_est : BitVec 64) (fit : Bool) (hT : FullHdr) (vsT : ArrVals)
      (mT : Mem 64),
      ElimVarInv F F0 F_cur hp h0 vs0 R hT vsT mT →
      vsT.arena = vs2.arena → hT.arena_len = h0.arena_len →
      hT.cur_vars = h0.cur_vars → hT.scratch_cap = h0.scratch_cap →
      (∀ i < np.toNat, vsT.scratch_buf[i]? = vs2.scratch_buf[i]?) →
      (∀ j < nn.toNat,
        vsT.scratch_buf[neg_off.toNat + j]? = vs2.scratch_buf[neg_off.toNat + j]?) →
      r_off.toNat ≤ rp.toNat → rp.toNat ≤ h0.scratch_cap.toNat →
      ResBufOk F_cur h0.cur_vars.toNat vsT.scratch_buf rp.toNat r_off.toNat →
      Jtail (rp, r_cnt, w_est, fit, ()) mT) :
    wp Γ Q X (evResLoopsExpr (hp, v, ()) h0.scratch_cap h0.scratch_buf h0.values h0.tmp_lits
      h0.watch_vec res_sz0 neg_off pos_mask neg_mask np nn r_off (h0.cur_vars <<< (1 : Nat))
      lim_cls fit0 gf rg Jtail) mG := by
  dsimp only [evResLoopsExpr]
  have hsc0_lt : h0.scratch_cap.toNat < dimacsBound := by
    have := hsG.cap.scratch_cap_lt; rwa [hscG] at this
  let OuterInv : (BitVec 64 × BitVec 64 × BitVec 64 × Bool × BitVec 64 × BitVec 32 ×
      FullHdr × ArrVals) → Mem 64 → Prop :=
    fun (rp, _rc, _we, _fit, _rs, i, hO, vsO) mO =>
      ElimVarInv F F0 F_cur hp h0 vs0 R hO vsO mO ∧ vsO.arena = vs2.arena ∧
      hO.arena_len = h0.arena_len ∧ hO.cur_vars = h0.cur_vars ∧ hO.scratch_cap = h0.scratch_cap ∧
      (∀ idx < np.toNat, vsO.scratch_buf[idx]? = vs2.scratch_buf[idx]?) ∧
      (∀ idx < nn.toNat,
        vsO.scratch_buf[neg_off.toNat + idx]? = vs2.scratch_buf[neg_off.toNat + idx]?) ∧
      r_off.toNat ≤ rp.toNat ∧ rp.toNat ≤ h0.scratch_cap.toNat ∧
      ResBufOk F_cur h0.cur_vars.toNat vsO.scratch_buf rp.toNat r_off.toNat ∧ i.toNat ≤ np.toNat
  refine wp_while_state (ts := [i64, i64, i64, .bool, i64, i32])
    (α := BitVec 64 × BitVec 64 × BitVec 64 × Bool × BitVec 64 × BitVec 32 × FullHdr × ArrVals)
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, ()))
    (fun s => np.toNat - s.2.2.2.2.2.1.toNat) OuterInv ?_ ?_
  · intro _ hInit
    sym =>
     fsteps_nogrp
     ftactic =>
      exact hInit (r_off, 0#64, 0#64, fit0, res_sz0, 0#32, hG, vsG) mG
        ⟨hsG, harG, halG, hcvG, hscG, hpsG, hnsG, Nat.le_refl _, hr_off_le, .nil, Nat.zero_le _⟩
  · rintro _ ⟨rp, r_cnt, w_est, fit, res_sz, i, hO, vsO⟩ mO
      ⟨hsO, harO, halO, hcvO, hscO, hpsO, hnsO, hr_loO, hr_hiO, hresO, hi_le⟩ hOuter
    rw [Blocks.get_here]; dsimp only
    refine wp_join_state (ts := []) (α := Unit) (fun _ => ()) (fun _ m' => m' = mO) ?_ ?_
    · rintro _ ⟨⟩ m' hm'
      subst m'; rw [Blocks.get_here]
      have hmO_4 := ev_sep_lr4.mpr hsO.mem
      sym =>
       fsteps_nogrp
       ftactic =>
        rename_i mR hmR
        exact hJtail rp r_cnt w_est fit (hO.set_res_sz res_sz) vsO mR
          (ev_set_res_sz hF hsO hmR) harO halO hcvO hscO hpsO hnsO hr_loO hr_hiO hresO
    · intro _ hJout
      sym =>
       fsteps_nogrp
       · ftactic =>
          have hi_lt : i.toNat < np.toNat := by assumption
          have hscr_pO : hO.scratch_buf = h0.scratch_buf :=
            congrArg FullHdrCfg.scratch_buf hsO.frame.cfg
          have hscrlO : vsO.scratch_buf.length = hO.scratch_cap.toNat :=
            hsO.lens .scratch_buf (by decide)
          have hpm_lt : (pos_mask + (i >>> (5 : Nat))).toNat < h0.scratch_cap.toNat := by
            have hsh : (i >>> (5 : Nat)).toNat = i.toNat / 32 := by
              rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
            rw [BitVec.toNat_add, hsh, Nat.mod_eq_of_lt (by unfold dimacsBound at hsc0_lt; omega)]
            omega
          have hmO_s := elimVar_carve_scr hsO
          rw [hscr_pO] at hmO_s
          sym =>
           fsteps_nogrp
           ftactic =>
            let InnerInv : (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 ×
                FullHdr × ArrVals) → Mem 64 → Prop :=
              fun (rpI, _rcI, _weI, _rsI, j, hI, vsI) mI =>
                ElimVarInv F F0 F_cur hp h0 vs0 R hI vsI mI ∧ vsI.arena = vs2.arena ∧
                hI.arena_len = h0.arena_len ∧ hI.cur_vars = h0.cur_vars ∧
                hI.scratch_cap = h0.scratch_cap ∧
                (∀ idx < np.toNat, vsI.scratch_buf[idx]? = vs2.scratch_buf[idx]?) ∧
                (∀ idx < nn.toNat,
                  vsI.scratch_buf[neg_off.toNat + idx]? = vs2.scratch_buf[neg_off.toNat + idx]?) ∧
                r_off.toNat ≤ rpI.toNat ∧ rpI.toNat ≤ h0.scratch_cap.toNat ∧
                ResBufOk F_cur h0.cur_vars.toNat vsI.scratch_buf rpI.toNat r_off.toNat ∧
                j.toNat ≤ nn.toNat
            let PostInnerInv : (BitVec 64 × BitVec 64 × BitVec 64 × Bool × BitVec 64 × BitVec 32 ×
                FullHdr × ArrVals) → Mem 64 → Prop :=
              fun (rpI, _rcI, _weI, _fitI, _rsI, _jI, hI, vsI) mI =>
                ElimVarInv F F0 F_cur hp h0 vs0 R hI vsI mI ∧ vsI.arena = vs2.arena ∧
                hI.arena_len = h0.arena_len ∧ hI.cur_vars = h0.cur_vars ∧
                hI.scratch_cap = h0.scratch_cap ∧
                (∀ idx < np.toNat, vsI.scratch_buf[idx]? = vs2.scratch_buf[idx]?) ∧
                (∀ idx < nn.toNat,
                  vsI.scratch_buf[neg_off.toNat + idx]? = vs2.scratch_buf[neg_off.toNat + idx]?) ∧
                r_off.toNat ≤ rpI.toNat ∧ rpI.toNat ≤ h0.scratch_cap.toNat ∧
                ResBufOk F_cur h0.cur_vars.toNat vsI.scratch_buf rpI.toNat r_off.toNat
            refine wp_join_state (ts := [i64, i64, i64, .bool, i64, i32])
              (α := BitVec 64 × BitVec 64 × BitVec 64 × Bool × BitVec 64 × BitVec 32 ×
                FullHdr × ArrVals)
              (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, ()))
              PostInnerInv ?_ ?_
            · rintro _ ⟨rpI, rcI, weI, fitI, rsI, _jI, hI, vsI⟩ mI
                ⟨hsI, harI, halI, hcvI, hscI, hpsI, hnsI, hr_loI, hr_hiI, hresI⟩
              rw [Blocks.get_here]; dsimp only
              have hi1_nat : (i + 1#32).toNat = i.toNat + 1 := by
                rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by unfold dimacsBound at hsc0_lt; omega)]
              sym =>
               fsteps_nogrp
               ftactic =>
                exact hOuter (rpI, rcI, weI, fitI, rsI, i + 1#32, hI, vsI) mI (by dsimp only; omega)
                  ⟨hsI, harI, halI, hcvI, hscI, hpsI, hnsI, hr_loI, hr_hiI, hresI, by omega⟩
            · intro _ hJpi
              refine wp_while_state (ts := [i64, i64, i64, i64, i32])
                (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 ×
                  FullHdr × ArrVals)
                (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, ()))
                (fun s => nn.toNat - s.2.2.2.2.1.toNat) InnerInv ?_ ?_
              · intro _ hInInit
                sym =>
                 fsteps_nogrp
                 ftactic =>
                  exact hInInit (rp, r_cnt, w_est, res_sz, 0#32, hO, vsO) mO
                    ⟨hsO, harO, halO, hcvO, hscO, hpsO, hnsO, hr_loO, hr_hiO, hresO, Nat.zero_le _⟩
              · rintro _ ⟨rpI, rcI, weI, rsI, j, hI, vsI⟩ mI
                  ⟨hsI, harI, halI, hcvI, hscI, hpsI, hnsI, hr_loI, hr_hiI, hresI, hj_le⟩ hInner
                rw [Blocks.get_here]; dsimp only
                sym =>
                 fsteps_nogrp
                 · ftactic =>
                    have hj_lt : j.toNat < nn.toNat := by assumption
                    have hscr_pI : hI.scratch_buf = h0.scratch_buf :=
                      congrArg FullHdrCfg.scratch_buf hsI.frame.cfg
                    have hscrlI : vsI.scratch_buf.length = hI.scratch_cap.toNat :=
                      hsI.lens .scratch_buf (by decide)
                    have hnm_lt : (neg_mask + (j >>> (5 : Nat))).toNat < h0.scratch_cap.toNat := by
                      have hsh : (j >>> (5 : Nat)).toNat = j.toNat / 32 := by
                        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                      rw [BitVec.toNat_add, hsh,
                        Nat.mod_eq_of_lt (by unfold dimacsBound at hsc0_lt; omega)]
                      omega
                    have hmI_s := elimVar_carve_scr hsI
                    rw [hscr_pI] at hmI_s
                    sym =>
                     fsteps_nogrp
                     ftactic =>
                      refine wp_join_state (ts := [.bool]) (α := Bool) (fun x => (x, ()))
                        (fun _ m' => m' = mI) ?_ ?_
                      · rintro _ need_pair m' hm'
                        subst m'; rw [Blocks.get_here]; dsimp only
                        have hj1_nat : (j + 1#32).toNat = j.toNat + 1 := by
                          rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt (by unfold dimacsBound at hsc0_lt; omega)]
                        let PostPairInv : (BitVec 64 × BitVec 64 × BitVec 64 × Bool × BitVec 64 ×
                            BitVec 32 × FullHdr × ArrVals) → Mem 64 → Prop :=
                          fun (rpP, _rcP, _weP, _fitP, _rsP, jP, hP, vsP) mP =>
                            ElimVarInv F F0 F_cur hp h0 vs0 R hP vsP mP ∧ vsP.arena = vs2.arena ∧
                            hP.arena_len = h0.arena_len ∧ hP.cur_vars = h0.cur_vars ∧
                            hP.scratch_cap = h0.scratch_cap ∧
                            (∀ idx < np.toNat, vsP.scratch_buf[idx]? = vs2.scratch_buf[idx]?) ∧
                            (∀ idx < nn.toNat,
                              vsP.scratch_buf[neg_off.toNat + idx]? =
                                vs2.scratch_buf[neg_off.toNat + idx]?) ∧
                            r_off.toNat ≤ rpP.toNat ∧ rpP.toNat ≤ h0.scratch_cap.toNat ∧
                            ResBufOk F_cur h0.cur_vars.toNat vsP.scratch_buf rpP.toNat r_off.toNat ∧
                            jP = j
                        refine wp_join_state (ts := [i64, i64, i64, .bool, i64, i32])
                          (α := BitVec 64 × BitVec 64 × BitVec 64 × Bool × BitVec 64 × BitVec 32 ×
                            FullHdr × ArrVals)
                          (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1,
                            s.2.2.2.2.2.1, ()))
                          PostPairInv ?_ ?_
                        · rintro _ ⟨rpP, rcP, weP, _fitP, rsP, jP, hP, vsP⟩ mP
                            ⟨hsP, harP, halP, hcvP, hscP, hpsP, hnsP, hr_loP, hr_hiP, hresP, hjeq⟩
                          subst hjeq; rw [Blocks.get_here]; dsimp only
                          sym =>
                           fsteps_nogrp
                           ftactic =>
                            exact hInner (rpP, rcP, weP, rsP, jP + 1#32, hP, vsP) mP
                              (by dsimp only; omega)
                              ⟨hsP, harP, halP, hcvP, hscP, hpsP, hnsP, hr_loP, hr_hiP, hresP,
                               by omega⟩
                        · intro _ hJpair
                          cases need_pair with
                          | false =>
                            sym =>
                             fsteps_nogrp
                             ftactic =>
                              exact hJpair (rpI, rcI, weI, fit, rsI, j, hI, vsI) mI
                                ⟨hsI, harI, halI, hcvI, hscI, hpsI, hnsI, hr_loI, hr_hiI, hresI,
                                 rfl⟩
                          | true =>
                            sym =>
                             fsteps_nogrp
                             ftactic =>
                              let PostGenInv : (BitVec 64 × BitVec 64 × BitVec 64 × Bool ×
                                  BitVec 32 × FullHdr × ArrVals) → Mem 64 → Prop :=
                                fun (rpP, _rcP, _weP, _fitP, jP, hP, vsP) mP =>
                                  ElimVarInv F F0 F_cur hp h0 vs0 R hP vsP mP ∧
                                  vsP.arena = vs2.arena ∧ hP.arena_len = h0.arena_len ∧
                                  hP.cur_vars = h0.cur_vars ∧ hP.scratch_cap = h0.scratch_cap ∧
                                  (∀ idx < np.toNat,
                                    vsP.scratch_buf[idx]? = vs2.scratch_buf[idx]?) ∧
                                  (∀ idx < nn.toNat,
                                    vsP.scratch_buf[neg_off.toNat + idx]? =
                                      vs2.scratch_buf[neg_off.toNat + idx]?) ∧
                                  r_off.toNat ≤ rpP.toNat ∧ rpP.toNat ≤ h0.scratch_cap.toNat ∧
                                  ResBufOk F_cur h0.cur_vars.toNat vsP.scratch_buf
                                    rpP.toNat r_off.toNat ∧ jP = j
                              refine wp_join_state (ts := [i64, i64, i64, .bool, i32])
                                (α := BitVec 64 × BitVec 64 × BitVec 64 × Bool × BitVec 32 ×
                                  FullHdr × ArrVals)
                                (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, ()))
                                PostGenInv ?_ ?_
                              · rintro _ ⟨rpP, rcP, weP, fitP, jP, hP, vsP⟩ mP
                                  ⟨hsP, harP, halP, hcvP, hscP, hpsP, hnsP, hr_loP, hr_hiP,
                                   hresP, hjeq⟩
                                subst hjeq; rw [Blocks.get_here]; dsimp only
                                exact hJpair (rpP, rcP, weP, fitP, rsI + 1#64, jP, hP, vsP) mP
                                  ⟨hsP, harP, halP, hcvP, hscP, hpsP, hnsP, hr_loP, hr_hiP, hresP,
                                   rfl⟩
                              · intro _ hJgen
                                have hnoj_eq : (neg_off + j).toNat = neg_off.toNat + j.toNat := by
                                  rw [BitVec.toNat_add,
                                    Nat.mod_eq_of_lt (by unfold dimacsBound at hsc0_lt; omega)]
                                sym =>
                                 fsteps_nogrp
                                 ftactic =>
                                  have hpc_ok : BveEntryOk F_cur hI.cur_vars.toNat
                                      hI.arena_len.toNat vsI.arena (2 * v.toNat)
                                      (vsI.scratch_buf[i.toNat]'(by rw [hscrlI, hscI]; omega)) :=
                                    by
                                    rw [hcvI, halI, harI]
                                    have h1 := hpos2 i.toNat hi_lt
                                    rw [← hpsI i.toNat hi_lt,
                                      List.getElem?_eq_getElem (by rw [hscrlI, hscI]; omega),
                                      Option.getD_some] at h1
                                    exact h1
                                  have hnc_ok : BveEntryOk F_cur hI.cur_vars.toNat
                                      hI.arena_len.toNat vsI.arena (2 * v.toNat + 1)
                                      (vsI.scratch_buf[(neg_off + j).toNat]'(by
                                        rw [hscrlI, hscI]; omega)) := by
                                    rw [hcvI, halI, harI]
                                    have h1 := hneg2 j.toNat hj_lt
                                    rw [← hnsI j.toNat hj_lt, ← hnoj_eq,
                                      List.getElem?_eq_getElem (by rw [hscrlI, hscI]; omega),
                                      Option.getD_some] at h1
                                    exact h1
                                  refine elimVar_call_gen_pair hF hGP hsI
                                    (by rw [hcvI]; exact hv0) hpc_ok
                                    (by simpa only [hnoj_eq] using hnc_ok) ?_
                                  intro gp_ok rlen vsP mP hrl_le hsP harP hscrP hgp_post
                                  have hpsP : ∀ idx < np.toNat,
                                      vsP.scratch_buf[idx]? = vs2.scratch_buf[idx]? :=
                                    fun idx hi => (congrArg (·[idx]?) hscrP).trans (hpsI idx hi)
                                  have hnsP : ∀ idx < nn.toNat,
                                      vsP.scratch_buf[neg_off.toNat + idx]? =
                                        vs2.scratch_buf[neg_off.toNat + idx]? :=
                                    fun idx hj =>
                                      (congrArg (·[neg_off.toNat + idx]?) hscrP).trans (hnsI idx hj)
                                  cases gp_ok with
                                  | false =>
                                    sym =>
                                     fsteps_nogrp
                                     ftactic =>
                                      exact hJgen (rpI, rcI, weI, fit, j, _, vsP) mP
                                        ⟨hsP, harP.trans harI, halI, hcvI, hscI, hpsP, hnsP,
                                         hr_loI, hr_hiI, hscrP ▸ hresI, rfl⟩
                                  | true =>
                                    obtain ⟨htmp_lt, htmp_nd, htmp_ent⟩ := hgp_post rfl
                                    have hmP_4 := ev_sep_lr4.mpr hsP.mem
                                    sym =>
                                     fsteps_nogrp
                                     · ftactic =>
                                        rename_i mU1 hmU1 mU2 hmU2
                                        have hrl0 : rlen = 0#64 := by assumption
                                        have hnil_ent : (cnfOfClauses F_cur).EntailsClause
                                            (cnfClause []) := by simpa [hrl0] using htmp_ent
                                        obtain ⟨hu, hf0⟩ :=
                                          elimVar_unsat_of_empty_clause hsP.wit hnil_ent
                                        exact elimVar_finish hQ
                                          (ev_set_res_sz_inc hF hsP hu hmU2) 20#64
                                          (Or.inr (Or.inr rfl)) (fun _ => hf0)
                                     · ftactic =>
                                        have hrl1 : rlen = 1#64 := by assumption
                                        subst hrl1
                                        refine ev_res_unit_wp (rsI := rsI) hF hAsn hsP hv0
                                          (harP.trans harI) halI hcvI hscI hpsP hnsP
                                          (hscrP ▸ hresI) htmp_lt htmp_ent hQ ?_
                                        intro hU vsU mU hsU harU halU hcvU hscU hpsU hnsU hresU
                                        exact hInner (rpI, rcI, weI, rsI + 1#64, j + 1#32, hU, vsU)
                                          mU (by dsimp only; omega)
                                          ⟨hsU, harU, halU, hcvU, hscU, hpsU, hnsU, hr_loI, hr_hiI,
                                           hresU, by omega⟩
                                     · ftactic =>
                                        exact hJpi (rpI, rcI + 1#64, weI, false, rsI + 1#64, j, _,
                                          vsP) mP
                                          ⟨hsP, harP.trans harI, halI, hcvI, hscI, hpsP, hnsP,
                                           hr_loI, hr_hiI, hscrP ▸ hresI⟩
                                     · ftactic =>
                                        exact hJpi (rpI, rcI + 1#64, weI, false, rsI + 1#64, j, _,
                                          vsP) mP
                                          ⟨hsP, harP.trans harI, halI, hcvI, hscI, hpsP, hnsP,
                                           hr_loI, hr_hiI, hscrP ▸ hresI⟩
                                     · ftactic =>
                                        exact hJpi (rpI, rcI + 1#64, weI, false, rsI + 1#64, j, _,
                                          vsP) mP
                                          ⟨hsP, harP.trans harI, halI, hcvI, hscI, hpsP, hnsP,
                                           hr_loI, hr_hiI, hscrP ▸ hresI⟩
                                     · ftactic =>
                                        have hrl_le100 : rlen.toNat ≤ 100 := by
                                          have : ¬ (100 : BitVec 64).toNat < rlen.toNat := by
                                            assumption
                                          change ¬ 100 < rlen.toNat at this; omega
                                        have hrp_fit :
                                            rpI.toNat + 1 + rlen.toNat ≤ h0.scratch_cap.toNat := by
                                          have hc_fit : ¬ h0.scratch_cap.toNat <
                                              (rpI.toNat + (1#64 : BitVec 64).toNat +
                                                rlen.toNat) % 2 ^ 64 := by assumption
                                          change ¬ h0.scratch_cap.toNat <
                                            (rpI.toNat + 1 + rlen.toNat) % 2 ^ 64 at hc_fit
                                          unfold dimacsBound at hsc0_lt; omega
                                        refine ev_res_copy_wp hsP hrl_le hrl_le100 hrp_fit hsc0_lt
                                          hno_bd hnp_le hr_loI hr_hiI (harP.trans harI) hcvI
                                          hscI hpsP hnsP (hscrP ▸ hresI) htmp_lt htmp_nd htmp_ent
                                          ?_
                                        intro rp' we' vs' m' hs' har' hps' hns' hlo' hhi' hres'
                                        exact hJgen (rp', rcI + 1#64, we', fit, j, _, vs') m'
                                          ⟨hs', har', halI, hcvI, hscI, hps', hns', hlo', hhi',
                                           hres', rfl⟩
                      · intro _ hJnp
                        cases gf with
                        | false =>
                          sym =>
                           fsteps_nogrp
                           ftactic => exact rfl
                        | true =>
                          sym =>
                           fsteps_nogrp
                           ftactic =>
                            refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
                              (fun _ m' => m' = mI) ?_ ?_
                            · rintro _ _ m' hm'
                              subst m'; rw [Blocks.get_here]
                              sym =>
                               fsteps_nogrp
                               · ftactic => exact rfl
                               · ftactic => exact rfl
                            · intro _ hJrg
                              cases rg with
                              | false =>
                                sym =>
                                 fsteps_nogrp
                                 ftactic => exact rfl
                              | true =>
                                sym =>
                                 fsteps_nogrp
                                 ftactic =>
                                  refine wp_join_state (ts := [.bool]) (α := Bool)
                                    (fun x => (x, ()))
                                    (fun _ m' => m' = mI) ?_ ?_
                                  · rintro _ _ m' hm'
                                    subst m'; rw [Blocks.get_here]
                                    sym =>
                                     fsteps_nogrp
                                     ftactic => exact rfl
                                  · intro _ hJor
                                    sym =>
                                     fsteps_nogrp
                                     · ftactic => exact rfl
                                     · ftactic => exact rfl
                                     · ftactic => exact rfl
                 · ftactic =>
                    exact hJpi (rpI, rcI, weI, fit, rsI, j, hI, vsI) mI
                      ⟨hsI, harI, halI, hcvI, hscI, hpsI, hnsI, hr_loI, hr_hiI, hresI⟩
       · ftactic => exact hJout () mO rfl
       · ftactic => exact hJout () mO rfl

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
