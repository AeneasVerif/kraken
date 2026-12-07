/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarResC0Sat
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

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
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Sub-Block Expressions (`@[expose] public def`) -/

@[expose] public def evResUnitBodyExpr (hp vals cv2 rs1 : BitVec 64) (ul : BitVec 32)
    (J466 : Cont []) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ul, ())) fun p1 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool rfl) (Arg.var p1.fst, Arg.var cv2, ()))
    fun p2 => Expr.jnz (Arg.var p2.fst)
    (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ul, ())) fun p3 =>
    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var vals, Arg.var p3.fst, ())) fun p4 =>
    Expr.load i8 (Arg.var p4.fst) fun ld_v =>
    Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm 0, ())) fun p5 =>
    Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var ld_v, ())) fun p6 =>
    Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var p5.fst, ())) fun p7 =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.slt i32 Ty.bool rfl) (Arg.var p6.fst, Arg.var p7.fst, ()))
      fun p8 => Expr.jnz (Arg.var p8.fst)
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 1144, ())) fun p9 =>
      Expr.store (t := i64) (Arg.var rs1) (Arg.var p9.fst)
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 1024, ())) fun p10 =>
      Expr.store (t := i64) (Arg.imm 1) (Arg.var p10.fst) (Expr.ret (Arg.imm 20, ()))))
      (Expr.group (fun _J481 => Blocks.cons (fun (_b : Tup Val []) =>
        Expr.jump J466 ()) Blocks.nil) fun J481 =>
      Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm 0, ())) fun p9 =>
      Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var ld_v, ())) fun p10 =>
      Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var p9.fst, ())) fun p11 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32 Ty.bool rfl)
        (Arg.var p10.fst, Arg.var p11.fst, ())) fun p12 => Expr.jnz (Arg.var p12.fst)
        (Expr.call (as := [i64, i32, i32, i32]) (bs := []) "kissat_assign_at_level"
          (Arg.var hp, Arg.var ul, Arg.imm 4294967295, Arg.imm 0, ()) fun _c =>
          Expr.jump J481.fst ())
        (Expr.jump J481.fst ())))
    (Expr.jump J466 ())

@[expose] public def evResCopyBodyExpr (scr tmp wvec cv2 rlen p_sz : BitVec 64) (sz32 : BitVec 32)
    (fitO c0sat : Bool) (b433 : Tup Val [i64, i64, i64, i64, i64, i32]) (rc1 cls1 : BitVec 64)
    (J451 : Cont [i64, i64, i64, .bool, i64, .bool, i32]) : Expr Val Cont [i64] :=
  Expr.store (t := i32) (Arg.var sz32) (Arg.var p_sz)
  (Expr.group (fun J496 => Blocks.cons (fun (b497 : Tup Val [i64, i32]) =>
    Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var b497.snd.fst, ())) fun p1 =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool rfl) (Arg.var p1.fst, Arg.var rlen, ()))
      fun p2 => Expr.jnz (Arg.var p2.fst)
      (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var b497.snd.fst, ())) fun p3 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p3.fst, Arg.imm 4, ())) fun p4 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmp, Arg.var p4.fst, ())) fun p5 =>
      Expr.load i32 (Arg.var p5.fst) fun ld_l =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var b433.fst, Arg.imm 1, ())) fun p6 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var b497.snd.fst, ())) fun p7 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p6.fst, Arg.var p7.fst, ())) fun p8 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p8.fst, Arg.imm 4, ())) fun p9 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p9.fst, ())) fun p10 =>
      Expr.store (Arg.var ld_l) (Arg.var p10.fst)
      (Expr.group (fun _J509 => Blocks.cons (fun (b510 : Tup Val [i64]) =>
        Expr.let_ (Op.mk (OpCode.add i32) (Arg.var b497.snd.fst, Arg.imm 1, ())) fun p11 =>
        Expr.jump J496.fst (Arg.var b510.fst, Arg.var p11.fst, ())) Blocks.nil) fun J509 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.uge i64 Ty.bool rfl) (Arg.var rlen, Arg.imm 2, ()))
        fun p12 => Expr.jnz (Arg.var p12.fst)
        (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld_l, ())) fun p13 =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool rfl) (Arg.var p13.fst, Arg.var cv2, ()))
          fun p14 => Expr.jnz (Arg.var p14.fst)
          (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld_l, ())) fun p15 =>
          Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1, ())) fun p16 =>
          Expr.let_ (Op.mk (OpCode.shl i64) (Arg.var p15.fst, Arg.var p16.fst, ())) fun p17 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p17.fst, Arg.imm 1, ())) fun p18 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p18.fst, Arg.imm 4, ())) fun p19 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var wvec, Arg.var p19.fst, ())) fun p20 =>
          Expr.load i32 (Arg.var p20.fst) fun ld_w =>
          Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld_w, ())) fun p21 =>
          Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1, ())) fun p22 =>
          Expr.let_ (Op.mk (OpCode.shl i64) (Arg.var p21.fst, Arg.var p22.fst, ())) fun p23 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var b497.fst, Arg.var p23.fst, ())) fun p24 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p24.fst, Arg.imm 4, ())) fun p25 =>
          Expr.jump J509.fst (Arg.var p25.fst, ()))
          (Expr.jump J509.fst (Arg.var b497.fst, ())))
        (Expr.jump J509.fst (Arg.var b497.fst, ()))))
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var b433.fst, Arg.imm 1, ())) fun p26 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p26.fst, Arg.var rlen, ())) fun p27 =>
      Expr.jump J451 (Arg.var p27.fst, Arg.var rc1, Arg.var b497.fst, Arg.var fitO, Arg.var cls1,
        Arg.var c0sat, Arg.var b433.snd.snd.snd.snd.snd.fst, ()))) Blocks.nil) fun J496 =>
  Expr.jump J496.fst (Arg.var b433.snd.snd.fst, Arg.imm 0, ()))

@[expose] public def evResPairExpr (hp scap scr vals tmp wvec cv2 lim_cls : BitVec 64)
    (a_lit c0 c1 : BitVec 32) (fitO c0sat : Bool)
    (b433 : Tup Val [i64, i64, i64, i64, i64, i32])
    (J430 : Cont [i64, i64, i64, .bool, i64, i64, .bool, i32])
    (J432 : Cont [i64, i64, i64, i64, i64, i32])
    (J447 : Cont [i64, i64, i64, .bool, i64, i64, .bool, i32]) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var b433.snd.snd.snd.fst, Arg.imm 1, ())) fun p449 =>
  Expr.call (as := [i64, i32, i32, i32]) (bs := [i32]) "kissat_generate_resolvent_pair_lit"
    (Arg.var hp, Arg.var a_lit, Arg.var c0, Arg.var c1, ()) fun c450 =>
  Expr.group (fun _J451 => Blocks.cons (fun (b452 : Tup Val [i64, i64, i64, .bool, i64, .bool, i32])
    => Expr.jump J447 (Arg.var b452.fst, Arg.var b452.snd.fst, Arg.var b452.snd.snd.fst,
      Arg.var b452.snd.snd.snd.fst, Arg.var p449.fst, Arg.var b452.snd.snd.snd.snd.fst,
      Arg.var b452.snd.snd.snd.snd.snd.fst, Arg.var b452.snd.snd.snd.snd.snd.snd.fst, ()))
    Blocks.nil) fun J451 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i32 Ty.bool rfl) (Arg.var c450.fst, Arg.imm 0, ()))
    fun p453 => Expr.jnz (Arg.var p453.fst)
    (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var b433.snd.snd.snd.snd.fst, Arg.imm 1, ()))
      fun p454 =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl)
      (Arg.var p454.fst, Arg.var lim_cls, ())) fun p455 => Expr.jnz (Arg.var p455.fst)
      (Expr.jump J430 (Arg.var b433.fst, Arg.var b433.snd.fst, Arg.var b433.snd.snd.fst,
        Arg.imm false, Arg.var p449.fst, Arg.var p454.fst, Arg.var c0sat,
        Arg.var b433.snd.snd.snd.snd.snd.fst, ()))
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 192, ())) fun p456 =>
      Expr.load i64 (Arg.var p456.fst) fun rlen =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var rlen, Arg.imm 0, ()))
        fun p458 => Expr.jnz (Arg.var p458.fst)
        (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 1144, ())) fun p459 =>
        Expr.store (Arg.var p449.fst) (Arg.var p459.fst)
        (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 1024, ())) fun p460 =>
        Expr.store (t := i64) (Arg.imm 1) (Arg.var p460.fst) (Expr.ret (Arg.imm 20, ()))))
        (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var rlen, Arg.imm 1, ()))
          fun p461 => Expr.jnz (Arg.var p461.fst)
          (Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 0, ())) fun p462 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p462.fst, Arg.imm 4, ())) fun p463 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmp, Arg.var p463.fst, ())) fun p464 =>
          Expr.load i32 (Arg.var p464.fst) fun ul =>
          Expr.group (fun _J466 => Blocks.cons (fun (_b : Tup Val []) =>
            Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32 Ty.bool rfl)
              (Arg.var c450.fst, Arg.imm 2, ())) fun p468 => Expr.jnz (Arg.var p468.fst)
              (Expr.jump J430 (Arg.var b433.fst, Arg.var b433.snd.fst, Arg.var b433.snd.snd.fst,
                Arg.var fitO, Arg.var p449.fst, Arg.var p454.fst, Arg.imm true,
                Arg.var b433.snd.snd.snd.snd.snd.fst, ()))
              (Expr.let_ (Op.mk (OpCode.add i32)
                (Arg.var b433.snd.snd.snd.snd.snd.fst, Arg.imm 1, ())) fun p469 =>
              Expr.jump J432 (Arg.var b433.fst, Arg.var b433.snd.fst, Arg.var b433.snd.snd.fst,
                Arg.var p449.fst, Arg.var p454.fst, Arg.var p469.fst, ()))) Blocks.nil)
            fun J466 => evResUnitBodyExpr hp vals cv2 p449.fst ul J466.fst)
          (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var b433.snd.fst, Arg.imm 1, ())) fun p488 =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl) (Arg.var rlen, Arg.imm 100, ()))
            fun p489 => Expr.jnz (Arg.var p489.fst)
            (Expr.jump J430 (Arg.var b433.fst, Arg.var p488.fst, Arg.var b433.snd.snd.fst,
              Arg.imm false, Arg.var p449.fst, Arg.var p454.fst, Arg.var c0sat,
              Arg.var b433.snd.snd.snd.snd.snd.fst, ()))
            (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var b433.fst, Arg.imm 1, ())) fun p490 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p490.fst, Arg.var rlen, ())) fun p491 =>
            Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl)
              (Arg.var p491.fst, Arg.var scap, ())) fun p492 => Expr.jnz (Arg.var p492.fst)
              (Expr.jump J430 (Arg.var b433.fst, Arg.var p488.fst, Arg.var b433.snd.snd.fst,
                Arg.imm false, Arg.var p449.fst, Arg.var p454.fst, Arg.var c0sat,
                Arg.var b433.snd.snd.snd.snd.snd.fst, ()))
              (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var b433.fst, Arg.imm 4, ())) fun p493 =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p493.fst, ())) fun p494 =>
              Expr.let_ (Op.mk (OpCode.trunc 64 32) (Arg.var rlen, ())) fun p495 =>
              evResCopyBodyExpr scr tmp wvec cv2 rlen p494.fst p495.fst fitO c0sat b433
                p488.fst p454.fst J451.fst))))))
    (Expr.jump J451.fst (Arg.var b433.fst, Arg.var b433.snd.fst, Arg.var b433.snd.snd.fst,
      Arg.var fitO, Arg.var b433.snd.snd.snd.snd.fst, Arg.var c0sat,
      Arg.var b433.snd.snd.snd.snd.snd.fst, ()))

@[expose] public def evResInnerLoopExpr (hp scap scr vals tmp wvec ar cv2 lim_cls : BitVec 64)
    (a_lit b_off b_n b_mask gr c0 : BitVec 32) (gf c0sat : Bool)
    (b413 : Tup Val [i64, i64, i64, .bool, i64, i64, i32])
    (J420 : Cont [i64, i64, i64, .bool, i64, i64]) : Expr Val Cont [i64] :=
  Expr.group (fun _J430 => Blocks.cons
    (fun (b431 : Tup Val [i64, i64, i64, .bool, i64, i64, .bool, i32]) =>
      Expr.jump J420 (Arg.var b431.fst, Arg.var b431.snd.fst, Arg.var b431.snd.snd.fst,
        Arg.var b431.snd.snd.snd.fst, Arg.var b431.snd.snd.snd.snd.fst,
        Arg.var b431.snd.snd.snd.snd.snd.fst, ())) Blocks.nil) fun J430 =>
  Expr.group (fun J432 => Blocks.cons
    (fun (b433 : Tup Val [i64, i64, i64, i64, i64, i32]) =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i32 Ty.bool rfl)
        (Arg.var b433.snd.snd.snd.snd.snd.fst, Arg.var b_n, ())) fun p434 =>
      Expr.jnz (Arg.var p434.fst)
        (Expr.jnz (Arg.var b413.snd.snd.snd.fst)
          (Expr.jnz (Arg.var c0sat)
            (Expr.jump J430.fst (Arg.var b433.fst, Arg.var b433.snd.fst, Arg.var b433.snd.snd.fst,
              Arg.var b413.snd.snd.snd.fst, Arg.var b433.snd.snd.snd.fst,
              Arg.var b433.snd.snd.snd.snd.fst, Arg.var c0sat,
              Arg.var b433.snd.snd.snd.snd.snd.fst, ()))
            (Expr.group (fun _J435 => Blocks.cons (fun (b436 : Tup Val [.bool]) =>
              Expr.group (fun _J437 => Blocks.cons
                (fun (b438 : Tup Val [i64, i64, i64, .bool, i64, i64, .bool, i32]) =>
                  Expr.let_ (Op.mk (OpCode.add i32)
                    (Arg.var b438.snd.snd.snd.snd.snd.snd.snd.fst, Arg.imm 1, ())) fun p439 =>
                  Expr.jump J432.fst (Arg.var b438.fst, Arg.var b438.snd.fst,
                    Arg.var b438.snd.snd.fst, Arg.var b438.snd.snd.snd.snd.fst,
                    Arg.var b438.snd.snd.snd.snd.snd.fst, Arg.var p439.fst, ())) Blocks.nil)
                fun J437 =>
              Expr.jnz (Arg.var b436.fst)
                (Expr.let_ (Op.mk (OpCode.add i32)
                  (Arg.var b_off, Arg.var b433.snd.snd.snd.snd.snd.fst, ())) fun p440 =>
                Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p440.fst, ())) fun p441 =>
                Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p441.fst, Arg.imm 4, ())) fun p442 =>
                Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p442.fst, ())) fun p443 =>
                Expr.load i32 (Arg.var p443.fst) fun c1 =>
                Expr.group (fun _J445 => Blocks.cons (fun (b446 : Tup Val [.bool]) =>
                  Expr.group (fun _J447 => Blocks.cons
                    (fun (b448 : Tup Val [i64, i64, i64, .bool, i64, i64, .bool, i32]) =>
                      Expr.jump J437.fst (Arg.var b448.fst, Arg.var b448.snd.fst,
                        Arg.var b448.snd.snd.fst, Arg.var b448.snd.snd.snd.fst,
                        Arg.var b448.snd.snd.snd.snd.fst, Arg.var b448.snd.snd.snd.snd.snd.fst,
                        Arg.var b448.snd.snd.snd.snd.snd.snd.fst,
                        Arg.var b448.snd.snd.snd.snd.snd.snd.snd.fst, ())) Blocks.nil) fun J447 =>
                  Expr.jnz (Arg.var b446.fst)
                    (Expr.jump J447.fst (Arg.var b433.fst, Arg.var b433.snd.fst,
                      Arg.var b433.snd.snd.fst, Arg.var b413.snd.snd.snd.fst,
                      Arg.var b433.snd.snd.snd.fst, Arg.var b433.snd.snd.snd.snd.fst,
                      Arg.var c0sat, Arg.var b433.snd.snd.snd.snd.snd.fst, ()))
                    (evResPairExpr hp scap scr vals tmp wvec cv2 lim_cls a_lit c0 c1
                      b413.snd.snd.snd.fst c0sat b433 J430.fst J432.fst J447.fst)) Blocks.nil)
                  fun J445 =>
                Expr.let_ (Op.mk (OpCode.and i32) (Arg.var c1, Arg.imm 2147483648, ())) fun p529 =>
                Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32 Ty.bool rfl)
                  (Arg.var p529.fst, Arg.imm 0, ())) fun p530 => Expr.jnz (Arg.var p530.fst)
                  (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var c1, ())) fun p531 =>
                  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p531.fst, Arg.imm 4, ())) fun p532 =>
                  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ar, Arg.var p532.fst, ())) fun p533 =>
                  Expr.load i32 (Arg.var p533.fst) fun hdr1 =>
                  Expr.let_ (Op.mk (OpCode.and i32) (Arg.var hdr1, Arg.imm 524288, ())) fun p535 =>
                  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i32 Ty.bool rfl)
                    (Arg.var p535.fst, Arg.imm 0, ())) fun p536 => Expr.jnz (Arg.var p536.fst)
                    (Expr.jump J445.fst (Arg.imm true, ()))
                    (Expr.jump J445.fst (Arg.imm false, ())))
                  (Expr.jump J445.fst (Arg.imm false, ())))
                (Expr.jump J437.fst (Arg.var b433.fst, Arg.var b433.snd.fst,
                  Arg.var b433.snd.snd.fst, Arg.var b413.snd.snd.snd.fst,
                  Arg.var b433.snd.snd.snd.fst, Arg.var b433.snd.snd.snd.snd.fst,
                  Arg.var c0sat, Arg.var b433.snd.snd.snd.snd.snd.fst, ()))) Blocks.nil)
              fun J435 =>
            Expr.jnz (Arg.var gf)
              (Expr.let_ (Op.mk (OpCode.lshr i32)
                (Arg.var b433.snd.snd.snd.snd.snd.fst, Arg.imm 5, ())) fun p537 =>
              Expr.let_ (Op.mk (OpCode.add i32) (Arg.var b_mask, Arg.var p537.fst, ())) fun p538 =>
              Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p538.fst, ())) fun p539 =>
              Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p539.fst, Arg.imm 4, ())) fun p540 =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p540.fst, ())) fun p541 =>
              Expr.load i32 (Arg.var p541.fst) fun ld542 =>
              Expr.let_ (Op.mk (OpCode.and i32)
                (Arg.var b433.snd.snd.snd.snd.snd.fst, Arg.imm 31, ())) fun p543 =>
              Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var ld542, Arg.var p543.fst, ())) fun p544 =>
              Expr.let_ (Op.mk (OpCode.and i32) (Arg.var p544.fst, Arg.imm 1, ())) fun p545 =>
              Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i32 Ty.bool rfl)
                (Arg.var p545.fst, Arg.imm 0, ())) fun p546 =>
              Expr.group (fun _J547 => Blocks.cons (fun (b548 : Tup Val [i32]) =>
                Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i32 Ty.bool rfl)
                  (Arg.var b548.fst, Arg.imm 0, ())) fun p549 =>
                Expr.jump J435.fst (Arg.var p549.fst, ())) Blocks.nil) fun J547 =>
              Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32 Ty.bool rfl)
                (Arg.var gr, Arg.imm 2, ())) fun p550 => Expr.jnz (Arg.var p550.fst)
                (Expr.let_ (Op.mk (OpCode.ofBool 32) (Arg.var p546.fst, ())) fun p551 =>
                Expr.jump J547.fst (Arg.var p551.fst, ()))
                (Expr.let_ (Op.mk (OpCode.not Ty.bool) (Arg.var p546.fst, ())) fun p552 =>
                Expr.let_ (Op.mk (OpCode.ofBool 32) (Arg.var p552.fst, ())) fun p553 =>
                Expr.jump J547.fst (Arg.var p553.fst, ())))
              (Expr.jump J435.fst (Arg.imm true, ()))))
          (Expr.jump J430.fst (Arg.var b433.fst, Arg.var b433.snd.fst, Arg.var b433.snd.snd.fst,
            Arg.var b413.snd.snd.snd.fst, Arg.var b433.snd.snd.snd.fst,
            Arg.var b433.snd.snd.snd.snd.fst, Arg.var c0sat,
            Arg.var b433.snd.snd.snd.snd.snd.fst, ())))
        (Expr.jump J430.fst (Arg.var b433.fst, Arg.var b433.snd.fst, Arg.var b433.snd.snd.fst,
          Arg.var b413.snd.snd.snd.fst, Arg.var b433.snd.snd.snd.fst,
          Arg.var b433.snd.snd.snd.snd.fst, Arg.var c0sat,
          Arg.var b433.snd.snd.snd.snd.snd.fst, ()))) Blocks.nil) fun J432 =>
  Expr.jump J432.fst (Arg.var b413.fst, Arg.var b413.snd.fst, Arg.var b413.snd.snd.fst,
    Arg.var b413.snd.snd.snd.snd.fst, Arg.var b413.snd.snd.snd.snd.snd.fst, Arg.imm 0, ())

@[expose] public def evResMidLoopExpr (hp scap scr vals tmp wvec ar cv2 lim_cls : BitVec 64)
    (a_off a_n a_mask a_lit b_off b_n b_mask : BitVec 32) (gf : Bool)
    (b391 : Tup Val [i64, i64, i64, .bool, i64, i64, i32])
    (J390 : Cont [i64, i64, i64, .bool, i64, i64, i32]) : Expr Val Cont [i64] :=
  Expr.group (fun J412 => Blocks.cons
    (fun (b413 : Tup Val [i64, i64, i64, .bool, i64, i64, i32]) =>
      Expr.group (fun _J414 => Blocks.cons (fun (_b : Tup Val []) =>
        Expr.let_ (Op.mk (OpCode.add i32)
          (Arg.var b391.snd.snd.snd.snd.snd.snd.fst, Arg.imm 1, ())) fun p416 =>
        Expr.jump J390 (Arg.var b413.fst, Arg.var b413.snd.fst, Arg.var b413.snd.snd.fst,
          Arg.var b413.snd.snd.snd.fst, Arg.var b413.snd.snd.snd.snd.fst,
          Arg.var b413.snd.snd.snd.snd.snd.fst, Arg.var p416.fst, ())) Blocks.nil) fun J414 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i32 Ty.bool rfl)
        (Arg.var b413.snd.snd.snd.snd.snd.snd.fst, Arg.var a_n, ())) fun p417 =>
      Expr.jnz (Arg.var p417.fst)
        (Expr.jnz (Arg.var b413.snd.snd.snd.fst)
          (Expr.group (fun _J418 => Blocks.cons (fun (b419 : Tup Val [.bool]) =>
            Expr.group (fun _J420 => Blocks.cons
              (fun (b421 : Tup Val [i64, i64, i64, .bool, i64, i64]) =>
                Expr.let_ (Op.mk (OpCode.add i32)
                  (Arg.var b413.snd.snd.snd.snd.snd.snd.fst, Arg.imm 1, ())) fun p422 =>
                Expr.jump J412.fst (Arg.var b421.fst, Arg.var b421.snd.fst,
                  Arg.var b421.snd.snd.fst, Arg.var b421.snd.snd.snd.fst,
                  Arg.var b421.snd.snd.snd.snd.fst, Arg.var b421.snd.snd.snd.snd.snd.fst,
                  Arg.var p422.fst, ())) Blocks.nil)
              fun J420 =>
            Expr.jnz (Arg.var b419.fst)
              (Expr.let_ (Op.mk (OpCode.add i32)
                (Arg.var a_off, Arg.var b413.snd.snd.snd.snd.snd.snd.fst, ())) fun p423 =>
              Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p423.fst, ())) fun p424 =>
              Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p424.fst, Arg.imm 4, ())) fun p425 =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p425.fst, ())) fun p426 =>
              Expr.load i32 (Arg.var p426.fst) fun c0 =>
              Expr.group (fun _J428 => Blocks.cons (fun (b429 : Tup Val [.bool]) =>
                evResInnerLoopExpr hp scap scr vals tmp wvec ar cv2 lim_cls a_lit b_off b_n b_mask
                  b391.snd.snd.snd.snd.snd.snd.fst c0 gf b429.fst b413 J420.fst) Blocks.nil)
                fun J428 => evResC0SatExpr hp ar vals scr a_lit c0 J428.fst)
              (Expr.jump J420.fst (Arg.var b413.fst, Arg.var b413.snd.fst,
                Arg.var b413.snd.snd.fst, Arg.var b413.snd.snd.snd.fst,
                Arg.var b413.snd.snd.snd.snd.fst, Arg.var b413.snd.snd.snd.snd.snd.fst, ())))
            Blocks.nil) fun J418 =>
          Expr.jnz (Arg.var gf)
            (Expr.let_ (Op.mk (OpCode.lshr i32)
              (Arg.var b413.snd.snd.snd.snd.snd.snd.fst, Arg.imm 5, ())) fun p688 =>
            Expr.let_ (Op.mk (OpCode.add i32) (Arg.var a_mask, Arg.var p688.fst, ())) fun p689 =>
            Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p689.fst, ())) fun p690 =>
            Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p690.fst, Arg.imm 4, ())) fun p691 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p691.fst, ())) fun p692 =>
            Expr.load i32 (Arg.var p692.fst) fun ld693 =>
            Expr.let_ (Op.mk (OpCode.and i32)
              (Arg.var b413.snd.snd.snd.snd.snd.snd.fst, Arg.imm 31, ())) fun p694 =>
            Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var ld693, Arg.var p694.fst, ())) fun p695 =>
            Expr.let_ (Op.mk (OpCode.and i32) (Arg.var p695.fst, Arg.imm 1, ())) fun p696 =>
            Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i32 Ty.bool rfl)
              (Arg.var p696.fst, Arg.imm 0, ())) fun p697 => Expr.jnz (Arg.var p697.fst)
              (Expr.jump J418.fst (Arg.imm true, ())) (Expr.jump J418.fst (Arg.imm false, ())))
            (Expr.jump J418.fst (Arg.imm true, ())))
          (Expr.jump J414.fst ()))
        (Expr.jump J414.fst ())) Blocks.nil) fun J412 =>
  Expr.jump J412.fst (Arg.var b391.fst, Arg.var b391.snd.fst, Arg.var b391.snd.snd.fst,
    Arg.var b391.snd.snd.snd.fst, Arg.var b391.snd.snd.snd.snd.fst,
    Arg.var b391.snd.snd.snd.snd.snd.fst, Arg.imm 0, ())

@[expose] public def evResGroupsExpr (hp scap scr vals tmp wvec ar res_sz0 r_off cv2
    lim_cls : BitVec 64) (a0_off a0_n a0_mask a0_lit b0_off b0_n b0_mask b0_lit ngroups : BitVec 32)
    (fit0 gf : Bool) (Jtail : Cont [i64, i64, i64, .bool]) : Expr Val Cont [i64] :=
  Expr.group (fun J390 => Blocks.cons
    (fun (b391 : Tup Val [i64, i64, i64, .bool, i64, i64, i32]) =>
      Expr.group (fun _J392 => Blocks.cons (fun (_b : Tup Val []) =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 1144, ())) fun p394 =>
        Expr.store (Arg.var b391.snd.snd.snd.snd.fst) (Arg.var p394.fst)
        (Expr.jump Jtail (Arg.var b391.fst, Arg.var b391.snd.fst, Arg.var b391.snd.snd.fst,
          Arg.var b391.snd.snd.snd.fst, ()))) Blocks.nil) fun J392 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i32 Ty.bool rfl)
        (Arg.var b391.snd.snd.snd.snd.snd.snd.fst, Arg.var ngroups, ())) fun p395 =>
      Expr.jnz (Arg.var p395.fst)
        (Expr.jnz (Arg.var b391.snd.snd.snd.fst)
          (Expr.group (fun _J396 => Blocks.cons (fun (b397 : Tup Val [.bool]) =>
            Expr.group (fun _J398 => Blocks.cons (fun (b399 : Tup Val [i32]) =>
              Expr.group (fun _J400 => Blocks.cons (fun (b401 : Tup Val [i32]) =>
                Expr.group (fun _J402 => Blocks.cons (fun (b403 : Tup Val [i32]) =>
                  Expr.group (fun _J404 => Blocks.cons (fun (b405 : Tup Val [i32]) =>
                    Expr.group (fun _J406 => Blocks.cons (fun (b407 : Tup Val [i32]) =>
                      Expr.group (fun _J408 => Blocks.cons (fun (b409 : Tup Val [i32]) =>
                        Expr.group (fun _J410 => Blocks.cons (fun (b411 : Tup Val [i32]) =>
                          evResMidLoopExpr hp scap scr vals tmp wvec ar cv2 lim_cls
                            b399.fst b401.fst b403.fst b405.fst b407.fst b409.fst b411.fst gf
                            b391 J390.fst) Blocks.nil) fun J410 =>
                        Expr.jnz (Arg.var b397.fst) (Expr.jump J410.fst (Arg.var a0_mask, ()))
                          (Expr.jump J410.fst (Arg.var b0_mask, ()))) Blocks.nil) fun J408 =>
                      Expr.jnz (Arg.var b397.fst) (Expr.jump J408.fst (Arg.var a0_n, ()))
                        (Expr.jump J408.fst (Arg.var b0_n, ()))) Blocks.nil) fun J406 =>
                    Expr.jnz (Arg.var b397.fst) (Expr.jump J406.fst (Arg.var a0_off, ()))
                      (Expr.jump J406.fst (Arg.var b0_off, ()))) Blocks.nil) fun J404 =>
                  Expr.jnz (Arg.var b397.fst) (Expr.jump J404.fst (Arg.var b0_lit, ()))
                    (Expr.jump J404.fst (Arg.var a0_lit, ()))) Blocks.nil) fun J402 =>
                Expr.jnz (Arg.var b397.fst) (Expr.jump J402.fst (Arg.var b0_mask, ()))
                  (Expr.jump J402.fst (Arg.var a0_mask, ()))) Blocks.nil) fun J400 =>
              Expr.jnz (Arg.var b397.fst) (Expr.jump J400.fst (Arg.var b0_n, ()))
                (Expr.jump J400.fst (Arg.var a0_n, ()))) Blocks.nil) fun J398 =>
            Expr.jnz (Arg.var b397.fst) (Expr.jump J398.fst (Arg.var b0_off, ()))
              (Expr.jump J398.fst (Arg.var a0_off, ()))) Blocks.nil) fun J396 =>
          Expr.jnz (Arg.var gf)
            (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32 Ty.bool rfl)
              (Arg.var b391.snd.snd.snd.snd.snd.snd.fst, Arg.imm 1, ())) fun p698 =>
            Expr.jnz (Arg.var p698.fst)
              (Expr.jump J396.fst (Arg.imm true, ())) (Expr.jump J396.fst (Arg.imm false, ())))
            (Expr.jump J396.fst (Arg.imm false, ())))
          (Expr.jump J392.fst ()))
        (Expr.jump J392.fst ())) Blocks.nil) fun J390 =>
  Expr.jump J390.fst (Arg.var r_off, Arg.imm 0, Arg.imm 0, Arg.var fit0, Arg.var res_sz0,
    Arg.imm 0, Arg.imm 0, ())

@[expose] public def evResLoopsExpr (hp scap scr vals tmp wvec ar res_sz0 r_off cv2
    lim_cls : BitVec 64) (pl nl np nn neg_off pos_mask neg_mask : BitVec 32)
    (fit0 swap0 gf rg : Bool) (Jtail : Cont [i64, i64, i64, .bool]) : Expr Val Cont [i64] :=
  Expr.group (fun _J372 => Blocks.cons (fun (b373 : Tup Val [i32]) =>
    Expr.group (fun _J374 => Blocks.cons (fun (b375 : Tup Val [i32]) =>
      Expr.group (fun _J376 => Blocks.cons (fun (b377 : Tup Val [i32]) =>
        Expr.group (fun _J378 => Blocks.cons (fun (b379 : Tup Val [i32]) =>
          Expr.group (fun _J380 => Blocks.cons (fun (b381 : Tup Val [i32]) =>
            Expr.group (fun _J382 => Blocks.cons (fun (b383 : Tup Val [i32]) =>
              Expr.group (fun _J384 => Blocks.cons (fun (b385 : Tup Val [i32]) =>
                Expr.group (fun _J386 => Blocks.cons (fun (b387 : Tup Val [i32]) =>
                  Expr.group (fun _J388 => Blocks.cons (fun (b389 : Tup Val [i32]) =>
                    evResGroupsExpr hp scap scr vals tmp wvec ar res_sz0 r_off cv2 lim_cls
                      b373.fst b375.fst b377.fst b379.fst b381.fst b383.fst b385.fst b387.fst
                      b389.fst fit0 gf Jtail) Blocks.nil) fun J388 =>
                  Expr.jnz (Arg.var gf)
                    (Expr.group (fun _J699 => Blocks.cons (fun (b700 : Tup Val [i32]) =>
                      Expr.jump J388.fst (Arg.var b700.fst, ())) Blocks.nil) fun J699 =>
                    Expr.jnz (Arg.var rg) (Expr.jump J699.fst (Arg.imm 3, ()))
                      (Expr.jump J699.fst (Arg.imm 2, ())))
                    (Expr.jump J388.fst (Arg.imm 1, ()))) Blocks.nil) fun J386 =>
                Expr.jnz (Arg.var swap0) (Expr.jump J386.fst (Arg.var pl, ()))
                  (Expr.jump J386.fst (Arg.var nl, ()))) Blocks.nil) fun J384 =>
              Expr.jnz (Arg.var swap0) (Expr.jump J384.fst (Arg.var pos_mask, ()))
                (Expr.jump J384.fst (Arg.var neg_mask, ()))) Blocks.nil) fun J382 =>
            Expr.jnz (Arg.var swap0) (Expr.jump J382.fst (Arg.var np, ()))
              (Expr.jump J382.fst (Arg.var nn, ()))) Blocks.nil) fun J380 =>
          Expr.jnz (Arg.var swap0) (Expr.jump J380.fst (Arg.imm 0, ()))
            (Expr.jump J380.fst (Arg.var neg_off, ()))) Blocks.nil) fun J378 =>
        Expr.jnz (Arg.var swap0) (Expr.jump J378.fst (Arg.var nl, ()))
          (Expr.jump J378.fst (Arg.var pl, ()))) Blocks.nil) fun J376 =>
      Expr.jnz (Arg.var swap0) (Expr.jump J376.fst (Arg.var neg_mask, ()))
        (Expr.jump J376.fst (Arg.var pos_mask, ()))) Blocks.nil) fun J374 =>
    Expr.jnz (Arg.var swap0) (Expr.jump J374.fst (Arg.var nn, ()))
      (Expr.jump J374.fst (Arg.var np, ()))) Blocks.nil) fun J372 =>
  Expr.jnz (Arg.var swap0) (Expr.jump J372.fst (Arg.var neg_off, ()))
    (Expr.jump J372.fst (Arg.imm 0, ()))

/-! ## 2. Pure Helpers, Unit-Resolvent & Copy Sub-Proofs -/

private theorem ev_take1_eq {α : Type} {xs : List α} (h : 0 < xs.length) :
    xs.take 1 = [xs[0]] := by
  cases xs with
  | nil => simp at h
  | cons a tl => rfl

private theorem vals_set_pair_ne_one {vals : List (BitVec 8)} {ul l : Nat}
    (hne : l ≠ ul) (h0 : vals[l]?.getD 0#8 ≠ 1#8) :
    ((vals.set ul 1#8).set (ul ^^^ 1) 0xFF#8)[l]?.getD 0#8 ≠ 1#8 := by
  by_cases h1 : l = ul ^^^ 1
  · subst h1
    by_cases hlt : (ul ^^^ 1) < (vals.set ul 1#8).length
    · rw [List.getElem?_set_self hlt, Option.getD_some]; decide
    · rw [List.getElem?_eq_none (by rw [List.length_set]; omega), Option.getD_none]; decide
  · rw [List.getElem?_set_ne (Ne.symm h1), List.getElem?_set_ne (Ne.symm hne)]
    exact h0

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
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp r_off rpI rs1 : BitVec 64}
    {h0 hP : FullHdr} {vs0 vs2 vsG vsP : ArrVals} {R : Mem 64 → Prop} {mP : Mem 64}
    {Q : Post [i64]} {X : XPost} {J466 : Cont []}
    (hAsn : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith F))
    (hstP : EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rpI hP vsP mP)
    (hcv_pos : 0 < h0.cur_vars.toNat)
    (htmp_lt : ∀ k < (1#64 : BitVec 64).toNat,
      (vsP.tmp_lits[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (htmp_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vsP.tmp_lits.take (1#64 : BitVec 64).toNat).map BitVec.toNat)))
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' elimVarArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      (2048 ≤ h'.scratch_cap.toNat →
        (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat) →
      (∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m')
    (hJ466 : ∀ (hU : FullHdr) (vsU : ArrVals) (mU : Mem 64),
      EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rpI hU vsU mU →
      vsU.arena = vsP.arena →
      (vsU.values = vsP.values ∨
        vsU.values = (vsP.values.set (vsP.tmp_lits[0]?.getD 0#32).toNat 1#8).set
          ((vsP.tmp_lits[0]?.getD 0#32).toNat ^^^ 1) 0xFF#8) →
      J466 () mU) :
    wp Γ Q X (evResUnitBodyExpr hp h0.values (h0.cur_vars <<< (1 : Nat)) rs1
      (vsP.tmp_lits[0]?.getD 0#32) J466) mP := by
  dsimp only [evResUnitBodyExpr]
  have hsP := hstP.inv
  have htmplP : vsP.tmp_lits.length = hP.max_vars.toNat := hsP.lens .tmp_lits (by decide)
  have hvallP : vsP.values.length = 2 * hP.max_vars.toNat := hsP.lens .values (by decide)
  have hmvP : hP.max_vars.toNat < 2 * dimacsBound := hsP.bounds.max_vars_lt
  have hcvP_le : hP.cur_vars.toNat ≤ hP.max_vars.toNat := hsP.bounds.cur_vars_le
  have hcvP_eq := hstP.cv
  have hcvP_pos : 0 < hP.cur_vars.toNat := by rw [hcvP_eq]; exact hcv_pos
  have htmp_pP : hP.tmp_lits = h0.tmp_lits := congrArg FullHdrCfg.tmp_lits hsP.frame.cfg
  have hval_pP : hP.values = h0.values := congrArg FullHdrCfg.values hsP.frame.cfg
  have hmP_tv := elimVar_carve_tmp_val hsP
  rw [htmp_pP, hval_pP] at hmP_tv
  have hcv2_eq : (h0.cur_vars <<< (1 : Nat)).toNat = 2 * h0.cur_vars.toNat := by
    rw [← hcvP_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by unfold dimacsBound at hmvP; omega)]; omega
  have hul_lt0 : (vsP.tmp_lits[0]?.getD 0#32).toNat < 2 * hP.cur_vars.toNat := by
    rw [hcvP_eq]; exact htmp_lt 0 (by decide)
  have hu_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [(vsP.tmp_lits[0]?.getD 0#32).toNat]) := by
    rw [show (1#64 : BitVec 64).toNat = 1 from rfl, ev_take1_eq (by omega)] at htmp_ent
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    simpa using htmp_ent
  have hdom := (hsP.wit.toLevel0 hsP.frame.cur_level_zero).vals_domain _ hul_lt0
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hdom
  sym =>
   fsteps_nogrp
   · ftactic =>
      rename_i mU1 hmU1 mU2 hmU2
      have hneg_u : vsP.values[(vsP.tmp_lits[0]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8 := by
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact (bv8_sext32_slt0_iff hdom).mp (by assumption)
      obtain ⟨hu, hf0⟩ :=
        elimVar_unsat_of_false_unit hsP.wit hsP.frame.cur_level_zero hul_lt0 hneg_u hu_ent
      rw [← htmp_pP, ← hval_pP] at hmU2
      have hsU := ev_set_res_sz_inc_tv hF hsP hu hmU2
      exact hQ 20#64 _ _ _ hsU.frame hsU.bounds hsU.lens hsU.wit hsU.lm hsU.tmk hsU.nodup
        (fun _ => hstP.hhi) hsU.refs_mono (Or.inr (Or.inr rfl)) (fun _ => hf0) hsU.gu23 hsU.mem
   · ftactic =>
      refine wp_join_state (ts := []) (α := FullHdr × ArrVals) (fun _ => ())
        (fun (hU, vsU) mU =>
          EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rpI hU vsU mU ∧
          vsU.arena = vsP.arena ∧
          (vsU.values = vsP.values ∨
            vsU.values = (vsP.values.set (vsP.tmp_lits[0]?.getD 0#32).toNat 1#8).set
              ((vsP.tmp_lits[0]?.getD 0#32).toNat ^^^ 1) 0xFF#8)) ?_ ?_
      · rintro _ ⟨hU, vsU⟩ mU ⟨hstU, harU, hvalU⟩
        rw [Blocks.get_here]
        exact hJ466 hU vsU mU hstU harU hvalU
      · intro _ hJa
        sym =>
         fsteps_nogrp
         · ftactic =>
            have hun : vsP.values[(vsP.tmp_lits[0]?.getD 0#32).toNat]?.getD 0#8 = 0#8 := by
              rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
              exact (bv8_sext32_eq0_iff hdom).mp (by assumption)
            refine elimVar_call_assign_l0 hAsn hsP hul_lt0 hun hu_ent ?_
            intro hA vsA mA hsA harA hscrA hvalA halA hcvA hscA
            have hbhiA : bveHeapIdx hA = bveHeapIdx hP := by simp [bveHeapIdx, hscA]
            exact hJa (hA, vsA) mA
              ⟨⟨hsA, by rw [harA, halA]; exact hstP.refs, halA.trans hstP.alen,
                hcvA.trans hstP.cv, hscA.trans hstP.scap,
                fun idx hi => (congrArg (·[idx]?) hscrA).trans (hstP.pre idx hi),
                by rw [hbhiA, hcvA, hscrA]; exact hstP.hhi,
                hstP.r_lo, hstP.r_hi, hscrA ▸ hstP.res⟩, harA, Or.inr hvalA⟩
         · ftactic => exact hJa (hP, vsP) mP ⟨hstP, rfl, Or.inl rfl⟩

private theorem ev_res_copy_wp {Γ : Env} {F : ElimExtraFrame}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp rlen rpI rcI weI rsI clsI r_off rc1 cls1 : BitVec 64}
    {fitO c0sat : Bool} {j : BitVec 32} {h0 hP : FullHdr} {vs0 vs2 vsG vsP : ArrVals}
    {R : Mem 64 → Prop} {mP : Mem 64} {Q : Post [i64]} {X : XPost}
    {J451 : Cont [i64, i64, i64, .bool, i64, .bool, i32]}
    (hstP : EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rpI hP vsP mP)
    (hrl_le : rlen.toNat ≤ h0.cur_vars.toNat) (hrl_le100 : rlen.toNat ≤ 100)
    (hrp_fit : rpI.toNat + 1 + rlen.toNat ≤ h0.scratch_cap.toNat)
    (hbhi_lt_r : bveHeapIdx h0 < r_off.toNat)
    (htmp_lt : ∀ k < rlen.toNat, (vsP.tmp_lits[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (htmp_nd : ((vsP.tmp_lits.take rlen.toNat).map fun x => x.toNat / 2).Nodup)
    (htmp_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vsP.tmp_lits.take rlen.toNat).map BitVec.toNat)))
    (hJ451 : ∀ (rp' we' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp' hP vs' m' →
      vs'.arena = vsP.arena → vs'.values = vsP.values →
      J451 (rp', rc1, we', fitO, cls1, c0sat, j, ()) m') :
    wp Γ Q X (evResCopyBodyExpr h0.scratch_buf h0.tmp_lits h0.watch_vec
      (h0.cur_vars <<< (1 : Nat)) rlen (h0.scratch_buf + rpI * 4#64) (rlen.setWidth 32)
      fitO c0sat (rpI, rcI, weI, rsI, clsI, j, ()) rc1 cls1 J451) mP := by
  dsimp only [evResCopyBodyExpr]
  have hsP := hstP.inv
  have hsc0_lt : h0.scratch_cap.toNat < dimacsBound := by
    have := hsP.cap.scratch_cap_lt; rwa [hstP.scap] at this
  have hscrlP : vsP.scratch_buf.length = hP.scratch_cap.toNat := hsP.lens .scratch_buf (by decide)
  have htmplP : vsP.tmp_lits.length = hP.max_vars.toNat := hsP.lens .tmp_lits (by decide)
  have hwvlP : vsP.watch_vec.length = 4 * hP.max_vars.toNat := hsP.lens .watch_vec (by decide)
  have hmvP : hP.max_vars.toNat < 2 * dimacsBound := hsP.bounds.max_vars_lt
  have hcvP_le : hP.cur_vars.toNat ≤ hP.max_vars.toNat := hsP.bounds.cur_vars_le
  have hscr_pP : hP.scratch_buf = h0.scratch_buf := congrArg FullHdrCfg.scratch_buf hsP.frame.cfg
  have htmp_pP : hP.tmp_lits = h0.tmp_lits := congrArg FullHdrCfg.tmp_lits hsP.frame.cfg
  have hwv_pP : hP.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hsP.frame.cfg
  have hmP_res := elimVar_carve_res_wr hsP
  rw [hscr_pP, htmp_pP, hwv_pP] at hmP_res
  have hr_loI := hstP.r_lo
  have hr_hiI := hstP.r_hi
  have hcvP_eq := hstP.cv
  have hcvP_nat : hP.cur_vars.toNat = h0.cur_vars.toNat := congrArg BitVec.toNat hcvP_eq
  have hscP_eq := hstP.scap
  have hscP_nat : hP.scratch_cap.toNat = h0.scratch_cap.toNat := congrArg BitVec.toNat hscP_eq
  sym =>
   fsteps_nogrp
   ftactic =>
    rename_i mS0 pk0 hpk0_eq hpk0_len hmS0
    refine wp_while_state (ts := [i64, i32]) (α := BitVec 64 × BitVec 32 × List (BitVec 32))
      (fun s => (s.1, s.2.1, ())) (fun s => rlen.toNat - s.2.1.toNat)
      (fun (_, k, scrK) mK =>
        k.toNat ≤ rlen.toNat ∧ scrK.length = h0.scratch_cap.toNat ∧
        (∀ idx < rpI.toNat, scrK[idx]? = vsP.scratch_buf[idx]?) ∧
        (scrK[rpI.toNat]?.getD 0#32).toNat = rlen.toNat ∧
        (∀ t < k.toNat, scrK[rpI.toNat + 1 + t]? = vsP.tmp_lits[t]?) ∧
        (Eq (hP.At hp) ⋆ (array (t := i32) h0.scratch_buf scrK ⋆
          (array (t := i32) h0.tmp_lits vsP.tmp_lits ⋆
            (array (t := i32) h0.watch_vec vsP.watch_vec ⋆
              (ArrSet hP (elimVarArrs.filter (· ∉ evResWrArrs)) vsP ⋆ (F hp hP ⋆ R)))))) mK) ?_ ?_
    · intro _ hInit
      sym =>
       fsteps_nogrp
       ftactic =>
        refine hInit (weI, 0#32, pk0) mS0
          ⟨Nat.zero_le _, by rw [hpk0_len, hscrlP, hscP_eq],
           fun idx hi => by rw [hpk0_eq, List.getElem?_set_ne (by omega)],
           ?_, fun _ ht => by change _ < 0 at ht; omega, hmS0⟩
        rw [hpk0_eq, List.getElem?_set_self (by rw [hscrlP, hscP_eq]; omega), Option.getD_some,
          BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    · rintro _ ⟨weK, k, scrK⟩ mK ⟨hk_le, hsk_len, hsk_pre, hsk_sz, hsk_cp, hmK⟩ hCopy
      rw [Blocks.get_here]; dsimp only
      have hkw : (k.setWidth 64).toNat = k.toNat := FC.bv32_setWidth64_toNat k
      sym =>
       fsteps_nogrp
       · ftactic =>
          rename_i hc mK1 pk1 hpk1_eq hpk1_len hmK1
          have hk_lt : k.toNat < rlen.toNat := by omega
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
          have hk_eq : k.toNat = rlen.toNat := by omega
          rw [← hscr_pP, ← htmp_pP, ← hwv_pP] at hmK
          have hsS := elimVar_update_scr_res hsP
            (by change scrK.length = hP.scratch_cap.toNat; rw [hscP_eq]; exact hsk_len) hmK
          have hres_new :
              ResBufOk F_cur h0.cur_vars.toNat scrK (rpI.toNat + 1 + rlen.toNat) r_off.toNat := by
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
            refine resBufOk_snoc hstP.res hsk_pre hsk_sz
              (fun t ht => by rw [hcp_all t ht]; exact htmp_lt t ht)
              (hmap_div ▸ htmp_nd) (hmap_nat ▸ htmp_ent)
          have hrp_next : (rpI + 1#64 + rlen).toNat = rpI.toNat + 1 + rlen.toNat := by
            rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
              Nat.mod_eq_of_lt (by unfold dimacsBound at hsc0_lt; omega),
              Nat.mod_eq_of_lt (by unfold dimacsBound at hsc0_lt; omega)]
          have hbhiP : bveHeapIdx hP = bveHeapIdx h0 := by simp [bveHeapIdx, hscP_eq]
          have hhiS : (scrK[bveHeapIdx hP]?.getD 0#32).toNat ≤ hP.cur_vars.toNat := by
            rw [hsk_pre (bveHeapIdx hP) (by rw [hbhiP]; omega)]
            exact hstP.hhi
          sym =>
           fsteps_nogrp
           ftactic =>
            exact hJ451 (rpI + 1#64 + rlen) weK { vsP with scratch_buf := scrK } mK
              ⟨hsS, hstP.refs, hstP.alen, hstP.cv, hstP.scap,
               fun idx hi => (hsk_pre idx (by omega)).trans (hstP.pre idx hi),
               hhiS, by omega, by omega, by rw [hrp_next]; exact hres_new⟩ rfl rfl

/-! ## 3. Pair Resolution, Inner `j`-Loop, Mid `i`-Loop, & Group-Loop WP Proofs -/

private theorem ev_res_pair_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp r_off lim_cls rpI rcI weI rsI clsI : BitVec 64}
    {a_lit c0 c1 j : BitVec 32} {fitO : Bool}
    {h0 hI : FullHdr} {vs0 vs2 vsG vsI : ArrVals} {R : Mem 64 → Prop} {mI : Mem 64}
    {Q : Post [i64]} {X : XPost}
    {J430 : Cont [i64, i64, i64, .bool, i64, i64, .bool, i32]}
    {J432 : Cont [i64, i64, i64, i64, i64, i32]}
    {J447 : Cont [i64, i64, i64, .bool, i64, i64, .bool, i32]}
    (hGP : Γ.Has "kissat_generate_resolvent_pair_lit" generateResolventPairLitSpec)
    (hAsn : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith F))
    (hstI : EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rpI hI vsI mI)
    (hscap_ge : 2048 ≤ h0.scratch_cap.toNat) (hbhi_lt_r : bveHeapIdx h0 < r_off.toNat)
    (hal_lt : a_lit.toNat < 2 * h0.cur_vars.toNat)
    (hc0_ok : EvC0Ok F_cur h0.cur_vars.toNat h0.arena_len.toNat vsI.arena vsI.values a_lit c0)
    (hc1_ok : BveEntryOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vsI.arena
      (a_lit.toNat ^^^ 1) c1)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' elimVarArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      (2048 ≤ h'.scratch_cap.toNat →
        (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat) →
      (∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m')
    (hJ430 : ∀ (rp' rc' we' : BitVec 64) (fit' : Bool) (rs' cls' : BitVec 64) (sat' : Bool)
      (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp' h' vs' m' →
      J430 (rp', rc', we', fit', rs', cls', sat', j, ()) m')
    (hJ432 : ∀ (rs' cls' : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rpI h' vs' m' →
      EvC0Ok F_cur h0.cur_vars.toNat h0.arena_len.toNat vs'.arena vs'.values a_lit c0 →
      J432 (rpI, rcI, weI, rs', cls', j + 1#32, ()) m')
    (hJ447 : ∀ (rp' rc' we' : BitVec 64) (fit' : Bool) (rs' cls' : BitVec 64)
      (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp' h' vs' m' →
      EvC0Ok F_cur h0.cur_vars.toNat h0.arena_len.toNat vs'.arena vs'.values a_lit c0 →
      J447 (rp', rc', we', fit', rs', cls', false, j, ()) m') :
    wp Γ Q X (evResPairExpr hp h0.scratch_cap h0.scratch_buf h0.values h0.tmp_lits h0.watch_vec
      (h0.cur_vars <<< (1 : Nat)) lim_cls a_lit c0 c1 fitO false
      (rpI, rcI, weI, rsI, clsI, j, ()) J430 J432 J447) mI := by
  dsimp only [evResPairExpr]
  have hsI := hstI.inv
  have hsc0_lt : h0.scratch_cap.toNat < dimacsBound := by
    have := hsI.cap.scratch_cap_lt; rwa [hstI.scap] at this
  have hpc_pre : if (c0 &&& 0x80000000#32) ≠ 0#32 then
      let ot := (c0 &&& 0x7FFFFFFF#32).toNat
      ot < 2 * hI.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [a_lit.toNat, ot])
    else
      c0.toNat ∈ arenaClauseRefs vsI.arena hI.arena_len.toNat ∧
      (∀ l ∈ arenaClauseLits vsI.arena c0.toNat, l < 2 * hI.cur_vars.toNat) ∧
      ((arenaClauseLits vsI.arena c0.toNat).map (· / 2)).Nodup ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits vsI.arena c0.toNat)) := by
    unfold EvC0Ok at hc0_ok
    rw [hstI.cv, hstI.alen]
    split at hc0_ok <;> simp_all
  have hpc_nsat : if (c0 &&& 0x80000000#32) ≠ 0#32 then
      vsI.values[(c0 &&& 0x7FFFFFFF#32).toNat]?.getD 0#8 ≠ 1#8
    else
      ∀ l ∈ arenaClauseLits vsI.arena c0.toNat, l ≠ a_lit.toNat →
        vsI.values[l]?.getD 0#8 ≠ 1#8 := by
    unfold EvC0Ok at hc0_ok
    split at hc0_ok <;> simp_all
  sym =>
   fsteps_nogrp
   ftactic =>
    refine elimVar_call_gen_pair_lit hF hGP hsI (by rw [hstI.scap]; omega) hstI.hhi
      (by rw [hstI.cv]; exact hal_lt) hpc_pre
      (by rw [hstI.cv, hstI.alen]; exact hc1_ok) hpc_nsat ?_
    intro gr rlen hP vsP mP hrl_le hsP halP hcvP hscP htlP _hcfgP hvalP hrefsP hlitsP hscrfP
      hhiP hgr_rng hgr_notpc hgr_post
    have hbhiI : bveHeapIdx hI = bveHeapIdx h0 := by simp [bveHeapIdx, hstI.scap]
    have hscrlI : vsI.scratch_buf.length = h0.scratch_cap.toNat := by
      rw [← hstI.scap]; exact hsI.lens .scratch_buf (by decide)
    have hpreP : ∀ idx < bveHeapIdx h0, vsP.scratch_buf[idx]? = vsG.scratch_buf[idx]? :=
      fun idx hi => by
        have := hstI.r_lo; have := hstI.r_hi
        rw [hscrfP.2 idx (by rw [hscrlI]; omega) (Or.inl (by rw [hbhiI]; exact hi))]
        exact hstI.pre idx hi
    have hresP : ResBufOk F_cur h0.cur_vars.toNat vsP.scratch_buf rpI.toNat r_off.toNat :=
      resBufOk_congr_range hstI.res fun idx hi1 hi2 =>
        hscrfP.2 idx (by rw [hscrlI]; have := hstI.r_hi; omega)
          (Or.inr (by rw [hbhiI]; omega))
    have hrefsP0 : arenaClauseRefs vsP.arena hP.arena_len.toNat =
        arenaClauseRefs vs2.arena h0.arena_len.toNat := hrefsP.trans hstI.refs
    have hstP : EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rpI hP vsP mP :=
      ⟨hsP, hrefsP0, halP.trans hstI.alen, hcvP.trans hstI.cv, hscP.trans hstI.scap,
       hpreP, hhiP, hstI.r_lo, hstI.r_hi, hresP⟩
    have hc0_P : EvC0Ok F_cur h0.cur_vars.toNat h0.arena_len.toNat vsP.arena vsP.values a_lit c0 :=
      by
      unfold EvC0Ok at hc0_ok ⊢
      by_cases hbin : (c0 &&& 0x80000000#32) ≠ 0#32
      · rw [ite_eq_left (fun h => absurd h hbin)] at hc0_ok ⊢
        rw [hvalP]; exact hc0_ok
      · have hnb : (c0 &&& 0x80000000#32) = 0#32 := Classical.not_not.mp hbin
        rw [ite_eq_right (fun h => h hnb)] at hc0_ok ⊢
        have hl := hlitsP hnb
        rw [hl, hvalP]
        refine ⟨?_, hc0_ok.2.1, hc0_ok.2.2.1, hc0_ok.2.2.2.1, hc0_ok.2.2.2.2⟩
        rw [← hstP.alen, hrefsP, hstI.alen]; exact hc0_ok.1
    refine wp_join_state (ts := [i64, i64, i64, .bool, i64, .bool, i32])
      (α := BitVec 64 × BitVec 64 × BitVec 64 × Bool × BitVec 64 × FullHdr × ArrVals)
      (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, false, j, ()))
      (fun (rp', _rc', _we', _fit', _cls', h', vs') m' =>
        EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp' h' vs' m' ∧
        EvC0Ok F_cur h0.cur_vars.toNat h0.arena_len.toNat vs'.arena vs'.values a_lit c0) ?_ ?_
    · rintro _ ⟨rp', rc', we', fit', cls', h', vs'⟩ m' ⟨hst', hc0'⟩
      rw [Blocks.get_here]; dsimp only
      exact hJ447 rp' rc' we' fit' (rsI + 1#64) cls' h' vs' m' hst' hc0'
    · intro _ hJ451
      sym =>
       fsteps_nogrp
       · ftactic =>
          exact hJ430 rpI rcI weI false (rsI + 1#64) (clsI + 1#64) false hP vsP mP hstP
       · ftactic =>
          have hgr_ne0 : gr ≠ 0#32 := by assumption
          obtain ⟨htmp_lt, htmp_nd, htmp_ent⟩ := hgr_post hgr_ne0
          have hmP_4 := ev_sep_lr4.mpr hsP.mem
          sym =>
           fsteps_nogrp
           · ftactic =>
              rename_i mU1 hmU1 mU2 hmU2
              have hrl0 : rlen = 0#64 := by
                have : hP.tmp_len = 0#64 := by assumption
                rw [htlP] at this; exact this
              have hnil_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause []) := by
                simpa [hrl0] using htmp_ent
              obtain ⟨hu, hf0⟩ := elimVar_unsat_of_empty_clause hsP.wit hnil_ent
              have hsU := ev_set_res_sz_inc hF hsP hu hmU2
              exact hQ 20#64 _ _ _ hsU.frame hsU.bounds hsU.lens hsU.wit hsU.lm hsU.tmk hsU.nodup
                (fun _ => hstP.hhi) hsU.refs_mono (Or.inr (Or.inr rfl)) (fun _ => hf0)
                hsU.gu23 hsU.mem
           · ftactic =>
              have hrl1 : rlen = 1#64 := by
                have : hP.tmp_len = 1#64 := by assumption
                rw [htlP] at this; exact this
              have htmplP : vsP.tmp_lits.length = hP.max_vars.toNat :=
                hsP.lens .tmp_lits (by decide)
              have hmvP := hsP.bounds.max_vars_lt
              have hcvP_le := hsP.bounds.cur_vars_le
              have hcv_pos : 0 < h0.cur_vars.toNat := by omega
              have htmp_pP : hP.tmp_lits = h0.tmp_lits :=
                congrArg FullHdrCfg.tmp_lits hsP.frame.cfg
              have hmP_tv := elimVar_carve_tmp_val hsP
              rw [htmp_pP] at hmP_tv
              sym =>
               fsteps_nogrp
               ftactic =>
                refine wp_join_state (ts := []) (α := FullHdr × ArrVals) (fun _ => ())
                  (fun (hU, vsU) mU =>
                    EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rpI hU vsU mU ∧
                    vsU.arena = vsP.arena ∧
                    (vsU.values = vsP.values ∨
                      vsU.values = (vsP.values.set (vsP.tmp_lits[0]?.getD 0#32).toNat 1#8).set
                        ((vsP.tmp_lits[0]?.getD 0#32).toNat ^^^ 1) 0xFF#8)) ?_ ?_
                · rintro _ ⟨hU, vsU⟩ mU ⟨hstU, harU, hvalU⟩
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                   fsteps_nogrp
                   · ftactic =>
                      exact hJ430 rpI rcI weI fitO (rsI + 1#64) (clsI + 1#64) true hU vsU mU hstU
                   · ftactic =>
                      have hgr1 : gr = 1#32 := by
                        rcases hgr_rng with rfl | rfl | rfl
                        · exact absurd rfl hgr_ne0
                        · rfl
                        · exfalso; have hne2 : (2#32 : BitVec 32) ≠ 2#32 := by assumption
                          exact hne2 rfl
                      have hnotpc := hgr_notpc hgr1 hrl1
                      refine hJ432 (rsI + 1#64) (clsI + 1#64) hU vsU mU hstU ?_
                      rcases hvalU with hveq | hvset
                      · unfold EvC0Ok at hc0_P ⊢; rw [harU, hveq]; exact hc0_P
                      · unfold EvC0Ok at hc0_P ⊢
                        by_cases hbin : (c0 &&& 0x80000000#32) ≠ 0#32
                        · rw [ite_eq_left (fun h => absurd h hbin)] at hc0_P hnotpc ⊢
                          rw [hvset]
                          exact ⟨hc0_P.1, hc0_P.2.1,
                            vals_set_pair_ne_one (Ne.symm hnotpc) hc0_P.2.2⟩
                        · have hnb : (c0 &&& 0x80000000#32) = 0#32 := Classical.not_not.mp hbin
                          rw [ite_eq_right (fun h => h hnb)] at hc0_P hnotpc ⊢
                          rw [harU, hvset]
                          refine ⟨hc0_P.1, hc0_P.2.1, hc0_P.2.2.1, hc0_P.2.2.2.1,
                            fun l hl hne => ?_⟩
                          have hlI : l ∈ arenaClauseLits vsI.arena c0.toNat := by
                            rw [← hlitsP hnb]; exact hl
                          exact vals_set_pair_ne_one (hnotpc l hlI hne) (hc0_P.2.2.2.2 l hl hne)
                · intro _ hJ466
                  have htmplP : vsP.tmp_lits.length = hP.max_vars.toNat :=
                    hsP.lens .tmp_lits (by decide)
                  have hcvP_le : hP.cur_vars.toNat ≤ hP.max_vars.toNat := hsP.bounds.cur_vars_le
                  have hcvP_nat : hP.cur_vars.toNat = h0.cur_vars.toNat :=
                    congrArg BitVec.toNat hstP.cv
                  have h0_eq : vsP.tmp_lits[0]'(by omega) =
                      vsP.tmp_lits[0]?.getD 0#32 := by
                    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                  rw [h0_eq]
                  refine ev_res_unit_wp hF hAsn hstP hcv_pos
                    (by rw [← hrl1, ← hstI.cv]; exact fun k hk => htmp_lt k hk)
                    (by rw [← hrl1]; exact htmp_ent) hQ ?_
                  intro hU vsU mU hstU harU hvalU
                  exact hJ466 (hU, vsU) mU ⟨hstU, harU, hvalU⟩
           · ftactic =>
              exact hJ430 rpI (rcI + 1#64) weI false (rsI + 1#64) (clsI + 1#64) false hP vsP mP hstP
           · ftactic =>
              exact hJ430 rpI (rcI + 1#64) weI false (rsI + 1#64) (clsI + 1#64) false hP vsP mP hstP
           · ftactic =>
              have hrl_le100 : rlen.toNat ≤ 100 := by
                have hc : ¬ (100#64 : BitVec 64).toNat < hP.tmp_len.toNat := by assumption
                rw [htlP] at hc; change ¬ 100 < rlen.toNat at hc; omega
              have hrp_fit : rpI.toNat + 1 + rlen.toNat ≤ h0.scratch_cap.toNat := by
                have hc : ¬ h0.scratch_cap.toNat <
                    (rpI.toNat + (1#64 : BitVec 64).toNat + hP.tmp_len.toNat) % 2 ^ 64 := by
                  assumption
                rw [htlP] at hc
                change ¬ h0.scratch_cap.toNat < (rpI.toNat + 1 + rlen.toNat) % 2 ^ 64 at hc
                have hr_hiI := hstI.r_hi
                unfold dimacsBound at hsc0_lt; omega
              rw [htlP]
              refine ev_res_copy_wp (rsI := rsI) (clsI := clsI) hstP
                (by rw [← hstI.cv]; exact hrl_le) hrl_le100 hrp_fit hbhi_lt_r
                (by rw [← hstI.cv]; exact htmp_lt) htmp_nd htmp_ent ?_
              intro rp' we' vs' m' hst' har' hval'
              exact hJ451 (rp', rcI + 1#64, we', fitO, clsI + 1#64, hP, vs') m'
                ⟨hst', by unfold EvC0Ok at hc0_P ⊢; rw [har', hval']; exact hc0_P⟩
       · ftactic => exact hJ451 (rpI, rcI, weI, fitO, clsI, hP, vsP) mP ⟨hstP, hc0_P⟩

private theorem ev_res_inner_loop_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp r_off lim_cls rpO rcO weO rsO clsO : BitVec 64}
    {a_off a_n a_mask a_lit b_off b_n b_mask i gr c0 : BitVec 32} {gf fitO c0sat : Bool}
    {h0 hS : FullHdr} {vs0 vs2 vsG vsS : ArrVals} {R : Mem 64 → Prop} {mS : Mem 64}
    {Q : Post [i64]} {X : XPost} {J420 : Cont [i64, i64, i64, .bool, i64, i64]}
    (hGP : Γ.Has "kissat_generate_resolvent_pair_lit" generateResolventPairLitSpec)
    (hAsn : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith F))
    (hsb : EvSideBounds F_cur r_off h0 vs2 vsG a_off a_n a_mask a_lit b_off b_n b_mask)
    (hstS : EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rpO hS vsS mS)
    (hc0_ok : c0sat = false →
      EvC0Ok F_cur h0.cur_vars.toNat h0.arena_len.toNat vsS.arena vsS.values a_lit c0)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' elimVarArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      (2048 ≤ h'.scratch_cap.toNat →
        (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat) →
      (∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m')
    (hJ420 : ∀ (rp' rc' we' : BitVec 64) (fit' : Bool) (rs' cls' : BitVec 64)
      (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp' h' vs' m' →
      J420 (rp', rc', we', fit', rs', cls', ()) m') :
    wp Γ Q X (evResInnerLoopExpr hp h0.scratch_cap h0.scratch_buf h0.values h0.tmp_lits
      h0.watch_vec h0.arena (h0.cur_vars <<< (1 : Nat)) lim_cls a_lit b_off b_n b_mask gr c0 gf
      c0sat (rpO, rcO, weO, fitO, rsO, clsO, i, ()) J420) mS := by
  dsimp only [evResInnerLoopExpr]
  have hsc0_lt : h0.scratch_cap.toNat < dimacsBound := by
    have := hstS.inv.cap.scratch_cap_lt; rwa [hstS.scap] at this
  have hbo_hi := hsb.b_off_hi
  have hbhi_r := hsb.bhi_lt_r
  have hro_le := hsb.r_off_le
  refine wp_join_state (ts := [i64, i64, i64, .bool, i64, i64, .bool, i32])
    (α := BitVec 64 × BitVec 64 × BitVec 64 × Bool × BitVec 64 × BitVec 64 × Bool × BitVec 32 ×
      FullHdr × ArrVals)
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
      s.2.2.2.2.2.2.2.1, ()))
    (fun (rp', _rc', _we', _fit', _rs', _cls', _sat', _j', h', vs') m' =>
      EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp' h' vs' m') ?_ ?_
  · rintro _ ⟨rp', rc', we', fit', rs', cls', _sat', _j', h', vs'⟩ m' hst'
    rw [Blocks.get_here]; dsimp only
    exact hJ420 rp' rc' we' fit' rs' cls' h' vs' m' hst'
  · intro _ hJ430
    refine wp_while_state (ts := [i64, i64, i64, i64, i64, i32])
      (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 ×
        FullHdr × ArrVals)
      (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, ()))
      (fun s => b_n.toNat - s.2.2.2.2.2.1.toNat)
      (fun (rpI, _rcI, _weI, _rsI, _clsI, j, hI, vsI) mI =>
        EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rpI hI vsI mI ∧
        (c0sat = false →
          EvC0Ok F_cur h0.cur_vars.toNat h0.arena_len.toNat vsI.arena vsI.values a_lit c0) ∧
        j.toNat ≤ b_n.toNat) ?_ ?_
    · intro _ hInit
      sym =>
       fsteps_nogrp
       ftactic =>
        exact hInit (rpO, rcO, weO, rsO, clsO, 0#32, hS, vsS) mS ⟨hstS, hc0_ok, Nat.zero_le _⟩
    · rintro _ ⟨rpI, rcI, weI, rsI, clsI, j, hI, vsI⟩ mI ⟨hstI, hc0I, hj_le⟩ hInner
      rw [Blocks.get_here]; dsimp only
      have hsI := hstI.inv
      sym =>
       fsteps_nogrp
       · ftactic =>
          exact hJ430 (rpI, rcI, weI, fitO, rsI, clsI, c0sat, j, hI, vsI) mI hstI
       · ftactic =>
          have hj_lt : j.toNat < b_n.toNat := by assumption
          have hfit_t : fitO = true := by assumption
          have hc0s_f : c0sat = false := by assumption
          subst hfit_t hc0s_f
          have hj1_nat : (j + 1#32).toNat = j.toNat + 1 := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by unfold dimacsBound at hsc0_lt; omega)]
          have hc0I' := hc0I rfl
          have hscr_pI : hI.scratch_buf = h0.scratch_buf :=
            congrArg FullHdrCfg.scratch_buf hsI.frame.cfg
          have har_pI : hI.arena = h0.arena := congrArg FullHdrCfg.arena hsI.frame.cfg
          have hscrlI : vsI.scratch_buf.length = hI.scratch_cap.toNat :=
            hsI.lens .scratch_buf (by decide)
          have harlI : vsI.arena.length = hI.arena_cap.toNat := hsI.lens .arena (by decide)
          have hac_ltI := hsI.bounds.arena_cap_lt
          have hal_leI := hsI.bounds.arena_len_le
          refine wp_join_state (ts := [.bool]) (α := Bool) (fun x => (x, ()))
            (fun _ m' => m' = mI) ?_ ?_
          · rintro _ use_pair m' hm'
            subst m'; rw [Blocks.get_here]; dsimp only
            refine wp_join_state (ts := [i64, i64, i64, .bool, i64, i64, .bool, i32])
              (α := BitVec 64 × BitVec 64 × BitVec 64 × Bool × BitVec 64 × BitVec 64 ×
                FullHdr × ArrVals)
              (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1,
                false, j, ()))
              (fun (rp', _rc', _we', _fit', _rs', _cls', h', vs') m' =>
                EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp' h' vs' m' ∧
                EvC0Ok F_cur h0.cur_vars.toNat h0.arena_len.toNat
                  vs'.arena vs'.values a_lit c0) ?_ ?_
            · rintro _ ⟨rp', rc', we', _fit', rs', cls', h', vs'⟩ m' ⟨hst', hc0'⟩
              rw [Blocks.get_here]; dsimp only
              sym =>
               fsteps_nogrp
               ftactic =>
                exact hInner (rp', rc', we', rs', cls', j + 1#32, h', vs') m'
                  (by dsimp only; omega) ⟨hst', fun _ => hc0', by omega⟩
            · intro _ hJ437
              cases use_pair with
              | false =>
                sym =>
                 fsteps_nogrp
                 ftactic =>
                  exact hJ437 (rpI, rcI, weI, true, rsI, clsI, hI, vsI) mI ⟨hstI, hc0I'⟩
              | true =>
                have hboj_eq : (b_off + j).toNat = b_off.toNat + j.toNat := by
                  rw [BitVec.toNat_add,
                    Nat.mod_eq_of_lt (by unfold dimacsBound at hsc0_lt; omega)]
                have hboj_lt : b_off.toNat + j.toNat < vsI.scratch_buf.length := by
                  rw [hscrlI, hstI.scap]; omega
                have hm_scr : (Eq (hI.At hp) ⋆ (array (t := i32) hI.scratch_buf
                    vsI.scratch_buf ⋆ (ArrSet hI (elimVarArrs.filter (· ∉ evScrArrs)) vsI ⋆
                      (F hp hI ⋆ R)))) mI := by
                  have hm := hsI.mem
                  rw [ArrSet.carve (h := hI) (vs := vsI) evScrArrs evScrArrs_sub
                    elimVarArrs_nodup evScrArrs_nodup] at hm
                  exact ev_sep_carve1.mp hm
                rw [hscr_pI] at hm_scr
                sym =>
                 fsteps_nogrp
                 ftactic =>
                  let c1 := vsI.scratch_buf[b_off.toNat + j.toNat]'hboj_lt
                  have hc1_slot : BveSlotOk F_cur h0.cur_vars.toNat h0.arena_len.toNat
                      vsI.arena (a_lit.toNat ^^^ 1) c1 := by
                    have h1 := hsb.b_ok j.toNat hj_lt
                    have hget : vsI.scratch_buf[b_off.toNat + j.toNat]? =
                        vsG.scratch_buf[b_off.toNat + j.toNat]? :=
                      hstI.pre (b_off.toNat + j.toNat) (by omega)
                    rw [← hget, List.getElem?_eq_getElem hboj_lt, Option.getD_some] at h1
                    exact bveSlotOk_congr_refs h1 (by
                      have hr := hstI.refs; rw [hstI.alen] at hr; exact hr)
                  refine wp_join_state (ts := [.bool]) (α := Bool) (fun x => (x, ()))
                    (fun skip m' => m' = mI ∧ (skip = false →
                      BveEntryOk F_cur h0.cur_vars.toNat h0.arena_len.toNat
                        vsI.arena (a_lit.toNat ^^^ 1) c1)) ?_ ?_
                  · rintro _ skip m' ⟨hm', hc1_ent⟩
                    subst m'; rw [Blocks.get_here]; dsimp only
                    refine wp_join_state
                      (ts := [i64, i64, i64, .bool, i64, i64, .bool, i32])
                      (α := BitVec 64 × BitVec 64 × BitVec 64 × Bool × BitVec 64 ×
                        BitVec 64 × FullHdr × ArrVals)
                      (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1,
                        false, j, ()))
                      (fun (rp', _rc', _we', _fit', _rs', _cls', h', vs') m' =>
                        EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp' h' vs' m' ∧
                        EvC0Ok F_cur h0.cur_vars.toNat h0.arena_len.toNat
                          vs'.arena vs'.values a_lit c0) ?_ ?_
                    · rintro _ s m' hinv
                      rw [Blocks.get_here]; dsimp only
                      exact hJ437 s m' hinv
                    · intro _ hJ447
                      cases skip with
                      | true =>
                        sym =>
                         fsteps_nogrp
                         ftactic =>
                          exact hJ447 (rpI, rcI, weI, true, rsI, clsI, hI, vsI) mI
                            ⟨hstI, hc0I'⟩
                      | false =>
                        rw [wp_jnz]; refine ⟨fun h => (by cases h), fun _ => ?_⟩
                        exact ev_res_pair_wp hF hGP hAsn hstI hsb.scap_ge hsb.bhi_lt_r
                          hsb.al_lt hc0I' (hc1_ent rfl) hQ
                          (fun rp' rc' we' fit' rs' cls' sat' h' vs' m' hst' =>
                            hJ430 (rp', rc', we', fit', rs', cls', sat', j, h', vs') m' hst')
                          (fun rs' cls' h' vs' m' hst' hc0' =>
                            hInner (rpI, rcI, weI, rs', cls', j + 1#32, h', vs') m'
                              (by dsimp only; omega) ⟨hst', fun _ => hc0', by omega⟩)
                          (fun rp' rc' we' fit' rs' cls' h' vs' m' hst' hc0' =>
                            hJ447 (rp', rc', we', fit', rs', cls', h', vs') m' ⟨hst', hc0'⟩)
                  · intro _ hJ445
                    have hm_arI : (Eq (hI.At hp) ⋆ (array (t := i32) hI.arena vsI.arena ⋆
                        (ArrSet hI (elimVarArrs.filter (· ∉ evArenaArrs)) vsI ⋆
                          (F hp hI ⋆ R)))) mI := by
                      have hm := hsI.mem
                      rw [ArrSet.carve (h := hI) (vs := vsI) evArenaArrs evArenaArrs_sub
                        elimVarArrs_nodup evArenaArrs_nodup] at hm
                      exact ev_sep_carve1.mp hm
                    rw [har_pI] at hm_arI
                    clear hm_scr
                    sym =>
                     fsteps_nogrp
                     · ftactic =>
                        have hnb : (c1 &&& 0x80000000#32) = 0#32 := by assumption
                        have hcr1 : c1.toNat ∈ arenaClauseRefs vsI.arena hI.arena_len.toNat :=
                          by
                          unfold BveSlotOk at hc1_slot
                          rw [ite_eq_right (fun h => h hnb)] at hc1_slot
                          rw [hstI.alen]; exact hc1_slot
                        have hwf1 := hsI.wit.arena.refs_wf c1.toNat hcr1
                        sym =>
                         fsteps_nogrp
                         · ftactic => exact ⟨rfl, fun h => by cases h⟩
                         · ftactic =>
                            refine ⟨rfl, fun _ => ?_⟩
                            unfold BveEntryOk; rw [ite_eq_right (fun h => h hnb)]
                            refine ⟨by rw [← hstI.alen]; exact hcr1, ?_⟩
                            unfold arenaClauseGarb arenaHdr
                            rw [List.getElem?_eq_getElem (by omega), Option.getD_some,
                              bne_eq_false_iff_eq]
                            assumption
                     · ftactic =>
                        have hbin : (c1 &&& 0x80000000#32) ≠ 0#32 := by assumption
                        refine ⟨rfl, fun _ => ?_⟩
                        unfold BveSlotOk at hc1_slot; unfold BveEntryOk
                        rw [ite_eq_left (fun h => absurd h hbin)] at hc1_slot ⊢
                        exact hc1_slot
          · intro _ hJ435
            cases gf with
            | false =>
              sym =>
               fsteps_nogrp
               ftactic => exact rfl
            | true =>
              have hbm_lt : (b_mask + (j >>> 5#32)).toNat < vsI.scratch_buf.length := by
                have hsh : (j >>> 5#32).toNat = j.toNat / 32 := by
                  rw [show j >>> 5#32 = j >>> (5 : Nat) from rfl, BitVec.toNat_ushiftRight,
                    Nat.shiftRight_eq_div_pow]
                have := hsb.b_mask_hi
                have hscI_nat : hI.scratch_cap.toNat = h0.scratch_cap.toNat :=
                  congrArg BitVec.toNat hstI.scap
                rw [BitVec.toNat_add, hsh, hscrlI, hscI_nat,
                  Nat.mod_eq_of_lt (by unfold dimacsBound at hsc0_lt; omega)]
                omega
              have hm_scr : (Eq (hI.At hp) ⋆ (array (t := i32) hI.scratch_buf
                  vsI.scratch_buf ⋆ (ArrSet hI (elimVarArrs.filter (· ∉ evScrArrs)) vsI ⋆
                    (F hp hI ⋆ R)))) mI := by
                have hm := hsI.mem
                rw [ArrSet.carve (h := hI) (vs := vsI) evScrArrs evScrArrs_sub
                  elimVarArrs_nodup evScrArrs_nodup] at hm
                exact ev_sep_carve1.mp hm
              rw [hscr_pI] at hm_scr
              sym =>
               fsteps_nogrp
               ftactic =>
                refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
                  (fun _ m' => m' = mI) ?_ ?_
                · rintro _ _ m' hm'
                  subst m'; rw [Blocks.get_here]; dsimp only
                  sym =>
                   fsteps_nogrp
                   ftactic => exact rfl
                · intro _ hJ547
                  sym =>
                   fsteps_nogrp
                   · ftactic => exact rfl
                   · ftactic => exact rfl
       · ftactic => exact hJ430 (rpI, rcI, weI, fitO, rsI, clsI, c0sat, j, hI, vsI) mI hstI
       · ftactic => exact hJ430 (rpI, rcI, weI, fitO, rsI, clsI, c0sat, j, hI, vsI) mI hstI

private theorem ev_res_mid_loop_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp r_off lim_cls rp0 rc0 we0 rs0 cls0 : BitVec 64}
    {a_off a_n a_mask a_lit b_off b_n b_mask gr : BitVec 32} {fit0 gf : Bool}
    {h0 hM : FullHdr} {vs0 vs2 vsG vsM : ArrVals} {R : Mem 64 → Prop} {mM : Mem 64}
    {Q : Post [i64]} {X : XPost} {J390 : Cont [i64, i64, i64, .bool, i64, i64, i32]}
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hGP : Γ.Has "kissat_generate_resolvent_pair_lit" generateResolventPairLitSpec)
    (hAsn : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith F))
    (hsb : EvSideBounds F_cur r_off h0 vs2 vsG a_off a_n a_mask a_lit b_off b_n b_mask)
    (hstM : EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp0 hM vsM mM)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' elimVarArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      (2048 ≤ h'.scratch_cap.toNat →
        (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat) →
      (∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m')
    (hJ390 : ∀ (rp' rc' we' : BitVec 64) (fit' : Bool) (rs' cls' : BitVec 64)
      (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp' h' vs' m' →
      J390 (rp', rc', we', fit', rs', cls', gr + 1#32, ()) m') :
    wp Γ Q X (evResMidLoopExpr hp h0.scratch_cap h0.scratch_buf h0.values h0.tmp_lits h0.watch_vec
      h0.arena (h0.cur_vars <<< (1 : Nat)) lim_cls a_off a_n a_mask a_lit b_off b_n b_mask gf
      (rp0, rc0, we0, fit0, rs0, cls0, gr, ()) J390) mM := by
  dsimp only [evResMidLoopExpr]
  have hsc0_lt : h0.scratch_cap.toNat < dimacsBound := by
    have := hstM.inv.cap.scratch_cap_lt; rwa [hstM.scap] at this
  have hao_hi := hsb.a_off_hi
  have hbhi_r := hsb.bhi_lt_r
  have hro_le := hsb.r_off_le
  refine wp_while_state (ts := [i64, i64, i64, .bool, i64, i64, i32])
    (α := BitVec 64 × BitVec 64 × BitVec 64 × Bool × BitVec 64 × BitVec 64 × BitVec 32 ×
      FullHdr × ArrVals)
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, ()))
    (fun s => a_n.toNat - s.2.2.2.2.2.2.1.toNat)
    (fun (rpO, _rcO, _weO, _fitO, _rsO, _clsO, i, hO, vsO) mO =>
      EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rpO hO vsO mO ∧ i.toNat ≤ a_n.toNat) ?_ ?_
  · intro _ hInit
    sym =>
     fsteps_nogrp
     ftactic =>
      exact hInit (rp0, rc0, we0, fit0, rs0, cls0, 0#32, hM, vsM) mM ⟨hstM, Nat.zero_le _⟩
  · rintro _ ⟨rpO, rcO, weO, fitO, rsO, clsO, i, hO, vsO⟩ mO ⟨hstO, hi_le⟩ hMid
    rw [Blocks.get_here]; dsimp only
    have hsO := hstO.inv
    refine wp_join_state (ts := []) (α := Unit) (fun _ => ()) (fun _ m' => m' = mO) ?_ ?_
    · rintro _ ⟨⟩ m' hm'
      subst m'; rw [Blocks.get_here]
      sym =>
       fsteps_nogrp
       ftactic => exact hJ390 rpO rcO weO fitO rsO clsO hO vsO mO hstO
    · intro _ hJ414
      sym =>
       fsteps_nogrp
       · ftactic =>
          have hi_lt : i.toNat < a_n.toNat := by assumption
          have hfit_t : fitO = true := by assumption
          subst hfit_t
          have hi1_nat : (i + 1#32).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by unfold dimacsBound at hsc0_lt; omega)]
          have hscr_pO : hO.scratch_buf = h0.scratch_buf :=
            congrArg FullHdrCfg.scratch_buf hsO.frame.cfg
          have hscrlO : vsO.scratch_buf.length = hO.scratch_cap.toNat :=
            hsO.lens .scratch_buf (by decide)
          refine wp_join_state (ts := [.bool]) (α := Bool) (fun x => (x, ()))
            (fun _ m' => m' = mO) ?_ ?_
          · rintro _ use_i m' hm'
            subst m'; rw [Blocks.get_here]; dsimp only
            refine wp_join_state (ts := [i64, i64, i64, .bool, i64, i64])
              (α := BitVec 64 × BitVec 64 × BitVec 64 × Bool × BitVec 64 × BitVec 64 ×
                FullHdr × ArrVals)
              (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, ()))
              (fun (rp', _rc', _we', _fit', _rs', _cls', h', vs') m' =>
                EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp' h' vs' m') ?_ ?_
            · rintro _ ⟨rp', rc', we', fit', rs', cls', h', vs'⟩ m' hst'
              rw [Blocks.get_here]; dsimp only
              sym =>
               fsteps_nogrp
               ftactic =>
                exact hMid (rp', rc', we', fit', rs', cls', i + 1#32, h', vs') m'
                  (by dsimp only; omega) ⟨hst', by omega⟩
            · intro _ hJ420
              cases use_i with
              | false =>
                sym =>
                 fsteps_nogrp
                 ftactic => exact hJ420 (rpO, rcO, weO, true, rsO, clsO, hO, vsO) mO hstO
              | true =>
                have haoi_eq : (a_off + i).toNat = a_off.toNat + i.toNat := by
                  rw [BitVec.toNat_add,
                    Nat.mod_eq_of_lt (by unfold dimacsBound at hsc0_lt; omega)]
                have haoi_lt : a_off.toNat + i.toNat < vsO.scratch_buf.length := by
                  rw [hscrlO, hstO.scap]; omega
                have hm_scr : (Eq (hO.At hp) ⋆ (array (t := i32) hO.scratch_buf
                    vsO.scratch_buf ⋆ (ArrSet hO (elimVarArrs.filter (· ∉ evScrArrs)) vsO ⋆
                      (F hp hO ⋆ R)))) mO := by
                  have hm := hsO.mem
                  rw [ArrSet.carve (h := hO) (vs := vsO) evScrArrs evScrArrs_sub
                    elimVarArrs_nodup evScrArrs_nodup] at hm
                  exact ev_sep_carve1.mp hm
                rw [hscr_pO] at hm_scr
                sym =>
                 fsteps_nogrp
                 ftactic =>
                  let c0 := vsO.scratch_buf[a_off.toNat + i.toNat]'haoi_lt
                  have hc0_slot : BveSlotOk F_cur h0.cur_vars.toNat h0.arena_len.toNat
                      vs2.arena a_lit.toNat c0 := by
                    have h1 := hsb.a_ok i.toNat hi_lt
                    have hget : vsO.scratch_buf[a_off.toNat + i.toNat]? =
                        vsG.scratch_buf[a_off.toNat + i.toNat]? :=
                      hstO.pre (a_off.toNat + i.toNat) (by omega)
                    rw [← hget, List.getElem?_eq_getElem haoi_lt, Option.getD_some] at h1
                    exact h1
                  refine wp_join_state (ts := [.bool]) (α := Bool × FullHdr × ArrVals)
                    (fun s => (s.1, ()))
                    (fun (sat, hS, vsS) mS =>
                      EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rpO hS vsS mS ∧
                      (sat = false →
                        EvC0Ok F_cur h0.cur_vars.toNat h0.arena_len.toNat
                          vsS.arena vsS.values a_lit c0)) ?_ ?_
                  · rintro _ ⟨sat, hS, vsS⟩ mS ⟨hstS, hc0S⟩
                    rw [Blocks.get_here]; dsimp only
                    exact ev_res_inner_loop_wp hF hGP hAsn hsb hstS hc0S hQ
                      fun rp' rc' we' fit' rs' cls' h' vs' m' hst' =>
                        hJ420 (rp', rc', we', fit', rs', cls', h', vs') m' hst'
                  · intro _ hJ428
                    exact ev_res_c0_sat_wp hF hDec hPush hstO hsb.scap_ge hsb.bhi_lt_r hc0_slot
                      fun sat hS vsS mS hstS hc0S => hJ428 (sat, hS, vsS) mS ⟨hstS, hc0S⟩
          · intro _ hJ418
            cases gf with
            | false =>
              sym =>
               fsteps_nogrp
               ftactic => exact rfl
            | true =>
              have ham_lt : (a_mask + (i >>> 5#32)).toNat < vsO.scratch_buf.length := by
                have hsh : (i >>> 5#32).toNat = i.toNat / 32 := by
                  rw [show i >>> 5#32 = i >>> (5 : Nat) from rfl, BitVec.toNat_ushiftRight,
                    Nat.shiftRight_eq_div_pow]
                have := hsb.a_mask_hi
                have hscO_nat : hO.scratch_cap.toNat = h0.scratch_cap.toNat :=
                  congrArg BitVec.toNat hstO.scap
                rw [BitVec.toNat_add, hsh, hscrlO, hscO_nat,
                  Nat.mod_eq_of_lt (by unfold dimacsBound at hsc0_lt; omega)]
                omega
              have hm_scr : (Eq (hO.At hp) ⋆ (array (t := i32) hO.scratch_buf
                  vsO.scratch_buf ⋆ (ArrSet hO (elimVarArrs.filter (· ∉ evScrArrs)) vsO ⋆
                    (F hp hO ⋆ R)))) mO := by
                have hm := hsO.mem
                rw [ArrSet.carve (h := hO) (vs := vsO) evScrArrs evScrArrs_sub
                  elimVarArrs_nodup evScrArrs_nodup] at hm
                exact ev_sep_carve1.mp hm
              rw [hscr_pO] at hm_scr
              sym =>
               fsteps_nogrp
               · ftactic => exact rfl
               · ftactic => exact rfl
       · ftactic => exact hJ414 () mO rfl
       · ftactic => exact hJ414 () mO rfl

private theorem ev_res_groups_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp res_sz0 r_off lim_cls : BitVec 64}
    {a0_off a0_n a0_mask a0_lit b0_off b0_n b0_mask b0_lit ngroups : BitVec 32} {fit0 gf : Bool}
    {h0 hG : FullHdr} {vs0 vs2 vsG : ArrVals} {R : Mem 64 → Prop} {mG : Mem 64}
    {Q : Post [i64]} {X : XPost} {Jtail : Cont [i64, i64, i64, .bool]}
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hGP : Γ.Has "kissat_generate_resolvent_pair_lit" generateResolventPairLitSpec)
    (hAsn : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith F))
    (hsb : EvSideBounds F_cur r_off h0 vs2 vsG a0_off a0_n a0_mask a0_lit b0_off b0_n b0_mask)
    (hb0_lit : b0_lit.toNat = a0_lit.toNat ^^^ 1)
    (hng_le : ngroups.toNat ≤ 3)
    (hstG : EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R r_off hG vsG mG)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' elimVarArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      (2048 ≤ h'.scratch_cap.toNat →
        (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat) →
      (∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m')
    (hJtail : ∀ (rp r_cnt w_est : BitVec 64) (fit : Bool) (hT : FullHdr) (vsT : ArrVals)
      (mT : Mem 64),
      EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp hT vsT mT →
      Jtail (rp, r_cnt, w_est, fit, ()) mT) :
    wp Γ Q X (evResGroupsExpr hp h0.scratch_cap h0.scratch_buf h0.values h0.tmp_lits h0.watch_vec
      h0.arena res_sz0 r_off (h0.cur_vars <<< (1 : Nat)) lim_cls a0_off a0_n a0_mask a0_lit
      b0_off b0_n b0_mask b0_lit ngroups fit0 gf Jtail) mG := by
  dsimp only [evResGroupsExpr]
  refine wp_while_state (ts := [i64, i64, i64, .bool, i64, i64, i32])
    (α := BitVec 64 × BitVec 64 × BitVec 64 × Bool × BitVec 64 × BitVec 64 × BitVec 32 ×
      FullHdr × ArrVals)
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, ()))
    (fun s => ngroups.toNat - s.2.2.2.2.2.2.1.toNat)
    (fun (rp, _rc, _we, _fit, _rs, _cls, gr, hM, vsM) mM =>
      EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp hM vsM mM ∧ gr.toNat ≤ ngroups.toNat) ?_ ?_
  · intro _ hInit
    sym =>
     fsteps_nogrp
     ftactic =>
      exact hInit (r_off, 0#64, 0#64, fit0, res_sz0, 0#64, 0#32, hG, vsG) mG ⟨hstG, Nat.zero_le _⟩
  · rintro _ ⟨rp, rc, we, fit, rs, cls, gr, hM, vsM⟩ mM ⟨hstM, hgr_le⟩ hGrp
    rw [Blocks.get_here]; dsimp only
    have hsM := hstM.inv
    refine wp_join_state (ts := []) (α := Unit) (fun _ => ()) (fun _ m' => m' = mM) ?_ ?_
    · rintro _ ⟨⟩ m' hm'
      subst m'; rw [Blocks.get_here]
      have hmM_4 := ev_sep_lr4.mpr hsM.mem
      sym =>
       fsteps_nogrp
       ftactic =>
        rename_i mR hmR
        exact hJtail rp rc we fit (hM.set_res_sz rs) vsM mR
          ⟨ev_set_res_sz hF hsM hmR, hstM.refs, hstM.alen, hstM.cv, hstM.scap, hstM.pre,
           hstM.hhi, hstM.r_lo, hstM.r_hi, hstM.res⟩
    · intro _ hJ392
      sym =>
       fsteps_nogrp
       · ftactic =>
          have hgr_lt : gr.toNat < ngroups.toNat := by assumption
          have hfit_t : fit = true := by assumption
          subst hfit_t
          have hgr1_nat : (gr + 1#32).toNat = gr.toNat + 1 := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          refine wp_join_state (ts := [.bool]) (α := Bool) (fun x => (x, ()))
            (fun _ m' => m' = mM) ?_ ?_
          · rintro _ sw1 m' hm'
            subst m'; rw [Blocks.get_here]; dsimp only
            refine wp_ternary_u32_any sw1 _ _ _ ?_
            refine wp_ternary_u32_any sw1 _ _ _ ?_
            refine wp_ternary_u32_any sw1 _ _ _ ?_
            refine wp_ternary_u32_any sw1 _ _ _ ?_
            refine wp_ternary_u32_any sw1 _ _ _ ?_
            refine wp_ternary_u32_any sw1 _ _ _ ?_
            refine wp_ternary_u32_any sw1 _ _ _ ?_
            cases sw1 with
            | true =>
              dsimp only
              exact ev_res_mid_loop_wp hF hDec hPush hGP hAsn (hsb.swap hb0_lit) hstM hQ
                fun rp' rc' we' fit' rs' cls' h' vs' m' hst' =>
                  hGrp (rp', rc', we', fit', rs', cls', gr + 1#32, h', vs') m'
                    (by dsimp only; omega) ⟨hst', by omega⟩
            | false =>
              dsimp only
              exact ev_res_mid_loop_wp hF hDec hPush hGP hAsn hsb hstM hQ
                fun rp' rc' we' fit' rs' cls' h' vs' m' hst' =>
                  hGrp (rp', rc', we', fit', rs', cls', gr + 1#32, h', vs') m'
                    (by dsimp only; omega) ⟨hst', by omega⟩
          · intro _ hJ396
            cases gf with
            | false =>
              sym =>
               fsteps_nogrp
               ftactic => exact rfl
            | true =>
              sym =>
               fsteps_nogrp
               · ftactic => exact rfl
               · ftactic => exact rfl
       · ftactic => exact hJ392 () mM rfl
       · ftactic => exact hJ392 () mM rfl

/-! ## 4. Public Entry-Point Theorem -/

public theorem elimVar_res_loops_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp res_sz0 r_off lim_cls : BitVec 64}
    {v pl nl np nn neg_off pos_mask neg_mask : BitVec 32} {fit0 swap0 gf rg : Bool}
    {h0 hG : FullHdr} {vs0 vs2 vsG : ArrVals} {R : Mem 64 → Prop} {mG : Mem 64}
    {Q : Post [i64]} {X : XPost} {Jtail : Cont [i64, i64, i64, .bool]}
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hGP : Γ.Has "kissat_generate_resolvent_pair_lit" generateResolventPairLitSpec)
    (hAsn : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith F))
    (hsG : ElimVarInv F F0 F_cur hp h0 vs0 R hG vsG mG)
    (hv0 : v.toNat < h0.cur_vars.toNat)
    (hpl_eq : pl.toNat = 2 * v.toNat) (hnl_eq : nl.toNat = 2 * v.toNat + 1)
    (hrefsG : arenaClauseRefs vsG.arena hG.arena_len.toNat =
      arenaClauseRefs vs2.arena h0.arena_len.toNat)
    (halG : hG.arena_len = h0.arena_len) (hcvG : hG.cur_vars = h0.cur_vars)
    (hscG : hG.scratch_cap = h0.scratch_cap)
    (hscap_ge : 2048 ≤ h0.scratch_cap.toNat)
    (hhiG : (vsG.scratch_buf[bveHeapIdx hG]?.getD 0#32).toNat ≤ hG.cur_vars.toNat)
    (hnp_hi : np.toNat ≤ bveHeapIdx h0)
    (hno_hi : neg_off.toNat + nn.toNat ≤ bveHeapIdx h0)
    (hpm_hi : pos_mask.toNat + (np.toNat + 31) / 32 ≤ bveHeapIdx h0)
    (hnm_hi : neg_mask.toNat + (nn.toNat + 31) / 32 ≤ bveHeapIdx h0)
    (hbhi_lt_r : bveHeapIdx h0 < r_off.toNat)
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
      (2048 ≤ h'.scratch_cap.toNat →
        (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat) →
      (∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m')
    (hJtail : ∀ (rp r_cnt w_est : BitVec 64) (fit : Bool) (hT : FullHdr) (vsT : ArrVals)
      (mT : Mem 64),
      ElimVarInv F F0 F_cur hp h0 vs0 R hT vsT mT →
      arenaClauseRefs vsT.arena hT.arena_len.toNat =
        arenaClauseRefs vs2.arena h0.arena_len.toNat →
      hT.arena_len = h0.arena_len → hT.cur_vars = h0.cur_vars →
      hT.scratch_cap = h0.scratch_cap →
      (∀ i < np.toNat, vsT.scratch_buf[i]? = vs2.scratch_buf[i]?) →
      (∀ j < nn.toNat,
        vsT.scratch_buf[neg_off.toNat + j]? = vs2.scratch_buf[neg_off.toNat + j]?) →
      (vsT.scratch_buf[bveHeapIdx hT]?.getD 0#32).toNat ≤ hT.cur_vars.toNat →
      r_off.toNat ≤ rp.toNat → rp.toNat ≤ h0.scratch_cap.toNat →
      ResBufOk F_cur h0.cur_vars.toNat vsT.scratch_buf rp.toNat r_off.toNat →
      Jtail (rp, r_cnt, w_est, fit, ()) mT) :
    wp Γ Q X (evResLoopsExpr hp h0.scratch_cap h0.scratch_buf h0.values h0.tmp_lits h0.watch_vec
      h0.arena res_sz0 r_off (h0.cur_vars <<< (1 : Nat)) lim_cls pl nl np nn neg_off pos_mask
      neg_mask fit0 swap0 gf rg Jtail) mG := by
  dsimp only [evResLoopsExpr]
  have hstG : EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R r_off hG vsG mG :=
    ⟨hsG, hrefsG, halG, hcvG, hscG, fun _ _ => rfl, hhiG, Nat.le_refl _, hr_off_le, .nil⟩
  have hnl_xor : nl.toNat = pl.toNat ^^^ 1 := by
    rw [hnl_eq, hpl_eq, nat_two_mul_xor1]
  have hpl_xor : pl.toNat = nl.toNat ^^^ 1 := by
    rw [hnl_xor, nat_xor1_xor1]
  have hsb_pn : EvSideBounds F_cur r_off h0 vs2 vsG 0#32 np pos_mask pl neg_off nn neg_mask := by
    refine ⟨by omega, by change 0 + np.toNat ≤ bveHeapIdx h0; omega, hno_hi, hpm_hi, hnm_hi,
      hbhi_lt_r, hr_off_le, hscap_ge, ?_, ?_⟩
    · intro i hi
      change BveSlotOk _ _ _ _ pl.toNat (vsG.scratch_buf[0 + i]?.getD 0#32)
      rw [Nat.zero_add, hpsG i hi, hpl_eq]
      exact bveSlotOk_of_entry (hpos2 i hi)
    · intro j hj
      rw [hnsG j hj, ← hnl_xor, hnl_eq]
      exact bveSlotOk_of_entry (hneg2 j hj)
  have htail' : ∀ (rp r_cnt w_est : BitVec 64) (fit : Bool) (hT : FullHdr) (vsT : ArrVals)
      (mT : Mem 64),
      EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp hT vsT mT →
      Jtail (rp, r_cnt, w_est, fit, ()) mT := fun rp rc we fit hT vsT mT hstT =>
    hJtail rp rc we fit hT vsT mT hstT.inv hstT.refs hstT.alen hstT.cv hstT.scap
      (fun i hi => (hstT.pre i (by omega)).trans (hpsG i hi))
      (fun j hj => (hstT.pre (neg_off.toNat + j) (by omega)).trans (hnsG j hj))
      hstT.hhi hstT.r_lo hstT.r_hi hstT.res
  refine wp_ternary_u32_any swap0 _ _ _ ?_
  refine wp_ternary_u32_any swap0 _ _ _ ?_
  refine wp_ternary_u32_any swap0 _ _ _ ?_
  refine wp_ternary_u32_any swap0 _ _ _ ?_
  refine wp_ternary_u32_any swap0 _ _ _ ?_
  refine wp_ternary_u32_any swap0 _ _ _ ?_
  refine wp_ternary_u32_any swap0 _ _ _ ?_
  refine wp_ternary_u32_any swap0 _ _ _ ?_
  refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
    (fun ng m' => m' = mG ∧ ng.toNat ≤ 3) ?_ ?_
  · rintro _ ng m' ⟨hm', hng_le⟩
    subst m'; rw [Blocks.get_here]; dsimp only
    cases swap0 with
    | true =>
      exact ev_res_groups_wp hF hDec hPush hGP hAsn (hsb_pn.swap hnl_xor) hpl_xor hng_le hstG
        hQ htail'
    | false =>
      exact ev_res_groups_wp hF hDec hPush hGP hAsn hsb_pn hnl_xor hng_le hstG hQ htail'
  · intro _ hJ388
    cases gf with
    | false =>
      sym =>
       fsteps_nogrp
       ftactic => exact ⟨rfl, by decide⟩
    | true =>
      sym =>
       fsteps_nogrp
       ftactic =>
        refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
          (fun ng m' => m' = mG ∧ ng.toNat ≤ 3) ?_ ?_
        · rintro _ ng m' ⟨hm', hng_le⟩
          subst m'; rw [Blocks.get_here]; dsimp only
          exact hJ388 ng mG ⟨rfl, hng_le⟩
        · intro _ hJ699
          cases rg <;> sym =>
           fsteps_nogrp
           ftactic => exact ⟨rfl, by decide⟩

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
