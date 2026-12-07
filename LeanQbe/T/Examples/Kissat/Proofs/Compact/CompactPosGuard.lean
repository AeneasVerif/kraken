/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.CompactTrail0
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc Positive-Level Guard Phase for `kissat_compact`

Decomposes `kissat_compact`'s `cur_level > 0` mapping/trail/reason validation loop into
`compactPosGuardBinExpr`, `compactPosGuardLoop3Expr`, `compactPosGuardRsnExpr`,
`compactPosGuardLoop2Expr`, `compactPosGuardExpr`, and their compositional WP proofs.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Src.Compact

@[expose] public def PosTrailEntryOk (h : FullHdr) (ncv : BitVec 64) (vs : ArrVals) (i : Nat) :
    Prop :=
  let v := (vs.trail[i]?.getD 0#32).toNat / 2
  v < h.cur_vars.toNat ∧ 0 < (vs.level[v]?.getD 0#32).toNat ∧
  (vs.work_stk1[v]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat ∧
  let r0 := vs.reason[v]?.getD 0xFFFFFFFF#32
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
    2 ≤ ((List.range sz).filter fun j =>
      0 < (vs.level[(vs.arena[r0.toNat + 3 + j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat).length)

@[expose] public def compactPosGuardBinExpr (old_cv ncv lvl_ptr ws1_ptr : Val i64)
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

@[expose] public def compactPosGuardLoop3Expr (old_cv ncv lvl_ptr ws1_ptr ar_ptr rpos : Val i64)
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

@[expose] public def compactPosGuardRsnExpr (old_cv ncv lvl_ptr ws1_ptr ar_ptr alen : Val i64)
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

@[expose] public def compactPosGuardLoop2Expr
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

@[expose] public def compactPosGuardExpr (hp old_cv ncv : Val i64) (J : Cont []) :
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

private theorem bv64_mul4_div4_of_lt {n : Nat} (hn : n < 2 ^ 60) :
    ((BitVec.ofNat 64 n) * 4#64).toNat / 4 = n := by
  have h1 : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_mul, h1, show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mul_div_left _ (by decide)]

private theorem list_range_filter_succ (p : Nat → Bool) (n : Nat) :
    ((List.range (n + 1)).filter p).length =
      ((List.range n).filter p).length + if p n then 1 else 0 := by
  rw [List.range_succ, List.filter_append, List.length_append]
  simp only [List.filter_cons, List.filter_nil]
  split <;> simp

private theorem list_getElem_eq_getD {α : Type} {xs : List α} {i : Nat}
    (hi : i < xs.length) (d : α) :
    xs[i] = xs[i]?.getD d :=
  (Option.getD_some (a := xs[i]) (b := d)).symm.trans
    (congrArg (Option.getD · d) (List.getElem?_eq_getElem hi).symm)

private theorem list_getElem_eq_getD_of_eq {α : Type} {xs : List α} {idx n : Nat}
    (hidx : idx = n) (hn : n < xs.length) (d : α) (hi : idx < xs.length := hidx ▸ hn) :
    xs[idx]'hi = xs[n]?.getD d := by
  subst hidx
  exact list_getElem_eq_getD hn d

private theorem bv32_ushr1_toNat (x : BitVec 32) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem compact_pos_guard_bin_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {h1 : FullHdr} {ncv : BitVec 64} {vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64}
    {r0 : BitVec 32} {init_ok : Bool} {J : Cont [.bool]}
    {Qbin : Tup Val [.bool] → Mem 64 → Prop}
    (hmx_1 : h1.max_vars.toNat < 2 * 2 ^ 28)
    (hcv1_le : h1.cur_vars.toNat ≤ h1.max_vars.toNat)
    (hlen_lvl : vs2.level.length = h1.max_vars.toNat)
    (hlen_ws1 : vs2.work_stk1.length = 2 * h1.max_vars.toNat)
    (hm : (array (t := i32) h1.level vs2.level ⋆ array (t := i32) h1.work_stk1 vs2.work_stk1 ⋆
      R) m2)
    (hfail : Qbin (false, ()) m2)
    (hok_step : (init_ok = true →
      let ov2 := (r0 &&& 0x7FFFFFFF#32).toNat / 2
      ov2 < h1.cur_vars.toNat ∧ 0 < (vs2.level[ov2]?.getD 0#32).toNat ∧
      (vs2.work_stk1[ov2]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat) → Qbin (init_ok, ()) m2)
    (hJ : ∀ xs m', Qbin xs m' → J xs m') :
    wp Γ Q X
      (compactPosGuardBinExpr h1.cur_vars ncv h1.level h1.work_stk1 r0 init_ok J) m2 := by
  unfold compactPosGuardBinExpr
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [.bool]) Qbin ?_ ?_
      · rintro _ ⟨ok', ⟨⟩⟩ m' hq
        rw [Blocks.get_here]; dsimp only
        exact hJ (ok', ()) m' hq
      · intro J_bin hJ_bin
        sym =>
          fsteps_nogrp
          · ftactic => exact hfail
          · ftactic => exact hfail
          · ftactic => exact hfail
          · ftactic =>
              rename_i h_ov2_ge h_lvl_nz
              refine hok_step fun _ => ?_
              have hmask : (2147483647 : BitVec 32) = 0x7FFFFFFF#32 := rfl
              simp only [hmask] at h_ov2_ge h_lvl_nz hc
              have hr_shr := bv32_ushr1_toNat (r0 &&& 0x7FFFFFFF#32)
              simp only [hr_shr] at h_ov2_ge h_lvl_nz hc
              rw [Nat.mod_eq_of_lt (by have := (r0 &&& 0x7FFFFFFF#32).isLt; omega)] at h_ov2_ge
              have hov2_lt : (r0 &&& 0x7FFFFFFF#32).toNat / 2 < h1.cur_vars.toNat := by omega
              rw [Nat.mod_eq_of_lt (by
                have := (vs2.work_stk1[(r0 &&& 0x7FFFFFFF#32).toNat / 2]).isLt; omega)] at hc
              have hlvl_d := list_getElem_eq_getD
                (by omega : (r0 &&& 0x7FFFFFFF#32).toNat / 2 < vs2.level.length) 0#32
              have hws_d := list_getElem_eq_getD
                (by omega : (r0 &&& 0x7FFFFFFF#32).toNat / 2 < vs2.work_stk1.length)
                0xFFFFFFFF#32
              rw [hlvl_d] at h_lvl_nz
              rw [hws_d] at hc
              refine ⟨hov2_lt, ?_, by omega⟩
              exact Nat.zero_lt_of_ne_zero fun hz => h_lvl_nz (BitVec.eq_of_toNat_eq hz)

private theorem compact_pos_guard_loop3_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {h1 : FullHdr} {ncv : BitVec 64} {vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64}
    {r0 sz32 : BitVec 32} {init_ok : Bool} {J : Cont [.bool]}
    {Qar : Tup Val [.bool] → Mem 64 → Prop}
    (_hmx_1 : h1.max_vars.toNat < 2 * 2 ^ 28)
    (hac_1 : h1.arena_cap.toNat < 2 * 2 ^ 28)
    (hcv1_le : h1.cur_vars.toNat ≤ h1.max_vars.toNat)
    (hal1_le : h1.arena_len.toNat ≤ h1.arena_cap.toNat)
    (hlen_lvl : vs2.level.length = h1.max_vars.toNat)
    (hlen_ws1 : vs2.work_stk1.length = 2 * h1.max_vars.toNat)
    (hlen_ar : vs2.arena.length = h1.arena_cap.toNat)
    (hsz32_eq : sz32 = vs2.arena[r0.toNat + 2]?.getD 0#32)
    (hsz_le : r0.toNat + 3 + sz32.toNat ≤ h1.arena_len.toNat)
    (hm : (array (t := i32) h1.level vs2.level ⋆ array (t := i32) h1.work_stk1 vs2.work_stk1 ⋆
      array (t := i32) h1.arena vs2.arena ⋆ R) m2)
    (hfail : Qar (false, ()) m2)
    (hok_step : (init_ok = true →
      let sz := (vs2.arena[r0.toNat + 2]?.getD 0#32).toNat
      (∀ j < sz,
        let qv := (vs2.arena[r0.toNat + 3 + j]?.getD 0#32).toNat / 2
        qv < h1.cur_vars.toNat ∧
        (0 < (vs2.level[qv]?.getD 0#32).toNat →
          (vs2.work_stk1[qv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)) ∧
      2 ≤ ((List.range sz).filter fun j => 0 <
        (vs2.level[(vs2.arena[r0.toNat + 3 + j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat).length) →
      Qar (init_ok, ()) m2)
    (hJ : ∀ xs m', Qar xs m' → J xs m') :
    wp Γ Q X
      (compactPosGuardLoop3Expr h1.cur_vars ncv h1.level h1.work_stk1 h1.arena
        (BitVec.setWidth 64 r0) sz32 init_ok J) m2 := by
  let posCount3 : Nat → Nat := fun j =>
    ((List.range j).filter fun k =>
      0 < (vs2.level[(vs2.arena[r0.toNat + 3 + k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat).length
  let Inv3 : { st : Bool × Nat × Nat // st.2.1 ≤ st.2.2 ∧ st.2.2 ≤ sz32.toNat } →
      Mem 64 → Prop := fun st m =>
    m = m2 ∧
    (st.1.1 = true → init_ok = true ∧
      st.1.2.1 = posCount3 st.1.2.2 ∧
      ∀ k < st.1.2.2,
        let qv := (vs2.arena[r0.toNat + 3 + k]?.getD 0#32).toNat / 2
        qv < h1.cur_vars.toNat ∧
        (0 < (vs2.level[qv]?.getD 0#32).toNat →
          (vs2.work_stk1[qv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat))
  unfold compactPosGuardLoop3Expr
  refine wp_while_state (ts := [.bool, i64, i64])
    (fun st : { s : Bool × Nat × Nat // s.2.1 ≤ s.2.2 ∧ s.2.2 ≤ sz32.toNat } =>
      (st.1.1, BitVec.ofNat 64 st.1.2.1, BitVec.ofNat 64 st.1.2.2, ()))
    (fun st => sz32.toNat - st.1.2.2) Inv3 ?_ ?_
  · intro J3 hJ3
    exact hJ3 ⟨(init_ok, 0, 0), Nat.zero_le _, Nat.zero_le _⟩ m2
      ⟨rfl, fun hok => ⟨hok, rfl, fun _ h0 => absurd h0 (Nat.not_lt_zero _)⟩⟩
  · intro J3 st3 mL3 ⟨hmL3, hinv3⟩ ih3
    subst mL3
    dsimp only
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hj_lt : st3.1.2.2 < sz32.toNat := by
            have h64_j : st3.1.2.2 < 2 ^ 64 := by have := st3.2; omega
            have h32_sz : sz32.toNat < 2 ^ 64 := by have := sz32.isLt; omega
            rw [Nat.mod_eq_of_lt h64_j, Nat.mod_eq_of_lt h32_sz] at hc
            exact hc
          have har_idx :
              (((BitVec.setWidth 64 r0 + 3#64 + BitVec.ofNat 64 st3.1.2.2) * 4#64).toNat / 4) =
                r0.toNat + 3 + st3.1.2.2 := by
            have hr0_32 := r0.isLt
            have h64_j : st3.1.2.2 < 2 ^ 64 := by have := st3.2; omega
            simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_setWidth,
              BitVec.toNat_ofNat]
            have : (3#64 : BitVec 64).toNat = 3 := rfl
            have : (4#64 : BitVec 64).toNat = 4 := rfl
            omega
          let qv := (vs2.arena[r0.toNat + 3 + st3.1.2.2]?.getD 0#32).toNat / 2
          refine wp_join_group (ts := [.bool, i64])
            (fun (ok', pc', _) m =>
              m = m2 ∧ pc'.toNat ≤ st3.1.2.2 + 1 ∧
              (ok' = true → st3.1.1 = true ∧
                pc'.toNat = posCount3 (st3.1.2.2 + 1) ∧
                qv < h1.cur_vars.toNat ∧
                (0 < (vs2.level[qv]?.getD 0#32).toNat →
                  (vs2.work_stk1[qv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat))) ?_ ?_
          · rintro _ ⟨ok', pc', ⟨⟩⟩ m' ⟨hm', hpc_le, hstep⟩
            subst m'
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              ftactic =>
                have h64 : st3.1.2.2 + 1 < 2 ^ 64 := by have := st3.2; omega
                have hnext : BitVec.ofNat 64 st3.1.2.2 + 1 =
                    BitVec.ofNat 64 (st3.1.2.2 + 1) := by
                  apply BitVec.eq_of_toNat_eq
                  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
                  have : (1 : BitVec 64).toNat = 1 := rfl
                  omega
                have hpc_bv : BitVec.ofNat 64 pc'.toNat = pc' :=
                  BitVec.eq_of_toNat_eq (by simp)
                rw [hnext, ← hpc_bv]
                refine ih3 ⟨(ok', pc'.toNat, st3.1.2.2 + 1), hpc_le, hj_lt⟩ m2
                  (by dsimp only; omega) ⟨rfl, fun hok => ?_⟩
                obtain ⟨hst3_ok, hpc_eq, hqv_lt, hws_lt⟩ := hstep hok
                refine ⟨(hinv3 hst3_ok).1, hpc_eq, fun k hk => ?_⟩
                dsimp only at hk
                by_cases hk_eq : k = st3.1.2.2
                · subst hk_eq
                  exact ⟨hqv_lt, hws_lt⟩
                · exact (hinv3 hst3_ok).2.2 k (by omega)
          · intro J_ar3 hJ_ar3
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hpc64 : st3.1.2.1 < 2 ^ 64 := by have := st3.2; omega
                  refine ⟨rfl, ?_, fun h => by cases h⟩
                  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpc64]
                  have := st3.2; omega
              · ftactic =>
                  have hr0_lt := r0.isLt
                  have har_eq :
                      (r0.toNat + 3 + st3.1.2.2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                        r0.toNat + 3 + st3.1.2.2 := by
                    have := st3.2; omega
                  have har_d := list_getElem_eq_getD_of_eq har_eq
                    (by omega : r0.toNat + 3 + st3.1.2.2 < vs2.arena.length) 0#32
                  have hqv_nat := bv32_ushr1_toNat (vs2.arena[r0.toNat + 3 + st3.1.2.2]?.getD 0#32)
                  rw [har_d, hqv_nat] at hc
                  rw [Nat.mod_eq_of_lt (by
                    have := (vs2.arena[r0.toNat + 3 + st3.1.2.2]?.getD 0#32).isLt
                    omega)] at hc
                  have hqv_lt : qv < h1.cur_vars.toNat := by dsimp only [qv]; omega
                  have hqv_arg :
                      ((vs2.arena[(r0.toNat + 3 + st3.1.2.2) % 2 ^ 64 * (4 % 2 ^ 64) %
                          2 ^ 64 / 4]'(by
                        rw [har_eq]; omega)) >>> (1 : Nat)).toNat = qv := by
                    rw [har_d]; exact hqv_nat
                  have hlvl_d_arg := list_getElem_eq_getD_of_eq hqv_arg
                    (by omega : qv < vs2.level.length) 0#32
                  have hws_d_arg := list_getElem_eq_getD_of_eq hqv_arg
                    (by omega : qv < vs2.work_stk1.length) 0xFFFFFFFF#32
                  let LvlOk3 : Tup Val [.bool, i64] → Mem 64 → Prop := fun (ok', pc', _) m =>
                    m = m2 ∧ pc'.toNat ≤ st3.1.2.2 + 1 ∧
                    (ok' = true → st3.1.1 = true ∧
                      pc'.toNat = st3.1.2.1 +
                        (if 0 < (vs2.level[qv]?.getD 0#32).toNat then 1 else 0) ∧
                      (0 < (vs2.level[qv]?.getD 0#32).toNat →
                        (vs2.work_stk1[qv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat))
                  refine wp_join_group (ts := [.bool, i64]) LvlOk3 ?_ ?_
                  · rintro _ ⟨ok', pc', ⟨⟩⟩ m' ⟨hm', hpc_le, hlvl_ok⟩
                    subst m'
                    rw [Blocks.get_here]; dsimp only
                    refine hJ_ar3 (ok', pc', ()) m2 ⟨rfl, hpc_le, fun hok => ?_⟩
                    obtain ⟨hst3_ok, hpc_eq, hws_lt⟩ := hlvl_ok hok
                    obtain ⟨_, hpc_prev, _⟩ := hinv3 hst3_ok
                    refine ⟨hst3_ok, ?_, hqv_lt, hws_lt⟩
                    rw [hpc_eq, hpc_prev]
                    dsimp only [posCount3, qv]
                    rw [list_range_filter_succ]
                    by_cases hl : 0 < (vs2.level[qv]?.getD 0#32).toNat <;>
                      simp [qv, hl]
                  · intro J_lvl hJ_lvl
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          rw [hlvl_d_arg] at hc
                          have hlvl_gt : 0 < (vs2.level[qv]?.getD 0#32).toNat := hc
                          refine wp_join_group (ts := [.bool])
                            (fun (ok', _) m =>
                              m = m2 ∧
                              (ok' = true → st3.1.1 = true ∧
                                (vs2.work_stk1[qv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)) ?_ ?_
                          · rintro _ ⟨ok', ⟨⟩⟩ m' ⟨hm', hws_ok⟩
                            subst m'
                            rw [Blocks.get_here]; dsimp only
                            have hpc64 : st3.1.2.1 < 2 ^ 64 := by have := st3.2; omega
                            have hpc_add :
                                (BitVec.ofNat 64 st3.1.2.1 + 1).toNat = st3.1.2.1 + 1 := by
                              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
                              have : (1 : BitVec 64).toNat = 1 := rfl
                              omega
                            refine hJ_lvl (ok', BitVec.ofNat 64 st3.1.2.1 + 1, ()) m2
                              ⟨rfl, by rw [hpc_add]; have := st3.2; omega, fun hok => ?_⟩
                            obtain ⟨hst3_ok, hws_lt⟩ := hws_ok hok
                            refine ⟨hst3_ok, ?_, fun _ => hws_lt⟩
                            rw [hpc_add]
                            split
                            · rfl
                            · next hneg => exact absurd hlvl_gt hneg
                          · intro J_ws hJ_ws
                            sym =>
                              fsteps_nogrp
                              · ftactic => exact ⟨rfl, fun h => by cases h⟩
                              · ftactic =>
                                  rw [hws_d_arg] at hc
                                  rw [Nat.mod_eq_of_lt (by
                                    have := (vs2.work_stk1[qv]?.getD 0xFFFFFFFF#32).isLt
                                    omega)] at hc
                                  exact ⟨rfl, fun hok => ⟨hok, by dsimp only [qv] at hc ⊢; omega⟩⟩
                      · ftactic =>
                          rw [hlvl_d_arg] at hc
                          have hlvl_zero : ¬ (0 < (vs2.level[qv]?.getD 0#32).toNat) := by
                            dsimp only [qv] at hc ⊢; exact hc
                          have hpc64 : st3.1.2.1 < 2 ^ 64 := by have := st3.2; omega
                          refine ⟨rfl, ?_, fun hok => ⟨hok, ?_, fun hpos => absurd hpos hlvl_zero⟩⟩
                          · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpc64]
                            have := st3.2; omega
                          · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpc64]
                            split
                            · next hpos => exact absurd hpos hlvl_zero
                            · rfl
      · ftactic =>
          have hsz_eq : st3.1.2.2 = sz32.toNat := by
            have h64_j : st3.1.2.2 < 2 ^ 64 := by have := st3.2; omega
            have h32_sz : sz32.toNat < 2 ^ 64 := by have := sz32.isLt; omega
            rw [Nat.mod_eq_of_lt h64_j, Nat.mod_eq_of_lt h32_sz] at hc
            have := st3.2; omega
          refine wp_join_group (ts := [.bool]) Qar ?_ ?_
          · rintro _ ⟨ok', ⟨⟩⟩ m' hq
            rw [Blocks.get_here]; dsimp only
            exact hJ (ok', ()) m' hq
          · intro J_pc hJ_pc
            sym =>
              fsteps_nogrp
              · ftactic => exact hfail
              · ftactic =>
                  have hpc64 : st3.1.2.1 < 2 ^ 64 := by have := st3.2; omega
                  rw [Nat.mod_eq_of_lt hpc64] at hc
                  by_cases hst3_ok : st3.1.1 = true
                  · obtain ⟨hinit, hcnt, hrest⟩ := hinv3 hst3_ok
                    rw [hst3_ok, ← hinit]
                    refine hok_step fun _ => ?_
                    refine ⟨fun j hj => hrest j (by rw [hsz_eq, hsz32_eq]; exact hj), ?_⟩
                    have hge2 : 2 ≤ st3.1.2.1 := Nat.le_of_not_lt hc
                    rw [hcnt] at hge2
                    rw [← hsz32_eq, ← hsz_eq]
                    exact hge2
                  · simp only [Bool.not_eq_true] at hst3_ok
                    rw [hst3_ok]
                    exact hfail

private theorem compact_pos_guard_rsn_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {h1 : FullHdr} {ncv : BitVec 64} {vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64}
    {r0 : BitVec 32} {init_ok : Bool} {J : Cont [.bool]}
    {Qrsn : Tup Val [.bool] → Mem 64 → Prop}
    (hmx_1 : h1.max_vars.toNat < 2 * 2 ^ 28)
    (hac_1 : h1.arena_cap.toNat < 2 * 2 ^ 28)
    (hcv1_le : h1.cur_vars.toNat ≤ h1.max_vars.toNat)
    (hal1_le : h1.arena_len.toNat ≤ h1.arena_cap.toNat)
    (hlen_lvl : vs2.level.length = h1.max_vars.toNat)
    (hlen_ws1 : vs2.work_stk1.length = 2 * h1.max_vars.toNat)
    (hlen_ar : vs2.arena.length = h1.arena_cap.toNat)
    (hm : (array (t := i32) h1.level vs2.level ⋆ array (t := i32) h1.work_stk1 vs2.work_stk1 ⋆
      array (t := i32) h1.arena vs2.arena ⋆ R) m2)
    (hfail : Qrsn (false, ()) m2)
    (hok_step : (init_ok = true →
      r0 = 0xFFFFFFFF#32 ∨
      ((r0 &&& 0x80000000#32) ≠ 0#32 ∧
        let ov2 := (r0 &&& 0x7FFFFFFF#32).toNat / 2
        ov2 < h1.cur_vars.toNat ∧ 0 < (vs2.level[ov2]?.getD 0#32).toNat ∧
        (vs2.work_stk1[ov2]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat) ∨
      ((r0 &&& 0x80000000#32) = 0#32 ∧
        r0.toNat + 3 ≤ h1.arena_len.toNat ∧
        let sz := (vs2.arena[r0.toNat + 2]?.getD 0#32).toNat
        r0.toNat + 3 + sz ≤ h1.arena_len.toNat ∧
        (∀ j < sz,
          let qv := (vs2.arena[r0.toNat + 3 + j]?.getD 0#32).toNat / 2
          qv < h1.cur_vars.toNat ∧
          (0 < (vs2.level[qv]?.getD 0#32).toNat →
            (vs2.work_stk1[qv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)) ∧
        2 ≤ ((List.range sz).filter fun j =>
          let lj := vs2.arena[r0.toNat + 3 + j]?.getD 0#32
          0 < (vs2.level[lj.toNat / 2]?.getD 0#32).toNat).length)) →
      Qrsn (init_ok, ()) m2)
    (hJ : ∀ xs m', Qrsn xs m' → J xs m') :
    wp Γ Q X
      (compactPosGuardRsnExpr h1.cur_vars ncv h1.level h1.work_stk1 h1.arena h1.arena_len
        r0 init_ok J) m2 := by
  unfold compactPosGuardRsnExpr
  refine wp_join_group (ts := [.bool]) Qrsn ?_ ?_
  · rintro _ ⟨ok', ⟨⟩⟩ m' hq
    rw [Blocks.get_here]; dsimp only
    exact hJ (ok', ()) m' hq
  · intro J_rsn1 hJ_rsn1
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine wp_join_group (ts := [.bool]) Qrsn ?_ ?_
          · rintro _ ⟨ok', ⟨⟩⟩ m' hq
            rw [Blocks.get_here]; dsimp only
            exact hJ_rsn1 (ok', ()) m' hq
          · intro J_rsn2 hJ_rsn2
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hmask : (2147483648 : BitVec 32) = 0x80000000#32 := rfl
                  have hz32 : (0 : BitVec 32) = 0#32 := rfl
                  have hr0_bin : (r0 &&& 0x80000000#32) ≠ 0#32 := by
                    simpa only [hmask, hz32] using hc
                  have hm_bin : (array (t := i32) h1.level vs2.level ⋆
                      array (t := i32) h1.work_stk1 vs2.work_stk1 ⋆
                      (array (t := i32) h1.arena vs2.arena ⋆ R)) m2 :=
                    sep_cast hm (by ac_rfl)
                  exact compact_pos_guard_bin_wp hmx_1 hcv1_le hlen_lvl hlen_ws1 hm_bin hfail
                    (fun h => hok_step fun hinit => Or.inr (Or.inl ⟨hr0_bin, h hinit⟩))
                    fun xs m' hq => hJ_rsn2 xs m' hq
              · ftactic =>
                  refine wp_join_group (ts := [.bool]) Qrsn ?_ ?_
                  · rintro _ ⟨ok', ⟨⟩⟩ m' hq
                    rw [Blocks.get_here]; dsimp only
                    exact hJ_rsn2 (ok', ()) m' hq
                  · intro J_ar1 hJ_ar1
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hfail
                      · ftactic =>
                          rename_i _h_not_ff h_bin_z
                          have hmask : (2147483648 : BitVec 32) = 0x80000000#32 := rfl
                          have hz32 : (0 : BitVec 32) = 0#32 := rfl
                          have hr0_lg : (r0 &&& 0x80000000#32) = 0#32 := by
                            simpa only [hmask, hz32] using h_bin_z
                          have hr0_lt := r0.isLt
                          have h3_val : (BitVec.toNat (3 : BitVec 64)) = 3 := rfl
                          rw [h3_val, Nat.mod_eq_of_lt (by omega)] at hc
                          have hr0_3 : r0.toNat + 3 ≤ h1.arena_len.toNat := by omega
                          refine wp_join_group (ts := [.bool]) Qrsn ?_ ?_
                          · rintro _ ⟨ok', ⟨⟩⟩ m' hq
                            rw [Blocks.get_here]; dsimp only
                            exact hJ_ar1 (ok', ()) m' hq
                          · intro J_ar2 hJ_ar2
                            sym =>
                              fsteps_nogrp
                              · ftactic => exact hfail
                              · ftactic =>
                                  have har_idx2 :
                                      (r0.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                                        r0.toNat + 2 := by
                                    omega
                                  have har_d := list_getElem_eq_getD_of_eq har_idx2
                                    (by omega : r0.toNat + 2 < vs2.arena.length) 0#32
                                  rw [har_d] at hc
                                  have har2_idx :
                                      ((BitVec.setWidth 64 r0 + 2#64) * 4#64).toNat / 4 =
                                        r0.toNat + 2 := by
                                    simp only [BitVec.toNat_mul, BitVec.toNat_add,
                                      BitVec.toNat_setWidth,
                                      show (2#64 : BitVec 64).toNat = 2 from rfl,
                                      show (4#64 : BitVec 64).toNat = 4 from rfl]
                                    omega
                                  have hsz_eq_arg := list_getElem_eq_getD_of_eq har2_idx
                                    (by omega : r0.toNat + 2 < vs2.arena.length) 0#32
                                  let sz32 := vs2.arena[r0.toNat + 2]?.getD 0#32
                                  have hsz32_lt := sz32.isLt
                                  have h3_val : (BitVec.toNat (3 : BitVec 64)) = 3 := rfl
                                  rw [h3_val, Nat.mod_eq_of_lt
                                    (by dsimp only [sz32] at hsz32_lt ⊢; omega)] at hc
                                  have hsz_le : r0.toNat + 3 + sz32.toNat ≤ h1.arena_len.toNat := by
                                    dsimp only [sz32]; omega
                                  exact compact_pos_guard_loop3_wp hmx_1 hac_1 hcv1_le hal1_le
                                    hlen_lvl hlen_ws1 hlen_ar hsz_eq_arg
                                    (by rw [hsz_eq_arg]; exact hsz_le) hm hfail
                                    (fun h => hok_step fun hinit =>
                                      Or.inr (Or.inr ⟨hr0_lg, hr0_3, hsz_le, h hinit⟩))
                                    fun xs m' hq => hJ_ar2 xs m' hq
      · ftactic =>
          exact hok_step fun _ => Or.inl hc

private theorem compact_pos_guard_loop2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {h1 : FullHdr} {ncv : BitVec 64} {vs2 : ArrVals}
    {R : Mem 64 → Prop} {m2 : Mem 64} {init_ok : Bool} {J : Cont []}
    (hb1_c : CompactHdrBounds h1)
    (hlen_lvl : vs2.level.length = h1.max_vars.toNat)
    (hlen_rsn : vs2.reason.length = h1.max_vars.toNat)
    (hlen_trl : vs2.trail.length = h1.max_vars.toNat)
    (hlen_ws1 : vs2.work_stk1.length = 2 * h1.max_vars.toNat)
    (hlen_ar : vs2.arena.length = h1.arena_cap.toNat)
    (hm : (array (t := i32) h1.level vs2.level ⋆ array (t := i32) h1.reason vs2.reason ⋆
      array (t := i32) h1.trail vs2.trail ⋆ array (t := i32) h1.work_stk1 vs2.work_stk1 ⋆
      array (t := i32) h1.arena vs2.arena ⋆ R) m2)
    (hfdec_all : init_ok = true →
      ∀ L, 1 ≤ L → L ≤ h1.cur_level.toNat →
        let dv := (vs2.frame_dec[L]?.getD 0#32).toNat / 2
        dv < h1.cur_vars.toNat ∧ (vs2.work_stk1[dv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)
    (hJs : ∀ m', (m' = m2 ∧ (0 < h1.cur_level.toNat → PosLevelGuardOk h1 ncv vs2)) → J () m')
    (hret1 : Q (1#64, ()) m2) :
    wp Γ Q X
      (compactPosGuardLoop2Expr h1.cur_vars ncv h1.level h1.reason h1.trail h1.work_stk1
        h1.arena h1.trail_end h1.arena_len init_ok J) m2 := by
  have hmx_1 := hb1_c.dense.max_vars_lt
  have hac_1 := hb1_c.dense.arena_cap_lt
  have hcv1_le := hb1_c.dense.cur_vars_le
  have hte1_le := hb1_c.dense.trail_end_le
  have hal1_le := hb1_c.dense.arena_len_le
  unfold dimacsBound at hmx_1 hac_1
  let Inv2 : { st : Bool × Nat // st.2 ≤ h1.trail_end.toNat } → Mem 64 → Prop := fun st m =>
    m = m2 ∧ (st.1.1 = true → init_ok = true ∧
      ∀ i < st.1.2, PosTrailEntryOk h1 ncv vs2 i)
  unfold compactPosGuardLoop2Expr
  refine wp_while_state (ts := [.bool, i64])
    (fun st : { s : Bool × Nat // s.2 ≤ h1.trail_end.toNat } =>
      (st.1.1, BitVec.ofNat 64 st.1.2, ()))
    (fun st => h1.trail_end.toNat - st.1.2) Inv2 ?_ ?_
  · intro J2 hJ2
    exact hJ2 ⟨(init_ok, 0), Nat.zero_le _⟩ m2
      ⟨rfl, fun hok => ⟨hok, fun _ h0 => absurd h0 (Nat.not_lt_zero _)⟩⟩
  · intro J2 st2 mL2 ⟨hmL2, hinv2⟩ ih2
    subst mL2
    dsimp only
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hti_lt : st2.1.2 < h1.trail_end.toNat := by
            have h64 : st2.1.2 < 2 ^ 64 := by have := st2.2; omega
            rw [Nat.mod_eq_of_lt h64] at hc
            exact hc
          have htr_mul4 : ((BitVec.ofNat 64 st2.1.2) * 4#64).toNat / 4 = st2.1.2 :=
            bv64_mul4_div4_of_lt (by have := st2.2; omega)
          refine wp_join_group (ts := [.bool])
            (fun (ok', _) m' => Inv2 ⟨(ok', st2.1.2 + 1), by omega⟩ m') ?_ ?_
          · rintro _ ⟨ok', ⟨⟩⟩ m' hinv2'
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              ftactic =>
                have h64 : st2.1.2 + 1 < 2 ^ 64 := by have := st2.2; omega
                have hnext : BitVec.ofNat 64 st2.1.2 + 1 =
                    BitVec.ofNat 64 (st2.1.2 + 1) := by
                  apply BitVec.eq_of_toNat_eq
                  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
                  have : (1 : BitVec 64).toNat = 1 := rfl
                  omega
                simpa only [hnext] using ih2 ⟨(ok', st2.1.2 + 1), by omega⟩ m'
                  (by dsimp only; omega) hinv2'
          · intro J_tr hJ_tr
            sym =>
              fsteps_nogrp
              · ftactic => exact ⟨rfl, fun h => by cases h⟩
              · ftactic => exact ⟨rfl, fun h => by cases h⟩
              · ftactic => exact ⟨rfl, fun h => by cases h⟩
              · ftactic =>
                  rename_i hv_not_ge hlvl_ne
                  have hidx_tr :
                      (st2.1.2 % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4) = st2.1.2 := by
                    simpa only [BitVec.toNat_mul, BitVec.toNat_ofNat,
                      show (4#64 : BitVec 64).toNat = 4 from rfl] using htr_mul4
                  simp only [hidx_tr] at hv_not_ge hlvl_ne hc
                  have htrl_eq := list_getElem_eq_getD (by omega : st2.1.2 < vs2.trail.length) 0#32
                  have hv_nat := bv32_ushr1_toNat (vs2.trail[st2.1.2]?.getD 0#32)
                  simp only [htrl_eq, hv_nat] at hv_not_ge hlvl_ne hc
                  rw [Nat.mod_eq_of_lt (by
                    have := (vs2.trail[st2.1.2]?.getD 0#32).isLt; omega)] at hv_not_ge
                  have hv_lt : (vs2.trail[st2.1.2]?.getD 0#32).toNat / 2 < h1.cur_vars.toNat := by
                    omega
                  have hlvl_d := list_getElem_eq_getD
                    (by omega : (vs2.trail[st2.1.2]?.getD 0#32).toNat / 2 < vs2.level.length) 0#32
                  have hlvl_pos : 0 <
                      (vs2.level[(vs2.trail[st2.1.2]?.getD 0#32).toNat / 2]?.getD 0#32).toNat := by
                    rw [hlvl_d] at hlvl_ne
                    exact Nat.zero_lt_of_ne_zero fun hz => hlvl_ne (BitVec.eq_of_toNat_eq hz)
                  have hws_d := list_getElem_eq_getD
                    (by omega : (vs2.trail[st2.1.2]?.getD 0#32).toNat / 2 < vs2.work_stk1.length)
                    0xFFFFFFFF#32
                  have hmap_lt :
                      (vs2.work_stk1[(vs2.trail[st2.1.2]?.getD 0#32).toNat / 2]?.getD
                        0xFFFFFFFF#32).toNat < ncv.toNat := by
                    rw [Nat.mod_eq_of_lt (by
                      have := (vs2.work_stk1[(vs2.trail[st2.1.2]?.getD 0#32).toNat / 2]).isLt
                      omega)] at hc
                    rw [← hws_d]
                    omega
                  let v := (vs2.trail[st2.1.2]?.getD 0#32).toNat / 2
                  have hrsn_d := list_getElem_eq_getD
                    (by omega : v < vs2.reason.length) 0xFFFFFFFF#32
                  let r0 := vs2.reason[v]?.getD 0xFFFFFFFF#32
                  have hm_rsn : (array (t := i32) h1.level vs2.level ⋆
                      array (t := i32) h1.work_stk1 vs2.work_stk1 ⋆
                      array (t := i32) h1.arena vs2.arena ⋆
                      (array (t := i32) h1.reason vs2.reason ⋆
                       array (t := i32) h1.trail vs2.trail ⋆ R)) m2 :=
                    sep_cast hm (by ac_rfl)
                  have hrsn_arg := list_getElem_eq_getD_of_eq
                    (show ((vs2.trail[(BitVec.ofNat 64 st2.1.2 * 4#64).toNat / 4]'(by
                        rw [htr_mul4]; omega)) >>> (1 : Nat)).toNat = v by
                      have h2 := list_getElem_eq_getD_of_eq htr_mul4
                        (by omega : st2.1.2 < vs2.trail.length) 0#32
                      simp only [h2]; exact bv32_ushr1_toNat _)
                    (by omega : v < vs2.reason.length) 0xFFFFFFFF#32
                  rw [hrsn_arg]
                  exact compact_pos_guard_rsn_wp hmx_1 hac_1 hcv1_le hal1_le
                    hlen_lvl hlen_ws1 hlen_ar hm_rsn ⟨rfl, fun h => by cases h⟩
                    (fun hrsn_ok => ⟨rfl, fun hok => by
                      have hst2_ok : st2.1.1 = true := hok
                      refine ⟨(hinv2 hst2_ok).1, fun k hk => ?_⟩
                      dsimp only at hk
                      by_cases hk_eq : k = st2.1.2
                      · subst hk_eq
                        exact ⟨hv_lt, hlvl_pos, hmap_lt, hrsn_ok hst2_ok⟩
                      · exact (hinv2 hst2_ok).2 k (by omega)⟩)
                    fun xs m' h => hJ_tr xs m' h
      · ftactic =>
          rename_i hc_tr_exit
          have hst2_eq : st2.1.2 = h1.trail_end.toNat := by
            have h64 : st2.1.2 < 2 ^ 64 := by have := st2.2; omega
            rw [Nat.mod_eq_of_lt h64] at hc_tr_exit
            have := st2.2; omega
          refine ⟨rfl, fun _ => ⟨hfdec_all (hinv2 hc).1, fun i hi => ?_⟩⟩
          exact (hinv2 hc).2 i (by omega)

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
  have hmx_1 := hb1_c.dense.max_vars_lt
  have hac_1 := hb1_c.dense.arena_cap_lt
  have hcv1_le := hb1_c.dense.cur_vars_le
  have hte1_le := hb1_c.dense.trail_end_le
  have hal1_le := hb1_c.dense.arena_len_le
  unfold dimacsBound at hmx_1 hac_1
  have hlen_lvl : vs2.level.length = h1.max_vars.toNat := hlen2 .level (by decide)
  have hlen_rsn : vs2.reason.length = h1.max_vars.toNat := hlen2 .reason (by decide)
  have hlen_trl : vs2.trail.length = h1.max_vars.toNat := hlen2 .trail (by decide)
  have hlen_fd : vs2.frame_dec.length = h1.max_vars.toNat + 1 := hlen2 .frame_dec (by decide)
  have hlen_ws1 : vs2.work_stk1.length = 2 * h1.max_vars.toNat := hlen2 .work_stk1 (by decide)
  have hlen_ar : vs2.arena.length = h1.arena_cap.toNat := hlen2 .arena (by decide)
  unfold compactPosGuardExpr
  sym =>
    fsteps_nogrp
    · ftactic =>
        let subPG : List ArrayFieldTag :=
          [.level, .reason, .trail, .frame_dec, .work_stk1, .arena]
        have hsubPG : subPG ⊆ compactArrs := by decide
        rw [ArrSet.carve subPG hsubPG compactArrs_nodup (by decide)] at hm2
        simp only [subPG, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp] at hm2
        replace hm2 : (Eq (h1.At hp) ⋆ array (t := i32) h1.frame_dec vs2.frame_dec ⋆
            array (t := i32) h1.work_stk1 vs2.work_stk1 ⋆
            (array (t := i32) h1.level vs2.level ⋆ array (t := i32) h1.reason vs2.reason ⋆
              array (t := i32) h1.trail vs2.trail ⋆ array (t := i32) h1.arena vs2.arena ⋆
              ArrSet h1 (compactArrs.filter (· ∉ subPG)) vs2 ⋆ F hp h1 ⋆
              array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h1 ⋆ R)) m2 :=
          sep_cast hm2 (by ac_rfl)
        let Inv1 : { st : Bool × Nat // 1 ≤ st.2 ∧ st.2 ≤ h1.cur_level.toNat + 1 } →
            Mem 64 → Prop := fun st m =>
          m = m2 ∧ (st.1.1 = true → ∀ L, 1 ≤ L → L < st.1.2 →
            let dv := (vs2.frame_dec[L]?.getD 0#32).toNat / 2
            dv < h1.cur_vars.toNat ∧ (vs2.work_stk1[dv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)
        refine wp_while_state (ts := [.bool, i64])
          (fun st : { s : Bool × Nat // 1 ≤ s.2 ∧ s.2 ≤ h1.cur_level.toNat + 1 } =>
            (st.1.1, BitVec.ofNat 64 st.1.2, ()))
          (fun st => h1.cur_level.toNat + 1 - st.1.2) Inv1 ?_ ?_
        · intro J1 hJ1
          exact hJ1 ⟨(true, 1), by omega, by omega⟩ m2
            ⟨rfl, fun _ _ h1L hL1 => False.elim (by dsimp only at hL1; omega)⟩
        · intro J1 st1 mL ⟨hmL, hinv1⟩ ih1
          subst mL
          dsimp only
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hli_le : st1.1.2 ≤ h1.cur_level.toNat := by
                  have h64 : st1.1.2 < 2 ^ 64 := by have := st1.2; omega
                  rw [Nat.mod_eq_of_lt h64] at hc
                  exact hc
                have hli_mul4 : ((BitVec.ofNat 64 st1.1.2) * 4#64).toNat / 4 = st1.1.2 :=
                  bv64_mul4_div4_of_lt (by have := st1.2; omega)
                refine wp_join_group (ts := [.bool])
                  (fun (ok', _) m' =>
                    Inv1 ⟨(ok', st1.1.2 + 1), by omega, by omega⟩ m') ?_ ?_
                · rintro _ ⟨ok', ⟨⟩⟩ m' hinv1'
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      have h64 : st1.1.2 + 1 < 2 ^ 64 := by have := st1.2; omega
                      have hnext : BitVec.ofNat 64 st1.1.2 + 1 =
                          BitVec.ofNat 64 (st1.1.2 + 1) := by
                        apply BitVec.eq_of_toNat_eq
                        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
                        have : (1 : BitVec 64).toNat = 1 := rfl
                        omega
                      simpa only [hnext] using ih1 ⟨(ok', st1.1.2 + 1), by omega, by omega⟩ m'
                        (by dsimp only; omega) hinv1'
                · intro J_fd hJ_fd
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact ⟨rfl, fun h => by cases h⟩
                    · ftactic => exact ⟨rfl, fun h => by cases h⟩
                    · ftactic =>
                        rename_i hdv_lt
                        refine ⟨rfl, fun hok L h1L hL_lt => ?_⟩
                        by_cases hL : L = st1.1.2
                        · rw [hL]
                          have hidx_eq :
                              (st1.1.2 % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4) =
                                st1.1.2 := by
                            simpa only [BitVec.toNat_mul, BitVec.toNat_ofNat,
                              show (4#64 : BitVec 64).toNat = 4 from rfl] using hli_mul4
                          simp only [hidx_eq] at hdv_lt hc
                          have hfd_L := list_getElem_eq_getD
                            (by omega : st1.1.2 < vs2.frame_dec.length) 0#32
                          have hdv_nat := bv32_ushr1_toNat (vs2.frame_dec[st1.1.2]?.getD 0#32)
                          simp only [hfd_L, hdv_nat] at hdv_lt hc
                          rw [Nat.mod_eq_of_lt (by
                            have := (vs2.frame_dec[st1.1.2]?.getD 0#32).isLt; omega)] at hdv_lt
                          have hlt_cv : (vs2.frame_dec[st1.1.2]?.getD 0#32).toNat / 2 <
                              h1.cur_vars.toNat := by
                            omega
                          rw [Nat.mod_eq_of_lt (by
                            have := (vs2.work_stk1[(vs2.frame_dec[st1.1.2]?.getD 0#32).toNat /
                              2]).isLt
                            omega)] at hc
                          have hd_eq := list_getElem_eq_getD
                            (by omega : (vs2.frame_dec[st1.1.2]?.getD 0#32).toNat / 2 <
                              vs2.work_stk1.length) 0xFFFFFFFF#32
                          exact ⟨hlt_cv, by rw [← hd_eq]; omega⟩
                        · dsimp only at hL_lt
                          exact hinv1 hok L h1L (by omega)
            · ftactic =>
                have hst1_eq : st1.1.2 = h1.cur_level.toNat + 1 := by
                  have h64 : st1.1.2 < 2 ^ 64 := by have := st1.2; omega
                  rw [Nat.mod_eq_of_lt h64] at hc
                  have := st1.2; omega
                have hfdec_all : st1.1.1 = true →
                    ∀ L, 1 ≤ L → L ≤ h1.cur_level.toNat →
                      let dv := (vs2.frame_dec[L]?.getD 0#32).toNat / 2
                      dv < h1.cur_vars.toNat ∧
                      (vs2.work_stk1[dv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat :=
                  fun hok L h1L hL_le => hinv1 hok L h1L (by omega)
                have hm2_l2 : (array (t := i32) h1.level vs2.level ⋆
                    array (t := i32) h1.reason vs2.reason ⋆
                    array (t := i32) h1.trail vs2.trail ⋆
                    array (t := i32) h1.work_stk1 vs2.work_stk1 ⋆
                    array (t := i32) h1.arena vs2.arena ⋆
                    (Eq (h1.At hp) ⋆ array (t := i32) h1.frame_dec vs2.frame_dec ⋆
                      ArrSet h1 (compactArrs.filter (· ∉ subPG)) vs2 ⋆ F hp h1 ⋆
                      array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h1 ⋆ R)) m2 :=
                  sep_cast hm2 (by ac_rfl)
                exact compact_pos_guard_loop2_wp hb1_c hlen_lvl hlen_rsn hlen_trl hlen_ws1 hlen_ar
                  hm2_l2 hfdec_all hJs hret1
    · ftactic =>
        exact ⟨rfl, fun h => False.elim (hc h)⟩


end LeanQbe.T.Examples.Kissat.Proofs.Compact
