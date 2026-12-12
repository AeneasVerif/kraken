/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.CompactTrail0
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# FrameCalc Positive-Level Guard Phase for `kissat_compact`

Decomposes `kissat_compact`'s `cur_level > 0` mapping/trail/reason validation loop into
`compactPosGuardBinExpr`, `compactPosGuardLoop3Expr`, `compactPosGuardRsnExpr`,
`compactPosGuardLoop2Expr`, `compactPosGuardExpr`, and their compositional WP proofs.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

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

private noncomputable def compactPosGuardLoop3StepSub
    (old_cv ncv lvl_ptr ws1_ptr ar_ptr rpos : Val i64)
    (p : Tup Val [.bool, i64, i64]) (Js_3 : Cont [.bool, i64, i64]) : Expr Val Cont [i64] :=
  Expr.let_ ⟨OpCode.add i64, (Arg.var rpos, Arg.imm 3, ())⟩ fun p_53 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var p_53.fst, Arg.var p.snd.snd.fst, ())⟩ fun p_54 =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p_54.fst, Arg.imm 4, ())⟩ fun p_55 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var ar_ptr, Arg.var p_55.fst, ())⟩ fun p_56 =>
  Expr.load i32 (Arg.var p_56.fst) fun ld_16 =>
  Expr.let_ ⟨OpCode.lshr i32, (Arg.var ld_16, Arg.imm 1, ())⟩ fun p_57 =>
  Expr.group (sig := [[.bool, i64]]) (fun _Js =>
    Blocks.cons (fun p_58 =>
      Expr.let_ ⟨OpCode.add i64, (Arg.var p.snd.snd.fst, Arg.imm 1, ())⟩ fun p =>
      Expr.jump Js_3 (Arg.var p_58.fst, Arg.var p_58.snd.fst, Arg.var p.fst, ()))
    Blocks.nil) fun Js =>
  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_57.fst, ())⟩ fun p_58 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
    (Arg.var p_58.fst, Arg.var old_cv, ())⟩ fun p_59 =>
  Expr.jnz (Arg.var p_59.fst)
    (Expr.jump Js.fst (Arg.imm false, Arg.var p.snd.fst, ()))
    (Expr.group (sig := [[.bool, i64]]) (fun _Js_4 =>
       Blocks.cons (fun p => Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, ()))
       Blocks.nil) fun Js =>
     Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_57.fst, ())⟩ fun p_60 =>
     Expr.let_ ⟨OpCode.mul i64, (Arg.var p_60.fst, Arg.imm 4, ())⟩ fun p_61 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var lvl_ptr, Arg.var p_61.fst, ())⟩ fun p_62 =>
     Expr.load i32 (Arg.var p_62.fst) fun ld =>
     Expr.let_ ⟨OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
       (Arg.var ld, Arg.imm 0, ())⟩ fun p_63 =>
     Expr.jnz (Arg.var p_63.fst)
       (Expr.group (sig := [[.bool]]) (fun _Js_4 =>
          Blocks.cons (fun p_64 =>
            Expr.let_ ⟨OpCode.add i64, (Arg.var p.snd.fst, Arg.imm 1, ())⟩ fun p =>
            Expr.jump Js.fst (Arg.var p_64.fst, Arg.var p.fst, ()))
          Blocks.nil) fun Js =>
        Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_57.fst, ())⟩ fun p_64 =>
        Expr.let_ ⟨OpCode.mul i64, (Arg.var p_64.fst, Arg.imm 4, ())⟩ fun p_65 =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var ws1_ptr, Arg.var p_65.fst, ())⟩ fun p_66 =>
        Expr.load i32 (Arg.var p_66.fst) fun ld =>
        Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p_67 =>
        Expr.let_ ⟨OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
          (Arg.var p_67.fst, Arg.var ncv, ())⟩ fun p_68 =>
        Expr.jnz (Arg.var p_68.fst)
          (Expr.jump Js.fst (Arg.imm false, ()))
          (Expr.jump Js.fst (Arg.var p.fst, ())))
       (Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, ())))

private noncomputable def compactPosGuardLoop2StepSub
    (old_cv ncv lvl_ptr rsn_ptr trl_ptr ws1_ptr ar_ptr alen : Val i64)
    (p : Tup Val [.bool, i64]) (Js_2 : Cont [.bool, i64]) : Expr Val Cont [i64] :=
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p.snd.fst, Arg.imm 4, ())⟩ fun p_21 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var trl_ptr, Arg.var p_21.fst, ())⟩ fun p_22 =>
  Expr.load i32 (Arg.var p_22.fst) fun ld_11 =>
  Expr.let_ ⟨OpCode.lshr i32, (Arg.var ld_11, Arg.imm 1, ())⟩ fun p_23 =>
  Expr.group (sig := [[.bool]]) (fun _Js =>
    Blocks.cons (fun p_24 =>
      Expr.let_ ⟨OpCode.add i64, (Arg.var p.snd.fst, Arg.imm 1, ())⟩ fun p =>
      Expr.jump Js_2 (Arg.var p_24.fst, Arg.var p.fst, ()))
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
             ld_14 p.fst Js.fst)))

private noncomputable def compactPosGuardLoop1StepSub
    (old_cv ncv fd_ptr ws1_ptr : Val i64)
    (p_19 : Tup Val [.bool, i64]) (Js_1 : Cont [.bool, i64]) : Expr Val Cont [i64] :=
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p_19.snd.fst, Arg.imm 4, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var fd_ptr, Arg.var p.fst, ())⟩ fun p =>
  Expr.load i32 (Arg.var p.fst) fun ld_11 =>
  Expr.let_ ⟨OpCode.lshr i32, (Arg.var ld_11, Arg.imm 1, ())⟩ fun p =>
  Expr.group (sig := [[.bool]]) (fun _Js =>
    Blocks.cons (fun p =>
      Expr.let_ ⟨OpCode.add i64, (Arg.var p_19.snd.fst, Arg.imm 1, ())⟩ fun p_20 =>
      Expr.jump Js_1 (Arg.var p.fst, Arg.var p_20.fst, ()))
    Blocks.nil) fun Js =>
  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p_20 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
    (Arg.var p_20.fst, Arg.var old_cv, ())⟩ fun p_21 =>
  Expr.jnz (Arg.var p_21.fst) (Expr.jump Js.fst (Arg.imm false, ()))
    (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p =>
     Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var ws1_ptr, Arg.var p.fst, ())⟩ fun p =>
     Expr.load i32 (Arg.var p.fst) fun ld =>
     Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p =>
     Expr.let_ ⟨OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
       (Arg.var p.fst, Arg.var ncv, ())⟩ fun p =>
     Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm false, ()))
       (Expr.jump Js.fst (Arg.var p_19.fst, ())))

private noncomputable def compactPosGuardLoop1Sub
    (hp old_cv ncv fd_ptr ws1_ptr : Val i64)
    (k_exit : Val .bool → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[.bool, i64]]) (fun Js_1 =>
    Blocks.cons (fun p_19 =>
      Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 160, ())⟩ fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld_10 =>
      Expr.let_ ⟨OpCode.cmp CmpOp.ule i64 Ty.bool rfl,
        (Arg.var p_19.snd.fst, Arg.var ld_10, ())⟩ fun p =>
      Expr.jnz (Arg.var p.fst)
        (compactPosGuardLoop1StepSub old_cv ncv fd_ptr ws1_ptr p_19 Js_1.fst)
        (k_exit p_19.fst))
    Blocks.nil) fun Js =>
  Expr.jump Js.fst (Arg.imm true, Arg.imm 1, ())

private theorem pg_sep_bin {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ R) m) : (A ⋆ B ⋆ (C ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem pg_sep_rsn {L Rsn T W A Rest : Mem 64 → Prop} {m : Mem 64}
    (h : (L ⋆ Rsn ⋆ T ⋆ W ⋆ A ⋆ Rest) m) : (L ⋆ W ⋆ A ⋆ (Rsn ⋆ T ⋆ Rest)) m :=
  sep_cast h (by ac_rfl)

private theorem pg_sep_focus1 {H L Rsn T Fd W A Ar Fp Tail : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ ((L ⋆ (Rsn ⋆ (T ⋆ (Fd ⋆ (W ⋆ A))))) ⋆ Ar) ⋆ Fp ⋆ Tail) m) :
    (H ⋆ Fd ⋆ W ⋆ (L ⋆ Rsn ⋆ T ⋆ A ⋆ (Ar ⋆ Fp ⋆ Tail))) m :=
  sep_cast h (by ac_rfl)

private theorem pg_sep_focus2 {H Fd W L Rsn T A Rest : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ Fd ⋆ W ⋆ (L ⋆ Rsn ⋆ T ⋆ A ⋆ Rest)) m) :
    (L ⋆ Rsn ⋆ T ⋆ W ⋆ A ⋆ (H ⋆ Fd ⋆ Rest)) m :=
  sep_cast h (by ac_rfl)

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

private theorem bv32_and_7fffffff_toNat (x : BitVec 32) :
    (x &&& 0x7FFFFFFF#32).toNat = x.toNat % 2 ^ 31 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 31

private theorem compact_pos_guard_bin_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {max_vars : Nat} {old_cv ncv lvl_ptr ws1_ptr : BitVec 64}
    {lvlL ws1L : List (BitVec 32)} {R : Mem 64 → Prop} {m2 : Mem 64}
    {r0 : BitVec 32} {init_ok : Bool} {J : Cont [.bool]}
    {Qbin : Tup Val [.bool] → Mem 64 → Prop}
    (_hmx_1 : max_vars < 2 * 2 ^ 28)
    (hcv1_le : old_cv.toNat ≤ max_vars)
    (hlen_lvl : lvlL.length = max_vars)
    (hlen_ws1 : ws1L.length = 2 * max_vars)
    (hm : (array (t := i32) lvl_ptr lvlL ⋆ array (t := i32) ws1_ptr ws1L ⋆ R) m2)
    (hfail : Qbin (false, ()) m2)
    (hok_step : (init_ok = true →
      let ov2 := (r0 &&& 0x7FFFFFFF#32).toNat / 2
      ov2 < old_cv.toNat ∧ 0 < (lvlL[ov2]?.getD 0#32).toNat ∧
      (ws1L[ov2]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat) → Qbin (init_ok, ()) m2)
    (hJ : ∀ xs m', Qbin xs m' → J xs m') :
    wp Γ Q X
      (compactPosGuardBinExpr old_cv ncv lvl_ptr ws1_ptr r0 init_ok J) m2 := by
  unfold compactPosGuardBinExpr
  sym =>
    fsteps_nogrp
    fjoin Qbin
    · ftactic =>
        rename_i _J xs m' hq
        rcases xs with ⟨ok', ⟨⟩⟩
        exact hJ (ok', ()) m' hq
    · ftactic => rename_i _J_bin _hJ_bin
      fstep; fstep; fstep
      · fsteps_nogrp
        ftactic => exact hfail
      · ftactic =>
          have hmask : (2147483647 : BitVec 32) = 0x7FFFFFFF#32 := rfl
          have hr_shr := bv32_ushr1_toNat (r0 &&& 0x7FFFFFFF#32)
          have hr_mod := bv32_and_7fffffff_toNat r0
          simp only [hmask, hr_shr] at hc
          rw [Nat.mod_eq_of_lt (by have := (r0 &&& 0x7FFFFFFF#32).isLt; omega)] at hc
          have hov2_lt : (r0 &&& 0x7FFFFFFF#32).toNat / 2 < old_cv.toNat := by omega
          have hov2_eq : r0.toNat % 2 ^ 31 / 2 = (r0 &&& 0x7FFFFFFF#32).toNat / 2 := by
            rw [hr_mod]
          have hov2_lvl : r0.toNat % 2 ^ 31 / 2 < lvlL.length := by omega
          have hov2_ws1 : r0.toNat % 2 ^ 31 / 2 < ws1L.length := by omega
        fsteps_nogrp
        · ftactic => exact hfail
        · ftactic => exact hfail
        · ftactic =>
            rename_i h_lvl_nz
            refine hok_step fun _ => ?_
            have hlvl_d := list_getElem_eq_getD_of_eq hov2_eq
              (by omega : (r0 &&& 0x7FFFFFFF#32).toNat / 2 < lvlL.length) 0#32
            have hws_d := list_getElem_eq_getD_of_eq hov2_eq
              (by omega : (r0 &&& 0x7FFFFFFF#32).toNat / 2 < ws1L.length) 0xFFFFFFFF#32
            rw [hlvl_d] at h_lvl_nz
            rw [hws_d] at hc
            refine ⟨hov2_lt, ?_, by omega⟩
            exact Nat.zero_lt_of_ne_zero fun hz => h_lvl_nz (BitVec.eq_of_toNat_eq hz)

private theorem compact_pos_guard_loop3_step_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {max_vars arena_cap : Nat} {old_cv ncv lvl_ptr ws1_ptr ar_ptr : BitVec 64}
    {lvlL ws1L arL : List (BitVec 32)} {R : Mem 64 → Prop} {m2 : Mem 64}
    {r0 : BitVec 32} {ok_in : Bool} {pc j : Nat} {Js_3 : Cont [.bool, i64, i64]}
    (_hac_1 : arena_cap < 2 * 2 ^ 28)
    (hcv1_le : old_cv.toNat ≤ max_vars)
    (hlen_lvl : lvlL.length = max_vars)
    (hlen_ws1 : ws1L.length = 2 * max_vars)
    (hlen_ar : arL.length = arena_cap)
    (hpc_le : pc ≤ j)
    (har_bound : r0.toNat + 3 + j < arena_cap)
    (hm : (array (t := i32) lvl_ptr lvlL ⋆ array (t := i32) ws1_ptr ws1L ⋆
      array (t := i32) ar_ptr arL ⋆ R) m2)
    (hJs3 : ∀ (ok' : Bool) (pc' : Nat),
      pc' ≤ j + 1 →
      (ok' = true → ok_in = true ∧
        pc' = pc +
          (if 0 < (lvlL[(arL[r0.toNat + 3 + j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat
           then 1 else 0) ∧
        let qv := (arL[r0.toNat + 3 + j]?.getD 0#32).toNat / 2
        qv < old_cv.toNat ∧
        (0 < (lvlL[qv]?.getD 0#32).toNat →
          (ws1L[qv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)) →
      Js_3 (ok', BitVec.ofNat 64 pc', BitVec.ofNat 64 (j + 1), ()) m2) :
    wp Γ Q X
      (compactPosGuardLoop3StepSub old_cv ncv lvl_ptr ws1_ptr ar_ptr (BitVec.setWidth 64 r0)
        (ok_in, BitVec.ofNat 64 pc, BitVec.ofNat 64 j, ()) Js_3) m2 := by
  let qv := (arL[r0.toNat + 3 + j]?.getD 0#32).toNat / 2
  have har_idx_eq : j + r0.toNat + 3 = r0.toNat + 3 + j := by omega
  have har_idx_lt : j + r0.toNat + 3 < arL.length := by omega
  have h64_j1 : j + 1 < 2 ^ 64 := by have := r0.isLt; omega
  have hpc64 : pc < 2 ^ 64 := by omega
  unfold compactPosGuardLoop3StepSub
  sym =>
    fsteps_nogrp
    fjoin_same (fun (ok', pc', ()) =>
      pc'.toNat ≤ j + 1 ∧
      (ok' = true → ok_in = true ∧
        pc'.toNat = pc + (if 0 < (lvlL[qv]?.getD 0#32).toNat then 1 else 0) ∧
        qv < old_cv.toNat ∧
        (0 < (lvlL[qv]?.getD 0#32).toNat →
          (ws1L[qv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)))
    · ftactic => rename_i _J_ar3 hpc_le' hstep
      fsteps_nogrp
      ftactic =>
        have hnext : BitVec.ofNat 64 j + 1 = BitVec.ofNat 64 (j + 1) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          have : (1 : BitVec 64).toNat = 1 := rfl
          omega
        have hpc_bv : BitVec.ofNat 64 pc'.toNat = pc' := BitVec.eq_of_toNat_eq (by simp)
        rw [hnext, ← hpc_bv]
        exact hJs3 ok' pc'.toNat hpc_le' hstep
    · ftactic => rename_i _J_ar3 _hJ_ar3
      fsteps_nogrp
      · ftactic =>
          refine ⟨?_, fun h => by cases h⟩
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpc64]
          omega
      · ftactic =>
          have har_d := list_getElem_eq_getD_of_eq har_idx_eq
            (by omega : r0.toNat + 3 + j < arL.length) 0#32
          have hqv_nat := bv32_ushr1_toNat (arL[r0.toNat + 3 + j]?.getD 0#32)
          rw [har_d, hqv_nat] at hc
          rw [Nat.mod_eq_of_lt (by
            have := (arL[r0.toNat + 3 + j]?.getD 0#32).isLt; omega)] at hc
          have hqv_lt : qv < old_cv.toNat := by dsimp only [qv]; omega
          have hqv_idx_eq : (arL[j + r0.toNat + 3]'har_idx_lt).toNat / 2 = qv := by
            rw [har_d]
          have hlvl_idx_lt : (arL[j + r0.toNat + 3]'har_idx_lt).toNat / 2 < lvlL.length := by
            omega
          have hws1_idx_lt : (arL[j + r0.toNat + 3]'har_idx_lt).toNat / 2 < ws1L.length := by
            omega
          have hlvl_d_arg := list_getElem_eq_getD_of_eq hqv_idx_eq
            (by omega : qv < lvlL.length) 0#32
          have hws_d_arg := list_getElem_eq_getD_of_eq hqv_idx_eq
            (by omega : qv < ws1L.length) 0xFFFFFFFF#32
        fjoin_same (fun (ok'1, pc'1, ()) =>
          pc'1.toNat ≤ j + 1 ∧
          (ok'1 = true → ok_in = true ∧
            pc'1.toNat = pc + (if 0 < (lvlL[qv]?.getD 0#32).toNat then 1 else 0) ∧
            (0 < (lvlL[qv]?.getD 0#32).toNat →
              (ws1L[qv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)))
        · ftactic =>
            rename_i _J_lvl hpc_le1 hlvl_ok
            refine ⟨hpc_le1, fun hok => ?_⟩
            obtain ⟨hok_in, hpc_eq, hws_lt⟩ := hlvl_ok hok
            exact ⟨hok_in, hpc_eq, hqv_lt, hws_lt⟩
        · ftactic => rename_i _J_lvl _hJ_lvl
          fsteps_nogrp
          · ftactic =>
              rw [hlvl_d_arg] at hc
              have hlvl_gt : 0 < (lvlL[qv]?.getD 0#32).toNat := hc
            fjoin_same (fun (ok'2, ()) =>
              ok'2 = true → ok_in = true ∧
                (ws1L[qv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)
            · ftactic => rename_i _J_ws hws_ok
              fsteps_nogrp
              ftactic =>
                have hpc_add : (BitVec.ofNat 64 pc + 1).toNat = pc + 1 := by
                  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
                  have : (1 : BitVec 64).toNat = 1 := rfl
                  omega
                refine ⟨by rw [hpc_add]; omega, fun hok => ?_⟩
                obtain ⟨hok_in, hws_lt⟩ := hws_ok hok
                refine ⟨hok_in, ?_, fun _ => hws_lt⟩
                rw [hpc_add]
                split
                · rfl
                · next hneg => exact absurd hlvl_gt hneg
            · ftactic => rename_i _J_ws _hJ_ws
              fsteps_nogrp
              · ftactic => intro h; cases h
              · ftactic =>
                  rw [hws_d_arg] at hc
                  exact fun hok => ⟨hok, by dsimp only [qv] at hc ⊢; omega⟩
          · ftactic =>
              rw [hlvl_d_arg] at hc
              have hlvl_zero : ¬ (0 < (lvlL[qv]?.getD 0#32).toNat) := by
                dsimp only [qv] at hc ⊢; exact hc
              refine ⟨?_, fun hok => ⟨hok, ?_, fun hpos => absurd hpos hlvl_zero⟩⟩
              · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpc64]; omega
              · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpc64]
                split
                · next hpos => exact absurd hpos hlvl_zero
                · rfl

private theorem compact_pos_guard_loop3_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {max_vars arena_cap arena_len : Nat} {old_cv ncv lvl_ptr ws1_ptr ar_ptr : BitVec 64}
    {lvlL ws1L arL : List (BitVec 32)} {R : Mem 64 → Prop} {m2 : Mem 64}
    {r0 sz32 : BitVec 32} {init_ok : Bool} {J : Cont [.bool]}
    {Qar : Tup Val [.bool] → Mem 64 → Prop}
    (_hmx_1 : max_vars < 2 * 2 ^ 28)
    (hac_1 : arena_cap < 2 * 2 ^ 28)
    (hcv1_le : old_cv.toNat ≤ max_vars)
    (hal1_le : arena_len ≤ arena_cap)
    (hlen_lvl : lvlL.length = max_vars)
    (hlen_ws1 : ws1L.length = 2 * max_vars)
    (hlen_ar : arL.length = arena_cap)
    (hsz32_eq : sz32 = arL[r0.toNat + 2]?.getD 0#32)
    (hsz_le : r0.toNat + 3 + sz32.toNat ≤ arena_len)
    (hm : (array (t := i32) lvl_ptr lvlL ⋆ array (t := i32) ws1_ptr ws1L ⋆
      array (t := i32) ar_ptr arL ⋆ R) m2)
    (hfail : Qar (false, ()) m2)
    (hok_step : (init_ok = true →
      let sz := (arL[r0.toNat + 2]?.getD 0#32).toNat
      (∀ j < sz,
        let qv := (arL[r0.toNat + 3 + j]?.getD 0#32).toNat / 2
        qv < old_cv.toNat ∧
        (0 < (lvlL[qv]?.getD 0#32).toNat →
          (ws1L[qv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)) ∧
      2 ≤ ((List.range sz).filter fun j => 0 <
        (lvlL[(arL[r0.toNat + 3 + j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat).length) →
      Qar (init_ok, ()) m2)
    (hJ : ∀ xs m', Qar xs m' → J xs m') :
    wp Γ Q X
      (compactPosGuardLoop3Expr old_cv ncv lvl_ptr ws1_ptr ar_ptr
        (BitVec.setWidth 64 r0) sz32 init_ok J) m2 := by
  let posCount3 : Nat → Nat := fun j =>
    ((List.range j).filter fun k =>
      0 < (lvlL[(arL[r0.toNat + 3 + k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat).length
  let Inv3 : { st : Bool × Nat × Nat // st.2.1 ≤ st.2.2 ∧ st.2.2 ≤ sz32.toNat } → Prop :=
    fun st =>
      st.1.1 = true → init_ok = true ∧
        st.1.2.1 = posCount3 st.1.2.2 ∧
        ∀ k < st.1.2.2,
          let qv := (arL[r0.toNat + 3 + k]?.getD 0#32).toNat / 2
          qv < old_cv.toNat ∧
          (0 < (lvlL[qv]?.getD 0#32).toNat →
            (ws1L[qv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)
  unfold compactPosGuardLoop3Expr
  sym =>
    fwhile
      (proj := fun st : { s : Bool × Nat × Nat // s.2.1 ≤ s.2.2 ∧ s.2.2 ≤ sz32.toNat } =>
        (st.1.1, BitVec.ofNat 64 st.1.2.1, BitVec.ofNat 64 st.1.2.2, ()))
      (μ := fun st => sz32.toNat - st.1.2.2)
      (inv := Inv3)
    · ftactic =>
        rename_i _J3 hJ3
        exact hJ3 ⟨(init_ok, 0, 0), Nat.zero_le _, Nat.zero_le _⟩
          (fun hok => ⟨hok, rfl, fun _ h0 => absurd h0 (Nat.not_lt_zero _)⟩)
    · ftactic => rename_i _J3 st3 hinv3 ih3
      fstep; fstep; fstep
      · ftactic =>
          have hj_lt : st3.1.2.2 < sz32.toNat := by
            have h64_j : st3.1.2.2 < 2 ^ 64 := by have := st3.2; omega
            have h32_sz : sz32.toNat < 2 ^ 64 := by have := sz32.isLt; omega
            rw [Nat.mod_eq_of_lt h64_j, Nat.mod_eq_of_lt h32_sz] at hc
            exact hc
          refine compact_pos_guard_loop3_step_wp hac_1 hcv1_le hlen_lvl hlen_ws1 hlen_ar
            st3.2.1 (by omega) hm fun ok' pc' hpc_le hstep => ?_
          refine ih3 ⟨(ok', pc', st3.1.2.2 + 1), hpc_le, hj_lt⟩
            (by dsimp only; omega) fun hok => ?_
          obtain ⟨hst3_ok, hpc_eq, hqv_lt, hws_lt⟩ := hstep hok
          obtain ⟨hinit_ok, hpc_prev, hprev_all⟩ := hinv3 hst3_ok
          refine ⟨hinit_ok, ?_, fun k hk => ?_⟩
          · dsimp only
            rw [hpc_eq, hpc_prev]
            dsimp only [posCount3]
            rw [list_range_filter_succ]
            by_cases hl :
                0 < (lvlL[(arL[r0.toNat + 3 + st3.1.2.2]?.getD 0#32).toNat / 2]?.getD
                  0#32).toNat <;> simp [hl]
          · dsimp only at hk
            by_cases hk_eq : k = st3.1.2.2
            · subst hk_eq; exact ⟨hqv_lt, hws_lt⟩
            · exact hprev_all k (by omega)
      · ftactic =>
          have hsz_eq : st3.1.2.2 = sz32.toNat := by
            have h64_j : st3.1.2.2 < 2 ^ 64 := by have := st3.2; omega
            have h32_sz : sz32.toNat < 2 ^ 64 := by have := sz32.isLt; omega
            rw [Nat.mod_eq_of_lt h64_j, Nat.mod_eq_of_lt h32_sz] at hc
            have := st3.2; omega
        fjoin Qar
        · ftactic =>
            rename_i _J_pc xs m' hq
            rcases xs with ⟨ok', ⟨⟩⟩
            exact hJ (ok', ()) m' hq
        · ftactic => rename_i _J_pc _hJ_pc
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
    {max_vars arena_cap : Nat} {old_cv ncv lvl_ptr ws1_ptr ar_ptr alen : BitVec 64}
    {lvlL ws1L arL : List (BitVec 32)} {R : Mem 64 → Prop} {m2 : Mem 64}
    {r0 : BitVec 32} {init_ok : Bool} {J : Cont [.bool]}
    {Qrsn : Tup Val [.bool] → Mem 64 → Prop}
    (hmx_1 : max_vars < 2 * 2 ^ 28)
    (hac_1 : arena_cap < 2 * 2 ^ 28)
    (hcv1_le : old_cv.toNat ≤ max_vars)
    (hal1_le : alen.toNat ≤ arena_cap)
    (hlen_lvl : lvlL.length = max_vars)
    (hlen_ws1 : ws1L.length = 2 * max_vars)
    (hlen_ar : arL.length = arena_cap)
    (hm : (array (t := i32) lvl_ptr lvlL ⋆ array (t := i32) ws1_ptr ws1L ⋆
      array (t := i32) ar_ptr arL ⋆ R) m2)
    (hfail : Qrsn (false, ()) m2)
    (hok_step : (init_ok = true →
      r0 = 0xFFFFFFFF#32 ∨
      ((r0 &&& 0x80000000#32) ≠ 0#32 ∧
        let ov2 := (r0 &&& 0x7FFFFFFF#32).toNat / 2
        ov2 < old_cv.toNat ∧ 0 < (lvlL[ov2]?.getD 0#32).toNat ∧
        (ws1L[ov2]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat) ∨
      ((r0 &&& 0x80000000#32) = 0#32 ∧
        r0.toNat + 3 ≤ alen.toNat ∧
        let sz := (arL[r0.toNat + 2]?.getD 0#32).toNat
        r0.toNat + 3 + sz ≤ alen.toNat ∧
        (∀ j < sz,
          let qv := (arL[r0.toNat + 3 + j]?.getD 0#32).toNat / 2
          qv < old_cv.toNat ∧
          (0 < (lvlL[qv]?.getD 0#32).toNat →
            (ws1L[qv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)) ∧
        2 ≤ ((List.range sz).filter fun j =>
          let lj := arL[r0.toNat + 3 + j]?.getD 0#32
          0 < (lvlL[lj.toNat / 2]?.getD 0#32).toNat).length)) →
      Qrsn (init_ok, ()) m2)
    (hJ : ∀ xs m', Qrsn xs m' → J xs m') :
    wp Γ Q X
      (compactPosGuardRsnExpr old_cv ncv lvl_ptr ws1_ptr ar_ptr alen
        r0 init_ok J) m2 := by
  unfold compactPosGuardRsnExpr
  sym =>
    fjoin Qrsn
    · ftactic =>
        rename_i _J_rsn1 xs m' hq
        rcases xs with ⟨ok', ⟨⟩⟩
        exact hJ (ok', ()) m' hq
    · ftactic => rename_i _J_rsn1 hJ_rsn1
      fsteps_nogrp
      · fjoin Qrsn
        · ftactic =>
            rename_i _J_rsn2 xs m' hq
            rcases xs with ⟨ok', ⟨⟩⟩
            exact hJ_rsn1 (ok', ()) m' hq
        · ftactic => rename_i _J_rsn2 hJ_rsn2
          fsteps_nogrp
          · ftactic =>
              have hmask : (2147483648 : BitVec 32) = 0x80000000#32 := rfl
              have hz32 : (0 : BitVec 32) = 0#32 := rfl
              have hr0_bin : (r0 &&& 0x80000000#32) ≠ 0#32 := by
                simpa only [hmask, hz32] using hc
              exact compact_pos_guard_bin_wp hmx_1 hcv1_le hlen_lvl hlen_ws1 (pg_sep_bin hm)
                hfail (fun h => hok_step fun hinit => Or.inr (Or.inl ⟨hr0_bin, h hinit⟩))
                fun xs m' hq => hJ_rsn2 xs m' hq
          · fjoin Qrsn
            · ftactic =>
                rename_i _J_ar1 xs m' hq
                rcases xs with ⟨ok', ⟨⟩⟩
                exact hJ_rsn2 (ok', ()) m' hq
            · ftactic => rename_i _J_ar1 hJ_ar1
              fstep; fstep; fstep
              · fsteps_nogrp
                ftactic => exact hfail
              · ftactic =>
                  rename_i _h_not_ff h_bin_z
                  have hmask : (2147483648 : BitVec 32) = 0x80000000#32 := rfl
                  have hz32 : (0 : BitVec 32) = 0#32 := rfl
                  have hr0_lg : (r0 &&& 0x80000000#32) = 0#32 := by
                    simpa only [hmask, hz32] using h_bin_z
                  have hr0_lt := r0.isLt
                  have h3_val : (BitVec.toNat (3 : BitVec 64)) = 3 := rfl
                  rw [h3_val, Nat.mod_eq_of_lt (by omega)] at hc
                  have hr0_3 : r0.toNat + 3 ≤ alen.toNat := by omega
                  have har2_lt : r0.toNat + 2 < arL.length := by omega
                fsteps_nogrp
                fjoin Qrsn
                · ftactic =>
                    rename_i _J_ar2 xs m' hq
                    rcases xs with ⟨ok', ⟨⟩⟩
                    exact hJ_ar1 (ok', ()) m' hq
                · ftactic => rename_i _J_ar2 hJ_ar2
                  fsteps_nogrp
                  · ftactic => exact hfail
                  · ftactic =>
                      have har_d := list_getElem_eq_getD har2_lt 0#32
                      rw [har_d] at hc
                      let sz32 := arL[r0.toNat + 2]?.getD 0#32
                      have hsz32_lt := sz32.isLt
                      have h3_val : (BitVec.toNat (3 : BitVec 64)) = 3 := rfl
                      rw [h3_val, Nat.mod_eq_of_lt
                        (by dsimp only [sz32] at hsz32_lt ⊢; omega)] at hc
                      have hsz_le : r0.toNat + 3 + sz32.toNat ≤ alen.toNat := by
                        dsimp only [sz32]; omega
                      exact compact_pos_guard_loop3_wp hmx_1 hac_1 hcv1_le hal1_le
                        hlen_lvl hlen_ws1 hlen_ar har_d
                        (by rw [har_d]; exact hsz_le) hm hfail
                        (fun h => hok_step fun hinit =>
                          Or.inr (Or.inr ⟨hr0_lg, hr0_3, hsz_le, h hinit⟩))
                        fun xs m' hq => hJ_ar2 xs m' hq
      · ftactic => exact hok_step fun _ => Or.inl hc

private theorem compact_pos_guard_loop2_step_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {max_vars arena_cap : Nat}
    {old_cv ncv lvl_ptr rsn_ptr trl_ptr ws1_ptr ar_ptr alen : BitVec 64}
    {lvlL rsnL trlL ws1L arL : List (BitVec 32)}
    {R : Mem 64 → Prop} {m2 : Mem 64} {ok_in : Bool} {ti : Nat}
    {Js_2 : Cont [.bool, i64]}
    (hmx_1 : max_vars < 2 * 2 ^ 28)
    (hac_1 : arena_cap < 2 * 2 ^ 28)
    (hcv1_le : old_cv.toNat ≤ max_vars)
    (hal1_le : alen.toNat ≤ arena_cap)
    (hlen_lvl : lvlL.length = max_vars)
    (hlen_rsn : rsnL.length = max_vars)
    (hlen_trl : trlL.length = max_vars)
    (hlen_ws1 : ws1L.length = 2 * max_vars)
    (hlen_ar : arL.length = arena_cap)
    (hti_lt_mx : ti < max_vars)
    (hm : (array (t := i32) lvl_ptr lvlL ⋆ array (t := i32) rsn_ptr rsnL ⋆
      array (t := i32) trl_ptr trlL ⋆ array (t := i32) ws1_ptr ws1L ⋆
      array (t := i32) ar_ptr arL ⋆ R) m2)
    (hJs2 : ∀ ok' : Bool,
      (ok' = true → ok_in = true ∧
        PosTrailEntryOkRaw old_cv.toNat alen.toNat ncv lvlL rsnL trlL ws1L arL ti) →
      Js_2 (ok', BitVec.ofNat 64 (ti + 1), ()) m2) :
    wp Γ Q X
      (compactPosGuardLoop2StepSub old_cv ncv lvl_ptr rsn_ptr trl_ptr ws1_ptr ar_ptr alen
        (ok_in, BitVec.ofNat 64 ti, ()) Js_2) m2 := by
  have hti_trl_lt : ti < trlL.length := by omega
  have h64_ti1 : ti + 1 < 2 ^ 64 := by omega
  unfold compactPosGuardLoop2StepSub
  sym =>
    fsteps_nogrp
    fjoin_same (fun (ok', ()) =>
      ok' = true → ok_in = true ∧
        PosTrailEntryOkRaw old_cv.toNat alen.toNat ncv lvlL rsnL trlL ws1L arL ti)
    · ftactic => rename_i _J_tr hinv2'
      fsteps_nogrp
      ftactic =>
        have hnext : BitVec.ofNat 64 ti + 1 = BitVec.ofNat 64 (ti + 1) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          have : (1 : BitVec 64).toNat = 1 := rfl
          omega
        rw [hnext]
        exact hJs2 ok' hinv2'
    · ftactic => rename_i _J_tr hJ_tr
      fstep; fstep; fstep
      · fsteps_nogrp
        ftactic => intro h; cases h
      · ftactic =>
          have htrl_eq := list_getElem_eq_getD hti_trl_lt 0#32
          have hv_nat := bv32_ushr1_toNat (trlL[ti]?.getD 0#32)
          rw [htrl_eq, hv_nat] at hc
          rw [Nat.mod_eq_of_lt (by have := (trlL[ti]?.getD 0#32).isLt; omega)] at hc
          let v := (trlL[ti]?.getD 0#32).toNat / 2
          have hv_lt : v < old_cv.toNat := by dsimp only [v]; omega
          have hv_idx_eq : (trlL[ti]'hti_trl_lt).toNat / 2 = v := by rw [htrl_eq]
          have hv_lvl_lt : (trlL[ti]'hti_trl_lt).toNat / 2 < lvlL.length := by omega
          have hv_ws1_lt : (trlL[ti]'hti_trl_lt).toNat / 2 < ws1L.length := by omega
          have hv_rsn_lt : (trlL[ti]'hti_trl_lt).toNat / 2 < rsnL.length := by omega
        fsteps_nogrp
        · ftactic => intro h; cases h
        · ftactic => intro h; cases h
        · ftactic =>
            rename_i hlvl_ne
            have hlvl_d := list_getElem_eq_getD_of_eq hv_idx_eq
              (by omega : v < lvlL.length) 0#32
            have hlvl_pos : 0 < (lvlL[v]?.getD 0#32).toNat := by
              rw [hlvl_d] at hlvl_ne
              exact Nat.zero_lt_of_ne_zero fun hz => hlvl_ne (BitVec.eq_of_toNat_eq hz)
            have hws_d := list_getElem_eq_getD_of_eq hv_idx_eq
              (by omega : v < ws1L.length) 0xFFFFFFFF#32
            have hmap_lt : (ws1L[v]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat := by
              rw [hws_d] at hc; omega
            have hrsn_d := list_getElem_eq_getD_of_eq hv_idx_eq
              (by omega : v < rsnL.length) 0xFFFFFFFF#32
            rw [hrsn_d]
            exact compact_pos_guard_rsn_wp
              (Qrsn := fun (ok', _) m' => m' = m2 ∧
                (ok' = true → ok_in = true ∧
                  PosTrailEntryOkRaw old_cv.toNat alen.toNat ncv lvlL rsnL trlL ws1L arL ti))
              hmx_1 hac_1 hcv1_le hal1_le hlen_lvl hlen_ws1 hlen_ar (pg_sep_rsn hm)
              ⟨rfl, fun h => by cases h⟩
              (fun hrsn_ok => ⟨rfl, fun hok => ⟨hok, hv_lt, hlvl_pos, hmap_lt, hrsn_ok hok⟩⟩)
              fun xs _ ⟨hm', h⟩ => hm' ▸ hJ_tr xs h

private theorem compact_pos_guard_loop2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {max_vars arena_cap : Nat}
    {old_cv ncv lvl_ptr rsn_ptr trl_ptr ws1_ptr ar_ptr tend alen : BitVec 64}
    {lvlL rsnL trlL ws1L arL : List (BitVec 32)}
    {R : Mem 64 → Prop} {m2 : Mem 64} {init_ok : Bool} {J : Cont []}
    (hmx_1 : max_vars < 2 * 2 ^ 28)
    (hac_1 : arena_cap < 2 * 2 ^ 28)
    (hcv1_le : old_cv.toNat ≤ max_vars)
    (hte1_le : tend.toNat ≤ max_vars)
    (hal1_le : alen.toNat ≤ arena_cap)
    (hlen_lvl : lvlL.length = max_vars)
    (hlen_rsn : rsnL.length = max_vars)
    (hlen_trl : trlL.length = max_vars)
    (hlen_ws1 : ws1L.length = 2 * max_vars)
    (hlen_ar : arL.length = arena_cap)
    (hm : (array (t := i32) lvl_ptr lvlL ⋆ array (t := i32) rsn_ptr rsnL ⋆
      array (t := i32) trl_ptr trlL ⋆ array (t := i32) ws1_ptr ws1L ⋆
      array (t := i32) ar_ptr arL ⋆ R) m2)
    (hJs : ∀ m', (m' = m2 ∧ init_ok = true ∧
      ∀ i < tend.toNat,
        PosTrailEntryOkRaw old_cv.toNat alen.toNat ncv lvlL rsnL trlL ws1L arL i) → J () m')
    (hret1 : Q (1#64, ()) m2) :
    wp Γ Q X
      (compactPosGuardLoop2Expr old_cv ncv lvl_ptr rsn_ptr trl_ptr ws1_ptr
        ar_ptr tend alen init_ok J) m2 := by
  let Inv2 : { st : Bool × Nat // st.2 ≤ tend.toNat } → Prop := fun st =>
    st.1.1 = true → init_ok = true ∧
      ∀ i < st.1.2, PosTrailEntryOkRaw old_cv.toNat alen.toNat ncv lvlL rsnL trlL ws1L arL i
  unfold compactPosGuardLoop2Expr
  sym =>
    fwhile
      (proj := fun st : { s : Bool × Nat // s.2 ≤ tend.toNat } =>
        (st.1.1, BitVec.ofNat 64 st.1.2, ()))
      (μ := fun st => tend.toNat - st.1.2)
      (inv := Inv2)
    · ftactic =>
        rename_i _J2 hJ2
        exact hJ2 ⟨(init_ok, 0), Nat.zero_le _⟩
          (fun hok => ⟨hok, fun _ h0 => absurd h0 (Nat.not_lt_zero _)⟩)
    · ftactic => rename_i _J2 st2 hinv2 ih2
      fstep; fstep
      · ftactic =>
          have hti_lt : st2.1.2 < tend.toNat := by
            have h64 : st2.1.2 < 2 ^ 64 := by have := st2.2; omega
            rw [Nat.mod_eq_of_lt h64] at hc; exact hc
          refine compact_pos_guard_loop2_step_wp hmx_1 hac_1 hcv1_le hal1_le
            hlen_lvl hlen_rsn hlen_trl hlen_ws1 hlen_ar (by omega) hm fun ok' hstep => ?_
          refine ih2 ⟨(ok', st2.1.2 + 1), by omega⟩ (by dsimp only; omega) fun hok => ?_
          obtain ⟨hst2_ok, hcur⟩ := hstep hok
          refine ⟨(hinv2 hst2_ok).1, fun k hk => ?_⟩
          dsimp only at hk
          by_cases hk_eq : k = st2.1.2
          · subst hk_eq; exact hcur
          · exact (hinv2 hst2_ok).2 k (by omega)
      · ftactic =>
          have hst2_eq : st2.1.2 = tend.toNat := by
            have h64 : st2.1.2 < 2 ^ 64 := by have := st2.2; omega
            rw [Nat.mod_eq_of_lt h64] at hc
            have := st2.2; omega
        fsteps_nogrp
        ftactic =>
          exact ⟨rfl, (hinv2 hc).1, fun i hi => (hinv2 hc).2 i (by omega)⟩

private theorem compact_pos_guard_loop1_step_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {max_vars : Nat} {old_cv ncv fd_ptr ws1_ptr : BitVec 64}
    {fdL ws1L : List (BitVec 32)} {R : Mem 64 → Prop} {m2 : Mem 64}
    {ok_in : Bool} {li : Nat} {Js_1 : Cont [.bool, i64]}
    (_hmx_1 : max_vars < 2 * 2 ^ 28)
    (hcv1_le : old_cv.toNat ≤ max_vars)
    (hlen_fd : fdL.length = max_vars + 1)
    (hlen_ws1 : ws1L.length = 2 * max_vars)
    (hli_le_mx : li ≤ max_vars)
    (hm : (array (t := i32) fd_ptr fdL ⋆ array (t := i32) ws1_ptr ws1L ⋆ R) m2)
    (hJs1 : ∀ ok' : Bool,
      (ok' = true → ok_in = true ∧
        let dv := (fdL[li]?.getD 0#32).toNat / 2
        dv < old_cv.toNat ∧ (ws1L[dv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat) →
      Js_1 (ok', BitVec.ofNat 64 (li + 1), ()) m2) :
    wp Γ Q X
      (compactPosGuardLoop1StepSub old_cv ncv fd_ptr ws1_ptr
        (ok_in, BitVec.ofNat 64 li, ()) Js_1) m2 := by
  have hli_fd_lt : li < fdL.length := by omega
  have h64_li1 : li + 1 < 2 ^ 64 := by omega
  unfold compactPosGuardLoop1StepSub
  sym =>
    fsteps_nogrp
    fjoin_same (fun (ok', ()) =>
      ok' = true → ok_in = true ∧
        let dv := (fdL[li]?.getD 0#32).toNat / 2
        dv < old_cv.toNat ∧ (ws1L[dv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)
    · ftactic => rename_i _J_fd hinv1'
      fsteps_nogrp
      ftactic =>
        have hnext : BitVec.ofNat 64 li + 1 = BitVec.ofNat 64 (li + 1) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          have : (1 : BitVec 64).toNat = 1 := rfl
          omega
        rw [hnext]
        exact hJs1 ok' hinv1'
    · ftactic => rename_i _J_fd _hJ_fd
      fstep; fstep; fstep
      · fsteps_nogrp
        ftactic => intro h; cases h
      · ftactic =>
          have hfd_L := list_getElem_eq_getD hli_fd_lt 0#32
          have hdv_nat := bv32_ushr1_toNat (fdL[li]?.getD 0#32)
          rw [hfd_L, hdv_nat] at hc
          rw [Nat.mod_eq_of_lt (by have := (fdL[li]?.getD 0#32).isLt; omega)] at hc
          let dv := (fdL[li]?.getD 0#32).toNat / 2
          have hlt_cv : dv < old_cv.toNat := by dsimp only [dv]; omega
          have hdv_idx_eq : (fdL[li]'hli_fd_lt).toNat / 2 = dv := by rw [hfd_L]
          have hdv_ws1_lt : (fdL[li]'hli_fd_lt).toNat / 2 < ws1L.length := by omega
        fsteps_nogrp
        · ftactic => intro h; cases h
        · ftactic =>
            have hd_eq := list_getElem_eq_getD_of_eq hdv_idx_eq
              (by omega : dv < ws1L.length) 0xFFFFFFFF#32
            rw [hd_eq] at hc
            rw [Nat.mod_eq_of_lt (by
              have := (ws1L[dv]?.getD 0xFFFFFFFF#32).isLt; omega)] at hc
            exact fun hok => ⟨hok, hlt_cv, by dsimp only [dv] at hc ⊢; omega⟩

private theorem compact_pos_guard_loop1_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp ncv : BitVec 64} {h1 : FullHdr}
    {fdL ws1L : List (BitVec 32)} {R_pg : Mem 64 → Prop} {m2 : Mem 64}
    {k_exit : Val .bool → Expr Val Cont [i64]}
    (hmx_1 : h1.max_vars.toNat < 2 * 2 ^ 28)
    (hcv1_le : h1.cur_vars.toNat ≤ h1.max_vars.toNat)
    (hcl_mx : h1.cur_level.toNat ≤ h1.max_vars.toNat)
    (hlen_fd : fdL.length = h1.max_vars.toNat + 1)
    (hlen_ws1 : ws1L.length = 2 * h1.max_vars.toNat)
    (hm2 : (Eq (h1.At hp) ⋆ array (t := i32) h1.frame_dec fdL ⋆
      array (t := i32) h1.work_stk1 ws1L ⋆ R_pg) m2)
    (hExit : ∀ ok1 : Bool,
      (ok1 = true → ∀ L, 1 ≤ L → L ≤ h1.cur_level.toNat →
        let dv := (fdL[L]?.getD 0#32).toNat / 2
        dv < h1.cur_vars.toNat ∧ (ws1L[dv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat) →
      wp Γ Q X (k_exit ok1) m2) :
    wp Γ Q X
      (compactPosGuardLoop1Sub hp h1.cur_vars ncv h1.frame_dec h1.work_stk1 k_exit) m2 := by
  let Inv1 : { st : Bool × Nat // 1 ≤ st.2 ∧ st.2 ≤ h1.cur_level.toNat + 1 } → Prop := fun st =>
    st.1.1 = true → ∀ L, 1 ≤ L → L < st.1.2 →
      let dv := (fdL[L]?.getD 0#32).toNat / 2
      dv < h1.cur_vars.toNat ∧ (ws1L[dv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat
  have hsep1 : ∀ H F W R : Mem 64 → Prop, (H ⋆ F ⋆ W ⋆ R) = (F ⋆ W ⋆ (H ⋆ R)) :=
    fun _ _ _ _ => by ac_rfl
  unfold compactPosGuardLoop1Sub
  sym =>
    fwhile
      (proj := fun st : { s : Bool × Nat // 1 ≤ s.2 ∧ s.2 ≤ h1.cur_level.toNat + 1 } =>
        (st.1.1, BitVec.ofNat 64 st.1.2, ()))
      (μ := fun st => h1.cur_level.toNat + 1 - st.1.2)
      (inv := Inv1)
    · ftactic =>
        rename_i _J1 hJ1
        exact hJ1 ⟨(true, 1), by omega, by omega⟩
          (fun _ _ _ hL1 => False.elim (by dsimp only at hL1; omega))
    · ftactic => rename_i _J1 st1 hinv1 ih1
      fstep; fstep; fstep; fstep
      · ftactic =>
          have hli_le : st1.1.2 ≤ h1.cur_level.toNat := by
            have h64 : st1.1.2 < 2 ^ 64 := by have := st1.2; omega
            rw [Nat.mod_eq_of_lt h64] at hc; exact hc
          refine compact_pos_guard_loop1_step_wp hmx_1 hcv1_le hlen_fd hlen_ws1
            (by omega) (sep_cast hm2 (hsep1 _ _ _ _)) fun ok' hstep => ?_
          refine ih1 ⟨(ok', st1.1.2 + 1), by omega, by omega⟩ (by dsimp only; omega)
            fun hok L h1L hL_lt => ?_
          obtain ⟨hst1_ok, hcur⟩ := hstep hok
          dsimp only at hL_lt
          by_cases hL : L = st1.1.2
          · subst hL; exact hcur
          · exact hinv1 hst1_ok L h1L (by omega)
      · ftactic =>
          have hst1_eq : st1.1.2 = h1.cur_level.toNat + 1 := by
            have h64 : st1.1.2 < 2 ^ 64 := by have := st1.2; omega
            rw [Nat.mod_eq_of_lt h64] at hc
            have := st1.2; omega
          exact hExit st1.1.1 fun hok L h1L hL_le => hinv1 hok L h1L (by omega)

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
  let subPG : List ArrayFieldTag := [.level, .reason, .trail, .frame_dec, .work_stk1, .arena]
  have hsubPG : subPG ⊆ compactArrs := by decide
  rw [ArrSet.carve subPG hsubPG compactArrs_nodup (by decide)] at hm2
  simp only [subPG, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hm2
  have hm2_f1 := pg_sep_focus1 hm2
  clear hm2
  let PosGuardBox : Mem 64 → Prop :=
    array (t := i32) h1.level vs2.level ⋆ array (t := i32) h1.reason vs2.reason ⋆
      array (t := i32) h1.trail vs2.trail ⋆ array (t := i32) h1.arena vs2.arena ⋆
      (ArrSet h1 (compactArrs.filter (· ∉ subPG)) vs2 ⋆ F hp h1 ⋆
        (array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h1 ⋆ R))
  change (Eq (h1.At hp) ⋆ array (t := i32) h1.frame_dec vs2.frame_dec ⋆
      array (t := i32) h1.work_stk1 vs2.work_stk1 ⋆ PosGuardBox) m2 at hm2_f1
  generalize hpg_eq : PosGuardBox = R_pg at hm2_f1
  unfold compactPosGuardExpr
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hte_mx : h1.trail_end.toNat ≤ h1.max_vars.toNat := Nat.le_trans hte1_le hcv1_le
        refine compact_pos_guard_loop1_wp (ncv := ncv)
          (k_exit := fun ok1 => compactPosGuardLoop2Expr h1.cur_vars ncv h1.level h1.reason
            h1.trail h1.work_stk1 h1.arena h1.trail_end h1.arena_len ok1 J)
          hmx_1 hcv1_le (Nat.le_trans hcl_te hte_mx)
          hlen_fd hlen_ws1 hm2_f1 fun ok1 hfdec_all => ?_
        subst hpg_eq
        exact compact_pos_guard_loop2_wp hmx_1 hac_1 hcv1_le hte_mx hal1_le
          hlen_lvl hlen_rsn hlen_trl hlen_ws1 hlen_ar (pg_sep_focus2 hm2_f1)
          (fun m' ⟨hm', hok1, htrl_all⟩ => hJs m' ⟨hm', fun _ => ⟨hfdec_all hok1, htrl_all⟩⟩)
          hret1
    · ftactic => exact ⟨rfl, fun h => False.elim (hc h)⟩

end LeanQbe.T.Examples.Kissat.Proofs.Compact
