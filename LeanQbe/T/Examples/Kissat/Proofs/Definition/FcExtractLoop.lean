/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcExtractBin
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc Large Clause Branch & Inner Extraction Loop
(`Proofs.Definition.FcExtractLoop`)

Witness-free FrameCalc WP proofs for the large-clause branch and inner entry scan loop of
`kissat_def_kitten_extract_and_solve`:
1. `fc_copy_clause_wp`, `fc_scan_large_wp`, & `fc_large_branch_wp`: large arena clause branch.
2. `fc_inner_loop_wp`: inner entry scan loop over `step < cnt && !abort_def`.

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`,
`set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 1. C0 Expression Abbreviations -/

public abbrev fcCopyClauseExpr (tmpPtr scrPtr : BitVec 64)
    (o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena : BitVec 32)
    (nc alen n_units triv_unit eid csz : BitVec 32) (ab : Bool)
    (K506 : Cont [i32, i32, i32, i32, i32, Ty.bool]) (nv' : BitVec 32) : Expr Val Cont [i64] :=
  Expr.group (fun Js : Tup Cont [[i32]] => Blocks.cons (fun p : Tup Val [i32] =>
    Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var p.fst, Arg.var csz, ())) fun p_17 =>
    Expr.jnz (Arg.var p_17.fst)
      (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_arena, Arg.var alen, ())) fun p_18 =>
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.var p_18.fst, Arg.var p.fst, ())) fun p_19 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_19.fst, ())) fun p_20 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_20.fst, Arg.imm 4, ())) fun p_21 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_21.fst, ())) fun p_22 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p.fst, ())) fun p_23 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_23.fst, Arg.imm 4, ())) fun p_24 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmpPtr, Arg.var p_24.fst, ())) fun p_25 =>
      Expr.load i32 (Arg.var p_25.fst) fun ld_1 =>
      Expr.store (Arg.var ld_1) (Arg.var p_22.fst)
        (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var p.fst, Arg.imm 1, ())) fun p_26 =>
        Expr.jump Js.fst (Arg.var p_26.fst, ())))
      (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_cl_off, Arg.var nc, ())) fun p_18 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_18.fst, ())) fun p_19 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_19.fst, Arg.imm 4, ())) fun p_20 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_20.fst, ())) fun p_21 =>
      Expr.store (t := i32) (Arg.var alen) (Arg.var p_21.fst)
        (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_cl_meta, Arg.var nc, ())) fun p_22 =>
        Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_22.fst, ())) fun p_23 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_23.fst, Arg.imm 4, ())) fun p_24 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_24.fst, ())) fun p_25 =>
        Expr.store (t := i32) (Arg.var csz) (Arg.var p_25.fst)
          (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_cl_aux, Arg.var nc, ())) fun p_26 =>
          Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_26.fst, ())) fun p_27 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_27.fst, Arg.imm 4, ())) fun p_28 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_28.fst, ())) fun p_29 =>
          Expr.store (t := i32) (Arg.var eid) (Arg.var p_29.fst)
            (Expr.group (fun _ : Tup Cont [[i32]] =>
              Blocks.cons (fun pu : Tup Val [i32] =>
                Expr.let_ (Op.mk (OpCode.add i32) (Arg.var nc, Arg.imm 1, ())) fun p_30 =>
                Expr.let_ (Op.mk (OpCode.add i32) (Arg.var alen, Arg.var csz, ())) fun p_31 =>
                Expr.jump K506 (Arg.var nv', Arg.var p_30.fst, Arg.var p_31.fst, Arg.var pu.fst,
                  Arg.var triv_unit, Arg.var ab, ())) Blocks.nil)
            fun Js_1 =>
            Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl) (Arg.var csz, Arg.imm 1, ()))
              fun p_30 =>
            Expr.jnz (Arg.var p_30.fst)
              (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_cl_units, Arg.var n_units, ()))
                fun p_31 =>
              Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_31.fst, ())) fun p_32 =>
              Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_32.fst, Arg.imm 4, ())) fun p_33 =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_33.fst, ())) fun p_34 =>
              Expr.store (t := i32) (Arg.var nc) (Arg.var p_34.fst)
                (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var n_units, Arg.imm 1, ())) fun p_35 =>
                Expr.jump Js_1.fst (Arg.var p_35.fst, ())))
              (Expr.jump Js_1.fst (Arg.var n_units, ()))))))) Blocks.nil)
  fun Js => Expr.jump Js.fst (Arg.imm 0, ())

public abbrev fcScanLargeExpr (hp tmpPtr arPtr expPtr tmkPtr : BitVec 64)
    (mv_s max_csz nv lit_cur w lsz : BitVec 32) (abort_in : Bool)
    (Js_713 : Cont [i32, Ty.bool, i32, i32]) : Expr Val Cont [i64] :=
  Expr.group (fun Js : Tup Cont [[i32, i32, i32]] =>
    Blocks.cons (fun pl : Tup Val [i32, i32, i32] =>
    Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var pl.snd.snd.fst, Arg.var lsz, ()))
      fun p_1 =>
    Expr.jnz (Arg.var p_1.fst)
      (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var w, ())) fun p_2 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_2.fst, Arg.imm 3, ())) fun p_3 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var pl.snd.snd.fst, ())) fun p_4 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_3.fst, Arg.var p_4.fst, ())) fun p_5 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_5.fst, Arg.imm 4, ())) fun p_6 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arPtr, Arg.var p_6.fst, ())) fun p_7 =>
      Expr.load i32 (Arg.var p_7.fst) fun ld =>
      Expr.group (fun _ : Tup Cont [[i32, Ty.bool, i32]] => Blocks.cons (fun p_8 =>
        Expr.let_ (Op.mk (OpCode.add i32) (Arg.var pl.snd.snd.fst, Arg.imm 1, ())) fun p_9 =>
        Expr.jump Js.fst (Arg.var p_8.fst, Arg.var p_8.snd.snd.fst, Arg.var p_9.fst, ()))
        Blocks.nil) fun Js_1 =>
        Expr.let_ (Op.mk (OpCode.cmp .ne i32 .bool rfl) (Arg.var ld, Arg.var lit_cur, ()))
          fun p_8 =>
        Expr.jnz (Arg.var p_8.fst)
          (Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var ld, Arg.imm 1, ())) fun p_19 =>
          Expr.group (fun _ : Tup Cont [[i32, Ty.bool]] =>
            Blocks.cons (fun p_20 : Tup Val [i32, Ty.bool] =>
            Expr.let_ (Op.mk (OpCode.cmp .uge i32 .bool rfl)
              (Arg.var pl.snd.fst, Arg.var max_csz, ())) fun p_21 =>
            Expr.jnz (Arg.var p_21.fst)
              (Expr.jump Js_713 (Arg.var p_20.fst, Arg.imm true,
                Arg.var pl.snd.fst, Arg.var pl.snd.snd.fst, ()))
              (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var pl.snd.fst, ())) fun p_22 =>
              Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_22.fst, Arg.imm 4, ())) fun p_23 =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmpPtr, Arg.var p_23.fst, ()))
                fun p_24 =>
              Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_19.fst, ())) fun p_25 =>
              Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_25.fst, Arg.imm 4, ())) fun p_26 =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmkPtr, Arg.var p_26.fst, ()))
                fun p_27 =>
              Expr.load i32 (Arg.var p_27.fst) fun ld_2 =>
              Expr.let_ (Op.mk (OpCode.sub i32) (Arg.var ld_2, Arg.imm 1, ())) fun p_28 =>
              Expr.let_ (Op.mk (OpCode.shl i32) (Arg.var p_28.fst, Arg.imm 1, ())) fun p_29 =>
              Expr.let_ (Op.mk (OpCode.and i32) (Arg.var ld, Arg.imm 1, ())) fun p_30 =>
              Expr.let_ (Op.mk (OpCode.or i32) (Arg.var p_29.fst, Arg.var p_30.fst, ()))
                fun p_31 =>
              Expr.store (Arg.var p_31.fst) (Arg.var p_24.fst)
                (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var pl.snd.fst, Arg.imm 1, ()))
                  fun p_32 =>
                Expr.jump Js_1.fst (Arg.var p_20.fst, Arg.var p_20.snd.fst,
                  Arg.var p_32.fst, ())))) Blocks.nil)
            fun Js_3 =>
            fcTmkRegExpr hp expPtr tmkPtr mv_s pl.fst p_19.fst abort_in
              (Expr.jump Js_713 (Arg.var pl.fst, Arg.imm true,
                Arg.var pl.snd.fst, Arg.var pl.snd.snd.fst, ()))
              Js_3.fst)
          (Expr.jump Js_1.fst (Arg.var pl.fst, Arg.var abort_in,
            Arg.var pl.snd.fst, ())))
      (Expr.jump Js_713 (Arg.var pl.fst, Arg.var abort_in,
        Arg.var pl.snd.fst, Arg.var pl.snd.snd.fst, ()))) Blocks.nil)
  fun Js => Expr.jump Js.fst (Arg.var nv, Arg.imm 0, Arg.imm 0, ())

public abbrev fcLargeBranchExpr (hp tmpPtr arPtr expPtr tmkPtr scrPtr : BitVec 64)
    (mv_s mv2 acap_s max_csz o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena : BitVec 32)
    (nv nc alen n_units triv_unit : BitVec 32) (abort_in : Bool)
    (lit_cur eid j1 w : BitVec 32)
    (K284 : Cont [i32, i32, i32, i32, i32, Ty.bool, i32])
    (K506 : Cont [i32, i32, i32, i32, i32, Ty.bool]) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var w, ())) fun p_9 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_9.fst, Arg.imm 2, ())) fun p_10 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_10.fst, Arg.imm 4, ())) fun p_11 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arPtr, Arg.var p_11.fst, ())) fun p_12 =>
  Expr.load i32 (Arg.var p_12.fst) fun lsz =>
  Expr.group (fun _ : Tup Cont [[i32, Ty.bool, i32, i32]] =>
    Blocks.cons (fun p713 : Tup Val [i32, Ty.bool, i32, i32] =>
      Expr.jnz (Arg.var p713.snd.fst)
        (Expr.jump K284 (Arg.var p713.fst, Arg.var nc, Arg.var alen, Arg.var n_units,
          Arg.var triv_unit, Arg.var p713.snd.fst, Arg.var j1, ()))
        (Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl)
          (Arg.var p713.snd.snd.fst, Arg.imm 0, ())) fun p_13 =>
        Expr.jnz (Arg.var p_13.fst)
          (Expr.jump K284 (Arg.var p713.fst, Arg.var nc, Arg.var alen, Arg.var n_units,
            Arg.var eid, Arg.var p713.snd.fst, Arg.var j1, ()))
          (Expr.let_ (Op.mk (OpCode.cmp .uge i32 .bool rfl) (Arg.var nc, Arg.var mv2, ()))
            fun p_14 =>
          Expr.jnz (Arg.var p_14.fst)
            (Expr.jump K284 (Arg.var p713.fst, Arg.var nc, Arg.var alen, Arg.var n_units,
              Arg.var triv_unit, Arg.imm true, Arg.var j1, ()))
            (Expr.let_ (Op.mk (OpCode.add i32)
              (Arg.var alen, Arg.var p713.snd.snd.fst, ())) fun p_15 =>
            Expr.let_ (Op.mk (OpCode.cmp .ugt i32 .bool rfl)
              (Arg.var p_15.fst, Arg.var acap_s, ())) fun p_16 =>
            Expr.jnz (Arg.var p_16.fst)
              (Expr.jump K284 (Arg.var p713.fst, Arg.var nc, Arg.var alen, Arg.var n_units,
                Arg.var triv_unit, Arg.imm true, Arg.var j1, ()))
              (fcCopyClauseExpr tmpPtr scrPtr o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena
                nc alen n_units triv_unit eid p713.snd.snd.fst p713.snd.fst K506 p713.fst)))))
      Blocks.nil)
  fun Js_713 =>
  fcScanLargeExpr hp tmpPtr arPtr expPtr tmkPtr mv_s max_csz nv lit_cur w lsz abort_in
    Js_713.fst

public abbrev fcInnerLoopExpr (hp tmpPtr arPtr expPtr tmkPtr scrPtr : BitVec 64)
    (mv_s mv2 acap_s max_csz o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena : BitVec 32)
    (nv nc alen n_units triv_unit : BitVec 32) (abort_in : Bool)
    (side cnt off mask_off lit : BitVec 32) (second_pass : Bool)
    (K284 : Cont [i32, i32, i32, i32, i32, Ty.bool, i32]) : Expr Val Cont [i64] :=
  Expr.group (fun L484 : Tup Cont [[i32, i32, i32, i32, Ty.bool, i32]] =>
    Blocks.cons (fun pl : Tup Val [i32, i32, i32, i32, Ty.bool, i32] =>
      let v_nv := pl.fst; let v_nc := pl.snd.fst; let v_al := pl.snd.snd.fst
      let v_nu := pl.snd.snd.snd.fst; let v_ab := pl.snd.snd.snd.snd.fst
      let v_j := pl.snd.snd.snd.snd.snd.fst
      Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var v_j, Arg.var cnt, ())) fun p_1 =>
      Expr.jnz (Arg.var p_1.fst)
        (Expr.jnz (Arg.var v_ab)
          (Expr.jump K284 (Arg.var v_nv, Arg.var v_nc, Arg.var v_al, Arg.var v_nu,
            Arg.var triv_unit, Arg.var v_ab, Arg.var v_j, ()))
          (Expr.group (fun _ : Tup Cont [[i32]] => Blocks.cons (fun p493 : Tup Val [i32] =>
            Expr.let_ (Op.mk (OpCode.add i32) (Arg.var v_j, Arg.imm 1, ())) fun v496 =>
            Expr.group (fun _ : Tup Cont [[]] => Blocks.cons (fun _ : Tup Val [] =>
              Expr.let_ (Op.mk (OpCode.add i32) (Arg.var off, Arg.var p493.fst, ())) fun p_2 =>
              Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_2.fst, ())) fun p_3 =>
              Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_3.fst, Arg.imm 4, ())) fun p_4 =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_4.fst, ())) fun p_5 =>
              Expr.load i32 (Arg.var p_5.fst) fun w =>
              Expr.let_ (Op.mk (OpCode.shl i32) (Arg.var side, Arg.imm 11, ())) fun p_6 =>
              Expr.let_ (Op.mk (OpCode.or i32) (Arg.var p_6.fst, Arg.var p493.fst, ())) fun eid =>
              Expr.group (fun _ : Tup Cont [[i32, i32, i32, i32, i32, Ty.bool]] =>
                Blocks.cons (fun p506 : Tup Val [i32, i32, i32, i32, i32, Ty.bool] =>
                  Expr.jump L484.fst (Arg.var p506.fst, Arg.var p506.snd.fst,
                    Arg.var p506.snd.snd.fst, Arg.var p506.snd.snd.snd.fst,
                    Arg.var p506.snd.snd.snd.snd.snd.fst, Arg.var v496.fst, ()))
                Blocks.nil)
              fun Js_506 =>
              Expr.let_ (Op.mk (OpCode.and i32) (Arg.var w, Arg.imm 2147483648, ())) fun p_7 =>
              Expr.let_ (Op.mk (OpCode.cmp .ne i32 .bool rfl) (Arg.var p_7.fst, Arg.imm 0, ()))
                fun p_8 =>
              Expr.jnz (Arg.var p_8.fst)
                (fcBinBranchExpr hp expPtr tmkPtr scrPtr mv_s mv2 acap_s
                  o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena v_nv v_nc v_al v_nu
                  triv_unit v_ab eid.fst v496.fst w K284 Js_506.fst)
                (fcLargeBranchExpr hp tmpPtr arPtr expPtr tmkPtr scrPtr
                  mv_s mv2 acap_s max_csz o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena
                  v_nv v_nc v_al v_nu triv_unit v_ab lit eid.fst v496.fst w K284 Js_506.fst))
              Blocks.nil)
            fun Js_497 =>
            Expr.jnz (Arg.var second_pass)
              (Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var p493.fst, Arg.imm 5, ())) fun p_2 =>
              Expr.let_ (Op.mk (OpCode.add i32) (Arg.var mask_off, Arg.var p_2.fst, ())) fun p_3 =>
              Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_3.fst, ())) fun p_4 =>
              Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_4.fst, Arg.imm 4, ())) fun p_5 =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_5.fst, ())) fun p_6 =>
              Expr.load i32 (Arg.var p_6.fst) fun ld =>
              Expr.let_ (Op.mk (OpCode.and i32) (Arg.var p493.fst, Arg.imm 31, ())) fun p_7 =>
              Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var ld, Arg.var p_7.fst, ())) fun p_8 =>
              Expr.let_ (Op.mk (OpCode.and i32) (Arg.var p_8.fst, Arg.imm 1, ())) fun p_9 =>
              Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl) (Arg.var p_9.fst, Arg.imm 0, ()))
                fun p_10 =>
              Expr.jnz (Arg.var p_10.fst)
                (Expr.jump L484.fst (Arg.var v_nv, Arg.var v_nc, Arg.var v_al, Arg.var v_nu,
                  Arg.var v_ab, Arg.var v496.fst, ()))
                (Expr.jump Js_497.fst ()))
              (Expr.jump Js_497.fst ()))
            Blocks.nil)
          fun Js_493 =>
          Expr.jnz (Arg.var second_pass)
            (Expr.let_ (Op.mk (OpCode.sub i32) (Arg.var cnt, Arg.imm 1, ())) fun p_2 =>
            Expr.let_ (Op.mk (OpCode.sub i32) (Arg.var p_2.fst, Arg.var v_j, ())) fun p_3 =>
            Expr.jump Js_493.fst (Arg.var p_3.fst, ()))
            (Expr.jump Js_493.fst (Arg.var v_j, ()))))
        (Expr.jump K284 (Arg.var v_nv, Arg.var v_nc, Arg.var v_al, Arg.var v_nu,
          Arg.var triv_unit, Arg.var v_ab, Arg.var v_j, ()))) Blocks.nil)
  fun Js => Expr.jump Js.fst (Arg.var nv, Arg.var nc, Arg.var alen, Arg.var n_units,
    Arg.var abort_in, Arg.imm 0, ())

/-! ## 2. Large Clause Branch & Inner Loop WP Lemmas -/

private theorem fc_copy_clause_cls_ok {mv_s nc alen csz eid : BitVec 32} {pu_n : Nat}
    {scr scr1 scr2 : List (BitVec 32)}
    (hnc_lt : nc.toNat < 2 * mv_s.toNat)
    (hpu_le : pu_n ≤ nc.toNat + 1) (hlen1 : scr1.length = scr.length)
    (hfit : 4224 + 41 * mv_s.toNat ≤ scr.length)
    (hnc1 : (nc + 1#32).toNat = nc.toNat + 1)
    (hal1 : (alen + csz).toNat = alen.toNat + csz.toNat)
    (hcsz_and : (csz &&& 65535#32).toNat = csz.toNat)
    (hcsz_lrn : (csz &&& 1073741824#32) = 0#32)
    (heid : eid.toNat < 4096 ∧ (eid &&& 2047#32).toNat < 2001)
    (hcls : FcClsOk mv_s.toNat nc.toNat alen.toNat pu_n scr ∨
      ∃ nu, FcClsOk mv_s.toNat nc.toNat alen.toNat nu scr)
    (hag1 : ∀ idx, idx < 4224 + 47 * mv_s.toNat → scr1[idx]? = scr[idx]?)
    (heq2 : ∀ idx, idx < 4224 + 41 * mv_s.toNat →
      scr2[idx]? = (((scr1.set (4224 + 29 * mv_s.toNat + nc.toNat) alen).set
        (4224 + 33 * mv_s.toNat + nc.toNat) csz).set
        (4224 + 37 * mv_s.toNat + nc.toNat) eid)[idx]?) :
    FcClsOk mv_s.toNat (nc + 1#32).toNat (alen + csz).toNat pu_n scr2 := by
  have hcl_ent : ∀ cid < nc.toNat,
      let off := (scr[4224 + 29 * mv_s.toNat + cid]?.getD 0#32).toNat
      let cm := scr[4224 + 33 * mv_s.toNat + cid]?.getD 0#32
      let aux := scr[4224 + 37 * mv_s.toNat + cid]?.getD 0#32
      off + (cm &&& 65535#32).toNat ≤ alen.toNat ∧
        (cm &&& 1073741824#32) = 0#32 ∧ aux.toNat < 4096 ∧ (aux &&& 2047#32).toNat < 2001 := by
    rcases hcls with h | ⟨_, h⟩ <;> exact h.2.1
  refine ⟨by rw [hnc1]; omega, fun cid hcid => ?_, by rw [hnc1]; omega⟩
  rw [hnc1] at hcid
  have h1 := heq2 (4224 + 29 * mv_s.toNat + cid) (by omega)
  have h2 := heq2 (4224 + 33 * mv_s.toNat + cid) (by omega)
  have h3 := heq2 (4224 + 37 * mv_s.toNat + cid) (by omega)
  dsimp only; rw [h1, h2, h3]
  by_cases hcur : cid < nc.toNat
  · have hc0 := hcl_ent cid hcur
    have hne1 : 4224 + 37 * mv_s.toNat + nc.toNat ≠ 4224 + 29 * mv_s.toNat + cid := by omega
    have hne2 : 4224 + 33 * mv_s.toNat + nc.toNat ≠ 4224 + 29 * mv_s.toNat + cid := by omega
    have hne3 : 4224 + 29 * mv_s.toNat + nc.toNat ≠ 4224 + 29 * mv_s.toNat + cid := by omega
    have hne4 : 4224 + 37 * mv_s.toNat + nc.toNat ≠ 4224 + 33 * mv_s.toNat + cid := by omega
    have hne5 : 4224 + 33 * mv_s.toNat + nc.toNat ≠ 4224 + 33 * mv_s.toNat + cid := by omega
    have hne6 : 4224 + 29 * mv_s.toNat + nc.toNat ≠ 4224 + 33 * mv_s.toNat + cid := by omega
    have hne7 : 4224 + 37 * mv_s.toNat + nc.toNat ≠ 4224 + 37 * mv_s.toNat + cid := by omega
    have hne8 : 4224 + 33 * mv_s.toNat + nc.toNat ≠ 4224 + 37 * mv_s.toNat + cid := by omega
    have hne9 : 4224 + 29 * mv_s.toNat + nc.toNat ≠ 4224 + 37 * mv_s.toNat + cid := by omega
    rw [List.getElem?_set_ne hne1, List.getElem?_set_ne hne2, List.getElem?_set_ne hne3,
      hag1 _ (by omega), List.getElem?_set_ne hne4, List.getElem?_set_ne hne5,
      List.getElem?_set_ne hne6, hag1 _ (by omega), List.getElem?_set_ne hne7,
      List.getElem?_set_ne hne8, List.getElem?_set_ne hne9, hag1 _ (by omega), hal1]
    exact ⟨by omega, hc0.2.1, hc0.2.2.1, hc0.2.2.2⟩
  · have heq : cid = nc.toNat := by omega
    subst heq
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by simp [hlen1]; omega),
      List.getElem?_set_self (by simp [hlen1]; omega),
      Option.getD_some, Option.getD_some, Option.getD_some, hal1, hcsz_and]
    exact ⟨by omega, hcsz_lrn, heid.1, heid.2⟩

private theorem fc_copy_clause_sem_ok {ar tmp exp scr scr1 scr2 scr0 : List (BitVec 32)}
    {v_var np nn mv_n nv_n nc_n al_n nu_n pu_n : Nat}
    {nc alen csz eid : BitVec 32}
    (hmv_lo : 256 ≤ mv_n) (hnc_lt : nc_n < 2 * mv_n) (hnu_le : nu_n ≤ nc_n)
    (hfit : 4224 + 41 * mv_n ≤ scr.length) (hlen1 : scr1.length = scr.length)
    (hnc_eq : nc.toNat = nc_n) (hal_eq : alen.toNat = al_n)
    (hcsz_and : (csz &&& 65535#32).toNat = csz.toNat)
    (hpu_eq : pu_n = if csz = 1#32 then nu_n + 1 else nu_n)
    (heid_sem :
      let side := eid.toNat / 2048
      let idx := eid.toNat % 2048
      (side = 0 ∨ side = 1) ∧ (side = 0 → idx < np) ∧ (side = 1 → idx < nn) ∧
      let w := scr0[if side = 0 then idx else m8NegOff + idx]?.getD 0#32
      (w &&& 0x80000000#32) = 0#32)
    (htmp_lt : ∀ k < csz.toNat, (tmp[k]?.getD 0#32).toNat < 2 * nv_n)
    (htmp_map :
      let side := eid.toNat / 2048
      let idx := eid.toNat % 2048
      let w := scr0[if side = 0 then idx else m8NegOff + idx]?.getD 0#32
      let except := if side = 0 then 2 * v_var else 2 * v_var + 1
      ∀ l ∈ defArenaClauseLits ar w.toNat,
        l = except ∨ ∃ k < csz.toNat,
          let kl := (tmp[k]?.getD 0#32).toNat
          2 * (exp[kl / 2]?.getD 0#32).toNat + kl % 2 = l)
    (hcls : FcClsOk mv_n nc_n al_n nu_n scr)
    (hsem : FcSemClsOk ar scr0 v_var np nn mv_n nv_n nc_n nu_n exp scr)
    (hag1 : ∀ idx, idx < 4224 + 47 * mv_n → scr1[idx]? = scr[idx]?)
    (hag1_ar : ∀ idx, 4224 + 47 * mv_n ≤ idx → idx < 4224 + 47 * mv_n + al_n →
      scr1[idx]? = scr[idx]?)
    (hcp1 : ∀ k < csz.toNat, scr1[4224 + 47 * mv_n + al_n + k]? = tmp[k]?)
    (heq2_lo : ∀ idx, idx < 4224 + 41 * mv_n →
      scr2[idx]? = (((scr1.set (4224 + 29 * mv_n + nc_n) alen).set
        (4224 + 33 * mv_n + nc_n) csz).set
        (4224 + 37 * mv_n + nc_n) eid)[idx]?)
    (heq2_un : ∀ ui < pu_n,
      scr2[4224 + 41 * mv_n + ui]? =
        if ui < nu_n then scr[4224 + 41 * mv_n + ui]? else some nc)
    (heq2_ar : ∀ idx, 4224 + 47 * mv_n ≤ idx → scr2[idx]? = scr1[idx]?) :
    FcSemClsOk ar scr0 v_var np nn mv_n nv_n (nc_n + 1) pu_n exp scr2 := by
  have hget_old : ∀ cid < nc_n,
      scr2[4224 + 29 * mv_n + cid]? = scr[4224 + 29 * mv_n + cid]? ∧
      scr2[4224 + 33 * mv_n + cid]? = scr[4224 + 33 * mv_n + cid]? ∧
      scr2[4224 + 37 * mv_n + cid]? = scr[4224 + 37 * mv_n + cid]? := fun cid hcid => by
    rw [heq2_lo _ (by omega), heq2_lo _ (by omega), heq2_lo _ (by omega)]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega), hag1 _ (by omega)]
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega), hag1 _ (by omega)]
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega), hag1 _ (by omega)]
  have hget_new :
      scr2[4224 + 29 * mv_n + nc_n]? = some alen ∧
      scr2[4224 + 33 * mv_n + nc_n]? = some csz ∧
      scr2[4224 + 37 * mv_n + nc_n]? = some eid := by
    rw [heq2_lo _ (by omega), heq2_lo _ (by omega), heq2_lo _ (by omega)]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_self (by omega)]
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp [hlen1]; omega)]
    · rw [List.getElem?_set_self (by simp [hlen1]; omega)]
  refine ⟨fun cid hcid => ?_, fun c1 c2 h12 h2 => ?_, fun ui hui => ?_⟩
  · by_cases hcur : cid < nc_n
    · have hc0 := hcls.2.1 cid hcur
      have hs0 := hsem.1 cid hcur
      have ⟨h1, h2, h3⟩ := hget_old cid hcur
      dsimp only at hc0 hs0 ⊢
      rw [h1, h2, h3]
      refine ⟨fun k hk => ?_, hs0.2.1, hs0.2.2.1, hs0.2.2.2.1, ?_⟩
      · rw [heq2_ar _ (by omega), hag1_ar _ (by omega) (by omega)]; exact hs0.1 k hk
      · let ec := (scr[4224 + 37 * mv_n + cid]?.getD 0#32).toNat
        by_cases hb : (scr0[if ec / 2048 = 0 then ec % 2048
            else m8NegOff + ec % 2048]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32
        · have hmb := hs0.2.2.2.2; rw [ite_eq_left hb] at hmb; rw [ite_eq_left hb]
          have hsz1 := hmb.1
          refine ⟨hsz1, ?_⟩
          rw [heq2_ar _ (by omega), hag1_ar _ (by omega) (by omega)]; exact hmb.2
        · have hmb := hs0.2.2.2.2; rw [ite_eq_right hb] at hmb; rw [ite_eq_right hb]
          intro l hl
          rcases hmb l hl with rfl | ⟨k, hk, hval⟩
          · exact Or.inl rfl
          · refine Or.inr ⟨k, hk, ?_⟩
            rw [heq2_ar _ (by omega), hag1_ar _ (by omega) (by omega)]; exact hval
    · have heq : cid = nc_n := by omega
      subst heq
      dsimp only
      rw [hget_new.1, hget_new.2.1, hget_new.2.2,
        Option.getD_some, Option.getD_some, Option.getD_some, hal_eq, hcsz_and]
      refine ⟨fun k hk => ?_, heid_sem.1, heid_sem.2.1, heid_sem.2.2.1, ?_⟩
      · rw [heq2_ar _ (by omega), hcp1 k hk]; exact htmp_lt k hk
      · rw [ite_eq_right (Classical.not_not.mpr heid_sem.2.2.2)]
        intro l hl
        rcases htmp_map l hl with rfl | ⟨k, hk, hval⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨k, hk, ?_⟩
          rw [heq2_ar _ (by omega), hcp1 k hk]; exact hval
  · have ⟨h1, h2', _⟩ := hget_old c1 (by omega)
    rw [h1, h2']
    by_cases hc2 : c2 < nc_n
    · rw [(hget_old c2 hc2).1]; exact hsem.2.1 c1 c2 h12 hc2
    · have heq : c2 = nc_n := by omega
      subst heq; rw [hget_new.1, Option.getD_some, hal_eq]
      exact (hcls.2.1 c1 (by omega)).1
  · rw [heq2_un ui hui]
    by_cases hu : ui < nu_n
    · rw [ite_eq_left hu]
      obtain ⟨hlt, hsz⟩ := hsem.2.2 ui hu
      refine ⟨by omega, ?_⟩
      rw [(hget_old _ hlt).2.1]; exact hsz
    · rw [ite_eq_right hu, Option.getD_some, hnc_eq]
      dsimp only
      rw [hget_new.2.1, Option.getD_some, hcsz_and]
      have hcsz1 : csz = 1#32 := by
        by_cases h1 : csz = 1#32
        · exact h1
        · rw [ite_eq_right h1] at hpu_eq; omega
      exact ⟨by omega, by rw [hcsz1]; rfl⟩

private theorem fc_copy_clause_sem_unit {ar tmp exp scr scr1 scr0 : List (BitVec 32)}
    {v_var np nn mv_n nv_n nc_n al_n nu_n p_of p_mt p_ax p_un : Nat}
    {nc alen csz eid : BitVec 32}
    (hmv_lo : 256 ≤ mv_n) (hnc_lt : nc_n < 2 * mv_n) (hnu_le : nu_n ≤ nc_n)
    (hfit : 4224 + 47 * mv_n ≤ scr.length) (hlen1 : scr1.length = scr.length)
    (hnc_eq : nc.toNat = nc_n) (hal_eq : alen.toNat = al_n)
    (hp_of : p_of = 4224 + 29 * mv_n + nc_n) (hp_mt : p_mt = 4224 + 33 * mv_n + nc_n)
    (hp_ax : p_ax = 4224 + 37 * mv_n + nc_n) (hp_un : p_un = 4224 + 41 * mv_n + nu_n)
    (hcsz1 : csz = 1#32) (hcsz_and : (csz &&& 65535#32).toNat = csz.toNat)
    (heid_sem :
      let side := eid.toNat / 2048
      let idx := eid.toNat % 2048
      (side = 0 ∨ side = 1) ∧ (side = 0 → idx < np) ∧ (side = 1 → idx < nn) ∧
      let w := scr0[if side = 0 then idx else m8NegOff + idx]?.getD 0#32
      (w &&& 0x80000000#32) = 0#32)
    (htmp_lt : ∀ k < csz.toNat, (tmp[k]?.getD 0#32).toNat < 2 * nv_n)
    (htmp_map :
      let side := eid.toNat / 2048
      let idx := eid.toNat % 2048
      let w := scr0[if side = 0 then idx else m8NegOff + idx]?.getD 0#32
      let except := if side = 0 then 2 * v_var else 2 * v_var + 1
      ∀ l ∈ defArenaClauseLits ar w.toNat,
        l = except ∨ ∃ k < csz.toNat,
          let kl := (tmp[k]?.getD 0#32).toNat
          2 * (exp[kl / 2]?.getD 0#32).toNat + kl % 2 = l)
    (hcls : FcClsOk mv_n nc_n al_n nu_n scr)
    (hsem : FcSemClsOk ar scr0 v_var np nn mv_n nv_n nc_n nu_n exp scr)
    (hag1 : ∀ idx, idx < 4224 + 47 * mv_n → scr1[idx]? = scr[idx]?)
    (hag1_ar : ∀ idx, 4224 + 47 * mv_n ≤ idx → idx < 4224 + 47 * mv_n + al_n →
      scr1[idx]? = scr[idx]?)
    (hcp1 : ∀ k < csz.toNat, scr1[4224 + 47 * mv_n + al_n + k]? = tmp[k]?) :
    FcSemClsOk ar scr0 v_var np nn mv_n nv_n (nc_n + 1) (nu_n + 1) exp
      ((((scr1.set p_of alen).set p_mt csz).set p_ax eid).set p_un nc) := by
  subst hp_of hp_mt hp_ax hp_un
  refine fc_copy_clause_sem_ok hmv_lo hnc_lt hnu_le (by omega) hlen1 hnc_eq hal_eq
    hcsz_and (by rw [ite_eq_left hcsz1]) heid_sem htmp_lt htmp_map hcls hsem hag1 hag1_ar hcp1
    (fun idx hix => List.getElem?_set_ne (by omega))
    (fun ui hui => by
      by_cases hu : ui < nu_n
      · rw [ite_eq_left hu, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        exact hag1 _ (by omega)
      · have heq : ui = nu_n := by omega
        subst heq; rw [ite_eq_right hu, List.getElem?_set_self (by simp [hlen1]; omega)])
    (fun idx hix => by
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)])

private theorem fc_copy_clause_sem_nonunit {ar tmp exp scr scr1 scr0 : List (BitVec 32)}
    {v_var np nn mv_n nv_n nc_n al_n nu_n p_of p_mt p_ax : Nat}
    {nc alen csz eid : BitVec 32}
    (hmv_lo : 256 ≤ mv_n) (hnc_lt : nc_n < 2 * mv_n) (hnu_le : nu_n ≤ nc_n)
    (hfit : 4224 + 47 * mv_n ≤ scr.length) (hlen1 : scr1.length = scr.length)
    (hnc_eq : nc.toNat = nc_n) (hal_eq : alen.toNat = al_n)
    (hp_of : p_of = 4224 + 29 * mv_n + nc_n) (hp_mt : p_mt = 4224 + 33 * mv_n + nc_n)
    (hp_ax : p_ax = 4224 + 37 * mv_n + nc_n)
    (hcsz_ne : csz ≠ 1#32) (hcsz_and : (csz &&& 65535#32).toNat = csz.toNat)
    (heid_sem :
      let side := eid.toNat / 2048
      let idx := eid.toNat % 2048
      (side = 0 ∨ side = 1) ∧ (side = 0 → idx < np) ∧ (side = 1 → idx < nn) ∧
      let w := scr0[if side = 0 then idx else m8NegOff + idx]?.getD 0#32
      (w &&& 0x80000000#32) = 0#32)
    (htmp_lt : ∀ k < csz.toNat, (tmp[k]?.getD 0#32).toNat < 2 * nv_n)
    (htmp_map :
      let side := eid.toNat / 2048
      let idx := eid.toNat % 2048
      let w := scr0[if side = 0 then idx else m8NegOff + idx]?.getD 0#32
      let except := if side = 0 then 2 * v_var else 2 * v_var + 1
      ∀ l ∈ defArenaClauseLits ar w.toNat,
        l = except ∨ ∃ k < csz.toNat,
          let kl := (tmp[k]?.getD 0#32).toNat
          2 * (exp[kl / 2]?.getD 0#32).toNat + kl % 2 = l)
    (hcls : FcClsOk mv_n nc_n al_n nu_n scr)
    (hsem : FcSemClsOk ar scr0 v_var np nn mv_n nv_n nc_n nu_n exp scr)
    (hag1 : ∀ idx, idx < 4224 + 47 * mv_n → scr1[idx]? = scr[idx]?)
    (hag1_ar : ∀ idx, 4224 + 47 * mv_n ≤ idx → idx < 4224 + 47 * mv_n + al_n →
      scr1[idx]? = scr[idx]?)
    (hcp1 : ∀ k < csz.toNat, scr1[4224 + 47 * mv_n + al_n + k]? = tmp[k]?) :
    FcSemClsOk ar scr0 v_var np nn mv_n nv_n (nc_n + 1) nu_n exp
      (((scr1.set p_of alen).set p_mt csz).set p_ax eid) := by
  subst hp_of hp_mt hp_ax
  refine fc_copy_clause_sem_ok hmv_lo hnc_lt hnu_le (by omega) hlen1 hnc_eq hal_eq
    hcsz_and (by rw [ite_eq_right hcsz_ne]) heid_sem htmp_lt htmp_map hcls hsem hag1 hag1_ar hcp1
    (fun _ _ => rfl)
    (fun ui hui => by
      rw [ite_eq_left hui, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega)]
      exact hag1 _ (by omega))
    (fun idx hix => by
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega)])

private abbrev fcCopyClauseFinishExpr (scrPtr : BitVec 64)
    (o_cl_off o_cl_meta o_cl_aux o_cl_units : BitVec 32)
    (nc alen n_units triv_unit eid csz : BitVec 32) (ab : Bool)
    (K506 : Cont [i32, i32, i32, i32, i32, Ty.bool]) (nv' : BitVec 32) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_cl_off, Arg.var nc, ())) fun p_18 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_18.fst, ())) fun p_19 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_19.fst, Arg.imm 4, ())) fun p_20 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_20.fst, ())) fun p_21 =>
  Expr.store (t := i32) (Arg.var alen) (Arg.var p_21.fst)
    (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_cl_meta, Arg.var nc, ())) fun p_22 =>
    Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_22.fst, ())) fun p_23 =>
    Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_23.fst, Arg.imm 4, ())) fun p_24 =>
    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_24.fst, ())) fun p_25 =>
    Expr.store (t := i32) (Arg.var csz) (Arg.var p_25.fst)
      (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_cl_aux, Arg.var nc, ())) fun p_26 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_26.fst, ())) fun p_27 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_27.fst, Arg.imm 4, ())) fun p_28 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_28.fst, ())) fun p_29 =>
      Expr.store (t := i32) (Arg.var eid) (Arg.var p_29.fst)
        (Expr.group (fun _ : Tup Cont [[i32]] =>
          Blocks.cons (fun pu : Tup Val [i32] =>
            Expr.let_ (Op.mk (OpCode.add i32) (Arg.var nc, Arg.imm 1, ())) fun p_30 =>
            Expr.let_ (Op.mk (OpCode.add i32) (Arg.var alen, Arg.var csz, ())) fun p_31 =>
            Expr.jump K506 (Arg.var nv', Arg.var p_30.fst, Arg.var p_31.fst, Arg.var pu.fst,
              Arg.var triv_unit, Arg.var ab, ())) Blocks.nil)
        fun Js_1 =>
        Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl) (Arg.var csz, Arg.imm 1, ()))
          fun p_30 =>
        Expr.jnz (Arg.var p_30.fst)
          (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_cl_units, Arg.var n_units, ()))
            fun p_31 =>
          Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_31.fst, ())) fun p_32 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_32.fst, Arg.imm 4, ())) fun p_33 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_33.fst, ())) fun p_34 =>
          Expr.store (t := i32) (Arg.var nc) (Arg.var p_34.fst)
            (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var n_units, Arg.imm 1, ())) fun p_35 =>
            Expr.jump Js_1.fst (Arg.var p_35.fst, ())))
          (Expr.jump Js_1.fst (Arg.var n_units, ())))))

private theorem fc_copy_clause_finish_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {K506 : Cont [i32, i32, i32, i32, i32, Ty.bool]} {nv' : BitVec 32}
    {tmpPtr scrPtr : BitVec 64} {ar tmp exp scr scr1 scr0 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m1 : Mem 64} {v_var np nn : Nat}
    {mv_s acap_s o_cl_off o_cl_meta o_cl_aux o_cl_units : BitVec 32}
    {nc alen n_units triv_unit eid csz : BitVec 32} {ab : Bool}
    (hmv_lo : 256 ≤ mv_s.toNat) (_hmv_hi : mv_s.toNat ≤ 8192)
    (hcap : 4224 + 47 * mv_s.toNat + acap_s.toNat ≤ scr.length)
    (hscr_lt : scr.length < 2 ^ 30) (hlen1 : scr1.length = scr.length)
    (hnc_lt : nc.toNat < 2 * mv_s.toNat) (hnu_le : n_units.toNat ≤ nc.toNat)
    (hal_add : alen.toNat + csz.toNat ≤ acap_s.toNat)
    (hnc1 : (nc + 1#32).toNat = nc.toNat + 1)
    (hal1 : (alen + csz).toNat = alen.toNat + csz.toNat)
    (hnu1 : (n_units + 1#32).toNat = n_units.toNat + 1)
    (ha_of : (o_cl_off + nc).toNat = 4224 + 29 * mv_s.toNat + nc.toNat)
    (ha_mt : (o_cl_meta + nc).toNat = 4224 + 33 * mv_s.toNat + nc.toNat)
    (ha_ax : (o_cl_aux + nc).toNat = 4224 + 37 * mv_s.toNat + nc.toNat)
    (ha_un : (o_cl_units + n_units).toNat = 4224 + 41 * mv_s.toNat + n_units.toNat)
    (hi_of : (BitVec.setWidth 64 (o_cl_off + nc) * 4#64).toNat / 4 =
      4224 + 29 * mv_s.toNat + nc.toNat)
    (hi_mt : (BitVec.setWidth 64 (o_cl_meta + nc) * 4#64).toNat / 4 =
      4224 + 33 * mv_s.toNat + nc.toNat)
    (hi_ax : (BitVec.setWidth 64 (o_cl_aux + nc) * 4#64).toNat / 4 =
      4224 + 37 * mv_s.toNat + nc.toNat)
    (hi_un : (BitVec.setWidth 64 (o_cl_units + n_units) * 4#64).toNat / 4 =
      4224 + 41 * mv_s.toNat + n_units.toNat)
    (hcsz_and : (csz &&& 65535#32).toNat = csz.toNat)
    (hcsz_lrn : (csz &&& 1073741824#32) = 0#32)
    (heid : eid.toNat < 4096 ∧ (eid &&& 2047#32).toNat < 2001)
    (heid_sem :
      let side := eid.toNat / 2048
      let idx := eid.toNat % 2048
      (side = 0 ∨ side = 1) ∧ (side = 0 → idx < np) ∧ (side = 1 → idx < nn) ∧
      let w := scr0[if side = 0 then idx else m8NegOff + idx]?.getD 0#32
      (w &&& 0x80000000#32) = 0#32)
    (htmp_lt : ∀ k < csz.toNat, (tmp[k]?.getD 0#32).toNat < 2 * nv'.toNat)
    (htmp_map :
      let side := eid.toNat / 2048
      let idx := eid.toNat % 2048
      let w := scr0[if side = 0 then idx else m8NegOff + idx]?.getD 0#32
      let except := if side = 0 then 2 * v_var else 2 * v_var + 1
      ∀ l ∈ defArenaClauseLits ar w.toNat,
        l = except ∨ ∃ k < csz.toNat,
          let kl := (tmp[k]?.getD 0#32).toNat
          2 * (exp[kl / 2]?.getD 0#32).toNat + kl % 2 = l)
    (hcls : FcClsOk mv_s.toNat nc.toNat alen.toNat n_units.toNat scr)
    (hsem : FcSemClsOk ar scr0 v_var np nn mv_s.toNat nv'.toNat nc.toNat n_units.toNat exp scr)
    (hag1 : ∀ idx, idx < 4224 + 47 * mv_s.toNat → scr1[idx]? = scr[idx]?)
    (hag1_ar : ∀ idx, 4224 + 47 * mv_s.toNat ≤ idx → idx < 4224 + 47 * mv_s.toNat + alen.toNat →
      scr1[idx]? = scr[idx]?)
    (hcp1 : ∀ k < csz.toNat, scr1[4224 + 47 * mv_s.toNat + alen.toNat + k]? = tmp[k]?)
    (hm1 : (array (t := i32) tmpPtr tmp ⋆ array (t := i32) scrPtr scr1 ⋆ R) m1)
    (hK : ∀ (scr' : List (BitVec 32)) (pu : BitVec 32) (m' : Mem 64),
      scr'.length = scr.length →
      (∀ idx, idx < 4224 + 29 * mv_s.toNat → scr'[idx]? = scr[idx]?) →
      FcClsOk mv_s.toNat (nc + 1#32).toNat (alen + csz).toNat pu.toNat scr' →
      FcSemClsOk ar scr0 v_var np nn mv_s.toNat nv'.toNat (nc + 1#32).toNat pu.toNat exp scr' →
      pu.toNat = (if csz = 1#32 then n_units.toNat + 1 else n_units.toNat) →
      (array (t := i32) tmpPtr tmp ⋆ array (t := i32) scrPtr scr' ⋆ R) m' →
      K506 (nv', nc + 1#32, alen + csz, pu, triv_unit, ab, ()) m') :
    wp Γ Q X (fcCopyClauseFinishExpr scrPtr o_cl_off o_cl_meta o_cl_aux o_cl_units
      nc alen n_units triv_unit eid csz ab K506 nv') m1 := by
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i32])
        (fun pu m2 => ∃ scr2 : List (BitVec 32),
          scr2.length = scr.length ∧
          (∀ idx, idx < 4224 + 29 * mv_s.toNat → scr2[idx]? = scr[idx]?) ∧
          FcClsOk mv_s.toNat (nc + 1#32).toNat (alen + csz).toNat pu.fst.toNat scr2 ∧
          FcSemClsOk ar scr0 v_var np nn mv_s.toNat nv'.toNat
            (nc + 1#32).toNat pu.fst.toNat exp scr2 ∧
          pu.fst.toNat = (if csz = 1#32 then n_units.toNat + 1 else n_units.toNat) ∧
          (array (t := i32) tmpPtr tmp ⋆ array (t := i32) scrPtr scr2 ⋆ R) m2)
        (fun _ pu m2 ⟨scr2, hl2, hag2, hcls2, hsem2, hpu2, hm2⟩ => by
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            ftactic => exact hK scr2 pu.fst m2 hl2 hag2 hcls2 hsem2 hpu2 hm2)
        (fun _ hJ1 => by
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hcsz1 : csz = 1#32 := by assumption
                refine ⟨_, ?_, ?_, ?_, ?_, ?_, by simp only [sep_assoc]; assumption⟩
                · omega
                · intro idx hix; subst_vars
                  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                    List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                  exact hag1 idx (by omega)
                · subst_vars
                  exact fc_copy_clause_cls_ok hnc_lt
                    (by change (n_units + 1#32).toNat ≤ nc.toNat + 1; rw [hnu1]; omega) hlen1
                    (by omega) hnc1 hal1 hcsz_and hcsz_lrn heid (Or.inr ⟨_, hcls⟩) hag1
                    fun idx hix => by
                      rw [List.getElem?_set_ne (by omega), ha_of, ha_mt, ha_ax]
                · subst_vars
                  change FcSemClsOk ar scr0 v_var np nn mv_s.toNat nv'.toNat
                    (nc + 1#32).toNat (n_units + 1#32).toNat exp _
                  rw [hnc1, hnu1]
                  exact fc_copy_clause_sem_unit hmv_lo hnc_lt hnu_le (by omega) hlen1 rfl rfl
                    ha_of ha_mt ha_ax ha_un hcsz1 hcsz_and heid_sem htmp_lt htmp_map
                    hcls hsem hag1 hag1_ar hcp1
                · rw [ite_eq_left hcsz1]; exact hnu1
            · ftactic =>
                have hcsz_ne : csz ≠ 1#32 := by assumption
                refine ⟨_, ?_, ?_, ?_, ?_, ?_, by simp only [sep_assoc]; assumption⟩
                · omega
                · intro idx hix; subst_vars
                  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                    List.getElem?_set_ne (by omega)]
                  exact hag1 idx (by omega)
                · subst_vars
                  exact fc_copy_clause_cls_ok hnc_lt (by omega) hlen1 (by omega)
                    hnc1 hal1 hcsz_and hcsz_lrn heid (Or.inl hcls) hag1
                    (fun _ _ => by rw [ha_of, ha_mt, ha_ax])
                · subst_vars; rw [hnc1]
                  exact fc_copy_clause_sem_nonunit hmv_lo hnc_lt hnu_le (by omega) hlen1 rfl
                    rfl ha_of ha_mt ha_ax hcsz_ne hcsz_and heid_sem htmp_lt htmp_map
                    hcls hsem hag1 hag1_ar hcp1
                · rw [ite_eq_right hcsz_ne])

private theorem fc_copy_clause_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {K506 : Cont [i32, i32, i32, i32, i32, Ty.bool]} {nv' : BitVec 32}
    {tmpPtr scrPtr : BitVec 64} {ar tmp exp scr scr0 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {v_var np nn : Nat}
    {mv_s acap_s o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena : BitVec 32}
    {nc alen n_units triv_unit eid csz : BitVec 32} {ab : Bool}
    (hmv_lo : 256 ≤ mv_s.toNat) (hmv_hi : mv_s.toNat ≤ 8192)
    (hcap : 4224 + 47 * mv_s.toNat + acap_s.toNat ≤ scr.length)
    (hscr_lt : scr.length < 2 ^ 30)
    (hoff_off : o_cl_off = 4224#32 + 29#32 * mv_s)
    (hoff_meta : o_cl_meta = 4224#32 + 33#32 * mv_s)
    (hoff_aux : o_cl_aux = 4224#32 + 37#32 * mv_s)
    (hoff_units : o_cl_units = 4224#32 + 41#32 * mv_s)
    (hoff_ar : o_arena = 4224#32 + 47#32 * mv_s)
    (hcsz_pos : 1 ≤ csz.toNat) (hcsz_tmp : csz.toNat ≤ tmp.length) (hcsz_16 : csz.toNat ≤ 65535)
    (hnc_lt : nc.toNat < 2 * mv_s.toNat) (hnu_le : n_units.toNat ≤ nc.toNat)
    (hal_add : alen.toNat + csz.toNat ≤ acap_s.toNat)
    (heid : eid.toNat < 4096 ∧ (eid &&& 2047#32).toNat < 2001)
    (heid_sem :
      let side := eid.toNat / 2048
      let idx := eid.toNat % 2048
      (side = 0 ∨ side = 1) ∧ (side = 0 → idx < np) ∧ (side = 1 → idx < nn) ∧
      let w := scr0[if side = 0 then idx else m8NegOff + idx]?.getD 0#32
      (w &&& 0x80000000#32) = 0#32)
    (htmp_lt : ∀ k < csz.toNat, (tmp[k]?.getD 0#32).toNat < 2 * nv'.toNat)
    (htmp_map :
      let side := eid.toNat / 2048
      let idx := eid.toNat % 2048
      let w := scr0[if side = 0 then idx else m8NegOff + idx]?.getD 0#32
      let except := if side = 0 then 2 * v_var else 2 * v_var + 1
      ∀ l ∈ defArenaClauseLits ar w.toNat,
        l = except ∨ ∃ k < csz.toNat,
          let kl := (tmp[k]?.getD 0#32).toNat
          2 * (exp[kl / 2]?.getD 0#32).toNat + kl % 2 = l)
    (hcls : FcClsOk mv_s.toNat nc.toNat alen.toNat n_units.toNat scr)
    (hsem : FcSemClsOk ar scr0 v_var np nn mv_s.toNat nv'.toNat nc.toNat n_units.toNat exp scr)
    (hm : (array (t := i32) tmpPtr tmp ⋆ array (t := i32) scrPtr scr ⋆ R) m)
    (hK : ∀ (scr' : List (BitVec 32)) (pu : BitVec 32) (m' : Mem 64),
      scr'.length = scr.length →
      (∀ idx, idx < 4224 + 29 * mv_s.toNat → scr'[idx]? = scr[idx]?) →
      FcClsOk mv_s.toNat (nc + 1#32).toNat (alen + csz).toNat pu.toNat scr' →
      FcSemClsOk ar scr0 v_var np nn mv_s.toNat nv'.toNat (nc + 1#32).toNat pu.toNat exp scr' →
      pu.toNat = (if csz = 1#32 then n_units.toNat + 1 else n_units.toNat) →
      (array (t := i32) tmpPtr tmp ⋆ array (t := i32) scrPtr scr' ⋆ R) m' →
      K506 (nv', nc + 1#32, alen + csz, pu, triv_unit, ab, ()) m') :
    wp Γ Q X (fcCopyClauseExpr tmpPtr scrPtr o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena
      nc alen n_units triv_unit eid csz ab K506 nv') m := by
  have h29 : o_cl_off.toNat = 4224 + 29 * mv_s.toNat := by
    rw [hoff_off]; exact fc_off_mul hmv_hi (by decide)
  have h33 : o_cl_meta.toNat = 4224 + 33 * mv_s.toNat := by
    rw [hoff_meta]; exact fc_off_mul hmv_hi (by decide)
  have h37 : o_cl_aux.toNat = 4224 + 37 * mv_s.toNat := by
    rw [hoff_aux]; exact fc_off_mul hmv_hi (by decide)
  have h41 : o_cl_units.toNat = 4224 + 41 * mv_s.toNat := by
    rw [hoff_units]; exact fc_off_mul hmv_hi (by decide)
  have h47 : o_arena.toNat = 4224 + 47 * mv_s.toNat := by
    rw [hoff_ar]; exact fc_off_mul hmv_hi (by decide)
  clear hoff_off hoff_meta hoff_aux hoff_units hoff_ar
  have hnc1 : (nc + 1#32).toNat = nc.toNat + 1 := fc_add1_toNat hnc_lt (by omega)
  have hal1 : (alen + csz).toNat = alen.toNat + csz.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hnu1 : (n_units + 1#32).toNat = n_units.toNat + 1 :=
    fc_add1_toNat (lim := 2 ^ 30) (by omega) (by decide)
  have ha_of : (o_cl_off + nc).toNat = 4224 + 29 * mv_s.toNat + nc.toNat := by
    rw [BitVec.toNat_add, h29, Nat.mod_eq_of_lt (by omega)]
  have ha_mt : (o_cl_meta + nc).toNat = 4224 + 33 * mv_s.toNat + nc.toNat := by
    rw [BitVec.toNat_add, h33, Nat.mod_eq_of_lt (by omega)]
  have ha_ax : (o_cl_aux + nc).toNat = 4224 + 37 * mv_s.toNat + nc.toNat := by
    rw [BitVec.toNat_add, h37, Nat.mod_eq_of_lt (by omega)]
  have ha_un : (o_cl_units + n_units).toNat = 4224 + 41 * mv_s.toNat + n_units.toNat := by
    rw [BitVec.toNat_add, h41, Nat.mod_eq_of_lt (by omega)]
  have hi_of : (BitVec.setWidth 64 (o_cl_off + nc) * 4#64).toNat / 4 =
      4224 + 29 * mv_s.toNat + nc.toNat := by rw [fc_idx32_div4 _ (by omega), ha_of]
  have hi_mt : (BitVec.setWidth 64 (o_cl_meta + nc) * 4#64).toNat / 4 =
      4224 + 33 * mv_s.toNat + nc.toNat := by rw [fc_idx32_div4 _ (by omega), ha_mt]
  have hi_ax : (BitVec.setWidth 64 (o_cl_aux + nc) * 4#64).toNat / 4 =
      4224 + 37 * mv_s.toNat + nc.toNat := by rw [fc_idx32_div4 _ (by omega), ha_ax]
  have hi_un : (BitVec.setWidth 64 (o_cl_units + n_units) * 4#64).toNat / 4 =
      4224 + 41 * mv_s.toNat + n_units.toNat := by rw [fc_idx32_div4 _ (by omega), ha_un]
  have hcsz_and : (csz &&& 65535#32).toNat = csz.toNat := by
    rw [BitVec.toNat_and, show (65535#32 : BitVec 32).toNat = 2 ^ 16 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have hcsz_lrn : (csz &&& 1073741824#32) = 0#32 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and,
      show (0#32 : BitVec 32).toNat = 0 from rfl,
      show (1073741824#32 : BitVec 32).toNat = 2 ^ 30 from rfl]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hk : 30 = k
    · subst hk; simp [Nat.testBit_lt_two_pow (by omega : csz.toNat < 2 ^ 30)]
    · simp [hk]
  refine wp_loop_inv
    (Inv := fun (p : Tup Val [i32]) m1 => ∃ scr1 : List (BitVec 32),
      p.1.toNat ≤ csz.toNat ∧ scr1.length = scr.length ∧
      (∀ idx, idx < 4224 + 47 * mv_s.toNat → scr1[idx]? = scr[idx]?) ∧
      (∀ idx, 4224 + 47 * mv_s.toNat ≤ idx → idx < 4224 + 47 * mv_s.toNat + alen.toNat →
        scr1[idx]? = scr[idx]?) ∧
      (∀ k < p.1.toNat, scr1[4224 + 47 * mv_s.toNat + alen.toNat + k]? = tmp[k]?) ∧
      (array (t := i32) tmpPtr tmp ⋆ array (t := i32) scrPtr scr1 ⋆ R) m1)
    (μ := fun (p : Tup Val [i32]) _ => csz.toNat - p.1.toNat) ?_ ?_
  · intro J hJ
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨scr, Nat.zero_le _, rfl, fun _ _ => rfl, fun _ _ _ => rfl,
        fun _ hk => absurd hk (Nat.not_lt_zero _), hm⟩
  · intro J p m1 ⟨scr1, hp_le, hlen1, hag1, hag1_ar, hcp1, hm1⟩ hcont
    rw [Blocks.get_here]
    have ha_ar : (o_arena + alen + p.fst).toNat =
        4224 + 47 * mv_s.toNat + alen.toNat + p.fst.toNat := by
      have ha0 : (o_arena + alen).toNat = 4224 + 47 * mv_s.toNat + alen.toNat := by
        rw [BitVec.toNat_add, h47, Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.toNat_add, ha0, Nat.mod_eq_of_lt (by omega)]
    have hi_ar : (BitVec.setWidth 64 (o_arena + alen + p.fst) * 4#64).toNat / 4 =
        4224 + 47 * mv_s.toNat + alen.toNat + p.fst.toNat := by
      rw [fc_idx32_div4 _ (by omega), ha_ar]
    have hi_p : (BitVec.setWidth 64 p.fst * 4#64).toNat / 4 = p.fst.toNat :=
      fc_idx32_div4 p.fst (by omega)
    sym =>
      fstep; fstep
      · ftactic =>
          have hp_lt : p.fst.toNat < csz.toNat := by assumption
          have hp1 : (p.fst + 1#32).toNat = p.fst.toNat + 1 := fc_add1_toNat hp_lt (by omega)
          sym =>
            fsteps_nogrp
            · ftactic =>
                change csz.toNat - (p.fst + 1#32).toNat < csz.toNat - p.fst.toNat
                rw [hp1]; omega
            · ftactic =>
                refine ⟨_, ?_, ?_, ?_, ?_, ?_, by simp only [sep_assoc]; assumption⟩
                · change (p.fst + 1#32).toNat ≤ csz.toNat; rw [hp1]; omega
                · omega
                · intro idx hix; subst_vars
                  rw [List.getElem?_set_ne (by omega), hag1 idx hix]
                · intro idx h1 h2; subst_vars
                  rw [List.getElem?_set_ne (by omega), hag1_ar idx h1 h2]
                · intro k hk; subst_vars
                  change k < (p.fst + 1#32).toNat at hk; rw [hp1] at hk
                  by_cases hkp : k < p.fst.toNat
                  · rw [List.getElem?_set_ne (by omega), hcp1 k hkp]
                  · have heq : k = p.fst.toNat := by omega
                    subst heq
                    rw [← ha_ar, List.getElem?_set_self (by omega),
                      List.getElem?_eq_getElem (by omega)]
      · ftactic =>
          have hpeq : p.fst.toNat = csz.toNat := by omega
          rw [hpeq] at hcp1
          exact fc_copy_clause_finish_wp hmv_lo hmv_hi hcap hscr_lt hlen1
            hnc_lt hnu_le hal_add hnc1 hal1 hnu1 ha_of ha_mt ha_ax ha_un
            hi_of hi_mt hi_ax hi_un hcsz_and hcsz_lrn heid heid_sem
            htmp_lt htmp_map hcls hsem hag1 hag1_ar hcp1 hm1 hK

private theorem fc_scan_lit_map {exp2 : List (BitVec 32)} {j : Nat} {kl ldv ldv' : BitVec 32}
    (hkl : kl.toNat = 2 * j + ldv.toNat % 2)
    (hj_exp : (exp2[j]?.getD 0#32).toNat = (ldv >>> 1#32).toNat)
    (heq : ldv = ldv') :
    2 * (exp2[kl.toNat / 2]?.getD 0#32).toNat + kl.toNat % 2 = ldv'.toNat := by
  subst heq
  have hd : kl.toNat / 2 = j := by omega
  have hm : kl.toNat % 2 = ldv.toNat % 2 := by omega
  have hs : (ldv >>> 1#32).toNat = ldv.toNat / 2 := by grind
  rw [hd, hm, hj_exp, hs]; omega

private theorem fc_scan_large_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {Js_713 : Cont [i32, Ty.bool, i32, i32]}
    {hp : BitVec 64} {h : FullHdr}
    {tmp ar exp tmk : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {mv_s max_csz nv lit_cur w lsz : BitVec 32} {abort_in : Bool}
    (hb : DefHdrBounds h)
    (htmp : tmp.length = h.max_vars.toNat) (har : ar.length = h.arena_cap.toNat)
    (hexp : exp.length = 2 * h.max_vars.toNat) (htmk : tmk.length = 2 * h.max_vars.toNat)
    (hmv_hi : mv_s.toNat ≤ 8192)
    (hmax_csz : max_csz.toNat ≤ h.max_vars.toNat ∧ max_csz.toNat ≤ 65535)
    (hnv_le : nv.toNat ≤ mv_s.toNat) (hnv_cv : nv.toNat ≤ 2 * h.cur_vars.toNat)
    (htreg : FcTmkReg nv.toNat h.cur_vars.toNat exp tmk)
    (hcl : GateClauseOk ar h.cur_vars.toNat w.toNat)
    (hlsz : lsz.toNat = (ar[w.toNat + 2]?.getD 0#32).toNat)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.wsort exp ⋆ array (t := i32) h.tarjan_mark tmk ⋆ R) m)
    (hK : ∀ (nv' : BitVec 32) (ab' : Bool) (csz' j' : BitVec 32)
      (tmp' exp' tmk' : List (BitVec 32)) (m' : Mem 64),
      tmp'.length = h.max_vars.toNat → exp'.length = 2 * h.max_vars.toNat →
      tmk'.length = 2 * h.max_vars.toNat →
      nv.toNat ≤ nv'.toNat →
      nv'.toNat ≤ mv_s.toNat → nv'.toNat ≤ 2 * h.cur_vars.toNat →
      csz'.toNat ≤ max_csz.toNat →
      (∀ k < nv.toNat, exp'[k]? = exp[k]?) →
      FcTmkReg nv'.toNat h.cur_vars.toNat exp' tmk' →
      (ab' = false →
        (∀ k < csz'.toNat, (tmp'[k]?.getD 0#32).toNat < 2 * nv'.toNat) ∧
        ∀ l ∈ defArenaClauseLits ar w.toNat,
          l = lit_cur.toNat ∨ ∃ k < csz'.toNat,
            let kl := (tmp'[k]?.getD 0#32).toNat
            2 * (exp'[kl / 2]?.getD 0#32).toNat + kl % 2 = l) →
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.wsort exp' ⋆ array (t := i32) h.tarjan_mark tmk' ⋆ R) m' →
      Js_713 (nv', ab', csz', j', ()) m') :
    wp Γ Q X (fcScanLargeExpr hp h.tmp_lits h.arena h.wsort h.tarjan_mark
      mv_s max_csz nv lit_cur w lsz abort_in Js_713) m := by
  have hcur_le := hb.cur_vars_le
  have hmv_lt := hb.max_vars_lt
  have har_lt := hb.arena_cap_lt
  have hdb : Ref.dimacsBound = 2 ^ 28 := rfl
  have hfit_cl : w.toNat + 3 + lsz.toNat ≤ ar.length := by rw [hlsz]; exact hcl.1
  refine wp_loop_inv
    (Inv := fun (pl : Tup Val [i32, i32, i32]) m1 => ∃ tmp1 exp1 tmk1 : List (BitVec 32),
      pl.snd.snd.fst.toNat ≤ lsz.toNat ∧
      nv.toNat ≤ pl.fst.toNat ∧
      pl.fst.toNat ≤ mv_s.toNat ∧ pl.fst.toNat ≤ 2 * h.cur_vars.toNat ∧
      pl.snd.fst.toNat ≤ max_csz.toNat ∧
      tmp1.length = h.max_vars.toNat ∧ exp1.length = 2 * h.max_vars.toNat ∧
      tmk1.length = 2 * h.max_vars.toNat ∧
      (∀ k < nv.toNat, exp1[k]? = exp[k]?) ∧
      FcTmkReg pl.fst.toNat h.cur_vars.toNat exp1 tmk1 ∧
      (∀ k < pl.snd.fst.toNat, (tmp1[k]?.getD 0#32).toNat < 2 * pl.fst.toNat) ∧
      (∀ idx < pl.snd.snd.fst.toNat,
        let l := (ar[w.toNat + 3 + idx]?.getD 0#32).toNat
        l = lit_cur.toNat ∨ ∃ k < pl.snd.fst.toNat,
          let kl := (tmp1[k]?.getD 0#32).toNat
          2 * (exp1[kl / 2]?.getD 0#32).toNat + kl % 2 = l) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp1 ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.wsort exp1 ⋆ array (t := i32) h.tarjan_mark tmk1 ⋆ R) m1)
    (μ := fun (pl : Tup Val [i32, i32, i32]) _ => lsz.toNat - pl.snd.snd.fst.toNat) ?_ ?_
  · intro J hJ
    sym =>
      fsteps_nogrp
      ftactic =>
        exact ⟨tmp, exp, tmk, Nat.zero_le _, Nat.le_refl _, hnv_le, hnv_cv, Nat.zero_le _,
          htmp, hexp, htmk, fun _ _ => rfl, htreg,
          fun _ hk => absurd hk (Nat.not_lt_zero _),
          fun _ hk => absurd hk (Nat.not_lt_zero _), hm⟩
  · intro J pl m1 ⟨tmp1, exp1, tmk1, hm_le, hnv1_ge, hnv1_le, hnv1_cv, hcsz1_le,
        htp1, hex1, htm1, hexp1_pr, hreg1, htl1, hmp1, hm1⟩ hcont
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hm_lt : pl.snd.snd.fst.toNat < lsz.toNat := by assumption
          have hm1_inc : (pl.snd.snd.fst + 1#32).toNat = pl.snd.snd.fst.toNat + 1 :=
            fc_add1_toNat hm_lt (by omega)
          have ha_ar : (BitVec.setWidth 64 w + 3#64 + BitVec.setWidth 64 pl.snd.snd.fst).toNat =
              w.toNat + 3 + pl.snd.snd.fst.toNat := by grind
          have hi_ar : ((BitVec.setWidth 64 w + 3#64 + BitVec.setWidth 64 pl.snd.snd.fst) *
              4#64).toNat / 4 = w.toNat + 3 + pl.snd.snd.fst.toNat := by grind
          have hl_ar : w.toNat + 3 + pl.snd.snd.fst.toNat < ar.length := by omega
          let ar_idx := ((BitVec.setWidth 64 w + 3#64 + BitVec.setWidth 64 pl.snd.snd.fst) *
            4#64).toNat / 4
          have hlit_eq : ar[ar_idx]'(by dsimp only [ar_idx]; omega) =
              ar[w.toNat + 3 + pl.snd.snd.fst.toNat] := by
            congr 1
          have hl_lit : (ar[ar_idx]'(by dsimp only [ar_idx]; omega)).toNat <
              2 * h.cur_vars.toNat := by
            rw [hlit_eq]
            have hc := hcl.2 pl.snd.snd.fst.toNat (by rw [← hlsz]; exact hm_lt)
            rw [List.getElem?_eq_getElem hl_ar, Option.getD_some] at hc; exact hc
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (ts := [i32, Ty.bool, i32])
                (fun p8 m2 => ∃ tmp2 exp2 tmk2 : List (BitVec 32),
                  nv.toNat ≤ p8.fst.toNat ∧
                  p8.fst.toNat ≤ mv_s.toNat ∧ p8.fst.toNat ≤ 2 * h.cur_vars.toNat ∧
                  p8.snd.snd.fst.toNat ≤ max_csz.toNat ∧
                  tmp2.length = h.max_vars.toNat ∧ exp2.length = 2 * h.max_vars.toNat ∧
                  tmk2.length = 2 * h.max_vars.toNat ∧
                  (∀ k < nv.toNat, exp2[k]? = exp[k]?) ∧
                  FcTmkReg p8.fst.toNat h.cur_vars.toNat exp2 tmk2 ∧
                  (∀ k < p8.snd.snd.fst.toNat, (tmp2[k]?.getD 0#32).toNat < 2 * p8.fst.toNat) ∧
                  (∀ idx < pl.snd.snd.fst.toNat + 1,
                    let l := (ar[w.toNat + 3 + idx]?.getD 0#32).toNat
                    l = lit_cur.toNat ∨ ∃ k < p8.snd.snd.fst.toNat,
                      let kl := (tmp2[k]?.getD 0#32).toNat
                      2 * (exp2[kl / 2]?.getD 0#32).toNat + kl % 2 = l) ∧
                  (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp2 ⋆ array (t := i32) h.arena ar ⋆
                    array (t := i32) h.wsort exp2 ⋆ array (t := i32) h.tarjan_mark tmk2 ⋆ R) m2)
                (fun _ p8 m2 ⟨tmp2, exp2, tmk2, hnv2_ge, ha, hb2, hc,
                    htp2, hex2, htm2, hexp2_pr, hr2, htl2, hmp2, hm2⟩ => by
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        change lsz.toNat - (pl.snd.snd.fst + 1#32).toNat <
                          lsz.toNat - pl.snd.snd.fst.toNat
                        rw [hm1_inc]; omega
                    · ftactic =>
                        refine ⟨tmp2, exp2, tmk2, ?_, hnv2_ge, ha, hb2, hc,
                          htp2, hex2, htm2, hexp2_pr, hr2, htl2, ?_, hm2⟩
                        · change (pl.snd.snd.fst + 1#32).toNat ≤ lsz.toNat; rw [hm1_inc]; omega
                        · intro idx hidx
                          change idx < (pl.snd.snd.fst + 1#32).toNat at hidx
                          rw [hm1_inc] at hidx; exact hmp2 idx hidx)
                (fun _ hJ1 => by
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hlv_lt : ((ar[ar_idx]'(by dsimp only [ar_idx]; omega)) >>>
                            1#32).toNat < h.cur_vars.toNat := by grind
                        have hi_c : (BitVec.setWidth 64 pl.snd.fst *
                            4#64).toNat / 4 = pl.snd.fst.toNat :=
                          fc_idx32_div4 pl.snd.fst (by omega)
                        have hi_lv : (BitVec.setWidth 64
                            ((ar[ar_idx]'(by dsimp only [ar_idx]; omega)) >>>
                              1#32) * 4#64).toNat / 4 =
                            ((ar[ar_idx]'(by dsimp only [ar_idx]; omega)) >>>
                              1#32).toNat :=
                          fc_idx32_div4 _ (by omega)
                        refine wp_join_group (ts := [i32, Ty.bool])
                          (fun p20 m2 => ∃ exp2 tmk2 : List (BitVec 32),
                            pl.fst.toNat ≤ p20.fst.toNat ∧
                            p20.fst.toNat ≤ mv_s.toNat ∧
                            p20.fst.toNat ≤ 2 * h.cur_vars.toNat ∧
                            exp2.length = 2 * h.max_vars.toNat ∧
                            tmk2.length = 2 * h.max_vars.toNat ∧
                            (∀ k < pl.fst.toNat, exp2[k]? = exp1[k]?) ∧
                            tmk2[((ar[ar_idx]'(by dsimp only [ar_idx]; omega)) >>>
                              1#32).toNat]?.getD 0#32 ≠ 0#32 ∧
                            FcTmkReg p20.fst.toNat h.cur_vars.toNat exp2 tmk2 ∧
                            (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp1 ⋆
                              array (t := i32) h.arena ar ⋆
                              array (t := i32) h.wsort exp2 ⋆
                              array (t := i32) h.tarjan_mark tmk2 ⋆ R) m2)
                          (fun _ p20 m2 ⟨exp2, tmk2, hnv21, ha, hb2, hex2, htm2,
                              hexp21, htnz, hr2, hm2⟩ => by
                            rw [Blocks.get_here]
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  exact hK p20.fst true pl.snd.fst pl.snd.snd.fst
                                    tmp1 exp2 tmk2 m2 htp1 hex2 htm2 (by omega) ha hb2 hcsz1_le
                                    (fun k hk => by rw [hexp21 k (by omega), hexp1_pr k hk])
                                    hr2 (fun h => by cases h) hm2
                              · ftactic =>
                                  have hcsz_lt : pl.snd.fst.toNat < max_csz.toNat := by
                                    omega
                                  have hcsz1_inc : (pl.snd.fst + 1#32).toNat =
                                      pl.snd.fst.toNat + 1 :=
                                    fc_add1_toNat hcsz_lt (by omega)
                                  obtain ⟨j, hj_lt, hj_exp, hj_tmk⟩ := hr2.2.2 _ hlv_lt htnz
                                  have hlv_tmk : ((ar[ar_idx]'(by dsimp only [ar_idx]; omega)) >>>
                                      1#32).toNat < tmk2.length := by omega
                                  rw [List.getElem?_eq_getElem hlv_tmk, Option.getD_some] at hj_tmk
                                  obtain ⟨hkl_eq, hkl_lt⟩ := fc_loc_lit_toNat
                                    (l := ar[ar_idx]'(by dsimp only [ar_idx]; omega))
                                    hj_tmk hj_lt (by omega)
                                  refine ⟨_, exp2, tmk2, by omega, ha, hb2, ?_, ?_, hex2, htm2,
                                    fun k hk => by rw [hexp21 k (by omega), hexp1_pr k hk],
                                    hr2, ?_, ?_, by simp only [sep_assoc]; assumption⟩
                                  · change (pl.snd.fst + 1#32).toNat ≤ max_csz.toNat
                                    rw [hcsz1_inc]; omega
                                  · omega
                                  · intro k hk; subst_vars
                                    change k < (pl.snd.fst + 1#32).toNat at hk
                                    rw [hcsz1_inc] at hk
                                    by_cases hkc : k < pl.snd.fst.toNat
                                    · rw [List.getElem?_set_ne (by omega)]
                                      exact Nat.lt_of_lt_of_le (htl1 k hkc) (by omega)
                                    · have heq : k = pl.snd.fst.toNat := by omega
                                      subst heq
                                      rw [List.getElem?_set_self (by omega), Option.getD_some]
                                      exact hkl_lt
                                  · intro idx hidx; subst_vars
                                    by_cases hcur : idx < pl.snd.snd.fst.toNat
                                    · rcases hmp1 idx hcur with heq | ⟨k, hk, hval⟩
                                      · exact Or.inl heq
                                      · refine Or.inr ⟨k, ?_, ?_⟩
                                        · change k < (pl.snd.fst + 1#32).toNat
                                          rw [hcsz1_inc]; omega
                                        · rw [List.getElem?_set_ne (by omega)]
                                          have hkl1 := htl1 k hk
                                          dsimp only at hval ⊢
                                          rw [hexp21 _ (by omega)]; exact hval
                                    · have heq : idx = pl.snd.snd.fst.toNat := by omega
                                      subst heq
                                      refine Or.inr ⟨pl.snd.fst.toNat, ?_, ?_⟩
                                      · change pl.snd.fst.toNat < (pl.snd.fst + 1#32).toNat
                                        rw [hcsz1_inc]; omega
                                      · rw [List.getElem?_set_self (by omega), Option.getD_some,
                                          List.getElem?_eq_getElem hl_ar, Option.getD_some]
                                        exact fc_scan_lit_map hkl_eq hj_exp hlit_eq)
                          (fun _ hJ3 => by
                            have hm1_r : (Eq (h.At hp) ⋆ array (t := i32) h.wsort exp1 ⋆
                                array (t := i32) h.tarjan_mark tmk1 ⋆
                                (array (t := i32) h.tmp_lits tmp1 ⋆
                                  array (t := i32) h.arena ar ⋆ R)) m1 := by framecalc
                            refine fc_tmk_reg_wp hb hex1 htm1 hmv_hi hnv1_le hnv1_cv
                              (by dsimp only; exact hlv_lt) hreg1 hm1_r ?_ ?_
                            · sym =>
                                fsteps_nogrp
                                ftactic =>
                                  exact hK pl.fst true pl.snd.fst pl.snd.snd.fst
                                    tmp1 exp1 tmk1 m1 htp1 hex1 htm1 hnv1_ge hnv1_le hnv1_cv
                                    hcsz1_le hexp1_pr hreg1 (fun h => by cases h) hm1
                            · intro nv' exp2 tmk2 m2 hex2 htm2 hnv21 ha hb2 hexp21 htnz hr2 hm2
                              exact hJ3 (nv', abort_in, ()) m2
                                ⟨exp2, tmk2, hnv21, ha, hb2, hex2, htm2, hexp21, htnz, hr2,
                                  by framecalc⟩)
                    · ftactic =>
                        have hld_eq : ar[w.toNat + 3 + pl.snd.snd.fst.toNat] = lit_cur := by
                          have h0 : ar[(w.toNat + 3 + pl.snd.snd.fst.toNat) % 2 ^ 64 *
                              (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by grind) = lit_cur := by assumption
                          rw [← h0]; congr 1; grind
                        refine ⟨tmp1, exp1, tmk1, hnv1_ge, hnv1_le, hnv1_cv, hcsz1_le,
                          htp1, hex1, htm1, hexp1_pr, hreg1, htl1, ?_, hm1⟩
                        intro idx hidx
                        by_cases hcur : idx < pl.snd.snd.fst.toNat
                        · exact hmp1 idx hcur
                        · have heq : idx = pl.snd.snd.fst.toNat := by omega
                          subst heq; left
                          rw [List.getElem?_eq_getElem hl_ar, Option.getD_some, hld_eq])
      · ftactic =>
          have hmeq : pl.snd.snd.fst.toNat = lsz.toNat := by omega
          refine hK pl.fst abort_in pl.snd.fst pl.snd.snd.fst
            tmp1 exp1 tmk1 m1 htp1 hex1 htm1 hnv1_ge hnv1_le hnv1_cv hcsz1_le
            hexp1_pr hreg1 (fun _ => ⟨htl1, fun l hl => ?_⟩) hm1
          obtain ⟨i, hi, _, hget⟩ := fc_defArenaClauseLits_mem hl
          rw [← hlsz, ← hmeq] at hi
          have := hmp1 i hi; rw [hget] at this; exact this

public theorem fc_large_branch_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {K284 : Cont [i32, i32, i32, i32, i32, Ty.bool, i32]}
    {K506 : Cont [i32, i32, i32, i32, i32, Ty.bool]}
    {hp : BitVec 64} {h : FullHdr}
    {tmp ar exp tmk scr scr0 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {v_var np nn : Nat}
    {mv_s mv2 acap_s max_csz o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena : BitVec 32}
    {nv nc alen n_units triv_unit lit_cur eid j1 w : BitVec 32} {abort_in : Bool}
    (hb : DefHdrBounds h)
    (htmp : tmp.length = h.max_vars.toNat) (har : ar.length = h.arena_cap.toNat)
    (hexp : exp.length = 2 * h.max_vars.toNat) (htmk : tmk.length = 2 * h.max_vars.toNat)
    (hscr : scr.length = h.scratch_cap.toNat)
    (hmv_lo : 256 ≤ mv_s.toNat) (hmv_hi : mv_s.toNat ≤ 8192)
    (hmv2 : mv2.toNat = 2 * mv_s.toNat)
    (hcap : 4224 + 47 * mv_s.toNat + acap_s.toNat ≤ h.scratch_cap.toNat)
    (hmax_csz : max_csz.toNat ≤ h.max_vars.toNat ∧ max_csz.toNat ≤ 65535)
    (hoff_off : o_cl_off = 4224#32 + 29#32 * mv_s)
    (hoff_meta : o_cl_meta = 4224#32 + 33#32 * mv_s)
    (hoff_aux : o_cl_aux = 4224#32 + 37#32 * mv_s)
    (hoff_units : o_cl_units = 4224#32 + 41#32 * mv_s)
    (hoff_ar : o_arena = 4224#32 + 47#32 * mv_s)
    (hnv_le : nv.toNat ≤ mv_s.toNat) (hnv_cv : nv.toNat ≤ 2 * h.cur_vars.toNat)
    (hnc_le : nc.toNat ≤ 2 * mv_s.toNat) (hal_le : alen.toNat ≤ acap_s.toNat)
    (hnu_le : n_units.toNat ≤ nc.toNat)
    (htriv : FcTrivOk ar scr0 v_var np nn triv_unit)
    (heid : eid.toNat < 4096 ∧ (eid &&& 2047#32).toNat < 2001)
    (heid_sem :
      let side := eid.toNat / 2048
      let idx := eid.toNat % 2048
      (side = 0 ∨ side = 1) ∧ (side = 0 → idx < np) ∧ (side = 1 → idx < nn) ∧
      scr0[if side = 0 then idx else m8NegOff + idx]?.getD 0#32 = w)
    (hlit_cur : lit_cur.toNat = if eid.toNat / 2048 = 0 then 2 * v_var else 2 * v_var + 1)
    (htreg : FcTmkReg nv.toNat h.cur_vars.toNat exp tmk)
    (hcls : FcClsOk mv_s.toNat nc.toNat alen.toNat n_units.toNat scr)
    (hsem : FcSemClsOk ar scr0 v_var np nn mv_s.toNat nv.toNat nc.toNat n_units.toNat exp scr)
    (hpre0 : ∀ i < m8PosMask, scr[i]? = scr0[i]?)
    (hpre1 : ∀ i, 4132 ≤ i → i < fidK6Base → scr[i]? = scr0[i]?)
    (hent : GateEntryOk ar h.cur_vars.toNat w) (hnbin : w &&& 2147483648#32 = 0#32)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.wsort exp ⋆ array (t := i32) h.tarjan_mark tmk ⋆
      array (t := i32) h.scratch_buf scr ⋆ R) m)
    (hK284 : ∀ (nv'' nc'' alen'' n_units'' triv'' : BitVec 32) (ab'' : Bool)
      (tmp' exp' tmk' scr' : List (BitVec 32)) (m' : Mem 64),
      tmp'.length = h.max_vars.toNat → exp'.length = 2 * h.max_vars.toNat →
      tmk'.length = 2 * h.max_vars.toNat → scr'.length = h.scratch_cap.toNat →
      nv''.toNat ≤ mv_s.toNat → nv''.toNat ≤ 2 * h.cur_vars.toNat →
      nc''.toNat ≤ 2 * mv_s.toNat → alen''.toNat ≤ acap_s.toNat → n_units''.toNat ≤ nc''.toNat →
      FcTrivOk ar scr0 v_var np nn triv'' →
      FcTmkReg nv''.toNat h.cur_vars.toNat exp' tmk' →
      FcClsOk mv_s.toNat nc''.toNat alen''.toNat n_units''.toNat scr' →
      FcSemClsOk ar scr0 v_var np nn mv_s.toNat nv''.toNat nc''.toNat n_units''.toNat exp' scr' →
      (∀ i < m8PosMask, scr'[i]? = scr0[i]?) →
      (∀ i, 4132 ≤ i → i < fidK6Base → scr'[i]? = scr0[i]?) →
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.wsort exp' ⋆ array (t := i32) h.tarjan_mark tmk' ⋆
        array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      K284 (nv'', nc'', alen'', n_units'', triv'', ab'', j1, ()) m')
    (hK506 : ∀ (nv'' nc'' alen'' n_units'' triv'' : BitVec 32) (ab'' : Bool)
      (tmp' exp' tmk' scr' : List (BitVec 32)) (m' : Mem 64),
      tmp'.length = h.max_vars.toNat → exp'.length = 2 * h.max_vars.toNat →
      tmk'.length = 2 * h.max_vars.toNat → scr'.length = h.scratch_cap.toNat →
      nv''.toNat ≤ mv_s.toNat → nv''.toNat ≤ 2 * h.cur_vars.toNat →
      nc''.toNat ≤ 2 * mv_s.toNat → alen''.toNat ≤ acap_s.toNat → n_units''.toNat ≤ nc''.toNat →
      FcTrivOk ar scr0 v_var np nn triv'' →
      FcTmkReg nv''.toNat h.cur_vars.toNat exp' tmk' →
      FcClsOk mv_s.toNat nc''.toNat alen''.toNat n_units''.toNat scr' →
      FcSemClsOk ar scr0 v_var np nn mv_s.toNat nv''.toNat nc''.toNat n_units''.toNat exp' scr' →
      (∀ i < m8PosMask, scr'[i]? = scr0[i]?) →
      (∀ i, 4132 ≤ i → i < fidK6Base → scr'[i]? = scr0[i]?) →
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.wsort exp' ⋆ array (t := i32) h.tarjan_mark tmk' ⋆
        array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      K506 (nv'', nc'', alen'', n_units'', triv'', ab'', ()) m') :
    wp Γ Q X (fcLargeBranchExpr hp h.tmp_lits h.arena h.wsort h.tarjan_mark h.scratch_buf
      mv_s mv2 acap_s max_csz o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena
      nv nc alen n_units triv_unit abort_in lit_cur eid j1 w K284 K506) m := by
  have hmv_lt := hb.max_vars_lt
  have har_lt := hb.arena_cap_lt
  have hsc_lt := hb.scratch_cap_lt
  have hdb : Ref.dimacsBound = 2 ^ 28 := rfl
  have hcl : GateClauseOk ar h.cur_vars.toNat w.toNat := by
    unfold GateEntryOk at hent
    rw [ite_eq_right (Classical.not_not.mpr hnbin)] at hent; exact hent
  have ha2 : (BitVec.setWidth 64 w + 2#64).toNat = w.toNat + 2 := by grind
  have hi2 : ((BitVec.setWidth 64 w + 2#64) * 4#64).toNat / 4 = w.toNat + 2 := by grind
  have hl2 : w.toNat + 2 < ar.length := by have := hcl.1; omega
  have hlsz : (ar[((BitVec.setWidth 64 w + 2#64) * 4#64).toNat / 4]'(by omega)).toNat =
      (ar[w.toNat + 2]?.getD 0#32).toNat := by
    rw [List.getElem?_eq_getElem hl2, Option.getD_some]
    congr 1; congr 1
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i32, Ty.bool, i32, i32])
        (fun p713 m1 => ∃ tmp' exp' tmk' : List (BitVec 32),
          tmp'.length = h.max_vars.toNat ∧ exp'.length = 2 * h.max_vars.toNat ∧
          tmk'.length = 2 * h.max_vars.toNat ∧
          nv.toNat ≤ p713.fst.toNat ∧
          p713.fst.toNat ≤ mv_s.toNat ∧ p713.fst.toNat ≤ 2 * h.cur_vars.toNat ∧
          p713.snd.snd.fst.toNat ≤ max_csz.toNat ∧
          (∀ k < nv.toNat, exp'[k]? = exp[k]?) ∧
          FcTmkReg p713.fst.toNat h.cur_vars.toNat exp' tmk' ∧
          (p713.snd.fst = false →
            (∀ k < p713.snd.snd.fst.toNat, (tmp'[k]?.getD 0#32).toNat < 2 * p713.fst.toNat) ∧
            ∀ l ∈ defArenaClauseLits ar w.toNat,
              l = lit_cur.toNat ∨ ∃ k < p713.snd.snd.fst.toNat,
                let kl := (tmp'[k]?.getD 0#32).toNat
                2 * (exp'[kl / 2]?.getD 0#32).toNat + kl % 2 = l) ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆ array (t := i32) h.arena ar ⋆
            array (t := i32) h.wsort exp' ⋆ array (t := i32) h.tarjan_mark tmk' ⋆
            array (t := i32) h.scratch_buf scr ⋆ R) m1)
        (fun _ p713 m1
            ⟨tmp', exp', tmk', htp', hex', htm', hnv'_ge, hnv'_le, hnv'_cv, hcsz',
              hexp'_pr, hreg', hscan', hm1⟩ => by
          rw [Blocks.get_here]
          have hsem' : FcSemClsOk ar scr0 v_var np nn mv_s.toNat p713.fst.toNat
              nc.toNat n_units.toNat exp' scr :=
            fc_semClsOk_mono_nv hsem hnv'_ge hexp'_pr
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact hK284 p713.fst nc alen n_units triv_unit p713.snd.fst
                  tmp' exp' tmk' scr m1 htp' hex' htm' hscr hnv'_le hnv'_cv
                  hnc_le hal_le hnu_le htriv hreg' hcls hsem' hpre0 hpre1 hm1
            · ftactic =>
                have hab_f : p713.snd.fst = false := by assumption
                have hcsz0 : p713.snd.snd.fst = 0#32 := by assumption
                have htriv_e : FcTrivOk ar scr0 v_var np nn eid := fun _ => by
                  refine ⟨heid_sem.1, heid_sem.2.1, heid_sem.2.2.1, heid.2,
                    by rw [heid_sem.2.2.2]; exact hnbin, fun l hl => ?_⟩
                  rw [heid_sem.2.2.2] at hl
                  rcases (hscan' hab_f).2 l hl with rfl | ⟨k, hk, _⟩
                  · exact hlit_cur
                  · rw [hcsz0] at hk; exact absurd hk (Nat.not_lt_zero _)
                exact hK284 p713.fst nc alen n_units eid p713.snd.fst
                  tmp' exp' tmk' scr m1 htp' hex' htm' hscr hnv'_le hnv'_cv
                  hnc_le hal_le hnu_le htriv_e hreg' hcls hsem' hpre0 hpre1 hm1
            · ftactic =>
                exact hK284 p713.fst nc alen n_units triv_unit true
                  tmp' exp' tmk' scr m1 htp' hex' htm' hscr hnv'_le hnv'_cv
                  hnc_le hal_le hnu_le htriv hreg' hcls hsem' hpre0 hpre1 hm1
            · ftactic =>
                exact hK284 p713.fst nc alen n_units triv_unit true
                  tmp' exp' tmk' scr m1 htp' hex' htm' hscr hnv'_le hnv'_cv
                  hnc_le hal_le hnu_le htriv hreg' hcls hsem' hpre0 hpre1 hm1
            · ftactic =>
                have hab_f : p713.snd.fst = false := by assumption
                have hcsz_pos : 1 ≤ p713.snd.snd.fst.toNat := by
                  have hne : p713.snd.snd.fst ≠ 0#32 := by assumption
                  grind
                have hnc_lt : nc.toNat < 2 * mv_s.toNat := by
                  have : ¬ nc.toNat ≥ mv2.toNat := by assumption
                  omega
                have hal_add :
                    alen.toNat + p713.snd.snd.fst.toNat ≤ acap_s.toNat := by
                  have hgt : ¬ (alen + p713.snd.snd.fst).toNat > acap_s.toNat := by
                    assumption
                  grind
                have hm1_c : (array (t := i32) h.tmp_lits tmp' ⋆
                    array (t := i32) h.scratch_buf scr ⋆
                    (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
                      array (t := i32) h.wsort exp' ⋆
                      array (t := i32) h.tarjan_mark tmk' ⋆ R)) m1 := by framecalc
                refine fc_copy_clause_wp hmv_lo hmv_hi (by omega) (by omega)
                  hoff_off hoff_meta hoff_aux hoff_units hoff_ar
                  hcsz_pos (by omega) (by omega) hnc_lt hnu_le hal_add heid
                  ⟨heid_sem.1, heid_sem.2.1, heid_sem.2.2.1,
                    by rw [heid_sem.2.2.2]; exact hnbin⟩
                  (hscan' hab_f).1
                  (fun l hl => by
                    rw [heid_sem.2.2.2] at hl
                    rcases (hscan' hab_f).2 l hl with rfl | h_ex
                    · exact Or.inl hlit_cur
                    · exact Or.inr h_ex)
                  hcls hsem' hm1_c ?_
                intro scr' pu m2 hsc' hag' hcls' hsem2 hpu hm2
                have hnc1 : (nc + 1#32).toNat = nc.toNat + 1 :=
                  fc_add1_toNat hnc_lt (by omega)
                have hal1 : (alen + p713.snd.snd.fst).toNat =
                    alen.toNat + p713.snd.snd.fst.toNat := by grind
                refine hK506 p713.fst (nc + 1#32) (alen + p713.snd.snd.fst) pu triv_unit
                  p713.snd.fst tmp' exp' tmk' scr' m2 htp' hex' htm' (by rw [hsc', hscr])
                  hnv'_le hnv'_cv (by rw [hnc1]; omega) (by rw [hal1]; omega)
                  (by rw [hpu, hnc1]; split <;> omega) htriv hreg' hcls' hsem2
                  (fun i hi => by
                    rw [hag' i (by unfold m8PosMask at hi; omega), hpre0 i hi])
                  (fun i h1 h2 => by
                    rw [hag' i (by unfold fidK6Base at h2; omega), hpre1 i h1 h2])
                  (by framecalc))
        (fun _ hJ713 => by
          have hm_s : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
              array (t := i32) h.arena ar ⋆ array (t := i32) h.wsort exp ⋆
              array (t := i32) h.tarjan_mark tmk ⋆
              (array (t := i32) h.scratch_buf scr ⋆ R)) m := by framecalc
          refine fc_scan_large_wp hb htmp har hexp htmk hmv_hi hmax_csz hnv_le hnv_cv
            htreg hcl hlsz hm_s ?_
          intro nv' ab' csz' j' tmp' exp' tmk' m' htp' hex' htm' hnv'_ge ha hb2 hc
            hexp'_pr hr' hsc' hm'
          exact hJ713 (nv', ab', csz', j', ()) m'
            ⟨tmp', exp', tmk', htp', hex', htm', hnv'_ge, ha, hb2, hc,
              hexp'_pr, hr', hsc', by framecalc⟩)

/-! ## 3. Inner Extraction Loop WP Lemma -/

public theorem fc_inner_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {K284 : Cont [i32, i32, i32, i32, i32, Ty.bool, i32]}
    {hp : BitVec 64} {h : FullHdr}
    {tmp ar exp tmk scr scr0 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {v_var np nn : Nat}
    {mv_s mv2 acap_s max_csz o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena : BitVec 32}
    {nv nc alen n_units triv_unit side cnt off mask_off lit : BitVec 32}
    {abort_in second_pass : Bool}
    (hb : DefHdrBounds h)
    (htmp : tmp.length = h.max_vars.toNat) (har : ar.length = h.arena_cap.toNat)
    (hexp : exp.length = 2 * h.max_vars.toNat) (htmk : tmk.length = 2 * h.max_vars.toNat)
    (hscr : scr.length = h.scratch_cap.toNat)
    (hmv_lo : 256 ≤ mv_s.toNat) (hmv_hi : mv_s.toNat ≤ 8192)
    (hmv2 : mv2.toNat = 2 * mv_s.toNat)
    (hcap : 4224 + 47 * mv_s.toNat + acap_s.toNat ≤ h.scratch_cap.toNat)
    (hmax_csz : max_csz.toNat ≤ h.max_vars.toNat ∧ max_csz.toNat ≤ 65535)
    (hoff_off : o_cl_off = 4224#32 + 29#32 * mv_s)
    (hoff_meta : o_cl_meta = 4224#32 + 33#32 * mv_s)
    (hoff_aux : o_cl_aux = 4224#32 + 37#32 * mv_s)
    (hoff_units : o_cl_units = 4224#32 + 41#32 * mv_s)
    (hoff_ar : o_arena = 4224#32 + 47#32 * mv_s)
    (hnv_le : nv.toNat ≤ mv_s.toNat) (hnv_cv : nv.toNat ≤ 2 * h.cur_vars.toNat)
    (hnc_le : nc.toNat ≤ 2 * mv_s.toNat) (hal_le : alen.toNat ≤ acap_s.toNat)
    (hnu_le : n_units.toNat ≤ nc.toNat)
    (htriv : FcTrivOk ar scr0 v_var np nn triv_unit)
    (hside : side = 0#32 ∨ side = 1#32) (hcnt : cnt.toNat ≤ m8NegOff)
    (hoff_val : (side = 0#32 ∧ off = 0#32 ∧ mask_off = 4002#32) ∨
      (side = 1#32 ∧ off = 2001#32 ∧ mask_off = 4066#32))
    (hcnt_side : (side = 0#32 → cnt.toNat = np) ∧ (side = 1#32 → cnt.toNat = nn))
    (hlit_side : lit.toNat = if side = 0#32 then 2 * v_var else 2 * v_var + 1)
    (hent : ∀ k < cnt.toNat,
      GateEntryOk ar h.cur_vars.toNat (scr0[off.toNat + k]?.getD 0#32))
    (htreg : FcTmkReg nv.toNat h.cur_vars.toNat exp tmk)
    (hcls : FcClsOk mv_s.toNat nc.toNat alen.toNat n_units.toNat scr)
    (hsem : FcSemClsOk ar scr0 v_var np nn mv_s.toNat nv.toNat nc.toNat n_units.toNat exp scr)
    (hpre0 : ∀ i < m8PosMask, scr[i]? = scr0[i]?)
    (hpre1 : ∀ i, 4132 ≤ i → i < fidK6Base → scr[i]? = scr0[i]?)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.wsort exp ⋆ array (t := i32) h.tarjan_mark tmk ⋆
      array (t := i32) h.scratch_buf scr ⋆ R) m)
    (hK284 : ∀ (nv'' nc'' alen'' n_units'' triv'' : BitVec 32) (ab'' : Bool)
      (j_out : BitVec 32) (tmp' exp' tmk' scr' : List (BitVec 32)) (m' : Mem 64),
      tmp'.length = h.max_vars.toNat → exp'.length = 2 * h.max_vars.toNat →
      tmk'.length = 2 * h.max_vars.toNat → scr'.length = h.scratch_cap.toNat →
      nv''.toNat ≤ mv_s.toNat → nv''.toNat ≤ 2 * h.cur_vars.toNat →
      nc''.toNat ≤ 2 * mv_s.toNat → alen''.toNat ≤ acap_s.toNat → n_units''.toNat ≤ nc''.toNat →
      FcTrivOk ar scr0 v_var np nn triv'' →
      FcTmkReg nv''.toNat h.cur_vars.toNat exp' tmk' →
      FcClsOk mv_s.toNat nc''.toNat alen''.toNat n_units''.toNat scr' →
      FcSemClsOk ar scr0 v_var np nn mv_s.toNat nv''.toNat nc''.toNat n_units''.toNat exp' scr' →
      (∀ i < m8PosMask, scr'[i]? = scr0[i]?) →
      (∀ i, 4132 ≤ i → i < fidK6Base → scr'[i]? = scr0[i]?) →
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.wsort exp' ⋆ array (t := i32) h.tarjan_mark tmk' ⋆
        array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      K284 (nv'', nc'', alen'', n_units'', triv'', ab'', j_out, ()) m') :
    wp Γ Q X (fcInnerLoopExpr hp h.tmp_lits h.arena h.wsort h.tarjan_mark h.scratch_buf
      mv_s mv2 acap_s max_csz o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena
      nv nc alen n_units triv_unit abort_in side cnt off mask_off lit second_pass K284) m := by
  have hsc_lt := hb.scratch_cap_lt
  have hdb : Ref.dimacsBound = 2 ^ 28 := rfl
  have hmbase : mask_off = 4002#32 ∨ mask_off = 4066#32 := by
    rcases hoff_val with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hoff_bnd : off.toNat + cnt.toNat ≤ m8PosMask := by
    rcases hoff_val with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
    · rw [show (0#32 : BitVec 32).toNat = 0 from rfl]; unfold m8PosMask m8NegOff at *; omega
    · rw [show (2001#32 : BitVec 32).toNat = 2001 from rfl]; unfold m8PosMask m8NegOff at *; omega
  refine wp_loop_inv
    (Inv := fun (pl : Tup Val [i32, i32, i32, i32, Ty.bool, i32]) m1 =>
      ∃ tmp1 exp1 tmk1 scr1 : List (BitVec 32),
        pl.2.2.2.2.2.1.toNat ≤ cnt.toNat ∧
        pl.1.toNat ≤ mv_s.toNat ∧ pl.1.toNat ≤ 2 * h.cur_vars.toNat ∧
        pl.2.1.toNat ≤ 2 * mv_s.toNat ∧ pl.2.2.1.toNat ≤ acap_s.toNat ∧
        pl.2.2.2.1.toNat ≤ pl.2.1.toNat ∧
        tmp1.length = h.max_vars.toNat ∧ exp1.length = 2 * h.max_vars.toNat ∧
        tmk1.length = 2 * h.max_vars.toNat ∧ scr1.length = h.scratch_cap.toNat ∧
        FcTmkReg pl.1.toNat h.cur_vars.toNat exp1 tmk1 ∧
        FcClsOk mv_s.toNat pl.2.1.toNat pl.2.2.1.toNat pl.2.2.2.1.toNat scr1 ∧
        FcSemClsOk ar scr0 v_var np nn mv_s.toNat pl.1.toNat pl.2.1.toNat
          pl.2.2.2.1.toNat exp1 scr1 ∧
        (∀ i < m8PosMask, scr1[i]? = scr0[i]?) ∧
        (∀ i, 4132 ≤ i → i < fidK6Base → scr1[i]? = scr0[i]?) ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp1 ⋆ array (t := i32) h.arena ar ⋆
          array (t := i32) h.wsort exp1 ⋆ array (t := i32) h.tarjan_mark tmk1 ⋆
          array (t := i32) h.scratch_buf scr1 ⋆ R) m1)
    (μ := fun (pl : Tup Val [i32, i32, i32, i32, Ty.bool, i32]) _ =>
      cnt.toNat - pl.2.2.2.2.2.1.toNat) ?_ ?_
  · intro J hJ
    sym =>
      fsteps_nogrp
      ftactic =>
        exact ⟨tmp, exp, tmk, scr, Nat.zero_le _, hnv_le, hnv_cv, hnc_le, hal_le, hnu_le,
          htmp, hexp, htmk, hscr, htreg, hcls, hsem, hpre0, hpre1, hm⟩
  · intro J pl m1 ⟨tmp1, exp1, tmk1, scr1, hj_le, h1, h2, h3, h4, h5,
        htp1, hex1, htm1, hs1, hr1, hc1, hsm1, hp0, hp1, hm1⟩ hcont
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact hK284 pl.fst pl.snd.fst pl.snd.snd.fst pl.snd.snd.snd.fst triv_unit
            pl.snd.snd.snd.snd.fst pl.2.2.2.2.2.fst tmp1 exp1 tmk1 scr1 m1
            htp1 hex1 htm1 hs1 h1 h2 h3 h4 h5 htriv hr1 hc1 hsm1 hp0 hp1 hm1
      · ftactic =>
          have hj_lt : pl.2.2.2.2.2.fst.toNat < cnt.toNat := by assumption
          have hj1 : (pl.2.2.2.2.2.fst + 1#32).toNat = pl.2.2.2.2.2.fst.toNat + 1 :=
            fc_add1_toNat hj_lt (by unfold m8NegOff at hcnt; omega)
          refine wp_join_group (ts := [i32]) (fun p493 m_i => p493.fst.toNat < cnt.toNat ∧ m_i = m1)
            (fun _ p493 m_i ⟨hidx_lt, hmi⟩ => by
              cases hmi; rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_group (ts := []) (fun _ m_r => m_r = m1)
                    (fun _ _ m_r hmr => by
                      cases hmr; rw [Blocks.get_here]
                      have ha_off : (off + p493.fst).toNat = off.toNat + p493.fst.toNat := by
                        unfold m8PosMask at *; grind
                      have hi_off : (BitVec.setWidth 64 (off + p493.fst) * 4#64).toNat / 4 =
                          off.toNat + p493.fst.toNat := by unfold m8PosMask at *; grind
                      have hl_off : off.toNat + p493.fst.toNat < scr1.length := by
                        unfold m8PosMask at *; omega
                      have heid_ok := fc_eid_bits hside
                        (by unfold m8NegOff at hcnt; omega : p493.fst.toNat < 2001)
                      have hw_eq_scr0 : scr0[off.toNat + p493.fst.toNat]?.getD 0#32 =
                          scr1[(off + p493.fst).toNat]'(by omega) := by
                        have hg := hp0 (off.toNat + p493.fst.toNat) (by omega)
                        rw [← hg, List.getElem?_eq_getElem hl_off, Option.getD_some]
                        congr 1; exact ha_off.symm
                      have hent_w : GateEntryOk ar h.cur_vars.toNat
                          (scr1[(off + p493.fst).toNat]'(by omega)) := by
                        rw [← hw_eq_scr0]; exact hent p493.fst.toNat hidx_lt
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_group (ts := [i32, i32, i32, i32, i32, Ty.bool])
                            (fun p506 m2 => ∃ tmp' exp' tmk' scr' : List (BitVec 32),
                              tmp'.length = h.max_vars.toNat ∧ exp'.length = 2 * h.max_vars.toNat ∧
                              tmk'.length = 2 * h.max_vars.toNat ∧
                              scr'.length = h.scratch_cap.toNat ∧
                              p506.fst.toNat ≤ mv_s.toNat ∧ p506.fst.toNat ≤ 2 * h.cur_vars.toNat ∧
                              p506.snd.fst.toNat ≤ 2 * mv_s.toNat ∧
                              p506.snd.snd.fst.toNat ≤ acap_s.toNat ∧
                              p506.snd.snd.snd.fst.toNat ≤ p506.snd.fst.toNat ∧
                              FcTmkReg p506.fst.toNat h.cur_vars.toNat exp' tmk' ∧
                              FcClsOk mv_s.toNat p506.snd.fst.toNat p506.snd.snd.fst.toNat
                                p506.snd.snd.snd.fst.toNat scr' ∧
                              FcSemClsOk ar scr0 v_var np nn mv_s.toNat p506.fst.toNat
                                p506.snd.fst.toNat p506.snd.snd.snd.fst.toNat exp' scr' ∧
                              (∀ i < m8PosMask, scr'[i]? = scr0[i]?) ∧
                              (∀ i, 4132 ≤ i → i < fidK6Base → scr'[i]? = scr0[i]?) ∧
                              (Eq (h.At hp) ⋆
                                array (t := i32) h.tmp_lits tmp' ⋆ array (t := i32) h.arena ar ⋆
                                array (t := i32) h.wsort exp' ⋆
                                array (t := i32) h.tarjan_mark tmk' ⋆
                                array (t := i32) h.scratch_buf scr' ⋆ R) m2)
                            (fun _ p506 m2 ⟨tmp', exp', tmk', scr', htp', hex', htm', hsc',
                                j1, j2, j3, j4, j5, jr', jc', jsm', q0, q1, qm⟩ => by
                              rw [Blocks.get_here]
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    change cnt.toNat - (pl.2.2.2.2.2.fst + 1#32).toNat <
                                      cnt.toNat - pl.2.2.2.2.2.fst.toNat
                                    rw [hj1]; omega
                                · ftactic =>
                                    refine ⟨tmp', exp', tmk', scr', ?_,
                                      j1, j2, j3, j4, j5, htp', hex', htm', hsc',
                                      jr', jc', jsm', q0, q1, qm⟩
                                    change (pl.2.2.2.2.2.fst + 1#32).toNat ≤ cnt.toNat
                                    rw [hj1]; omega)
                            (fun _ hJ506 => by
                              have hK284_j : ∀ nv'' nc'' alen'' n_units'' triv'' ab''
                                  tmp' exp' tmk' scr' m',
                                  tmp'.length = h.max_vars.toNat →
                                  exp'.length = 2 * h.max_vars.toNat →
                                  tmk'.length = 2 * h.max_vars.toNat →
                                  scr'.length = h.scratch_cap.toNat →
                                  nv''.toNat ≤ mv_s.toNat → nv''.toNat ≤ 2 * h.cur_vars.toNat →
                                  nc''.toNat ≤ 2 * mv_s.toNat → alen''.toNat ≤ acap_s.toNat →
                                  n_units''.toNat ≤ nc''.toNat →
                                  FcTrivOk ar scr0 v_var np nn triv'' →
                                  FcTmkReg nv''.toNat h.cur_vars.toNat exp' tmk' →
                                  FcClsOk mv_s.toNat nc''.toNat alen''.toNat n_units''.toNat scr' →
                                  FcSemClsOk ar scr0 v_var np nn mv_s.toNat nv''.toNat nc''.toNat
                                    n_units''.toNat exp' scr' →
                                  (∀ i < m8PosMask, scr'[i]? = scr0[i]?) →
                                  (∀ i, 4132 ≤ i → i < fidK6Base → scr'[i]? = scr0[i]?) →
                                  (Eq (h.At hp) ⋆
                                    array (t := i32) h.tmp_lits tmp' ⋆
                                    array (t := i32) h.arena ar ⋆
                                    array (t := i32) h.wsort exp' ⋆
                                    array (t := i32) h.tarjan_mark tmk' ⋆
                                    array (t := i32) h.scratch_buf scr' ⋆ R) m' →
                                  K284 (nv'', nc'', alen'', n_units'', triv'', ab'',
                                    pl.2.2.2.2.2.fst + 1#32, ()) m' :=
                                fun a b d e f g t' ex' tk' s' m' hta hwa hma hsa ha hb2 hd he hf hg
                                    hr hc' hsm' p0 p1 hm' =>
                                  hK284 a b d e f g (pl.2.2.2.2.2.fst + 1#32) t' ex' tk' s' m'
                                    hta hwa hma hsa ha hb2 hd he hf hg hr hc' hsm' p0 p1 hm'
                              have hJ506_p : ∀ (nv'' nc'' alen'' n_units'' triv'' : BitVec 32)
                                  (ab'' : Bool) (tmp' exp' tmk' scr' : List (BitVec 32))
                                  (m' : Mem 64),
                                  tmp'.length = h.max_vars.toNat →
                                  exp'.length = 2 * h.max_vars.toNat →
                                  tmk'.length = 2 * h.max_vars.toNat →
                                  scr'.length = h.scratch_cap.toNat →
                                  nv''.toNat ≤ mv_s.toNat → nv''.toNat ≤ 2 * h.cur_vars.toNat →
                                  nc''.toNat ≤ 2 * mv_s.toNat → alen''.toNat ≤ acap_s.toNat →
                                  n_units''.toNat ≤ nc''.toNat →
                                  FcTrivOk ar scr0 v_var np nn triv'' →
                                  FcTmkReg nv''.toNat h.cur_vars.toNat exp' tmk' →
                                  FcClsOk mv_s.toNat nc''.toNat alen''.toNat n_units''.toNat scr' →
                                  FcSemClsOk ar scr0 v_var np nn mv_s.toNat nv''.toNat nc''.toNat
                                    n_units''.toNat exp' scr' →
                                  (∀ i < m8PosMask, scr'[i]? = scr0[i]?) →
                                  (∀ i, 4132 ≤ i → i < fidK6Base → scr'[i]? = scr0[i]?) →
                                  (Eq (h.At hp) ⋆
                                    array (t := i32) h.tmp_lits tmp' ⋆
                                    array (t := i32) h.arena ar ⋆
                                    array (t := i32) h.wsort exp' ⋆
                                    array (t := i32) h.tarjan_mark tmk' ⋆
                                    array (t := i32) h.scratch_buf scr' ⋆ R) m' →
                                  _ :=
                                fun a b d e f g t' ex' tk' s' m' hta hwa hma hsa ha hb2 hd he hf _
                                    hr hc' hsm' p0 p1 hm' =>
                                  hJ506 (a, b, d, e, f, g, ()) m'
                                    ⟨t', ex', tk', s', hta, hwa, hma, hsa, ha, hb2, hd, he, hf,
                                      hr, hc', hsm', p0, p1, hm'⟩
                              have heid_pair :
                                  ((side <<< (11 : BitVec 32)) ||| p493.fst).toNat < 4096 ∧
                                  (((side <<< (11 : BitVec 32)) ||| p493.fst) &&& 2047#32).toNat <
                                    2001 := by
                                change ((side <<< 11#32) ||| p493.fst).toNat < 4096 ∧
                                  (((side <<< 11#32) ||| p493.fst) &&& 2047#32).toNat < 2001
                                exact ⟨heid_ok.1, by
                                  rw [heid_ok.2.2.2]; unfold m8NegOff at hcnt; omega⟩
                              have heid_dm :
                                  ((side <<< (11 : BitVec 32)) ||| p493.fst).toNat / 2048 =
                                    side.toNat ∧
                                  ((side <<< (11 : BitVec 32)) ||| p493.fst).toNat % 2048 =
                                    p493.fst.toNat := by
                                have hmod : ((side <<< (11 : BitVec 32)) ||| p493.fst).toNat %
                                    2048 = p493.fst.toNat := by
                                  have h1 := heid_ok.2.1
                                  rw [BitVec.toNat_and,
                                    show (2047#32 : BitVec 32).toNat = 2 ^ 11 - 1 from rfl,
                                    Nat.and_two_pow_sub_one_eq_mod] at h1
                                  exact h1
                                have hdiv : ((side <<< (11 : BitVec 32)) ||| p493.fst).toNat /
                                    2048 = side.toNat := by
                                  rcases hside with rfl | rfl
                                  · have h0 : ((0#32 <<< (11 : BitVec 32)) ||| p493.fst).toNat =
                                        p493.fst.toNat := by grind
                                    rw [h0, show (0#32 : BitVec 32).toNat = 0 from rfl]
                                    unfold m8NegOff at hcnt; omega
                                  · have h1 : ((1#32 <<< (11 : BitVec 32)) ||| p493.fst).toNat =
                                        2048 + p493.fst.toNat := by
                                      have hlt : p493.fst.toNat < 2 ^ 11 := by
                                        unfold m8NegOff at hcnt; omega
                                      have hor := (Nat.two_pow_add_eq_or_of_lt (i := 11) hlt 1).symm
                                      grind
                                    rw [h1, show (1#32 : BitVec 32).toNat = 1 from rfl]
                                    unfold m8NegOff at hcnt; omega
                                exact ⟨hdiv, hmod⟩
                              have heid_sem :
                                  let eid := (side <<< (11 : BitVec 32)) ||| p493.fst
                                  let sd := eid.toNat / 2048
                                  let idx := eid.toNat % 2048
                                  (sd = 0 ∨ sd = 1) ∧ (sd = 0 → idx < np) ∧ (sd = 1 → idx < nn) ∧
                                  scr0[if sd = 0 then idx else m8NegOff + idx]?.getD 0#32 =
                                    scr1[(off + p493.fst).toNat]'(by omega) := by
                                dsimp only
                                rw [heid_dm.1, heid_dm.2]
                                rcases hoff_val with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
                                · refine ⟨Or.inl rfl,
                                    fun _ => (by rw [← hcnt_side.1 rfl]; exact hidx_lt),
                                    fun h => (by cases h), ?_⟩
                                  simpa [show (0#32 : BitVec 32).toNat = 0 from rfl]
                                    using hw_eq_scr0
                                · refine ⟨Or.inr rfl, fun h => (by cases h),
                                    fun _ => (by rw [← hcnt_side.2 rfl]; exact hidx_lt), ?_⟩
                                  simpa [show (1#32 : BitVec 32).toNat = 1 from rfl,
                                    show (2001#32 : BitVec 32).toNat = 2001 from rfl, m8NegOff]
                                    using hw_eq_scr0
                              have hlit_cur_eq :
                                  lit.toNat =
                                    if ((side <<< (11 : BitVec 32)) ||| p493.fst).toNat / 2048 = 0
                                    then 2 * v_var else 2 * v_var + 1 := by
                                rw [heid_dm.1, hlit_side]
                                rcases hside with rfl | rfl <;> rfl
                              sym =>
                                fstep; fstep; fstep
                                · ftactic =>
                                    exact fc_bin_branch_wp hb htp1 hex1 htm1 hs1
                                      hmv_lo hmv_hi hmv2 hcap hoff_off hoff_meta hoff_aux
                                      hoff_units hoff_ar h1 h2 h3 h4 h5 htriv heid_pair heid_sem
                                      hr1 hc1 hsm1 hp0 hp1 hent_w (by assumption) hm1
                                      hK284_j hJ506_p
                                · ftactic =>
                                    exact fc_large_branch_wp hb htp1 har hex1 htm1 hs1
                                      hmv_lo hmv_hi hmv2 hcap hmax_csz hoff_off hoff_meta hoff_aux
                                      hoff_units hoff_ar h1 h2 h3 h4 h5 htriv heid_pair heid_sem
                                      hlit_cur_eq hr1 hc1 hsm1 hp0 hp1 hent_w (by assumption) hm1
                                      hK284_j hJ506_p))
                    (fun _ hJ497 => by
                      cases second_pass
                      · sym =>
                          fsteps_nogrp
                          ftactic => rfl
                      · obtain ⟨hm_lo, hm_hi⟩ := fc_mask_widx hmbase
                          (by unfold m8NegOff at hcnt; omega : p493.fst.toNat < 2001)
                        have hwi5 : (mask_off + (p493.fst >>> (5 : BitVec 32))).toNat =
                            (mask_off + (p493.fst >>> 5#32)).toNat := rfl
                        have hi_m : (BitVec.setWidth 64 (mask_off + (p493.fst >>> (5 : BitVec 32)))
                            * 4#64).toNat / 4 =
                            (mask_off + (p493.fst >>> (5 : BitVec 32))).toNat :=
                          fc_idx32_div4 _ (by omega)
                        have hl_m : (mask_off + (p493.fst >>> (5 : BitVec 32))).toNat <
                            scr1.length := by omega
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              change cnt.toNat - (pl.2.2.2.2.2.fst + 1#32).toNat <
                                cnt.toNat - pl.2.2.2.2.2.fst.toNat
                              rw [hj1]; omega
                          · ftactic =>
                              refine ⟨tmp1, exp1, tmk1, scr1, ?_,
                                h1, h2, h3, h4, h5, htp1, hex1, htm1, hs1,
                                hr1, hc1, hsm1, hp0, hp1, hm1⟩
                              change (pl.2.2.2.2.2.fst + 1#32).toNat ≤ cnt.toNat; rw [hj1]; omega
                          · ftactic => rfl))
            (fun _ hJ493 => by
              cases second_pass
              · sym =>
                  fsteps_nogrp
                  ftactic => exact ⟨hj_lt, rfl⟩
              · sym =>
                  fsteps_nogrp
                  ftactic => exact ⟨by bv_omega, rfl⟩)
      · ftactic =>
          exact hK284 pl.fst pl.snd.fst pl.snd.snd.fst pl.snd.snd.snd.fst triv_unit
            pl.snd.snd.snd.snd.fst pl.2.2.2.2.2.fst tmp1 exp1 tmk1 scr1 m1
            htp1 hex1 htm1 hs1 h1 h2 h3 h4 h5 htriv hr1 hc1 hsm1 hp0 hp1 hm1

end LeanQbe.T.Examples.Kissat.Proofs.Definition
