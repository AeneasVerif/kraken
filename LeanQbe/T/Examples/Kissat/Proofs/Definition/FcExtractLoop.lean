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
import LeanQbe.T.Examples.Kissat.Proofs.Definition.KittenScrOff
import LeanQbe.T.Examples.Kissat.Proofs.Definition.RegBounds
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.HeadRules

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
open FC.Head
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 1. C0 Expression Abbreviations -/

@[expose] public noncomputable def fcCopyClauseFinishExpr (scrPtr : BitVec 64)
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

@[expose] public noncomputable def fcCopyClauseExpr (tmpPtr scrPtr : BitVec 64)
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
      (fcCopyClauseFinishExpr scrPtr o_cl_off o_cl_meta o_cl_aux o_cl_units
        nc alen n_units triv_unit eid csz ab K506 nv')) Blocks.nil)
  fun Js => Expr.jump Js.fst (Arg.imm 0, ())

@[expose] public noncomputable def fcScanLargeExpr (hp tmpPtr arPtr expPtr tmkPtr : BitVec 64)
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

@[expose] public noncomputable def fcLargeBranchExpr
    (hp tmpPtr arPtr expPtr tmkPtr scrPtr : BitVec 64)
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

@[expose] public noncomputable def fcInnerLoopExpr
    (hp tmpPtr arPtr expPtr tmkPtr scrPtr : BitVec 64)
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

/-! ## 2. Pure Micro-Helpers for Scratch Regions, `BitVec`, & Arena Loads -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h

private theorem wp_loop_m {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (μ : Tup Val ts → Nat) (Inv : Tup Val ts → Mem 64 → Prop)
    (hentry : ∀ J : Cont ts, (∀ xs m', Inv xs m' → J xs m') → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs m', Inv xs m' →
      (∀ ys m'', μ ys < μ xs → Inv ys m'' → J ys m'') →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here xs) m') :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  wp_loop_group (fun n xs m' => μ xs = n ∧ Inv xs m')
    (fun J _ xs m' ih ⟨hμ, hi⟩ => hbody J xs m' hi fun ys m'' hlt hi' =>
      ih (μ ys) ys m'' (hμ ▸ hlt) ⟨rfl, hi'⟩)
    (fun J hJ => hentry J fun xs m' hi => hJ (μ xs) xs m' ⟨rfl, hi⟩)

private theorem n_sub_succ_lt {n a : Nat} (h : a < n) : n - (a + 1) < n - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)

private theorem n_2m_lt_4m {a mv : Nat} (h : a < 2 * mv) : a < 4 * mv :=
  Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right mv (d_true rfl))

private theorem bv32_add1_of_lt {a b : BitVec 32} (h : a.toNat < b.toNat) :
    (a + 1#32).toNat = a.toNat + 1 :=
  scr_bv32_add1 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) b.isLt)

private theorem bv32_zext64_eq_ofNat (x : BitVec 32) :
    x.setWidth 64 = BitVec.ofNat 64 x.toNat :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat])

private theorem ar_add2_load_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {P R : Mem 64 → Prop} {arPtr : BitVec 64} {ar : List (BitVec 32)} {w : BitVec 32}
    {k : BitVec 32 → Expr Val Cont rs} {m : Mem 64}
    (hlt : w.toNat + 2 < ar.length) (hm : (P ⋆ array (t := i32) arPtr ar ⋆ R) m)
    (hk : wp Γ Q X (k (ar[w.toNat + 2]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (Arg.var w, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (Arg.var p1.fst, Arg.imm 2, ())) fun p2 =>
      .let_ (Op.mk (.mul i64) (Arg.var p2.fst, Arg.imm 4, ())) fun p3 =>
      .let_ (Op.mk (.add i64) (Arg.var arPtr, Arg.var p3.fst, ())) fun p4 =>
      .load i32 (Arg.var p4.fst) k) m :=
  head_wp_zext (va := w) rfl (d_true rfl) <|
    head_wp_add (va := w.setWidth 64) (vb := 2#64) rfl rfl <|
    head_wp_mul (va := w.setWidth 64 + 2#64) (vb := 4#64) rfl rfl <|
    head_wp_add (va := arPtr) (vb := (w.setWidth 64 + 2#64) * 4#64) rfl rfl <| by
      have heq : (w.setWidth 64 + 2#64) * 4#64 = BitVec.ofNat 64 (4 * (w.toNat + 2)) := by
        rw [bv32_zext64_eq_ofNat w, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
          ← BitVec.ofNat_add, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
          ← BitVec.ofNat_mul, Nat.mul_comm]
      rw [heq]; exact scr_load_at_wp hlt hm hk

private theorem ar_add3_load_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {P R : Mem 64 → Prop} {arPtr : BitVec 64} {ar : List (BitVec 32)} {w j : BitVec 32}
    {k : BitVec 32 → Expr Val Cont rs} {m : Mem 64}
    (hlt : w.toNat + 3 + j.toNat < ar.length) (hm : (P ⋆ array (t := i32) arPtr ar ⋆ R) m)
    (hk : wp Γ Q X (k (ar[w.toNat + 3 + j.toNat]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (Arg.var w, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (Arg.var p1.fst, Arg.imm 3, ())) fun p2 =>
      .let_ (Op.mk (.zext 32 64) (Arg.var j, ())) fun p3 =>
      .let_ (Op.mk (.add i64) (Arg.var p2.fst, Arg.var p3.fst, ())) fun p4 =>
      .let_ (Op.mk (.mul i64) (Arg.var p4.fst, Arg.imm 4, ())) fun p5 =>
      .let_ (Op.mk (.add i64) (Arg.var arPtr, Arg.var p5.fst, ())) fun p6 =>
      .load i32 (Arg.var p6.fst) k) m :=
  head_wp_zext (va := w) rfl (d_true rfl) <|
    head_wp_add (va := w.setWidth 64) (vb := 3#64) rfl rfl <|
    head_wp_zext (va := j) rfl (d_true rfl) <|
    head_wp_add (va := w.setWidth 64 + 3#64) (vb := j.setWidth 64) rfl rfl <|
    head_wp_mul (va := w.setWidth 64 + 3#64 + j.setWidth 64) (vb := 4#64) rfl rfl <|
    head_wp_add (va := arPtr) (vb := (w.setWidth 64 + 3#64 + j.setWidth 64) * 4#64) rfl rfl <| by
      have heq : (w.setWidth 64 + 3#64 + j.setWidth 64) * 4#64 =
          BitVec.ofNat 64 (4 * (w.toNat + 3 + j.toNat)) := by
        rw [bv32_zext64_eq_ofNat w, bv32_zext64_eq_ofNat j,
          show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl,
          ← BitVec.ofNat_add, ← BitVec.ofNat_add,
          show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
          ← BitVec.ofNat_mul, Nat.mul_comm]
      rw [heq]; exact scr_load_at_wp hlt hm hk

private theorem s3_get_lt29 {scr1 : List (BitVec 32)} {mv nc idx : Nat} {alen csz eid : BitVec 32}
    (hidx : idx < 4224 + 29 * mv) :
    (((scr1.set (4224 + 29 * mv + nc) alen).set
      (4224 + 33 * mv + nc) csz).set (4224 + 37 * mv + nc) eid)[idx]? = scr1[idx]? := by
  rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hidx (k_reg_ge_base 29 37 rfl))),
    List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hidx (k_reg_ge_base 29 33 rfl))),
    List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hidx (Nat.le_add_right _ _)))]

private theorem s3_get_ge41 {scr1 : List (BitVec 32)} {mv nc idx : Nat} {alen csz eid : BitVec 32}
    (hnc : nc < 2 * mv) (hidx : 4224 + 41 * mv ≤ idx) :
    (((scr1.set (4224 + 29 * mv + nc) alen).set
      (4224 + 33 * mv + nc) csz).set (4224 + 37 * mv + nc) eid)[idx]? = scr1[idx]? := by
  rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (k_reg_lt_base 37 2 41 hnc rfl) hidx)),
    List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (k_reg_lt_base 33 2 41 hnc rfl) hidx)),
    List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (k_reg_lt_base 29 2 41 hnc rfl) hidx))]

private theorem s3_get_old {scr1 : List (BitVec 32)} {mv nc cid : Nat} {alen csz eid : BitVec 32}
    (hnc : nc < 2 * mv) (hcid : cid < nc) :
    let s3 := ((scr1.set (4224 + 29 * mv + nc) alen).set
      (4224 + 33 * mv + nc) csz).set (4224 + 37 * mv + nc) eid
    s3[4224 + 29 * mv + cid]? = scr1[4224 + 29 * mv + cid]? ∧
    s3[4224 + 33 * mv + cid]? = scr1[4224 + 33 * mv + cid]? ∧
    s3[4224 + 37 * mv + cid]? = scr1[4224 + 37 * mv + cid]? := by
  have hc2m := Nat.lt_trans hcid hnc
  have hne := Nat.ne_of_gt hcid
  exact ⟨by rw [List.getElem?_set_ne (k_reg_ne_hi 29 2 37 hc2m rfl),
              List.getElem?_set_ne (k_reg_ne_hi 29 2 33 hc2m rfl),
              List.getElem?_set_ne (k_reg_same_ne hne)],
         by rw [List.getElem?_set_ne (k_reg_ne_hi 33 2 37 hc2m rfl),
              List.getElem?_set_ne (k_reg_same_ne hne),
              List.getElem?_set_ne (k_reg_ne_lo 29 2 33 hnc rfl)],
         by rw [List.getElem?_set_ne (k_reg_same_ne hne),
              List.getElem?_set_ne (k_reg_ne_lo 33 2 37 hnc rfl),
              List.getElem?_set_ne (k_reg_ne_lo 29 2 37 hnc rfl)]⟩

private theorem s3_get_new {scr1 : List (BitVec 32)} {mv nc : Nat} {alen csz eid : BitVec 32}
    (hnc : nc < 2 * mv) (hfit : 4224 + 41 * mv ≤ scr1.length) :
    let s3 := ((scr1.set (4224 + 29 * mv + nc) alen).set
      (4224 + 33 * mv + nc) csz).set (4224 + 37 * mv + nc) eid
    s3[4224 + 29 * mv + nc]? = some alen ∧
    s3[4224 + 33 * mv + nc]? = some csz ∧
    s3[4224 + 37 * mv + nc]? = some eid :=
  ⟨by rw [List.getElem?_set_ne (k_reg_ne_hi 29 2 37 hnc rfl),
        List.getElem?_set_ne (k_reg_ne_hi 29 2 33 hnc rfl),
        List.getElem?_set_self (Nat.lt_of_lt_of_le (k_reg_lt_base 29 2 41 hnc rfl) hfit)],
   by rw [List.getElem?_set_ne (k_reg_ne_hi 33 2 37 hnc rfl),
        List.getElem?_set_self (scr_len_set_lt
          (Nat.lt_of_lt_of_le (k_reg_lt_base 33 2 41 hnc rfl) hfit))],
   by rw [List.getElem?_set_self (scr_len_set_lt (scr_len_set_lt
        (Nat.lt_of_lt_of_le (k_reg_lt_base 37 2 41 hnc rfl) hfit)))]⟩

private theorem fc_eid_dm_ok {side idx : BitVec 32}
    (hside : side = 0#32 ∨ side = 1#32) (hidx : idx.toNat < 2001) :
    let eid := (side <<< (11 : Nat)) ||| idx
    (eid.toNat < 4096 ∧ (eid &&& 2047#32).toNat < 2001) ∧
    eid.toNat / 2048 = side.toNat ∧ eid.toNat % 2048 = idx.toNat := by
  have h2048 : idx.toNat < 2048 := Nat.lt_trans hidx (d_true rfl)
  have hand_mod : ∀ x : BitVec 32, (x &&& 2047#32).toNat = x.toNat % 2048 := fun x => by
    rw [BitVec.toNat_and, show (2047#32 : BitVec 32).toNat = 2 ^ 11 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  rcases hside with rfl | rfl
  · have heq : ((0#32 : BitVec 32) <<< (11 : Nat)) ||| idx = idx := BitVec.zero_or
    dsimp only; rw [heq, hand_mod, Nat.mod_eq_of_lt h2048, Nat.div_eq_of_lt h2048]
    exact ⟨⟨Nat.lt_trans hidx (d_true rfl), hidx⟩, rfl, rfl⟩
  · have hor : ((1#32 <<< (11 : Nat)) ||| idx).toNat = 2048 + idx.toNat := by
      rw [BitVec.toNat_or, show (1#32 <<< (11 : Nat) : BitVec 32).toNat = 2 ^ 11 * 1 from rfl,
        (Nat.two_pow_add_eq_or_of_lt (i := 11) h2048 1).symm]
    have hdiv : (2048 + idx.toNat) / 2048 = 1 := by
      rw [Nat.add_comm, Nat.add_div_right _ (d_true rfl : 0 < 2048),
        Nat.div_eq_of_lt h2048, Nat.zero_add]
    have hmod : (2048 + idx.toNat) % 2048 = idx.toNat := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt h2048]
    dsimp only; rw [hand_mod, hor, hdiv, hmod]
    exact ⟨⟨Nat.lt_trans (Nat.add_lt_add_left hidx 2048) (d_true rfl), hidx⟩, rfl, rfl⟩

/-! ## 3. Large Clause Branch & Inner Loop WP Lemmas -/

private theorem fc_copy_clause_cls_ok {mv_s nc alen csz eid : BitVec 32} {nu_n pu_n : Nat}
    {scr scr1 scr2 : List (BitVec 32)}
    (hnc_lt : nc.toNat < 2 * mv_s.toNat)
    (hpu_le : pu_n ≤ nc.toNat + 1) (hlen1 : scr1.length = scr.length)
    (hfit : 4224 + 41 * mv_s.toNat ≤ scr.length)
    (hnc1 : (nc + 1#32).toNat = nc.toNat + 1)
    (hal1 : (alen + csz).toNat = alen.toNat + csz.toNat)
    (hcsz_and : (csz &&& 65535#32).toNat = csz.toNat)
    (hcsz_lrn : (csz &&& 1073741824#32) = 0#32)
    (heid : eid.toNat < 4096 ∧ (eid &&& 2047#32).toNat < 2001)
    (hcls : FcClsOk mv_s.toNat nc.toNat alen.toNat nu_n scr)
    (hag1 : ∀ idx, idx < 4224 + 47 * mv_s.toNat → scr1[idx]? = scr[idx]?)
    (heq2 : ∀ idx, idx < 4224 + 41 * mv_s.toNat →
      scr2[idx]? = (((scr1.set (4224 + 29 * mv_s.toNat + nc.toNat) alen).set
        (4224 + 33 * mv_s.toNat + nc.toNat) csz).set
        (4224 + 37 * mv_s.toNat + nc.toNat) eid)[idx]?) :
    FcClsOk mv_s.toNat (nc + 1#32).toNat (alen + csz).toNat pu_n scr2 := by
  refine ⟨by rw [hnc1]; exact Nat.succ_le_of_lt (n_2m_lt_4m hnc_lt),
    fun cid hcid => ?_, by rw [hnc1]; exact hpu_le⟩
  rw [hnc1] at hcid
  have hc2m : cid < 2 * mv_s.toNat := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hcid) hnc_lt
  dsimp only
  rw [heq2 _ (k_reg_lt_base 29 2 41 hc2m rfl), heq2 _ (k_reg_lt_base 33 2 41 hc2m rfl),
    heq2 _ (k_reg_lt_base 37 2 41 hc2m rfl)]
  by_cases hcur : cid < nc.toNat
  · have hc0 := hcls.2.1 cid hcur
    obtain ⟨h1, h2, h3⟩ := s3_get_old (scr1 := scr1) (alen := alen) (csz := csz) (eid := eid)
      hnc_lt hcur
    rw [h1, h2, h3, hag1 _ (k_reg_lt_base 29 2 47 hc2m rfl),
      hag1 _ (k_reg_lt_base 33 2 47 hc2m rfl), hag1 _ (k_reg_lt_base 37 2 47 hc2m rfl), hal1]
    exact ⟨Nat.le_trans hc0.1 (Nat.le_add_right _ _), hc0.2.1, hc0.2.2.1, hc0.2.2.2⟩
  · have heq := n_eq_of_lt_succ hcid hcur; subst heq
    obtain ⟨h1, h2, h3⟩ := s3_get_new (scr1 := scr1) (alen := alen) (csz := csz) (eid := eid)
      hnc_lt (hlen1.symm ▸ hfit)
    rw [h1, h2, h3, Option.getD_some, Option.getD_some, Option.getD_some, hal1, hcsz_and]
    exact ⟨Nat.le_refl _, hcsz_lrn, heid.1, heid.2⟩

private theorem fc_copy_clause_sem_ok {ar tmp exp scr scr1 scr2 scr0 : List (BitVec 32)}
    {v_var np nn mv_n nv_n nc_n al_n nu_n pu_n : Nat}
    {nc alen csz eid : BitVec 32}
    (hnc_lt : nc_n < 2 * mv_n)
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
  have har_prev : ∀ {off sz k}, off + sz ≤ al_n → k < sz →
      scr2[4224 + 47 * mv_n + off + k]? = scr[4224 + 47 * mv_n + off + k]? :=
    fun {off _ k} hle hk => by
    have hok : off + k < al_n := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hle
    rw [heq2_ar _ (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)),
      hag1_ar _ (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        (Nat.add_assoc (4224 + 47 * mv_n) off k ▸ Nat.add_lt_add_left hok _)]
  have hget_old : ∀ cid < nc_n,
      scr2[4224 + 29 * mv_n + cid]? = scr[4224 + 29 * mv_n + cid]? ∧
      scr2[4224 + 33 * mv_n + cid]? = scr[4224 + 33 * mv_n + cid]? ∧
      scr2[4224 + 37 * mv_n + cid]? = scr[4224 + 37 * mv_n + cid]? := fun cid hcid => by
    have hc2m := Nat.lt_trans hcid hnc_lt
    obtain ⟨h1, h2, h3⟩ := s3_get_old (scr1 := scr1) (alen := alen) (csz := csz) (eid := eid)
      hnc_lt hcid
    exact ⟨by rw [heq2_lo _ (k_reg_lt_base 29 2 41 hc2m rfl), h1,
                hag1 _ (k_reg_lt_base 29 2 47 hc2m rfl)],
           by rw [heq2_lo _ (k_reg_lt_base 33 2 41 hc2m rfl), h2,
                hag1 _ (k_reg_lt_base 33 2 47 hc2m rfl)],
           by rw [heq2_lo _ (k_reg_lt_base 37 2 41 hc2m rfl), h3,
                hag1 _ (k_reg_lt_base 37 2 47 hc2m rfl)]⟩
  have hget_new :
      scr2[4224 + 29 * mv_n + nc_n]? = some alen ∧
      scr2[4224 + 33 * mv_n + nc_n]? = some csz ∧
      scr2[4224 + 37 * mv_n + nc_n]? = some eid := by
    obtain ⟨h1, h2, h3⟩ := s3_get_new (scr1 := scr1) (alen := alen) (csz := csz) (eid := eid)
      hnc_lt (hlen1.symm ▸ hfit)
    exact ⟨by rw [heq2_lo _ (k_reg_lt_base 29 2 41 hnc_lt rfl), h1],
           by rw [heq2_lo _ (k_reg_lt_base 33 2 41 hnc_lt rfl), h2],
           by rw [heq2_lo _ (k_reg_lt_base 37 2 41 hnc_lt rfl), h3]⟩
  refine ⟨fun cid hcid => ?_, fun c1 c2 h12 h2 => ?_, fun ui hui => ?_⟩
  · by_cases hcur : cid < nc_n
    · have hc0 := hcls.2.1 cid hcur
      have hs0 := hsem.1 cid hcur
      have ⟨h1, h2, h3⟩ := hget_old cid hcur
      dsimp only at hc0 hs0 ⊢
      rw [h1, h2, h3]
      refine ⟨fun k hk => ?_, hs0.2.1, hs0.2.2.1, hs0.2.2.2.1, ?_⟩
      · rw [har_prev hc0.1 hk]; exact hs0.1 k hk
      · let ec := (scr[4224 + 37 * mv_n + cid]?.getD 0#32).toNat
        by_cases hb : (scr0[if ec / 2048 = 0 then ec % 2048
            else m8NegOff + ec % 2048]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32
        · have hmb := hs0.2.2.2.2; rw [ite_eq_left hb] at hmb; rw [ite_eq_left hb]
          refine ⟨hmb.1, ?_⟩
          have h0 := har_prev hc0.1 (hmb.1 ▸ Nat.zero_lt_one)
          rw [Nat.add_zero] at h0; rw [h0]; exact hmb.2
        · have hmb := hs0.2.2.2.2; rw [ite_eq_right hb] at hmb; rw [ite_eq_right hb]
          intro l hl
          rcases hmb l hl with rfl | ⟨k, hk, hval⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨k, hk, by rw [har_prev hc0.1 hk]; exact hval⟩
    · have heq := n_eq_of_lt_succ hcid hcur; subst heq
      dsimp only
      rw [hget_new.1, hget_new.2.1, hget_new.2.2,
        Option.getD_some, Option.getD_some, Option.getD_some, hal_eq, hcsz_and]
      have hge47 : ∀ k, 4224 + 47 * mv_n ≤ 4224 + 47 * mv_n + al_n + k :=
        fun _ => Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      refine ⟨fun k hk => by rw [heq2_ar _ (hge47 k), hcp1 k hk]; exact htmp_lt k hk,
        heid_sem.1, heid_sem.2.1, heid_sem.2.2.1, ?_⟩
      rw [ite_eq_right (Classical.not_not.mpr heid_sem.2.2.2)]
      intro l hl
      rcases htmp_map l hl with rfl | ⟨k, hk, hval⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨k, hk, by rw [heq2_ar _ (hge47 k), hcp1 k hk]; exact hval⟩
  · have hc1 : c1 < nc_n := Nat.lt_of_lt_of_le h12 (Nat.le_of_lt_succ h2)
    have ⟨h1, h2', _⟩ := hget_old c1 hc1
    rw [h1, h2']
    by_cases hc2 : c2 < nc_n
    · rw [(hget_old c2 hc2).1]; exact hsem.2.1 c1 c2 h12 hc2
    · have heq := n_eq_of_lt_succ h2 hc2; subst heq
      rw [hget_new.1, Option.getD_some, hal_eq]; exact (hcls.2.1 c1 hc1).1
  · rw [heq2_un ui hui]
    by_cases hu : ui < nu_n
    · rw [ite_eq_left hu]
      obtain ⟨hlt, hsz⟩ := hsem.2.2 ui hu
      exact ⟨Nat.lt_succ_of_lt hlt, by rw [(hget_old _ hlt).2.1]; exact hsz⟩
    · rw [ite_eq_right hu, Option.getD_some, hnc_eq]
      dsimp only
      rw [hget_new.2.1, Option.getD_some, hcsz_and]
      have hcsz1 : csz = 1#32 := by
        by_cases h1 : csz = 1#32
        · exact h1
        · rw [ite_eq_right h1] at hpu_eq; exact absurd (hpu_eq ▸ hui) hu
      exact ⟨Nat.lt_succ_self nc_n, by rw [hcsz1]; rfl⟩

private theorem fc_copy_clause_finish_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {K506 : Cont [i32, i32, i32, i32, i32, Ty.bool]} {nv' : BitVec 32}
    {tmpPtr scrPtr : BitVec 64} {ar tmp exp scr scr1 scr0 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m1 : Mem 64} {v_var np nn : Nat}
    {mv_s acap_s o_cl_off o_cl_meta o_cl_aux o_cl_units : BitVec 32}
    {nc alen n_units triv_unit eid csz : BitVec 32} {ab : Bool}
    (hcap : 4224 + 47 * mv_s.toNat + acap_s.toNat ≤ scr.length)
    (hlen1 : scr1.length = scr.length)
    (hnc_lt : nc.toNat < 2 * mv_s.toNat) (hnu_le : n_units.toNat ≤ nc.toNat)
    (hnc1 : (nc + 1#32).toNat = nc.toNat + 1)
    (hal1 : (alen + csz).toNat = alen.toNat + csz.toNat)
    (hnu1 : (n_units + 1#32).toNat = n_units.toNat + 1)
    (ha_of : (o_cl_off + nc).toNat = 4224 + 29 * mv_s.toNat + nc.toNat)
    (ha_mt : (o_cl_meta + nc).toNat = 4224 + 33 * mv_s.toNat + nc.toNat)
    (ha_ax : (o_cl_aux + nc).toNat = 4224 + 37 * mv_s.toNat + nc.toNat)
    (ha_un : (o_cl_units + n_units).toNat = 4224 + 41 * mv_s.toNat + n_units.toNat)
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
  unfold fcCopyClauseFinishExpr
  have hfit47 : 4224 + 47 * mv_s.toNat ≤ scr1.length :=
    hlen1.symm ▸ Nat.le_trans (Nat.le_add_right _ _) hcap
  have hfit41 : 4224 + 41 * mv_s.toNat ≤ scr.length :=
    Nat.le_trans (k_base_le_base 41 47 rfl) (hlen1 ▸ hfit47)
  have hnu_lt : n_units.toNat < 2 * mv_s.toNat := Nat.lt_of_le_of_lt hnu_le hnc_lt
  refine scr_off_store_wp ha_of (k_reg_lt_len0 29 2 hnc_lt hfit47 rfl) hm1 fun m2 hm2 =>
    scr_off_store_wp ha_mt (scr_len_set_lt (k_reg_lt_len0 33 2 hnc_lt hfit47 rfl)) hm2
      fun m3 hm3 =>
    scr_off_store_wp ha_ax
      (scr_len_set_lt (scr_len_set_lt (k_reg_lt_len0 37 2 hnc_lt hfit47 rfl))) hm3 fun m4 hm4 => ?_
  refine wp_join_group (ts := [i32])
    (fun pu m_u => ∃ scr2 : List (BitVec 32),
      scr2.length = scr.length ∧
      (∀ idx, idx < 4224 + 29 * mv_s.toNat → scr2[idx]? = scr[idx]?) ∧
      FcClsOk mv_s.toNat (nc + 1#32).toNat (alen + csz).toNat pu.fst.toNat scr2 ∧
      FcSemClsOk ar scr0 v_var np nn mv_s.toNat nv'.toNat
        (nc + 1#32).toNat pu.fst.toNat exp scr2 ∧
      pu.fst.toNat = (if csz = 1#32 then n_units.toNat + 1 else n_units.toNat) ∧
      (array (t := i32) tmpPtr tmp ⋆ array (t := i32) scrPtr scr2 ⋆ R) m_u)
    (fun _ pu m_u ⟨scr2, hl2, hag2, hcls2, hsem2, hpu2, hm_u⟩ => by
      rw [Blocks.get_here]
      exact head_wp_add rfl rfl <| head_wp_add rfl rfl <|
        head_wp_jump rfl rfl (hK scr2 pu.fst m_u hl2 hag2 hcls2 hsem2 hpu2 hm_u))
    (fun _ hJ1 => scr_jnz_eq_imm (fun hcsz1 => ?_) (fun hcsz_ne => ?_))
  · have hcsz1' : csz = 1#32 := hcsz1
    refine scr_off_store_wp ha_un
      (scr_len_set_lt (scr_len_set_lt (scr_len_set_lt (k_reg_lt_len0 41 2 hnu_lt hfit47 rfl))))
      hm4 fun m5 hm5 => head_wp_add rfl rfl <| head_wp_jump rfl rfl
        (hJ1 (n_units + 1#32, ()) m5 ⟨_, ?_, ?_, ?_, ?_,
          by dsimp only; rw [ite_eq_left hcsz1']; exact hnu1, hm5⟩)
    · rw [List.length_set, List.length_set, List.length_set, List.length_set, hlen1]
    · intro idx hix
      rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hix (k_reg_ge_base 29 41 rfl))),
        s3_get_lt29 hix, hag1 idx (Nat.lt_of_lt_of_le hix (k_base_le_base 29 47 rfl))]
    · exact fc_copy_clause_cls_ok hnc_lt (by dsimp only; rw [hnu1]; exact Nat.succ_le_succ hnu_le)
        hlen1 hfit41 hnc1 hal1 hcsz_and hcsz_lrn heid hcls hag1 fun idx hix =>
          List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hix (Nat.le_add_right _ _)))
    · dsimp only; rw [hnc1, hnu1]
      exact fc_copy_clause_sem_ok hnc_lt hfit41 hlen1 rfl rfl hcsz_and (by rw [ite_eq_left hcsz1'])
        heid_sem htmp_lt htmp_map hcls hsem hag1 hag1_ar hcp1
        (fun _ hix => List.getElem?_set_ne
          (Nat.ne_of_gt (Nat.lt_of_lt_of_le hix (Nat.le_add_right _ _))))
        (fun ui hui => by
          by_cases hu : ui < n_units.toNat
          · rw [ite_eq_left hu, List.getElem?_set_ne (k_reg_same_ne (Nat.ne_of_gt hu)),
              s3_get_ge41 hnc_lt (Nat.le_add_right _ _),
              hag1 _ (k_reg_lt_base 41 2 47 (Nat.lt_trans hu hnu_lt) rfl)]
          · have heq := n_eq_of_lt_succ hui hu; subst heq
            rw [ite_eq_right hu, List.getElem?_set_self (scr_len_set_lt (scr_len_set_lt
              (scr_len_set_lt (k_reg_lt_len0 41 2 hnu_lt hfit47 rfl))))])
        (fun _ hix => by
          rw [List.getElem?_set_ne
                (Nat.ne_of_lt (Nat.lt_of_lt_of_le (k_reg_lt_base 41 2 47 hnu_lt rfl) hix)),
            s3_get_ge41 hnc_lt (Nat.le_trans (k_base_le_base 41 47 rfl) hix)])
  · have hcsz_ne' : csz ≠ 1#32 := hcsz_ne
    refine head_wp_jump rfl rfl (hJ1 (n_units, ()) m4
      ⟨_, by rw [List.length_set, List.length_set, List.length_set, hlen1],
      fun idx hix => by
        rw [s3_get_lt29 hix, hag1 idx (Nat.lt_of_lt_of_le hix (k_base_le_base 29 47 rfl))],
      fc_copy_clause_cls_ok hnc_lt (Nat.le_succ_of_le hnu_le) hlen1 hfit41 hnc1 hal1 hcsz_and
        hcsz_lrn heid hcls hag1 (fun _ _ => rfl), ?_,
      by dsimp only; rw [ite_eq_right hcsz_ne'], hm4⟩)
    dsimp only; rw [hnc1]
    exact fc_copy_clause_sem_ok hnc_lt hfit41 hlen1 rfl rfl hcsz_and
      (by rw [ite_eq_right hcsz_ne'])
      heid_sem htmp_lt htmp_map hcls hsem hag1 hag1_ar hcp1 (fun _ _ => rfl)
      (fun ui hui => by
        rw [ite_eq_left hui, s3_get_ge41 hnc_lt (Nat.le_add_right _ _),
          hag1 _ (k_reg_lt_base 41 2 47 (Nat.lt_trans hui hnu_lt) rfl)])
      (fun _ hix => s3_get_ge41 hnc_lt (Nat.le_trans (k_base_le_base 41 47 rfl) hix))

private theorem fc_copy_clause_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {K506 : Cont [i32, i32, i32, i32, i32, Ty.bool]} {nv' : BitVec 32}
    {tmpPtr scrPtr : BitVec 64} {ar tmp exp scr scr0 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {v_var np nn : Nat}
    {mv_s acap_s o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena : BitVec 32}
    {nc alen n_units triv_unit eid csz : BitVec 32} {ab : Bool}
    (_hmv_lo : 256 ≤ mv_s.toNat) (hmv_hi : mv_s.toNat ≤ 8192)
    (hcap : 4224 + 47 * mv_s.toNat + acap_s.toNat ≤ scr.length)
    (hscr_lt : scr.length < 2 ^ 30)
    (hoff_off : o_cl_off = 4224#32 + 29#32 * mv_s)
    (hoff_meta : o_cl_meta = 4224#32 + 33#32 * mv_s)
    (hoff_aux : o_cl_aux = 4224#32 + 37#32 * mv_s)
    (hoff_units : o_cl_units = 4224#32 + 41#32 * mv_s)
    (hoff_ar : o_arena = 4224#32 + 47#32 * mv_s)
    (_hcsz_pos : 1 ≤ csz.toNat) (hcsz_tmp : csz.toNat ≤ tmp.length) (hcsz_16 : csz.toNat ≤ 65535)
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
  unfold fcCopyClauseExpr
  have hfit0 : 4224 + 47 * mv_s.toNat ≤ scr.length := Nat.le_trans (Nat.le_add_right _ _) hcap
  have hnu_lt : n_units.toNat < 2 * mv_s.toNat := Nat.lt_of_le_of_lt hnu_le hnc_lt
  have h29 : o_cl_off.toNat = 4224 + 29 * mv_s.toNat := hoff_off ▸ fc_off_mul hmv_hi (d_true rfl)
  have h33 : o_cl_meta.toNat = 4224 + 33 * mv_s.toNat := hoff_meta ▸ fc_off_mul hmv_hi (d_true rfl)
  have h37 : o_cl_aux.toNat = 4224 + 37 * mv_s.toNat := hoff_aux ▸ fc_off_mul hmv_hi (d_true rfl)
  have h41 : o_cl_units.toNat = 4224 + 41 * mv_s.toNat :=
    hoff_units ▸ fc_off_mul hmv_hi (d_true rfl)
  have h47 : o_arena.toNat = 4224 + 47 * mv_s.toNat := hoff_ar ▸ fc_off_mul hmv_hi (d_true rfl)
  have hnc1 : (nc + 1#32).toNat = nc.toNat + 1 := scr_bv32_add1 (n_succ_lt_u32 2 hnc_lt hmv_hi rfl)
  have hnu1 : (n_units + 1#32).toNat = n_units.toNat + 1 :=
    scr_bv32_add1 (n_succ_lt_u32 2 hnu_lt hmv_hi rfl)
  have hal1 : (alen + csz).toNat = alen.toNat + csz.toNat :=
    scr_bv32_add (n_le_u32 (Nat.le_trans hal_add (Nat.le_trans (Nat.le_add_left _ _) hcap)) hscr_lt)
  have ha_of := scr_base_add_lt h29 (k_reg_lt_len0 29 2 hnc_lt hfit0 rfl) hscr_lt
  have ha_mt := scr_base_add_lt h33 (k_reg_lt_len0 33 2 hnc_lt hfit0 rfl) hscr_lt
  have ha_ax := scr_base_add_lt h37 (k_reg_lt_len0 37 2 hnc_lt hfit0 rfl) hscr_lt
  have ha_un := scr_base_add_lt h41 (k_reg_lt_len0 41 2 hnu_lt hfit0 rfl) hscr_lt
  have hcsz_and : (csz &&& 65535#32).toNat = csz.toNat := by
    rw [BitVec.toNat_and, show (65535#32 : BitVec 32).toNat = 2 ^ 16 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hcsz_16)]
  have hcsz_lrn : (csz &&& 1073741824#32) = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0#32 : BitVec 32).toNat = 0 from rfl,
      show (1073741824#32 : BitVec 32).toNat = 2 ^ 30 from rfl]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hk : 30 = k
    · subst hk
      simp [Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt hcsz_16 (d_true rfl : 65535 < 2 ^ 30))]
    · simp [hk]
  refine wp_loop_m (fun p : Tup Val [i32] => csz.toNat - p.fst.toNat)
    (fun p m1 => ∃ scr1 : List (BitVec 32),
      p.fst.toNat ≤ csz.toNat ∧ scr1.length = scr.length ∧
      (∀ idx, idx < 4224 + 47 * mv_s.toNat → scr1[idx]? = scr[idx]?) ∧
      (∀ idx, 4224 + 47 * mv_s.toNat ≤ idx → idx < 4224 + 47 * mv_s.toNat + alen.toNat →
        scr1[idx]? = scr[idx]?) ∧
      (∀ k < p.fst.toNat, scr1[4224 + 47 * mv_s.toNat + alen.toNat + k]? = tmp[k]?) ∧
      (array (t := i32) tmpPtr tmp ⋆ array (t := i32) scrPtr scr1 ⋆ R) m1)
    (fun _ hJ => head_wp_jump rfl rfl (hJ (0#32, ()) m ⟨scr, Nat.zero_le _, rfl, fun _ _ => rfl,
      fun _ _ _ => rfl, fun _ hk => absurd hk (Nat.not_lt_zero _), hm⟩)) ?_
  rintro _ p m1 ⟨scr1, hp_le, hlen1, hag1, hag1_ar, hcp1, hm1⟩ ih
  rw [Blocks.get_here]
  refine scr_jnz_ult (fun hp_lt => ?_) (fun hp_ge => ?_)
  · have hp1 := bv32_add1_of_lt hp_lt
    have hp_tmp : p.fst.toNat < tmp.length := Nat.lt_of_lt_of_le hp_lt hcsz_tmp
    have hlt_ar : 4224 + 47 * mv_s.toNat + alen.toNat + p.fst.toNat < scr.length :=
      k_ar2_lt_len (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hp_lt _) hal_add) hcap
    have ha_ar := scr_base_add2_lt h47 hlt_ar hscr_lt
    refine scr_add2_ptr_wp ha_ar <| scr_ptr_wp (n := p.fst.toNat) rfl <|
      wp_load_array (t := i32) (d_true rfl) rfl hp_tmp (by rwa [sep_assoc] at hm1) <|
      scr_store_at_wp (hlen1.symm ▸ hlt_ar) hm1 fun m2 hm2 =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl (ih (p.fst + 1#32, ()) m2
        (by dsimp only; rw [hp1]; exact n_sub_succ_lt hp_lt)
        ⟨_, by dsimp only; rw [hp1]; exact Nat.succ_le_of_lt hp_lt,
          by rw [List.length_set, hlen1],
          fun idx hix => by
            rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hix
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))), hag1 idx hix],
          fun idx h1 h2 => by
            rw [List.getElem?_set_ne
              (Nat.ne_of_gt (Nat.lt_of_lt_of_le h2 (Nat.le_add_right _ _))), hag1_ar idx h1 h2],
          fun k hk => by
            dsimp only at hk; rw [hp1] at hk
            by_cases hkp : k < p.fst.toNat
            · rw [List.getElem?_set_ne (k_reg_same_ne (Nat.ne_of_gt hkp)), hcp1 k hkp]
            · have heq := n_eq_of_lt_succ hk hkp; subst heq
              rw [List.getElem?_set_self (hlen1.symm ▸ hlt_ar), List.getElem?_eq_getElem hp_tmp],
          hm2⟩)
  · have hpeq : p.fst.toNat = csz.toNat := Nat.le_antisymm hp_le hp_ge
    rw [hpeq] at hcp1
    exact fc_copy_clause_finish_wp hcap hlen1 hnc_lt hnu_le hnc1 hal1 hnu1
      ha_of ha_mt ha_ax ha_un hcsz_and hcsz_lrn heid heid_sem
      htmp_lt htmp_map hcls hsem hag1 hag1_ar hcp1 hm1 hK

private theorem fc_scan_lit_map {exp2 : List (BitVec 32)} {j : Nat} {kl ldv : BitVec 32}
    (hkl : kl.toNat = 2 * j + ldv.toNat % 2)
    (hj_exp : (exp2[j]?.getD 0#32).toNat = (ldv >>> (1 : Nat)).toNat) :
    2 * (exp2[kl.toNat / 2]?.getD 0#32).toNat + kl.toNat % 2 = ldv.toNat := by
  have hm2 : ldv.toNat % 2 < 2 := Nat.mod_lt _ (d_true rfl)
  have hd : kl.toNat / 2 = j := by
    rw [hkl, Nat.mul_add_div (d_true rfl : 0 < 2), Nat.div_eq_of_lt hm2, Nat.add_zero]
  have hm : kl.toNat % 2 = ldv.toNat % 2 := by rw [hkl, Nat.mul_add_mod, Nat.mod_eq_of_lt hm2]
  rw [hd, hm, hj_exp, scr_bv32_lshr1_nat, Nat.div_add_mod]

private theorem fc_scan_large_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {Js_713 : Cont [i32, Ty.bool, i32, i32]}
    {hp : BitVec 64} {h : FullHdr}
    {tmp ar exp tmk : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {mv_s max_csz nv lit_cur w lsz : BitVec 32} {abort_in : Bool}
    (hb : DefHdrBounds h)
    (htmp : tmp.length = h.max_vars.toNat) (_har : ar.length = h.arena_cap.toNat)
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
  unfold fcScanLargeExpr
  have hfit_cl : w.toNat + 3 + lsz.toNat ≤ ar.length := hlsz ▸ hcl.1
  refine wp_loop_m
    (fun pl : Tup Val [i32, i32, i32] => lsz.toNat - pl.snd.snd.fst.toNat)
    (fun pl m1 => ∃ tmp1 exp1 tmk1 : List (BitVec 32),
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
    (fun _ hJ => head_wp_jump rfl rfl (hJ (nv, 0#32, 0#32, ()) m
      ⟨tmp, exp, tmk, Nat.zero_le _, Nat.le_refl _, hnv_le, hnv_cv, Nat.zero_le _,
        htmp, hexp, htmk, fun _ _ => rfl, htreg,
        fun _ hk => absurd hk (Nat.not_lt_zero _),
        fun _ hk => absurd hk (Nat.not_lt_zero _), hm⟩)) ?_
  rintro _ pl m1 ⟨tmp1, exp1, tmk1, hm_le, hnv1_ge, hnv1_le, hnv1_cv, hcsz1_le,
    htp1, hex1, htm1, hexp1_pr, hreg1, htl1, hmp1, hm1⟩ ih
  rw [Blocks.get_here]
  refine scr_jnz_ult (fun hm_lt => ?_) (fun hm_ge => ?_)
  · have hm1_inc := bv32_add1_of_lt hm_lt
    have hl_ar : w.toNat + 3 + pl.snd.snd.fst.toNat < ar.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hm_lt _) hfit_cl
    have hm1_ar : ((Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp1) ⋆
        array (t := i32) h.arena ar ⋆ (array (t := i32) h.wsort exp1 ⋆
        array (t := i32) h.tarjan_mark tmk1 ⋆ R)) m1 := by
      simp only [sep_assoc] at hm1 ⊢; exact hm1
    refine ar_add3_load_wp hl_ar hm1_ar ?_
    let ld := ar[w.toNat + 3 + pl.snd.snd.fst.toNat]'hl_ar
    have hl_lit : ld.toNat < 2 * h.cur_vars.toNat := by
      have hc := hcl.2 pl.snd.snd.fst.toNat (hlsz ▸ hm_lt)
      rwa [List.getElem?_eq_getElem hl_ar, Option.getD_some] at hc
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
        exact head_wp_add rfl rfl <| head_wp_jump rfl rfl
          (ih (p8.fst, p8.snd.snd.fst, pl.snd.snd.fst + 1#32, ()) m2
            (by dsimp only; rw [hm1_inc]; exact n_sub_succ_lt hm_lt)
            ⟨tmp2, exp2, tmk2, by dsimp only; rw [hm1_inc]; exact Nat.succ_le_of_lt hm_lt,
              hnv2_ge, ha, hb2, hc, htp2, hex2, htm2, hexp2_pr, hr2, htl2,
              fun idx hidx => hmp2 idx (hm1_inc ▸ hidx), hm2⟩))
      (fun _ hJ1 => scr_jnz_ne (fun _ => ?_) (fun hld_eq => ?_))
    · refine head_wp_lshr_imm rfl rfl ?_
      have hlv_lt : (ld >>> (1 : Nat)).toNat < h.cur_vars.toNat := by
        rw [scr_bv32_lshr1_nat]; exact n_div2_lt hl_lit
      refine wp_join_group (ts := [i32, Ty.bool])
        (fun p20 m2 => ∃ exp2 tmk2 : List (BitVec 32),
          pl.fst.toNat ≤ p20.fst.toNat ∧
          p20.fst.toNat ≤ mv_s.toNat ∧ p20.fst.toNat ≤ 2 * h.cur_vars.toNat ∧
          exp2.length = 2 * h.max_vars.toNat ∧ tmk2.length = 2 * h.max_vars.toNat ∧
          (∀ k < pl.fst.toNat, exp2[k]? = exp1[k]?) ∧
          tmk2[(ld >>> (1 : Nat)).toNat]?.getD 0#32 ≠ 0#32 ∧
          FcTmkReg p20.fst.toNat h.cur_vars.toNat exp2 tmk2 ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp1 ⋆ array (t := i32) h.arena ar ⋆
            array (t := i32) h.wsort exp2 ⋆ array (t := i32) h.tarjan_mark tmk2 ⋆ R) m2)
        (fun _ p20 m2 ⟨exp2, tmk2, hnv21, ha, hb2, hex2, htm2, hexp21, htnz, hr2, hm2⟩ => by
          rw [Blocks.get_here]
          refine scr_jnz_uge
            (fun _ => head_wp_jump rfl rfl (hK p20.fst true pl.snd.fst pl.snd.snd.fst
              tmp1 exp2 tmk2 m2 htp1 hex2 htm2 (Nat.le_trans hnv1_ge hnv21) ha hb2 hcsz1_le
              (fun k hk => by rw [hexp21 k (Nat.lt_of_lt_of_le hk hnv1_ge), hexp1_pr k hk])
              hr2 (fun h => by cases h) hm2))
            (fun hcsz_lt => ?_)
          have hcsz1_inc := bv32_add1_of_lt hcsz_lt
          have hcsz_tmp : pl.snd.fst.toNat < tmp1.length :=
            htp1 ▸ Nat.lt_of_lt_of_le hcsz_lt hmax_csz.1
          have hlv_tmk : (ld >>> (1 : Nat)).toNat < tmk2.length :=
            htm2 ▸ Nat.lt_of_lt_of_le hlv_lt
              (Nat.le_trans hb.cur_vars_le (Nat.le_mul_of_pos_left _ (d_true rfl)))
          obtain ⟨j, hj_lt, hj_exp, hj_tmk⟩ := hr2.2.2 _ hlv_lt htnz
          rw [List.getElem?_eq_getElem hlv_tmk, Option.getD_some] at hj_tmk
          obtain ⟨hkl_eq, hkl_lt⟩ := fc_loc_lit_toNat (l := ld) hj_tmk hj_lt
            (Nat.le_trans ha hmv_hi)
          have hm2_s : ((Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp1 ⋆
              array (t := i32) h.arena ar ⋆ array (t := i32) h.wsort exp2 ⋆
              array (t := i32) h.tarjan_mark tmk2) ⋆ R) m2 := hm2
          have hm2_tmp : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp1 ⋆
              (array (t := i32) h.arena ar ⋆ array (t := i32) h.wsort exp2 ⋆
                array (t := i32) h.tarjan_mark tmk2 ⋆ R)) m2 := by
            simp only [sep_assoc] at hm2 ⊢; exact hm2
          let tv := tmk2[(ld >>> (1 : Nat)).toNat]'hlv_tmk
          let kl := ((tv - 1#32) <<< (1 : Nat)) ||| (ld &&& 1#32)
          refine scr_ptr_wp (n := pl.snd.fst.toNat) rfl <|
            scr_ptr_wp (n := (ld >>> (1 : Nat)).toNat) rfl <|
            scr_load_at_wp hlv_tmk hm2_s <|
            head_wp_sub (va := tv) (vb := 1#32) rfl rfl <|
            head_wp_shl_imm (va := tv - 1#32) (c := 1) rfl rfl <|
            head_wp_and (va := ld) (vb := 1#32) rfl rfl <|
            head_wp_or (va := (tv - 1#32) <<< (1 : Nat)) (vb := ld &&& 1#32) rfl rfl <|
            scr_store_at_wp hcsz_tmp hm2_tmp fun m3 hm3 =>
            head_wp_add rfl rfl <| head_wp_jump rfl rfl
              (hJ1 (p20.fst, p20.snd.fst, pl.snd.fst + 1#32, ()) m3
              ⟨tmp1.set pl.snd.fst.toNat kl, exp2, tmk2, Nat.le_trans hnv1_ge hnv21, ha, hb2,
                by dsimp only; rw [hcsz1_inc]; exact Nat.succ_le_of_lt hcsz_lt,
                by rw [List.length_set, htp1], hex2, htm2,
                fun k hk => by rw [hexp21 k (Nat.lt_of_lt_of_le hk hnv1_ge), hexp1_pr k hk],
                hr2,
                fun k hk => by
                  dsimp only at hk; rw [hcsz1_inc] at hk
                  by_cases hkc : k < pl.snd.fst.toNat
                  · rw [List.getElem?_set_ne (Nat.ne_of_gt hkc)]
                    exact Nat.lt_of_lt_of_le (htl1 k hkc) (n_mul2_le hnv21)
                  · have heq := n_eq_of_lt_succ hk hkc; subst heq
                    rw [List.getElem?_set_self hcsz_tmp, Option.getD_some]; exact hkl_lt,
                fun idx hidx => by
                  by_cases hcur : idx < pl.snd.snd.fst.toNat
                  · rcases hmp1 idx hcur with heq | ⟨k, hk, hval⟩
                    · exact Or.inl heq
                    · refine Or.inr ⟨k, by dsimp only; rw [hcsz1_inc]; exact Nat.lt_succ_of_lt hk,
                        ?_⟩
                      rw [List.getElem?_set_ne (Nat.ne_of_gt hk)]
                      dsimp only at hval ⊢
                      rw [hexp21 _ (n_div2_lt (htl1 k hk))]; exact hval
                  · have heq := n_eq_of_lt_succ hidx hcur; subst heq
                    refine Or.inr ⟨pl.snd.fst.toNat,
                      by dsimp only; rw [hcsz1_inc]; exact Nat.lt_succ_self _, ?_⟩
                    rw [List.getElem?_set_self hcsz_tmp, Option.getD_some,
                      List.getElem?_eq_getElem hl_ar, Option.getD_some]
                    exact fc_scan_lit_map hkl_eq hj_exp,
                by simp only [sep_assoc] at hm3 ⊢; exact hm3⟩))
        (fun _ hJ3 => by
          have hm1_r : (Eq (h.At hp) ⋆ array (t := i32) h.wsort exp1 ⋆
              array (t := i32) h.tarjan_mark tmk1 ⋆
              (array (t := i32) h.tmp_lits tmp1 ⋆ array (t := i32) h.arena ar ⋆ R)) m1 := by fperm
          exact fc_tmk_reg_wp hb hex1 htm1 hmv_hi hnv1_le hnv1_cv hlv_lt hreg1 hm1_r
            (head_wp_jump rfl rfl (hK pl.fst true pl.snd.fst pl.snd.snd.fst tmp1 exp1 tmk1 m1
              htp1 hex1 htm1 hnv1_ge hnv1_le hnv1_cv hcsz1_le hexp1_pr hreg1
              (fun h => by cases h) hm1))
            fun nv' exp2 tmk2 m2 hex2 htm2 hnv21 ha hb2 hexp21 htnz hr2 hm2 =>
              hJ3 (nv', abort_in, ()) m2
                ⟨exp2, tmk2, hnv21, ha, hb2, hex2, htm2, hexp21, htnz, hr2, by fperm⟩)
    · refine head_wp_jump rfl rfl (hJ1 (pl.fst, abort_in, pl.snd.fst, ()) m1
        ⟨tmp1, exp1, tmk1, hnv1_ge, hnv1_le, hnv1_cv, hcsz1_le, htp1, hex1, htm1,
          hexp1_pr, hreg1, htl1, fun idx hidx => ?_, hm1⟩)
      by_cases hcur : idx < pl.snd.snd.fst.toNat
      · exact hmp1 idx hcur
      · have heq := n_eq_of_lt_succ hidx hcur; subst heq
        exact Or.inl (by rw [List.getElem?_eq_getElem hl_ar, Option.getD_some, hld_eq])
  · have hmeq : pl.snd.snd.fst.toNat = lsz.toNat := Nat.le_antisymm hm_le hm_ge
    refine head_wp_jump rfl rfl (hK pl.fst abort_in pl.snd.fst pl.snd.snd.fst
      tmp1 exp1 tmk1 m1 htp1 hex1 htm1 hnv1_ge hnv1_le hnv1_cv hcsz1_le
      hexp1_pr hreg1 (fun _ => ⟨htl1, fun l hl => ?_⟩) hm1)
    obtain ⟨i, hi, _, hget⟩ := fc_defArenaClauseLits_mem hl
    rw [← hlsz, ← hmeq] at hi
    have hp := hmp1 i hi; rwa [hget] at hp

private theorem fc_large_branch_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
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
  unfold fcLargeBranchExpr
  have hcl : GateClauseOk ar h.cur_vars.toNat w.toNat := by
    unfold GateEntryOk at hent
    rwa [ite_eq_right (Classical.not_not.mpr hnbin)] at hent
  have hl2 : w.toNat + 2 < ar.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (d_true rfl) w.toNat)
      (Nat.le_trans (Nat.le_add_right _ _) hcl.1)
  have hm_ar : ((Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp) ⋆ array (t := i32) h.arena ar ⋆
      (array (t := i32) h.wsort exp ⋆ array (t := i32) h.tarjan_mark tmk ⋆
        array (t := i32) h.scratch_buf scr ⋆ R)) m := by simp only [sep_assoc] at hm ⊢; exact hm
  refine ar_add2_load_wp hl2 hm_ar ?_
  have hlsz : (ar[w.toNat + 2]'hl2).toNat = (ar[w.toNat + 2]?.getD 0#32).toNat := by
    rw [List.getElem?_eq_getElem hl2, Option.getD_some]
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
    (fun _ p713 m1 ⟨tmp', exp', tmk', htp', hex', htm', hnv'_ge, hnv'_le, hnv'_cv, hcsz',
        hexp'_pr, hreg', hscan', hm1⟩ => by
      rw [Blocks.get_here]
      have hsem' := fc_semClsOk_mono_nv hsem hnv'_ge hexp'_pr
      have hK_ab : ∀ (tr : BitVec 32) (ab : Bool), FcTrivOk ar scr0 v_var np nn tr →
          K284 (p713.fst, nc, alen, n_units, tr, ab, j1, ()) m1 :=
        fun tr ab htr => hK284 p713.fst nc alen n_units tr ab tmp' exp' tmk' scr m1
          htp' hex' htm' hscr hnv'_le hnv'_cv hnc_le hal_le hnu_le htr hreg' hcls hsem'
          hpre0 hpre1 hm1
      refine head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hK_ab triv_unit p713.snd.fst htriv))
        (fun hab_f => scr_jnz_eq_imm
          (fun hcsz0 => head_wp_jump rfl rfl (hK_ab eid p713.snd.fst fun _ =>
            ⟨heid_sem.1, heid_sem.2.1, heid_sem.2.2.1, heid.2,
              by rw [heid_sem.2.2.2]; exact hnbin, fun l hl => by
                rw [heid_sem.2.2.2] at hl
                rcases (hscan' hab_f).2 l hl with rfl | ⟨_, hk, _⟩
                · exact hlit_cur
                · rw [hcsz0] at hk; exact absurd hk (Nat.not_lt_zero _)⟩))
          (fun hcsz_ne0 => scr_jnz_uge
            (fun _ => head_wp_jump rfl rfl (hK_ab triv_unit true htriv))
            (fun hnc_lt_mv2 => head_wp_add rfl rfl <| scr_jnz_ugt
              (fun _ => head_wp_jump rfl rfl (hK_ab triv_unit true htriv))
              (fun hal_le_cap => ?_))))
      have hsc_lt30 : scr.length < 2 ^ 30 := hscr ▸ Nat.lt_trans hb.scratch_cap_lt (d_true rfl)
      have hcsz_16 : p713.snd.snd.fst.toNat ≤ 65535 := Nat.le_trans hcsz' hmax_csz.2
      have hal_lt30 : alen.toNat < 2 ^ 30 :=
        Nat.lt_of_le_of_lt hal_le (Nat.lt_of_le_of_lt
          (Nat.le_trans (Nat.le_add_left _ _) (hscr.symm ▸ hcap)) hsc_lt30)
      have hal1 : (alen + p713.snd.snd.fst).toNat = alen.toNat + p713.snd.snd.fst.toNat :=
        scr_bv32_add (Nat.lt_trans (Nat.add_lt_add_of_lt_of_le hal_lt30 hcsz_16) (d_true rfl))
      have hal_add : alen.toNat + p713.snd.snd.fst.toNat ≤ acap_s.toNat := hal1 ▸ hal_le_cap
      have hnc_lt : nc.toNat < 2 * mv_s.toNat := hmv2 ▸ hnc_lt_mv2
      have hnc1 := bv32_add1_of_lt hnc_lt_mv2
      have hcsz_pos : 1 ≤ p713.snd.snd.fst.toNat :=
        Nat.pos_of_ne_zero fun h0 => hcsz_ne0 (BitVec.eq_of_toNat_eq h0)
      have hm1_c : (array (t := i32) h.tmp_lits tmp' ⋆ array (t := i32) h.scratch_buf scr ⋆
          (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i32) h.wsort exp' ⋆
            array (t := i32) h.tarjan_mark tmk' ⋆ R)) m1 := by fperm
      refine fc_copy_clause_wp hmv_lo hmv_hi (hscr.symm ▸ hcap) hsc_lt30
        hoff_off hoff_meta hoff_aux hoff_units hoff_ar
        hcsz_pos (htp' ▸ Nat.le_trans hcsz' hmax_csz.1) hcsz_16 hnc_lt hnu_le hal_add heid
        ⟨heid_sem.1, heid_sem.2.1, heid_sem.2.2.1, by rw [heid_sem.2.2.2]; exact hnbin⟩
        (hscan' hab_f).1
        (fun l hl => by
          rw [heid_sem.2.2.2] at hl
          rcases (hscan' hab_f).2 l hl with rfl | h_ex
          · exact Or.inl hlit_cur
          · exact Or.inr h_ex)
        hcls hsem' hm1_c ?_
      intro scr' pu m2 hsc' hag' hcls' hsem2 hpu hm2
      refine hK506 p713.fst (nc + 1#32) (alen + p713.snd.snd.fst) pu triv_unit
        p713.snd.fst tmp' exp' tmk' scr' m2 htp' hex' htm' (hsc'.trans hscr)
        hnv'_le hnv'_cv (by rw [hnc1]; exact Nat.succ_le_of_lt hnc_lt) hal_le_cap
        (by
          rw [hpu, hnc1]
          by_cases h1 : p713.snd.snd.fst = 1#32
          · rw [ite_eq_left h1]; exact Nat.succ_le_succ hnu_le
          · rw [ite_eq_right h1]; exact Nat.le_succ_of_le hnu_le)
        htriv hreg' hcls' hsem2
        (fun i hi => by
          rw [hag' i (Nat.lt_of_lt_of_le hi (Nat.le_trans (d_true rfl) (Nat.le_add_right 4224 _))),
            hpre0 i hi])
        (fun i h1 h2 => by
          rw [hag' i (Nat.lt_of_lt_of_le h2 (Nat.le_trans (d_true rfl) (Nat.le_add_right 4224 _))),
            hpre1 i h1 h2])
        (by fperm))
    (fun _ hJ713 => by
      have hm_s : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
          array (t := i32) h.arena ar ⋆ array (t := i32) h.wsort exp ⋆
          array (t := i32) h.tarjan_mark tmk ⋆
          (array (t := i32) h.scratch_buf scr ⋆ R)) m := by fperm
      exact fc_scan_large_wp hb htmp har hexp htmk hmv_hi hmax_csz hnv_le hnv_cv
        htreg hcl hlsz hm_s fun nv' ab' csz' j' tmp' exp' tmk' m' htp' hex' htm' hnv'_ge ha hb2 hc
          hexp'_pr hr' hsc' hm' =>
        hJ713 (nv', ab', csz', j', ()) m'
          ⟨tmp', exp', tmk', htp', hex', htm', hnv'_ge, ha, hb2, hc, hexp'_pr, hr', hsc',
            by fperm⟩)

/-! ## 4. Inner Extraction Loop WP Lemma -/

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
  unfold fcInnerLoopExpr
  have hmbase : mask_off = 4002#32 ∨ mask_off = 4066#32 :=
    hoff_val.elim (fun h => Or.inl h.2.2) (fun h => Or.inr h.2.2)
  have hoff_bnd : off.toNat + cnt.toNat ≤ m8PosMask := by
    rcases hoff_val with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
    · rw [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.zero_add]
      exact Nat.le_trans hcnt (d_true rfl)
    · rw [show (2001#32 : BitVec 32).toNat = 2001 from rfl]
      exact Nat.le_trans (Nat.add_le_add_left hcnt 2001) (d_true rfl)
  refine wp_loop_m
    (fun pl : Tup Val [i32, i32, i32, i32, Ty.bool, i32] => cnt.toNat - pl.2.2.2.2.2.1.toNat)
    (fun pl m1 =>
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
    (fun _ hJ => head_wp_jump rfl rfl (hJ (nv, nc, alen, n_units, abort_in, 0#32, ()) m
      ⟨tmp, exp, tmk, scr, Nat.zero_le _, hnv_le, hnv_cv, hnc_le, hal_le, hnu_le,
        htmp, hexp, htmk, hscr, htreg, hcls, hsem, hpre0, hpre1, hm⟩)) ?_
  rintro _ pl m1 ⟨tmp1, exp1, tmk1, scr1, _hj_le, h1, h2, h3, h4, h5,
    htp1, hex1, htm1, hs1, hr1, hc1, hsm1, hp0, hp1, hm1⟩ ih
  rw [Blocks.get_here]
  have hK_exit : K284 (pl.fst, pl.snd.fst, pl.snd.snd.fst, pl.snd.snd.snd.fst,
      triv_unit, pl.snd.snd.snd.snd.fst, pl.2.2.2.2.2.fst, ()) m1 :=
    hK284 pl.fst pl.snd.fst pl.snd.snd.fst pl.snd.snd.snd.fst triv_unit pl.snd.snd.snd.snd.fst
      pl.2.2.2.2.2.fst tmp1 exp1 tmk1 scr1 m1 htp1 hex1 htm1 hs1 h1 h2 h3 h4 h5
      htriv hr1 hc1 hsm1 hp0 hp1 hm1
  refine scr_jnz_ult (fun hj_lt => head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl hK_exit)
    (fun _ => ?_)) (fun _ => head_wp_jump rfl rfl hK_exit)
  have hj1 := bv32_add1_of_lt hj_lt
  refine wp_join_group (ts := [i32]) (fun p493 m_i => p493.fst.toNat < cnt.toNat ∧ m_i = m1)
    (fun _ p493 m_i ⟨hidx_lt, hmi⟩ => by
      cases hmi; rw [Blocks.get_here]
      have hidx_2001 : p493.fst.toNat < 2001 := Nat.lt_of_lt_of_le hidx_lt hcnt
      refine head_wp_add rfl rfl <| wp_join_group (ts := []) (fun _ m_r => m_r = m1)
        (fun _ _ m_r hmr => by
          cases hmr; rw [Blocks.get_here]
          have hoff_idx_lt : off.toNat + p493.fst.toNat < m8PosMask :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left hidx_lt _) hoff_bnd
          have ha_off : (off + p493.fst).toNat = off.toNat + p493.fst.toNat :=
            scr_bv32_add (Nat.lt_trans hoff_idx_lt (d_true rfl))
          have hl_off : off.toNat + p493.fst.toNat < scr1.length :=
            hs1 ▸ k_hdr_lt hcap (decide_eq_true (Nat.lt_of_lt_of_le hoff_idx_lt (d_true rfl)))
          have hw_eq_scr0 : scr0[off.toNat + p493.fst.toNat]?.getD 0#32 =
              scr1[off.toNat + p493.fst.toNat]'hl_off := by
            rw [← hp0 _ hoff_idx_lt, List.getElem?_eq_getElem hl_off, Option.getD_some]
          have hent_w : GateEntryOk ar h.cur_vars.toNat
              (scr1[off.toNat + p493.fst.toNat]'hl_off) :=
            hw_eq_scr0 ▸ hent p493.fst.toNat hidx_lt
          obtain ⟨heid_pair, heid_div, heid_mod⟩ := fc_eid_dm_ok hside hidx_2001
          refine scr_off_load_wp ha_off hl_off hm1 <|
            head_wp_shl_imm rfl rfl <| head_wp_or rfl rfl ?_
          refine wp_join_group (ts := [i32, i32, i32, i32, i32, Ty.bool])
            (fun p506 m2 => ∃ tmp' exp' tmk' scr' : List (BitVec 32),
              tmp'.length = h.max_vars.toNat ∧ exp'.length = 2 * h.max_vars.toNat ∧
              tmk'.length = 2 * h.max_vars.toNat ∧ scr'.length = h.scratch_cap.toNat ∧
              p506.fst.toNat ≤ mv_s.toNat ∧ p506.fst.toNat ≤ 2 * h.cur_vars.toNat ∧
              p506.snd.fst.toNat ≤ 2 * mv_s.toNat ∧ p506.snd.snd.fst.toNat ≤ acap_s.toNat ∧
              p506.snd.snd.snd.fst.toNat ≤ p506.snd.fst.toNat ∧
              FcTmkReg p506.fst.toNat h.cur_vars.toNat exp' tmk' ∧
              FcClsOk mv_s.toNat p506.snd.fst.toNat p506.snd.snd.fst.toNat
                p506.snd.snd.snd.fst.toNat scr' ∧
              FcSemClsOk ar scr0 v_var np nn mv_s.toNat p506.fst.toNat
                p506.snd.fst.toNat p506.snd.snd.snd.fst.toNat exp' scr' ∧
              (∀ i < m8PosMask, scr'[i]? = scr0[i]?) ∧
              (∀ i, 4132 ≤ i → i < fidK6Base → scr'[i]? = scr0[i]?) ∧
              (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆ array (t := i32) h.arena ar ⋆
                array (t := i32) h.wsort exp' ⋆ array (t := i32) h.tarjan_mark tmk' ⋆
                array (t := i32) h.scratch_buf scr' ⋆ R) m2)
            (fun _ p506 m2 ⟨tmp', exp', tmk', scr', htp', hex', htm', hsc',
                j1, j2, j3, j4, j5, jr', jc', jsm', q0, q1, qm⟩ => by
              rw [Blocks.get_here]
              exact head_wp_jump rfl rfl (ih
                (p506.fst, p506.snd.fst, p506.snd.snd.fst, p506.snd.snd.snd.fst,
                  p506.snd.snd.snd.snd.snd.fst, pl.2.2.2.2.2.fst + 1#32, ()) m2
                (by dsimp only; rw [hj1]; exact n_sub_succ_lt hj_lt)
                ⟨tmp', exp', tmk', scr', by dsimp only; rw [hj1]; exact Nat.succ_le_of_lt hj_lt,
                  j1, j2, j3, j4, j5, htp', hex', htm', hsc', jr', jc', jsm', q0, q1, qm⟩))
            (fun _ hJ506 => ?_)
          have heid_sem :
              let eid := (side <<< (11 : Nat)) ||| p493.fst
              let sd := eid.toNat / 2048
              let idx := eid.toNat % 2048
              (sd = 0 ∨ sd = 1) ∧ (sd = 0 → idx < np) ∧ (sd = 1 → idx < nn) ∧
              scr0[if sd = 0 then idx else m8NegOff + idx]?.getD 0#32 =
                scr1[off.toNat + p493.fst.toNat]'hl_off := by
            dsimp only; rw [heid_div, heid_mod]
            rcases hoff_val with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
            · refine ⟨Or.inl rfl, fun _ => hcnt_side.1 rfl ▸ hidx_lt,
                fun h => absurd h (d_true rfl), ?_⟩
              simpa only [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.zero_add, ↓reduceIte]
                using hw_eq_scr0
            · refine ⟨Or.inr rfl, fun h => absurd h (d_true rfl),
                fun _ => hcnt_side.2 rfl ▸ hidx_lt, ?_⟩
              simpa only [show (1#32 : BitVec 32).toNat = 1 from rfl,
                show (2001#32 : BitVec 32).toNat = m8NegOff from rfl,
                Nat.one_ne_zero, ↓reduceIte] using hw_eq_scr0
          have hlit_cur_eq :
              lit.toNat =
                if ((side <<< (11 : Nat)) ||| p493.fst).toNat / 2048 = 0
                then 2 * v_var else 2 * v_var + 1 := by
            rw [heid_div, hlit_side]; rcases hside with rfl | rfl <;> rfl
          exact scr_jnz_and_ne0
            (fun hbin => fc_bin_branch_wp hb htp1 hex1 htm1 hs1
              hmv_lo hmv_hi hmv2 hcap hoff_off hoff_meta hoff_aux hoff_units hoff_ar
              h1 h2 h3 h4 h5 htriv heid_pair heid_sem hr1 hc1 hsm1 hp0 hp1 hent_w hbin hm1
              (fun a b d e f g t' ex' tk' s' m' hta hwa hma hsa ha hb2 hd he hf hg
                  hr hc' hsm' p0 p1 hm' =>
                hK284 a b d e f g (pl.2.2.2.2.2.fst + 1#32) t' ex' tk' s' m'
                  hta hwa hma hsa ha hb2 hd he hf hg hr hc' hsm' p0 p1 hm')
              (fun a b d e f g t' ex' tk' s' m' hta hwa hma hsa ha hb2 hd he hf _
                  hr hc' hsm' p0 p1 hm' =>
                hJ506 (a, b, d, e, f, g, ()) m'
                  ⟨t', ex', tk', s', hta, hwa, hma, hsa, ha, hb2, hd, he, hf,
                    hr, hc', hsm', p0, p1, hm'⟩))
            (fun hnbin => fc_large_branch_wp hb htp1 har hex1 htm1 hs1
              hmv_lo hmv_hi hmv2 hcap hmax_csz hoff_off hoff_meta hoff_aux hoff_units hoff_ar
              h1 h2 h3 h4 h5 htriv heid_pair heid_sem hlit_cur_eq hr1 hc1 hsm1 hp0 hp1
              hent_w hnbin hm1
              (fun a b d e f g t' ex' tk' s' m' hta hwa hma hsa ha hb2 hd he hf hg
                  hr hc' hsm' p0 p1 hm' =>
                hK284 a b d e f g (pl.2.2.2.2.2.fst + 1#32) t' ex' tk' s' m'
                  hta hwa hma hsa ha hb2 hd he hf hg hr hc' hsm' p0 p1 hm')
              (fun a b d e f g t' ex' tk' s' m' hta hwa hma hsa ha hb2 hd he hf _
                  hr hc' hsm' p0 p1 hm' =>
                hJ506 (a, b, d, e, f, g, ()) m'
                  ⟨t', ex', tk', s', hta, hwa, hma, hsa, ha, hb2, hd, he, hf,
                    hr, hc', hsm', p0, p1, hm'⟩)))
        (fun _ hJ497 => head_wp_jnz rfl
          (fun _ => by
            obtain ⟨_, hm_hi⟩ := fc_mask_widx hmbase hidx_2001
            have hl_m : (mask_off + (p493.fst >>> (5 : Nat))).toNat < scr1.length :=
              hs1 ▸ k_hdr_lt hcap (decide_eq_true (Nat.lt_trans hm_hi (d_true rfl)))
            exact head_wp_lshr_imm rfl rfl <| scr_off_load_wp rfl hl_m hm1 <|
              head_wp_and rfl rfl <| head_wp_lshr rfl rfl <| scr_jnz_and_eq0
                (fun _ => head_wp_jump rfl rfl (ih
                  (pl.fst, pl.snd.fst, pl.snd.snd.fst, pl.snd.snd.snd.fst,
                    pl.snd.snd.snd.snd.fst, pl.2.2.2.2.2.fst + 1#32, ()) m1
                  (by dsimp only; rw [hj1]; exact n_sub_succ_lt hj_lt)
                  ⟨tmp1, exp1, tmk1, scr1, by dsimp only; rw [hj1]; exact Nat.succ_le_of_lt hj_lt,
                    h1, h2, h3, h4, h5, htp1, hex1, htm1, hs1, hr1, hc1, hsm1, hp0, hp1, hm1⟩))
                (fun _ => head_wp_jump rfl rfl (hJ497 () m1 rfl)))
          (fun _ => head_wp_jump rfl rfl (hJ497 () m1 rfl))))
    (fun _ hJ493 => head_wp_jnz rfl
      (fun _ => head_wp_sub rfl rfl <| head_wp_sub rfl rfl <| head_wp_jump rfl rfl <| by
        have hpos : 0 < cnt.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hj_lt
        have hc1 : (cnt - 1#32).toNat = cnt.toNat - 1 :=
          BitVec.toNat_sub_of_le (BitVec.le_def.mpr hpos)
        have hj_le1 : pl.2.2.2.2.2.fst.toNat ≤ (cnt - 1#32).toNat :=
          hc1.symm ▸ Nat.le_pred_of_lt hj_lt
        refine hJ493 ((cnt - 1#32) - pl.2.2.2.2.2.fst, ()) m1 ⟨?_, rfl⟩
        dsimp only; rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hj_le1), hc1]
        exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pred_lt (Nat.ne_of_gt hpos)))
      (fun _ => head_wp_jump rfl rfl (hJ493 (pl.2.2.2.2.2.fst, ()) m1 ⟨hj_lt, rfl⟩)))

end LeanQbe.T.Examples.Kissat.Proofs.Definition
