/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Eliminate.Helpers
public import LeanQbe.T.Examples.Kissat.Proof.Eliminate.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Eliminate.Wp2b
public import LeanQbe.T.Examples.Kissat.Proof.Eliminate.Wp2c
public import LeanQbe.T.Examples.Kissat.Src.Eliminate
public import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Watch.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Dense.Spec
import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena1
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts1
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts3
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics1
import LeanQbe.T.Examples.Kissat.Proof.Spec.WitnessInv
import LeanQbe.T.Examples.Kissat.Proof.Spec.WitnessInv1
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.ControlComb
import Kraken.Mem
import Kraken.Separation

/-!
# Kissat BVE `Func.wp` Proofs — Part 2 (`Wp2`: `kissat_eliminate_variable_wp`)

Canonical `Func.wp` proof for `kissat_eliminate_variable` against `Spec.fullBveVarM7Spec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Eliminate

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.C0Step LeanQbe.T.C0HeadStep LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Eliminate
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Definition.Spec
open LeanQbe.T.Examples.Kissat.Proof.Eliminate.EliminateTactics

open scoped FullArenaTactics
open scoped EliminateTactics


private def bveVarMainExpr (c : FullCfg) (s0 : FullState)
    (v np nn neg_off pos_mask neg_mask gf_idx rg_idx : BitVec 32)
    (r_off : BitVec 64) (Js : Tup Cont [[i64, i64, i64, Ty.bool]])
    (p : Tup Val [Ty.bool]) (p_8 : Tup Val [i64]) : Expr Val Cont [i64] :=
  Expr.group (fun (Js_1 : Tup Cont [[]]) => Blocks.cons (fun (p_9 : Tup Val []) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.hdr, Arg.imm 1024, ())} fun (
    p_10 : Tup Val [i64]) => Expr.load i64 (Arg.var p_10.fst) fun (ld : Val i64) => Expr.let_
    {sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide), args := (Arg.var ld,
      Arg.imm 0, ())} fun (p_11 : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p_11.fst) (Expr.ret (
    Arg.imm 20, ())) (Expr.let_
    {sig := [i32], code := OpCode.zext 32 64, args := (Arg.var (v <<< 1), ())} fun (p_12 : Tup Val
    [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.pVals, Arg.var p_12.fst, ())}
    fun (p_13 : Tup Val [i64]) => Expr.load i8 (Arg.var p_13.fst) fun (ld : Val i8) => Expr.let_
    {sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ())} fun (p_14 : Tup Val [i8])
    => Expr.let_ {sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld, ())} fun (p_15 : Tup
    Val [i32]) => Expr.let_
    {sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p_14.fst, ())} fun (p_16 : Tup Val
    [i32]) => Expr.let_
    {sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide), args := (Arg.var
      p_15.fst, Arg.var p_16.fst, ())} fun (p_17 : Tup Val [Ty.bool]) => Expr.jnz (Arg.var
    p_17.fst) (Expr.ret (Arg.imm 1, ())) (Expr.let_
    {sig := [i32], code := OpCode.zext 32 64, args := (Arg.var gf_idx, ())} fun (p_18 : Tup Val
    [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_18.fst, Arg.imm 4, ())} fun (
    p_19 : Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.pScratchBuf, Arg.var p_19.fst,
      ())} fun (p_20 : Tup Val [i64]) => Expr.load i32 (Arg.var p_20.fst) fun (ld : Val i32) =>
    Expr.let_
    {sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide), args := (Arg.var ld,
      Arg.imm 0, ())} fun (p_21 : Tup Val [Ty.bool]) => Expr.let_
    {sig := [i32], code := OpCode.zext 32 64, args := (Arg.var rg_idx, ())} fun (p_22 : Tup Val
    [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_22.fst, Arg.imm 4, ())} fun (
    p_23 : Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.pScratchBuf, Arg.var p_23.fst,
      ())} fun (p_24 : Tup Val [i64]) => Expr.load i32 (Arg.var p_24.fst) fun (ld : Val i32) =>
    Expr.let_
    {sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide), args := (Arg.var ld,
      Arg.imm 0, ())} fun (p_25 : Tup Val [Ty.bool]) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.hdr, Arg.imm 1144, ())} fun (
    p_26 : Tup Val [i64]) => Expr.load i64 (Arg.var p_26.fst) fun (ld : Val i64) => Expr.group (
    fun (Js_2 : Tup Cont [[i64, i64, i64, Ty.bool, i64, i32]]) => Blocks.cons (fun (p : Tup Val
    [i64, i64, i64, Ty.bool, i64, i32]) => Expr.group (fun (Js_3 : Tup Cont [[]]) => Blocks.cons (
    fun (p_27 : Tup Val []) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.hdr, Arg.imm 1144, ())} fun (
    p_28 : Tup Val [i64]) => Expr.store (Arg.var p.snd.snd.snd.snd.fst) (Arg.var p_28.fst) (
    Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst, Arg.var
    p.snd.snd.snd.fst, ()))) Blocks.nil) fun (Js : Tup Cont [[]]) => Expr.let_
    {sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide), args := (Arg.var
      p.snd.snd.snd.snd.snd.fst, Arg.var np, ())} fun (p_27 : Tup Val [Ty.bool]) => Expr.jnz (
    Arg.var p_27.fst) (Expr.jnz (Arg.var p.snd.snd.snd.fst) (Expr.let_
    {sig := [i32, i32], code := OpCode.lshr i32, args := (Arg.var p.snd.snd.snd.snd.snd.fst,
      Arg.imm 5, ())} fun (p_28 : Tup Val [i32]) => Expr.let_
    {sig := [i32, i32], code := OpCode.add i32, args := (Arg.var pos_mask, Arg.var p_28.fst, ())}
    fun (p_29 : Tup Val [i32]) => Expr.let_
    {sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_29.fst, ())} fun (p_30 : Tup Val
    [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_30.fst, Arg.imm 4, ())} fun (
    p_31 : Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.pScratchBuf, Arg.var p_31.fst,
      ())} fun (p_32 : Tup Val [i64]) => Expr.load i32 (Arg.var p_32.fst) fun (ld : Val i32) =>
    Expr.let_
    {sig := [i32, i32], code := OpCode.and i32, args := (Arg.var p.snd.snd.snd.snd.snd.fst,
      Arg.imm 31, ())} fun (p_33 : Tup Val [i32]) => Expr.let_
    {sig := [i32, i32], code := OpCode.lshr i32, args := (Arg.var ld, Arg.var p_33.fst, ())} fun (
    p_34 : Tup Val [i32]) => Expr.let_
    {sig := [i32, i32], code := OpCode.and i32, args := (Arg.var p_34.fst, Arg.imm 1, ())} fun (
    p_35 : Tup Val [i32]) => Expr.let_
    {sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide), args := (Arg.var
      p_35.fst, Arg.imm 0, ())} fun (p_36 : Tup Val [Ty.bool]) => Expr.group (fun (Js : Tup Cont
    [[i64, i64, i64, Ty.bool, i64, i32]]) => Blocks.cons (fun (p_37 : Tup Val [i64, i64, i64,
    Ty.bool, i64, i32]) => Expr.let_
    {sig := [i32, i32], code := OpCode.add i32, args := (Arg.var p.snd.snd.snd.snd.snd.fst,
      Arg.imm 1, ())} fun (p : Tup Val [i32]) => Expr.jump Js_2.fst (Arg.var p_37.fst, Arg.var
    p_37.snd.fst, Arg.var p_37.snd.snd.fst, Arg.var p_37.snd.snd.snd.fst, Arg.var
    p_37.snd.snd.snd.snd.fst, Arg.var p.fst, ())) Blocks.nil) fun (Js : Tup Cont [[i64, i64, i64,
    Ty.bool, i64, i32]]) => Expr.group (fun (Js_3 : Tup Cont [[i64, i64, i64, i64, i32]]) =>
    Blocks.cons (fun (p_37 : Tup Val [i64, i64, i64, i64, i32]) => Expr.let_
    {sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide), args := (Arg.var
      p_37.snd.snd.snd.snd.fst, Arg.var nn, ())} fun (p_38 : Tup Val [Ty.bool]) => Expr.jnz (
    Arg.var p_38.fst) (Expr.jnz (Arg.var p.snd.snd.snd.fst) (Expr.let_
    {sig := [i32, i32], code := OpCode.lshr i32, args := (Arg.var p_37.snd.snd.snd.snd.fst,
      Arg.imm 5, ())} fun (p_39 : Tup Val [i32]) => Expr.let_
    {sig := [i32, i32], code := OpCode.add i32, args := (Arg.var neg_mask, Arg.var p_39.fst, ())}
    fun (p_40 : Tup Val [i32]) => Expr.let_
    {sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_40.fst, ())} fun (p_41 : Tup Val
    [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_41.fst, Arg.imm 4, ())} fun (
    p_42 : Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.pScratchBuf, Arg.var p_42.fst,
      ())} fun (p_43 : Tup Val [i64]) => Expr.load i32 (Arg.var p_43.fst) fun (ld : Val i32) =>
    Expr.let_
    {sig := [i32, i32], code := OpCode.and i32, args := (Arg.var p_37.snd.snd.snd.snd.fst, Arg.imm
      31, ())} fun (p_44 : Tup Val [i32]) => Expr.let_
    {sig := [i32, i32], code := OpCode.lshr i32, args := (Arg.var ld, Arg.var p_44.fst, ())} fun (
    p_45 : Tup Val [i32]) => Expr.let_
    {sig := [i32, i32], code := OpCode.and i32, args := (Arg.var p_45.fst, Arg.imm 1, ())} fun (
    p_46 : Tup Val [i32]) => Expr.let_
    {sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide), args := (Arg.var
      p_46.fst, Arg.imm 0, ())} fun (p_47 : Tup Val [Ty.bool]) => Expr.group (fun (Js_4 : Tup Cont
    [[Ty.bool]]) => Blocks.cons (fun (p_48 : Tup Val [Ty.bool]) => Expr.group (fun (Js : Tup Cont
    [[i64, i64, i64, Ty.bool, i64, i32]]) => Blocks.cons (fun (p : Tup Val [i64, i64, i64, Ty.bool
    , i64, i32]) => Expr.let_
    {sig := [i32, i32], code := OpCode.add i32, args := (Arg.var p.snd.snd.snd.snd.snd.fst,
      Arg.imm 1, ())} fun (p_49 : Tup Val [i32]) => Expr.jump Js_3.fst (Arg.var p.fst, Arg.var
    p.snd.fst, Arg.var p.snd.snd.fst, Arg.var p.snd.snd.snd.snd.fst, Arg.var p_49.fst, ()))
    Blocks.nil) fun (Js_5 : Tup Cont [[i64, i64, i64, Ty.bool, i64, i32]]) => Expr.jnz (Arg.var
    p_48.fst) (Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_37.snd.snd.snd.fst, Arg.imm 1,
      ())} fun (p_49 : Tup Val [i64]) => Expr.group (fun (Js : Tup Cont [[i64, i64, i64, Ty.bool,
    i32]]) => Blocks.cons (fun (p : Tup Val [i64, i64, i64, Ty.bool, i32]) => Expr.jump Js_5.fst (
    Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst, Arg.var p.snd.snd.snd.fst, Arg.var
    p_49.fst, Arg.var p.snd.snd.snd.snd.fst, ())) Blocks.nil) fun (Js_6 : Tup Cont [[i64, i64, i64
    , Ty.bool, i32]]) => Expr.let_
    {sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.snd.snd.snd.snd.snd.fst, ())} fun
    (p_50 : Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_50.fst, Arg.imm 4, ())} fun (
    p_51 : Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.pScratchBuf, Arg.var p_51.fst,
      ())} fun (p_52 : Tup Val [i64]) => Expr.load i32 (Arg.var p_52.fst) fun (ld : Val i32) =>
    Expr.let_
    {sig := [i32, i32], code := OpCode.add i32, args := (Arg.var neg_off, Arg.var
      p_37.snd.snd.snd.snd.fst, ())} fun (p_53 : Tup Val [i32]) => Expr.let_
    {sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_53.fst, ())} fun (p_54 : Tup Val
    [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_54.fst, Arg.imm 4, ())} fun (
    p_55 : Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.pScratchBuf, Arg.var p_55.fst,
      ())} fun (p_56 : Tup Val [i64]) => Expr.load i32 (Arg.var p_56.fst) fun (ld_1 : Val i32) =>
    Expr.call (as := [i64, i32, i32, i32]) "kissat_generate_resolvent_pair"
      (Arg.var c.hdr, Arg.var v,
    Arg.var ld, Arg.var ld_1, ()) fun
    (p_57 : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p_57.fst) (Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.hdr, Arg.imm 192, ())} fun (
    p_58 : Tup Val [i64]) => Expr.load i64 (Arg.var p_58.fst) fun (ld : Val i64) => Expr.let_
    {sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide), args := (Arg.var ld,
      Arg.imm 0, ())} fun (p_59 : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p_59.fst) (Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.hdr, Arg.imm 1144, ())} fun (p
    : Tup Val [i64]) => Expr.store (Arg.var p_49.fst) (Arg.var p.fst) (Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.hdr, Arg.imm 1024, ())} fun (p
    : Tup Val [i64]) => Expr.store (Arg.imm 1 : Arg Val i64) (Arg.var p.fst) (Expr.ret (Arg.imm
    20, ())))) (
    Expr.let_
    {sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide), args := (Arg.var ld,
      Arg.imm 1, ())} fun (p_60 : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p_60.fst) (Expr.let_
    {sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ())} fun (p : Tup Val [i64]) =>
    Expr.let_ {sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ())}
    fun (p : Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.pTmp, Arg.var p.fst, ())} fun (
    p : Tup Val [i64]) => Expr.load i32 (Arg.var p.fst) fun (ld : Val i32) => Expr.group (fun (Js
    : Tup Cont [[]]) => Blocks.cons (fun (p : Tup Val []) => Expr.let_
    {sig := [i32, i32], code := OpCode.add i32, args := (Arg.var p_37.snd.snd.snd.snd.fst, Arg.imm
      1, ())} fun (p : Tup Val [i32]) => Expr.jump Js_3.fst (Arg.var p_37.fst, Arg.var
    p_37.snd.fst, Arg.var p_37.snd.snd.fst, Arg.var p_49.fst, Arg.var p.fst, ())) Blocks.nil) fun
    (Js : Tup Cont [[]]) => Expr.let_
    {sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ())} fun (p : Tup Val [i64]) =>
    Expr.let_
    {sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool (by decide), args := (Arg.var
      p.fst, Arg.var (BitVec.ofNat 64 s0.core.cur_vars <<< 1), ())} fun (p : Tup Val [Ty.bool]) =>
    Expr.jnz (Arg.var p.fst) (Expr.let_
    {sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ())} fun (p : Tup Val [i64]) =>
    Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.pVals, Arg.var p.fst, ())} fun
    (p : Tup Val [i64]) => Expr.load i8 (Arg.var p.fst) fun (ld_2 : Val i8) => Expr.let_
    {sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ())} fun (p : Tup Val [i8]) =>
    Expr.let_ {sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld_2, ())} fun (p_61 : Tup
    Val [i32]) => Expr.let_ {sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p.fst, ())}
    fun (p : Tup Val [i32]) => Expr.let_
    {sig := [i32, i32], code := OpCode.cmp CmpOp.slt i32 Ty.bool (by decide), args := (Arg.var
      p_61.fst, Arg.var p.fst, ())} fun (p : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p.fst) (
    Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.hdr, Arg.imm 1144, ())} fun (p
    : Tup Val [i64]) => Expr.store (Arg.var p_49.fst) (Arg.var p.fst) (Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.hdr, Arg.imm 1024, ())} fun (p
    : Tup Val [i64]) => Expr.store (Arg.imm 1 : Arg Val i64) (Arg.var p.fst) (Expr.ret (Arg.imm
    20, ())))) (
    Expr.group (fun (Js_7 : Tup Cont [[]]) => Blocks.cons (fun (p : Tup Val []) => Expr.jump
    Js.fst ()) Blocks.nil) fun (Js : Tup Cont [[]]) => Expr.let_
    {sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ())} fun (p : Tup Val [i8]) =>
    Expr.let_ {sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld_2, ())} fun (p_62 : Tup
    Val [i32]) => Expr.let_ {sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p.fst, ())}
    fun (p : Tup Val [i32]) => Expr.let_
    {sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide), args := (Arg.var
      p_62.fst, Arg.var p.fst, ())} fun (p : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p.fst) (
    Expr.call (as := [i64, i32, i32, i32]) "kissat_assign_at_level"
      (Arg.var c.hdr, Arg.var ld, Arg.imm
    4294967295, Arg.imm 0, ()) fun
    (p : Tup Val []) => Expr.jump Js.fst ()) (Expr.jump Js.fst ()))) (Expr.jump Js.fst ())) (
    Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_37.snd.fst, Arg.imm 1, ())} fun
    (p_61 : Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide), args := (Arg.var ld,
      Arg.imm 100, ())} fun (p_62 : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p_62.fst) (Expr.jump
    Js.fst (Arg.var p_37.fst, Arg.var p_61.fst, Arg.var p_37.snd.snd.fst, Arg.imm false, Arg.var
    p_49.fst, Arg.var p_37.snd.snd.snd.snd.fst, ())) (Expr.let_
    {sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide), args := (Arg.var
      p_61.fst, Arg.var p_8.fst, ())} fun (p_63 : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p_63.fst
    ) (Expr.jump Js.fst (Arg.var p_37.fst, Arg.var p_61.fst, Arg.var p_37.snd.snd.fst, Arg.imm
    false, Arg.var p_49.fst, Arg.var p_37.snd.snd.snd.snd.fst, ())) (Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_37.fst, Arg.imm 1, ())} fun (
    p_64 : Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_64.fst, Arg.var ld, ())} fun (
    p_65 : Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide), args := (Arg.var
      p_65.fst, Arg.var (BitVec.ofNat 64 c.scratch_cap), ())} fun (p_66 : Tup Val [Ty.bool]) =>
    Expr.jnz (Arg.var p_66.fst) (Expr.jump Js.fst (Arg.var p_37.fst, Arg.var p_61.fst, Arg.var
    p_37.snd.snd.fst, Arg.imm false, Arg.var p_49.fst, Arg.var p_37.snd.snd.snd.snd.fst, ())) (
    Expr.let_
    {sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_37.fst, Arg.imm 4, ())} fun (
    p_67 : Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.pScratchBuf, Arg.var p_67.fst,
      ())} fun (p_68 : Tup Val [i64]) => Expr.let_
    {sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var ld, ())} fun (p_69 : Tup Val [i32]
    ) => Expr.store (Arg.var p_69.fst) (Arg.var p_68.fst) (Expr.group (fun (Js : Tup Cont [[i64,
    i32]]) => Blocks.cons (fun (p_70 : Tup Val [i64, i32]) => Expr.let_
    {sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_70.snd.fst, ())} fun (p_71 : Tup
    Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool (by decide), args := (Arg.var
      p_71.fst, Arg.var ld, ())} fun (p_72 : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p_72.fst) (
    Expr.let_ {sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_70.snd.fst, ())} fun (p
    : Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ())} fun (p :
    Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.pTmp, Arg.var p.fst, ())} fun (
    p : Tup Val [i64]) => Expr.load i32 (Arg.var p.fst) fun (ld_2 : Val i32) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_37.fst, Arg.imm 1, ())} fun (p
    : Tup Val [i64]) => Expr.let_
    {sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_70.snd.fst, ())} fun (p_73 : Tup
    Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.var p_73.fst, ())} fun
    (p : Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ())} fun (p :
    Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.pScratchBuf, Arg.var p.fst, ())
    } fun (p : Tup Val [i64]) => Expr.store (Arg.var ld_2) (Arg.var p.fst) (Expr.group (fun (Js_7
    : Tup Cont [[i64]]) => Blocks.cons (fun (p : Tup Val [i64]) => Expr.let_
    {sig := [i32, i32], code := OpCode.add i32, args := (Arg.var p_70.snd.fst, Arg.imm 1, ())} fun
    (p_74 : Tup Val [i32]) => Expr.jump Js.fst (Arg.var p.fst, Arg.var p_74.fst, ())) Blocks.nil)
    fun (Js : Tup Cont [[i64]]) => Expr.let_
    {sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool (by decide), args := (Arg.var ld,
      Arg.imm 2, ())} fun (p : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p.fst) (Expr.let_
    {sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_2, ())} fun (p : Tup Val [i64])
    => Expr.let_
    {sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool (by decide), args := (Arg.var
      p.fst, Arg.var (BitVec.ofNat 64 s0.core.cur_vars <<< 1), ())} fun (p : Tup Val [Ty.bool]) =>
    Expr.jnz (Arg.var p.fst) (Expr.let_
    {sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_2, ())} fun (p : Tup Val [i64])
    => Expr.let_ {sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ())} fun (p_74 :
    Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.shl i64, args := (Arg.var p.fst, Arg.var p_74.fst, ())} fun
    (p : Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 1, ())} fun (p :
    Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ())} fun (p :
    Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.pWvec, Arg.var p.fst, ())} fun
    (p : Tup Val [i64]) => Expr.load i32 (Arg.var p.fst) fun (ld : Val i32) => Expr.let_
    {sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ())} fun (p : Tup Val [i64]) =>
    Expr.let_ {sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ())} fun (p_75 : Tup
    Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.shl i64, args := (Arg.var p.fst, Arg.var p_75.fst, ())} fun
    (p : Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_70.fst, Arg.var p.fst, ())} fun
    (p : Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 4, ())} fun (p :
    Tup Val [i64]) => Expr.jump Js.fst (Arg.var p.fst, ())) (Expr.jump Js.fst (Arg.var p_70.fst, (
    )))) (Expr.jump Js.fst (Arg.var p_70.fst, ())))) (Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_37.fst, Arg.imm 1, ())} fun (
    p_73 : Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_73.fst, Arg.var ld, ())} fun (
    p_74 : Tup Val [i64]) => Expr.jump Js_6.fst (Arg.var p_74.fst, Arg.var p_61.fst, Arg.var
    p_70.fst, Arg.var p.snd.snd.snd.fst, Arg.var p_37.snd.snd.snd.snd.fst, ()))) Blocks.nil) fun (
    Js : Tup Cont [[i64, i32]]) => Expr.jump Js.fst (Arg.var p_37.snd.snd.fst, Arg.imm 0, ()))))))
    )) (Expr.jump Js_6.fst (Arg.var p_37.fst, Arg.var p_37.snd.fst, Arg.var p_37.snd.snd.fst,
    Arg.var p.snd.snd.snd.fst, Arg.var p_37.snd.snd.snd.snd.fst, ()))) (Expr.jump Js_5.fst (
    Arg.var p_37.fst, Arg.var p_37.snd.fst, Arg.var p_37.snd.snd.fst, Arg.var p.snd.snd.snd.fst,
    Arg.var p_37.snd.snd.snd.fst, Arg.var p_37.snd.snd.snd.snd.fst, ()))) Blocks.nil) fun (Js :
    Tup Cont [[Ty.bool]]) => Expr.jnz (Arg.var p_21.fst) (Expr.group (fun (Js_4 : Tup Cont [[i32]]
    ) => Blocks.cons (fun (p : Tup Val [i32]) => Expr.let_
    {sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide), args := (Arg.var
      p.fst, Arg.imm 0, ())} fun (p : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p.fst) (Expr.jump
    Js.fst (Arg.imm true, ())) (Expr.jump Js.fst (Arg.imm false, ()))) Blocks.nil) fun (Js : Tup
    Cont [[i32]]) => Expr.jnz (Arg.var p_25.fst) (Expr.group (fun (Js_4 : Tup Cont [[Ty.bool]]) =>
    Blocks.cons (fun (p : Tup Val [Ty.bool]) => Expr.let_
    {sig := [Ty.bool], code := OpCode.ofBool 32, args := (Arg.var p.fst, ())} fun (p : Tup Val
    [i32]) => Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun (Js : Tup Cont [[Ty.bool]]) =>
    Expr.jnz (Arg.var p_36.fst) (Expr.jump Js.fst (Arg.imm true, ())) (Expr.jnz (Arg.var p_47.fst)
    (Expr.jump Js.fst (Arg.imm true, ())) (Expr.jump Js.fst (Arg.imm false, ())))) (Expr.let_
    {sig := [Ty.bool], code := OpCode.ofBool 32, args := (Arg.var p_36.fst, ())} fun (p : Tup Val
    [i32]) => Expr.let_
    {sig := [Ty.bool], code := OpCode.ofBool 32, args := (Arg.var p_47.fst, ())} fun (p_48 : Tup
    Val [i32]) => Expr.let_
    {sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide), args := (Arg.var
      p.fst, Arg.var p_48.fst, ())} fun (p : Tup Val [Ty.bool]) => Expr.let_
    {sig := [Ty.bool], code := OpCode.ofBool 32, args := (Arg.var p.fst, ())} fun (p : Tup Val
    [i32]) => Expr.jump Js.fst (Arg.var p.fst, ()))) (Expr.jump Js.fst (Arg.imm true, ()))) (
    Expr.jump Js.fst (Arg.var p_37.fst, Arg.var p_37.snd.fst, Arg.var p_37.snd.snd.fst, Arg.var
    p.snd.snd.snd.fst, Arg.var p_37.snd.snd.snd.fst, Arg.var p_37.snd.snd.snd.snd.fst, ()))) (
    Expr.jump Js.fst (Arg.var p_37.fst, Arg.var p_37.snd.fst, Arg.var p_37.snd.snd.fst, Arg.var
    p.snd.snd.snd.fst, Arg.var p_37.snd.snd.snd.fst, Arg.var p_37.snd.snd.snd.snd.fst, ())))
    Blocks.nil) fun (Js : Tup Cont [[i64, i64, i64, i64, i32]]) => Expr.jump Js.fst (Arg.var p.fst
    , Arg.var p.snd.fst, Arg.var p.snd.snd.fst, Arg.var p.snd.snd.snd.snd.fst, Arg.imm 0, ())) (
    Expr.jump Js.fst ())) (Expr.jump Js.fst ())) Blocks.nil) fun (Js : Tup Cont [[i64, i64, i64,
    Ty.bool, i64, i32]]) => Expr.jump Js.fst (Arg.var r_off, Arg.imm 0, Arg.imm 0, Arg.var p.fst,
    Arg.var ld, Arg.imm 0, ())))) Blocks.nil) fun (Js : Tup Cont [[]]) => Expr.jnz (Arg.var (
    BitVec.ule 16384 (BitVec.ofNat 64 c.scratch_cap))) (Expr.call (as := [i64, i32, i32, i32])
    "kissat_find_gates" (Arg.var
    c.hdr, Arg.var v, Arg.var np, Arg.var nn, ()) fun (p : Tup Val []) => Expr.jump Js.fst ()) (
    Expr.call (as := [i64, i32, i32, i32]) "kissat_find_gates_fallback"
      (Arg.var c.hdr, Arg.var v, Arg.var
    np, Arg.var nn, ()) fun (p :
    Tup Val []) => Expr.jump Js.fst ())

private def bveVarTailExpr (c : FullCfg) (s0 : FullState)
    (v np nn neg_off pos_mask neg_mask gf_idx rg_idx : BitVec 32)
    (r_off : BitVec 64) : Expr Val Cont [i64] :=
  Expr.group (fun (Js : Tup Cont [[]]) => Blocks.cons (fun (p : Tup Val []) => Expr.group (fun (Js
    : Tup Cont [[i64]]) => Blocks.cons (fun (p : Tup Val [i64]) => Expr.group (fun (Js : Tup Cont
    [[i64]]) => Blocks.cons (fun (p_1 : Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.cmp CmpOp.ule i64 Ty.bool (by decide), args := (Arg.var
      p.fst, Arg.var p_1.fst, ())} fun (p_2 : Tup Val [Ty.bool]) => Expr.group (fun (Js : Tup Cont
    [[i64]]) => Blocks.cons (fun (p : Tup Val [i64]) => Expr.group (fun (Js : Tup Cont [[Ty.bool]]
    ) => Blocks.cons (fun (p : Tup Val [Ty.bool]) => Expr.group (fun (Js : Tup Cont [[]]) =>
    Blocks.cons (fun (p_3 : Tup Val []) => Expr.let_
    {sig := [i32], code := OpCode.zext 32 64, args := (Arg.var np, ())} fun (p_4 : Tup Val [i64])
    => Expr.let_ {sig := [i32], code := OpCode.zext 32 64, args := (Arg.var nn, ())} fun (p_5 :
    Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_4.fst, Arg.var p_5.fst, ())}
    fun (p_6 : Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.hdr, Arg.imm 1008, ())} fun (
    p_7 : Tup Val [i64]) => Expr.load i64 (Arg.var p_7.fst) fun (ld : Val i64) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_6.fst, Arg.var ld, ())} fun (
    p_8 : Tup Val [i64]) => Expr.group (fun (Js : Tup Cont [[i64, i64, i64, Ty.bool]]) =>
    Blocks.cons (fun (p : Tup Val [i64, i64, i64, Ty.bool]) => Expr.group (fun (Js : Tup Cont
    [[Ty.bool]]) => Blocks.cons (fun (p_9 : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p_9.fst) (
    Expr.group (fun (Js : Tup Cont [[Ty.bool]]) => Blocks.cons (fun (p_10 : Tup Val [Ty.bool]) =>
    Expr.jnz
      (Arg.var p_10.fst) (Expr.call (as := [i64, i32, i32]) "kissat_deactivate_variable" (Arg.var
    c.hdr, Arg.var v, Arg.imm
    2, ()) fun (p_11 : Tup Val []) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.hdr, Arg.imm 1088, ())} fun (
    p_12 : Tup Val [i64]) => Expr.load i64 (Arg.var p_12.fst) fun (ld : Val i64) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.imm 1, ())} fun (p_13 :
    Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.hdr, Arg.imm 1088, ())} fun (
    p_14 : Tup Val [i64]) => Expr.store (Arg.var p_13.fst) (Arg.var p_14.fst) (Expr.call
    (as := [i64, i64, i64]) "kissat_bve_commit_resolvents" (Arg.var c.hdr, Arg.var r_off, Arg.var
      p.fst,
    ()) fun (p : Tup Val [i64]
    ) => Expr.let_
    {sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide), args := (Arg.var
      p.fst, Arg.imm 20, ())} fun (p_15 : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p_15.fst) (
    Expr.ret (Arg.imm 20, ())) (Expr.let_
    {sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide), args := (Arg.var
      p.fst, Arg.imm 1, ())} fun (p_16 : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p_16.fst) (
    Expr.call (as := [i64]) "kissat_dense_flush_units" (Arg.var c.hdr, ()) fun (p_17 : Tup Val
    [Ty.bool]) =>
    Expr.jnz (Arg.var p_17.fst) (Expr.ret (Arg.var p.fst, ())) (Expr.ret (Arg.imm 20, ()))) (
    Expr.ret (Arg.var p.fst, ()))))) (Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.hdr, Arg.imm 760, ())} fun (p :
    Tup Val [i64]) => Expr.store (Arg.imm 1 : Arg Val i64) (Arg.var p.fst) (Expr.ret (Arg.imm 2,
    ()))))
    Blocks.nil) fun (Js : Tup Cont [[Ty.bool]]) => Expr.jnz (Arg.var p_2.fst) (Expr.group (fun (
    Js_1 : Tup Cont [[Ty.bool]]) => Blocks.cons (fun (p : Tup Val [Ty.bool]) => Expr.jump Js.fst (
    Arg.var p.fst, ())) Blocks.nil) fun (Js : Tup Cont [[Ty.bool]]) => Expr.call (as := [i64, i32,
    i32, i32]) "kissat_bve_weaken_clauses"
    (Arg.var c.hdr, Arg.var (v <<< 1), Arg.imm 0, Arg.var np, ()) fun (p : Tup Val [Ty.bool]) =>
    Expr.jnz (Arg.var p.fst) (Expr.call (as := [i64, i32, i32, i32]) "kissat_bve_weaken_unit"
    (Arg.var c.hdr, Arg.var (v <<<
    1 ||| 1), Arg.var neg_off, Arg.var nn, ()) fun (p : Tup Val [Ty.bool]) => Expr.jnz (Arg.var
    p.fst) (Expr.jump Js.fst (Arg.imm true, ())) (Expr.jump Js.fst (Arg.imm false, ()))) (
    Expr.jump Js.fst (Arg.imm false, ()))) (Expr.group (fun (Js_1 : Tup Cont [[Ty.bool]]) =>
    Blocks.cons (fun (p : Tup Val [Ty.bool]) => Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil)
    fun (Js : Tup Cont [[Ty.bool]]) => Expr.call (as := [i64, i32, i32, i32])
      "kissat_bve_weaken_clauses"
    (Arg.var c.hdr, Arg.var (v <<<
    1 ||| 1), Arg.var neg_off, Arg.var nn, ()) fun (p : Tup Val [Ty.bool]) => Expr.jnz (Arg.var
    p.fst) (Expr.call (as := [i64, i32, i32, i32]) "kissat_bve_weaken_unit" (Arg.var c.hdr,
    Arg.var (v <<< 1), Arg.imm 0,
    Arg.var np, ()) fun (p : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (
    Arg.imm true, ())) (Expr.jump Js.fst (Arg.imm false, ()))) (Expr.jump Js.fst (Arg.imm false, (
    ))))) (Expr.ret (Arg.imm 1, ()))) Blocks.nil) fun (Js : Tup Cont [[Ty.bool]]) => Expr.jnz (
    Arg.var p.snd.snd.snd.fst) (Expr.let_
    {sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var p.fst, Arg.var r_off, ())} fun (
    p_9 : Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.snd.fst, Arg.imm 2, ())} fun (
    p_10 : Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_9.fst, Arg.var p_10.fst, ())}
    fun (p_11 : Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_11.fst, Arg.imm 16, ())} fun (
    p_12 : Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.snd.fst, Arg.imm 4, ())} fun (
    p_13 : Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.snd.snd.fst, Arg.var p_13.fst,
      ())} fun (p_14 : Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_14.fst, Arg.imm 16, ())} fun (
    p_15 : Tup Val [i64]) => Expr.group (fun (Js_1 : Tup Cont [[Ty.bool]]) => Blocks.cons (fun (p
    : Tup Val [Ty.bool]) => Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun (Js : Tup Cont
    [[Ty.bool]]) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.hdr, Arg.imm 48, ())} fun (p_16
    : Tup Val [i64]) => Expr.load i64 (Arg.var p_16.fst) fun (ld : Val i64) => Expr.let_
    {sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var (BitVec.ofNat 64 c.arena_cap),
      Arg.var ld, ())} fun (p_17 : Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide), args := (Arg.var
      p_12.fst, Arg.var p_17.fst, ())} fun (p_18 : Tup Val [Ty.bool]) => Expr.jnz (Arg.var
    p_18.fst) (Expr.jump Js.fst (Arg.imm false, ())) (Expr.group (fun (Js_1 : Tup Cont [[Ty.bool]]
    ) => Blocks.cons (fun (p : Tup Val [Ty.bool]) => Expr.jump Js.fst (Arg.var p.fst, ()))
    Blocks.nil) fun (Js : Tup Cont [[Ty.bool]]) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.hdr, Arg.imm 56, ())} fun (p_19
    : Tup Val [i64]) => Expr.load i64 (Arg.var p_19.fst) fun (ld : Val i64) => Expr.let_
    {sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var (BitVec.ofNat 64 c.wcap), Arg.var
      ld, ())} fun (p_20 : Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide), args := (Arg.var
      p_15.fst, Arg.var p_20.fst, ())} fun (p_21 : Tup Val [Ty.bool]) => Expr.jnz (Arg.var
    p_21.fst) (Expr.group (fun (Js_1 : Tup Cont [[]]) => Blocks.cons (fun (p_22 : Tup Val []) =>
    Expr.group (fun (Js_2 : Tup Cont [[Ty.bool]]) => Blocks.cons (fun (p : Tup Val [Ty.bool]) =>
    Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun (Js : Tup Cont [[Ty.bool]]) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.hdr, Arg.imm 56, ())} fun (p_23
    : Tup Val [i64]) => Expr.load i64 (Arg.var p_23.fst) fun (ld : Val i64) => Expr.let_
    {sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var (BitVec.ofNat 64 c.wcap), Arg.var
      ld, ())} fun (p_24 : Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide), args := (Arg.var
      p_15.fst, Arg.var p_24.fst, ())} fun (p_25 : Tup Val [Ty.bool]) => Expr.jnz (Arg.var
    p_25.fst) (Expr.jump Js.fst (Arg.imm false, ())) (Expr.jump Js.fst (Arg.var p.snd.snd.snd.fst,
    ()))) Blocks.nil) fun (Js : Tup Cont [[]]) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.hdr, Arg.imm 464, ())} fun (p :
    Tup Val [i64]) => Expr.load i64 (Arg.var p.fst) fun (ld : Val i64) => Expr.let_
    {sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide), args := (Arg.var ld,
      Arg.imm 0, ())} fun (p : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p.fst) (Expr.call
    (as := [i64]) "kissat_defrag_vectors" (Arg.var c.hdr, ()) fun (p : Tup Val []) => Expr.jump
    Js.fst ()) (
    Expr.jump Js.fst ())) (Expr.jump Js.fst (Arg.var p.snd.snd.snd.fst, ())))) (Expr.jump Js.fst (
    Arg.var p.snd.snd.snd.fst, ()))) Blocks.nil) fun (Js : Tup Cont [[i64, i64, i64, Ty.bool]]) =>
    Expr.jnz (Arg.var p.fst) (bveVarMainExpr c s0 v np nn neg_off pos_mask neg_mask gf_idx rg_idx
    r_off Js p p_8) (Expr.jump Js.fst (Arg.var r_off, Arg.imm 0, Arg.imm 0, Arg.var p.fst, ())))
    Blocks.nil) fun (Js : Tup Cont [[]]) => Expr.jnz (Arg.var p.fst) (Expr.group (fun (Js : Tup
    Cont [[]]) => Blocks.cons (fun (p : Tup Val []) => Expr.group (fun (Js : Tup Cont [[]]) =>
    Blocks.cons (fun (p : Tup Val []) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.hdr, Arg.imm 760, ())} fun (p :
    Tup Val [i64]) => Expr.store (Arg.imm 1 : Arg Val i64) (Arg.var p.fst) (Expr.ret (Arg.imm 2,
    ())))
    Blocks.nil) fun (Js : Tup Cont [[]]) => Expr.group (fun (Js_1 : Tup Cont [[]]) => Blocks.cons
    (fun (p : Tup Val []) => Expr.group (fun (Js : Tup Cont [[]]) => Blocks.cons (fun (p : Tup Val
    []) => Expr.call (as := [i64, i32, i32]) "kissat_deactivate_variable" (Arg.var c.hdr, Arg.var v,
    Arg.imm 2, ()) fun (p : Tup
    Val []) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.hdr, Arg.imm 1088, ())} fun (p
    : Tup Val [i64]) => Expr.load i64 (Arg.var p.fst) fun (ld : Val i64) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.imm 1, ())} fun (p : Tup
    Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.hdr, Arg.imm 1088, ())} fun (
    p_3 : Tup Val [i64]) => Expr.store (Arg.var p.fst) (Arg.var p_3.fst) (Expr.ret (Arg.imm 1, ())
    )) Blocks.nil) fun (Js_2 : Tup Cont [[]]) => Expr.let_
    {sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide), args := (Arg.var nn,
      Arg.imm 0, ())} fun (p : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p.fst) (Expr.call
    (as := [i64, i32, i32, i32]) "kissat_bve_weaken_unit" (Arg.var c.hdr, Arg.var (v <<< 1 |||
    1), Arg.var neg_off, Arg.var
    nn, ()) fun (p : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p.fst) (Expr.jump Js_2.fst ()) (
    Expr.jump Js.fst ())) (Expr.jump Js_2.fst ())) Blocks.nil) fun (Js_1 : Tup Cont [[]]) =>
    Expr.let_
    {sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide), args := (Arg.var np,
      Arg.imm 0, ())} fun (p : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p.fst) (Expr.call
    (as := [i64, i32, i32, i32]) "kissat_bve_weaken_unit" (Arg.var c.hdr, Arg.var (v <<< 1),
    Arg.imm 0, Arg.var np, ()) fun (
    p : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p.fst) (Expr.jump Js_1.fst ()) (Expr.jump Js.fst (
    ))) (Expr.jump Js_1.fst ())) Blocks.nil) fun (Js_1 : Tup Cont [[]]) => Expr.let_
    {sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide), args := (Arg.var np,
      Arg.imm 0, ())} fun (p : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p.fst) (Expr.jump Js_1.fst
    ()) (Expr.let_
    {sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide), args := (Arg.var nn,
      Arg.imm 0, ())} fun (p : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p.fst) (Expr.jump Js_1.fst
    ()) (Expr.jump Js.fst ()))) (Expr.jump Js.fst ())) Blocks.nil) fun (Js : Tup Cont [[Ty.bool]])
    => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.hdr, Arg.imm 912, ())} fun (p_3
    : Tup Val [i64]) => Expr.load i64 (Arg.var p_3.fst) fun (ld : Val i64) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.hdr, Arg.imm 904, ())} fun (p_4
    : Tup Val [i64]) => Expr.load i64 (Arg.var p_4.fst) fun (ld_1 : Val i64) => Expr.let_
    {sig := [i64, i64], code := OpCode.cmp CmpOp.ule i64 Ty.bool (by decide), args := (Arg.var ld,
      Arg.var ld_1, ())} fun (p_5 : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p_5.fst) (Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.hdr, Arg.imm 904, ())} fun (p_6
    : Tup Val [i64]) => Expr.load i64 (Arg.var p_6.fst) fun (ld : Val i64) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var c.hdr, Arg.imm 912, ())} fun (p_7
    : Tup Val [i64]) => Expr.load i64 (Arg.var p_7.fst) fun (ld_2 : Val i64) => Expr.let_
    {sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var ld, Arg.var ld_2, ())} fun (p_8 :
    Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.cmp CmpOp.ule i64 Ty.bool (by decide), args := (Arg.var
      p.fst, Arg.var p_8.fst, ())} fun (p : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p.fst) (
    Expr.jump Js.fst (Arg.imm true, ())) (Expr.jump Js.fst (Arg.imm false, ()))) (Expr.jump Js.fst
    (Arg.imm false, ()))) Blocks.nil) fun (Js : Tup Cont [[i64]]) => Expr.group (fun (Js_1 : Tup
    Cont [[]]) => Blocks.cons (fun (p : Tup Val []) => Expr.group (fun (Js_2 : Tup Cont [[i64]])
    => Blocks.cons (fun (p : Tup Val [i64]) => Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil)
    fun (Js : Tup Cont [[i64]]) => Expr.let_
    {sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide), args := (Arg.var np,
      Arg.imm 0, ())} fun (p : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (
    Arg.imm 1, ())) (Expr.let_
    {sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide), args := (Arg.var nn,
      Arg.imm 0, ())} fun (p : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (
    Arg.imm 1, ())) (Expr.jump Js.fst (Arg.imm 0, ())))) Blocks.nil) fun (Js_1 : Tup Cont [[]]) =>
    Expr.let_
    {sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide), args := (Arg.var np,
      Arg.imm 0, ())} fun (p_3 : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p_3.fst) (Expr.jump
    Js_1.fst ()) (Expr.let_
    {sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide), args := (Arg.var nn,
      Arg.imm 0, ())} fun (p_4 : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p_4.fst) (Expr.jump
    Js_1.fst ()) (Expr.group (fun (Js_2 : Tup Cont [[i64]]) => Blocks.cons (fun (p : Tup Val [i64]
    ) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 1, ())} fun (p :
    Tup Val [i64]) => Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun (Js : Tup Cont [[i64]]
    ) => Expr.jnz (Arg.var p_2.fst) (Expr.jump Js.fst (Arg.var p.fst, ())) (Expr.jump Js.fst (
    Arg.var p_1.fst, ()))))) Blocks.nil) fun (Js : Tup Cont [[i64]]) => Expr.let_
    {sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide), args := (Arg.var nn,
      Arg.imm 0, ())} fun (p : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p.fst) (Expr.call
    (as := [i64, i32, i32]) "kissat_bve_extend_need" (Arg.var c.hdr, Arg.var neg_off, Arg.var nn,
      ())
    fun (p : Tup Val [i64])
    => Expr.jump Js.fst (Arg.var p.fst, ())) (Expr.jump Js.fst (Arg.imm 0, ()))) Blocks.nil) fun (
    Js : Tup Cont [[i64]]) => Expr.let_
    {sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide), args := (Arg.var np,
      Arg.imm 0, ())} fun (p : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p.fst) (Expr.call
    (as := [i64, i32, i32]) "kissat_bve_extend_need" (Arg.var c.hdr, Arg.imm 0, Arg.var np, ()) fun
      (p
    : Tup Val [i64]) =>
    Expr.jump Js.fst (Arg.var p.fst, ())) (Expr.jump Js.fst (Arg.imm 0, ()))) Blocks.nil) fun (Js
    : Tup Cont [[]]) => Expr.let_
    {sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide), args := (Arg.var np,
      Arg.imm 0, ())} fun (p : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p.fst) (Expr.let_
    {sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide), args := (Arg.var nn,
      Arg.imm 0, ())} fun (p : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p.fst) (Expr.let_
    {sig := [i32], code := OpCode.zext 32 64, args := (Arg.var np, ())} fun (p : Tup Val [i64]) =>
    Expr.let_ {sig := [i32], code := OpCode.zext 32 64, args := (Arg.var nn, ())} fun (p_1 : Tup
    Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.var p_1.fst, ())} fun
    (p : Tup Val [i64]) => Expr.let_
    {sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide), args := (Arg.var
      p.fst, Arg.imm 2000, ())} fun (p : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p.fst) (Expr.ret
    (Arg.imm 1, ())) (Expr.jump Js.fst ())) (Expr.jump Js.fst ())) (Expr.jump Js.fst ())

private theorem bve_var_tail_wp {Γ : Env}
    (hExtNeed : Γ.Has "kissat_bve_extend_need" Spec.fullBveExtNeedSpec)
    (hWeakenUnit : Γ.Has "kissat_bve_weaken_unit" Spec.fullBveWeakenTmkSpec)
    (hInactive : Γ.Has "kissat_deactivate_variable" Internal.Spec.fullSetInactiveSpec)
    (hGatesFid : Γ.Has "kissat_find_gates" Definition.Spec.m8BveGatesSpec)
    (hGatesM7 : Γ.Has "kissat_find_gates_fallback" Definition.Spec.fullBveGatesM7Spec)
    (hResolve : Γ.Has "kissat_generate_resolvent_pair" Spec.fullBveResolvePairSpec)
    (hAssign : Γ.Has "kissat_assign_at_level" fullAssignLvlSpec)
    (hDefrag : Γ.Has "kissat_defrag_vectors" fullWstackDefragSpec)
    (hWeaken : Γ.Has "kissat_bve_weaken_clauses" Spec.fullBveWeakenTmkSpec)
    (hCommit : Γ.Has "kissat_bve_commit_resolvents" Spec.fullBveCommitResTmkSpec)
    (hFlush : Γ.Has "kissat_dense_flush_units" Dense.Spec.fullDenseFlushUnitsSpec)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {s0 s2 : FullState}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {v np nn neg_off pos_mask neg_mask gf_idx rg_idx : BitVec 32} {r_off : BitVec 64}
    {m8 : Bool} {m2 : Mem 64}
    (hm8 : m8 = decide (16384 ≤ c.scratch_cap))
    (hm8_eq : BitVec.ule 16384 (BitVec.ofNat 64 c.scratch_cap) = m8)
    (h2048 : 2048 ≤ c.scratch_cap)
    (h_pm : pos_mask = if m8 = true then 4002#32 else 1024#32)
    (h_nm : neg_mask = if m8 = true then 4066#32 else 1040#32)
    (h_gf : gf_idx = if m8 = true then 4130#32 else 1056#32)
    (h_rg : rg_idx = if m8 = true then 4131#32 else 1057#32)
    (h_roff : r_off.toNat = bveROff m8)
    (hneg_off_eq : neg_off.toNat = bveOccLim m8)
    (hv0 : v.toNat < s0.core.cur_vars)
    (hpl : (v <<< 1#32).toNat < 2 * s0.core.cur_vars)
    (hnl : ((v <<< 1#32) ||| 1#32).toNat < 2 * s0.core.cur_vars)
    (hnp_le : np.toNat ≤ bveOccLim m8) (hnn_le : nn.toNat ≤ bveOccLim m8)
    (h2lim : bveOccLim m8 + bveOccLim m8 ≤ c.scratch_cap)
    (hdw2 : FullDenseInvW c F0 F_cur s2) (htmk2 : TmkZero s2)
    (hent_p2 : ∀ i < np.toNat, FullBveEntryOkW F_cur s2 (2 * v.toNat)
      (s2.scratch.scratch_buf[i]?.getD 0#32))
    (hent_n2 : ∀ j < nn.toNat, FullBveEntryOkW F_cur s2 (2 * v.toNat + 1)
      (s2.scratch.scratch_buf[bveOccLim m8 + j]?.getD 0#32))
    (hcv2 : s2.core.cur_vars = s0.core.cur_vars)
    (hfl2 : s2.core.fuel.toNat ≤ s0.core.fuel.toNat)
    (hm2 : (FullMem c s2 ⋆ R) m2)
    (hQ : ∀ (r : BitVec 64) (s' : FullState) (m' : Mem 64),
      FullDenseInv c F0 s' → TmkZero s' →
      s0.core.cur_vars ≤ s'.core.cur_vars → s'.core.fuel.toNat ≤ s0.core.fuel.toNat →
      r = 1#64 ∨ r = 2#64 ∨ r = 20#64 → (r = 20#64 → F0.Unsat) →
      (FullMem c s' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (bveVarTailExpr c s0 v np nn neg_off pos_mask neg_mask gf_idx rg_idx r_off) m2 := by
  have hbm := bveMode_bounds h2048 hm8
  have hcv31 : s0.core.cur_vars < 2 ^ 31 := by rw [← hcv2]; exact bve_cur_vars_lt31 hdw2.1
  unfold bveVarTailExpr bveVarMainExpr
  refine wp_join_fwd (fun _ m' => m2 = m') ?_ ?_
  · intro J hJ; elim_steps_nogrp
    · exact bve_ret_q hQ ⟨hdw2.toDense, htmk2, by omega, hfl2, Or.inl rfl,
        fun h20 => by simp at h20⟩ hm2
    all_goals exact hJ () m2 rfl
  rintro _ _ m' hm_eq; subst hm_eq
  refine wp_join_fwd (fun _ m' => m2 = m') ?_ ?_
  · intro J hJ; elim_steps_nogrp
    · refine wp_call_of_spec _ _ (hExtNeed _ _ _ _ ?_)
      refine ⟨c, s2, R, rfl, hdw2.1, (by dsimp only [Arg.val]; omega), ?_, hm2,
        fun r => hJ (r, ()) m2 rfl⟩
      exact bve_extNeed_pre_of_entries hdw2 (off := 0) (fun i hi => by simpa using hent_p2 i hi)
    · exact hJ (0#64, ()) m2 rfl
  rintro _ ⟨ext_p, ⟨⟩⟩ m' hm_eq; subst hm_eq
  refine wp_join_fwd (fun _ m' => m2 = m') ?_ ?_
  · intro J hJ; elim_steps_nogrp
    · refine wp_call_of_spec _ _ (hExtNeed _ _ _ _ ?_)
      refine ⟨c, s2, R, rfl, hdw2.1, (by dsimp only [Arg.val]; omega), ?_, hm2,
        fun r => hJ (r, ()) m2 rfl⟩
      simpa [hneg_off_eq] using bve_extNeed_pre_of_entries hdw2 (off := bveOccLim m8) hent_n2
    · exact hJ (0#64, ()) m2 rfl
  rintro _ ⟨ext_n, ⟨⟩⟩ m' hm_eq; subst hm_eq
  elim_steps_nogrp
  refine wp_join_fwd (fun _ m' => m2 = m') ?_ ?_
  · intro J hJ; elim_steps_nogrp
    refine wp_join_fwd (fun _ m' => m2 = m') ?_ ?_
    · intro Jho hJho; elim_steps_nogrp
      · exact hJho () m2 rfl
      · exact hJho () m2 rfl
      · refine wp_join_fwd (fun _ m' => m2 = m') ?_ ?_
        · intro Jmx hJmx; elim_steps_nogrp <;> exact hJmx _ m2 rfl
        · rintro _ ⟨mx, ⟨⟩⟩ m' hm_eq; subst hm_eq; elim_steps_nogrp
          exact hJ _ m2 rfl
    · rintro _ _ m' hm_eq; subst hm_eq; elim_steps_nogrp
      refine wp_join_fwd (fun _ m' => m2 = m') ?_ ?_
      · intro Jbo hJbo; elim_steps_nogrp <;> exact hJbo _ m2 rfl
      · rintro _ ⟨bo, ⟨⟩⟩ m' hm_eq; subst hm_eq; elim_steps_nogrp
        exact hJ _ m2 rfl
  rintro _ ⟨_ext_m, ⟨⟩⟩ m' hm_eq; subst hm_eq
  refine wp_join_fwd (fun _ m' => m2 = m') ?_ ?_
  · intro J hJ; elim_steps_nogrp <;> exact hJ _ m2 rfl
  rintro _ ⟨ext_ok, ⟨⟩⟩ m' hm_eq; subst hm_eq
  elim_steps_nogrp
  refine wp_join_group (fun _ m' =>
      (ext_ok = false ∨ (np ≠ 0#32 ∧ nn ≠ 0#32)) ∧ m2 = m') ?_ ?_
  · rintro _ _ m' ⟨hext_pure, hm_eq⟩; subst hm_eq
    elim_steps_nogrp
    refine wp_join_group (fun (xs : Tup Val [i64, i64, i64, Ty.bool]) m' =>
        ∃ rp r_cnt w_est fit res_sz s,
        xs = (rp, r_cnt, w_est, fit, ()) ∧
        BveVarLoopsInv c F0 F_cur s0 m8 v np nn rp r_cnt w_est fit res_sz s m' R) ?_ ?_
    · rintro _ ⟨rp, r_cnt, w_est, fit, ⟨⟩⟩ m' ⟨rp', r_cnt', w_est', fit', res_sz', s, heq, hinv⟩
      cases heq
      obtain ⟨hdw, htmk, hcv, hfl, hent_p, hent_n, hro, hsc, hrb, hm⟩ := hinv
      elim_steps_nogrp
      refine wp_join_fwd (fun xs mf => ∃ fit2 sf, xs = (fit2, ()) ∧
          FullDenseInvW c F0 F_cur sf ∧ TmkZero sf ∧
          sf.core.cur_vars = s0.core.cur_vars ∧ sf.core.fuel.toNat ≤ s0.core.fuel.toNat ∧
          (∀ i < np.toNat, FullBveEntryOkW F_cur sf (2 * v.toNat)
            (sf.scratch.scratch_buf[i]?.getD 0#32)) ∧
          (∀ j < nn.toNat, FullBveEntryOkW F_cur sf (2 * v.toNat + 1)
            (sf.scratch.scratch_buf[bveOccLim m8 + j]?.getD 0#32)) ∧
          FullResBufOkW F_cur sf rp.toNat (bveROff m8) ∧ (FullMem c sf ⋆ R) mf) ?_ ?_
      · intro J_fit hJ_fit; elim_steps_nogrp
        · refine wp_fit_defrag hDefrag rfl hdw htmk hcv hfl hro hm rfl rfl hent_p hent_n hrb ?_
          intro _ fit2 sf mf hdwf htmkf hcvf hflf hpf hnf hrbf hmf
          elim_steps_nogrp
          exact hJ_fit (fit2, ()) mf
            ⟨fit2, sf, rfl, hdwf, htmkf, hcvf, hflf, hpf, hnf, hrbf, hmf⟩
        · exact hJ_fit (fit, ()) m'
            ⟨fit, s, rfl, hdw, htmk, hcv, hfl, hent_p, hent_n, hrb, hm⟩
      rintro _ ⟨fit2, ⟨⟩⟩ mf ⟨fit2', sf, heqf, hdwf, htmkf, hcvf, hflf, hpf, hnf, hrbf, hmf⟩
      cases heqf
      elim_steps_nogrp
      · have hwk_p : ∀ i < np.toNat, FullBveWeakItemOk sf.core
            (sf.scratch.scratch_buf[i]?.getD 0#32) :=
          fun i hi => by
            simpa using bve_weak_items_of_entries (off := 0)
              (fun i' hi' => by simpa using hpf i' hi') i hi
        have hwk_n : ∀ j < nn.toNat, FullBveWeakItemOk sf.core
            (sf.scratch.scratch_buf[bveOccLim m8 + j]?.getD 0#32) :=
          bve_weak_items_of_entries (off := bveOccLim m8) hnf
        refine wp_join_fwd (fun xs m'' => ∃ sw wok, xs = (wok, ()) ∧
            FullDenseInvW c F0 F_cur sw ∧ TmkZero sw ∧
            sw.core.cur_vars = s0.core.cur_vars ∧ sw.core.fuel.toNat ≤ s0.core.fuel.toNat ∧
            FullResBufOkW F_cur sw rp.toNat (bveROff m8) ∧ (FullMem c sw ⋆ R) m'') ?_ ?_
        · intro J_w hJ_w; elim_steps_nogrp
          · refine wp_weaken_seq (aoff1 := Arg.imm 0) (aoff2 := Arg.var neg_off)
              (off1 := 0) (off2 := bveOccLim m8) (cnt1 := np) (cnt2 := nn)
              hWeaken hWeakenUnit rfl hdwf htmkf hcvf hflf hro hmf hrbf
              (by rw [hcvf]; exact hpl) (by decide) (by omega)
              (fun i hi => by simpa using hwk_p i hi)
              (by rw [hcvf]; exact hnl) hneg_off_eq (by omega) hwk_n ?_
            intro _ ok sw mw hdw_w htmk_w hcv_w hfl_w hrb_w hm_w
            exact hJ_w (ok, ()) mw ⟨sw, ok, rfl, hdw_w, htmk_w, hcv_w, hfl_w, hrb_w, hm_w⟩
          · refine wp_weaken_seq (aoff1 := Arg.var neg_off) (aoff2 := Arg.imm 0)
              (off1 := bveOccLim m8) (off2 := 0) (cnt1 := nn) (cnt2 := np)
              hWeaken hWeakenUnit rfl hdwf htmkf hcvf hflf hro hmf hrbf
              (by rw [hcvf]; exact hnl) hneg_off_eq (by omega) hwk_n
              (by rw [hcvf]; exact hpl) (by decide) (by omega)
              (fun i hi => by simpa using hwk_p i hi) ?_
            intro _ ok sw mw hdw_w htmk_w hcv_w hfl_w hrb_w hm_w
            exact hJ_w (ok, ()) mw ⟨sw, ok, rfl, hdw_w, htmk_w, hcv_w, hfl_w, hrb_w, hm_w⟩
        rintro _ ⟨wok, ⟨⟩⟩ m_w ⟨sw, wok', heqw, hdww, htmkw, hcvw, hflw, hrbw, hmw⟩
        cases heqw; elim_steps_nogrp
        · exact wp_bve_var_commit hInactive hCommit hFlush rfl h_roff hv0
            hdww htmkw hcvw hflw hro hsc hrbw hmw hQ
        · have hoom := bve_oom_post hdww htmkw hcvw hflw
          exact bve_ret_q hQ ⟨hoom.1, hoom.2.1, hoom.2.2.1, hoom.2.2.2, Or.inr (Or.inl rfl),
            fun h20 => by simp at h20⟩ ‹_›
      · exact bve_ret_q hQ ⟨hdwf.toDense, htmkf, by omega, hflf, Or.inl rfl,
          fun h20 => by simp at h20⟩ hmf
    · intro J_post hJ_post
      elim_steps_nogrp
      · refine wp_bve_var_gates hGatesFid hGatesM7 rfl hm8 hm8_eq h2048 hv0 h_roff
            hbm.2.2.2.2.2.2.1 hdw2 htmk2 hcv2 hfl2 hnp_le hnn_le hent_p2 hent_n2
            hm2 ?_
        intro _ sg mg hinvg
        have hdwg := hinvg.1; have hcvg := hinvg.2.2.1; have hmg := hinvg.2.2.2.2.2.2.2.2.2
        have hro_le := hbm.2.2.2.2.2.2.1
        have hgf_lt : gf_idx.toNat < sg.scratch.scratch_buf.length := by
          rw [hdwg.1.scratch_ok.scratch_buf_len, h_gf]
          cases hm8c : m8 <;> simp [hm8c, bveROff] at hro_le ⊢ <;> omega
        have hrg_lt : rg_idx.toNat < sg.scratch.scratch_buf.length := by
          rw [hdwg.1.scratch_ok.scratch_buf_len, h_rg]
          cases hm8c : m8 <;> simp [hm8c, bveROff] at hro_le ⊢ <;> omega
        have hpl_g : (v <<< 1#32).toNat < sg.core.vals.length := by
          rw [hdwg.1.core_ok.vals_len, bve_bv32_shl1 (by omega)]
          have := hdwg.1.core_ok.cur_vars_le; omega
        elim_steps_nogrp
        · have hin := bve_loops_incon_unsat hinvg ‹_›
          exact bve_ret_q hQ ⟨hin.1, hin.2.1, hin.2.2.1, hin.2.2.2.1, Or.inr (Or.inr rfl),
            fun _ => hin.2.2.2.2⟩ hmg
        · exact bve_ret_q hQ ⟨hdwg.toDense, hinvg.2.1, by omega,
            hinvg.2.2.2.1, Or.inl rfl, fun h20 => by simp at h20⟩ hmg
        · refine wp_loop_fwd
            (fun μ (xs : Tup Val [i64, i64, i64, Ty.bool, i64, i32]) m' => ∃ s,
              xs.2.2.2.2.2.1.toNat ≤ np.toNat ∧
              μ = 2 * (np.toNat - xs.2.2.2.2.2.1.toNat) + (if xs.2.2.2.1 then 1 else 0) ∧
              BveVarLoopsInv c F0 F_cur s0 m8 v np nn xs.1 xs.2.1 xs.2.2.1 xs.2.2.2.1
                xs.2.2.2.2.1 s m' R) ?_ ?_
          · intro J_o hJ_o; elim_steps_nogrp
            exact hJ_o _ _ _ ⟨sg, Nat.zero_le _, rfl, hinvg⟩
          rintro J_o μ ⟨rp, r_cnt, w_est, fit, res_sz, i, ⟨⟩⟩ m_o
            ⟨so, hi_le, rfl, hinv_o⟩ hJ_o
          have hdw_o := hinv_o.1; have hm_o := hinv_o.2.2.2.2.2.2.2.2.2
          refine wp_join_group (fun _ m' => ∃ s,
              BveVarLoopsInv c F0 F_cur s0 m8 v np nn rp r_cnt w_est fit res_sz s m' R) ?_ ?_
          · rintro _ _ m_ex ⟨s_ex, hinv_ex⟩
            have hdw_ex := hinv_ex.1; have hm_ex := hinv_ex.2.2.2.2.2.2.2.2.2
            elim_steps_nogrp
            exact hJ_post (rp, r_cnt, w_est, fit, ()) _
              ⟨rp, r_cnt, w_est, fit, res_sz, _, rfl, bve_loops_resSz_store hinv_ex ‹_›⟩
          intro J_exit hJ_exit; elim_steps_nogrp
          · have hi_lt : i.toNat < np.toNat := ‹_›
            have hfit_true : fit = true := ‹_›
            have hpm_lt : (pos_mask + (i >>> 5#32)).toNat < so.scratch.scratch_buf.length := by
              have hpm_bv : pos_mask = BitVec.ofNat 32 (bvePosMask m8) := by
                cases hm8c : m8 <;> simp [h_pm, hm8c, bvePosMask]
              have hmw := bve_u32_mask_word_idx hnp_le hi_lt hm8
              rw [hdw_o.1.scratch_ok.scratch_buf_len, hpm_bv, hmw.2.2.1]; omega
            elim_steps_nogrp
            refine wp_join_fwd
              (fun (xs : Tup Val [i64, i64, i64, Ty.bool, i64, i32]) m' => ∃ s,
                BveVarLoopsInv c F0 F_cur s0 m8 v np nn xs.1 xs.2.1 xs.2.2.1 xs.2.2.2.1
                  xs.2.2.2.2.1 s m' R) ?_ ?_
            · intro J17 hJ17; elim_steps_nogrp
              refine wp_loop_fwd
                (fun μj (xs : Tup Val [i64, i64, i64, i64, i32]) m' => ∃ s,
                  xs.2.2.2.2.1.toNat ≤ nn.toNat ∧ μj = nn.toNat - xs.2.2.2.2.1.toNat ∧
                  BveVarLoopsInv c F0 F_cur s0 m8 v np nn xs.1 xs.2.1 xs.2.2.1 true
                    xs.2.2.2.1 s m' R) ?_ ?_
              · intro J_in hJ_in; elim_steps_nogrp
                exact hJ_in _ _ _ ⟨so, Nat.zero_le _, rfl, by simpa [hfit_true] using hinv_o⟩
              rintro J_in μj ⟨rpj, r_cntj, w_estj, res_szj, j, ⟨⟩⟩ mj
                ⟨sj, hj_le, rfl, hinv_j⟩ hJ_in
              have hdw_j := hinv_j.1; have hm_j := hinv_j.2.2.2.2.2.2.2.2.2
              elim_steps_nogrp
              · have hj_lt : j.toNat < nn.toNat := ‹_›
                have hnm_lt :
                    (neg_mask + (j >>> 5#32)).toNat < sj.scratch.scratch_buf.length := by
                  have hnm_bv : neg_mask = BitVec.ofNat 32 (bveNegMask m8) := by
                    cases hm8c : m8 <;> simp [h_nm, hm8c, bveNegMask]
                  have hmw := bve_u32_mask_word_idx hnn_le hj_lt hm8
                  rw [hdw_j.1.scratch_ok.scratch_buf_len, hnm_bv, hmw.2.2.2]; omega
                elim_steps_nogrp
                refine wp_join_fwd (fun (_ : Tup Val [Ty.bool]) m' => mj = m') ?_ ?_
                · intro J_np hJ_np; elim_steps_nogrp
                  · refine wp_join_fwd (fun (_ : Tup Val [i32]) m' => mj = m') ?_ ?_
                    · intro J_np1 hJ_np1; elim_steps_nogrp
                      · refine wp_join_fwd (fun (_ : Tup Val [Ty.bool]) m' => mj = m') ?_ ?_
                        · intro J_np2 hJ_np2; elim_steps_nogrp <;> exact hJ_np2 _ mj rfl
                        · rintro _ ⟨_, ⟨⟩⟩ m' hm_eq; subst hm_eq; elim_steps_nogrp
                          exact hJ_np1 _ mj rfl
                      · exact hJ_np1 _ mj rfl
                    · rintro _ ⟨_, ⟨⟩⟩ m' hm_eq; subst hm_eq; elim_steps_nogrp <;>
                        exact hJ_np _ mj rfl
                  · exact hJ_np _ mj rfl
                rintro _ ⟨need_p, ⟨⟩⟩ m' hm_eq; subst hm_eq
                refine wp_join_fwd
                  (fun (xs : Tup Val [i64, i64, i64, Ty.bool, i64, i32]) m' => ∃ s,
                    xs.2.2.2.2.2.1 = j ∧ xs.2.2.2.1 = true ∧
                    BveVarLoopsInv c F0 F_cur s0 m8 v np nn xs.1 xs.2.1 xs.2.2.1 true
                      xs.2.2.2.2.1 s m' R) ?_ ?_
                · intro J20 hJ20; elim_steps_nogrp
                  · refine wp_join_fwd
                      (fun (xs : Tup Val [i64, i64, i64, Ty.bool, i32]) m' => ∃ s,
                        xs.2.2.2.2.1 = j ∧ xs.2.2.2.1 = true ∧
                        BveVarLoopsInv c F0 F_cur s0 m8 v np nn xs.1 xs.2.1 xs.2.2.1 true
                          (res_szj + 1#64) s m' R) ?_ ?_
                    · intro J_a hJ_a
                      have hi_buf : i.toNat < sj.scratch.scratch_buf.length := by
                        rw [hdw_j.1.scratch_ok.scratch_buf_len]; omega
                      have hj_add : (neg_off + j).toNat = bveOccLim m8 + j.toNat := by
                        rw [BitVec.toNat_add, hneg_off_eq]
                        exact Nat.mod_eq_of_lt (by omega)
                      have hj_buf : (neg_off + j).toNat < sj.scratch.scratch_buf.length := by
                        rw [hdw_j.1.scratch_ok.scratch_buf_len, hj_add]; omega
                      have hj_buf' : bveOccLim m8 + j.toNat < sj.scratch.scratch_buf.length := by
                        rw [← hj_add]; exact hj_buf
                      elim_steps_nogrp
                      exact wp_bve_var_resolve hResolve hAssign rfl rfl rfl rfl rfl rfl hfit_true
                        hv0 hnp_le hnn_le hinv_j
                        (by simpa [Nat.mod_eq_of_lt (show i.toNat < 2 ^ 64 by omega),
                              List.getElem?_eq_getElem hi_buf] using
                            hinv_j.2.2.2.2.1 i.toNat hi_lt)
                        (by simpa [hj_add,
                              Nat.mod_eq_of_lt (show bveOccLim m8 + j.toNat < 2 ^ 64 by omega),
                              List.getElem?_eq_getElem hj_buf'] using
                            hinv_j.2.2.2.2.2.1 j.toNat hj_lt)
                        hQ
                        (fun sa ma ha => hJ_in _ (rpj, r_cntj, w_estj, res_szj + 1#64,
                          j + 1#32, ()) ma
                          (by have := bve_cur_vars_lt31 hdw2.1; simp [BitVec.toNat_add]; omega)
                          ⟨sa, by simp [BitVec.toNat_add]; omega, rfl, ha⟩)
                        (fun sr mr hrf => hJ17 _ mr ⟨sr, hrf⟩)
                        (fun _ _ _ sr mr hra => hJ_a _ mr ⟨sr, rfl, rfl, hra⟩)
                    · rintro _ ⟨rpa, r_cnta, w_esta, fita, ja, ⟨⟩⟩ ma ⟨sa, hjeq, hfeq, hinv_a⟩
                      elim_steps_nogrp
                      exact hJ20 (rpa, r_cnta, w_esta, fita, res_szj + 1#64, ja, ()) ma
                        ⟨sa, hjeq, hfeq, hinv_a⟩
                  · rw [hfit_true]
                    exact hJ20 (rpj, r_cntj, w_estj, true, res_szj, j, ()) mj
                      ⟨sj, rfl, rfl, hinv_j⟩
                · rintro _ ⟨rpn, r_cntn, w_estn, fitn, res_szn, jn, ⟨⟩⟩ mn
                    ⟨sn, hjeq, _, hinv_n⟩
                  dsimp only at hjeq; subst hjeq
                  elim_steps_nogrp
                  exact hJ_in _ (rpn, r_cntn, w_estn, res_szn, jn + 1#32, ()) mn
                    (by have := bve_cur_vars_lt31 hdw2.1; simp [BitVec.toNat_add]; omega)
                    ⟨sn, by simp [BitVec.toNat_add]; omega, rfl, hinv_n⟩
              · exact hJ17 (rpj, r_cntj, w_estj, fit, res_szj, j, ()) mj
                  ⟨sj, by simpa [hfit_true] using hinv_j⟩
              · exact hJ17 (rpj, r_cntj, w_estj, fit, res_szj, j, ()) mj
                  ⟨sj, by simpa [hfit_true] using hinv_j⟩
            · rintro _ ⟨rp17, r_cnt17, w_est17, fit17, res_sz17, j17, ⟨⟩⟩ m17 ⟨s17, hinv17⟩
              elim_steps_nogrp
              exact hJ_o _ (rp17, r_cnt17, w_est17, fit17, res_sz17, i + 1#32, ()) m17
                (by have := bve_cur_vars_lt31 hdw2.1
                    simp [BitVec.toNat_add]; cases fit17 <;> simp [hfit_true] <;> omega)
                ⟨s17, by simp [BitVec.toNat_add]; omega, rfl, hinv17⟩
          · exact hJ_exit () m_o ⟨so, hinv_o⟩
          · exact hJ_exit () m_o ⟨so, hinv_o⟩
      · have hextf : ext_ok = false := by cases ext_ok <;> first | rfl | contradiction
        exact hJ_post (r_off, 0#64, 0#64, ext_ok, ()) m2
          ⟨r_off, 0#64, 0#64, ext_ok, s2.scratch.res_sz, s2, rfl, by
            rw [hextf]
            exact bve_loops_init hdw2 htmk2 hcv2 hfl2 hent_p2 hent_n2 h_roff
              (by rw [h_roff]; exact hbm.2.2.2.2.2.2.1) hm2⟩
  · intro J_bf hJ_bf; elim_steps_nogrp
    · refine wp_join_group (fun _ m' => (np = 0#32 ∨ nn = 0#32) ∧ m2 = m') ?_ ?_
      · rintro _ _ _ ⟨_, hm_eq⟩; subst hm_eq
        exact wp_bve_var_pure hWeakenUnit hInactive rfl hv0 hpl hnl hneg_off_eq hnp_le hnn_le
          h2lim hdw2 htmk2 hcv2 hfl2 hent_p2 hent_n2 hm2 hQ
      intro J_pure hJ_pure; elim_steps_nogrp
      · exact hJ_pure () m2 ⟨Or.inl (by assumption), rfl⟩
      · exact hJ_pure () m2 ⟨Or.inr (by assumption), rfl⟩
      · exact hJ_bf () m2 ⟨Or.inr ⟨by assumption, by assumption⟩, rfl⟩
    · exact hJ_bf () m2 ⟨Or.inl (by cases ext_ok <;> first | rfl | contradiction), rfl⟩


public theorem kissat_eliminate_variable_wp (Γ : Env)
    (hCollect : Γ.Has "kissat_bve_collect_occurrences" Spec.fullBveCollectM7Spec)
    (hExtNeed : Γ.Has "kissat_bve_extend_need" Spec.fullBveExtNeedSpec)
    (hWeakenUnit : Γ.Has "kissat_bve_weaken_unit" Spec.fullBveWeakenTmkSpec)
    (hInactive : Γ.Has "kissat_deactivate_variable" Internal.Spec.fullSetInactiveSpec)
    (hGatesFid : Γ.Has "kissat_find_gates" Definition.Spec.m8BveGatesSpec)
    (hGatesM7 : Γ.Has "kissat_find_gates_fallback" Definition.Spec.fullBveGatesM7Spec)
    (hResolve : Γ.Has "kissat_generate_resolvent_pair" Spec.fullBveResolvePairSpec)
    (hAssign : Γ.Has "kissat_assign_at_level" fullAssignLvlSpec)
    (hDefrag : Γ.Has "kissat_defrag_vectors" fullWstackDefragSpec)
    (hDelBinSide : Γ.Has "kissat_remove_binary_watch" Proof.Spec.fullDeleteBinSideSpec)
    (hWeaken : Γ.Has "kissat_bve_weaken_clauses" Spec.fullBveWeakenTmkSpec)
    (hCommit : Γ.Has "kissat_bve_commit_resolvents" Spec.fullBveCommitResTmkSpec)
    (hFlush : Γ.Has "kissat_dense_flush_units" Dense.Spec.fullDenseFlushUnitsSpec) :
    ∀ a m Q X, Spec.fullBveVarM7Spec a m Q X →
      Func.wp Γ kissat_eliminate_variable_body a m Q X := by
  rintro ⟨h, v, ⟨⟩⟩ m Q X ⟨c, F0, s0, R, rfl, hdi0, htmk0, hv0, hm0, hQ⟩
  obtain ⟨F_cur, hdw0⟩ := hdi0.exists_witness
  unfold Func.wp kissat_eliminate_variable_body
  elim_steps_nogrp
  · exact bve_ret_q hQ ⟨hdw0.toDense, htmk0, Nat.le_refl _, Nat.le_refl _, Or.inl rfl,
      fun h20 => by simp at h20⟩ hm0
  · have hsc := bve_scratch_cap_lt32 (c := c)
    have h2048 : 2048 ≤ c.scratch_cap := by simp at hc; omega
    let m8 : Bool := decide (16384 ≤ c.scratch_cap)
    have hm8 : m8 = decide (16384 ≤ c.scratch_cap) := rfl
    have hm8_eq : BitVec.ule 16384 (BitVec.ofNat 64 c.scratch_cap) = m8 := by
      simp [m8, BitVec.ule, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : c.scratch_cap < 2 ^ 64)]
    have hbm := bveMode_bounds h2048 hm8
    refine wp_mux32 fun _ occ_lim h_occ => ?_
    refine wp_mux32 fun _ neg_off h_neg => ?_
    refine wp_mux32 fun _ pos_mask h_pm => ?_
    refine wp_mux32 fun _ neg_mask h_nm => ?_
    refine wp_mux32 fun _ gf_idx h_gf => ?_
    refine wp_mux32 fun _ rg_idx h_rg => ?_
    dsimp only at h_occ h_neg h_pm h_nm h_gf h_rg
    simp only [hm8_eq] at h_occ h_neg h_pm h_nm h_gf h_rg
    refine wp_join_fwd (fun xs m' => xs.1.toNat = bveROff m8 ∧ m = m') ?_ ?_
    · intro J hJ; elim_steps_nogrp
      · have h16 : 16384 ≤ c.scratch_cap := by simp at hc; omega
        apply hJ; simp [m8, h16, bveROff]
      · have h16 : ¬ 16384 ≤ c.scratch_cap := by simp at hc; omega
        apply hJ; simp [m8, h16, bveROff]
    rintro _ ⟨r_off, ⟨⟩⟩ m' hm_eq; cases hm_eq.2
    have h_roff := hm_eq.1
    elim_steps_nogrp
    have hcv31 : s0.core.cur_vars < 2 ^ 31 := bve_cur_vars_lt31 hdw0.1
    have hpl : (v <<< 1#32).toNat < 2 * s0.core.cur_vars := by rw [bve_bv32_shl1 (by omega)]; omega
    have hnl : ((v <<< 1#32) ||| 1#32).toNat < 2 * s0.core.cur_vars := by
      rw [bve_bv32_shl1_or1 (by omega)]; omega
    have hneg_off_eq : neg_off.toNat = bveOccLim m8 := by rw [h_neg]; cases m8 <;> simp [bveOccLim]
    have hocc_eq : occ_lim.toNat = bveOccLim m8 := by rw [h_occ]; cases m8 <;> simp [bveOccLim]
    dsimp only
    have h2lim : bveOccLim m8 + bveOccLim m8 ≤ c.scratch_cap := by
      have := hbm.2.1; have := hbm.2.2.1; have := hbm.2.2.2.1
      have := hbm.2.2.2.2.1; have := hbm.2.2.2.2.2.1; have := hbm.2.2.2.2.2.2.1; omega
    refine wp_call_of_spec _ _ (hCollect _ _ _ _ ?_)
    refine ⟨c, F0, F_cur, s0, 0, R, rfl, hdw0, (by dsimp only [Arg.val]; exact hpl), by simp,
      (by dsimp only [Arg.val]; rw [hocc_eq]; omega), hm0, ?_⟩
    intro np scr1 m1 s1_spec hlen1 hhold1 hpost1 hm1; dsimp only
    let s1 : FullState := { core := s0.core, scratch := { s0.scratch with scratch_buf := scr1 } }
    have hdw1 : FullDenseInvW c F0 F_cur s1 := fullDenseInvW_with_scratch_buf hdw0 hlen1
    have htmk1 : TmkZero s1 := htmk0; elim_steps_nogrp
    refine wp_call_of_spec _ _ (hCollect _ _ _ _ ?_)
    refine ⟨c, F0, F_cur, s1, bveOccLim m8, R, rfl, hdw1, (by dsimp only [Arg.val]; exact hnl),
      (by dsimp only [Arg.val]
          have hset : neg_off.setWidth 64 = BitVec.ofNat 64 (bveOccLim m8) := by
            apply BitVec.eq_of_toNat_eq
            have hlim : bveOccLim m8 < 2 ^ 32 := by cases m8 <;> simp [bveOccLim]
            simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hneg_off_eq,
              Nat.mod_eq_of_lt (by omega : bveOccLim m8 < 2 ^ 64)]
          simp [BitVec.ofNat_mul, hset]; cases m8 <;> simp [bveOccLim] <;> rfl),
      (by dsimp only [Arg.val]; rw [hocc_eq]; omega), hm1, ?_⟩
    intro nn scr2 m2 s2_spec hlen2 hhold2 hpost2 hm2; dsimp only
    let s2 : FullState := { core := s1.core, scratch := { s1.scratch with scratch_buf := scr2 } }
    have hdw2 : FullDenseInvW c F0 F_cur s2 := fullDenseInvW_with_scratch_buf hdw1 hlen2
    have htmk2 : TmkZero s2 := htmk1; elim_steps_nogrp
    refine wp_join_group (fun _ m' =>
        ((np = 0#32 ∧ nn = 0xFFFFFFFF#32) ∨ (nn = 0#32 ∧ np = 0xFFFFFFFF#32)) ∧ m2 = m')
      ?_ ?_
    · rintro _ _ _ ⟨_, rfl⟩
      elim_steps_nogrp
      · have hoom := bve_oom_post hdw2 htmk2 rfl (Nat.le_refl _)
        exact bve_ret_q hQ ⟨hoom.1, hoom.2.1, hoom.2.2.1, hoom.2.2.2, Or.inr (Or.inl rfl),
          fun h20 => by simp at h20⟩ hm
      · have hel_lt : s2.scratch.extend_len < c.extend_cap := by
          have hex := c.hext; unfold dimacsBound at hex
          have hel_le := hdw2.2.2.2.2.1.2
          have hc' : ¬ c.extend_cap % 2 ^ 64 ≤ s2_spec.scratch.extend_len % 2 ^ 64 := hc
          have heq_el : s2_spec.scratch.extend_len = s2.scratch.extend_len := rfl
          rw [heq_el, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc'
          omega
        refine wp_join_fwd (fun xs m' => xs.1.toNat < 2 * s2.core.cur_vars ∧ m2 = m') ?_ ?_
        · intro Jp hJp; elim_steps_nogrp
          · exact hJp _ m2 ⟨hpl, rfl⟩
          · exact hJp _ m2 ⟨hnl, rfl⟩
        · rintro _ ⟨pure_lit, ⟨⟩⟩ _ ⟨hpure_lt, rfl⟩
          dsimp only at hpure_lt
          exact wp_bve_var_pure_overlim hInactive hDelBinSide rfl rfl hdw2 htmk2 rfl
            (Nat.le_refl _) hv0 hpure_lt hel_lt hm2 hQ
    intro J_pl hJ_pl
    refine wp_join_fwd (fun _ m' => m2 = m') ?_ ?_
    · intro J1 hJ1; elim_steps_nogrp
      · exact hJ_pl () m2 ⟨Or.inl ⟨by assumption, by assumption⟩, rfl⟩
      all_goals exact hJ1 () m2 rfl
    rintro _ _ _ rfl
    refine wp_join_fwd (fun _ m' => m2 = m') ?_ ?_
    · intro J2 hJ2; elim_steps_nogrp
      · exact hJ_pl () m2 ⟨Or.inr ⟨by assumption, by assumption⟩, rfl⟩
      all_goals exact hJ2 () m2 rfl
    rintro _ _ _ rfl
    elim_steps_nogrp
    · exact bve_ret_q hQ ⟨hdw2.toDense, htmk2, Nat.le_refl _, Nat.le_refl _, Or.inl rfl,
        fun h20 => by simp at h20⟩ hm2
    · exact bve_ret_q hQ ⟨hdw2.toDense, htmk2, Nat.le_refl _, Nat.le_refl _, Or.inl rfl,
        fun h20 => by simp at h20⟩ hm2
    simp only [Arg.val_var, Nat.zero_add] at hpost1 hpost2
    have hsh1 : (v <<< (1 : Nat)).toNat = 2 * v.toNat := by simpa using bve_bv32_shl1 (by omega)
    have hsh1o : ((v <<< (1 : Nat)) ||| 1#32).toNat = 2 * v.toNat + 1 := by
      simpa using bve_bv32_shl1_or1 (by omega)
    have hnp_le : np.toNat ≤ bveOccLim m8 := by
      rcases hpost1 with h_eq | h1
      · exact absurd h_eq ‹np ≠ 4294967295#32›
      · rw [hocc_eq] at h1; exact h1.1
    have hnn_le : nn.toNat ≤ bveOccLim m8 := by
      rcases hpost2 with h_eq | h2
      · exact absurd h_eq ‹nn ≠ 4294967295#32›
      · rw [hocc_eq] at h2; exact h2.1
    have hent_p2 : ∀ i < np.toNat, FullBveEntryOkW F_cur s2 (2 * v.toNat)
        (s2.scratch.scratch_buf[i]?.getD 0#32) := by
      rcases hpost1 with h_eq | h1
      · exact absurd h_eq ‹np ≠ 4294967295#32›
      · exact bve_collect2_congr (c := c) hnp_le hbm.2.2.2.2.2.2.1
          (by simpa [Arg.val_var, hocc_eq] using hhold2) (fun i hi => by
            have h1' := h1.2 i hi; rw [hsh1] at h1'
            exact bveEntry_congr_core (s := s1_spec) (s' := s1) h1' rfl rfl rfl)
    have hent_n2 : ∀ j < nn.toNat, FullBveEntryOkW F_cur s2 (2 * v.toNat + 1)
        (s2.scratch.scratch_buf[bveOccLim m8 + j]?.getD 0#32) := by
      rcases hpost2 with h_eq | h2
      · exact absurd h_eq ‹nn ≠ 4294967295#32›
      · intro j hj
        exact bveEntry_congr_core (s := s2_spec) (s' := s2)
          (by simpa [hsh1o] using h2.2 j hj) rfl rfl rfl
    have hcv2 : s2.core.cur_vars = s0.core.cur_vars := rfl
    have hfl2 : s2.core.fuel.toNat ≤ s0.core.fuel.toNat := Nat.le_refl _
    have hm2' : (FullMem c s2 ⋆ R) m2 := hm2
    clear hpost1 hpost2 hhold1 hhold2 hlen1 hlen2 s2_spec s1_spec hdw1 htmk1 hm1 hm2
    exact bve_var_tail_wp hExtNeed hWeakenUnit hInactive hGatesFid hGatesM7 hResolve hAssign
      hDefrag hWeaken hCommit hFlush hm8 hm8_eq h2048 h_pm h_nm h_gf h_rg h_roff hneg_off_eq
      hv0 hpl hnl hnp_le hnn_le h2lim hdw2 htmk2 hent_p2 hent_n2 hcv2 hfl2 hm2' hQ

end LeanQbe.T.Examples.Kissat.Proof.Eliminate
