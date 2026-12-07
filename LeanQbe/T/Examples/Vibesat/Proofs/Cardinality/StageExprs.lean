/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Src.Cardinality

/-!
# Factored Stage `Expr` Definitions for `vibesat_card_refute`
(`Vibesat.Proofs.Cardinality.StageExprs`)

Exact definitional (`rfl`) decomposition of `vibesat_card_refute_body` into `8` stage
  sub-expressions
(`Pass1Edge`, `Pass1Watch`, `Pass1Outer`, `Pass2`, `Pass3`, `Pass4Mark`, `Pass4Check`, `Pass4`)
so each stage WP proof elaborates independently within default `maxHeartbeats`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Proofs.Cardinality

open LeanQbe.T
open LeanQbe.T.Examples.Vibesat.Src.Cardinality

@[expose] public def cardPass1EdgeExpr
    (u_v parPtr cszPtr degPtr seenPtr : Val i64) (v_v : Val i32)
    (J_edge : Cont [.bool]) : Expr Val Cont [i64] :=
  let p_26 : Tup Val [.bool, i64] := (false, u_v, ())
  let p : Tup Val [i32] := (v_v, ())
  let ld_5 := parPtr
  let ld_6 := cszPtr
  let ld_7 := degPtr
  let ld_8 := seenPtr
  let Js : Tup Cont [[.bool]] := (J_edge, ())
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
  Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var p_26.2.1, ()) } fun p_64 =>
  Expr.call (as := [i64, i32]) (bs := [i32]) "vibesat_card_uf_find"
    (Arg.var ld_5, Arg.var p_64.1, ()) fun p_65 =>
  Expr.call (as := [i64, i32]) (bs := [i32]) "vibesat_card_uf_find"
    (Arg.var ld_5, Arg.var p.1, ()) fun p =>
  Expr.group (sig := [[i32, i32]]) (fun _ => Blocks.cons (fun _ =>
  Expr.jump Js.1 (Arg.imm true, ())) Blocks.nil) fun Js =>
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne (i32) .bool rfl,
              args := (Arg.var p_65.1, Arg.var p.1, ()) } fun p_66 =>
  Expr.jnz (Arg.var p_66.1) (
  Expr.group (sig := [[i32, i32]]) (fun _ => Blocks.cons (fun p =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.2.1, ()) } fun p_67 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p_67.1, Arg.imm 4, ()) } fun p_68 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld_5, Arg.var p_68.1, ()) } fun p_69 =>
  Expr.store (Arg.var p.1) (Arg.var p_69.1) (
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.1, ()) } fun p_70 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p_70.1, Arg.imm 4, ()) } fun p_71 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld_6, Arg.var p_71.1, ()) } fun p_72 =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.1, ()) } fun p_73 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p_73.1, Arg.imm 4, ()) } fun p_74 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld_6, Arg.var p_74.1, ()) } fun p_75 =>
  Expr.load (i32) (Arg.var p_75.1) fun ld =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.2.1, ()) } fun p_76 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p_76.1, Arg.imm 4, ()) } fun p_77 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld_6, Arg.var p_77.1, ()) } fun p_78 =>
  Expr.load (i32) (Arg.var p_78.1) fun ld_9 =>
  Expr.let_ { sig := [i32, i32], code := OpCode.add (i32),
              args := (Arg.var ld, Arg.var ld_9, ()) } fun p_79 =>
  Expr.store (Arg.var p_79.1) (Arg.var p_72.1) (
  Expr.jump Js.1 (Arg.var p.1, Arg.var p.2.1, ())))) Blocks.nil) fun Js =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_65.1, ()) } fun p_67 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p_67.1, Arg.imm 4, ()) } fun p_68 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld_6, Arg.var p_68.1, ()) } fun p_69 =>
  Expr.load (i32) (Arg.var p_69.1) fun ld =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.1, ()) } fun p_70 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p_70.1, Arg.imm 4, ()) } fun p_71 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld_6, Arg.var p_71.1, ()) } fun p_72 =>
  Expr.load (i32) (Arg.var p_72.1) fun ld_9 =>
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult (i32) .bool rfl,
              args := (Arg.var ld, Arg.var ld_9, ()) } fun p_73 =>
  Expr.jnz (Arg.var p_73.1) (
  Expr.jump Js.1 (Arg.var p.1, Arg.var p_65.1, ())) (
  Expr.jump Js.1 (Arg.var p_65.1, Arg.var p.1, ()))) (
  Expr.jump Js.1 (Arg.var p_65.1, Arg.var p.1, ()))) Blocks.nil) fun Js =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.1, ()) } fun p_63 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p_63.1, Arg.imm 4, ()) } fun p_64 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld_5, Arg.var p_64.1, ()) } fun p_65 =>
  Expr.load (i32) (Arg.var p_65.1) fun ld =>
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq (i32) .bool rfl,
              args := (Arg.var ld, Arg.imm 4294967295, ()) } fun p_66 =>
  Expr.jnz (Arg.var p_66.1) (
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.1, ()) } fun p_67 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p_67.1, Arg.imm 4, ()) } fun p_68 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld_5, Arg.var p_68.1, ()) } fun p_69 =>
  Expr.store (Arg.var p.1) (Arg.var p_69.1) (
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.1, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p.1, Arg.imm 4, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld_6, Arg.var p.1, ()) } fun p =>
  Expr.store (t := i32) (Arg.imm 1#32) (Arg.var p.1) (
  Expr.jump Js.1 ()))) (
  Expr.jump Js.1 ())) Blocks.nil) fun Js =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p_26.2.1, Arg.imm 4, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld_5, Arg.var p.1, ()) } fun p =>
  Expr.load (i32) (Arg.var p.1) fun ld =>
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq (i32) .bool rfl,
              args := (Arg.var ld, Arg.imm 4294967295, ()) } fun p =>
  Expr.jnz (Arg.var p.1) (
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p_26.2.1, Arg.imm 4, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld_5, Arg.var p.1, ()) } fun p =>
  Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var p_26.2.1, ()) } fun p_62 =>
  Expr.store (Arg.var p_62.1) (Arg.var p.1) (
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p_26.2.1, Arg.imm 4, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld_6, Arg.var p.1, ()) } fun p =>
  Expr.store (t := i32) (Arg.imm 1#32) (Arg.var p.1) (
  Expr.jump Js.1 ()))) (
  Expr.jump Js.1 ())) Blocks.nil) fun Js =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.1, ()) } fun p_61 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p_61.1, Arg.imm 4, ()) } fun p_62 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld_8, Arg.var p_62.1, ()) } fun p_63 =>
  Expr.load (i32) (Arg.var p_63.1) fun ld =>
  Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var p_26.2.1, ()) } fun p_64 =>
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne (i32) .bool rfl,
              args := (Arg.var ld, Arg.var p_64.1, ()) } fun p_65 =>
  Expr.jnz (Arg.var p_65.1) (
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.1, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p.1, Arg.imm 4, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld_8, Arg.var p.1, ()) } fun p =>
  Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var p_26.2.1, ()) } fun p_66 =>
  Expr.store (Arg.var p_66.1) (Arg.var p.1) (
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p_26.2.1, Arg.imm 4, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld_7, Arg.var p.1, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p_26.2.1, Arg.imm 4, ()) } fun p_67 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld_7, Arg.var p_67.1, ()) } fun p_68 =>
  Expr.load (i32) (Arg.var p_68.1) fun ld =>
  Expr.let_ { sig := [i32, i32], code := OpCode.add (i32),
              args := (Arg.var ld, Arg.imm 1, ()) } fun p_69 =>
  Expr.store (Arg.var p_69.1) (Arg.var p.1) (
  Expr.jump Js.1 ()))) (
  Expr.jump Js.1 ())

@[expose] public def cardPass1WatchExpr
    (nlits valsPtr wstkPtr parPtr cszPtr degPtr seenPtr u_v endBv : Val i64)
    (anyE : Val .bool) (offBv : Val i64)
    (J_watch : Cont [.bool]) : Expr Val Cont [i64] :=
  let p_14 : Tup Val [i64] := (nlits, ())
  let ld_2 := valsPtr
  let ld_4 := wstkPtr
  let p_26 : Tup Val [.bool, i64] := (anyE, u_v, ())
  let p_40 : Tup Val [i64] := (offBv, ())
  let p : Tup Val [i64] := (endBv, ())
  let Js : Tup Cont [[.bool]] := (J_watch, ())
  Expr.group (sig := [[.bool, i64]]) (fun Js_1 => Blocks.cons (fun p_49 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult (i64) .bool rfl,
              args := (Arg.var p_49.2.1, Arg.var p.1, ()) } fun p =>
  Expr.jnz (Arg.var p.1) (
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p_49.2.1, Arg.imm 4, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld_4, Arg.var p.1, ()) } fun p =>
  Expr.load (i32) (Arg.var p.1) fun ld =>
  Expr.group (sig := [[.bool, i64]]) (fun _ => Blocks.cons (fun p =>
  Expr.jump Js_1.1 (Arg.var p.1, Arg.var p.2.1, ())) Blocks.nil) fun Js =>
  Expr.let_ { sig := [i32, i32], code := OpCode.and (i32),
              args := (Arg.var ld, Arg.imm 2147483648, ()) } fun p =>
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne (i32) .bool rfl,
              args := (Arg.var p.1, Arg.imm 0, ()) } fun p =>
  Expr.jnz (Arg.var p.1) (
  Expr.let_ { sig := [i32, i32], code := OpCode.and (i32),
              args := (Arg.var ld, Arg.imm 2147483647, ()) } fun p =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.1, ()) } fun p =>
  Expr.group (sig := [[.bool]]) (fun _ => Blocks.cons (fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var p_49.2.1, Arg.imm 1, ()) } fun p_50 =>
  Expr.jump Js.1 (Arg.var p.1, Arg.var p_50.1, ())) Blocks.nil) fun Js =>
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult (i64) .bool rfl,
              args := (Arg.var p.1, Arg.var p_14.1, ()) } fun p_50 =>
  Expr.jnz (Arg.var p_50.1) (
  Expr.let_ { sig := [i64, i64], code := OpCode.and (i64),
              args := (Arg.var p.1, Arg.imm 1, ()) } fun p_51 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne (i64) .bool rfl,
              args := (Arg.var p_51.1, Arg.imm 0, ()) } fun p_52 =>
  Expr.jnz (Arg.var p_52.1) (
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld_2, Arg.var p.1, ()) } fun p_53 =>
  Expr.load (i8) (Arg.var p_53.1) fun ld =>
  Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p_54 =>
  Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld, ()) } fun p_55 =>
  Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p_54.1, ()) } fun p_56 =>
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq (i32) .bool rfl,
              args := (Arg.var p_55.1, Arg.var p_56.1, ()) } fun p_57 =>
  Expr.jnz (Arg.var p_57.1) (
  Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_58 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.lshr (i64),
              args := (Arg.var p.1, Arg.var p_58.1, ()) } fun p =>
  Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var p.1, ()) } fun p =>
  Expr.group (sig := [[.bool]]) (fun _ => Blocks.cons (fun p =>
  Expr.jump Js.1 (Arg.var p.1, ())) Blocks.nil) fun Js =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.1, ()) } fun p_59 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne (i64) .bool rfl,
              args := (Arg.var p_59.1, Arg.var p_26.2.1, ()) } fun p_60 =>
  Expr.jnz (Arg.var p_60.1) (
  cardPass1EdgeExpr u_v parPtr cszPtr degPtr seenPtr p.1 Js.1) (
  Expr.jump Js.1 (Arg.var p_49.1, ()))) (
  Expr.jump Js.1 (Arg.var p_49.1, ()))) (
  Expr.jump Js.1 (Arg.var p_49.1, ()))) (
  Expr.jump Js.1 (Arg.var p_49.1, ()))) (
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var p_49.2.1, Arg.imm 2, ()) } fun p =>
  Expr.jump Js.1 (Arg.var p_49.1, Arg.var p.1, ()))) (
  Expr.jump Js.1 (Arg.var p_49.1, ()))) Blocks.nil) fun Js =>
  Expr.jump Js.1 (Arg.var p_26.1, Arg.var p_40.1, ())

@[expose] public def cardPass1OuterExpr
    (hp cv nlits valsPtr wvecPtr wstkPtr parPtr cszPtr degPtr seenPtr : Val i64)
    (afterPass1 : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  let p : Tup Val [i64] := (hp, ())
  let ld := cv
  let ld_2 := valsPtr
  let ld_3 := wvecPtr
  Expr.group (sig := [[.bool, i64]]) (fun Js => Blocks.cons (fun p_26 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult (i64) .bool rfl,
              args := (Arg.var p_26.2.1, Arg.var ld, ()) } fun p_27 =>
  Expr.jnz (Arg.var p_27.1) (
  Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_28 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.shl (i64),
              args := (Arg.var p_26.2.1, Arg.var p_28.1, ()) } fun p_29 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.or (i64),
              args := (Arg.var p_29.1, Arg.imm 1, ()) } fun p_30 =>
  Expr.group (sig := [[.bool]]) (fun _ => Blocks.cons (fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var p_26.2.1, Arg.imm 1, ()) } fun p_31 =>
  Expr.jump Js.1 (Arg.var p.1, Arg.var p_31.1, ())) Blocks.nil) fun Js =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld_2, Arg.var p_30.1, ()) } fun p_31 =>
  Expr.load (i8) (Arg.var p_31.1) fun ld =>
  Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p_32 =>
  Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld, ()) } fun p_33 =>
  Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p_32.1, ()) } fun p_34 =>
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq (i32) .bool rfl,
              args := (Arg.var p_33.1, Arg.var p_34.1, ()) } fun p_35 =>
  Expr.jnz (Arg.var p_35.1) (
  Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_36 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.shl (i64),
              args := (Arg.var p_30.1, Arg.var p_36.1, ()) } fun p_37 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p_37.1, Arg.imm 4, ()) } fun p_38 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld_3, Arg.var p_38.1, ()) } fun p_39 =>
  Expr.load (i32) (Arg.var p_39.1) fun ld =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p_40 =>
  Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_41 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.shl (i64),
              args := (Arg.var p_30.1, Arg.var p_41.1, ()) } fun p_42 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var p_42.1, Arg.imm 1, ()) } fun p_43 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p_43.1, Arg.imm 4, ()) } fun p_44 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld_3, Arg.var p_44.1, ()) } fun p_45 =>
  Expr.load (i32) (Arg.var p_45.1) fun ld =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p_46 =>
  Expr.group (sig := [[.bool]]) (fun _ => Blocks.cons (fun p =>
  Expr.jump Js.1 (Arg.var p.1, ())) Blocks.nil) fun Js =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var p.1, Arg.imm 56, ()) } fun p_47 =>
  Expr.load (i64) (Arg.var p_47.1) fun ld =>
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ule (i64) .bool rfl,
              args := (Arg.var p_40.1, Arg.var ld, ()) } fun p_48 =>
  Expr.jnz (Arg.var p_48.1) (
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var p.1, Arg.imm 56, ()) } fun p =>
  Expr.load (i64) (Arg.var p.1) fun ld =>
  Expr.let_ { sig := [i64, i64], code := OpCode.sub (i64),
              args := (Arg.var ld, Arg.var p_40.1, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ule (i64) .bool rfl,
              args := (Arg.var p_46.1, Arg.var p.1, ()) } fun p =>
  Expr.jnz (Arg.var p.1) (
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var p_40.1, Arg.var p_46.1, ()) } fun p =>
  cardPass1WatchExpr nlits valsPtr wstkPtr parPtr cszPtr degPtr seenPtr p_26.2.1 p.1 p_26.1 p_40.1
    Js.1) (
  Expr.jump Js.1 (Arg.var p_26.1, ()))) (
  Expr.jump Js.1 (Arg.var p_26.1, ()))) (
  Expr.jump Js.1 (Arg.var p_26.1, ()))) (
  Expr.jnz (Arg.var p_26.1) (
  afterPass1) (
  Expr.ret (Arg.imm 1, ())))) Blocks.nil) fun Js =>
  Expr.jump Js.1 (Arg.imm false, Arg.imm 0, ())

@[expose] public def cardPass2Expr
    (cv parPtr cszPtr degPtr : Val i64)
    (afterPass2 : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  let ld := cv
  let ld_5 := parPtr
  let ld_6 := cszPtr
  let ld_7 := degPtr
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p_28 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult (i64) .bool rfl,
              args := (Arg.var p_28.1, Arg.var ld, ()) } fun p_29 =>
  Expr.jnz (Arg.var p_29.1) (
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var p_28.1, Arg.imm 1, ()) } fun p =>
  Expr.jump Js.1 (Arg.var p.1, ())) Blocks.nil) fun Js =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p_28.1, Arg.imm 4, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld_5, Arg.var p.1, ()) } fun p =>
  Expr.load (i32) (Arg.var p.1) fun ld =>
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne (i32) .bool rfl,
              args := (Arg.var ld, Arg.imm 4294967295, ()) } fun p =>
  Expr.jnz (Arg.var p.1) (
  Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var p_28.1, ()) } fun p =>
  Expr.call (as := [i64, i32]) (bs := [i32]) "vibesat_card_uf_find"
    (Arg.var ld_5, Arg.var p.1, ()) fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p_28.1, Arg.imm 4, ()) } fun p_30 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld_5, Arg.var p_30.1, ()) } fun p_31 =>
  Expr.store (Arg.var p.1) (Arg.var p_31.1) (
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
  Expr.jump Js.1 ()) Blocks.nil) fun Js =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.1, ()) } fun p_32 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p_32.1, Arg.imm 4, ()) } fun p_33 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld_6, Arg.var p_33.1, ()) } fun p_34 =>
  Expr.load (i32) (Arg.var p_34.1) fun ld =>
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt (i32) .bool rfl,
              args := (Arg.var ld, Arg.imm 0, ()) } fun p_35 =>
  Expr.jnz (Arg.var p_35.1) (
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p_28.1, Arg.imm 4, ()) } fun p_36 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld_7, Arg.var p_36.1, ()) } fun p_37 =>
  Expr.load (i32) (Arg.var p_37.1) fun ld =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.1, ()) } fun p_38 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p_38.1, Arg.imm 4, ()) } fun p_39 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld_6, Arg.var p_39.1, ()) } fun p_40 =>
  Expr.load (i32) (Arg.var p_40.1) fun ld_9 =>
  Expr.let_ { sig := [i32, i32], code := OpCode.sub (i32),
              args := (Arg.var ld_9, Arg.imm 1, ()) } fun p_41 =>
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne (i32) .bool rfl,
              args := (Arg.var ld, Arg.var p_41.1, ()) } fun p_42 =>
  Expr.jnz (Arg.var p_42.1) (
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.1, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p.1, Arg.imm 4, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld_6, Arg.var p.1, ()) } fun p =>
  Expr.store (t := i32) (Arg.imm 0#32) (Arg.var p.1) (
  Expr.jump Js.1 ())) (
  Expr.jump Js.1 ())) (
  Expr.jump Js.1 ()))) (
  Expr.jump Js.1 ())) (
  afterPass2)) Blocks.nil) fun Js =>
  Expr.jump Js.1 (Arg.imm 0, ())

@[expose] public def cardPass3Expr
    (cv parPtr cszPtr : Val i64)
    (afterPass3 : Val i64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  let ld := cv
  let ld_5 := parPtr
  let ld_6 := cszPtr
  Expr.group (sig := [[i64, i64]]) (fun Js => Blocks.cons (fun p_30 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult (i64) .bool rfl,
              args := (Arg.var p_30.1, Arg.var ld, ()) } fun p_31 =>
  Expr.jnz (Arg.var p_31.1) (
  Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var p_30.1, Arg.imm 1, ()) } fun p_32 =>
  Expr.jump Js.1 (Arg.var p_32.1, Arg.var p.1, ())) Blocks.nil) fun Js =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p_30.1, Arg.imm 4, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld_5, Arg.var p.1, ()) } fun p =>
  Expr.load (i32) (Arg.var p.1) fun ld =>
  Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var p_30.1, ()) } fun p =>
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq (i32) .bool rfl,
              args := (Arg.var ld, Arg.var p.1, ()) } fun p =>
  Expr.jnz (Arg.var p.1) (
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p_30.1, Arg.imm 4, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld_6, Arg.var p.1, ()) } fun p =>
  Expr.load (i32) (Arg.var p.1) fun ld =>
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.uge (i32) .bool rfl,
              args := (Arg.var ld, Arg.imm 2, ()) } fun p =>
  Expr.jnz (Arg.var p.1) (
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var p_30.2.1, Arg.imm 1, ()) } fun p =>
  Expr.jump Js.1 (Arg.var p.1, ())) (
  Expr.jump Js.1 (Arg.var p_30.2.1, ()))) (
  Expr.jump Js.1 (Arg.var p_30.2.1, ()))) (
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq (i64) .bool rfl,
              args := (Arg.var p_30.2.1, Arg.imm 0, ()) } fun p_32 =>
  Expr.jnz (Arg.var p_32.1) (
  Expr.ret (Arg.imm 1, ())) (
  afterPass3 p_30.2.1))) Blocks.nil) fun Js =>
  Expr.jump Js.1 (Arg.imm 0, Arg.imm 0, ())

@[expose] public def cardPass4MarkExpr
    (hp valsPtr pusedPtr arPtr cref pigeons holes : Val i64) (sz : Val i32)
    (J_mark : Cont [i64, i32]) : Expr Val Cont [i64] :=
  let p : Tup Val [i64] := (hp, ())
  let ld_2 := valsPtr
  let p_23 : Tup Val [i64] := (pusedPtr, ())
  let ld := arPtr
  let p_35 : Tup Val [i64, i64] := (pigeons, cref, ())
  let p_30 : Tup Val [i64, i64] := (0#64, holes, ())
  let ld_11 := sz
  let Js : Tup Cont [[i64, i32]] := (J_mark, ())
  Expr.group (sig := [[i32]]) (fun Js_3 => Blocks.cons (fun p_56 =>
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult (i32) .bool rfl,
              args := (Arg.var p_56.1, Arg.var ld_11, ()) } fun p_57 =>
  Expr.jnz (Arg.var p_57.1) (
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var p_35.2.1, Arg.imm 3, ()) } fun p =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_56.1, ()) } fun p_58 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var p.1, Arg.var p_58.1, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p.1, Arg.imm 4, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld, Arg.var p.1, ()) } fun p =>
  Expr.load (i32) (Arg.var p.1) fun ld =>
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
  Expr.let_ { sig := [i32, i32], code := OpCode.add (i32),
              args := (Arg.var p_56.1, Arg.imm 1, ()) } fun p =>
  Expr.jump Js_3.1 (Arg.var p.1, ())) Blocks.nil) fun Js =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld_2, Arg.var p.1, ()) } fun p =>
  Expr.load (i8) (Arg.var p.1) fun ld_12 =>
  Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p =>
  Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld_12, ()) } fun p_59 =>
  Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p.1, ()) } fun p =>
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq (i32) .bool rfl,
              args := (Arg.var p_59.1, Arg.var p.1, ()) } fun p =>
  Expr.jnz (Arg.var p.1) (
  Expr.let_ { sig := [i32, i32], code := OpCode.lshr (i32),
              args := (Arg.var ld, Arg.imm 1, ()) } fun p =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.1, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p.1, Arg.imm 4, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var p_23.1, Arg.var p.1, ()) } fun p =>
  Expr.store (t := i32) (Arg.imm 1#32) (Arg.var p.1) (
  Expr.jump Js.1 ())) (
  Expr.jump Js.1 ())) (
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var p_35.1, Arg.imm 1, ()) } fun p_58 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt (i64) .bool rfl,
              args := (Arg.var p_58.1, Arg.var p_30.2.1, ()) } fun p_59 =>
  Expr.jnz (Arg.var p_59.1) (
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var p.1, Arg.imm 1024, ()) } fun p =>
  Expr.store (t := i64) (Arg.imm 1#64) (Arg.var p.1) (
  Expr.ret (Arg.imm 20, ()))) (
  Expr.jump Js.1 (Arg.var p_58.1, Arg.var p_56.1, ())))) Blocks.nil) fun Js =>
  Expr.jump Js.1 (Arg.imm 0, ())

@[expose] public def cardPass4CheckExpr
    (nlits valsPtr parPtr cszPtr pusedPtr arPtr cref : Val i64) (sz : Val i32)
    (J_chk : Cont [.bool, i32, i32]) : Expr Val Cont [i64] :=
  let p_14 : Tup Val [i64] := (nlits, ())
  let ld_2 := valsPtr
  let ld_5 := parPtr
  let ld_6 := cszPtr
  let p_23 : Tup Val [i64] := (pusedPtr, ())
  let ld := arPtr
  let p_35 : Tup Val [i64, i64] := (0#64, cref, ())
  let ld_11 := sz
  let Js : Tup Cont [[.bool, i32, i32]] := (J_chk, ())
  Expr.group (sig := [[i32, i32]]) (fun Js_2 => Blocks.cons (fun p =>
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult (i32) .bool rfl,
              args := (Arg.var p.2.1, Arg.var ld_11, ()) } fun p_54 =>
  Expr.jnz (Arg.var p_54.1) (
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var p_35.2.1, Arg.imm 3, ()) } fun p_55 =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.2.1, ()) } fun p_56 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var p_55.1, Arg.var p_56.1, ()) } fun p_57 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p_57.1, Arg.imm 4, ()) } fun p_58 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld, Arg.var p_58.1, ()) } fun p_59 =>
  Expr.load (i32) (Arg.var p_59.1) fun ld =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p_60 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge (i64) .bool rfl,
              args := (Arg.var p_60.1, Arg.var p_14.1, ()) } fun p_61 =>
  Expr.jnz (Arg.var p_61.1) (
  Expr.jump Js.1 (Arg.imm false, Arg.var p.1, Arg.var p.2.1, ())) (
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p_62 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld_2, Arg.var p_62.1, ()) } fun p_63 =>
  Expr.load (i8) (Arg.var p_63.1) fun ld_12 =>
  Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p_64 =>
  Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld_12, ()) } fun p_65 =>
  Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p_64.1, ()) } fun p_66 =>
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.sgt (i32) .bool rfl,
              args := (Arg.var p_65.1, Arg.var p_66.1, ()) } fun p_67 =>
  Expr.jnz (Arg.var p_67.1) (
  Expr.jump Js.1 (Arg.imm false, Arg.var p.1, Arg.var p.2.1, ())) (
  Expr.group (sig := [[.bool, i32]]) (fun _ => Blocks.cons (fun p_68 =>
  Expr.let_ { sig := [i32, i32], code := OpCode.add (i32),
              args := (Arg.var p.2.1, Arg.imm 1, ()) } fun p =>
  Expr.jump Js_2.1 (Arg.var p_68.2.1, Arg.var p.1, ())) Blocks.nil) fun Js_3 =>
  Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p_68 =>
  Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld_12, ()) } fun p_69 =>
  Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p_68.1, ()) } fun p_70 =>
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq (i32) .bool rfl,
              args := (Arg.var p_69.1, Arg.var p_70.1, ()) } fun p_71 =>
  Expr.jnz (Arg.var p_71.1) (
  Expr.let_ { sig := [i32, i32], code := OpCode.and (i32),
              args := (Arg.var ld, Arg.imm 1, ()) } fun p_72 =>
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne (i32) .bool rfl,
              args := (Arg.var p_72.1, Arg.imm 0, ()) } fun p_73 =>
  Expr.jnz (Arg.var p_73.1) (
  Expr.jump Js.1 (Arg.imm false, Arg.var p.1, Arg.var p.2.1, ())) (
  Expr.let_ { sig := [i32, i32], code := OpCode.lshr (i32),
              args := (Arg.var ld, Arg.imm 1, ()) } fun p_74 =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_74.1, ()) } fun p_75 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p_75.1, Arg.imm 4, ()) } fun p_76 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld_5, Arg.var p_76.1, ()) } fun p_77 =>
  Expr.load (i32) (Arg.var p_77.1) fun ld =>
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq (i32) .bool rfl,
              args := (Arg.var ld, Arg.imm 4294967295, ()) } fun p_78 =>
  Expr.jnz (Arg.var p_78.1) (
  Expr.jump Js.1 (Arg.imm false, Arg.var p.1, Arg.var p.2.1, ())) (
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p_79 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p_79.1, Arg.imm 4, ()) } fun p_80 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld_6, Arg.var p_80.1, ()) } fun p_81 =>
  Expr.load (i32) (Arg.var p_81.1) fun ld =>
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult (i32) .bool rfl,
              args := (Arg.var ld, Arg.imm 2, ()) } fun p_82 =>
  Expr.jnz (Arg.var p_82.1) (
  Expr.jump Js.1 (Arg.imm false, Arg.var p.1, Arg.var p.2.1, ())) (
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_74.1, ()) } fun p_83 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p_83.1, Arg.imm 4, ()) } fun p_84 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var p_23.1, Arg.var p_84.1, ()) } fun p_85 =>
  Expr.load (i32) (Arg.var p_85.1) fun ld =>
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne (i32) .bool rfl,
              args := (Arg.var ld, Arg.imm 0, ()) } fun p_86 =>
  Expr.jnz (Arg.var p_86.1) (
  Expr.jump Js.1 (Arg.imm false, Arg.var p.1, Arg.var p.2.1, ())) (
  Expr.let_ { sig := [i32, i32], code := OpCode.add (i32),
              args := (Arg.var p.1, Arg.imm 1, ()) } fun p =>
  Expr.jump Js_3.1 (Arg.imm true, Arg.var p.1, ())))))) (
  Expr.jump Js_3.1 (Arg.imm true, Arg.var p.1, ()))))) (
  Expr.jump Js.1 (Arg.imm true, Arg.var p.1, Arg.var p.2.1, ()))) Blocks.nil) fun Js =>
  Expr.jump Js.1 (Arg.imm 0, Arg.imm 0, ())

@[expose] public def cardPass4Expr
    (hp nlits valsPtr parPtr cszPtr pusedPtr holes : Val i64) : Expr Val Cont [i64] :=
  let p : Tup Val [i64] := (hp, ())
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var p.1, Arg.imm 112, ()) } fun p_33 =>
  Expr.load (i64) (Arg.var p_33.1) fun ld =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var p.1, Arg.imm 48, ()) } fun p_34 =>
  Expr.load (i64) (Arg.var p_34.1) fun ld_9 =>
  Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun _ =>
  Expr.ret (Arg.imm 1, ())) Blocks.nil) fun Js =>
  Expr.group (sig := [[i64, i64]]) (fun Js_1 => Blocks.cons (fun p_35 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var p_35.2.1, Arg.imm 3, ()) } fun p_36 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ule (i64) .bool rfl,
              args := (Arg.var p_36.1, Arg.var ld_9, ()) } fun p_37 =>
  Expr.jnz (Arg.var p_37.1) (
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p_35.2.1, Arg.imm 4, ()) } fun p_38 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld, Arg.var p_38.1, ()) } fun p_39 =>
  Expr.load (i32) (Arg.var p_39.1) fun ld_10 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var p_35.2.1, Arg.imm 2, ()) } fun p_40 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul (i64),
              args := (Arg.var p_40.1, Arg.imm 4, ()) } fun p_41 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var ld, Arg.var p_41.1, ()) } fun p_42 =>
  Expr.load (i32) (Arg.var p_42.1) fun ld_11 =>
  Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var p_35.2.1, ()) } fun p_43 =>
  Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
    (Arg.var p.1, Arg.var p_43.1, ()) fun p_44 =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_44.1, ()) } fun p_45 =>
  Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ule (i64) .bool rfl,
              args := (Arg.var p_45.1, Arg.var p_35.2.1, ()) } fun p_46 =>
  Expr.jnz (Arg.var p_46.1) (
  Expr.jump Js.1 (Arg.var p.1, Arg.var p_35.2.1, ())) (
  Expr.jump Js_1.1 (Arg.var p.1, Arg.var p_45.1, ()))) Blocks.nil) fun Js =>
  Expr.let_ { sig := [i32, i32], code := OpCode.or (i32),
              args := (Arg.imm 524288, Arg.imm 4194304, ()) } fun p_46 =>
  Expr.let_ { sig := [i32, i32], code := OpCode.and (i32),
              args := (Arg.var ld_10, Arg.var p_46.1, ()) } fun p_47 =>
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq (i32) .bool rfl,
              args := (Arg.var p_47.1, Arg.imm 0, ()) } fun p_48 =>
  Expr.jnz (Arg.var p_48.1) (
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.uge (i32) .bool rfl,
              args := (Arg.var ld_11, Arg.imm 2, ()) } fun p_49 =>
  Expr.jnz (Arg.var p_49.1) (
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var p_35.2.1, Arg.imm 3, ()) } fun p_50 =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_11, ()) } fun p_51 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add (i64),
              args := (Arg.var p_50.1, Arg.var p_51.1, ()) } fun p_52 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ule (i64) .bool rfl,
              args := (Arg.var p_52.1, Arg.var ld_9, ()) } fun p_53 =>
  Expr.jnz (Arg.var p_53.1) (
  Expr.group (sig := [[.bool, i32, i32]]) (fun _ => Blocks.cons (fun p_54 =>
  Expr.group (sig := [[i64, i32]]) (fun _ => Blocks.cons (fun p =>
  Expr.jump Js.1 (Arg.var p.1, ())) Blocks.nil) fun Js =>
  Expr.jnz (Arg.var p_54.1) (
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.uge (i32) .bool rfl,
              args := (Arg.var p_54.2.1, Arg.imm 1, ()) } fun p_55 =>
  Expr.jnz (Arg.var p_55.1) (
  cardPass4MarkExpr hp valsPtr pusedPtr ld p_35.2.1 p_35.1 holes ld_11 Js.1) (
  Expr.jump Js.1 (Arg.var p_35.1, Arg.var p_54.2.2.1, ()))) (
  Expr.jump Js.1 (Arg.var p_35.1, Arg.var p_54.2.2.1, ()))) Blocks.nil) fun Js =>
  cardPass4CheckExpr nlits valsPtr parPtr cszPtr pusedPtr ld p_35.2.1 ld_11 Js.1) (
  Expr.jump Js.1 (Arg.var p_35.1, ()))) (
  Expr.jump Js.1 (Arg.var p_35.1, ()))) (
  Expr.jump Js.1 (Arg.var p_35.1, ()))) (
  Expr.jump Js.1 (Arg.var p_35.1, Arg.var p_35.2.1, ()))) Blocks.nil) fun Js =>
  Expr.jump Js.1 (Arg.imm 0, Arg.imm 0, ())

end LeanQbe.T.Examples.Vibesat.Proofs.Cardinality
