/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Definition.M7bDefK6
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import LeanQbe.T.Logic.ControlComb

/-!
# Post-Scan Solve/Kitten AST & WP Proofs for `kissat_find_definition_fallback`
(`Proofs.Definition.M7bDefSolve`)

Zero `Src.*`, zero `Proof.*`, zero `FullMem`, zero `public section`,
`set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Definition

@[expose] public def m7bSolveCoreAst {V : Ty → Type} {L : List Ty → Type}
    (hp : V i64) (v np nn : V i32) (scr tmk exp k : V i64)
    (acap nv nc alen nunits teid : V i32) (ab : V .bool) (pl nl : V i32) : Expr V L [] :=
  Expr.group (sig := [[i32]]) (fun J35 => Blocks.cons (fun q36 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i32) (Arg.var q36.1, Arg.var nv, ())) fun p37 =>
  Expr.jnz (Arg.var p37.1) (
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var q36.1, ())) fun p38 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p38.1, Arg.imm 4, ())) fun p39 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var exp, Arg.var p39.1, ())) fun p40 =>
  Expr.load i32 (Arg.var p40.1) fun ld41 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld41, ())) fun p42 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p42.1, Arg.imm 4, ())) fun p43 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmk, Arg.var p43.1, ())) fun p44 =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p44.1) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.var q36.1, Arg.imm 1, ())) fun p45 =>
  Expr.jump (J35).1 (Arg.var p45.1, ()))) (
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i32) (Arg.var teid, Arg.imm 4294967295, ())) fun p46 =>
  Expr.jnz (Arg.var p46.1) (
  Expr.let_ (Op.mk (OpCode.and i32) (Arg.var teid, Arg.imm 1023, ())) fun p47 =>
  Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var teid, Arg.imm 10, ())) fun p64 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32) (Arg.var p64.1, Arg.imm 0, ())) fun p65 =>
  Expr.group (sig := [[i32]]) (fun J48 => Blocks.cons (fun q49 =>
  Expr.group (sig := [[i32]]) (fun Jz => Blocks.cons (fun qz =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i32) (Arg.var qz.1, Arg.imm 34, ())) fun pz_lt =>
  Expr.jnz (Arg.var pz_lt.1) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 1024, Arg.var qz.1, ())) fun pz1 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var pz1.1, ())) fun pz2 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var pz2.1, Arg.imm 4, ())) fun pz3 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var pz3.1, ())) fun pz4 =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var pz4.1) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.var qz.1, Arg.imm 1, ())) fun pz5 =>
  Expr.jump (Jz).1 (Arg.var pz5.1, ()))) (
  Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var p47.1, Arg.imm 5, ())) fun p50 =>
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.var q49.1, Arg.var p50.1, ())) fun p51 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p51.1, ())) fun p52 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p52.1, Arg.imm 4, ())) fun p53 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p53.1, ())) fun p54 =>
  Expr.let_ (Op.mk (OpCode.and i32) (Arg.var p47.1, Arg.imm 31, ())) fun p55 =>
  Expr.let_ (Op.mk (OpCode.shl i32) (Arg.imm 1, Arg.var p55.1, ())) fun p56 =>
  Expr.store (t := i32) (Arg.var p56.1) (Arg.var p54.1) (
  Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1056, ())) fun p57 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p57.1, Arg.imm 4, ())) fun p58 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p58.1, ())) fun p59 =>
  Expr.store (t := i32) (Arg.imm 1) (Arg.var p59.1) (
  Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1057, ())) fun p60 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p60.1, Arg.imm 4, ())) fun p61 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p61.1, ())) fun p62 =>
  Expr.store (t := i32) (Arg.imm 1) (Arg.var p62.1) (
  Expr.group (sig := [[]]) (fun J_ret => Blocks.cons (fun _ =>
  Expr.ret ()) (Blocks.nil)) fun J_after =>
  Expr.jnz (Arg.var p65.1) (
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
  Expr.jump (J_after).1 ()) (Blocks.nil)) fun J_p =>
  Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [.bool]) "kissat_def_certify_unit"
    (Arg.var hp, Arg.var v, Arg.var pl, Arg.imm 0, Arg.var np, Arg.imm 1024, ()) fun c_p =>
  Expr.jnz (Arg.var c_p.1) (Expr.jump (J_p).1 ()) (
  Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1056, ())) fun p1 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p1.1, Arg.imm 4, ())) fun p2 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p2.1, ())) fun p3 =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p3.1) (
  Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1057, ())) fun p4 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p4.1, Arg.imm 4, ())) fun p5 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p5.1, ())) fun p6 =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p6.1) (
  Expr.jump (J_p).1 ())))) (
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
  Expr.jump (J_after).1 ()) (Blocks.nil)) fun J_n =>
  Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [.bool]) "kissat_def_certify_unit"
    (Arg.var hp, Arg.var v, Arg.var nl, Arg.imm 512, Arg.var nn, Arg.imm 1040, ()) fun c_n =>
  Expr.jnz (Arg.var c_n.1) (Expr.jump (J_n).1 ()) (
  Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1056, ())) fun p1 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p1.1, Arg.imm 4, ())) fun p2 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p2.1, ())) fun p3 =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p3.1) (
  Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1057, ())) fun p4 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p4.1, Arg.imm 4, ())) fun p5 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p5.1, ())) fun p6 =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p6.1) (
  Expr.jump (J_n).1 ())))) ))))) (Blocks.nil)) fun J_z0 =>
  Expr.jump (J_z0).1 (Arg.imm 0, ())) (Blocks.nil)) fun J63 =>
  Expr.jnz (Arg.var p65.1) (
  Expr.jump (J63).1 (Arg.imm 1024, ())) (
  Expr.jump (J63).1 (Arg.imm 1040, ()))) (
  Expr.jnz (Arg.var ab) (
  Expr.ret ()) (
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32) (Arg.var nv, Arg.imm 0, ())) fun p66 =>
  Expr.jnz (Arg.var p66.1) (
  Expr.ret ()) (
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i32) (Arg.var nc, Arg.imm 2, ())) fun p67 =>
  Expr.jnz (Arg.var p67.1) (
  Expr.ret ()) (
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 0, ())) fun p68 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p68.1, Arg.imm 4, ())) fun p69 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p69.1, ())) fun p70 =>
  Expr.store (t := i32) (Arg.var nv) (Arg.var p70.1) (
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 1, ())) fun p71 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p71.1, Arg.imm 4, ())) fun p72 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p72.1, ())) fun p73 =>
  Expr.store (t := i32) (Arg.var nc) (Arg.var p73.1) (
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 2, ())) fun p74 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p74.1, Arg.imm 4, ())) fun p75 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p75.1, ())) fun p76 =>
  Expr.store (t := i32) (Arg.var nc) (Arg.var p76.1) (
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 3, ())) fun p77 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p77.1, Arg.imm 4, ())) fun p78 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p78.1, ())) fun p79 =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p79.1) (
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 4, ())) fun p80 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p80.1, Arg.imm 4, ())) fun p81 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p81.1, ())) fun p82 =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p82.1) (
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 5, ())) fun p83 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p83.1, Arg.imm 4, ())) fun p84 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p84.1, ())) fun p85 =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p85.1) (
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 6, ())) fun p86 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p86.1, Arg.imm 4, ())) fun p87 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p87.1, ())) fun p88 =>
  Expr.store (t := i32) (Arg.var nv) (Arg.var p88.1) (
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 7, ())) fun p89 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p89.1, Arg.imm 4, ())) fun p90 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p90.1, ())) fun p91 =>
  Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p91.1) (
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 8, ())) fun p92 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p92.1, Arg.imm 4, ())) fun p93 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p93.1, ())) fun p94 =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p94.1) (
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 9, ())) fun p95 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p95.1, Arg.imm 4, ())) fun p96 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p96.1, ())) fun p97 =>
  Expr.let_ (Op.mk (OpCode.sub i32) (Arg.var nv, Arg.imm 1, ())) fun p98 =>
  Expr.store (t := i32) (Arg.var p98.1) (Arg.var p97.1) (
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 10, ())) fun p99 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p99.1, Arg.imm 4, ())) fun p100 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p100.1, ())) fun p101 =>
  Expr.let_ (Op.mk (OpCode.sub i32) (Arg.var nv, Arg.imm 1, ())) fun p102 =>
  Expr.store (t := i32) (Arg.var p102.1) (Arg.var p101.1) (
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 11, ())) fun p103 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p103.1, Arg.imm 4, ())) fun p104 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p104.1, ())) fun p105 =>
  Expr.store (t := i32) (Arg.var nv) (Arg.var p105.1) (
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 12, ())) fun p106 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p106.1, Arg.imm 4, ())) fun p107 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p107.1, ())) fun p108 =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p108.1) (
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 13, ())) fun p109 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p109.1, Arg.imm 4, ())) fun p110 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p110.1, ())) fun p111 =>
  Expr.store (t := i32) (Arg.imm 512) (Arg.var p111.1) (
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 14, ())) fun p112 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p112.1, Arg.imm 4, ())) fun p113 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p113.1, ())) fun p114 =>
  Expr.store (t := i32) (Arg.var alen) (Arg.var p114.1) (
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 15, ())) fun p115 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p115.1, Arg.imm 4, ())) fun p116 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p116.1, ())) fun p117 =>
  Expr.store (t := i32) (Arg.var acap) (Arg.var p117.1) (
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 16, ())) fun p118 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p118.1, Arg.imm 4, ())) fun p119 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p119.1, ())) fun p120 =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p120.1) (
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 17, ())) fun p121 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p121.1, Arg.imm 4, ())) fun p122 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p122.1, ())) fun p123 =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p123.1) (
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 18, ())) fun p124 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p124.1, Arg.imm 4, ())) fun p125 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p125.1, ())) fun p126 =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p126.1) (
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 19, ())) fun p127 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p127.1, Arg.imm 4, ())) fun p128 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p128.1, ())) fun p129 =>
  Expr.store (t := i32) (Arg.var nunits) (Arg.var p129.1) (
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 20, ())) fun p130 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p130.1, Arg.imm 4, ())) fun p131 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p131.1, ())) fun p132 =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p132.1) (
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 21, ())) fun p133 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p133.1, Arg.imm 4, ())) fun p134 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p134.1, ())) fun p135 =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p135.1) (
  Expr.group (sig := [[i32]]) (fun J136 => Blocks.cons (fun q137 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i32) (Arg.var q137.1, Arg.var nv, ())) fun p138 =>
  Expr.jnz (Arg.var p138.1) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 32, Arg.var q137.1, ())) fun p139 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p139.1, ())) fun p140 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p140.1, Arg.imm 4, ())) fun p141 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p141.1, ())) fun p142 =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p142.1) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 96, Arg.var q137.1, ())) fun p143 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p143.1, ())) fun p144 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p144.1, Arg.imm 4, ())) fun p145 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p145.1, ())) fun p146 =>
  Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p146.1) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 416, Arg.var q137.1, ())) fun p147 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p147.1, ())) fun p148 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p148.1, Arg.imm 4, ())) fun p149 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p149.1, ())) fun p150 =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p150.1) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 288, Arg.var q137.1, ())) fun p151 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p151.1, ())) fun p152 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p152.1, Arg.imm 4, ())) fun p153 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p153.1, ())) fun p154 =>
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.var q137.1, Arg.imm 1, ())) fun p155 =>
  Expr.store (t := i32) (Arg.var p155.1) (Arg.var p154.1) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 160, Arg.var q137.1, ())) fun p156 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p156.1, ())) fun p157 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p157.1, Arg.imm 4, ())) fun p158 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p158.1, ())) fun p159 =>
  Expr.group (sig := [[i32]]) (fun J160 => Blocks.cons (fun q161 =>
  Expr.store (t := i32) (Arg.var q161.1) (Arg.var p159.1) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 224, Arg.var q137.1, ())) fun p162 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p162.1, ())) fun p163 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p163.1, Arg.imm 4, ())) fun p164 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p164.1, ())) fun p165 =>
  Expr.group (sig := [[i32]]) (fun J166 => Blocks.cons (fun q167 =>
  Expr.store (t := i32) (Arg.var q167.1) (Arg.var p165.1) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.var q137.1, Arg.imm 1, ())) fun p168 =>
  Expr.jump (J136).1 (Arg.var p168.1, ()))) (Blocks.nil)) fun J169 =>
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.var q137.1, Arg.imm 1, ())) fun p170 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.uge i32) (Arg.var p170.1, Arg.var nv, ())) fun p171 =>
  Expr.jnz (Arg.var p171.1) (
  Expr.jump (J169).1 (Arg.imm 4294967295, ())) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.var q137.1, Arg.imm 1, ())) fun p172 =>
  Expr.jump (J169).1 (Arg.var p172.1, ())))) (Blocks.nil)) fun J173 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32) (Arg.var q137.1, Arg.imm 0, ())) fun p174 =>
  Expr.jnz (Arg.var p174.1) (
  Expr.jump (J173).1 (Arg.imm 4294967295, ())) (
  Expr.let_ (Op.mk (OpCode.sub i32) (Arg.var q137.1, Arg.imm 1, ())) fun p175 =>
  Expr.jump (J173).1 (Arg.var p175.1, ()))))))) (
  Expr.group (sig := [[i32]]) (fun J176 => Blocks.cons (fun q177 =>
  Expr.let_ (Op.mk (OpCode.shl i32) (Arg.var nv, Arg.imm 1, ())) fun p178 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i32) (Arg.var q177.1, Arg.var p178.1, ())) fun p179 =>
  Expr.jnz (Arg.var p179.1) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 608, Arg.var q177.1, ())) fun p180 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p180.1, ())) fun p181 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p181.1, Arg.imm 4, ())) fun p182 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p182.1, ())) fun p183 =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p183.1) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 736, Arg.var q177.1, ())) fun p184 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p184.1, ())) fun p185 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p185.1, Arg.imm 4, ())) fun p186 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p186.1, ())) fun p187 =>
  Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p187.1) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.var q177.1, Arg.imm 1, ())) fun p188 =>
  Expr.jump (J176).1 (Arg.var p188.1, ())))) (
  m7bK6RunAst hp v np nn scr k nc pl nl
  )) (Blocks.nil)) fun J307 =>
  Expr.jump (J307).1 (Arg.imm 0, ()))) (Blocks.nil)) fun J308 =>
  Expr.jump (J308).1 (Arg.imm 0, ()))))))))))))))))))))))))))))) (Blocks.nil)) fun J309 =>
  Expr.jump (J309).1 (Arg.imm 0, ())

private theorem du_arrSet_filter_scr_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h (defUnitArrs.filter (· ≠ .scratch_buf)) vs =
      (array (t := i8) h.values vs.values ⋆
       array (t := i32) h.tmp_lits vs.tmp_lits ⋆
       array (t := i32) h.arena vs.arena ⋆
       array (t := i32) h.wsort vs.wsort ⋆
       array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
       ArrSet h (defUnitArrs.filter (· ∉ defExtractArrs)) vs) := by
  have hc := ArrSet.carve (h := h) (as := defUnitArrs.filter (· ≠ .scratch_buf))
    (sub := [.values, .tmp_lits, .arena, .wsort, .tarjan_mark]) (vs := vs)
    (by decide) (by decide) (by decide)
  have hf : (defUnitArrs.filter (· ≠ .scratch_buf)).filter
      (· ∉ [.values, .tmp_lits, .arena, .wsort, .tarjan_mark]) =
      defUnitArrs.filter (· ∉ defExtractArrs) := by decide
  rw [hf] at hc
  rw [hc]
  simp only [ArrSet, ArrSet.sepL, arrAtom_eq_array, ArrayFieldTag.ptr,
    ArrayFieldTag.elemTy, ArrVals.get, List.map, sep_emp]
  framecalc

private theorem m7b_k6_var_lit_loops_wp
    {Entry : List (List Nat) → FullHdr → ArrVals → Nat → BitVec 32 → Prop}
    {Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    (hE : DefEntryOps Entry) (hPost : DefUnitPostOps Post) (hF : DefUnitFrameOps F)
    (Γ : Env) (hΓ_w : Γ.Has "kissat_def_kitten_watch_fallback" defKittenWatchFallbackSpec)
    (hΓ_s : Γ.Has "kissat_def_kitten_solve_fallback" defKittenSolveFallbackSpec)
    (hΓ_c : Γ.Has "kissat_def_kitten_core_fallback" defKittenCoreFallbackSpec)
    (hΓ_cu : Γ.Has "kissat_def_certify_unit" (defCertifyUnitSpecWith Entry Post F))
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {Q : LeanQbe.T.Post []} {X : XPost}
    {v np nn nv nc : BitVec 32} {pl nl : BitVec 32}
    {tmp exp tm scr sl_init : List (BitVec 32)} {m21 : Mem 64}
    (hb : DefHdrBounds h0) (hl : DefArrLensOk h0 defUnitArrs vs0)
    (hv : DefValsOk F_cur h0.cur_vars.toNat h0.trail_end.toNat vs0.values)
    (hcap : m7DefMinCap ≤ h0.scratch_cap.toNat)
    (hv_lt : v.toNat < h0.cur_vars.toNat) (hnp : np.toNat ≤ m7NegOff) (hnn : nn.toNat ≤ m7NegOff)
    (hpl : pl = BitVec.ofNat 32 (2 * v.toNat)) (hnl : nl = BitVec.ofNat 32 (2 * v.toNat + 1))
    (hpos : ∀ i < np.toNat, Entry F_cur h0 vs0 (2 * v.toNat) (vs0.scratch_buf[i]?.getD 0#32))
    (hneg : ∀ j < nn.toNat,
      Entry F_cur h0 vs0 (2 * v.toNat + 1) (vs0.scratch_buf[m7NegOff + j]?.getD 0#32))
    (htmp_len : tmp.length = h0.max_vars.toNat)
    (hexp_len0 : exp.length = 2 * h0.max_vars.toNat)
    (htm_len : tm.length = 2 * h0.max_vars.toNat)
    (hscr_len : scr.length = h0.scratch_cap.toNat)
    (htmk_z : TmkZeroArr tm h0.cur_vars.toNat)
    (hpres : ∀ i, (i < 1024 ∨ i = 1059) → scr[i]? = vs0.scratch_buf[i]?)
    (hnv_le64 : nv.toNat ≤ 64) (hnc_le128 : nc.toNat ≤ 128)
    (hsl_len : sl_init.length = (scr.drop k6Base).length)
    (hk6_21 : K6BufOk sl_init)
    (h_orig : sl_init[khOrigNc]? = some nc) (h_nc : sl_init[khNc]? = some nc)
    (h_aux : ∀ cid < nc.toNat, (sl_init[2400 + cid]?.getD 0#32 &&& 1023#32).toNat < 512)
    (hm21 :
      let vsTm :=
        { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tm, scratch_buf := scr }
      (Eq (h0.At hp) ⋆ array (t := i8) h0.values vs0.values ⋆
        array (t := i32) h0.tmp_lits tmp ⋆ array (t := i32) h0.arena vs0.arena ⋆
        array (t := i32) h0.wsort exp ⋆ array (t := i32) h0.tarjan_mark tm ⋆
        array (t := i32) h0.scratch_buf (scr.take k6Base) ⋆
        array (t := i32) (h0.scratch_buf + 4384#64) sl_init ⋆
        ArrSet h0 (defUnitArrs.filter (· ∉ defExtractArrs)) vsTm ⋆ F hp h0 vsTm ⋆ R) m21)
    (hQ : ∀ h' vs' m',
      Post F_cur (h0, vs0) (h', vs') →
      TmkZeroArr vs'.tarjan_mark h0.cur_vars.toNat →
      (∀ i < np.toNat, vs'.scratch_buf[i]? = vs0.scratch_buf[i]?) →
      (∀ j < nn.toNat, vs'.scratch_buf[m7NegOff + j]? = vs0.scratch_buf[m7NegOff + j]?) →
      (vs'.scratch_buf[1059]? = vs0.scratch_buf[1059]?) →
      (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ F hp h' vs' ⋆ R) m' →
      Q () m') :
    let k := h0.scratch_buf + 4384#64
    wp Γ Q X
      (Expr.group (sig := [[i32]]) (fun J136 => Blocks.cons (fun q137 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i32) (Arg.var q137.1, Arg.var nv, ())) fun p138 =>
      Expr.jnz (Arg.var p138.1) (
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 32, Arg.var q137.1, ())) fun p139 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p139.1, ())) fun p140 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p140.1, Arg.imm 4, ())) fun p141 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p141.1, ())) fun p142 =>
      Expr.store (t := i32) (Arg.imm 0) (Arg.var p142.1) (
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 96, Arg.var q137.1, ())) fun p143 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p143.1, ())) fun p144 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p144.1, Arg.imm 4, ())) fun p145 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p145.1, ())) fun p146 =>
      Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p146.1) (
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 416, Arg.var q137.1, ())) fun p147 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p147.1, ())) fun p148 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p148.1, Arg.imm 4, ())) fun p149 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p149.1, ())) fun p150 =>
      Expr.store (t := i32) (Arg.imm 0) (Arg.var p150.1) (
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 288, Arg.var q137.1, ())) fun p151 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p151.1, ())) fun p152 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p152.1, Arg.imm 4, ())) fun p153 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p153.1, ())) fun p154 =>
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.var q137.1, Arg.imm 1, ())) fun p155 =>
      Expr.store (t := i32) (Arg.var p155.1) (Arg.var p154.1) (
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 160, Arg.var q137.1, ())) fun p156 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p156.1, ())) fun p157 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p157.1, Arg.imm 4, ())) fun p158 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p158.1, ())) fun p159 =>
      Expr.group (sig := [[i32]]) (fun _J160 => Blocks.cons (fun q161 =>
      Expr.store (t := i32) (Arg.var q161.1) (Arg.var p159.1) (
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 224, Arg.var q137.1, ())) fun p162 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p162.1, ())) fun p163 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p163.1, Arg.imm 4, ())) fun p164 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p164.1, ())) fun p165 =>
      Expr.group (sig := [[i32]]) (fun _J166 => Blocks.cons (fun q167 =>
      Expr.store (t := i32) (Arg.var q167.1) (Arg.var p165.1) (
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.var q137.1, Arg.imm 1, ())) fun p168 =>
      Expr.jump (J136).1 (Arg.var p168.1, ()))) (Blocks.nil)) fun J169 =>
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.var q137.1, Arg.imm 1, ())) fun p170 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.uge i32) (Arg.var p170.1, Arg.var nv, ())) fun p171 =>
      Expr.jnz (Arg.var p171.1) (
      Expr.jump (J169).1 (Arg.imm 4294967295, ())) (
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.var q137.1, Arg.imm 1, ())) fun p172 =>
      Expr.jump (J169).1 (Arg.var p172.1, ())))) (Blocks.nil)) fun J173 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32) (Arg.var q137.1, Arg.imm 0, ())) fun p174 =>
      Expr.jnz (Arg.var p174.1) (
      Expr.jump (J173).1 (Arg.imm 4294967295, ())) (
      Expr.let_ (Op.mk (OpCode.sub i32) (Arg.var q137.1, Arg.imm 1, ())) fun p175 =>
      Expr.jump (J173).1 (Arg.var p175.1, ()))))))) (
      Expr.group (sig := [[i32]]) (fun J176 => Blocks.cons (fun q177 =>
      Expr.let_ (Op.mk (OpCode.shl i32) (Arg.var nv, Arg.imm 1, ())) fun p178 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i32) (Arg.var q177.1, Arg.var p178.1, ())) fun p179 =>
      Expr.jnz (Arg.var p179.1) (
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 608, Arg.var q177.1, ())) fun p180 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p180.1, ())) fun p181 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p181.1, Arg.imm 4, ())) fun p182 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p182.1, ())) fun p183 =>
      Expr.store (t := i32) (Arg.imm 0) (Arg.var p183.1) (
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 736, Arg.var q177.1, ())) fun p184 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p184.1, ())) fun p185 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p185.1, Arg.imm 4, ())) fun p186 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p186.1, ())) fun p187 =>
      Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p187.1) (
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.var q177.1, Arg.imm 1, ())) fun p188 =>
      Expr.jump (J176).1 (Arg.var p188.1, ())))) (
      m7bK6RunAst hp v np nn h0.scratch_buf k nc pl nl
      )) (Blocks.nil)) fun J307 =>
      Expr.jump (J307).1 (Arg.imm 0, ()))) (Blocks.nil)) fun J308 =>
      Expr.jump (J308).1 (Arg.imm 0, ())) m21 := by
  intro k
  let vsTm : ArrVals :=
    { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tm, scratch_buf := scr }
  let scrPre := scr.take k6Base
  have hm7def : m7DefMinCap = 8192 := rfl
  have hd : dimacsBound = 2 ^ 28 := rfl
  have hsl_bd : 2912 ≤ (scr.drop k6Base).length := by
    rw [List.length_drop, hscr_len]; unfold k6Base; omega
  have hsl_lt : (scr.drop k6Base).length < 2 ^ 32 := by
    rw [← hsl_len]; have := hk6_21.2.1; omega
  let VarInv : (BitVec 32 × List (BitVec 32)) → Mem 64 → Prop := fun (i, sl) m' =>
    i.toNat ≤ nv.toNat ∧ sl.length = (scr.drop k6Base).length ∧ K6BufOk sl ∧
    sl[khOrigNc]? = some nc ∧ sl[khNc]? = some nc ∧
    (∀ cid < nc.toNat, sl[2400 + cid]? = sl_init[2400 + cid]?) ∧
    (array (t := i32) k sl ⋆
      (Eq (h0.At hp) ⋆ array (t := i8) h0.values vs0.values ⋆
        array (t := i32) h0.tmp_lits tmp ⋆ array (t := i32) h0.arena vs0.arena ⋆
        array (t := i32) h0.wsort exp ⋆ array (t := i32) h0.tarjan_mark tm ⋆
        array (t := i32) h0.scratch_buf scrPre ⋆
        ArrSet h0 (defUnitArrs.filter (· ∉ defExtractArrs)) vsTm ⋆ F hp h0 vsTm ⋆ R)) m'
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state (α := BitVec 32 × List (BitVec 32))
        (fun st => (st.1, ())) (fun st => nv.toNat - st.1.toNat) VarInv ?_ ?_
      · intro _J136 hJ136
        sym =>
          fsteps_nogrp
          ftactic =>
            have hm21' :
                (array (t := i32) k sl_init ⋆
                  (Eq (h0.At hp) ⋆ array (t := i8) h0.values vs0.values ⋆
                    array (t := i32) h0.tmp_lits tmp ⋆ array (t := i32) h0.arena vs0.arena ⋆
                    array (t := i32) h0.wsort exp ⋆ array (t := i32) h0.tarjan_mark tm ⋆
                    array (t := i32) h0.scratch_buf scrPre ⋆
                    ArrSet h0 (defUnitArrs.filter (· ∉ defExtractArrs)) vsTm ⋆
                    F hp h0 vsTm ⋆ R)) m21 := by
              dsimp only [scrPre, vsTm, k] at hm21 ⊢; framecalc
            exact hJ136 (0#32, sl_init) m21
              ⟨Nat.zero_le _, hsl_len, hk6_21, h_orig, h_nc, fun _ _ => rfl, hm21'⟩
      · rintro J136 ⟨i, sl_v⟩ m_v ⟨hi_le, hslv_len, hk6_v, hv_orig, hv_nc, hv_aux, hm_v⟩ hLoop_v
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              rename_i m_v1 pk1 hpk1 _ _ m_v2 pk2 hpk2 _ _ m_v3 pk3 hpk3 _ _
                m_v4 pk4 hpk4 hlen4 hm_v4
              have hi_lt : i.toNat < nv.toNat := by bv_omega
              have hi1_le : (i + 1#32).toNat ≤ nv.toNat := by bv_omega
              have h32_to : (32#32 + i).toNat = 32 + i.toNat := by bv_omega
              have h96_to : (96#32 + i).toNat = 96 + i.toNat := by bv_omega
              have h416_to : (416#32 + i).toNat = 416 + i.toNat := by bv_omega
              have h288_to : (288#32 + i).toNat = 288 + i.toNat := by bv_omega
              have hk6_v4 : K6BufOk pk4 := by
                rw [hpk4, hpk3, hpk2, hpk1, h32_to, h96_to, h416_to, h288_to]
                refine du_k6BufOk_set_small (du_k6BufOk_set_small (du_k6BufOk_set_small
                  (du_k6BufOk_set_small hk6_v (by omega) (by unfold khNc; omega)
                    (by unfold khAlen; omega) (by unfold khAcap; omega))
                  (by omega) (by unfold khNc; omega) (by unfold khAlen; omega)
                  (by unfold khAcap; omega))
                  (by omega) (by unfold khNc; omega) (by unfold khAlen; omega)
                  (by unfold khAcap; omega))
                  (by omega) (by unfold khNc; omega) (by unfold khAlen; omega)
                  (by unfold khAcap; omega)
              have hv4_orig : pk4[khOrigNc]? = some nc := by
                rw [hpk4, hpk3, hpk2, hpk1, h32_to, h96_to, h416_to, h288_to]
                unfold khOrigNc; repeat rw [List.getElem?_set_ne (by omega)]
                exact hv_orig
              have hv4_nc : pk4[khNc]? = some nc := by
                rw [hpk4, hpk3, hpk2, hpk1, h32_to, h96_to, h416_to, h288_to]
                unfold khNc; repeat rw [List.getElem?_set_ne (by omega)]
                exact hv_nc
              have hv4_aux : ∀ cid < nc.toNat, pk4[2400 + cid]? = sl_init[2400 + cid]? :=
                fun cid hcid => by
                  rw [hpk4, hpk3, hpk2, hpk1, h32_to, h96_to, h416_to, h288_to]
                  repeat rw [List.getElem?_set_ne (by omega)]
                  exact hv_aux cid hcid
              have hpk4_len : pk4.length = (scr.drop k6Base).length := by
                rw [hpk4, hpk3, hpk2, hpk1]; simp only [List.length_set, hslv_len]
              refine wp_join_state1 (α := BitVec 32) (t := i32) (fun q => q)
                (fun _ m' => m' = m_v4) ?_ ?_
              · intro _ q161 m_v4' hm_eq
                subst hm_eq
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rename_i m_v5 pk5 hpk5 _ hm_v5
                    have h160_to : (160#32 + i).toNat = 160 + i.toNat := by bv_omega
                    have hk6_v5 : K6BufOk pk5 := by
                      rw [hpk5, h160_to]
                      exact du_k6BufOk_set_small hk6_v4 (by omega) (by unfold khNc; omega)
                        (by unfold khAlen; omega) (by unfold khAcap; omega)
                    have hv5_orig : pk5[khOrigNc]? = some nc := by
                      rw [hpk5, h160_to]; unfold khOrigNc; rw [List.getElem?_set_ne (by omega)]
                      exact hv4_orig
                    have hv5_nc : pk5[khNc]? = some nc := by
                      rw [hpk5, h160_to]; unfold khNc; rw [List.getElem?_set_ne (by omega)]
                      exact hv4_nc
                    have hv5_aux : ∀ cid < nc.toNat, pk5[2400 + cid]? = sl_init[2400 + cid]? :=
                      fun cid hcid => by
                        rw [hpk5, h160_to, List.getElem?_set_ne (by omega)]; exact hv4_aux cid hcid
                    have hpk5_len : pk5.length = (scr.drop k6Base).length := by
                      rw [hpk5, List.length_set, hpk4_len]
                    refine wp_join_state1 (α := BitVec 32) (t := i32) (fun q => q)
                      (fun _ m' => m' = m_v5) ?_ ?_
                    · intro _ q167 m_v5' hm_eq2
                      subst hm_eq2
                      rw [Blocks.get_here]; dsimp only
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rename_i m_v6 pk6 hpk6 _ hm_v6
                          have h224_to : (224#32 + i).toNat = 224 + i.toNat := by bv_omega
                          have hk6_v6 : K6BufOk pk6 := by
                            rw [hpk6, h224_to]
                            exact du_k6BufOk_set_small hk6_v5 (by omega) (by unfold khNc; omega)
                              (by unfold khAlen; omega) (by unfold khAcap; omega)
                          have hv6_orig : pk6[khOrigNc]? = some nc := by
                            rw [hpk6, h224_to]; unfold khOrigNc
                            rw [List.getElem?_set_ne (by omega)]; exact hv5_orig
                          have hv6_nc : pk6[khNc]? = some nc := by
                            rw [hpk6, h224_to]; unfold khNc
                            rw [List.getElem?_set_ne (by omega)]; exact hv5_nc
                          have hv6_aux : ∀ cid < nc.toNat,
                              pk6[2400 + cid]? = sl_init[2400 + cid]? := fun cid hcid => by
                            rw [hpk6, h224_to, List.getElem?_set_ne (by omega)]
                            exact hv5_aux cid hcid
                          have hpk6_len : pk6.length = (scr.drop k6Base).length := by
                            rw [hpk6, List.length_set, hpk5_len]
                          have hi1_to : (i + 1#32).toNat = i.toNat + 1 := by bv_omega
                          exact hLoop_v (i + 1#32, pk6) m_v6
                            (by dsimp only; rw [hi1_to]; omega)
                            ⟨hi1_le, hpk6_len, hk6_v6, hv6_orig, hv6_nc, hv6_aux, by framecalc⟩
                    · intro J169 hJ169
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact rfl
                        · ftactic => exact rfl
              · intro J173 hJ173
                sym =>
                  fsteps_nogrp
                  · ftactic => exact rfl
                  · ftactic => exact rfl
          · ftactic =>
              let LitInv : (BitVec 32 × List (BitVec 32)) → Mem 64 → Prop := fun (li, sl) m' =>
                li.toNat ≤ 2 * nv.toNat ∧ sl.length = (scr.drop k6Base).length ∧
                K6BufOk sl ∧ sl[khOrigNc]? = some nc ∧ sl[khNc]? = some nc ∧
                (∀ cid < nc.toNat, sl[2400 + cid]? = sl_init[2400 + cid]?) ∧
                (array (t := i32) k sl ⋆
                  (Eq (h0.At hp) ⋆ array (t := i8) h0.values vs0.values ⋆
                    array (t := i32) h0.tmp_lits tmp ⋆ array (t := i32) h0.arena vs0.arena ⋆
                    array (t := i32) h0.wsort exp ⋆ array (t := i32) h0.tarjan_mark tm ⋆
                    array (t := i32) h0.scratch_buf scrPre ⋆
                    ArrSet h0 (defUnitArrs.filter (· ∉ defExtractArrs)) vsTm ⋆
                    F hp h0 vsTm ⋆ R)) m'
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_while_state (α := BitVec 32 × List (BitVec 32))
                    (fun st => (st.1, ())) (fun st => 2 * nv.toNat - st.1.toNat) LitInv ?_ ?_
                  · intro _J176 hJ176
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact hJ176 (0#32, sl_v) m_v
                          ⟨Nat.zero_le _, hslv_len, hk6_v, hv_orig, hv_nc, hv_aux, hm_v⟩
                  · rintro J176 ⟨li, sl_l⟩ m_l
                      ⟨hli_le, hsll_len, hk6_l, hl_orig, hl_nc, hl_aux, hm_l⟩ hLoop_l
                    rw [Blocks.get_here]; dsimp only
                    have hnv_shl :
                        (nv <<< ((1#32 : BitVec 32).toNat % 32)).toNat = 2 * nv.toNat := by grind
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          rename_i _hc m_l1 pkl1 hpkl1 _ _ m_l2 pkl2 hpkl2 _ hm_l2
                          have hli_lt : li.toNat < 2 * nv.toNat := by
                            rw [← hnv_shl]; bv_omega
                          have hli1_le : (li + 1#32).toNat ≤ 2 * nv.toNat := by bv_omega
                          have h608_to : (608#32 + li).toNat = 608 + li.toNat := by bv_omega
                          have h736_to : (736#32 + li).toNat = 736 + li.toNat := by bv_omega
                          have hk6_l2 : K6BufOk pkl2 := by
                            rw [hpkl2, hpkl1, h608_to, h736_to]
                            exact du_k6BufOk_set_small
                              (du_k6BufOk_set_small hk6_l
                                (by omega) (by unfold khNc; omega)
                                (by unfold khAlen; omega) (by unfold khAcap; omega))
                              (by omega) (by unfold khNc; omega)
                              (by unfold khAlen; omega) (by unfold khAcap; omega)
                          have hl2_orig : pkl2[khOrigNc]? = some nc := by
                            rw [hpkl2, hpkl1, h608_to, h736_to]; unfold khOrigNc
                            rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                            exact hl_orig
                          have hl2_nc : pkl2[khNc]? = some nc := by
                            rw [hpkl2, hpkl1, h608_to, h736_to]; unfold khNc
                            rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                            exact hl_nc
                          have hl2_aux : ∀ cid < nc.toNat,
                              pkl2[2400 + cid]? = sl_init[2400 + cid]? := fun cid hcid => by
                            rw [hpkl2, hpkl1, h608_to, h736_to]
                            rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                            exact hl_aux cid hcid
                          have hpkl2_len : pkl2.length = (scr.drop k6Base).length := by
                            rw [hpkl2, hpkl1]; simp only [List.length_set, hsll_len]
                          have hli1_to : (li + 1#32).toNat = li.toNat + 1 := by bv_omega
                          exact hLoop_l (li + 1#32, pkl2) m_l2
                            (by dsimp only; rw [hli1_to]; omega)
                            ⟨hli1_le, hpkl2_len, hk6_l2, hl2_orig, hl2_nc, hl2_aux, by framecalc⟩
                      · ftactic =>
                          have hm_init :
                              (Eq (h0.At hp) ⋆ array (t := i32) h0.scratch_buf (scr.take k6Base) ⋆
                                array (t := i32) (h0.scratch_buf + 4384#64) sl_l ⋆
                                ArrSet h0 (defUnitArrs.filter (· ≠ .scratch_buf)) vsTm ⋆
                                F hp h0 vsTm ⋆ R) m_l := by
                            rw [du_arrSet_filter_scr_eq]
                            dsimp only [scrPre, vsTm, k] at hm_l ⊢
                            framecalc
                          have hs_init := m7bSlabInv_init_of_scan hPost hF (F_cur := F_cur) hl
                            htmp_len hexp_len0 htm_len hscr_len hcap htmk_z
                            ⟨hpres, fun cid hcid => by
                              rw [hl_orig, Option.getD_some] at hcid
                              rw [hl_aux cid hcid]; exact h_aux cid hcid⟩
                            (by rw [hl_orig, hl_nc]; exact Nat.le_refl _) hk6_l hsll_len
                            hm_init
                          dsimp only [k]
                          exact m7b_k6_run_wp hE hPost hF Γ hΓ_w hΓ_s hΓ_c hΓ_cu hb hl hv hcap
                            hv_lt hnp hnn hpl hnl hpos hneg hnc_le128 hl_orig hl_nc hs_init hQ

private theorem m7b_tmk_clr_mem_step
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop} (hF : DefUnitFrameOps F)
    {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals} {R : Mem 64 → Prop}
    {tmp exp tmk tm scr scrMem : List (BitVec 32)} {m_t : Mem 64}
    (hl : DefArrLensOk h0 defUnitArrs vs0)
    (htmp_len : tmp.length = h0.max_vars.toNat)
    (hexp_len0 : exp.length = 2 * h0.max_vars.toNat)
    (htm_len : tm.length = 2 * h0.max_vars.toNat)
    (hscr_len : scr.length = h0.scratch_cap.toNat)
    (hm_t :
      let vsOld :=
        { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr }
      (Eq (h0.At hp) ⋆ array (t := i8) h0.values vs0.values ⋆
        array (t := i32) h0.tmp_lits tmp ⋆ array (t := i32) h0.arena vs0.arena ⋆
        array (t := i32) h0.wsort exp ⋆ array (t := i32) h0.tarjan_mark tm ⋆
        array (t := i32) h0.scratch_buf scrMem ⋆
        ArrSet h0 (defUnitArrs.filter (· ∉ defExtractArrs)) vsOld ⋆ F hp h0 vsOld ⋆ R) m_t) :
    let vsTm :=
      { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tm, scratch_buf := scr }
    (Eq (h0.At hp) ⋆ array (t := i8) h0.values vs0.values ⋆
      array (t := i32) h0.tmp_lits tmp ⋆ array (t := i32) h0.arena vs0.arena ⋆
      array (t := i32) h0.wsort exp ⋆ array (t := i32) h0.tarjan_mark tm ⋆
      array (t := i32) h0.scratch_buf scrMem ⋆
      ArrSet h0 (defUnitArrs.filter (· ∉ defExtractArrs)) vsTm ⋆ F hp h0 vsTm ⋆ R) m_t := by
  let vsOld := { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr }
  let vsTm := { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tm, scratch_buf := scr }
  have hF_tm : ∀ m1, F hp h0 vsOld m1 → F hp h0 vsTm m1 := fun m1 hm1 => by
    have h1 := hF.pres_workScr (hp := hp) (h := h0) (vs := vsOld)
      (fuel' := h0.fuel) (tmp' := tmp) (wsort' := exp) (tmk' := tm)
      (gu' := vs0.glue_used) (scr' := scr) (Nat.le_refl _) htmp_len hexp_len0
      htm_len (hl .glue_used (by decide)) hscr_len rfl hm1
    have hhdr0 : h0.set_fuel h0.fuel = h0 := by cases h0; rfl
    rwa [hhdr0] at h1
  have hcongr_tm :
      ArrSet h0 (defUnitArrs.filter (· ∉ defExtractArrs)) vsOld =
        ArrSet h0 (defUnitArrs.filter (· ∉ defExtractArrs)) vsTm :=
    du_arrSet_congr_workScr.trans du_arrSet_congr_workScr.symm
  have hm' := hm_t
  dsimp only at hm'
  rw [hcongr_tm] at hm'
  let P := Eq (h0.At hp) ⋆ array (t := i8) h0.values vs0.values ⋆
    array (t := i32) h0.tmp_lits tmp ⋆ array (t := i32) h0.arena vs0.arena ⋆
    array (t := i32) h0.wsort exp ⋆ array (t := i32) h0.tarjan_mark tm ⋆
    array (t := i32) h0.scratch_buf scrMem ⋆
    ArrSet h0 (defUnitArrs.filter (· ∉ defExtractArrs)) vsTm
  change (P ⋆ F hp h0 vsOld ⋆ R) m_t at hm'
  change (P ⋆ F hp h0 vsTm ⋆ R) m_t
  rw [sep_iff] at hm' ⊢
  rcases hm' with ⟨m1, m2, hu1, hd1, hmPF, hR⟩
  rw [sep_iff] at hmPF
  rcases hmPF with ⟨m3, m4, hu2, hd2, hmP, hmF⟩
  refine ⟨m1, m2, hu1, hd1, ?_, hR⟩
  rw [sep_iff]
  exact ⟨m3, m4, hu2, hd2, hmP, hF_tm _ hmF⟩

private def m7bHdr22Slab (sl0 : List (BitVec 32)) (nv nc alen acap nunits : BitVec 32) :
    List (BitVec 32) :=
  (((((((((((((((((((((sl0.set 0 nv).set 1 nc).set 2 nc).set 3 0#32).set
    4 0#32).set 5 0#32).set 6 nv).set 7 4294967295#32).set 8 0#32).set
    9 (nv - 1#32)).set 10 (nv - 1#32)).set 11 nv).set 12 0#32).set
    13 512#32).set 14 alen).set 15 acap).set 16 0#32).set 17 0#32).set
    18 0#32).set 19 nunits).set 20 0#32).set 21 0#32

private theorem m7b_hdr22_slab_get_ge22 (sl0 : List (BitVec 32))
    (nv nc alen acap nunits : BitVec 32) {i : Nat} (hi : 22 ≤ i) :
    (m7bHdr22Slab sl0 nv nc alen acap nunits)[i]? = sl0[i]? := by
  unfold m7bHdr22Slab
  repeat rw [List.getElem?_set_ne (by omega)]

private theorem m7b_hdr22_slab_props {h0 : FullHdr} {scr : List (BitVec 32)}
    {nv nc alen nunits acap : BitVec 32}
    (hk6_inv : K6ScanInv scr h0.scratch_cap.toNat nc.toNat alen.toNat nunits.toNat acap.toNat)
    (haux_scr : ∀ cid < nc.toNat,
      (scr[k6Base + k6ClAux + cid]?.getD 0#32 &&& 1023#32).toNat < 512)
    (hscr_len : scr.length = h0.scratch_cap.toNat) (hnc_le128 : nc.toNat ≤ 128) :
    let sl21 := m7bHdr22Slab (scr.drop k6Base) nv nc alen acap nunits
    sl21.length = (scr.drop k6Base).length ∧
    K6BufOk sl21 ∧
    sl21[khOrigNc]? = some nc ∧
    sl21[khNc]? = some nc ∧
    ∀ cid < nc.toNat, (sl21[2400 + cid]?.getD 0#32 &&& 1023#32).toNat < 512 := by
  intro sl21
  have hm7def : m7DefMinCap = 8192 := rfl
  have hsl0_bd : 2912 ≤ (scr.drop k6Base).length := by
    rw [List.length_drop, hscr_len]; unfold k6Base; have := hk6_inv.2.1; omega
  have hsl21_len : sl21.length = (scr.drop k6Base).length := by
    dsimp only [sl21, m7bHdr22Slab]; simp only [List.length_set]
  have hk6_21 : K6BufOk sl21 := by
    refine m7b_k6BufOk_of_hdr22 (nc32 := nc) (al32 := alen) (acap32 := acap) hk6_inv
      (by bv_omega) (by bv_omega) (by bv_omega) hsl21_len ?_ ?_ ?_ ?_
    · simp only [sl21, m7bHdr22Slab, khNc]; repeat rw [List.getElem?_set_ne (by decide)]
      rw [List.getElem?_set_self (by simp only [List.length_set]; omega)]
    · simp only [sl21, m7bHdr22Slab, khAlen]; repeat rw [List.getElem?_set_ne (by decide)]
      rw [List.getElem?_set_self (by simp only [List.length_set]; omega)]
    · simp only [sl21, m7bHdr22Slab, khAcap]; repeat rw [List.getElem?_set_ne (by decide)]
      rw [List.getElem?_set_self (by simp only [List.length_set]; omega)]
    · intro j hj; exact m7b_hdr22_slab_get_ge22 (scr.drop k6Base) nv nc alen acap nunits hj
  have h_orig : sl21[khOrigNc]? = some nc := by
    simp only [sl21, m7bHdr22Slab, khOrigNc]; repeat rw [List.getElem?_set_ne (by decide)]
    rw [List.getElem?_set_self (by simp only [List.length_set]; omega)]
  have h_nc : sl21[khNc]? = some nc := by
    simp only [sl21, m7bHdr22Slab, khNc]; repeat rw [List.getElem?_set_ne (by decide)]
    rw [List.getElem?_set_self (by simp only [List.length_set]; omega)]
  have h_aux : ∀ cid < nc.toNat, (sl21[2400 + cid]?.getD 0#32 &&& 1023#32).toNat < 512 :=
    fun cid hcid => by
      rw [m7b_hdr22_slab_get_ge22 _ _ _ _ _ _ (by omega : 22 ≤ 2400 + cid), List.getElem?_drop]
      have hidx : k6Base + (2400 + cid) = k6Base + k6ClAux + cid := by unfold k6ClAux; omega
      rw [hidx]
      exact haux_scr cid hcid
  exact ⟨hsl21_len, hk6_21, h_orig, h_nc, h_aux⟩

private theorem m7b_solve_core_hdr22_wp
    {Entry : List (List Nat) → FullHdr → ArrVals → Nat → BitVec 32 → Prop}
    {Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    (hE : DefEntryOps Entry) (hPost : DefUnitPostOps Post) (hF : DefUnitFrameOps F)
    (Γ : Env) (hΓ_w : Γ.Has "kissat_def_kitten_watch_fallback" defKittenWatchFallbackSpec)
    (hΓ_s : Γ.Has "kissat_def_kitten_solve_fallback" defKittenSolveFallbackSpec)
    (hΓ_c : Γ.Has "kissat_def_kitten_core_fallback" defKittenCoreFallbackSpec)
    (hΓ_cu : Γ.Has "kissat_def_certify_unit" (defCertifyUnitSpecWith Entry Post F))
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {Q : LeanQbe.T.Post []} {X : XPost}
    {v np nn acap nv nc alen nunits pl nl : BitVec 32}
    {tmp exp tmk tm scr pk21 : List (BitVec 32)} {m21 : Mem 64}
    (hb : DefHdrBounds h0) (hl : DefArrLensOk h0 defUnitArrs vs0)
    (hv : DefValsOk F_cur h0.cur_vars.toNat h0.trail_end.toNat vs0.values)
    (hcap : m7DefMinCap ≤ h0.scratch_cap.toNat)
    (hv_lt : v.toNat < h0.cur_vars.toNat) (hnp : np.toNat ≤ m7NegOff) (hnn : nn.toNat ≤ m7NegOff)
    (hpl : pl = BitVec.ofNat 32 (2 * v.toNat)) (hnl : nl = BitVec.ofNat 32 (2 * v.toNat + 1))
    (hpos : ∀ i < np.toNat, Entry F_cur h0 vs0 (2 * v.toNat) (vs0.scratch_buf[i]?.getD 0#32))
    (hneg : ∀ j < nn.toNat,
      Entry F_cur h0 vs0 (2 * v.toNat + 1) (vs0.scratch_buf[m7NegOff + j]?.getD 0#32))
    (htmp_len : tmp.length = h0.max_vars.toNat)
    (hexp_len0 : exp.length = 2 * h0.max_vars.toNat)
    (htm_len : tm.length = 2 * h0.max_vars.toNat)
    (hscr_len : scr.length = h0.scratch_cap.toNat)
    (htmk_z : TmkZeroArr tm h0.cur_vars.toNat)
    (hk6_inv : K6ScanInv scr h0.scratch_cap.toNat nc.toNat alen.toNat nunits.toNat acap.toNat)
    (hpres : (∀ i, (i < 1024 ∨ i = 1059) → scr[i]? = vs0.scratch_buf[i]?) ∧
      ∀ cid < nc.toNat, (scr[k6Base + k6ClAux + cid]?.getD 0#32 &&& 1023#32).toNat < 512)
    (hnv_le64 : nv.toNat ≤ 64) (hnc_le128 : nc.toNat ≤ 128)
    (hpk_eq : pk21 =
      (((((((((((((((((((((scr.set (4384 / 4) nv).set (4388 / 4) nc).set
        (4392 / 4) nc).set (4396 / 4) 0#32).set (4400 / 4) 0#32).set
        (4404 / 4) 0#32).set (4408 / 4) nv).set (4412 / 4) 4294967295#32).set
        (4416 / 4) 0#32).set (4420 / 4) (nv - 1#32)).set
        (4424 / 4) (nv - 1#32)).set (4428 / 4) nv).set (4432 / 4) 0#32).set
        (4436 / 4) 512#32).set (4440 / 4) alen).set (4444 / 4) acap).set
        (4448 / 4) 0#32).set (4452 / 4) 0#32).set (4456 / 4) 0#32).set
        (4460 / 4) nunits).set (4464 / 4) 0#32).set (4468 / 4) 0#32)
    (hm21 :
      let vsOld :=
        { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr }
      (Eq (h0.At hp) ⋆ array (t := i8) h0.values vs0.values ⋆
        array (t := i32) h0.tmp_lits tmp ⋆ array (t := i32) h0.arena vs0.arena ⋆
        array (t := i32) h0.wsort exp ⋆ array (t := i32) h0.tarjan_mark tm ⋆
        array (t := i32) h0.scratch_buf pk21 ⋆
        ArrSet h0 (defUnitArrs.filter (· ∉ defExtractArrs)) vsOld ⋆ F hp h0 vsOld ⋆ R) m21)
    (hQ : ∀ h' vs' m',
      Post F_cur (h0, vs0) (h', vs') →
      TmkZeroArr vs'.tarjan_mark h0.cur_vars.toNat →
      (∀ i < np.toNat, vs'.scratch_buf[i]? = vs0.scratch_buf[i]?) →
      (∀ j < nn.toNat, vs'.scratch_buf[m7NegOff + j]? = vs0.scratch_buf[m7NegOff + j]?) →
      (vs'.scratch_buf[1059]? = vs0.scratch_buf[1059]?) →
      (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ F hp h' vs' ⋆ R) m' →
      Q () m') :
    let k := h0.scratch_buf + 4384#64
    wp Γ Q X
      (Expr.group (sig := [[i32]]) (fun J136 => Blocks.cons (fun q137 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i32) (Arg.var q137.1, Arg.var nv, ())) fun p138 =>
      Expr.jnz (Arg.var p138.1) (
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 32, Arg.var q137.1, ())) fun p139 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p139.1, ())) fun p140 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p140.1, Arg.imm 4, ())) fun p141 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p141.1, ())) fun p142 =>
      Expr.store (t := i32) (Arg.imm 0) (Arg.var p142.1) (
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 96, Arg.var q137.1, ())) fun p143 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p143.1, ())) fun p144 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p144.1, Arg.imm 4, ())) fun p145 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p145.1, ())) fun p146 =>
      Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p146.1) (
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 416, Arg.var q137.1, ())) fun p147 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p147.1, ())) fun p148 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p148.1, Arg.imm 4, ())) fun p149 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p149.1, ())) fun p150 =>
      Expr.store (t := i32) (Arg.imm 0) (Arg.var p150.1) (
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 288, Arg.var q137.1, ())) fun p151 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p151.1, ())) fun p152 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p152.1, Arg.imm 4, ())) fun p153 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p153.1, ())) fun p154 =>
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.var q137.1, Arg.imm 1, ())) fun p155 =>
      Expr.store (t := i32) (Arg.var p155.1) (Arg.var p154.1) (
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 160, Arg.var q137.1, ())) fun p156 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p156.1, ())) fun p157 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p157.1, Arg.imm 4, ())) fun p158 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p158.1, ())) fun p159 =>
      Expr.group (sig := [[i32]]) (fun _J160 => Blocks.cons (fun q161 =>
      Expr.store (t := i32) (Arg.var q161.1) (Arg.var p159.1) (
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 224, Arg.var q137.1, ())) fun p162 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p162.1, ())) fun p163 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p163.1, Arg.imm 4, ())) fun p164 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p164.1, ())) fun p165 =>
      Expr.group (sig := [[i32]]) (fun _J166 => Blocks.cons (fun q167 =>
      Expr.store (t := i32) (Arg.var q167.1) (Arg.var p165.1) (
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.var q137.1, Arg.imm 1, ())) fun p168 =>
      Expr.jump (J136).1 (Arg.var p168.1, ()))) (Blocks.nil)) fun J169 =>
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.var q137.1, Arg.imm 1, ())) fun p170 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.uge i32) (Arg.var p170.1, Arg.var nv, ())) fun p171 =>
      Expr.jnz (Arg.var p171.1) (
      Expr.jump (J169).1 (Arg.imm 4294967295, ())) (
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.var q137.1, Arg.imm 1, ())) fun p172 =>
      Expr.jump (J169).1 (Arg.var p172.1, ())))) (Blocks.nil)) fun J173 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32) (Arg.var q137.1, Arg.imm 0, ())) fun p174 =>
      Expr.jnz (Arg.var p174.1) (
      Expr.jump (J173).1 (Arg.imm 4294967295, ())) (
      Expr.let_ (Op.mk (OpCode.sub i32) (Arg.var q137.1, Arg.imm 1, ())) fun p175 =>
      Expr.jump (J173).1 (Arg.var p175.1, ()))))))) (
      Expr.group (sig := [[i32]]) (fun J176 => Blocks.cons (fun q177 =>
      Expr.let_ (Op.mk (OpCode.shl i32) (Arg.var nv, Arg.imm 1, ())) fun p178 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i32) (Arg.var q177.1, Arg.var p178.1, ())) fun p179 =>
      Expr.jnz (Arg.var p179.1) (
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 608, Arg.var q177.1, ())) fun p180 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p180.1, ())) fun p181 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p181.1, Arg.imm 4, ())) fun p182 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p182.1, ())) fun p183 =>
      Expr.store (t := i32) (Arg.imm 0) (Arg.var p183.1) (
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 736, Arg.var q177.1, ())) fun p184 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p184.1, ())) fun p185 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p185.1, Arg.imm 4, ())) fun p186 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p186.1, ())) fun p187 =>
      Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p187.1) (
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.var q177.1, Arg.imm 1, ())) fun p188 =>
      Expr.jump (J176).1 (Arg.var p188.1, ())))) (
      m7bK6RunAst hp v np nn h0.scratch_buf k nc pl nl
      )) (Blocks.nil)) fun J307 =>
      Expr.jump (J307).1 (Arg.imm 0, ()))) (Blocks.nil)) fun J308 =>
      Expr.jump (J308).1 (Arg.imm 0, ())) m21 := by
  have hm7def : m7DefMinCap = 8192 := rfl
  have hpk_len : pk21.length = scr.length := by
    rw [hpk_eq]; simp only [List.length_set]
  have htake21 : pk21.take k6Base = scr.take k6Base := by
    rw [hpk_eq]; simp only [show k6Base = 1096 from rfl]
    repeat rw [list_take_set_ge _ (by decide)]
  let sl21 := m7bHdr22Slab (scr.drop k6Base) nv nc alen acap nunits
  have hdrop21 : pk21.drop k6Base = sl21 := by
    rw [hpk_eq]; simp only [show k6Base = 1096 from rfl]
    repeat rw [list_drop_set_ge _ (by decide)]
    rfl
  obtain ⟨hsl21_len, hk6_21, h_orig, h_nc, h_aux⟩ :=
    m7b_hdr22_slab_props hk6_inv hpres.2 hscr_len hnc_le128
  have hm21' := m7b_tmk_clr_mem_step hF hl htmp_len hexp_len0 htm_len hscr_len hm21
  rw [array_i32_k6_split h0.scratch_buf pk21 (by rw [hpk_len]; unfold k6Base; omega),
    htake21, hdrop21] at hm21'
  have hm21'' :
      let vsTm :=
        { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tm, scratch_buf := scr }
      (Eq (h0.At hp) ⋆ array (t := i8) h0.values vs0.values ⋆
        array (t := i32) h0.tmp_lits tmp ⋆ array (t := i32) h0.arena vs0.arena ⋆
        array (t := i32) h0.wsort exp ⋆ array (t := i32) h0.tarjan_mark tm ⋆
        array (t := i32) h0.scratch_buf (scr.take k6Base) ⋆
        array (t := i32) (h0.scratch_buf + 4384#64) sl21 ⋆
        ArrSet h0 (defUnitArrs.filter (· ∉ defExtractArrs)) vsTm ⋆ F hp h0 vsTm ⋆ R) m21 := by
    framecalc
  exact m7b_k6_var_lit_loops_wp hE hPost hF Γ hΓ_w hΓ_s hΓ_c hΓ_cu
    hb hl hv hcap hv_lt hnp hnn hpl hnl hpos hneg htmp_len hexp_len0
    htm_len hscr_len htmk_z hpres.1 hnv_le64 hnc_le128 hsl21_len
    hk6_21 h_orig h_nc h_aux hm21'' hQ

private theorem m7b_triv_zero_wp
    {Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    (hPost : DefUnitPostOps Post)
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    (hF : DefUnitFrameOps F)
    {Entry : List (List Nat) → FullHdr → ArrVals → Nat → BitVec 32 → Prop}
    (hE : DefEntryOps Entry)
    {Γ : Env}
    (hΓ_cu : Γ.Has "kissat_def_certify_unit" (defCertifyUnitSpecWith Entry Post F))
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {Q : LeanQbe.T.Post []} {X : XPost}
    {v np nn teid mb pl nl : BitVec 32} {tmp exp tm scr : List (BitVec 32)} {m_t : Mem 64}
    (hb : DefHdrBounds h0) (hl : DefArrLensOk h0 defUnitArrs vs0)
    (hv : DefValsOk F_cur h0.cur_vars.toNat h0.trail_end.toNat vs0.values)
    (hcap : m7DefMinCap ≤ h0.scratch_cap.toNat)
    (hv_lt : v.toNat < h0.cur_vars.toNat) (hnp : np.toNat ≤ m7NegOff) (hnn : nn.toNat ≤ m7NegOff)
    (hpl : pl = BitVec.ofNat 32 (2 * v.toNat)) (hnl : nl = BitVec.ofNat 32 (2 * v.toNat + 1))
    (hpos : ∀ i < np.toNat, Entry F_cur h0 vs0 (2 * v.toNat) (vs0.scratch_buf[i]?.getD 0#32))
    (hneg : ∀ j < nn.toNat,
      Entry F_cur h0 vs0 (2 * v.toNat + 1) (vs0.scratch_buf[m7NegOff + j]?.getD 0#32))
    (htmp_len : tmp.length = h0.max_vars.toNat) (hexp_len : exp.length = 2 * h0.max_vars.toNat)
    (htm_len : tm.length = 2 * h0.max_vars.toNat) (hscr_len : scr.length = h0.scratch_cap.toNat)
    (hpres : ∀ i, (i < 1024 ∨ i = 1059) → scr[i]? = vs0.scratch_buf[i]?)
    (htmk_z : TmkZeroArr tm h0.cur_vars.toNat)
    (hmb : mb = 1024#32 ∨ mb = 1040#32)
    (hteid : (teid &&& 1023#32).toNat < 512)
    (hm_t :
      let vsTm :=
        { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tm, scratch_buf := scr }
      (Eq (h0.At hp) ⋆ array (t := i8) h0.values vs0.values ⋆
        array (t := i32) h0.tmp_lits tmp ⋆ array (t := i32) h0.arena vs0.arena ⋆
        array (t := i32) h0.wsort exp ⋆ array (t := i32) h0.tarjan_mark tm ⋆
        array (t := i32) h0.scratch_buf scr ⋆
        ArrSet h0 (defUnitArrs.filter (· ∉ defExtractArrs)) vsTm ⋆ F hp h0 vsTm ⋆ R) m_t)
    (hQ : ∀ h' vs' m',
      Post F_cur (h0, vs0) (h', vs') →
      TmkZeroArr vs'.tarjan_mark h0.cur_vars.toNat →
      (∀ i < np.toNat, vs'.scratch_buf[i]? = vs0.scratch_buf[i]?) →
      (∀ j < nn.toNat, vs'.scratch_buf[m7NegOff + j]? = vs0.scratch_buf[m7NegOff + j]?) →
      (vs'.scratch_buf[1059]? = vs0.scratch_buf[1059]?) →
      (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ F hp h' vs' ⋆ R) m' →
      Q () m') :
    let scrp := h0.scratch_buf
    wp Γ Q X
      (Expr.group (sig := [[i32]]) (fun Jz => Blocks.cons (fun qz =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i32) (Arg.var qz.1, Arg.imm 34, ())) fun pz_lt =>
      Expr.jnz (Arg.var pz_lt.1) (
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 1024, Arg.var qz.1, ())) fun pz1 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var pz1.1, ())) fun pz2 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var pz2.1, Arg.imm 4, ())) fun pz3 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrp, Arg.var pz3.1, ())) fun pz4 =>
      Expr.store (t := i32) (Arg.imm 0) (Arg.var pz4.1) (
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.var qz.1, Arg.imm 1, ())) fun pz5 =>
      Expr.jump (Jz).1 (Arg.var pz5.1, ()))) (
      Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var (teid &&& 1023#32), Arg.imm 5, ())) fun p50 =>
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.var mb, Arg.var p50.1, ())) fun p51 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p51.1, ())) fun p52 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p52.1, Arg.imm 4, ())) fun p53 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrp, Arg.var p53.1, ())) fun p54 =>
      Expr.let_ (Op.mk (OpCode.and i32) (Arg.var (teid &&& 1023#32), Arg.imm 31, ())) fun p55 =>
      Expr.let_ (Op.mk (OpCode.shl i32) (Arg.imm 1, Arg.var p55.1, ())) fun p56 =>
      Expr.store (t := i32) (Arg.var p56.1) (Arg.var p54.1) (
      Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1056, ())) fun p57 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p57.1, Arg.imm 4, ())) fun p58 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrp, Arg.var p58.1, ())) fun p59 =>
      Expr.store (t := i32) (Arg.imm 1) (Arg.var p59.1) (
      Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1057, ())) fun p60 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p60.1, Arg.imm 4, ())) fun p61 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrp, Arg.var p61.1, ())) fun p62 =>
      Expr.store (t := i32) (Arg.imm 1) (Arg.var p62.1) (
      Expr.group (sig := [[]]) (fun _J_ret => Blocks.cons (fun _ =>
      Expr.ret ()) (Blocks.nil)) fun J_after =>
      Expr.jnz (Arg.var ((teid >>> 10#32) == 0#32)) (
      Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      Expr.jump (J_after).1 ()) (Blocks.nil)) fun J_p =>
      Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [.bool]) "kissat_def_certify_unit"
        (Arg.var hp, Arg.var v, Arg.var pl, Arg.imm 0, Arg.var np, Arg.imm 1024, ()) fun c_p =>
      Expr.jnz (Arg.var c_p.1) (Expr.jump (J_p).1 ()) (
      Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1056, ())) fun p1 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p1.1, Arg.imm 4, ())) fun p2 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrp, Arg.var p2.1, ())) fun p3 =>
      Expr.store (t := i32) (Arg.imm 0) (Arg.var p3.1) (
      Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1057, ())) fun p4 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p4.1, Arg.imm 4, ())) fun p5 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrp, Arg.var p5.1, ())) fun p6 =>
      Expr.store (t := i32) (Arg.imm 0) (Arg.var p6.1) (
      Expr.jump (J_p).1 ())))) (
      Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      Expr.jump (J_after).1 ()) (Blocks.nil)) fun J_n =>
      Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [.bool]) "kissat_def_certify_unit"
        (Arg.var hp, Arg.var v, Arg.var nl, Arg.imm 512, Arg.var nn, Arg.imm 1040, ()) fun c_n =>
      Expr.jnz (Arg.var c_n.1) (Expr.jump (J_n).1 ()) (
      Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1056, ())) fun p1 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p1.1, Arg.imm 4, ())) fun p2 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrp, Arg.var p2.1, ())) fun p3 =>
      Expr.store (t := i32) (Arg.imm 0) (Arg.var p3.1) (
      Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1057, ())) fun p4 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p4.1, Arg.imm 4, ())) fun p5 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrp, Arg.var p5.1, ())) fun p6 =>
      Expr.store (t := i32) (Arg.imm 0) (Arg.var p6.1) (
      Expr.jump (J_n).1 ())))) ))))) (Blocks.nil)) fun J_z0 =>
      Expr.jump (J_z0).1 (Arg.imm 0, ())) m_t := by
  intro scrp
  have hm7def : m7DefMinCap = 8192 := rfl
  have hfid : fidK6Base = 4192 := rfl
  have hm7neg : m7NegOff = 512 := rfl
  have hm8pos : m8PosMask = 4002 := rfl
  let ZeroInv : (BitVec 32 × List (BitVec 32)) → Mem 64 → Prop := fun (zi, scr_z) m_z =>
    zi.toNat ≤ 34 ∧ scr_z.length = h0.scratch_cap.toNat ∧
    (∀ i, (i < 1024 ∨ i = 1059) → scr_z[i]? = vs0.scratch_buf[i]?) ∧
    (let vsZ := { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tm, scratch_buf := scr_z }
     (Eq (h0.At hp) ⋆ array (t := i8) h0.values vs0.values ⋆
       array (t := i32) h0.tmp_lits tmp ⋆ array (t := i32) h0.arena vs0.arena ⋆
       array (t := i32) h0.wsort exp ⋆ array (t := i32) h0.tarjan_mark tm ⋆
       array (t := i32) scrp scr_z ⋆
       ArrSet h0 (defUnitArrs.filter (· ∉ defExtractArrs)) vsZ ⋆ F hp h0 vsZ ⋆ R) m_z)
  refine wp_while_state (α := BitVec 32 × List (BitVec 32))
    (fun st => (st.1, ())) (fun st => 34 - st.1.toNat) ZeroInv ?_ ?_
  · intro Jz hJz
    sym =>
      fsteps_nogrp
      ftactic => exact hJz (0#32, scr) m_t ⟨Nat.zero_le _, hscr_len, hpres, hm_t⟩
  · rintro Jz ⟨zi, scr_z⟩ m_z ⟨hzi_le, hscrz_len, hpresz, hm_z⟩ hZLoop
    rw [Blocks.get_here]; dsimp only at hm_z ⊢
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hzi_lt : zi.toNat < 34 := by assumption
          have hzi1 : (zi + 1#32).toNat = zi.toNat + 1 := by bv_omega
          have ha_n : (1024#32 + zi).toNat = 1024 + zi.toNat := by bv_omega
          have ha_lt : 1024 + zi.toNat < scr_z.length := by omega
          have hidx : (BitVec.setWidth 64 (1024#32 + zi) * 4#64).toNat / 4 =
              1024 + zi.toNat := by grind
          let scr_z' := scr_z.set (1024 + zi.toNat) 0#32
          have hscrz'_len : scr_z'.length = h0.scratch_cap.toNat := by
            simp only [scr_z', List.length_set]; exact hscrz_len
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i m_z1 _pk_z1 pk_hz1 _hlen_z1 _hm_z1
              subst pk_hz1
              let vsZ := { vs0 with tmp_lits := tmp, wsort := exp,
                                    tarjan_mark := tm, scratch_buf := scr_z }
              let vsZ' := { vs0 with tmp_lits := tmp, wsort := exp,
                                     tarjan_mark := tm, scratch_buf := scr_z' }
              have hF_step : ∀ mf, F hp h0 vsZ mf → F hp h0 vsZ' mf := fun mf hmf => by
                have hhdr0 : h0.set_fuel h0.fuel = h0 := by cases h0; rfl
                have h1 := hF.pres_workScr (hp := hp) (h := h0) (vs := vsZ)
                  (fuel' := h0.fuel) (tmp' := tmp) (wsort' := exp) (tmk' := tm)
                  (gu' := vs0.glue_used) (scr' := scr_z')
                  (Nat.le_refl _) htmp_len hexp_len htm_len
                  (hl .glue_used (by decide)) hscrz'_len rfl hmf
                have hvs_eq :
                    ({ vsZ with tmp_lits := tmp, wsort := exp, tarjan_mark := tm,
                                glue_used := vs0.glue_used, scratch_buf := scr_z' } : ArrVals) =
                      vsZ' := by cases vs0; rfl
                rwa [hhdr0, hvs_eq] at h1
              have h_congr :
                  ArrSet h0 (defUnitArrs.filter (· ∉ defExtractArrs)) vsZ' =
                    ArrSet h0 (defUnitArrs.filter (· ∉ defExtractArrs)) vsZ :=
                ArrSet.congr_vals (fun a ha => by
                  have hna : a ∉ defExtractArrs := by
                    simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2
                  cases a <;> first | exact absurd (by decide) hna | rfl)
              have hhm_z1 :
                  (Eq (h0.At hp) ⋆ array (t := i8) h0.values vs0.values ⋆
                    array (t := i32) h0.tmp_lits tmp ⋆ array (t := i32) h0.arena vs0.arena ⋆
                    array (t := i32) h0.wsort exp ⋆ array (t := i32) h0.tarjan_mark tm ⋆
                    array (t := i32) scrp scr_z' ⋆
                    ArrSet h0 (defUnitArrs.filter (· ∉ defExtractArrs)) vsZ' ⋆
                    F hp h0 vsZ' ⋆ R) m_z1 := by
                rw [h_congr]
                have h_m : (F hp h0 vsZ ⋆
                    (Eq (h0.At hp) ⋆ array (t := i8) h0.values vs0.values ⋆
                      array (t := i32) h0.tmp_lits tmp ⋆ array (t := i32) h0.arena vs0.arena ⋆
                      array (t := i32) h0.wsort exp ⋆ array (t := i32) h0.tarjan_mark tm ⋆
                      array (t := i32) scrp scr_z' ⋆
                      ArrSet h0 (defUnitArrs.filter (· ∉ defExtractArrs)) vsZ ⋆ R)) m_z1 := by
                  dsimp only [vsZ] at _hm_z1 ⊢
                  framecalc using _hm_z1
                have h_m' := sep_mono hF_step h_m
                dsimp only [vsZ'] at h_m' ⊢
                framecalc using h_m'
              exact hZLoop (zi + 1#32, scr_z') m_z1 (by dsimp only; rw [hzi1]; omega)
                ⟨by rw [hzi1]; omega, hscrz'_len,
                  fun i hi => by
                    dsimp only [scr_z']
                    rw [List.getElem?_set_ne (by rcases hi with hi | rfl <;> omega)]
                    exact hpresz i hi, hhm_z1⟩
      · ftactic =>
          let widx := mb + ((teid &&& 1023#32) >>> 5)
          have hsh_lt : ((teid &&& 1023#32) >>> 5).toNat < 32 := by grind
          have hwidx : 1024 ≤ widx.toNat ∧ widx.toNat < k6Base ∧ widx.toNat ≠ 1059 := by
            dsimp only [widx]; have : k6Base = 1096 := rfl
            rcases hmb with rfl | rfl <;> bv_omega
          have hw_len : widx.toNat < scr_z.length := by
            have : k6Base = 1096 := rfl; omega
          have hscrz_lt : scr_z.length < 2 ^ 30 := by
            have := hb.scratch_cap_lt; have : dimacsBound = 2 ^ 28 := rfl; omega
          have h1056_lt : 1056 < scr_z.length := by omega
          have h1057_lt : 1057 < scr_z.length := by omega
          have hidx_w : (BitVec.setWidth 64 widx * 4#64).toNat / 4 = widx.toNat := by grind
          have h1056_d : (BitVec.signExtend 64 1056#32 * 4#64).toNat / 4 = 1056 := by decide
          have h1057_d : (BitVec.signExtend 64 1057#32 * 4#64).toNat / 4 = 1057 := by decide
          let bit := 1#32 <<< (teid &&& 1023#32 &&& 31#32)
          have hbit_eq :
              (1#32 : BitVec 32) <<< ((teid &&& 1023#32 &&& 31#32).toNat % 32) = bit := by
            have hlt32 : (teid &&& 1023#32 &&& 31#32).toNat < 32 := by grind
            rw [Nat.mod_eq_of_lt hlt32]; rfl
          let scr1 := scr_z.set widx.toNat bit
          let scr2 := (scr1.set 1056 1#32).set 1057 1#32
          let vs2 : ArrVals :=
            { vs0 with tmp_lits := tmp, wsort := exp,
                       tarjan_mark := tm, scratch_buf := scr2 }
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i _m1 _pk1 pk1_h _hl1 _hm1 _m2 _pk2 pk2_h _hl2 _hm2 m3 _pk3 pk3_h _hl3 hm3
              have hhm3 :
                  (Eq (h0.At hp) ⋆ array (t := i8) h0.values vs0.values ⋆
                    array (t := i32) h0.tmp_lits tmp ⋆
                    array (t := i32) h0.arena vs0.arena ⋆
                    array (t := i32) h0.wsort exp ⋆
                    array (t := i32) h0.tarjan_mark tm ⋆
                    array (t := i32) scrp scr2 ⋆
                    ArrSet h0 (defUnitArrs.filter (· ∉ defExtractArrs))
                      { vs0 with tmp_lits := tmp, wsort := exp,
                                 tarjan_mark := tm, scratch_buf := scr_z } ⋆
                    F hp h0 { vs0 with tmp_lits := tmp, wsort := exp,
                                       tarjan_mark := tm, scratch_buf := scr_z } ⋆ R) m3 := by
                subst pk3_h; subst pk2_h; subst pk1_h
                dsimp only [scr2, scr1, widx]
                rw [← hbit_eq]
                rw [show (4224 : Nat) / 4 = 1056 from rfl,
                  show (4228 : Nat) / 4 = 1057 from rfl] at hm3
                framecalc using hm3
              obtain ⟨hpost_2, htmk_2, _, _, _, hm_2⟩ :=
                m7b_trivial_mark_exit hPost hF (F_cur := F_cur) hl htm_len
                  hexp_len htmp_len hscrz_len hpresz htmk_z hwidx hnp hnn hhm3
              have hpres_z : ∀ i, (i < 1024 ∨ i = 1059) → scr2[i]? = vs0.scratch_buf[i]? :=
                fun i hi => by
                  dsimp only [scr2, scr1]
                  rw [List.getElem?_set_ne (by rcases hi with hi | rfl <;> omega),
                    List.getElem?_set_ne (by rcases hi with hi | rfl <;> omega),
                    List.getElem?_set_ne (by rcases hi with hi | rfl <;> omega)]
                  exact hpresz i hi
              have hl2 : DefArrLensOk h0 defUnitArrs vs2 := fun a ha => by
                have hla := hl a ha
                cases a <;> first
                  | exact hla
                  | exact htmp_len
                  | exact hexp_len
                  | exact htm_len
                  | exact by
                      change scr2.length = h0.scratch_cap.toNat
                      dsimp only [scr2, scr1]
                      rw [List.length_set, List.length_set, List.length_set]
                      exact hscrz_len
              refine wp_join0 (fun m_fin =>
                ∃ h' vs', Post F_cur (h0, vs0) (h', vs') ∧
                  TmkZeroArr vs'.tarjan_mark h0.cur_vars.toNat ∧
                  (∀ i < np.toNat, vs'.scratch_buf[i]? = vs0.scratch_buf[i]?) ∧
                  (∀ j < nn.toNat,
                    vs'.scratch_buf[m7NegOff + j]? = vs0.scratch_buf[m7NegOff + j]?) ∧
                  (vs'.scratch_buf[1059]? = vs0.scratch_buf[1059]?) ∧
                  (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ F hp h' vs' ⋆ R) m_fin) ?_ ?_
              · intro _ m_fin ⟨h', vs', hp_f, ht_f, hpi_f, hnj_f, h1059_f, hm_f⟩
                sym =>
                  fsteps_nogrp
                  ftactic => exact hQ h' vs' m_fin hp_f ht_f hpi_f hnj_f h1059_f hm_f
              · intro J_after hJ_after
                have hCertBranch :
                    ∀ (u_lit s_off s_cnt s_mask : BitVec 32),
                      u_lit.toNat < 2 * h0.cur_vars.toNat →
                      s_cnt.toNat ≤ m7NegOff →
                      s_off.toNat + s_cnt.toNat ≤ 1024 →
                      (s_mask = 1024#32 ∨ s_mask = 1040#32) →
                      (∀ i < s_cnt.toNat,
                        Entry F_cur h0 vs2 u_lit.toNat
                          (vs2.scratch_buf[s_off.toNat + i]?.getD 0#32)) →
                      wp Γ Q X
                        ((Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
                          Expr.jump J_after ()) (Blocks.nil)) fun J_ok =>
                        Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [.bool])
                          "kissat_def_certify_unit"
                          (Arg.var hp, Arg.var v, Arg.var u_lit, Arg.var s_off, Arg.var s_cnt,
                            Arg.var s_mask, ()) fun c_ret =>
                        Expr.jnz (Arg.var c_ret.1) (Expr.jump J_ok.1 ()) (
                        Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1056, ())) fun p1 =>
                        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p1.1, Arg.imm 4, ())) fun p2 =>
                        Expr.let_ (Op.mk (OpCode.add i64)
                          (Arg.var scrp, Arg.var p2.1, ())) fun p3 =>
                        Expr.store (t := i32) (Arg.imm 0) (Arg.var p3.1) (
                        Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1057, ())) fun p4 =>
                        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p4.1, Arg.imm 4, ())) fun p5 =>
                        Expr.let_ (Op.mk (OpCode.add i64)
                          (Arg.var scrp, Arg.var p5.1, ())) fun p6 =>
                        Expr.store (t := i32) (Arg.imm 0) (Arg.var p6.1) (
                        Expr.jump J_ok.1 ())))) : Expr Val Cont []) m3 := by
                  intro u_lit s_off s_cnt s_mask hu_lt hsc_le hsum hmask_ok hent
                  refine wp_join0 (fun m_fin =>
                    ∃ h' vs', Post F_cur (h0, vs0) (h', vs') ∧
                      TmkZeroArr vs'.tarjan_mark h0.cur_vars.toNat ∧
                      (∀ i < np.toNat, vs'.scratch_buf[i]? = vs0.scratch_buf[i]?) ∧
                      (∀ j < nn.toNat,
                        vs'.scratch_buf[m7NegOff + j]? = vs0.scratch_buf[m7NegOff + j]?) ∧
                      (vs'.scratch_buf[1059]? = vs0.scratch_buf[1059]?) ∧
                      (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ F hp h' vs' ⋆ R) m_fin)
                    (fun _ => hJ_after) ?_
                  intro _ hJ_ok
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_call_of_spec _ _
                        (hΓ_cu (hp, v, u_lit, s_off, s_cnt, s_mask, ()) _ _ X ?_)
                      have hm8 : m8PosMask = 4002 := rfl
                      have hm8n : m8NegOff = 2001 := rfl
                      have hm7n : m7NegOff = 512 := rfl
                      refine ⟨h0, F_cur, vs2, R, hb, hl2, hv, htmk_2, hcap, hu_lt,
                        by omega, by omega,
                        by rcases hmask_ok with rfl | rfl <;> simp,
                        fun _ => hsc_le, hent, hm_2, ?_⟩
                      intro ok h3 vs3 m4 hpost3 htmk3 hpres3 hcfg3 hl3 hm4
                      have hpost_03 := hPost.trans hpost_2 hpost3
                      have hpres_all : ∀ i, (i < 1024 ∨ i = 1059) →
                          vs3.scratch_buf[i]? = vs0.scratch_buf[i]? := fun i hi =>
                        (hpres3 i (by rcases hi with hi | rfl <;> omega)).trans (hpres_z i hi)
                      have htmk3' : TmkZeroArr vs3.tarjan_mark h0.cur_vars.toNat := by
                        change TmkZeroArr vs3.tarjan_mark h0.cur_vars.toNat; exact htmk3
                      by_cases hok : ok = true
                      · subst hok
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact ⟨h3, vs3, hpost_03, htmk3',
                              fun i hi => hpres_all i (Or.inl (by omega)),
                              fun j hj => hpres_all (m7NegOff + j) (Or.inl (by omega)),
                              hpres_all 1059 (Or.inr rfl), hm4⟩
                      · have hok_f : ok = false := Bool.eq_false_iff.mpr hok
                        subst hok_f
                        have hsb3 : h3.scratch_buf = h0.scratch_buf :=
                          congrArg FullHdrCfg.scratch_buf hcfg3
                        have hscr3_len : vs3.scratch_buf.length = h3.scratch_cap.toNat :=
                          hl3 .scratch_buf (by decide)
                        have hcap3 : 8192 ≤ h3.scratch_cap.toNat := by
                          have hsc3 : h3.scratch_cap = h0.scratch_cap :=
                            congrArg FullHdrCfg.scratch_cap hcfg3
                          rw [hsc3]; exact hcap
                        rw [du_def_carve_scr, hsb3] at hm4
                        rw [(FC.array_isArray i32 4 rfl).split_mul scrp vs3.scratch_buf 1056
                          (by omega), cell_i32_eq_bytes] at hm4
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            rename_i m_r pk_r pk_eq _ hm_raw
                            let scr_r := (vs3.scratch_buf.set 1056 0#32).set 1057 0#32
                            have hm_r :
                                (Eq (h3.At hp) ⋆ array (t := i32) h3.scratch_buf scr_r ⋆
                                  ArrSet h3 (defUnitArrs.filter (· ≠ .scratch_buf)) vs3 ⋆
                                  F hp h3 vs3 ⋆ R) m_r := by
                              have hpk_r : pk_r = (vs3.scratch_buf.drop (1056 + 1)).set 0 0#32 :=
                                by simpa only [show (0 : Nat) / 4 = 0 by decide] using pk_eq
                              rw [hsb3, du_core_reassemble_1056_1057 scrp vs3.scratch_buf pk_r
                                0#32 (by omega) hpk_r]
                              framecalc
                            obtain ⟨hp_r, ht_r, hpi_r, hnj_r, h1059_r, hm'_r⟩ :=
                              m7b_cert_fail_reset hPost hF hl3 hpost_2 hpost3
                                hpres_z hpres3 htmk3' hm_r
                            exact ⟨h3, { vs3 with scratch_buf := scr_r }, hp_r, ht_r,
                              fun i hi => hpi_r i hi hnp, fun j hj => hnj_r j hj hnn,
                              h1059_r, hm'_r⟩
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine hCertBranch pl 0#32 np 1024#32 (by rw [hpl]; bv_omega) hnp
                        (by simp; omega) (Or.inl rfl) fun i hi => ?_
                      have hpre_i : vs2.scratch_buf[(0#32).toNat + i]?.getD 0#32 =
                          vs0.scratch_buf[i]?.getD 0#32 := by
                        have h0n : (0#32 : BitVec 32).toNat = 0 := rfl
                        dsimp only [vs2]; rw [h0n, Nat.zero_add, hpres_z i (Or.inl (by omega))]
                      have hpl_n : pl.toNat = 2 * v.toNat := by
                        have := hb.cur_vars_le; have := hb.max_vars_lt
                        have : dimacsBound = 2 ^ 28 := rfl
                        rw [hpl]; bv_omega
                      rw [hpre_i, hpl_n]
                      exact hE.pres_core (vs := vs0) rfl rfl rfl (hpos i hi)
                  · ftactic =>
                      refine hCertBranch nl 512#32 nn 1040#32 (by rw [hnl]; bv_omega) hnn
                        (by simp; omega) (Or.inr rfl) fun i hi => ?_
                      have hpre_i : vs2.scratch_buf[(512#32).toNat + i]?.getD 0#32 =
                          vs0.scratch_buf[m7NegOff + i]?.getD 0#32 := by
                        have h512n : (512#32 : BitVec 32).toNat = 512 := rfl
                        dsimp only [vs2]
                        rw [h512n, ← hm7neg, hpres_z (m7NegOff + i) (Or.inl (by omega))]
                      have hnl_n : nl.toNat = 2 * v.toNat + 1 := by
                        have := hb.cur_vars_le; have := hb.max_vars_lt
                        have : dimacsBound = 2 ^ 28 := rfl
                        rw [hnl]; bv_omega
                      rw [hpre_i, hnl_n]
                      exact hE.pres_core (vs := vs0) rfl rfl rfl (hneg i hi)

public theorem m7b_solve_core_wp
    {Entry : List (List Nat) → FullHdr → ArrVals → Nat → BitVec 32 → Prop}
    {Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    (hE : DefEntryOps Entry) (hPost : DefUnitPostOps Post) (hF : DefUnitFrameOps F)
    (Γ : Env) (hΓ_w : Γ.Has "kissat_def_kitten_watch_fallback" defKittenWatchFallbackSpec)
    (hΓ_s : Γ.Has "kissat_def_kitten_solve_fallback" defKittenSolveFallbackSpec)
    (hΓ_c : Γ.Has "kissat_def_kitten_core_fallback" defKittenCoreFallbackSpec)
    (hΓ_cu : Γ.Has "kissat_def_certify_unit" (defCertifyUnitSpecWith Entry Post F))
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {Q : LeanQbe.T.Post []} {X : XPost}
    {v np nn acap nv nc alen nunits teid : BitVec 32} {ab : Bool} {pl nl : BitVec 32}
    {tmp exp tmk scr : List (BitVec 32)} {m : Mem 64}
    (hb : DefHdrBounds h0) (hl : DefArrLensOk h0 defUnitArrs vs0)
    (hv : DefValsOk F_cur h0.cur_vars.toNat h0.trail_end.toNat vs0.values)
    (hcap : m7DefMinCap ≤ h0.scratch_cap.toNat)
    (hv_lt : v.toNat < h0.cur_vars.toNat) (hnp : np.toNat ≤ m7NegOff) (hnn : nn.toNat ≤ m7NegOff)
    (hpl : pl = BitVec.ofNat 32 (2 * v.toNat)) (hnl : nl = BitVec.ofNat 32 (2 * v.toNat + 1))
    (hpos : ∀ i < np.toNat, Entry F_cur h0 vs0 (2 * v.toNat) (vs0.scratch_buf[i]?.getD 0#32))
    (hneg : ∀ j < nn.toNat,
      Entry F_cur h0 vs0 (2 * v.toNat + 1) (vs0.scratch_buf[m7NegOff + j]?.getD 0#32))
    (htmp_len : tmp.length = h0.max_vars.toNat)
    (htmk_inv : TmkScanInv tmk exp h0.max_vars.toNat h0.cur_vars.toNat nv.toNat)
    (hk6_inv : K6ScanInv scr h0.scratch_cap.toNat nc.toNat alen.toNat nunits.toNat acap.toNat)
    (hteid : teid = 0xFFFFFFFF#32 ∨ (teid &&& 1023#32).toNat < 512)
    (hpres : (∀ i, (i < 1024 ∨ i = 1059) → scr[i]? = vs0.scratch_buf[i]?) ∧
      ∀ cid < nc.toNat, (scr[k6Base + k6ClAux + cid]?.getD 0#32 &&& 1023#32).toNat < 512)
    (hm :
      let vsOld :=
        { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr }
      (Eq (h0.At hp) ⋆ array (t := i8) h0.values vs0.values ⋆
        array (t := i32) h0.tmp_lits tmp ⋆ array (t := i32) h0.arena vs0.arena ⋆
        array (t := i32) h0.wsort exp ⋆ array (t := i32) h0.tarjan_mark tmk ⋆
        array (t := i32) h0.scratch_buf scr ⋆
        ArrSet h0 (defUnitArrs.filter (· ∉ defExtractArrs)) vsOld ⋆ F hp h0 vsOld ⋆ R) m)
    (hQ : ∀ h' vs' m',
      Post F_cur (h0, vs0) (h', vs') →
      TmkZeroArr vs'.tarjan_mark h0.cur_vars.toNat →
      (∀ i < np.toNat, vs'.scratch_buf[i]? = vs0.scratch_buf[i]?) →
      (∀ j < nn.toNat, vs'.scratch_buf[m7NegOff + j]? = vs0.scratch_buf[m7NegOff + j]?) →
      (vs'.scratch_buf[1059]? = vs0.scratch_buf[1059]?) →
      (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ F hp h' vs' ⋆ R) m' →
      Q () m') :
    let k := h0.scratch_buf + 4384#64
    wp Γ Q X
      (m7bSolveCoreAst (L := Cont) hp v np nn h0.scratch_buf h0.tarjan_mark h0.wsort k
        acap nv nc alen nunits teid ab pl nl) m := by
  intro k
  have hnv_le64 : nv.toNat ≤ 64 := htmk_inv.1
  have _hnv_cv : nv.toNat ≤ 2 * h0.cur_vars.toNat := htmk_inv.2.1
  have htmk_len0 : tmk.length = 2 * h0.max_vars.toNat := htmk_inv.2.2.1
  have hexp_len0 : exp.length = 2 * h0.max_vars.toNat := htmk_inv.2.2.2.1
  have hexp_bd := htmk_inv.2.2.2.2.1
  have htmk_rem0 := htmk_inv.2.2.2.2.2
  have hscr_len : scr.length = h0.scratch_cap.toNat := hk6_inv.1
  have hnc_le128 : nc.toNat ≤ 128 := hk6_inv.2.2.2.2.1
  have hcv_le_mv := hb.cur_vars_le
  have hmv_lt := hb.max_vars_lt
  have hd : dimacsBound = 2 ^ 28 := rfl
  have hm7def : m7DefMinCap = 8192 := rfl
  have hcv_lt32 : h0.cur_vars.toNat < 2 ^ 32 := by omega
  let vsOld : ArrVals :=
    { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr }
  let TmkClrInv : (BitVec 32 × List (BitVec 32)) → Mem 64 → Prop := fun (ci, tm) m' =>
    ci.toNat ≤ nv.toNat ∧ tm.length = 2 * h0.max_vars.toNat ∧
    (∀ v' < h0.cur_vars.toNat, tm[v']?.getD 0#32 ≠ 0#32 →
      ∃ j, ci.toNat ≤ j ∧ j < nv.toNat ∧ exp[j]? = some (BitVec.ofNat 32 v')) ∧
    (Eq (h0.At hp) ⋆ array (t := i8) h0.values vs0.values ⋆
      array (t := i32) h0.tmp_lits tmp ⋆ array (t := i32) h0.arena vs0.arena ⋆
      array (t := i32) h0.wsort exp ⋆ array (t := i32) h0.tarjan_mark tm ⋆
      array (t := i32) h0.scratch_buf scr ⋆
      ArrSet h0 (defUnitArrs.filter (· ∉ defExtractArrs)) vsOld ⋆ F hp h0 vsOld ⋆ R) m'
  unfold m7bSolveCoreAst
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state (α := BitVec 32 × List (BitVec 32))
        (fun st => (st.1, ())) (fun st => nv.toNat - st.1.toNat) TmkClrInv ?_ ?_
      · intro J hJ
        sym =>
          fsteps_nogrp
          ftactic =>
            exact hJ (0#32, tmk) m
              ⟨Nat.zero_le _, htmk_len0, fun v' hv' hne => by
                obtain ⟨ci', hci', hex⟩ := htmk_rem0 v' hv' hne
                exact ⟨ci', Nat.zero_le _, hci', hex⟩, hm⟩
      · rintro J ⟨ci, tm⟩ m_t ⟨hci_le, htm_len, hrem_t, hm_t⟩ hLoop
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hci_lt : ci.toNat < nv.toNat := by bv_omega
              have hexp_idx : ci.toNat < exp.length := by omega
              have hm_ld := hm_t
              rw [(FC.array_isArray i32 4 rfl).split_mul h0.wsort exp ci.toNat hexp_idx,
                du_core_zext_ptr ci, cell_i32_eq_bytes] at hm_ld
              sym =>
                fsteps_nogrp
                ftactic =>
                  clear hm_ld
                  let lv := exp[ci.toNat]
                  have hlv_eq : lv = exp[ci.toNat]?.getD 0#32 := by
                    dsimp only [lv]; rw [List.getElem?_eq_getElem hexp_idx, Option.getD_some]
                  have hlv_bd : lv.toNat < h0.cur_vars.toNat := by
                    rw [hlv_eq]; exact hexp_bd ci.toNat hci_lt
                  have hlv_len : lv.toNat < tm.length := by omega
                  rw [(FC.array_isArray i32 4 rfl).split_mul h0.tarjan_mark tm lv.toNat hlv_len,
                    du_core_zext_ptr lv, cell_i32_eq_bytes] at hm_t
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rename_i m_t' hm_t'
                      have hci1 : (ci + 1#32).toNat = ci.toNat + 1 := by bv_omega
                      exact hLoop (ci + 1#32, tm.set lv.toNat 0#32) m_t'
                        (by dsimp only; rw [hci1]; omega)
                        ⟨by rw [hci1]; exact Nat.succ_le_of_lt hci_lt,
                         by rw [List.length_set]; exact htm_len,
                         by
                           rw [hci1]
                           exact du_tmk_clear_step hlv_eq hlv_len hrem_t hcv_lt32,
                         by
                           rw [(FC.array_isArray i32 4 rfl).split_replace_mul h0.tarjan_mark tm 0#32
                               lv.toNat hlv_len,
                             du_core_zext_ptr lv, cell_i32_eq_bytes]
                           framecalc⟩
          · ftactic =>
              have hci_eq : ci.toNat = nv.toNat := by bv_omega
              have htmk_z : TmkZeroArr tm h0.cur_vars.toNat := fun v' hv' => by
                by_cases hne : tm[v']?.getD 0#32 = 0#32
                · exact hne
                · obtain ⟨j, hj1, hj2, _⟩ := hrem_t v' hv' hne
                  omega
              refine wp_join_state1 (α := BitVec 32) (t := i32) (fun mb => mb)
                (fun mb m' => (mb = 1024#32 ∨ mb = 1040#32) ∧ m' = m_t) ?_ ?_
              · intro _J63 mb m1 ⟨hmb, hm1⟩
                subst hm1
                rw [Blocks.get_here]; dsimp only
                have hm_t' := m7b_tmk_clr_mem_step hF hl htmp_len hexp_len0 htm_len hscr_len hm_t
                have hteid_lt : (teid &&& 1023#32).toNat < 512 := by
                  rcases hteid with h | h
                  · exfalso; simp_all
                  · exact h
                exact m7b_triv_zero_wp hPost hF hE hΓ_cu hb hl hv hcap hv_lt hnp hnn hpl hnl
                  hpos hneg htmp_len hexp_len0 htm_len hscr_len hpres.1 htmk_z hmb hteid_lt
                  hm_t' hQ
              · intro J63 hJ63
                sym =>
                  fsteps_nogrp
                  · ftactic => exact ⟨Or.inl rfl, rfl⟩
                  · ftactic => exact ⟨Or.inr rfl, rfl⟩
          · ftactic =>
              have hci_eq : ci.toNat = nv.toNat := by bv_omega
              have htmk_z : TmkZeroArr tm h0.cur_vars.toNat := fun v' hv' => by
                by_cases hne : tm[v']?.getD 0#32 = 0#32
                · exact hne
                · obtain ⟨j, hj1, hj2, _⟩ := hrem_t v' hv' hne; omega
              have hm_t' := m7b_tmk_clr_mem_step hF hl htmp_len hexp_len0 htm_len hscr_len hm_t
              have hres := du_core_exit_scan hPost (F_cur := F_cur) hl htmp_len hexp_len0
                htm_len hscr_len hpres.1 htmk_z hnp hnn hm_t'
              exact hQ h0 _ m_t hres.1 hres.2.1 hres.2.2.1 hres.2.2.2.1
                hres.2.2.2.2.1 hres.2.2.2.2.2
          · ftactic =>
              have hci_eq : ci.toNat = nv.toNat := by bv_omega
              have htmk_z : TmkZeroArr tm h0.cur_vars.toNat := fun v' hv' => by
                by_cases hne : tm[v']?.getD 0#32 = 0#32
                · exact hne
                · obtain ⟨j, hj1, hj2, _⟩ := hrem_t v' hv' hne; omega
              have hm_t' := m7b_tmk_clr_mem_step hF hl htmp_len hexp_len0 htm_len hscr_len hm_t
              have hres := du_core_exit_scan hPost (F_cur := F_cur) hl htmp_len hexp_len0
                htm_len hscr_len hpres.1 htmk_z hnp hnn hm_t'
              exact hQ h0 _ m_t hres.1 hres.2.1 hres.2.2.1 hres.2.2.2.1
                hres.2.2.2.2.1 hres.2.2.2.2.2
          · ftactic =>
              have hci_eq : ci.toNat = nv.toNat := by bv_omega
              have htmk_z : TmkZeroArr tm h0.cur_vars.toNat := fun v' hv' => by
                by_cases hne : tm[v']?.getD 0#32 = 0#32
                · exact hne
                · obtain ⟨j, hj1, hj2, _⟩ := hrem_t v' hv' hne; omega
              have hm_t' := m7b_tmk_clr_mem_step hF hl htmp_len hexp_len0 htm_len hscr_len hm_t
              have hres := du_core_exit_scan hPost (F_cur := F_cur) hl htmp_len hexp_len0
                htm_len hscr_len hpres.1 htmk_z hnp hnn hm_t'
              exact hQ h0 _ m_t hres.1 hres.2.1 hres.2.2.1 hres.2.2.2.1
                hres.2.2.2.2.1 hres.2.2.2.2.2
          · ftactic =>
              rename_i _hc1 _hc2 _hc3 _hc4
                _ _ h0_s _ _  _ _ h1_s _ _  _ _ h2_s _ _  _ _ h3_s _ _
                _ _ h4_s _ _  _ _ h5_s _ _  _ _ h6_s _ _  _ _ h7_s _ _
                _ _ h8_s _ _  _ _ h9_s _ _  _ _ h10_s _ _ _ _ h11_s _ _
                _ _ h12_s _ _ _ _ h13_s _ _ _ _ h14_s _ _ _ _ h15_s _ _
                _ _ h16_s _ _ _ _ h17_s _ _ _ _ h18_s _ _ _ _ h19_s _ _
                _ _ h20_s _ _ m21 pk21 h21_s _ hm21
              have hci_eq : ci.toNat = nv.toNat := by bv_omega
              have htmk_z : TmkZeroArr tm h0.cur_vars.toNat := fun v' hv' => by
                by_cases hne : tm[v']?.getD 0#32 = 0#32
                · exact hne
                · obtain ⟨j, hj1, hj2, _⟩ := hrem_t v' hv' hne; omega
              have hpk_eq : pk21 =
                  (((((((((((((((((((((scr.set (4384 / 4) nv).set (4388 / 4) nc).set
                    (4392 / 4) nc).set (4396 / 4) 0#32).set (4400 / 4) 0#32).set
                    (4404 / 4) 0#32).set (4408 / 4) nv).set (4412 / 4) 4294967295#32).set
                    (4416 / 4) 0#32).set (4420 / 4) (nv - 1#32)).set
                    (4424 / 4) (nv - 1#32)).set (4428 / 4) nv).set (4432 / 4) 0#32).set
                    (4436 / 4) 512#32).set (4440 / 4) alen).set (4444 / 4) acap).set
                    (4448 / 4) 0#32).set (4452 / 4) 0#32).set (4456 / 4) 0#32).set
                    (4460 / 4) nunits).set (4464 / 4) 0#32).set (4468 / 4) 0#32 := by
                rw [h21_s, h20_s, h19_s, h18_s, h17_s, h16_s, h15_s, h14_s, h13_s, h12_s,
                  h11_s, h10_s, h9_s, h8_s, h7_s, h6_s, h5_s, h4_s, h3_s, h2_s, h1_s, h0_s]
              refine m7b_solve_core_hdr22_wp (tmk := tmk) hE hPost hF Γ hΓ_w hΓ_s hΓ_c hΓ_cu
                hb hl hv hcap hv_lt hnp hnn hpl hnl hpos hneg htmp_len hexp_len0
                htm_len hscr_len htmk_z hk6_inv hpres hnv_le64 hnc_le128 hpk_eq
                ?_ hQ
              exact (by simpa only [sep_assoc] using hm21)

end LeanQbe.T.Examples.Kissat.Proofs.Definition
