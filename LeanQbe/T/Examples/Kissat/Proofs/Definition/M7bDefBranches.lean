/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Definition.M7bDefScan
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import LeanQbe.T.Logic.ControlComb

/-!
# Inner-Loop Branch AST Slices & WP Proofs for `kissat_find_definition_fallback`
(`Proofs.Definition.M7bDefBranches`)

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

@[expose] public def m7bBinAst {V : Ty → Type} {L : List Ty → Type}
    (Jb : L [i32, i32, i32, i32, i32, .bool, i32])
    (Ji : L [i32, i32, i32, i32, i32, .bool])
    (hp vals tmk exp k : V i64)
    (acap nv nc alen nunits teid : V i32) (ab : V .bool) (idx w eid : V i32) : Expr V L [] :=
  Expr.let_ (Op.mk (OpCode.and i32) (Arg.var w, Arg.imm 2147483647, ())) fun p338 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p338.1, ())) fun p339 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var vals, Arg.var p339.1, ())) fun p340 =>
  Expr.load i8 (Arg.var p340.1) fun ld341 =>
  Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm 0, ())) fun p342 =>
  Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var ld341, ())) fun p343 =>
  Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var p342.1, ())) fun p344 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.slt i32) (Arg.var p343.1, Arg.var p344.1, ())) fun p345 =>
  Expr.jnz (Arg.var p345.1) (
  Expr.jump (Jb) (Arg.var nv, Arg.var nc, Arg.var alen, Arg.var nunits, Arg.var eid,
    Arg.var ab, Arg.var idx, ())) (
  Expr.group (sig := [[i32, i32, i32, i32, .bool]]) (fun J346 => Blocks.cons (fun q347 =>
  Expr.jump (Ji) (Arg.var q347.1, Arg.var ((q347).2).1, Arg.var (((q347).2).2).1,
    Arg.var ((((q347).2).2).2).1, Arg.var teid,
    Arg.var (((((q347).2).2).2).2).1, ())) (Blocks.nil)) fun J348 =>
  Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm 0, ())) fun p349 =>
  Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var ld341, ())) fun p350 =>
  Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var p349.1, ())) fun p351 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32) (Arg.var p350.1, Arg.var p351.1, ())) fun p352 =>
  Expr.jnz (Arg.var p352.1) (
  Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var p338.1, Arg.imm 1, ())) fun p353 =>
  Expr.group (sig := [[i32, .bool]]) (fun J354 => Blocks.cons (fun q355 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.uge i32) (Arg.var nc, Arg.imm 128, ())) fun p356 =>
  Expr.jnz (Arg.var p356.1) (
  Expr.jump (Jb) (Arg.var q355.1, Arg.var nc, Arg.var alen, Arg.var nunits, Arg.var teid,
    Arg.imm true, Arg.var idx, ())) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.var alen, Arg.imm 1, ())) fun p357 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i32) (Arg.var p357.1, Arg.var acap, ())) fun p358 =>
  Expr.jnz (Arg.var p358.1) (
  Expr.jump (Jb) (Arg.var q355.1, Arg.var nc, Arg.var alen, Arg.var nunits, Arg.var teid,
    Arg.imm true, Arg.var idx, ())) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 2912, Arg.var alen, ())) fun p359 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p359.1, ())) fun p360 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p360.1, Arg.imm 4, ())) fun p361 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p361.1, ())) fun p362 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p353.1, ())) fun p363 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p363.1, Arg.imm 4, ())) fun p364 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmk, Arg.var p364.1, ())) fun p365 =>
  Expr.load i32 (Arg.var p365.1) fun ld366 =>
  Expr.let_ (Op.mk (OpCode.sub i32) (Arg.var ld366, Arg.imm 1, ())) fun p367 =>
  Expr.let_ (Op.mk (OpCode.shl i32) (Arg.var p367.1, Arg.imm 1, ())) fun p368 =>
  Expr.let_ (Op.mk (OpCode.and i32) (Arg.var p338.1, Arg.imm 1, ())) fun p369 =>
  Expr.let_ (Op.mk (OpCode.or i32) (Arg.var p368.1, Arg.var p369.1, ())) fun p370 =>
  Expr.store (t := i32) (Arg.var p370.1) (Arg.var p362.1) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 1888, Arg.var nc, ())) fun p371 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p371.1, ())) fun p372 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p372.1, Arg.imm 4, ())) fun p373 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p373.1, ())) fun p374 =>
  Expr.store (t := i32) (Arg.var alen) (Arg.var p374.1) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 2144, Arg.var nc, ())) fun p375 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p375.1, ())) fun p376 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p376.1, Arg.imm 4, ())) fun p377 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p377.1, ())) fun p378 =>
  Expr.store (t := i32) (Arg.imm 1) (Arg.var p378.1) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 2400, Arg.var nc, ())) fun p379 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p379.1, ())) fun p380 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p380.1, Arg.imm 4, ())) fun p381 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p381.1, ())) fun p382 =>
  Expr.store (t := i32) (Arg.var eid) (Arg.var p382.1) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 2656, Arg.var nunits, ())) fun p383 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p383.1, ())) fun p384 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p384.1, Arg.imm 4, ())) fun p385 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p385.1, ())) fun p386 =>
  Expr.store (t := i32) (Arg.var nc) (Arg.var p386.1) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.var nunits, Arg.imm 1, ())) fun p387 =>
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.var nc, Arg.imm 1, ())) fun p388 =>
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.var alen, Arg.imm 1, ())) fun p389 =>
  Expr.jump (J348).1 (Arg.var q355.1, Arg.var p388.1, Arg.var p389.1, Arg.var p387.1,
    Arg.var ((q355).2).1, ()))))))))) (Blocks.nil)) fun J390 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p353.1, ())) fun p391 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p391.1, Arg.imm 4, ())) fun p392 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmk, Arg.var p392.1, ())) fun p393 =>
  Expr.load i32 (Arg.var p393.1) fun ld394 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32) (Arg.var ld394, Arg.imm 0, ())) fun p395 =>
  Expr.jnz (Arg.var p395.1) (
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.uge i32) (Arg.var nv, Arg.imm 64, ())) fun p396 =>
  Expr.jnz (Arg.var p396.1) (
  Expr.jump (Jb) (Arg.var nv, Arg.var nc, Arg.var alen, Arg.var nunits, Arg.var teid,
    Arg.imm true, Arg.var idx, ())) (
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var nv, ())) fun p397 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 776, ())) fun p398 =>
  Expr.load i64 (Arg.var p398.1) fun ld399 =>
  Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1, ())) fun p400 =>
  Expr.let_ (Op.mk (OpCode.shl i64) (Arg.var ld399, Arg.var p400.1, ())) fun p401 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.uge i64) (Arg.var p397.1, Arg.var p401.1, ())) fun p402 =>
  Expr.jnz (Arg.var p402.1) (
  Expr.jump (Jb) (Arg.var nv, Arg.var nc, Arg.var alen, Arg.var nunits, Arg.var teid,
    Arg.imm true, Arg.var idx, ())) (
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var nv, ())) fun p403 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p403.1, Arg.imm 4, ())) fun p404 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var exp, Arg.var p404.1, ())) fun p405 =>
  Expr.store (t := i32) (Arg.var p353.1) (Arg.var p405.1) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.var nv, Arg.imm 1, ())) fun p406 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p353.1, ())) fun p407 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p407.1, Arg.imm 4, ())) fun p408 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmk, Arg.var p408.1, ())) fun p409 =>
  Expr.store (t := i32) (Arg.var p406.1) (Arg.var p409.1) (
  Expr.jump (J390).1 (Arg.var p406.1, Arg.var ab, ())))))) (
  Expr.jump (J390).1 (Arg.var nv, Arg.var ab, ()))) (
  Expr.jump (J348).1 (Arg.var nv, Arg.var nc, Arg.var alen, Arg.var nunits, Arg.var ab, ())))

@[expose] public def m7bClauseAst {V : Ty → Type} {L : List Ty → Type}
    (Jb : L [i32, i32, i32, i32, i32, .bool, i32])
    (Ji : L [i32, i32, i32, i32, i32, .bool])
    (hp ar vals tmk exp tmp k : V i64)
    (acap mc nv nc alen nunits teid : V i32) (ab : V .bool)
    (idx except w eid : V i32) : Expr V L [] :=
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var w, ())) fun p410 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p410.1, Arg.imm 2, ())) fun p411 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p411.1, Arg.imm 4, ())) fun p412 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ar, Arg.var p412.1, ())) fun p413 =>
  Expr.load i32 (Arg.var p413.1) fun ld414 =>
  Expr.group (sig := [[i32, .bool, .bool, i32, i32]]) (fun J415 => Blocks.cons (fun q416 =>
  Expr.jnz (Arg.var ((q416).2).1) (
  Expr.jump (Jb) (Arg.var q416.1, Arg.var nc, Arg.var alen, Arg.var nunits, Arg.var teid,
    Arg.var ((q416).2).1, Arg.var idx, ())) (
  Expr.group (sig := [[i32, i32, i32, i32, .bool, i32]]) (fun J417 => Blocks.cons (fun q418 =>
  Expr.jump (Ji) (Arg.var q416.1, Arg.var q418.1, Arg.var ((q418).2).1,
    Arg.var (((q418).2).2).1, Arg.var ((((q418).2).2).2).1,
    Arg.var (((((q418).2).2).2).2).1, ())) (Blocks.nil)) fun J419 =>
  Expr.jnz (Arg.var (((q416).2).2).1) (
  Expr.jump (J419).1 (Arg.var nc, Arg.var alen, Arg.var nunits, Arg.var teid,
    Arg.var ((q416).2).1, Arg.var (((((q416).2).2).2).2).1, ())) (
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32) (Arg.var ((((q416).2).2).2).1,
    Arg.imm 0, ())) fun p420 =>
  Expr.jnz (Arg.var p420.1) (
  Expr.jump (Jb) (Arg.var q416.1, Arg.var nc, Arg.var alen, Arg.var nunits, Arg.var eid,
    Arg.var ((q416).2).1, Arg.var idx, ())) (
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.uge i32) (Arg.var nc, Arg.imm 128, ())) fun p421 =>
  Expr.jnz (Arg.var p421.1) (
  Expr.jump (Jb) (Arg.var q416.1, Arg.var nc, Arg.var alen, Arg.var nunits, Arg.var teid,
    Arg.imm true, Arg.var idx, ())) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.var alen, Arg.var ((((q416).2).2).2).1, ())) fun p422 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i32) (Arg.var p422.1, Arg.var acap, ())) fun p423 =>
  Expr.jnz (Arg.var p423.1) (
  Expr.jump (Jb) (Arg.var q416.1, Arg.var nc, Arg.var alen, Arg.var nunits, Arg.var teid,
    Arg.imm true, Arg.var idx, ())) (
  Expr.group (sig := [[i32]]) (fun J424 => Blocks.cons (fun q425 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i32) (Arg.var q425.1,
    Arg.var ((((q416).2).2).2).1, ())) fun p426 =>
  Expr.jnz (Arg.var p426.1) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 2912, Arg.var alen, ())) fun p427 =>
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.var p427.1, Arg.var q425.1, ())) fun p428 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p428.1, ())) fun p429 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p429.1, Arg.imm 4, ())) fun p430 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p430.1, ())) fun p431 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var q425.1, ())) fun p432 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p432.1, Arg.imm 4, ())) fun p433 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmp, Arg.var p433.1, ())) fun p434 =>
  Expr.load i32 (Arg.var p434.1) fun ld435 =>
  Expr.store (t := i32) (Arg.var ld435) (Arg.var p431.1) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.var q425.1, Arg.imm 1, ())) fun p436 =>
  Expr.jump (J424).1 (Arg.var p436.1, ()))) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 1888, Arg.var nc, ())) fun p437 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p437.1, ())) fun p438 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p438.1, Arg.imm 4, ())) fun p439 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p439.1, ())) fun p440 =>
  Expr.store (t := i32) (Arg.var alen) (Arg.var p440.1) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 2144, Arg.var nc, ())) fun p441 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p441.1, ())) fun p442 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p442.1, Arg.imm 4, ())) fun p443 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p443.1, ())) fun p444 =>
  Expr.store (t := i32) (Arg.var ((((q416).2).2).2).1) (Arg.var p444.1) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 2400, Arg.var nc, ())) fun p445 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p445.1, ())) fun p446 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p446.1, Arg.imm 4, ())) fun p447 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p447.1, ())) fun p448 =>
  Expr.store (t := i32) (Arg.var eid) (Arg.var p448.1) (
  Expr.group (sig := [[i32]]) (fun J449 => Blocks.cons (fun q450 =>
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.var nc, Arg.imm 1, ())) fun p451 =>
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.var alen, Arg.var ((((q416).2).2).2).1, ())) fun p452 =>
  Expr.jump (J419).1 (Arg.var p451.1, Arg.var p452.1, Arg.var q450.1, Arg.var teid,
    Arg.var ((q416).2).1, Arg.var q425.1, ())) (Blocks.nil)) fun J453 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32) (Arg.var ((((q416).2).2).2).1,
    Arg.imm 1, ())) fun p454 =>
  Expr.jnz (Arg.var p454.1) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 2656, Arg.var nunits, ())) fun p455 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p455.1, ())) fun p456 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p456.1, Arg.imm 4, ())) fun p457 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p457.1, ())) fun p458 =>
  Expr.store (t := i32) (Arg.var nc) (Arg.var p458.1) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.var nunits, Arg.imm 1, ())) fun p459 =>
  Expr.jump (J453).1 (Arg.var p459.1, ()))) (
  Expr.jump (J453).1 (Arg.var nunits, ()))))))) (Blocks.nil)) fun J460 =>
  Expr.jump (J460).1 (Arg.imm 0, ()))))))) (Blocks.nil)) fun J461 =>
  Expr.group (sig := [[i32, i32, i32]]) (fun J462 => Blocks.cons (fun q463 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i32) (Arg.var (((q463).2).2).1,
    Arg.var ld414, ())) fun p464 =>
  Expr.jnz (Arg.var p464.1) (
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var w, ())) fun p465 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p465.1, Arg.imm 3, ())) fun p466 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var (((q463).2).2).1, ())) fun p467 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p466.1, Arg.var p467.1, ())) fun p468 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p468.1, Arg.imm 4, ())) fun p469 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ar, Arg.var p469.1, ())) fun p470 =>
  Expr.load i32 (Arg.var p470.1) fun ld471 =>
  Expr.group (sig := [[i32, .bool, .bool, i32]]) (fun J472 => Blocks.cons (fun q473 =>
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.var (((q463).2).2).1, Arg.imm 1, ())) fun p474 =>
  Expr.jump (J462).1 (Arg.var q473.1, Arg.var ((((q473).2).2).2).1,
    Arg.var p474.1, ())) (Blocks.nil)) fun J475 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i32) (Arg.var ld471, Arg.var except, ())) fun p476 =>
  Expr.jnz (Arg.var p476.1) (
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld471, ())) fun p477 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var vals, Arg.var p477.1, ())) fun p478 =>
  Expr.load i8 (Arg.var p478.1) fun ld479 =>
  Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm 0, ())) fun p480 =>
  Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var ld479, ())) fun p481 =>
  Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var p480.1, ())) fun p482 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.sgt i32) (Arg.var p481.1, Arg.var p482.1, ())) fun p483 =>
  Expr.jnz (Arg.var p483.1) (
  Expr.jump (J461).1 (Arg.var q463.1, Arg.var ab, Arg.imm true, Arg.var ((q463).2).1,
    Arg.var (((q463).2).2).1, ())) (
  Expr.group (sig := [[i32, .bool, i32]]) (fun J484 => Blocks.cons (fun q485 =>
  Expr.jump (J475).1 (Arg.var q485.1, Arg.var ((q485).2).1, Arg.imm false,
    Arg.var (((q485).2).2).1, ())) (Blocks.nil)) fun J486 =>
  Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm 0, ())) fun p487 =>
  Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var ld479, ())) fun p488 =>
  Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var p487.1, ())) fun p489 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32) (Arg.var p488.1, Arg.var p489.1, ())) fun p490 =>
  Expr.jnz (Arg.var p490.1) (
  Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var ld471, Arg.imm 1, ())) fun p491 =>
  Expr.group (sig := [[i32, .bool]]) (fun J492 => Blocks.cons (fun q493 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.uge i32) (Arg.var ((q463).2).1, Arg.var mc, ())) fun p494 =>
  Expr.jnz (Arg.var p494.1) (
  Expr.jump (J461).1 (Arg.var q493.1, Arg.imm true, Arg.imm false, Arg.var ((q463).2).1,
    Arg.var (((q463).2).2).1, ())) (
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ((q463).2).1, ())) fun p495 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p495.1, Arg.imm 4, ())) fun p496 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmp, Arg.var p496.1, ())) fun p497 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p491.1, ())) fun p498 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p498.1, Arg.imm 4, ())) fun p499 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmk, Arg.var p499.1, ())) fun p500 =>
  Expr.load i32 (Arg.var p500.1) fun ld501 =>
  Expr.let_ (Op.mk (OpCode.sub i32) (Arg.var ld501, Arg.imm 1, ())) fun p502 =>
  Expr.let_ (Op.mk (OpCode.shl i32) (Arg.var p502.1, Arg.imm 1, ())) fun p503 =>
  Expr.let_ (Op.mk (OpCode.and i32) (Arg.var ld471, Arg.imm 1, ())) fun p504 =>
  Expr.let_ (Op.mk (OpCode.or i32) (Arg.var p503.1, Arg.var p504.1, ())) fun p505 =>
  Expr.store (t := i32) (Arg.var p505.1) (Arg.var p497.1) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.var ((q463).2).1, Arg.imm 1, ())) fun p506 =>
  Expr.jump (J486).1 (Arg.var q493.1, Arg.var ((q493).2).1,
    Arg.var p506.1, ())))) (Blocks.nil)) fun J507 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p491.1, ())) fun p508 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p508.1, Arg.imm 4, ())) fun p509 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmk, Arg.var p509.1, ())) fun p510 =>
  Expr.load i32 (Arg.var p510.1) fun ld511 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32) (Arg.var ld511, Arg.imm 0, ())) fun p512 =>
  Expr.jnz (Arg.var p512.1) (
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.uge i32) (Arg.var q463.1, Arg.imm 64, ())) fun p513 =>
  Expr.jnz (Arg.var p513.1) (
  Expr.jump (J461).1 (Arg.var q463.1, Arg.imm true, Arg.imm false, Arg.var ((q463).2).1,
    Arg.var (((q463).2).2).1, ())) (
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var q463.1, ())) fun p514 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 776, ())) fun p515 =>
  Expr.load i64 (Arg.var p515.1) fun ld516 =>
  Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1, ())) fun p517 =>
  Expr.let_ (Op.mk (OpCode.shl i64) (Arg.var ld516, Arg.var p517.1, ())) fun p518 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.uge i64) (Arg.var p514.1, Arg.var p518.1, ())) fun p519 =>
  Expr.jnz (Arg.var p519.1) (
  Expr.jump (J461).1 (Arg.var q463.1, Arg.imm true, Arg.imm false, Arg.var ((q463).2).1,
    Arg.var (((q463).2).2).1, ())) (
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var q463.1, ())) fun p520 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p520.1, Arg.imm 4, ())) fun p521 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var exp, Arg.var p521.1, ())) fun p522 =>
  Expr.store (t := i32) (Arg.var p491.1) (Arg.var p522.1) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.var q463.1, Arg.imm 1, ())) fun p523 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p491.1, ())) fun p524 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p524.1, Arg.imm 4, ())) fun p525 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmk, Arg.var p525.1, ())) fun p526 =>
  Expr.store (t := i32) (Arg.var p523.1) (Arg.var p526.1) (
  Expr.jump (J507).1 (Arg.var p523.1, Arg.var ab, ())))))) (
  Expr.jump (J507).1 (Arg.var q463.1, Arg.var ab, ()))) (
  Expr.jump (J486).1 (Arg.var q463.1, Arg.var ab, Arg.var ((q463).2).1, ())))) (
  Expr.jump (J475).1 (Arg.var q463.1, Arg.var ab, Arg.imm false, Arg.var ((q463).2).1, ()))) (
  Expr.jump (J461).1 (Arg.var q463.1, Arg.var ab, Arg.imm false, Arg.var ((q463).2).1,
    Arg.var (((q463).2).2).1, ()))) (Blocks.nil)) fun J527 =>
  Expr.jump (J527).1 (Arg.var nv, Arg.imm 0, Arg.imm 0, ())

private theorem du_k6_slot_off (c : Nat) (x : BitVec 32) (cap : Nat)
    (hc : c < 2 ^ 30) (hcap : cap < dimacsBound) (hbd : 1096 + c + x.toNat < cap) :
    (4384#64 + BitVec.setWidth 64 (BitVec.ofNat 32 c + x) * 4#64).toNat / 4 =
      1096 + c + x.toNat ∧
    (4384#64 + BitVec.setWidth 64 (BitVec.ofNat 32 c + x) * 4#64).toNat % 4 = 0 := by
  have hd : dimacsBound = 2 ^ 28 := rfl
  have hc0 : (BitVec.ofNat 32 c).toNat = c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcx : (BitVec.ofNat 32 c + x).toNat = c + x.toNat := by
    rw [BitVec.toNat_add, hc0, Nat.mod_eq_of_lt (by omega)]
  have hmul : (BitVec.setWidth 64 (BitVec.ofNat 32 c + x) * 4#64).toNat =
      4 * (c + x.toNat) := by
    rw [BitVec.toNat_mul, du_bv32_setWidth64_toNat, hcx,
      show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by omega : (c + x.toNat) * 4 < 2 ^ 64)]
    omega
  rw [BitVec.toNat_add, show (4384#64 : BitVec 64).toNat = 4384 from rfl, hmul,
    Nat.mod_eq_of_lt (by omega : 4384 + 4 * (c + x.toNat) < 2 ^ 64)]
  omega

private theorem du_zext_mul4_mod0 (x : BitVec 32) (hx : x.toNat < 2 ^ 30) :
    (BitVec.setWidth 64 x * 4#64).toNat % 4 = 0 := by
  have hlt : x.toNat * 4 < 2 ^ 64 := by omega
  rw [BitVec.toNat_mul, du_bv32_setWidth64_toNat, show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt hlt]
  omega

private theorem m7b_scan_push_unit_arena
    {Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    (hPost : DefUnitPostOps Post)
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop} (hF : DefUnitFrameOps F)
    {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {nv nc alen nunits litVal eid : BitVec 32}
    {tmp exp tmk scr : List (BitVec 32)} {m m' : Mem 64}
    (hl : DefArrLensOk h defUnitArrs vs0)
    (hs : M7bScanInv Post F F_cur hp h vs0 R nv nc alen nunits tmp exp tmk scr m)
    (hnc : nc.toNat < 128) (halen : alen.toNat + 1 ≤ h.scratch_cap.toNat - 4008)
    (hm' :
      let scr0 := scr.set (k6Base + 2912 + alen.toNat) litVal
      let scr3 := ((scr0.set (k6Base + k6ClOff + nc.toNat) alen).set
        (k6Base + k6ClMeta + nc.toNat) 1#32).set (k6Base + k6ClAux + nc.toNat) eid
      let scr4 := scr3.set (k6Base + 2656 + nunits.toNat) nc
      (Eq (h.At hp) ⋆ array (t := i8) h.values vs0.values ⋆
      array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.arena vs0.arena ⋆
      array (t := i32) h.wsort exp ⋆ array (t := i32) h.tarjan_mark tmk ⋆
      array (t := i32) h.scratch_buf scr4 ⋆
      ArrSet h (defUnitArrs.filter (· ∉ defExtractArrs))
        { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr } ⋆
      F hp h { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr } ⋆
      R) m') :
    let scr0 := scr.set (k6Base + 2912 + alen.toNat) litVal
    let scr3 := ((scr0.set (k6Base + k6ClOff + nc.toNat) alen).set
      (k6Base + k6ClMeta + nc.toNat) 1#32).set (k6Base + k6ClAux + nc.toNat) eid
    let scr4 := scr3.set (k6Base + 2656 + nunits.toNat) nc
    M7bScanInv Post F F_cur hp h vs0 R nv (nc + 1#32) (alen + 1#32) (nunits + 1#32)
      tmp exp tmk scr4 m' := by
  intro scr0 scr3 scr4
  rcases hs with ⟨htmk, hk6, htmp, _, hpres, _⟩
  have hcap_lt : h.scratch_cap.toNat < dimacsBound := hk6.2.2.1
  have hd : dimacsBound = 2 ^ 28 := rfl
  have hk6_0 := k6ScanInv_set_arena hk6 (idx := k6Base + 2912 + alen.toNat)
    (by unfold k6Base; omega) litVal
  have hal_eq : alen = BitVec.ofNat 32 alen.toNat := by bv_omega
  have hnc_eq : nc = BitVec.ofNat 32 nc.toNat := by bv_omega
  have hk6_pair := k6ScanInv_push_clause (eid := eid) hk6_0 hnc (by omega) (by omega) halen
  have hk6' : K6ScanInv scr4 h.scratch_cap.toNat (nc + 1#32).toNat (alen + 1#32).toNat
      (nunits + 1#32).toNat (h.scratch_cap.toNat - 4008) := by
    have hnc1 : (nc + 1#32).toNat = nc.toNat + 1 := by bv_omega
    have hal1 : (alen + 1#32).toNat = alen.toNat + 1 := by bv_omega
    have hnu_le : nunits.toNat ≤ nc.toNat := hk6_0.2.2.2.2.2.1
    have hnu1 : (nunits + 1#32).toNat = nunits.toNat + 1 := by bv_omega
    rw [hnc1, hal1, hnu1]
    have h2 := hk6_pair.2
    have hs4 : scr4 = (((scr0.set (k6Base + k6ClOff + nc.toNat) (BitVec.ofNat 32 alen.toNat)).set
        (k6Base + k6ClMeta + nc.toNat) (BitVec.ofNat 32 1)).set
        (k6Base + k6ClAux + nc.toNat) eid).set (k6Base + 2656 + nunits.toNat)
        (BitVec.ofNat 32 nc.toNat) := by
      simp only [scr4, scr3, ← hal_eq, ← hnc_eq]
    rwa [hs4]
  have hpres' : ∀ i < 1024, scr4[i]? = vs0.scratch_buf[i]? := fun i hi => by
    have h0 : k6Base + 2912 + alen.toNat ≠ i := by unfold k6Base; omega
    have h1 : k6Base + k6ClOff + nc.toNat ≠ i := by unfold k6Base k6ClOff; omega
    have h2 : k6Base + k6ClMeta + nc.toNat ≠ i := by unfold k6Base k6ClMeta; omega
    have h3 : k6Base + k6ClAux + nc.toNat ≠ i := by unfold k6Base k6ClAux; omega
    have h4 : k6Base + 2656 + nunits.toNat ≠ i := by unfold k6Base; omega
    simp only [scr4, scr3, scr0]
    rw [List.getElem?_set_ne h4, List.getElem?_set_ne h3, List.getElem?_set_ne h2,
      List.getElem?_set_ne h1, List.getElem?_set_ne h0]
    exact hpres i hi
  refine ⟨htmk, hk6', htmp, ?_, hpres', ?_⟩
  · have hhdr : h.set_fuel h.fuel = h := by cases h; rfl
    have h1 := hPost.of_workScr (F := F_cur) (h := h) (vs := vs0)
      (fuel' := h.fuel) (tmp' := tmp) (wsort' := exp)
      (tmk' := tmk) (gu' := vs0.glue_used) (scr' := scr4)
      (Nat.le_refl _) htmp htmk.2.2.2.1 htmk.2.2.1 (hl .glue_used (by decide)) hk6'.1
    rwa [hhdr] at h1
  · have hF1 : ∀ m1,
        F hp h { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr }
          m1 →
        F hp h { vs0 with tmp_lits := tmp, wsort := exp,
                          tarjan_mark := tmk, scratch_buf := scr4 } m1 := fun m1 hm1 => by
      have hhdr : h.set_fuel h.fuel = h := by cases h; rfl
      have h1 := hF.pres_workScr (hp := hp) (h := h)
        (vs := { vs0 with tmp_lits := tmp, wsort := exp,
                          tarjan_mark := tmk, scratch_buf := scr })
        (fuel' := h.fuel) (tmp' := tmp) (wsort' := exp)
        (tmk' := tmk) (gu' := vs0.glue_used) (scr' := scr4)
        (Nat.le_refl _) htmp htmk.2.2.2.1 htmk.2.2.1 (hl .glue_used (by decide)) hk6'.1 hm1
      rwa [hhdr] at h1
    rw [du_arrSet_congr_workScr] at hm' ⊢
    exact du_frame_step_scan hF1 hm'

public theorem m7b_bin_wp
    {Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    (hPost : DefUnitPostOps Post)
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop} (hF : DefUnitFrameOps F)
    {Γ : Env} {Q : LeanQbe.T.Post []} {X : XPost}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop}
    {Jb : Tup Val [i32, i32, i32, i32, i32, .bool, i32] → Mem 64 → Prop}
    {Ji : Tup Val [i32, i32, i32, i32, i32, .bool] → Mem 64 → Prop}
    {acap nv nc alen nunits teid : BitVec 32} {ab : Bool} {idx w eid : BitVec 32}
    {tmp exp tmk scr : List (BitVec 32)} {m : Mem 64}
    (hb : DefHdrBounds h0) (hl : DefArrLensOk h0 defUnitArrs vs0)
    (hbin_lt : (w &&& 0x7FFFFFFF#32).toNat < 2 * h0.cur_vars.toNat)
    (hacap : acap.toNat = h0.scratch_cap.toNat - 4008)
    (hs : M7bScanInv Post F F_cur hp h0 vs0 R nv nc alen nunits tmp exp tmk scr m)
    (hJb : ∀ nv' nc' alen' nunits' teid' ab' tmp' exp' tmk' scr' m',
      (teid' = teid ∨ teid' = eid) →
      M7bScanInv Post F F_cur hp h0 vs0 R nv' nc' alen' nunits' tmp' exp' tmk' scr' m' →
      Jb (nv', nc', alen', nunits', teid', ab', idx, ()) m')
    (hJi : ∀ nv' nc' alen' nunits' tmp' exp' tmk' scr' m',
      M7bScanInv Post F F_cur hp h0 vs0 R nv' nc' alen' nunits' tmp' exp' tmk' scr' m' →
      Ji (nv', nc', alen', nunits', teid, ab, ()) m') :
    wp Γ Q X
      (m7bBinAst Jb Ji hp h0.values h0.tarjan_mark h0.wsort (h0.scratch_buf + 4384#64)
        acap nv nc alen nunits teid ab idx w eid) m := by
  have hs_orig := hs
  rcases hs with ⟨htmk1, hk6_1, htmp1, hpost1, hpres1, hm1⟩
  let l := w &&& 0x7FFFFFFF#32
  have hl_off := du_idx_i8_zext l
  have hl_mod : (BitVec.setWidth 64 l).toNat % 1 = 0 := Nat.mod_one _
  have hl_len : l.toNat < vs0.values.length := by
    have hvl : vs0.values.length = 2 * h0.max_vars.toNat := hl .values (by decide)
    dsimp only [l]; rw [hvl]; have := hb.cur_vars_le; omega
  unfold m7bBinAst
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hJb nv nc alen nunits eid ab tmp exp tmk scr m (Or.inr rfl) hs_orig
    · ftactic =>
        let Lv0St := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × Bool ×
          List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × List (BitVec 32)
        let projLv0 : Lv0St → Tup Val [i32, i32, i32, i32, .bool] :=
          fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, ())
        let Lv0Inv : Lv0St → Mem 64 → Prop :=
          fun (nv2, nc2, alen2, nunits2, ab2, tmp2, exp2, tmk2, scr2) mx =>
            ab2 = ab ∧
            M7bScanInv Post F F_cur hp h0 vs0 R nv2 nc2 alen2 nunits2 tmp2 exp2 tmk2 scr2 mx
        refine wp_join_state projLv0 Lv0Inv ?_ ?_
        · rintro _ ⟨nv2, nc2, alen2, nunits2, ab2, tmp2, exp2, tmk2, scr2⟩ mx ⟨hab2, hmx⟩
          subst hab2
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            ftactic => exact hJi nv2 nc2 alen2 nunits2 tmp2 exp2 tmk2 scr2 mx hmx
        · intro Jlv0 hJlv0
          sym =>
            fsteps_nogrp
            · ftactic =>
                let TmkSt := BitVec 32 × Bool × List (BitVec 32) × List (BitVec 32)
                let projTmk : TmkSt → Tup Val [i32, .bool] := fun st => (st.1, st.2.1, ())
                let TmkInv : TmkSt → Mem 64 → Prop :=
                  fun (nv2, ab2, exp2, tmk2) mt =>
                    ab2 = ab ∧
                    M7bScanInv Post F F_cur hp h0 vs0 R nv2 nc alen nunits tmp exp2 tmk2 scr mt
                refine wp_join_state projTmk TmkInv ?_ ?_
                · rintro _ ⟨nv2, ab2, exp2, tmk2⟩ mt ⟨hab2, hmt⟩
                  rw [Blocks.get_here]
                  have hmt_o := hmt
                  rcases hmt with ⟨htmk2, hk6_2, htmp2, hpost2, hpres2, hm2⟩
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        exact hJb nv2 nc alen nunits teid true tmp exp2 tmk2 scr mt
                          (Or.inl rfl) hmt_o
                    · ftactic =>
                        exact hJb nv2 nc alen nunits teid true tmp exp2 tmk2 scr mt
                          (Or.inl rfl) hmt_o
                    · ftactic =>
                        have hnc_lt : nc.toNat < 128 := by
                          have hnc : ¬(128#32 ≤ nc) := by assumption
                          rw [BitVec.le_def] at hnc
                          change ¬(128 ≤ nc.toNat) at hnc
                          omega
                        have hd : dimacsBound = 2 ^ 28 := rfl
                        have hcap_lt := hk6_2.2.2.1
                        have hge := hk6_2.2.1
                        have : m7DefMinCap = 8192 := rfl
                        have hal_lt : alen.toNat + 1 ≤ h0.scratch_cap.toNat - 4008 := by
                          have hna : ¬(acap < alen + 1#32) := by assumption
                          have hal_cur := hk6_2.2.2.2.2.2.2.1
                          rw [BitVec.lt_def, hacap, BitVec.toNat_add,
                            show (1#32 : BitVec 32).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega)] at hna
                          omega
                        have hlv_cv : (l >>> 1).toNat < h0.cur_vars.toNat := by
                          rw [du_lshr1_toNat]; exact du_lit_div2_lt hbin_lt
                        have hlv_tmk2 : (l >>> 1).toNat < tmk2.length := by
                          rw [htmk2.2.2.1]; have := hb.cur_vars_le; omega
                        have hlv_off2 := du_idx_zext_mul4 (l >>> 1)
                        have hlv_mod2 := du_zext_mul4_mod0 (l >>> 1)
                          (by have := hb.cur_vars_le; have := hb.max_vars_lt; omega)
                        dsimp only [l] at hlv_tmk2 hlv_off2 hlv_mod2
                        have hscr_len : scr.length = h0.scratch_cap.toNat := hk6_2.1
                        have hk_base : k6Base = 1096 := rfl
                        have hk_co : k6ClOff = 1888 := rfl
                        have hk_cm : k6ClMeta = 2144 := rfl
                        have hk_ca : k6ClAux = 2400 := rfl
                        have hnu_le := hk6_2.2.2.2.2.2.1
                        have hbd_slots :
                            1096 + 2912 + alen.toNat < scr.length ∧
                            1096 + 1888 + nc.toNat < scr.length ∧
                            1096 + 2144 + nc.toNat < scr.length ∧
                            1096 + 2400 + nc.toNat < scr.length ∧
                            1096 + 2656 + nunits.toNat < scr.length := by omega
                        have h_ka := du_k6_slot_off 2912 alen h0.scratch_cap.toNat
                          (by decide) hcap_lt (by omega)
                        have h_ka_lt : k6Base + 2912 + alen.toNat < scr.length := hbd_slots.1
                        have h_ko := du_k6_slot_off 1888 nc h0.scratch_cap.toNat
                          (by decide) hcap_lt (by omega)
                        have h_ko_lt : k6Base + k6ClOff + nc.toNat < scr.length := hbd_slots.2.1
                        have h_km := du_k6_slot_off 2144 nc h0.scratch_cap.toNat
                          (by decide) hcap_lt (by omega)
                        have h_km_lt : k6Base + k6ClMeta + nc.toNat < scr.length := hbd_slots.2.2.1
                        have h_kx := du_k6_slot_off 2400 nc h0.scratch_cap.toNat
                          (by decide) hcap_lt (by omega)
                        have h_kx_lt : k6Base + k6ClAux + nc.toNat < scr.length := hbd_slots.2.2.2.1
                        have h_ku := du_k6_slot_off 2656 nunits h0.scratch_cap.toNat
                          (by decide) hcap_lt (by omega)
                        have h_ku_lt : k6Base + 2656 + nunits.toNat < scr.length :=
                          hbd_slots.2.2.2.2
                        dsimp only
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            rename_i _ _ hs0 _ _  _ _ hs1 _ _  _ _ hs2 _ _  _ _ hs3 _ _
                              m4 pk4 hs4 _ hm4
                            let lvVal :=
                              ((tmk2[((w &&& 0x7FFFFFFF#32) >>> 1).toNat] - 1#32) <<< 1) |||
                                ((w &&& 0x7FFFFFFF#32) &&& 1#32)
                            let scr0 := scr.set (k6Base + 2912 + alen.toNat) lvVal
                            let scr3 := ((scr0.set (k6Base + k6ClOff + nc.toNat) alen).set
                              (k6Base + k6ClMeta + nc.toNat) 1#32).set
                              (k6Base + k6ClAux + nc.toNat) eid
                            let scr4 := scr3.set (k6Base + 2656 + nunits.toNat) nc
                            have hscr4 :
                                pk4 =
                                  ((((scr.set (k6Base + 2912 + alen.toNat) lvVal).set
                                    (k6Base + k6ClOff + nc.toNat) alen).set
                                    (k6Base + k6ClMeta + nc.toNat) 1#32).set
                                    (k6Base + k6ClAux + nc.toNat) eid).set
                                    (k6Base + 2656 + nunits.toNat) nc := by
                              rw [hs4, hs3, hs2, hs1, hs0]
                              simp only [lvVal, k6Base, k6ClOff, k6ClMeta, k6ClAux]
                              rw [show (4 * (2912#32 + alen).toNat + 4384) / 4 =
                                    1096 + 2912 + alen.toNat by bv_omega,
                                  show (4 * (1888#32 + nc).toNat + 4384) / 4 =
                                    1096 + 1888 + nc.toNat by bv_omega,
                                  show (4 * (2144#32 + nc).toNat + 4384) / 4 =
                                    1096 + 2144 + nc.toNat by bv_omega,
                                  show (4 * (2400#32 + nc).toNat + 4384) / 4 =
                                    1096 + 2400 + nc.toNat by bv_omega,
                                  show (4 * (2656#32 + nunits).toNat + 4384) / 4 =
                                    1096 + 2656 + nunits.toNat by bv_omega]
                            refine hJlv0 (nv2, nc + 1#32, alen + 1#32, nunits + 1#32, ab2,
                              tmp, exp2, tmk2, pk4) m4 ⟨hab2, ?_⟩
                            rw [hscr4]
                            refine m7b_scan_push_unit_arena hPost hF hl hmt_o hnc_lt hal_lt
                              (litVal := lvVal) (eid := eid) ?_
                            dsimp only
                            rw [← hscr4]
                            simpa only [sep_assoc] using hm4
                · intro Jtmk hJtmk
                  have hlv_lt : (l >>> 1).toNat < h0.cur_vars.toNat := by
                    rw [du_lshr1_toNat]; exact du_lit_div2_lt hbin_lt
                  have hlv_off := du_idx_zext_mul4 (l >>> 1)
                  have hlv_mod := du_zext_mul4_mod0 (l >>> 1)
                    (by have := hb.cur_vars_le; have := hb.max_vars_lt
                        have : dimacsBound = 2 ^ 28 := rfl; omega)
                  have hlv_len : (l >>> 1).toNat < tmk.length := by
                    rw [htmk1.2.2.1]; have := hb.cur_vars_le; omega
                  dsimp only [l] at hlv_lt hlv_off hlv_mod hlv_len
                  dsimp only
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        exact hJb nv nc alen nunits teid true tmp exp tmk scr m
                          (Or.inl rfl) hs_orig
                    · ftactic =>
                        exact hJb nv nc alen nunits teid true tmp exp tmk scr m
                          (Or.inl rfl) hs_orig
                    · ftactic =>
                        have hnv_64 : nv.toNat < 64 := by
                          have hnc : ¬(64#32 ≤ nv) := by assumption
                          rw [BitVec.le_def] at hnc
                          change ¬(64 ≤ nv.toNat) at hnc
                          omega
                        have hnv_cv : nv.toNat < 2 * h0.cur_vars.toNat := by
                          have hnc : ¬(h0.cur_vars <<< (1 : Nat)).toNat ≤ nv.toNat % 2 ^ 64 := by
                            assumption
                          have := hb.cur_vars_le
                          have := hb.max_vars_lt
                          have : dimacsBound = 2 ^ 28 := rfl
                          rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one,
                            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnc
                          omega
                        have hnv_off := du_idx_zext_mul4 nv
                        have hnv_mod := du_zext_mul4_mod0 nv (by omega)
                        have hnv_exp : nv.toNat < exp.length := by
                          rw [htmk1.2.2.2.1]; have := hb.cur_vars_le; omega
                        dsimp only
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            rename_i _ _ hpk_e _ _  m_r pk_t hpk_t _ hm_r
                            refine hJtmk (nv + 1#32, ab, exp.set nv.toNat (l >>> 1),
                              tmk.set (l >>> 1).toNat (nv + 1#32)) m_r
                              ⟨rfl, m7bScanInv_reg_var hPost hF hb hl hs_orig
                                hnv_64 hnv_cv hlv_lt ?_⟩
                            rw [hpk_t, hpk_e] at hm_r
                            simpa only [sep_assoc] using hm_r
                    · ftactic =>
                        exact hJtmk (nv, ab, exp, tmk) m ⟨rfl, hs_orig⟩
            · ftactic =>
                exact hJlv0 (nv, nc, alen, nunits, ab, tmp, exp, tmk, scr) m ⟨rfl, hs_orig⟩

private theorem m7b_clause_lit_loop_wp
    {Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    (hPost : DefUnitPostOps Post)
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop} (hF : DefUnitFrameOps F)
    {Γ : Env} {Q : LeanQbe.T.Post []} {X : XPost}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop}
    {J461 : Tup Val [i32, .bool, .bool, i32, i32] → Mem 64 → Prop}
    {mc nv nc alen nunits sz : BitVec 32} {ab : Bool} {except w : BitVec 32}
    {tmp exp tmk scr : List (BitVec 32)} {m : Mem 64}
    (hb : DefHdrBounds h0) (hl : DefArrLensOk h0 defUnitArrs vs0)
    (hmc_pos : 1 ≤ mc.toNat) (hmc_le : mc.toNat ≤ 100) (hmc_mv : mc.toNat ≤ h0.max_vars.toNat)
    (hc_bd : w.toNat + 3 + sz.toNat ≤ vs0.arena.length)
    (hc_lit : ∀ j < sz.toNat,
      (vs0.arena[w.toNat + 3 + j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (_hab : ab = false)
    (hs : M7bScanInv Post F F_cur hp h0 vs0 R nv nc alen nunits tmp exp tmk scr m)
    (hJ461 : ∀ nv1 ov sat csz1 i1 tmp1 exp1 tmk1 m1,
      M7bScanInv Post F F_cur hp h0 vs0 R nv1 nc alen nunits tmp1 exp1 tmk1 scr m1 →
      (ov = false → csz1.toNat ≤ mc.toNat) →
      J461 (nv1, ov, sat, csz1, i1, ()) m1) :
    wp Γ Q X
      (Expr.group (sig := [[i32, i32, i32]]) (fun J462 => Blocks.cons (fun q463 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i32) (Arg.var (((q463).2).2).1,
        Arg.var sz, ())) fun p464 =>
      Expr.jnz (Arg.var p464.1) (
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var w, ())) fun p465 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p465.1, Arg.imm 3, ())) fun p466 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var (((q463).2).2).1, ())) fun p467 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p466.1, Arg.var p467.1, ())) fun p468 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p468.1, Arg.imm 4, ())) fun p469 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var h0.arena, Arg.var p469.1, ())) fun p470 =>
      Expr.load i32 (Arg.var p470.1) fun ld471 =>
      Expr.group (sig := [[i32, .bool, .bool, i32]]) (fun _J472 => Blocks.cons (fun q473 =>
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.var (((q463).2).2).1, Arg.imm 1, ())) fun p474 =>
      Expr.jump (J462).1 (Arg.var q473.1, Arg.var ((((q473).2).2).2).1,
        Arg.var p474.1, ())) (Blocks.nil)) fun J475 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i32) (Arg.var ld471, Arg.var except, ())) fun p476 =>
      Expr.jnz (Arg.var p476.1) (
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld471, ())) fun p477 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var h0.values, Arg.var p477.1, ())) fun p478 =>
      Expr.load i8 (Arg.var p478.1) fun ld479 =>
      Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm 0, ())) fun p480 =>
      Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var ld479, ())) fun p481 =>
      Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var p480.1, ())) fun p482 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.sgt i32) (Arg.var p481.1, Arg.var p482.1, ())) fun p483 =>
      Expr.jnz (Arg.var p483.1) (
      Expr.jump (J461) (Arg.var q463.1, Arg.var ab, Arg.imm true, Arg.var ((q463).2).1,
        Arg.var (((q463).2).2).1, ())) (
      Expr.group (sig := [[i32, .bool, i32]]) (fun _J484 => Blocks.cons (fun q485 =>
      Expr.jump (J475).1 (Arg.var q485.1, Arg.var ((q485).2).1, Arg.imm false,
        Arg.var (((q485).2).2).1, ())) (Blocks.nil)) fun J486 =>
      Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm 0, ())) fun p487 =>
      Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var ld479, ())) fun p488 =>
      Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var p487.1, ())) fun p489 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32) (Arg.var p488.1, Arg.var p489.1, ())) fun p490 =>
      Expr.jnz (Arg.var p490.1) (
      Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var ld471, Arg.imm 1, ())) fun p491 =>
      Expr.group (sig := [[i32, .bool]]) (fun _J492 => Blocks.cons (fun q493 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.uge i32) (Arg.var ((q463).2).1, Arg.var mc, ()))
        fun p494 =>
      Expr.jnz (Arg.var p494.1) (
      Expr.jump (J461) (Arg.var q493.1, Arg.imm true, Arg.imm false, Arg.var ((q463).2).1,
        Arg.var (((q463).2).2).1, ())) (
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ((q463).2).1, ())) fun p495 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p495.1, Arg.imm 4, ())) fun p496 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var h0.tmp_lits, Arg.var p496.1, ())) fun p497 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p491.1, ())) fun p498 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p498.1, Arg.imm 4, ())) fun p499 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var h0.tarjan_mark, Arg.var p499.1, ())) fun p500 =>
      Expr.load i32 (Arg.var p500.1) fun ld501 =>
      Expr.let_ (Op.mk (OpCode.sub i32) (Arg.var ld501, Arg.imm 1, ())) fun p502 =>
      Expr.let_ (Op.mk (OpCode.shl i32) (Arg.var p502.1, Arg.imm 1, ())) fun p503 =>
      Expr.let_ (Op.mk (OpCode.and i32) (Arg.var ld471, Arg.imm 1, ())) fun p504 =>
      Expr.let_ (Op.mk (OpCode.or i32) (Arg.var p503.1, Arg.var p504.1, ())) fun p505 =>
      Expr.store (t := i32) (Arg.var p505.1) (Arg.var p497.1) (
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.var ((q463).2).1, Arg.imm 1, ())) fun p506 =>
      Expr.jump (J486).1 (Arg.var q493.1, Arg.var ((q493).2).1,
        Arg.var p506.1, ())))) (Blocks.nil)) fun J507 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p491.1, ())) fun p508 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p508.1, Arg.imm 4, ())) fun p509 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var h0.tarjan_mark, Arg.var p509.1, ())) fun p510 =>
      Expr.load i32 (Arg.var p510.1) fun ld511 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32) (Arg.var ld511, Arg.imm 0, ())) fun p512 =>
      Expr.jnz (Arg.var p512.1) (
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.uge i32) (Arg.var q463.1, Arg.imm 64, ())) fun p513 =>
      Expr.jnz (Arg.var p513.1) (
      Expr.jump (J461) (Arg.var q463.1, Arg.imm true, Arg.imm false,
        Arg.var ((q463).2).1, Arg.var (((q463).2).2).1, ())) (
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var q463.1, ())) fun p514 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 776, ())) fun p515 =>
      Expr.load i64 (Arg.var p515.1) fun ld516 =>
      Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1, ())) fun p517 =>
      Expr.let_ (Op.mk (OpCode.shl i64) (Arg.var ld516, Arg.var p517.1, ())) fun p518 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.uge i64) (Arg.var p514.1, Arg.var p518.1, ())) fun p519 =>
      Expr.jnz (Arg.var p519.1) (
      Expr.jump (J461) (Arg.var q463.1, Arg.imm true, Arg.imm false,
        Arg.var ((q463).2).1, Arg.var (((q463).2).2).1, ())) (
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var q463.1, ())) fun p520 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p520.1, Arg.imm 4, ())) fun p521 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var h0.wsort, Arg.var p521.1, ())) fun p522 =>
      Expr.store (t := i32) (Arg.var p491.1) (Arg.var p522.1) (
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.var q463.1, Arg.imm 1, ())) fun p523 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p491.1, ())) fun p524 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p524.1, Arg.imm 4, ())) fun p525 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var h0.tarjan_mark, Arg.var p525.1, ())) fun p526 =>
      Expr.store (t := i32) (Arg.var p523.1) (Arg.var p526.1) (
      Expr.jump (J507).1 (Arg.var p523.1, Arg.var ab, ())))))) (
      Expr.jump (J507).1 (Arg.var q463.1, Arg.var ab, ()))) (
      Expr.jump (J486).1 (Arg.var q463.1, Arg.var ab, Arg.var ((q463).2).1, ())))) (
      Expr.jump (J475).1 (Arg.var q463.1, Arg.var ab, Arg.imm false,
        Arg.var ((q463).2).1, ()))) (
      Expr.jump (J461) (Arg.var q463.1, Arg.var ab, Arg.imm false, Arg.var ((q463).2).1,
        Arg.var (((q463).2).2).1, ()))) (Blocks.nil)) fun J527 =>
      Expr.jump (J527).1 (Arg.var nv, Arg.imm 0, Arg.imm 0, ())) m := by
  let ClSt := BitVec 32 × BitVec 32 × BitVec 32 ×
    List (BitVec 32) × List (BitVec 32) × List (BitVec 32)
  let projCl : ClSt → Tup Val [i32, i32, i32] := fun st => (st.1, st.2.1, st.2.2.1, ())
  let ClInv : ClSt → Mem 64 → Prop :=
    fun (nv1, csz1, j1, tmp1, exp1, tmk1) mi =>
      j1.toNat ≤ sz.toNat ∧ csz1.toNat ≤ mc.toNat ∧
      M7bScanInv Post F F_cur hp h0 vs0 R nv1 nc alen nunits tmp1 exp1 tmk1 scr mi
  refine wp_while_state projCl (fun st => sz.toNat - st.2.2.1.toNat) ClInv ?_ ?_
  · intro J hJ
    exact hJ (nv, 0#32, 0#32, tmp, exp, tmk) m ⟨Nat.zero_le _, Nat.zero_le _, hs⟩
  · rintro J ⟨nv1, csz1, j1, tmp1, exp1, tmk1⟩ mi ⟨hj_le, hcsz_le, hscan1⟩ hLoop
    rw [Blocks.get_here]; dsimp only
    have hscan1_o := hscan1
    rcases hscan1 with ⟨htmk1, hk6_1, htmp1, hpost1, hpres1, hm1⟩
    have hd : dimacsBound = 2 ^ 28 := rfl
    have har_len : vs0.arena.length = h0.arena_cap.toNat := hl .arena (by decide)
    have har_lt : vs0.arena.length < 2 * dimacsBound := by
      rw [har_len]; exact hb.arena_cap_lt
    have hj_off := du_idx_add3_zext_mul4 w j1 (by omega)
    have hj_mod :
        ((BitVec.setWidth 64 w + 3#64 + BitVec.setWidth 64 j1) * 4#64).toNat % 4 = 0 := by
      have := du_bv32_setWidth64_toNat w
      have := du_bv32_setWidth64_toNat j1
      bv_omega
    have hj_sum : (BitVec.setWidth 64 w + 3#64 + BitVec.setWidth 64 j1).toNat =
        w.toNat + 3 + j1.toNat := by
      have := du_bv32_setWidth64_toNat w
      have := du_bv32_setWidth64_toNat j1
      bv_omega
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hj_lt : j1.toNat < sz.toNat := by assumption
          have hw3_len : (BitVec.setWidth 64 w + 3#64 + BitVec.setWidth 64 j1).toNat <
              vs0.arena.length := by
            rw [hj_sum]; omega
          have hlit_lt' :
              (vs0.arena[(BitVec.setWidth 64 w + 3#64 + BitVec.setWidth 64 j1).toNat]).toNat <
                2 * h0.cur_vars.toNat := by
            have h1 := hc_lit j1.toNat hj_lt
            rw [← hj_sum] at h1
            rwa [List.getElem?_eq_getElem hw3_len, Option.getD_some] at h1
          dsimp only [projCl]
          sym =>
            fsteps_nogrp
            · ftactic =>
                let lit :=
                  vs0.arena[((BitVec.setWidth 64 w + 3#64 + BitVec.setWidth 64 j1) * 4#64).toNat /
                    4]
                have hw3_len' :
                    ((BitVec.setWidth 64 w + 3#64 + BitVec.setWidth 64 j1) * 4#64).toNat / 4 <
                      vs0.arena.length := by
                  rw [hj_off]; omega
                have hlit_lt'' : lit.toNat < 2 * h0.cur_vars.toNat := by
                  have h1 := hc_lit j1.toNat hj_lt
                  have h_idx : w.toNat + 3 + j1.toNat =
                      ((BitVec.setWidth 64 w + 3#64 + BitVec.setWidth 64 j1) * 4#64).toNat /
                        4 := by
                    rw [hj_off]
                  rw [h_idx] at h1
                  dsimp only [lit]
                  rwa [List.getElem?_eq_getElem hw3_len', Option.getD_some] at h1
                have hlit_off := du_idx_i8_zext lit
                have hlit_mod : (BitVec.setWidth 64 lit).toNat % 1 = 0 := Nat.mod_one _
                have hvl : vs0.values.length = 2 * h0.max_vars.toNat := hl .values (by decide)
                have hlit_vlen : lit.toNat < vs0.values.length := by
                  rw [hvl]; have := hb.cur_vars_le; omega
                dsimp only [lit] at hlit_off hlit_mod hlit_vlen
                let J475Inv : BitVec 32 × Bool × Bool × BitVec 32 ×
                    List (BitVec 32) × List (BitVec 32) × List (BitVec 32) → Mem 64 → Prop :=
                  fun (nv2, _ab2, _sat2, csz2, tmp2, exp2, tmk2) m2 =>
                    csz2.toNat ≤ mc.toNat ∧
                    M7bScanInv Post F F_cur hp h0 vs0 R nv2 nc alen nunits
                      tmp2 exp2 tmk2 scr m2
                let proj475 : BitVec 32 × Bool × Bool × BitVec 32 ×
                    List (BitVec 32) × List (BitVec 32) × List (BitVec 32) →
                    Tup Val [i32, .bool, .bool, i32] :=
                  fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, ())
                refine wp_join_state proj475 J475Inv ?_ ?_
                · rintro _ ⟨nv2, _ab2, _sat2, csz2, tmp2, exp2, tmk2⟩ m2 ⟨hcsz2, hm2⟩
                  rw [Blocks.get_here]; dsimp only [proj475]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      have hj1 : (j1 + 1#32).toNat = j1.toNat + 1 := by bv_omega
                      exact hLoop (nv2, csz2, j1 + 1#32, tmp2, exp2, tmk2) m2
                        (by dsimp only; rw [hj1]; omega)
                        ⟨by rw [hj1]; omega, hcsz2, hm2⟩
                · intro J475 hJ475
                  dsimp only
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        exact hJ461 nv1 ab true csz1 j1 tmp1 exp1 tmk1 mi hscan1_o
                          (fun _ => hcsz_le)
                    · ftactic =>
                        let J486Inv : BitVec 32 × Bool × BitVec 32 ×
                            List (BitVec 32) × List (BitVec 32) × List (BitVec 32) →
                            Mem 64 → Prop :=
                          fun (nv2, _ab2, csz2, tmp2, exp2, tmk2) m2 =>
                            csz2.toNat ≤ mc.toNat ∧
                            M7bScanInv Post F F_cur hp h0 vs0 R nv2 nc alen nunits
                              tmp2 exp2 tmk2 scr m2
                        let proj486 : BitVec 32 × Bool × BitVec 32 ×
                            List (BitVec 32) × List (BitVec 32) × List (BitVec 32) →
                            Tup Val [i32, .bool, i32] :=
                          fun st => (st.1, st.2.1, st.2.2.1, ())
                        refine wp_join_state proj486 J486Inv ?_ ?_
                        · rintro _ ⟨nv2, ab2, csz2, tmp2, exp2, tmk2⟩ m2 ⟨hcsz2, hm2⟩
                          rw [Blocks.get_here]; dsimp only [proj486]
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              exact hJ475 (nv2, ab2, false, csz2, tmp2, exp2, tmk2) m2
                                ⟨hcsz2, hm2⟩
                        · intro J486 hJ486
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                let J507Inv : BitVec 32 × Bool ×
                                    List (BitVec 32) × List (BitVec 32) → Mem 64 → Prop :=
                                  fun (nv2, _ab2, exp2, tmk2) mt =>
                                    M7bScanInv Post F F_cur hp h0 vs0 R nv2 nc alen nunits
                                      tmp1 exp2 tmk2 scr mt
                                let proj507 : BitVec 32 × Bool ×
                                    List (BitVec 32) × List (BitVec 32) →
                                    Tup Val [i32, .bool] :=
                                  fun st => (st.1, st.2.1, ())
                                refine wp_join_state proj507 J507Inv ?_ ?_
                                · rintro _ ⟨nv2, ab2, exp2, tmk2⟩ mt hmt
                                  rw [Blocks.get_here]
                                  have hmt_o := hmt
                                  rcases hmt with ⟨htmk2, hk6_2, htmp2, hpost2, hpres2, hm2⟩
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        exact hJ461 nv2 true false csz1 j1 tmp1 exp2 tmk2 mt
                                          hmt_o (fun h => Bool.noConfusion h)
                                    · ftactic =>
                                        have hcsz_lt : csz1.toNat < mc.toNat := by
                                          have hnc : ¬(mc ≤ csz1) := by assumption
                                          rw [BitVec.le_def] at hnc
                                          change ¬(mc.toNat ≤ csz1.toNat) at hnc
                                          omega
                                        have hcsz_tmp : csz1.toNat < tmp1.length := by omega
                                        have hcsz_off := du_idx_zext_mul4 csz1
                                        have hcsz_mod := du_zext_mul4_mod0 csz1 (by omega)
                                        have hlv_cv : (lit >>> 1).toNat < h0.cur_vars.toNat := by
                                          rw [du_lshr1_toNat]; exact du_lit_div2_lt hlit_lt''
                                        have hlv_tmk2 : (lit >>> 1).toNat < tmk2.length := by
                                          rw [htmk2.2.2.1]; have := hb.cur_vars_le; omega
                                        have hlv_off2 := du_idx_zext_mul4 (lit >>> 1)
                                        have hlv_mod2 := du_zext_mul4_mod0 (lit >>> 1)
                                          (by have := hb.cur_vars_le; have := hb.max_vars_lt
                                              omega)
                                        dsimp only [lit] at hlv_tmk2 hlv_off2 hlv_mod2
                                        dsimp only
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            rename_i _ pk_tmp hpk_tmp _ hm_tmp
                                            have hcsz1_lt : (csz1 + 1#32).toNat ≤ mc.toNat := by
                                              bv_omega
                                            dsimp only at hpk_tmp hm_tmp
                                            refine hJ486 (nv2, ab2, csz1 + 1#32,
                                              pk_tmp, exp2, tmk2) _
                                              ⟨hcsz1_lt, ?_⟩
                                            rw [hpk_tmp]
                                            exact m7bScanInv_set_tmp hPost hF hl hmt_o
                                              (by rw [← hpk_tmp]
                                                  simpa only [sep_assoc] using hm_tmp)
                                · intro J507 hJ507
                                  have hlv_lt : (lit >>> 1).toNat < h0.cur_vars.toNat := by
                                    rw [du_lshr1_toNat]; exact du_lit_div2_lt hlit_lt''
                                  have hlv_off := du_idx_zext_mul4 (lit >>> 1)
                                  have hlv_mod := du_zext_mul4_mod0 (lit >>> 1)
                                    (by have := hb.cur_vars_le; have := hb.max_vars_lt; omega)
                                  have hlv_len : (lit >>> 1).toNat < tmk1.length := by
                                    rw [htmk1.2.2.1]; have := hb.cur_vars_le; omega
                                  dsimp only [lit] at hlv_lt hlv_off hlv_mod hlv_len
                                  dsimp only
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        exact hJ461 nv1 true false csz1 j1 tmp1 exp1 tmk1 mi
                                          hscan1_o (fun h => Bool.noConfusion h)
                                    · ftactic =>
                                        exact hJ461 nv1 true false csz1 j1 tmp1 exp1 tmk1 mi
                                          hscan1_o (fun h => Bool.noConfusion h)
                                    · ftactic =>
                                        have hnv_64 : nv1.toNat < 64 := by
                                          have hnc : ¬(64#32 ≤ nv1) := by assumption
                                          rw [BitVec.le_def] at hnc
                                          change ¬(64 ≤ nv1.toNat) at hnc
                                          omega
                                        have hnv_cv : nv1.toNat < 2 * h0.cur_vars.toNat := by
                                          have hnc :
                                              ¬(h0.cur_vars <<< (1 : Nat)).toNat ≤
                                                nv1.toNat % 2 ^ 64 := by assumption
                                          have := hb.cur_vars_le
                                          have := hb.max_vars_lt
                                          rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
                                            Nat.pow_one, Nat.mod_eq_of_lt (by omega),
                                            Nat.mod_eq_of_lt (by omega)] at hnc
                                          omega
                                        have hnv_off := du_idx_zext_mul4 nv1
                                        have hnv_mod := du_zext_mul4_mod0 nv1 (by omega)
                                        have hnv_exp : nv1.toNat < exp1.length := by
                                          rw [htmk1.2.2.2.1]; have := hb.cur_vars_le; omega
                                        dsimp only
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            rename_i _ _ hpk_e _ _  m_r pk_t hpk_t _ hm_r
                                            refine hJ507 (nv1 + 1#32, ab,
                                              exp1.set nv1.toNat (lit >>> 1),
                                              tmk1.set (lit >>> 1).toNat (nv1 + 1#32)) m_r
                                              (m7bScanInv_reg_var hPost hF hb hl hscan1_o
                                                hnv_64 hnv_cv hlv_lt ?_)
                                            rw [hpk_t, hpk_e] at hm_r
                                            simpa only [sep_assoc] using hm_r
                                    · ftactic => exact hJ507 (nv1, ab, exp1, tmk1) mi hscan1_o
                            · ftactic =>
                                exact hJ486 (nv1, ab, csz1, tmp1, exp1, tmk1) mi
                                  ⟨hcsz_le, hscan1_o⟩
                    · ftactic =>
                        exact hJ475 (nv1, ab, false, csz1, tmp1, exp1, tmk1) mi
                          ⟨hcsz_le, hscan1_o⟩
      · ftactic =>
          exact hJ461 nv1 ab false csz1 j1 tmp1 exp1 tmk1 mi hscan1_o (fun _ => hcsz_le)

public theorem m7b_clause_wp
    {Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    (hPost : DefUnitPostOps Post)
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop} (hF : DefUnitFrameOps F)
    {Γ : Env} {Q : LeanQbe.T.Post []} {X : XPost}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop}
    {Jb : Tup Val [i32, i32, i32, i32, i32, .bool, i32] → Mem 64 → Prop}
    {Ji : Tup Val [i32, i32, i32, i32, i32, .bool] → Mem 64 → Prop}
    {acap mc nv nc alen nunits teid : BitVec 32} {ab : Bool} {idx except w eid : BitVec 32}
    {tmp exp tmk scr : List (BitVec 32)} {m : Mem 64}
    (hb : DefHdrBounds h0) (hl : DefArrLensOk h0 defUnitArrs vs0)
    (hclause : GateClauseOk vs0.arena h0.cur_vars.toNat w.toNat)
    (hmc_pos : 1 ≤ mc.toNat) (hmc_le : mc.toNat ≤ 100) (hmc_mv : mc.toNat ≤ h0.max_vars.toNat)
    (hacap : acap.toNat = h0.scratch_cap.toNat - 4008) (hab : ab = false)
    (hs : M7bScanInv Post F F_cur hp h0 vs0 R nv nc alen nunits tmp exp tmk scr m)
    (hJb : ∀ nv' nc' alen' nunits' teid' ab' tmp' exp' tmk' scr' m',
      (teid' = teid ∨ teid' = eid) →
      M7bScanInv Post F F_cur hp h0 vs0 R nv' nc' alen' nunits' tmp' exp' tmk' scr' m' →
      Jb (nv', nc', alen', nunits', teid', ab', idx, ()) m')
    (hJi : ∀ nv' nc' alen' nunits' tmp' exp' tmk' scr' m',
      M7bScanInv Post F F_cur hp h0 vs0 R nv' nc' alen' nunits' tmp' exp' tmk' scr' m' →
      Ji (nv', nc', alen', nunits', teid, ab, ()) m') :
    wp Γ Q X
      (m7bClauseAst Jb Ji hp h0.arena h0.values h0.tarjan_mark h0.wsort h0.tmp_lits
        (h0.scratch_buf + 4384#64) acap mc nv nc alen nunits teid ab idx except w eid) m := by
  have hs_orig := hs
  rcases hs with ⟨htmk1, hk6_1, htmp1, hpost1, hpres1, hm1⟩
  have hd : dimacsBound = 2 ^ 28 := rfl
  have har_len : vs0.arena.length = h0.arena_cap.toNat := hl .arena (by decide)
  have har_lt : vs0.arena.length < 2 * dimacsBound := by
    rw [har_len]; exact hb.arena_cap_lt
  let sz := vs0.arena[w.toNat + 2]?.getD 0#32
  have hc_bd : w.toNat + 3 + sz.toNat ≤ vs0.arena.length := hclause.1
  have hc_lit : ∀ j < sz.toNat,
      (vs0.arena[w.toNat + 3 + j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat := hclause.2
  have hw2_sum : (BitVec.setWidth 64 w + 2#64).toNat = w.toNat + 2 := by
    have := du_bv32_setWidth64_toNat w; bv_omega
  have hw2_off := du_idx_add2_zext_mul4 w (by omega)
  have hw2_mod : ((BitVec.setWidth 64 w + 2#64) * 4#64).toNat % 4 = 0 := by
    have := du_bv32_setWidth64_toNat w; bv_omega
  have hw2_len : (BitVec.setWidth 64 w + 2#64).toNat < vs0.arena.length := by
    rw [hw2_sum]; omega
  unfold m7bClauseAst
  sym =>
    fsteps_nogrp
    ftactic =>
      have hw2_get : vs0.arena[(BitVec.setWidth 64 w + 2#64).toNat] = sz := by
        dsimp only [sz]; rw [← hw2_sum, List.getElem?_eq_getElem hw2_len, Option.getD_some]
      let J415St := BitVec 32 × Bool × Bool × BitVec 32 × BitVec 32 ×
        List (BitVec 32) × List (BitVec 32) × List (BitVec 32)
      let proj415 : J415St → Tup Val [i32, .bool, .bool, i32, i32] :=
        fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, ())
      let J415Inv : J415St → Mem 64 → Prop :=
        fun (nv1, ov, sat, csz1, _i1, tmp1, exp1, tmk1) m1 =>
          M7bScanInv Post F F_cur hp h0 vs0 R nv1 nc alen nunits tmp1 exp1 tmk1 scr m1 ∧
          (ov = false → csz1.toNat ≤ mc.toNat)
      refine wp_join_state proj415 J415Inv ?_ ?_
      · rintro _ ⟨nv1, ov, sat, csz1, i1, tmp1, exp1, tmk1⟩ m1 ⟨hscan1, hcsz1⟩
        rw [Blocks.get_here]; dsimp only [proj415]
        have hscan1_o := hscan1
        rcases hscan1 with ⟨htmk_1, hk6_2, htmp_1, hpost_1, hpres_1, hm_1⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
              exact hJb nv1 nc alen nunits teid ov tmp1 exp1 tmk1 scr m1 (Or.inl rfl) hscan1_o
          · ftactic =>
              have hov : ov = false := by
                cases ov
                · rfl
                · contradiction
              have hcsz_bd : csz1.toNat ≤ mc.toNat := hcsz1 hov
              let J419St := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × Bool × BitVec 32 ×
                List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × List (BitVec 32)
              let proj419 : J419St → Tup Val [i32, i32, i32, i32, .bool, i32] :=
                fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, ())
              let J419Inv : J419St → Mem 64 → Prop :=
                fun (nc2, alen2, nunits2, teid2, ab2, _csz2, tmp2, exp2, tmk2, scr2) m2 =>
                  teid2 = teid ∧ ab2 = ab ∧
                  M7bScanInv Post F F_cur hp h0 vs0 R nv1 nc2 alen2 nunits2
                    tmp2 exp2 tmk2 scr2 m2
              refine wp_join_state proj419 J419Inv ?_ ?_
              · rintro _ ⟨nc2, alen2, nunits2, teid2, ab2, _csz2, tmp2, exp2, tmk2, scr2⟩ m2
                  ⟨hteid2, hab2, hm2⟩
                subst hteid2; subst hab2
                rw [Blocks.get_here]; dsimp only [proj419]
                sym =>
                  fsteps_nogrp
                  ftactic => exact hJi nv1 nc2 alen2 nunits2 tmp2 exp2 tmk2 scr2 m2 hm2
              · intro J419 hJ419
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact hJ419 (nc, alen, nunits, teid, ov, i1, tmp1, exp1, tmk1, scr) m1
                        ⟨rfl, hab ▸ hov, hscan1_o⟩
                  · ftactic =>
                      exact hJb nv1 nc alen nunits eid ov tmp1 exp1 tmk1 scr m1 (Or.inr rfl)
                        hscan1_o
                  · ftactic =>
                      exact hJb nv1 nc alen nunits teid true tmp1 exp1 tmk1 scr m1 (Or.inl rfl)
                        hscan1_o
                  · ftactic =>
                      exact hJb nv1 nc alen nunits teid true tmp1 exp1 tmk1 scr m1 (Or.inl rfl)
                        hscan1_o
                  · ftactic =>
                      have hcsz_pos : 1 ≤ csz1.toNat := by
                        have hne : csz1 ≠ 0#32 := by assumption
                        have : csz1.toNat ≠ 0 := fun hz =>
                          hne (BitVec.eq_of_toNat_eq (by simp [hz]))
                        omega
                      have hcsz_le100 : csz1.toNat ≤ 100 := by omega
                      have hnc_lt : nc.toNat < 128 := by
                        have hnc : ¬(128#32 ≤ nc) := by assumption
                        rw [BitVec.le_def] at hnc; change ¬(128 ≤ nc.toNat) at hnc; omega
                      have hcap_lt := hk6_2.2.2.1
                      have hge := hk6_2.2.1
                      have : m7DefMinCap = 8192 := rfl
                      have hal_cur := hk6_2.2.2.2.2.2.2.1
                      have hal_csz : alen.toNat + csz1.toNat ≤ h0.scratch_cap.toNat - 4008 := by
                        have hna : ¬(acap < alen + csz1) := by assumption
                        rw [BitVec.lt_def, hacap, BitVec.toNat_add,
                          Nat.mod_eq_of_lt (by omega)] at hna
                        omega
                      let CpSt := BitVec 32 × List (BitVec 32)
                      let projCp : CpSt → Tup Val [i32] := fun st => (st.1, ())
                      let CpInv : CpSt → Mem 64 → Prop :=
                        fun (ci, scr_c) mc1 =>
                          ci.toNat ≤ csz1.toNat ∧
                          M7bScanInv Post F F_cur hp h0 vs0 R nv1 nc alen nunits
                            tmp1 exp1 tmk1 scr_c mc1
                      refine wp_while_state projCp (fun st => csz1.toNat - st.1.toNat) CpInv
                        ?_ ?_
                      · intro Jcp hJcp
                        exact hJcp (0#32, scr) m1 ⟨Nat.zero_le _, hscan1_o⟩
                      · rintro Jcp ⟨ci, scr_c⟩ mc1 ⟨hci_le, hsc_c⟩ hCpLoop
                        rw [Blocks.get_here]; dsimp only
                        have hsc_co := hsc_c
                        rcases hsc_c with ⟨htmk_c, hk6_c, htmp_c, hpost_c, hpres_c, hm_c⟩
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hci_lt : ci.toNat < csz1.toNat := by assumption
                              have hscr_len : scr_c.length = h0.scratch_cap.toNat := hk6_c.1
                              have hci_tmp : ci.toNat < tmp1.length := by omega
                              have hci_off := du_idx_zext_mul4 ci
                              have hci_mod := du_zext_mul4_mod0 ci (by omega)
                              have hal_ci_sum : (2912#32 + alen + ci).toNat =
                                  2912 + alen.toNat + ci.toNat := by bv_omega
                              have hal_ci_eq : 2912#32 + alen + ci =
                                  BitVec.ofNat 32 2912 + (alen + ci) := by bv_omega
                              have h_ka_lt : 1096 + 2912 + alen.toNat + ci.toNat < scr_c.length :=
                                by omega
                              have h_ka := du_k6_slot_off 2912 (alen + ci) h0.scratch_cap.toNat
                                (by decide) hcap_lt (by
                                  have : (alen + ci).toNat = alen.toNat + ci.toNat := by bv_omega
                                  omega)
                              have h_ka_off :
                                  (4384#64 + BitVec.setWidth 64 (2912#32 + alen + ci) *
                                    4#64).toNat / 4 = 1096 + 2912 + alen.toNat + ci.toNat := by
                                rw [hal_ci_eq, h_ka.1,
                                  show (alen + ci).toNat = alen.toNat + ci.toNat by bv_omega]
                                omega
                              have h_ka_mod :
                                  (4384#64 + BitVec.setWidth 64 (2912#32 + alen + ci) *
                                    4#64).toNat % 4 = 0 := by
                                rw [hal_ci_eq]; exact h_ka.2
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  rename_i _ pk_c hpk_c _ hm_c'
                                  have hci1 : (ci + 1#32).toNat = ci.toNat + 1 := by bv_omega
                                  have hidx_ge :
                                      4008 ≤ (4 * (2912#32 + alen + ci).toNat + 4384) / 4 := by
                                    rw [hal_ci_sum]; omega
                                  refine hCpLoop (ci + 1#32, pk_c) _
                                    (by dsimp only; rw [hci1]; omega)
                                    ⟨by rw [hci1]; omega, ?_⟩
                                  rw [hpk_c]
                                  refine m7bScanInv_set_scr_arena hPost hF hl hsc_co hidx_ge ?_
                                  rw [← hpk_c]
                                  simpa only [sep_assoc] using hm_c'
                          · ftactic =>
                              have hscr_len : scr_c.length = h0.scratch_cap.toNat := hk6_c.1
                              have hnu_le := hk6_c.2.2.2.2.2.1
                              have h_ko := du_k6_slot_off 1888 nc h0.scratch_cap.toNat
                                (by decide) hcap_lt (by omega)
                              have h_ko_lt : 1096 + 1888 + nc.toNat < scr_c.length := by omega
                              have h_km := du_k6_slot_off 2144 nc h0.scratch_cap.toNat
                                (by decide) hcap_lt (by omega)
                              have h_km_lt : 1096 + 2144 + nc.toNat < scr_c.length := by omega
                              have h_kx := du_k6_slot_off 2400 nc h0.scratch_cap.toNat
                                (by decide) hcap_lt (by omega)
                              have h_kx_lt : 1096 + 2400 + nc.toNat < scr_c.length := by omega
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  rename_i _ _ hs0 _ _  _ _ hs1 _ _  m3 pk3 hs2 _ hm3
                                  let J453St := BitVec 32 × List (BitVec 32)
                                  let proj453 : J453St → Tup Val [i32] := fun st => (st.1, ())
                                  let J453Inv : J453St → Mem 64 → Prop :=
                                    fun (nu', scr_f) mf =>
                                      M7bScanInv Post F F_cur hp h0 vs0 R nv1 (nc + 1#32)
                                        (alen + csz1) nu' tmp1 exp1 tmk1 scr_f mf
                                  refine wp_join_state proj453 J453Inv ?_ ?_
                                  · rintro _ ⟨nu', scr_f⟩ mf hmf
                                    rw [Blocks.get_here]; dsimp only [proj453]
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        exact hJ419 (nc + 1#32, alen + csz1, nu', teid,
                                          ov, ci, tmp1, exp1, tmk1, scr_f) mf
                                          ⟨rfl, hab ▸ hov, hmf⟩
                                  · intro J453 hJ453
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have h_ku := du_k6_slot_off 2656 nunits
                                            h0.scratch_cap.toNat (by decide) hcap_lt (by omega)
                                          have h_ku_lt :
                                              1096 + 2656 + nunits.toNat < scr_c.length := by
                                            omega
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              rename_i _ m_u pk_u hs3 _ hm_u
                                              let scr_f :=
                                                (((scr_c.set (k6Base + k6ClOff + nc.toNat)
                                                  alen).set (k6Base + k6ClMeta + nc.toNat)
                                                  csz1).set (k6Base + k6ClAux + nc.toNat)
                                                  eid).set (k6Base + 2656 + nunits.toNat) nc
                                              have hscr_f : pk_u = scr_f := by
                                                rw [hs3, hs2, hs1, hs0]
                                                simp only [scr_f, k6Base, k6ClOff,
                                                  k6ClMeta, k6ClAux]
                                                rw [show (4 * (1888#32 + nc).toNat + 4384) / 4 =
                                                      1096 + 1888 + nc.toNat by bv_omega,
                                                    show (4 * (2144#32 + nc).toNat + 4384) / 4 =
                                                      1096 + 2144 + nc.toNat by bv_omega,
                                                    show (4 * (2400#32 + nc).toNat + 4384) / 4 =
                                                      1096 + 2400 + nc.toNat by bv_omega,
                                                    show (4 * (2656#32 + nunits).toNat + 4384) /
                                                      4 = 1096 + 2656 + nunits.toNat by bv_omega]
                                              refine hJ453 (nunits + 1#32, scr_f) m_u
                                                (m7bScanInv_push_unit hPost hF hl hsc_co hnc_lt
                                                  hcsz_pos hcsz_le100 hal_csz ?_)
                                              rw [hscr_f] at hm_u
                                              dsimp only [scr_f] at hm_u ⊢
                                              simpa only [sep_assoc] using hm_u
                                      · ftactic =>
                                          have hne1 : csz1 ≠ 1#32 := by assumption
                                          let scr_f :=
                                            ((scr_c.set (k6Base + k6ClOff + nc.toNat) alen).set
                                              (k6Base + k6ClMeta + nc.toNat) csz1).set
                                              (k6Base + k6ClAux + nc.toNat) eid
                                          have hscr_f : pk3 = scr_f := by
                                            rw [hs2, hs1, hs0]
                                            simp only [scr_f, k6Base, k6ClOff, k6ClMeta, k6ClAux]
                                            rw [show (4 * (1888#32 + nc).toNat + 4384) / 4 =
                                                  1096 + 1888 + nc.toNat by bv_omega,
                                                show (4 * (2144#32 + nc).toNat + 4384) / 4 =
                                                  1096 + 2144 + nc.toNat by bv_omega,
                                                show (4 * (2400#32 + nc).toNat + 4384) / 4 =
                                                  1096 + 2400 + nc.toNat by bv_omega]
                                          refine hJ453 (nunits, scr_f) m3
                                            (m7bScanInv_push_clause hPost hF hl hsc_co hnc_lt
                                              hcsz_pos hcsz_le100 hal_csz hne1 ?_)
                                          rw [hscr_f] at hm3
                                          dsimp only [scr_f] at hm3 ⊢
                                          simpa only [sep_assoc] using hm3
      · intro J461 hJ461
        dsimp only
        let sz1 := vs0.arena[((BitVec.setWidth 64 w + 2#64) * 4#64).toNat / 4]
        have hsz1 : sz1 = sz := by
          have hw2_len' :
              ((BitVec.setWidth 64 w + 2#64) * 4#64).toNat / 4 < vs0.arena.length := by
            rw [hw2_off]; omega
          have hget :
              vs0.arena[((BitVec.setWidth 64 w + 2#64) * 4#64).toNat / 4]? = some sz1 :=
            List.getElem?_eq_getElem hw2_len'
          rw [hw2_off] at hget
          dsimp only [sz]
          rw [hget, Option.getD_some]
        have hc_bd' : w.toNat + 3 + sz1.toNat ≤ vs0.arena.length := by
          rw [hsz1]; exact hc_bd
        have hc_lit' : ∀ j < sz1.toNat,
            (vs0.arena[w.toNat + 3 + j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat := by
          rw [hsz1]; exact hc_lit
        exact m7b_clause_lit_loop_wp hPost hF hb hl hmc_pos hmc_le hmc_mv hc_bd' hc_lit'
          hab hs_orig (fun nv1 ov sat csz1 i1 tmp1 exp1 tmk1 m1 hm1 hco =>
            hJ461 (nv1, ov, sat, csz1, i1, tmp1, exp1, tmk1) m1 ⟨hm1, hco⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Definition
