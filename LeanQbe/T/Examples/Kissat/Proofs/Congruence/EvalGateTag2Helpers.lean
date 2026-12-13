/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_gate
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_unit_fold
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_equiv
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.MatchHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateAst
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# Congruence Gate Re-Evaluation ITE-Gate ASTs & Helpers (`EvalGateTag2Helpers`)

V2 shared AST definitions (`evTag2IteNormExpr`, `evTag2And2NormExpr`, `evTag2Case7Expr`,
`evTag2Expr`), pure ITE semantic/normalization lemmas, 5-word scratch-rewrite helpers, and
`ev_tag2_ite_norm_wp` / `ev_tag2_and2_norm_wp` in FrameCalc V2 (`0` `FullMem`, `0` `Proof.*`,
`0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence

/-! ## 1. Transparent V2 AST Sub-Expressions (`evTag2IteNormExpr`..`evTag2Expr`) -/

@[expose] public noncomputable def evTag2IteNormExpr {V : Ty → Type} {L : List Ty → Type}
    (g ld1 ld3 : V i64) (p233_0 p116_0 lc lt le p1280_0 : V i32)
    (J1380 : L [i32, i32, i32, .bool, .bool, .bool, i32, i32, i32]) : Expr V L [i64] :=
  .group (sig := [[i32, i32, i32]]) (fun (_J1381, ()) =>
    .cons (fun (p1381_0, (p1381_1, (p1381_2, ()))) =>
  .group (sig := [[i32, i32, i32]]) (fun (_J1481, ()) =>
    .cons (fun (p1481_0, (p1481_1, (p1481_2, ()))) =>
  .let_ ⟨.sext 32 64, (.imm 0, ())⟩ fun (v1581, ()) =>
  evL2 (.mul i64) (.var v1581) (.imm 4) fun v1582 =>
  evL2 (.add i64) (.var ld3) (.var v1582) fun v1583 =>
  .store (t := i32) (.var p1381_0) (.var v1583) (
  .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun (v1584, ()) =>
  evL2 (.mul i64) (.var v1584) (.imm 4) fun v1585 =>
  evL2 (.add i64) (.var ld3) (.var v1585) fun v1586 =>
  .store (t := i32) (.var p1481_1) (.var v1586) (
  .let_ ⟨.sext 32 64, (.imm 2, ())⟩ fun (v1587, ()) =>
  evL2 (.mul i64) (.var v1587) (.imm 4) fun v1588 =>
  evL2 (.add i64) (.var ld3) (.var v1588) fun v1589 =>
  .store (t := i32) (.var p1481_2) (.var v1589) (
  evL2 (.mul i64) (.var g) (.imm 4) fun v1590 =>
  evL2 (.add i64) (.var ld1) (.var v1590) fun v1591 =>
  .store (t := i32) (.var p1481_0) (.var v1591) (
  evL2 (.add i64) (.var g) (.imm 2) fun v1592 =>
  evL2 (.mul i64) (.var v1592) (.imm 4) fun v1593 =>
  evL2 (.add i64) (.var ld1) (.var v1593) fun v1594 =>
  .store (t := i32) (.var p1381_0) (.var v1594) (
  evL2 (.add i64) (.var g) (.imm 3) fun v1595 =>
  evL2 (.mul i64) (.var v1595) (.imm 4) fun v1596 =>
  evL2 (.add i64) (.var ld1) (.var v1596) fun v1597 =>
  .store (t := i32) (.var p1481_1) (.var v1597) (
  evL2 (.add i64) (.var g) (.imm 4) fun v1598 =>
  evL2 (.mul i64) (.var v1598) (.imm 4) fun v1599 =>
  evL2 (.add i64) (.var ld1) (.var v1599) fun v1600 =>
  .store (t := i32) (.var p1481_2) (.var v1600) (
  .jump J1380 (.var p1481_0, (.var p116_0, (.var p233_0, (.imm true, (.imm false,
    (.imm false, (.var p1381_0, (.var p1481_1, (.var p1481_2, ()))))))))) )))))))) .nil)
    fun (J1481, ()) =>
  evL2 (.and i32) (.var p1381_1) (.imm 1) fun v1482 =>
  evCmp32 .ne (.var v1482) (.imm 0) fun v1483 => .jnz (.var v1483) (
  evL2 (.xor i32) (.var p1280_0) (.imm 1) fun v1484 =>
  evL2 (.xor i32) (.var p1381_1) (.imm 1) fun v1485 =>
  evL2 (.xor i32) (.var p1381_2) (.imm 1) fun v1486 =>
  .jump J1481 (.var v1484, (.var v1485, (.var v1486, ()))) ) (
  .jump J1481 (.var p1280_0, (.var p1381_1, (.var p1381_2, ()))) ) ) .nil) fun (J1381, ()) =>
  evL2 (.and i32) (.var lc) (.imm 1) fun v1382 =>
  evCmp32 .ne (.var v1382) (.imm 0) fun v1383 => .jnz (.var v1383) (
  evL2 (.xor i32) (.var lc) (.imm 1) fun v1384 =>
  .jump J1381 (.var v1384, (.var le, (.var lt, ()))) ) (
  .jump J1381 (.var lc, (.var lt, (.var le, ()))) )

@[expose] public noncomputable def evTag2And2NormExpr {V : Ty → Type} {L : List Ty → Type}
    (h g ctrl_off ld1 ld3 : V i64)
    (next_ep p233_0 p116_0 lc lt le p1280_0 p1280_3 p1280_4 : V i32)
    (p1280_1 p1280_2 : V .bool) (J1179 : L [i32, i32, i32, .bool, .bool, .bool, i32, i32, i32]) :
    Expr V L [i64] :=
  .group (sig := [[i32, i32, i32, .bool, .bool, .bool, i32, i32, i32]]) (fun (_J1380, ()) =>
    .cons (fun (p0, (p1, (p2, (p3, (p4, (p5, (p6, (p7, (p8, ()))))))))) =>
  .jump J1179 (.var p0, (.var p1, (.var p2, (.var p3, (.var p4, (.var p5,
    (.var p6, (.var p7, (.var p8, ()))))))))) ) .nil) fun (J1380, ()) => .jnz (.var p1280_1) (
  .group (sig := [[i32, i32, .bool, .bool, .bool]]) (fun (_J1381, ()) =>
    .cons (fun (q0, (q1, (q2, (q3, (q4, ()))))) =>
  .jump J1380 (.var p1280_0, (.var q0, (.var q1, (.var q2, (.var q3, (.var q4,
    (.var lc, (.var lt, (.var le, ()))))))))) ) .nil) fun (J1381, ()) =>
  evCmp32 .eq (.var p1280_3) (.var p1280_4) fun v1382 => .jnz (.var v1382) (
  evEquivExpr h ctrl_off p1280_0 p1280_3 next_ep (.imm false) fun p1385 =>
  .jump J1381 (.var p116_0, (.var p233_0, (.imm false, (.var p1385, (.imm false, ()))))) ) (
  .group (sig := [[i32, i32, .bool, .bool, .bool]]) (fun (_J1383, ()) =>
    .cons (fun (r0, (r1, (r2, (r3, (r4, ()))))) =>
  .jump J1381 (.var r0, (.var r1, (.var r2, (.var r3, (.var r4, ()))))) ) .nil) fun (J1383, ()) =>
  .group (sig := [[]]) (fun (_J1384, ()) => .cons (fun () =>
  evL2 (.xor i32) (.var p1280_0) (.imm 1) fun v1484 =>
  evUnitExpr h v1484 next_ep (.imm false) fun p1487 =>
  .jump J1383 (.var p116_0, (.var p233_0, (.imm false, (.var p1487, (.imm false, ()))))) ) .nil)
    fun (J1384, ()) =>
  evL2 (.xor i32) (.var p1280_4) (.imm 1) fun v1385 =>
  evCmp32 .eq (.var p1280_3) (.var v1385) fun v1386 => .jnz (.var v1386) (.jump J1384 ()) (
  evL2 (.xor i32) (.var p1280_0) (.imm 1) fun v1387 =>
  evCmp32 .eq (.var p1280_3) (.var v1387) fun v1388 => .jnz (.var v1388) (.jump J1384 ()) (
  evL2 (.xor i32) (.var p1280_0) (.imm 1) fun v1389 =>
  evCmp32 .eq (.var p1280_4) (.var v1389) fun v1390 => .jnz (.var v1390) (.jump J1384 ()) (
  .let_ ⟨.sext 32 64, (.imm 0, ())⟩ fun (v1391, ()) =>
  evL2 (.mul i64) (.var v1391) (.imm 4) fun v1392 =>
  evL2 (.add i64) (.var ld3) (.var v1392) fun v1393 =>
  .group (sig := [[i32]]) (fun (_J1394, ()) => .cons (fun (p1394, ()) =>
  .store (t := i32) (.var p1394) (.var v1393) (
  .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun (v1494, ()) =>
  evL2 (.mul i64) (.var v1494) (.imm 4) fun v1495 =>
  evL2 (.add i64) (.var ld3) (.var v1495) fun v1496 =>
  .group (sig := [[i32]]) (fun (_J1497, ()) => .cons (fun (p1497, ()) =>
  .store (t := i32) (.var p1497) (.var v1496) (
  evL2 (.mul i64) (.var g) (.imm 4) fun v1597 =>
  evL2 (.add i64) (.var ld1) (.var v1597) fun v1598 =>
  .store (t := i32) (.var p1280_0) (.var v1598) (
  evL2 (.add i64) (.var g) (.imm 1) fun v1599 =>
  evL2 (.mul i64) (.var v1599) (.imm 4) fun v1600 =>
  evL2 (.add i64) (.var ld1) (.var v1600) fun v1601 =>
  evL2 (.or i32) (.imm 0x08000000) (.imm 2) fun v1602 =>
  .store (t := i32) (.var v1602) (.var v1601) (
  evL2 (.add i64) (.var g) (.imm 2) fun v1603 =>
  evL2 (.mul i64) (.var v1603) (.imm 4) fun v1604 =>
  evL2 (.add i64) (.var ld1) (.var v1604) fun v1605 =>
  evLdK32 ld3 0 fun ld1609 =>
  .store (t := i32) (.var ld1609) (.var v1605) (
  evL2 (.add i64) (.var g) (.imm 3) fun v1610 =>
  evL2 (.mul i64) (.var v1610) (.imm 4) fun v1611 =>
  evL2 (.add i64) (.var ld1) (.var v1611) fun v1612 =>
  evLdK32 ld3 1 fun ld1616 =>
  .store (t := i32) (.var ld1616) (.var v1612) (
  evL2 (.add i64) (.var g) (.imm 4) fun v1617 =>
  evL2 (.mul i64) (.var v1617) (.imm 4) fun v1618 =>
  evL2 (.add i64) (.var ld1) (.var v1618) fun v1619 =>
  .store (t := i32) (.imm 0xFFFFFFFF) (.var v1619) (
  .jump J1383 (.imm 0, (.imm 2, (.imm true, (.imm false, (.var p1280_2, ()))))) ) ) ) ) ) ) ) .nil)
    fun (J1497, ()) =>
  evCmp32 .ult (.var p1280_3) (.var p1280_4) fun v1498 =>
  .jnz (.var v1498) (.jump J1497 (.var p1280_4, ())) (.jump J1497 (.var p1280_3, ())) ) ) .nil)
    fun (J1394, ()) =>
  evCmp32 .ult (.var p1280_3) (.var p1280_4) fun v1395 =>
  .jnz (.var v1395) (.jump J1394 (.var p1280_3, ())) (.jump J1394 (.var p1280_4, ())) ) ) ) ) ) (
  evTag2IteNormExpr g ld1 ld3 p233_0 p116_0 lc lt le p1280_0 J1380 )

@[expose] public noncomputable def evTag2Case7Expr {V : Ty → Type} {L : List Ty → Type}
    (h g ld1 ld3 : V i64) (next_ep p233_0 p116_0 ld8 lc lt le : V i32)
    (ld764 ld767 : V i8) (J1179 : L [i32, i32, i32, .bool, .bool, .bool, i32, i32, i32])
    (J1180 : L []) : Expr V L [i64] :=
  evSgn0 .eq ld764 fun v1184 => .jnz (.var v1184) (
  evSgn0 .eq ld767 fun v1188 => .jnz (.var v1188) (
  evL2 (.xor i32) (.var le) (.imm 1) fun v1189 =>
  evCmp32 .eq (.var lt) (.var v1189) fun v1190 => .jnz (.var v1190) (
  evL2 (.xor i32) (.imm 1) (.var lc) fun v1191 =>
  evL2 (.xor i32) (.var v1191) (.var lt) fun v1192 =>
  evL2 (.and i32) (.var v1192) (.imm 1) fun v1193 =>
  evL2 (.xor i32) (.var ld8) (.var v1193) fun v1194 =>
  .let_ ⟨.not i32, (.imm 1, ())⟩ fun (v1195, ()) =>
  evL2 (.and i32) (.var lc) (.var v1195) fun v1196 =>
  .let_ ⟨.not i32, (.imm 1, ())⟩ fun (v1197, ()) =>
  evL2 (.and i32) (.var lt) (.var v1197) fun v1198 =>
  .group (sig := [[i32, i32, .bool, .bool]]) (fun (_J1199, ()) =>
    .cons (fun (p0, (p1, (p2, (p3, ())))) =>
  .jump J1179 (.var v1194, (.var p0, (.var p1, (.var p2, (.var p3, (.imm false,
    (.var lc, (.var lt, (.var le, ()))))))))) ) .nil) fun (J1199, ()) =>
  evCmp32 .eq (.var v1196) (.var v1198) fun v1200 => .jnz (.var v1200) (
  evL2 (.xor i32) (.var v1194) (.imm 1) fun v1201 =>
  evUnitExpr h v1201 next_ep (.imm false) fun p1204 =>
  .jump J1199 (.var p116_0, (.var p233_0, (.imm false, (.var p1204, ())))) ) (
  .let_ ⟨.sext 32 64, (.imm 0, ())⟩ fun (v1201, ()) =>
  evL2 (.mul i64) (.var v1201) (.imm 4) fun v1202 =>
  evL2 (.add i64) (.var ld3) (.var v1202) fun v1203 =>
  .group (sig := [[i32]]) (fun (_J1204, ()) => .cons (fun (p1204, ()) =>
  .store (t := i32) (.var p1204) (.var v1203) (
  .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun (v1304, ()) =>
  evL2 (.mul i64) (.var v1304) (.imm 4) fun v1305 =>
  evL2 (.add i64) (.var ld3) (.var v1305) fun v1306 =>
  .group (sig := [[i32]]) (fun (_J1307, ()) => .cons (fun (p1307, ()) =>
  .store (t := i32) (.var p1307) (.var v1306) (
  evL2 (.mul i64) (.var g) (.imm 4) fun v1407 =>
  evL2 (.add i64) (.var ld1) (.var v1407) fun v1408 =>
  .store (t := i32) (.var v1194) (.var v1408) (
  evL2 (.add i64) (.var g) (.imm 1) fun v1409 =>
  evL2 (.mul i64) (.var v1409) (.imm 4) fun v1410 =>
  evL2 (.add i64) (.var ld1) (.var v1410) fun v1411 =>
  evL2 (.shl i32) (.imm 1) (.imm 28) fun v1412 =>
  evL2 (.or i32) (.var v1412) (.imm 0x08000000) fun v1413 =>
  evL2 (.or i32) (.var v1413) (.imm 2) fun v1414 =>
  .store (t := i32) (.var v1414) (.var v1411) (
  evL2 (.add i64) (.var g) (.imm 2) fun v1415 =>
  evL2 (.mul i64) (.var v1415) (.imm 4) fun v1416 =>
  evL2 (.add i64) (.var ld1) (.var v1416) fun v1417 =>
  evLdK32 ld3 0 fun ld1421 =>
  .store (t := i32) (.var ld1421) (.var v1417) (
  evL2 (.add i64) (.var g) (.imm 3) fun v1422 =>
  evL2 (.mul i64) (.var v1422) (.imm 4) fun v1423 =>
  evL2 (.add i64) (.var ld1) (.var v1423) fun v1424 =>
  evLdK32 ld3 1 fun ld1428 =>
  .store (t := i32) (.var ld1428) (.var v1424) (
  evL2 (.add i64) (.var g) (.imm 4) fun v1429 =>
  evL2 (.mul i64) (.var v1429) (.imm 4) fun v1430 =>
  evL2 (.add i64) (.var ld1) (.var v1430) fun v1431 =>
  .store (t := i32) (.imm 0xFFFFFFFF) (.var v1431) (
  .jump J1199 (.imm 1, (.imm 2, (.imm true, (.imm false, ())))) ) ) ) ) ) ) ) .nil)
    fun (J1307, ()) =>
  evCmp32 .ult (.var v1196) (.var v1198) fun v1308 =>
  .jnz (.var v1308) (.jump J1307 (.var v1198, ())) (.jump J1307 (.var v1196, ())) ) ) .nil)
    fun (J1204, ()) =>
  evCmp32 .ult (.var v1196) (.var v1198) fun v1205 =>
  .jnz (.var v1205) (.jump J1204 (.var v1196, ())) (.jump J1204 (.var v1198, ())) ) )
    (.jump J1180 ()) ) (.jump J1180 ()) ) (.jump J1180 ())

@[expose] public noncomputable def evTag2Expr {V : Ty → Type} {L : List Ty → Type}
    (h g ctrl_off ld1 ld3 ld5 : V i64)
    (next_ep p233_0 p116_0 ld8 ld225 ld232 : V i32) (v228 : V .bool)
    (J543 : L [i32, i32, i32, .bool, .bool, .bool]) : Expr V L [i64] :=
  .group (sig := [[i32, i32, i32, .bool, .bool, .bool]]) (fun (_J644, ()) =>
    .cons (fun (p0, (p1, (p2, (p3, (p4, (p5, ())))))) =>
  .jump J543 (.var p0, (.var p1, (.var p2, (.var p3, (.var p4, (.var p5, ())))))) ) .nil)
    fun (J644, ()) =>
  evCmp32 .eq (.var p116_0) (.imm 2) fun v645 => .jnz (.var v645) (
  evCmp32 .eq (.var p233_0) (.imm 3) fun v646 => .jnz (.var v646) (
  evLdK32 ld3 0 fun ld650 => evLdK32 ld3 1 fun ld654 => evLdK32 ld3 2 fun ld658 =>
  .group (sig := [[i32, i32, i32]]) (fun (_J659, ()) =>
    .cons (fun (lc, (lt, (le, ()))) =>
  evLd8 ld5 lc fun ld761 => evLd8 ld5 lt fun ld764 => evLd8 ld5 le fun ld767 =>
  .group (sig := [[i32, i32, i32, .bool, .bool, .bool, i32, i32, i32]]) (fun (_J768, ()) =>
    .cons (fun (q0, (q1, (q2, (q3, (q4, (q5, (_q6, (_q7, (_q8, ()))))))))) =>
  .jump J644 (.var q0, (.var q1, (.var q2, (.var q3, (.var q4, (.var q5, ())))))) ) .nil)
    fun (J768, ()) =>
  evSgn0 .ne ld761 fun v772 => .jnz (.var v772) (
  .group (sig := [[i32]]) (fun (_J773, ()) => .cons (fun (p773, ()) =>
  evEquivExpr h ctrl_off ld8 p773 next_ep (.imm false) fun p875 =>
  .jump J768 (.var ld8, (.var p116_0, (.var p233_0, (.imm false, (.var p875,
    (.imm false, (.var lc, (.var lt, (.var le, ()))))))))) ) .nil) fun (J773, ()) =>
  evSgn0 .sgt ld761 fun v777 =>
  .jnz (.var v777) (.jump J773 (.var lt, ())) (.jump J773 (.var le, ())) ) (
  .group (sig := [[i32, i32, i32, .bool, .bool, .bool, i32, i32, i32]]) (fun (_J773, ()) =>
    .cons (fun (r0, (r1, (r2, (r3, (r4, (r5, (r6, (r7, (r8, ()))))))))) =>
  .jump J768 (.var r0, (.var r1, (.var r2, (.var r3, (.var r4, (.var r5,
    (.var r6, (.var r7, (.var r8, ()))))))))) ) .nil) fun (J773, ()) =>
  evCmp32 .eq (.var lt) (.var le) fun v774 => .jnz (.var v774) (
  evEquivExpr h ctrl_off ld8 lt next_ep (.imm false) fun p777 =>
  .jump J773 (.var ld8, (.var p116_0, (.var p233_0, (.imm false, (.var p777,
    (.imm false, (.var lc, (.var lt, (.var le, ()))))))))) ) (
  .group (sig := [[i32, i32, i32, .bool, .bool, .bool, i32, i32, i32]]) (fun (_J775, ()) =>
    .cons (fun (s0, (s1, (s2, (s3, (s4, (s5, (s6, (s7, (s8, ()))))))))) =>
  .jump J773 (.var s0, (.var s1, (.var s2, (.var s3, (.var s4, (.var s5,
    (.var s6, (.var s7, (.var s8, ()))))))))) ) .nil) fun (J775, ()) =>
  .group (sig := [[]]) (fun (_J776, ()) => .cons (fun () =>
  .group (sig := [[i32, i32, i32, .bool, .bool, .bool, i32, i32, i32]]) (fun (_J876, ()) =>
    .cons (fun (t0, (t1, (t2, (t3, (t4, (t5, (t6, (t7, (t8, ()))))))))) =>
  .jump J775 (.var t0, (.var t1, (.var t2, (.var t3, (.var t4, (.var t5,
    (.var t6, (.var t7, (.var t8, ()))))))))) ) .nil) fun (J876, ()) =>
  .group (sig := [[]]) (fun (_J877, ()) => .cons (fun () =>
  .group (sig := [[i32, i32, i32, .bool, .bool, .bool, i32, i32, i32]]) (fun (_J977, ()) =>
    .cons (fun (u0, (u1, (u2, (u3, (u4, (u5, (u6, (u7, (u8, ()))))))))) =>
  .jump J876 (.var u0, (.var u1, (.var u2, (.var u3, (.var u4, (.var u5,
    (.var u6, (.var u7, (.var u8, ()))))))))) ) .nil) fun (J977, ()) =>
  .group (sig := [[]]) (fun (_J978, ()) => .cons (fun () =>
  .group (sig := [[i32, i32, i32, .bool, .bool, .bool, i32, i32, i32]]) (fun (_J1078, ()) =>
    .cons (fun (w0, (w1, (w2, (w3, (w4, (w5, (w6, (w7, (w8, ()))))))))) =>
  .jump J977 (.var w0, (.var w1, (.var w2, (.var w3, (.var w4, (.var w5,
    (.var w6, (.var w7, (.var w8, ()))))))))) ) .nil) fun (J1078, ()) =>
  .group (sig := [[]]) (fun (_J1079, ()) => .cons (fun () =>
  .group (sig := [[i32, i32, i32, .bool, .bool, .bool, i32, i32, i32]]) (fun (_J1179, ()) =>
    .cons (fun (x0, (x1, (x2, (x3, (x4, (x5, (x6, (x7, (x8, ()))))))))) =>
  .jump J1078 (.var x0, (.var x1, (.var x2, (.var x3, (.var x4, (.var x5,
    (.var x6, (.var x7, (.var x8, ()))))))))) ) .nil) fun (J1179, ()) =>
  .group (sig := [[]]) (fun (_J1180, ()) => .cons (fun () =>
  .group (sig := [[i32, .bool, .bool, i32, i32]]) (fun (_J1280, ()) =>
    .cons (fun (p0, (p1, (p2, (p3, (p4, ()))))) =>
  evTag2And2NormExpr h g ctrl_off ld1 ld3 next_ep p233_0 p116_0 lc lt le p0 p3 p4 p1 p2 J1179 )
    .nil) fun (J1280, ()) =>
  evSgn0 .sgt ld764 fun v1284 => .jnz (.var v1284) (
  evL2 (.xor i32) (.var ld8) (.imm 1) fun v1285 =>
  evL2 (.xor i32) (.var lc) (.imm 1) fun v1286 =>
  evL2 (.xor i32) (.var le) (.imm 1) fun v1287 =>
  .jump J1280 (.var v1285, (.imm true, (.imm false, (.var v1286, (.var v1287, ()))))) ) (
  .group (sig := [[i32, .bool, .bool, i32, i32]]) (fun (_J1285, ()) =>
    .cons (fun (p0, (p1, (p2, (p3, (p4, ()))))) =>
  .jump J1280 (.var p0, (.var p1, (.var p2, (.var p3, (.var p4, ()))))) ) .nil) fun (J1285, ()) =>
  evSgn0 .slt ld764 fun v1289 => .jnz (.var v1289) (
  evL2 (.xor i32) (.var lc) (.imm 1) fun v1290 =>
  .jump J1285 (.var ld8, (.imm true, (.imm false, (.var v1290, (.var le, ()))))) ) (
  .group (sig := [[i32, .bool, .bool, i32, i32]]) (fun (_J1290, ()) =>
    .cons (fun (p0, (p1, (p2, (p3, (p4, ()))))) =>
  .jump J1285 (.var p0, (.var p1, (.var p2, (.var p3, (.var p4, ()))))) ) .nil) fun (J1290, ()) =>
  evSgn0 .sgt ld767 fun v1294 => .jnz (.var v1294) (
  evL2 (.xor i32) (.var ld8) (.imm 1) fun v1295 =>
  evL2 (.xor i32) (.var lt) (.imm 1) fun v1296 =>
  .jump J1290 (.var v1295, (.imm true, (.imm false, (.var lc, (.var v1296, ()))))) ) (
  .group (sig := [[i32, .bool, .bool, i32, i32]]) (fun (_J1295, ()) =>
    .cons (fun (p0, (p1, (p2, (p3, (p4, ()))))) =>
  .jump J1290 (.var p0, (.var p1, (.var p2, (.var p3, (.var p4, ()))))) ) .nil) fun (J1295, ()) =>
  evSgn0 .slt ld767 fun v1299 => .jnz (.var v1299) (
  .jump J1295 (.var ld8, (.imm true, (.imm false, (.var lc, (.var lt, ()))))) ) (
  .group (sig := [[i32, .bool, .bool, i32, i32]]) (fun (_J1300, ()) =>
    .cons (fun (p0, (p1, (p2, (p3, (p4, ()))))) =>
  .jump J1295 (.var p0, (.var p1, (.var p2, (.var p3, (.var p4, ()))))) ) .nil) fun (J1300, ()) =>
  evCmp32 .eq (.var lc) (.var lt) fun v1301 => .jnz (.var v1301) (
  evL2 (.xor i32) (.var ld8) (.imm 1) fun v1302 =>
  evL2 (.xor i32) (.var lc) (.imm 1) fun v1303 =>
  evL2 (.xor i32) (.var le) (.imm 1) fun v1304 =>
  .jump J1300 (.var v1302, (.imm true, (.imm true, (.var v1303, (.var v1304, ()))))) ) (
  .group (sig := [[i32, .bool, .bool, i32, i32]]) (fun (_J1302, ()) =>
    .cons (fun (p0, (p1, (p2, (p3, (p4, ()))))) =>
  .jump J1300 (.var p0, (.var p1, (.var p2, (.var p3, (.var p4, ()))))) ) .nil) fun (J1302, ()) =>
  evL2 (.xor i32) (.var lt) (.imm 1) fun v1303 =>
  evCmp32 .eq (.var lc) (.var v1303) fun v1304 => .jnz (.var v1304) (
  evL2 (.xor i32) (.var lc) (.imm 1) fun v1305 =>
  .jump J1302 (.var ld8, (.imm true, (.imm true, (.var v1305, (.var le, ()))))) ) (
  .group (sig := [[i32, .bool, .bool, i32, i32]]) (fun (_J1305, ()) =>
    .cons (fun (p0, (p1, (p2, (p3, (p4, ()))))) =>
  .jump J1302 (.var p0, (.var p1, (.var p2, (.var p3, (.var p4, ()))))) ) .nil) fun (J1305, ()) =>
  evL2 (.xor i32) (.var le) (.imm 1) fun v1306 =>
  evCmp32 .eq (.var lc) (.var v1306) fun v1307 => .jnz (.var v1307) (
  evL2 (.xor i32) (.var ld8) (.imm 1) fun v1308 =>
  evL2 (.xor i32) (.var lt) (.imm 1) fun v1309 =>
  .jump J1305 (.var v1308, (.imm true, (.imm true, (.var lc, (.var v1309, ()))))) ) (
  .group (sig := [[.bool, .bool, i32, i32]]) (fun (_J1308, ()) =>
    .cons (fun (p0, (p1, (p2, (p3, ())))) =>
  .jump J1305 (.var ld8, (.var p0, (.var p1, (.var p2, (.var p3, ()))))) ) .nil) fun (J1308, ()) =>
  evCmp32 .eq (.var lc) (.var le) fun v1309 => .jnz (.var v1309) (
  .jump J1308 (.imm true, (.imm true, (.var lc, (.var lt, ())))) ) (
  .jump J1308 (.imm false, (.imm false, (.imm 0, (.imm 0, ())))) ) ) ) ) ) ) ) ) ) .nil)
    fun (J1180, ()) =>
  evTag2Case7Expr h g ld1 ld3 next_ep p233_0 p116_0 ld8 lc lt le ld764 ld767 J1179 J1180 ) .nil)
    fun (J1079, ()) =>
  evSgn0 .slt ld764 fun v1083 => .jnz (.var v1083) (
  evSgn0 .slt ld767 fun v1087 => .jnz (.var v1087) (
  evL2 (.xor i32) (.var ld8) (.imm 1) fun v1088 =>
  evUnitExpr h v1088 next_ep (.imm false) fun p1091 =>
  .jump J1078 (.var ld8, (.var p116_0, (.var p233_0, (.imm false, (.var p1091,
    (.imm false, (.var lc, (.var lt, (.var le, ()))))))))) ) (.jump J1079 ()) )
    (.jump J1079 ()) ) .nil) fun (J978, ()) =>
  evSgn0 .sgt ld764 fun v982 => .jnz (.var v982) (
  evSgn0 .sgt ld767 fun v986 => .jnz (.var v986) (
  evUnitExpr h ld8 next_ep (.imm false) fun p989 =>
  .jump J977 (.var ld8, (.var p116_0, (.var p233_0, (.imm false, (.var p989,
    (.imm false, (.var lc, (.var lt, (.var le, ()))))))))) ) (.jump J978 ()) )
    (.jump J978 ()) ) .nil) fun (J877, ()) =>
  evSgn0 .slt ld764 fun v881 => .jnz (.var v881) (
  evSgn0 .sgt ld767 fun v885 => .jnz (.var v885) (
  evL2 (.xor i32) (.var lc) (.imm 1) fun v886 =>
  evEquivExpr h ctrl_off ld8 v886 next_ep (.imm false) fun p889 =>
  .jump J876 (.var ld8, (.var p116_0, (.var p233_0, (.imm false, (.var p889,
    (.imm false, (.var lc, (.var lt, (.var le, ()))))))))) ) (.jump J877 ()) )
    (.jump J877 ()) ) .nil) fun (J776, ()) =>
  evSgn0 .sgt ld764 fun v780 => .jnz (.var v780) (
  evSgn0 .slt ld767 fun v784 => .jnz (.var v784) (
  evEquivExpr h ctrl_off ld8 lc next_ep (.imm false) fun p787 =>
  .jump J775 (.var ld8, (.var p116_0, (.var p233_0, (.imm false, (.var p787,
    (.imm false, (.var lc, (.var lt, (.var le, ()))))))))) ) (.jump J776 ()) )
    (.jump J776 ()) ) ) ) .nil) fun (J659, ()) =>
  .jnz (.var v228) (.jump J659 (.var ld650, (.var ld654, (.var ld658, ())))) (
  .group (sig := [[i32]]) (fun (_J660, ()) => .cons (fun (p660, ()) =>
  .group (sig := [[i32]]) (fun (_J760, ()) => .cons (fun (p760, ()) =>
  .group (sig := [[i32]]) (fun (_J860, ()) => .cons (fun (p860, ()) =>
  .jump J659 (.var p660, (.var p760, (.var p860, ()))) ) .nil) fun (J860, ()) =>
  evSubstElseIfExpr ld658 ld225 ld232 J860 ) .nil) fun (J760, ()) =>
  evSubstElseIfExpr ld654 ld225 ld232 J760 ) .nil) fun (J660, ()) =>
  evSubstElseIfExpr ld650 ld225 ld232 J660 ) ) (
  .jump J644 (.var ld8, (.var p116_0, (.var p233_0, (.imm false, (.imm false, (.imm false, ()))))))
  ) ) (
  .jump J644 (.var ld8, (.var p116_0, (.var p233_0, (.imm false, (.imm false, (.imm false, ()))))))
  )

/-! ## 2. Pure ITE Semantic & Normalization Lemmas -/

public theorem t2_eq1_of_sgt0 {v : BitVec 8}
    (hdom : v = 0#8 ∨ v = 1#8 ∨ v = 0xFF#8)
    (hsgt : (0#32 : BitVec 32).slt (v.signExtend 32) = true) : v = 1#8 := by
  rcases hdom with hd | hd | hd <;> rw [hd] at hsgt ⊢ <;>
    first | rfl | exact absurd hsgt (by decide)

public theorem t2_eqff_of_slt0 {v : BitVec 8}
    (hdom : v = 0#8 ∨ v = 1#8 ∨ v = 0xFF#8)
    (hslt : (v.signExtend 32).slt 0#32 = true) : v = 0xFF#8 := by
  rcases hdom with hd | hd | hd <;> rw [hd] at hslt ⊢ <;>
    first | rfl | exact absurd hslt (by decide)

public theorem t2_ne0_of_sext {v : BitVec 8}
    (_hdom : v = 0#8 ∨ v = 1#8 ∨ v = 0xFF#8)
    (hne : (v.signExtend 32) ≠ 0#32) : v ≠ 0#8 := fun hz => by
  rw [hz] at hne; exact hne rfl

private theorem t2_eq0_of_sext {v : BitVec 8}
    (hdom : v = 0#8 ∨ v = 1#8 ∨ v = 0xFF#8)
    (hz : v.signExtend 32 = 0#32) : v = 0#8 := by
  rcases hdom with hd | hd | hd <;> rw [hd] at hz ⊢ <;> first | rfl | exact absurd hz (by decide)

public theorem t2_ne0_not_sgt0_eqff {v : BitVec 8}
    (hdom : v = 0#8 ∨ v = 1#8 ∨ v = 0xFF#8) (hne : v ≠ 0#8)
    (hnsgt : ¬ (0#32 : BitVec 32).slt (v.signExtend 32) = true) : v = 0xFF#8 := by
  rcases hdom with hd | hd | hd
  · exact absurd hd hne
  · exfalso; apply hnsgt; rw [hd]; decide
  · exact hd

public theorem t2_ite_8cases_ok {F : CNF Nat} {vals : List (BitVec 8)} {cv : Nat}
    (hw_dom : ∀ l < 2 * cv,
      vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 0xFF#8)
    (heval_1 : ∀ l < 2 * cv, vals[l]?.getD 0#8 = 1#8 → ∀ α, F.Sat α → evalLitVal α l = true)
    (heval_ff : ∀ l < 2 * cv, vals[l]?.getD 0#8 = 0xFF#8 → ∀ α, F.Sat α → evalLitVal α l = false)
    {lhs c t e : BitVec 32} (ht : t.toNat < 2 * cv) (he : e.toNat < 2 * cv)
    (hite : ∀ α, F.Sat α → evalLitVal α lhs.toNat =
      if evalLitVal α c.toNat then evalLitVal α t.toNat else evalLitVal α e.toNat) :
    ((0#32 : BitVec 32).slt ((vals[t.toNat]?.getD 0#8).signExtend 32) = true → ∀ α, F.Sat α →
      evalLitVal α (lhs ^^^ 1#32).toNat =
        (evalLitVal α (c ^^^ 1#32).toNat && evalLitVal α (e ^^^ 1#32).toNat)) ∧
    (((vals[t.toNat]?.getD 0#8).signExtend 32).slt 0#32 = true → ∀ α, F.Sat α →
      evalLitVal α lhs.toNat = (evalLitVal α (c ^^^ 1#32).toNat && evalLitVal α e.toNat)) ∧
    ((0#32 : BitVec 32).slt ((vals[e.toNat]?.getD 0#8).signExtend 32) = true → ∀ α, F.Sat α →
      evalLitVal α (lhs ^^^ 1#32).toNat =
        (evalLitVal α c.toNat && evalLitVal α (t ^^^ 1#32).toNat)) ∧
    (((vals[e.toNat]?.getD 0#8).signExtend 32).slt 0#32 = true → ∀ α, F.Sat α →
      evalLitVal α lhs.toNat = (evalLitVal α c.toNat && evalLitVal α t.toNat)) ∧
    (c = t → ∀ α, F.Sat α → evalLitVal α (lhs ^^^ 1#32).toNat =
      (evalLitVal α (c ^^^ 1#32).toNat && evalLitVal α (e ^^^ 1#32).toNat)) ∧
    (c = t ^^^ 1#32 → ∀ α, F.Sat α →
      evalLitVal α lhs.toNat = (evalLitVal α (c ^^^ 1#32).toNat && evalLitVal α e.toNat)) ∧
    (c = e ^^^ 1#32 → ∀ α, F.Sat α → evalLitVal α (lhs ^^^ 1#32).toNat =
      (evalLitVal α c.toNat && evalLitVal α (t ^^^ 1#32).toNat)) ∧
    (c = e → ∀ α, F.Sat α →
      evalLitVal α lhs.toNat = (evalLitVal α c.toNat && evalLitVal α t.toNat)) := by
  refine ⟨fun h1 α hα => ?_, fun h2 α hα => ?_, fun h3 α hα => ?_, fun h4 α hα => ?_,
    fun h5 α hα => ?_, fun h6 α hα => ?_, fun h7 α hα => ?_, fun h8 α hα => ?_⟩
  · have ht1 := heval_1 t.toNat ht (t2_eq1_of_sgt0 (hw_dom t.toNat ht) h1) α hα
    rw [cg_bv32_xor1_eq_litNeg, cg_bv32_xor1_eq_litNeg, cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg,
      evalLitVal_litNeg, evalLitVal_litNeg, hite α hα, ht1]
    cases evalLitVal α c.toNat <;> cases evalLitVal α e.toNat <;> rfl
  · have htv := heval_ff t.toNat ht (t2_eqff_of_slt0 (hw_dom t.toNat ht) h2) α hα
    rw [cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg, hite α hα, htv]
    cases evalLitVal α c.toNat <;> cases evalLitVal α e.toNat <;> rfl
  · have he1 := heval_1 e.toNat he (t2_eq1_of_sgt0 (hw_dom e.toNat he) h3) α hα
    rw [cg_bv32_xor1_eq_litNeg, cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg, evalLitVal_litNeg,
      hite α hα, he1]
    cases evalLitVal α c.toNat <;> cases evalLitVal α t.toNat <;> rfl
  · have hev := heval_ff e.toNat he (t2_eqff_of_slt0 (hw_dom e.toNat he) h4) α hα
    rw [hite α hα, hev]
    cases evalLitVal α c.toNat <;> cases evalLitVal α t.toNat <;> rfl
  · rw [cg_bv32_xor1_eq_litNeg, cg_bv32_xor1_eq_litNeg, cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg,
      evalLitVal_litNeg, evalLitVal_litNeg, hite α hα, ← h5]
    cases evalLitVal α c.toNat <;> cases evalLitVal α e.toNat <;> rfl
  · rw [cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg, hite α hα]
    have hct : evalLitVal α t.toNat = !(evalLitVal α c.toNat) := by
      have : t = c ^^^ 1#32 := by rw [h6, BitVec.xor_assoc]; simp
      rw [this, cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg]
    rw [hct]; cases evalLitVal α c.toNat <;> cases evalLitVal α e.toNat <;> rfl
  · rw [cg_bv32_xor1_eq_litNeg, cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg, evalLitVal_litNeg,
      hite α hα]
    have hce : evalLitVal α e.toNat = !(evalLitVal α c.toNat) := by
      have : e = c ^^^ 1#32 := by rw [h7, BitVec.xor_assoc]; simp
      rw [this, cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg]
    rw [hce]; cases evalLitVal α c.toNat <;> cases evalLitVal α t.toNat <;> rfl
  · rw [hite α hα, ← h8]; cases evalLitVal α c.toNat <;> cases evalLitVal α t.toNat <;> rfl

public theorem t2_ite_xor_eval (lhs c t e : BitVec 32) (hte : t = e ^^^ 1#32)
    (F : CNF Nat)
    (hite : ∀ α, F.Sat α → evalLitVal α lhs.toNat =
      if evalLitVal α c.toNat then evalLitVal α t.toNat else evalLitVal α e.toNat) :
    ((1#32 ^^^ c ^^^ t) &&& 1#32 = 0#32 ∨ (1#32 ^^^ c ^^^ t) &&& 1#32 = 1#32) ∧
    ∀ α, F.Sat α →
      evalLitVal α (lhs ^^^ ((1#32 ^^^ c ^^^ t) &&& 1#32)).toNat =
        (evalLitVal α (c &&& ~~~1#32).toNat != evalLitVal α (t &&& ~~~1#32).toNat) := by
  refine ⟨ev_bv32_and1_eq01 _, fun α hα => ?_⟩
  have he_eval : evalLitVal α e.toNat = !(evalLitVal α t.toNat) := by
    have : e = t ^^^ 1#32 := by rw [hte, BitVec.xor_assoc]; simp
    rw [this, cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg]
  have h1 : evalLitVal α lhs.toNat = !(evalLitVal α c.toNat != evalLitVal α t.toNat) := by
    rw [hite α hα, he_eval]
    cases evalLitVal α c.toNat <;> cases evalLitVal α t.toNat <;> rfl
  have hbit : ((1#32 ^^^ c ^^^ t) &&& 1#32 = 1#32) ↔
      ((c &&& 1#32 = 1#32) = (t &&& 1#32 = 1#32)) := by
    have hdist : ∀ a b : BitVec 32, (a ^^^ b) &&& 1#32 = (a &&& 1#32) ^^^ (b &&& 1#32) := by
      intro a b; apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro i
      rw [BitVec.toNat_and, BitVec.toNat_xor, BitVec.toNat_xor, BitVec.toNat_and,
        BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl]
      simp only [Nat.testBit_and, Nat.testBit_xor]
      cases (1 : Nat).testBit i <;> cases a.toNat.testBit i <;> cases b.toNat.testBit i <;> rfl
    rcases ev_bv32_and1_eq01 c with hc0 | hc1 <;> rcases ev_bv32_and1_eq01 t with ht0 | ht1
    · have hxor : (1#32 ^^^ c ^^^ t) &&& 1#32 = 1#32 := by
        rw [hdist, hdist, hc0, ht0]; decide
      simp [hxor, hc0, ht0]
    · have hxor : (1#32 ^^^ c ^^^ t) &&& 1#32 = 0#32 := by
        rw [hdist, hdist, hc0, ht1]; decide
      simp [hxor, hc0, ht1]
    · have hxor : (1#32 ^^^ c ^^^ t) &&& 1#32 = 0#32 := by
        rw [hdist, hdist, hc1, ht0]; decide
      simp [hxor, hc1, ht0]
    · have hxor : (1#32 ^^^ c ^^^ t) &&& 1#32 = 1#32 := by
        rw [hdist, hdist, hc1, ht1]; decide
      simp [hxor, hc1, ht1]
  have hlhs_f : evalLitVal α (lhs ^^^ ((1#32 ^^^ c ^^^ t) &&& 1#32)).toNat =
      (evalLitVal α lhs.toNat != decide ((1#32 ^^^ c ^^^ t) &&& 1#32 = 1#32)) := by
    rcases ev_bv32_and1_eq01 (1#32 ^^^ c ^^^ t) with h0 | h1'
    · simp [h0]
    · rw [h1', cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg]; simp
  rw [hlhs_f, h1, ev_xor_bit0_eval, ev_xor_bit0_eval]
  have hd : decide ((1#32 ^^^ c ^^^ t) &&& 1#32 = 1#32) =
      !(decide (c &&& 1#32 = 1#32) != decide (t &&& 1#32 = 1#32)) := by
    cases hdc : decide (c &&& 1#32 = 1#32) <;> cases hdt : decide (t &&& 1#32 = 1#32) <;>
      simp_all
  rw [hd]
  cases evalLitVal α c.toNat <;> cases evalLitVal α t.toNat <;>
    cases decide (c &&& 1#32 = 1#32) <;> cases decide (t &&& 1#32 = 1#32) <;> rfl

public theorem t2_bv32_and_not1_lt {x : BitVec 32} {n : Nat} (hx : x.toNat < n) :
    (x &&& ~~~1#32).toNat < n := by
  rw [cg_bv32_and_not1_toNat]; omega

private theorem t2_and2_unit_neg_of_eq {F : CNF Nat} {lhs a0 a1 : BitVec 32}
    (hand : ∀ α, F.Sat α →
      evalLitVal α lhs.toNat = (evalLitVal α a0.toNat && evalLitVal α a1.toNat))
    (hcase : a0 = a1 ^^^ 1#32 ∨ a0 = lhs ^^^ 1#32 ∨ a1 = lhs ^^^ 1#32) :
    F.EntailsClause (cnfClause [(lhs ^^^ 1#32).toNat]) := by
  refine ev_entails_of_eval fun α hα => ?_
  rw [cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg]
  have h1 := hand α hα
  rcases hcase with rfl | rfl | rfl
  · rw [cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg] at h1
    cases h : evalLitVal α a1.toNat <;> simp [h] at h1 <;> (rw [h1]; rfl)
  · rw [cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg] at h1
    cases hl : evalLitVal α lhs.toNat
    · rfl
    · simp [hl] at h1
  · rw [cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg] at h1
    cases hl : evalLitVal α lhs.toNat
    · rfl
    · cases ha : evalLitVal α a0.toNat <;> simp [hl, ha] at h1

public theorem t2_take_two {α : Type} (xs : List α) (h0 : 0 < xs.length) (h1 : 1 < xs.length) :
    xs.take 2 = [xs[0]'h0, xs[1]'h1] := by
  rcases xs with _ | ⟨a, _ | ⟨b, cs⟩⟩
  · cases h0
  · simp at h1
  · rfl

private theorem t2_and2GateDef_of_eval {F : CNF Nat} {g x0 x1 : Nat}
    (hev : ∀ α, F.Sat α → evalLitVal α g = (evalLitVal α x0 && evalLitVal α x1)) :
    AndGateDef F g [x0, x1] := by
  refine ⟨cg_entails_of_eval_mem fun α hα => ?_, fun x hx => ?_⟩
  · have h := hev α hα
    cases h0 : evalLitVal α x0 <;> cases h1 : evalLitVal α x1 <;> rw [h0, h1] at h
    · exact ⟨litNeg x0, by simp, by simp [evalLitVal_litNeg, h0]⟩
    · exact ⟨litNeg x0, by simp, by simp [evalLitVal_litNeg, h0]⟩
    · exact ⟨litNeg x1, by simp, by simp [evalLitVal_litNeg, h1]⟩
    · exact ⟨g, by simp, h⟩
  · refine cg_entails_of_eval_mem fun α hα => ?_
    have h := hev α hα
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    have hcases : ∀ a b : Nat, evalLitVal α g = (evalLitVal α a && evalLitVal α b) →
        evalLitVal α a = true ∨ evalLitVal α g = false := by
      intro a b hab
      cases hg : evalLitVal α g
      · exact Or.inr rfl
      · cases ha : evalLitVal α a <;> cases hb : evalLitVal α b <;> rw [hg, ha, hb] at hab
        · cases hab
        · cases hab
        · cases hab
        · exact Or.inl rfl
    rcases hx with rfl | rfl
    · rcases hcases x x1 h with hx1 | hgf
      · exact ⟨x, by simp, hx1⟩
      · exact ⟨litNeg g, by simp, by rw [evalLitVal_litNeg, hgf]; rfl⟩
    · have h' : evalLitVal α g = (evalLitVal α x && evalLitVal α x0) :=
        (h.trans (Bool.and_comm ..))
      rcases hcases x x0 h' with hx1 | hgf
      · exact ⟨x, by simp, hx1⟩
      · exact ⟨litNeg g, by simp, by rw [evalLitVal_litNeg, hgf]; rfl⟩

public theorem t2_and2_entails_bin {F_cur : List (List Nat)} {lhs' a0 a1 b : BitVec 32}
    (hand : ∀ α, (cnfOfClauses F_cur).Sat α →
      evalLitVal α lhs'.toNat = (evalLitVal α a0.toNat && evalLitVal α a1.toNat))
    (hb : b = a0 ∨ b = a1) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [(lhs' ^^^ 1#32).toNat, b.toNat]) := by
  refine cg_entails_of_eval_mem fun α hα => ?_
  have h := hand α hα
  cases hl : evalLitVal α lhs'.toNat
  · exact ⟨(lhs' ^^^ 1#32).toNat, List.mem_cons_self .., by
      rw [cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg, hl]; rfl⟩
  · cases h0 : evalLitVal α a0.toNat <;> cases h1 : evalLitVal α a1.toNat <;>
      rw [hl, h0, h1] at h
    · cases h
    · cases h
    · cases h
    · rcases hb with rfl | rfl
      · exact ⟨b.toNat, by simp, h0⟩
      · exact ⟨b.toNat, by simp, h1⟩

/-! ## 3. V2 5-Word Scratch Rewrite & Heap Helpers -/

private theorem t2_scr_set5_drop_take {scr : List (BitVec 32)} {gn : Nat}
    {v0 v1 v2 v3 v4 : BitVec 32} (hlen : gn + 5 ≤ scr.length) :
    ((((((scr.set gn v0).set (gn + 1) v1).set (gn + 2) v2).set (gn + 3) v3).set
      (gn + 4) v4).drop (gn + 2)).take 2 = [v2, v3] := by
  let scr' := ((((scr.set gn v0).set (gn + 1) v1).set (gn + 2) v2).set (gn + 3) v3).set (gn + 4) v4
  have hl' : scr'.length = scr.length := by simp [scr']
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro k hk1 _
    rw [List.length_take, List.length_drop, hl'] at hk1
    rw [List.getElem_take, List.getElem_drop]
    rcases k with _ | _ | _
    · change scr'[gn + 2]'(by omega) = _
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
        List.getElem_set_self (by simp; omega)]; rfl
    · change scr'[gn + 3]'(by omega) = _
      rw [List.getElem_set_ne (by omega), List.getElem_set_self (by simp; omega)]; rfl
    · omega

public theorem t2_congGateAt_bin {maxA : Nat} {F_cur : List (List Nat)} {cv0 g_len g_n : Nat}
    {scr : List (BitVec 32)} {lhs' mword' m0v m1v : BitVec 32}
    (hlen : g_n + 5 ≤ scr.length) (hbd5 : g_n + 5 ≤ g_len)
    (hcv_lt : cv0 < 2 * 2 ^ 28) (h2_cv : 2 ≤ cv0) (h2_max : 2 ≤ maxA)
    (hlhs : lhs'.toNat < 2 * cv0) (hm0v : m0v.toNat < 2 * cv0) (hm1v : m1v.toNat < 2 * cv0)
    (htag01 : (mword' >>> 28).toNat = 0 ∨ (mword' >>> 28).toNat = 1)
    (har2 : congGateArity mword' = 2) (hstr3 : congGateStride mword' = 3)
    (hsem : ((mword' >>> 28).toNat = 0 ∧ AndGateDef (cnfOfClauses F_cur) lhs'.toNat
        [m0v.toNat, m1v.toNat]) ∨
      ((mword' >>> 28).toNat = 1 ∧ XorListGateDef (cnfOfClauses F_cur) lhs'.toNat
        [m0v.toNat, m1v.toNat])) :
    CongGateAt maxA F_cur cv0
      (((((scr.set g_n lhs').set (g_n + 1) mword').set (g_n + 2) m0v).set (g_n + 3) m1v).set
        (g_n + 4) 0xFFFFFFFF#32) g_len g_n := by
  let scr' := ((((scr.set g_n lhs').set (g_n + 1) mword').set (g_n + 2) m0v).set
    (g_n + 3) m1v).set (g_n + 4) 0xFFFFFFFF#32
  have hget0 : scr'[g_n]? = some lhs' := by
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by omega)]
  have hget1 : scr'[g_n + 1]? = some mword' := by
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp; omega)]
  have hne0 : m0v ≠ 0xFFFFFFFF#32 := fun h => by subst h; simp at hm0v; omega
  have hne1 : m1v ≠ 0xFFFFFFFF#32 := fun h => by subst h; simp at hm1v; omega
  have hrhs : ∀ k < 2, ∃ r : BitVec 32,
      scr'[g_n + 2 + k]? = some r ∧ r ≠ 0xFFFFFFFF#32 ∧ r.toNat < 2 * cv0 := by
    intro k hk; rcases k with _ | _ | _
    · exact ⟨m0v, by
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_self (by simp; omega)], hne0, hm0v⟩
    · exact ⟨m1v, by
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp; omega)], hne1, hm1v⟩
    · omega
  refine ⟨lhs', mword', 2, hget0, hget1, hlhs, by rw [hstr3]; omega, by omega, by omega, by omega,
    by omega, fun _ => ⟨htag01, har2⟩, fun hlt => absurd hlt (by omega), hrhs,
    fun _ => ⟨by omega, ?_⟩⟩
  have hslice : (((scr'.drop (g_n + 2)).take 2).map BitVec.toNat) = [m0v.toNat, m1v.toNat] := by
    rw [t2_scr_set5_drop_take hlen]; rfl
  rw [hslice]
  rcases hsem with ⟨ht0, hand⟩ | ⟨ht1, hxor⟩
  · exact Or.inl ⟨Or.inl ⟨ht0, by omega, by omega⟩, hand⟩
  · exact Or.inr (Or.inl ⟨ht1, by omega, by omega, hxor⟩)

public theorem t2_congGateAt_ite {maxA : Nat} {F_cur : List (List Nat)} {cv0 g_len g_n : Nat}
    {scr : List (BitVec 32)} {lhs' mword c1 t2 e2 : BitVec 32}
    (hlen : g_n + 5 ≤ scr.length) (hbd5 : g_n + 5 ≤ g_len) (hcv_lt : cv0 < 2 * 2 ^ 28)
    (h3_cv : 3 ≤ cv0) (h3_max : 3 ≤ maxA)
    (hmw : scr[g_n + 1]? = some mword)
    (htag2 : (mword >>> 28).toNat = 2) (har3 : congGateArity mword = 3)
    (hstr3 : congGateStride mword = 3) (hno_col : (mword &&& 0x08000000#32) = 0#32)
    (hlhs : lhs'.toNat < 2 * cv0) (hc1 : c1.toNat < 2 * cv0)
    (ht2 : t2.toNat < 2 * cv0) (he2 : e2.toNat < 2 * cv0)
    (hite : IteGateDef (cnfOfClauses F_cur) lhs'.toNat c1.toNat t2.toNat e2.toNat) :
    CongGateAt maxA F_cur cv0
      ((((scr.set g_n lhs').set (g_n + 2) c1).set (g_n + 3) t2).set (g_n + 4) e2) g_len g_n := by
  let scr' := (((scr.set g_n lhs').set (g_n + 2) c1).set (g_n + 3) t2).set (g_n + 4) e2
  have hget0 : scr'[g_n]? = some lhs' := by
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
  have hget1 : scr'[g_n + 1]? = some mword := by
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact hmw
  have hget2 : scr'[g_n + 2]? = some c1 := by
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by simp; omega)]
  have hget3 : scr'[g_n + 3]? = some t2 := by
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp; omega)]
  have hget4 : scr'[g_n + 4]? = some e2 := List.getElem?_set_self (by simp; omega)
  have hnec : c1 ≠ 0xFFFFFFFF#32 := fun h => by subst h; simp at hc1; omega
  have hnet : t2 ≠ 0xFFFFFFFF#32 := fun h => by subst h; simp at ht2; omega
  have hnee : e2 ≠ 0xFFFFFFFF#32 := fun h => by subst h; simp at he2; omega
  have hrhs : ∀ k < 3, ∃ r : BitVec 32,
      scr'[g_n + 2 + k]? = some r ∧ r ≠ 0xFFFFFFFF#32 ∧ r.toNat < 2 * cv0 := by
    intro k hk; rcases k with _ | _ | _ | _
    · exact ⟨c1, hget2, hnec, hc1⟩
    · exact ⟨t2, hget3, hnet, ht2⟩
    · exact ⟨e2, hget4, hnee, he2⟩
    · omega
  refine ⟨lhs', mword, 3, hget0, hget1, hlhs, by rw [hstr3]; omega, by omega, by omega, by omega,
    by omega, fun hfl => absurd hno_col hfl,
    fun hlt => absurd hlt (by omega), hrhs, fun _ => ⟨by omega, Or.inr (Or.inr
      ⟨htag2, har3, rfl, by
        rw [hget2, hget3, hget4, Option.getD_some, Option.getD_some, Option.getD_some]
        exact hite⟩)⟩⟩

public theorem t2_gn5_le_cap {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hstr0 : congGateStride (scr0[g_n + 1]?.getD 0#32) = 3)
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 vs) :
    g_n + 5 ≤ g_len ∧ g_n + 5 ≤ h.scratch_cap.toNat := by
  have hgat := congGateSeqOk_at_of_inSeq hok.2.2.2.1 hok.2.2.2.2.1
  have hbd := congGateAt_end_le hgat
  rw [hok.2.2.2.2.2.1, hstr0] at hbd
  have hgl_ctrl : g_len ≤ ctrl_off := hok.2.2.2.2.2.2.2.1.2.2.2.1
  have hctrl_cap : ctrl_off < h.scratch_cap.toNat := hok.2.2.2.2.2.2.2.1.2.1
  exact ⟨hbd, by omega⟩

public theorem t2_evCoreOk_rewrite_5 {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {v0 v1 v2 v3 v4 : BitVec 32}
    (hstr0 : congGateStride (scr0[g_n + 1]?.getD 0#32) = 3)
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 vs)
    (hcap5 : g_n + 5 ≤ h.scratch_cap.toNat) (hstr_v1 : congGateStride v1 = 3)
    (har_v1 : congGateArity v1 ≤ 2)
    (hgate_v1 : CongGateAt maxA F_cur h.cur_vars.toNat
      (((((vs.scratch_buf.set g_n v0).set (g_n + 1) v1).set (g_n + 2) v2).set
        (g_n + 3) v3).set (g_n + 4) v4) g_len g_n) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0
      (vs.set .scratch_buf
        (((((vs.scratch_buf.set g_n v0).set (g_n + 1) v1).set (g_n + 2) v2).set
          (g_n + 3) v3).set (g_n + 4) v4)) := by
  let scr' := ((((vs.scratch_buf.set g_n v0).set (g_n + 1) v1).set (g_n + 2) v2).set
    (g_n + 3) v3).set (g_n + 4) v4
  have hlen : vs.scratch_buf.length = h.scratch_cap.toNat := hok.1.arr_lens .scratch_buf (by decide)
  have hlen' : scr'.length = h.scratch_cap.toNat := by simp [scr', hlen]
  have hfr : ∀ idx, (idx < g_n ∨ g_n + 2 + congGateStride (scr0[g_n + 1]?.getD 0#32) ≤ idx) →
      scr'[idx]? = vs.scratch_buf[idx]? := fun idx hdis => by
    rw [hstr0] at hdis
    rcases hdis with h | h <;>
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega)]
  have hget1 : scr'[g_n + 1]? = some v1 := by
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp [hlen]; omega)]
  have hstr' : congGateStride (scr'[g_n + 1]?.getD 0#32) =
      congGateStride (vs.scratch_buf[g_n + 1]?.getD 0#32) := by
    rw [hget1, Option.getD_some, hstr_v1, hok.2.2.2.2.2.1, hstr0]
  have har' : congGateArity (scr'[g_n + 1]?.getD 0#32) ≤
      congGateArity (scr0[g_n + 1]?.getD 0#32) := by
    have hgat := congGateSeqOk_at_of_inSeq hok.2.2.2.1 hok.2.2.2.2.1
    rcases hgat with ⟨_, mw, _, _, hmw, _, _, _, _, _, _, hcol, _, _, _⟩
    have hstr_mw : congGateStride mw = 3 := by
      have h := hok.2.2.2.2.2.1
      rw [hmw, Option.getD_some, hstr0] at h; exact h
    have har_ge2 : 2 ≤ congGateArity mw := by
      by_cases hfl : (mw &&& 0x08000000#32) ≠ 0#32
      · have := (hcol hfl).2; omega
      · unfold congGateStride at hstr_mw
        rw [ite_eq_right_of_eq_false _ _ (eq_false hfl)] at hstr_mw; omega
    have har_le := hok.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hmw, Option.getD_some] at har_le
    rw [hget1, Option.getD_some]; omega
  exact evCoreOk_rewrite_g hok hlen' hfr hstr' har' hgate_v1

public theorem t2_evCoreOk_rewrite_ite {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {v0 v2 v3 v4 : BitVec 32}
    (hstr0 : congGateStride (scr0[g_n + 1]?.getD 0#32) = 3)
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 vs)
    (hgate_ite : CongGateAt maxA F_cur h.cur_vars.toNat
      ((((vs.scratch_buf.set g_n v0).set (g_n + 2) v2).set (g_n + 3) v3).set (g_n + 4) v4)
        g_len g_n) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0
      (vs.set .scratch_buf
        ((((vs.scratch_buf.set g_n v0).set (g_n + 2) v2).set (g_n + 3) v3).set (g_n + 4) v4)) := by
  let scr' := (((vs.scratch_buf.set g_n v0).set (g_n + 2) v2).set (g_n + 3) v3).set (g_n + 4) v4
  have hlen : vs.scratch_buf.length = h.scratch_cap.toNat := hok.1.arr_lens .scratch_buf (by decide)
  have hlen' : scr'.length = h.scratch_cap.toNat := by simp [scr', hlen]
  have hfr : ∀ idx, (idx < g_n ∨ g_n + 2 + congGateStride (scr0[g_n + 1]?.getD 0#32) ≤ idx) →
      scr'[idx]? = vs.scratch_buf[idx]? := fun idx hdis => by
    rw [hstr0] at hdis
    rcases hdis with h | h <;>
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have hget1 : scr'[g_n + 1]? = vs.scratch_buf[g_n + 1]? := by
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  exact evCoreOk_rewrite_g hok hlen' hfr (by rw [hget1])
    (by rw [hget1]; exact hok.2.2.2.2.2.2.2.2.2.2.2.2.2) hgate_ite

public theorem t2_pack_tmp_scr {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {tmp' scr' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆
      array (t := i32) h.scratch_buf scr' ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.tmp_lits, .scratch_buf])) vs ⋆ R)) m) :
    EvHeap h hp ((vs.set .tmp_lits tmp').set .scratch_buf scr') R m := by
  let vs' := (vs.set .tmp_lits tmp').set .scratch_buf scr'
  have ht' : vs'.tmp_lits = tmp' :=
    ArrVals.get_set_ne (a := .scratch_buf) (b := .tmp_lits) (vs.set .tmp_lits tmp') (by decide) scr'
  have hs' : vs'.scratch_buf = scr' := rfl
  have hsub := ev_overlay_heap (sub := [.tmp_lits, .scratch_buf]) (by decide) (by decide)
    (rfl : h.CfgEq h) (vs' := vs') (by
      dsimp only [ArrSet.cons, ArrSet.nil, arrAtom]
      rw [Std.ExtHashMap.sep_emp]
      change (Eq (h.At hp) ⋆ (array (t := i32) h.tmp_lits vs'.tmp_lits ⋆
        array (t := i32) h.scratch_buf vs'.scratch_buf) ⋆
        (ArrSet h (congEvalGateArrs.filter (· ∉ [.tmp_lits, .scratch_buf])) vs ⋆ R)) m
      rw [ht', hs']
      framecalc using hm)
  have hov : cgOverlay [.tmp_lits, .scratch_buf] vs' vs = vs' := by
    apply ArrVals.ext; intro a
    by_cases hmem : a ∈ ([.tmp_lits, .scratch_buf] : List ArrayFieldTag)
    · exact cgOverlay_mem hmem
    · rw [cgOverlay_not_mem hmem]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hmem
      dsimp only [vs']
      rw [ArrVals.get_set_ne _ hmem.2 scr', ArrVals.get_set_ne _ hmem.1 tmp']
  rwa [hov] at hsub

/-! ## 4. Shared V2 ITE-Gate Postconditions -/

public abbrev T2Out (maxA : Nat) (F0 : CNF Nat) (F_cur : List (List Nat))
    (g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat) (scr0 scr_in : List (BitVec 32))
    (h0 : FullHdr) (vs0 : ArrVals) (hp : BitVec 64) (gtype : BitVec 32)
    (R : Mem 64 → Prop) :
    Tup Val [i32, i32, i32, .bool, .bool, .bool] → Mem 64 → Prop :=
  fun (lhs', htag', har', nh', _, ite_rw_and, ()) mj => ∃ hj vsj,
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 hj vs0 vsj ∧
    (nh' = true → EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype htag' har' lhs' vsj.tmp_lits) ∧
    (ite_rw_and = true → nh' = true ∧ htag' = 0#32 ∧ har' = 2#32) ∧
    EvHeap hj hp vsj R mj

public abbrev T2Mid (maxA : Nat) (F0 : CNF Nat) (F_cur : List (List Nat))
    (g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat) (scr0 scr_in : List (BitVec 32))
    (h0 : FullHdr) (vs0 : ArrVals) (hp : BitVec 64) (gtype : BitVec 32)
    (R : Mem 64 → Prop) :
    Tup Val [i32, i32, i32, .bool, .bool, .bool, i32, i32, i32] → Mem 64 → Prop :=
  fun (lhs', htag', har', nh', ch', ite_rw_and, _, _, _, ()) mj =>
    T2Out maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 vs0 hp gtype R
      (lhs', htag', har', nh', ch', ite_rw_and, ()) mj

public abbrev T2And2P (cv0 : Nat) (F_cur : List (List Nat)) (lhs : BitVec 32)
    (m0 : Mem 64) : Tup Val [i32, .bool, .bool, i32, i32] → Mem 64 → Prop :=
  fun x m' => m0 = m' ∧ (x.2.1 = false → x.1 = lhs) ∧ (x.2.1 = true →
    x.1.toNat < 2 * cv0 ∧ x.2.2.2.1.toNat < 2 * cv0 ∧ x.2.2.2.2.1.toNat < 2 * cv0 ∧
    ∀ α, (cnfOfClauses F_cur).Sat α → evalLitVal α x.1.toNat =
      (evalLitVal α x.2.2.2.1.toNat && evalLitVal α x.2.2.2.2.1.toNat))

/-! ## 5. ITE / AND2 Normalization WP (`ev_tag2_ite_norm_wp`, `ev_tag2_and2_norm_wp`) -/

private theorem ev_tag2_ite_norm_wp (Γ : Env)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hi0 : FullHdr} {vs0 vsi0 : ArrVals} {hp g : BitVec 64} {m0 : Mem 64}
    {arity gtype lhs lc lt le lhs' mword : BitVec 32}
    {J1380 : Cont [i32, i32, i32, .bool, .bool, .bool, i32, i32, i32]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_n : g.toNat = g_n) (hgtype : gtype = 2#32) (har3 : arity = 3#32)
    (hmw : vsi0.scratch_buf[g_n + 1]? = some mword)
    (htag2 : (mword >>> 28).toNat = 2) (hmw_ar3 : congGateArity mword = 3)
    (hmw_str3 : congGateStride mword = 3)
    (hstr0 : congGateStride (scr0[g_n + 1]?.getD 0#32) = 3)
    (har_cv : arity.toNat ≤ h0.cur_vars.toNat) (har_max : arity.toNat ≤ maxA)
    (hlhs_lt : lhs.toNat < 2 * h0.cur_vars.toNat)
    (hlc_lt : lc.toNat < 2 * h0.cur_vars.toNat)
    (hlt_lt : lt.toNat < 2 * h0.cur_vars.toNat)
    (hle_lt : le.toNat < 2 * h0.cur_vars.toNat)
    (hite : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α → evalLitVal α lhs.toNat =
      if evalLitVal α lc.toNat then evalLitVal α lt.toNat else evalLitVal α le.toNat)
    (hlhs'_eq : lhs' = lhs)
    (hok0 : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 hi0 vs0 vsi0)
    (hm0 : EvHeap hi0 hp vsi0 R m0)
    (hJ1380 : ∀ xs mj,
      T2Mid maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 vs0 hp gtype R
        xs mj → J1380 xs mj) :
    wp Γ Q X (evTag2IteNormExpr g (h0.scratch_buf) (h0.tmp_lits) arity gtype lc lt le lhs' J1380)
      m0 := by
  subst hg_n
  have hsc := hok0.1.core.caps.scratch_cap_lt
  have hmx := hok0.1.core.bounds.max_vars_lt
  unfold dimacsBound at hsc hmx
  have hcv_eq : hi0.cur_vars.toNat = h0.cur_vars.toNat := congrArg BitVec.toNat hok0.1.hdr.cur_vars
  have hcv_le : h0.cur_vars.toNat ≤ hi0.max_vars.toNat := hcv_eq ▸ hok0.1.core.bounds.cur_vars_le
  have htmpl0 : vsi0.tmp_lits.length = hi0.max_vars.toNat := hok0.1.arr_lens .tmp_lits (by decide)
  have hscr_len0 : vsi0.scratch_buf.length = hi0.scratch_cap.toNat :=
    hok0.1.arr_lens .scratch_buf (by decide)
  have htk0 : hi0.tmp_lits = h0.tmp_lits := congrArg FullHdrCfg.tmp_lits hok0.1.hdr.cfg
  have hsc0 : hi0.scratch_buf = h0.scratch_buf := congrArg FullHdrCfg.scratch_buf hok0.1.hdr.cfg
  change hi0.tmp_lits = h0.tmp_lits at htk0
  change hi0.scratch_buf = h0.scratch_buf at hsc0
  have har3n : arity.toNat = 3 := by rw [har3]; decide
  have h3_tmp : 3 ≤ vsi0.tmp_lits.length := by omega
  have h0_tmp : 0 < vsi0.tmp_lits.length := by omega
  have h1_tmp : 1 < vsi0.tmp_lits.length := by omega
  have h2_tmp : 2 < vsi0.tmp_lits.length := by omega
  have hcap5 := t2_gn5_le_cap hstr0 hok0
  unfold evTag2IteNormExpr
  refine wp_join_group (ts := [i32, i32, i32])
    (fun (c1, t1, e1, ()) m88 => m0 = m88 ∧ c1.toNat < 2 * h0.cur_vars.toNat ∧
      t1.toNat < 2 * h0.cur_vars.toNat ∧ e1.toNat < 2 * h0.cur_vars.toNat ∧
      ∀ α, (cnfOfClauses F_cur).Sat α → evalLitVal α lhs.toNat =
        if evalLitVal α c1.toNat then evalLitVal α t1.toNat else evalLitVal α e1.toNat)
    ?_ ?_
  · rintro _ ⟨c1, t1, e1, ⟨⟩⟩ m88 ⟨rfl, hc1_lt, ht1_lt, he1_lt, hite1⟩
    dsimp only [Blocks.get]
    refine wp_join_group (ts := [i32, i32, i32])
      (fun (lhs2, t2, e2, ()) m92 => m0 = m92 ∧ lhs2.toNat < 2 * h0.cur_vars.toNat ∧
        t2.toNat < 2 * h0.cur_vars.toNat ∧ e2.toNat < 2 * h0.cur_vars.toNat ∧
        ∀ α, (cnfOfClauses F_cur).Sat α → evalLitVal α lhs2.toNat =
          if evalLitVal α c1.toNat then evalLitVal α t2.toNat else evalLitVal α e2.toNat)
      ?_ ?_
    · rintro _ ⟨lhs2, t2, e2, ⟨⟩⟩ m92 ⟨rfl, hl2_lt, ht2_lt, he2_lt, hite2⟩
      dsimp only [Blocks.get]
      have hm_ts := ev_carve_heap (sub := [.tmp_lits, .scratch_buf]) (by decide) (by decide) hm0
      dsimp only [ArrSet.cons, ArrSet.nil, arrAtom] at hm_ts
      rw [Std.ExtHashMap.sep_emp, htk0, hsc0] at hm_ts
      have h0_sext : (BitVec.signExtend 64 (0#32 : BitVec 32)).toNat < vsi0.tmp_lits.length := by
        have : (BitVec.signExtend 64 (0#32 : BitVec 32)).toNat = 0 := by decide
        omega
      have h1_sext : (BitVec.signExtend 64 (1#32 : BitVec 32)).toNat < vsi0.tmp_lits.length := by
        have : (BitVec.signExtend 64 (1#32 : BitVec 32)).toNat = 1 := by decide
        omega
      have h2_sext : (BitVec.signExtend 64 (2#32 : BitVec 32)).toNat < vsi0.tmp_lits.length := by
        have : (BitVec.signExtend 64 (2#32 : BitVec 32)).toNat = 2 := by decide
        omega
      have hg0_lt : g.toNat < vsi0.scratch_buf.length := by omega
      have hg2_lt : (g + 2#64).toNat < vsi0.scratch_buf.length := by bv_alg
      have hg3_lt : (g + 3#64).toNat < vsi0.scratch_buf.length := by bv_alg
      have hg4_lt : (g + 4#64).toNat < vsi0.scratch_buf.length := by bv_alg
      sym =>
        fsteps_nogrp
        ftactic =>
          rename_i m_new _ _ _ hm_new
          rw [← htk0, ← hsc0] at hm_new
          let tmp' := ((vsi0.tmp_lits.set 0 c1).set 1 t2).set 2 e2
          let scr' := (((vsi0.scratch_buf.set g.toNat lhs2).set (g.toNat + 2) c1).set
            (g.toNat + 3) t2).set (g.toNat + 4) e2
          have hm_p : EvHeap hi0 hp ((vsi0.set .tmp_lits tmp').set .scratch_buf scr') R m_new :=
            t2_pack_tmp_scr (tmp' := tmp') (scr' := scr') (by
              simp only [tmp', scr'] at hm_new ⊢
              framecalc using hm_new)
          have htl' : tmp'.length = hi0.max_vars.toNat := by simp [tmp', htmpl0]
          have hok_t := evCoreOk_tmp hok0 htl'
          have hno_col : (mword &&& 0x08000000#32) = 0#32 := by
            have hgat0 := congGateSeqOk_at_of_inSeq hok0.2.2.2.1 hok0.2.2.2.2.1
            obtain ⟨_, m', _, _, hm', _, _, _, _, _, _, hcol', _, _, _⟩ := hgat0
            rcases Option.some.inj (hm'.symm.trans hmw) with rfl
            by_cases h : (m' &&& 0x08000000#32) = 0#32
            · exact h
            · exfalso; have := (hcol' h).1; omega
          have hgat' : CongGateAt maxA F_cur hi0.cur_vars.toNat scr' g_len g.toNat :=
            t2_congGateAt_ite (by rw [hscr_len0]; exact hcap5.2) hcap5.1 (by omega) (by omega)
              (by omega) hmw htag2 hmw_ar3 hmw_str3 hno_col (hcv_eq ▸ hl2_lt) (hcv_eq ▸ hc1_lt)
              (hcv_eq ▸ ht2_lt) (hcv_eq ▸ he2_lt) (iteGateDef_of_eval_eq hite2)
          have hok' := t2_evCoreOk_rewrite_ite hstr0 hok_t (by
            change CongGateAt maxA F_cur hi0.cur_vars.toNat scr' g_len g.toNat; exact hgat')
          have h0_s : tmp'[0]?.getD 0#32 = c1 := by simp [tmp', h0_tmp]
          have h1_s : tmp'[1]?.getD 0#32 = t2 := by simp [tmp', h1_tmp]
          have h2_s : tmp'[2]?.getD 0#32 = e2 := by simp [tmp', h2_tmp]
          have htmp'_lt : ∀ k < arity.toNat,
              (tmp'[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat := by
            intro k hk; rcases k with _ | _ | _ | _
            · rw [h0_s]; exact hc1_lt
            · rw [h1_s]; exact ht2_lt
            · rw [h2_s]; exact he2_lt
            · omega
          have hev' : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
              evalLitVal α lhs2.toNat =
                if evalLitVal α (tmp'[0]?.getD 0#32).toNat
                then evalLitVal α (tmp'[1]?.getD 0#32).toNat
                else evalLitVal α (tmp'[2]?.getD 0#32).toNat := fun α hα => by
            rw [h0_s, h1_s, h2_s]; exact hite2 α hα
          have htmp_self : ((vsi0.set .tmp_lits tmp').set .scratch_buf scr').tmp_lits = tmp' :=
            ArrVals.get_set_ne (a := .scratch_buf) (b := .tmp_lits) (vsi0.set .tmp_lits tmp')
              (by decide) scr'
          exact ⟨hi0, (vsi0.set .tmp_lits tmp').set .scratch_buf scr', hok',
            fun _ => ⟨hl2_lt, har_cv, har_max, by omega, by rw [htmp_self]; exact htmp'_lt,
              Or.inl rfl, fun h => absurd (hgtype.symm.trans h) (by decide),
              fun h => absurd (hgtype.symm.trans h) (by decide),
              fun _ => ⟨har3, by rw [htmp_self]; exact hev'⟩, Or.inr (Or.inr hgtype)⟩,
            fun h => absurd h (by decide), hm_p⟩
    · intro J1481 hJ1481; rw [hlhs'_eq]
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine ⟨rfl, ev_bv32_xor1_lt_cv hlhs_lt, ev_bv32_xor1_lt_cv ht1_lt,
              ev_bv32_xor1_lt_cv he1_lt, fun α hα => ?_⟩
            simp only [show (1 : BitVec 32) = 1#32 from rfl]
            rw [cg_bv32_xor1_eq_litNeg, cg_bv32_xor1_eq_litNeg, cg_bv32_xor1_eq_litNeg,
              evalLitVal_litNeg, evalLitVal_litNeg, evalLitVal_litNeg, hite1 α hα]
            cases evalLitVal α c1.toNat <;> rfl
        · ftactic => exact ⟨rfl, hlhs_lt, ht1_lt, he1_lt, hite1⟩
  · intro J1381 hJ1381
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine ⟨rfl, ev_bv32_xor1_lt_cv hlc_lt, hle_lt, hlt_lt, fun α hα => ?_⟩
          simp only [show (1 : BitVec 32) = 1#32 from rfl]
          rw [cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg, hite α hα]
          cases evalLitVal α lc.toNat <;> rfl
      · ftactic => exact ⟨rfl, hlc_lt, hlt_lt, hle_lt, hite⟩

public theorem ev_tag2_and2_norm_wp (Γ : Env)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    (hEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hi0 : FullHdr} {vs0 vsi0 : ArrVals} {hp g ctrl64 : BitVec 64} {m0 : Mem 64}
    {next_ep arity gtype lhs lc lt le lhs' a0 a1 mword : BitVec 32}
    {is_and2 is_from_eq : Bool} {J1179 : Cont [i32, i32, i32, .bool, .bool, .bool, i32, i32, i32]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_n : g.toNat = g_n) (hctrl : ctrl64.toNat = ctrl_off)
    (hmw : vsi0.scratch_buf[g_n + 1]? = some mword)
    (htag2 : (mword >>> 28).toNat = 2) (hmw_ar3 : congGateArity mword = 3)
    (hmw_str3 : congGateStride mword = 3)
    (hstr0 : congGateStride (scr0[g_n + 1]?.getD 0#32) = 3)
    (hgtype : gtype = 2#32) (har3 : arity = 3#32)
    (har_cv : arity.toNat ≤ h0.cur_vars.toNat) (har_max : arity.toNat ≤ maxA)
    (hlhs_lt : lhs.toNat < 2 * h0.cur_vars.toNat)
    (hlc_lt : lc.toNat < 2 * h0.cur_vars.toNat)
    (hlt_lt : lt.toNat < 2 * h0.cur_vars.toNat)
    (hle_lt : le.toNat < 2 * h0.cur_vars.toNat)
    (hite : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α → evalLitVal α lhs.toNat =
      if evalLitVal α lc.toNat then evalLitVal α lt.toNat else evalLitVal α le.toNat)
    (hlhs_f : is_and2 = false → lhs' = lhs)
    (hand2 : is_and2 = true → lhs'.toNat < 2 * h0.cur_vars.toNat ∧
      a0.toNat < 2 * h0.cur_vars.toNat ∧ a1.toNat < 2 * h0.cur_vars.toNat ∧
      ∀ α, (cnfOfClauses F_cur).Sat α →
        evalLitVal α lhs'.toNat = (evalLitVal α a0.toNat && evalLitVal α a1.toNat))
    (hok0 : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 hi0 vs0 vsi0)
    (hm0 : EvHeap hi0 hp vsi0 R m0)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ1179 : ∀ xs mj,
      T2Mid maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 vs0 hp gtype R
        xs mj → J1179 xs mj) :
    wp Γ Q X (evTag2And2NormExpr hp g ctrl64 (h0.scratch_buf) (h0.tmp_lits)
      next_ep arity gtype lc lt le lhs' a0 a1 is_and2 is_from_eq J1179) m0 := by
  subst hg_n hctrl
  have hsc := hok0.1.core.caps.scratch_cap_lt
  have hmx := hok0.1.core.bounds.max_vars_lt
  unfold dimacsBound at hsc hmx
  have hcv_eq : hi0.cur_vars.toNat = h0.cur_vars.toNat := congrArg BitVec.toNat hok0.1.hdr.cur_vars
  have hcv_le : h0.cur_vars.toNat ≤ hi0.max_vars.toNat := hcv_eq ▸ hok0.1.core.bounds.cur_vars_le
  have htmpl0 : vsi0.tmp_lits.length = hi0.max_vars.toNat := hok0.1.arr_lens .tmp_lits (by decide)
  have hscr_len0 : vsi0.scratch_buf.length = hi0.scratch_cap.toNat :=
    hok0.1.arr_lens .scratch_buf (by decide)
  have htk0 : hi0.tmp_lits = h0.tmp_lits := congrArg FullHdrCfg.tmp_lits hok0.1.hdr.cfg
  have hsc0 : hi0.scratch_buf = h0.scratch_buf := congrArg FullHdrCfg.scratch_buf hok0.1.hdr.cfg
  change hi0.tmp_lits = h0.tmp_lits at htk0
  change hi0.scratch_buf = h0.scratch_buf at hsc0
  have har3n : arity.toNat = 3 := by rw [har3]; decide
  have h3_tmp : 3 ≤ vsi0.tmp_lits.length := by omega
  have h0_tmp : 0 < vsi0.tmp_lits.length := by omega
  have h1_tmp : 1 < vsi0.tmp_lits.length := by omega
  unfold evTag2And2NormExpr
  refine wp_join_group
      (T2Mid maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q ht_off ht_sz scr0 scr_in
        h0 vs0 hp gtype R) ?_ ?_
  · rintro _ ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, ⟨⟩⟩ mj h
    dsimp only [Blocks.get]; exact hJ1179 (p0, p1, p2, p3, p4, p5, p6, p7, p8, ()) mj h
  · intro J1380 hJ1380
    sym =>
      fsteps_nogrp
      · ftactic =>
          obtain ⟨hlhs'_lt, ha0_lt, ha1_lt, hand_ev⟩ := hand2 hc
          let P_and : Tup Val [i32, i32, .bool, .bool, .bool] → Mem 64 → Prop :=
            fun (htag', har', nh', _, irw, ()) mj => ∃ hj vsj,
              EvCoreOk maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q ht_off ht_sz
                scr0 scr_in h0 hj vs0 vsj ∧
              (nh' = true →
                EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype htag' har' lhs' vsj.tmp_lits) ∧
              (irw = true → nh' = true ∧ htag' = 0#32 ∧ har' = 2#32) ∧
              EvHeap hj hp vsj R mj
          refine wp_join_group (ts := [i32, i32, .bool, .bool, .bool]) P_and
            (fun _ ⟨htag', har', nh', ch', irw, ⟨⟩⟩ mj h => by
              dsimp only [Blocks.get]
              exact hJ1380 (lhs', htag', har', nh', ch', irw, _, _, _, ()) mj h) ?_
          intro J1381 hJ1381
          sym =>
            fsteps_nogrp
            · ftactic =>
                have heq_a : a0 = a1 := hc
                have heqv : LitEquiv (cnfOfClauses F_cur) lhs'.toNat a0.toNat :=
                  ev_litEquiv_of_eval fun α hα => by
                    rw [hand_ev α hα, heq_a]; cases evalLitVal α a1.toNat <;> rfl
                refine ev_equiv_wp Γ hEquiv rfl hok0 hlhs'_lt ha0_lt heqv hm0 hQ2
                  fun ch' h' vs' m' _ _ hok' hm' => ?_
                sym => fsteps_nogrp; ftactic => exact ⟨h', vs', hok',
                  (fun h => False.elim (Bool.noConfusion h)),
                  (fun h => False.elim (Bool.noConfusion h)), hm'⟩
            · ftactic =>
                refine wp_join_group (ts := [i32, i32, .bool, .bool, .bool]) P_and
                  (fun _ ⟨htag', har', nh', ch', irw, ⟨⟩⟩ mj h => by
                    dsimp only [Blocks.get]; exact hJ1381 (htag', har', nh', ch', irw, ()) mj h) ?_
                intro J1383 hJ1383
                refine wp_join_group (ts := []) (fun () m91 => m0 = m91 ∧
                    (a0 = a1 ^^^ 1#32 ∨ a0 = lhs' ^^^ 1#32 ∨ a1 = lhs' ^^^ 1#32)) ?_ ?_
                · rintro _ ⟨⟩ m91 ⟨rfl, hcase⟩
                  have hent := t2_and2_unit_neg_of_eq hand_ev hcase
                  dsimp only [Blocks.get]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine ev_unit_wp Γ hUnit hok0 (ev_bv32_xor1_lt_cv hlhs'_lt) hent hm0
                        hQ2 fun ch' h' vs' m' _ _ hok' hm' => ?_
                      sym => fsteps_nogrp; ftactic => exact ⟨h', vs', hok',
                        (fun h => False.elim (Bool.noConfusion h)),
                        (fun h => False.elim (Bool.noConfusion h)), hm'⟩
                · intro J1384 hJ1384
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact ⟨rfl, Or.inl hc⟩
                    · ftactic => exact ⟨rfl, Or.inr (Or.inl hc)⟩
                    · ftactic => exact ⟨rfl, Or.inr (Or.inr hc)⟩
                    · ftactic =>
                        refine wp_join_group (ts := [i32])
                            (fun (m0v, ()) mj => m0 = mj ∧
                              (m0v = a0 ∧ a0.toNat < a1.toNat ∨
                               m0v = a1 ∧ a1.toNat ≤ a0.toNat)) ?_ ?_
                        · rintro _ ⟨m0v, ⟨⟩⟩ mj ⟨rfl, hm0v⟩
                          have h0_sext : (BitVec.signExtend 64
                              (0#32 : BitVec 32)).toNat < vsi0.tmp_lits.length := by
                            have : (BitVec.signExtend 64 (0#32 : BitVec 32)).toNat = 0 := by decide
                            omega
                          have hm_ts := ev_carve_heap (sub := [.tmp_lits, .scratch_buf])
                            (by decide) (by decide) hm0
                          dsimp only [ArrSet.cons, ArrSet.nil, arrAtom] at hm_ts
                          rw [Std.ExtHashMap.sep_emp, htk0, hsc0] at hm_ts
                          dsimp only [Blocks.get]
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              rename_i m_new hm_new
                              refine wp_join_group (ts := [i32]) (fun (m1v, ()) mk =>
                                  (m0v = a0 ∧ m1v = a1 ∨ m0v = a1 ∧ m1v = a0) ∧
                                  (Eq (hi0.At hp) ⋆
                                    array (t := i32) h0.tmp_lits (vsi0.tmp_lits.set 0 m0v) ⋆
                                    array (t := i32) h0.scratch_buf vsi0.scratch_buf ⋆
                                    (ArrSet hi0 (congEvalGateArrs.filter
                                      (· ∉ [.tmp_lits, .scratch_buf])) vsi0 ⋆ R)) mk) ?_ ?_
                              · rintro _ ⟨m1v, ⟨⟩⟩ mk ⟨hpair, hmk⟩
                                have hm0v_lt : m0v.toNat < 2 * h0.cur_vars.toNat := by
                                  rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
                                have hm1v_lt : m1v.toNat < 2 * h0.cur_vars.toNat := by
                                  rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
                                let tmp' := (vsi0.tmp_lits.set 0 m0v).set 1 m1v
                                have htl' : tmp'.length = hi0.max_vars.toNat := by
                                  simp [tmp', htmpl0]
                                have hcap5 := t2_gn5_le_cap hstr0 hok0
                                have hg0_lt : g.toNat < vsi0.scratch_buf.length := by omega
                                have hg1_lt : (g + 1#64).toNat < vsi0.scratch_buf.length := by
                                  bv_alg
                                have hg2_lt : (g + 2#64).toNat < vsi0.scratch_buf.length := by
                                  bv_alg
                                have hg3_lt : (g + 3#64).toNat < vsi0.scratch_buf.length := by
                                  bv_alg
                                have hg4_lt : (g + 4#64).toNat < vsi0.scratch_buf.length := by
                                  bv_alg
                                have h0_sext' : (BitVec.signExtend 64
                                    (0#32 : BitVec 32)).toNat < tmp'.length := by
                                  have : (BitVec.signExtend 64 (0#32 : BitVec 32)).toNat = 0 := by
                                    decide
                                  omega
                                have h1_sext : (BitVec.signExtend 64
                                    (1#32 : BitVec 32)).toNat < tmp'.length := by
                                  have : (BitVec.signExtend 64 (1#32 : BitVec 32)).toNat = 1 := by
                                    decide
                                  omega
                                have h0_s : tmp'[0]?.getD 0#32 = m0v := by simp [tmp', h0_tmp]
                                have h1_s : tmp'[1]?.getD 0#32 = m1v := by simp [tmp', h1_tmp]
                                have htmp'_lt : ∀ k < 2,
                                    (tmp'[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat := by
                                  intro k hk; rcases k with _ | _ | _
                                  · rw [h0_s]; exact hm0v_lt
                                  · rw [h1_s]; exact hm1v_lt
                                  · omega
                                have hev_m : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
                                    evalLitVal α lhs'.toNat =
                                      (evalLitVal α m0v.toNat && evalLitVal α m1v.toNat) :=
                                  fun α hα => by
                                    rw [hand_ev α hα]
                                    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                                    · rfl
                                    · exact Bool.and_comm ..
                                have hev' : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
                                    evalLitVal α lhs'.toNat =
                                      (List.range 2).all fun k =>
                                        evalLitVal α (tmp'[k]?.getD 0#32).toNat := fun α hα => by
                                  rw [List.range_succ, List.all_append, List.range_one,
                                    List.all_cons, List.all_nil, List.all_cons, List.all_nil,
                                    Bool.and_true, Bool.and_true, h0_s, h1_s, hev_m α hα]
                                dsimp only [Blocks.get]
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    rename_i _m4 pk5 _ _ _ _m3 pk4 _ _ _ _m2 pk3 _ _ _ _m1 pk2 _ _ _
                                      _m0 pk1 _ _ _ m_new2 pk0 _ _ hm_new2
                                    subst pk5 pk4 pk3 pk2 pk1 pk0
                                    rw [← htk0, ← hsc0] at hm_new2
                                    let scr' :=
                                      ((((vsi0.scratch_buf.set g.toNat lhs').set
                                        (g.toNat + 1) (0x08000000#32 ||| 2#32)).set
                                        (g.toNat + 2) m0v).set (g.toNat + 3) m1v).set
                                        (g.toNat + 4) 0xFFFFFFFF#32
                                    have h0_tl : 0 < tmp'.length := by omega
                                    have h1_tl : 1 < tmp'.length := by omega
                                    have ht_get0 : tmp'[0]'h0_tl = m0v := by simp [tmp']
                                    have ht_get1 : tmp'[1]'h1_tl = m1v := by simp [tmp']
                                    have hm_pk : EvHeap hi0 hp
                                        ((vsi0.set .tmp_lits tmp').set .scratch_buf scr') R
                                        m_new2 :=
                                      t2_pack_tmp_scr (tmp' := tmp') (scr' := scr') (by
                                        simp only [tmp', scr',
                                          show (0x08000000#32 ||| 2#32) = 134217730#32 from rfl]
                                          at hm_new2 ht_get0 ht_get1 ⊢
                                        rw [ht_get0, ht_get1] at hm_new2
                                        framecalc using hm_new2)
                                    have hok_t := evCoreOk_tmp hok0 htl'
                                    have hgat' : CongGateAt maxA F_cur hi0.cur_vars.toNat scr'
                                        g_len g.toNat :=
                                      t2_congGateAt_bin (by rw [hscr_len0]; exact hcap5.2) hcap5.1
                                        (by omega) (by omega) (by omega) (hcv_eq ▸ hlhs'_lt)
                                        (hcv_eq ▸ hm0v_lt) (hcv_eq ▸ hm1v_lt)
                                        (Or.inl (by decide)) (by decide) (by decide)
                                        (Or.inl ⟨by decide, t2_and2GateDef_of_eval hev_m⟩)
                                    have hok_scr := t2_evCoreOk_rewrite_5 hstr0 hok_t hcap5.2
                                      (by decide) (by decide) hgat'
                                    have htmp_fin : ((vsi0.set .tmp_lits tmp').set
                                        .scratch_buf scr').tmp_lits = tmp' :=
                                      ArrVals.get_set_ne (a := .scratch_buf) (b := .tmp_lits)
                                        (vsi0.set .tmp_lits tmp') (by decide) scr'
                                    exact ⟨hi0, (vsi0.set .tmp_lits tmp').set .scratch_buf scr',
                                      hok_scr, fun _ => by
                                        rw [htmp_fin]
                                        exact ⟨hlhs'_lt,
                                          by rw [show (2 : BitVec 32).toNat = 2 from rfl]; omega,
                                          by rw [show (2 : BitVec 32).toNat = 2 from rfl]; omega,
                                          by decide, htmp'_lt, Or.inr (Or.inl rfl),
                                          fun _ => hev', fun h => absurd h (by decide),
                                          fun h => absurd h (by decide), Or.inl rfl⟩,
                                      fun _ => ⟨rfl, rfl, rfl⟩, hm_pk⟩
                              · intro J1497 hJ1497
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      refine ⟨Or.inl ⟨(hm0v.resolve_right
                                        fun h => by omega).1, rfl⟩, ?_⟩
                                      framecalc using hm_new
                                  · ftactic =>
                                      refine ⟨Or.inr ⟨(hm0v.resolve_left
                                        fun h => by omega).1, rfl⟩, ?_⟩
                                      framecalc using hm_new
                        · intro J1394 hJ1394
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact ⟨rfl, Or.inl ⟨rfl, hc⟩⟩
                            · ftactic => exact ⟨rfl, Or.inr ⟨rfl, by omega⟩⟩
      · ftactic =>
          exact ev_tag2_ite_norm_wp Γ rfl hgtype har3 hmw htag2 hmw_ar3 hmw_str3 hstr0 har_cv
            har_max hlhs_lt hlc_lt hlt_lt hle_lt hite (hlhs_f hc) hok0 hm0 hJ1380

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
