/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.MatchHelpers

/-!
# Congruence Gate Re-Evaluation Shared AST & Pure Helpers (`Proofs.Congruence.EvalGateAst`)

Transparent AST sub-expressions and pure BitVec/List/Gate semantic lemmas shared across
`EvalGateHelpers`, `EvalGateHash`, `EvalGateTag0`, `EvalGateTag1`, `EvalGateTag2`, and
`kissat_congruence_eval_gate`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence

/-! ## 1. Transparent AST Sub-Expressions (`evUnitExpr`..`evTag1Expr`) -/

public abbrev evL2 {V : Ty → Type} {L : List Ty → Type} {a b r : Ty}
    (c : OpCode [a, b] [r]) (x : Arg V a) (y : Arg V b)
    (k : V r → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨c, (x, (y, ()))⟩ fun (z, ()) => k z

public abbrev evCmp32 {V : Ty → Type} {L : List Ty → Type}
    (op : CmpOp) (x y : Arg V i32) (k : V .bool → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨.cmp op i32 .bool rfl, (x, (y, ()))⟩ fun (z, ()) => k z

public abbrev evCmp64 {V : Ty → Type} {L : List Ty → Type}
    (op : CmpOp) (x y : Arg V i64) (k : V .bool → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨.cmp op i64 .bool rfl, (x, (y, ()))⟩ fun (z, ()) => k z

public abbrev evLd32 {V : Ty → Type} {L : List Ty → Type}
    (arr : V i64) (idx : V i32) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨.zext 32 64, (.var idx, ())⟩ fun (a, ()) =>
  .let_ ⟨.mul i64, (.var a, (.imm 4, ()))⟩ fun (b, ()) =>
  .let_ ⟨.add i64, (.var arr, (.var b, ()))⟩ fun (c, ()) =>
  .load i32 (.var c) k

public abbrev evLdK32 {V : Ty → Type} {L : List Ty → Type}
    (arr : V i64) (imm : BitVec 32) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨.sext 32 64, (.imm imm, ())⟩ fun (a, ()) =>
  .let_ ⟨.mul i64, (.var a, (.imm 4, ()))⟩ fun (b, ()) =>
  .let_ ⟨.add i64, (.var arr, (.var b, ()))⟩ fun (c, ()) =>
  .load i32 (.var c) k

public abbrev evLd8 {V : Ty → Type} {L : List Ty → Type}
    (arr : V i64) (idx : V i32) (k : V i8 → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨.zext 32 64, (.var idx, ())⟩ fun (a, ()) =>
  .let_ ⟨.add i64, (.var arr, (.var a, ()))⟩ fun (b, ()) =>
  .load i8 (.var b) k

public abbrev evSgn0 {V : Ty → Type} {L : List Ty → Type}
    (op : CmpOp) (x : V i8) (k : V .bool → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun (a, ()) =>
  .let_ ⟨.sext 8 32, (.var x, ())⟩ fun (b, ()) =>
  .let_ ⟨.sext 8 32, (.var a, ())⟩ fun (c, ()) =>
  .let_ ⟨.cmp op i32 .bool rfl, (.var b, (.var c, ()))⟩ fun (d, ()) => k d

@[expose] public def evUnitExpr {V : Ty → Type} {L : List Ty → Type}
    (h : V i64) (lit next_ep : V i32) (chgVal : Arg V .bool)
    (k : V .bool → Expr V L [i64]) : Expr V L [i64] :=
  .call "kissat_congruence_unit_fold" (as := [i64, i32, i32]) (bs := [i64])
    (.var h, (.var lit, (.var next_ep, ()))) fun (r, ()) =>
  .let_ ⟨.cmp .eq i64 .bool rfl, (.var r, (.imm 2, ()))⟩ fun (v2, ()) =>
  .jnz (.var v2) (.ret (.imm 2, ())) (
    .group (sig := [[.bool]]) (fun (_J, ()) => .cons (fun (p, ()) => k p) .nil) fun (J, ()) =>
      .let_ ⟨.cmp .eq i64 .bool rfl, (.var r, (.imm 1, ()))⟩ fun (v1, ()) =>
      .jnz (.var v1) (.jump J (.imm true, ())) (.jump J (chgVal, ())))

@[expose] public def evEquivEnq2bExpr {V : Ty → Type} {L : List Ty → Type}
    (h ctrl_off : V i64) (a b b_enq next_ep : V i32) (chgVal : Arg V .bool)
    (k : V .bool → Expr V L [i64]) : Expr V L [i64] :=
  .call "kissat_congruence_equiv_fold" (as := [i64, i32, i32, i32]) (bs := [i64])
    (.var h, (.var a, (.var b, (.var next_ep, ())))) fun (r, ()) =>
  .let_ ⟨.cmp .eq i64 .bool rfl, (.var r, (.imm 2, ()))⟩ fun (v2, ()) =>
  .jnz (.var v2) (.ret (.imm 2, ())) (
    .group (sig := [[.bool]]) (fun (_J, ()) => .cons (fun (p, ()) => k p) .nil) fun (J, ()) =>
      .let_ ⟨.cmp .eq i64 .bool rfl, (.var r, (.imm 1, ()))⟩ fun (v1, ()) =>
      .jnz (.var v1) (
        .let_ ⟨.lshr i32, (.var a, (.imm 1, ()))⟩ fun (va, ()) =>
        .call "kissat_congruence_enqueue_var" (as := [i64, i64, i32]) (bs := [])
          (.var h, (.var ctrl_off, (.var va, ()))) fun () =>
        .let_ ⟨.lshr i32, (.var b_enq, (.imm 1, ()))⟩ fun (vb, ()) =>
        .call "kissat_congruence_enqueue_var" (as := [i64, i64, i32]) (bs := [])
          (.var h, (.var ctrl_off, (.var vb, ()))) fun () =>
        .jump J (.imm true, ())
      ) (.jump J (chgVal, ())))

@[expose] public def evEquivEnq2Expr {V : Ty → Type} {L : List Ty → Type}
    (h ctrl_off : V i64) (a b next_ep : V i32) (chgVal : Arg V .bool)
    (k : V .bool → Expr V L [i64]) : Expr V L [i64] :=
  evEquivEnq2bExpr h ctrl_off a b b next_ep chgVal k

@[expose] public def evTrailExpr {V : Ty → Type} {L : List Ty → Type}
    (h ctrl_off ld3 ld9 ld36 : V i64) (p46 p47 : V .bool) : Expr V L [i64] :=
  .group (sig := [[i64]]) (fun Js => .cons (fun (p49, ()) =>
  evL2 (.add i64) (.var h) (.imm 144) fun v50 => .load i64 (.var v50) fun ld51 =>
  evCmp64 .ult (.var p49) (.var ld51) fun v52 => .jnz (.var v52) (
  evL2 (.mul i64) (.var p49) (.imm 4) fun v53 => evL2 (.add i64) (.var ld9) (.var v53) fun v54 =>
  .load i32 (.var v54) fun ld55 => evL2 (.lshr i32) (.var ld55) (.imm 1) fun v56 =>
  .call "kissat_congruence_enqueue_var" (as := [i64, i64, i32]) (bs := [])
    (.var h, (.var ctrl_off, (.var
    v56, ()))) fun () =>
  .call "kissat_congruence_find" (as := [i64, i32]) (bs := [i32])
    (.var ld3, (.var ld55, ())) fun (r57,
    ()) => evL2 (.lshr i32) (.var r57) (.imm 1) fun v58 =>
  .call "kissat_congruence_enqueue_var" (as := [i64, i64, i32]) (bs := [])
    (.var h, (.var ctrl_off, (.var
    v58, ()))) fun () => evL2 (.add i64) (.var p49) (.imm 1) fun v59 =>
    .jump Js.fst (.var v59, ())
  ) ( evL2 (.add i64) (.var h) (.imm 1024) fun v53 => .load i64 (.var v53) fun ld54 =>
  evCmp64 .ne (.var ld54) (.imm 0) fun v55 => .jnz (.var v55) ( .ret (.imm 2, ()) ) (
  .group (sig := [[i64]]) (fun (_J56, ()) => .cons (fun (p57, ()) =>
  .group (sig := [[i64]]) (fun (_J58, ()) => .cons (fun (p59, ()) =>
  evL2 (.or i64) (.var p57) (.var p59) fun v60 => .ret (.var v60, ()) ) .nil) fun (J58, ()) =>
  .jnz (.var p47) ( .jump J58 (.imm 4, ()) ) ( .jump J58 (.imm 0, ()) ) ) .nil) fun (J56, ()) =>
  .jnz (.var p46) ( .jump J56 (.imm 1, ()) ) ( .jump J56 (.imm 0, ()) ) ) )
  ) .nil) fun Js => .jump Js.fst (.var ld36, ())

@[expose] public def evHashExpr {V : Ty → Type} {L : List Ty → Type}
    (h g ht_off ht_sz ctrl_off ld1 ld3 ld5 v34 : V i64) (next_ep _p21 p38 p39 p40 p41 : V i32)
    (p42 p43 : V .bool) (J44 : L [i32, .bool, .bool]) : Expr V L [i64] :=
  .jnz (.var p42) ( evL2 (.add i64) (.var h) (.imm 1024) fun v45 =>
  .load i64 (.var v45) fun ld46 => evCmp64 .eq (.var ld46) (.imm 0) fun v47 => .jnz (.var v47) (
  .let_ ⟨.zext 32 64, (.var p40, ())⟩ fun (v48, ()) =>
  evL2 (.mul i64) (.var v48) (.imm 2654435761) fun v49 =>
  .let_ ⟨.zext 32 64, (.var p41, ())⟩ fun (v50, ()) =>
  evL2 (.add i64) (.var v49) (.var v50) fun v51 =>
  .group (sig := [[i32, i64]]) (fun (J52, ()) => .cons (fun (p53, (p54, ())) =>
  evCmp32 .ult (.var p53) (.var p41) fun v55 => .jnz (.var v55) (
  evL2 (.mul i64) (.var p54) (.imm 2246822519) fun v56 => evLd32 ld5 p53 fun ld60 =>
  .let_ ⟨.zext 32 64, (.var ld60, ())⟩ fun (v61, ()) =>
  evL2 (.add i64) (.var v56) (.var v61) fun v62 => evL2 (.add i64) (.var v62) (.imm 1) fun v63 =>
  evL2 (.add i32) (.var p53) (.imm 1) fun v64 => .jump J52 (.var v64, (.var v63, ())) ) (
  evL2 (.sub i64) (.var ht_sz) (.imm 1) fun v56 =>
  evL2 (.and i64) (.var p54) (.var v56) fun v57 =>
  .group (sig := [[.bool, .bool, i64, i64, .bool]]) (fun (_J58, ()) => .cons (fun (p59, (p60,
    (_p61, (_p62, (_p63, ()))))) => .jump J44 (.var p53, (.var p59, (.var p60, ())))
  ) .nil) fun (J58, ()) =>
  .group (sig := [[i64, i64, .bool]]) (fun (J59, ()) => .cons (fun (p60, (p61, (p62, ()))) =>
  evCmp64 .ult (.var p61) (.imm 128) fun v63 => .jnz (.var v63) (
  evL2 (.add i64) (.var ht_off) (.var p60) fun v64 =>
  evL2 (.mul i64) (.var v64) (.imm 4) fun v65 => evL2 (.add i64) (.var ld1) (.var v65) fun v66 =>
  .load i32 (.var v66) fun ld67 => evCmp32 .eq (.var ld67) (.imm 4294967295) fun v68 =>
  .jnz (.var v68) (
  .group (sig := [[]]) (fun (_J69, ()) => .cons (fun () =>
  .jump J58 (.var p43, (.imm true, (.var p60, (.var p61, (.var p62, ())))))
  ) .nil) fun (J69, ()) => .jnz (.var p62) ( .jump J69 () ) (
  evL2 (.add i64) (.var h) (.imm 1144) fun v71 => .load i64 (.var v71) fun ld72 =>
  evCmp64 .ult (.var ld72) (.var v34) fun v73 => .jnz (.var v73) (
  evL2 (.add i64) (.var ht_off) (.var p60) fun v74 =>
  evL2 (.mul i64) (.var v74) (.imm 4) fun v75 => evL2 (.add i64) (.var ld1) (.var v75) fun v76 =>
  .let_ ⟨.trunc 64 32, (.var g, ())⟩ fun (v77, ()) => .store (t := i32) (.var v77) (.var v76) (
  evL2 (.add i64) (.var h) (.imm 1144) fun v78 => .load i64 (.var v78) fun ld79 =>
  evL2 (.add i64) (.var ld79) (.imm 1) fun v80 => evL2 (.add i64) (.var h) (.imm 1144) fun v81 =>
  .store (t := i64) (.var v80) (.var v81) ( .jump J69 ())) ) ( .jump J69 () ) )
  ) ( .let_ ⟨.trunc 64 32, (.var g, ())⟩ fun (v69, ()) =>
  evCmp32 .eq (.var ld67) (.var v69) fun v70 => .jnz (.var v70) (
  evL2 (.add i64) (.var p60) (.imm 1) fun v71 => evL2 (.sub i64) (.var ht_sz) (.imm 1) fun v72 =>
  evL2 (.and i64) (.var v71) (.var v72) fun v73 => evL2 (.add i64) (.var p61) (.imm 1) fun v74 =>
  .jump J59 (.var v73, (.var v74, (.imm true, ()))) ) (
  .let_ ⟨.zext 32 64, (.var ld67, ())⟩ fun (v71, ()) =>
  evL2 (.add i64) (.var v71) (.imm 1) fun v72 => evL2 (.mul i64) (.var v72) (.imm 4) fun v73 =>
  evL2 (.add i64) (.var ld1) (.var v73) fun v74 => .load i32 (.var v74) fun ld75 =>
  evL2 (.lshr i32) (.var ld75) (.imm 28) fun v76 =>
  .group (sig := [[i32]]) (fun (_J77, ()) => .cons (fun (p78, ()) =>
  .group (sig := [[.bool, .bool]]) (fun (_J79, ()) => .cons (fun (_p80, (_p81, ())) =>
  evL2 (.add i64) (.var p60) (.imm 1) fun v82 => evL2 (.sub i64) (.var ht_sz) (.imm 1) fun v83 =>
  evL2 (.and i64) (.var v82) (.var v83) fun v84 => evL2 (.add i64) (.var p61) (.imm 1) fun v85 =>
  .jump J59 (.var v84, (.var v85, (.var p62, ()))) ) .nil) fun (J79, ()) =>
  evCmp32 .eq (.var p78) (.var p40) fun v80 => .jnz (.var v80) (
  evLd32 ld1 ld67 fun ld84 =>
  .call "kissat_congruence_find" (as := [i64, i32]) (bs := [i32]) (.var ld3, (.var ld84, ())) fun
    (r85, ()) =>
  .group (sig := [[.bool, i32]]) (fun (_J85, ()) => .cons (fun (p86, (p87, ())) =>
  .jnz (.var p86) (
  .call "kissat_congruence_equiv_fold" (as := [i64, i32, i32, i32]) (bs := [i64])
    (.var h, (.var p38,
    (.var p87, (.var next_ep, ())))) fun (r88, ()) => evCmp64 .eq (.var r88) (.imm 2) fun v89 =>
  .jnz (.var v89) ( .ret (.imm 2, ()) ) (
  .group (sig := [[.bool]]) (fun (_J90, ()) => .cons (fun (p91, ()) =>
  .jump J58 (.var p91, (.imm false, (.var p60, (.var p61, (.var p62, ())))))
  ) .nil) fun (J90, ()) => evCmp64 .eq (.var r88) (.imm 1) fun v91 => .jnz (.var v91) (
  evL2 (.lshr i32) (.var p38) (.imm 1) fun v92 =>
  .call "kissat_congruence_enqueue_var" (as := [i64, i64, i32]) (bs := [])
    (.var h, (.var ctrl_off, (.var
    v92, ()))) fun () => evL2 (.lshr i32) (.var p87) (.imm 1) fun v93 =>
  .call "kissat_congruence_enqueue_var" (as := [i64, i64, i32]) (bs := [])
    (.var h, (.var ctrl_off, (.var
    v93, ()))) fun () =>
  .call "kissat_congruence_find" (as := [i64, i32]) (bs := [i32])
    (.var ld3, (.var p38, ())) fun (r94,
    ()) => evL2 (.lshr i32) (.var r94) (.imm 1) fun v95 =>
  .call "kissat_congruence_enqueue_var" (as := [i64, i64, i32]) (bs := [])
    (.var h, (.var ctrl_off, (.var
    v95, ()))) fun () =>
  .call "kissat_congruence_find" (as := [i64, i32]) (bs := [i32])
    (.var ld3, (.var p87, ())) fun (r96,
    ()) => evL2 (.lshr i32) (.var r96) (.imm 1) fun v97 =>
  .call "kissat_congruence_enqueue_var" (as := [i64, i64, i32]) (bs := [])
    (.var h, (.var ctrl_off, (.var
    v97, ()))) fun () => .jump J90 (.imm true, ()) ) ( .jump J90 (.var p43, ()) ) ) ) (
  .jump J79 (.var p43, (.imm true, ())) ) ) .nil) fun (J85, ()) =>
  evCmp32 .eq (.var p40) (.imm 0) fun v86 => .jnz (.var v86) (
  .call "kissat_congruence_match_and" (as := [i64, i32, i32]) (bs := [.bool])
    (.var h, (.var ld67, (.var
    p41, ()))) fun (r87, ()) => .jump J85 (.var r87, (.var r85, ())) ) (
  .group (sig := [[.bool, i32]]) (fun (_J87, ()) => .cons (fun (p88, (p89, ())) =>
  .jump J85 (.var p88, (.var p89, ())) ) .nil) fun (J87, ()) =>
  evCmp32 .eq (.var p40) (.imm 1) fun v88 => .jnz (.var v88) (
  .call "kissat_congruence_match_xor" (as := [i64, i32, i32]) (bs := [i32])
    (.var h, (.var ld67, (.var
    p41, ()))) fun (r89, ()) =>
  .group (sig := [[.bool, i32]]) (fun (_J90, ()) => .cons (fun (p91, (p92, ())) =>
  .jump J87 (.var p91, (.var p92, ())) ) .nil) fun (J90, ()) =>
  evCmp32 .ne (.var r89) (.imm 4294967295) fun v91 => .jnz (.var v91) (
  .jump J90 (.imm true, (.var r89, ())) ) ( .jump J90 (.imm false, (.var r85, ())) ) ) (
  .group (sig := [[.bool, i32]]) (fun (_J89, ()) => .cons (fun (p90, (p91, ())) =>
  .jump J87 (.var p90, (.var p91, ())) ) .nil) fun (J89, ()) =>
  evCmp32 .eq (.var p40) (.imm 2) fun v90 => .jnz (.var v90) (
  evL2 (.and i32) (.var ld75) (.imm 255) fun v91 =>
  evCmp32 .eq (.var v91) (.imm 3) fun v92 => .jnz (.var v92) (
  .let_ ⟨.zext 32 64, (.var ld67, ())⟩ fun (v93, ()) =>
  evL2 (.add i64) (.var v93) (.imm 2) fun v94 => evL2 (.mul i64) (.var v94) (.imm 4) fun v95 =>
  evL2 (.add i64) (.var ld1) (.var v95) fun v96 => .load i32 (.var v96) fun ld97 =>
  .call "kissat_congruence_find" (as := [i64, i32]) (bs := [i32])
    (.var ld3, (.var ld97, ())) fun (r98,
    ()) => .let_ ⟨.zext 32 64, (.var ld67, ())⟩ fun (v99, ()) =>
  evL2 (.add i64) (.var v99) (.imm 3) fun v100 => evL2 (.mul i64) (.var v100) (.imm 4) fun v101 =>
  evL2 (.add i64) (.var ld1) (.var v101) fun v102 => .load i32 (.var v102) fun ld103 =>
  .call "kissat_congruence_find" (as := [i64, i32]) (bs := [i32])
    (.var ld3, (.var ld103, ())) fun (r104,
    ()) => .let_ ⟨.zext 32 64, (.var ld67, ())⟩ fun (v105, ()) =>
  evL2 (.add i64) (.var v105) (.imm 4) fun v106 =>
  evL2 (.mul i64) (.var v106) (.imm 4) fun v107 =>
  evL2 (.add i64) (.var ld1) (.var v107) fun v108 => .load i32 (.var v108) fun ld109 =>
  .call "kissat_congruence_find" (as := [i64, i32]) (bs := [i32])
    (.var ld3, (.var ld109, ())) fun (r110,
    ()) =>
  .group (sig := [[i32, i32, i32]]) (fun (_J111, ()) => .cons (fun (p112, (p113, (p114, ()))) =>
  .group (sig := [[i32, i32, i32]]) (fun (_J115, ()) => .cons (fun (p116, (p117, (p118, ()))) =>
  .group (sig := [[.bool]]) (fun (_J119, ()) => .cons (fun (p120, ()) =>
  .jump J89 (.var p120, (.var p116, ())) ) .nil) fun (J119, ()) => evLdK32 ld5 0 fun ld123 =>
  evCmp32 .eq (.var p112) (.var ld123) fun v124 => .jnz (.var v124) ( evLdK32 ld5 1 fun ld128 =>
  evCmp32 .eq (.var p117) (.var ld128) fun v129 => .jnz (.var v129) ( evLdK32 ld5 2 fun ld133 =>
  evCmp32 .eq (.var p118) (.var ld133) fun v134 => .jnz (.var v134) ( .jump J119 (.imm true, ())
  ) ( .jump J119 (.imm false, ()) ) ) ( .jump J119 (.imm false, ()) ) ) (
  .jump J119 (.imm false, ()) ) ) .nil) fun (J115, ()) =>
  evL2 (.and i32) (.var p113) (.imm 1) fun v116 => evCmp32 .ne (.var v116) (.imm 0) fun v117 =>
  .jnz (.var v117) ( evL2 (.xor i32) (.var r85) (.imm 1) fun v118 =>
  evL2 (.xor i32) (.var p113) (.imm 1) fun v119 =>
  evL2 (.xor i32) (.var p114) (.imm 1) fun v120 =>
  .jump J115 (.var v118, (.var v119, (.var v120, ()))) ) (
  .jump J115 (.var r85, (.var p113, (.var p114, ()))) ) ) .nil) fun (J111, ()) =>
  evL2 (.and i32) (.var r98) (.imm 1) fun v112 => evCmp32 .ne (.var v112) (.imm 0) fun v113 =>
  .jnz (.var v113) ( evL2 (.xor i32) (.var r98) (.imm 1) fun v114 =>
  .jump J111 (.var v114, (.var r110, (.var r104, ()))) ) (
  .jump J111 (.var r98, (.var r104, (.var r110, ()))) ) ) (
  .jump J89 (.imm false, (.var r85, ())) ) ) ( .jump J89 (.imm false, (.var r85, ())) ) ) ) ) (
  .jump J79 (.var p43, (.imm true, ())) ) ) .nil) fun (J77, ()) =>
  evCmp32 .eq (.var v76) (.imm 3) fun v78 => .jnz (.var v78) ( .jump J77 (.imm 0, ()) ) (
  .jump J77 (.var v76, ()) ) ) ) ) (
  .jump J58 (.var p43, (.imm true, (.var p60, (.var p61, (.var p62, ()))))) )
  ) .nil) fun (J59, ()) => .jump J59 (.var v57, (.imm 0, (.imm false, ()))) )
  ) .nil) fun (J52, ()) => .jump J52 (.imm 0, (.var v51, ())) ) (
  .jump J44 (.var p39, (.var p43, (.imm false, ()))) ) ) (
  .jump J44 (.var p39, (.var p43, (.imm false, ()))) )

@[expose] public def evTag0Expr {V : Ty → Type} {L : List Ty → Type}
    (h ctrl_off ld5 ld7 : V i64) (next_ep p19 p21 r28 raw_lhs : V i32)
    (J37 : L [i32, i32, i32, i32, .bool, .bool]) : Expr V L [i64] :=
  .group (sig := [[i32, .bool, i32]]) (fun (_J39, ()) => .cons (fun (p40, (p41, (p42, ()))) =>
  .group (sig := [[i32, .bool, .bool]]) (fun (_J43, ()) => .cons (fun (p44, (p45, (p46, ()))) =>
  .jump J37 (.var r28, (.var p40, (.var p21, (.var p44, (.var p45, (.var p46, ()))))))
  ) .nil) fun (J43, ()) => .jnz (.var p41) ( evL2 (.xor i32) (.var r28) (.imm 1) fun v44 =>
  evUnitExpr h v44 next_ep (.imm false) (fun p48 =>
  .jump J43 (.var p19, (.imm false, (.var p48, ()))) ) ) (
  .group (sig := [[i32, .bool, .bool]]) (fun (_J44, ()) => .cons (fun (p45, (p46, (p47, ()))) =>
  .jump J43 (.var p45, (.var p46, (.var p47, ()))) ) .nil) fun (J44, ()) =>
  evCmp32 .eq (.var p42) (.imm 0) fun v45 => .jnz (.var v45) (
  evUnitExpr h r28 next_ep (.imm false) (fun p49 =>
  .jump J44 (.var p19, (.imm false, (.var p49, ()))) ) ) (
  .group (sig := [[]]) (fun (_J46, ()) => .cons (fun () =>
  .group (sig := [[.bool, i32, i32]]) (fun (_J47, ()) => .cons (fun (p48, (p49, (_p50, ()))) =>
  .group (sig := [[i32, .bool, .bool]]) (fun (_J51, ()) => .cons (fun (p52, (p53, (p54, ()))) =>
  .jump J44 (.var p52, (.var p53, (.var p54, ()))) ) .nil) fun (J51, ()) => .jnz (.var p48) (
  evL2 (.xor i32) (.var r28) (.imm 1) fun v52 => evUnitExpr h v52 next_ep (.imm false) (fun p56 =>
  .jump J51 (.var p19, (.imm false, (.var p56, ()))) ) ) (
  .group (sig := [[i32, .bool, .bool]]) (fun (_J52, ()) => .cons (fun (p53, (p54, (p55, ()))) =>
  .jump J51 (.var p53, (.var p54, (.var p55, ()))) ) .nil) fun (J52, ()) =>
  evCmp32 .eq (.var p49) (.imm 0) fun v53 => .jnz (.var v53) (
  evUnitExpr h r28 next_ep (.imm false) (fun p57 =>
  .jump J52 (.var p19, (.imm false, (.var p57, ()))) ) ) (
  .group (sig := [[i32, .bool, .bool]]) (fun (_J54, ()) => .cons (fun (p55, (p56, (p57, ()))) =>
  .jump J52 (.var p55, (.var p56, (.var p57, ()))) ) .nil) fun (J54, ()) =>
  evCmp32 .eq (.var p49) (.imm 1) fun v55 => .jnz (.var v55) ( evLdK32 ld5 0 fun ld59 =>
  evEquivEnq2Expr h ctrl_off r28 ld59 next_ep (.imm false) (fun p63 =>
  .jump J54 (.var p19, (.imm false, (.var p63, ()))) ) ) (
  .group (sig := [[i32, .bool, .bool]]) (fun (_J56, ()) => .cons (fun (p57, (p58, (p59, ()))) =>
  .jump J54 (.var p57, (.var p58, (.var p59, ()))) ) .nil) fun (J56, ()) =>
  evLd8 ld7 r28 fun ld59 => evSgn0 .sgt ld59 fun v63 => .jnz (.var v63) (
  .group (sig := [[.bool, i32]]) (fun (J64, ()) => .cons (fun (p65, (p66, ())) =>
  evCmp32 .ult (.var p66) (.var p49) fun v67 => .jnz (.var v67) ( evLd32 ld5 p66 fun ld71 =>
  evUnitExpr h ld71 next_ep (.var p65) (fun p75 =>
  evL2 (.add i32) (.var p66) (.imm 1) fun v76 => .jump J64 (.var p75, (.var v76, ())) ) ) (
  .jump J56 (.var p19, (.imm false, (.var p65, ()))) ) ) .nil) fun (J64, ()) =>
  .jump J64 (.imm false, (.imm 0, ())) ) ( .jump J56 (.var p49, (.imm true, (.imm false, ()))) ) )
  ) ) ) .nil) fun (J47, ()) =>
  .group (sig := [[i32, i32]]) (fun (J48, ()) => .cons (fun (p49, (p50, ())) =>
  evCmp32 .ult (.var p50) (.var p42) fun v51 => .jnz (.var v51) ( evLd32 ld5 p50 fun ld55 =>
  evL2 (.add i32) (.var p50) (.imm 1) fun v56 => evL2 (.xor i32) (.var raw_lhs) (.imm 1) fun v57 =>
  evCmp32 .eq (.var ld55) (.var v57) fun v58 => .jnz (.var v58) (
  .jump J47 (.imm true, (.var p49, (.var v56, ()))) ) (
  .group (sig := [[.bool, i32]]) (fun (_J59, ()) => .cons (fun (_p60, (p61, ())) =>
  .jump J48 (.var p61, (.var v56, ())) ) .nil) fun (J59, ()) =>
  evCmp32 .eq (.var p49) (.imm 0) fun v60 => .jnz (.var v60) (
  .let_ ⟨.sext 32 64, (.imm 0, ())⟩ fun (v61, ()) =>
  evL2 (.mul i64) (.var v61) (.imm 4) fun v62 => evL2 (.add i64) (.var ld5) (.var v62) fun v63 =>
  .store (t := i32) (.var ld55) (.var v63) ( .jump J59 (.imm false, (.imm 1, ()))) ) (
  evL2 (.sub i32) (.var p49) (.imm 1) fun v61 => evLd32 ld5 v61 fun ld65 =>
  evCmp32 .eq (.var ld55) (.var ld65) fun v66 => .jnz (.var v66) (
  .jump J48 (.var p49, (.var v56, ())) ) ( evL2 (.xor i32) (.var ld65) (.imm 1) fun v67 =>
  evCmp32 .eq (.var ld55) (.var v67) fun v68 => .jnz (.var v68) (
  .jump J47 (.imm true, (.var p49, (.var v56, ()))) ) (
  .let_ ⟨.zext 32 64, (.var p49, ())⟩ fun (v69, ()) =>
  evL2 (.mul i64) (.var v69) (.imm 4) fun v70 => evL2 (.add i64) (.var ld5) (.var v70) fun v71 =>
  .store (t := i32) (.var ld55) (.var v71) ( evL2 (.add i32) (.var p49) (.imm 1) fun v72 =>
  .jump J59 (.imm false, (.var v72, ()))) ) ) ) ) ) (
  .jump J47 (.imm false, (.var p49, (.var p50, ()))) ) ) .nil) fun (J48, ()) =>
  .jump J48 (.imm 0, (.imm 0, ())) ) .nil) fun (J46, ()) =>
  evCmp32 .ugt (.var p42) (.imm 1) fun v47 => .jnz (.var v47) (
  .call "kissat_sort_u32" (as := [i64, i32]) (bs := []) (.var ld5, (.var p42, ())) fun () =>
  .jump J46 () ) ( .jump J46 () ) ) ) ) .nil) fun (J39, ()) =>
  .group (sig := [[i32, i32]]) (fun (J40, ()) => .cons (fun (p41, (p42, ())) =>
  evCmp32 .ult (.var p41) (.var p19) fun v43 => .jnz (.var v43) ( evLd32 ld5 p41 fun ld47 =>
  evLd8 ld7 ld47 fun ld50 => evSgn0 .slt ld50 fun v54 => .jnz (.var v54) (
  .jump J39 (.var p41, (.imm true, (.var p42, ()))) ) (
  .group (sig := [[i32]]) (fun (_J55, ()) => .cons (fun (p56, ()) =>
  evL2 (.add i32) (.var p41) (.imm 1) fun v57 => .jump J40 (.var v57, (.var p56, ()))
  ) .nil) fun (J55, ()) => evSgn0 .eq ld50 fun v59 => .jnz (.var v59) (
  .let_ ⟨.zext 32 64, (.var p42, ())⟩ fun (v60, ()) =>
  evL2 (.mul i64) (.var v60) (.imm 4) fun v61 => evL2 (.add i64) (.var ld5) (.var v61) fun v62 =>
  .store (t := i32) (.var ld47) (.var v62) ( evL2 (.add i32) (.var p42) (.imm 1) fun v63 =>
  .jump J55 (.var v63, ())) ) ( .jump J55 (.var p42, ()) ) ) ) (
  .jump J39 (.var p41, (.imm false, (.var p42, ()))) ) ) .nil) fun (J40, ()) =>
  .jump J40 (.imm 0, (.imm 0, ()))

@[expose] public def evTag1SelfCancelExpr {V : Ty → Type} {L : List Ty → Type}
    (h ld5 ctrl_off : V i64) (next_ep v49 p52 p53 : V i32)
    (J55 : L [i32, .bool, .bool, i32]) : Expr V L [i64] :=
  evCmp32 .ugt (.var p53) (.imm 0) fun v56 => .jnz (.var v56) (
  .let_ ⟨.not i32, (.imm 1, ())⟩ fun (v57, ()) => evL2 (.and i32) (.var v49) (.var v57) fun v58 =>
  .group (sig := [[i32, i32]]) (fun (_J59, ()) => .cons (fun (p60, (p61, ())) =>
  .group (sig := [[.bool, .bool, i32]]) (fun (_J62, ()) => .cons (fun (p63, (p64, (p65, ()))) =>
  .jump J55 (.var p60, (.var p63, (.var p64, (.var p65, ())))) ) .nil) fun (J62, ()) =>
  evCmp32 .ult (.var p61) (.var p53) fun v63 => .jnz (.var v63) (
  .group (sig := [[i32]]) (fun (J64, ()) => .cons (fun (p65, ()) =>
  evL2 (.add i32) (.var p65) (.imm 1) fun v66 => evCmp32 .ult (.var v66) (.var p53) fun v67 =>
  .jnz (.var v67) ( .let_ ⟨.zext 32 64, (.var p65, ())⟩ fun (v68, ()) =>
  evL2 (.mul i64) (.var v68) (.imm 4) fun v69 => evL2 (.add i64) (.var ld5) (.var v69) fun v70 =>
  evL2 (.add i32) (.var p65) (.imm 1) fun v71 => evLd32 ld5 v71 fun ld75 =>
  .store (t := i32) (.var ld75) (.var v70) ( evL2 (.add i32) (.var p65) (.imm 1) fun v76 =>
  .jump J64 (.var v76, ())) ) ( evL2 (.sub i32) (.var p53) (.imm 1) fun v68 =>
  evL2 (.and i32) (.var v49) (.imm 1) fun v69 =>
  .group (sig := [[.bool, .bool]]) (fun (_J70, ()) => .cons (fun (p71, (p72, ())) =>
  .jump J62 (.var p71, (.var p72, (.var v68, ()))) ) .nil) fun (J70, ()) =>
  evCmp32 .eq (.var v68) (.imm 0) fun v71 => .jnz (.var v71) (
  evCmp32 .ne (.var v69) (.imm 0) fun v72 => .jnz (.var v72) (
  evL2 (.add i64) (.var h) (.imm 1024) fun v73 => .store (t := i64) (.imm 1) (.var v73) (
  .ret (.imm 2, ())) ) ( .jump J70 (.imm false, (.imm false, ())) ) ) (
  .group (sig := [[.bool, .bool]]) (fun (_J72, ()) => .cons (fun (p73, (p74, ())) =>
  .jump J70 (.var p73, (.var p74, ())) ) .nil) fun (J72, ()) =>
  evCmp32 .eq (.var v68) (.imm 1) fun v73 => .jnz (.var v73) ( evLdK32 ld5 0 fun ld77 =>
  evL2 (.xor i32) (.imm 1) (.var v69) fun v78 => evL2 (.xor i32) (.var ld77) (.var v78) fun v79 =>
  evUnitExpr h v79 next_ep (.imm false) (fun p83 => .jump J72 (.imm false, (.var p83, ())) ) ) (
  .group (sig := [[.bool, .bool]]) (fun (_J74, ()) => .cons (fun (p75, (p76, ())) =>
  .jump J72 (.var p75, (.var p76, ())) ) .nil) fun (J74, ()) =>
  evCmp32 .eq (.var v68) (.imm 2) fun v75 => .jnz (.var v75) ( evLdK32 ld5 0 fun ld79 =>
  evL2 (.xor i32) (.var ld79) (.var v69) fun v80 => evLdK32 ld5 1 fun ld84 =>
  evEquivEnq2Expr h ctrl_off v80 ld84 next_ep (.imm false) (fun p88 =>
  .jump J74 (.imm false, (.var p88, ())) ) ) ( .jump J74 (.imm false, (.imm false, ())) ) ) ) )
  ) .nil) fun (J64, ()) => .jump J64 (.var p61, ()) ) (
  .jump J62 (.imm true, (.imm false, (.var p53, ()))) ) ) .nil) fun (J59, ()) =>
  .group (sig := [[i32]]) (fun (J60, ()) => .cons (fun (p61, ()) =>
  evCmp32 .ult (.var p61) (.var p53) fun v62 => .jnz (.var v62) ( evLd32 ld5 p61 fun ld66 =>
  evCmp32 .eq (.var ld66) (.var v58) fun v67 => .jnz (.var v67) (
  .jump J59 (.var p61, (.var p61, ())) ) ( evL2 (.add i32) (.var p61) (.imm 1) fun v68 =>
  .jump J60 (.var v68, ()) ) ) ( .jump J59 (.var p61, (.var p53, ())) ) ) .nil) fun (J60, ()) =>
  .jump J60 (.imm 0, ()) ) ( .jump J55 (.var p52, (.imm true, (.imm false, (.var p53, ())))) )

@[expose] public def evTag1Expr {V : Ty → Type} {L : List Ty → Type}
    (h ctrl_off ld5 ld7 : V i64) (next_ep p19 p21 r28 : V i32)
    (J39 : L [i32, i32, i32, i32, .bool, .bool]) (J40 : L []) : Expr V L [i64] :=
  evCmp32 .eq (.var p21) (.imm 1) fun v41 => .jnz (.var v41) (
  evCmp32 .uge (.var p19) (.imm 2) fun v42 => .jnz (.var v42) (
  evCmp32 .ule (.var p19) (.imm 4) fun v43 => .jnz (.var v43) (
  .group (sig := [[i32, i32, i32]]) (fun (J44, ()) => .cons (fun (p45, (p46, (p47, ()))) =>
  evCmp32 .ult (.var p45) (.var p19) fun v48 => .jnz (.var v48) ( evLd32 ld5 p45 fun ld52 =>
  evLd8 ld7 ld52 fun ld55 =>
  .group (sig := [[i32, i32]]) (fun (_J56, ()) => .cons (fun (p57, (p58, ())) =>
  evL2 (.add i32) (.var p45) (.imm 1) fun v59 => .jump J44 (.var v59, (.var p57, (.var p58, ())))
  ) .nil) fun (J56, ()) => evSgn0 .ne ld55 fun v60 => .jnz (.var v60) (
  .group (sig := [[i32]]) (fun (_J61, ()) => .cons (fun (p62, ()) =>
  .jump J56 (.var p62, (.var p47, ())) ) .nil) fun (J61, ()) => evSgn0 .sgt ld55 fun v65 =>
  .jnz (.var v65) ( evL2 (.xor i32) (.var p46) (.imm 1) fun v66 => .jump J61 (.var v66, ()) ) (
  .jump J61 (.var p46, ()) ) ) ( evL2 (.and i32) (.var ld52) (.imm 1) fun v61 =>
  evL2 (.xor i32) (.var p46) (.var v61) fun v62 =>
  .let_ ⟨.zext 32 64, (.var p47, ())⟩ fun (v63, ()) =>
  evL2 (.mul i64) (.var v63) (.imm 4) fun v64 => evL2 (.add i64) (.var ld5) (.var v64) fun v65 =>
  .let_ ⟨.not i32, (.imm 1, ())⟩ fun (v66, ()) =>
  evL2 (.and i32) (.var ld52) (.var v66) fun v67 => .store (t := i32) (.var v67) (.var v65) (
  evL2 (.add i32) (.var p47) (.imm 1) fun v68 => .jump J56 (.var v62, (.var v68, ()))) ) ) (
  evL2 (.xor i32) (.var r28) (.var p46) fun v49 =>
  .group (sig := [[]]) (fun (_J50, ()) => .cons (fun () =>
  .group (sig := [[i32, i32]]) (fun (J51, ()) => .cons (fun (p52, (p53, ())) =>
  evCmp32 .ult (.var p52) (.var p47) fun v54 => .jnz (.var v54) (
  .group (sig := [[i32, i32]]) (fun (_J55, ()) => .cons (fun (p56, (p57, ())) =>
  .jump J51 (.var p56, (.var p57, ())) ) .nil) fun (J55, ()) =>
  .group (sig := [[]]) (fun (_J56, ()) => .cons (fun () =>
  .let_ ⟨.zext 32 64, (.var p53, ())⟩ fun (v57, ()) =>
  evL2 (.mul i64) (.var v57) (.imm 4) fun v58 => evL2 (.add i64) (.var ld5) (.var v58) fun v59 =>
  evLd32 ld5 p52 fun ld63 => .store (t := i32) (.var ld63) (.var v59) (
  evL2 (.add i32) (.var p53) (.imm 1) fun v64 => evL2 (.add i32) (.var p52) (.imm 1) fun v65 =>
  .jump J55 (.var v65, (.var v64, ()))) ) .nil) fun (J56, ()) =>
  evL2 (.add i32) (.var p52) (.imm 1) fun v57 => evCmp32 .ult (.var v57) (.var p47) fun v58 =>
  .jnz (.var v58) ( evLd32 ld5 p52 fun ld62 => evL2 (.add i32) (.var p52) (.imm 1) fun v63 =>
  evLd32 ld5 v63 fun ld67 => evCmp32 .eq (.var ld62) (.var ld67) fun v68 => .jnz (.var v68) (
  evL2 (.add i32) (.var p52) (.imm 2) fun v69 => .jump J55 (.var v69, (.var p53, ())) ) (
  .jump J56 () ) ) ( .jump J56 () ) ) (
  .group (sig := [[i32, .bool, .bool, i32]]) (fun (_J55, ()) => .cons (fun (p56, (p57, (p58,
    (p59, ())))) =>
  .group (sig := [[i32, .bool, .bool]]) (fun (_J60, ()) => .cons (fun (p61, (p62, (p63, ()))) =>
  .jump J39 (.var v49, (.var p56, (.var p21, (.var p61, (.var p62, (.var p63, ()))))))
  ) .nil) fun (J60, ()) => .jnz (.var p57) (
  .group (sig := [[i32, .bool, .bool]]) (fun (_J61, ()) => .cons (fun (p62, (p63, (p64, ()))) =>
  .jump J60 (.var p62, (.var p63, (.var p64, ()))) ) .nil) fun (J61, ()) =>
  evCmp32 .eq (.var p59) (.imm 0) fun v62 => .jnz (.var v62) (
  evL2 (.xor i32) (.var v49) (.imm 1) fun v63 => evUnitExpr h v63 next_ep (.var p58) (fun p67 =>
  .jump J61 (.var p19, (.imm false, (.var p67, ()))) ) ) (
  .group (sig := [[i32, .bool, .bool]]) (fun (_J63, ()) => .cons (fun (p64, (p65, (p66, ()))) =>
  .jump J61 (.var p64, (.var p65, (.var p66, ()))) ) .nil) fun (J63, ()) =>
  evCmp32 .eq (.var p59) (.imm 1) fun v64 => .jnz (.var v64) ( evLdK32 ld5 0 fun ld68 =>
  evEquivEnq2Expr h ctrl_off v49 ld68 next_ep (.var p58) (fun p72 =>
  .jump J63 (.var p19, (.imm false, (.var p72, ()))) ) ) (
  .group (sig := [[i32, .bool, .bool]]) (fun (_J65, ()) => .cons (fun (p66, (p67, (p68, ()))) =>
  .jump J63 (.var p66, (.var p67, (.var p68, ()))) ) .nil) fun (J65, ()) =>
  evCmp32 .eq (.var p59) (.imm 2) fun v66 => .jnz (.var v66) ( evLd8 ld7 v49 fun ld69 =>
  evSgn0 .ne ld69 fun v73 => .jnz (.var v73) (
  .group (sig := [[i32]]) (fun (_J74, ()) => .cons (fun (p75, ()) => evLdK32 ld5 1 fun ld79 =>
  evEquivEnq2Expr h ctrl_off p75 ld79 next_ep (.var p58) (fun p83 =>
  .jump J65 (.var p19, (.imm false, (.var p83, ()))) ) ) .nil) fun (J74, ()) =>
  evLd8 ld7 v49 fun ld77 => evSgn0 .sgt ld77 fun v81 => .jnz (.var v81) (
  evLdK32 ld5 0 fun ld85 => evL2 (.xor i32) (.var ld85) (.imm 1) fun v86 =>
  .jump J74 (.var v86, ()) ) ( evLdK32 ld5 0 fun ld85 => .jump J74 (.var ld85, ()) ) ) (
  .jump J65 (.var p59, (.var p57, (.var p58, ()))) ) ) (
  .jump J65 (.var p59, (.var p57, (.var p58, ()))) ) ) ) ) (
  .jump J60 (.var p19, (.var p57, (.var p58, ()))) ) ) .nil) fun (J55, ()) =>
  evTag1SelfCancelExpr h ld5 ctrl_off next_ep v49 p52 p53 J55 )
  ) .nil) fun (J51, ()) => .jump J51 (.imm 0, (.imm 0, ())) ) .nil) fun (J50, ()) =>
  evCmp32 .ugt (.var p47) (.imm 1) fun v51 => .jnz (.var v51) (
  .call "kissat_sort_u32" (as := [i64, i32]) (bs := []) (.var ld5, (.var p47, ())) fun () =>
  .jump J50 () ) ( .jump J50 () ) ) ) .nil) fun (J44, ()) =>
  .jump J44 (.imm 0, (.imm 0, (.imm 0, ()))) ) ( .jump J40 () ) ) ( .jump J40 () ) ) (
  .jump J40 () )

/-! ## 2. Shared Pure Semantic, BitVec & List Lemmas -/

public theorem ev_bv8_dom_eval {F_cur : List (List Nat)} {cv : Nat} {vals : List (BitVec 8)}
    (hvs : CongValsSound F_cur cv vals) {l : BitVec 32} (hl : l.toNat < 2 * cv) {v : BitVec 8}
    (hv : vals[l.toNat]?.getD 0#8 = v) :
    (v = 1#8 → ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α → evalLitVal α l.toNat = true) ∧
    (v = 0xFF#8 → ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      evalLitVal α l.toNat = false) :=
  ⟨fun h1 _ hα => cg_entails_eval_true (hvs.true_sound l.toNat hl (hv.trans h1)) hα,
   fun hff _ hα => cg_entails_neg_eval_false (hvs.false_sound l.toNat hl (hv.trans hff)) hα⟩

public theorem ev_litEquiv_of_eval {F : CNF Nat} {a b : Nat}
    (h : ∀ α : Nat → Bool, F.Sat α → evalLitVal α a = evalLitVal α b) :
    LitEquiv F a b := by
  refine ⟨cg_entails_of_eval_mem fun α hα => ?_, cg_entails_of_eval_mem fun α hα => ?_⟩
  · have he := h α hα
    cases ha : evalLitVal α a <;> cases hb : evalLitVal α b <;> simp_all [evalLitVal_litNeg]
  · have he := h α hα
    cases ha : evalLitVal α a <;> cases hb : evalLitVal α b <;> simp_all [evalLitVal_litNeg]

public theorem ev_entails_of_eval {F : CNF Nat} {l : Nat}
    (h : ∀ α : Nat → Bool, F.Sat α → evalLitVal α l = true) :
    F.EntailsClause (cnfClause [l]) :=
  cg_entails_of_eval_mem fun α hα => ⟨l, by simp, h α hα⟩

public theorem ev_bv32_xor1_lt_cv {x : BitVec 32} {cv : Nat} (hx : x.toNat < 2 * cv) :
    (x ^^^ 1#32).toNat < 2 * cv := by
  rw [cg_bv32_xor1_eq_litNeg, litNeg_eq]; split <;> omega

public theorem ev_bv32_and1_eq01 (x : BitVec 32) : (x &&& 1#32) = 0#32 ∨ (x &&& 1#32) = 1#32 := by
  have hlt : (x &&& 1#32).toNat < 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
    exact Nat.mod_lt _ (by decide)
  rcases (by omega : (x &&& 1#32).toNat = 0 ∨ (x &&& 1#32).toNat = 1) with h0 | h1
  · exact Or.inl (BitVec.eq_of_toNat_eq h0)
  · exact Or.inr (BitVec.eq_of_toNat_eq h1)

public theorem ev_xor1_bit01_lt {x b : BitVec 32} {cv : Nat} (hx : x.toNat < 2 * cv)
    (hb : b = 0#32 ∨ b = 1#32) : (x ^^^ b).toNat < 2 * cv := by
  rcases hb with rfl | rfl
  · simpa using hx
  · exact ev_bv32_xor1_lt_cv hx

public theorem ev_ht_slot_lt {hv ht_sz : BitVec 64} (hpos : 0 < ht_sz.toNat) :
    (hv &&& (ht_sz - 1#64)).toNat < ht_sz.toNat := by
  rw [BitVec.toNat_and, show (ht_sz - 1#64).toNat = ht_sz.toNat - 1 by bv_omega]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)

public theorem ev_mem_take_of_lt {α : Type} {xs : List α} {n k : Nat} (hk : k < n)
    (hn : n ≤ xs.length) :
    xs[k]'(by omega) ∈ xs.take n := by
  have hlt : k < (xs.take n).length := by rw [List.length_take]; omega
  simpa [List.getElem_take] using List.getElem_mem hlt

public theorem ev_lt_take_of_mem {α : Type} {xs : List α} {n : Nat} {x : α} (h : x ∈ xs.take n) :
    ∃ k < min n xs.length, xs[k]? = some x := by
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp h
  rw [List.length_take] at hk; rw [List.getElem_take] at hget
  exact ⟨k, hk, by rw [List.getElem?_eq_getElem (by omega), hget]⟩

public theorem ev_xor_bit0_eval (α : Nat → Bool) (x : BitVec 32) :
    evalLitVal α (x &&& ~~~1#32).toNat =
      (evalLitVal α x.toNat != decide ((x &&& 1#32) = 1#32)) := by
  rcases mh_bv32_and_not1_xor_eq x with ⟨he, h0⟩ | ⟨he, h1⟩
  · rw [he, h0]; simp
  · rw [he, h1, evalLitVal_litNeg]; simp

public theorem ev_ite_eval_congr {f : CNF Nat} {lhs0 c0 t0 e0 lhs c t e : Nat}
    (hi : IteGateDef f lhs0 c0 t0 e0)
    (hl : LitEquiv f lhs0 lhs) (hc : LitEquiv f c0 c)
    (ht : LitEquiv f t0 t) (he : LitEquiv f e0 e) :
    IteGateDef f lhs c t e :=
  iteGateDef_of_eval_eq fun α hα => by
    rw [← litEquiv_eval hα hl, ← litEquiv_eval hα hc, ← litEquiv_eval hα ht,
      ← litEquiv_eval hα he, iteGateDef_eval hα hi]

public theorem ev_iteGateDef_flip_cond {f : CNF Nat} {lhs c t e : Nat}
    (h : IteGateDef f lhs c t e) : IteGateDef f lhs (litNeg c) e t :=
  iteGateDef_of_eval_eq fun α hα => by
    rw [iteGateDef_eval hα h, evalLitVal_litNeg]; cases evalLitVal α c <;> rfl

public theorem ev_iteGateDef_flip_out {f : CNF Nat} {lhs c t e : Nat}
    (h : IteGateDef f lhs c t e) : IteGateDef f (litNeg lhs) c (litNeg t) (litNeg e) :=
  iteGateDef_of_eval_eq fun α hα => by
    rw [evalLitVal_litNeg, evalLitVal_litNeg, evalLitVal_litNeg, iteGateDef_eval hα h]
    cases evalLitVal α c <;> rfl

public theorem ev_gate_decode {maxA : Nat} {F_cur : List (List Nat)} {cv g_len g : Nat}
    {scr0 : List (BitVec 32)} {lhs0 mword : BitVec 32}
    (hg : CongGateAt maxA F_cur cv scr0 g_len g)
    (h0 : scr0[g]? = some lhs0) (h1 : scr0[g + 1]? = some mword) :
    let arity := if mword >>> 28 = 3#32 then mword &&& 0x0FFFFFFF#32 else mword &&& 0xFF#32
    let gtype := if mword >>> 28 = 3#32 then 0#32 else mword >>> 28
    arity.toNat = congGateArity mword ∧
    2 ≤ arity.toNat ∧
    (gtype = 0#32 → AndGateDef (cnfOfClauses F_cur) lhs0.toNat
      (((scr0.drop (g + 2)).take arity.toNat).map BitVec.toNat)) ∧
    (gtype = 1#32 → 2 ≤ arity.toNat → arity.toNat ≤ 4 →
      XorListGateDef (cnfOfClauses F_cur) lhs0.toNat
        (((scr0.drop (g + 2)).take arity.toNat).map BitVec.toNat)) ∧
    (gtype = 2#32 → arity = 3#32 →
      IteGateDef (cnfOfClauses F_cur) lhs0.toNat
        (scr0[g + 2]?.getD 0#32).toNat (scr0[g + 3]?.getD 0#32).toNat
        (scr0[g + 4]?.getD 0#32).toNat) := by
  obtain ⟨l', m', hl', hm', _, _, _, _, _, _, _, hsem⟩ := hg
  rcases Option.some.inj (hl'.symm.trans h0) with rfl
  rcases Option.some.inj (hm'.symm.trans h1) with rfl
  have har : (if m' >>> 28 = 3#32 then m' &&& 0x0FFFFFFF#32 else m' &&& 0xFF#32).toNat =
      congGateArity m' := by unfold congGateArity; split <;> rfl
  have hge2 : 2 ≤ congGateArity m' := by
    rcases hsem with ⟨⟨_, h2, _⟩ | ⟨_, h65⟩, _⟩ | ⟨_, h2, _, _⟩ | ⟨_, h3, _⟩ <;> omega
  refine ⟨har, har ▸ hge2, ?_, ?_, ?_⟩
  · intro hg0; rw [har]
    rcases hsem with ⟨_, hand⟩ | ⟨h1', _, _, _⟩ | ⟨h2', _, _⟩
    · exact hand
    · have hne : m' >>> 28 ≠ 3#32 := fun h => by rw [h] at h1'; cases h1'
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hg0; rw [hg0] at h1'; cases h1'
    · have hne : m' >>> 28 ≠ 3#32 := fun h => by rw [h] at h2'; cases h2'
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hg0; rw [hg0] at h2'; cases h2'
  · intro hg1 _ _; rw [har]
    rcases hsem with ⟨⟨h0', _⟩ | ⟨h3', _⟩, _⟩ | ⟨_, _, _, hxor⟩ | ⟨h2', _, _⟩
    · have hne : m' >>> 28 ≠ 3#32 := fun h => by rw [h] at h0'; cases h0'
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hg1; rw [hg1] at h0'; cases h0'
    · have h3 : m' >>> 28 = 3#32 := BitVec.eq_of_toNat_eq h3'
      rw [ite_eq_left_of_eq_true _ _ (eq_true h3)] at hg1; cases hg1
    · exact hxor
    · have hne : m' >>> 28 ≠ 3#32 := fun h => by rw [h] at h2'; cases h2'
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hg1; rw [hg1] at h2'; cases h2'
  · intro hg2 _
    rcases hsem with ⟨⟨h0', _⟩ | ⟨h3', _⟩, _⟩ | ⟨h1', _, _, _⟩ | ⟨_, _, hite⟩
    · have hne : m' >>> 28 ≠ 3#32 := fun h => by rw [h] at h0'; cases h0'
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hg2; rw [hg2] at h0'; cases h0'
    · have h3 : m' >>> 28 = 3#32 := BitVec.eq_of_toNat_eq h3'
      rw [ite_eq_left_of_eq_true _ _ (eq_true h3)] at hg2; cases hg2
    · have hne : m' >>> 28 ≠ 3#32 := fun h => by rw [h] at h1'; cases h1'
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hg2; rw [hg2] at h1'; cases h1'
    · exact hite

public theorem ev_gate_tag2_ite {maxA : Nat} {F_cur : List (List Nat)} {cv g_len g : Nat}
    {scr0 : List (BitVec 32)} {lhs0 mword : BitVec 32}
    (hg : CongGateAt maxA F_cur cv scr0 g_len g)
    (h0 : scr0[g]? = some lhs0) (h1 : scr0[g + 1]? = some mword)
    (htag : mword >>> 28 = 2#32) :
    congGateArity mword = 3 ∧
    IteGateDef (cnfOfClauses F_cur) lhs0.toNat (scr0[g + 2]?.getD 0#32).toNat
      (scr0[g + 3]?.getD 0#32).toNat (scr0[g + 4]?.getD 0#32).toNat := by
  obtain ⟨l', m', hl', hm', _, _, _, _, _, _, _, hsem⟩ := hg
  rcases Option.some.inj (hl'.symm.trans h0) with rfl
  rcases Option.some.inj (hm'.symm.trans h1) with rfl
  have h2 : (m' >>> 28).toNat = 2 := by rw [htag]; decide
  rcases hsem with ⟨⟨h0', _⟩ | ⟨h3', _⟩, _⟩ | ⟨ht, _⟩ | ⟨_, ha3, hite⟩
  · omega
  · omega
  · omega
  · exact ⟨ha3, hite⟩

public theorem ev_match_and_equiv {F_cur : List (List Nat)} {tmps scr0 : List (BitVec 32)}
    {lhs elhs : BitVec 32} {ent ha : Nat}
    (hand_eq : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      evalLitVal α lhs.toNat =
        (List.range ha).all (fun k => evalLitVal α (tmps[k]?.getD 0#32).toNat))
    (he0 : scr0[ent]? = some elhs)
    (hm_all : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      evalLitVal α (scr0[ent]?.getD 0#32).toNat =
        (List.range ha).all (fun k => evalLitVal α (tmps[k]?.getD 0#32).toNat)) :
    LitEquiv (cnfOfClauses F_cur) lhs.toNat elhs.toNat := by
  refine ev_litEquiv_of_eval fun α hα => ?_
  have hm' := hm_all α hα; rw [he0, Option.getD_some] at hm'; rw [hand_eq α hα, hm']

public theorem ev_hash_ite_equiv {F_cur : List (List Nat)} {elhs ec' et' ee' lhs : BitVec 32}
    {tmps : List (BitVec 32)} (htmp_ge3 : 3 ≤ tmps.length)
    (hite_s : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      evalLitVal α lhs.toNat =
        if evalLitVal α (tmps[0]?.getD 0#32).toNat
        then evalLitVal α (tmps[1]?.getD 0#32).toNat
        else evalLitVal α (tmps[2]?.getD 0#32).toNat)
    (hite_f : IteGateDef (cnfOfClauses F_cur) elhs.toNat ec'.toNat et'.toNat ee'.toNat)
    (hc0 : ec' = tmps[0]'(by omega)) (hc1 : et' = tmps[1]'(by omega))
    (hc2 : ee' = tmps[2]'(by omega)) :
    LitEquiv (cnfOfClauses F_cur) lhs.toNat elhs.toNat := by
  refine ev_litEquiv_of_eval fun α hα => ?_
  rw [hite_s α hα, iteGateDef_eval hα hite_f, hc0, hc1, hc2,
    List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
    List.getElem?_eq_getElem (by omega), Option.getD_some, Option.getD_some, Option.getD_some]

public theorem ev_egtype_cases {em htag : BitVec 32}
    (h : (if em >>> 28 = 3#32 then 0#32 else em >>> 28) = htag) :
    (htag = 0#32 → em >>> 28 = 0#32 ∨ em >>> 28 = 3#32) ∧
    (htag = 1#32 → em >>> 28 = 1#32) ∧
    (htag = 2#32 → em >>> 28 = 2#32) := by
  by_cases h3 : em >>> 28 = 3#32
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)] at h
    exact ⟨fun _ => Or.inr h3, fun h1 => (by rw [← h] at h1; cases h1),
      fun h2 => (by rw [← h] at h2; cases h2)⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)] at h
    exact ⟨fun h0 => Or.inl (h.trans h0), fun h1 => h.trans h1, fun h2 => h.trans h2⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
