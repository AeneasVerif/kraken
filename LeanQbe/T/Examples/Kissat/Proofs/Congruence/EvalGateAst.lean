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
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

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

public noncomputable abbrev evL2 {V : Ty → Type} {L : List Ty → Type} {a b r : Ty}
    (c : OpCode [a, b] [r]) (x : Arg V a) (y : Arg V b)
    (k : V r → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨c, (x, (y, ()))⟩ fun (z, ()) => k z

public noncomputable abbrev evCmp32 {V : Ty → Type} {L : List Ty → Type}
    (op : CmpOp) (x y : Arg V i32) (k : V .bool → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨.cmp op i32 .bool rfl, (x, (y, ()))⟩ fun (z, ()) => k z

public noncomputable abbrev evCmp64 {V : Ty → Type} {L : List Ty → Type}
    (op : CmpOp) (x y : Arg V i64) (k : V .bool → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨.cmp op i64 .bool rfl, (x, (y, ()))⟩ fun (z, ()) => k z

public noncomputable abbrev evLd32 {V : Ty → Type} {L : List Ty → Type}
    (arr : V i64) (idx : V i32) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨.zext 32 64, (.var idx, ())⟩ fun (a, ()) =>
  .let_ ⟨.mul i64, (.var a, (.imm 4, ()))⟩ fun (b, ()) =>
  .let_ ⟨.add i64, (.var arr, (.var b, ()))⟩ fun (c, ()) =>
  .load i32 (.var c) k

public noncomputable abbrev evLdK32 {V : Ty → Type} {L : List Ty → Type}
    (arr : V i64) (imm : BitVec 32) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨.sext 32 64, (.imm imm, ())⟩ fun (a, ()) =>
  .let_ ⟨.mul i64, (.var a, (.imm 4, ()))⟩ fun (b, ()) =>
  .let_ ⟨.add i64, (.var arr, (.var b, ()))⟩ fun (c, ()) =>
  .load i32 (.var c) k

public noncomputable abbrev evLd8 {V : Ty → Type} {L : List Ty → Type}
    (arr : V i64) (idx : V i32) (k : V i8 → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨.zext 32 64, (.var idx, ())⟩ fun (a, ()) =>
  .let_ ⟨.add i64, (.var arr, (.var a, ()))⟩ fun (b, ()) =>
  .load i8 (.var b) k

public noncomputable abbrev evSgn0 {V : Ty → Type} {L : List Ty → Type}
    (op : CmpOp) (x : V i8) (k : V .bool → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun (a, ()) =>
  .let_ ⟨.sext 8 32, (.var x, ())⟩ fun (b, ()) =>
  .let_ ⟨.sext 8 32, (.var a, ())⟩ fun (c, ()) =>
  .let_ ⟨.cmp op i32 .bool rfl, (.var b, (.var c, ()))⟩ fun (d, ()) => k d

@[expose] public noncomputable def evAddBinStepExpr {V : Ty → Type} {L : List Ty → Type}
    (h ld3 : V i64) (lhs : V i32) (imm : BitVec 32) (ch_in : Arg V .bool)
    (k : V .bool → Expr V L [i64]) : Expr V L [i64] :=
  evL2 (.xor i32) (.var lhs) (.imm 1) fun vx =>
  evLdK32 ld3 imm fun ldx =>
  .call "kissat_new_binary_clause" (as := [i64, i32, i32]) (bs := [i64])
    (.var h, (.var vx, (.var ldx, ()))) fun (rb, ()) =>
  evCmp64 .eq (.var rb) (.imm 20) fun v20 =>
  .jnz (.var v20) (.ret (.imm 2, ())) (
  .group (sig := [[.bool]]) (fun (_Jg1, ()) => .cons (fun (ch', ()) => k ch') .nil)
    fun (Jg1, ()) =>
  evCmp64 .eq (.var rb) (.imm 2) fun v2 => .jnz (.var v2) (
  evL2 (.add i64) (.var h) (.imm 760) fun vo => .store (t := i64) (.imm 1) (.var vo) (
  evL2 (.add i64) (.var h) (.imm 1136) fun va => .store (t := i64) (.imm 1) (.var va) (
  .jump Jg1 (ch_in, ()) )) ) (
  .group (sig := [[.bool]]) (fun (_Jg2, ()) =>
    .cons (fun (ch'', ()) => .jump Jg1 (.var ch'', ())) .nil) fun (Jg2, ()) =>
  evCmp64 .eq (.var rb) (.imm 1) fun v1 => .jnz (.var v1) (
  .call "kissat_dense_propagate" (as := [i64]) (bs := [.bool]) (.var h, ()) fun (rp, ()) =>
  .jnz (.var rp) (.jump Jg2 (.imm true, ())) (.ret (.imm 2, ())) ) (
  .jump Jg2 (ch_in, ()) ) ) )

@[expose] public noncomputable def evAddBinStepVoidExpr {V : Ty → Type} {L : List Ty → Type}
    (h ld3 : V i64) (lhs : V i32) (imm : BitVec 32)
    (k : Expr V L [i64]) : Expr V L [i64] :=
  evL2 (.xor i32) (.var lhs) (.imm 1) fun vx =>
  evLdK32 ld3 imm fun ldx =>
  .call "kissat_new_binary_clause" (as := [i64, i32, i32]) (bs := [i64])
    (.var h, (.var vx, (.var ldx, ()))) fun (rb, ()) =>
  evCmp64 .eq (.var rb) (.imm 20) fun v20 =>
  .jnz (.var v20) (.ret (.imm 2, ())) (
  .group (sig := [[]]) (fun (_Jg1, ()) => .cons (fun () => k) .nil)
    fun (Jg1, ()) =>
  evCmp64 .eq (.var rb) (.imm 2) fun v2 => .jnz (.var v2) (
  evL2 (.add i64) (.var h) (.imm 760) fun vo => .store (t := i64) (.imm 1) (.var vo) (
  evL2 (.add i64) (.var h) (.imm 1136) fun va => .store (t := i64) (.imm 1) (.var va) (
  .jump Jg1 () )) ) (
  evCmp64 .eq (.var rb) (.imm 1) fun v1 => .jnz (.var v1) (
  .call "kissat_dense_propagate" (as := [i64]) (bs := [.bool]) (.var h, ()) fun (rp, ()) =>
  .jnz (.var rp) (.jump Jg1 ()) (.ret (.imm 2, ())) ) (
  .jump Jg1 () ) ) )

@[expose] public noncomputable def evUnitExpr {V : Ty → Type} {L : List Ty → Type}
    (h : V i64) (lit next_ep : V i32) (chgVal : Arg V .bool)
    (k : V .bool → Expr V L [i64]) : Expr V L [i64] :=
  .call "kissat_congruence_unit_fold" (as := [i64, i32, i32]) (bs := [i64])
    (.var h, (.var lit, (.var next_ep, ()))) fun (r, ()) =>
  .let_ ⟨.cmp .eq i64 .bool rfl, (.var r, (.imm 2, ()))⟩ fun (v2, ()) =>
  .jnz (.var v2) (.ret (.imm 2, ())) (
    .group (sig := [[.bool]]) (fun (_J, ()) => .cons (fun (p, ()) => k p) .nil) fun (J, ()) =>
      .let_ ⟨.cmp .eq i64 .bool rfl, (.var r, (.imm 1, ()))⟩ fun (v1, ()) =>
      .jnz (.var v1) (.jump J (.imm true, ())) (.jump J (chgVal, ())))

@[expose] public noncomputable def evEquivExpr {V : Ty → Type} {L : List Ty → Type}
    (h ctrl_off : V i64) (a b next_ep : V i32) (chgVal : Arg V .bool)
    (k : V .bool → Expr V L [i64]) : Expr V L [i64] :=
  .call "kissat_congruence_eval_equiv" (as := [i64, i32, i32, i32, i64]) (bs := [i64])
    (.var h, (.var a, (.var b, (.var next_ep, (.var ctrl_off, ()))))) fun (r, ()) =>
  .let_ ⟨.cmp .eq i64 .bool rfl, (.var r, (.imm 2, ()))⟩ fun (v2, ()) =>
  .jnz (.var v2) (.ret (.imm 2, ())) (
    .group (sig := [[.bool]]) (fun (_J, ()) => .cons (fun (p, ()) => k p) .nil) fun (J, ()) =>
      .let_ ⟨.cmp .eq i64 .bool rfl, (.var r, (.imm 1, ()))⟩ fun (v1, ()) =>
      .jnz (.var v1) (.jump J (.imm true, ())) (.jump J (chgVal, ())))

@[expose] public noncomputable def evFinishExpr {V : Ty → Type} {L : List Ty → Type}
    (h g ld1 ld3 : V i64) (lhs : V i32) (v227 ite_rw_and chg keep : V .bool) :
    Expr V L [i64] :=
  .group (sig := [[.bool]]) (fun (_J537, ()) => .cons (fun (p537, ()) =>
  evL2 (.add i64) (.var h) (.imm 1024) fun v637 => .load i64 (.var v637) fun ld638 =>
  evCmp64 .ne (.var ld638) (.imm 0) fun v639 => .jnz (.var v639) (.ret (.imm 2, ())) (
  .group (sig := [[i64]]) (fun (_J640, ()) => .cons (fun (p640, ()) =>
  .group (sig := [[i64]]) (fun (_J740, ()) => .cons (fun (p740, ()) =>
  evL2 (.or i64) (.var p640) (.var p740) fun v840 => .ret (.var v840, ()) ) .nil)
    fun (J740, ()) =>
  .jnz (.var keep) (.jump J740 (.imm 4, ())) (.jump J740 (.imm 0, ())) ) .nil)
    fun (J640, ()) =>
  .jnz (.var p537) (.jump J640 (.imm 1, ())) (.jump J640 (.imm 0, ())) ) ) .nil)
    fun (J537, ()) =>
  .jnz (.var keep) (
    .group (sig := [[.bool]]) (fun (_J538, ()) => .cons (fun (p538, ()) =>
      .jump J537 (.var p538, ())) .nil) fun (J538, ()) =>
    .jnz (.var ite_rw_and) (
      .jnz (.var v227) (.jump J538 (.var chg, ())) (
        evAddBinStepExpr h ld3 lhs 0 (.var chg) fun p546 =>
        evAddBinStepExpr h ld3 lhs 1 (.var p546) fun p653 =>
        .jump J538 (.var p653, ())) ) (
      .jump J538 (.var chg, ())) ) (
    evL2 (.add i64) (.var g) (.imm 1) fun v538 =>
    evL2 (.mul i64) (.var v538) (.imm 4) fun v539 =>
    evL2 (.add i64) (.var ld1) (.var v539) fun v540 =>
    evL2 (.add i64) (.var g) (.imm 1) fun v541 =>
    evL2 (.mul i64) (.var v541) (.imm 4) fun v542 =>
    evL2 (.add i64) (.var ld1) (.var v542) fun v543 =>
    .load i32 (.var v543) fun ld544 =>
    evL2 (.or i32) (.var ld544) (.imm 67108864) fun v545 =>
    .store (t := i32) (.var v545) (.var v540) ( .jump J537 (.var chg, ()) ) )

@[expose] public noncomputable def evHashExpr {V : Ty → Type} {L : List Ty → Type}
    (h g ht_off ht_sz ctrl_off ld1 ld3 v436 : V i64)
    (next_ep p334_0 p334_1 p334_2 : V i32)
    (p334_3 p334_4 _p334_5 : V .bool) (J437 : L [.bool, .bool]) : Expr V L [i64] :=
  .jnz (.var p334_3) (
    evL2 (.add i64) (.var h) (.imm 1024) fun v438 =>
    .load i64 (.var v438) fun ld439 =>
    evCmp64 .eq (.var ld439) (.imm 0) fun v440 => .jnz (.var v440) (
    .let_ ⟨.zext 32 64, (.var p334_1, ())⟩ fun (v441, ()) =>
    evL2 (.mul i64) (.var v441) (.imm 2654435761) fun v442 =>
    .let_ ⟨.zext 32 64, (.var p334_2, ())⟩ fun (v443, ()) =>
    evL2 (.add i64) (.var v442) (.var v443) fun v444 =>
    .group (sig := [[i64, i32]]) (fun (J445, ()) => .cons (fun (p445_0, (p445_1, ())) =>
    evCmp32 .ult (.var p445_1) (.var p334_2) fun v545 => .jnz (.var v545) (
    evL2 (.mul i64) (.var p445_0) (.imm 2246822519) fun v546 =>
    evLd32 ld3 p445_1 fun ld550 =>
    .let_ ⟨.zext 32 64, (.var ld550, ())⟩ fun (v551, ()) =>
    evL2 (.add i64) (.var v546) (.var v551) fun v552 =>
    evL2 (.add i64) (.var v552) (.imm 1) fun v553 =>
    evL2 (.add i32) (.var p445_1) (.imm 1) fun v554 =>
    .jump J445 (.var v553, (.var v554, ())) ) (
    evL2 (.sub i64) (.var ht_sz) (.imm 1) fun v546 =>
    evL2 (.and i64) (.var p445_0) (.var v546) fun v547 =>
    .group (sig := [[.bool, .bool, i64, i64, .bool, i64]])
      (fun (_J548, ()) => .cons (fun (p548_0, (p548_1, (_p2, (_p3, (_p4, (_p5, ())))))) =>
        .jump J437 (.var p548_0, (.var p548_1, ()))) .nil) fun (J548, ()) =>
    .group (sig := [[i64, i64, .bool, i64]])
      (fun (J549, ()) => .cons (fun (p549_0, (p549_1, (p549_2, (p549_3, ())))) =>
    evCmp64 .ult (.var p549_1) (.var ht_sz) fun v649 => .jnz (.var v649) (
    evL2 (.add i64) (.var ht_off) (.var p549_0) fun v650 =>
    evL2 (.mul i64) (.var v650) (.imm 4) fun v651 =>
    evL2 (.add i64) (.var ld1) (.var v651) fun v652 =>
    .load i32 (.var v652) fun ld653 =>
    evCmp32 .eq (.var ld653) (.imm 4294967295) fun v654 => .jnz (.var v654) (
    .group (sig := [[]]) (fun (_J655, ()) => .cons (fun () =>
      .jump J548 (.var p334_4, (.imm true, (.var p549_0, (.var p549_1, (.var p549_2,
        (.var p549_3, ()))))))) .nil) fun (J655, ()) =>
    .jnz (.var p549_2) (.jump J655 ()) (
    .group (sig := [[]]) (fun (_J656, ()) => .cons (fun () => .jump J655 ()) .nil)
      fun (J656, ()) =>
    evCmp64 .ne (.var p549_3) (.imm 0xFFFFFFFFFFFFFFFF) fun v657 => .jnz (.var v657) (
    evL2 (.add i64) (.var ht_off) (.var p549_3) fun v658 =>
    evL2 (.mul i64) (.var v658) (.imm 4) fun v659 =>
    evL2 (.add i64) (.var ld1) (.var v659) fun v660 =>
    .let_ ⟨.trunc 64 32, (.var g, ())⟩ fun (v661, ()) =>
    .store (t := i32) (.var v661) (.var v660) (.jump J656 ()) ) (
    .group (sig := [[]]) (fun (_J658, ()) => .cons (fun () => .jump J656 ()) .nil)
      fun (J658, ()) =>
    evL2 (.add i64) (.var h) (.imm 1144) fun v659 =>
    .load i64 (.var v659) fun ld660 =>
    evCmp64 .ult (.var ld660) (.var v436) fun v661 => .jnz (.var v661) (
    evL2 (.add i64) (.var ht_off) (.var p549_0) fun v662 =>
    evL2 (.mul i64) (.var v662) (.imm 4) fun v663 =>
    evL2 (.add i64) (.var ld1) (.var v663) fun v664 =>
    .let_ ⟨.trunc 64 32, (.var g, ())⟩ fun (v665, ()) =>
    .store (t := i32) (.var v665) (.var v664) (
    evL2 (.add i64) (.var h) (.imm 1144) fun v666 =>
    .load i64 (.var v666) fun ld667 =>
    evL2 (.add i64) (.var ld667) (.imm 1) fun v668 =>
    evL2 (.add i64) (.var h) (.imm 1144) fun v669 =>
    .store (t := i64) (.var v668) (.var v669) (.jump J658 ()) ) ) (.jump J658 ()) ) ) ) (
    evCmp32 .eq (.var ld653) (.imm 4294967294) fun v655 => .jnz (.var v655) (
    .group (sig := [[i64]]) (fun (_J656, ()) => .cons (fun (p656_0, ()) =>
    evL2 (.add i64) (.var p549_0) (.imm 1) fun v756 =>
    evL2 (.sub i64) (.var ht_sz) (.imm 1) fun v757 =>
    evL2 (.and i64) (.var v756) (.var v757) fun v758 =>
    evL2 (.add i64) (.var p549_1) (.imm 1) fun v759 =>
    .jump J549 (.var v758, (.var v759, (.var p549_2, (.var p656_0, ())))) ) .nil)
      fun (J656, ()) =>
    evCmp64 .eq (.var p549_3) (.imm 0xFFFFFFFFFFFFFFFF) fun v657 =>
    .jnz (.var v657) (.jump J656 (.var p549_0, ())) (.jump J656 (.var p549_3, ())) ) (
    .let_ ⟨.trunc 64 32, (.var g, ())⟩ fun (v656, ()) =>
    evCmp32 .eq (.var ld653) (.var v656) fun v657 => .jnz (.var v657) (
    evL2 (.add i64) (.var p549_0) (.imm 1) fun v658 =>
    evL2 (.sub i64) (.var ht_sz) (.imm 1) fun v659 =>
    evL2 (.and i64) (.var v658) (.var v659) fun v660 =>
    evL2 (.add i64) (.var p549_1) (.imm 1) fun v661 =>
    .jump J549 (.var v660, (.var v661, (.imm true, (.var p549_3, ())))) ) (
    .let_ ⟨.zext 32 64, (.var ld653, ())⟩ fun (v658, ()) =>
    evL2 (.add i64) (.var v658) (.imm 1) fun v659 =>
    evL2 (.mul i64) (.var v659) (.imm 4) fun v660 =>
    evL2 (.add i64) (.var ld1) (.var v660) fun v661 =>
    .load i32 (.var v661) fun ld662 =>
    evL2 (.and i32) (.var ld662) (.imm 67108864) fun v663 =>
    evCmp32 .ne (.var v663) (.imm 0) fun v664 => .jnz (.var v664) (
    evL2 (.add i64) (.var ht_off) (.var p549_0) fun v665 =>
    evL2 (.mul i64) (.var v665) (.imm 4) fun v666 =>
    evL2 (.add i64) (.var ld1) (.var v666) fun v667 =>
    .store (t := i32) (.imm 4294967294) (.var v667) (
    .group (sig := [[i64]]) (fun (_J668, ()) => .cons (fun (p668_0, ()) =>
    evL2 (.add i64) (.var p549_0) (.imm 1) fun v768 =>
    evL2 (.sub i64) (.var ht_sz) (.imm 1) fun v769 =>
    evL2 (.and i64) (.var v768) (.var v769) fun v770 =>
    evL2 (.add i64) (.var p549_1) (.imm 1) fun v771 =>
    .jump J549 (.var v770, (.var v771, (.var p549_2, (.var p668_0, ())))) ) .nil)
      fun (J668, ()) =>
    evCmp64 .eq (.var p549_3) (.imm 0xFFFFFFFFFFFFFFFF) fun v669 =>
    .jnz (.var v669) (.jump J668 (.var p549_0, ())) (.jump J668 (.var p549_3, ())) ) ) (
    evL2 (.lshr i32) (.var ld662) (.imm 28) fun v665 =>
    .group (sig := [[i32]]) (fun (_J666, ()) => .cons (fun (p666_0, ()) =>
    .group (sig := [[.bool, .bool]]) (fun (_J766, ()) => .cons (fun (_p0, (_p1, ())) =>
    evL2 (.add i64) (.var p549_0) (.imm 1) fun v866 =>
    evL2 (.sub i64) (.var ht_sz) (.imm 1) fun v867 =>
    evL2 (.and i64) (.var v866) (.var v867) fun v868 =>
    evL2 (.add i64) (.var p549_1) (.imm 1) fun v869 =>
    .jump J549 (.var v868, (.var v869, (.var p549_2, (.var p549_3, ())))) ) .nil)
      fun (J766, ()) =>
    evCmp32 .eq (.var p666_0) (.var p334_1) fun v767 => .jnz (.var v767) (
    evLd32 ld1 ld653 fun ld771 =>
    .group (sig := [[.bool, i32]]) (fun (_J772, ()) => .cons (fun (p772_0, (p772_1, ())) =>
    .jnz (.var p772_0) (
    evEquivExpr h ctrl_off p334_0 p772_1 next_ep (.var p334_4) fun p974_0 =>
    .jump J548 (.var p974_0, (.imm false, (.var p549_0, (.var p549_1, (.var p549_2,
      (.var p549_3, ())))))) ) ( .jump J766 (.var p334_4, (.imm true, ())) ) ) .nil)
      fun (J772, ()) =>
    evCmp32 .eq (.var p334_1) (.imm 0) fun v773 => .jnz (.var v773) (
    .call "kissat_congruence_match_and" (as := [i64, i32, i32, .bool]) (bs := [.bool])
      (.var h, (.var ld653, (.var p334_2, (.imm true, ())))) fun (r774, ()) =>
    .jump J772 (.var r774, (.var ld771, ())) ) (
    .group (sig := [[.bool, i32]]) (fun (_J774, ()) => .cons (fun (p774_0, (p774_1, ())) =>
    .jump J772 (.var p774_0, (.var p774_1, ())) ) .nil) fun (J774, ()) =>
    evCmp32 .eq (.var p334_1) (.imm 1) fun v775 => .jnz (.var v775) (
    .call "kissat_congruence_match_xor" (as := [i64, i32, i32, .bool]) (bs := [i32])
      (.var h, (.var ld653, (.var p334_2, (.imm true, ())))) fun (r776, ()) =>
    .group (sig := [[.bool, i32]]) (fun (_J777, ()) => .cons (fun (p777_0, (p777_1, ())) =>
    .jump J774 (.var p777_0, (.var p777_1, ())) ) .nil) fun (J777, ()) =>
    evCmp32 .ne (.var r776) (.imm 4294967295) fun v778 =>
    .jnz (.var v778) (.jump J777 (.imm true, (.var r776, ())))
      (.jump J777 (.imm false, (.var ld771, ()))) ) (
    .group (sig := [[.bool]]) (fun (_J776, ()) => .cons (fun (p776_0, ()) =>
    .jump J774 (.var p776_0, (.var ld771, ())) ) .nil) fun (J776, ()) =>
    evCmp32 .eq (.var p334_1) (.imm 2) fun v777 => .jnz (.var v777) (
    evL2 (.and i32) (.var ld662) (.imm 255) fun v778 =>
    evCmp32 .eq (.var v778) (.imm 3) fun v779 => .jnz (.var v779) (
    .let_ ⟨.zext 32 64, (.var ld653, ())⟩ fun (v780, ()) =>
    evL2 (.add i64) (.var v780) (.imm 2) fun v781 =>
    evL2 (.mul i64) (.var v781) (.imm 4) fun v782 =>
    evL2 (.add i64) (.var ld1) (.var v782) fun v783 => .load i32 (.var v783) fun ld784 =>
    .let_ ⟨.zext 32 64, (.var ld653, ())⟩ fun (v785, ()) =>
    evL2 (.add i64) (.var v785) (.imm 3) fun v786 =>
    evL2 (.mul i64) (.var v786) (.imm 4) fun v787 =>
    evL2 (.add i64) (.var ld1) (.var v787) fun v788 => .load i32 (.var v788) fun ld789 =>
    .let_ ⟨.zext 32 64, (.var ld653, ())⟩ fun (v790, ()) =>
    evL2 (.add i64) (.var v790) (.imm 4) fun v791 =>
    evL2 (.mul i64) (.var v791) (.imm 4) fun v792 =>
    evL2 (.add i64) (.var ld1) (.var v792) fun v793 => .load i32 (.var v793) fun ld794 =>
    .group (sig := [[.bool]]) (fun (_J795, ()) => .cons (fun (p795_0, ()) =>
    .jump J776 (.var p795_0, ())) .nil) fun (J795, ()) =>
    evLdK32 ld3 0 fun ld799 => evCmp32 .eq (.var ld784) (.var ld799) fun v800 =>
    .jnz (.var v800) (
    evLdK32 ld3 1 fun ld804 => evCmp32 .eq (.var ld789) (.var ld804) fun v805 =>
    .jnz (.var v805) (
    evLdK32 ld3 2 fun ld809 => evCmp32 .eq (.var ld794) (.var ld809) fun v810 =>
    .jnz (.var v810) (.jump J795 (.imm true, ())) (.jump J795 (.imm false, ())) )
      (.jump J795 (.imm false, ())) ) (.jump J795 (.imm false, ())) )
      (.jump J776 (.imm false, ())) ) (.jump J776 (.imm false, ())) ) ) )
      (.jump J766 (.var p334_4, (.imm true, ()))) ) .nil) fun (J666, ()) =>
    evCmp32 .eq (.var v665) (.imm 3) fun v667 =>
    .jnz (.var v667) (.jump J666 (.imm 0, ())) (.jump J666 (.var v665, ())) ) ) ) ) ) (
    .jump J548 (.var p334_4, (.imm true, (.var p549_0, (.var p549_1, (.var p549_2,
      (.var p549_3, ())))))) ) ) .nil) fun (J549, ()) =>
    .jump J549 (.var v547, (.imm 0, (.imm false, (.imm 0xFFFFFFFFFFFFFFFF, ())))) ) )
    .nil) fun (J445, ()) => .jump J445 (.var v444, (.imm 0, ())) )
    (.jump J437 (.var p334_4, (.imm false, ()))) )
    (.jump J437 (.var p334_4, (.imm false, ())))

@[expose] public noncomputable def evSubstElseIfExpr {V : Ty → Type} {L : List Ty → Type}
    (r mode dst : V i32) (J : L [i32]) : Expr V L [i64] :=
  evCmp32 .eq (.var r) (.var mode) fun v1 =>
  .jnz (.var v1) (.jump J (.var dst, ())) (
  .group (sig := [[i32]]) (fun (_J1, ()) => .cons (fun (p1, ()) =>
    .jump J (.var p1, ())) .nil) fun (J1, ()) =>
  evL2 (.xor i32) (.var mode) (.imm 1) fun v2 =>
  evCmp32 .eq (.var r) (.var v2) fun v3 =>
  .jnz (.var v3)
    (evL2 (.xor i32) (.var dst) (.imm 1) fun v4 => .jump J1 (.var v4, ()))
    (.jump J1 (.var r, ())) )

@[expose] public noncomputable def evSubstIsSimpExpr {V : Ty → Type} {L : List Ty → Type}
    (is_simp : V .bool) (r mode dst : V i32) (J : L [i32]) : Expr V L [i64] :=
  .jnz (.var is_simp) (.jump J (.var r, ())) (
  .group (sig := [[i32]]) (fun (_J1, ()) => .cons (fun (p1, ()) =>
    .jump J (.var p1, ())) .nil) fun (J1, ()) =>
  evSubstElseIfExpr r mode dst J1 )

@[expose] public noncomputable def evTag0Expr {V : Ty → Type} {L : List Ty → Type}
    (h g ctrl_off ld1 ld3 ld5 : V i64)
    (next_ep p16_0 p116_0 p233_0 ld8 ld225 ld232 : V i32) (v228 : V .bool)
    (J541 : L [i32, i32, i32, .bool, .bool, .bool]) : Expr V L [i64] :=
  .group (sig := [[.bool, .bool, i32, i32]])
    (fun (_J543, ()) => .cons (fun (p543_0, (p543_1, (p543_2, (_p543_3, ())))) =>
  .group (sig := [[i32, .bool, .bool, .bool]])
    (fun (_J643, ()) => .cons (fun (p643_0, (p643_1, (p643_2, (_p643_3, ())))) =>
  .jump J541 (.var ld8, (.var p116_0, (.var p643_0, (.var p643_1, (.var p643_2,
    (.imm false, ())))))) )
    .nil) fun (J643, ()) =>
  .group (sig := [[]]) (fun (_J644, ()) => .cons (fun () =>
  evL2 (.xor i32) (.var ld8) (.imm 1) fun v744 =>
  evUnitExpr h v744 next_ep (.imm false) fun p747 =>
  .jump J643 (.var p233_0, (.imm false, (.var p747, (.var p543_1, ())))) ) .nil) fun (J644, ()) =>
  .jnz (.var p543_0) (.jump J644 ()) (
  .jnz (.var p543_1) (.jump J644 ()) (
  .group (sig := [[i32, .bool, .bool, .bool]])
    (fun (_J645, ()) => .cons (fun (p645_0, (p645_1, (p645_2, (p645_3, ())))) =>
  .jump J643 (.var p645_0, (.var p645_1, (.var p645_2, (.var p645_3, ())))) ) .nil)
    fun (J645, ()) =>
  evCmp32 .eq (.var p543_2) (.imm 0) fun v646 => .jnz (.var v646) (
  evUnitExpr h ld8 next_ep (.imm false) fun p649 =>
  .jump J645 (.var p233_0, (.imm false, (.var p649, (.var p543_1, ())))) ) (
  .group (sig := [[]]) (fun (_J647, ()) => .cons (fun () =>
  .group (sig := [[.bool, i32, i32]])
    (fun (_J747, ()) => .cons (fun (p747_0, (p747_1, (_p747_2, ()))) =>
  .group (sig := [[i32, .bool, .bool]])
    (fun (_J847, ()) => .cons (fun (p847_0, (p847_1, (p847_2, ()))) =>
  .jump J645 (.var p847_0, (.var p847_1, (.var p847_2, (.var p747_0, ())))) ) .nil)
    fun (J847, ()) =>
  .jnz (.var p747_0) (
  evL2 (.xor i32) (.var ld8) (.imm 1) fun v848 =>
  evUnitExpr h v848 next_ep (.imm false) fun p851 =>
  .jump J847 (.var p233_0, (.imm false, (.var p851, ()))) ) (
  .group (sig := [[i32, .bool, .bool]])
    (fun (_J848, ()) => .cons (fun (p848_0, (p848_1, (p848_2, ()))) =>
  .jump J847 (.var p848_0, (.var p848_1, (.var p848_2, ()))) ) .nil) fun (J848, ()) =>
  evCmp32 .eq (.var p747_1) (.imm 1) fun v849 => .jnz (.var v849) (
  evLdK32 ld3 0 fun ld853 =>
  evEquivExpr h ctrl_off ld8 ld853 next_ep (.imm false) fun p856 =>
  .jump J848 (.var p233_0, (.imm false, (.var p856, ()))) ) (
  .group (sig := [[i32]]) (fun (J850, ()) => .cons (fun (p850_0, ()) =>
  evCmp32 .ult (.var p850_0) (.var p747_1) fun v950 => .jnz (.var v950) (
  evL2 (.add i64) (.var g) (.imm 2) fun v951 =>
  .let_ ⟨.zext 32 64, (.var p850_0, ())⟩ fun (v952, ()) =>
  evL2 (.add i64) (.var v951) (.var v952) fun v953 =>
  evL2 (.mul i64) (.var v953) (.imm 4) fun v954 =>
  evL2 (.add i64) (.var ld1) (.var v954) fun v955 =>
  evLd32 ld3 p850_0 fun ld959 =>
  .store (t := i32) (.var ld959) (.var v955) (
  evL2 (.add i32) (.var p850_0) (.imm 1) fun v960 => .jump J850 (.var v960, ()) ) ) (
  .group (sig := [[i32]]) (fun (J951, ()) => .cons (fun (p951_0, ()) =>
  evCmp32 .ult (.var p951_0) (.var p16_0) fun v1051 => .jnz (.var v1051) (
  evL2 (.add i64) (.var g) (.imm 2) fun v1052 =>
  .let_ ⟨.zext 32 64, (.var p951_0, ())⟩ fun (v1053, ()) =>
  evL2 (.add i64) (.var v1052) (.var v1053) fun v1054 =>
  evL2 (.mul i64) (.var v1054) (.imm 4) fun v1055 =>
  evL2 (.add i64) (.var ld1) (.var v1055) fun v1056 =>
  .store (t := i32) (.imm 4294967295) (.var v1056) (
  evL2 (.add i32) (.var p951_0) (.imm 1) fun v1057 => .jump J951 (.var v1057, ()) ) ) (
  .jump J848 (.var p747_1, (.imm true, (.imm false, ()))) ) ) .nil) fun (J951, ()) =>
  .jump J951 (.var p850_0, ()) ) ) .nil) fun (J850, ()) =>
  .jump J850 (.imm 0, ()) ) ) ) .nil) fun (J747, ()) =>
  .group (sig := [[i32, i32]]) (fun (J748, ()) => .cons (fun (p748_0, (p748_1, ())) =>
  evCmp32 .ult (.var p748_1) (.var p543_2) fun v848 => .jnz (.var v848) (
  evLd32 ld3 p748_1 fun ld852 =>
  evL2 (.add i32) (.var p748_1) (.imm 1) fun v853 =>
  .group (sig := [[.bool]]) (fun (_J854, ()) => .cons (fun (_p854_0, ()) =>
  .let_ ⟨.zext 32 64, (.var p748_0, ())⟩ fun (v954, ()) =>
  evL2 (.mul i64) (.var v954) (.imm 4) fun v955 =>
  evL2 (.add i64) (.var ld3) (.var v955) fun v956 =>
  .store (t := i32) (.var ld852) (.var v956) (
  evL2 (.add i32) (.var p748_0) (.imm 1) fun v957 =>
  .jump J748 (.var v957, (.var v853, ())) ) ) .nil) fun (J854, ()) =>
  evCmp32 .ugt (.var p748_0) (.imm 0) fun v855 => .jnz (.var v855) (
  evL2 (.sub i32) (.var p748_0) (.imm 1) fun v856 =>
  evLd32 ld3 v856 fun ld860 =>
  evCmp32 .eq (.var ld852) (.var ld860) fun v861 =>
  .jnz (.var v861) (.jump J748 (.var p748_0, (.var v853, ()))) (
  evL2 (.xor i32) (.var ld860) (.imm 1) fun v862 =>
  evCmp32 .eq (.var ld852) (.var v862) fun v863 =>
  .jnz (.var v863) (.jump J747 (.imm true, (.var p748_0, (.var v853, ()))))
    (.jump J854 (.var p543_1, ())) ) ) (.jump J854 (.var p543_1, ())) ) (
  .jump J747 (.var p543_1, (.var p748_0, (.var p748_1, ()))) ) ) .nil)
    fun (J748, ()) => .jump J748 (.imm 0, (.imm 0, ())) ) .nil) fun (J647, ()) =>
  .jnz (.var v228) (.jump J647 ()) (
  evCmp32 .ugt (.var p543_2) (.imm 1) fun v648 => .jnz (.var v648) (
  .call "kissat_sort_u32" (as := [i64, i32]) (bs := []) (.var ld3, (.var p543_2, ())) fun () =>
  .jump J647 () ) (.jump J647 ()) ) ) ) ) ) .nil) fun (J543, ()) =>
  .group (sig := [[i32, i32]]) (fun (J544, ()) => .cons (fun (p544_0, (p544_1, ())) =>
  evCmp32 .ult (.var p544_1) (.var p233_0) fun v644 => .jnz (.var v644) (
  evLd32 ld3 p544_1 fun ld648 =>
  .group (sig := [[i32]]) (fun (_J649, ()) => .cons (fun (p649_0, ()) =>
  .group (sig := [[]]) (fun (_J749, ()) => .cons (fun () =>
  evLd8 ld5 p649_0 fun ld851 => evSgn0 .slt ld851 fun v855 =>
  .jnz (.var v855) (.jump J543 (.imm true, (.imm false, (.var p544_0, (.var p544_1, ()))))) (
  .group (sig := [[i32]]) (fun (_J856, ()) => .cons (fun (p856_0, ()) =>
  evL2 (.add i32) (.var p544_1) (.imm 1) fun v956 => .jump J544 (.var p856_0, (.var v956, ())) )
    .nil) fun (J856, ()) =>
  evSgn0 .eq ld851 fun v860 => .jnz (.var v860) (
  .let_ ⟨.zext 32 64, (.var p544_0, ())⟩ fun (v861, ()) =>
  evL2 (.mul i64) (.var v861) (.imm 4) fun v862 =>
  evL2 (.add i64) (.var ld3) (.var v862) fun v863 =>
  .store (t := i32) (.var p649_0) (.var v863) (
  evL2 (.add i32) (.var p544_0) (.imm 1) fun v864 => .jump J856 (.var v864, ()) ) )
    (.jump J856 (.var p544_0, ())) ) ) .nil) fun (J749, ()) =>
  .jnz (.var v228) (.jump J749 ()) (
  evL2 (.xor i32) (.var ld8) (.imm 1) fun v750 =>
  evCmp32 .eq (.var p649_0) (.var v750) fun v751 =>
  .jnz (.var v751) (.jump J543 (.imm false, (.imm true, (.var p544_0, (.var p544_1, ())))))
    (.jump J749 ()) ) ) .nil) fun (J649, ()) =>
  evSubstIsSimpExpr v228 ld648 ld225 ld232 J649 ) (
  .jump J543 (.imm false, (.imm false, (.var p544_0, (.var p544_1, ())))) ) ) .nil)
    fun (J544, ()) => .jump J544 (.imm 0, (.imm 0, ()))

@[expose] public noncomputable def evTag1DedupExpr {V : Ty → Type} {L : List Ty → Type}
    (h g ctrl_off ld1 ld3 : V i64) (next_ep p16_0 p116_0 p233_0 v649 p548_1 : V i32)
    (v228 : V .bool) (J543 : L [i32, i32, i32, .bool, .bool, .bool]) : Expr V L [i64] :=
  .group (sig := [[]]) (fun (_J652, ()) => .cons (fun () =>
  .group (sig := [[i32, i32]]) (fun (J752, ()) => .cons (fun (p752_0, (p752_1, ())) =>
  evCmp32 .ult (.var p752_0) (.var p548_1) fun v852 => .jnz (.var v852) (
  .group (sig := [[i32, i32]]) (fun (_J853, ()) => .cons (fun (p853_0, (p853_1, ())) =>
  .jump J752 (.var p853_0, (.var p853_1, ())) ) .nil) fun (J853, ()) =>
  .group (sig := [[]]) (fun (_J854, ()) => .cons (fun () =>
  .let_ ⟨.zext 32 64, (.var p752_1, ())⟩ fun (v954, ()) =>
  evL2 (.mul i64) (.var v954) (.imm 4) fun v955 =>
  evL2 (.add i64) (.var ld3) (.var v955) fun v956 =>
  evLd32 ld3 p752_0 fun ld960 => .store (t := i32) (.var ld960) (.var v956) (
  evL2 (.add i32) (.var p752_1) (.imm 1) fun v961 =>
  evL2 (.add i32) (.var p752_0) (.imm 1) fun v962 =>
  .jump J853 (.var v962, (.var v961, ())) ) ) .nil) fun (J854, ()) =>
  evL2 (.add i32) (.var p752_0) (.imm 1) fun v855 =>
  evCmp32 .ult (.var v855) (.var p548_1) fun v856 => .jnz (.var v856) (
  evLd32 ld3 p752_0 fun ld860 =>
  evL2 (.add i32) (.var p752_0) (.imm 1) fun v861 =>
  evLd32 ld3 v861 fun ld865 =>
  evCmp32 .eq (.var ld860) (.var ld865) fun v866 => .jnz (.var v866) (
  evL2 (.add i32) (.var p752_0) (.imm 2) fun v867 =>
  .jump J853 (.var v867, (.var p752_1, ())) ) (.jump J854 ()) ) (.jump J854 ()) ) (
  .group (sig := [[i32, .bool, .bool]])
    (fun (_J853, ()) => .cons (fun (p853_0, (p853_1, (p853_2, ()))) =>
  .jump J543 (.var v649, (.var p116_0, (.var p853_0, (.var p853_1, (.var p853_2,
    (.imm false, ())))))) )
    .nil) fun (J853, ()) =>
  evCmp32 .eq (.var p752_1) (.imm 0) fun v854 => .jnz (.var v854) (
  evL2 (.xor i32) (.var v649) (.imm 1) fun v855 =>
  evUnitExpr h v855 next_ep (.imm false) fun p858 =>
  .jump J853 (.var p233_0, (.imm false, (.var p858, ()))) ) (
  .group (sig := [[i32, .bool, .bool]])
    (fun (_J855, ()) => .cons (fun (p855_0, (p855_1, (p855_2, ()))) =>
  .jump J853 (.var p855_0, (.var p855_1, (.var p855_2, ()))) ) .nil) fun (J855, ()) =>
  evCmp32 .eq (.var p752_1) (.imm 1) fun v856 => .jnz (.var v856) (
  evLdK32 ld3 0 fun ld860 =>
  evEquivExpr h ctrl_off v649 ld860 next_ep (.imm false) fun p863 =>
  .jump J855 (.var p233_0, (.imm false, (.var p863, ()))) ) (
  .group (sig := [[i32]]) (fun (J857, ()) => .cons (fun (p857_0, ()) =>
  evCmp32 .ult (.var p857_0) (.var p752_1) fun v957 => .jnz (.var v957) (
  evL2 (.add i64) (.var g) (.imm 2) fun v958 =>
  .let_ ⟨.zext 32 64, (.var p857_0, ())⟩ fun (v959, ()) =>
  evL2 (.add i64) (.var v958) (.var v959) fun v960 =>
  evL2 (.mul i64) (.var v960) (.imm 4) fun v961 =>
  evL2 (.add i64) (.var ld1) (.var v961) fun v962 =>
  evLd32 ld3 p857_0 fun ld966 =>
  .store (t := i32) (.var ld966) (.var v962) (
  evL2 (.add i32) (.var p857_0) (.imm 1) fun v967 => .jump J857 (.var v967, ()) ) ) (
  .group (sig := [[i32]]) (fun (J958, ()) => .cons (fun (p958_0, ()) =>
  evCmp32 .ult (.var p958_0) (.var p16_0) fun v1058 => .jnz (.var v1058) (
  evL2 (.add i64) (.var g) (.imm 2) fun v1059 =>
  .let_ ⟨.zext 32 64, (.var p958_0, ())⟩ fun (v1060, ()) =>
  evL2 (.add i64) (.var v1059) (.var v1060) fun v1061 =>
  evL2 (.mul i64) (.var v1061) (.imm 4) fun v1062 =>
  evL2 (.add i64) (.var ld1) (.var v1062) fun v1063 =>
  .store (t := i32) (.imm 4294967295) (.var v1063) (
  evL2 (.add i32) (.var p958_0) (.imm 1) fun v1064 => .jump J958 (.var v1064, ()) ) ) (
  .jump J855 (.var p752_1, (.imm true, (.imm false, ()))) ) ) .nil) fun (J958, ()) =>
  .jump J958 (.var p857_0, ()) ) ) .nil) fun (J857, ()) =>
  .jump J857 (.imm 0, ()) ) ) ) ) .nil) fun (J752, ()) => .jump J752 (.imm 0, (.imm 0, ())) )
    .nil) fun (J652, ()) =>
  .jnz (.var v228) (.jump J652 ()) (
  evCmp32 .ugt (.var p548_1) (.imm 1) fun v653 => .jnz (.var v653) (
  .call "kissat_sort_u32" (as := [i64, i32]) (bs := []) (.var ld3, (.var p548_1, ())) fun () =>
  .jump J652 () ) (.jump J652 ()) )

@[expose] public noncomputable def evTag1Expr {V : Ty → Type} {L : List Ty → Type}
    (h g ctrl_off ld1 ld3 ld5 : V i64)
    (next_ep p16_0 p116_0 p233_0 ld8 ld225 ld232 : V i32) (v228 : V .bool)
    (J543 : L [i32, i32, i32, .bool, .bool, .bool]) (J544 : L []) : Expr V L [i64] :=
  evCmp32 .uge (.var p233_0) (.imm 2) fun v546 => .jnz (.var v546) (
  evCmp32 .ule (.var p233_0) (.imm 4) fun v547 => .jnz (.var v547) (
  .group (sig := [[i32, i32, i32]]) (fun (J548, ()) =>
    .cons (fun (p548_0, (p548_1, (p548_2, ()))) =>
  evCmp32 .ult (.var p548_2) (.var p233_0) fun v648 => .jnz (.var v648) (
  evLd32 ld3 p548_2 fun ld652 =>
  .group (sig := [[i32]]) (fun (_J653, ()) => .cons (fun (p653_0, ()) =>
  evLd8 ld5 p653_0 fun ld755 =>
  .group (sig := [[i32, i32]]) (fun (_J756, ()) => .cons (fun (p756_0, (p756_1, ())) =>
  evL2 (.add i32) (.var p548_2) (.imm 1) fun v856 =>
  .jump J548 (.var p756_0, (.var p756_1, (.var v856, ()))) ) .nil) fun (J756, ()) =>
  evSgn0 .ne ld755 fun v760 => .jnz (.var v760) (
  .group (sig := [[i32]]) (fun (_J761, ()) => .cons (fun (p761_0, ()) =>
  .jump J756 (.var p761_0, (.var p548_1, ())) ) .nil) fun (J761, ()) =>
  evSgn0 .sgt ld755 fun v765 => .jnz (.var v765) (
  evL2 (.xor i32) (.var p548_0) (.imm 1) fun v766 => .jump J761 (.var v766, ()) )
    (.jump J761 (.var p548_0, ())) ) (
  evL2 (.and i32) (.var p653_0) (.imm 1) fun v761 =>
  evL2 (.xor i32) (.var p548_0) (.var v761) fun v762 =>
  .let_ ⟨.zext 32 64, (.var p548_1, ())⟩ fun (v763, ()) =>
  evL2 (.mul i64) (.var v763) (.imm 4) fun v764 =>
  evL2 (.add i64) (.var ld3) (.var v764) fun v765 =>
  .let_ ⟨.not i32, (.imm 1, ())⟩ fun (v766, ()) =>
  evL2 (.and i32) (.var p653_0) (.var v766) fun v767 =>
  .store (t := i32) (.var v767) (.var v765) (
  evL2 (.add i32) (.var p548_1) (.imm 1) fun v768 =>
  .jump J756 (.var v762, (.var v768, ())) ) ) ) .nil) fun (J653, ()) =>
  evSubstIsSimpExpr v228 ld652 ld225 ld232 J653 ) (
  evL2 (.xor i32) (.var ld8) (.var p548_0) fun v649 =>
  evL2 (.mul i64) (.var g) (.imm 4) fun v650 =>
  evL2 (.add i64) (.var ld1) (.var v650) fun v651 =>
  .store (t := i32) (.var v649) (.var v651) (
  evTag1DedupExpr h g ctrl_off ld1 ld3 next_ep p16_0 p116_0 p233_0 v649 p548_1 v228 J543 ) ) ) .nil)
    fun (J548, ()) => .jump J548 (.imm 0, (.imm 0, (.imm 0, ()))) )
    (.jump J544 ()) ) (.jump J544 ())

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

public theorem ev_litEquiv_xor1 {F : CNF Nat} {a b : BitVec 32}
    (h : LitEquiv F a.toNat b.toNat) :
    LitEquiv F (a ^^^ 1#32).toNat (b ^^^ 1#32).toNat :=
  ev_litEquiv_of_eval fun α hα => by
    rw [cg_bv32_xor1_eq_litNeg, cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg, evalLitVal_litNeg,
      litEquiv_eval hα h]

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
  rw [BitVec.toNat_and, show (ht_sz - 1#64).toNat = ht_sz.toNat - 1 by bv_alg]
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

private theorem ev_ite_eval_congr {f : CNF Nat} {lhs0 c0 t0 e0 lhs c t e : Nat}
    (hi : IteGateDef f lhs0 c0 t0 e0)
    (hl : LitEquiv f lhs0 lhs) (hc : LitEquiv f c0 c)
    (ht : LitEquiv f t0 t) (he : LitEquiv f e0 e) :
    IteGateDef f lhs c t e :=
  iteGateDef_of_eval_eq fun α hα => by
    rw [← litEquiv_eval hα hl, ← litEquiv_eval hα hc, ← litEquiv_eval hα ht,
      ← litEquiv_eval hα he, iteGateDef_eval hα hi]

private theorem ev_iteGateDef_flip_cond {f : CNF Nat} {lhs c t e : Nat}
    (h : IteGateDef f lhs c t e) : IteGateDef f lhs (litNeg c) e t :=
  iteGateDef_of_eval_eq fun α hα => by
    rw [iteGateDef_eval hα h, evalLitVal_litNeg]; cases evalLitVal α c <;> rfl

private theorem ev_iteGateDef_flip_out {f : CNF Nat} {lhs c t e : Nat}
    (h : IteGateDef f lhs c t e) : IteGateDef f (litNeg lhs) c (litNeg t) (litNeg e) :=
  iteGateDef_of_eval_eq fun α hα => by
    rw [evalLitVal_litNeg, evalLitVal_litNeg, evalLitVal_litNeg, iteGateDef_eval hα h]
    cases evalLitVal α c <;> rfl

public theorem ev_gate_decode {maxA : Nat} {F_cur : List (List Nat)} {cv g_len g : Nat}
    {scr0 : List (BitVec 32)} {lhs0 mword : BitVec 32}
    (hg : CongGateAt maxA F_cur cv scr0 g_len g)
    (h0 : scr0[g]? = some lhs0) (h1 : scr0[g + 1]? = some mword)
    (hng : (mword &&& congGarbFlag) = 0#32) :
    let arity := if mword >>> 28 = 3#32 then mword &&& 0x03FFFFFF#32 else mword &&& 0xFF#32
    let gtype := if mword >>> 28 = 3#32 then 0#32 else mword >>> 28
    arity.toNat = congGateArity mword ∧
    2 ≤ arity.toNat ∧
    ∃ eff_arity : Nat,
      2 ≤ eff_arity ∧ eff_arity ≤ arity.toNat ∧
      (eff_arity < arity.toNat → scr0[g + 2 + eff_arity]? = some 0xFFFFFFFF#32) ∧
      (∀ k < eff_arity, ∃ r : BitVec 32,
        scr0[g + 2 + k]? = some r ∧ r ≠ 0xFFFFFFFF#32 ∧ r.toNat < 2 * cv) ∧
      (gtype = 0#32 → AndGateDef (cnfOfClauses F_cur) lhs0.toNat
        (((scr0.drop (g + 2)).take eff_arity).map BitVec.toNat)) ∧
      (gtype = 1#32 → 2 ≤ arity.toNat → arity.toNat ≤ 4 →
        XorListGateDef (cnfOfClauses F_cur) lhs0.toNat
          (((scr0.drop (g + 2)).take eff_arity).map BitVec.toNat)) ∧
      (gtype = 2#32 → arity = 3#32 →
        eff_arity = 3 ∧
        IteGateDef (cnfOfClauses F_cur) lhs0.toNat
          (scr0[g + 2]?.getD 0#32).toNat (scr0[g + 3]?.getD 0#32).toNat
          (scr0[g + 4]?.getD 0#32).toNat) := by
  obtain ⟨l', m', eff_a, hl', hm', _, _, _, _, _, heff_le, _, hsent, hrhs, hsem⟩ := hg
  rcases Option.some.inj (hl'.symm.trans h0) with rfl
  rcases Option.some.inj (hm'.symm.trans h1) with rfl
  obtain ⟨h2eff, hsem'⟩ := hsem hng
  have har : (if m' >>> 28 = 3#32 then m' &&& 0x03FFFFFF#32 else m' &&& 0xFF#32).toNat =
      congGateArity m' := by unfold congGateArity; split <;> rfl
  have hge2 : 2 ≤ congGateArity m' := by omega
  refine ⟨har, har ▸ hge2, eff_a, h2eff, har ▸ heff_le, har ▸ hsent, hrhs, ?_, ?_, ?_⟩
  · intro hg0
    rcases hsem' with ⟨_, hand⟩ | ⟨h1', _, _, _⟩ | ⟨h2', _, _, _⟩
    · exact hand
    · have hne : m' >>> 28 ≠ 3#32 := fun h => by rw [h] at h1'; cases h1'
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hg0; rw [hg0] at h1'; cases h1'
    · have hne : m' >>> 28 ≠ 3#32 := fun h => by rw [h] at h2'; cases h2'
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hg0; rw [hg0] at h2'; cases h2'
  · intro hg1 _ _
    rcases hsem' with ⟨⟨h0', _⟩ | ⟨h3', _⟩, _⟩ | ⟨_, _, _, hxor⟩ | ⟨h2', _, _, _⟩
    · have hne : m' >>> 28 ≠ 3#32 := fun h => by rw [h] at h0'; cases h0'
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hg1; rw [hg1] at h0'; cases h0'
    · have h3 : m' >>> 28 = 3#32 := BitVec.eq_of_toNat_eq h3'
      rw [ite_eq_left_of_eq_true _ _ (eq_true h3)] at hg1; cases hg1
    · exact hxor
    · have hne : m' >>> 28 ≠ 3#32 := fun h => by rw [h] at h2'; cases h2'
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hg1; rw [hg1] at h2'; cases h2'
  · intro hg2 _
    rcases hsem' with ⟨⟨h0', _⟩ | ⟨h3', _⟩, _⟩ | ⟨h1', _, _, _⟩ | ⟨_, _, he3, hite⟩
    · have hne : m' >>> 28 ≠ 3#32 := fun h => by rw [h] at h0'; cases h0'
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hg2; rw [hg2] at h0'; cases h0'
    · have h3 : m' >>> 28 = 3#32 := BitVec.eq_of_toNat_eq h3'
      rw [ite_eq_left_of_eq_true _ _ (eq_true h3)] at hg2; cases hg2
    · have hne : m' >>> 28 ≠ 3#32 := fun h => by rw [h] at h1'; cases h1'
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hg2; rw [hg2] at h1'; cases h1'
    · exact ⟨he3, hite⟩

public theorem ev_gate_tag2_ite {maxA : Nat} {F_cur : List (List Nat)} {cv g_len g : Nat}
    {scr0 : List (BitVec 32)} {lhs0 mword : BitVec 32}
    (hg : CongGateAt maxA F_cur cv scr0 g_len g)
    (h0 : scr0[g]? = some lhs0) (h1 : scr0[g + 1]? = some mword)
    (hng : (mword &&& congGarbFlag) = 0#32)
    (htag : mword >>> 28 = 2#32) :
    congGateArity mword = 3 ∧
    IteGateDef (cnfOfClauses F_cur) lhs0.toNat (scr0[g + 2]?.getD 0#32).toNat
      (scr0[g + 3]?.getD 0#32).toNat (scr0[g + 4]?.getD 0#32).toNat := by
  obtain ⟨l', m', _, hl', hm', _, _, _, _, _, _, _, _, _, hsem⟩ := hg
  rcases Option.some.inj (hl'.symm.trans h0) with rfl
  rcases Option.some.inj (hm'.symm.trans h1) with rfl
  obtain ⟨_, hsem'⟩ := hsem hng
  have h2 : (m' >>> 28).toNat = 2 := by rw [htag]; decide
  rcases hsem' with ⟨⟨h0', _⟩ | ⟨h3', _⟩, _⟩ | ⟨ht, _⟩ | ⟨_, ha3, _, hite⟩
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
