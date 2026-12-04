/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_gate
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_unit_fold
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_equiv_fold
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_enqueue_var
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_propagate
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
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Congruence Gate Re-Evaluation ITE-Gate ASTs & Helpers (`EvalGateTag2Helpers`)

Shared AST definitions (`evTag2And2NormExpr`, `evTag2Case7Expr`, `evTag2Expr`), pure ITE
semantic/normalization lemmas, binary-clause + dense-propagate call helpers, and
`ev_tag2_and2_norm_wp` in FrameCalc V2 (`0` `FullMem`, `0` `Proof.*`, `0` `public section`).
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
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence

/-! ## 1. Transparent AST Sub-Expressions (`evTag2And2NormExpr`..`evTag2Expr`) -/

@[expose] public def t2AddBinStepExpr {V : Ty → Type} {L : List Ty → Type}
    (h ld5 : V i64) (p83 : V i32) (imm : BitVec 32) (ch_in : Arg V .bool)
    (k : V .bool → Expr V L [i64]) : Expr V L [i64] :=
  evL2 (.xor i32) (.var p83) (.imm 1) fun vx =>
  evLdK32 ld5 imm fun ldx =>
  .call "kissat_new_binary_clause" (as := [i64, i32, i32]) (bs := [i64])
    (.var h, (.var vx, (.var ldx, ()))) fun (rb, ()) =>
  evCmp64 .eq (.var rb) (.imm 20) fun v20 =>
  .jnz (.var v20) (.ret (.imm 2, ())) (
  .group (sig := [[.bool]]) (fun (_Jg1, ()) => .cons (fun (ch', ()) => k ch') .nil)
    fun (Jg1, ()) =>
  evCmp64 .eq (.var rb) (.imm 2) fun v2 => .jnz (.var v2) (
  evL2 (.add i64) (.var h) (.imm 760) fun vo => .store (t := i64) (.imm 0) (.var vo) (
  evL2 (.add i64) (.var h) (.imm 1136) fun va => .store (t := i64) (.imm 1) (.var va) (
  .jump Jg1 (ch_in, ()) )) ) (
  .group (sig := [[.bool]]) (fun (_Jg2, ()) =>
    .cons (fun (ch'', ()) => .jump Jg1 (.var ch'', ())) .nil) fun (Jg2, ()) =>
  evCmp64 .eq (.var rb) (.imm 1) fun v1 => .jnz (.var v1) (
  .call "kissat_dense_propagate" (as := [i64]) (bs := [.bool]) (.var h, ()) fun (rp, ()) =>
  .jnz (.var rp) (.jump Jg2 (.imm true, ())) (.ret (.imm 2, ())) ) (
  .jump Jg2 (ch_in, ()) ) ) )

@[expose] public def evTag2IteNormExpr {V : Ty → Type} {L : List Ty → Type}
    (ld5 : V i64) (p19 p21 ld47 ld51 ld55 p83 : V i32)
    (J87 : L [i32, i32, i32, .bool, .bool, i32, i32, i32]) : Expr V L [i64] :=
  .group (sig := [[i32, i32, i32]]) (fun (_J88, ()) => .cons (fun (p89, (p90, (p91, ()))) =>
  .group (sig := [[i32, i32, i32]]) (fun (_J92, ()) => .cons (fun (p93, (p94, (p95, ()))) =>
  .let_ ⟨.sext 32 64, (.imm 0, ())⟩ fun (v96, ()) =>
  evL2 (.mul i64) (.var v96) (.imm 4) fun v97 => evL2 (.add i64) (.var ld5) (.var v97) fun v98 =>
  .store (t := i32) (.var p89) (.var v98) ( .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun (v99, ()) =>
  evL2 (.mul i64) (.var v99) (.imm 4) fun v100 =>
  evL2 (.add i64) (.var ld5) (.var v100) fun v101 => .store (t := i32) (.var p94) (.var v101) (
  .let_ ⟨.sext 32 64, (.imm 2, ())⟩ fun (v102, ()) =>
  evL2 (.mul i64) (.var v102) (.imm 4) fun v103 =>
  evL2 (.add i64) (.var ld5) (.var v103) fun v104 => .store (t := i32) (.var p95) (.var v104) (
  .jump J87 (.var p93, (.var p21, (.var p19, (.imm true, (.imm false, (.var p89, (.var p94, (.var
    p95, ()))))))))))) ) .nil) fun (J92, ()) => evL2 (.and i32) (.var p90) (.imm 1) fun v93 =>
  evCmp32 .ne (.var v93) (.imm 0) fun v94 => .jnz (.var v94) (
  evL2 (.xor i32) (.var p83) (.imm 1) fun v95 => evL2 (.xor i32) (.var p90) (.imm 1) fun v96 =>
  evL2 (.xor i32) (.var p91) (.imm 1) fun v97 => .jump J92 (.var v95, (.var v96, (.var v97, ())))
  ) ( .jump J92 (.var p83, (.var p90, (.var p91, ()))) ) ) .nil) fun (J88, ()) =>
  evL2 (.and i32) (.var ld47) (.imm 1) fun v89 => evCmp32 .ne (.var v89) (.imm 0) fun v90 =>
  .jnz (.var v90) ( evL2 (.xor i32) (.var ld47) (.imm 1) fun v91 =>
  .jump J88 (.var v91, (.var ld55, (.var ld51, ()))) ) (
  .jump J88 (.var ld47, (.var ld51, (.var ld55, ()))) )

@[expose] public def evTag2And2NormExpr {V : Ty → Type} {L : List Ty → Type}
    (h g ctrl_off ld1 ld5 ld7 : V i64)
    (next_ep p19 p21 ld47 ld51 ld55 p83 p85 p86 : V i32)
    (p84 : V .bool) (J80 : L [i32, i32, i32, .bool, .bool, i32, i32, i32]) : Expr V L [i64] :=
  .group (sig := [[i32, i32, i32, .bool, .bool, i32, i32, i32]]) (fun (_J87, ()) => .cons (fun
    (p88, (p89, (p90, (p91, (p92, (p93, (p94, (p95, ())))))))) =>
  .jump J80 (.var p88, (.var p89, (.var p90, (.var p91, (.var p92, (.var p93, (.var p94, (.var
    p95, ())))))))) ) .nil) fun (J87, ()) => .jnz (.var p84) (
  .group (sig := [[i32, i32, .bool, .bool]]) (fun (_J88, ()) => .cons (fun (p89, (p90, (p91,
    (p92, ())))) =>
  .jump J87 (.var p83, (.var p89, (.var p90, (.var p91, (.var p92, (.var ld47, (.var ld51, (.var
    ld55, ())))))))) ) .nil) fun (J88, ()) => evCmp32 .eq (.var p85) (.var p86) fun v89 =>
  .jnz (.var v89) ( evEquivEnq2Expr h ctrl_off p83 p85 next_ep (.imm false) (fun p93 =>
  .jump J88 (.var p21, (.var p19, (.imm false, (.var p93, ())))) ) ) (
  .group (sig := [[i32, i32, .bool, .bool]]) (fun (_J90, ()) => .cons (fun (p91, (p92, (p93,
    (p94, ())))) => .jump J88 (.var p91, (.var p92, (.var p93, (.var p94, ()))))
  ) .nil) fun (J90, ()) => .group (sig := [[]]) (fun (_J91, ()) => .cons (fun () =>
  evL2 (.xor i32) (.var p83) (.imm 1) fun v92 => evUnitExpr h v92 next_ep (.imm false) (fun p96 =>
  .jump J90 (.var p21, (.var p19, (.imm false, (.var p96, ())))) ) ) .nil) fun (J91, ()) =>
  evL2 (.xor i32) (.var p86) (.imm 1) fun v92 => evCmp32 .eq (.var p85) (.var v92) fun v93 =>
  .jnz (.var v93) ( .jump J91 () ) ( evL2 (.xor i32) (.var p83) (.imm 1) fun v94 =>
  evCmp32 .eq (.var p85) (.var v94) fun v95 => .jnz (.var v95) ( .jump J91 () ) (
  evL2 (.xor i32) (.var p83) (.imm 1) fun v96 => evCmp32 .eq (.var p86) (.var v96) fun v97 =>
  .jnz (.var v97) ( .jump J91 () ) (
  .group (sig := [[i32, i32, .bool, .bool]]) (fun (_J98, ()) => .cons (fun (p99, (p100, (p101,
    (p102, ())))) => .jump J90 (.var p99, (.var p100, (.var p101, (.var p102, ()))))
  ) .nil) fun (J98, ()) => evLd8 ld7 p83 fun ld101 => evSgn0 .sgt ld101 fun v105 =>
  .jnz (.var v105) ( evUnitExpr h p85 next_ep (.imm false) (fun p109 =>
  evUnitExpr h p86 next_ep (.var p109) (fun p113 =>
  .jump J98 (.var p21, (.var p19, (.imm false, (.var p113, ())))) ) ) ) (
  .let_ ⟨.sext 32 64, (.imm 0, ())⟩ fun (v106, ()) =>
  evL2 (.mul i64) (.var v106) (.imm 4) fun v107 =>
  evL2 (.add i64) (.var ld5) (.var v107) fun v108 =>
  .group (sig := [[i32]]) (fun (_J109, ()) => .cons (fun (p110, ()) =>
  .store (t := i32) (.var p110) (.var v108) ( .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun (v111, ()) =>
  evL2 (.mul i64) (.var v111) (.imm 4) fun v112 =>
  evL2 (.add i64) (.var ld5) (.var v112) fun v113 =>
  .group (sig := [[i32]]) (fun (_J114, ()) => .cons (fun (p115, ()) =>
  .store (t := i32) (.var p115) (.var v113) (
  evL2 (.mul i64) (.var g) (.imm 4) fun v122 =>
  evL2 (.add i64) (.var ld1) (.var v122) fun v123 =>
  .store (t := i32) (.var p83) (.var v123) (
  evL2 (.add i64) (.var g) (.imm 1) fun v124 =>
  evL2 (.mul i64) (.var v124) (.imm 4) fun v125 =>
  evL2 (.add i64) (.var ld1) (.var v125) fun v126 =>
  evL2 (.or i32) (.imm 0x08000000) (.imm 2) fun v127 =>
  .store (t := i32) (.var v127) (.var v126) (
  evL2 (.add i64) (.var g) (.imm 2) fun v128 =>
  evL2 (.mul i64) (.var v128) (.imm 4) fun v129 =>
  evL2 (.add i64) (.var ld1) (.var v129) fun v130 =>
  evLdK32 ld5 0 fun ld134 =>
  .store (t := i32) (.var ld134) (.var v130) (
  evL2 (.add i64) (.var g) (.imm 3) fun v135 =>
  evL2 (.mul i64) (.var v135) (.imm 4) fun v136 =>
  evL2 (.add i64) (.var ld1) (.var v136) fun v137 =>
  evLdK32 ld5 1 fun ld141 =>
  .store (t := i32) (.var ld141) (.var v137) (
  evL2 (.xor i32) (.var p83) (.imm 1) fun v142 =>
  evLdK32 ld5 0 fun ld146 =>
  .call "kissat_new_binary_clause" (as := [i64, i32, i32]) (bs := [i64])
    (.var h, (.var v142, (.var ld146, ()))) fun (r147, ()) =>
  evCmp64 .eq (.var r147) (.imm 20) fun v148 => .jnz (.var v148) ( .ret (.imm 2, ()) ) (
  .group (sig := [[.bool]]) (fun (_J149, ()) => .cons (fun (p150, ()) =>
  evL2 (.xor i32) (.var p83) (.imm 1) fun v151 =>
  evLdK32 ld5 1 fun ld155 =>
  .call "kissat_new_binary_clause" (as := [i64, i32, i32]) (bs := [i64])
    (.var h, (.var v151, (.var ld155, ()))) fun (r156, ()) =>
  evCmp64 .eq (.var r156) (.imm 20) fun v157 => .jnz (.var v157) ( .ret (.imm 2, ()) ) (
  .group (sig := [[.bool]]) (fun (_J158, ()) => .cons (fun (p159, ()) =>
  .jump J98 (.imm 0, (.imm 2, (.imm true, (.var p159, ())))) ) .nil) fun (J158, ()) =>
  evCmp64 .eq (.var r156) (.imm 2) fun v159 => .jnz (.var v159) (
  evL2 (.add i64) (.var h) (.imm 760) fun v160 => .store (t := i64) (.imm 0) (.var v160) (
  evL2 (.add i64) (.var h) (.imm 1136) fun v161 => .store (t := i64) (.imm 1) (.var v161) (
  .jump J158 (.var p150, ()) )) ) (
  .group (sig := [[.bool]]) (fun (_J160, ()) => .cons (fun (p161, ()) =>
  .jump J158 (.var p161, ()) ) .nil) fun (J160, ()) =>
  evCmp64 .eq (.var r156) (.imm 1) fun v161 => .jnz (.var v161) (
  .call "kissat_dense_propagate" (as := [i64]) (bs := [.bool]) (.var h, ()) fun (r162, ()) =>
  .jnz (.var r162) (.jump J160 (.imm true, ())) (.ret (.imm 2, ())) ) (
  .jump J160 (.var p150, ()) ) ) ) ) .nil) fun (J149, ()) =>
  evCmp64 .eq (.var r147) (.imm 2) fun v150 => .jnz (.var v150) (
  evL2 (.add i64) (.var h) (.imm 760) fun v151 => .store (t := i64) (.imm 0) (.var v151) (
  evL2 (.add i64) (.var h) (.imm 1136) fun v152 => .store (t := i64) (.imm 1) (.var v152) (
  .jump J149 (.imm false, ()) )) ) (
  .group (sig := [[.bool]]) (fun (_J151, ()) => .cons (fun (p152, ()) =>
  .jump J149 (.var p152, ()) ) .nil) fun (J151, ()) =>
  evCmp64 .eq (.var r147) (.imm 1) fun v152 => .jnz (.var v152) (
  .call "kissat_dense_propagate" (as := [i64]) (bs := [.bool]) (.var h, ()) fun (r153, ()) =>
  .jnz (.var r153) (.jump J151 (.imm true, ())) (.ret (.imm 2, ())) ) (
  .jump J151 (.imm false, ()) ) ) ) ) ) ) ) ) ) .nil) fun (J114, ()) =>
  evCmp32 .ult (.var p85) (.var p86) fun v115 => .jnz (.var v115) ( .jump J114 (.var p86, ()) ) (
  .jump J114 (.var p85, ()) )) ) .nil) fun (J109, ()) =>
  evCmp32 .ult (.var p85) (.var p86) fun v110 => .jnz (.var v110) ( .jump J109 (.var p85, ()) ) (
  .jump J109 (.var p86, ()) ) ) ) ) ) ) ) (
  evTag2IteNormExpr ld5 p19 p21 ld47 ld51 ld55 p83 J87 )

@[expose] public def evTag2Case7Expr {V : Ty → Type} {L : List Ty → Type}
    (h g ctrl_off ld1 ld5 ld7 : V i64) (next_ep p19 p21 r28 ld47 ld51 ld55 : V i32)
    (ld61 ld64 : V i8) (J80 : L [i32, i32, i32, .bool, .bool, i32, i32, i32])
    (J81 : L []) : Expr V L [i64] :=
  evSgn0 .eq ld61 fun v85 => .jnz (.var v85) ( evSgn0 .eq ld64 fun v89 => .jnz (.var v89) (
  evL2 (.xor i32) (.var ld55) (.imm 1) fun v90 => evCmp32 .eq (.var ld51) (.var v90) fun v91 =>
  .jnz (.var v91) ( evL2 (.xor i32) (.imm 1) (.var ld47) fun v92 =>
  evL2 (.xor i32) (.var v92) (.var ld51) fun v93 => evL2 (.and i32) (.var v93) (.imm 1) fun v94 =>
  evL2 (.xor i32) (.var r28) (.var v94) fun v95 => .let_ ⟨.not i32, (.imm 1, ())⟩ fun (v96, ()) =>
  evL2 (.and i32) (.var ld47) (.var v96) fun v97 =>
  .let_ ⟨.not i32, (.imm 1, ())⟩ fun (v98, ()) =>
  evL2 (.and i32) (.var ld51) (.var v98) fun v99 =>
  .group (sig := [[i32, i32, .bool, .bool]]) (fun (_J100, ()) => .cons (fun (p101, (p102, (p103,
    (p104, ())))) =>
  .jump J80 (.var v95, (.var p101, (.var p102, (.var p103, (.var p104, (.var ld47, (.var ld51,
    (.var ld55, ())))))))) ) .nil) fun (J100, ()) => evCmp32 .eq (.var v97) (.var v99) fun v101 =>
  .jnz (.var v101) ( evL2 (.xor i32) (.var v95) (.imm 1) fun v102 =>
  evUnitExpr h v102 next_ep (.imm false) (fun p106 =>
  .jump J100 (.var p21, (.var p19, (.imm false, (.var p106, ())))) ) ) (
  .group (sig := [[i32, i32, .bool, .bool]]) (fun (_J102, ()) => .cons (fun (p103, (p104, (p105,
    (p106, ())))) => .jump J100 (.var p103, (.var p104, (.var p105, (.var p106, ()))))
  ) .nil) fun (J102, ()) => evLd8 ld7 v95 fun ld105 => evSgn0 .ne ld105 fun v109 =>
  .jnz (.var v109) (
  .group (sig := [[i32]]) (fun (_J110, ()) => .cons (fun (p111, ()) =>
  evEquivEnq2Expr h ctrl_off p111 v99 next_ep (.imm false) (fun p115 =>
  .jump J102 (.var p21, (.var p19, (.imm false, (.var p115, ())))) ) ) .nil) fun (J110, ()) =>
  evLd8 ld7 v95 fun ld113 => evSgn0 .sgt ld113 fun v117 => .jnz (.var v117) (
  evL2 (.xor i32) (.var v97) (.imm 1) fun v118 => .jump J110 (.var v118, ()) ) (
  .jump J110 (.var v97, ()) ) ) ( .let_ ⟨.sext 32 64, (.imm 0, ())⟩ fun (v110, ()) =>
  evL2 (.mul i64) (.var v110) (.imm 4) fun v111 =>
  evL2 (.add i64) (.var ld5) (.var v111) fun v112 =>
  .group (sig := [[i32]]) (fun (_J113, ()) => .cons (fun (p114, ()) =>
  .store (t := i32) (.var p114) (.var v112) ( .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun (v115, ()) =>
  evL2 (.mul i64) (.var v115) (.imm 4) fun v116 =>
  evL2 (.add i64) (.var ld5) (.var v116) fun v117 =>
  .group (sig := [[i32]]) (fun (_J118, ()) => .cons (fun (p119, ()) =>
  .store (t := i32) (.var p119) (.var v117) (
  evL2 (.mul i64) (.var g) (.imm 4) fun v126 =>
  evL2 (.add i64) (.var ld1) (.var v126) fun v127 =>
  .store (t := i32) (.var v95) (.var v127) (
  evL2 (.add i64) (.var g) (.imm 1) fun v128 =>
  evL2 (.mul i64) (.var v128) (.imm 4) fun v129 =>
  evL2 (.add i64) (.var ld1) (.var v129) fun v130 =>
  evL2 (.shl i32) (.imm 1) (.imm 28) fun v131 =>
  evL2 (.or i32) (.var v131) (.imm 0x08000000) fun v132 =>
  evL2 (.or i32) (.var v132) (.imm 2) fun v133 =>
  .store (t := i32) (.var v133) (.var v130) (
  evL2 (.add i64) (.var g) (.imm 2) fun v134 =>
  evL2 (.mul i64) (.var v134) (.imm 4) fun v135 =>
  evL2 (.add i64) (.var ld1) (.var v135) fun v136 =>
  evLdK32 ld5 0 fun ld140 =>
  .store (t := i32) (.var ld140) (.var v136) (
  evL2 (.add i64) (.var g) (.imm 3) fun v141 =>
  evL2 (.mul i64) (.var v141) (.imm 4) fun v142 =>
  evL2 (.add i64) (.var ld1) (.var v142) fun v143 =>
  evLdK32 ld5 1 fun ld147 =>
  .store (t := i32) (.var ld147) (.var v143) (
  .jump J102 (.imm 1, (.imm 2, (.imm true, (.imm false, ()))))) )))) ) .nil) fun (J118, ()) =>
  evCmp32 .ult (.var v97) (.var v99) fun v119 => .jnz (.var v119) ( .jump J118 (.var v99, ()) ) (
  .jump J118 (.var v97, ()) )) ) .nil) fun (J113, ()) =>
  evCmp32 .ult (.var v97) (.var v99) fun v114 => .jnz (.var v114) ( .jump J113 (.var v97, ()) ) (
  .jump J113 (.var v99, ()) ) ) ) ) ( .jump J81 () ) ) ( .jump J81 () ) ) ( .jump J81 () )

@[expose] public def evTag2Expr {V : Ty → Type} {L : List Ty → Type}
    (h g ctrl_off ld1 ld5 ld7 : V i64) (next_ep p19 p21 r28 p30 : V i32)
    (J39 : L [i32, i32, i32, i32, .bool, .bool]) : Expr V L [i64] :=
  .group (sig := [[i32, i32, i32, .bool, .bool]]) (fun (_J41, ()) => .cons (fun (p42, (p43, (p44,
    (p45, (p46, ()))))) =>
  .jump J39 (.var p42, (.var p30, (.var p43, (.var p44, (.var p45, (.var p46, ()))))))
  ) .nil) fun (J41, ()) => evCmp32 .eq (.var p21) (.imm 2) fun v42 => .jnz (.var v42) (
  evCmp32 .eq (.var p19) (.imm 3) fun v43 => .jnz (.var v43) ( evLdK32 ld5 0 fun ld47 =>
  evLdK32 ld5 1 fun ld51 => evLdK32 ld5 2 fun ld55 => evLd8 ld7 ld47 fun ld58 =>
  evLd8 ld7 ld51 fun ld61 => evLd8 ld7 ld55 fun ld64 =>
  .group (sig := [[i32, i32, i32, .bool, .bool, i32, i32, i32]]) (fun (_J65, ()) => .cons (fun
    (p66, (p67, (p68, (p69, (p70, (_p71, (_p72, (_p73, ())))))))) =>
  .jump J41 (.var p66, (.var p67, (.var p68, (.var p69, (.var p70, ())))))
  ) .nil) fun (J65, ()) => evSgn0 .ne ld58 fun v69 => .jnz (.var v69) (
  .group (sig := [[i32]]) (fun (_J70, ()) => .cons (fun (p71, ()) =>
  evEquivEnq2Expr h ctrl_off r28 p71 next_ep (.imm false) (fun p75 =>
  .jump J65 (.var r28, (.var p21, (.var p19, (.imm false, (.var p75, (.var ld47, (.var ld51,
    (.var ld55, ())))))))) ) ) .nil) fun (J70, ()) => evSgn0 .sgt ld58 fun v74 =>
  .jnz (.var v74) ( .jump J70 (.var ld51, ()) ) ( .jump J70 (.var ld55, ()) ) ) (
  .group (sig := [[i32, i32, i32, .bool, .bool, i32, i32, i32]]) (fun (_J70, ()) => .cons (fun
    (p71, (p72, (p73, (p74, (p75, (p76, (p77, (p78, ())))))))) =>
  .jump J65 (.var p71, (.var p72, (.var p73, (.var p74, (.var p75, (.var p76, (.var p77, (.var
    p78, ())))))))) ) .nil) fun (J70, ()) => evCmp32 .eq (.var ld51) (.var ld55) fun v71 =>
  .jnz (.var v71) ( evEquivEnq2Expr h ctrl_off r28 ld51 next_ep (.imm false) (fun p75 =>
  .jump J70 (.var r28, (.var p21, (.var p19, (.imm false, (.var p75, (.var ld47, (.var ld51,
    (.var ld55, ())))))))) ) ) (
  .group (sig := [[i32, i32, i32, .bool, .bool, i32, i32, i32]]) (fun (_J72, ()) => .cons (fun
    (p73, (p74, (p75, (p76, (p77, (p78, (p79, (p80, ())))))))) =>
  .jump J70 (.var p73, (.var p74, (.var p75, (.var p76, (.var p77, (.var p78, (.var p79, (.var
    p80, ())))))))) ) .nil) fun (J72, ()) =>
  .group (sig := [[]]) (fun (_J73, ()) => .cons (fun () =>
  .group (sig := [[i32, i32, i32, .bool, .bool, i32, i32, i32]]) (fun (_J74, ()) => .cons (fun
    (p75, (p76, (p77, (p78, (p79, (p80, (p81, (p82, ())))))))) =>
  .jump J72 (.var p75, (.var p76, (.var p77, (.var p78, (.var p79, (.var p80, (.var p81, (.var
    p82, ())))))))) ) .nil) fun (J74, ()) =>
  .group (sig := [[]]) (fun (_J75, ()) => .cons (fun () =>
  .group (sig := [[i32, i32, i32, .bool, .bool, i32, i32, i32]]) (fun (_J76, ()) => .cons (fun
    (p77, (p78, (p79, (p80, (p81, (p82, (p83, (p84, ())))))))) =>
  .jump J74 (.var p77, (.var p78, (.var p79, (.var p80, (.var p81, (.var p82, (.var p83, (.var
    p84, ())))))))) ) .nil) fun (J76, ()) =>
  .group (sig := [[]]) (fun (_J77, ()) => .cons (fun () =>
  .group (sig := [[i32, i32, i32, .bool, .bool, i32, i32, i32]]) (fun (_J78, ()) => .cons (fun
    (p79, (p80, (p81, (p82, (p83, (p84, (p85, (p86, ())))))))) =>
  .jump J76 (.var p79, (.var p80, (.var p81, (.var p82, (.var p83, (.var p84, (.var p85, (.var
    p86, ())))))))) ) .nil) fun (J78, ()) =>
  .group (sig := [[]]) (fun (_J79, ()) => .cons (fun () =>
  .group (sig := [[i32, i32, i32, .bool, .bool, i32, i32, i32]]) (fun (_J80, ()) => .cons (fun
    (p81, (p82, (p83, (p84, (p85, (p86, (p87, (p88, ())))))))) =>
  .jump J78 (.var p81, (.var p82, (.var p83, (.var p84, (.var p85, (.var p86, (.var p87, (.var
    p88, ())))))))) ) .nil) fun (J80, ()) =>
  .group (sig := [[]]) (fun (_J81, ()) => .cons (fun () =>
  .group (sig := [[i32, .bool, i32, i32]]) (fun (_J82, ()) => .cons (fun (p83, (p84, (p85, (p86,
    ())))) =>
  evTag2And2NormExpr h g ctrl_off ld1 ld5 ld7 next_ep p19 p21 ld47 ld51 ld55 p83 p85 p86 p84 J80
  ) .nil) fun (J82, ()) =>
  evSgn0 .sgt ld61 fun v86 => .jnz (.var v86) ( evL2 (.xor i32) (.var r28) (.imm 1) fun v87 =>
  evL2 (.xor i32) (.var ld47) (.imm 1) fun v88 => evL2 (.xor i32) (.var ld55) (.imm 1) fun v89 =>
  .jump J82 (.var v87, (.imm true, (.var v88, (.var v89, ())))) ) (
  .group (sig := [[i32, .bool, i32, i32]]) (fun (_J87, ()) => .cons (fun (p88, (p89, (p90, (p91,
    ())))) => .jump J82 (.var p88, (.var p89, (.var p90, (.var p91, ()))))
  ) .nil) fun (J87, ()) => evSgn0 .slt ld61 fun v91 => .jnz (.var v91) (
  evL2 (.xor i32) (.var ld47) (.imm 1) fun v92 =>
  .jump J87 (.var r28, (.imm true, (.var v92, (.var ld55, ())))) ) (
  .group (sig := [[i32, .bool, i32, i32]]) (fun (_J92, ()) => .cons (fun (p93, (p94, (p95, (p96,
    ())))) => .jump J87 (.var p93, (.var p94, (.var p95, (.var p96, ()))))
  ) .nil) fun (J92, ()) => evSgn0 .sgt ld64 fun v96 => .jnz (.var v96) (
  evL2 (.xor i32) (.var r28) (.imm 1) fun v97 => evL2 (.xor i32) (.var ld51) (.imm 1) fun v98 =>
  .jump J92 (.var v97, (.imm true, (.var ld47, (.var v98, ())))) ) (
  .group (sig := [[i32, .bool, i32, i32]]) (fun (_J97, ()) => .cons (fun (p98, (p99, (p100,
    (p101, ())))) => .jump J92 (.var p98, (.var p99, (.var p100, (.var p101, ()))))
  ) .nil) fun (J97, ()) => evSgn0 .slt ld64 fun v101 => .jnz (.var v101) (
  .jump J97 (.var r28, (.imm true, (.var ld47, (.var ld51, ())))) ) (
  .group (sig := [[i32, .bool, i32, i32]]) (fun (_J102, ()) => .cons (fun (p103, (p104, (p105,
    (p106, ())))) => .jump J97 (.var p103, (.var p104, (.var p105, (.var p106, ()))))
  ) .nil) fun (J102, ()) => evCmp32 .eq (.var ld47) (.var ld51) fun v103 => .jnz (.var v103) (
  evL2 (.xor i32) (.var r28) (.imm 1) fun v104 => evL2 (.xor i32) (.var ld47) (.imm 1) fun v105 =>
  evL2 (.xor i32) (.var ld55) (.imm 1) fun v106 =>
  .jump J102 (.var v104, (.imm true, (.var v105, (.var v106, ())))) ) (
  .group (sig := [[i32, .bool, i32, i32]]) (fun (_J104, ()) => .cons (fun (p105, (p106, (p107,
    (p108, ())))) => .jump J102 (.var p105, (.var p106, (.var p107, (.var p108, ()))))
  ) .nil) fun (J104, ()) => evL2 (.xor i32) (.var ld51) (.imm 1) fun v105 =>
  evCmp32 .eq (.var ld47) (.var v105) fun v106 => .jnz (.var v106) (
  evL2 (.xor i32) (.var ld47) (.imm 1) fun v107 =>
  .jump J104 (.var r28, (.imm true, (.var v107, (.var ld55, ())))) ) (
  .group (sig := [[i32, .bool, i32, i32]]) (fun (_J107, ()) => .cons (fun (p108, (p109, (p110,
    (p111, ())))) => .jump J104 (.var p108, (.var p109, (.var p110, (.var p111, ()))))
  ) .nil) fun (J107, ()) => evL2 (.xor i32) (.var ld55) (.imm 1) fun v108 =>
  evCmp32 .eq (.var ld47) (.var v108) fun v109 => .jnz (.var v109) (
  evL2 (.xor i32) (.var r28) (.imm 1) fun v110 => evL2 (.xor i32) (.var ld51) (.imm 1) fun v111 =>
  .jump J107 (.var v110, (.imm true, (.var ld47, (.var v111, ())))) ) (
  .group (sig := [[.bool, i32, i32]]) (fun (_J110, ()) => .cons (fun (p111, (p112, (p113, ()))) =>
  .jump J107 (.var r28, (.var p111, (.var p112, (.var p113, ())))) ) .nil) fun (J110, ()) =>
  evCmp32 .eq (.var ld47) (.var ld55) fun v111 => .jnz (.var v111) (
  .jump J110 (.imm true, (.var ld47, (.var ld51, ()))) ) (
  .jump J110 (.imm false, (.imm 0, (.imm 0, ()))) ) ) ) ) ) ) ) ) ) .nil) fun (J81, ()) =>
  evTag2Case7Expr h g ctrl_off ld1 ld5 ld7 next_ep p19 p21 r28 ld47 ld51 ld55 ld61 ld64 J80 J81
  ) .nil) fun (J79, ()) => evSgn0 .slt ld61 fun v83 => .jnz (.var v83) (
  evSgn0 .slt ld64 fun v87 => .jnz (.var v87) ( evL2 (.xor i32) (.var r28) (.imm 1) fun v88 =>
  evUnitExpr h v88 next_ep (.imm false) (fun p92 =>
  .jump J78 (.var r28, (.var p21, (.var p19, (.imm false, (.var p92, (.var ld47, (.var ld51,
    (.var ld55, ())))))))) ) ) ( .jump J79 () ) ) ( .jump J79 () ) ) .nil) fun (J77, ()) =>
  evSgn0 .sgt ld61 fun v81 => .jnz (.var v81) ( evSgn0 .sgt ld64 fun v85 => .jnz (.var v85) (
  evUnitExpr h r28 next_ep (.imm false) (fun p89 =>
  .jump J76 (.var r28, (.var p21, (.var p19, (.imm false, (.var p89, (.var ld47, (.var ld51,
    (.var ld55, ())))))))) ) ) ( .jump J77 () ) ) ( .jump J77 () ) ) .nil) fun (J75, ()) =>
  evSgn0 .slt ld61 fun v79 => .jnz (.var v79) ( evSgn0 .sgt ld64 fun v83 => .jnz (.var v83) (
  evL2 (.xor i32) (.var ld47) (.imm 1) fun v84 =>
  evEquivEnq2bExpr h ctrl_off r28 v84 ld47 next_ep (.imm false) (fun p88 =>
  .jump J74 (.var r28, (.var p21, (.var p19, (.imm false, (.var p88, (.var ld47, (.var ld51,
    (.var ld55, ())))))))) ) ) ( .jump J75 () ) ) ( .jump J75 () ) ) .nil) fun (J73, ()) =>
  evSgn0 .sgt ld61 fun v77 => .jnz (.var v77) ( evSgn0 .slt ld64 fun v81 => .jnz (.var v81) (
  evEquivEnq2Expr h ctrl_off r28 ld47 next_ep (.imm false) (fun p85 =>
  .jump J72 (.var r28, (.var p21, (.var p19, (.imm false, (.var p85, (.var ld47, (.var ld51,
    (.var ld55, ())))))))) ) ) ( .jump J73 () ) ) ( .jump J73 () ) ) ) ) (
  .jump J41 (.var r28, (.var p21, (.var p19, (.imm false, (.imm false, ()))))) ) ) (
  .jump J41 (.var r28, (.var p21, (.var p19, (.imm false, (.imm false, ()))))) )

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

public theorem t2_eq0_of_sext {v : BitVec 8}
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

public theorem t2_and2_unit_neg_of_eq {F : CNF Nat} {lhs a0 a1 : BitVec 32}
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

public theorem t2_bv64_add_toNat (g : BitVec 64) (k : Nat) (hk : k < 2 ^ 64)
    (hlt : g.toNat + k < 2 ^ 32) :
    (g + BitVec.ofNat 64 k).toNat = g.toNat + k := by
  have hlt64 : g.toNat + k < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hlt64]

public theorem t2_and2GateDef_of_eval {F : CNF Nat} {g x0 x1 : Nat}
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

public theorem t2_scr_set4_drop_take {scr : List (BitVec 32)} {gn : Nat}
    {v0 v1 v2 v3 : BitVec 32} (hlen : gn + 4 ≤ scr.length) :
    (((((scr.set gn v0).set (gn + 1) v1).set (gn + 2) v2).set (gn + 3) v3).drop
      (gn + 2)).take 2 = [v2, v3] := by
  let scr' := (((scr.set gn v0).set (gn + 1) v1).set (gn + 2) v2).set (gn + 3) v3
  have hl' : scr'.length = scr.length := by simp [scr']
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro k hk1 _
    rw [List.length_take, List.length_drop, hl'] at hk1
    rw [List.getElem_take, List.getElem_drop]
    rcases k with _ | _ | _
    · change scr'[gn + 2]'(by omega) = _
      rw [List.getElem_set_ne (by omega), List.getElem_set_self (by simp; omega)]; rfl
    · change scr'[gn + 3]'(by omega) = _
      rw [List.getElem_set_self (by simp; omega)]; rfl
    · omega

public theorem t2_congGateAt_bin {maxA : Nat} {F_cur : List (List Nat)} {cv0 g_len g_n : Nat}
    {scr : List (BitVec 32)} {lhs' mword' m0v m1v : BitVec 32}
    (hlen : g_n + 4 ≤ scr.length) (hbd5 : g_n + 5 ≤ g_len)
    (h2_cv : 2 ≤ cv0) (h2_max : 2 ≤ maxA)
    (hlhs : lhs'.toNat < 2 * cv0) (hm0v : m0v.toNat < 2 * cv0) (hm1v : m1v.toNat < 2 * cv0)
    (htag01 : (mword' >>> 28).toNat = 0 ∨ (mword' >>> 28).toNat = 1)
    (har2 : congGateArity mword' = 2) (hstr3 : congGateStride mword' = 3)
    (hsem : ((mword' >>> 28).toNat = 0 ∧ AndGateDef (cnfOfClauses F_cur) lhs'.toNat
        [m0v.toNat, m1v.toNat]) ∨
      ((mword' >>> 28).toNat = 1 ∧ XorListGateDef (cnfOfClauses F_cur) lhs'.toNat
        [m0v.toNat, m1v.toNat])) :
    CongGateAt maxA F_cur cv0
      ((((scr.set g_n lhs').set (g_n + 1) mword').set (g_n + 2) m0v).set (g_n + 3) m1v)
      g_len g_n := by
  let scr' := (((scr.set g_n lhs').set (g_n + 1) mword').set (g_n + 2) m0v).set (g_n + 3) m1v
  have hget0 : scr'[g_n]? = some lhs' := by
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
  have hget1 : scr'[g_n + 1]? = some mword' := by
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by simp; omega)]
  have hrhs : ∀ k < congGateArity mword', ∃ r, scr'[g_n + 2 + k]? = some r ∧ r.toNat < 2 * cv0 := by
    intro k hk; rw [har2] at hk
    rcases k with _ | _ | _
    · exact ⟨m0v, by
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp; omega)], hm0v⟩
    · exact ⟨m1v, by rw [List.getElem?_set_self (by simp; omega)], hm1v⟩
    · omega
  refine ⟨lhs', mword', hget0, hget1, hlhs, by rw [hstr3]; omega, by omega, by omega, by omega,
    fun _ => ⟨htag01, har2⟩, hrhs, ?_⟩
  have hslice : (((scr'.drop (g_n + 2)).take (congGateArity mword')).map BitVec.toNat) =
      [m0v.toNat, m1v.toNat] := by
    rw [har2, t2_scr_set4_drop_take hlen]; rfl
  rw [hslice]
  rcases hsem with ⟨ht0, hand⟩ | ⟨ht1, hxor⟩
  · exact Or.inl ⟨Or.inl ⟨ht0, by omega, by omega⟩, hand⟩
  · exact Or.inr (Or.inl ⟨ht1, by omega, by omega, hxor⟩)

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

public theorem t2_gn4_le_cap {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hstr0 : congGateStride (scr0[g_n + 1]?.getD 0#32) = 3)
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 h vs0 vs) :
    g_n + 5 ≤ g_len ∧ g_n + 4 ≤ h.scratch_cap.toNat := by
  have hgat := congGateSeqOk_at_of_inSeq hok.2.2.2.1 hok.2.2.2.2.1
  have hbd := (congGateAt_min_step hgat).2
  rw [hok.2.2.2.2.2.1, hstr0] at hbd
  obtain ⟨_, mw, _, _, _, _, _, _, _, _, hrhs, hkind⟩ := hgat
  have har_gt1 : 1 < congGateArity mw := by
    rcases hkind with ⟨h03, _⟩ | ⟨_, h2, _⟩ | ⟨_, h3, _⟩
    · rcases h03 with ⟨_, h2, _⟩ | ⟨_, h65⟩ <;> omega
    · omega
    · omega
  obtain ⟨_, hr1, _⟩ := hrhs 1 har_gt1
  have hr1_lt := (List.getElem?_eq_some_iff.mp hr1).1
  have hlen : vs.scratch_buf.length = h.scratch_cap.toNat := hok.1.arr_lens .scratch_buf (by decide)
  exact ⟨hbd, by omega⟩

public theorem t2_evCoreOk_rewrite_4 {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {v0 v1 v2 v3 : BitVec 32}
    (hg_ht : g_len ≤ ht_off) (ht2 : scr0[g_n + 1]?.getD 0#32 >>> 28 = 2#32)
    (hstr0 : congGateStride (scr0[g_n + 1]?.getD 0#32) = 3)
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hcap4 : g_n + 4 ≤ h.scratch_cap.toNat) (hstr_v1 : congGateStride v1 = 3)
    (hgate_v1 : CongGateAt maxA F_cur h.cur_vars.toNat
      ((((vs.scratch_buf.set g_n v0).set (g_n + 1) v1).set (g_n + 2) v2).set
        (g_n + 3) v3) g_len g_n) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 h vs0
      (vs.set .scratch_buf
        ((((vs.scratch_buf.set g_n v0).set (g_n + 1) v1).set (g_n + 2) v2).set
          (g_n + 3) v3)) := by
  let scr' := (((vs.scratch_buf.set g_n v0).set (g_n + 1) v1).set (g_n + 2) v2).set (g_n + 3) v3
  have hlen : vs.scratch_buf.length = h.scratch_cap.toNat := hok.1.arr_lens .scratch_buf (by decide)
  have hlen' : scr'.length = h.scratch_cap.toNat := by simp [scr', hlen]
  have hfr : ∀ idx, (idx < g_n ∨ g_n + 4 ≤ idx) →
      scr'[idx]? = vs.scratch_buf[idx]? := fun idx hdis => by
    rcases hdis with h | h <;>
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have hget1 : scr'[g_n + 1]? = some v1 := by
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by simp [hlen]; omega)]
  have hstr' : congGateStride (scr'[g_n + 1]?.getD 0#32) =
      congGateStride (vs.scratch_buf[g_n + 1]?.getD 0#32) := by
    rw [hget1, Option.getD_some, hstr_v1, hok.2.2.2.2.2.1, hstr0]
  exact evCoreOk_rewrite_g hg_ht ht2 hok hlen' hfr hstr' hgate_v1

public theorem t2_pack_tmp_scr {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {tmp' scr' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆
      array (t := i32) h.scratch_buf scr' ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.tmp_lits, .scratch_buf])) vs ⋆ R)) m) :
    EvHeap h hp ((vs.set .tmp_lits tmp').set .scratch_buf scr') R m := by
  let vs' := (vs.set .tmp_lits tmp').set .scratch_buf scr'
  have ht' : vs'.tmp_lits = tmp' := by
    exact (ArrVals.get_set_ne (a := .scratch_buf) (b := .tmp_lits)
      (vs.set .tmp_lits tmp') (by decide) scr')
  have hs' : vs'.scratch_buf = scr' := rfl
  have hsub := ev_overlay_heap (sub := [.tmp_lits, .scratch_buf]) (by decide) (by decide)
    (rfl : h.CfgEq h) (vs' := vs') (by
      dsimp only [ArrSet.cons, ArrSet.nil, arrAtom]
      rw [Std.ExtHashMap.sep_emp]
      change (Eq (h.At hp) ⋆ (array (t := i32) h.tmp_lits vs'.tmp_lits ⋆
        array (t := i32) h.scratch_buf vs'.scratch_buf) ⋆
        (ArrSet h (congEvalGateArrs.filter (· ∉ [.tmp_lits, .scratch_buf])) vs ⋆ R)) m
      rw [ht', hs']
      framecalc)
  have hov : cgOverlay [.tmp_lits, .scratch_buf] vs' vs = vs' := by
    apply ArrVals.ext; intro a
    by_cases hmem : a ∈ ([.tmp_lits, .scratch_buf] : List ArrayFieldTag)
    · exact cgOverlay_mem hmem
    · rw [cgOverlay_not_mem hmem]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hmem
      dsimp only [vs']
      rw [ArrVals.get_set_ne _ hmem.2 scr', ArrVals.get_set_ne _ hmem.1 tmp']
  rwa [hov] at hsub

/-! ## 3. Shared ITE-Gate Postconditions & Binary-Clause Call Helpers -/

public abbrev T2Out (maxA : Nat) (F0 : CNF Nat) (F_cur : List (List Nat))
    (g_len g_n ctrl_off ht_off ht_sz : Nat) (scr0 scr_in : List (BitVec 32))
    (h0 : FullHdr) (vs0 : ArrVals) (hp : BitVec 64) (gtype : BitVec 32)
    (R : Mem 64 → Prop) :
    Tup Val [i32, i32, i32, .bool, .bool] → Mem 64 → Prop :=
  fun (lhs', htag', har', nh', _, ()) mj => ∃ hj vsj,
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 hj vs0 vsj ∧
    (nh' = true → EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype htag' har' lhs' vsj.tmp_lits) ∧
    EvHeap hj hp vsj R mj

public abbrev T2Mid (maxA : Nat) (F0 : CNF Nat) (F_cur : List (List Nat))
    (g_len g_n ctrl_off ht_off ht_sz : Nat) (scr0 scr_in : List (BitVec 32))
    (h0 : FullHdr) (vs0 : ArrVals) (hp : BitVec 64) (gtype : BitVec 32)
    (R : Mem 64 → Prop) :
    Tup Val [i32, i32, i32, .bool, .bool, i32, i32, i32] → Mem 64 → Prop :=
  fun (lhs', htag', har', nh', ch', _, _, _, ()) mj =>
    T2Out maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 vs0 hp gtype R
      (lhs', htag', har', nh', ch', ()) mj

public abbrev T2And2P (cv0 : Nat) (F_cur : List (List Nat)) (lhs : BitVec 32)
    (m0 : Mem 64) : Tup Val [i32, .bool, i32, i32] → Mem 64 → Prop :=
  fun x m' => m0 = m' ∧ (x.2.1 = false → x.1 = lhs) ∧ (x.2.1 = true →
    x.1.toNat < 2 * cv0 ∧ x.2.2.1.toNat < 2 * cv0 ∧ x.2.2.2.1.toNat < 2 * cv0 ∧
    ∀ α, (cnfOfClauses F_cur).Sat α → evalLitVal α x.1.toNat =
      (evalLitVal α x.2.2.1.toNat && evalLitVal α x.2.2.2.1.toNat))

private theorem t2_add_bin_tail_wp (Γ : Env)
    {hp : BitVec 64} {h1 : FullHdr} {r1 : BitVec 64} {ch_in : Arg Val .bool}
    {R_tail : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [i64]} {X : XPost}
    {Jg1 : Cont [.bool]}
    (hm : (Eq (h1.At hp) ⋆ R_tail) m1)
    (h_oom : ∀ m', (Eq (((h1.set_oom 0#64).set_ant_sz 1#64).At hp) ⋆ R_tail) m' →
      Jg1 (ch_in.val, ()) m')
    (h_dp : ∀ Jg2 : Cont [.bool], (∀ ch'' mj, Jg1 (ch'', ()) mj → Jg2 (ch'', ()) mj) →
      wp Γ Q X (.call "kissat_dense_propagate" (as := [i64]) (bs := [.bool])
        (.var hp, ()) fun (rp, ()) =>
        .jnz (.var rp) (.jump Jg2 (.imm true, ())) (.ret (.imm 2, ()))) m1)
    (h_else : Jg1 (ch_in.val, ()) m1) :
    wp Γ Q X (evCmp64 .eq (.var r1) (.imm 2) fun v2 => .jnz (.var v2) (
      evL2 (.add i64) (.var hp) (.imm 760) fun vo => .store (t := i64) (.imm 0) (.var vo) (
      evL2 (.add i64) (.var hp) (.imm 1136) fun va => .store (t := i64) (.imm 1) (.var va) (
      .jump Jg1 (ch_in, ()) )) ) (
      .group (sig := [[.bool]]) (fun (_Jg2, ()) =>
        .cons (fun (ch'', ()) => .jump Jg1 (.var ch'', ())) .nil) fun (Jg2, ()) =>
      evCmp64 .eq (.var r1) (.imm 1) fun v1 => .jnz (.var v1) (
      .call "kissat_dense_propagate" (as := [i64]) (bs := [.bool]) (.var hp, ()) fun (rp, ()) =>
      .jnz (.var rp) (.jump Jg2 (.imm true, ())) (.ret (.imm 2, ())) ) (
      .jump Jg2 (ch_in, ()) ) )) m1 := by
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i m_new hm_new
        exact h_oom m_new hm_new
    · ftactic =>
        refine wp_join_group (ts := [.bool]) (fun (ch'', ()) mj => Jg1 (ch'', ()) mj) ?_ ?_
        · rintro _ ⟨ch'', ⟨⟩⟩ mj h
          dsimp only [Blocks.get]; exact h
        · intro Jg2 hJg2
          sym =>
            fsteps_nogrp
            · ftactic => exact h_dp Jg2 (fun ch'' mj h => hJg2 (ch'', ()) mj h)
            · ftactic => exact h_else

public theorem ev_t2_add_bin_call (Γ : Env)
    (hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {hp : BitVec 64} {m0 : Mem 64}
    {lhs' b : BitVec 32} {ch_in : Arg Val .bool}
    {k : Val .bool → Expr Val (fun ts => Tup Val ts → Mem 64 → Prop) [i64]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [(lhs' ^^^ 1#32).toNat, b.toNat]))
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hm0 : EvHeap h hp vs R m0)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hk : ∀ (ch' : Bool) (hj : FullHdr) (vsj : ArrVals) (mj : Mem 64),
      vsj.tmp_lits = vs.tmp_lits →
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 hj vs0 vsj →
      EvHeap hj hp vsj R mj → wp Γ Q X (k ch') mj) :
    wp Γ Q X (.call "kissat_new_binary_clause" (as := [i64, i32, i32]) (bs := [i64])
      (.var hp, (.var (lhs' ^^^ 1#32), (.var b, ()))) fun (rb, ()) =>
        evCmp64 .eq (.var rb) (.imm 20) fun v20 => .jnz (.var v20) (.ret (.imm 2, ())) (
        .group (sig := [[.bool]]) (fun (_Jg1, ()) => .cons (fun (ch', ()) => k ch') .nil)
          fun (Jg1, ()) =>
        evCmp64 .eq (.var rb) (.imm 2) fun v2 => .jnz (.var v2) (
        evL2 (.add i64) (.var hp) (.imm 760) fun vo =>
          .store (t := i64) (.imm 0) (.var vo) (
        evL2 (.add i64) (.var hp) (.imm 1136) fun va =>
          .store (t := i64) (.imm 1) (.var va) (.jump Jg1 (ch_in, ()))) ) (
        .group (sig := [[.bool]]) (fun (_Jg2, ()) =>
          .cons (fun (ch'', ()) => .jump Jg1 (.var ch'', ())) .nil) fun (Jg2, ()) =>
        evCmp64 .eq (.var rb) (.imm 1) fun v1 => .jnz (.var v1) (
        .call "kissat_dense_propagate" (as := [i64]) (bs := [.bool])
          (.var hp, ()) fun (rp, ()) =>
        .jnz (.var rp) (.jump Jg2 (.imm true, ())) (.ret (.imm 2, ())) ) (
        .jump Jg2 (ch_in, ()) ) ) )) m0 := by
  have hm_ab := ev_carve_heap addBinArrs_sub_evalGate (by decide : addBinArrs.Nodup) hm0
  c0_hcall hAddBin
  refine ⟨F0, F_cur, h, vs, _,
    cg_addBinOk_of_core hok.1.core.bounds
      (fun a ha => hok.1.arr_lens a (addBinArrs_sub_evalGate ha))
      hok.1.core.witness hok.1.core.cur_level_zero,
    ⟨F_cur, h.arena_len.toNat, vs.arena, hok.1.core.witness.watches⟩,
    fun _ _ => hent, hm_ab, ?_⟩
  intro r1 te1 unass1 unfl1 wlen1 wu1 nb1 oom1 inc1 vs_ab1 m1 h1 hpost1 hm1
  let vs1 := cgOverlay addBinArrs vs_ab1 vs
  have hok1 := evCoreOk_add_bin hok hpost1
  have htmp1 : vs1.tmp_lits = vs.tmp_lits := cgOverlay_not_mem (a := .tmp_lits) (by decide)
  have hm_pack1 := ev_overlay_heap addBinArrs_sub_evalGate (by decide : addBinArrs.Nodup)
    (rfl : h.CfgEq h1) hm1
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ2 h1 vs1 m1 hok1 (hpost1.on_20 hc).1 hm_pack1
    · ftactic =>
        refine wp_join_group (ts := [.bool])
          (fun (ch', ()) mj => ∃ hj vsj, vsj.tmp_lits = vs.tmp_lits ∧
            EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 hj vs0 vsj ∧
            EvHeap hj hp vsj R mj)
          (fun _ ⟨ch', ⟨⟩⟩ mj ⟨hj, vsj, htj, hokj, hmj⟩ => hk ch' hj vsj mj htj hokj hmj) ?_
        intro Jg1 hJg1
        refine t2_add_bin_tail_wp Γ (R_tail := ArrSet h1 congEvalGateArrs vs1 ⋆ R)
          (by dsimp only [EvHeap] at hm_pack1; framecalc using hm_pack1)
          ?_ ?_ ?_
        · intro m' hm'
          have hm_oom : EvHeap ((h1.set_oom 0#64).set_ant_sz 1#64) hp vs1 R m' := by
            dsimp only [EvHeap]
            rw [← ArrSet.congr_hdr (as := congEvalGateArrs) (vs := vs1)
              (rfl : h1.CfgEq ((h1.set_oom 0#64).set_ant_sz 1#64))]
            framecalc using hm'
          exact hJg1 (ch_in.val, ()) m'
            ⟨(h1.set_oom 0#64).set_ant_sz 1#64, vs1, htmp1, evCoreOk_oom_antsz hok1, hm_oom⟩
        · intro Jg2 hJg2
          have hm_dp := ev_carve_heap densePropArrs_sub_evalGate
            (by decide : densePropArrs.Nodup) hm_pack1
          c0_hcall hDenseProp
          refine ⟨h1, F0, F_cur, vs1, _, hok1.1.core.bounds,
            (fun a ha => hok1.1.arr_lens a (densePropArrs_sub_evalGate ha)),
            hok1.1.core.witness.toLevel0 hok1.1.core.cur_level_zero,
            hok1.1.core.nodup, hok1.1.core.dense_nonzero, hm_dp, ?_⟩
          intro ok2 h2 vs_dp2 m2 hd2 hdb2 hlen2 hlw2 hnd2 hte2 _ hno hm2
          let vs2 := cgOverlay densePropArrs vs_dp2 vs1
          have hok2 := evCoreOk_dense_prop hok1 hd2 hdb2 hlen2 hlw2 hnd2 hte2
          have htmp2 : vs2.tmp_lits = vs.tmp_lits :=
            (cgOverlay_not_mem (a := .tmp_lits) (by decide)).trans htmp1
          have hm_pack2 := ev_overlay_heap densePropArrs_sub_evalGate
            (by decide : densePropArrs.Nodup) hd2.hdr.cfg hm2
          sym =>
            fsteps_nogrp
            · ftactic => exact ⟨h2, vs2, htmp2, hok2, hm_pack2⟩
            · ftactic => exact hQ2 h2 vs2 m2 hok2 (hno hc).1 hm_pack2
        · exact hJg1 (ch_in.val, ()) m1 ⟨h1, vs1, htmp1, hok1, hm_pack1⟩

public theorem ev_t2_add_bin_step (Γ : Env)
    (hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {hp : BitVec 64} {m0 : Mem 64}
    {lhs' imm b : BitVec 32} {ch_in : Arg Val .bool}
    {k : Val .bool → Expr Val (fun ts => Tup Val ts → Mem 64 → Prop) [i64]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (himm : imm = 0#32 ∨ imm = 1#32) (h3_tmp : 3 ≤ vs.tmp_lits.length)
    (hb_eq : b = if imm = 0#32 then vs.tmp_lits[0]'(by omega) else vs.tmp_lits[1]'(by omega))
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [(lhs' ^^^ 1#32).toNat, b.toNat]))
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hm0 : EvHeap h hp vs R m0)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hk : ∀ (ch' : Bool) (hj : FullHdr) (vsj : ArrVals) (mj : Mem 64),
      vsj.tmp_lits = vs.tmp_lits →
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 hj vs0 vsj →
      EvHeap hj hp vsj R mj → wp Γ Q X (k ch') mj) :
    wp Γ Q X (t2AddBinStepExpr hp (h0.tmp_lits) lhs' imm ch_in k) m0 := by
  unfold t2AddBinStepExpr
  have hm_tl := ev_carve_single_heap (a := .tmp_lits) (by decide) hm0
  have htk : h.tmp_lits = h0.tmp_lits := congrArg FullHdrCfg.tmp_lits hok.1.hdr.cfg
  change h.tmp_lits = h0.tmp_lits at htk
  change (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
    (ArrSet h (congEvalGateArrs.filter (· ≠ .tmp_lits)) vs ⋆ R)) m0 at hm_tl
  rw [htk] at hm_tl
  rcases himm with rfl | rfl
  · simp only [↓reduceIte] at hb_eq
    have h0_idx : (BitVec.signExtend 64 (0#32 : BitVec 32)).toNat = 0 := by decide
    have h0_sext : (BitVec.signExtend 64 (0#32 : BitVec 32)).toNat < vs.tmp_lits.length := by
      omega
    have hb0 : vs.tmp_lits[0]'(by omega) = b := hb_eq.symm
    sym =>
      fsteps_nogrp
      ftactic =>
        rw [← htk] at hm_tl
        have hm_p := ev_pack_single_heap (a := .tmp_lits) (by decide)
          (by simpa only [arrAtom] using hm_tl)
        rw [hb0]
        exact ev_t2_add_bin_call Γ hAddBin hDenseProp hent hok hm_p hQ2 hk
  · have hne : (1#32 : BitVec 32) ≠ 0#32 := by decide
    simp only [hne, ↓reduceIte] at hb_eq
    have h1_idx : (BitVec.signExtend 64 (1#32 : BitVec 32)).toNat = 1 := by decide
    have h1_sext : (BitVec.signExtend 64 (1#32 : BitVec 32)).toNat < vs.tmp_lits.length := by
      omega
    have hb1 : vs.tmp_lits[1]'(by omega) = b := hb_eq.symm
    sym =>
      fsteps_nogrp
      ftactic =>
        rw [← htk] at hm_tl
        have hm_p := ev_pack_single_heap (a := .tmp_lits) (by decide)
          (by simpa only [arrAtom] using hm_tl)
        rw [hb1]
        exact ev_t2_add_bin_call Γ hAddBin hDenseProp hent hok hm_p hQ2 hk

/-! ## 4. AND2 / ITE Normalization WP (`ev_tag2_ite_norm_wp`, `ev_tag2_and2_norm_wp`) -/

private theorem ev_tag2_ite_norm_wp (Γ : Env)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hi0 : FullHdr} {vs0 vsi0 : ArrVals} {hp : BitVec 64} {m0 : Mem 64}
    {arity gtype lhs lc lt le lhs' : BitVec 32}
    {J87 : Cont [i32, i32, i32, .bool, .bool, i32, i32, i32]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hgtype : gtype = 2#32) (har3 : arity = 3#32)
    (har_cv : arity.toNat ≤ h0.cur_vars.toNat) (har_max : arity.toNat ≤ maxA)
    (hlhs_lt : lhs.toNat < 2 * h0.cur_vars.toNat)
    (hlc_lt : lc.toNat < 2 * h0.cur_vars.toNat)
    (hlt_lt : lt.toNat < 2 * h0.cur_vars.toNat)
    (hle_lt : le.toNat < 2 * h0.cur_vars.toNat)
    (hite : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α → evalLitVal α lhs.toNat =
      if evalLitVal α lc.toNat then evalLitVal α lt.toNat else evalLitVal α le.toNat)
    (hlhs'_eq : lhs' = lhs)
    (hok0 : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 hi0
      vs0 vsi0)
    (hm0 : EvHeap hi0 hp vsi0 R m0)
    (hJ87 : ∀ xs mj,
      T2Mid maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 vs0 hp gtype R xs
        mj → J87 xs mj) :
    wp Γ Q X (evTag2IteNormExpr (h0.tmp_lits) arity gtype lc lt le lhs' J87) m0 := by
  have hmx := hok0.1.core.bounds.max_vars_lt
  unfold dimacsBound at hmx
  have hcv_eq : hi0.cur_vars.toNat = h0.cur_vars.toNat := congrArg BitVec.toNat hok0.1.hdr.cur_vars
  have hcv_le : h0.cur_vars.toNat ≤ hi0.max_vars.toNat := hcv_eq ▸ hok0.1.core.bounds.cur_vars_le
  have htmpl0 : vsi0.tmp_lits.length = hi0.max_vars.toNat := hok0.1.arr_lens .tmp_lits (by decide)
  have htk0 : hi0.tmp_lits = h0.tmp_lits := congrArg FullHdrCfg.tmp_lits hok0.1.hdr.cfg
  change hi0.tmp_lits = h0.tmp_lits at htk0
  have har3n : arity.toNat = 3 := by rw [har3]; decide
  have h3_tmp : 3 ≤ vsi0.tmp_lits.length := by omega
  have h0_tmp : 0 < vsi0.tmp_lits.length := by omega
  have h1_tmp : 1 < vsi0.tmp_lits.length := by omega
  have h2_tmp : 2 < vsi0.tmp_lits.length := by omega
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
      have hm_tl := ev_carve_single_heap (a := .tmp_lits) (by decide) hm0
      change (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits vsi0.tmp_lits ⋆
        (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi0 ⋆ R)) m0 at hm_tl
      rw [htk0] at hm_tl
      have h0_sext : (BitVec.signExtend 64 (0#32 : BitVec 32)).toNat <
          vsi0.tmp_lits.length := by
        have : (BitVec.signExtend 64 (0#32 : BitVec 32)).toNat = 0 := by decide
        omega
      have h1_sext : (BitVec.signExtend 64 (1#32 : BitVec 32)).toNat <
          vsi0.tmp_lits.length := by
        have : (BitVec.signExtend 64 (1#32 : BitVec 32)).toNat = 1 := by decide
        omega
      have h2_sext : (BitVec.signExtend 64 (2#32 : BitVec 32)).toNat <
          vsi0.tmp_lits.length := by
        have : (BitVec.signExtend 64 (2#32 : BitVec 32)).toNat = 2 := by decide
        omega
      sym =>
        fsteps_nogrp
        ftactic =>
          rename_i m_new _ _ _ hm_new
          let tmp' := ((vsi0.tmp_lits.set 0 c1).set 1 t2).set 2 e2
          rw [← htk0] at hm_new
          have hm_p := ev_set_single_heap (a := .tmp_lits) (by decide)
            (rfl : hi0.CfgEq hi0) (v := tmp') (by
              change (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits tmp' ⋆
                (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi0 ⋆ R)) m_new
              framecalc using hm_new)
          have htl' : tmp'.length = hi0.max_vars.toNat := by simp [tmp', htmpl0]
          have hok' := evCoreOk_tmp hok0 htl'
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
          have htmp_self : (vsi0.set .tmp_lits tmp').tmp_lits = tmp' := rfl
          exact ⟨hi0, vsi0.set .tmp_lits tmp', hok', fun _ => ⟨hl2_lt, har_cv, har_max,
            by omega, by rw [htmp_self]; exact htmp'_lt, Or.inl rfl,
            fun h => absurd (hgtype.symm.trans h) (by decide),
            fun h => absurd (hgtype.symm.trans h) (by decide),
            fun _ => ⟨har3, by rw [htmp_self]; exact hev'⟩,
            Or.inr (Or.inr hgtype)⟩, hm_p⟩
    · intro J92 hJ92; rw [hlhs'_eq]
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
  · intro J88 hJ88
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine ⟨rfl, ev_bv32_xor1_lt_cv hlc_lt, hle_lt, hlt_lt, fun α hα => ?_⟩
          simp only [show (1 : BitVec 32) = 1#32 from rfl]
          rw [cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg, hite α hα]
          cases evalLitVal α lc.toNat <;> rfl
      · ftactic => exact ⟨rfl, hlc_lt, hlt_lt, hle_lt, hite⟩

set_option framecalc.foldPk false in
public theorem ev_tag2_and2_norm_wp (Γ : Env)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    (hEquiv : Γ.Has "kissat_congruence_equiv_fold" congEquivFoldSpec)
    (hEnq : Γ.Has "kissat_congruence_enqueue_var" congEnqVarSpec)
    (hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hi0 : FullHdr} {vs0 vsi0 : ArrVals} {hp g ctrl_off : BitVec 64} {m0 : Mem 64}
    {next_ep arity gtype lhs lc lt le lhs' a0 a1 : BitVec 32}
    {is_and2 : Bool} {J80 : Cont [i32, i32, i32, .bool, .bool, i32, i32, i32]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_ht : g_len ≤ ht_off) (hg_n : g.toNat = g_n)
    (ht2 : scr0[g_n + 1]?.getD 0#32 >>> 28 = 2#32)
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
    (hok0 : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off.toNat ht_off ht_sz scr0 scr_in h0 hi0
      vs0 vsi0)
    (hm0 : EvHeap hi0 hp vsi0 R m0)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off.toNat ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ80 : ∀ xs mj,
      T2Mid maxA F0 F_cur g_len g_n ctrl_off.toNat ht_off ht_sz scr0 scr_in h0 vs0 hp gtype R
        xs mj → J80 xs mj) :
    wp Γ Q X (evTag2And2NormExpr hp g ctrl_off (h0.scratch_buf) (h0.tmp_lits) (h0.values)
      next_ep arity gtype lc lt le lhs' a0 a1 is_and2 J80) m0 := by
  subst hg_n
  have hsc := hok0.1.core.caps.scratch_cap_lt
  have hmx := hok0.1.core.bounds.max_vars_lt
  unfold dimacsBound at hsc hmx
  have hcv_eq : hi0.cur_vars.toNat = h0.cur_vars.toNat := congrArg BitVec.toNat hok0.1.hdr.cur_vars
  have hcv_le : h0.cur_vars.toNat ≤ hi0.max_vars.toNat := hcv_eq ▸ hok0.1.core.bounds.cur_vars_le
  have htmpl0 : vsi0.tmp_lits.length = hi0.max_vars.toNat := hok0.1.arr_lens .tmp_lits (by decide)
  have hvlen0 : vsi0.values.length = 2 * hi0.max_vars.toNat := hok0.1.arr_lens .values (by decide)
  have hscr_len0 : vsi0.scratch_buf.length = hi0.scratch_cap.toNat :=
    hok0.1.arr_lens .scratch_buf (by decide)
  have htk0 : hi0.tmp_lits = h0.tmp_lits := congrArg FullHdrCfg.tmp_lits hok0.1.hdr.cfg
  have hsc0 : hi0.scratch_buf = h0.scratch_buf :=
    congrArg FullHdrCfg.scratch_buf hok0.1.hdr.cfg
  have hvl0 : hi0.values = h0.values := congrArg FullHdrCfg.values hok0.1.hdr.cfg
  change hi0.tmp_lits = h0.tmp_lits at htk0
  change hi0.scratch_buf = h0.scratch_buf at hsc0
  change hi0.values = h0.values at hvl0
  have hvs0 := cg_congValsSound_of_core hok0.1.core.witness hok0.1.core.cur_level_zero
  have hdom_all : ∀ l < 2 * h0.cur_vars.toNat, vsi0.values[l]?.getD 0#8 = 0#8 ∨
      vsi0.values[l]?.getD 0#8 = 1#8 ∨ vsi0.values[l]?.getD 0#8 = 0xFF#8 := fun l hl =>
    hvs0.domain l (hcv_eq.symm ▸ hl)
  have hev1_all : ∀ l < 2 * h0.cur_vars.toNat, vsi0.values[l]?.getD 0#8 = 1#8 →
      ∀ α, (cnfOfClauses F_cur).Sat α → evalLitVal α l = true := fun l hl hv _ hα =>
    cg_entails_eval_true (hvs0.true_sound l (hcv_eq.symm ▸ hl) hv) hα
  have har3n : arity.toNat = 3 := by rw [har3]; decide
  have h3_tmp : 3 ≤ vsi0.tmp_lits.length := by omega
  have h0_tmp : 0 < vsi0.tmp_lits.length := by omega
  have h1_tmp : 1 < vsi0.tmp_lits.length := by omega
  have h2_tmp : 2 < vsi0.tmp_lits.length := by omega
  unfold evTag2And2NormExpr
  refine wp_join_group
      (T2Mid maxA F0 F_cur g_len g.toNat ctrl_off.toNat ht_off ht_sz scr0 scr_in h0 vs0 hp gtype R)
      ?_ ?_
  · rintro _ ⟨lhs'', htag', har', nh', ch', p6, p7, p8, ⟨⟩⟩ mj h
    dsimp only [Blocks.get]; exact hJ80 (lhs'', htag', har', nh', ch', p6, p7, p8, ()) mj h
  · intro J87 hJ87
    sym =>
      fsteps_nogrp
      · ftactic =>
          obtain ⟨hlhs'_lt, ha0_lt, ha1_lt, hand_ev⟩ := hand2 hc
          refine wp_join_group (ts := [i32, i32, .bool, .bool])
            (fun (htag', har', nh', ch', ()) mj => ∃ hj vsj,
              EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off.toNat ht_off ht_sz
                scr0 scr_in h0 hj vs0 vsj ∧
              (nh' = true →
                EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype htag' har' lhs' vsj.tmp_lits) ∧
              EvHeap hj hp vsj R mj)
            ?_ ?_
          · rintro _ ⟨htag', har', nh', ch', ⟨⟩⟩ mj h
            dsimp only [Blocks.get]; exact hJ87 (lhs', htag', har', nh', ch', _, _, _, ()) mj h
          · intro J88 hJ88
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have heq_a : a0 = a1 := hc
                  have heqv : LitEquiv (cnfOfClauses F_cur) lhs'.toNat a0.toNat :=
                    ev_litEquiv_of_eval fun α hα => by
                      rw [hand_ev α hα, heq_a]; cases evalLitVal α a1.toNat <;> rfl
                  refine ev_equiv_enq2_wp Γ hEquiv hEnq hg_ht rfl hok0 hlhs'_lt ha0_lt heqv hm0 hQ2
                    fun ch' h' vs' m' _ hok' hm' => ?_
                  sym => fsteps_nogrp; ftactic => exact ⟨h', vs', hok',
                    (fun h => False.elim (Bool.noConfusion h)), hm'⟩
              · ftactic =>
                  refine wp_join_group (ts := [i32, i32, .bool, .bool])
                    (fun (htag', har', nh', ch', ()) mj => ∃ hj vsj,
                      EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off.toNat ht_off ht_sz
                        scr0 scr_in h0 hj vs0 vsj ∧
                      (nh' = true → EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype htag' har' lhs'
                        vsj.tmp_lits) ∧
                      EvHeap hj hp vsj R mj) ?_ ?_
                  · rintro _ ⟨htag', har', nh', ch', ⟨⟩⟩ mj h
                    dsimp only [Blocks.get]; exact hJ88 (htag', har', nh', ch', ()) mj h
                  · intro J90 hJ90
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
                            (fun h => False.elim (Bool.noConfusion h)), hm'⟩
                    · intro J91 hJ91
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact ⟨rfl, Or.inl hc⟩
                        · ftactic => exact ⟨rfl, Or.inr (Or.inl hc)⟩
                        · ftactic => exact ⟨rfl, Or.inr (Or.inr hc)⟩
                        · ftactic =>
                            refine wp_join_group (ts := [i32, i32, .bool, .bool])
                              (fun (htag', har', nh', ch', ()) mj => ∃ hj vsj,
                                EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off.toNat ht_off ht_sz
                                  scr0 scr_in h0 hj vs0 vsj ∧
                                (nh' = true → EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype htag'
                                  har' lhs' vsj.tmp_lits) ∧
                                EvHeap hj hp vsj R mj) ?_ ?_
                            · rintro _ ⟨htag', har', nh', ch', ⟨⟩⟩ mj h
                              dsimp only [Blocks.get]; exact hJ90 (htag', har', nh', ch', ()) mj h
                            · intro J98 hJ98
                              have hm_vl := ev_carve_single_heap (a := .values) (by decide) hm0
                              change (Eq (hi0.At hp) ⋆ array (t := i8) hi0.values vsi0.values ⋆
                                (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .values)) vsi0 ⋆ R)) m0
                                at hm_vl
                              rw [hvl0] at hm_vl
                              have hlhs'_v : lhs'.toNat < vsi0.values.length := by omega
                              have hlhs'_z : (BitVec.setWidth 64 lhs').toNat < vsi0.values.length :=
                                by bv_omega
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    rw [← hvl0] at hm_vl
                                    have hm_p := ev_pack_single_heap (a := .values) (by decide)
                                      (by simpa only [arrAtom] using hm_vl)
                                    have hv_sgt : (0#32 : BitVec 32).slt
                                        ((vsi0.values[lhs'.toNat]'hlhs'_v).signExtend 32) =
                                        true := by
                                      simpa using hc
                                    have hv1_get : vsi0.values[lhs'.toNat]?.getD 0#8 = 1#8 := by
                                      rw [List.getElem?_eq_getElem hlhs'_v, Option.getD_some]
                                      exact t2_eq1_of_sgt0 (by
                                        simpa [List.getElem?_eq_getElem hlhs'_v]
                                          using hdom_all lhs'.toNat hlhs'_lt) hv_sgt
                                    have hv1 := hev1_all lhs'.toNat hlhs'_lt hv1_get
                                    have ha0_ent : (cnfOfClauses F_cur).EntailsClause
                                        (cnfClause [a0.toNat]) :=
                                      ev_entails_of_eval fun α hα => by
                                        have h1 := hand_ev α hα; rw [hv1 α hα] at h1
                                        cases ha : evalLitVal α a0.toNat <;>
                                          cases hb : evalLitVal α a1.toNat <;>
                                          rw [ha, hb] at h1 <;>
                                          first | rfl | (exfalso; revert h1; decide)
                                    have ha1_ent : (cnfOfClauses F_cur).EntailsClause
                                        (cnfClause [a1.toNat]) :=
                                      ev_entails_of_eval fun α hα => by
                                        have h1 := hand_ev α hα; rw [hv1 α hα] at h1
                                        cases ha : evalLitVal α a0.toNat <;>
                                          cases hb : evalLitVal α a1.toNat <;>
                                          rw [ha, hb] at h1 <;>
                                          first | rfl | (exfalso; revert h1; decide)
                                    refine ev_unit_wp Γ hUnit hok0 ha0_lt ha0_ent hm_p hQ2
                                      fun ch1 h1 vs1 m1 _ _ hok1 hm1 => ?_
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        refine ev_unit_wp Γ hUnit hok1 ha1_lt ha1_ent hm1 hQ2
                                          fun ch2 h2 vs2 m2 _ _ hok2 hm2 => ?_
                                        sym => fsteps_nogrp; ftactic => exact ⟨h2, vs2, hok2,
                                          (fun h => False.elim (Bool.noConfusion h)), hm2⟩
                                · ftactic =>
                                    rw [← hvl0] at hm_vl
                                    have hm_p := ev_pack_single_heap (a := .values) (by decide)
                                      (by simpa only [arrAtom] using hm_vl)
                                    clear hm_vl
                                    refine wp_join_group (ts := [i32])
                                        (fun (m0v, ()) mj => m0 = mj ∧
                                          (m0v = a0 ∧ a0.toNat < a1.toNat ∨
                                           m0v = a1 ∧ a1.toNat ≤ a0.toNat)) ?_ ?_
                                    · rintro _ ⟨m0v, ⟨⟩⟩ mj ⟨rfl, hm0v⟩
                                      have h0_sext : (BitVec.signExtend 64
                                          (0#32 : BitVec 32)).toNat < vsi0.tmp_lits.length := by
                                        have : (BitVec.signExtend 64 (0#32 : BitVec 32)).toNat =
                                          0 := by decide
                                        omega
                                      have hm_ts := ev_carve_heap (sub := [.tmp_lits, .scratch_buf])
                                        (by decide) (by decide) hm_p
                                      clear hm_p
                                      dsimp only [ArrSet.cons, ArrSet.nil, arrAtom] at hm_ts
                                      rw [Std.ExtHashMap.sep_emp, htk0, hsc0] at hm_ts
                                      dsimp only [Blocks.get]
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          rename_i m_new hm_new
                                          have h0_eq_s : (BitVec.signExtend 64
                                              (0#32 : BitVec 32)).toNat = 0 := by decide
                                          refine wp_join_group (ts := [i32]) (fun (m1v, ()) mk =>
                                              (m0v = a0 ∧ m1v = a1 ∨ m0v = a1 ∧ m1v = a0) ∧
                                              (Eq (hi0.At hp) ⋆
                                                array (t := i32) h0.tmp_lits
                                                  (vsi0.tmp_lits.set 0 m0v) ⋆
                                                array (t := i32) h0.scratch_buf vsi0.scratch_buf ⋆
                                                (ArrSet hi0 (congEvalGateArrs.filter
                                                  (· ∉ [.tmp_lits, .scratch_buf])) vsi0 ⋆ R)) mk)
                                              ?_ ?_
                                          · rintro _ ⟨m1v, ⟨⟩⟩ mk ⟨hpair, hmk⟩
                                            have hm0v_lt : m0v.toNat < 2 * h0.cur_vars.toNat := by
                                              rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
                                            have hm1v_lt : m1v.toNat < 2 * h0.cur_vars.toNat := by
                                              rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
                                            let tmp' := (vsi0.tmp_lits.set 0 m0v).set 1 m1v
                                            have htl' : tmp'.length = hi0.max_vars.toNat := by
                                              simp [tmp', htmpl0]
                                            have h0_tl : 0 < tmp'.length := by omega
                                            have h1_tl : 1 < tmp'.length := by omega
                                            have h3_tl : 3 ≤ tmp'.length := by omega
                                            have hcap4 := t2_gn4_le_cap hstr0 hok0
                                            have hg0_lt : g.toNat < vsi0.scratch_buf.length := by
                                              omega
                                            have hg1_lt :
                                                (g + 1#64).toNat < vsi0.scratch_buf.length := by
                                              bv_omega
                                            have hg2_lt :
                                                (g + 2#64).toNat < vsi0.scratch_buf.length := by
                                              bv_omega
                                            have hg3_lt :
                                                (g + 3#64).toNat < vsi0.scratch_buf.length := by
                                              bv_omega
                                            have h0_sext' : (BitVec.signExtend 64
                                                (0#32 : BitVec 32)).toNat < tmp'.length := by
                                              have : (BitVec.signExtend 64
                                                  (0#32 : BitVec 32)).toNat = 0 := by decide
                                              omega
                                            have h1_sext : (BitVec.signExtend 64
                                                (1#32 : BitVec 32)).toNat < tmp'.length := by
                                              have : (BitVec.signExtend 64
                                                  (1#32 : BitVec 32)).toNat = 1 := by decide
                                              omega
                                            have h0_s : tmp'[0]?.getD 0#32 = m0v := by
                                              simp [tmp', h0_tmp]
                                            have h1_s : tmp'[1]?.getD 0#32 = m1v := by
                                              simp [tmp', h1_tmp]
                                            have htmp'_lt : ∀ k < 2,
                                                (tmp'[k]?.getD 0#32).toNat <
                                                  2 * h0.cur_vars.toNat := by
                                              intro k hk; rcases k with _ | _ | _
                                              · rw [h0_s]; exact hm0v_lt
                                              · rw [h1_s]; exact hm1v_lt
                                              · omega
                                            have hev_m : ∀ α : Nat → Bool,
                                                (cnfOfClauses F_cur).Sat α →
                                                evalLitVal α lhs'.toNat = (evalLitVal α m0v.toNat &&
                                                  evalLitVal α m1v.toNat) := fun α hα => by
                                              rw [hand_ev α hα]
                                              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                                              · rfl
                                              · exact Bool.and_comm ..
                                            have hev' : ∀ α : Nat → Bool,
                                                (cnfOfClauses F_cur).Sat α →
                                                evalLitVal α lhs'.toNat =
                                                  (List.range 2).all fun k =>
                                                    evalLitVal α (tmp'[k]?.getD 0#32).toNat :=
                                              fun α hα => by
                                                rw [List.range_succ, List.all_append]
                                                rw [List.range_one, List.all_cons, List.all_nil]
                                                rw [List.all_cons, List.all_nil, Bool.and_true]
                                                rw [Bool.and_true, h0_s, h1_s, hev_m α hα]
                                            dsimp only [Blocks.get]
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                rename_i m_new2 _ _ _ hm_new2
                                                rw [← htk0, ← hsc0] at hm_new2
                                                have ht_get0 : tmp'[0]'h0_tl = m0v := by simp [tmp']
                                                have ht_get1 : tmp'[1]'h1_tl = m1v := by simp [tmp']
                                                let scr' :=
                                                  (((vsi0.scratch_buf.set g.toNat lhs').set
                                                    (g.toNat + 1) (0x08000000#32 ||| 2#32)).set
                                                    (g.toNat + 2) m0v).set (g.toNat + 3) m1v
                                                have hm_pk : EvHeap hi0 hp
                                                    ((vsi0.set .tmp_lits tmp').set
                                                      .scratch_buf scr') R m_new2 :=
                                                  t2_pack_tmp_scr (tmp' := tmp')
                                                    (scr' := scr') (by
                                                      simp only [tmp', scr',
                                                        show (0x08000000#32 ||| 2#32) =
                                                          134217730#32 from rfl] at hm_new2 ⊢
                                                      framecalc using hm_new2)
                                                have hok_t := evCoreOk_tmp hok0 htl'
                                                have hgat' :
                                                    CongGateAt maxA F_cur hi0.cur_vars.toNat scr'
                                                      g_len g.toNat :=
                                                  t2_congGateAt_bin
                                                    (by rw [hscr_len0]; exact hcap4.2) hcap4.1
                                                    (by omega) (by omega) (hcv_eq ▸ hlhs'_lt)
                                                    (hcv_eq ▸ hm0v_lt) (hcv_eq ▸ hm1v_lt)
                                                    (Or.inl (by decide)) (by decide) (by decide)
                                                    (Or.inl ⟨by decide,
                                                      t2_and2GateDef_of_eval hev_m⟩)
                                                have hok_scr := t2_evCoreOk_rewrite_4 hg_ht ht2
                                                  hstr0 hok_t hcap4.2 (by decide) hgat'
                                                dsimp only [Prod.fst]
                                                rw [show (lhs' ^^^ 1 : BitVec 32) = lhs' ^^^ 1#32
                                                  from rfl]
                                                refine ev_t2_add_bin_call Γ hAddBin hDenseProp
                                                  (X := X) (lhs' := lhs') (ch_in := .imm false)
                                                  (k := fun ch1 => t2AddBinStepExpr (L := Cont)
                                                    hp (h0.tmp_lits) lhs' 1 (Arg.var ch1)
                                                    fun p159 =>
                                                    Expr.jump (ts := [i32, i32, .bool, .bool]) J98
                                                      (Arg.imm 0, (Arg.imm 2,
                                                        (Arg.imm true, (Arg.var p159, ())))))
                                                  ?_ hok_scr hm_pk hQ2 ?_
                                                · have h_ent := t2_and2_entails_bin hev_m
                                                    (by rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                                                      first | exact Or.inl rfl | exact Or.inr rfl)
                                                  refine Eq.mp (congrArg (fun x : BitVec 32 =>
                                                    (cnfOfClauses F_cur).EntailsClause
                                                      (cnfClause [(lhs' ^^^ 1#32).toNat, x.toNat]))
                                                    ?_) h_ent
                                                  clear hm_pk hm_new2 hok0 hok_t hok_scr hgat'
                                                  grind
                                                · intro ch1 hj1 vsj1 mj1 htmp1 hok1 hm1
                                                  have ht1_eq : vsj1.tmp_lits = tmp' :=
                                                    htmp1.trans (ArrVals.get_set_ne
                                                      (a := .scratch_buf) (b := .tmp_lits)
                                                      (vsi0.set .tmp_lits tmp') (by decide) scr')
                                                  refine ev_t2_add_bin_step Γ hAddBin hDenseProp
                                                    (b := m1v) (Or.inr rfl) (ht1_eq ▸ h3_tl)
                                                    (by
                                                      rw [ite_eq_right_of_eq_false _ _
                                                        (eq_false (by decide))]
                                                      have hget := congrArg (·[1]?) ht1_eq
                                                      rw [List.getElem?_eq_getElem (ht1_eq ▸ h1_tl),
                                                        List.getElem?_eq_getElem h1_tl] at hget
                                                      exact
                                                        ((Option.some.inj hget).trans ht_get1).symm)
                                                    (t2_and2_entails_bin hev_m
                                                      (by
                                                        rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
                                                          first | exact Or.inl rfl
                                                                | exact Or.inr rfl))
                                                    hok1 hm1 hQ2 ?_
                                                  intro ch2 hj2 vsj2 mj2 htmp2 hok2 hm2
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      exact ⟨hj2, vsj2, hok2, fun _ => by
                                                        rw [htmp2, ht1_eq]
                                                        exact ⟨hlhs'_lt,
                                                          by rw [show (2 : BitVec 32).toNat = 2
                                                            from rfl]; omega,
                                                          by rw [show (2 : BitVec 32).toNat = 2
                                                            from rfl]; omega,
                                                          by decide, htmp'_lt, Or.inr (Or.inl rfl),
                                                          fun _ => hev',
                                                          fun h => absurd h (by decide),
                                                          fun h => absurd h (by decide),
                                                          Or.inl rfl⟩, hm2⟩
                                          · intro J114 hJ114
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
                                    · intro J109 hJ109
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => exact ⟨rfl, Or.inl ⟨rfl, hc⟩⟩
                                        · ftactic => exact ⟨rfl, Or.inr ⟨rfl, by omega⟩⟩
      · ftactic =>
          exact ev_tag2_ite_norm_wp Γ hgtype har3 har_cv har_max hlhs_lt hlc_lt hlt_lt hle_lt
            hite (hlhs_f hc) hok0 hm0 hJ87

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
