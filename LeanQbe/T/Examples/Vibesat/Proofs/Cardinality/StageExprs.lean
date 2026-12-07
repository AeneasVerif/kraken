/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Src.Cardinality
public import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# Projected Stage `Expr` Definitions for `vibesat_card_refute`
(`Vibesat.Proofs.Cardinality.StageExprs`)

Zero hand-copied HOAS ASTs: extracts all `8` stage sub-expressions (`Pass1Outer`, `Pass1Watch`,
`Pass1Edge`, `Pass2`, `Pass3`, `Pass4`, `Pass4Check`, `Pass4Mark`) directly from
`Vibesat.Src.Cardinality.vibesat_card_refute_body` via `c0_subexpr!`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Proofs.Cardinality

open LeanQbe.T LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Vibesat.Src.Cardinality

c0_subexpr! cardPass1OuterSub from vibesat_card_refute_body at [
  letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, jnzF,
  letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, jnzF,
  letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, jnzF,
  letSkip 3, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1,
  letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 2,
  body 0, letSkip 1, jnzF]

c0_subexpr! cardPass1WatchSub from vibesat_card_refute_body at [
  letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, jnzF,
  letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, jnzF,
  letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, jnzF,
  letSkip 3, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1,
  letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 2,
  body 0, letSkip 1, jnzF, body 0, letSkip 1, jnzT, letSkip 3,
  entry, letSkip 1, loadSkip 1, letSkip 4, jnzT, letSkip 4, loadSkip 1, letSkip 6, loadSkip 1,
  letSkip 1, entry, letSkip 1, loadSkip 1, letSkip 1, jnzT, letSkip 1, loadSkip 1, letSkip 2,
  jnzT, letSkip 1]

c0_subexpr! cardPass1EdgeSub from vibesat_card_refute_body at [
  letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, jnzF,
  letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, jnzF,
  letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, jnzF,
  letSkip 3, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1,
  letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 2,
  body 0, letSkip 1, jnzF, body 0, letSkip 1, jnzT, letSkip 3,
  entry, letSkip 1, loadSkip 1, letSkip 4, jnzT, letSkip 4, loadSkip 1, letSkip 6, loadSkip 1,
  letSkip 1, entry, letSkip 1, loadSkip 1, letSkip 1, jnzT, letSkip 1, loadSkip 1, letSkip 2,
  jnzT, letSkip 1, body 0, letSkip 1, jnzT, letSkip 2, loadSkip 1, entry, letSkip 2, jnzT,
  letSkip 2, entry, letSkip 1, jnzT, letSkip 2, jnzT, letSkip 1, loadSkip 1, letSkip 4, jnzT,
  letSkip 3, entry, letSkip 2, jnzT]

c0_subexpr! cardPass2Sub from vibesat_card_refute_body at [
  letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, jnzF,
  letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, jnzF,
  letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, jnzF,
  letSkip 3, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1,
  letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 2,
  body 0, letSkip 1, jnzF, body 0, letSkip 1, jnzF, jnzT]

c0_subexpr! cardPass3Sub from vibesat_card_refute_body at [
  letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, jnzF,
  letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, jnzF,
  letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, jnzF,
  letSkip 3, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1,
  letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 2,
  body 0, letSkip 1, jnzF, body 0, letSkip 1, jnzF, jnzT, body 0, letSkip 1, jnzF]

c0_subexpr! cardPass4Sub from vibesat_card_refute_body at [
  letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, jnzF,
  letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, jnzF,
  letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, jnzF,
  letSkip 3, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1,
  letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 2,
  body 0, letSkip 1, jnzF, body 0, letSkip 1, jnzF, jnzT, body 0, letSkip 1, jnzF,
  body 0, letSkip 1, jnzF, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1]

c0_subexpr! cardPass4CheckSub from vibesat_card_refute_body at [
  letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, jnzF,
  letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, jnzF,
  letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, jnzF,
  letSkip 3, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1,
  letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 2,
  body 0, letSkip 1, jnzF, body 0, letSkip 1, jnzF, jnzT, body 0, letSkip 1, jnzF,
  body 0, letSkip 1, jnzF, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1,
  entry, body 0, letSkip 2, jnzT, letSkip 2, loadSkip 1, letSkip 3, loadSkip 1, letSkip 1,
  callSkip 1, letSkip 1, entry, letSkip 3, jnzT, letSkip 1, jnzT, letSkip 4, jnzT, entry]

c0_subexpr! cardPass4MarkSub from vibesat_card_refute_body at [
  letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, jnzF,
  letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, jnzF,
  letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, jnzF,
  letSkip 3, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1,
  letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 2,
  body 0, letSkip 1, jnzF, body 0, letSkip 1, jnzF, jnzT, body 0, letSkip 1, jnzF,
  body 0, letSkip 1, jnzF, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1,
  entry, body 0, letSkip 2, jnzT, letSkip 2, loadSkip 1, letSkip 3, loadSkip 1, letSkip 1,
  callSkip 1, letSkip 1, entry, letSkip 3, jnzT, letSkip 1, jnzT, letSkip 4, jnzT, body 0,
  entry, jnzT, letSkip 1, jnzT]

public noncomputable abbrev cardPass1EdgeExpr
    (u_v parPtr cszPtr degPtr seenPtr : Val i64) (v_v : Val i32)
    (J_edge : Cont [.bool]) : Expr Val Cont [i64] :=
  cardPass1EdgeSub parPtr cszPtr degPtr seenPtr false u_v v_v (J_edge, ())

public noncomputable abbrev cardPass1WatchExpr
    (nlits valsPtr wstkPtr parPtr cszPtr degPtr seenPtr u_v endBv : Val i64)
    (anyE : Val .bool) (offBv : Val i64)
    (J_watch : Cont [.bool]) : Expr Val Cont [i64] :=
  cardPass1WatchSub nlits valsPtr wstkPtr parPtr cszPtr degPtr seenPtr anyE u_v offBv
    (J_watch, ()) endBv

public noncomputable abbrev cardPass4MarkExpr
    (hp valsPtr pusedPtr arPtr cref pigeons holes : Val i64) (sz : Val i32)
    (J_mark : Cont [i64, i32]) : Expr Val Cont [i64] :=
  cardPass4MarkSub hp valsPtr pusedPtr 0#64 holes arPtr pigeons cref sz (J_mark, ())

public noncomputable abbrev cardPass4CheckExpr
    (nlits valsPtr parPtr cszPtr pusedPtr arPtr cref : Val i64) (sz : Val i32)
    (J_chk : Cont [.bool, i32, i32]) : Expr Val Cont [i64] :=
  cardPass4CheckSub nlits valsPtr parPtr cszPtr pusedPtr arPtr 0#64 cref sz (J_chk, ())

public noncomputable abbrev cardPass4Expr
    (hp nlits valsPtr parPtr cszPtr pusedPtr holes arPtr alen : Val i64) : Expr Val Cont [i64] :=
  cardPass4Sub hp nlits valsPtr parPtr cszPtr pusedPtr 0#64 holes arPtr alen

end LeanQbe.T.Examples.Vibesat.Proofs.Cardinality
