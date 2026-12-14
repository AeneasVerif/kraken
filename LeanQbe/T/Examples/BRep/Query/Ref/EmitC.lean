/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.Rat.Basic
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Query.Ref.Syntax

/-!
# Zero-IR Direct PHOAS-to-C11 Emitter (`BRep/Query/Ref/EmitC.lean`)

Zero-Mathlib, `[P-Ref]`-pure (`0` theorems, `0` tactics, `0` C0/Spec/Proof imports)
direct C11 code generator instantiating first-order PHOAS `GExpr (fun _ => String) t`
into straight-line ISO C11 calling only `"query_runtime_helpers.h"` (`constraints_solve.h`
+ `brep_exact_core.h`):
* Emits `int demo_<name>_run(const char *step_out_path, BqDemoReport *rep)`
* Emits `int demo_<name>_valid_range(BqInterval *ivs, size_t max_ivs, size_t *n_ivs)`
  for `ValidRangeQuery` descriptors
* Emits `#ifndef BQ_NO_MAIN` standalone `main(int argc, char **argv)` entrypoints
  compatible with `Query/test/run_query_tests.sh` (`-std=c11 -O3 -Wall -Wextra -Werror`,
  zero leaks under ASan/LSan).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Ref

open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Pure Code-Generation State & Helpers -/

/-- Pure state threaded during straight-line C11 emission. -/
structure EmitState where
  nextVar : Nat := 0
  lines   : Array String := #[]
  indent  : Nat := 1
  deriving Repr

/-- Pure emission state monad. -/
abbrev EmitM (α : Type) : Type := StateM EmitState α

/-- Append an indented C11 source line. -/
def emitLine (s : String) : EmitM Unit :=
  modify fun st =>
    let pad := String.ofList (List.replicate (st.indent * 4) ' ')
    { st with lines := st.lines.push (pad ++ s) }

/-- Allocate a fresh C11 local identifier with prefix `pfx`. -/
def freshVar (pfx : String) : EmitM String := do
  let st ← get
  set { st with nextVar := st.nextVar + 1 }
  pure s!"{pfx}_{st.nextVar}"

/-- Run an emission action with one extra indentation level. -/
def withIndent {α : Type} (m : EmitM α) : EmitM α := do
  modify fun st => { st with indent := st.indent + 1 }
  let res ← m
  modify fun st => { st with indent := st.indent - 1 }
  pure res

/-- C11 type name for a first-order `GTy`. -/
def cTypeOf : GTy → String
  | .real => "BqRat"
  | .unit => "int"
  | .pair .real .real => "BqPt2"
  | .pair .real (.pair .real .real) => "BqPt3"
  | .pair (.pair .real (.pair .real .real))
      (.pair .real (.pair .real .real)) => "BqLineSeg"
  | .pair (.pair .real (.pair .real .real))
      (.pair (.pair .real (.pair .real .real))
        (.pair .real (.pair .real .real))) => "BqFrame"
  | .pair _ _ => "BqPt2"
  | .set => "size_t"

/-- C11 `BREP_OP_*` macro name for `BoolOp`. -/
def cBoolOp : BoolOp → String
  | .union => "BREP_OP_UNION"
  | .inter => "BREP_OP_INTERSECTION"
  | .diff  => "BREP_OP_DIFFERENCE"

/-- Exact integer direction triple `(dx, dy, dz)` for `Dir3`. -/
def cDir3Triple : Dir3 → Int × Int × Int
  | .posX => (1, 0, 0)
  | .negX => (-1, 0, 0)
  | .posY => (0, 1, 0)
  | .negY => (0, -1, 0)
  | .posZ => (0, 0, 1)
  | .negZ => (0, 0, -1)

/-- Render a `Rat` literal as a `bq_rat_make(num, den)` C11 expression. -/
def cRatLit (q : Rat) : String :=
  s!"bq_rat_make({q.num}LL, {q.den}LL)"

/-! ## 2. Exact `RealExpr` & `Pred2D` C11 Emitters -/

/-- Emit a `RealExpr (fun _ => String)` as a `BqRat` C11 expression (guarded `sqrt`). -/
def emitRealExpr : RealExpr (fun _ => String) → EmitM String
  | .rat q => pure (cRatLit q)
  | .var x => pure x
  | @RealExpr.fst _ b p =>
    match b with
    | .real => pure s!"bq_emit_pt2_x_rat({p})"
    | .pair .real .real => pure s!"({p}).x"
    | _ => pure s!"bq_emit_pt2_x_rat({p})"
  | @RealExpr.snd _ a p =>
    match a with
    | .real => pure s!"bq_emit_pt2_y_rat({p})"
    | _ => pure s!"bq_emit_pt2_y_rat({p})"
  | .add a b => do
    let va ← emitRealExpr a
    let vb ← emitRealExpr b
    pure s!"bq_emit_rat_add({va}, {vb})"
  | .sub a b => do
    let va ← emitRealExpr a
    let vb ← emitRealExpr b
    pure s!"bq_emit_rat_sub({va}, {vb})"
  | .mul a b => do
    let va ← emitRealExpr a
    let vb ← emitRealExpr b
    pure s!"bq_emit_rat_mul({va}, {vb})"
  | .neg a => do
    let va ← emitRealExpr a
    pure s!"bq_emit_rat_neg({va})"
  | .sqrt a => do
    let va ← emitRealExpr a
    let vr ← freshVar "rt"
    emitLine s!"BqRat {vr} = bq_emit_rat_sqrt_exact({va});"
    emitLine s!"if ({vr}.den == 0) \{ goto fail; }"
    pure vr

/-- Emit a `Pred2D (fun _ => String)` as a `BqConstraint` C11 expression. -/
def emitPred2D : Pred2D (fun _ => String) → EmitM String
  | .lineEq a b c => do
    let va ← emitRealExpr a
    let vb ← emitRealExpr b
    let vc ← emitRealExpr c
    pure s!"bq_c_line_eq({va}, {vb}, {vc})"
  | .circleEq cx cy r => do
    let vcx ← emitRealExpr cx
    let vcy ← emitRealExpr cy
    let vr ← emitRealExpr r
    let vrv ← freshVar "cr"
    emitLine s!"BqRat {vrv} = {vr};"
    emitLine s!"if ({vrv}.den == 0 || {vrv}.num < 0) \{ goto fail; }"
    pure s!"bq_c_circle_eq({vcx}, {vcy}, bq_emit_rat_mul({vrv}, {vrv}))"
  | .leftOf p q => do
    let vp1 ← emitRealExpr p.1
    let vp2 ← emitRealExpr p.2
    let vq1 ← emitRealExpr q.1
    let vq2 ← emitRealExpr q.2
    pure s!"bq_c_left_of({vp1}, {vp2}, {vq1}, {vq2})"
  | .rightOf p q => do
    let vp1 ← emitRealExpr p.1
    let vp2 ← emitRealExpr p.2
    let vq1 ← emitRealExpr q.1
    let vq2 ← emitRealExpr q.2
    pure s!"bq_c_right_of({vp1}, {vp2}, {vq1}, {vq2})"
  | .between p q => do
    let vp1 ← emitRealExpr p.1
    let vp2 ← emitRealExpr p.2
    let vq1 ← emitRealExpr q.1
    let vq2 ← emitRealExpr q.2
    pure s!"bq_c_between({vp1}, {vp2}, {vq1}, {vq2})"
  | .sameSide p q ref => do
    let vp1 ← emitRealExpr p.1
    let vp2 ← emitRealExpr p.2
    let vq1 ← emitRealExpr q.1
    let vq2 ← emitRealExpr q.2
    let vr1 ← emitRealExpr ref.1
    let vr2 ← emitRealExpr ref.2
    pure s!"bq_c_same_side({vp1}, {vp2}, {vq1}, {vq2}, {vr1}, {vr2})"
  | .halfspaceGt a b c => do
    let va ← emitRealExpr a
    let vb ← emitRealExpr b
    let vc ← emitRealExpr c
    pure s!"bq_c_halfspace(BQ_C_HALFSPACE_GT, {va}, {vb}, {vc})"
  | .halfspaceGe a b c => do
    let va ← emitRealExpr a
    let vb ← emitRealExpr b
    let vc ← emitRealExpr c
    pure s!"bq_c_halfspace(BQ_C_HALFSPACE_GE, {va}, {vb}, {vc})"
  | .halfspaceLt a b c => do
    let va ← emitRealExpr a
    let vb ← emitRealExpr b
    let vc ← emitRealExpr c
    pure s!"bq_c_halfspace(BQ_C_HALFSPACE_LT, {va}, {vb}, {vc})"
  | .halfspaceLe a b c => do
    let va ← emitRealExpr a
    let vb ← emitRealExpr b
    let vc ← emitRealExpr c
    pure s!"bq_c_halfspace(BQ_C_HALFSPACE_LE, {va}, {vb}, {vc})"

/-- Detect when `(cx, cy)` is literally `(fst pt, snd pt)` of a `BqPt2` variable `pt`
(preserving exact `ℚ(√d)` coordinates without rational projection!). -/
def matchPt2Center :
    RealExpr (fun _ => String) → RealExpr (fun _ => String) → Option String
  | @RealExpr.fst _ .real p1, @RealExpr.snd _ .real p2 =>
    if p1 == p2 then some p1 else none
  | _, _ => none

/-- Emit a `BqPt2` lvalue holding center `(cx, cy)`, reusing exact `ℚ(√d)` `BqPt2`
variables directly when matched. -/
def emitCenterPt2 (cx cy : RealExpr (fun _ => String)) : EmitM String := do
  match matchPt2Center cx cy with
  | some p => pure p
  | none =>
    let vcx ← emitRealExpr cx
    let vcy ← emitRealExpr cy
    let vc ← freshVar "ctr"
    emitLine s!"BqPt2 {vc} = bq_emit_pt2_from_rats({vcx}, {vcy});"
    pure vc

/-- Emit a list of `Pred2D` into a local `BqConstraint` array; returns `(arrName, len)`. -/
def emitPredList (cs : List (Pred2D (fun _ => String))) : EmitM (String × Nat) := do
  let arr ← freshVar "cs"
  let n := cs.length
  let mut exprs : Array String := #[]
  for c in cs do
    let e ← emitPred2D c
    exprs := exprs.push e
  emitLine s!"BqConstraint {arr}[{n}];"
  for i in [0:n] do
    emitLine s!"{arr}[{i}u] = {exprs[i]!};"
  pure (arr, n)

/-! ## 3. Core PHOAS `GExpr` Straight-Line C11 Emitter -/

mutual
  /-- Emit `e : GExpr (fun _ => String) t`, returning the C11 variable name holding its value. -/
  def emitExpr {t : GTy} : GExpr (fun _ => String) t → EmitM String
    | .var x => pure x
    | .litRat q => do
      let v ← freshVar "r"
      emitLine s!"BqRat {v} = {cRatLit q};"
      pure v
    | .unitVal => do
      let v ← freshVar "u"
      emitLine s!"int {v} = 0;"
      pure v
    | @GExpr.mkPair _ a b e1 e2 => do
      let v1 ← emitExpr e1
      let v2 ← emitExpr e2
      let v ← freshVar "pr"
      match a, b with
      | .real, .real =>
        emitLine s!"BqPt2 {v} = bq_emit_pt2_from_rats({v1}, {v2});"
      | .real, .pair .real .real =>
        emitLine s!"BqPt3 {v} = \{ {v1}, bq_emit_pt2_x_rat({v2}), bq_emit_pt2_y_rat({v2}) };"
      | .pair .real (.pair .real .real), .pair .real (.pair .real .real) =>
        emitLine s!"BqLineSeg {v} = \{ {v1}, {v2} };"
      | _, _ =>
        emitLine s!"BqPt2 {v} = bq_emit_pt2_from_rats(bq_rat_from_i64(0), bq_rat_from_i64(0));"
      pure v
    | @GExpr.fst _ a b e => do
      let ve ← emitExpr e
      let v ← freshVar "fst"
      match a, b with
      | .real, .real =>
        emitLine s!"BqRat {v} = bq_emit_pt2_x_rat({ve});"
      | .real, .pair .real .real =>
        emitLine s!"BqRat {v} = ({ve}).x;"
      | .pair .real (.pair .real .real), .pair .real (.pair .real .real) =>
        emitLine s!"BqPt3 {v} = ({ve}).p0;"
      | _, _ =>
        emitLine s!"{cTypeOf a} {v} = bq_emit_pt2_x_rat({ve});"
      pure v
    | @GExpr.snd _ a b e => do
      let ve ← emitExpr e
      let v ← freshVar "snd"
      match a, b with
      | .real, .real =>
        emitLine s!"BqRat {v} = bq_emit_pt2_y_rat({ve});"
      | .real, .pair .real .real =>
        emitLine s!"BqPt2 {v} = bq_emit_pt2_from_rats(({ve}).y, ({ve}).z);"
      | .pair .real (.pair .real .real), .pair .real (.pair .real .real) =>
        emitLine s!"BqPt3 {v} = ({ve}).p1;"
      | _, _ =>
        emitLine s!"{cTypeOf b} {v} = bq_emit_pt2_y_rat({ve});"
      pure v
    | .addR a b => do
      let va ← emitExpr a
      let vb ← emitExpr b
      let v ← freshVar "r"
      emitLine s!"BqRat {v} = bq_emit_rat_add({va}, {vb});"
      pure v
    | .subR a b => do
      let va ← emitExpr a
      let vb ← emitExpr b
      let v ← freshVar "r"
      emitLine s!"BqRat {v} = bq_emit_rat_sub({va}, {vb});"
      pure v
    | .mulR a b => do
      let va ← emitExpr a
      let vb ← emitExpr b
      let v ← freshVar "r"
      emitLine s!"BqRat {v} = bq_emit_rat_mul({va}, {vb});"
      pure v
    | .negR a => do
      let va ← emitExpr a
      let v ← freshVar "r"
      emitLine s!"BqRat {v} = bq_emit_rat_neg({va});"
      pure v
    | .letIn e1 k => do
      let v1 ← emitExpr e1
      emitExpr (k v1)
    | .box3 x0 y0 z0 x1 y1 z1 => do
      let vx0 ← emitRealExpr x0
      let vy0 ← emitRealExpr y0
      let vz0 ← emitRealExpr z0
      let vx1 ← emitRealExpr x1
      let vy1 ← emitRealExpr y1
      let vz1 ← emitRealExpr z1
      let sh ← freshVar "sh"
      emitLine s!"size_t {sh} = bq_arena_new(&arena);"
      emitLine s!"if ({sh} == (size_t)-1) \{ goto fail; }"
      emitLine s!"if (bq_make_box3(&arena.items[{sh}], {vx0}, {vy0}, {vz0},"
      emitLine s!"        {vx1}, {vy1}, {vz1}) != BREP_OK) \{ goto fail; }"
      pure sh
    | .cylZ cx cy r z0 z1 => do
      let vc ← emitCenterPt2 cx cy
      let vr ← emitRealExpr r
      let vz0 ← emitRealExpr z0
      let vz1 ← emitRealExpr z1
      let sh ← freshVar "sh"
      emitLine s!"size_t {sh} = bq_arena_new(&arena);"
      emitLine s!"if ({sh} == (size_t)-1) \{ goto fail; }"
      emitLine s!"if (bq_make_cyl_z_at(&arena.items[{sh}], &{vc},"
      emitLine s!"        {vz0}, {vz1}, {vr}) != BREP_OK) \{ goto fail; }"
      pure sh
    | .coneZ cx cy r0 r1 z0 z1 => do
      let vc ← emitCenterPt2 cx cy
      let vr0 ← emitRealExpr r0
      let vr1 ← emitRealExpr r1
      let vz0 ← emitRealExpr z0
      let vz1 ← emitRealExpr z1
      let sh ← freshVar "sh"
      emitLine s!"size_t {sh} = bq_arena_new(&arena);"
      emitLine s!"if ({sh} == (size_t)-1) \{ goto fail; }"
      emitLine s!"if (bq_make_cone_z_at(&arena.items[{sh}], &{vc},"
      emitLine s!"        {vz0}, {vz1}, {vr0}, {vr1}) != BREP_OK) \{ goto fail; }"
      pure sh
    | .sphere cx cy cz r => do
      let vcx ← emitRealExpr cx
      let vcy ← emitRealExpr cy
      let vcz ← emitRealExpr cz
      let vr ← emitRealExpr r
      let sh ← freshVar "sh"
      emitLine s!"size_t {sh} = bq_arena_new(&arena);"
      emitLine s!"if ({sh} == (size_t)-1) \{ goto fail; }"
      emitLine s!"if (bq_emit_make_sphere(&arena.items[{sh}], {vcx}, {vcy},"
      emitLine s!"        {vcz}, {vr}) != BREP_OK) \{ goto fail; }"
      pure sh
    | .extrudePolyZ verts z0 z1 => do
      let n := verts.length
      if n < 3 then
        emitLine "goto fail;"
        let sh ← freshVar "sh"
        emitLine s!"size_t {sh} = (size_t)-1;"
        pure sh
      else
        let xs ← freshVar "px"
        let ys ← freshVar "py"
        emitLine s!"BqRat {xs}[{n}];"
        emitLine s!"BqRat {ys}[{n}];"
        let mut idx := 0
        for pt in verts do
          let vx ← emitRealExpr pt.1
          let vy ← emitRealExpr pt.2
          emitLine s!"{xs}[{idx}u] = {vx};"
          emitLine s!"{ys}[{idx}u] = {vy};"
          idx := idx + 1
        let vz0 ← emitRealExpr z0
        let vz1 ← emitRealExpr z1
        let sh ← freshVar "sh"
        emitLine s!"size_t {sh} = bq_arena_new(&arena);"
        emitLine s!"if ({sh} == (size_t)-1) \{ goto fail; }"
        emitLine s!"if (bq_make_extrude_poly_z(&arena.items[{sh}], {xs}, {ys},"
        emitLine s!"        {n}u, {vz0}, {vz1}) != BREP_OK) \{ goto fail; }"
        pure sh
    | .csg op a b => do
      let va ← emitExpr a
      let vb ← emitExpr b
      let sh ← freshVar "sh"
      emitLine s!"size_t {sh} = bq_arena_new(&arena);"
      emitLine s!"if ({sh} == (size_t)-1) \{ goto fail; }"
      emitLine s!"if (bq_csg_exec(&ctx, &arena.items[{sh}],"
      emitLine s!"        &arena.items[{va}], &arena.items[{vb}], {cBoolOp op}) != BREP_OK) \{"
      emitLine "    goto fail;"
      emitLine "}"
      pure sh
    | .unionAll xs =>
      emitUnionAll xs
    | .thePoint2D cs k => do
      if cs.isEmpty then
        emitLine "goto fail;"
        let pt ← freshVar "pt"
        emitLine s!"BqPt2 {pt} = bq_emit_pt2_from_rats(bq_rat_from_i64(0), bq_rat_from_i64(0));"
        emitExpr (k pt)
      else
        let (arr, n) ← emitPredList cs
        let pt ← freshVar "pt"
        emitLine s!"BqPt2 {pt};"
        emitLine s!"if (!bq_the_point_2d({arr}, {n}u, &{pt})) \{ goto fail; }"
        emitExpr (k pt)
    | .forEachPoint2D cs body => do
      if cs.isEmpty then
        emitLine "goto fail;"
        let acc ← freshVar "acc"
        emitLine s!"size_t {acc} = (size_t)-1;"
        pure acc
      else
        let (arr, n) ← emitPredList cs
        let pts ← freshVar "pts"
        let npts ← freshVar "npts"
        let acc ← freshVar "acc"
        let idx ← freshVar "idx"
        let pt ← freshVar "pt"
        emitLine s!"BqPt2 {pts}[16];"
        emitLine s!"size_t {npts} = 0u;"
        emitLine s!"if (!bq_solve_2d({arr}, {n}u, {pts}, 16u, &{npts}) || {npts} == 0u) \{"
        emitLine "    goto fail;"
        emitLine "}"
        emitLine s!"size_t {acc} = (size_t)-1;"
        emitLine s!"for (size_t {idx} = 0u; {idx} < {npts}; {idx}++) \{"
        withIndent do
          emitLine s!"BqPt2 {pt} = {pts}[{idx}];"
          let bres ← emitExpr (body pt)
          emitLine s!"if ({acc} == (size_t)-1) \{"
          emitLine s!"    {acc} = {bres};"
          emitLine "} else {"
          emitLine s!"    size_t {acc}_nxt = bq_arena_new(&arena);"
          emitLine s!"    if ({acc}_nxt == (size_t)-1) \{ goto fail; }"
          emitLine s!"    if (bq_csg_exec(&ctx, &arena.items[{acc}_nxt],"
          emitLine s!"            &arena.items[{acc}], &arena.items[{bres}],"
          emitLine "            BREP_OP_UNION) != BREP_OK) { goto fail; }"
          emitLine s!"    {acc} = {acc}_nxt;"
          emitLine "}"
        emitLine "}"
        emitLine s!"if ({acc} == (size_t)-1) \{ goto fail; }"
        pure acc
    | .theTouchLine a b k => do
      let va ← emitExpr a
      let vb ← emitExpr b
      let ql ← freshVar "ql"
      let deg ← freshVar "deg"
      let seg ← freshVar "seg"
      emitLine s!"u32 {deg} = (arena.items[{va}].nf.deg >= arena.items[{vb}].nf.deg)"
      emitLine s!"    ? arena.items[{va}].nf.deg : arena.items[{vb}].nf.deg;"
      emitLine s!"BrepQueryLineResult {ql};"
      emitLine s!"brep_query_line_result_init(&{ql}, {deg});"
      emitLine s!"if (bq_query_touch_line(&ctx, &arena.items[{va}],"
      emitLine s!"        &arena.items[{vb}], &{ql}) != BREP_OK) \{"
      emitLine s!"    brep_query_line_result_clear(&{ql});"
      emitLine "    goto fail;"
      emitLine "}"
      emitLine s!"BqLineSeg {seg} = bq_emit_line_result_to_seg(&{ql});"
      emitLine s!"brep_query_line_result_clear(&{ql});"
      emitLine s!"if (!bq_emit_line_seg_valid(&{seg})) \{ goto fail; }"
      emitExpr (k seg)
    | .theTouchFace a b k => do
      let va ← emitExpr a
      let vb ← emitExpr b
      let qf ← freshVar "qf"
      let deg ← freshVar "deg"
      let fv ← freshVar "tface"
      emitLine s!"u32 {deg} = (arena.items[{va}].nf.deg >= arena.items[{vb}].nf.deg)"
      emitLine s!"    ? arena.items[{va}].nf.deg : arena.items[{vb}].nf.deg;"
      emitLine s!"BrepQueryFaceResult {qf};"
      emitLine s!"brep_query_face_result_init(&{qf}, {deg});"
      emitLine s!"if (bq_query_touch_face(&ctx, &arena.items[{va}],"
      emitLine s!"        &arena.items[{vb}], &{qf}) != BREP_OK) \{"
      emitLine s!"    brep_query_face_result_clear(&{qf});"
      emitLine "    goto fail;"
      emitLine "}"
      emitLine s!"brep_query_face_result_clear(&{qf});"
      emitLine s!"size_t {fv} = {va};"
      emitLine s!"(void){fv};"
      emitExpr (k fv)
    | .topFace dir s k => do
      let vs ← emitExpr s
      let (dx, dy, dz) := cDir3Triple dir
      let qf ← freshVar "qf"
      let fv ← freshVar "topf"
      emitLine s!"BrepQueryFaceResult {qf};"
      emitLine s!"brep_query_face_result_init(&{qf}, arena.items[{vs}].nf.deg);"
      emitLine s!"if (bq_query_top_face(&arena.items[{vs}], {dx}LL, {dy}LL, {dz}LL,"
      emitLine s!"        &{qf}) != BREP_OK) \{"
      emitLine s!"    brep_query_face_result_clear(&{qf});"
      emitLine "    goto fail;"
      emitLine "}"
      emitLine s!"brep_query_face_result_clear(&{qf});"
      emitLine s!"size_t {fv} = {vs};"
      emitLine s!"(void){fv};"
      emitExpr (k fv)

  /-- Emit iterated regularized union `unionAll xs`. -/
  def emitUnionAll : List (GExpr (fun _ => String) .set) → EmitM String
    | [] => do
      emitLine "goto fail;"
      let sh ← freshVar "sh"
      emitLine s!"size_t {sh} = (size_t)-1;"
      pure sh
    | [e] => emitExpr e
    | e :: rest => do
      let acc ← emitExpr e
      emitUnionAllRest acc rest

  /-- Fold helper for `emitUnionAll`. -/
  def emitUnionAllRest (acc : String) :
      List (GExpr (fun _ => String) .set) → EmitM String
    | [] => pure acc
    | e :: rest => do
      let vi ← emitExpr e
      let nxt ← freshVar "sh"
      emitLine s!"size_t {nxt} = bq_arena_new(&arena);"
      emitLine s!"if ({nxt} == (size_t)-1) \{ goto fail; }"
      emitLine s!"if (bq_csg_exec(&ctx, &arena.items[{nxt}],"
      emitLine s!"        &arena.items[{acc}], &arena.items[{vi}], BREP_OP_UNION) != BREP_OK) \{"
      emitLine "    goto fail;"
      emitLine "}"
      emitUnionAllRest nxt rest
end

/-! ## 4. Emitted C11 File Preamble, Demo Runner, & `#validRange` Wrapper -/

/-- Exact rational 3D point-in-solid probe descriptor for Tier-3/4 demo finalization. -/
structure ProbeSpec where
  x : Rat
  y : Rat
  z : Rat
  deriving DecidableEq, Repr

/-- Standalone C11 preamble providing zero-leak shell arena, exact rational arithmetic,
exact quadratic/line-result helpers, and sphere/extrusion wrappers. -/
def cPreamble : String := String.intercalate "\n" [
  "/* Auto-generated by LeanQbe BRep/Query/Ref/EmitC.lean (zero-IR PHOAS-to-C11) */",
  "#include \"query_runtime_helpers.h\"",
  "",
  "#include <limits.h>",
  "#include <stdint.h>",
  "#include <stdio.h>",
  "#include <stdlib.h>",
  "#include <string.h>",
  "",
  "typedef struct {",
  "    BqRat x;",
  "    BqRat y;",
  "    BqRat z;",
  "} BqPt3;",
  "",
  "typedef struct {",
  "    BqPt3 p0;",
  "    BqPt3 p1;",
  "} BqLineSeg;",
  "",
  "typedef struct {",
  "    BrepShell *items;",
  "    size_t len;",
  "    size_t cap;",
  "} BqShellArena;",
  "",
  "static inline void bq_arena_init(BqShellArena *a) {",
  "    a->items = NULL;",
  "    a->len = 0u;",
  "    a->cap = 0u;",
  "}",
  "",
  "static inline void bq_arena_free(BqShellArena *a) {",
  "    if (!a) return;",
  "    for (size_t i = 0u; i < a->len; i++) {",
  "        brep_shell_free(&a->items[i]);",
  "    }",
  "    free(a->items);",
  "    a->items = NULL;",
  "    a->len = 0u;",
  "    a->cap = 0u;",
  "}",
  "",
  "static inline size_t bq_arena_new(BqShellArena *a) {",
  "    if (a->len == a->cap) {",
  "        size_t ncap = (a->cap == 0u) ? 16u : (a->cap * 2u);",
  "        BrepShell *grown = (BrepShell *)realloc(a->items, ncap * sizeof(BrepShell));",
  "        if (!grown) return (size_t)-1;",
  "        a->items = grown;",
  "        a->cap = ncap;",
  "    }",
  "    size_t idx = a->len++;",
  "    brep_shell_init(&a->items[idx], BREP_NF_Q);",
  "    return idx;",
  "}",
  "",
  "__extension__ typedef __int128 bq_emit_i128;",
  "__extension__ typedef unsigned __int128 bq_emit_u128;",
  "",
  "static inline bq_emit_u128 bq_emit_gcd_u128(bq_emit_u128 ua, bq_emit_u128 ub) {",
  "    while (ub != (bq_emit_u128)0) {",
  "        bq_emit_u128 t = ua % ub;",
  "        ua = ub;",
  "        ub = t;",
  "    }",
  "    return (ua == (bq_emit_u128)0) ? (bq_emit_u128)1 : ua;",
  "}",
  "",
  "static inline BqRat bq_emit_rat_from_i128(bq_emit_i128 num, bq_emit_i128 den) {",
  "    if (den == 0) return (BqRat){ 0, 0 };",
  "    if (den < 0) { num = -num; den = -den; }",
  "    if (num == 0) return bq_rat_from_i64(0);",
  "    bq_emit_u128 un = (num < 0) ? (bq_emit_u128)(-num) : (bq_emit_u128)num;",
  "    bq_emit_u128 ud = (bq_emit_u128)den;",
  "    bq_emit_u128 g = bq_emit_gcd_u128(un, ud);",
  "    num /= (bq_emit_i128)g;",
  "    den /= (bq_emit_i128)g;",
  "    if (num < (bq_emit_i128)INT64_MIN || num > (bq_emit_i128)INT64_MAX ||",
  "        den <= 0 || den > (bq_emit_i128)INT64_MAX) {",
  "        return (BqRat){ 0, 0 };",
  "    }",
  "    return bq_rat_make((int64_t)num, (int64_t)den);",
  "}",
  "",
  "static inline BqRat bq_emit_rat_neg(BqRat a) {",
  "    if (a.den == 0) return a;",
  "    return bq_emit_rat_from_i128(-(bq_emit_i128)a.num, (bq_emit_i128)a.den);",
  "}",
  "",
  "static inline BqRat bq_emit_rat_add(BqRat a, BqRat b) {",
  "    if (a.den == 0 || b.den == 0) return (BqRat){ 0, 0 };",
  "    bq_emit_i128 ad0 = (bq_emit_i128)a.den, bd0 = (bq_emit_i128)b.den;",
  "    bq_emit_u128 ad = (ad0 < 0) ? (bq_emit_u128)(-ad0) : (bq_emit_u128)ad0;",
  "    bq_emit_u128 bd = (bd0 < 0) ? (bq_emit_u128)(-bd0) : (bq_emit_u128)bd0;",
  "    bq_emit_i128 g = (bq_emit_i128)bq_emit_gcd_u128(ad, bd);",
  "    bq_emit_i128 num = (bq_emit_i128)a.num * (bd0 / g) +",
  "                       (bq_emit_i128)b.num * (ad0 / g);",
  "    bq_emit_i128 den = (ad0 / g) * bd0;",
  "    return bq_emit_rat_from_i128(num, den);",
  "}",
  "",
  "static inline BqRat bq_emit_rat_sub(BqRat a, BqRat b) {",
  "    return bq_emit_rat_add(a, bq_emit_rat_neg(b));",
  "}",
  "",
  "static inline BqRat bq_emit_rat_mul(BqRat a, BqRat b) {",
  "    if (a.den == 0 || b.den == 0) return (BqRat){ 0, 0 };",
  "    bq_emit_i128 num = (bq_emit_i128)a.num * (bq_emit_i128)b.num;",
  "    bq_emit_i128 den = (bq_emit_i128)a.den * (bq_emit_i128)b.den;",
  "    return bq_emit_rat_from_i128(num, den);",
  "}",
  "",
  "static inline BqRat bq_emit_rat_sqrt_exact(BqRat a) {",
  "    if (a.den == 0 || a.num < 0) return (BqRat){ 0, 0 };",
  "    if (a.num == 0) return bq_rat_from_i64(0);",
  "    uint64_t sn = 0ULL, sd = 0ULL;",
  "    uint64_t dn = bq_squarefree_u64((uint64_t)a.num, &sn);",
  "    uint64_t dd = bq_squarefree_u64((uint64_t)a.den, &sd);",
  "    if (dn != 1ULL || dd != 1ULL) return (BqRat){ 0, 0 };",
  "    return bq_rat_make((int64_t)sn, (int64_t)sd);",
  "}",
  "",
  "static inline BqPt2 bq_emit_pt2_from_rats(BqRat x, BqRat y) {",
  "    BqPt2 p;",
  "    p.d = 1ULL;",
  "    p.x0 = x;",
  "    p.x1 = bq_rat_from_i64(0);",
  "    p.y0 = y;",
  "    p.y1 = bq_rat_from_i64(0);",
  "    p.dx = bq_rat_to_double(x);",
  "    p.dy = bq_rat_to_double(y);",
  "    return p;",
  "}",
  "",
  "static inline BqRat bq_emit_pt2_x_rat(BqPt2 p) {",
  "    if (p.d == 1ULL || p.x1.num == 0) return bq_emit_rat_add(p.x0, p.x1);",
  "    return (BqRat){ 0, 0 };",
  "}",
  "",
  "static inline BqRat bq_emit_pt2_y_rat(BqPt2 p) {",
  "    if (p.d == 1ULL || p.y1.num == 0) return bq_emit_rat_add(p.y0, p.y1);",
  "    return (BqRat){ 0, 0 };",
  "}",
  "",
  "static inline int bq_emit_bigint_to_i64(const BrepBigInt *bi, int64_t *out) {",
  "    if (!bi || !out) return 0;",
  "    if (bi->sign == 0 || bi->len == 0u) { *out = 0; return 1; }",
  "    if (bi->len > 2u) return 0;",
  "    const u32 *ls = (bi->cap > 0u && bi->limbs) ? bi->limbs : bi->inline_limbs;",
  "    uint64_t mag = (uint64_t)ls[0];",
  "    if (bi->len == 2u) mag |= ((uint64_t)ls[1] << 32);",
  "    if (mag > (uint64_t)INT64_MAX) return 0;",
  "    *out = (bi->sign < 0) ? -(int64_t)mag : (int64_t)mag;",
  "    return 1;",
  "}",
  "",
  "static inline BqRat bq_emit_nfe_to_rat(const BrepNfElem *e) {",
  "    if (!e || e->deg == 0u) return (BqRat){ 0, 0 };",
  "    for (u32 i = 1u; i < e->deg; i++) {",
  "        if (!br_is_zero(&e->c[i])) return (BqRat){ 0, 0 };",
  "    }",
  "    int64_t num = 0, den = 0;",
  "    if (!bq_emit_bigint_to_i64(&e->c[0].num, &num)) return (BqRat){ 0, 0 };",
  "    if (!bq_emit_bigint_to_i64(&e->c[0].den, &den)) return (BqRat){ 0, 0 };",
  "    return bq_rat_make(num, den);",
  "}",
  "",
  "static inline BqLineSeg bq_emit_line_result_to_seg(const BrepQueryLineResult *ql) {",
  "    BqLineSeg seg;",
  "    seg.p0.x = bq_emit_nfe_to_rat(&ql->p0.x);",
  "    seg.p0.y = bq_emit_nfe_to_rat(&ql->p0.y);",
  "    seg.p0.z = bq_emit_nfe_to_rat(&ql->p0.z);",
  "    seg.p1.x = bq_emit_nfe_to_rat(&ql->p1.x);",
  "    seg.p1.y = bq_emit_nfe_to_rat(&ql->p1.y);",
  "    seg.p1.z = bq_emit_nfe_to_rat(&ql->p1.z);",
  "    return seg;",
  "}",
  "",
  "static inline int bq_emit_line_seg_valid(const BqLineSeg *s) {",
  "    return (s->p0.x.den != 0 && s->p0.y.den != 0 && s->p0.z.den != 0 &&",
  "            s->p1.x.den != 0 && s->p1.y.den != 0 && s->p1.z.den != 0);",
  "}",
  "",
  "static inline u64 bq_emit_make_sphere(BrepShell *sh, BqRat cx, BqRat cy,",
  "                                      BqRat cz, BqRat r) {",
  "    BrepNfElem ecx, ecy, ecz, er;",
  "    int ok = 1;",
  "    ok &= bq_rat_to_nfe(&ecx, 1u, cx);",
  "    ok &= bq_rat_to_nfe(&ecy, 1u, cy);",
  "    ok &= bq_rat_to_nfe(&ecz, 1u, cz);",
  "    ok &= bq_rat_to_nfe(&er, 1u, r);",
  "    u64 rc = ok ? brep_make_sphere_nf(sh, BREP_NF_Q, ecx, ecy, ecz, er)",
  "                : BREP_ERR_DEGENERATE;",
  "    nfe_clear(&er);",
  "    nfe_clear(&ecz);",
  "    nfe_clear(&ecy);",
  "    nfe_clear(&ecx);",
  "    return rc;",
  "}",
  "",
  "static inline u64 bq_make_extrude_poly_z(BrepShell *sh, const BqRat *xs,",
  "                                         const BqRat *ys, u32 n_verts,",
  "                                         BqRat z0, BqRat z1) {",
  "    if (!sh || !xs || !ys || n_verts < 3u) return BREP_ERR_DEGENERATE;",
  "    BrepBigRat *bxs = (BrepBigRat *)malloc(n_verts * sizeof(BrepBigRat));",
  "    BrepBigRat *bys = (BrepBigRat *)malloc(n_verts * sizeof(BrepBigRat));",
  "    if (!bxs || !bys) { free(bxs); free(bys); return BREP_ERR_OOM; }",
  "    BrepBigRat bz0, bz1;",
  "    int ok = 1;",
  "    for (u32 i = 0u; i < n_verts; i++) {",
  "        ok &= bq_rat_to_bigrat(&bxs[i], xs[i]);",
  "        ok &= bq_rat_to_bigrat(&bys[i], ys[i]);",
  "    }",
  "    ok &= bq_rat_to_bigrat(&bz0, z0);",
  "    ok &= bq_rat_to_bigrat(&bz1, z1);",
  "    u64 rc = ok ? brep_make_extruded_poly_z_rat(sh, bxs, bys, n_verts, bz0, bz1)",
  "                : BREP_ERR_DEGENERATE;",
  "    br_clear(&bz1);",
  "    br_clear(&bz0);",
  "    for (u32 i = 0u; i < n_verts; i++) {",
  "        br_clear(&bys[i]);",
  "        br_clear(&bxs[i]);",
  "    }",
  "    free(bys);",
  "    free(bxs);",
  "    return rc;",
  "}"
]

/-- Render the `demo_<name>_run` C11 function from a closed PHOAS `.set` program. -/
def emitDemoRunFn (name : String) (prog : ClosedGExpr .set)
    (probeIn? : Option ProbeSpec := none)
    (probeOut? : Option ProbeSpec := none) : String :=
  let (resVar, st) := (emitExpr (prog (fun _ => String))).run {}
  let bodyLines := st.lines.toList
  let probeInitLines : List String :=
    let inLines := match probeIn? with
      | some p =>
        [ "    BrepVec3Nf probe_in;",
          s!"    bq_vec3_init_rat(&probe_in, 1u, {cRatLit p.x}, {cRatLit p.y}, {cRatLit p.z});",
          "    const BrepVec3Nf *probe_in_ptr = &probe_in;" ]
      | none =>
        [ "    const BrepVec3Nf *probe_in_ptr = NULL;" ]
    let outLines := match probeOut? with
      | some p =>
        [ "    BrepVec3Nf probe_out;",
          s!"    bq_vec3_init_rat(&probe_out, 1u, {cRatLit p.x}, {cRatLit p.y}, {cRatLit p.z});",
          "    const BrepVec3Nf *probe_out_ptr = &probe_out;" ]
      | none =>
        [ "    const BrepVec3Nf *probe_out_ptr = NULL;" ]
    inLines ++ outLines
  let probeClearLines : List String :=
    (match probeIn? with | some _ => ["    bq_vec3_clear(&probe_in);"] | none => []) ++
    (match probeOut? with | some _ => ["    bq_vec3_clear(&probe_out);"] | none => [])
  let safeName :=
    let cs := name.toList.filter fun c => c.isAlpha || c.isDigit || c == '_'
    match cs with
    | [] => "demo"
    | c :: _ => if c.isDigit then "d_" ++ String.ofList cs else String.ofList cs
  String.intercalate "\n" (
    [ s!"int demo_{safeName}_run(const char *step_out_path, BqDemoReport *rep) \{",
      "    if (rep) memset(rep, 0, sizeof(*rep));",
      "    BrepCtx ctx;",
      "    brep_ctx_init(&ctx, 0ULL);",
      "    BqShellArena arena;",
      "    bq_arena_init(&arena);" ] ++
    bodyLines ++
    probeInitLines ++
    [ s!"    int ok = bq_finalize_demo(&ctx, &arena.items[{resVar}],",
      "        probe_in_ptr, probe_out_ptr, step_out_path, rep);" ] ++
    probeClearLines ++
    [ "    bq_arena_free(&arena);",
      "    return ok;",
      "fail:",
      "    bq_arena_free(&arena);",
      "    return 0;",
      "}" ]
  )

/-- Render a little-endian integer polynomial as a C11 `int64_t` initializer list. -/
def cIntPolyInit (coeffs : List Int) : String :=
  match coeffs with
  | [] => "0LL"
  | cs => String.intercalate ", " (cs.map fun c => s!"{c}LL")

/-- Render `demo_<name>_param_pred` and `demo_<name>_valid_range` C11 functions
from a `ValidRangeQuery` descriptor. -/
def emitValidRangeFns (q : ValidRangeQuery) : String :=
  let safeQName :=
    let cs := q.name.toList.filter fun c => c.isAlpha || c.isDigit || c == '_'
    match cs with
    | [] => "demo"
    | c :: _ => if c.isDigit then "d_" ++ String.ofList cs else String.ofList cs
  let (resVar, st) := (emitExpr (q.paramProg (fun _ => String) "p_param")).run {}
  let predLines :=
    [ s!"static int demo_{safeQName}_param_pred(int64_t p_num, int64_t p_den, void *user) \{",
      "    (void)user;",
      "    BqRat p_param = bq_rat_make(p_num, p_den);",
      "    if (p_param.den == 0) return 0;",
      "    BrepCtx ctx;",
      "    brep_ctx_init(&ctx, 0ULL);",
      "    BqShellArena arena;",
      "    bq_arena_init(&arena);" ] ++
    st.lines.toList ++
    [ s!"    int ok = (arena.items[{resVar}].n_faces > 0u &&",
      s!"              brep_shell_exact_volume(&arena.items[{resVar}]) > 0.0) ? 1 : 0;",
      "    bq_arena_free(&arena);",
      "    return ok;",
      "fail:",
      "    bq_arena_free(&arena);",
      "    return 0;",
      "}" ]
  let nBar := q.barriers.length
  let barrierDecls : List String :=
    (List.range nBar).map fun i =>
      let coeffs := q.barriers.getD i []
      s!"    static const int64_t b_{i}[] = \{ {cIntPolyInit coeffs} };"
  let barrierEntries : List String :=
    (List.range nBar).map fun i =>
      let coeffs := q.barriers.getD i []
      let deg := if coeffs.length == 0 then 0 else coeffs.length - 1
      s!"        \{ b_{i}, {deg}u },"
  let vrLines :=
    [ s!"int demo_{safeQName}_valid_range(BqInterval *ivs, size_t max_ivs, size_t *n_ivs) \{" ] ++
    barrierDecls ++
    [ "    const BqPolyI64 barriers[] = {" ] ++
    barrierEntries ++
    [ "    };",
      s!"    return bq_valid_range_1d(barriers, {nBar}u,",
      s!"        {cRatLit q.domLo}, {cRatLit q.domHi},",
      s!"        demo_{safeQName}_param_pred, NULL, ivs, max_ivs, n_ivs);",
      "}" ]
  String.intercalate "\n" (predLines ++ [""] ++ vrLines)

/-- Render a complete standalone C11 translation unit for a PHOAS demo (with optional
`ValidRangeQuery` and `#ifndef BQ_NO_MAIN` CLI driver). -/
def emitDemoFile (name : String) (prog : ClosedGExpr .set)
    (probeIn? : Option ProbeSpec := none)
    (probeOut? : Option ProbeSpec := none)
    (vr? : Option ValidRangeQuery := none) : String :=
  let safeName :=
    let cs := name.toList.filter fun c => c.isAlpha || c.isDigit || c == '_'
    match cs with
    | [] => "demo"
    | c :: _ => if c.isDigit then "d_" ++ String.ofList cs else String.ofList cs
  let runFn := emitDemoRunFn safeName prog probeIn? probeOut?
  let vrSection := match vr? with
    | some q => "\n\n" ++ emitValidRangeFns q
    | none => ""
  let mainVrLines : List String := match vr? with
    | some q =>
      let safeQName :=
        let cs := q.name.toList.filter fun c => c.isAlpha || c.isDigit || c == '_'
        match cs with
        | [] => "demo"
        | c :: _ => if c.isDigit then "d_" ++ String.ofList cs else String.ofList cs
      [ "    BqInterval ivs[32];",
        "    size_t n_ivs = 0u;",
        s!"    int vr_ok = demo_{safeQName}_valid_range(ivs, 32u, &n_ivs);",
        "    if (vr_ok) {",
        "        bq_intervals_snprint(ivs, n_ivs, rep.valid_range_str,",
        "                             sizeof(rep.valid_range_str));",
        "    } else {",
        "        ok = 0;",
        "    }" ]
    | none => []
  let mainFn := String.intercalate "\n" (
    [ "#ifndef BQ_NO_MAIN",
      "int main(int argc, char **argv) {",
      "    const char *step_out = NULL;",
      "    if (argc > 1 && argv[1] && argv[1][0] != '\\0') {",
      "        step_out = argv[1];",
      "    } else {",
      "        step_out = getenv(\"BQ_STEP_OUT\");",
      "    }",
      "    BqDemoReport rep;",
      s!"    int ok = demo_{safeName}_run(step_out, &rep);" ] ++
    mainVrLines ++
    [ s!"    bq_print_demo_report(\"demo_{safeName}\", &rep);",
      "    return (ok && rep.ok) ? 0 : 1;",
      "}",
      "#endif" ]
  )
  cPreamble ++ "\n\n" ++ runFn ++ vrSection ++ "\n\n" ++ mainFn ++ "\n"

end

end LeanQbe.T.Examples.BRep.Query.Ref
