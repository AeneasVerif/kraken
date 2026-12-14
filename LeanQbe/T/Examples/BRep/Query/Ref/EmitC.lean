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
+ `brep_exact_core.h`, and `flint_solve.h` when compiled with FLINT solve support):
* Uses uniform arena-managed `BqAlg` algebraic scalar handles (`BqAlgPool`) so v0.1
  `thePoint2D`/`forEachPoint2D` and v0.2 `theSolve`/`forEachSolve` outputs chain cleanly
  into `box3`, `cylZ`, `coneZ`, `sphere`, `extrudePolyZ`, and downstream `PolySystem`s.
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

/-- Recognizes `gVecR k` (`k = 0` is `.unit`, `k + 1` is `.pair .real (gVecR k)`). -/
def asVecRLen : GTy → Option Nat
  | .unit => some 0
  | .pair .real rest => (asVecRLen rest).map (· + 1)
  | _ => none

/-- C11 type name for a first-order `GTy` (uniform `BqAlg` scalar representation). -/
def cTypeOf : GTy → String
  | .real => "BqAlg"
  | .unit => "int"
  | .pair .real .real => "BqPt2Alg"
  | .pair .real (.pair .real .real) => "BqPt3Alg"
  | .pair (.pair .real (.pair .real .real))
      (.pair .real (.pair .real .real)) => "BqLineSegAlg"
  | .pair (.pair .real (.pair .real .real))
      (.pair (.pair .real (.pair .real .real))
        (.pair .real (.pair .real .real))) => "BqFrameAlg"
  | t@(.pair _ _) =>
    match asVecRLen t with
    | some (_ + 1) => "BqVecR"
    | _ => "BqPt2Alg"
  | .set => "size_t"

/-- C11 `BREP_OP_*` macro name for `BoolOp`. -/
def cBoolOp : BoolOp → String
  | .union => "BREP_OP_UNION"
  | .inter => "BREP_OP_INTERSECTION"
  | .diff  => "BREP_OP_DIFFERENCE"

/-- C11 `BQ_INEQ_*` enumerator name for `IneqKind`. -/
def cIneqKind : IneqKind → String
  | .gt => "BQ_INEQ_GT"
  | .ge => "BQ_INEQ_GE"
  | .ne => "BQ_INEQ_NE"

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

/-- Strict signed 64-bit lower bound (`-2^63`, excluded to avoid C11 literal negation UB). -/
def i64MinBound : Int := -(9223372036854775808 : Int)

/-- Signed 64-bit upper bound (`2^63 - 1`). -/
def i64MaxBound : Int := (9223372036854775807 : Int)

/-- Render a `Rat` literal as an exact `BqAlg` expression in `alg_pool`
(using fast `i64` construction in range and exact decimal BigRat parsing otherwise). -/
def cAlgRatLit (q : Rat) : String :=
  let denInt : Int := Int.ofNat q.den
  if i64MinBound < q.num && q.num ≤ i64MaxBound && denInt ≤ i64MaxBound then
    s!"bq_alg_from_i64_rat(&alg_pool, {q.num}LL, {q.den}LL)"
  else
    s!"bq_alg_from_dec_rat(&alg_pool, \"{q.num}\", \"{q.den}\")"

/-! ## 2. Exact `RealExpr`, `Pred2D`, & `PolySystem` C11 Emitters -/

/-- Emit a `RealExpr (fun _ => String)` as a validated `BqAlg` local variable. -/
def emitRealExpr : RealExpr (fun _ => String) → EmitM String
  | .rat q => do
    let vr ← freshVar "al"
    emitLine s!"BqAlg {vr} = {cAlgRatLit q};"
    emitLine s!"if (!bq_alg_is_valid({vr})) \{ goto fail; }"
    pure vr
  | .var x => pure x
  | @RealExpr.fst _ b p =>
    match b with
    | .real => pure s!"({p}).x"
    | .pair .real .real => pure s!"({p}).x"
    | _ =>
      match asVecRLen b with
      | some _ => pure s!"bq_vecr_head({p})"
      | none => pure s!"({p}).x"
  | @RealExpr.snd _ a p =>
    match a with
    | .real => pure s!"({p}).y"
    | _ => pure s!"({p}).y"
  | .add a b => do
    let va ← emitRealExpr a
    let vb ← emitRealExpr b
    let vr ← freshVar "al"
    emitLine s!"BqAlg {vr} = bq_alg_add(&alg_pool, {va}, {vb});"
    emitLine s!"if (!bq_alg_is_valid({vr})) \{ goto fail; }"
    pure vr
  | .sub a b => do
    let va ← emitRealExpr a
    let vb ← emitRealExpr b
    let vr ← freshVar "al"
    emitLine s!"BqAlg {vr} = bq_alg_sub(&alg_pool, {va}, {vb});"
    emitLine s!"if (!bq_alg_is_valid({vr})) \{ goto fail; }"
    pure vr
  | .mul a b => do
    let va ← emitRealExpr a
    let vb ← emitRealExpr b
    let vr ← freshVar "al"
    emitLine s!"BqAlg {vr} = bq_alg_mul(&alg_pool, {va}, {vb});"
    emitLine s!"if (!bq_alg_is_valid({vr})) \{ goto fail; }"
    pure vr
  | .neg a => do
    let va ← emitRealExpr a
    let vr ← freshVar "al"
    emitLine s!"BqAlg {vr} = bq_alg_neg(&alg_pool, {va});"
    emitLine s!"if (!bq_alg_is_valid({vr})) \{ goto fail; }"
    pure vr
  | .sqrt a => do
    let va ← emitRealExpr a
    let vr ← freshVar "rt"
    emitLine s!"BqAlg {vr} = bq_alg_sqrt(&alg_pool, {va});"
    emitLine s!"if (!bq_alg_is_valid({vr})) \{ goto fail; }"
    pure vr

/-- Emit a `RealExpr` and project it to an exact `BqRat` for v0.1 `BqConstraint` calls. -/
def emitRealAsRat (e : RealExpr (fun _ => String)) : EmitM String := do
  let va ← emitRealExpr e
  let vr ← freshVar "qr"
  emitLine s!"BqRat {vr};"
  emitLine s!"if (!bq_alg_to_bq_rat(&alg_pool, {va}, &{vr})) \{ goto fail; }"
  pure vr

/-- Emit a v0.1 `Pred2D (fun _ => String)` as a `BqConstraint` C11 expression. -/
def emitPred2D : Pred2D (fun _ => String) → EmitM String
  | .lineEq a b c => do
    let va ← emitRealAsRat a
    let vb ← emitRealAsRat b
    let vc ← emitRealAsRat c
    pure s!"bq_c_line_eq({va}, {vb}, {vc})"
  | .circleEq cx cy r => do
    let vcx ← emitRealAsRat cx
    let vcy ← emitRealAsRat cy
    let vr ← emitRealExpr r
    let vrr ← freshVar "cr"
    emitLine s!"BqRat {vrr};"
    emitLine s!"if (!bq_alg_to_bq_rat(&alg_pool, {vr}, &{vrr}) || {vrr}.num < 0) \{ goto fail; }"
    let vr2Alg ← freshVar "cr2a"
    let vr2 ← freshVar "cr2"
    emitLine s!"BqAlg {vr2Alg} = bq_alg_mul(&alg_pool, {vr}, {vr});"
    emitLine s!"BqRat {vr2};"
    emitLine s!"if (!bq_alg_to_bq_rat(&alg_pool, {vr2Alg}, &{vr2})) \{ goto fail; }"
    pure s!"bq_c_circle_eq({vcx}, {vcy}, {vr2})"
  | .leftOf p q => do
    let vp1 ← emitRealAsRat p.1
    let vp2 ← emitRealAsRat p.2
    let vq1 ← emitRealAsRat q.1
    let vq2 ← emitRealAsRat q.2
    pure s!"bq_c_left_of({vp1}, {vp2}, {vq1}, {vq2})"
  | .rightOf p q => do
    let vp1 ← emitRealAsRat p.1
    let vp2 ← emitRealAsRat p.2
    let vq1 ← emitRealAsRat q.1
    let vq2 ← emitRealAsRat q.2
    pure s!"bq_c_right_of({vp1}, {vp2}, {vq1}, {vq2})"
  | .between p q => do
    let vp1 ← emitRealAsRat p.1
    let vp2 ← emitRealAsRat p.2
    let vq1 ← emitRealAsRat q.1
    let vq2 ← emitRealAsRat q.2
    pure s!"bq_c_between({vp1}, {vp2}, {vq1}, {vq2})"
  | .sameSide p q ref => do
    let vp1 ← emitRealAsRat p.1
    let vp2 ← emitRealAsRat p.2
    let vq1 ← emitRealAsRat q.1
    let vq2 ← emitRealAsRat q.2
    let vr1 ← emitRealAsRat ref.1
    let vr2 ← emitRealAsRat ref.2
    pure s!"bq_c_same_side({vp1}, {vp2}, {vq1}, {vq2}, {vr1}, {vr2})"
  | .halfspaceGt a b c => do
    let va ← emitRealAsRat a
    let vb ← emitRealAsRat b
    let vc ← emitRealAsRat c
    pure s!"bq_c_halfspace(BQ_C_HALFSPACE_GT, {va}, {vb}, {vc})"
  | .halfspaceGe a b c => do
    let va ← emitRealAsRat a
    let vb ← emitRealAsRat b
    let vc ← emitRealAsRat c
    pure s!"bq_c_halfspace(BQ_C_HALFSPACE_GE, {va}, {vb}, {vc})"
  | .halfspaceLt a b c => do
    let va ← emitRealAsRat a
    let vb ← emitRealAsRat b
    let vc ← emitRealAsRat c
    pure s!"bq_c_halfspace(BQ_C_HALFSPACE_LT, {va}, {vb}, {vc})"
  | .halfspaceLe a b c => do
    let va ← emitRealAsRat a
    let vb ← emitRealAsRat b
    let vc ← emitRealAsRat c
    pure s!"bq_c_halfspace(BQ_C_HALFSPACE_LE, {va}, {vb}, {vc})"

/-- Emit a non-empty list of `Pred2D` into a local `BqConstraint` array. -/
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

/-- Emit a sparse multivariate `PolyExpr` into a `BqPolyTermAlg` array (`"NULL", 0` if empty). -/
def emitPolyTerms {k : Nat} (p : PolyExpr (fun _ => String) k) : EmitM (String × Nat) := do
  let n := p.length
  if n == 0 then
    pure ("NULL", 0)
  else
    let mut coeffVars : Array String := #[]
    for t in p do
      let vc ← emitRealExpr t.coeff
      coeffVars := coeffVars.push vc
    let arr ← freshVar "pt"
    emitLine s!"BqPolyTermAlg {arr}[{n}];"
    emitLine s!"memset({arr}, 0, sizeof({arr}));"
    let mut idx := 0
    for t in p do
      emitLine s!"{arr}[{idx}u].coeff = {coeffVars[idx]!};"
      for (vIdx, ePow) in t.exps do
        if ePow > 0 && vIdx.val < 16 then
          emitLine s!"{arr}[{idx}u].exp[{vIdx.val}u] += {ePow}u;"
      idx := idx + 1
    pure (arr, n)

/-- Emit a `PolySystem (fun _ => String) k` into a local `BqPolySysAlg` struct variable. -/
def emitPolySystem {k : Nat} (sys : PolySystem (fun _ => String) k) : EmitM String := do
  if k > 16 then
    emitLine "goto fail;"
    let sysVar ← freshVar "sys"
    emitLine s!"BqPolySysAlg {sysVar} = \{ 0u, NULL, 0u, NULL, 0u };"
    return sysVar
  let nEqs := sys.eqs.length
  let nIqs := sys.ineqs.length
  let eqsPtr ←
    if nEqs == 0 then
      pure "NULL"
    else
      let mut eqSpecs : Array (String × Nat) := #[]
      for eq in sys.eqs do
        let sp ← emitPolyTerms eq
        eqSpecs := eqSpecs.push sp
      let eqArr ← freshVar "eqs"
      emitLine s!"BqPolyAlg {eqArr}[{nEqs}];"
      for i in [0:nEqs] do
        let (tPtr, tLen) := eqSpecs[i]!
        emitLine s!"{eqArr}[{i}u].terms = {tPtr};"
        emitLine s!"{eqArr}[{i}u].n_terms = {tLen}u;"
      pure eqArr
  let iqsPtr ←
    if nIqs == 0 then
      pure "NULL"
    else
      let mut iqSpecs : Array (String × Nat × String) := #[]
      for iq in sys.ineqs do
        let (tPtr, tLen) ← emitPolyTerms iq.poly
        iqSpecs := iqSpecs.push (tPtr, tLen, cIneqKind iq.kind)
      let iqArr ← freshVar "iqs"
      emitLine s!"BqSemiAlgIneqAlg {iqArr}[{nIqs}];"
      for i in [0:nIqs] do
        let (tPtr, tLen, kindStr) := iqSpecs[i]!
        emitLine s!"{iqArr}[{i}u].poly.terms = {tPtr};"
        emitLine s!"{iqArr}[{i}u].poly.n_terms = {tLen}u;"
        emitLine s!"{iqArr}[{i}u].kind = {kindStr};"
      pure iqArr
  let sysVar ← freshVar "sys"
  emitLine s!"BqPolySysAlg {sysVar} = \{ {k}u, {eqsPtr}, {nEqs}u, {iqsPtr}, {nIqs}u };"
  pure sysVar

/-! ## 3. Core PHOAS `GExpr` Straight-Line C11 Emitter -/

mutual
  /-- Emit `e : GExpr (fun _ => String) t`, returning the C11 variable name holding its value. -/
  def emitExpr {t : GTy} : GExpr (fun _ => String) t → EmitM String
    | .var x => pure x
    | .litRat q => do
      let v ← freshVar "r"
      emitLine s!"BqAlg {v} = {cAlgRatLit q};"
      emitLine s!"if (!bq_alg_is_valid({v})) \{ goto fail; }"
      pure v
    | .unitVal => do
      let v ← freshVar "u"
      emitLine s!"int {v} = 0;"
      emitLine s!"(void){v};"
      pure v
    | @GExpr.mkPair _ a b e1 e2 => do
      let v1 ← emitExpr e1
      let v2 ← emitExpr e2
      let v ← freshVar "pr"
      match a, b with
      | .real, .real =>
        emitLine s!"BqPt2Alg {v} = \{ {v1}, {v2} };"
      | .real, .pair .real .real =>
        emitLine s!"BqPt3Alg {v} = \{ {v1}, ({v2}).x, ({v2}).y };"
      | .pair .real (.pair .real .real), .pair .real (.pair .real .real) =>
        emitLine s!"BqLineSegAlg {v} = \{ {v1}, {v2} };"
      | .real, .unit =>
        emitLine s!"(void){v2};"
        emitLine s!"BqVecR {v} = bq_vecr_cons({v1}, bq_vecr_empty());"
      | .real, bRest =>
        match asVecRLen bRest with
        | some (_ + 1) =>
          emitLine s!"BqVecR {v} = bq_vecr_cons({v1}, {v2});"
        | _ =>
          emitLine s!"BqPt2Alg {v} = \{ bq_alg_invalid(), bq_alg_invalid() };"
      | _, _ =>
        emitLine s!"BqPt2Alg {v} = \{ bq_alg_invalid(), bq_alg_invalid() };"
      pure v
    | @GExpr.fst _ a b e => do
      let ve ← emitExpr e
      let v ← freshVar "fst"
      match a, b with
      | .real, .real =>
        emitLine s!"BqAlg {v} = ({ve}).x;"
      | .real, .pair .real .real =>
        emitLine s!"BqAlg {v} = ({ve}).x;"
      | .pair .real (.pair .real .real), .pair .real (.pair .real .real) =>
        emitLine s!"BqPt3Alg {v} = ({ve}).p0;"
      | .real, bRest =>
        match asVecRLen bRest with
        | some _ => emitLine s!"BqAlg {v} = bq_vecr_head({ve});"
        | none => emitLine s!"BqAlg {v} = ({ve}).x;"
      | _, _ =>
        emitLine s!"{cTypeOf a} {v} = ({ve}).x;"
      emitLine s!"(void){v};"
      pure v
    | @GExpr.snd _ a b e => do
      let ve ← emitExpr e
      let v ← freshVar "snd"
      match a, b with
      | .real, .real =>
        emitLine s!"BqAlg {v} = ({ve}).y;"
      | .real, .pair .real .real =>
        emitLine s!"BqPt2Alg {v} = \{ ({ve}).y, ({ve}).z };"
      | .pair .real (.pair .real .real), .pair .real (.pair .real .real) =>
        emitLine s!"BqPt3Alg {v} = ({ve}).p1;"
      | .real, .unit =>
        emitLine s!"(void){ve};"
        emitLine s!"int {v} = 0;"
      | .real, bRest =>
        match asVecRLen bRest with
        | some (_ + 1) => emitLine s!"BqVecR {v} = bq_vecr_tail({ve});"
        | _ => emitLine s!"{cTypeOf bRest} {v} = ({ve}).y;"
      | _, _ =>
        emitLine s!"{cTypeOf b} {v} = ({ve}).y;"
      emitLine s!"(void){v};"
      pure v
    | .addR a b => do
      let va ← emitExpr a
      let vb ← emitExpr b
      let v ← freshVar "r"
      emitLine s!"BqAlg {v} = bq_alg_add(&alg_pool, {va}, {vb});"
      emitLine s!"if (!bq_alg_is_valid({v})) \{ goto fail; }"
      pure v
    | .subR a b => do
      let va ← emitExpr a
      let vb ← emitExpr b
      let v ← freshVar "r"
      emitLine s!"BqAlg {v} = bq_alg_sub(&alg_pool, {va}, {vb});"
      emitLine s!"if (!bq_alg_is_valid({v})) \{ goto fail; }"
      pure v
    | .mulR a b => do
      let va ← emitExpr a
      let vb ← emitExpr b
      let v ← freshVar "r"
      emitLine s!"BqAlg {v} = bq_alg_mul(&alg_pool, {va}, {vb});"
      emitLine s!"if (!bq_alg_is_valid({v})) \{ goto fail; }"
      pure v
    | .negR a => do
      let va ← emitExpr a
      let v ← freshVar "r"
      emitLine s!"BqAlg {v} = bq_alg_neg(&alg_pool, {va});"
      emitLine s!"if (!bq_alg_is_valid({v})) \{ goto fail; }"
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
      emitLine s!"if (bq_make_box3_alg(&alg_pool, bq_arena_get(&arena, {sh}),"
      emitLine s!"        {vx0}, {vy0}, {vz0}, {vx1}, {vy1}, {vz1}) != BREP_OK) \{ goto fail; }"
      pure sh
    | .cylZ cx cy r z0 z1 => do
      let vcx ← emitRealExpr cx
      let vcy ← emitRealExpr cy
      let vr ← emitRealExpr r
      let vz0 ← emitRealExpr z0
      let vz1 ← emitRealExpr z1
      let sh ← freshVar "sh"
      emitLine s!"size_t {sh} = bq_arena_new(&arena);"
      emitLine s!"if ({sh} == (size_t)-1) \{ goto fail; }"
      emitLine s!"if (bq_make_cyl_z_alg(&alg_pool, bq_arena_get(&arena, {sh}),"
      emitLine s!"        {vcx}, {vcy}, {vr}, {vz0}, {vz1}) != BREP_OK) \{ goto fail; }"
      pure sh
    | .coneZ cx cy r0 r1 z0 z1 => do
      let vcx ← emitRealExpr cx
      let vcy ← emitRealExpr cy
      let vr0 ← emitRealExpr r0
      let vr1 ← emitRealExpr r1
      let vz0 ← emitRealExpr z0
      let vz1 ← emitRealExpr z1
      let sh ← freshVar "sh"
      emitLine s!"size_t {sh} = bq_arena_new(&arena);"
      emitLine s!"if ({sh} == (size_t)-1) \{ goto fail; }"
      emitLine s!"if (bq_make_cone_z_alg(&alg_pool, bq_arena_get(&arena, {sh}),"
      emitLine s!"        {vcx}, {vcy}, {vr0}, {vr1}, {vz0}, {vz1}) != BREP_OK) \{ goto fail; }"
      pure sh
    | .sphere cx cy cz r => do
      let vcx ← emitRealExpr cx
      let vcy ← emitRealExpr cy
      let vcz ← emitRealExpr cz
      let vr ← emitRealExpr r
      let sh ← freshVar "sh"
      emitLine s!"size_t {sh} = bq_arena_new(&arena);"
      emitLine s!"if ({sh} == (size_t)-1) \{ goto fail; }"
      emitLine s!"if (bq_make_sphere_alg(&alg_pool, bq_arena_get(&arena, {sh}),"
      emitLine s!"        {vcx}, {vcy}, {vcz}, {vr}) != BREP_OK) \{ goto fail; }"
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
        emitLine s!"BqAlg {xs}[{n}];"
        emitLine s!"BqAlg {ys}[{n}];"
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
        emitLine s!"if (bq_make_extrude_poly_z_alg(&alg_pool, bq_arena_get(&arena, {sh}),"
        emitLine s!"        {xs}, {ys}, {n}u, {vz0}, {vz1}) != BREP_OK) \{ goto fail; }"
        pure sh
    | .csg op a b => do
      let va ← emitExpr a
      let vb ← emitExpr b
      let sh ← freshVar "sh"
      emitLine s!"size_t {sh} = bq_arena_new(&arena);"
      emitLine s!"if ({sh} == (size_t)-1) \{ goto fail; }"
      emitLine s!"if (bq_csg_exec(&ctx, bq_arena_get(&arena, {sh}),"
      emitLine s!"        bq_arena_get(&arena, {va}), bq_arena_get(&arena, {vb}),"
      emitLine s!"        {cBoolOp op}) != BREP_OK) \{ goto fail; }"
      pure sh
    | .unionAll xs =>
      emitUnionAll xs
    | .thePoint2D cs k => do
      if cs.isEmpty then
        emitLine "goto fail;"
        let pt ← freshVar "pt"
        emitLine s!"BqPt2Alg {pt} = \{ bq_alg_invalid(), bq_alg_invalid() };"
        emitExpr (k pt)
      else
        let (arr, n) ← emitPredList cs
        let rawPt ← freshVar "pt_raw"
        let pt ← freshVar "pt"
        emitLine s!"BqPt2 {rawPt};"
        emitLine s!"if (!bq_the_point_2d({arr}, {n}u, &{rawPt})) \{ goto fail; }"
        emitLine s!"BqPt2Alg {pt};"
        emitLine s!"if (!bq_pt2_to_alg(&alg_pool, &{rawPt}, &{pt})) \{ goto fail; }"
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
          emitLine s!"BqPt2Alg {pt};"
          emitLine s!"if (!bq_pt2_to_alg(&alg_pool, &{pts}[{idx}], &{pt})) \{ goto fail; }"
          let bres ← emitExpr (body pt)
          emitLine s!"if ({acc} == (size_t)-1) \{"
          emitLine s!"    {acc} = {bres};"
          emitLine "} else {"
          emitLine s!"    size_t {acc}_nxt = bq_arena_new(&arena);"
          emitLine s!"    if ({acc}_nxt == (size_t)-1) \{ goto fail; }"
          emitLine s!"    if (bq_csg_exec(&ctx, bq_arena_get(&arena, {acc}_nxt),"
          emitLine s!"            bq_arena_get(&arena, {acc}), bq_arena_get(&arena, {bres}),"
          emitLine "            BREP_OP_UNION) != BREP_OK) { goto fail; }"
          emitLine s!"    {acc} = {acc}_nxt;"
          emitLine "}"
        emitLine "}"
        emitLine s!"if ({acc} == (size_t)-1) \{ goto fail; }"
        pure acc
    | @GExpr.theSolve _ k _ sys kCont => do
      let sysVar ← emitPolySystem sys
      let solVec ← freshVar "sol"
      emitLine s!"BqVecR {solVec};"
      emitLine s!"if (!bq_the_solve_alg(&alg_pool, &{sysVar}, &{solVec})) \{ goto fail; }"
      if k == 0 then
        let uVar ← freshVar "u"
        emitLine s!"int {uVar} = 0;"
        emitLine s!"(void){uVar};"
        emitExpr (kCont uVar)
      else
        emitLine s!"(void){solVec};"
        emitExpr (kCont solVec)
    | @GExpr.forEachSolve _ k sys body => do
      let sysVar ← emitPolySystem sys
      let sols ← freshVar "sols"
      let nsols ← freshVar "nsols"
      let acc ← freshVar "acc"
      let idx ← freshVar "idx"
      emitLine s!"BqVecR *{sols} = NULL;"
      emitLine s!"size_t {nsols} = 0u;"
      emitLine s!"if (!bq_for_each_solve_alg(&alg_pool, &{sysVar}, &{sols}, &{nsols})"
      emitLine s!"        || {nsols} == 0u) \{ goto fail; }"
      emitLine s!"size_t {acc} = (size_t)-1;"
      emitLine s!"for (size_t {idx} = 0u; {idx} < {nsols}; {idx}++) \{"
      withIndent do
        let solVar ← freshVar "sol"
        if k == 0 then
          emitLine s!"int {solVar} = 0;"
          emitLine s!"(void){solVar};"
        else
          emitLine s!"BqVecR {solVar} = {sols}[{idx}];"
          emitLine s!"(void){solVar};"
        let bres ← emitExpr (body solVar)
        emitLine s!"if ({acc} == (size_t)-1) \{"
        emitLine s!"    {acc} = {bres};"
        emitLine "} else {"
        emitLine s!"    size_t {acc}_nxt = bq_arena_new(&arena);"
        emitLine s!"    if ({acc}_nxt == (size_t)-1) \{ goto fail; }"
        emitLine s!"    if (bq_csg_exec(&ctx, bq_arena_get(&arena, {acc}_nxt),"
        emitLine s!"            bq_arena_get(&arena, {acc}), bq_arena_get(&arena, {bres}),"
        emitLine "            BREP_OP_UNION) != BREP_OK) { goto fail; }"
        emitLine s!"    {acc} = {acc}_nxt;"
        emitLine "}"
      emitLine "}"
      emitLine s!"if ({acc} == (size_t)-1) \{ goto fail; }"
      pure acc
    | .theTouchLine a b k => do
      let va ← emitExpr a
      let vb ← emitExpr b
      let jnf ← freshVar "jnf"
      let ql ← freshVar "ql"
      let deg ← freshVar "deg"
      let seg ← freshVar "seg"
      let segOk ← freshVar "seg_ok"
      emitLine s!"BrepNumField {jnf};"
      emitLine s!"if (!nf_join_fields(&{jnf}, &bq_arena_get(&arena, {va})->nf,"
      emitLine s!"        &bq_arena_get(&arena, {vb})->nf)) \{ goto fail; }"
      emitLine s!"u32 {deg} = {jnf}.deg;"
      emitLine s!"nf_clear_field(&{jnf});"
      emitLine s!"BrepQueryLineResult {ql};"
      emitLine s!"brep_query_line_result_init(&{ql}, {deg});"
      emitLine s!"if (bq_query_touch_line(&ctx, bq_arena_get(&arena, {va}),"
      emitLine s!"        bq_arena_get(&arena, {vb}), &{ql}) != BREP_OK) \{"
      emitLine s!"    brep_query_line_result_clear(&{ql});"
      emitLine "    goto fail;"
      emitLine "}"
      emitLine s!"BqLineSegAlg {seg};"
      emitLine s!"int {segOk} = bq_line_result_to_seg_alg(&alg_pool,"
      emitLine s!"    &bq_arena_get(&arena, {va})->nf, &bq_arena_get(&arena, {vb})->nf,"
      emitLine s!"    &{ql}, &{seg});"
      emitLine s!"brep_query_line_result_clear(&{ql});"
      emitLine s!"if (!{segOk}) \{ goto fail; }"
      emitExpr (k seg)
    | .theTouchFace a b k => do
      let va ← emitExpr a
      let vb ← emitExpr b
      let jnf ← freshVar "jnf"
      let qf ← freshVar "qf"
      let deg ← freshVar "deg"
      let fv ← freshVar "tface"
      emitLine s!"BrepNumField {jnf};"
      emitLine s!"if (!nf_join_fields(&{jnf}, &bq_arena_get(&arena, {va})->nf,"
      emitLine s!"        &bq_arena_get(&arena, {vb})->nf)) \{ goto fail; }"
      emitLine s!"u32 {deg} = {jnf}.deg;"
      emitLine s!"nf_clear_field(&{jnf});"
      emitLine s!"BrepQueryFaceResult {qf};"
      emitLine s!"brep_query_face_result_init(&{qf}, {deg});"
      emitLine s!"if (bq_query_touch_face(&ctx, bq_arena_get(&arena, {va}),"
      emitLine s!"        bq_arena_get(&arena, {vb}), &{qf}) != BREP_OK) \{"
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
      emitLine s!"brep_query_face_result_init(&{qf}, bq_arena_get(&arena, {vs})->nf.deg);"
      emitLine s!"if (bq_query_top_face(bq_arena_get(&arena, {vs}), {dx}LL, {dy}LL, {dz}LL,"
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
      emitLine s!"if (bq_csg_exec(&ctx, bq_arena_get(&arena, {nxt}),"
      emitLine s!"        bq_arena_get(&arena, {acc}), bq_arena_get(&arena, {vi}),"
      emitLine "        BREP_OP_UNION) != BREP_OK) { goto fail; }"
      emitUnionAllRest nxt rest
end

/-! ## 4. Emitted C11 File Preamble, Demo Runner, & `#validRange` Wrapper -/

/-- Exact rational 3D point-in-solid probe descriptor for Tier-3/4 demo finalization. -/
structure ProbeSpec where
  x : Rat
  y : Rat
  z : Rat
  deriving DecidableEq, Repr

/-- Standalone C11 preamble providing pointer-stable zero-leak `BqShellArena`
(preventing `BrepBigInt` inline-limb self-pointer invalidation on growth). -/
def cPreamble : String := String.intercalate "\n" [
  "/* Auto-generated by LeanQbe BRep/Query/Ref/EmitC.lean (v0.2 uniform BqAlg PHOAS-to-C11) */",
  "#include \"query_runtime_helpers.h\"",
  "",
  "#include <limits.h>",
  "#include <stdint.h>",
  "#include <stdio.h>",
  "#include <stdlib.h>",
  "#include <string.h>",
  "",
  "typedef struct {",
  "    BrepShell **items;",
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
  "        if (a->items[i]) {",
  "            brep_shell_free(a->items[i]);",
  "            free(a->items[i]);",
  "        }",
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
  "        BrepShell **grown = (BrepShell **)realloc(a->items, ncap * sizeof(BrepShell *));",
  "        if (!grown) return (size_t)-1;",
  "        a->items = grown;",
  "        a->cap = ncap;",
  "    }",
  "    BrepShell *slot = (BrepShell *)malloc(sizeof(BrepShell));",
  "    if (!slot) return (size_t)-1;",
  "    brep_shell_init(slot, BREP_NF_Q);",
  "    size_t idx = a->len++;",
  "    a->items[idx] = slot;",
  "    return idx;",
  "}",
  "",
  "static inline BrepShell *bq_arena_get(BqShellArena *a, size_t idx) {",
  "    return a->items[idx];",
  "}"
]

/-- Sanitize an arbitrary demo name into a valid C11 identifier suffix. -/
def sanitizeCIdent (name : String) : String :=
  let cs := name.toList.filter fun c => c.isAlpha || c.isDigit || c == '_'
  match cs with
  | [] => "demo"
  | c :: _ => if c.isDigit then "d_" ++ String.ofList cs else String.ofList cs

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
  let safeName := sanitizeCIdent name
  String.intercalate "\n" (
    [ s!"int demo_{safeName}_run(const char *step_out_path, BqDemoReport *rep) \{",
      "    if (rep) memset(rep, 0, sizeof(*rep));",
      "    BrepCtx ctx;",
      "    brep_ctx_init(&ctx, 0ULL);",
      "    BqShellArena arena;",
      "    bq_arena_init(&arena);",
      "    BqAlgPool alg_pool;",
      "    if (!bq_alg_pool_init(&alg_pool)) { goto fail; }" ] ++
    bodyLines ++
    probeInitLines ++
    [ s!"    int ok = bq_finalize_demo(&ctx, bq_arena_get(&arena, {resVar}),",
      "        probe_in_ptr, probe_out_ptr, step_out_path, rep);" ] ++
    probeClearLines ++
    [ "    bq_alg_pool_free(&alg_pool);",
      "    bq_arena_free(&arena);",
      "    return ok;",
      "fail:",
      "    bq_alg_pool_free(&alg_pool);",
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
  let safeQName := sanitizeCIdent q.name
  let (resVar, st) := (emitExpr (q.paramProg (fun _ => String) "p_param")).run {}
  let predLines :=
    [ s!"static int demo_{safeQName}_param_pred(int64_t p_num, int64_t p_den, void *user) \{",
      "    (void)user;",
      "    BrepCtx ctx;",
      "    brep_ctx_init(&ctx, 0ULL);",
      "    BqShellArena arena;",
      "    bq_arena_init(&arena);",
      "    BqAlgPool alg_pool;",
      "    if (!bq_alg_pool_init(&alg_pool)) { goto fail; }",
      "    BqAlg p_param = bq_alg_from_i64_rat(&alg_pool, p_num, p_den);",
      "    if (!bq_alg_is_valid(p_param)) { goto fail; }" ] ++
    st.lines.toList ++
    [ s!"    BrepShell *res_sh = bq_arena_get(&arena, {resVar});",
      "    int ok = (res_sh->n_faces > 0u &&",
      "              brep_shell_exact_volume(res_sh) > 0.0) ? 1 : 0;",
      "    bq_alg_pool_free(&alg_pool);",
      "    bq_arena_free(&arena);",
      "    return ok;",
      "fail:",
      "    bq_alg_pool_free(&alg_pool);",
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
  let safeName := sanitizeCIdent name
  let runFn := emitDemoRunFn safeName prog probeIn? probeOut?
  let vrSection := match vr? with
    | some q => "\n\n" ++ emitValidRangeFns q
    | none => ""
  let mainVrLines : List String := match vr? with
    | some q =>
      let safeQName := sanitizeCIdent q.name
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
