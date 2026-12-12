/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import Std.Data.HashSet

/-!
# RAII Payload Support for `optional<T>` & `expected<T, E>` (`StdTypesRaii`, `C0PP-M4c #1`)

Supports 8-byte `.regHandle` RAII classes (both copyable Rule-of-Three/Five smart pointers like
`object_ref`/`expr` and move-only `.regHandle` handles) inside `optional<T>`, `expected<T, E>`,
and nested `expected<optional<T>, E>` with trivial error type `E`:

* `StdRaiiShape`: structural description of where the single `.regHandle` RAII leaf lives within
  the flattened SROA register tuple (`[flag_0, ..., leaf, ...]`).
* Predicates (`isRegHandleRaiiClass`, `stdTyNeedsRaiiDtor`, `stdValHasRaii`,
  `stdTyIsCopyableRaii`, `stdTyIsMoveOnlyRaii`, `stdRaiiLeafClass?`) shared across Passes 2–5
  with zero circular imports.
* Pass 5b codegen helpers:
  - `buildStdDtorStmts`: lowers `.stdCall "__cpp_std_dtor" [ty] [arg]` into nested `if (flag)`
    calls to `<cls>__dtor__val` (or `__extwrap__<cls>__dtor__val` for extern dtors).
  - `buildStdCopyHelperDecl`: synthesizes lazy `static inline` `cpp0_std_copy_*` multi-return
    helpers that conditionally invoke `<cls>__copy_ctor__val` when the value is present.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## 1. Predicates & Structural RAII Shape -/

/-- Structural path to a single 8-byte `.regHandle` RAII leaf inside `optional`/`expected`. -/
inductive StdRaiiShape : Type
  | leaf (clsCanon : String) (ci : ClassInfo)
  | opt (inner : StdRaiiShape)
  | expOk (okShape : StdRaiiShape)
  deriving Inhabited

/-- True iff `ci` is an 8-byte `.regHandle` RAII class eligible as an `optional`/`expected`
value payload (requires a destructor and at least a copy or move constructor). -/
public def isRegHandleRaiiClass (ci : ClassInfo) : Bool :=
  (ci.kind matches .regHandle _) && ci.needsDtor && (ci.hasCopyCtor || ci.hasMoveCtor)

private def regHandleClassOfQual? (sym : SymbolTable) (qt : QualType) :
    Option (String × ClassInfo) :=
  if qt.isAnyRef then none
  else match qt.ty with
    | .structTag [nm] _ | .unionTag [nm] _ | .named [nm] _ =>
      match sym.classes.get? nm with
      | some ci => if isRegHandleRaiiClass ci then some (nm, ci) else none
      | none => none
    | _ => none

/-- Extract `(clsCanon, ci)` iff `qt` is a non-reference `.regHandle` RAII class. -/
def isRegHandleRaiiLeaf? (sym : SymbolTable) (qt : QualType) : Option (String × ClassInfo) :=
  regHandleClassOfQual? sym qt

private partial def stdRaiiShapeAux? (sym : SymbolTable) (qt : QualType) :
    Option StdRaiiShape :=
  if qt.isAnyRef then none
  else match qt.ty with
    | .optional elem =>
      if let some (cls, ci) := regHandleClassOfQual? sym elem then
        some (.opt (.leaf cls ci))
      else
        (stdRaiiShapeAux? sym elem).map StdRaiiShape.opt
    | .expected okTy _ =>
      if okTy.ty == .void then none
      else if let some (cls, ci) := regHandleClassOfQual? sym okTy then
        some (.expOk (.leaf cls ci))
      else
        (stdRaiiShapeAux? sym okTy).map StdRaiiShape.expOk
    | _ => none

/-- Compute the `StdRaiiShape` of a non-reference `optional`/`expected` carrying a `.regHandle`
RAII leaf on its value/ok side (`none` for references, trivial std types, or non-std types). -/
def stdRaiiShapeOf? (sym : SymbolTable) (qt : QualType) : Option StdRaiiShape :=
  stdRaiiShapeAux? sym qt

/-- Extract the leaf `(clsCanon, ci)` from a `StdRaiiShape`. -/
def StdRaiiShape.leafClass : StdRaiiShape → String × ClassInfo
  | .leaf cls ci => (cls, ci)
  | .opt inner => inner.leafClass
  | .expOk inner => inner.leafClass

/-- True iff `qt` is an owned (non-reference) `optional`/`expected` requiring Pass-4 RAII
destruction. -/
public def stdTyNeedsRaiiDtor (sym : SymbolTable) (qt : QualType) : Bool :=
  !qt.isAnyRef && (stdRaiiShapeOf? sym qt).isSome

/-- True iff `qt` (after stripping any reference) is an `optional`/`expected` with a `.regHandle`
RAII payload. -/
public def stdValHasRaii (sym : SymbolTable) (qt : QualType) : Bool :=
  (stdRaiiShapeOf? sym qt.stripRef).isSome

/-- Extract the leaf `.regHandle` RAII class of `qt` (stripping any reference) if present. -/
def stdRaiiLeafClass? (sym : SymbolTable) (qt : QualType) : Option (String × ClassInfo) :=
  (stdRaiiShapeOf? sym qt.stripRef).map StdRaiiShape.leafClass

/-- True iff `qt` (stripping any reference) is an `optional`/`expected` whose `.regHandle` RAII
leaf is copyable (`ci.hasCopyCtor`, lowered via `CopySem`). -/
public def stdTyIsCopyableRaii (sym : SymbolTable) (qt : QualType) : Bool :=
  match stdRaiiLeafClass? sym qt with
  | some (_, ci) => ci.hasCopyCtor
  | none => false

/-- True iff `qt` (stripping any reference) is an `optional`/`expected` whose `.regHandle` RAII
leaf is move-only (`!ci.hasCopyCtor && ci.hasMoveCtor`). -/
public def stdTyIsMoveOnlyRaii (sym : SymbolTable) (qt : QualType) : Bool :=
  match stdRaiiLeafClass? sym qt with
  | some (_, ci) => !ci.hasCopyCtor && ci.hasMoveCtor
  | none => false

/-- Return the Pass-5a value-destructor helper name for `.regHandle` class `clsCanon`, matching
`ClassRaiiLower`'s `__extwrap__` convention when the destructor body is out-of-TU (`extern`). -/
def stdDtorValFnName (clsCanon : String) (ci : ClassInfo) : String :=
  let base := s!"{clsCanon}__dtor__val"
  if !ci.dtorHasBody then s!"__extwrap__{base}" else base

/-- Collect the deduplicated list of `.regHandle` RAII leaf class names referenced by a list of
`__cpp_std_dtor` target types (so Pass 5a pre-requests their `.dtorVal` helpers). -/
public def collectStdDtorLeafClasses (sym : SymbolTable) (dtorTys : List QualType) : List String :=
  Id.run do
    let mut seen : Std.HashSet String := {}
    let mut out : List String := []
    for ty in dtorTys do
      if let some (cls, _) := stdRaiiLeafClass? sym ty then
        if !seen.contains cls then
          seen := seen.insert cls
          out := out ++ [cls]
    return out

/-! ## 2. Pass 5b Lowering: Conditional Dtor Statements & Copy Helper Synthesis -/

/-- Lower `.stdCall "__cpp_std_dtor" [dtorTy] [arg]` into nested `if (flag)` statements calling
`stdDtorValFnName` on the leaf `.regHandle` component of `comps`. -/
public def buildStdDtorStmts (sym : SymbolTable) (dtorTy : QualType) (comps : List CppExpr) :
    Except String (List CppStmt) := do
  let some shape := stdRaiiShapeOf? sym dtorTy.stripRef
    | throw s!"internal error: buildStdDtorStmts on non-RAII std type {repr dtorTy}"
  let rec go (sh : StdRaiiShape) (off : Nat) : Except String (List CppStmt) := do
    match sh with
    | .leaf cls ci =>
      let some leafE := comps[off]?
        | throw s!"internal error: missing leaf component at offset {off} in buildStdDtorStmts"
      let dtorFn := stdDtorValFnName cls ci
      pure [.exprStmt (.call [dtorFn] true [leafE])]
    | .opt inner | .expOk inner =>
      let some flagE := comps[off]?
        | throw s!"internal error: missing flag component at offset {off} in buildStdDtorStmts"
      let body ← go inner (off + 1)
      pure [.ifStmt flagE (.block body) none]
  go shape 0

private def retQualTypeOfStdComps : List QualType → QualType
  | [] => QualType.plain .void
  | [t] => t
  | ts => QualType.plain (.tuple ts)

/-- Build a lazy `static inline` `cpp0_std_copy_*` multi-return helper that conditionally calls
`<cls>__copy_ctor__val` on the leaf `.regHandle` component when all enclosing flags are true. -/
public def buildStdCopyHelperDecl (sym : SymbolTable) (fnName : String) (copyTy : QualType)
    (compTys : List QualType) : Except String FnDecl := do
  let some shape := stdRaiiShapeOf? sym copyTy.stripRef
    | throw s!"internal error: buildStdCopyHelperDecl on non-RAII std type {repr copyTy}"
  let (_, leafCi) := shape.leafClass
  if !leafCi.hasCopyCtor then
    throw s!"internal error: buildStdCopyHelperDecl on non-copyable std type {repr copyTy}"
  let params : List ParamDecl := (List.range compTys.length).map fun i =>
    { ty := { compTys[i]! with isConst := false }, name := some s!"p_{i}" }
  let allVars : List CppExpr := (List.range compTys.length).map fun i => .var s!"p_{i}"
  let rec go (sh : StdRaiiShape) (off : Nat) : Except String (List CppStmt) := do
    match sh with
    | .leaf cls _ =>
      if off >= compTys.length then
        throw s!"internal error: missing leaf param at offset {off} in buildStdCopyHelperDecl"
      let copyCall := CppExpr.call [s!"{cls}__copy_ctor__val"] true [.var s!"p_{off}"]
      let retVars := (List.range compTys.length).map fun i =>
        if i == off then copyCall else .var s!"p_{i}"
      pure [.retStmt retVars]
    | .opt inner | .expOk inner =>
      if off >= compTys.length then
        throw s!"internal error: missing flag param at offset {off} in buildStdCopyHelperDecl"
      let thenBody ← go inner (off + 1)
      pure [.ifStmt (.var s!"p_{off}") (.block thenBody) none, .retStmt allVars]
  let bodyStmts ← go shape 0
  pure {
    name := fnName, isStatic := true, isInline := true
    retTy := retQualTypeOfStdComps (compTys.map fun t => { t with isConst := false })
    params, body := some bodyStmts
  }

end LeanQbe.T.Frontend.C0.Cpp
