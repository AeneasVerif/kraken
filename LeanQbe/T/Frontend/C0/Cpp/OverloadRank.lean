/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import LeanQbe.T.Frontend.C0.Cpp.ConstRef
public import LeanQbe.T.Frontend.C0.Cpp.StdTypes

/-!
# ISO C++ `[over.ics.rank]` / `[over.match.best]` Overload Ranking (`Cpp.OverloadRank`)

Shared static overload ranking and pairwise dominance used by both free/operator overloading
(`OverloadStd`) and class constructor/method overloading (`ClassRaii`):
* `rankParamArg`: 5-tier conversion sequence ranking (`0` Exact Match including `const T &`
  binding non-const lvalue `T`, `1` Qualification conversion, `2` Integral promotion,
  `3` Standard/Derived-to-Base conversion, `4` Pointer-to-`void *` / `nullptr`).
* `compareParamAt`: `[over.ics.rank]` tie-breaking on equal rank:
  - Derived-to-base specificity (excluding `nullptr` so `f(nullptr)` stays ambiguous),
  - Rvalue reference over lvalue reference (`[over.ics.rank]/3.2.3`) strictly on identical
    canonical target types,
  - Less cv-qualified reference/pointer target (`[over.ics.rank]/3.2.5`, `3.2.6`) across all
    pointer/reference pairs (`T &` vs `const T &`, `S &&` vs `const S &&`, `void *` vs
    `const void *`, `Base * const &` vs `const Base * const &`).
* `selectOverloadCandidates`: `[over.match.best]` pairwise dominance selector.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

private def isArithRankTy : CppType → Bool
  | .bool | .int _ _ | .f64 => true
  | _ => false

private def isScopedEnumRankTy (sym : SymbolTable) (t : CppType) : Bool :=
  match t with
  | .enumTag [nm] _ | .named [nm] _ =>
    match sym.enums.get? nm with
    | some ei => ei.isScoped
    | none => false
  | _ => false

private def unwrapUnscopedEnumRankTy (sym : SymbolTable) (t : CppType) : CppType :=
  match t with
  | .enumTag [nm] _ | .named [nm] _ =>
    match sym.enums.get? nm with
    | some ei => if ei.isScoped then t else ei.baseTy.ty
    | none => t
  | _ => t

private def isStrictUpcastRankTy (sym : SymbolTable) (srcTy tgtTy : CppType) : Bool :=
  let clsOf : CppType → Option String
    | .structTag [nm] _ | .named [nm] _ =>
      match sym.classes.get? nm with
      | some ci => if ci.isUnion then none else some nm
      | none => none
    | _ => none
  match clsOf srcTy, clsOf tgtTy with
  | some sc, some tc => isStrictDerivedOf sym sc tc
  | _, _ => false

private def isIntegralPromotionRank (src tgt : CppType) : Bool :=
  match src, tgt with
  | .bool, .int true 32 => true
  | .int _ w, .int true 32 => w < 32
  | _, _ => false

private def rankArithConv (src tgt : CppType) : Nat :=
  if isIntegralPromotionRank src tgt then 2 else 3

/-- ISO C++ standard conversion sequence rank (`0` Exact Match < `1` Qualification < `2` Integral
Promotion < `3` Standard/Derived-to-Base Conversion < `4` Pointer-to-`void *` / `nullptr`).
Note: `const T &` binding an exact non-const lvalue `T` is rank `0` (Exact Match) per ISO C++
`[over.ics.ref]`, with `T & > const T &` resolved inside `compareParamAt`. -/
partial def rankParamArg (sym : SymbolTable) (paramTy : QualType) (arg : TypedExpr)
    (abiOverride? : Option RefAbi := none) (enclosingCls? : Option String := none) : Option Nat :=
  let srcVal := arg.ty.stripRef
  match paramTy.ty with
  | .ref inner =>
    if !inner.isConst then
      if isStdTemplateCppTy inner.ty then none
      else if !arg.isLVal || srcVal.isConst || !arg.isMemBacked then none
      else if canonTypeEq sym inner.ty srcVal.ty then some 0
      else if isStrictUpcastRankTy sym srcVal.ty inner.ty then some 3
      else none
    else if isStdTemplateCppTy inner.ty then
      match inner.ty with
      | .optional _ =>
        if isNulloptExpr arg.expr || isNulloptTy srcVal || canonTypeEq sym inner.ty srcVal.ty then
          some 0
        else none
      | .span _ =>
        if canonTypeEq sym inner.ty srcVal.ty then some 0
        else if isSpanConstQualification sym srcVal.ty inner.ty then some 1
        else none
      | _ =>
        if canonTypeEq sym inner.ty srcVal.ty then some 0 else none
    else
      match abiOverride?.getD (refAbiOf sym true false inner.ty) with
      | .valueReg =>
        if canonTypeEq sym inner.ty srcVal.ty then some 0
        else if isStrictUpcastRankTy sym srcVal.ty inner.ty then some 3
        else rankParamArg sym { inner with isConst := false } arg none enclosingCls?
      | .memPtr =>
        if !arg.isMemBacked then none
        else if canonTypeEq sym inner.ty srcVal.ty then some 0
        else if isStrictUpcastRankTy sym srcVal.ty inner.ty then some 3
        else none
  | .rvalRef inner =>
    if arg.isLVal then none
    else if !inner.isConst && srcVal.isConst then none
    else if canonTypeEq sym inner.ty srcVal.ty then some 0
    else if isScopedEnumRankTy sym inner.ty || isScopedEnumRankTy sym srcVal.ty then none
    else
      let pU := unwrapUnscopedEnumRankTy sym inner.ty
      let sU := unwrapUnscopedEnumRankTy sym srcVal.ty
      if isArithRankTy pU && isArithRankTy sU then some (rankArithConv sU pU)
      else none
  | .ptr tgtInner =>
    match srcVal.ty with
    | .nullptrTy => some 4
    | .ptr srcInner =>
      if (checkPtrConstCompat srcInner tgtInner "").isOk then
        if canonTypeEq sym srcInner.ty tgtInner.ty then
          if srcInner.isConst == tgtInner.isConst then some 0 else some 1
        else if stripNestedPtrConst sym srcInner.ty == stripNestedPtrConst sym tgtInner.ty then
          some 1
        else if isStrictUpcastRankTy sym srcInner.ty tgtInner.ty then
          some 3
        else if tgtInner.ty == .void || srcInner.ty == .void then
          some 4
        else none
      else none
    | .array elemInner _ =>
      let effElem := qualTypePropagateConst srcVal.isConst elemInner
      if (checkPtrConstCompat effElem tgtInner "").isOk then
        if canonTypeEq sym effElem.ty tgtInner.ty then
          if effElem.isConst == tgtInner.isConst then some 0 else some 1
        else if stripNestedPtrConst sym effElem.ty == stripNestedPtrConst sym tgtInner.ty then
          some 1
        else if tgtInner.ty == .void then some 4
        else none
      else none
    | _ => none
  | .optional _ =>
    if isNulloptExpr arg.expr || isNulloptTy srcVal || canonTypeEq sym paramTy.ty srcVal.ty then
      some 0
    else none
  | .span _ =>
    if canonTypeEq sym paramTy.ty srcVal.ty then some 0
    else if isSpanConstQualification sym srcVal.ty paramTy.ty then some 1
    else none
  | .expected _ _ =>
    if canonTypeEq sym paramTy.ty srcVal.ty then some 0 else none
  | .fnPtr ret ps =>
    if srcVal.ty == .nullptrTy then some 4
    else match srcVal.ty with
      | .fnPtr sRet sPs =>
        if fnPtrSigsMatch sym ret ps sRet sPs then some 0 else none
      | _ =>
        if (tryCoerceToFnPtr sym ret ps arg "" enclosingCls?).isOk then
          match srcVal.ty with
          | .named [tag, _] false => if tag == fnOvSetTag then some 0 else some 3
          | .named [tag, _, _] false => if tag == methodOvSetTag then some 0 else some 3
          | _ => some 3
        else none
  | _ =>
    if let some (frCls, frRet, frPs) := lookupFnRefSig? sym paramTy then
      if canonTypeEq sym paramTy.ty srcVal.ty then some 0
      else if (tryCoerceToFnRef sym frCls frRet frPs arg "" enclosingCls?).isOk then some 3
      else none
    else if isNulloptExpr arg.expr || isNulloptTy srcVal || srcVal.ty == .nullptrTy then
      none
    else if canonTypeEq sym paramTy.ty srcVal.ty then
      some 0
    else if isScopedEnumRankTy sym paramTy.ty || isScopedEnumRankTy sym srcVal.ty then
      none
    else
      let pU := unwrapUnscopedEnumRankTy sym paramTy.ty
      let sU := unwrapUnscopedEnumRankTy sym srcVal.ty
      if isArithRankTy pU && isArithRankTy sU then some (rankArithConv sU pU)
      else none

def minRequiredParamsRank (params : List ParamDecl) : Nat :=
  (params.filter (·.defaultVal.isNone)).length

/-- Three-way comparison of two parameter conversion sequences at a single argument position. -/
public inductive ParamCmp : Type
  | better | worse | equal
  deriving BEq, Inhabited

private partial def sameTargetIgnoringConst (sym : SymbolTable) (a b : CppType) : Bool :=
  match a, b with
  | .ptr p1, .ptr p2 => sameTargetIgnoringConst sym p1.ty p2.ty
  | .span e1, .span e2 => sameTargetIgnoringConst sym e1.ty e2.ty
  | _, _ => canonTypeEq sym a b

/-- Compare cv-qualification depth-wise on two similar types (less `const` wins). -/
private partial def compareQualLessConst (a b : QualType) : ParamCmp :=
  if !a.isConst && b.isConst then .better
  else if a.isConst && !b.isConst then .worse
  else match a.ty, b.ty with
    | .ptr p1, .ptr p2 => compareQualLessConst p1 p2
    | .span e1, .span e2 => compareQualLessConst e1 e2
    | _, _ => .equal

private def classOfTypeRank? (sym : SymbolTable) : CppType → Option String
  | .structTag [nm] _ | .named [nm] _ =>
    if sym.classes.contains nm then some nm else none
  | _ => none

/-- Extract the source class of `a` for derived-to-base specificity (`none` for `nullptr` so
`f(nullptr)` never prefers `Derived *` over `Base *`). Returns `(isPtrArg, clsName)`. -/
private def argClassForUpcastRank? (sym : SymbolTable) (a : TypedExpr) :
    Option (Bool × String) :=
  let sTy := a.ty.stripRef.ty
  match sTy with
  | .nullptrTy => none
  | .ptr inner => (classOfTypeRank? sym inner.ty).map fun c => (true, c)
  | _ => (classOfTypeRank? sym sTy).map fun c => (false, c)

/-- Extract `(isPtrTarget, className)` from a pointer or reference parameter target. -/
private def targetClassOfParam? (sym : SymbolTable) (qt : QualType) : Option (Bool × String) :=
  match qt.ty with
  | .ptr inner => (classOfTypeRank? sym inner.ty).map fun c => (true, c)
  | .ref inner | .rvalRef inner =>
    match inner.ty with
    | .ptr pIn => (classOfTypeRank? sym pIn.ty).map fun c => (true, c)
    | other => (classOfTypeRank? sym other).map fun c => (false, c)
  | _ => none

private def compareRefBindings (sym : SymbolTable) (pa pb : QualType)
    (paIn pbIn : QualType) (a : TypedExpr) : ParamCmp :=
  -- 1. Derived-to-base specificity (e.g. `Mid &` > `Base &`, `Mid * const &` > `Base * const &`)
  let upcastCmp : ParamCmp :=
    match argClassForUpcastRank? sym a, targetClassOfParam? sym pa, targetClassOfParam? sym pb with
    | some (argIsPtr, srcCls), some (paIsPtr, ca), some (pbIsPtr, cb) =>
      if argIsPtr == paIsPtr && paIsPtr == pbIsPtr then
        if isDerivedFrom sym srcCls ca && isStrictDerivedOf sym ca cb then .better
        else if isDerivedFrom sym srcCls cb && isStrictDerivedOf sym cb ca then .worse
        else .equal
      else .equal
    | _, _, _ => .equal
  if upcastCmp != .equal then upcastCmp
  -- 2. Same canonical target type (modulo cv-qualifiers): `[over.ics.rank]/3.2.3` & `3.2.6`
  else if sameTargetIgnoringConst sym paIn.ty pbIn.ty then
    let paIsR := pa.isRValRef
    let pbIsR := pb.isRValRef
    if !a.isLVal && paIsR && !pbIsR then .better
    else if !a.isLVal && pbIsR && !paIsR then .worse
    else if a.ty.stripRef.ty == .nullptrTy then .equal
    else compareQualLessConst paIn pbIn
  else .equal

private def comparePtrBindings (sym : SymbolTable) (paIn pbIn : QualType)
    (a : TypedExpr) : ParamCmp :=
  let upcastCmp : ParamCmp :=
    match argClassForUpcastRank? sym a, classOfTypeRank? sym paIn.ty,
        classOfTypeRank? sym pbIn.ty with
    | some (true, srcCls), some ca, some cb =>
      if isDerivedFrom sym srcCls ca && isStrictDerivedOf sym ca cb then .better
      else if isDerivedFrom sym srcCls cb && isStrictDerivedOf sym cb ca then .worse
      else .equal
    | _, _, _ => .equal
  if upcastCmp != .equal then upcastCmp
  else if a.ty.stripRef.ty != .nullptrTy && sameTargetIgnoringConst sym paIn.ty pbIn.ty then
    compareQualLessConst paIn pbIn
  else .equal

/-- Compare two viable parameter bindings `(pa, ra)` vs `(pb, rb)` for argument `a` under ISO C++
`[over.ics.rank]`. -/
def compareParamBinding (sym : SymbolTable) (pa pb : QualType) (ra rb : Nat)
    (a : TypedExpr) : ParamCmp :=
  if ra < rb then .better
  else if ra > rb then .worse
  else match pa.ty, pb.ty with
    | .ref paIn, .ref pbIn | .ref paIn, .rvalRef pbIn
    | .rvalRef paIn, .ref pbIn | .rvalRef paIn, .rvalRef pbIn =>
      compareRefBindings sym pa pb paIn pbIn a
    | .ptr paIn, .ptr pbIn =>
      comparePtrBindings sym paIn pbIn a
    | _, _ => .equal

/-- Return `some ranks` iff candidate parameter list `ps` is viable for `targs`. -/
public def rankCandidateParams {α : Type} (sym : SymbolTable) (cand : α)
    (paramsOf : α → List ParamDecl) (abiAt : α → Nat → QualType → Option RefAbi)
    (targs : List TypedExpr) (enclosingCls? : Option String := none) : Option (List Nat) := do
  let ps := paramsOf cand
  let nArgs := targs.length
  if nArgs < minRequiredParamsRank ps || nArgs > ps.length then
    none
  else
    let mut rs : List Nat := []
    for idx in [:nArgs] do
      let p := ps[idx]!
      let a := targs[idx]!
      let r ← rankParamArg sym p.ty a (abiAt cand idx p.ty) enclosingCls?
      rs := rs ++ [r]
    some rs

/-- Return `true` iff viable candidate `candA` strictly dominates `candB` on `targs` per ISO C++
`[over.match.best]` (optionally including an extra implicit-object `extraCmp` comparison). -/
def candidateDominates (sym : SymbolTable) (psA psB : List ParamDecl)
    (rsA rsB : List Nat) (targs : List TypedExpr) (extra : ParamCmp := .equal) : Bool :=
  let n := targs.length
  let cmps := extra :: (List.range n).map fun idx =>
    compareParamBinding sym psA[idx]!.ty psB[idx]!.ty rsA[idx]! rsB[idx]! targs[idx]!
  cmps.all (· != .worse) && cmps.any (· == .better)

/-- Run ISO C++ `[over.match.best]` selection on `cands`, returning `(viable, winners, undominated)`
where `winners` strictly dominate every other viable candidate and `undominated` are not dominated
by any other viable candidate. `extraCmp` compares implicit parameters such as non-static `this`
constness. -/
public def selectOverloadCandidates {α : Type} (sym : SymbolTable) (cands : List α)
    (paramsOf : α → List ParamDecl) (abiAt : α → Nat → QualType → Option RefAbi)
    (targs : List TypedExpr) (enclosingCls? : Option String := none)
    (extraCmp : α → α → ParamCmp := fun _ _ => .equal) :
    List α × List α × List α := Id.run do
  let ranked : List (α × List Nat) := cands.filterMap fun c =>
    (rankCandidateParams sym c paramsOf abiAt targs enclosingCls?).map fun rs => (c, rs)
  let viable := ranked.map (·.1)
  let indexed := ranked.zipIdx
  let dom (a b : α × List Nat) : Bool :=
    candidateDominates sym (paramsOf a.1) (paramsOf b.1) a.2 b.2 targs (extraCmp a.1 b.1)
  let winners := indexed.filterMap fun (entry, i) =>
    if indexed.all (fun (other, j) => i == j || dom entry other) then some entry.1 else none
  let undom := indexed.filterMap fun (entry, i) =>
    if indexed.any (fun (other, j) => i != j && dom other entry) then none else some entry.1
  (viable, winners, undom)

/-- Human-readable C++0 type description for overload/operator error messages. -/
public partial def ppQualType (qt : QualType) : String :=
  let base : String := match qt.ty with
    | .void => "void"
    | .bool => "bool"
    | .int false w => s!"u{w}"
    | .int true w => s!"i{w}"
    | .f64 => "f64"
    | .ptr e => s!"{ppQualType e} *"
    | .ref e => s!"{ppQualType e} &"
    | .rvalRef e => s!"{ppQualType e} &&"
    | .array e (some n) => s!"{ppQualType e}[{n}]"
    | .array e none => s!"{ppQualType e}[]"
    | .named p _ | .structTag p _ | .unionTag p _ | .enumTag p _ =>
      String.intercalate "::" p
    | .anonAggregate isU _ => if isU then "union {...}" else "struct {...}"
    | .tuple ts => s!"({String.intercalate ", " (ts.map ppQualType)})"
    | .optional e => s!"optional<{ppQualType e}>"
    | .expected ok err => s!"expected<{ppQualType ok}, {ppQualType err}>"
    | .span e => s!"span<{ppQualType e}>"
    | .uniquePtr e => s!"UniquePtr<{ppQualType e}>"
    | .boringArray e => s!"Array<{ppQualType e}>"
    | .inplaceVector e cap => s!"InplaceVector<{ppQualType e}, {cap}>"
    | .templateApp p _ _ _ => s!"{String.intercalate "::" p}<...>"
    | .arrayExpr e _ => s!"{ppQualType e}[...]"
    | .inplaceVectorExpr e _ => s!"InplaceVector<{ppQualType e}, ...>"
    | .fnPtr ret ps =>
      s!"{ppQualType ret} (*)({String.intercalate ", " (ps.map ppQualType)})"
    | .auto => "auto"
    | .nullptrTy => "nullptr_t"
  if qt.isConst && !qt.isAnyRef then s!"const {base}" else base

/-- Check std-aware assignment/initialization compatibility (`target := src`), shared across
both free/overload hooks (`OverloadStd`) and class ctor/method overloads (`ClassRaii`). -/
public partial def checkStdOrBaseCompat (sym : SymbolTable) (target : QualType) (src : TypedExpr)
    (ctxDesc : String) (abiOverride? : Option RefAbi := none) : Except String CppExpr := do
  validateStdTypesInQual sym target
  let srcVal := src.ty.stripRef
  -- `const StdTmpl &` uses flattened value-tuple SROA ABI
  if let .ref inner := target.ty then
    if isStdTemplateCppTy inner.ty then
      if !inner.isConst then
        throw (s!"{ctxDesc}: mutable reference 'T &' to value template is unsupported " ++
          "(use value or 'const T &')")
      return ← checkStdOrBaseCompat sym { inner with isConst := false } src ctxDesc
  match target.ty with
  | .optional elem =>
    if isNulloptExpr src.expr || isNulloptTy srcVal then
      return .optNone (some elem)
    if canonTypeEq sym target.ty srcVal.ty then
      return src.expr
    throw s!"{ctxDesc}: expected '{ppQualType target}', got '{ppQualType src.ty}'"
  | .expected _ _ =>
    if canonTypeEq sym target.ty srcVal.ty then
      return src.expr
    throw s!"{ctxDesc}: expected '{ppQualType target}', got '{ppQualType src.ty}'"
  | .span _ =>
    if canonTypeEq sym target.ty srcVal.ty || isSpanConstQualification sym srcVal.ty target.ty then
      return src.expr
    throw s!"{ctxDesc}: expected '{ppQualType target}', got '{ppQualType src.ty}'"
  | _ =>
    if isNulloptExpr src.expr || isNulloptTy srcVal then
      throw s!"{ctxDesc}: cannot convert 'std::nullopt' to non-optional '{ppQualType target}'"
    coerceAssignCompat sym target src ctxDesc abiOverride?

end LeanQbe.T.Frontend.C0.Cpp
