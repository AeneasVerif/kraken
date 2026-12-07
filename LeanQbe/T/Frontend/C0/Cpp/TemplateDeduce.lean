/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import LeanQbe.T.Frontend.C0.Cpp.ConstEval
public import LeanQbe.T.Frontend.C0.Cpp.TemplateMangle
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# Template Argument Deduction & Partial Ordering (`TemplateDeduce`)

Pure (non-`meta`) structural template argument deduction for C++0 function templates:
* Handles explicit argument prefixes (`fn<u32>(x)` deduces remaining params from `x`).
* Structurally unifies `T`, `const T&`, `T&`, `T&&`, `T*`, `const T*`, `T[N]`,
  builtin `span<T>`/`span<const T>`/`optional<T>`/`expected<T, E>`/`UniquePtr<T>`/
  `Array<T>`/`InplaceVector<T, N>`, and user class templates (`const fixed_buffer<T, N>&`)
  via `MangleRegistry.instOrigin`.
* Non-deduced contexts (`N + 1`, `typename T::value_type`) are skipped during deduction
  and verified once all parameters are bound.
* Ranks multiple viable function templates via skolemized one-way structural subsumption
  (`isMoreSpecializedFn`), failing closed on ambiguous ties.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-- Accumulated bindings during template argument deduction. -/
structure DeduceBindings : Type where
  typeBinds : Std.HashMap String QualType := {}
  valBinds : Std.HashMap String (QualType × Int) := {}
  deriving Inhabited

/-- Context passed to the structural unifier. -/
structure DeduceCtx : Type where
  tparamNames : Std.HashSet String := {}
  nttpTypes : Std.HashMap String QualType := {}
  instOrigin : Std.HashMap String InstOriginInfo := {}
  resolveTmplPath : List String → Bool → Option String := fun _ _ => none
  constEnv : ConstEvalEnv := {}

/-- Structural equality on normalized `QualType`s (treating `structTag [c]` == `named [c]`). -/
partial def canonQualEq (a b : QualType) : Bool :=
  a.isConst == b.isConst &&
  match a.ty, b.ty with
  | .void, .void | .bool, .bool | .f64, .f64 | .auto, .auto | .nullptrTy, .nullptrTy => true
  | .int s1 w1, .int s2 w2 => s1 == s2 && w1 == w2
  | .ptr e1, .ptr e2 | .ref e1, .ref e2 | .rvalRef e1, .rvalRef e2
  | .optional e1, .optional e2 | .span e1, .span e2
  | .uniquePtr e1, .uniquePtr e2 | .boringArray e1, .boringArray e2 => canonQualEq e1 e2
  | .expected o1 e1, .expected o2 e2 => canonQualEq o1 o2 && canonQualEq e1 e2
  | .array e1 n1, .array e2 n2 => n1 == n2 && canonQualEq e1 e2
  | .inplaceVector e1 c1, .inplaceVector e2 c2 => c1 == c2 && canonQualEq e1 e2
  | .tuple ts1, .tuple ts2 =>
    ts1.length == ts2.length && (ts1.zip ts2).all fun (x, y) => canonQualEq x y
  | .structTag p1 _, .structTag p2 _
  | .structTag p1 _, .named p2 _
  | .named p1 _, .structTag p2 _
  | .named p1 _, .named p2 _
  | .unionTag p1 _, .unionTag p2 _
  | .unionTag p1 _, .named p2 _
  | .named p1 _, .unionTag p2 _
  | .enumTag p1 _, .enumTag p2 _
  | .enumTag p1 _, .named p2 _
  | .named p1 _, .enumTag p2 _ =>
    manglePath p1 == manglePath p2
  | _, _ => a.ty == b.ty

private def bindTypeParam (binds : DeduceBindings) (nm : String) (ty : QualType) :
    Except String DeduceBindings := do
  if let some prev := binds.typeBinds.get? nm then
    if !canonQualEq prev ty then
      throw (s!"conflicting deduction for template type parameter '{nm}': " ++
        s!"'{ppCanonQualType prev}' vs '{ppCanonQualType ty}'")
    pure binds
  else
    pure { binds with typeBinds := binds.typeBinds.insert nm ty }

private def bindValParam (dctx : DeduceCtx) (binds : DeduceBindings) (nm : String) (v : Int) :
    Except String DeduceBindings := do
  let some nty := dctx.nttpTypes.get? nm
    | return binds
  let nv := normalizeConstForTy dctx.constEnv nty v
  if let some (_, prev) := binds.valBinds.get? nm then
    if prev != nv then
      throw (s!"conflicting deduction for non-type template parameter '{nm}': " ++
        s!"{prev} vs {nv}")
    pure binds
  else
    pure { binds with valBinds := binds.valBinds.insert nm (nty, nv) }

private def lookupInstOrigin? (dctx : DeduceCtx) (path : List String) : Option InstOriginInfo :=
  (dctx.instOrigin.get? (manglePath path)).orElse fun () =>
    path.getLast?.bind dctx.instOrigin.get?

private def stripConstIf (strip : Bool) (qt : QualType) : QualType :=
  if strip && !qt.isAnyRef then { qt with isConst := false } else qt

mutual
  /-- Structurally unify template parameter type `paramTy` against concrete argument `argTy`. -/
  partial def unifyQualType (dctx : DeduceCtx) (binds : DeduceBindings)
      (paramTy argTy : QualType) (topLevel : Bool := false) : Except String DeduceBindings := do
    -- Handle outer references on `paramTy`
    match paramTy.ty with
    | .ref pIn =>
      let aVal := argTy.stripRef
      return ← unifyQualType dctx binds pIn aVal false
    | .rvalRef pIn =>
      let aVal := argTy.stripRef
      return ← unifyQualType dctx binds pIn aVal false
    | _ => pure ()
    -- Decay array-to-pointer and strip top-level cv-qualifiers for by-value parameters
    let aNorm :=
      if topLevel then
        let aVal := argTy.stripRef
        match aVal.ty with
        | .array elem _ => QualType.plain (.ptr elem)
        | _ => { aVal with isConst := false }
      else argTy
    let pNorm := if topLevel then { paramTy with isConst := false } else paramTy
    -- Direct type parameter binding `T` or `const T`
    match pNorm.ty with
    | .named [nm] false =>
      if dctx.tparamNames.contains nm then
        let deduced := stripConstIf pNorm.isConst aNorm
        return ← bindTypeParam binds nm deduced
      -- Non-dependent named type: leave compatibility check to Pass 3
      return binds
    | .named (head :: _ :: _) false =>
      -- Non-deduced dependent nested type (`typename T::value_type`)
      if dctx.tparamNames.contains head then return binds
      return binds
    | .ptr pIn =>
      match aNorm.ty with
      | .ptr aIn =>
        let aIn' := stripConstIf pIn.isConst aIn
        unifyQualType dctx binds (stripConstIf pIn.isConst pIn) aIn' false
      | .array aIn _ =>
        let aIn' := stripConstIf pIn.isConst aIn
        unifyQualType dctx binds (stripConstIf pIn.isConst pIn) aIn' false
      | _ =>
        throw (s!"cannot deduce pointer parameter '{ppCanonQualType pNorm}' " ++
          s!"from '{ppCanonQualType aNorm}'")
    | .array pIn (some pn) =>
      match aNorm.ty with
      | .array aIn (some an) =>
        if pn != an then
          throw s!"array length mismatch in template deduction ({pn} vs {an})"
        unifyQualType dctx binds pIn aIn false
      | _ => throw s!"cannot deduce array parameter from '{ppCanonQualType aNorm}'"
    | .arrayExpr pIn lenE =>
      match aNorm.ty with
      | .array aIn (some an) =>
        let binds1 ← match lenE with
          | .var nNm => bindValParam dctx binds nNm (Int.ofNat an)
          | _ => pure binds
        unifyQualType dctx binds1 pIn aIn false
      | _ => throw s!"cannot deduce array parameter from '{ppCanonQualType aNorm}'"
    | .optional pIn =>
      match aNorm.ty with
      | .optional aIn => unifyQualType dctx binds pIn aIn false
      | _ => throw s!"cannot deduce 'optional<...>' from '{ppCanonQualType aNorm}'"
    | .expected pOk pErr =>
      match aNorm.ty with
      | .expected aOk aErr =>
        let b1 ← unifyQualType dctx binds pOk aOk false
        unifyQualType dctx b1 pErr aErr false
      | _ => throw s!"cannot deduce 'expected<...>' from '{ppCanonQualType aNorm}'"
    | .span pIn =>
      match aNorm.ty with
      | .span aIn =>
        -- Allow `span<const T>` to match `span<T>` or `span<const T>` -> `T`
        let aIn' := stripConstIf pIn.isConst aIn
        unifyQualType dctx binds (stripConstIf pIn.isConst pIn) aIn' false
      | _ => throw s!"cannot deduce 'span<...>' from '{ppCanonQualType aNorm}'"
    | .uniquePtr pIn =>
      match aNorm.ty with
      | .uniquePtr aIn => unifyQualType dctx binds pIn aIn false
      | _ => throw s!"cannot deduce 'UniquePtr<...>' from '{ppCanonQualType aNorm}'"
    | .boringArray pIn =>
      match aNorm.ty with
      | .boringArray aIn => unifyQualType dctx binds pIn aIn false
      | _ => throw s!"cannot deduce 'Array<...>' from '{ppCanonQualType aNorm}'"
    | .inplaceVector pIn pn =>
      match aNorm.ty with
      | .inplaceVector aIn an =>
        if pn != an then
          throw s!"InplaceVector capacity mismatch in template deduction ({pn} vs {an})"
        unifyQualType dctx binds pIn aIn false
      | _ => throw s!"cannot deduce 'InplaceVector<...>' from '{ppCanonQualType aNorm}'"
    | .inplaceVectorExpr pIn capE =>
      match aNorm.ty with
      | .inplaceVector aIn an =>
        let binds1 ← match capE with
          | .var nNm => bindValParam dctx binds nNm (Int.ofNat an)
          | _ => pure binds
        unifyQualType dctx binds1 pIn aIn false
      | _ => throw s!"cannot deduce 'InplaceVector<...>' from '{ppCanonQualType aNorm}'"
    | .tuple pts =>
      match aNorm.ty with
      | .tuple ats =>
        if pts.length != ats.length then
          throw "tuple arity mismatch in template deduction"
        let mut cur := binds
        for (pt, aty) in pts.zip ats do
          cur ← unifyQualType dctx cur pt aty false
        pure cur
      | _ => throw s!"cannot deduce tuple parameter from '{ppCanonQualType aNorm}'"
    | .templateApp tpath isG ptargs [] =>
      let some targetCanon := dctx.resolveTmplPath tpath isG
        | return binds
      let argPath? : Option (List String) := match aNorm.ty with
        | .structTag p _ | .unionTag p _ | .named p _ => some p
        | _ => none
      let some argPath := argPath?
        | throw (s!"cannot deduce template class '{String.intercalate "::" tpath}' " ++
            s!"from '{ppCanonQualType aNorm}'")
      let some orig := lookupInstOrigin? dctx argPath
        | throw (s!"cannot deduce template class '{String.intercalate "::" tpath}' " ++
            s!"from non-template type '{ppCanonQualType aNorm}'")
      if orig.tmplCanonPath != targetCanon then
        throw (s!"template class mismatch in deduction: expected '{targetCanon}', " ++
          s!"got '{orig.tmplCanonPath}'")
      if ptargs.length > orig.args.length then
        throw s!"too many template arguments in pattern for '{targetCanon}'"
      let mut cur := binds
      for (ptarg, carg) in ptargs.zip orig.args do
        match ptarg, carg with
        | .typeArg pqt, .typeArg cqt =>
          cur ← unifyQualType dctx cur pqt cqt false
        | .exprArg (.var nNm), .valArg _ v =>
          cur ← bindValParam dctx cur nNm v
        | .exprArg _, .valArg _ _ =>
          -- Non-deduced expression context (e.g., `N + 1`); verified after substitution
          pure ()
        | _, _ =>
          throw s!"template argument kind mismatch while deducing '{targetCanon}'"
      pure cur
    | .templateApp _ _ _ (_ :: _) =>
      -- Non-deduced dependent nested type (`Foo<T>::value_type`)
      pure binds
    | _ => pure binds
end

/-- Build a `DeduceCtx` for a template parameter list `tparams`. -/
def mkDeduceCtx (tparams : List TemplateParam) (instOrigin : Std.HashMap String InstOriginInfo)
    (resolveTmplPath : List String → Bool → Option String) (constEnv : ConstEvalEnv) :
    DeduceCtx := Id.run do
  let mut tnames : Std.HashSet String := {}
  let mut nttps : Std.HashMap String QualType := {}
  for tp in tparams do
    match tp with
    | .typeParam nm _ => tnames := tnames.insert nm
    | .nonTypeParam ty nm _ => nttps := nttps.insert nm ty
  return { tparamNames := tnames, nttpTypes := nttps, instOrigin, resolveTmplPath, constEnv }

/-- Seed `DeduceBindings` with explicit prefix `explicitArgs` and unify all call arguments
against `fnParams`. Returns partial bindings (any remaining unbound params will be filled
sequentially from default template arguments by the caller). -/
def deduceFnTemplateBindings (dctx : DeduceCtx) (tparams : List TemplateParam)
    (explicitArgs : List CanonTemplateArg) (fnParams : List ParamDecl)
    (argTys : List (Option QualType)) : Except String DeduceBindings := do
  if explicitArgs.length > tparams.length then
    throw s!"too many explicit template arguments ({explicitArgs.length} > {tparams.length})"
  if argTys.length > fnParams.length then
    throw s!"too many function call arguments ({argTys.length} > {fnParams.length})"
  for p in fnParams.drop argTys.length do
    if p.defaultVal.isNone then
      throw s!"too few function call arguments ({argTys.length} < {fnParams.length})"
  let mut binds : DeduceBindings := {}
  for (tp, earg) in tparams.zip explicitArgs do
    match tp, earg with
    | .typeParam nm _, .typeArg ty =>
      binds ← bindTypeParam binds nm ty
    | .nonTypeParam _ nm _, .valArg _ v =>
      binds ← bindValParam dctx binds nm v
    | .typeParam nm _, .valArg _ _ =>
      throw s!"template parameter '{nm}' expects a type argument, got a value"
    | .nonTypeParam _ nm _, .typeArg _ =>
      throw s!"non-type template parameter '{nm}' expects a constant expression, got a type"
  for (p, aty?) in fnParams.zip argTys do
    if let some aty := aty? then
      binds ← unifyQualType dctx binds p.ty aty true
  pure binds

private partial def skolemizeType (typeSkolems : Std.HashMap String QualType)
    (valSkolems : Std.HashMap String Int) (qt : QualType) : QualType :=
  match qt.ty with
  | .named [nm] false =>
    match typeSkolems.get? nm with
    | some sk => { sk with isConst := qt.isConst || sk.isConst }
    | none => qt
  | .ptr e => { qt with ty := .ptr (skolemizeType typeSkolems valSkolems e) }
  | .ref e => { qt with ty := .ref (skolemizeType typeSkolems valSkolems e) }
  | .rvalRef e => { qt with ty := .rvalRef (skolemizeType typeSkolems valSkolems e) }
  | .array e len? => { qt with ty := .array (skolemizeType typeSkolems valSkolems e) len? }
  | .arrayExpr e (.var nm) =>
    let e' := skolemizeType typeSkolems valSkolems e
    match valSkolems.get? nm with
    | some v => { qt with ty := .array e' (some v.toNat) }
    | none => { qt with ty := .arrayExpr e' (.var nm) }
  | .optional e => { qt with ty := .optional (skolemizeType typeSkolems valSkolems e) }
  | .expected o er =>
    let o' := skolemizeType typeSkolems valSkolems o
    let er' := skolemizeType typeSkolems valSkolems er
    { qt with ty := .expected o' er' }
  | .span e => { qt with ty := .span (skolemizeType typeSkolems valSkolems e) }
  | .uniquePtr e => { qt with ty := .uniquePtr (skolemizeType typeSkolems valSkolems e) }
  | .boringArray e => { qt with ty := .boringArray (skolemizeType typeSkolems valSkolems e) }
  | .inplaceVector e c =>
    { qt with ty := .inplaceVector (skolemizeType typeSkolems valSkolems e) c }
  | .inplaceVectorExpr e (.var nm) =>
    let e' := skolemizeType typeSkolems valSkolems e
    match valSkolems.get? nm with
    | some v => { qt with ty := .inplaceVector e' v.toNat }
    | none => { qt with ty := .inplaceVectorExpr e' (.var nm) }
  | _ => qt

/-- Check whether function template `fA` can match a skolemized instance of `fB`
(i.e. `fA` is at least as general as `fB`). -/
def fnTemplateSubsumes (instOrigin : Std.HashMap String InstOriginInfo)
    (resolveTmplPath : List String → Bool → Option String) (constEnv : ConstEvalEnv)
    (tparamsA : List TemplateParam) (paramsA : List ParamDecl)
    (tparamsB : List TemplateParam) (paramsB : List ParamDecl) : Bool := Id.run do
  if paramsA.length != paramsB.length then return false
  let mut typeSk : Std.HashMap String QualType := {}
  let mut valSk : Std.HashMap String Int := {}
  for i in [:tparamsB.length] do
    match tparamsB[i]! with
    | .typeParam nm _ =>
      typeSk := typeSk.insert nm (QualType.plain (.structTag [s!"__skolem_T_{i}"] false))
    | .nonTypeParam _ nm _ =>
      valSk := valSk.insert nm (Int.ofNat (900001 + i))
  let skArgs : List (Option QualType) :=
    paramsB.map fun p => some (skolemizeType typeSk valSk p.ty)
  let dctxA := mkDeduceCtx tparamsA instOrigin resolveTmplPath constEnv
  match deduceFnTemplateBindings dctxA tparamsA [] paramsA skArgs with
  | .ok _ => true
  | .error _ => false

/-- True iff `fA` is strictly more specialized than `fB` (every call matching `fA` matches `fB`,
but not vice versa). -/
def isMoreSpecializedFn (instOrigin : Std.HashMap String InstOriginInfo)
    (resolveTmplPath : List String → Bool → Option String) (constEnv : ConstEvalEnv)
    (tparamsA : List TemplateParam) (paramsA : List ParamDecl)
    (tparamsB : List TemplateParam) (paramsB : List ParamDecl) : Bool :=
  fnTemplateSubsumes instOrigin resolveTmplPath constEnv tparamsB paramsB tparamsA paramsA &&
  !fnTemplateSubsumes instOrigin resolveTmplPath constEnv tparamsA paramsA tparamsB paramsB

end LeanQbe.T.Frontend.C0.Cpp
