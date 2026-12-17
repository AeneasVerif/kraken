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
public import LeanQbe.T.Frontend.C0.Cpp.TemplateSubst
public import Std.Data.HashMap.Basic
public import Std.Data.HashSet.Basic

/-!
# Template Argument Deduction, Specialization Matching & Partial Ordering (`TemplateDeduce`)

Pure (non-`meta`) structural deduction and partial-ordering engine for C++0 templates:
* Function template argument deduction supporting explicit prefixes, variadic parameter
  packs (`typename... Ts`, `size_t... Ns`, `Ts... args`), builtin templates, and user
  class templates via `MangleRegistry.instOrigin`.
* Exact class template partial-specialization pattern matching (`matchClassPartialSpec`)
  with strict `const`/reference/pointer/concrete-type checking and variadic pack patterns.
* Skolemized one-way structural subsumption (`isMoreSpecializedFn`,
  `isMoreSpecializedClassSpec`) with both 0-element and 2-element pack skolemization and
  synthetic `instOrigin` entries for nested template patterns (`Trait<Box<T*>>`).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-- Accumulated bindings during template argument deduction or partial-spec matching. -/
public structure DeduceBindings : Type where
  typeBinds : Std.HashMap String QualType := {}
  valBinds : Std.HashMap String (QualType × Int) := {}
  skolemValBinds : Std.HashMap String (QualType × Nat) := {}
  typePackBinds : Std.HashMap String (List QualType) := {}
  valPackBinds : Std.HashMap String (QualType × List Int) := {}
  skolemPackBinds : Std.HashMap String (List CanonTemplateArg) := {}
  deriving Inhabited

/-- Per-template resolution scope used during cross-namespace partial ordering (`P1-12`). -/
public structure DeduceScope : Type where
  resolveTmplPath : List String → Bool → Option String := fun _ _ => none
  expandAliasApp : List String → Bool → List TemplateArg → List String →
    Except String (Option QualType) := fun _ _ _ _ => pure none
  constScope? : Option ConstEvalScope := none

/-- Context passed to the structural unifier. -/
public structure DeduceCtx : Type where
  tparamNames : Std.HashSet String := {}
  nttpTypes : Std.HashMap String QualType := {}
  typePackNames : Std.HashSet String := {}
  nttpPackTypes : Std.HashMap String QualType := {}
  instOrigin : Std.HashMap String InstOriginInfo := {}
  skolemDimInfo : Std.HashMap String (QualType × Nat) := {}
  resolveTmplPath : List String → Bool → Option String := fun _ _ => none
  expandAliasApp : List String → Bool → List TemplateArg → List String →
    Except String (Option QualType) := fun _ _ _ _ => pure none
  constEnv : ConstEvalEnv := {}
  constScope? : Option ConstEvalScope := none
  isDerivedFrom : QualType → QualType → Bool := fun _ _ => false
  shadowedValNames : Std.HashSet String := {}
  exactMode : Bool := false
  strictSubsumption : Bool := false

/-- Structural equality on normalized `QualType`s (treating `structTag p` == `named p`). -/
public def canonQualEq (a b : QualType) : Bool :=
  constQualEq {} a b

/-- Structural equality on canonical template arguments. -/
def canonArgEq : CanonTemplateArg → CanonTemplateArg → Bool
  | .typeArg t1, .typeArg t2 => canonQualEq t1 t2
  | .valArg ty1 v1, .valArg ty2 v2 => canonQualEq ty1 ty2 && v1 == v2
  | .skolemVal ty1 id1, .skolemVal ty2 id2 => canonQualEq ty1 ty2 && id1 == id2
  | _, _ => false

/-- Structural equality on canonical template argument lists. -/
public def canonArgsEq (as bs : List CanonTemplateArg) : Bool :=
  as.length == bs.length && (as.zip bs).all fun (a, b) => canonArgEq a b

private def dctxResolveAlias (dctx : DeduceCtx) (qt : QualType) : QualType :=
  match dctx.constScope? with
  | some sc =>
    let r1 := (sc.resolveType none qt).toOption.getD qt
    sc.resolveAliasAt none r1
  | none => resolveConstAlias dctx.constEnv qt

private def dctxLookupEnumBase (dctx : DeduceCtx) (p : List String)
    (isG : Bool := false) : Option QualType :=
  match dctx.constScope? with
  | some sc => sc.lookupEnumBaseAt none p isG
  | none => lookupConstEnumBase? dctx.constEnv p

private def dctxIsScopedEnum (dctx : DeduceCtx) (p : List String)
    (isG : Bool := false) : Bool :=
  match dctx.constScope? with
  | some sc => sc.isScopedEnumAt none p isG
  | none =>
    let j := String.intercalate "::" p
    let m := manglePath p
    dctx.constEnv.scopedEnums.contains j || dctx.constEnv.scopedEnums.contains m ||
      (match p with | [s] => dctx.constEnv.scopedEnums.contains s | _ => false)

private def dctxNormConst (dctx : DeduceCtx) (qt : QualType) (v : Int) : Int :=
  normalizeConstForTyCore (dctxResolveAlias dctx) (fun p => dctxLookupEnumBase dctx p false) qt v
    (some fun p g => dctxLookupEnumBase dctx p g)

private def dctxCheckNttpRange (dctx : DeduceCtx) (qt : QualType) (v : Int) : Except String Int :=
  checkNttpRangeCore (dctxResolveAlias dctx) (fun p => dctxLookupEnumBase dctx p false) qt v
    (some fun p g => dctxLookupEnumBase dctx p g)

private def dctxEnumId (dctx : DeduceCtx) (qt : QualType) : Option (String × Bool) :=
  let rqt := dctxResolveAlias dctx qt
  match rqt.ty with
  | .enumTag p g => some (manglePath p, dctxIsScopedEnum dctx p g)
  | .named p g =>
    if (dctxLookupEnumBase dctx p g).isSome then
      some (manglePath p, dctxIsScopedEnum dctx p g)
    else none
  | _ => none

private def dctxExprEnumId (dctx : DeduceCtx) (e : CppExpr) : Option (String × Bool) :=
  match dctx.constScope? with
  | some sc => inferConstExprEnumTag? sc [] none {} 32 e
  | none => inferConstExprEnumTag? dctx.constEnv.toScope [] none {} 32 e

private def dctxEvalConst (dctx : DeduceCtx) (e : CppExpr) : Except String Int :=
  match dctx.constScope? with
  | some sc => evalConstIntWithScope sc [] {} 1024 e
  | none => evalConstInt dctx.constEnv {} 1024 e

private def isArithScalarWith (resolveAlias : QualType → QualType) (qt : QualType) : Bool :=
  match (resolveAlias qt).ty with
  | .bool | .int _ _ | .f64 => true
  | _ => false

private def isUnscopedEnumWith (resolveAlias : QualType → QualType)
    (lookupEnumBase : List String → Option QualType)
    (isScopedEnum : List String → Bool) (qt : QualType) : Bool :=
  match (resolveAlias qt).ty with
  | .enumTag p _ => !isScopedEnum p
  | .named p _ => (lookupEnumBase p).isSome && !isScopedEnum p
  | _ => false

/-- ISO C++ implicit scalar conversion: arithmetic or unscoped enum → arithmetic (never into
any enum, and never out of a scoped `enum class`). -/
private def canImplicitScalarConv (resolveAlias : QualType → QualType)
    (lookupEnumBase : List String → Option QualType)
    (isScopedEnum : List String → Bool) (fromTy toTy : QualType) : Bool :=
  isArithScalarWith resolveAlias toTy &&
  (isArithScalarWith resolveAlias fromTy ||
    isUnscopedEnumWith resolveAlias lookupEnumBase isScopedEnum fromTy)

private def isDirectTParam (dctx : DeduceCtx) (qt : QualType) : Bool :=
  match qt.ty with
  | .named [nm] false => dctx.tparamNames.contains nm
  | _ => false

private def bindTypeParam (binds : DeduceBindings) (nm : String) (ty : QualType) :
    Except String DeduceBindings := do
  if let some prev := binds.typeBinds.get? nm then
    if !canonQualEq prev ty then
      throw (s!"conflicting deduction for template type parameter '{nm}': " ++
        s!"'{ppCanonQualType prev}' vs '{ppCanonQualType ty}'")
    pure binds
  else
    pure { binds with typeBinds := binds.typeBinds.insert nm ty }

private def bindValParam (dctx : DeduceCtx) (binds : DeduceBindings) (nm : String) (v : Int)
    (argTy? : Option QualType := none) : Except String DeduceBindings := do
  let some nty := dctx.nttpTypes.get? nm
    | return binds
  if binds.skolemValBinds.contains nm then
    throw s!"conflicting deduction for non-type template parameter '{nm}' (concrete vs skolem)"
  checkNttpEnumCompat (dctxEnumId dctx nty) (argTy?.bind (dctxEnumId dctx))
  let nv ← dctxCheckNttpRange dctx nty v
  if let some (_, prev) := binds.valBinds.get? nm then
    if prev != nv then
      throw (s!"conflicting deduction for non-type template parameter '{nm}': " ++
        s!"{prev} vs {nv}")
    pure binds
  else
    pure { binds with valBinds := binds.valBinds.insert nm (nty, nv) }

private def bindSkolemValParam (dctx : DeduceCtx) (binds : DeduceBindings) (nm : String)
    (skTy : QualType) (skId : Nat) : Except String DeduceBindings := do
  let some _ := dctx.nttpTypes.get? nm
    | return binds
  if binds.valBinds.contains nm then
    throw s!"conflicting deduction for non-type template parameter '{nm}' (skolem vs concrete)"
  if let some (_, prevId) := binds.skolemValBinds.get? nm then
    if prevId != skId then
      throw s!"conflicting deduction for non-type template parameter '{nm}' (distinct skolems)"
    pure binds
  else
    pure { binds with skolemValBinds := binds.skolemValBinds.insert nm (skTy, skId) }

private def checkConcreteCompat (dctx : DeduceCtx) (pNorm aNorm : QualType)
    (allowConv : Bool) : Except String Unit := do
  let pr := dctxResolveAlias dctx pNorm
  let ar := dctxResolveAlias dctx aNorm
  if dctx.exactMode then
    if !canonQualEq pr ar then
      throw (s!"type mismatch in specialization: expected '{ppCanonQualType pr}', " ++
        s!"got '{ppCanonQualType ar}'")
    return ()
  let prNoC := if pr.isAnyRef then pr else { pr with isConst := false }
  let arNoC := if ar.isAnyRef then ar else { ar with isConst := false }
  if dctx.strictSubsumption then
    if !canonQualEq pr ar then
      throw (s!"type mismatch in partial ordering: '{ppCanonQualType pr}' " ++
        s!"vs '{ppCanonQualType ar}'")
    return ()
  if canonQualEq prNoC arNoC then
    return ()
  if allowConv &&
      canImplicitScalarConv (dctxResolveAlias dctx) (fun p => dctxLookupEnumBase dctx p false)
        (fun p => dctxIsScopedEnum dctx p false) arNoC prNoC then
    return ()
  if dctx.isDerivedFrom arNoC prNoC then
    return ()
  throw (s!"type mismatch in template deduction: expected '{ppCanonQualType pr}', " ++
    s!"got '{ppCanonQualType ar}'")

private def lookupInstOrigin? (dctx : DeduceCtx) (path : List String) : Option InstOriginInfo :=
  (dctx.instOrigin.get? (manglePath path)).orElse fun () =>
    path.getLast?.bind dctx.instOrigin.get?

private def stripConstIf (strip : Bool) (qt : QualType) : QualType :=
  if strip && !qt.isAnyRef then { qt with isConst := false } else qt

mutual
  private partial def collectMentionedPacksQual (dctx : DeduceCtx) (qt : QualType) : List String :=
    match qt.ty with
    | .ptr e | .ref e | .rvalRef e | .array e _ | .optional e | .span e
    | .uniquePtr e | .boringArray e | .inplaceVector e _ => collectMentionedPacksQual dctx e
    | .arrayExpr e lenE => collectMentionedPacksQual dctx e ++ collectMentionedPacksExpr dctx lenE
    | .inplaceVectorExpr e capE =>
      collectMentionedPacksQual dctx e ++ collectMentionedPacksExpr dctx capE
    | .expected o er => collectMentionedPacksQual dctx o ++ collectMentionedPacksQual dctx er
    | .tuple ts => ts.foldl (fun acc t => acc ++ collectMentionedPacksQual dctx t) []
    | .fnPtr ret ps =>
      ps.foldl (fun acc t => acc ++ collectMentionedPacksQual dctx t)
        (collectMentionedPacksQual dctx ret)
    | .named [nm] false | .structTag [nm] false =>
      if dctx.typePackNames.contains nm then [nm] else []
    | .templateApp _ _ args _ =>
      args.foldl (fun acc a =>
        match a with
        | .typeArg t | .packExpandType t => acc ++ collectMentionedPacksQual dctx t
        | .exprArg e | .packExpandExpr e => acc ++ collectMentionedPacksExpr dctx e) []
    | _ => []

  private partial def collectMentionedPacksTArg (dctx : DeduceCtx) :
      TemplateArg → List String
    | .typeArg t | .packExpandType t => collectMentionedPacksQual dctx t
    | .exprArg e | .packExpandExpr e => collectMentionedPacksExpr dctx e

  private partial def collectMentionedPacksExpr (dctx : DeduceCtx) (e : CppExpr) : List String :=
    match e with
    | .var nm => if dctx.nttpPackTypes.contains nm then [nm] else []
    | .qualVar (head :: _ :: _) false =>
      if dctx.typePackNames.contains head then [head] else []
    | .sizeofTy ty | .alignofTy ty | .offsetof ty _ => collectMentionedPacksQual dctx ty
    | .sizeofExpr s | .unary _ s | .field s _ | .arrow s _ | .stdMove s =>
      collectMentionedPacksExpr dctx s
    | .cast ty s | .staticCast ty s | .reinterpretCast ty s =>
      collectMentionedPacksQual dctx ty ++ collectMentionedPacksExpr dctx s
    | .binary _ l r | .index l r =>
      collectMentionedPacksExpr dctx l ++ collectMentionedPacksExpr dctx r
    | .ternary c t f =>
      collectMentionedPacksExpr dctx c ++ collectMentionedPacksExpr dctx t ++
        collectMentionedPacksExpr dctx f
    | .call path isG args =>
      let headPs := match isG, path with
        | false, head :: _ =>
          if dctx.typePackNames.contains head || dctx.nttpPackTypes.contains head then [head]
          else []
        | _, _ => []
      args.foldl (fun acc a => acc ++ collectMentionedPacksExpr dctx a) headPs
    | .templateCall _ _ targs _ args =>
      let p1 := targs.foldl (fun acc a => acc ++ collectMentionedPacksTArg dctx a) []
      args.foldl (fun acc a => acc ++ collectMentionedPacksExpr dctx a) p1
    | .templateQualVar _ _ targs _ =>
      targs.foldl (fun acc a => acc ++ collectMentionedPacksTArg dctx a) []
    | .packExpand s => collectMentionedPacksExpr dctx s
    | .foldExpr _ _ l r? =>
      collectMentionedPacksExpr dctx l ++
        (match r? with | some r => collectMentionedPacksExpr dctx r | none => [])
    | _ => []
end

private def promotePacksToSingle (dctx : DeduceCtx) (packs : List String) : DeduceCtx :=
  packs.foldl (fun acc pnm =>
    if acc.typePackNames.contains pnm then
      { acc with tparamNames := acc.tparamNames.insert pnm }
    else if let some nty := acc.nttpPackTypes.get? pnm then
      { acc with nttpTypes := acc.nttpTypes.insert pnm nty }
    else acc) dctx

private def mergeSinglePackStep (dctx : DeduceCtx) (packs : List String)
    (outerBinds stepBinds : DeduceBindings) : Except String DeduceBindings := do
  let mut cur : DeduceBindings := {
    outerBinds with
    typeBinds := stepBinds.typeBinds
    valBinds := stepBinds.valBinds
    skolemValBinds := stepBinds.skolemValBinds
  }
  for pnm in packs do
    if dctx.typePackNames.contains pnm then
      let some elemTy := stepBinds.typeBinds.get? pnm
        | throw s!"could not deduce element for template type parameter pack '{pnm}'"
      let prev := cur.typePackBinds.getD pnm []
      cur := {
        cur with
        typeBinds := cur.typeBinds.erase pnm
        typePackBinds := cur.typePackBinds.insert pnm (prev ++ [elemTy])
      }
    else if let some nty := dctx.nttpPackTypes.get? pnm then
      if let some (skTy, skId) := stepBinds.skolemValBinds.get? pnm then
        let prev := cur.skolemPackBinds.getD pnm
          ((cur.valPackBinds.getD pnm (nty, [])).2.map (.valArg nty))
        cur := {
          cur with
          skolemValBinds := cur.skolemValBinds.erase pnm
          valPackBinds := cur.valPackBinds.erase pnm
          skolemPackBinds := cur.skolemPackBinds.insert pnm (prev ++ [.skolemVal skTy skId])
        }
      else if let some (_, elemV) := stepBinds.valBinds.get? pnm then
        if let some prevSk := cur.skolemPackBinds.get? pnm then
          cur := {
            cur with
            valBinds := cur.valBinds.erase pnm
            skolemPackBinds := cur.skolemPackBinds.insert pnm (prevSk ++ [.valArg nty elemV])
          }
        else
          let prev := (cur.valPackBinds.getD pnm (nty, [])).2
          cur := {
            cur with
            valBinds := cur.valBinds.erase pnm
            valPackBinds := cur.valPackBinds.insert pnm (nty, prev ++ [elemV])
          }
      else
        throw s!"could not deduce element for non-type parameter pack '{pnm}'"
  pure cur

private def ensureEmptyPackBinds (dctx : DeduceCtx) (packs : List String)
    (binds : DeduceBindings) : DeduceBindings :=
  packs.foldl (fun acc pnm =>
    if dctx.typePackNames.contains pnm && !acc.typePackBinds.contains pnm then
      { acc with typePackBinds := acc.typePackBinds.insert pnm [] }
    else if let some nty := dctx.nttpPackTypes.get? pnm then
      if !acc.valPackBinds.contains pnm && !acc.skolemPackBinds.contains pnm then
        { acc with valPackBinds := acc.valPackBinds.insert pnm (nty, []) }
      else acc
    else acc) binds

private def mergeCheckedPackBinds (dctx : DeduceCtx) (packs : List String)
    (prevBinds newBinds : DeduceBindings) : Except String DeduceBindings := do
  let mut out : DeduceBindings := {
    newBinds with
    typePackBinds := prevBinds.typePackBinds
    valPackBinds := prevBinds.valPackBinds
    skolemPackBinds := prevBinds.skolemPackBinds
  }
  for pnm in packs do
    if dctx.typePackNames.contains pnm then
      let newTs := newBinds.typePackBinds.getD pnm []
      if let some oldTs := prevBinds.typePackBinds.get? pnm then
        if oldTs.length != newTs.length ||
            !(oldTs.zip newTs).all (fun (a, b) => canonQualEq a b) then
          throw s!"conflicting deduction for template type parameter pack '{pnm}'"
      else
        out := { out with typePackBinds := out.typePackBinds.insert pnm newTs }
    else if let some nty := dctx.nttpPackTypes.get? pnm then
      if let some newSk := newBinds.skolemPackBinds.get? pnm then
        if prevBinds.valPackBinds.contains pnm then
          throw s!"conflicting deduction for non-type parameter pack '{pnm}' (skolem vs concrete)"
        if let some oldSk := prevBinds.skolemPackBinds.get? pnm then
          if !canonArgsEq oldSk newSk then
            throw s!"conflicting deduction for non-type parameter pack '{pnm}' (distinct skolems)"
        else
          out := { out with skolemPackBinds := out.skolemPackBinds.insert pnm newSk }
      else
        let newVs := (newBinds.valPackBinds.getD pnm (nty, [])).2
        if prevBinds.skolemPackBinds.contains pnm then
          throw s!"conflicting deduction for non-type parameter pack '{pnm}' (concrete vs skolem)"
        if let some (_, oldVs) := prevBinds.valPackBinds.get? pnm then
          if oldVs != newVs then
            throw s!"conflicting deduction for non-type parameter pack '{pnm}'"
        else
          out := { out with valPackBinds := out.valPackBinds.insert pnm (nty, newVs) }
  pure out

private def unifyDimExprWithConcrete (dctx : DeduceCtx) (binds : DeduceBindings)
    (dimE : CppExpr) (an : Nat) (label : String) : Except String DeduceBindings := do
  match dimE with
  | .var nNm =>
    if !dctx.shadowedValNames.contains nNm && dctx.nttpTypes.contains nNm then
      return ← bindValParam dctx binds nNm (Int.ofNat an)
  | _ => pure ()
  let valMap' := dctx.shadowedValNames.fold (fun m nm => m.erase nm) binds.valBinds
  let subEnv : SubstEnv := {
    typeMap := binds.typeBinds, valMap := valMap', constEnv := dctx.constEnv
  }
  match substExpr subEnv dimE >>= dctxEvalConst dctx with
  | .ok v =>
    if v != Int.ofNat an then
      throw s!"{label} mismatch in template deduction ({v} vs {an})"
    pure binds
  | .error _ =>
    if dctx.exactMode || dctx.strictSubsumption then
      throw s!"cannot match dependent {label} expression against concrete {an}"
    pure binds

private def unifyDimExprWithExpr (dctx : DeduceCtx) (binds : DeduceBindings)
    (pDimE aDimE : CppExpr) (label : String) : Except String DeduceBindings := do
  match aDimE with
  | .var skNm =>
    if let some (skTy, skId) := dctx.skolemDimInfo.get? skNm then
      match pDimE with
      | .var nNm =>
        if dctx.nttpTypes.contains nNm then
          return ← bindSkolemValParam dctx binds nNm skTy skId
      | _ => pure ()
      throw s!"concrete {label} does not match skolemized parameter"
  | _ => pure ()
  if pDimE == aDimE then pure binds
  else throw s!"{label} mismatch in template deduction"

private def isFwdRefPattern (dctx : DeduceCtx) (pIn : QualType) : Option String :=
  if pIn.isConst then none
  else match pIn.ty with
    | .named [nm] false => if dctx.tparamNames.contains nm then some nm else none
    | _ => none

private def stripTailFromPath (ap : List String) (tail : List String) : Option (List String) :=
  if tail.isEmpty then some ap
  else if ap.length > tail.length && ap.drop (ap.length - tail.length) == tail then
    some (ap.take (ap.length - tail.length))
  else match ap with
    | [flat] =>
      let sfx := "__" ++ manglePath tail
      if flat.endsWith sfx && flat.length > sfx.length then
        some [(flat.dropEnd sfx.length).toString]
      else none
    | _ => none

mutual
  /-- Structurally unify template parameter type `paramTy` against concrete argument `argTy`. -/
  partial def unifyQualType (dctx : DeduceCtx) (binds : DeduceBindings)
      (paramTy argTy : QualType) (topLevel : Bool := false)
      (argIsLVal : Bool := true) (allowConv : Bool := false) : Except String DeduceBindings := do
    -- Expand alias template applications before reference/cv checks
    if let .templateApp tpath isG ptargs tail := paramTy.ty then
      if let some expanded ← dctx.expandAliasApp tpath isG ptargs tail then
        return ← unifyQualType dctx binds (composeQual paramTy.isConst expanded) argTy
          topLevel argIsLVal allowConv
    -- Handle outer references on `paramTy`
    if dctx.exactMode then
      match paramTy.ty, argTy.ty with
      | .ref pIn, .ref aIn => return ← unifyQualType dctx binds pIn aIn false argIsLVal false
      | .ref _, _ =>
        throw s!"expected lvalue reference matching '{ppCanonQualType paramTy}'"
      | .rvalRef pIn, .rvalRef aIn => return ← unifyQualType dctx binds pIn aIn false false false
      | .rvalRef _, _ =>
        throw s!"expected rvalue reference matching '{ppCanonQualType paramTy}'"
      | _, _ => pure ()
    else
      match paramTy.ty with
      | .ref pIn =>
        if dctx.strictSubsumption then
          match argTy.ty with
          | .ref aIn =>
            if !pIn.isConst && aIn.isConst then
              throw s!"cannot bind non-const reference '{ppCanonQualType paramTy}' to const"
            if pIn.isConst && !aIn.isConst then
              throw s!"'const T&' does not subsume non-const 'T&' in partial ordering"
            return ← unifyQualType dctx binds (stripConstIf pIn.isConst pIn)
              (stripConstIf pIn.isConst aIn) false true false
          | .rvalRef _ =>
            throw s!"lvalue reference '{ppCanonQualType paramTy}' requires lvalue reference"
          | _ =>
            -- ISO C++17 `[temp.deduct.partial]/5`: strip ref when P is ref and A is non-ref.
            return ← unifyQualType dctx binds { pIn with isConst := false }
              { argTy with isConst := false } false true false
        else
          let aIn := argTy.stripRef
          if !pIn.isConst then
            if !argIsLVal || argTy.isRValRef then
              throw s!"cannot bind non-const reference '{ppCanonQualType paramTy}' to rvalue"
            if aIn.isConst then
              throw s!"cannot bind non-const reference '{ppCanonQualType paramTy}' to const"
          return ← unifyQualType dctx binds (stripConstIf pIn.isConst pIn)
            (stripConstIf pIn.isConst aIn) false argIsLVal (topLevel && pIn.isConst)
      | .rvalRef pIn =>
        if dctx.strictSubsumption then
          match argTy.ty with
          | .rvalRef aIn =>
            if !pIn.isConst && aIn.isConst then
              throw s!"cannot bind non-const rvalue ref '{ppCanonQualType paramTy}' to const"
            if pIn.isConst && !aIn.isConst then
              throw s!"'const T&&' does not subsume non-const 'T&&' in partial ordering"
            return ← unifyQualType dctx binds (stripConstIf pIn.isConst pIn)
              (stripConstIf pIn.isConst aIn) false false false
          | .ref _ =>
            if let some fwdNm := isFwdRefPattern dctx pIn then
              return ← bindTypeParam binds fwdNm argTy
            throw s!"rvalue reference '{ppCanonQualType paramTy}' cannot bind to lvalue"
          | _ =>
            -- ISO C++17 `[temp.deduct.partial]/5`: strip ref when P is ref and A is non-ref.
            return ← unifyQualType dctx binds { pIn with isConst := false }
              { argTy with isConst := false } false false false
        else
          if argTy.isRef then
            if let some fwdNm := isFwdRefPattern dctx pIn then
              return ← bindTypeParam binds fwdNm argTy
            throw s!"cannot bind rvalue reference '{ppCanonQualType paramTy}' to lvalue"
          if argIsLVal && !argTy.isRValRef then
            if let some fwdNm := isFwdRefPattern dctx pIn then
              return ← bindTypeParam binds fwdNm (QualType.plain (.ref argTy.stripRef))
          let aIn := argTy.stripRef
          if !pIn.isConst && aIn.isConst then
            throw s!"cannot bind non-const rvalue ref '{ppCanonQualType paramTy}' to const"
          return ← unifyQualType dctx binds (stripConstIf pIn.isConst pIn)
            (stripConstIf pIn.isConst aIn) false false topLevel
      | _ => pure ()
    -- Decay array-to-pointer and strip top-level cv-qualifiers for by-value function params
    let effAllowConv := allowConv || (!dctx.exactMode && !dctx.strictSubsumption && topLevel)
    let aNorm :=
      if !dctx.exactMode && topLevel then
        let aVal := argTy.stripRef
        match aVal.ty with
        | .array elem _ => QualType.plain (.ptr elem)
        | _ => { aVal with isConst := false }
      else argTy
    let pNorm := if !dctx.exactMode && topLevel then { paramTy with isConst := false } else paramTy
    -- Direct type parameter binding `T` or `const T`
    match pNorm.ty with
    | .named [nm] false =>
      if dctx.tparamNames.contains nm then
        if dctx.exactMode then
          if pNorm.isConst && !aNorm.isConst then
            throw s!"const mismatch while matching 'const {nm}' against '{ppCanonQualType aNorm}'"
          let deduced := stripConstIf pNorm.isConst aNorm
          return ← bindTypeParam binds nm deduced
        else
          let deduced := stripConstIf pNorm.isConst aNorm
          return ← bindTypeParam binds nm deduced
      checkConcreteCompat dctx pNorm aNorm effAllowConv
      return binds
    | .named (head :: rest) false =>
      if !rest.isEmpty && dctx.tparamNames.contains head then
        if dctx.exactMode then
          let some boundTy := binds.typeBinds.get? head
            | throw s!"non-deducible dependent member type '{ppCanonQualType pNorm}'"
          let fullPath := match boundTy.ty with
            | .structTag p g | .named p g | .unionTag p g | .enumTag p g => (p ++ rest, g)
            | _ => ([head] ++ rest, false)
          let pr := dctxResolveAlias dctx
            { ty := .named fullPath.1 fullPath.2, isConst := pNorm.isConst }
          let ar := dctxResolveAlias dctx aNorm
          if !canonQualEq pr ar then
            throw (s!"type mismatch in specialization: '{ppCanonQualType pr}' " ++
              s!"vs '{ppCanonQualType ar}'")
        return binds
      checkConcreteCompat dctx pNorm aNorm effAllowConv
      return binds
    | _ => pure ()
    if dctx.exactMode && !pNorm.isAnyRef && pNorm.isConst != aNorm.isConst then
      throw (s!"const mismatch in specialization: expected '{ppCanonQualType pNorm}', " ++
        s!"got '{ppCanonQualType aNorm}'")
    match pNorm.ty with
    | .ptr pIn =>
      match aNorm.ty with
      | .nullptrTy =>
        if dctx.exactMode || dctx.strictSubsumption then
          throw (s!"cannot deduce pointer parameter '{ppCanonQualType pNorm}' " ++
            s!"from '{ppCanonQualType aNorm}'")
        pure binds
      | .ptr aIn =>
        if dctx.exactMode then
          unifyQualType dctx binds pIn aIn false
        else
          if dctx.strictSubsumption && pIn.isConst && !aIn.isConst then
            throw (s!"'const T *' ({ppCanonQualType pNorm}) does not subsume " ++
              s!"'{ppCanonQualType aNorm}' in partial ordering")
          if !pIn.isConst && aIn.isConst && !isDirectTParam dctx pIn then
            throw (s!"cannot discard const qualifier converting '{ppCanonQualType aNorm}' " ++
              s!"to '{ppCanonQualType pNorm}'")
          if !dctx.strictSubsumption && (pIn.ty == .void || dctx.isDerivedFrom aIn pIn) &&
              (pIn.isConst || !aIn.isConst) then
            pure binds
          else
            let aIn' := stripConstIf pIn.isConst aIn
            unifyQualType dctx binds (stripConstIf pIn.isConst pIn) aIn' false
      | .array aIn _ =>
        if dctx.exactMode then
          throw s!"cannot match pointer pattern '{ppCanonQualType pNorm}' against array"
        if dctx.strictSubsumption && pIn.isConst && !aIn.isConst then
          throw s!"'const T *' does not subsume non-const array in partial ordering"
        if !pIn.isConst && aIn.isConst && !isDirectTParam dctx pIn then
          throw (s!"cannot discard const qualifier converting '{ppCanonQualType aNorm}' " ++
            s!"to '{ppCanonQualType pNorm}'")
        if !dctx.strictSubsumption && (pIn.ty == .void || dctx.isDerivedFrom aIn pIn) &&
            (pIn.isConst || !aIn.isConst) then
          pure binds
        else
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
        let binds1 ← unifyDimExprWithConcrete dctx binds lenE an "array length"
        unifyQualType dctx binds1 pIn aIn false
      | .arrayExpr aIn aLenE =>
        let binds1 ← unifyDimExprWithExpr dctx binds lenE aLenE "array length"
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
        if dctx.exactMode then
          unifyQualType dctx binds pIn aIn false
        else
          if dctx.strictSubsumption && pIn.isConst && !aIn.isConst then
            throw (s!"'span<const T>' does not subsume 'span<{ppCanonQualType aIn}>' " ++
              "in partial ordering")
          if !pIn.isConst && aIn.isConst && !isDirectTParam dctx pIn then
            throw (s!"cannot discard const qualifier converting '{ppCanonQualType aNorm}' " ++
              s!"to '{ppCanonQualType pNorm}'")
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
        let binds1 ← unifyDimExprWithConcrete dctx binds capE an "InplaceVector capacity"
        unifyQualType dctx binds1 pIn aIn false
      | .inplaceVectorExpr aIn aCapE =>
        let binds1 ← unifyDimExprWithExpr dctx binds capE aCapE "InplaceVector capacity"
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
    | .fnPtr pRet pPs =>
      match aNorm.ty with
      | .fnPtr aRet aPs =>
        if pPs.length != aPs.length then
          throw "function-pointer arity mismatch in template deduction"
        let mut cur ← unifyQualType dctx binds pRet aRet false
        for (pt, aty) in pPs.zip aPs do
          cur ← unifyQualType dctx cur pt aty false
        pure cur
      | _ => throw s!"cannot deduce function-pointer parameter from '{ppCanonQualType aNorm}'"
    | .templateApp tpath isG ptargs tail =>
      let some targetCanon := dctx.resolveTmplPath tpath isG
        | if dctx.exactMode then
            throw s!"unknown template '{String.intercalate "::" tpath}' in specialization pattern"
          else return binds
      let argPath? : Option (List String) := match aNorm.ty with
        | .structTag p _ | .unionTag p _ | .named p _ | .enumTag p _ => some p
        | _ => none
      let some argPath := argPath?
        | throw (s!"cannot deduce template class '{String.intercalate "::" tpath}' " ++
            s!"from '{ppCanonQualType aNorm}'")
      let encPath ← match stripTailFromPath argPath tail with
        | some ep => pure ep
        | none =>
          throw (s!"nested member type mismatch in specialization: expected '::" ++
            s!"{String.intercalate "::" tail}', got '{ppCanonQualType aNorm}'")
      let some orig := lookupInstOrigin? dctx encPath
        | throw (s!"cannot deduce template class '{String.intercalate "::" tpath}' " ++
            s!"from non-template type '{ppCanonQualType aNorm}'")
      if orig.tmplCanonPath != targetCanon then
        throw (s!"template class mismatch in deduction: expected '{targetCanon}', " ++
          s!"got '{orig.tmplCanonPath}'")
      unifyTemplateArgList dctx binds ptargs orig.args
    | _ =>
      checkConcreteCompat dctx pNorm aNorm effAllowConv
      pure binds

  /-- Unify a template argument pattern list `patArgs` (supporting trailing `Ts...` / `Ns...`)
  against a concrete canonical argument list `targetArgs`. -/
  partial def unifyTemplateArgList (dctx : DeduceCtx) (binds : DeduceBindings)
      (patArgs : List TemplateArg) (targetArgs : List CanonTemplateArg) :
      Except String DeduceBindings := do
    let hasTrailingPack := match patArgs.getLast? with
      | some (.packExpandType _) | some (.packExpandExpr _) => true
      | _ => false
    let prefixPats := if hasTrailingPack then patArgs.dropLast else patArgs
    if hasTrailingPack then
      if targetArgs.length < prefixPats.length then
        throw s!"too few template arguments to match variadic pattern"
    else
      if dctx.exactMode then
        if targetArgs.length != prefixPats.length then
          throw (s!"template argument arity mismatch ({targetArgs.length} != " ++
            s!"{prefixPats.length})")
      else if prefixPats.length > targetArgs.length then
        throw s!"too many template arguments in pattern"
    let mut cur := binds
    let mut deferredExprs : List (CppExpr × QualType × Int) := []
    for (ptarg, carg) in prefixPats.zip targetArgs do
      match ptarg, carg with
      | .typeArg pqt, .typeArg cqt =>
        cur ← unifyQualType dctx cur pqt cqt false
      | .exprArg (.var nNm), .valArg aty v =>
        if dctx.nttpTypes.contains nNm then
          cur ← bindValParam dctx cur nNm v (some aty)
        else
          deferredExprs := deferredExprs ++ [(.var nNm, aty, v)]
      | .exprArg (.var nNm), .skolemVal skTy skId =>
        if dctx.nttpTypes.contains nNm then
          cur ← bindSkolemValParam dctx cur nNm skTy skId
        else
          throw s!"non-type template argument '{nNm}' does not match skolemized parameter"
      | .exprArg _, .skolemVal _ _ =>
        throw "concrete non-type template expression does not match skolemized parameter"
      | .exprArg e, .valArg aty v =>
        deferredExprs := deferredExprs ++ [(e, aty, v)]
      | _, _ =>
        throw "template argument kind mismatch while matching template pattern"
    if hasTrailingPack then
      let tailTargets := targetArgs.drop prefixPats.length
      match patArgs.getLast! with
      | .packExpandType tyPat =>
        let packs := dedupStrList (collectMentionedPacksQual dctx tyPat)
        if packs.isEmpty then
          throw "variadic template pattern does not reference any parameter pack"
        let stepCtx := promotePacksToSingle dctx packs
        let prevBinds := cur
        let mut freshCur : DeduceBindings := packs.foldl (fun acc pnm => {
          acc with
          typePackBinds := acc.typePackBinds.erase pnm
          valPackBinds := acc.valPackBinds.erase pnm
          skolemPackBinds := acc.skolemPackBinds.erase pnm
        }) cur
        for targ in tailTargets do
          match targ with
          | .typeArg cqt =>
            let stepBinds ← unifyQualType stepCtx freshCur tyPat cqt false
            freshCur ← mergeSinglePackStep dctx packs freshCur stepBinds
          | .valArg _ _ | .skolemVal _ _ =>
            throw "expected type argument for variadic type pattern"
        freshCur := ensureEmptyPackBinds dctx packs freshCur
        cur ← mergeCheckedPackBinds dctx packs prevBinds freshCur
      | .packExpandExpr ePat =>
        match ePat with
        | .var nNm =>
          let some nty := dctx.nttpPackTypes.get? nNm
            | throw s!"unknown non-type parameter pack '{nNm}' in specialization pattern"
          let mut vals : List Int := []
          let mut seq : List CanonTemplateArg := []
          let mut sawSkolem := false
          for targ in tailTargets do
            match targ with
            | .valArg aty v =>
              checkNttpEnumCompat (dctxEnumId dctx nty) (dctxEnumId dctx aty)
              let nv ← dctxCheckNttpRange dctx nty v
              vals := vals ++ [nv]
              seq := seq ++ [.valArg nty nv]
            | .skolemVal skTy skId =>
              sawSkolem := true
              seq := seq ++ [.skolemVal skTy skId]
            | .typeArg _ => throw s!"expected constant value for non-type pack '{nNm}'"
          if sawSkolem then
            if cur.valPackBinds.contains nNm then
              throw (s!"conflicting deduction for non-type parameter pack '{nNm}' " ++
                "(skolem vs concrete)")
            if let some prevSk := cur.skolemPackBinds.get? nNm then
              if !canonArgsEq prevSk seq then
                throw (s!"conflicting deduction for non-type parameter pack '{nNm}' " ++
                  "(distinct skolems)")
            else
              cur := { cur with skolemPackBinds := cur.skolemPackBinds.insert nNm seq }
          else
            if cur.skolemPackBinds.contains nNm then
              throw (s!"conflicting deduction for non-type parameter pack '{nNm}' " ++
                "(concrete vs skolem)")
            if let some (_, prevVs) := cur.valPackBinds.get? nNm then
              if prevVs != vals then
                throw s!"conflicting deduction for non-type parameter pack '{nNm}'"
            else
              cur := { cur with valPackBinds := cur.valPackBinds.insert nNm (nty, vals) }
        | _ =>
          throw "non-deducible expression pack expansion in specialization pattern"
      | _ => pure ()
    -- Pass 2: verify concrete or dependent NTTP expressions (e.g. `0`, `N + 1`)
    if !deferredExprs.isEmpty then
      let subEnv : SubstEnv := {
        typeMap := cur.typeBinds, valMap := cur.valBinds, constEnv := dctx.constEnv
      }
      for (e, aty, av) in deferredExprs do
        let eSub ← substExpr subEnv e
        let ev ← dctxEvalConst dctx eSub
        checkNttpEnumCompat (dctxEnumId dctx aty) (dctxExprEnumId dctx eSub)
        let nv ← dctxCheckNttpRange dctx aty ev
        if nv != av then
          throw s!"non-type template argument mismatch ({nv} != {av})"
    pure cur
end

/-- Build a `DeduceCtx` for a template parameter list `tparams`. -/
public def mkDeduceCtx (tparams : List TemplateParam) (instOrigin
    : Std.HashMap String InstOriginInfo)
    (resolveTmplPath : List String → Bool → Option String) (constEnv : ConstEvalEnv)
    (exactMode : Bool := false) (strictSubsumption : Bool := false)
    (expandAliasApp : List String → Bool → List TemplateArg → List String →
      Except String (Option QualType) := fun _ _ _ _ => pure none)
    (constScope? : Option ConstEvalScope := none)
    (isDerivedFrom : QualType → QualType → Bool := fun _ _ => false)
    (skolemDimInfo : Std.HashMap String (QualType × Nat) := {}) : DeduceCtx := Id.run do
  let mut tnames : Std.HashSet String := {}
  let mut nttps : Std.HashMap String QualType := {}
  let mut tpacks : Std.HashSet String := {}
  let mut npacks : Std.HashMap String QualType := {}
  for tp in tparams do
    match tp with
    | .typeParam nm _ => tnames := tnames.insert nm
    | .nonTypeParam ty nm _ => nttps := nttps.insert nm ty
    | .typePackParam nm => tpacks := tpacks.insert nm
    | .nonTypePackParam ty nm => npacks := npacks.insert nm ty
  return {
    tparamNames := tnames, nttpTypes := nttps
    typePackNames := tpacks, nttpPackTypes := npacks
    instOrigin, skolemDimInfo, resolveTmplPath, expandAliasApp, constEnv, constScope?
    isDerivedFrom, exactMode, strictSubsumption
  }

private def hasPackTemplateParam (tparams : List TemplateParam) : Bool :=
  tparams.any fun
    | .typePackParam _ | .nonTypePackParam _ _ => true
    | _ => false

/-- Seed `DeduceBindings` with explicit prefix `explicitArgs` and unify all call arguments
against `fnParams` (supporting trailing variadic function parameter packs `Ts... args`). -/
public def deduceFnTemplateBindings (dctx : DeduceCtx) (tparams : List TemplateParam)
    (explicitArgs : List CanonTemplateArg) (fnParams : List ParamDecl)
    (argTys : List (Option QualType))
    (argIsLVals : List Bool := []) : Except String DeduceBindings := do
  -- Split `fnParams` into fixed prefix + optional trailing pack param
  let hasFnPack := match fnParams.getLast? with
    | some p => p.isPack
    | none => false
  let fixedParams := if hasFnPack then fnParams.dropLast else fnParams
  if fixedParams.any (·.isPack) then
    throw "function parameter pack must be the last parameter in C++0"
  if hasFnPack then
    if argTys.length < fixedParams.length then
      for p in fixedParams.drop argTys.length do
        if p.defaultVal.isNone then
          throw s!"too few function call arguments ({argTys.length} < {fixedParams.length})"
  else
    if argTys.length > fnParams.length then
      throw s!"too many function call arguments ({argTys.length} > {fnParams.length})"
    for p in fnParams.drop argTys.length do
      if p.defaultVal.isNone then
        throw s!"too few function call arguments ({argTys.length} < {fnParams.length})"
  -- Bind explicit prefix args (handling optional trailing template parameter pack)
  let mut binds : DeduceBindings := {}
  let mut remExplicit := explicitArgs
  for tp in tparams do
    match tp with
    | .typeParam nm _ =>
      if let earg :: rest := remExplicit then
        remExplicit := rest
        match earg with
        | .typeArg ty => binds ← bindTypeParam binds nm ty
        | .valArg _ _ | .skolemVal _ _ =>
          throw s!"template parameter '{nm}' expects a type argument, got a value"
    | .nonTypeParam _ nm _ =>
      if let earg :: rest := remExplicit then
        remExplicit := rest
        match earg with
        | .valArg aty v => binds ← bindValParam dctx binds nm v (some aty)
        | .skolemVal skTy skId => binds ← bindSkolemValParam dctx binds nm skTy skId
        | .typeArg _ =>
          throw s!"non-type template parameter '{nm}' expects a constant expression, got a type"
    | .typePackParam nm =>
      let mut ts : List QualType := []
      for earg in remExplicit do
        match earg with
        | .typeArg ty => ts := ts ++ [ty]
        | .valArg _ _ | .skolemVal _ _ =>
          throw s!"type parameter pack '{nm}' expects type arguments"
      remExplicit := []
      if !ts.isEmpty then
        binds := { binds with typePackBinds := binds.typePackBinds.insert nm ts }
    | .nonTypePackParam nty nm =>
      let mut vs : List Int := []
      let mut seq : List CanonTemplateArg := []
      let mut sawSkolem := false
      for earg in remExplicit do
        match earg with
        | .valArg _ v =>
          let nv := dctxNormConst dctx nty v
          vs := vs ++ [nv]
          seq := seq ++ [.valArg nty nv]
        | .skolemVal skTy skId =>
          sawSkolem := true
          seq := seq ++ [.skolemVal skTy skId]
        | .typeArg _ => throw s!"non-type parameter pack '{nm}' expects constant values"
      remExplicit := []
      if sawSkolem then
        binds := { binds with skolemPackBinds := binds.skolemPackBinds.insert nm seq }
      else if !vs.isEmpty then
        binds := { binds with valPackBinds := binds.valPackBinds.insert nm (nty, vs) }
  if !remExplicit.isEmpty then
    throw s!"too many explicit template arguments ({explicitArgs.length} > {tparams.length})"
  -- Unify fixed prefix parameters (tracking earlier parameter names that shadow NTTPs)
  let mut dctxCur := dctx
  for i in [:fixedParams.length] do
    if let some (some aty) := argTys[i]? then
      let isLv := argIsLVals[i]?.getD true
      binds ← unifyQualType dctxCur binds fixedParams[i]!.ty aty true isLv
    if let some pnm := fixedParams[i]!.name then
      dctxCur := { dctxCur with shadowedValNames := dctxCur.shadowedValNames.insert pnm }
  -- Unify trailing function parameter pack against remaining call arguments
  if hasFnPack then
    let pPack := fnParams.getLast!
    let tailArgTys := argTys.drop fixedParams.length
    let tailLVals := argIsLVals.drop fixedParams.length
    let packs := dedupStrList (collectMentionedPacksQual dctx pPack.ty)
    if packs.isEmpty then
      throw "function parameter pack does not reference any template parameter pack"
    let explicitLen : Nat :=
      (packs.findSome? fun pnm =>
        (binds.typePackBinds.get? pnm).map (·.length) |>.orElse fun () =>
          (binds.valPackBinds.get? pnm).map (·.2.length)).getD 0
    let stepCtx := promotePacksToSingle dctx packs
    for i in [:tailArgTys.length] do
      if i >= explicitLen then
        if let some aty := tailArgTys[i]! then
          let isLv := tailLVals[i]?.getD true
          let stepBinds ← unifyQualType stepCtx binds pPack.ty aty true isLv
          binds ← mergeSinglePackStep dctx packs binds stepBinds
        else
          throw "could not infer argument type for variadic function parameter pack"
    binds := ensureEmptyPackBinds dctx packs binds
  pure binds

/-- Per-argument conversion rank under ISO C++17 `[over.ics.rank]` (Audit R93 `P2-12`).
`conv`: `0` = exact match (including reference binding to same type),
`1` = non-reference qualification adjustment (`T*` → `const T*`, `span<T>` → `span<const T>`,
array-to-pointer decay), `2` = numeric / `nullptr` / `void*` / derived-to-base conversion.
`refQual`: `0` = non-reference parameter, `1` = reference binding without added const / rvalue ref,
`2` = reference binding adding const or binding lvalue const-ref to rvalue.
Per `[over.ics.rank]/3.2.3`, `refQual` ONLY breaks ties when BOTH candidates are reference
bindings (`a.refQual > 0 && b.refQual > 0`), so `f(T)` vs `f(const T&)` is ambiguous. -/
public structure ConvRank : Type where
  conv : Nat
  refQual : Nat := 0
  deriving BEq, Inhabited, Repr

public instance (n : Nat) : OfNat ConvRank n where
  ofNat := { conv := n, refQual := 0 }

/-- True iff single-argument conversion rank `a` is strictly better than `b`. -/
def isBetterConvRank (a b : ConvRank) : Bool :=
  a.conv < b.conv ||
  (a.conv == b.conv && a.refQual > 0 && b.refQual > 0 && a.refQual < b.refQual)

/-- True iff conversion rank vector `a` is no worse than `b` in every parameter. -/
public def isNoWorseRankList (a b : List ConvRank) : Bool :=
  a.length == b.length &&
  (a.zip b).all fun (x, y) => !isBetterConvRank y x

/-- True iff conversion rank vector `a` strictly dominates `b` under ISO C++ `[over.ics.rank]`
(no worse in any parameter and strictly better in at least one). -/
public def isBetterRankList (a b : List ConvRank) : Bool :=
  a.length == b.length &&
  (a.zip b).all (fun (x, y) => !isBetterConvRank y x) &&
  (a.zip b).any (fun (x, y) => isBetterConvRank x y)

/-- True iff every argument in rank vector `rs` is an unbeatable exact match. -/
public def rankListIsExact (rs : List ConvRank) : Bool :=
  rs.all fun r => r.conv == 0 && r.refQual <= 1

/-- Non-dominated Pareto frontier of conversion rank vectors (deduplicated). -/
public def paretoFrontierRanks (ranks : List (List ConvRank)) : List (List ConvRank) := Id.run do
  let nonDom := ranks.filter fun rA => !ranks.any fun rB => isBetterRankList rB rA
  let mut out : List (List ConvRank) := []
  for r in nonDom do
    if !out.contains r then out := out ++ [r]
  return out

/-- Rank conversion quality of a concrete or instantiated function signature against call args.
Returns `none` if any argument is incompatible or uninferable. -/
public def rankInstantiatedFnParams (resolveAlias : QualType → QualType)
    (lookupEnumBase : List String → Option QualType)
    (isDerivedFrom : QualType → QualType → Bool)
    (fnParams : List ParamDecl) (argTys : List (Option QualType))
    (argIsLVals : List Bool := [])
    (isScopedEnum : List String → Bool := fun _ => false) : Option (List ConvRank) := Id.run do
  if argTys.length > fnParams.length then return none
  for p in fnParams.drop argTys.length do
    if p.defaultVal.isNone then return none
  let mut ranks : List ConvRank := []
  for i in [:argTys.length] do
    let some p := fnParams[i]? | return none
    match argTys[i]! with
    | none => return none
    | some aTyRaw =>
      let isLv := argIsLVals[i]?.getD true
      let pTy := resolveAlias p.ty
      let aTy := resolveAlias aTyRaw
      let aVal := resolveAlias aTy.stripRef
      let aNoC := { aVal with isConst := false }
      let r? : Option ConvRank := match pTy.ty with
        | .ref pInRaw =>
          let pIn := resolveAlias pInRaw
          let pNoC := { pIn with isConst := false }
          let sameBase := canonQualEq pNoC aNoC
          let deriv := !sameBase && isDerivedFrom aNoC pNoC
          if !pIn.isConst then
            if aVal.isConst || !isLv || aTy.isRValRef then none
            else if sameBase then some { conv := 0, refQual := 1 }
            else if deriv then some { conv := 2, refQual := 1 }
            else none
          else
            if sameBase then
              if !isLv || aTy.isRValRef || !aVal.isConst then
                some { conv := 0, refQual := 2 }
              else some { conv := 0, refQual := 1 }
            else if deriv then some { conv := 2, refQual := 2 }
            else if canImplicitScalarConv resolveAlias lookupEnumBase isScopedEnum aNoC pNoC then
              some { conv := 2, refQual := 2 }
            else none
        | .rvalRef pInRaw =>
          let pIn := resolveAlias pInRaw
          let pNoC := { pIn with isConst := false }
          let sameBase := canonQualEq pNoC aNoC
          let deriv := !sameBase && isDerivedFrom aNoC pNoC
          if aTy.isRef || (isLv && !aTy.isRValRef) then none
          else if !pIn.isConst && aVal.isConst then none
          else if sameBase then
            if pIn.isConst && !aVal.isConst then some { conv := 0, refQual := 2 }
            else some { conv := 0, refQual := 1 }
          else if deriv then some { conv := 2, refQual := 1 }
          else if canImplicitScalarConv resolveAlias lookupEnumBase isScopedEnum aNoC pNoC then
            some { conv := 2, refQual := 1 }
          else none
        | .ptr pInRaw =>
          let pIn := resolveAlias pInRaw
          let pNoC := { pIn with isConst := false }
          match aVal.ty with
          | .nullptrTy => some { conv := 2 }
          | .ptr aInRaw =>
            let aIn := resolveAlias aInRaw
            let aInNoC := { aIn with isConst := false }
            if !pIn.isConst && aIn.isConst then none
            else if canonQualEq pNoC aInNoC then
              if pIn.isConst && !aIn.isConst then some { conv := 1 } else some { conv := 0 }
            else if pIn.ty == .void || isDerivedFrom aInNoC pNoC then some { conv := 2 }
            else none
          | .array aInRaw _ =>
            let aIn := resolveAlias aInRaw
            let aInNoC := { aIn with isConst := false }
            if !pIn.isConst && aIn.isConst then none
            else if canonQualEq pNoC aInNoC then some { conv := 1 }
            else if pIn.ty == .void || isDerivedFrom aInNoC pNoC then some { conv := 2 }
            else none
          | _ => none
        | .span pInRaw =>
          let pIn := resolveAlias pInRaw
          let pNoC := { pIn with isConst := false }
          match aVal.ty with
          | .span aInRaw =>
            let aIn := resolveAlias aInRaw
            let aInNoC := { aIn with isConst := false }
            if !pIn.isConst && aIn.isConst then none
            else if canonQualEq pNoC aInNoC then
              if pIn.isConst && !aIn.isConst then some { conv := 1 } else some { conv := 0 }
            else none
          | _ => none
        | _ =>
          let pNoC := { pTy with isConst := false }
          if canonQualEq pNoC aNoC then some { conv := 0 }
          else if canImplicitScalarConv resolveAlias lookupEnumBase isScopedEnum aNoC pNoC then
            some { conv := 2 }
          else none
      match r? with
      | none => return none
      | some r => ranks := ranks ++ [r]
  return some ranks

/-- Match a class template partial specialization `(specTParams, specArgs)` against concrete
canonical arguments `targetArgs`. Fails if any pattern mismatches or any param stays unbound. -/
public def matchClassPartialSpec (instOrigin : Std.HashMap String InstOriginInfo)
    (resolveTmplPath : List String → Bool → Option String) (constEnv : ConstEvalEnv)
    (specTParams : List TemplateParam) (specArgs : List TemplateArg)
    (targetArgs : List CanonTemplateArg)
    (expandAliasApp : List String → Bool → List TemplateArg → List String →
      Except String (Option QualType) := fun _ _ _ _ => pure none)
    (constScope? : Option ConstEvalScope := none)
    (skolemDimInfo : Std.HashMap String (QualType × Nat) := {}) :
    Except String DeduceBindings := do
  let dctx := mkDeduceCtx specTParams instOrigin resolveTmplPath constEnv (exactMode := true)
    (expandAliasApp := expandAliasApp) (constScope? := constScope?)
    (skolemDimInfo := skolemDimInfo)
  let binds ← unifyTemplateArgList dctx {} specArgs targetArgs
  for tp in specTParams do
    match tp with
    | .typeParam nm _ =>
      if !binds.typeBinds.contains nm then
        throw s!"could not deduce template type parameter '{nm}' in partial specialization"
    | .nonTypeParam _ nm _ =>
      if !binds.valBinds.contains nm && !binds.skolemValBinds.contains nm then
        throw s!"could not deduce non-type template parameter '{nm}' in partial specialization"
    | .typePackParam _ | .nonTypePackParam _ _ => pure ()
  pure binds

private structure SkolemState where
  instOrigin : Std.HashMap String InstOriginInfo
  skolemDimInfo : Std.HashMap String (QualType × Nat) := {}
  nextIdx : Nat := 0

private def evalSkolemExprArg (constEnv : ConstEvalEnv)
    (constScope? : Option ConstEvalScope)
    (skolemVarInfo : Std.HashMap String (QualType × Nat))
    (e : CppExpr) : StateM SkolemState CanonTemplateArg := do
  match e with
  | .var nm =>
    if let some (ty, id) := skolemVarInfo.get? nm then
      return .skolemVal ty id
  | _ => pure ()
  let evalRes := match constScope? with
    | some sc => evalConstTypedWithScope sc [] none {} 1024 e
    | none => evalConstTypedWithTypedLocals constEnv {} 1024 e
  match evalRes with
  | .ok c => pure (.valArg (qualTypeOfConstInt c) c.val)
  | .error _ =>
    let st ← get
    let skId := 100000 + st.nextIdx
    set { st with nextIdx := st.nextIdx + 1 }
    pure (.skolemVal (QualType.plain CppType.u64) skId)

private partial def skolemizeQualType (constEnv : ConstEvalEnv)
    (constScope? : Option ConstEvalScope)
    (typeSkolems : Std.HashMap String QualType)
    (skolemVarInfo : Std.HashMap String (QualType × Nat))
    (resolveTmplPath : List String → Bool → Option String)
    (expandAliasApp : List String → Bool → List TemplateArg → List String →
      Except String (Option QualType))
    (qt : QualType) : StateM SkolemState QualType := do
  let go := skolemizeQualType constEnv constScope? typeSkolems skolemVarInfo
    resolveTmplPath expandAliasApp
  match qt.ty with
    | .named [nm] false =>
      match typeSkolems.get? nm with
      | some sk => pure (composeQual qt.isConst sk)
      | none => pure qt
    | .ptr e => pure { qt with ty := .ptr (← go e) }
    | .ref e => pure (mkRefCollapsed false (← go e))
    | .rvalRef e => pure (mkRefCollapsed true (← go e))
    | .array e len? => pure { qt with ty := .array (← go e) len? }
    | .arrayExpr e lenE =>
      let e' ← go e
      match ← evalSkolemExprArg constEnv constScope? skolemVarInfo lenE with
      | .valArg _ v =>
        if v >= 0 then pure { qt with ty := .array e' (some v.toNat) }
        else pure { qt with ty := .arrayExpr e' lenE }
      | .skolemVal skTy id =>
        let skNm := s!"__skolem_dim_{id}"
        modify fun st => { st with skolemDimInfo := st.skolemDimInfo.insert skNm (skTy, id) }
        pure { qt with ty := .arrayExpr e' (.var skNm) }
      | _ => pure { qt with ty := .arrayExpr e' lenE }
    | .optional e => pure { qt with ty := .optional (← go e) }
    | .expected o er => pure { qt with ty := .expected (← go o) (← go er) }
    | .span e => pure { qt with ty := .span (← go e) }
    | .uniquePtr e => pure { qt with ty := .uniquePtr (← go e) }
    | .boringArray e => pure { qt with ty := .boringArray (← go e) }
    | .inplaceVector e c => pure { qt with ty := .inplaceVector (← go e) c }
    | .inplaceVectorExpr e capE =>
      let e' ← go e
      match ← evalSkolemExprArg constEnv constScope? skolemVarInfo capE with
      | .valArg _ v =>
        if v >= 0 then pure { qt with ty := .inplaceVector e' v.toNat }
        else pure { qt with ty := .inplaceVectorExpr e' capE }
      | .skolemVal skTy id =>
        let skNm := s!"__skolem_dim_{id}"
        modify fun st => { st with skolemDimInfo := st.skolemDimInfo.insert skNm (skTy, id) }
        pure { qt with ty := .inplaceVectorExpr e' (.var skNm) }
      | _ => pure { qt with ty := .inplaceVectorExpr e' capE }
    | .tuple ts => pure { qt with ty := .tuple (← ts.mapM go) }
    | .fnPtr ret ps => pure { qt with ty := .fnPtr (← go ret) (← ps.mapM go) }
    | .templateApp p isG targs tail =>
      if let .ok (some expanded) := expandAliasApp p isG targs tail then
        return ← go (composeQual qt.isConst expanded)
      if !tail.isEmpty then
        return qt
      let some tmplCanon := resolveTmplPath p isG | return qt
      let mut cargs : List CanonTemplateArg := []
      for ta in targs do
        match ta with
        | .typeArg t => cargs := cargs ++ [.typeArg (← go t)]
        | .exprArg e => cargs := cargs ++ [← evalSkolemExprArg constEnv constScope? skolemVarInfo e]
        | _ => pure ()
      let st ← get
      let skNm := s!"__skolem_inst_{tmplCanon}_{st.nextIdx}"
      set ({
        st with
        instOrigin := st.instOrigin.insert skNm { tmplCanonPath := tmplCanon, args := cargs }
        nextIdx := st.nextIdx + 1
      } : SkolemState)
      pure { ty := .structTag [skNm] false, isConst := qt.isConst }
    | _ => pure qt

private structure SkolemMaps where
  typeMap : Std.HashMap String QualType := {}
  exprMap : Std.HashMap String CppExpr := {}
  typePackMap : Std.HashMap String (List QualType) := {}
  exprPackMap : Std.HashMap String (List CppExpr) := {}
  varInfo : Std.HashMap String (QualType × Nat) := {}

private def buildSkolemMaps (tparams : List TemplateParam) (packArity : Nat) :
    SkolemMaps := Id.run do
  let mut tSk : Std.HashMap String QualType := {}
  let mut eSk : Std.HashMap String CppExpr := {}
  let mut tpSk : Std.HashMap String (List QualType) := {}
  let mut epSk : Std.HashMap String (List CppExpr) := {}
  let mut vInfo : Std.HashMap String (QualType × Nat) := {}
  for i in [:tparams.length] do
    match tparams[i]! with
    | .typeParam nm _ =>
      tSk := tSk.insert nm (QualType.plain (.structTag [s!"__skolem_T_{i}"] false))
    | .nonTypeParam ty nm _ =>
      let vNm := s!"__skolem_V_{i}"
      eSk := eSk.insert nm (.var vNm)
      vInfo := vInfo.insert vNm (ty, i)
    | .typePackParam nm =>
      let elems := (List.range packArity).map fun j =>
        QualType.plain (.structTag [s!"__skolem_P_{i}_{j}"] false)
      tpSk := tpSk.insert nm elems
    | .nonTypePackParam ty nm =>
      let mut es : List CppExpr := []
      for j in [:packArity] do
        let vNm := s!"__skolem_VP_{i}_{j}"
        es := es ++ [.var vNm]
        vInfo := vInfo.insert vNm (ty, 1000 + i * 16 + j)
      epSk := epSk.insert nm es
  return {
    typeMap := tSk, exprMap := eSk, typePackMap := tpSk, exprPackMap := epSk, varInfo := vInfo
  }

private def fnTemplateSubsumesAt (instOrigin : Std.HashMap String InstOriginInfo)
    (constEnv : ConstEvalEnv)
    (scopeA : DeduceScope) (tparamsA : List TemplateParam) (paramsA : List ParamDecl)
    (scopeB : DeduceScope) (tparamsB : List TemplateParam) (paramsB : List ParamDecl)
    (packArity : Nat) : Bool := Id.run do
  let sk := buildSkolemMaps tparamsB packArity
  let subEnv : SubstEnv := {
    typeMap := sk.typeMap, exprMap := sk.exprMap
    typePackMap := sk.typePackMap, exprPackMap := sk.exprPackMap
    constEnv
  }
  let expandedB : List ParamDecl ←
    match substParamList subEnv paramsB with
    | .ok (ps, _) => pure ps
    | .error _ => return false
  let skComp : StateM SkolemState (List (Option QualType)) :=
    expandedB.mapM fun p => do
      pure (some (← skolemizeQualType constEnv scopeB.constScope? sk.typeMap sk.varInfo
        scopeB.resolveTmplPath scopeB.expandAliasApp p.ty))
  let (skArgs, skSt) := skComp.run { instOrigin }
  let dctxA := mkDeduceCtx tparamsA skSt.instOrigin scopeA.resolveTmplPath constEnv
    (strictSubsumption := true) (expandAliasApp := scopeA.expandAliasApp)
    (constScope? := scopeA.constScope?) (skolemDimInfo := skSt.skolemDimInfo)
  let skLVals := expandedB.map fun p => !p.ty.isRValRef
  match deduceFnTemplateBindings dctxA tparamsA [] paramsA skArgs skLVals with
  | .ok _ => true
  | .error _ => false

/-- Check whether function template `fA` can match a skolemized instance of `fB`
(i.e. `fA` is at least as general as `fB`), testing both 0- and 2-element pack arities. -/
def fnTemplateSubsumes (instOrigin : Std.HashMap String InstOriginInfo)
    (constEnv : ConstEvalEnv)
    (scopeA : DeduceScope) (tparamsA : List TemplateParam) (paramsA : List ParamDecl)
    (scopeB : DeduceScope) (tparamsB : List TemplateParam) (paramsB : List ParamDecl) : Bool :=
  if hasPackTemplateParam tparamsB then
    fnTemplateSubsumesAt instOrigin constEnv scopeA tparamsA paramsA scopeB tparamsB paramsB 0 &&
    fnTemplateSubsumesAt instOrigin constEnv scopeA tparamsA paramsA scopeB tparamsB paramsB 2
  else
    fnTemplateSubsumesAt instOrigin constEnv scopeA tparamsA paramsA scopeB tparamsB paramsB 0

/-- True iff `fA` is strictly more specialized than `fB`. -/
public def isMoreSpecializedFn (instOrigin : Std.HashMap String InstOriginInfo)
    (constEnv : ConstEvalEnv)
    (scopeA : DeduceScope) (tparamsA : List TemplateParam) (paramsA : List ParamDecl)
    (scopeB : DeduceScope) (tparamsB : List TemplateParam) (paramsB : List ParamDecl) : Bool :=
  fnTemplateSubsumes instOrigin constEnv scopeB tparamsB paramsB scopeA tparamsA paramsA &&
  !fnTemplateSubsumes instOrigin constEnv scopeA tparamsA paramsA scopeB tparamsB paramsB

private def classSpecSubsumesAt (instOrigin : Std.HashMap String InstOriginInfo)
    (constEnv : ConstEvalEnv)
    (scopeA : DeduceScope) (tparamsA : List TemplateParam) (specArgsA : List TemplateArg)
    (scopeB : DeduceScope) (tparamsB : List TemplateParam) (specArgsB : List TemplateArg)
    (packArity : Nat) : Bool := Id.run do
  let sk := buildSkolemMaps tparamsB packArity
  let subEnv : SubstEnv := {
    typeMap := sk.typeMap, exprMap := sk.exprMap
    typePackMap := sk.typePackMap, exprPackMap := sk.exprPackMap
    constEnv
  }
  let expandedB : List TemplateArg ←
    match substTemplateArgList subEnv specArgsB with
    | .ok tas => pure tas
    | .error _ => return false
  let skComp : StateM SkolemState (Option (List CanonTemplateArg)) := do
    let mut out : List CanonTemplateArg := []
    for ta in expandedB do
      match ta with
      | .typeArg qt =>
        let qtSk ← skolemizeQualType constEnv scopeB.constScope? sk.typeMap sk.varInfo
          scopeB.resolveTmplPath scopeB.expandAliasApp qt
        out := out ++ [.typeArg qtSk]
      | .exprArg e =>
        out := out ++ [← evalSkolemExprArg constEnv scopeB.constScope? sk.varInfo e]
      | _ => return none
    pure (some out)
  let (skCanon?, skSt) := skComp.run { instOrigin }
  let some skCanon := skCanon? | return false
  match matchClassPartialSpec skSt.instOrigin scopeA.resolveTmplPath constEnv
      tparamsA specArgsA skCanon scopeA.expandAliasApp scopeA.constScope? skSt.skolemDimInfo with
  | .ok _ => true
  | .error _ => false

/-- Check whether class partial specialization `specA` is at least as general as `specB`. -/
public def classSpecSubsumes (instOrigin : Std.HashMap String InstOriginInfo)
    (constEnv : ConstEvalEnv)
    (scopeA : DeduceScope) (tparamsA : List TemplateParam) (specArgsA : List TemplateArg)
    (scopeB : DeduceScope) (tparamsB : List TemplateParam) (specArgsB : List TemplateArg) :
    Bool :=
  if hasPackTemplateParam tparamsB then
    classSpecSubsumesAt instOrigin constEnv scopeA tparamsA specArgsA scopeB tparamsB specArgsB 0 &&
    classSpecSubsumesAt instOrigin constEnv scopeA tparamsA specArgsA scopeB tparamsB specArgsB 2
  else
    classSpecSubsumesAt instOrigin constEnv scopeA tparamsA specArgsA scopeB tparamsB specArgsB 0

/-- True iff class partial specialization `specA` is strictly more specialized than `specB`. -/
public def isMoreSpecializedClassSpec (instOrigin : Std.HashMap String InstOriginInfo)
    (constEnv : ConstEvalEnv)
    (scopeA : DeduceScope) (tparamsA : List TemplateParam) (specArgsA : List TemplateArg)
    (scopeB : DeduceScope) (tparamsB : List TemplateParam) (specArgsB : List TemplateArg) :
    Bool :=
  classSpecSubsumes instOrigin constEnv scopeB tparamsB specArgsB scopeA tparamsA specArgsA &&
  !classSpecSubsumes instOrigin constEnv scopeA tparamsA specArgsA scopeB tparamsB specArgsB

end LeanQbe.T.Frontend.C0.Cpp
