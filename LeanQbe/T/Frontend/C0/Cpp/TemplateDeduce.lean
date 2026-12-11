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
public import Std.Data.HashMap
public import Std.Data.HashSet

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

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-- Accumulated bindings during template argument deduction or partial-spec matching. -/
structure DeduceBindings : Type where
  typeBinds : Std.HashMap String QualType := {}
  valBinds : Std.HashMap String (QualType × Int) := {}
  typePackBinds : Std.HashMap String (List QualType) := {}
  valPackBinds : Std.HashMap String (QualType × List Int) := {}
  deriving Inhabited

/-- Context passed to the structural unifier. -/
structure DeduceCtx : Type where
  tparamNames : Std.HashSet String := {}
  nttpTypes : Std.HashMap String QualType := {}
  typePackNames : Std.HashSet String := {}
  nttpPackTypes : Std.HashMap String QualType := {}
  instOrigin : Std.HashMap String InstOriginInfo := {}
  resolveTmplPath : List String → Bool → Option String := fun _ _ => none
  expandAliasApp : List String → Bool → List TemplateArg → List String →
    Except String (Option QualType) := fun _ _ _ _ => pure none
  constEnv : ConstEvalEnv := {}
  exactMode : Bool := false
  strictSubsumption : Bool := false

/-- Structural equality on normalized `QualType`s (treating `structTag [c]` == `named [c]`). -/
def canonQualEq (a b : QualType) : Bool :=
  constQualEq {} a b

/-- Structural equality on canonical template arguments. -/
def canonArgEq : CanonTemplateArg → CanonTemplateArg → Bool
  | .typeArg t1, .typeArg t2 => canonQualEq t1 t2
  | .valArg ty1 v1, .valArg ty2 v2 => canonQualEq ty1 ty2 && v1 == v2
  | _, _ => false

/-- Structural equality on canonical template argument lists. -/
def canonArgsEq (as bs : List CanonTemplateArg) : Bool :=
  as.length == bs.length && (as.zip bs).all fun (a, b) => canonArgEq a b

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

private def dedupStrs (xs : List String) : List String :=
  xs.foldl (fun acc s => if acc.contains s then acc else acc ++ [s]) []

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
      let some (_, elemV) := stepBinds.valBinds.get? pnm
        | throw s!"could not deduce element for non-type parameter pack '{pnm}'"
      let prev := (cur.valPackBinds.getD pnm (nty, [])).2
      cur := {
        cur with
        valBinds := cur.valBinds.erase pnm
        valPackBinds := cur.valPackBinds.insert pnm (nty, prev ++ [elemV])
      }
  pure cur

private def ensureEmptyPackBinds (dctx : DeduceCtx) (packs : List String)
    (binds : DeduceBindings) : DeduceBindings :=
  packs.foldl (fun acc pnm =>
    if dctx.typePackNames.contains pnm && !acc.typePackBinds.contains pnm then
      { acc with typePackBinds := acc.typePackBinds.insert pnm [] }
    else if let some nty := dctx.nttpPackTypes.get? pnm then
      if !acc.valPackBinds.contains pnm then
        { acc with valPackBinds := acc.valPackBinds.insert pnm (nty, []) }
      else acc
    else acc) binds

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
      (argIsLVal : Bool := true) : Except String DeduceBindings := do
    -- Expand alias template applications before reference/cv checks
    if let .templateApp tpath isG ptargs tail := paramTy.ty then
      if let some expanded ← dctx.expandAliasApp tpath isG ptargs tail then
        return ← unifyQualType dctx binds (composeQual paramTy.isConst expanded) argTy
          topLevel argIsLVal
    -- Handle outer references on `paramTy`
    if dctx.exactMode then
      match paramTy.ty, argTy.ty with
      | .ref pIn, .ref aIn => return ← unifyQualType dctx binds pIn aIn false argIsLVal
      | .ref _, _ =>
        throw s!"expected lvalue reference matching '{ppCanonQualType paramTy}'"
      | .rvalRef pIn, .rvalRef aIn => return ← unifyQualType dctx binds pIn aIn false false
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
              (stripConstIf pIn.isConst aIn) false true
          | _ =>
            throw s!"lvalue reference '{ppCanonQualType paramTy}' requires lvalue reference"
        else
          let aIn := argTy.stripRef
          if !pIn.isConst then
            if !argIsLVal || argTy.isRValRef then
              throw s!"cannot bind non-const reference '{ppCanonQualType paramTy}' to rvalue"
            if aIn.isConst then
              throw s!"cannot bind non-const reference '{ppCanonQualType paramTy}' to const"
          return ← unifyQualType dctx binds (stripConstIf pIn.isConst pIn)
            (stripConstIf pIn.isConst aIn) false argIsLVal
      | .rvalRef pIn =>
        if dctx.strictSubsumption then
          match argTy.ty with
          | .rvalRef aIn =>
            if !pIn.isConst && aIn.isConst then
              throw s!"cannot bind non-const rvalue ref '{ppCanonQualType paramTy}' to const"
            if pIn.isConst && !aIn.isConst then
              throw s!"'const T&&' does not subsume non-const 'T&&' in partial ordering"
            return ← unifyQualType dctx binds (stripConstIf pIn.isConst pIn)
              (stripConstIf pIn.isConst aIn) false false
          | .ref _ =>
            if let some fwdNm := isFwdRefPattern dctx pIn then
              return ← bindTypeParam binds fwdNm argTy
            throw s!"rvalue reference '{ppCanonQualType paramTy}' cannot bind to lvalue"
          | _ =>
            throw s!"rvalue reference '{ppCanonQualType paramTy}' requires reference"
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
            (stripConstIf pIn.isConst aIn) false false
      | _ => pure ()
    -- Decay array-to-pointer and strip top-level cv-qualifiers for by-value function params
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
      if dctx.exactMode then
        let pr := resolveConstAlias dctx.constEnv pNorm
        let ar := resolveConstAlias dctx.constEnv aNorm
        if !canonQualEq pr ar then
          throw (s!"type mismatch in specialization: expected '{ppCanonQualType pr}', " ++
            s!"got '{ppCanonQualType ar}'")
      return binds
    | .named (head :: rest) false =>
      if !rest.isEmpty && dctx.tparamNames.contains head then
        if dctx.exactMode then
          let some boundTy := binds.typeBinds.get? head
            | throw s!"non-deducible dependent member type '{ppCanonQualType pNorm}'"
          let fullPath := match boundTy.ty with
            | .structTag p g | .named p g | .unionTag p g | .enumTag p g => (p ++ rest, g)
            | _ => ([head] ++ rest, false)
          let pr := resolveConstAlias dctx.constEnv
            { ty := .named fullPath.1 fullPath.2, isConst := pNorm.isConst }
          let ar := resolveConstAlias dctx.constEnv aNorm
          if !canonQualEq pr ar then
            throw (s!"type mismatch in specialization: '{ppCanonQualType pr}' " ++
              s!"vs '{ppCanonQualType ar}'")
        return binds
      if dctx.exactMode then
        let pr := resolveConstAlias dctx.constEnv pNorm
        let ar := resolveConstAlias dctx.constEnv aNorm
        if !canonQualEq pr ar then
          throw (s!"type mismatch in specialization: '{ppCanonQualType pr}' " ++
            s!"vs '{ppCanonQualType ar}'")
      return binds
    | _ => pure ()
    if dctx.exactMode && !pNorm.isAnyRef && pNorm.isConst != aNorm.isConst then
      throw (s!"const mismatch in specialization: expected '{ppCanonQualType pNorm}', " ++
        s!"got '{ppCanonQualType aNorm}'")
    match pNorm.ty with
    | .ptr pIn =>
      match aNorm.ty with
      | .ptr aIn =>
        if dctx.exactMode then
          unifyQualType dctx binds pIn aIn false
        else
          if dctx.strictSubsumption && pIn.isConst && !aIn.isConst then
            throw (s!"'const T *' ({ppCanonQualType pNorm}) does not subsume " ++
              s!"'{ppCanonQualType aNorm}' in partial ordering")
          if !dctx.strictSubsumption && !pIn.isConst && aIn.isConst &&
              !(pIn.ty matches .named [_] false) then
            throw (s!"cannot discard const qualifier converting '{ppCanonQualType aNorm}' " ++
              s!"to '{ppCanonQualType pNorm}'")
          let aIn' := stripConstIf pIn.isConst aIn
          unifyQualType dctx binds (stripConstIf pIn.isConst pIn) aIn' false
      | .array aIn _ =>
        if dctx.exactMode then
          throw s!"cannot match pointer pattern '{ppCanonQualType pNorm}' against array"
        if dctx.strictSubsumption && pIn.isConst && !aIn.isConst then
          throw s!"'const T *' does not subsume non-const array in partial ordering"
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
        if dctx.exactMode then
          unifyQualType dctx binds pIn aIn false
        else
          if dctx.strictSubsumption && pIn.isConst && !aIn.isConst then
            throw (s!"'span<const T>' does not subsume 'span<{ppCanonQualType aIn}>' " ++
              "in partial ordering")
          if !dctx.strictSubsumption && !pIn.isConst && aIn.isConst &&
              !(pIn.ty matches .named [_] false) then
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
      if dctx.exactMode then
        let pr := resolveConstAlias dctx.constEnv pNorm
        let ar := resolveConstAlias dctx.constEnv aNorm
        if !canonQualEq pr ar then
          throw (s!"type mismatch in specialization: expected '{ppCanonQualType pr}', " ++
            s!"got '{ppCanonQualType ar}'")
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
          cur ← bindValParam dctx cur nNm v
        else
          deferredExprs := deferredExprs ++ [(.var nNm, aty, v)]
      | .exprArg e, .valArg aty v =>
        deferredExprs := deferredExprs ++ [(e, aty, v)]
      | _, _ =>
        throw "template argument kind mismatch while matching template pattern"
    if hasTrailingPack then
      let tailTargets := targetArgs.drop prefixPats.length
      match patArgs.getLast! with
      | .packExpandType tyPat =>
        let packs := dedupStrs (collectMentionedPacksQual dctx tyPat)
        if packs.isEmpty then
          throw "variadic template pattern does not reference any parameter pack"
        let stepCtx := promotePacksToSingle dctx packs
        for targ in tailTargets do
          match targ with
          | .typeArg cqt =>
            let stepBinds ← unifyQualType stepCtx cur tyPat cqt false
            cur ← mergeSinglePackStep dctx packs cur stepBinds
          | .valArg _ _ =>
            throw "expected type argument for variadic type pattern"
        cur := ensureEmptyPackBinds dctx packs cur
      | .packExpandExpr ePat =>
        match ePat with
        | .var nNm =>
          let some nty := dctx.nttpPackTypes.get? nNm
            | throw s!"unknown non-type parameter pack '{nNm}' in specialization pattern"
          let mut vals : List Int := []
          for targ in tailTargets do
            match targ with
            | .valArg _ v => vals := vals ++ [normalizeConstForTy dctx.constEnv nty v]
            | .typeArg _ => throw s!"expected constant value for non-type pack '{nNm}'"
          cur := { cur with valPackBinds := cur.valPackBinds.insert nNm (nty, vals) }
        | _ =>
          throw "non-deducible expression pack expansion in specialization pattern"
      | _ => pure ()
    -- Pass 2: verify concrete or dependent NTTP expressions (e.g. `0`, `N + 1`)
    if !deferredExprs.isEmpty then
      let subEnv : SubstEnv := { typeMap := cur.typeBinds, valMap := cur.valBinds }
      for (e, aty, av) in deferredExprs do
        let eSub ← substExpr subEnv e
        let ev ← evalConstInt dctx.constEnv {} 1024 eSub
        let nv := normalizeConstForTy dctx.constEnv aty ev
        if nv != av then
          throw s!"non-type template argument mismatch ({nv} != {av})"
    pure cur
end

/-- Build a `DeduceCtx` for a template parameter list `tparams`. -/
def mkDeduceCtx (tparams : List TemplateParam) (instOrigin : Std.HashMap String InstOriginInfo)
    (resolveTmplPath : List String → Bool → Option String) (constEnv : ConstEvalEnv)
    (exactMode : Bool := false) (strictSubsumption : Bool := false)
    (expandAliasApp : List String → Bool → List TemplateArg → List String →
      Except String (Option QualType) := fun _ _ _ _ => pure none) : DeduceCtx := Id.run do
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
    instOrigin, resolveTmplPath, expandAliasApp, constEnv, exactMode, strictSubsumption
  }

private def hasPackTemplateParam (tparams : List TemplateParam) : Bool :=
  tparams.any fun
    | .typePackParam _ | .nonTypePackParam _ _ => true
    | _ => false

/-- Seed `DeduceBindings` with explicit prefix `explicitArgs` and unify all call arguments
against `fnParams` (supporting trailing variadic function parameter packs `Ts... args`). -/
def deduceFnTemplateBindings (dctx : DeduceCtx) (tparams : List TemplateParam)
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
        | .valArg _ _ =>
          throw s!"template parameter '{nm}' expects a type argument, got a value"
    | .nonTypeParam _ nm _ =>
      if let earg :: rest := remExplicit then
        remExplicit := rest
        match earg with
        | .valArg _ v => binds ← bindValParam dctx binds nm v
        | .typeArg _ =>
          throw s!"non-type template parameter '{nm}' expects a constant expression, got a type"
    | .typePackParam nm =>
      let mut ts : List QualType := []
      for earg in remExplicit do
        match earg with
        | .typeArg ty => ts := ts ++ [ty]
        | .valArg _ _ => throw s!"type parameter pack '{nm}' expects type arguments"
      remExplicit := []
      if !ts.isEmpty then
        binds := { binds with typePackBinds := binds.typePackBinds.insert nm ts }
    | .nonTypePackParam nty nm =>
      let mut vs : List Int := []
      for earg in remExplicit do
        match earg with
        | .valArg _ v => vs := vs ++ [normalizeConstForTy dctx.constEnv nty v]
        | .typeArg _ => throw s!"non-type parameter pack '{nm}' expects constant values"
      remExplicit := []
      if !vs.isEmpty then
        binds := { binds with valPackBinds := binds.valPackBinds.insert nm (nty, vs) }
  if !remExplicit.isEmpty then
    throw s!"too many explicit template arguments ({explicitArgs.length} > {tparams.length})"
  -- Unify fixed prefix parameters
  for i in [:fixedParams.length] do
    if let some (some aty) := argTys[i]? then
      let isLv := argIsLVals[i]?.getD true
      binds ← unifyQualType dctx binds fixedParams[i]!.ty aty true isLv
  -- Unify trailing function parameter pack against remaining call arguments
  if hasFnPack then
    let pPack := fnParams.getLast!
    let tailArgTys := argTys.drop fixedParams.length
    let tailLVals := argIsLVals.drop fixedParams.length
    let packs := dedupStrs (collectMentionedPacksQual dctx pPack.ty)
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

/-- Rank conversion quality of an instantiated function template against concrete args.
`some 0` = exact; `some 1` = const qual / ref binding / array decay; `none` = invalid. -/
def rankInstantiatedFnParams (fnParams : List ParamDecl) (argTys : List (Option QualType))
    (argIsLVals : List Bool := []) : Option Nat := Id.run do
  let mut maxRank : Nat := 0
  for i in [:argTys.length] do
    let some p := fnParams[i]? | return none
    if let some aTy := argTys[i]! then
      let isLv := argIsLVals[i]?.getD true
      let aVal := aTy.stripRef
      let r? : Option Nat := match p.ty.ty with
        | .ref pIn =>
          if !pIn.isConst then
            if aVal.isConst || !isLv || aTy.isRValRef then none
            else some 0
          else if !isLv || aTy.isRValRef || !aVal.isConst then some 1
          else some 0
        | .rvalRef pIn =>
          if aTy.isRValRef || !isLv then
            if pIn.isConst && !aVal.isConst then some 1 else some 0
          else
            some 0
        | .ptr pIn =>
          match aVal.ty with
          | .ptr aIn =>
            if !pIn.isConst && aIn.isConst then none
            else if pIn.isConst && !aIn.isConst then some 1
            else some 0
          | .array aIn _ =>
            if !pIn.isConst && aIn.isConst then none else some 1
          | _ => some 1
        | .span pIn =>
          match aVal.ty with
          | .span aIn =>
            if !pIn.isConst && aIn.isConst then none
            else if pIn.isConst && !aIn.isConst then some 1
            else some 0
          | _ => some 1
        | _ => some 0
      match r? with
      | none => return none
      | some r => if r > maxRank then maxRank := r
  return some maxRank

/-- Match a class template partial specialization `(specTParams, specArgs)` against concrete
canonical arguments `targetArgs`. Fails if any pattern mismatches or any param stays unbound. -/
def matchClassPartialSpec (instOrigin : Std.HashMap String InstOriginInfo)
    (resolveTmplPath : List String → Bool → Option String) (constEnv : ConstEvalEnv)
    (specTParams : List TemplateParam) (specArgs : List TemplateArg)
    (targetArgs : List CanonTemplateArg)
    (expandAliasApp : List String → Bool → List TemplateArg → List String →
      Except String (Option QualType) := fun _ _ _ _ => pure none) :
    Except String DeduceBindings := do
  let dctx := mkDeduceCtx specTParams instOrigin resolveTmplPath constEnv (exactMode := true)
    (expandAliasApp := expandAliasApp)
  let binds ← unifyTemplateArgList dctx {} specArgs targetArgs
  for tp in specTParams do
    match tp with
    | .typeParam nm _ =>
      if !binds.typeBinds.contains nm then
        throw s!"could not deduce template type parameter '{nm}' in partial specialization"
    | .nonTypeParam _ nm _ =>
      if !binds.valBinds.contains nm then
        throw s!"could not deduce non-type template parameter '{nm}' in partial specialization"
    | .typePackParam _ | .nonTypePackParam _ _ => pure ()
  pure binds

private structure SkolemState where
  instOrigin : Std.HashMap String InstOriginInfo
  nextIdx : Nat := 0

private def evalSkolemExprArg (constEnv : ConstEvalEnv) (valSkolems : Std.HashMap String Int)
    (e : CppExpr) : StateM SkolemState CanonTemplateArg := do
  let typedLocs := valSkolems.toList.foldl (fun m (k, v) =>
    m.insert k (QualType.plain CppType.u64, v)) ({} : Std.HashMap String (QualType × Int))
  match evalConstTypedWithTypedLocals constEnv typedLocs 1024 e with
  | .ok c => pure (.valArg (qualTypeOfConstInt c) c.val)
  | .error _ =>
    let st ← get
    let skV : Int := Int.ofNat (920001 + st.nextIdx)
    set { st with nextIdx := st.nextIdx + 1 }
    pure (.valArg (QualType.plain CppType.u64) skV)

private partial def skolemizeQualType (constEnv : ConstEvalEnv)
    (typeSkolems : Std.HashMap String QualType) (valSkolems : Std.HashMap String Int)
    (resolveTmplPath : List String → Bool → Option String)
    (expandAliasApp : List String → Bool → List TemplateArg → List String →
      Except String (Option QualType))
    (qt : QualType) : StateM SkolemState QualType := do
  let go := skolemizeQualType constEnv typeSkolems valSkolems resolveTmplPath expandAliasApp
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
      match ← evalSkolemExprArg constEnv valSkolems lenE with
      | .valArg _ v => pure { qt with ty := .array e' (some v.toNat) }
      | _ => pure { qt with ty := .arrayExpr e' lenE }
    | .optional e => pure { qt with ty := .optional (← go e) }
    | .expected o er => pure { qt with ty := .expected (← go o) (← go er) }
    | .span e => pure { qt with ty := .span (← go e) }
    | .uniquePtr e => pure { qt with ty := .uniquePtr (← go e) }
    | .boringArray e => pure { qt with ty := .boringArray (← go e) }
    | .inplaceVector e c => pure { qt with ty := .inplaceVector (← go e) c }
    | .inplaceVectorExpr e capE =>
      let e' ← go e
      match ← evalSkolemExprArg constEnv valSkolems capE with
      | .valArg _ v => pure { qt with ty := .inplaceVector e' v.toNat }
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
        | .exprArg e => cargs := cargs ++ [← evalSkolemExprArg constEnv valSkolems e]
        | _ => pure ()
      let st ← get
      let skNm := s!"__skolem_inst_{tmplCanon}_{st.nextIdx}"
      set ({
        instOrigin := st.instOrigin.insert skNm { tmplCanonPath := tmplCanon, args := cargs }
        nextIdx := st.nextIdx + 1
      } : SkolemState)
      pure { ty := .structTag [skNm] false, isConst := qt.isConst }
    | _ => pure qt

private def buildSkolemMaps (tparams : List TemplateParam) (packArity : Nat) :
    Std.HashMap String QualType × Std.HashMap String Int ×
    Std.HashMap String (List QualType) × Std.HashMap String (QualType × List Int) := Id.run do
  let mut tSk : Std.HashMap String QualType := {}
  let mut vSk : Std.HashMap String Int := {}
  let mut tpSk : Std.HashMap String (List QualType) := {}
  let mut vpSk : Std.HashMap String (QualType × List Int) := {}
  for i in [:tparams.length] do
    match tparams[i]! with
    | .typeParam nm _ =>
      tSk := tSk.insert nm (QualType.plain (.structTag [s!"__skolem_T_{i}"] false))
    | .nonTypeParam _ nm _ =>
      vSk := vSk.insert nm (Int.ofNat (900001 + i))
    | .typePackParam nm =>
      let elems := (List.range packArity).map fun j =>
        QualType.plain (.structTag [s!"__skolem_P_{i}_{j}"] false)
      tpSk := tpSk.insert nm elems
    | .nonTypePackParam ty nm =>
      let elems := (List.range packArity).map fun j => Int.ofNat (910001 + i * 16 + j)
      vpSk := vpSk.insert nm (ty, elems)
  return (tSk, vSk, tpSk, vpSk)

private def fnTemplateSubsumesAt (instOrigin : Std.HashMap String InstOriginInfo)
    (resolveTmplPath : List String → Bool → Option String) (constEnv : ConstEvalEnv)
    (tparamsA : List TemplateParam) (paramsA : List ParamDecl)
    (tparamsB : List TemplateParam) (paramsB : List ParamDecl) (packArity : Nat)
    (expandAliasApp : List String → Bool → List TemplateArg → List String →
      Except String (Option QualType) := fun _ _ _ _ => pure none) : Bool := Id.run do
  let (tSk, vSk, tpSk, vpSk) := buildSkolemMaps tparamsB packArity
  let subEnv : SubstEnv := {
    typeMap := tSk
    valMap := vSk.fold (fun m k v => m.insert k (QualType.plain CppType.u64, v)) {}
    typePackMap := tpSk
    valPackMap := vpSk
  }
  let expandedB : List ParamDecl ←
    match substParamList subEnv paramsB with
    | .ok (ps, _) => pure ps
    | .error _ => return false
  let skComp : StateM SkolemState (List (Option QualType)) :=
    expandedB.mapM fun p => do
      pure (some (← skolemizeQualType constEnv tSk vSk resolveTmplPath expandAliasApp p.ty))
  let (skArgs, skSt) := skComp.run { instOrigin }
  let dctxA := mkDeduceCtx tparamsA skSt.instOrigin resolveTmplPath constEnv
    (strictSubsumption := true) (expandAliasApp := expandAliasApp)
  let skLVals := expandedB.map fun p => !p.ty.isRValRef
  match deduceFnTemplateBindings dctxA tparamsA [] paramsA skArgs skLVals with
  | .ok _ => true
  | .error _ => false

/-- Check whether function template `fA` can match a skolemized instance of `fB`
(i.e. `fA` is at least as general as `fB`), testing both 0- and 2-element pack arities. -/
def fnTemplateSubsumes (instOrigin : Std.HashMap String InstOriginInfo)
    (resolveTmplPath : List String → Bool → Option String) (constEnv : ConstEvalEnv)
    (tparamsA : List TemplateParam) (paramsA : List ParamDecl)
    (tparamsB : List TemplateParam) (paramsB : List ParamDecl)
    (expandAliasApp : List String → Bool → List TemplateArg → List String →
      Except String (Option QualType) := fun _ _ _ _ => pure none) : Bool :=
  if hasPackTemplateParam tparamsB then
    fnTemplateSubsumesAt instOrigin resolveTmplPath constEnv
      tparamsA paramsA tparamsB paramsB 0 expandAliasApp &&
    fnTemplateSubsumesAt instOrigin resolveTmplPath constEnv
      tparamsA paramsA tparamsB paramsB 2 expandAliasApp
  else
    fnTemplateSubsumesAt instOrigin resolveTmplPath constEnv
      tparamsA paramsA tparamsB paramsB 0 expandAliasApp

/-- True iff `fA` is strictly more specialized than `fB`. -/
def isMoreSpecializedFn (instOrigin : Std.HashMap String InstOriginInfo)
    (resolveTmplPath : List String → Bool → Option String) (constEnv : ConstEvalEnv)
    (tparamsA : List TemplateParam) (paramsA : List ParamDecl)
    (tparamsB : List TemplateParam) (paramsB : List ParamDecl)
    (expandAliasApp : List String → Bool → List TemplateArg → List String →
      Except String (Option QualType) := fun _ _ _ _ => pure none) : Bool :=
  fnTemplateSubsumes instOrigin resolveTmplPath constEnv
    tparamsB paramsB tparamsA paramsA expandAliasApp &&
  !fnTemplateSubsumes instOrigin resolveTmplPath constEnv
    tparamsA paramsA tparamsB paramsB expandAliasApp

private def classSpecSubsumesAt (instOrigin : Std.HashMap String InstOriginInfo)
    (resolveTmplPath : List String → Bool → Option String) (constEnv : ConstEvalEnv)
    (tparamsA : List TemplateParam) (specArgsA : List TemplateArg)
    (tparamsB : List TemplateParam) (specArgsB : List TemplateArg) (packArity : Nat)
    (expandAliasApp : List String → Bool → List TemplateArg → List String →
      Except String (Option QualType) := fun _ _ _ _ => pure none) :
    Bool := Id.run do
  let (tSk, vSk, tpSk, vpSk) := buildSkolemMaps tparamsB packArity
  let valMapB : Std.HashMap String (QualType × Int) :=
    tparamsB.foldl (fun m tp =>
      match tp with
      | .nonTypeParam ty nm _ =>
        match vSk.get? nm with
        | some v => m.insert nm (ty, v)
        | none => m
      | _ => m) {}
  let subEnv : SubstEnv := {
    typeMap := tSk, valMap := valMapB, typePackMap := tpSk, valPackMap := vpSk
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
        let qtSk ← skolemizeQualType constEnv tSk vSk resolveTmplPath expandAliasApp qt
        out := out ++ [.typeArg qtSk]
      | .exprArg e =>
        out := out ++ [← evalSkolemExprArg constEnv vSk e]
      | _ => return none
    pure (some out)
  let (skCanon?, skSt) := skComp.run { instOrigin }
  let some skCanon := skCanon? | return false
  match matchClassPartialSpec skSt.instOrigin resolveTmplPath constEnv
      tparamsA specArgsA skCanon expandAliasApp with
  | .ok _ => true
  | .error _ => false

/-- Check whether class partial specialization `specA` is at least as general as `specB`. -/
def classSpecSubsumes (instOrigin : Std.HashMap String InstOriginInfo)
    (resolveTmplPath : List String → Bool → Option String) (constEnv : ConstEvalEnv)
    (tparamsA : List TemplateParam) (specArgsA : List TemplateArg)
    (tparamsB : List TemplateParam) (specArgsB : List TemplateArg)
    (expandAliasApp : List String → Bool → List TemplateArg → List String →
      Except String (Option QualType) := fun _ _ _ _ => pure none) : Bool :=
  if hasPackTemplateParam tparamsB then
    classSpecSubsumesAt instOrigin resolveTmplPath constEnv
      tparamsA specArgsA tparamsB specArgsB 0 expandAliasApp &&
    classSpecSubsumesAt instOrigin resolveTmplPath constEnv
      tparamsA specArgsA tparamsB specArgsB 2 expandAliasApp
  else
    classSpecSubsumesAt instOrigin resolveTmplPath constEnv
      tparamsA specArgsA tparamsB specArgsB 0 expandAliasApp

/-- True iff class partial specialization `specA` is strictly more specialized than `specB`. -/
def isMoreSpecializedClassSpec (instOrigin : Std.HashMap String InstOriginInfo)
    (resolveTmplPath : List String → Bool → Option String) (constEnv : ConstEvalEnv)
    (tparamsA : List TemplateParam) (specArgsA : List TemplateArg)
    (tparamsB : List TemplateParam) (specArgsB : List TemplateArg)
    (expandAliasApp : List String → Bool → List TemplateArg → List String →
      Except String (Option QualType) := fun _ _ _ _ => pure none) : Bool :=
  classSpecSubsumes instOrigin resolveTmplPath constEnv
    tparamsB specArgsB tparamsA specArgsA expandAliasApp &&
  !classSpecSubsumes instOrigin resolveTmplPath constEnv
    tparamsA specArgsA tparamsB specArgsB expandAliasApp

end LeanQbe.T.Frontend.C0.Cpp
